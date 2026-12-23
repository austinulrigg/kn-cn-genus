module

public import Rotation
meta import Lean
import Mathlib.Dynamics.PeriodicPts.Defs

/-! ## Verifying the 35 embeddings -/

namespace Genus
namespace Small

/-- At v, the neighbor u has position pos v u in the rotation.
The dart u → v lies on face label u v. Each face has a witness dart. -/
structure Tables where
  next : Nat → Nat → Nat
  pos : Nat → Nat → Nat
  atPos : Nat → Nat → Nat
  label : Nat → Nat → Nat
  dart : Nat → Nat × Nat

def allBelow (k : Nat) (p : Nat → Bool) : Bool :=
  Nat.rec true (fun j b => p j && b) k

theorem allBelow_iff {k : Nat} {p : Nat → Bool} :
    allBelow k p = true ↔ ∀ j, j < k → p j = true := by
  induction k with
  | zero => exact ⟨fun _ _ h => False.elim (Nat.not_lt_zero _ h), fun _ => rfl⟩
  | succ k ih =>
    change (p k && allBelow k p) = true ↔ _
    rw [Bool.and_eq_true, ih, Nat.forall_lt_succ_right, and_comm]

def edge (n v u : Nat) : Bool :=
  v < n && u < n && 2 ≤ (n+u-v)%n && (n+u-v)%n ≤ n-2

theorem edge_iff {n v u : Nat} : edge n v u = true ↔ cycleGraph n v u := by
  simp [edge, cycleGraph, and_assoc]

-- The number of faces required by Euler's formula.
def count (n : Nat) := (if n = 4 then 4 else 2) + n*(n-3)/2 - (n + 2*answer n)

def valid (n : Nat) (t : Tables) : Bool :=
  allBelow n (fun v => allBelow n fun u =>
    if edge n v u then
      edge n u v && edge n v (t.next v u) && t.pos v u < n-3 &&
      t.atPos v (t.pos v u) == u &&
      t.pos v (t.next v u) == (t.pos v u + 1) % (n-3) &&
      t.label u v == t.label v (t.next v u)
    else true) &&
  allBelow (count n) (fun i =>
    let (u,v) := t.dart i
    edge n u v && t.label u v == i)

theorem sound {n : Nat} (t : Tables) (h : valid n t = true) :
    Embeds n (cycleGraph n) (answer n) := by
  let A := cycleGraph n
  let d := n - 3
  obtain ⟨turns,anchors⟩ := (Bool.and_eq_true ..).mp h
  have row (v u) (hu : A v u) :
      A u v ∧ A v (t.next v u) ∧ t.pos v u < d ∧
      t.atPos v (t.pos v u) = u ∧ t.pos v (t.next v u) = (t.pos v u + 1) % d ∧
      t.label u v = t.label v (t.next v u) := by
    have hrow := allBelow_iff.mp (allBelow_iff.mp turns v hu.1) u hu.2.1
    simp only [ite_eq_left (edge_iff.mpr hu), Bool.and_eq_true, edge_iff,
      beq_iff_eq, decide_eq_true_eq, and_assoc] at hrow
    exact hrow
  -- Each step advances the position by one modulo the degree.
  have cyclic (v u w) (hu : A v u) (hw : A v w) :
      ∃ k : Nat, (t.next v)^[k] u = w := by
    obtain ⟨_,_,pu,_⟩ := row v u hu
    obtain ⟨_,_,pw,invw,_⟩ := row v w hw
    have walk (k : Nat) :
        A v ((t.next v)^[k] u) ∧ t.pos v ((t.next v)^[k] u) = (t.pos v u + k) % d := by
      induction k with
      | zero => exact ⟨hu, (Nat.mod_eq_of_lt pu).symm⟩
      | succ k ih =>
        obtain ⟨_,adj,_,_,step,_⟩ := row v _ ih.1
        rw [Function.iterate_succ_apply']
        exact ⟨adj, by rw [step, ih.2, Nat.mod_add_mod, Nat.add_assoc]⟩
    refine ⟨d - t.pos v u + t.pos v w, ?_⟩
    obtain ⟨hx,eq⟩ := walk (d - t.pos v u + t.pos v w)
    obtain ⟨_,_,_,invx,_⟩ := row v _ hx
    rw [← Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_lt pu), Nat.add_mod_left,
      Nat.mod_eq_of_lt pw] at eq
    exact invx.symm.trans ((congrArg (t.atPos v) eq).trans invw)
  let R : Rotation A := ⟨t.next, fun v u hu => (row v u hu).2.1, cyclic⟩
  refine ⟨count n, Nat.sub_le_iff_le_add'.mp (Nat.le_refl _), R, ⟨t.label, ?_, ?_⟩⟩
  · intro u v h
    obtain ⟨_,_,_,_,_,step⟩ := row v u (row u v h).1
    exact step
  · intro i hi
    have ha := allBelow_iff.mp anchors i hi
    simp only [Bool.and_eq_true, edge_iff, beq_iff_eq] at ha
    exact ⟨_,_,ha⟩

-- Pack vertex names in bytes and face numbers and dart indices in pairs of bytes.
def unpack (n turn position order label anchor : Nat) : Tables where
  next v u := (turn >>> (8*(n*v+u))) % 256
  pos v u := (position >>> (8*(n*v+u))) % 256
  atPos v i := (order >>> (8*(n*v+i))) % 256
  label u v := (label >>> (16*(n*u+v))) % 65536
  dart i := let a := (anchor >>> (16*i)) % 65536; (a/n,a%n)

open Lean Elab Tactic

-- Construct the tables from the oriented walks. The kernel checks the
-- resulting certificate independently of this code.
meta def pack (n : Nat) : CoreM (Array Nat) := do
  let dir := (System.FilePath.mk (← readThe Core.Context).fileName).parent.getD "."
  let source ← IO.FS.readFile (dir / "faces" / s!"n{n}.txt")
  let mut turn := 0
  let mut position := 0
  let mut order := 0
  let mut label := 0
  let mut anchor := 0
  let lines := (source.trimAscii.toString.splitOn "\n").drop 1
  for line in lines, i in [:lines.length] do
    let face := ((line.splitOn " ").filterMap String.toNat?).dropLast
    anchor := anchor ||| ((face[0]! * n + face[1]!) <<< (16*i))
    for u in face, v in face.rotateLeft, w in face.rotateLeft 2 do
      turn := turn ||| (w <<< (8*(n*v+u)))
      label := label ||| (i <<< (16*(n*u+v)))
  for v in [:n] do
    let mut u := (v+2)%n
    for j in [:n-3] do
      position := position ||| (j <<< (8*(n*v+u)))
      order := order ||| (u <<< (8*(n*v+j)))
      u := (turn >>> (8*(n*v+u))) % 256
  return #[n,turn,position,order,label,anchor]

elab "faceTables " n:num : term => do
  return mkAppN (mkConst ``unpack) ((← pack n.getNat).map mkRawNatLit)

elab "verify_faces" : tactic => withMainContext do
  let some n := (← getMainTarget).getAppArgs[0]!.nat? | throwError "Expected an order"
  let k := Syntax.mkNumLit (toString n)
  evalTactic (← `(tactic| exact sound (faceTables $k) (by decide +kernel)))

end Small

set_option maxHeartbeats 0 in
public theorem small (n : Nat)
    (h : n ∈ [5, 6, 7, 8, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25,
              26, 27, 28, 30, 31, 32, 34, 35, 38, 39, 40, 42, 43, 44, 47, 56, 68, 80]) :
    Embeds n (cycleGraph n) (answer n) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  repeat' rcases h with rfl | h
  all_goals verify_faces

end Genus

/-! ## The exceptional lower bounds -/

/-!
We rule out nine faces at order seven and 23 faces at order ten.
At order seven we count possible triangles. At order ten we isolate
the unique quadrilateral, then try to cover all other darts by triangles.
-/

namespace Genus
namespace Exceptional

open Finset
variable {n f i : Nat} {R : Rotation (cycleGraph n)}

-- A local rotation cannot return before it has visited every neighbor.
theorem noShort (hn : 3 ≤ n) (R : Rotation (cycleGraph n))
    {u v k : Nat} (hu : cycleGraph n v u) (hk : 0 < k) (h : k < n-3) :
    (R.next v)^[k] u ≠ u := by
  intro eq
  let g := fun j => (R.next v)^[j] u
  have sub : {w | cycleGraph n v w} ⊆ g '' (↑(range k) : Set Nat) := by
    intro w hw
    obtain ⟨j,hj⟩ := R.cyclic v u w hu hw
    exact ⟨j%k, mem_range.mpr (Nat.mod_lt j hk),
      (Function.IsPeriodicPt.iterate_mod_apply eq j).trans hj⟩
  have bound := (Set.ncard_le_ncard sub).trans Set.ncard_image_le
  rw [(cycleRegular hn).degree v hu.1, Set.ncard_coe_finset, card_range] at bound
  omega

-- The darts with a common face label.
noncomputable def row (F : Faces R f) (i : Nat) := fiber F i (darts n (cycleGraph n))

theorem mem_row (hn : 3 ≤ n) (F : Faces R f) {u v : Nat} :
    (u,v) ∈ row F i ↔ cycleGraph n u v ∧ F.label u v = i := by
  simp only [row, fiber, mem_filter, (cycleRegular hn).mem_darts]

theorem follow (hn : 3 ≤ n) (F : Faces R f) {u v : Nat} (hu : (u,v) ∈ row F i) :
    (v,R.next v u) ∈ row F i := by
  obtain ⟨h,h'⟩ := (mem_row hn F).mp hu
  exact (mem_row hn F).mpr ⟨R.closed _ _ (cycleGraph_symm h), (F.step _ _ h).symm.trans h'⟩

theorem total (F : Faces R f) (m : Nat) :
    ∑ i ∈ range m, (row F i).card =
      ((darts n (cycleGraph n)).filter fun p => F.label p.1 p.2 ∈ range m).card := by
  exact sum_card_fiberwise_eq_card_filter _ _ (fun p : Nat × Nat => F.label p.1 p.2)

theorem distinct (hn : 3 ≤ n) {u v : Nat} (hu : cycleGraph n u v) : u ≠ v :=
  fun e => (cycleRegular hn).loopless v (e ▸ hu)

theorem triangle (hn : 5 ≤ n) (F : Faces R f) {a b : Nat}
    (hu : (a,b) ∈ row F i) (size : (row F i).card = 3) :
    let c := R.next b a
    R.next c b = a ∧ R.next a c = b := by
  have hn' : 3 ≤ n := by omega
  let c := R.next b a
  let d := R.next c b
  have hv : (b,c) ∈ row F i := follow hn' F hu
  have hw : (c,d) ∈ row F i := follow hn' F hv
  have hab := ((mem_row hn' F).mp hu).1
  have hbc := ((mem_row hn' F).mp hv).1
  have hcd := ((mem_row hn' F).mp hw).1
  have ab := distinct hn' hab
  have bc := distinct hn' hbc
  have ac : a ≠ c := ((cycleRegular hn').no_return hn R (cycleGraph_symm hab)).symm
  have db : d ≠ b := (cycleRegular hn').no_return hn R (cycleGraph_symm hbc)
  have dc := (distinct hn' hcd).symm
  have cover : row F i = {(a,b),(b,c),(c,d)} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,singleton_subset_iff,hu,hv,hw]
    · simp [ab,bc,ac,size]
  have hx : (d,R.next d c) ∈ row F i := follow hn' F hw
  rw [cover] at hx
  simp only [mem_insert, mem_singleton, Prod.mk.injEq, db, dc, false_and, or_false] at hx
  change d = a ∧ R.next a c = b
  exact ⟨hx.1, by rw [← hx.1]; exact hx.2⟩

-- Every triangle at order seven is {t, t+2, t+4} modulo seven.
def order7 (u v w a b c : Nat) : Prop :=
  (a = u ∧ b = v ∧ c = w) ∨ (b = u ∧ c = v ∧ a = w) ∨ (c = u ∧ a = v ∧ b = w)

instance (u v w a b c : Nat) : Decidable (order7 u v w a b c) := by
  unfold order7
  infer_instance

set_option maxHeartbeats 1000000 in
theorem shapes : ∀ a b c : Fin 7,
    2 ≤ (7+b.val-a.val)%7 ∧ (7+b.val-a.val)%7 ≤ 5 →
    2 ≤ (7+c.val-b.val)%7 ∧ (7+c.val-b.val)%7 ≤ 5 →
    2 ≤ (7+a.val-c.val)%7 ∧ (7+a.val-c.val)%7 ≤ 5 →
    ∃ t : Fin 7,
      order7 t ((t.val+2)%7) ((t.val+4)%7) a b c ∨
      order7 ((t.val+4)%7) ((t.val+2)%7) t a b c := by decide +kernel

-- Nine labels force at least eight triangular labels on just seven triangles.
public theorem seven (R : Rotation (cycleGraph 7)) (f : Nat) (F : Faces R f) : f ≤ 8 := by
  by_contra! hf
  let S := (range 9).filter (fun i => (row F i).card = 3)
  have lower : 8 ≤ S.card := by
    have bound : ∑ _i ∈ range 9, 4 ≤
        ∑ i ∈ range 9, ((row F i).card + if (row F i).card = 3 then 1 else 0) := by
      apply sum_le_sum
      intro i hi
      have h : 3 ≤ (row F i).card :=
        (cycleRegular (by decide : 3 ≤ 7)).fiber_bound (by decide) F
          (lt_of_lt_of_le (mem_range.mp hi) hf)
      split <;> omega
    rw [sum_const, card_range, smul_eq_mul, sum_add_distrib, ← card_filter, total] at bound
    have h := card_filter_le (darts 7 (cycleGraph 7))
      (fun p => F.label p.1 p.2 ∈ range 9)
    rw [(cycleRegular (by decide : 3 ≤ 7)).card_darts] at h
    unfold S
    omega
  let tag := fun t => if R.next ((t+2)%7) t = (t+4)%7 then F.label t ((t+2)%7)
                      else F.label ((t+4)%7) ((t+2)%7)
  have upper : S.card ≤ (range 7).card := by
    apply card_le_card_of_surjOn tag
    intro i hi
    obtain ⟨hi,size⟩ := mem_filter.mp hi
    obtain ⟨a,b,hab,ha⟩ := F.onto i (lt_of_lt_of_le (mem_range.mp hi) hf)
    have h : (a,b) ∈ row F i := (mem_row (by decide) F).mpr ⟨hab,ha⟩
    let c := R.next b a
    obtain ⟨hcb,hac⟩ := triangle (by decide) F h size
    have h' : (b,c) ∈ row F i := follow (by decide) F h
    have h'' : (c,a) ∈ row F i := hcb ▸ follow (by decide) F h'
    obtain ⟨hbc,hb⟩ := (mem_row (by decide) F).mp h'
    obtain ⟨hca,hc⟩ := (mem_row (by decide) F).mp h''
    obtain ⟨t,ht⟩ := shapes ⟨a,hab.1⟩ ⟨b,hbc.1⟩ ⟨c,hca.1⟩ hab.2.2 hbc.2.2 hca.2.2
    have rotate (u v w : Nat) (ho : order7 u v w a b c) :
        cycleGraph 7 u v ∧ R.next v u = w ∧ F.label u v = i := by
      rcases ho with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
      · exact ⟨hab,rfl,ha⟩
      · exact ⟨hbc,hcb,hb⟩
      · exact ⟨hca,hac,hc⟩
    refine ⟨t,mem_range.mpr t.isLt,?_⟩
    rcases ht with ht|ht
    · obtain ⟨_,e,l⟩ := rotate _ _ _ ht
      exact (ite_eq_left e).trans l
    · obtain ⟨a',e,l⟩ := rotate _ _ _ ht
      have ne := noShort (by decide) R (cycleGraph_symm a') (by decide : 0 < 2) (by decide)
      change R.next _ (R.next _ _) ≠ _ at ne
      rw [e] at ne
      exact (ite_eq_right ne).trans l
  rw [card_range] at upper
  omega

-- 70 darts and at least 23 labels leave room for just one quadrilateral.
theorem sizes {T : Rotation (cycleGraph 10)} (F : Faces T f) (hf : 23 ≤ f) :
    ∃ i, (row F i).card = 4 ∧
      ∀ a b, cycleGraph 10 a b → F.label a b ≠ i → (row F (F.label a b)).card = 3 := by
  have H := cycleRegular (by decide : 3 ≤ 10)
  let D := darts 10 (cycleGraph 10)
  let E := D.filter (fun p => F.label p.1 p.2 ∈ range 23)
  have size : D.card = 70 := H.card_darts
  have bnd (i) (hi : i ∈ range 23) : 3 ≤ (row F i).card :=
    H.fiber_bound (by decide) F (lt_of_lt_of_le (mem_range.mp hi) hf)
  have base : 69 ≤ E.card := by
    have h := sum_le_sum bnd
    rw [sum_const, card_range, smul_eq_mul, total] at h
    exact h
  have all (a b) (h : cycleGraph 10 a b) : F.label a b ∈ range 23 := by
    by_contra out
    have h' := T.closed _ _ (cycleGraph_symm h)
    have ab := distinct (by decide) h
    have h₀ : (a,b) ∉ E := fun hr => out (mem_filter.mp hr).2
    have h₁ : (b,T.next b a) ∉ E := by
      rw [F.step a b h] at out
      exact fun hr => out (mem_filter.mp hr).2
    have sub : insert (a,b) (insert (b,T.next b a) E) ⊆ D := by
      exact insert_subset_iff.mpr ⟨H.mem_darts.mpr h,
        insert_subset_iff.mpr ⟨H.mem_darts.mpr h',filter_subset _ _⟩⟩
    have many := card_le_card sub
    rw [card_insert_of_notMem (by simp [h₀,ab]),card_insert_of_notMem h₁] at many
    omega
  have count : ∑ i ∈ range 23, (row F i).card = 70 := by
    rw [total, filter_true_of_mem, size]
    exact fun p hp => all _ _ (H.mem_darts.mp hp)
  obtain ⟨i,hi,gt⟩ : ∃ i ∈ range 23, 3 < (row F i).card := by
    by_contra! he
    have le := sum_le_sum he
    rw [count, sum_const, card_range, smul_eq_mul] at le
    omega
  have rest (j) (hj : j ∈ (range 23).erase i) := bnd j (mem_of_mem_erase hj)
  have le := sum_le_sum rest
  rw [sum_erase_add _ _ hi |>.symm] at count
  rw [sum_const, card_erase_of_mem hi, card_range,smul_eq_mul] at le
  refine ⟨i, by omega, ?_⟩
  intro a b hab hne
  have tight := (sum_eq_sum_iff_of_le rest).mp
  exact (tight (by rw [sum_const, card_erase_of_mem hi, card_range,smul_eq_mul]; omega)
    _ (mem_erase.mpr ⟨hne, all a b hab⟩)).symm

theorem quad {T : Rotation (cycleGraph 10)} (F : Faces T f) (size : (row F i).card = 4) :
    ∃ a b c d, cycleGraph 10 a b ∧ cycleGraph 10 b c ∧ cycleGraph 10 c d ∧ cycleGraph 10 d a ∧
      a ≠ c ∧ b ≠ d ∧ T.next b a = c ∧ T.next c b = d ∧ T.next d c = a ∧ T.next a d = b ∧
      row F i = {(a,b),(b,c),(c,d),(d,a)} := by
  have hn : 3 ≤ 10 := by decide
  have H := cycleRegular hn
  obtain ⟨⟨a,b⟩,hu⟩ := card_pos.mp (show 0 < (row F i).card by omega)
  let c := T.next b a
  let d := T.next c b
  let e := T.next d c
  let g := T.next e d
  have hv : (b,c) ∈ row F i := follow hn F hu
  have hw : (c,d) ∈ row F i := follow hn F hv
  have hx : (d,e) ∈ row F i := follow hn F hw
  have hy : (e,g) ∈ row F i := follow hn F hx
  have hab := ((mem_row hn F).mp hu).1
  have hbc := ((mem_row hn F).mp hv).1
  have hcd := ((mem_row hn F).mp hw).1
  have hde := ((mem_row hn F).mp hx).1
  have ab := distinct hn hab
  have bc := distinct hn hbc
  have cd := distinct hn hcd
  have ac : a ≠ c := (H.no_return (by decide) T (H.symm hab)).symm
  have bd : b ≠ d := (H.no_return (by decide) T (H.symm hbc)).symm
  have ce : c ≠ e := (H.no_return (by decide) T (H.symm hcd)).symm
  have inj {u v w z : Nat} (hu : cycleGraph 10 u v) (hw : cycleGraph 10 w z)
      (h : (v,T.next v u) = (z,T.next z w)) : (u,v) = (w,z) := by
    obtain ⟨eq,h'⟩ := Prod.mk.inj h
    subst z
    exact Prod.ext (T.injective (H.symm hu) (H.symm hw) h') rfl
  have diff : (a,b) ≠ (d,e) := by
    intro same
    have sub : {(a,b),(b,c),(c,d)} ⊆ row F i := by
      simp [insert_subset_iff,singleton_subset_iff,hu,hv,hw]
    obtain ⟨⟨x,y⟩,mem,out⟩ := exists_mem_notMem_of_card_lt_card
      (show ({(a,b),(b,c),(c,d)} : Finset _).card < (row F i).card by simp [ab,ac,bc,size])
    have cover : row F i = insert (x,y) {(a,b),(b,c),(c,d)} := by
      symm
      apply eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨mem,sub⟩)
      rw [card_insert_of_notMem out]
      simp [size,ab,ac,bc]
    have step := follow hn F mem
    have hxy := ((mem_row hn F).mp mem).1
    have yx := (distinct hn hxy).symm
    rw [cover] at step
    simp only [mem_insert,mem_singleton] at step out
    apply out
    rcases step with h|h|h|h
    · exact (yx (Prod.mk.inj h).1).elim
    · exact Or.inr (Or.inr (inj hxy hcd (h.trans same)))
    · exact Or.inl (inj hxy hab h)
    · exact Or.inr (Or.inl (inj hxy hbc h))
  have cover : row F i = {(a,b),(b,c),(c,d),(d,e)} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,singleton_subset_iff,hu,hv,hw,hx]
    · rw [card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; simp [ab,ac,diff])]
      simp [size,bc,bd,cd]
  rw [cover] at hy
  simp only [mem_insert,mem_singleton,Prod.mk.injEq] at hy
  have back : e = a ∧ g = b := by
    rcases hy with h|⟨he,hg⟩|h|h
    · exact h
    · exact (diff (inj hde hab (Prod.ext he hg)).symm).elim
    · exact (ce h.1.symm).elim
    · exact (distinct hn hde h.1.symm).elim
  refine ⟨a,b,c,d,hab,hbc,hcd,back.1 ▸ hde,ac,bd,rfl,rfl,back.1,?_,?_⟩
  · exact (congrArg (fun z => T.next z d) back.1.symm).trans back.2
  · rw [cover,back.1]

-- Record each chosen turn a → b → c as digit c+1 in position 10a+b.
-- Zero means the dart a → b still needs a face.
meta def put (m a b c : Nat) := m + (c+1) * 16^(10*a+b)
meta def atD (m a b : Nat) := m / 16^(10*a+b) % 16

theorem digit {m i j t : Nat} (empty : m / 16^i % 16 = 0) (ht : t < 16) :
    (m+t*16^i)/16^j%16 = if j = i then t else m/16^j%16 := by
  rcases lt_trichotomy j i with h|rfl|h
  · rw [ite_eq_right h.ne, ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self m,
      ← pow_succ]
    obtain ⟨d,hd⟩ := pow_dvd_pow (16 : Nat) (show j+1 ≤ i by omega)
    rw [hd, Nat.mul_left_comm t, Nat.add_mul_mod_self_left]
  · rw [ite_eq_left rfl,Nat.add_mul_div_right _ _ (by positivity)]
    omega
  · rw [ite_eq_right h.ne']
    obtain ⟨d,hd⟩ := pow_dvd_pow (16 : Nat) (show i+1 ≤ j by omega)
    rw [hd,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul m,pow_succ,
      ← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul m,
      Nat.add_mul_div_right _ _ (by positivity)]
    have same : (m / 16^i + t)/16 = (m / 16^i)/16 := by omega
    rw [same]

theorem lookup {m a b c u v : Nat} (hb : b < 10) (hc : c < 10) (hv : v < 10)
    (empty : atD m a b = 0) :
    atD (put m a b c) u v = if (u,v) = (a,b) then c+1 else atD m u v := by
  unfold atD put
  rw [digit empty (by omega : c+1 < 16)]
  simp only [Prod.mk.injEq]
  split_ifs <;> omega

abbrev A := cycleGraph 10
variable {T : Rotation A} {m a b c d : Nat}

def Matches (T : Rotation A) (m : Nat) :=
  ∀ {u v}, A u v → atD m u v ≠ 0 → atD m u v = T.next v u + 1

theorem Matches.add (h : Matches T m) (ab : A a b) (turn : T.next b a = c)
    (empty : atD m a b = 0) : Matches T (put m a b c) := by
  have bc : A b c := turn ▸ T.closed _ _ (cycleGraph_symm ab)
  intro x y xy
  rw [lookup ab.2.1 bc.2.1 xy.2.1 empty]
  split
  · rename_i e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    simp [turn]
  · exact h xy

-- Recorded turns must agree with the rotation and consist of whole faces.
-- Every unrecorded dart must belong to a triangle.
structure Partial (T : Rotation A) (m : Nat) : Prop where
  matchesTurns : Matches T m
  whole : ∀ {u v}, A u v → atD m u v ≠ 0 → atD m v (T.next v u) ≠ 0
  remaining : ∀ {u v}, A u v → atD m u v = 0 →
    let w := T.next v u
    T.next w v = u ∧ T.next u w = v

meta def takeTri (m a b c : Nat) := put (put (put m a b c) b c a) c a b
meta def takeQuad (a b c d : Nat) := put (put (put (put 0 a b c) b c d) c d a) d a b

theorem freeTriangle (s : Partial T m) (ab : A a b) (emp : atD m a b = 0) :
    let c := T.next b a
    A b c ∧ A c a ∧ atD m b c = 0 ∧ atD m c a = 0 ∧ T.next c b = a ∧ T.next a c = b := by
  let c := T.next b a
  have bc : A b c := T.closed _ _ (cycleGraph_symm ab)
  obtain ⟨ec,ea⟩ := s.remaining ab emp
  have ca : A c a := ec ▸ T.closed _ _ (cycleGraph_symm bc)
  have emp' : atD m c a = 0 := by
    by_contra ne
    have nz := s.whole ca ne
    rw [ea] at nz
    exact nz emp
  have emp'' : atD m b c = 0 := by
    by_contra ne
    have nz := s.whole bc ne
    rw [ec] at nz
    exact nz emp'
  exact ⟨bc,ca,emp'',emp',ec,ea⟩

theorem extend (s : Partial T m) (ab : A a b) (emp : atD m a b = 0) :
    Partial T (takeTri m a b (T.next b a)) := by
  let c := T.next b a
  have turns : A b c ∧ A c a ∧ atD m b c = 0 ∧ atD m c a = 0 ∧
      T.next c b = a ∧ T.next a c = b := freeTriangle s ab emp
  obtain ⟨bc,ca,emp'',emp',ec,ea⟩ := turns
  have aba := distinct (by decide) ab
  have bcb := distinct (by decide) bc
  have cac := distinct (by decide) ca
  have h₁ : atD (put m a b c) b c = 0 := by
    rw [lookup bc.1 ca.1 ca.1 emp,ite_eq_right (by simp [aba.symm]),emp'']
  have h₂ : atD (put (put m a b c) b c a) c a = 0 := by
    rw [lookup ca.1 ab.1 ab.1 h₁,ite_eq_right (by simp [bcb.symm]),
        lookup bc.1 ca.1 ab.1 emp,ite_eq_right (by simp [cac]),emp']
  have used {u v} (uv : A u v) : atD (takeTri m a b c) u v ≠ 0 ↔
      (u,v) = (c,a) ∨ (u,v) = (b,c) ∨ (u,v) = (a,b) ∨ atD m u v ≠ 0 := by
    unfold takeTri
    rw [lookup ab.1 bc.1 uv.2.1 h₂,lookup ca.1 ab.1 uv.2.1 h₁,lookup bc.1 ca.1 uv.2.1 emp]
    split_ifs <;> simp_all only [ne_eq, Nat.succ_ne_zero,not_false_eq_true,
      true_or,false_or,or_true]
  refine ⟨Matches.add (Matches.add (Matches.add s.matchesTurns ab rfl emp) bc ec h₁) ca ea h₂, ?_, ?_⟩
  · intro u v uv nz
    apply (used (T.closed _ _ (cycleGraph_symm uv))).mpr
    rcases (used uv).mp nz with h|h|h|h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact Or.inr (Or.inr (Or.inl (Prod.ext rfl ea)))
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact Or.inl (Prod.ext rfl ec)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (s.whole uv h)))
  · intro u v uv zero
    apply s.remaining uv
    by_contra nz
    exact (used uv).mpr (Or.inr (Or.inr (Or.inr nz))) zero

-- Before adding the turn a → b → c, follow known successors from c.
-- Returning to a in five or fewer steps would close a short cycle at b.
meta def openPath (m b a : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | k+1, c =>
    let d := atD m c b
    d == 0 || (d != a+1 && openPath m b a k (d-1))

theorem path (h : Matches T m) (ab : A a b) (ec : T.next b a = c) :
    openPath m b a 5 c := by
  suffices ∀ k j : Nat, j + k = 6 →
      openPath m b a k ((T.next b)^[j] a) by
    rw [← ec]
    exact this 5 1 rfl
  intro k
  induction k with
  | zero => intro j _; rfl
  | succ k ih =>
    intro j hj
    have adj (t : Nat) : A b ((T.next b)^[t] a) := by
      induction t with
      | zero => exact cycleGraph_symm ab
      | succ t ht => rw [Function.iterate_succ_apply']; exact T.closed _ _ ht
    have ne := noShort (by decide) T (cycleGraph_symm ab) (Nat.succ_pos j) (by omega)
    rw [Function.iterate_succ_apply'] at ne
    rw [openPath]
    by_cases hz : atD m ((T.next b)^[j] a) b = 0
    · simp [hz]
    · have later := ih (j+1) (by omega)
      rw [Function.iterate_succ_apply'] at later
      simp [h (cycleGraph_symm (adj j)) hz,ne,later]

meta def admissible (m a b c : Nat) :=
  2 ≤ (10+c-b)%10 && (10+c-b)%10 ≤ 8 &&
  2 ≤ (10+a-c)%10 && (10+a-c)%10 ≤ 8 &&
  atD m b c == 0 && atD m c a == 0 &&
  openPath m b a 5 c && openPath m c b 5 a && openPath m a c 5 b

meta def branches (m a b : Nat) := (List.range 10).filter (admissible m a b)

theorem branch (s : Partial T m) (ab : A a b) (emp : atD m a b = 0) :
    T.next b a ∈ branches m a b := by
  let c := T.next b a
  obtain ⟨bc,ca,emp'',emp',ec,ea⟩ := freeTriangle s ab emp
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr ca.1, ?_⟩
  simp only [admissible, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨bc.2.2.1,bc.2.2.2⟩,ca.2.2.1⟩,ca.2.2.2⟩,emp''⟩,emp'⟩,
    path s.matchesTurns ab rfl⟩,path s.matchesTurns bc ec⟩,path s.matchesTurns ca ea⟩

-- Each two-digit hint picks the next uncovered dart. For a refutation
-- every admissible third vertex must itself lead to a refutation.
meta def dfs : Nat → Nat → Nat → Option Nat
  | 0,_,_ => none
  | k+1,m,x => do
    let a := x / 10 % 10
    let b := x % 10
    guard (2 ≤ (10+b-a)%10 && (10+b-a)%10 ≤ 8 && atD m a b == 0)
    (branches m a b).foldlM (fun i c => dfs k (takeTri m a b c) i) (x/100)

theorem failFold {step : Nat → Nat → Option Nat} {L : List Nat}
    (mem : c ∈ L) (bad : ∀ j, step j c = none) (x : Nat) :
    L.foldlM step x = none := by
  induction L generalizing x with
  | nil => simp at mem
  | cons y ys ih =>
    rw [List.foldlM_cons]
    rcases List.mem_cons.mp mem with rfl|h
    · simp [bad]
    · cases step x y <;> simp [ih h]

-- Any compatible rotation supplies a surviving branch at every split.
theorem sound (k : Nat) (s : Partial T m) (x : Nat) : dfs k m x = none := by
  induction k generalizing m x with
  | zero => rfl
  | succ k ih =>
    let a := x / 10 % 10
    let b := x % 10
    rw [dfs]
    by_cases h : 2 ≤ (10+b-a)%10 && (10+b-a)%10 ≤ 8 && atD m a b == 0
    · have guard' := h
      simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
      have ab : A a b := ⟨Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),h.1⟩
      have fail := failFold (step := fun i c => dfs k (takeTri m a b c) i)
        (branch s ab h.2) (ih (extend s ab h.2)) (x/100)
      unfold a b at guard'
      simp only [guard,ite_eq_left guard']
      exact fail
    · unfold a b at h
      simp only [guard,ite_eq_right h]
      rfl

theorem initial (ab : A a b) (bc : A b c) (cd : A c d) (da : A d a)
    (ac : a ≠ c) (bd : b ≠ d) (tc : T.next b a = c) (td : T.next c b = d)
    (ta : T.next d c = a) (tb : T.next a d = b)
    (rest : ∀ u v, A u v → (u,v) ∉ ({(a,b),(b,c),(c,d),(d,a)} : Finset _) →
      let w := T.next v u
      T.next w v = u ∧ T.next u w = v) :
    Partial T (takeQuad a b c d) := by
  have zero : Matches T 0 := by intro u v _; simp [atD]
  have h₀ : atD 0 a b = 0 := by simp [atD]
  have h₁ : atD (put 0 a b c) b c = 0 := by
    rw [lookup bc.1 cd.1 cd.1 h₀]
    simp [atD,(distinct (by decide) ab).symm]
  have h₂ : atD (put (put 0 a b c) b c d) c d = 0 := by
    rw [lookup cd.1 da.1 da.1 h₁,lookup bc.1 cd.1 da.1 h₀]
    simp [atD,(distinct (by decide) bc).symm,ac.symm]
  have h₃ : atD (put (put (put 0 a b c) b c d) c d a) d a = 0 := by
    rw [lookup da.1 ab.1 ab.1 h₂,lookup cd.1 da.1 ab.1 h₁,lookup bc.1 cd.1 ab.1 h₀]
    simp [atD,(distinct (by decide) cd).symm,bd.symm,distinct (by decide) da]
  have used {u v} (uv : A u v) : atD (takeQuad a b c d) u v ≠ 0 ↔
      (u,v) ∈ ({(a,b),(b,c),(c,d),(d,a)} : Finset _) := by
    unfold takeQuad
    rw [lookup ab.1 bc.1 uv.2.1 h₃,lookup da.1 ab.1 uv.2.1 h₂,lookup cd.1 da.1 uv.2.1 h₁,
        lookup bc.1 cd.1 uv.2.1 h₀]
    simp only [mem_insert,mem_singleton]
    split_ifs <;> simp_all only [ne_eq,Nat.succ_ne_zero,not_false_eq_true,
      or_true,or_false,atD,Nat.zero_div,Nat.zero_mod,not_true_eq_false]
  refine ⟨Matches.add (Matches.add (Matches.add (Matches.add zero ab tc h₀) bc td h₁)
    cd ta h₂) da tb h₃, ?_, ?_⟩
  · intro u v uv nz
    apply (used (T.closed _ _ (cycleGraph_symm uv))).mpr
    have mem := (used uv).mp nz
    simp only [mem_insert,mem_singleton,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [ta,tb,tc,td]
  · exact fun {u v} uv hu => rest u v uv (fun h => (used uv).mpr h hu)

-- Translate the first vertex of the quadrilateral to zero.
def shift (k u : Nat) := (k+u)%10

theorem unshift (hk : a < 10) (hu : b < 10) : shift (10-a) (shift a b) = b := by
  unfold shift
  omega

theorem unshift' (hk : a < 10) (hu : b < 10) : shift a (shift (10-a) b) = b := by
  unfold shift
  omega

theorem shiftAdj (k : Nat) (ab : A a b) : A (shift k a) (shift k b) := by
  unfold A cycleGraph at *
  dsimp [shift]
  omega

def translate (T : Rotation A) (ha : a < 10) : Rotation A where
  next v u := shift (10-a) (T.next (shift a v) (shift a u))
  closed := by
    intro v u h
    simpa [unshift ha h.1] using shiftAdj (10-a) (T.closed _ _ (shiftAdj a h))
  cyclic := by
    intro v u w h h'
    obtain ⟨k,hk⟩ := T.cyclic _ _ _ (shiftAdj a h) (shiftAdj a h')
    have aux (j : Nat) :
        (fun y => shift (10-a) (T.next (shift a v) (shift a y)))^[j] u =
          shift (10-a) ((T.next (shift a v))^[j] (shift a u)) := by
      have bounded (l : Nat) : A (shift a v) ((T.next (shift a v))^[l] (shift a u)) := by
        induction l with
        | zero => exact shiftAdj a h
        | succ l ih => rw [Function.iterate_succ_apply']; exact T.closed _ _ ih
      induction j with
      | zero => exact (unshift ha h.2.1).symm
      | succ j ih =>
        simp only [Function.iterate_succ_apply',ih,unshift' ha (bounded j).2.1]
    refine ⟨k,?_⟩
    rw [aux,hk,unshift ha h'.2.1]

theorem translateTurn (ha : a < 10) (bc : A b c) (td : T.next c b = d) :
    (translate T ha).next (shift (10-a) c) (shift (10-a) b) = shift (10-a) d := by
  simp [translate,unshift' ha bc.1,unshift' ha bc.2.1,td]

theorem normalized (F : Faces T f) (hf : 23 ≤ f) :
    ∃ (U : Rotation A) (b c d : Nat), A 0 b ∧ A b c ∧ A c d ∧ A d 0 ∧ 0 ≠ c ∧ b ≠ d ∧
      Partial U (takeQuad 0 b c d) := by
  obtain ⟨i,size,others⟩ := sizes F hf
  obtain ⟨a,b,c,d,ab,bc,cd,da,ac,bd,tc,td,ta,tb,cover⟩ := quad F size
  let s := shift (10-a)
  have sa : s a = 0 := by simp [s,shift,Nat.sub_add_cancel (Nat.le_of_lt ab.1)]
  have eq {u v} (hu : u < 10) (hv : v < 10) (e : s u = s v) : u = v :=
    (unshift' ab.1 hu).symm.trans ((congrArg (shift a) e).trans (unshift' ab.1 hv))
  have sac : s a ≠ s c := fun h => ac (eq ab.1 cd.1 h)
  have sbd : s b ≠ s d := fun h => bd (eq bc.1 da.1 h)
  refine ⟨translate T ab.1,s b,s c,s d,?_⟩
  rw [← sa]
  refine ⟨shiftAdj _ ab,shiftAdj _ bc,shiftAdj _ cd,shiftAdj _ da,sac,sbd,?_⟩
  refine initial (shiftAdj _ ab) (shiftAdj _ bc) (shiftAdj _ cd) (shiftAdj _ da) sac sbd
    (translateTurn ab.1 ab tc) (translateTurn ab.1 bc td) (translateTurn ab.1 cd ta)
    (translateTurn ab.1 da tb) ?_
  intro u v uv out
  have UV := shiftAdj a uv
  have ne : F.label (shift a u) (shift a v) ≠ i := by
    intro h
    have mem := (mem_row (by decide) F).mpr ⟨UV,h⟩
    rw [cover] at mem
    apply out
    have push {x y : Nat} (h : (shift a u,shift a v) = (x,y)) : (u,v) = (s x,s y) := by
      rw [← unshift ab.1 uv.1,← unshift ab.1 uv.2.1]
      exact congrArg (fun p : Nat × Nat => (s p.1,s p.2)) h
    simp only [mem_insert,mem_singleton] at mem ⊢
    exact mem.imp push (Or.imp push (Or.imp push push))
  let w := T.next (shift a v) (shift a u)
  have VW : A (shift a v) w := T.closed _ _ (cycleGraph_symm UV)
  obtain ⟨e₁,e₂⟩ := triangle (by decide) F ((mem_row (by decide) F).mpr ⟨UV,rfl⟩)
    (others _ _ UV ne)
  change shift (10-a) (T.next (shift a (shift (10-a) w)) (shift a v)) = u ∧
    shift (10-a) (T.next (shift a u) (shift a (shift (10-a) w))) = v
  rw [unshift' ab.1 VW.2.1,e₁,e₂,unshift ab.1 uv.1,unshift ab.1 uv.2.1]
  exact ⟨rfl,rfl⟩

-- Enumerate the possible oriented quadrilaterals (0,b,c,d) by the
-- three-digit number bcd. Each receives a separate search certificate.
meta def adjacent (a b : Nat) := 2 ≤ (10+b-a)%10 && (10+b-a)%10 ≤ 8

meta def quads := (List.range 1000).filter fun q =>
  let b := q/100
  let c := q/10%10
  let d := q%10
  adjacent 0 b && adjacent b c && adjacent c d && adjacent d 0 && c != 0 && d != b

meta def start (q : Nat) := takeQuad 0 (q/100) (q/10%10) (q%10)

def impossible (q : Nat) := ∃ x, (dfs 22 (start q) x).isSome = true

set_option maxRecDepth 8192 in
theorem excludes (ok : ∀ q ∈ quads, impossible q) (ab : A 0 b) (bc : A b c)
    (cd : A c d) (da : A d 0) (ac : 0 ≠ c) (bd : b ≠ d) :
    ¬ Partial T (takeQuad 0 b c d) := by
  intro s
  let q := 100*b + 10*c + d
  have hb := bc.1
  have hc := cd.1
  have hd := da.1
  have qb : q/100 = b := by unfold q; omega
  have qc : q/10%10 = c := by unfold q; omega
  have qd : q%10 = d := by unfold q; omega
  have mem : q ∈ quads := by
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (by unfold q; omega), ?_⟩
    simp only [qb,qc,qd,adjacent,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne]
    exact ⟨⟨⟨⟨⟨ab.2.2,bc.2.2⟩,cd.2.2⟩,da.2.2⟩,ac.symm⟩,bd.symm⟩
  obtain ⟨x,done⟩ := ok q mem
  simp only [start,qb,qc,qd,sound 22 s,Option.isSome_none] at done
  contradiction

-- The heuristic only suggests a dart. The kernel checks every branch.
meta def chooseDart (m : Nat) : Nat := Id.run do
  let mut best := 0
  let mut n := 20
  for d in List.range 100 do
    let a := d/10
    let b := d%10
    if adjacent a b && atD m a b == 0 then
      let size := (branches m a b).length
      if size < n then
        n := size
        best := d
        if n == 0 then return best
  return best

-- Pack the suggested darts in depth-first order, two digits per dart.
meta def hints : Nat → Nat → Nat → Nat
  | 0,_,_ => 0
  | k+1,m,x =>
    let d := chooseDart m
    let a := d/10
    let b := d%10
    d + 100 * (branches m a b).foldr (fun c y => hints k (takeTri m a b c) y) x

open Lean Elab Tactic

elab "quadList" : term => return toExpr quads

elab "check_search" : tactic => withMainContext do
  let some q := (← getMainTarget).getAppArgs[0]!.nat? | throwError "Expected a quadrilateral"
  let x := Syntax.mkNumLit (toString (hints 22 (start q) 0))
  evalTactic (← `(tactic| exact ⟨$x, by decide +kernel⟩))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem verified : ∀ q ∈ quads, impossible q := by
  rw [show quads = quadList by decide +kernel]
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
  repeat' apply And.intro
  all_goals check_search

public theorem ten (R : Rotation (cycleGraph 10)) (f : Nat) (F : Faces R f) : f ≤ 22 := by
  by_contra! hf
  obtain ⟨T,b,c,d,ab,bc,cd,da,ac,bd,s⟩ := normalized F hf
  exact excludes verified ab bc cd da ac bd s

end Exceptional
end Genus
