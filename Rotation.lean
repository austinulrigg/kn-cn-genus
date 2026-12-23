module

public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Pairing

/-! ## Rotation systems and genus -/

@[expose] public section
namespace Genus

abbrev Graph := Nat → Nat → Prop

/-- Adjacency after deleting the cycle 0,1,...,n-1,0. -/
def cycleGraph (n : Nat) : Graph := fun u v =>
  u < n ∧ v < n ∧ 2 ≤ (n+v-u)%n ∧ (n+v-u)%n ≤ n-2

/-- At v, next v u follows u in the cyclic order of the neighbors of v. -/
structure Rotation (A : Graph) where
  next : Nat → Nat → Nat
  closed : ∀ v u, A v u → A v (next v u)
  cyclic : ∀ v u w, A v u → A v w → ∃ k : Nat, (next v)^[k] u = w

/-- A lower bound on the number of facial walks. Each label is constant
on a walk, and each of the first f labels occurs on some dart. -/
structure Faces {A : Graph} (R : Rotation A) (f : Nat) where
  label : Nat → Nat → Nat
  step : ∀ u v, A u v → label u v = label v (R.next v u)
  onto : ∀ i, i < f → ∃ u v, A u v ∧ label u v = i

/-- Euler's inequality for an (n-3)-regular graph. For n ≥ 5 these
graphs are connected. At n = 4 there are two isolated edges and
at n = 3 the empty graph imposes no restriction on the genus. -/
def Embeds (n : Nat) (A : Graph) (g : Nat) : Prop :=
  ∃ f : Nat, (if n = 4 then 4 else 2) + n*(n-3)/2 ≤ n + 2*g + f ∧
    ∃ R : Rotation A, Nonempty (Faces R f)

/-- Add eleven before integer division to round the Euler bound up. -/
def lower (n : Nat) : Nat := (n*n+23-9*n)/12

def answer (n : Nat) : Nat := lower n + if n = 7 ∨ n = 10 then 1 else 0

def HasGenus (n : Nat) (A : Graph) (g : Nat) : Prop :=
  Embeds n A g ∧ ∀ k, Embeds n A k → g ≤ k

end Genus
end

/-! ## The Euler lower bound -/

@[expose] public section
namespace Genus

structure Regular (n : Nat) (A : Graph) : Prop where
  symm : ∀ {u v}, A u v → A v u
  bound : ∀ {u v}, A u v → u < n
  loopless : ∀ u, ¬ A u u
  degree : ∀ u, u < n → Set.ncard {v | A u v} = n-3

variable {n g f : Nat} {A B : Graph}
open Finset
noncomputable def darts (n : Nat) (A : Graph) : Finset (Nat × Nat) := by
  classical
  exact (range n ×ˢ range n).filter fun (x,y) => A x y
def fiber {R : Rotation A} (F : Faces R f) (i : Nat) (D : Finset (Nat × Nat)) :=
  D.filter fun (x,y) => F.label x y = i

theorem relabel (e : Equiv.Perm Nat) (h : ∀ x y, A x y ↔ B (e x) (e y))
    (he : Embeds n A g) : Embeds n B g := by
  obtain ⟨f, hf, R, ⟨F⟩⟩ := he
  have back (u v : Nat) : B u v ↔ A (e.symm u) (e.symm v) := by simp [h]
  let T : Rotation B := {
    next := fun v u => e (R.next (e.symm v) (e.symm u))
    closed := by
      intro v u hu
      simpa using (h _ _).mp (R.closed _ _ ((back _ _).mp hu))
    cyclic := by
      intro v u w hu hw
      obtain ⟨k, hk⟩ := R.cyclic _ _ _ ((back _ _).mp hu) ((back _ _).mp hw)
      refine ⟨k, ?_⟩
      suffices ∀ i : Nat, (fun x => e (R.next (e.symm v) (e.symm x)))^[i] u =
          e ((R.next (e.symm v))^[i] (e.symm u)) by rw [this, hk]; simp
      intro i
      induction i with
      | zero => simp
      | succ i ih => simp only [Function.iterate_succ_apply', ih, Equiv.symm_apply_apply] }
  refine ⟨f,hf,T,⟨⟨fun u v => F.label (e.symm u) (e.symm v), ?_, ?_⟩⟩⟩
  · intro u v huv
    simpa [T] using F.step _ _ ((back _ _).mp huv)
  · intro i hi
    obtain ⟨u,v,huv,heq⟩ := F.onto i hi
    exact ⟨e u,e v,(h _ _).mp huv, by simpa⟩

theorem Regular.relabel (H : Regular n A) (e : Equiv.Perm Nat)
    (en : ∀ x, x < n ↔ e x < n) (h : ∀ x y, A x y ↔ B (e x) (e y)) : Regular n B := by
  constructor
  · intro u v
    obtain ⟨x,rfl⟩ := e.surjective u
    obtain ⟨y,rfl⟩ := e.surjective v
    exact fun a => (h _ _).mp (H.symm ((h _ _).mpr a))
  · intro u v
    obtain ⟨x,rfl⟩ := e.surjective u
    obtain ⟨y,rfl⟩ := e.surjective v
    exact fun a => (en _).mp (H.bound ((h _ _).mpr a))
  · intro u
    obtain ⟨x,rfl⟩ := e.surjective u
    exact fun a => H.loopless x ((h x x).mpr a)
  · intro u hu
    obtain ⟨x,rfl⟩ := e.surjective u
    have : {v | B (e x) v} = e '' {v | A x v} := by
      ext v
      obtain ⟨y,rfl⟩ := e.surjective v
      simp [h]
    rw [this, Set.ncard_image_of_injective _ e.injective, H.degree x ((en _).mpr hu)]

theorem cycle_mod {u v : Nat} (hu : u < n) (hv : v < n) :
    (n+v-u)%n = if u ≤ v then v-u else n+v-u := by
  split
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · exact Nat.mod_eq_of_lt (by omega)

theorem cycleGraph_symm {u v : Nat} (a : cycleGraph n u v) : cycleGraph n v u := by
  obtain ⟨hu,hv,h⟩ := a
  refine ⟨hv,hu,?_⟩
  rw [cycle_mod hu hv] at h
  rw [cycle_mod hv hu]
  split_ifs at * <;> omega

theorem cycleRegular (hn : 3 ≤ n) : Regular n (cycleGraph n) := by
  refine ⟨fun h => cycleGraph_symm h, fun h => h.1, ?_, ?_⟩
  · rintro u ⟨hu,_,h,_⟩
    rw [cycle_mod hu hu, ite_eq_left le_rfl] at h
    omega
  · intro u hu
    rw [← card_range (n-3), ← Set.ncard_coe_finset]
    apply Set.ncard_congr (fun v _ => (n+v-u)%n-2)
    · rintro v ⟨_,hv,h⟩
      exact mem_range.mpr (by omega)
    · rintro v w ⟨_,hv,hv'⟩ ⟨_,hw,hw'⟩ he
      rw [cycle_mod hu hv, cycle_mod hu hw] at he
      rw [cycle_mod hu hv] at hv'
      rw [cycle_mod hu hw] at hw'
      split_ifs at * <;> omega
    · intro b hb
      have hb' := mem_range.mp hb
      let v := if u+b+2 < n then u+b+2 else u+b+2-n
      have hv : v < n := by unfold v; split <;> omega
      have he : (n+v-u)%n = b+2 := by
        rw [cycle_mod hu hv]
        unfold v
        split_ifs <;> omega
      exact ⟨v, ⟨hu,hv,by omega,by omega⟩, by omega⟩

theorem Regular.mem_darts (H : Regular n A) {u v : Nat} : (u,v) ∈ darts n A ↔ A u v := by
  classical
  simp only [darts, mem_filter, mem_product, mem_range]
  exact ⟨And.right, fun h => ⟨⟨H.bound h, H.bound (H.symm h)⟩,h⟩⟩

theorem Regular.card_darts (H : Regular n A) : (darts n A).card = n*(n-3) := by
  classical
  have he := sum_card_fiberwise_eq_card_filter (darts n A) (range n) Prod.fst
  rw [filter_true_of_mem (fun p hp => mem_range.mpr (H.bound (H.mem_darts.mp hp)))] at he
  rw [← he]
  have terms (u : Nat) (hu : u ∈ range n) :
      (filter (fun p => p.1 = u) (darts n A)).card = n-3 := by
    rw [← H.degree u (mem_range.mp hu), ← Set.ncard_coe_finset]
    apply Set.ncard_congr (fun p _ => p.2)
    · rintro ⟨x,y⟩ hx
      obtain ⟨h,eq⟩ := mem_filter.mp hx
      change x = u at eq
      subst x
      exact H.mem_darts.mp h
    · intro p q hp hq heq
      exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) heq
    · intro v hv
      exact ⟨(u,v),mem_filter.mpr ⟨H.mem_darts.mpr hv,rfl⟩,rfl⟩
  rw [sum_congr rfl terms]
  simp

theorem Regular.no_return (H : Regular n A) (hn : 5 ≤ n) (R : Rotation A)
    {v u : Nat} (a : A v u) : R.next v u ≠ u := by
  intro he
  have sub : {w | A v w} ⊆ ({u} : Set Nat) := by
    intro w hw
    obtain ⟨k,hk⟩ := R.cyclic v u w a hw
    exact hk.symm.trans (Function.iterate_fixed he k)
  have h := Set.ncard_le_ncard sub
  rw [H.degree v (H.bound a), Set.ncard_singleton] at h
  omega

theorem Regular.fiber_bound (H : Regular n A) (hn : 5 ≤ n)
    {R : Rotation A} (F : Faces R f) {i : Nat} (hi : i < f) :
    3 ≤ (fiber F i (darts n A)).card := by
  obtain ⟨u,v,huv,hu⟩ := F.onto i hi
  let w := R.next v u
  let x := R.next w v
  have hvw : A v w := R.closed _ _ (H.symm huv)
  have hwx : A w x := R.closed _ _ (H.symm hvw)
  have hv : F.label v w = i := (F.step u v huv).symm.trans hu
  have hw : F.label w x = i := (F.step v w hvw).symm.trans hv
  have h₁ : u ≠ v := fun e => H.loopless v (e ▸ huv)
  have h₂ : v ≠ w := fun e => H.loopless w (e ▸ hvw)
  have h₃ : u ≠ w := (H.no_return hn R (H.symm huv)).symm
  have sub : {(u,v),(v,w),(w,x)} ⊆ fiber F i (darts n A) := by
    simp only [insert_subset_iff, singleton_subset_iff, fiber, mem_filter, H.mem_darts]
    exact ⟨⟨huv,hu⟩,⟨hvw,hv⟩,hwx,hw⟩
  have h := card_le_card sub
  simpa [h₁,h₂,h₃] using h

theorem Regular.euler (H : Regular n A) (hn : 5 ≤ n) (E : Embeds n A g) : lower n ≤ g := by
  obtain ⟨f,hf,R,⟨F⟩⟩ := E
  have h : 3*f ≤ n*(n-3) := by
    have count := sum_le_sum (s := range f)
      (fun i hi => H.fiber_bound hn F (mem_range.mp hi))
    simp only [fiber, sum_const, card_range] at count
    rw [sum_card_fiberwise_eq_card_filter (darts n A) (range f)
        (fun p => F.label p.1 p.2)] at count
    rw [← H.card_darts]
    rw [Nat.mul_comm 3]
    exact count.trans (card_filter_le _ _)
  have he : n*(n-3)+3*n = n*n := by
    rw [Nat.mul_comm 3, ← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  have even : n*(n-3)%2 = 0 := by
    rw [Nat.mul_mod]
    have h' : (n-3)%2 = 1-n%2 := by omega
    rcases Nat.mod_two_eq_zero_or_one n with hn'|hn' <;> rw [h',hn']
  simp only [show n ≠ 4 by omega, ↓reduceIte] at hf
  unfold lower
  omega

theorem Rotation.injective (R : Rotation A) {v a b : Nat}
    (ha : A v a) (hb : A v b) (eq : R.next v a = R.next v b) : a = b := by
  obtain ⟨k,hk⟩ := R.cyclic v a b ha hb
  obtain ⟨l,hl⟩ := R.cyclic v b a hb ha
  cases k with
  | zero => exact hk
  | succ k =>
    have hb' : (R.next v)^[k+1] b = b := by
      rw [Function.iterate_succ_apply, ← eq, ← Function.iterate_succ_apply, hk]
    calc
      a = (R.next v)^[l] ((R.next v)^[k+1] b) := by rw [hb',hl]
      _ = (R.next v)^[k+1] ((R.next v)^[l] b) := by
        rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
      _ = b := by rw [hl,hk]

-- Merge any two colors losing at most one occupied color.
def merge (a b i : Nat) : Nat :=
  if i = max a b then min a b else if i < max a b then i else i-1

theorem merge_same (a b : Nat) : merge a b a = merge a b b := by
  unfold merge
  split_ifs <;> omega

theorem merge_hit {i f : Nat} (a b : Nat) (hi : i < f-1) :
    ∃ j, j < f ∧ merge a b j = i := by
  by_cases h : i < max a b
  · exact ⟨i, by omega, by unfold merge; split_ifs <;> omega⟩
  · exact ⟨i+1, by omega, by unfold merge; split_ifs <;> omega⟩

end Genus
end

/-! ## Triangulations -/

@[expose] public section
namespace Genus

abbrev Triangles := Nat → Nat → Nat → Prop

/-- T u v w is an oriented face. The last condition says that any set
of neighbors closed under the local rotation contains all or none. -/
structure Tri (A : Graph) (T : Triangles) : Prop where
  symm : ∀ {u v}, A u v → A v u
  loopless : ∀ u, ¬ A u u
  edge : ∀ {u v}, A u v ↔ ∃ w, T u v w
  turn : ∀ {u v w}, T u v w → T v w u
  unique : ∀ {u v w z}, T u v w → T u v z → w = z
  cyclic : ∀ (v : Nat) (P : Nat → Prop), (∀ u w, T u v w → P u → P w) →
    ∀ u w, A v u → A v w → P u → P w

def pair (a b u v : Nat) : Prop := (u = a ∧ v = b) ∨ (u = b ∧ v = a)

def flipGraph (A : Graph) (a b c d : Nat) : Graph :=
  fun u v => A u v ∧ ¬ pair a b u v ∨ pair c d u v

def triangle (a b c u v w : Nat) : Prop :=
  (u = a ∧ v = b ∧ w = c) ∨ (u = b ∧ v = c ∧ w = a) ∨ (u = c ∧ v = a ∧ w = b)

def flipFaces (T : Triangles) (a b c d : Nat) : Triangles :=
  fun u v w => (T u v w ∧ ¬triangle a b c u v w ∧ ¬triangle b a d u v w) ∨
    triangle b c d u v w ∨ triangle a d c u v w

def insertGraph (A : Graph) (a b c x : Nat) : Graph :=
  fun u v => A u v ∨ pair a x u v ∨ pair b x u v ∨ pair c x u v

def insertFaces (T : Triangles) (a b c x : Nat) : Triangles :=
  fun u v w => (T u v w ∧ ¬triangle a b c u v w) ∨
    triangle a b x u v w ∨ triangle b c x u v w ∨ triangle c a x u v w
end Genus
end

/-! ## Counting triangles -/

@[expose] public section
namespace Genus
open Finset

variable {A B : Graph} {T : Triangles} {n : Nat}

/-- Read the rotation at each vertex from the oriented triangles. -/
noncomputable def Tri.rotation (H : Tri A T) : Rotation A := by
  classical
  let r := fun v u => if h : A u v then (H.edge.mp h).choose else 0
  have spec {u v : Nat} (a : A u v) : T u v (r v u) := by
    unfold r
    rw [dite_eq_left a]
    exact (H.edge.mp a).choose_spec
  refine ⟨r, fun v u hu => H.edge.mpr ⟨_,H.turn (spec (H.symm hu))⟩, ?_⟩
  intro v u w hu hw
  apply H.cyclic v (fun y => ∃ k : Nat, (r v)^[k] u = y) _ u w hu hw ⟨0,rfl⟩
  rintro a b hab ⟨k,rfl⟩
  exact ⟨k+1, (Function.iterate_succ_apply' ..).trans
    (H.unique (spec (H.edge.mpr ⟨_,hab⟩)) hab)⟩

theorem Tri.rotation_face (H : Tri A T) {u v : Nat} (a : A u v) :
    T u v (H.rotation.next v u) := by
  simp only [Tri.rotation, dite_eq_left a]
  exact (H.edge.mp a).choose_spec

-- Label each triangle by its least encoded dart.
theorem Tri.count (H : Tri A T) (n : Nat) :
    ∃ f, (darts n A).card ≤ 3*f ∧ Nonempty (Faces H.rotation f) := by
  classical
  let r := H.rotation.next
  let code := fun (d : Nat × Nat) =>
    min (Nat.pair d.1 d.2) (min (Nat.pair d.2 (r d.2 d.1)) (Nat.pair (r d.2 d.1) d.1))
  have third {u v w} (h : T u v w) : r v u = w :=
    H.unique (H.rotation_face (H.edge.mpr ⟨_,h⟩)) h
  let D := darts n A
  let L := D.image code
  let num (i : Nat) := if hi : i ∈ L then (L.equivFin ⟨i,hi⟩).val else 0
  refine ⟨L.card, ?_, ⟨⟨fun u v => num (code (u,v)), ?_, ?_⟩⟩⟩
  · have bound (i : Nat) (_ : i ∈ L) : (D.filter (fun d => code d = i)).card ≤ 3 := by
      let step (p : Nat × Nat) := (p.2, r p.2 p.1)
      let d := Nat.unpair i
      have sub : D.filter (fun p => code p = i) ⊆ {d,step d,step (step d)} := by
        rintro ⟨u,v⟩ h
        obtain ⟨hd,hi⟩ := mem_filter.mp h
        have huv : A u v := (mem_filter.mp hd).2
        let w := r v u
        have face : T u v w := H.rotation_face huv
        have hv := third (H.turn face)
        have hw := third (H.turn (H.turn face))
        have cases : i = Nat.pair u v ∨ i = Nat.pair v w ∨ i = Nat.pair w u := by
          change min (Nat.pair u v) (min (Nat.pair v w) (Nat.pair w u)) = i at hi
          omega
        simp only [mem_insert, mem_singleton]
        rcases cases with h|h|h
        · left; simp [d,h]
        · right; right; simp [d,h,step,hv,hw]
        · right; left; simp [d,h,step,hw]
      apply (card_le_card sub).trans
      have h₁ := card_insert_le d {step d,step (step d)}
      have h₂ := card_insert_le (step d) {step (step d)}
      rw [card_singleton] at h₂
      omega
    have h := sum_le_card_nsmul L (fun i => (D.filter fun p => code p = i).card) 3 bound
    rw [sum_card_fiberwise_eq_card_filter D L code, filter_true_of_mem (fun p hp =>
      mem_image_of_mem code hp)] at h
    rw [Nat.mul_comm]
    exact h
  · intro u v huv
    have h := third (H.turn (H.rotation_face huv))
    change r (r v u) v = u at h
    apply congrArg num
    change min (Nat.pair u v) (min (Nat.pair v (r v u)) (Nat.pair (r v u) u)) =
      min (Nat.pair v (r v u)) (min (Nat.pair (r v u) (r (r v u) v)) (Nat.pair (r (r v u) v) v))
    rw [h]
    omega
  · intro i hi
    obtain ⟨⟨j,hj⟩,he⟩ := L.equivFin.surjective ⟨i,hi⟩
    obtain ⟨⟨u,v⟩,hd,rfl⟩ := mem_image.mp hj
    refine ⟨u,v,(mem_filter.mp hd).2,?_⟩
    simp [num,hj,he]
end Genus
end

/-! ## Deleting edges -/

@[expose] public section
namespace Genus

variable {A B : Graph} {a b n f : Nat}

private def dropEdge (A : Graph) (a b : Nat) : Graph :=
  fun u v => A u v ∧ ¬ pair a b u v

private theorem dropCard (symm : ∀ {u v}, A u v → A v u)
    (bounded : ∀ {u v}, A u v → u < n) (hab : A a b) (hne : a ≠ b) :
    (darts n A).card = (darts n (dropEdge A a b)).card + 2 := by
  classical
  have ha := bounded hab
  have hb := bounded (symm hab)
  have eq : darts n A = insert (a,b) (insert (b,a) (darts n (dropEdge A a b))) := by
    ext ⟨x,y⟩
    simp only [darts, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_insert, Prod.mk.injEq, dropEdge, pair]
    grind
  rw [eq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem]
  · intro h
    exact (Finset.mem_filter.mp h).2.2 (.inr ⟨rfl,rfl⟩)
  · intro h
    rcases Finset.mem_insert.mp h with e|h
    · exact hne (congrArg Prod.fst e)
    · exact (Finset.mem_filter.mp h).2.2 (.inl ⟨rfl,rfl⟩)

-- Skip a deleted neighbor. No deleted dart can be fixed at its initial
-- vertex since the remaining graph still has at least two neighbors there.
private theorem dropOne (hn : 5 ≤ n) (H : Regular n B)
    (symm : ∀ {u v}, A u v → A v u) (bounded : ∀ {u v}, A u v → u < n)
    (sub : ∀ {u v}, B u v → A u v) (R : Rotation A) (F : Faces R f) (a b : Nat) :
    ∃ T : Rotation (dropEdge A a b), Nonempty (Faces T (f-1)) := by
  classical
  let σ := fun v u => if pair a b v u then R.next v u else u
  have keep {v u} (h : ¬ pair a b v u) : σ v u = u := by simp [σ,h]
  have skip {v u} (h : pair a b v u) : σ v u = R.next v u := by simp [σ,h]
  have fresh {v u} (h : A v u) (p : pair a b v u) : ¬ pair a b v (R.next v u) := by
    intro q
    have fix : R.next v u = u := by grind [pair]
    have incl : {w | B v w} ⊆ ({u} : Set Nat) := by
      intro w hw
      obtain ⟨k,hk⟩ := R.cyclic v u w h (sub hw)
      exact hk.symm.trans (Function.iterate_fixed fix k)
    have count := Set.ncard_le_ncard incl
    rw [H.degree _ (bounded h), Set.ncard_singleton] at count
    omega
  have ok {v u} (h : A v u) : dropEdge A a b v (σ v u) := by
    by_cases p : pair a b v u
    · rw [skip p]
      exact ⟨R.closed _ _ h, fresh h p⟩
    · rw [keep p]
      exact ⟨h,p⟩
  let T : Rotation (dropEdge A a b) := {
    next := fun v u => σ v (R.next v u)
    closed := fun v u h => ok (R.closed _ _ h.1)
    cyclic := by
      intro v u w hu hw
      obtain ⟨k,hk⟩ := R.cyclic v u w hu.1 hw.1
      let t := fun x => σ v (R.next v x)
      have path (i : Nat) : A v ((R.next v)^[i] u) ∧
          ∃ j : Nat, t^[j] u = σ v ((R.next v)^[i] u) := by
        induction i with
        | zero => exact ⟨hu.1, 0, (keep hu.2).symm⟩
        | succ i ih =>
          obtain ⟨hi,j,hj⟩ := ih
          rw [Function.iterate_succ_apply']
          refine ⟨R.closed _ _ hi, ?_⟩
          by_cases p : pair a b v ((R.next v)^[i] u)
          · exact ⟨j, by rw [hj, skip p, keep (fresh hi p)]⟩
          · exact ⟨j+1, by rw [Function.iterate_succ_apply', hj, keep p]⟩
      obtain ⟨j,hj⟩ := (path k).2
      exact ⟨j, by rw [hk, keep hw.2] at hj; exact hj⟩ }
  -- Merge the labels on the two sides of the deleted edge.
  let μ := merge (F.label a b) (F.label b a)
  refine ⟨T,⟨⟨fun u v => μ (F.label u v), ?_, ?_⟩⟩⟩
  · intro u v h
    have hv := R.closed _ _ (symm h.1)
    change μ (F.label u v) = μ (F.label v (σ v (R.next v u)))
    rw [F.step _ _ h.1]
    by_cases p : pair a b v (R.next v u)
    · have same {x y} (q : pair a b x y) : μ (F.label x y) = μ (F.label y x) := by
        rcases q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact merge_same _ _
        · exact (merge_same _ _).symm
      rw [skip p, same p, F.step _ _ (symm hv)]
    · rw [keep p]
  · intro i hi
    obtain ⟨j,hj,eq⟩ := merge_hit (F.label a b) (F.label b a) hi
    obtain ⟨u,v,h,e⟩ := F.onto j hj
    by_cases p : pair a b u v
    · exact ⟨v,R.next v u, ⟨R.closed _ _ (symm h), fresh (symm h) (by grind [pair])⟩,
        by rw [← F.step _ _ h,e]; exact eq⟩
    · exact ⟨u,v,⟨h,p⟩, by rw [e]; exact eq⟩

/-- Deleting an edge removes two darts and costs at most one face. -/
theorem deleteTo {n f : Nat} {A B : Graph} (hn : 5 ≤ n) (H : Regular n B)
    (symm : ∀ {u v}, A u v → A v u) (bounded : ∀ {u v}, A u v → u < n)
    (simple : ∀ u, ¬ A u u) (sub : ∀ {u v}, B u v → A u v)
    (R : Rotation A) (F : Faces R f) :
    ∃ g : Nat, 2*f + (darts n B).card ≤ 2*g + (darts n A).card ∧
      ∃ S : Rotation B, Nonempty (Faces S g) := by
  by_cases h : ∀ x y, A x y → B x y
  · have eq : A = B := by funext x y; exact propext ⟨h x y, sub⟩
    subst B
    exact ⟨f,le_rfl,R,⟨F⟩⟩
  push Not at h
  obtain ⟨a,b,hab,missing⟩ := h
  have hne : a ≠ b := by rintro rfl; exact simple _ hab
  have count := dropCard (A := A) symm bounded hab hne
  have hs : ∀ {x y}, dropEdge A a b x y → dropEdge A a b y x :=
    fun h => ⟨symm h.1, by grind [dropEdge, pair]⟩
  have he : ∀ {x y}, B x y → dropEdge A a b x y := by
    intro x y hxy
    have := H.symm hxy
    exact ⟨sub hxy, by grind [pair]⟩
  obtain ⟨T,⟨G⟩⟩ := dropOne hn H symm bounded sub R F a b
  obtain ⟨g,hg,E⟩ := deleteTo (A := dropEdge A a b) hn H hs (fun h => bounded h.1) (fun u h => simple u h.1) he T G
  exact ⟨g, by omega, E⟩
termination_by (darts n A).card
decreasing_by omega

end Genus
end

/-! ## Deleting the final edges of the cycle -/

@[expose] public section
namespace Genus
open Finset

variable {n k : Nat} {A B : Graph} {T : Triangles}

/-- The complement of one Hamiltonian cycle, in any numbering. -/
def CycleComplement (n : Nat) (B : Graph) : Prop :=
  ∃ e : Equiv.Perm Nat, (∀ x, x < n ↔ e x < n) ∧
    ∀ x y, cycleGraph n x y ↔ B (e x) (e y)

/-- The only edges of A outside B are among the listed pairs. -/
def Extra (A B : Graph) (edges : List (Nat × Nat)) : Prop :=
  ∀ u v, A u v → B u v ∨ ∃ p ∈ edges, pair p.1 p.2 u v

theorem Extra.bound {edges : List (Nat × Nat)} (h : Extra A B edges) (n : Nat) :
    (darts n A).card ≤ (darts n B).card + 2*edges.length := by
  classical
  let E := edges.toFinset
  have sub : darts n A ⊆ darts n B ∪ (E ∪ E.image Prod.swap) := by
    rintro ⟨u,v⟩ huv
    obtain ⟨hb,ha⟩ := mem_filter.mp huv
    rcases h u v ha with h'|⟨⟨x,y⟩,hm,h'⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hb,h'⟩)
    · apply mem_union_right
      have hp : (x,y) ∈ E := List.mem_toFinset.mpr hm
      change pair x y u v at h'
      rcases h' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact mem_union_left _ hp
      · exact mem_union_right _ (mem_image_of_mem Prod.swap hp)
  have h₁ := card_union_le (darts n B) (E ∪ E.image Prod.swap)
  have h₂ := card_union_le E (E.image Prod.swap)
  have h₃ : (E.image Prod.swap).card ≤ E.card := card_image_le
  have h₄ : E.card ≤ edges.length := List.toFinset_card_le edges
  have h₅ := card_le_card sub
  omega

def excess (n : Nat) := 3*n + 6*lower n - (6+n*(n-3)/2)

/-- Starting from a triangulation, delete the remaining edges of the
Hamiltonian cycle. Each deletion costs at most one face. -/
theorem Tri.finish (H : Tri A T) (hn : 5 ≤ n) (bound : ∀ {u v}, A u v → u < n)
    (cycle : CycleComplement n B) (sub : ∀ {u v}, B u v → A u v)
    {edges : List (Nat × Nat)} (extra : Extra A B edges) (size : edges.length ≤ excess n) :
    Embeds n (cycleGraph n) (lower n) := by
  obtain ⟨e,he,adj⟩ := cycle
  have reg := (cycleRegular (n := n) (by omega)).relabel e he adj
  apply relabel e.symm (A := B) (by intro x y; simp [adj])
  obtain ⟨f,hf,⟨F⟩⟩ := H.count n
  obtain ⟨g,hg,S⟩ := deleteTo (A := A) hn reg H.symm bound H.loopless sub H.rotation F
  refine ⟨g,?_,S⟩
  have h := extra.bound n
  rw [reg.card_darts] at hg h
  have heq : n*(n-3)+3*n = n*n := by
    rw [Nat.mul_comm 3, ← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  simp only [show n ≠ 4 by omega, ↓reduceIte]
  have even : n*(n-3)%2 = 0 := by
    rw [Nat.mul_mod]
    have h' : (n-3)%2 = 1-n%2 := by omega
    rcases Nat.mod_two_eq_zero_or_one n with hn'|hn' <;> rw [h',hn']
  unfold excess lower at *
  omega
end Genus
end

/-! ## Diagonal flips and vertex insertion -/

@[expose] public section
namespace Genus
namespace Tri

variable {A : Graph} {T : Triangles} {a b c d x : Nat}

private theorem sides (F : Triangles) (u v w : Nat)
    (h : ∀ i j k, triangle u v w i j k → F i j k) :
    (∃ i, F u v i) ∧ (∃ i, F v w i) ∧ (∃ i, F w u i) :=
  ⟨⟨w, h _ _ _ (.inl ⟨rfl, rfl, rfl⟩)⟩,
   ⟨u, h _ _ _ (.inr (.inl ⟨rfl, rfl, rfl⟩))⟩,
   ⟨v, h _ _ _ (.inr (.inr ⟨rfl, rfl, rfl⟩))⟩⟩

/-- Replace the shared diagonal ab of two faces by cd. -/
theorem flip (H : Tri A T) (f : T a b c) (g : T b a d) (hne : c ≠ d) (hm : ¬ A c d) :
    Tri (flipGraph A a b c d) (flipFaces T a b c d) := by
  have symm := @H.symm
  have uniq := @H.unique
  have loop := H.loopless
  have rotate := @H.turn
  have adj {u v w : Nat} (t : T u v w) : A u v := H.edge.mpr ⟨_, t⟩
  have bc := adj (H.turn f)
  have ca := adj (H.turn (H.turn f))
  have ad := adj (H.turn g)
  have db := adj (H.turn (H.turn g))
  constructor
  · grind [flipGraph, pair]
  · grind [flipGraph, pair]
  · intro u v
    constructor
    · intro huv
      have bcd := sides (flipFaces T a b c d) b c d
        (fun _ _ _ h => .inr (.inl h))
      have adc := sides (flipFaces T a b c d) a d c
        (fun _ _ _ h => .inr (.inr h))
      by_cases hu : A u v
      · obtain ⟨w, hw⟩ := H.edge.mp hu
        by_cases keep : ¬triangle a b c u v w ∧ ¬triangle b a d u v w
        · exact ⟨w, .inl ⟨hw, keep⟩⟩
        grind [flipGraph, pair, triangle]
      grind [flipGraph, pair]
    · grind [flipFaces, flipGraph, triangle, pair]
  · grind [flipFaces, triangle]
  · rintro u v w z (h | h | h) k <;> grind [flipFaces, triangle]
  · intro v P step
    -- At a and b extend the predicate across the deleted neighbor
    -- by giving it the value of its predecessor in the old rotation.
    let Q := fun u => if v = a ∧ u = b then P c else if v = b ∧ u = a then P d else P u
    have closed (u w) (t : T u v w) (pu : Q u) : Q w := by
      have via (z : Nat) (s : flipFaces T a b c d u v z) (r : flipFaces T a b c d z v w) :
          P u → P w := fun h => step z w r (step u z s h)
      have throughC := via c
      have throughD := via d
      grind [flipFaces, triangle]
    -- At c and d the new neighbor lies between two old ones. This
    -- gives a way into and out of the old rotation at every vertex.
    have bridge (u) (h : flipGraph A a b c d v u) :
        (∃ i, A v i ∧ (P u → Q i)) ∧ (∃ j, A v j ∧ (Q j → P u)) := by
      rcases h with ⟨hu, hn⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨⟨u, hu, by grind [pair]⟩, ⟨u, hu, by grind [pair]⟩⟩
      · refine ⟨⟨a, ca, ?_⟩, ⟨b, H.symm bc, ?_⟩⟩ <;> grind [flipFaces, triangle]
      · refine ⟨⟨b, db, ?_⟩, ⟨a, H.symm ad, ?_⟩⟩ <;> grind [flipFaces, triangle]
    intro u w hu hw pu
    obtain ⟨i, hi, hpi⟩ := (bridge u hu).1
    obtain ⟨j, hj, hpj⟩ := (bridge w hw).2
    exact hpj (H.cyclic v Q closed i j hi hj (hpi pu))

/-- Join a previously isolated vertex x to all three corners of a face. -/
theorem insert (H : Tri A T) (f : T a b c) (h : ∀ y, ¬ A x y) :
    Tri (insertGraph A a b c x) (insertFaces T a b c x) := by
  have symm := @H.symm
  have uniq := @H.unique
  have loop := H.loopless
  have rotate := @H.turn
  have adj {u v w : Nat} (t : T u v w) : A u v := H.edge.mpr ⟨_, t⟩
  have ab := adj f
  have bc := adj (H.turn f)
  have ca := adj (H.turn (H.turn f))
  constructor
  · grind [insertGraph, pair]
  · grind [insertGraph, pair]
  · intro u v
    constructor
    · intro huv
      have abx := sides (insertFaces T a b c x) a b x
        (fun _ _ _ t => .inr (.inl t))
      have bcx := sides (insertFaces T a b c x) b c x
        (fun _ _ _ t => .inr (.inr (.inl t)))
      have cax := sides (insertFaces T a b c x) c a x
        (fun _ _ _ t => .inr (.inr (.inr t)))
      by_cases hu : A u v
      · obtain ⟨w, hw⟩ := H.edge.mp hu
        by_cases keep : ¬triangle a b c u v w
        · exact ⟨w, .inl ⟨hw, keep⟩⟩
        grind [triangle]
      grind [insertGraph, pair]
    · grind [insertFaces, insertGraph, triangle, pair]
  · grind [insertFaces, triangle]
  · rintro u v w z (t | t | t | t) k <;> grind [insertFaces, triangle]
  · intro v P step
    by_cases hv : v = x
    · subst v
      have ba := step b a (by grind [insertFaces, triangle])
      have cb := step c b (by grind [insertFaces, triangle])
      have ac := step a c (by grind [insertFaces, triangle])
      grind [insertGraph, pair]
    -- At each corner one turn is replaced by two through x.
    have closed (u w) (t : T u v w) (pu : P u) : P w := by
      have via (s : insertFaces T a b c x u v x) (r : insertFaces T a b c x x v w) :
          P w := step x w r (step u x s pu)
      grind [insertFaces, triangle]
    have bridge (u) (hu : insertGraph A a b c x v u) :
        (∃ i, A v i ∧ (P u → P i)) ∧ (∃ j, A v j ∧ (P j → P u)) := by
      rcases hu with old | hax | hbx | hcx
      · exact ⟨⟨u, old, id⟩, ⟨u, old, id⟩⟩
      · rcases hax with ⟨rfl, rfl⟩ | hax
        · refine ⟨⟨b, ab, ?_⟩, ⟨c, H.symm ca, ?_⟩⟩ <;> grind [insertFaces, triangle]
        · grind
      · rcases hbx with ⟨rfl, rfl⟩ | hbx
        · refine ⟨⟨c, bc, ?_⟩, ⟨a, H.symm ab, ?_⟩⟩ <;> grind [insertFaces, triangle]
        · grind
      · rcases hcx with ⟨rfl, rfl⟩ | hcx
        · refine ⟨⟨a, ca, ?_⟩, ⟨b, H.symm bc, ?_⟩⟩ <;> grind [insertFaces, triangle]
        · grind
    intro u w hu hw pu
    obtain ⟨i, hi, hpi⟩ := (bridge u hu).1
    obtain ⟨j, hj, hpj⟩ := (bridge w hw).2
    exact hpj (H.cyclic v P closed i j hi hj (hpi pu))

end Tri
end Genus
end

/-! ## Inserting a vertex into a strip -/

@[expose] public section
namespace Genus

/-- At consecutive positions the directions of the faces alternate. -/
def stripFace (T : Triangles) (w : Nat → Nat) (sign : Bool) (i : Nat) : Prop :=
  if (i % 2 == 0) == sign then T (w i) (w (i+1)) (w (i+2))
  else T (w i) (w (i+2)) (w (i+1))

/-- All oriented faces of the strip, including cyclic shifts. -/
def inStrip (w : Nat → Nat) (m : Nat) (sign : Bool) : Triangles := fun u v z =>
  ∃ i, i+2 < m ∧ stripFace (fun a b c => triangle a b c u v z) w sign i

def interior (w : Nat → Nat) (m : Nat) : Graph := fun u v =>
  ∃ i, i+2 < m ∧ 1 ≤ i ∧ pair (w i) (w (i+1)) u v

def stripGraph (A : Graph) (w : Nat → Nat) (m x : Nat) : Graph := fun u v =>
  (A u v ∧ ¬ interior w m u v) ∨ ∃ i, i < m ∧ pair (w i) x u v

structure StripResult (A : Graph) (T : Triangles) (w : Nat → Nat)
    (m x : Nat) (sign : Bool) (U : Triangles) : Prop where
  tri : Tri (stripGraph A w m x) U
  keep : ∀ {u v z}, T u v z → ¬ inStrip w m sign u v z → U u v z
  rim : ∀ {u v z}, inStrip w m sign u v z → ¬ interior w m u v → U u v x

variable {A : Graph} {T U : Triangles} {w : Nat → Nat} {m x : Nat} {sign : Bool}

private theorem stripOld (h : Tri A T) (faces : ∀ i, i+2 < m → stripFace T w sign i)
    {u v z : Nat} (p : inStrip w m sign u v z) : T u v z := by
  obtain ⟨i,hi,t⟩ := p
  have f := faces i hi
  have turn := @h.turn
  unfold stripFace at f t
  split_ifs at * <;> grind [triangle]

private theorem stripAway (h : Tri A T) (iso : ∀ y, ¬ A x y)
    {u v z : Nat} (f : T u v z) : u ≠ x ∧ v ≠ x ∧ z ≠ x := by
  have away {a b c} (t : T a b c) : a ≠ x := by
    rintro rfl
    exact iso b (h.edge.mpr ⟨_,t⟩)
  exact ⟨away f, away (h.turn f), away (h.turn (h.turn f))⟩

-- It suffices to track triples on the old vertices. The unique face
-- on a surviving boundary dart must now have third vertex x.
private def OldFaces (T U : Triangles) (w : Nat → Nat) (m x : Nat) (sign : Bool) : Prop :=
  ∀ u v z, u ≠ x → v ≠ x → z ≠ x → (U u v z ↔ T u v z ∧ ¬inStrip w m sign u v z)

private theorem fromOld (h : Tri A T) (iso : ∀ y, ¬ A x y)
    (faces : ∀ i, i+2 < m → stripFace T w sign i)
    (tri : Tri (stripGraph A w m x) U) (old : OldFaces T U w m x sign) :
    StripResult A T w m x sign U := by
  refine ⟨tri, ?_, ?_⟩
  · intro u v z t p
    obtain ⟨hu,hv,hz⟩ := stripAway h iso t
    exact (old u v z hu hv hz).mpr ⟨t,p⟩
  · intro u v z p rim
    have t := stripOld h faces p
    obtain ⟨hu,hv,_⟩ := stripAway h iso t
    obtain ⟨d,f⟩ := tri.edge.mp (.inl ⟨h.edge.mpr ⟨_,t⟩, rim⟩)
    by_cases hd : d = x
    · exact hd ▸ f
    · obtain ⟨r,s⟩ := (old u v d hu hv hd).mp f
      exact (s (h.unique t r ▸ p)).elim

private theorem insertFirst (h : Tri A T) (iso : ∀ y, ¬ A x y)
    (face : stripFace T w sign 0) :
    ∃ U, Tri (stripGraph A w 3 x) U ∧ OldFaces T U w 3 x sign := by
  have G : stripGraph A w 3 x = insertGraph A (w 0) (w 1) (w 2) x := by
    funext u v
    apply propext
    have idx (i : Nat) : i < 3 ↔ i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have empty : ¬ interior w 3 u v := by rintro ⟨i,h₁,h₂,_⟩; omega
    simp [stripGraph,empty,idx,or_and_right,exists_or,insertGraph]
  rw [G]
  have F (u v z : Nat) : inStrip w 3 sign u v z ↔
      stripFace (fun a b c => triangle a b c u v z) w sign 0 :=
    ⟨fun ⟨i, hi, t⟩ => (show i = 0 by omega) ▸ t, fun t => ⟨0,by decide,t⟩⟩
  cases sign
  · have g : insertGraph A (w 0) (w 1) (w 2) x = insertGraph A (w 0) (w 2) (w 1) x := by
      funext u v; simp [insertGraph, or_comm]
    rw [g]
    refine ⟨_, h.insert (show T (w 0) (w 2) (w 1) from face) iso, ?_⟩
    intro u v z hu hv hz
    rw [F]
    simp [insertFaces,stripFace,triangle,hu,hv,hz]
  · refine ⟨_, h.insert (show T (w 0) (w 1) (w 2) from face) iso, ?_⟩
    intro u v z hu hv hz
    rw [F]
    simp [insertFaces,stripFace,triangle,hu,hv,hz]

-- Orient the common edge ab so the next triangle is (a,b,w(i+3)).
private theorem nextFace (h : Tri A T) (i : Nat) (f : stripFace T w sign (i+1)) :
    ∃ a b, pair (w (i+1)) (w (i+2)) a b ∧
      inStrip w (i+3) sign b a (w i) ∧ T a b (w (i+3)) ∧
      ∀ u v z, stripFace (fun l r t => triangle l r t u v z) w sign (i+1) ↔
        triangle a b (w (i+3)) u v z := by
  by_cases p : (i%2 == 0) == sign
  · have q : ¬ ((i+1)%2 == 0) == sign := by
      cases sign <;> simp at * <;> omega
    refine ⟨w (i+2), w (i+1), .inr ⟨rfl,rfl⟩, ⟨i, by omega, ?_⟩, ?_, ?_⟩
    · rw [stripFace, ite_eq_left p]
      exact .inr (.inl ⟨rfl,rfl,rfl⟩)
    · rw [stripFace, ite_eq_right q] at f
      exact h.turn (h.turn f)
    · intro u v z
      rw [stripFace, ite_eq_right q]
      unfold triangle
      grind
  · have q : ((i+1)%2 == 0) == sign := by
      cases sign <;> simp at * <;> omega
    refine ⟨w (i+1), w (i+2), .inl ⟨rfl,rfl⟩, ⟨i, by omega, ?_⟩, ?_, ?_⟩
    · rw [stripFace, ite_eq_right p]
      exact .inr (.inl ⟨rfl,rfl,rfl⟩)
    · rw [stripFace, ite_eq_left q] at f
      exact f
    · intro u v z
      rw [stripFace, ite_eq_left q]

private theorem appendOne (n k : Nat) (P : Nat → Prop) :
    (∃ i, i+k < n+k+1 ∧ P i) ↔ (∃ i, i+k < n+k ∧ P i) ∨ P n := by
  constructor
  · rintro ⟨j,hj,t⟩
    by_cases he : j = n
    · subst j; exact .inr t
    · exact .inl ⟨j,by omega,t⟩
  · rintro (⟨j,hj,t⟩|t)
    · exact ⟨j,by omega,t⟩
    · exact ⟨n,by omega,t⟩

private theorem stripGraphStep {i a b : Nat}
    (edge : pair (w (i+1)) (w (i+2)) a b) (ha : a ≠ x) (hb : b ≠ x) :
    stripGraph A w (i+4) x = flipGraph (stripGraph A w (i+3) x) a b (w (i+3)) x := by
  funext u v
  apply propext
  have edge' : pair (w (i+1)) (w (i+2)) u v ↔ pair a b u v := by grind [pair]
  have ins : interior w (i+4) u v ↔ interior w (i+3) u v ∨ pair a b u v := by
    rw [← edge']
    exact (appendOne (i+1) 2 (fun j => 1 ≤ j ∧ pair (w j) (w (j+1)) u v)).trans
      (or_congr Iff.rfl (and_iff_right (by omega)))
  have sp := appendOne (i+3) 0 (fun j => pair (w j) x u v)
  simp only [Nat.add_zero] at sp
  have avoid : (∃ j, j < i+3 ∧ pair (w j) x u v) → ¬ pair a b u v := by
    rintro ⟨j,hj,t⟩
    grind [pair]
  unfold flipGraph stripGraph
  rw [ins, sp]
  clear * - avoid
  grind only

private theorem keepStep {i a b : Nat} (old : OldFaces T U w (i+3) x sign)
    (added : ∀ u v z, stripFace (fun l r t => triangle l r t u v z) w sign (i+1) ↔
        triangle a b (w (i+3)) u v z) :
    OldFaces T (flipFaces U a b (w (i+3)) x) w (i+4) x sign := by
  intro u v z hu hv hz
  have ins : inStrip w (i+4) sign u v z ↔
      inStrip w (i+3) sign u v z ∨ triangle a b (w (i+3)) u v z := by
    rw [← added]
    exact appendOne (i+1) 2 (fun j => stripFace (fun l r t => triangle l r t u v z) w sign j)
  rw [flipFaces, ins, old u v z hu hv hz]
  simp [triangle,hu,hv,hz,not_or,and_assoc]

/-- Every vertex of a strip face lies in one common window of three positions. -/
theorem inStrip.window {a b c : Nat} (h : inStrip w m sign a b c) :
    ∃ i, i+2 < m ∧ ∀ y, y = a ∨ y = b ∨ y = c → y = w i ∨ y = w (i+1) ∨ y = w (i+2) := by
  obtain ⟨i,hi,t⟩ := h
  refine ⟨i,hi,?_⟩
  unfold stripFace at t
  split at t <;> grind only [triangle]

private theorem newVertex {i a b : Nat} (hw : Set.InjOn w (Set.Iio (i+4))) :
    ¬ inStrip w (i+3) sign a b (w (i+3)) := by
  intro h
  obtain ⟨j,hj,t⟩ := h.window
  have ne (k : Nat) (hk : k < i+3) : w (i+3) ≠ w k := by
    intro eq
    have := hw (show i+3 < i+4 by omega) (show k < i+4 by omega) eq
    omega
  exact (t _ (.inr (.inr rfl))).elim (ne _ (by omega))
    (fun q => q.elim (ne _ (by omega)) (ne _ hj))

private theorem endEdge {a b : Nat} (hw : Set.InjOn w (Set.Iio m)) (i : Nat) (hm : m = i+3)
    (edge : pair (w (i+1)) (w (i+2)) a b) : ¬ interior w m b a := by
  rintro ⟨j,hj,hk,t⟩
  have h₀ : w (i+2) ≠ w j := fun eq => by
    have := hw (show i+2 < m by omega) (show j < m by omega) eq
    omega
  have h₁ : w (i+2) ≠ w (j+1) := fun eq => by
    have := hw (show i+2 < m by omega) (show j+1 < m by omega) eq
    omega
  grind only [pair]

private theorem sweep (h : Tri A T) (hm : 3 ≤ m) (hw : Set.InjOn w (Set.Iio m))
    (faces : ∀ i, i+2 < m → stripFace T w sign i) (iso : ∀ y, ¬ A x y) :
    ∃ U, Tri (stripGraph A w m x) U ∧ OldFaces T U w m x sign := by
  obtain ⟨i,rfl⟩ : ∃ i, m = i+3 := ⟨m-3,by omega⟩
  clear hm
  induction i with
  | zero => exact insertFirst h iso (faces 0 (by decide))
  | succ i ih =>
    have hw' : Set.InjOn w (Set.Iio (i+3)) :=
      hw.mono (fun j hj => show j < i.succ+3 from Nat.lt_succ_of_lt hj)
    have oldFaces (j : Nat) (hj : j+2 < i+3) := faces j (by omega)
    obtain ⟨U,tri,old⟩ := ih hw' oldFaces
    have result := fromOld h iso oldFaces tri old
    obtain ⟨a,b,edge,prev,t,added⟩ := nextFace h i (faces (i+1) (by omega))
    obtain ⟨ha,hb,hc⟩ := stripAway h iso t
    have f := result.keep t (newVertex hw)
    have g := result.rim prev (endEdge hw' i rfl edge)
    have missing : ¬ stripGraph A w (i+3) x (w (i+3)) x := by
      rintro (⟨e,_⟩ | ⟨j,hj,p⟩)
      · exact iso _ (h.symm e)
      · have hn : w (i+3) ≠ w j := fun eq => by
          have := hw (show i+3 < i+4 by omega) (show j < i+4 by omega) eq
          omega
        grind only [pair]
    refine ⟨_, ?_, keepStep old added⟩
    rw [stripGraphStep edge ha hb]
    exact tri.flip f g hc missing

/-- Insert x into the first face and flip each shared edge in order. -/
theorem Tri.insertStrip (h : Tri A T) (hm : 3 ≤ m) (hw : Set.InjOn w (Set.Iio m))
    (faces : ∀ i, i+2 < m → stripFace T w sign i) (iso : ∀ y, ¬A x y) :
    ∃ U, StripResult A T w m x sign U := by
  obtain ⟨U,tri,old⟩ := sweep h hm hw faces iso
  exact ⟨U, fromOld h iso faces tri old⟩

private theorem interiorIx (hw : Set.InjOn w (Set.Iio m)) {i j : Nat} (hi : i < m) (hj : j < m)
    (p : interior w m (w i) (w j)) : (1 ≤ i ∧ i+1 = j) ∨ (1 ≤ j ∧ j+1 = i) := by
  obtain ⟨k,hk,hl,t⟩ := p
  have a : k < m := by omega
  have b : k+1 < m := by omega
  rcases t with ⟨p,q⟩ | ⟨p,q⟩
  · rw [hw hi a p, hw hj b q]; exact .inl ⟨hl,rfl⟩
  · rw [hw hi b p, hw hj a q]; exact .inr ⟨hl,rfl⟩

theorem StripResult.side (s : StripResult A T w m x sign U) (hw : Set.InjOn w (Set.Iio m))
    (i : Nat) (hi : i+2 < m) :
    if (i % 2 == 0) == sign then U (w (i+2)) (w i) x else U (w i) (w (i+2)) x := by
  split
  next p =>
    refine s.rim (z := w (i+1)) ⟨i,hi,?_⟩ ?_
    · rw [stripFace,ite_eq_left p]; exact .inr (.inr ⟨rfl,rfl,rfl⟩)
    · intro h
      have := interiorIx hw hi (show i < m by omega) h
      omega
  next p =>
    refine s.rim (z := w (i+1)) ⟨i,hi,?_⟩ ?_
    · rw [stripFace,ite_eq_right p]; exact .inl ⟨rfl,rfl,rfl⟩
    · intro h
      have := interiorIx hw (show i < m by omega) hi h
      omega

theorem StripResult.first (s : StripResult A T w m x sign U) (hw : Set.InjOn w (Set.Iio m))
    (hm : 3 ≤ m) : if sign then U (w 0) (w 1) x else U (w 1) (w 0) x := by
  cases sign
  · refine s.rim (z := w 2) ⟨0,by omega,?_⟩ ?_
    · exact Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)
    · intro h
      have := interiorIx hw (show 1 < m by omega) (show 0 < m by omega) h
      omega
  · refine s.rim (z := w 2) ⟨0,by omega,?_⟩ ?_
    · exact Or.inl ⟨rfl,rfl,rfl⟩
    · intro h
      have := interiorIx hw (show 0 < m by omega) (show 1 < m by omega) h
      omega

theorem StripResult.last (s : StripResult A T w m x sign U) (hw : Set.InjOn w (Set.Iio m))
    (i : Nat) (hm : m = i+3) :
    if (i % 2 == 0) == sign then U (w (i+1)) (w (i+2)) x else U (w (i+2)) (w (i+1)) x := by
  split
  next p =>
    refine s.rim (z := w i) ⟨i,by omega,?_⟩ (endEdge hw i hm (.inr ⟨rfl,rfl⟩))
    rw [stripFace,ite_eq_left p]
    exact .inr (.inl ⟨rfl,rfl,rfl⟩)
  next p =>
    refine s.rim (z := w i) ⟨i,by omega,?_⟩ (endEdge hw i hm (.inl ⟨rfl,rfl⟩))
    rw [stripFace,ite_eq_right p]
    exact .inr (.inl ⟨rfl,rfl,rfl⟩)

end Genus
end

/-! ## Numbering the vertices and counting the extra edges -/

@[expose] public section
namespace Genus

/-- A listing of n different vertices extends to a permutation fixing all larger indices. -/
theorem extendOrder {n : Nat} (p : Nat → Nat) (h : Set.InjOn p (Set.Iio n))
    (hb : ∀ i, i < n → p i < n) :
    ∃ e : Equiv.Perm Nat, (∀ i, i < n ↔ e i < n) ∧ ∀ i, i < n → e i = p i := by
  let f (i : Nat) := if i < n then p i else i
  have fbound (i : Nat) : i < n ↔ f i < n := by
    by_cases hi : i < n
    · simp [f,hi,hb i hi]
    · simp [f,hi]
  have inj : Function.Injective f := by
    intro i j eq
    have iff : i < n ↔ j < n := by rw [fbound i, fbound j,eq]
    by_cases hi : i < n
    · exact h hi (iff.mp hi) (by simpa [f,hi,iff.mp hi] using eq)
    · simpa [f,hi,mt iff.mpr hi] using eq
  have surj : Function.Surjective f := by
    intro i
    by_cases hi : i < n
    · let q (j : Fin n) : Fin n := ⟨f j,(fbound j).mp j.isLt⟩
      have hq : Function.Injective q := fun _ _ eq => Fin.ext (inj (congrArg Fin.val eq))
      obtain ⟨j,hj⟩ := Finite.surjective_of_injective hq (⟨i,hi⟩ : Fin n)
      exact ⟨j,congrArg Fin.val hj⟩
    · exact ⟨i,by simp [f,hi]⟩
  exact ⟨Equiv.ofBijective f ⟨inj,surj⟩, fbound, fun _ hi => ite_eq_left hi⟩

theorem excess_eq {s r : Nat} (hs : 1 ≤ s) (hr : r < 12) :
    excess (12*s+r) = ((9*r+12-r*r%12)%12)/2 := by
  let n := 12*s+r
  have h3 : 3 ≤ n := by unfold n; omega
  have hsq : n*n = 12*(12*s*s+2*r*s) + r*r := by unfold n; ring
  have hg : n*(n-3)+3*n = n*n := by
    rw [Nat.mul_comm 3, ← Nat.mul_add, Nat.sub_add_cancel h3]
  have hl : 9*n ≤ n*n := by exact Nat.mul_le_mul_right n (by unfold n; omega)
  change excess n = _
  unfold excess lower
  have rem : r*r%2 = r%2 := by
    rw [Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one r with h|h <;> rw [h]
  have en : n = 12*s+r := rfl
  omega

end Genus
end

/-! ## The strip lemma -/

@[expose] public section
namespace Genus
open Finset

variable {A : Graph} {T : Triangles} {w : Nat → Nat} {sign : Bool} {n g m x : Nat}

private theorem dart_iff {G : Graph} {u v : Nat} :
    (u,v) ∈ darts n G ↔ u < n ∧ v < n ∧ G u v := by
  simp only [darts,mem_filter,mem_product,mem_range,and_assoc]

-- A strip through m vertices has m−3 internal edges. Replacing them
-- with m spokes adds at most six darts to the triangulation.
private theorem stripCount (H : Tri A T) (hw : Set.InjOn w (Set.Iio m))
    (bound : ∀ i, i < m → w i < n) (faces : ∀ i, i+2 < m → stripFace T w sign i) :
    (darts n (stripGraph A w m x)).card ≤ (darts n A).card + 6 := by
  let C : Graph := fun u v => A u v ∧ ¬ interior w m u v
  have sub : darts n C ⊆ darts n A := by
    rintro ⟨u,v⟩ hd
    obtain ⟨hu,hv,ha,_⟩ := dart_iff.mp hd
    exact dart_iff.mpr ⟨hu,hv,ha⟩
  -- The second index chooses one of the two orientations.
  let dart := fun (p : Nat × Nat) => (w (p.1+1+p.2), w (p.1+2-p.2))
  have lost : ((range (m-3)) ×ˢ (range 2)).card ≤ (darts n A \ darts n C).card := by
    apply card_le_card_of_injOn dart
    · rintro ⟨i,k⟩ hp
      obtain ⟨hi,hk⟩ := mem_product.mp hp
      have hi := mem_range.mp hi
      have hk := mem_range.mp hk
      have edge : A (w (i+1)) (w (i+2)) := by
        have t := faces (i+1) (by omega)
        unfold stripFace at t
        split at t
        · exact H.edge.mpr ⟨_,t⟩
        · exact H.symm (H.edge.mpr ⟨_,H.turn (H.turn t)⟩)
      have ends : pair (w (i+1)) (w (i+2)) (w (i+1+k)) (w (i+2-k)) := by
        rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
        · exact .inl ⟨rfl,rfl⟩
        · exact .inr ⟨rfl,rfl⟩
      have inside : interior w m (w (i+1+k)) (w (i+2-k)) := ⟨i+1,by omega,by omega,ends⟩
      refine mem_sdiff.mpr ⟨dart_iff.mpr ⟨bound _ (by omega), bound _ (by omega), ?_⟩,
        fun h => (dart_iff.mp h).2.2.2 inside⟩
      change A (w (i+1+k)) (w (i+2-k))
      have rev := H.symm edge
      grind only [pair]
    · rintro ⟨i,k⟩ hi ⟨j,l⟩ hj eq
      simp only [mem_coe, mem_product, mem_range, dart, Prod.mk.injEq] at hi hj eq
      have a := hw (show i+1+k < m by omega) (show j+1+l < m by omega) eq.1
      have b := hw (show i+2-k < m by omega) (show j+2-l < m by omega) eq.2
      exact Prod.ext (by omega) (by omega)
  rw [card_product,card_range,card_range,card_sdiff_of_subset sub] at lost
  have spokes : Extra (stripGraph A w m x) C ((List.range m).map (fun i => (w i,x))) := by
    rintro u v (h|⟨i,hi,p⟩)
    · exact .inl h
    · exact .inr ⟨(w i,x), List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩,p⟩
  have add := spokes.bound n
  rw [List.length_map,List.length_range] at add
  have := card_le_card sub
  omega

/-- The permutation e records the position of each old vertex on the
Hamiltonian path, reserving the last position for the new vertex n−1.
The path contains every missing edge and every interior edge of the
strip. Its endpoints are the two vertices outside the strip. -/
theorem Tri.insertion (H : Tri A T) (hn : 6 ≤ n)
    (bound : ∀ {u v}, A u v → u < n-1)
    (genus : 12 + (darts n A).card ≤ 6*(n-1) + 12*g)
    (hw : Set.InjOn w (Set.Iio (n-3))) (hw' : ∀ i, i < n-3 → w i < n-1)
    (faces : ∀ i, i+2 < n-3 → stripFace T w sign i)
    (e : Equiv.Perm Nat) (he : ∀ i, i < n ↔ e i < n) (endx : e (n-1) = n-1)
    (path : ∀ u v, u < n-1 → v < n-1 → u ≠ v → (¬ A u v ∨ interior w (n-3) u v) →
      e u + 1 = e v ∨ e v + 1 = e u)
    (ends : ∀ u, u < n-1 → (∀ i, i < n-3 → w i ≠ u) → e u = 0 ∨ e u + 2 = n) :
    Embeds n (cycleGraph n) g := by
  let B : Graph := fun u v => cycleGraph n (e u) (e v)
  have reg : Regular n B := (cycleRegular (n := n) (by omega)).relabel e.symm
    (fun i => by simpa using (he (e.symm i)).symm) (fun i j => by simp [B])
  have spoke {u : Nat} (h : B u (n-1)) : ∃ i, i < n-3 ∧ w i = u := by
    have hu := reg.bound h
    have ne : u ≠ n-1 := by rintro rfl; exact reg.loopless _ h
    by_contra! hno
    have edge := ends u (by omega) hno
    change cycleGraph n (e u) (e (n-1)) at h
    rw [endx] at h
    obtain ⟨hi,hj,hk⟩ := h
    rw [cycle_mod hi hj] at hk
    split at hk <;> omega
  have sub {u v} (h : B u v) : stripGraph A w (n-3) (n-1) u v := by
    by_cases hv : v = n-1
    · subst v
      obtain ⟨i,hi,rfl⟩ := spoke h
      exact .inr ⟨i,hi,.inl ⟨rfl,rfl⟩⟩
    by_cases hu : u = n-1
    · subst u
      obtain ⟨i,hi,rfl⟩ := spoke (reg.symm h)
      exact .inr ⟨i,hi,.inr ⟨rfl,rfl⟩⟩
    have hu' := reg.bound h
    have hv' := reg.bound (reg.symm h)
    have ne : u ≠ v := by rintro rfl; exact reg.loopless _ h
    left
    by_contra! bad
    have edge := path u v (by omega) (by omega) ne (by tauto)
    obtain ⟨hi,hj,hk⟩ := h
    rw [cycle_mod hi hj] at hk
    split at hk <;> omega
  have iso (y : Nat) : ¬ A (n-1) y := fun h => Nat.lt_irrefl _ (bound h)
  obtain ⟨U,r⟩ := H.insertStrip (by omega) hw faces iso
  have bn (i : Nat) (hi : i < n-3) : w i < n := by have := hw' i hi; omega
  have bounded {u v} (h : stripGraph A w (n-3) (n-1) u v) : u < n := by
    rcases h with ⟨h,_⟩|⟨i,hi,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · have := bound h
      omega
    · exact bn i hi
    · omega
  obtain ⟨f,hf,⟨F⟩⟩ := r.tri.count n
  obtain ⟨k,hk,S⟩ := deleteTo (A := stripGraph A w (n-3) (n-1)) (by omega) reg
    r.tri.symm bounded r.tri.loopless sub r.tri.rotation F
  have add := stripCount (x := n-1) H hw bn faces
  rw [reg.card_darts] at hk
  apply relabel e (A := B) (fun _ _ => Iff.rfl)
  exact ⟨k, by split <;> omega, S⟩

end Genus
end
