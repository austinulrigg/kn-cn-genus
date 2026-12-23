module

public import Rotation

/-! ## Circuit logs -/

@[expose] public section
namespace Genus

-- Numerical vertices are 0,...,M-1. The letters follow in order.
def diff (M i j : Nat) : Nat :=
  if M ≤ j then j else if i ≤ j then j-i else M+j-i

def advance (M i x : Nat) : Nat :=
  if M ≤ x then x else (i+x)%M

def inRow (M Y q x : Nat) : Prop :=
  (0 < x ∧ x < M ∧ x ≠ q ∧ x ≠ M-q) ∨ (M ≤ x ∧ x < M+Y)

def initial (M Y q : Nat) : Graph := fun i j =>
  i < M ∧ j < M+Y ∧ inRow M Y q (diff M i j) ∨ (M ≤ i ∧ i < M+Y ∧ j < M)

/-- R p a b means that b immediately follows a in row p. -/
abbrev Rows := Nat → Nat → Nat → Prop

structure Logs (M d Y q : Nat) (R : Rows) : Prop where
  positive : 0 < M
  index : d ∣ M
  gap : q < M
  valid : ∀ {p a b}, p < d → R p a b → inRow M Y q a ∧ inRow M Y q b
  exists_next : ∀ {p a}, p < d → inRow M Y q a → ∃ b, R p a b
  unique : ∀ {p a b c}, p < d → R p a b → R p a c → b = c
  circuit : ∀ p, p < d → ∀ P : Nat → Prop, (∀ a b, R p a b → P a → P b) →
    ∀ a b, inRow M Y q a → inRow M Y q b → P a → P b
  rule : ∀ {p a b}, p < d → R p a b → b < M →
    R ((p+b)%d) (M-b) (diff M b a)
  before : ∀ {p a y}, p < d → R p a y → M ≤ y →
    a < M ∧ R ((p+a)%d) y (M-a)
  letters : ∀ y, M ≤ y → y < M+Y → ∀ P : Nat → Prop,
    (∀ i b, i < M → R (i%d) y b → P i → P (advance M i b)) →
    ∀ i j, i < M → j < M → P i → P j

def derived (M d : Nat) (R : Rows) : Triangles := fun u v w =>
  if v < M then R (v%d) (diff M v u) (diff M v w)
  else u < M ∧ w < M ∧ R (w%d) v (diff M w u)
end Genus
end

/-! ## Triangles from consecutive log entries -/

@[expose] public section
namespace Genus

variable {M d i j u v w x Y q : Nat} {R : Rows}

-- Translations act modulo M on numbers and fix the letters.
theorem diff_lt (hi : i < M) : diff M i j < M ↔ j < M := by
  unfold diff
  split_ifs <;> omega

theorem advance_diff (hi : i < M) (j : Nat) : advance M i (diff M i j) = j := by
  by_cases hj : j < M
  · rw [advance, ite_eq_right (Nat.not_le.mpr ((diff_lt hi).mpr hj))]
    unfold diff
    rw [ite_eq_right (Nat.not_le.mpr hj)]
    split
    · rw [Nat.add_sub_of_le (by assumption), Nat.mod_eq_of_lt hj]
    · rw [Nat.add_sub_of_le (by omega), Nat.add_mod_left, Nat.mod_eq_of_lt hj]
  · simp [advance, diff, Nat.le_of_not_gt hj]

theorem diff_advance (hi : i < M) (x : Nat) : diff M i (advance M i x) = x := by
  by_cases hx : x < M
  · rw [advance, ite_eq_right (Nat.not_le.mpr hx)]
    by_cases h : i + x < M
    · rw [Nat.mod_eq_of_lt h]
      unfold diff
      split_ifs <;> omega
    · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt h), Nat.mod_eq_of_lt (by omega)]
      unfold diff
      split_ifs <;> omega
  · simp [advance, diff, Nat.le_of_not_gt hx]

theorem diff_row (hd : d ∣ M) (hi : i < M) (hj : j < M) :
    (i%d + diff M i j)%d = j%d := by
  rw [Nat.mod_add_mod, ← Nat.mod_mod_of_dvd _ hd]
  have e := advance_diff hi j
  rw [advance, ite_eq_right (Nat.not_le.mpr ((diff_lt hi).mpr hj))] at e
  rw [e]

theorem diff_reverse (hi : i < M) (hj : j < M) (h : i ≠ j) :
    diff M j i = M - diff M i j := by
  unfold diff
  split_ifs <;> omega

theorem diff_cancel (hi : i < M) (hj : j < M) (u : Nat) :
    diff M (diff M i j) (diff M i u) = diff M j u := by
  unfold diff
  split_ifs <;> omega

theorem initial_symm (h : initial M Y q i j) : initial M Y q j i := by
  unfold initial inRow diff at *
  split_ifs at * <;> omega

theorem initial_loopless (i : Nat) : ¬ initial M Y q i i := by
  unfold initial inRow diff
  split_ifs <;> omega

theorem initial.numeric (hi : i < M) :
    initial M Y q i j ↔ inRow M Y q (diff M i j) := by
  unfold initial inRow diff
  split_ifs <;> omega

namespace Logs

variable (H : Logs M d Y q R)
include H

theorem index_pos : 0 < d := Nat.pos_of_dvd_of_pos H.index H.positive

-- A row is a single rotation, so each entry has exactly one predecessor.
theorem exists_prev {p a : Nat} (hp : p < d) (ha : inRow M Y q a) : ∃ b, R p b a := by
  obtain ⟨c, hc⟩ := H.exists_next hp ha
  exact H.circuit p hp (fun x => ∃ b, R p b x) (fun b x h _ => ⟨b, h⟩)
    c a (H.valid hp hc).2 ha ⟨a, hc⟩

theorem prev_unique {p a b c : Nat} (hp : p < d) (h : R p a c) (k : R p b c) :
    a = b := by
  classical
  let S := inRow M Y q
  let next (x : Nat) := if hx : S x then (H.exists_next hp hx).choose else x
  have spec (x : Nat) (hx : S x) : R p x (next x) := by
    simpa [next, hx] using (H.exists_next hp hx).choose_spec
  let row : Rotation (fun _ => S) := {
    next := fun _ => next
    closed := fun _ x hx => (H.valid hp (spec x hx)).2
    cyclic := by
      intro _ x y hx hy
      apply H.circuit p hp (fun z => ∃ n : Nat, next^[n] x = z) _ x y hx hy ⟨0, rfl⟩
      rintro i j hij ⟨n, rfl⟩
      exact ⟨n+1, by
        rw [Function.iterate_succ_apply']
        exact H.unique hp (spec _ (H.valid hp hij).1) hij⟩
  }
  have ha := (H.valid hp h).1
  have hb := (H.valid hp k).1
  exact row.injective (v := p) ha hb
    ((H.unique hp (spec a ha) h).trans (H.unique hp (spec b hb) k).symm)

-- Following the next corner of a face uses rule for a numerical
-- successor and before for a letter.
theorem turn (f : derived M d R u v w) : derived M d R v w u := by
  unfold derived at *
  by_cases hv : v < M
  · rw [ite_eq_left hv] at f
    have hp := Nat.mod_lt v H.index_pos
    obtain ⟨hu', hw'⟩ := H.valid hp f
    by_cases hw : w < M
    · have ne : v ≠ w := by
        rintro rfl
        exact initial_loopless v ((initial.numeric hv).mpr hw')
      have h := H.rule hp f ((diff_lt hv).mpr hw)
      rw [diff_row H.index hv hw, ← diff_reverse hv hw ne, diff_cancel hv hw] at h
      rwa [ite_eq_left hw]
    · have letter : diff M v w = w := by simp [diff, Nat.le_of_not_gt hw]
      rw [letter] at f
      obtain ⟨ha, h⟩ := H.before hp f (Nat.le_of_not_gt hw)
      have hu := (diff_lt hv).mp ha
      have ne : v ≠ u := by
        rintro rfl
        exact initial_loopless v ((initial.numeric hv).mpr hu')
      rw [diff_row H.index hv hu, ← diff_reverse hv hu ne] at h
      rw [ite_eq_right hw]
      exact ⟨hv, hu, h⟩
  · rw [ite_eq_right hv] at f
    rw [ite_eq_left f.2.1, show diff M w v = v by simp [diff, Nat.le_of_not_gt hv]]
    exact f.2.2

theorem edge : initial M Y q u v ↔ ∃ w, derived M d R u v w := by
  constructor
  · intro e
    by_cases hv : v < M
    · obtain ⟨b, hb⟩ := H.exists_next (Nat.mod_lt v H.index_pos)
        ((initial.numeric hv).mp (initial_symm e))
      exact ⟨advance M v b, by simp [derived, hv, diff_advance hv, hb]⟩
    · have hu : u < M := by unfold initial at e; omega
      obtain ⟨a, ha⟩ := H.exists_prev (Nat.mod_lt u H.index_pos) ((initial.numeric hu).mp e)
      refine ⟨advance M u a, H.turn ?_⟩
      simp [derived, hu, diff_advance hu, ha]
  · rintro ⟨w, f⟩
    apply initial_symm
    unfold derived at f
    split at f
    · rename_i hv
      exact (initial.numeric hv).mpr (H.valid (Nat.mod_lt v H.index_pos) f).1
    · rename_i hv
      have h := (H.valid (Nat.mod_lt w H.index_pos) f.2.2).1
      exact .inr ⟨Nat.le_of_not_gt hv, by unfold inRow at h; omega, f.1⟩

theorem unique_face (f : derived M d R u v w) (g : derived M d R u v x) : w = x := by
  by_cases hv : v < M
  · simp only [derived, hv, ↓reduceIte] at f g
    have he := H.unique (Nat.mod_lt v H.index_pos) f g
    simpa only [advance_diff hv] using congrArg (advance M v) he
  · have hu : u < M := by
      unfold derived at f
      rw [ite_eq_right hv] at f
      exact f.1
    have a := H.turn (H.turn f)
    have b := H.turn (H.turn g)
    simp only [derived, hu, ↓reduceIte] at a b
    have he := H.prev_unique (Nat.mod_lt u H.index_pos) a b
    simpa only [advance_diff hu] using congrArg (advance M u) he

/-- Each row gives a local rotation, and the prescribed turns close in triangles. -/
theorem tri : Tri (initial M Y q) (derived M d R) := by
  refine ⟨fun e => initial_symm e, initial_loopless, H.edge, fun f => H.turn f,
    fun f g => H.unique_face f g, ?_⟩
  intro v P step u w hu hw pu
  by_cases hv : v < M
  · -- Translation by v carries the circuit in row v mod d to the rotation at v.
    have closed (a b) (h : R (v%d) a b) (p : P (advance M v a)) : P (advance M v b) :=
      step _ _ (by simp [derived, hv, diff_advance hv, h]) p
    have hc := H.circuit (v%d) (Nat.mod_lt v H.index_pos)
      (fun a => P (advance M v a)) closed _ _
      ((initial.numeric hv).mp hu) ((initial.numeric hv).mp hw)
    simpa only [advance_diff hv] using hc (by simpa only [advance_diff hv] using pu)
  · -- At a letter the specified steps run in the inverse rotation.
    unfold initial at hu hw
    have hy : M ≤ v := Nat.le_of_not_gt hv
    have hv' : v < M+Y := by omega
    have closed (i b) (hi : i < M) (h : R (i%d) v b) (p : ¬ P i) :
        ¬ P (advance M i b) := by
      have hb : b < M := by
        by_contra! hb
        exact hv (H.before (Nat.mod_lt i H.index_pos) h hb).1
      have hz : advance M i b < M := by
        rw [advance, ite_eq_right (Nat.not_le.mpr hb)]
        exact Nat.mod_lt _ H.positive
      exact fun hz' => p (step _ _ (by simp [derived, hv, hi, hz, diff_advance hi, h]) hz')
    by_contra hn
    exact H.letters v hy hv' (fun i => ¬ P i) closed w u (by omega) (by omega) hn pu

end Logs
end Genus
end

/-! ## Rails, rungs and passages -/

@[expose] public section
namespace Genus

/-- All currents are represented in [1,M). The lower rail for residue 10
is shifted by M so that the same formulas apply throughout. -/
structure Ladder where
  M : Nat
  m : Nat
  c : Nat
  u : Nat
  l : Nat
  deriving Repr

namespace Ladder
variable (L : Ladder)

def U (i : Nat) :=
  if i%2 = 0 then L.u+i/2 else L.u+L.c-1-i/2

def V (i : Nat) :=
  if i%2 = 0 then L.l-i/2 else L.l-L.c+1+i/2

-- Index columns from zero. At an even index the rung has negative sign.
def rung (i : Nat) :=
  if i%2 = 0 then L.M-(L.c-1-i) else L.c-1-i

structure Good : Prop where
  height : L.m < L.c
  width : L.c < L.M
  top : 0 < L.u
  topEnd : L.u + L.c ≤ L.M
  bottom : L.c ≤ L.l
  bottomEnd : L.l < L.M

def column (i : Nat) : List (Nat × Nat) :=
  let M := L.M
  let a := L.U i
  let b := L.V i
  let x := L.U (i+1)
  let y := L.V (i+1)
  let r := L.rung i
  [(a,r), (r,y), (b,M-r), (M-r,x), (M-x,M-a), (M-y,M-b)]

def turns := (List.range L.m).flatMap L.column

def passage : List (Nat × Nat) :=
  let x := L.U L.m
  let y := L.V L.m
  [(L.u,if L.m%2=0 then x else y), (L.l,if L.m%2=0 then y else x),
   (L.M-x,L.M-L.u), (L.M-y,L.M-L.l)]

def Inside (a : Nat) : Prop := (∃ i ≤ L.m, a = L.U i ∨ a = L.V i ∨
  a = L.M-L.U i ∨ a = L.M-L.V i) ∨
  (∃ i < L.m, a = L.rung i ∨ a = L.M-L.rung i)

theorem length : L.turns.length = 6*L.m := by
  suffices ∀ j, ((List.range j).flatMap L.column).length = 6*j from this _
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [column, Nat.mul_succ]

variable {L}
theorem Good.bounds (h : L.Good) {i : Nat} (hi : i ≤ L.m) :
    0 < L.U i ∧ L.U i < L.M ∧ 0 < L.V i ∧ L.V i < L.M := by
  cases h
  unfold U V
  split_ifs <;> omega

theorem Good.rungs (h : L.Good) {i : Nat} (hi : i < L.m) :
    0 < L.rung i ∧ L.rung i < L.M := by
  cases h
  unfold rung
  split <;> omega

theorem Good.law (h : L.Good) {i : Nat} (hi : i < L.m) :
    (L.U i + L.M = L.rung i + L.U (i+1) ∧
      L.V i = L.M - L.rung i + L.V (i+1)) ∨
    (L.U i = L.rung i + L.U (i+1) ∧
      L.V i + L.M = L.M - L.rung i + L.V (i+1)) := by
  cases h
  unfold U V rung
  split_ifs <;> omega

theorem mem_turns {a b : Nat} :
    (a,b) ∈ L.turns ↔ ∃ i < L.m, (a,b) ∈ L.column i := by simp [turns]

theorem Good.rule (h : L.Good) {a b : Nat} (ht : (a,b) ∈ L.turns) :
    b < L.M ∧ (L.M-b, diff L.M b a) ∈ L.turns := by
  obtain ⟨i,hi,hmem⟩ := mem_turns.mp ht
  have h₁ := h.bounds hi.le
  have h₂ := h.bounds (i := i+1) hi
  have h₃ := h.rungs hi
  have h₄ := h.law hi
  simp only [column, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  constructor
  · omega
  apply mem_turns.mpr
  refine ⟨i,hi,?_⟩
  simp only [column, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · right; right; right; left; unfold diff; split_ifs <;> omega
  · right; right; right; right; right; unfold diff; split_ifs <;> omega
  · right; left; unfold diff; split_ifs <;> omega
  · right; right; right; right; left; unfold diff; split_ifs <;> omega
  · left; unfold diff; split_ifs <;> omega
  · right; right; left; unfold diff; split_ifs <;> omega

-- The six turns in a column connect the two forward paths across
-- the rung and carry both backward paths straight through.
def Closed (P : Nat → Prop) (ts : List (Nat × Nat)) :=
  ∀ a b, (a,b) ∈ ts → P a → P b

variable {P : Nat → Prop}

theorem column_closed (h : Closed P L.turns) {i : Nat} (hi : i < L.m) :
    (P (L.U i) → P (L.rung i)) ∧ (P (L.rung i) → P (L.V (i+1))) ∧
    (P (L.V i) → P (L.M - L.rung i)) ∧ (P (L.M - L.rung i) → P (L.U (i+1))) ∧
    (P (L.M - L.U (i+1)) → P (L.M - L.U i)) ∧
    (P (L.M - L.V (i+1)) → P (L.M - L.V i)) := by
  repeat' apply And.intro
  all_goals exact h _ _ (mem_turns.mpr ⟨i,hi,by simp [column]⟩)

theorem cross (h : Closed P L.turns) (i : Nat) (hi : i ≤ L.m) :
    (P L.u → P (if i%2 = 0 then L.U i else L.V i)) ∧
    (P L.l → P (if i%2 = 0 then L.V i else L.U i)) := by
  induction i with
  | zero => simp [U,V]
  | succ i ih =>
    have ⟨a,b,c,d,_⟩ := column_closed h (i := i) hi
    have hi' := ih (by omega)
    split_ifs at * <;> first | omega | exact ⟨fun v => d (c (hi'.1 v)), fun v => b (a (hi'.2 v))⟩
                                         | exact ⟨fun v => b (a (hi'.1 v)), fun v => d (c (hi'.2 v))⟩

theorem back (h : Closed P L.turns) {i j : Nat} (hij : i ≤ j) (hj : j ≤ L.m) :
    (P (L.M-L.U j) → P (L.M-L.U i)) ∧ (P (L.M-L.V j) → P (L.M-L.V i)) := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨id,id⟩
  | succ j _ ih =>
    have ⟨_,_,_,_,a,b⟩ := column_closed h (i := j) hj
    exact ⟨fun v => (ih (by omega)).1 (a v), fun v => (ih (by omega)).2 (b v)⟩

theorem compress (h : Closed P L.turns) : Closed P L.passage := by
  have ⟨a,b⟩ := cross h L.m le_rfl
  have ⟨c,d⟩ := back h (i := 0) (j := L.m) (Nat.zero_le _) le_rfl
  intro x y hxy
  simp only [passage,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hxy
  rcases hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  exact a
  exact b
  simpa [U] using c
  simpa [V] using d

theorem through (h : Closed P L.turns) {i : Nat} (hi : i ≤ L.m) :
    (P (L.U i) → P (L.U L.m) ∨ P (L.V L.m)) ∧
    (P (L.V i) → P (L.U L.m) ∨ P (L.V L.m)) := by
  induction hi using Nat.decreasingInduction with
  | self => exact ⟨Or.inl, Or.inr⟩
  | of_succ i hi ih =>
    have ⟨a,b,c,d,_⟩ := column_closed h hi
    exact ⟨fun v => ih.2 (b (a v)), fun v => ih.1 (d (c v))⟩

theorem inside_closed (h : Closed P L.turns) (Q : Prop)
    (hu : P L.u ↔ Q) (hl : P L.l ↔ Q)
    (hx : P (L.U L.m) ↔ Q) (hy : P (L.V L.m) ↔ Q)
    (nu : P (L.M-L.u) ↔ Q) (nl : P (L.M-L.l) ↔ Q)
    (nx : P (L.M-L.U L.m) ↔ Q) (ny : P (L.M-L.V L.m) ↔ Q)
    {a : Nat} (ha : L.Inside a) : P a ↔ Q := by
  have rails (i : Nat) (hi : i ≤ L.m) :
      (P (L.U i) ↔ Q) ∧ (P (L.V i) ↔ Q) ∧
      (P (L.M-L.U i) ↔ Q) ∧ (P (L.M-L.V i) ↔ Q) := by
    have p := cross h i hi
    have q := through h hi
    have r := back h (i := 0) (Nat.zero_le _) hi
    have t := back h hi le_rfl
    rw [show L.U 0 = L.u by simp [U],show L.V 0 = L.l by simp [V]] at r
    split_ifs at p <;> grind
  rcases ha with ⟨i,hi,ha⟩|⟨i,hi,ha⟩
  · have ⟨e,g,j,k⟩ := rails i hi
    rcases ha with rfl|rfl|rfl|rfl
    exact e
    exact g
    exact j
    exact k
  · have t := rails i hi.le
    have s := rails (i+1) hi
    have ⟨a,b,c,d,_⟩ := column_closed h hi
    rcases ha with rfl|rfl
    · exact ⟨fun v => s.2.1.mp (b v), fun v => a (t.1.mpr v)⟩
    · exact ⟨fun v => s.1.mp (d v), fun v => c (t.2.1.mpr v)⟩

-- Every ladder dart begins either a turn in a column or the next
-- turn after one of the four exits.
theorem source {a : Nat} (ha : L.Inside a) :
    (∃ b, (a,b) ∈ L.turns) ∨ ∃ x, (x,a) ∈ L.passage := by
  rcases ha with ⟨i,hi,h⟩|⟨i,hi,h⟩
  · rcases h with rfl|rfl|rfl|rfl
    · rcases hi.eq_or_lt with rfl|h
      · right; by_cases h : L.m%2 = 0
        · exact ⟨L.u,by simp [passage,h]⟩
        · exact ⟨L.l,by simp [passage,h]⟩
      · exact .inl ⟨L.rung i,mem_turns.mpr ⟨i,h,by simp [column]⟩⟩
    · rcases hi.eq_or_lt with rfl|h
      · right; by_cases h : L.m%2 = 0
        · exact ⟨L.l,by simp [passage,h]⟩
        · exact ⟨L.u,by simp [passage,h]⟩
      · exact .inl ⟨L.M-L.rung i,mem_turns.mpr ⟨i,h,by simp [column]⟩⟩
    · cases i with
      | zero => exact .inr ⟨L.M-L.U L.m,by simp [passage,U]⟩
      | succ j => exact .inl ⟨L.M-L.U j,mem_turns.mpr ⟨j,hi,by simp [column]⟩⟩
    · cases i with
      | zero => exact .inr ⟨L.M-L.V L.m,by simp [passage,V]⟩
      | succ j => exact .inl ⟨L.M-L.V j,mem_turns.mpr ⟨j,hi,by simp [column]⟩⟩
  · rcases h with rfl|rfl
    · exact .inl ⟨L.V (i+1),mem_turns.mpr ⟨i,hi,by simp [column]⟩⟩
    · exact .inl ⟨L.U (i+1),mem_turns.mpr ⟨i,hi,by simp [column]⟩⟩

end Ladder
end Genus
end

/-! ## Expanding one circuit -/

@[expose] public section
namespace Genus
open Finset Ladder

def alphabet (M Y q : Nat) : Finset Nat :=
  if q=0 then (range (M+Y)).erase 0
  else (((range (M+Y)).erase 0).erase q).erase (M-q)

theorem mem_alphabet {M Y q x : Nat} (hq : 2*q < M) : x ∈ alphabet M Y q ↔ inRow M Y q x := by
  unfold alphabet inRow
  split <;> simp only [mem_erase,mem_range] <;> omega

theorem card_alphabet {M Y q : Nat} (hq : 2*q < M) :
    (alphabet M Y q).card = M+Y-(if q=0 then 1 else 3) := by
  have hz : 0 ∈ range (M+Y) := mem_range.mpr (by omega)
  unfold alphabet
  split
  · rw [card_erase_of_mem hz,card_range]
  · have hq' : q ∈ (range (M+Y)).erase 0 := mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩
    have ht : M-q ∈ ((range (M+Y)).erase 0).erase q :=
      mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩⟩
    rw [card_erase_of_mem ht,card_erase_of_mem hq',card_erase_of_mem hz,card_range]
    omega

abbrev Turns := List (Nat × Nat)

/-- The exterior turns, with each ladder passage counted as one step,
form a single closed walk. -/
structure Tour (E : Turns) : Prop where
  follows : ∀ {x y}, (x,y) ∈ E → ∃ z, (y,z) ∈ E
  same : ∀ {P : Nat → Prop}, Closed P E → ∀ {a b x y}, (a,b) ∈ E → (x,y) ∈ E → (P a ↔ P x)

structure Row (L : Ladder) (Y q : Nat) (E : Turns) : Prop where
  gap : 2*q < L.M
  size : E.length + 6*L.m = L.M+Y-(if q=0 then 1 else 3)
  cover : ∀ a, inRow L.M Y q a → L.Inside a ∨ ∃ b, (a,b) ∈ E
  exits : ∀ {x a}, (x,a) ∈ L.passage → ∃ b, (a,b) ∈ E
  tour : Tour (E ++ L.passage)

namespace Row
variable {L : Ladder} {Y q : Nat} {E : Turns}

theorem total (H : Row L Y q E) {a : Nat} (ha : inRow L.M Y q a) :
    ∃ b, (a,b) ∈ E ++ L.turns := by
  rcases H.cover a ha with h|⟨b,hb⟩
  · rcases source h with ⟨b,hb⟩|⟨x,hx⟩
    · exact ⟨b,List.mem_append_right _ hb⟩
    · obtain ⟨b,hb⟩ := H.exits hx
      exact ⟨b,List.mem_append_left _ hb⟩
  · exact ⟨b,List.mem_append_left _ hb⟩

theorem sources (H : Row L Y q E) :
    ((E ++ L.turns).map Prod.fst).toFinset = alphabet L.M Y q ∧
    ((E ++ L.turns).map Prod.fst).Nodup := by
  let S := (E ++ L.turns).map Prod.fst
  have h : alphabet L.M Y q ⊆ S.toFinset := by
    intro a ha
    obtain ⟨b,hb⟩ := H.total ((mem_alphabet H.gap).mp ha)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(a,b),hb,rfl⟩)
  have len : S.length = (alphabet L.M Y q).card := by
    rw [card_alphabet H.gap]
    simpa [S,Ladder.length] using H.size
  have eq := eq_of_subset_of_card_le h ((List.toFinset_card_le S).trans len.le)
  refine ⟨eq.symm,?_⟩
  have hc : S.toFinset.card = S.length := by rw [← eq,len]
  exact (Multiset.toFinset_card_eq_card_iff_nodup (m := (S : Multiset Nat))).mp hc

theorem unique (H : Row L Y q E) {a b c : Nat} (h : (a,b) ∈ E ++ L.turns)
    (g : (a,c) ∈ E ++ L.turns) : b = c := by
  have hn := H.sources.2
  have eq := (List.nodup_map_iff_inj_on (hn.of_map Prod.fst)).mp hn _ h _ g rfl
  exact congrArg Prod.snd eq

theorem valid (H : Row L Y q E) {a b : Nat} (h : (a,b) ∈ E ++ L.turns) :
    inRow L.M Y q a ∧ inRow L.M Y q b := by
  have src {u v} (h : (u,v) ∈ E ++ L.turns) : inRow L.M Y q u := by
    rw [← mem_alphabet H.gap,← H.sources.1]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(u,v),h,rfl⟩)
  refine ⟨src h,?_⟩
  have aux (hb : L.Inside b) : inRow L.M Y q b := by
    rcases source hb with ⟨c,hc⟩|⟨x,hx⟩
    · exact src (List.mem_append_right _ hc)
    obtain ⟨c,hc⟩ := H.exits hx
    exact src (List.mem_append_left _ hc)
  rcases List.mem_append.mp h with he|hl
  · obtain ⟨c,hc⟩ := H.tour.follows (List.mem_append_left _ he)
    rcases List.mem_append.mp hc with hc|hc
    · exact src (List.mem_append_left _ hc)
    apply aux
    left
    simp only [passage,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hc
    rcases hc with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
    · exact ⟨0,Nat.zero_le _,by simp [U]⟩
    · exact ⟨0,Nat.zero_le _,by simp [V]⟩
    · exact ⟨L.m,le_rfl,by simp⟩
    · exact ⟨L.m,le_rfl,by simp⟩
  obtain ⟨i,hi,hm⟩ := mem_turns.mp hl
  apply aux
  simp only [column,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hm
  rcases hm with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
  · exact .inr ⟨i,hi,by simp⟩
  · exact .inl ⟨i+1,hi,by simp⟩
  · exact .inr ⟨i,hi,by simp⟩
  · exact .inl ⟨i+1,hi,by simp⟩
  · exact .inl ⟨i,hi.le,by simp⟩
  · exact .inl ⟨i,hi.le,by simp⟩

theorem circuit (H : Row L Y q E) (P : Nat → Prop) (s : Closed P (E ++ L.turns))
    {a b : Nat} (ha : inRow L.M Y q a) (hb : inRow L.M Y q b) (pa : P a) : P b := by
  have h : Closed P L.turns := fun x y xy => s x y (List.mem_append_right _ xy)
  have short : Closed P (E ++ L.passage) := by
    intro x y xy
    rcases List.mem_append.mp xy with he|hl
    · exact s x y (List.mem_append_left _ he)
    · exact compress h x y hl
  let Q := P L.u
  have base : (L.u, if L.m%2=0 then L.U L.m else L.V L.m) ∈ E ++ L.passage :=
    List.mem_append_right _ (by simp [passage])
  have src {x y} (hxy : (x,y) ∈ L.passage) : P x ↔ Q :=
    H.tour.same short (List.mem_append_right _ hxy) base
  have arrival {x y} (hxy : (x,y) ∈ L.passage) : P y ↔ Q := by
    obtain ⟨z,hz⟩ := H.exits hxy
    exact H.tour.same short (List.mem_append_left _ hz) base
  have pu := arrival (x := L.u) (y := if L.m%2=0 then L.U L.m else L.V L.m)
    (by simp [passage])
  have pl := arrival (x := L.l) (y := if L.m%2=0 then L.V L.m else L.U L.m)
    (by simp [passage])
  have ends : (P (L.U L.m) ↔ Q) ∧ (P (L.V L.m) ↔ Q) := by
    split_ifs at pu pl
    exact ⟨pu,pl⟩
    exact ⟨pl,pu⟩
  have top : (L.M-L.U L.m,L.M-L.u) ∈ L.passage := by simp [passage]
  have bot : (L.M-L.V L.m,L.M-L.l) ∈ L.passage := by simp [passage]
  have all (x) (hx : inRow L.M Y q x) : P x ↔ Q := by
    rcases H.cover x hx with inside|⟨y,he⟩
    · exact inside_closed h Q Iff.rfl (src (y := if L.m%2=0 then L.V L.m else L.U L.m)
        (by simp [passage])) ends.1 ends.2 (arrival top) (arrival bot) (src top) (src bot) inside
    · exact H.tour.same short (List.mem_append_left _ he) base
  exact (all b hb).mpr ((all a ha).mp pa)
end Row
end Genus
end

/-! ## Rotations at the extra vertices -/

@[expose] public section
namespace Genus

/-- The total step around the rows is ±d, or in index three becomes
±d or ±2d after multiplying by four, all modulo M. -/
def letterSum (M d S : Nat) : Prop :=
  S%M = d%M ∨ (S+d)%M = 0 ∨
    (d = 3 ∧ M%2 = 1 ∧
     ((4*S)%M = d%M ∨ (4*S+d)%M = 0 ∨ (4*S)%M = (2*d)%M ∨ (4*S+2*d)%M = 0))

instance (M d S : Nat) : Decidable (letterSum M d S) := by
  unfold letterSum
  infer_instance

/-- Each pair (p, b) prescribes the step b after the letter y in row p. -/
structure LetterWalk (M d y : Nat) (R : Rows) (L : List (Nat × Nat)) : Prop where
  rows : (L.map Prod.fst).Perm (List.range d)
  steps : ∀ p b, (p, b) ∈ L → b < M ∧ R p y b
  link : ∀ p b q c, ((p, b), (q, c)) ∈ L.zip (L.rotateLeft 1) → (p+b)%d = q
  sum : ∃ k : Nat, k * (L.map Prod.snd).sum ≡ d [MOD M]

namespace LetterWalk
variable {M d S x y p q s t : Nat} {P : Nat → Prop}

/-- Some number of complete circuits advances by d. -/
theorem multiple (hM : 0 < M) (hs : letterSum M d S) :
    ∃ k : Nat, k*S ≡ d [MOD M] := by
  have signed (a b : Nat) (h : a%M = b%M ∨ (a+b)%M = 0) :
      ∃ k : Nat, k*a ≡ b [MOD M] := by
    rcases h with h|h
    · exact ⟨1, by rw [Nat.one_mul]; exact h⟩
    refine ⟨M-1, Nat.ModEq.add_left_cancel' a ?_⟩
    rw [Nat.add_comm a ((M-1)*a), ← Nat.succ_mul, show (M-1).succ = M by omega]
    simp [Nat.ModEq, h]
  rcases hs with h|h|⟨_, odd, h⟩
  · exact signed S d (.inl h)
  · exact signed S d (.inr h)
  suffices ∃ k : Nat, k*(4*S) ≡ d [MOD M] by
    obtain ⟨k, hk⟩ := this
    exact ⟨k*4, by rw [Nat.mul_assoc]; exact hk⟩
  rcases h with h|h|h
  · exact signed (4*S) d (.inl h)
  · exact signed (4*S) d (.inr h)
  obtain ⟨k, hk⟩ := signed (4*S) (2*d) h
  refine ⟨(M/2+1)*k, ?_⟩
  rw [Nat.mul_assoc]
  apply (hk.mul_left (M/2+1)).trans
  rw [← Nat.mul_assoc, show (M/2+1)*2 = M+1 by omega, Nat.succ_mul]
  exact Nat.ModEq.modulus_mul_add

/-- If S/d and M/d are coprime, repeated laps advance by d modulo M. -/
theorem multiple_of_coprime (hd : d ∣ M) (hS : d ∣ S) (hM : 0 < M)
    (hc : Nat.Coprime (S/d) (M/d)) : ∃ k : Nat, k*S ≡ d [MOD M] := by
  have hm := Nat.div_pos (Nat.le_of_dvd hM hd) (Nat.pos_of_dvd_of_pos hd hM)
  let f (i : Fin (M/d)) : Fin (M/d) := ⟨(i.val * (S/d)) % (M/d), Nat.mod_lt _ hm⟩
  have inj : Function.Injective f := by
    intro i j hij
    have h : i.val * (S/d) ≡ j.val * (S/d) [MOD M/d] := congrArg Fin.val hij
    exact Fin.ext ((Nat.ModEq.cancel_right_of_coprime hc.symm h).eq_of_lt_of_lt i.isLt j.isLt)
  obtain ⟨k, hk⟩ := Finite.surjective_of_injective inj (⟨1%(M/d), Nat.mod_lt _ hm⟩ : Fin (M/d))
  have h : k.val * (S/d) ≡ 1 [MOD M/d] := congrArg Fin.val hk
  refine ⟨k.val, ?_⟩
  simpa only [Nat.mul_assoc, Nat.div_mul_cancel hS, Nat.one_mul, Nat.div_mul_cancel hd]
    using h.mul_right' d

-- Two labels in the same row differ by a multiple of d. Add M*x
-- to the target so that the difference is nonnegative.
private theorem sameRow (hM : 0 < M) (hd : d ∣ M) (hs : ∃ k : Nat, k*S ≡ d [MOD M])
    (h : x ≡ y [MOD d]) : ∃ k : Nat, x + k*S ≡ y [MOD M] := by
  have e : M*x + y ≡ y [MOD M] := Nat.ModEq.modulus_mul_add
  have le : x ≤ M*x + y := (Nat.le_mul_of_pos_left x hM).trans (Nat.le_add_right _ _)
  obtain ⟨n, hn⟩ := (h.trans (e.of_dvd hd).symm).dvd'
  obtain ⟨m, hm⟩ := hs
  refine ⟨n*m, ?_⟩
  rw [Nat.mul_assoc]
  apply ((hm.mul_left n).add_left x).trans
  rw [Nat.mul_comm n d, ← hn, Nat.add_sub_of_le le]
  exact e

-- Work with unreduced labels. A passage from row p to row q adds s.
private def passage (d : Nat) (P : Nat → Prop) (p q s : Nat) : Prop :=
  ∀ i, i%d = p → P i → (i+s)%d = q ∧ P (i+s)

private theorem join (a : passage d P p q s) (b : passage d P q y t) :
    passage d P p y (s+t) := by
  intro i hi h
  rw [← Nat.add_assoc]
  exact b _ (a i hi h).1 (a i hi h).2

private theorem laps (a : passage d P p p s) (n : Nat) : passage d P p p (n*s) := by
  induction n with
  | zero => rw [Nat.zero_mul]; exact fun _ eq h => ⟨eq, h⟩
  | succ n ih =>
    rw [Nat.succ_mul]
    exact join ih a

-- Along a list of steps one can stop at any listed row, then resume
-- there to reach the end of the list.
private theorem traverse (z : Nat × Nat) (r : Nat × Nat) (L : List (Nat × Nat))
    (link : ∀ a b, (a, b) ∈ (r::L).zip (L ++ [z]) → passage d P a.1 b.1 a.2) :
    passage d P r.1 z.1 ((r::L).map Prod.snd).sum ∧
      ∀ a ∈ r::L, ∃ m n, passage d P r.1 a.1 m ∧ passage d P a.1 z.1 n := by
  induction L generalizing r with
  | nil =>
    have h := link r z (by simp)
    refine ⟨by simpa using h, ?_⟩
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact ⟨0, _, fun _ eq h => ⟨eq, h⟩, h⟩
  | cons b L ih =>
    have first := link r b (by simp)
    obtain ⟨last, stop⟩ := ih b (fun a c h => link a c (by simp [h]))
    have all := join first last
    refine ⟨by simpa only [List.map_cons, List.sum_cons] using all, ?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact ⟨0, _, fun _ eq h => ⟨eq, h⟩, all⟩
    obtain ⟨m, n, go, rest⟩ := stop a ha
    exact ⟨_, n, join first go, rest⟩

private theorem rotate (r : Nat × Nat) (L : List (Nat × Nat)) :
    (r::L).rotateLeft 1 = L ++ [r] := by
  cases L with
  | nil => rfl
  | cons b L =>
    unfold List.rotateLeft
    rw [ite_eq_right (by simp), Nat.mod_eq_of_lt (by simp)]
    rfl

end LetterWalk

open LetterWalk

/-- The inverse turns through each letter form a single cycle. -/
theorem letter_cycle {M d Y : Nat} {R : Rows} (hM : 0 < M) (hd : 0 < d) (hdiv : d ∣ M)
    (walks : ∀ y, M ≤ y → y < M+Y → ∃ L, LetterWalk M d y R L) :
    ∀ y, M ≤ y → y < M+Y → ∀ P : Nat → Prop,
      (∀ i b, i < M → R (i%d) y b → P i → P (advance M i b)) →
      ∀ i j, i < M → j < M → P i → P j := by
  intro y hy hy' P step i j hi hj pi
  obtain ⟨L, h⟩ := walks y hy hy'
  have entry (x : Nat) : ∃ a ∈ L, a.1 = x%d :=
    List.mem_map.mp (h.rows.mem_iff.mpr (List.mem_range.mpr (Nat.mod_lt x hd)))
  obtain ⟨a, ha, ea⟩ := entry i
  obtain ⟨b, hb, eb⟩ := entry j
  let Q := fun k => P (k%M)
  have link (u v : Nat × Nat) (huv : (u, v) ∈ L.zip (L.rotateLeft 1)) :
      passage d Q u.1 v.1 u.2 := by
    obtain ⟨lt, turn⟩ := h.steps u.1 u.2 (List.of_mem_zip huv).1
    intro k hk pk
    constructor
    · rw [← Nat.mod_add_mod, hk, h.link _ _ _ _ huv]
    · rw [← hk, ← Nat.mod_mod_of_dvd k hdiv] at turn
      have ht := step (k%M) u.2 (Nat.mod_lt _ hM) turn pk
      rwa [advance, ite_eq_right (Nat.not_le.mpr lt), Nat.mod_add_mod] at ht
  cases L with
  | nil => simp at ha
  | cons r L =>
    rw [rotate] at link
    obtain ⟨round, stop⟩ := traverse r r L link
    -- Go from i to the first row and then to the row of j.
    -- Insert complete laps at the first row to reach j itself.
    obtain ⟨_, m, _, toHead⟩ := stop a ha
    obtain ⟨n, _, fromHead, _⟩ := stop b hb
    have qi : Q i := by simpa [Q, Nat.mod_eq_of_lt hi]
    obtain ⟨row, hold⟩ := toHead i ea.symm qi
    have near : i + m + n ≡ j [MOD d] := ((fromHead _ row hold).1.trans eb)
    obtain ⟨k, hk⟩ := sameRow hM hdiv h.sum near
    obtain ⟨row', hold'⟩ := laps round k _ row hold
    have done := (fromHead _ row' hold').2
    unfold Q at done
    rw [Nat.add_right_comm, show _ = _ from hk, Nat.mod_eq_of_lt hj] at done
    exact done

end Genus
end

/-! ## Checking an infinite family by its coefficients -/

@[expose] public section
namespace Genus

/-- b+k*t, with t ranging over the natural numbers. -/
structure Form where
  b : Nat
  k : Nat
  deriving DecidableEq, Repr, Inhabited

namespace Form
def eval (t : Nat) (x : Form) := x.b+x.k*t
def const (a : Nat) : Form := ⟨a,0⟩
def add (x y : Form) : Form := ⟨x.b+y.b,x.k+y.k⟩
def mul (c : Nat) (x : Form) : Form := ⟨c*x.b,c*x.k⟩
def lt (x y : Form) : Bool := x.b < y.b && x.k ≤ y.k

variable {x y : Form} {t : Nat}
@[simp] theorem evConst (t a : Nat) : eval t (const a) = a := by simp [eval,const]
@[simp] theorem evAdd (t : Nat) (x y : Form) :
    eval t (add x y) = eval t x + eval t y := by simp [eval,add, Nat.add_mul]; omega
@[simp] theorem evMul (t a : Nat) (x : Form) :
    eval t (mul a x) = a * eval t x := by simp [eval,mul,Nat.mul_add,Nat.mul_assoc]
theorem evLt (h : lt x y) : eval t x < eval t y := by
  simp only [lt,Bool.and_eq_true,decide_eq_true_eq] at h
  exact Nat.add_lt_add_of_lt_of_le h.1 (Nat.mul_le_mul_right _ h.2)
theorem evMod {d : Nat} (h : x.k % d = 0) : eval t x % d = x.b % d := by
  simp [eval,Nat.add_mod,Nat.mul_mod,h]
end Form

namespace Certificate
open Form

abbrev Arcs := List (Form × Form)

def values (t : Nat) (xs : Arcs) : Turns :=
  xs.map fun (x,y) => (eval t x,eval t y)

def band (a : Form) := (a,add a (const 1))

/-- Interval endpoints cancel, including when an interval is empty. -/
def partition (N : Form) (xs : Arcs) : Bool :=
  (N :: xs.map Prod.fst).isPerm (const 1 :: xs.map Prod.snd)

theorem partition_hit {N : Form} {xs : Arcs} (h : partition N xs) (t a : Nat)
    (ha : 1 ≤ a) (hb : a < eval t N) :
    ∃ v ∈ xs, eval t v.1 ≤ a ∧ a < eval t v.2 := by
  have pm := List.isPerm_iff.mp h
  let test := fun x => decide (eval t x ≤ a)
  have count := pm.countP_eq test
  simp [test,ha,Nat.not_le.mpr hb,List.countP_map] at count
  by_contra! bad
  have le : xs.countP (fun p => decide (eval t p.1 ≤ a)) ≤
      xs.countP (fun p => decide (eval t p.2 ≤ a)) := by
    clear count pm h
    induction xs with
    | nil => simp
    | cons p xs ih =>
      have rest := ih (fun v hv => bad v (by simp [hv]))
      have first := bad p (by simp)
      simp only [List.countP_cons,decide_eq_true_eq]
      split_ifs <;> omega
  simp only [Function.comp_def] at count
  omega

-- The order in which the circuit visits the exterior turns.
def circuit : List Form → Arcs
  | [] => []
  | a::xs => (a::xs).zip (xs++[a])

theorem in_path (a : Form) (xs : List Form) :
    ((a::xs).zip (xs++[a])).map Prod.fst = a::xs ∧
    ((a::xs).zip (xs++[a])).map Prod.snd = xs++[a] := by
  suffices ∀ (u v : List Form), u.length = v.length →
      (u.zip v).map Prod.fst = u ∧ (u.zip v).map Prod.snd = v by apply this; simp
  intro u
  induction u with
  | nil => intro v; cases v <;> simp
  | cons a u ih =>
    rintro (_|⟨b,v⟩) h
    · simp at h
    simp only [List.length_cons,Nat.succ.injEq] at h
    simp [(ih v h).1,(ih v h).2]

theorem propagation {P : Form → Prop} {a b : Form} {xs : List Form}
    (h : ∀ u v, (u,v) ∈ (a::xs).zip (xs++[b]) → P u → P v) :
    (P a → P b) ∧ ∀ x ∈ xs, (P a → P x) ∧ (P x → P b) := by
  induction xs generalizing a with
  | nil => exact ⟨h a b (by simp),by simp⟩
  | cons x xs ih =>
    have e := h a x (by simp)
    have ⟨f,g⟩ := ih (a := x) (fun u v hu => h u v (by simp [hu]))
    refine ⟨f ∘ e,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact ⟨e,f⟩
    exact ⟨(g _ hy).1 ∘ e,(g _ hy).2⟩

theorem tour {xs : List Form} {E : Arcs} (h : E.isPerm (circuit xs)) (t : Nat) :
    Tour (values t E) := by
  have pm := (List.isPerm_iff.mp h).map (fun p => (eval t p.1,eval t p.2))
  have mem {x y : Nat} : (x,y) ∈ values t E ↔
      ∃ a b, (a,b) ∈ circuit xs ∧ eval t a = x ∧ eval t b = y := by
    rw [values,pm.mem_iff]
    simp
  cases xs with
  | nil => constructor <;> intros <;> simp [mem,circuit] at *
  | cons a xs =>
    have eq : circuit (a::xs) = (a::xs).zip (xs++[a]) := rfl
    have ⟨starts,ends⟩ := in_path a xs
    constructor
    · intro x y xy
      obtain ⟨u,v,hv,rfl,rfl⟩ := mem.mp xy
      rw [eq] at hv
      have h' : v ∈ xs++[a] := by rw [← ends]; exact List.mem_map.mpr ⟨_,hv,rfl⟩
      have h'' : v ∈ ((a::xs).zip (xs++[a])).map Prod.fst := by
        rw [starts]; simpa [or_comm] using h'
      obtain ⟨⟨v',w⟩,hw,he⟩ := List.mem_map.mp h''
      change v' = v at he
      subst v'
      exact ⟨eval t w, mem.mpr ⟨v,w,eq.symm ▸ hw,rfl,rfl⟩⟩
    · intro P cl x y u v hxy huv
      have p := propagation (P := fun x => P (eval t x)) (a := a) (b := a) (xs := xs)
        fun i j h => cl _ _ (mem.mpr ⟨i,j,eq.symm ▸ h,rfl,rfl⟩)
      have f : ∀ i j, (i,j) ∈ values t E → (P (eval t a) ↔ P i) := by
        intro i j hij
        obtain ⟨z,w,hw,rfl,rfl⟩ := mem.mp hij
        rw [eq] at hw
        have hz : z ∈ a::xs := by rw [← starts]; exact List.mem_map.mpr ⟨_,hw,rfl⟩
        rcases List.mem_cons.mp hz with rfl|hz
        · rfl
        exact ⟨(p.2 z hz).1,(p.2 z hz).2⟩
      exact (f _ _ hxy).symm.trans (f _ _ huv)

-- Half-open intervals of currents on the rungs and the two rails.
def half (L : Ladder) : Turns :=
  [(L.c-L.m,L.c),
   (L.u,L.u+L.m/2+1), (L.u+L.c-(L.m+1)/2,L.u+L.c),
   (L.l-L.c+1,L.l-L.c+(L.m+1)/2+1), (L.l-L.m/2,L.l+1)]

def bands (L : Ladder) : Turns :=
  half L ++ (half L).map fun p => (L.M+1-p.2,L.M+1-p.1)

theorem halfInside (L : Ladder) (h : L.Good) {p : Nat × Nat} (hp : p ∈ half L)
    {x : Nat} (lo : p.1 ≤ x) (hi : x < p.2) :
    L.Inside x ∧ L.Inside (L.M-x) := by
  cases h
  simp only [half,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl <;> dsimp at lo hi
  · let i := L.c-1-x
    have ha : i < L.m := by unfold i; omega
    have he : L.rung i = x ∨ L.rung i = L.M-x := by unfold Ladder.rung i; split <;> omega
    exact ⟨.inr ⟨i,ha,by omega⟩,.inr ⟨i,ha,by omega⟩⟩
  · let i := 2*(x-L.u)
    have ha : i ≤ L.m := by unfold i; omega
    have he : L.U i = x := by unfold Ladder.U i; split <;> omega
    exact ⟨.inl ⟨i,ha,by simp [he]⟩,.inl ⟨i,ha,by simp [he]⟩⟩
  · let i := 2*(L.u+L.c-1-x)+1
    have ha : i ≤ L.m := by unfold i; omega
    have he : L.U i = x := by unfold Ladder.U i; split <;> omega
    exact ⟨.inl ⟨i,ha,by simp [he]⟩,.inl ⟨i,ha,by simp [he]⟩⟩
  · let i := 2*(x-(L.l-L.c+1))+1
    have ha : i ≤ L.m := by unfold i; omega
    have he : L.V i = x := by unfold Ladder.V i; split <;> omega
    exact ⟨.inl ⟨i,ha,by simp [he]⟩,.inl ⟨i,ha,by simp [he]⟩⟩
  · let i := 2*(L.l-x)
    have ha : i ≤ L.m := by unfold i; omega
    have he : L.V i = x := by unfold Ladder.V i; split <;> omega
    exact ⟨.inl ⟨i,ha,by simp [he]⟩,.inl ⟨i,ha,by simp [he]⟩⟩

theorem bandInside (L : Ladder) (h : L.Good) {p : Nat × Nat} (hp : p ∈ bands L)
    {x : Nat} (lo : p.1 ≤ x) (hi : x < p.2) : L.Inside x := by
  rcases List.mem_append.mp hp with h'|h'
  · exact (halfInside L h h' lo hi).1
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h'
  dsimp at lo hi
  have h₁ : 0 < q.1 := by
    have hc := h.height
    have hu := h.top
    have hl := h.bottom
    simp only [half,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega
  have z := (halfInside L h hq (x := L.M-x) (by omega) (by omega)).2
  rwa [show L.M-(L.M-x)=x by omega] at z

structure Layout where
  M : Form
  Y : Nat
  d : Nat
  q : Form
  m : Form
  c : Form
  u : Form
  l : Form
  paths : Arcs
  intervals : Arcs
  deriving Inhabited

def Layout.ladder (D : Layout) (t : Nat) : Ladder :=
  ⟨eval t D.M,eval t D.m,eval t D.c,eval t D.u,eval t D.l⟩

def Layout.missing (D : Layout) : List Form :=
  if D.q.b = 0 then [] else [D.q,⟨D.M.b-D.q.b,D.M.k-D.q.k⟩]

structure Matches (D : Layout) (t : Nat) : Prop where
  good : (D.ladder t).Good
  index : 0 < D.d ∧ D.d ∣ eval t D.M
  gap : 2*eval t D.q < eval t D.M
  skips : (D.missing.map (eval t)) =
    if eval t D.q = 0 then [] else [eval t D.q,eval t D.M-eval t D.q]
  paths : values t D.paths = (D.ladder t).passage
  intervals : values t D.intervals = bands (D.ladder t)
  large : 3 ≤ D.M.b
  growth : D.M.k = 6*D.m.k

def rowCheck (D : Layout) (E : Arcs) (order : List Form) : Bool :=
  E.length + 6*D.m.b == D.M.b+D.Y-(1+D.missing.length) &&
  D.paths.all (fun p => (E.map Prod.fst).contains p.2) &&
  (E++D.paths).isPerm (circuit order) &&
  partition (add D.M (const D.Y))
    (D.intervals ++ (((E.map Prod.fst).diff (D.paths.map Prod.snd) ++ D.missing).map band))

theorem row_sound {D : Layout} {t : Nat} {E : Arcs} {order : List Form}
    (h : Matches D t) (check : rowCheck D E order) :
    Row (D.ladder t) D.Y (eval t D.q) (values t E) := by
  simp only [rowCheck,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.contains_iff_mem] at check
  obtain ⟨⟨⟨size,exits⟩,walk⟩,cover⟩ := check
  refine ⟨h.gap,?_,?_,?_,?_⟩
  · have len := congrArg List.length h.skips
    have large := h.large
    simp only [Layout.ladder,values,List.length_map,eval,h.growth, Nat.mul_assoc] at len ⊢
    by_cases he : D.q.b + D.q.k*t = 0 <;> simp only [he,↓reduceIte,List.length_nil,List.length_cons] at len ⊢ <;> omega
  · intro a ha
    have lo : 1 ≤ a := by
      have hm := h.gap
      unfold inRow Layout.ladder at ha
      dsimp at ha
      omega
    have hi : a < eval t (add D.M (const D.Y)) := by
      simp only [inRow,Layout.ladder] at ha
      simp only [evAdd,evConst]
      omega
    obtain ⟨p,hp,hp₁,hp₂⟩ := partition_hit cover t a lo hi
    rcases List.mem_append.mp hp with hp|hp
    · left
      apply bandInside _ h.good (p := (eval t p.1,eval t p.2)) _ hp₁ hp₂
      rw [← h.intervals]
      exact List.mem_map.mpr ⟨p,hp,rfl⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    simp only [band,evAdd,evConst] at hp₁ hp₂
    have he : eval t v = a := by omega
    rcases List.mem_append.mp hv with hv|hv
    · obtain ⟨⟨x,y⟩,he',rfl⟩ := List.mem_map.mp (List.diff_subset _ _ hv)
      right
      exact ⟨eval t y,List.mem_map.mpr ⟨(x,y),he',Prod.ext he rfl⟩⟩
    have hh : a ∈ D.missing.map (eval t) := List.mem_map.mpr ⟨v,hv,he⟩
    rw [h.skips] at hh
    simp only [inRow,Layout.ladder] at ha
    have hm := h.gap
    split at hh <;> simp at hh; omega
  · intro x a hx
    rw [← h.paths] at hx
    obtain ⟨p,hp,ep⟩ := List.mem_map.mp hx
    obtain ⟨v,hv,ev⟩ := List.mem_map.mp (exits p hp)
    have he : eval t v.1 = a := (congrArg (eval t) ev).trans (congrArg Prod.snd ep)
    exact ⟨eval t v.2,List.mem_map.mpr ⟨v,hv,Prod.ext he rfl⟩⟩
  · rw [← h.paths,show values t E ++ values t D.paths = values t (E++D.paths) by
      simp [values]]
    exact tour walk t
end Certificate
end Genus
end

/-! ## Checking the turns outside the ladder -/

@[expose] public section
namespace Genus.Certificate
open Form

def sub (x y : Form) : Form := ⟨x.b-y.b,x.k-y.k⟩

def nextRow (d p : Nat) (a : Form) := (p+a.b)%d

theorem evRow {d p t : Nat} {a : Form} (h : a.k % d = 0) :
    (p+eval t a)%d = nextRow d p a := by
  rw [Nat.add_mod,evMod h,← Nat.add_mod]
  rfl

-- An arc a → b in row p with numerical b gives an arc
-- -b → a-b in row p+b. A letter in place of a stays fixed.
def ruleCheck (D : Layout) (E : Nat → Arcs) (p : Nat) (e : Form × Form) : Bool :=
  let (a,b) := e
  let M := D.M
  let d := D.d
  if lt b M then
    b.k%d == 0 && (E (nextRow d p b)).any fun (x,y) =>
      add b x == M &&
      ((lt a M && (add b y == a || (lt a b && add b y == add a M))) ||
       (a.b ≥ M.b && a.k ≥ M.k && y == a))
  else
    b.b ≥ M.b && b.k ≥ M.k && lt a M && a.k%d == 0 &&
      (E (nextRow d p a)).any fun (x,y) => x == b && add a y == M

def rows (D : Layout) (E : Nat → Arcs) (t : Nat) : Rows :=
  fun p a b => (a,b) ∈ values t (E p) ++ (D.ladder t).turns

variable {D : Layout} {E : Nat → Arcs} {p t : Nat} {a b : Form}

theorem outside (h : (a,b) ∈ E p) :
    rows D E t p (eval t a) (eval t b) :=
  List.mem_append_left _ (List.mem_map.mpr ⟨(a,b),h,rfl⟩)

theorem evGe {x y : Form} (h : x.b ≥ y.b) (k : x.k ≥ y.k) :
    eval t x ≥ eval t y := Nat.add_le_add h (Nat.mul_le_mul_right _ k)

theorem rule_sound (ok : ruleCheck D E p (a,b)) :
    let x := eval t a
    let y := eval t b
    let M := eval t D.M
    (y < M → rows D E t ((p+y)%D.d) (M-y) (diff M y x)) ∧
    (M ≤ y → x < M ∧ rows D E t ((p+x)%D.d) y (M-x)) := by
  dsimp
  simp only [ruleCheck] at ok
  split at ok
  next lt' =>
    have bl := evLt (t := t) lt'
    simp only [Bool.and_eq_true,beq_iff_eq,List.any_eq_true,Bool.or_eq_true,
      decide_eq_true_eq] at ok
    obtain ⟨h,⟨x,y⟩,hm,eq,alt⟩ := ok
    refine ⟨fun _ => ?_,fun hy => (Nat.not_le.mpr bl hy).elim⟩
    have v := congrArg (eval t) eq
    simp only [evAdd] at v
    have he : eval t y = diff (eval t D.M) (eval t b) (eval t a) := by
      rcases alt with ⟨lo,h'|⟨lo',h'⟩⟩|⟨⟨ge,gk⟩,rfl⟩
      · have := evLt (t := t) lo
        have ht := congrArg (eval t) h'
        simp only [evAdd] at ht
        unfold diff; split_ifs <;> omega
      · have := evLt (t := t) lo'
        have ht := congrArg (eval t) h'
        simp only [evAdd] at ht
        unfold diff; split_ifs <;> omega
      · exact (ite_eq_left (evGe (x := y) (y := D.M) ge gk)).symm
    rw [evRow h, ← he, show eval t D.M - eval t b = eval t x by omega]
    exact outside hm
  next =>
    simp only [Bool.and_eq_true,beq_iff_eq,List.any_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨hb,hk⟩,lt'⟩,h⟩,⟨x,y⟩,hm,hx,he⟩ := ok
    have bl := evGe (t := t) (x := b) (y := D.M) hb hk
    refine ⟨fun hy => (Nat.not_le.mpr hy bl).elim,fun _ => ⟨evLt lt',?_⟩⟩
    have ht := congrArg (eval t) he
    simp only [evAdd] at ht
    change x = b at hx
    subst x
    rw [evRow h,show eval t D.M - eval t a = eval t y by omega]
    exact outside hm

-- Compare two forms modulo M by exhibiting a constant multiple of M.
def congruent (M x y : Form) : Bool :=
  x == add y (mul ((x.b-y.b)/M.b) M)

theorem congruent_sound {M x y : Form} (h : congruent M x y) :
    eval t x % eval t M = eval t y % eval t M := by
  have ht := congrArg (eval t) (beq_iff_eq.mp h)
  rw [ht]
  simp [evAdd,evMul]

def sumCheck (M : Form) (d : Nat) (S : Form) : Bool :=
  let plus := fun x a => congruent M x (const a)
  let minus := fun x a => congruent M (add x (const a)) (const 0)
  let W := mul 4 S
  plus S d || minus S d ||
    (d == 3 && M.b%2 == 1 && M.k%2 == 0 &&
      (plus W d || minus W d || plus W (2*d) || minus W (2*d)))

theorem sum_sound {M S : Form} {d : Nat} (h : sumCheck M d S) :
    letterSum (eval t M) d (eval t S) := by
  simp only [sumCheck,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with (h|h)|⟨⟨⟨hd,hb⟩,hk⟩,h⟩
  · left; simpa using congruent_sound (t := t) h
  · right; left; simpa using congruent_sound (t := t) h
  refine Or.inr (Or.inr ⟨hd, (evMod hk).trans hb, ?_⟩)
  rcases h with ((h|h)|h)|h
  · left; simpa using congruent_sound (t := t) h
  · right; left; simpa using congruent_sound (t := t) h
  · right; right; left; simpa using congruent_sound (t := t) h
  · right; right; right; simpa using congruent_sound (t := t) h

abbrev Walk := List (Nat × Form)

def totalStep : Walk → Form
  | [] => const 0
  | (_,b)::l => add b (totalStep l)

def steps (t : Nat) (l : Walk) := l.map (Prod.map id (eval t))

theorem totalStep_eval (l : Walk) :
    ((steps t l).map Prod.snd).sum = eval t (totalStep l) := by
  induction l with
  | nil => simp [steps,totalStep]
  | cons x xs ih =>
    simp only [steps,List.map_map] at *
    simp [totalStep,ih]

def letterCheck (D : Layout) (E : Nat → Arcs) (j : Nat) (l : Walk) : Bool :=
  (l.map Prod.fst).isPerm (List.range D.d) &&
  l.all (fun (p,b) => lt b D.M && (E p).contains (add D.M (const j),b)) &&
  (l.zip (l.rotateLeft 1)).all (fun ((p,b),(q,_)) => b.k%D.d == 0 && nextRow D.d p b == q) &&
  sumCheck D.M D.d (totalStep l)

theorem letter_sound {j : Nat} {l : Walk} (hM : 0 < eval t D.M) (ok : letterCheck D E j l) :
    LetterWalk (eval t D.M) D.d (eval t D.M + j) (rows D E t) (steps t l) := by
  simp only [letterCheck, Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,beq_iff_eq] at ok
  obtain ⟨⟨⟨hr,hs⟩,hl⟩,hu⟩ := ok
  constructor
  · simpa [steps,Function.comp_def] using List.isPerm_iff.mp hr
  · intro p b h
    obtain ⟨⟨q,a⟩,hm,he⟩ := List.mem_map.mp h
    change (q,eval t a) = (p,b) at he
    cases he
    obtain ⟨ha,hb⟩ := hs (p,a) hm
    exact ⟨evLt ha,by simpa using (outside (D := D) (t := t) hb)⟩
  · intro p b q c h
    have eq : (steps t l).rotateLeft 1 = steps t (l.rotateLeft 1) := by
      simp [steps,List.rotateLeft,List.map_drop,List.map_take,apply_ite]
      split <;> intro <;> omega
    rw [eq,steps,steps,List.zip_map] at h
    obtain ⟨⟨⟨x,y⟩,⟨z,w⟩⟩,hm,he⟩ := List.mem_map.mp h
    change ((x,eval t y),(z,eval t w)) = ((p,b),(q,c)) at he
    cases he
    obtain ⟨hk,hq⟩ := hl _ hm
    rw [evRow hk]
    exact hq
  · rw [totalStep_eval]
    exact LetterWalk.multiple hM (sum_sound hu)

theorem logs (h : Matches D t)
    (each : ∀ p, p < D.d → Row (D.ladder t) D.Y (eval t D.q) (values t (E p)))
    (law : ∀ p, p < D.d → ∀ e ∈ E p, ruleCheck D E p e)
    (letters : ∀ j, j < D.Y → ∃ l, letterCheck D E j l) :
    Logs (eval t D.M) D.d D.Y (eval t D.q) (rows D E t) := by
  have pos : 0 < eval t D.M := Nat.zero_lt_of_lt h.gap
  refine ⟨pos,h.index.2,by have := h.gap; omega,fun hp => (each _ hp).valid,
    fun hp => (each _ hp).total,fun hp => (each _ hp).unique,
    fun p hp P cl a b ha hb => (each p hp).circuit P cl ha hb,?_,?_,?_⟩
  · intro p a b hp hab hb
    rcases List.mem_append.mp hab with he|hl
    · obtain ⟨⟨x,y⟩,hm,ee⟩ := List.mem_map.mp he
      change (eval t x,eval t y) = (a,b) at ee
      cases ee
      exact (rule_sound (t := t) (law p hp (x,y) hm)).1 hb
    · exact List.mem_append_right _ (h.good.rule hl).2
  · intro p a y hp hay hy
    rcases List.mem_append.mp hay with he|hl
    · obtain ⟨⟨x,z⟩,hm,ee⟩ := List.mem_map.mp he
      change (eval t x,eval t z) = (a,y) at ee
      cases ee
      exact (rule_sound (t := t) (law p hp (x,z) hm)).2 hy
    · exact (Nat.not_le.mpr (h.good.rule hl).1 hy).elim
  · apply letter_cycle pos h.index.1 h.index.2
    intro y hy hy'
    obtain ⟨l,hl⟩ := letters (y-eval t D.M) (by omega)
    have ht := letter_sound (t := t) pos hl
    rw [Nat.add_sub_of_le hy] at ht
    exact ⟨_,ht⟩

structure Data where
  layout : Layout
  exterior : List Arcs
  trace : List (List Form)
  walks : List Walk
  deriving Inhabited

def Data.line (d : Data) (p : Nat) := d.exterior[p]?.getD []

def Data.check (d : Data) :=
  let D := d.layout
  (List.range D.d).all (fun p =>
    rowCheck D (d.line p) (d.trace[p]?.getD []) &&
    (d.line p).all (ruleCheck D d.line p)) &&
  (List.range D.Y).all (fun j => letterCheck D d.line j (d.walks[j]?.getD []))

theorem Data.surface {d : Data} (h : Matches d.layout t) (ok : d.check) :
    Tri (initial (eval t d.layout.M) d.layout.Y (eval t d.layout.q))
      (derived (eval t d.layout.M) d.layout.d (rows d.layout d.line t)) := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,List.mem_range] at ok
  exact (logs h (E := d.line)
    (fun p hp => row_sound h (ok.1 p hp).1)
    (fun p hp => (ok.1 p hp).2)
    (fun j hj => ⟨_,ok.2 j hj⟩)).tri

end Genus.Certificate
end

/-! ## Changing the numerical labels -/

@[expose] public section
namespace Genus

/-- A turn in the old row gives a face on the new labels. -/
def Renamed (M : Nat) (R : Rows) (row mul : Nat → Nat) (T : Triangles) : Prop :=
  ∀ {u v w x y : Nat}, v < M → R (row v) x y →
    mul x = diff M v u → mul y = diff M v w → T u v w

def timesFour (M x : Nat) := if x < M then (4*x)%M else x
def minusSix (M x : Nat) := if x < M then (M-(6*x)%M)%M else x

theorem Tri.rename {A B : Graph} {T : Triangles} (H : Tri A T)
    (e : Equiv.Perm Nat) (adj : ∀ i j, A i j ↔ B (e i) (e j)) :
    Tri B (fun u v w => T (e.symm u) (e.symm v) (e.symm w)) := by
  have back (i j : Nat) : B i j ↔ A (e.symm i) (e.symm j) := by simp [adj]
  constructor
  · intro i j h
    exact (back _ _).mpr (H.symm ((back _ _).mp h))
  · intro i h
    exact H.loopless _ ((back _ _).mp h)
  · intro i j
    rw [back, H.edge]
    constructor
    · rintro ⟨w, h⟩
      exact ⟨e w, by simpa⟩
    · rintro ⟨w, h⟩
      exact ⟨e.symm w, h⟩
  · exact fun h => H.turn h
  · exact fun f g => e.symm.injective (H.unique f g)
  · intro v P step u w hu hw pu
    have closed (i j) (h : T i (e.symm v) j) (p : P (e i)) : P (e j) :=
      step _ _ (by simpa using h) p
    simpa using H.cyclic (e.symm v) (fun i => P (e i)) closed _ _
      ((back _ _).mp hu) ((back _ _).mp hw) (by simpa)

namespace Rename
variable {M d Y q q' k c i j : Nat} {R : Rows}

/-- Multiply by k and translate by c on the numbers, fixing the letters. -/
def changeLabel (M k c x : Nat) := if x < M then (k*x+c)%M else x

theorem lt (hM : 0 < M) : changeLabel M k c i < M ↔ i < M := by
  unfold changeLabel
  split
  · exact iff_of_true (Nat.mod_lt _ hM) (by assumption)
  · rfl

theorem inj (hM : 0 < M) (hk : M.Coprime k) :
    Function.Injective (changeLabel M k c) := by
  intro i j he
  have iff : i < M ↔ j < M := by rw [← lt (k := k) (c := c) hM, he, lt hM]
  by_cases hi : i < M
  · have hj := iff.mp hi
    rw [changeLabel, changeLabel, ite_eq_left hi, ite_eq_left hj] at he
    exact (Nat.ModEq.cancel_left_of_coprime hk (Nat.ModEq.add_right_cancel' c he)).eq_of_lt_of_lt hi hj
  · simpa [changeLabel, hi, mt iff.mpr hi] using he

theorem bij (hM : 0 < M) (hk : M.Coprime k) :
    Function.Bijective (changeLabel M k c) := by
  refine ⟨inj hM hk, ?_⟩
  intro i
  by_cases hi : i < M
  · let f (j : Fin M) : Fin M := ⟨changeLabel M k c j, (lt hM).mpr j.isLt⟩
    have hf : Function.Injective f :=
      fun a b h => Fin.ext (inj hM hk (c := c) (congrArg Fin.val h))
    obtain ⟨j, eq⟩ := Finite.surjective_of_injective hf (⟨i, hi⟩ : Fin M)
    exact ⟨j, congrArg Fin.val eq⟩
  · exact ⟨i, by simp [changeLabel, hi]⟩

-- Translation cancels when taking differences.
theorem difference (k c : Nat) (hi : i < M) (j : Nat) :
    diff M (changeLabel M k c i) (changeLabel M k c j) =
      changeLabel M k 0 (diff M i j) := by
  have hM := Nat.zero_lt_of_lt hi
  have ei : changeLabel M k c i < M := (lt hM).mpr hi
  by_cases hj : j < M
  · have h := (diff_lt hi).mpr hj
    have hx : changeLabel M k 0 (diff M i j) < M := (lt hM).mpr h
    have eq : advance M (changeLabel M k c i) (changeLabel M k 0 (diff M i j)) =
        changeLabel M k c j := by
      rw [advance, ite_eq_right (Nat.not_le.mpr hx)]
      have a := advance_diff hi j
      rw [advance, ite_eq_right (Nat.not_le.mpr h)] at a
      simp only [changeLabel, hi, hj, h, ↓reduceIte, Nat.add_zero]
      rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_right_comm, ← Nat.mul_add,
          ← Nat.mod_add_mod, ← Nat.mul_mod_mod, a, Nat.mod_add_mod]
    rw [← eq, diff_advance ei]
  · simp [diff, changeLabel, hj, Nat.le_of_not_gt hj]

/-- The multiplier carries the old omitted pair to the new one, in either
order. Translation only changes the row assigned to each numerical vertex. -/
theorem transform (hM : 0 < M) (hk : M.Coprime k)
    (row : Nat → Nat) (hr : ∀ i, i < M → row (changeLabel M k c i) = i%d)
    (gaps :
      (changeLabel M k 0 q = q' ∧ changeLabel M k 0 (M-q) = M-q') ∨
      (changeLabel M k 0 q = M-q' ∧ changeLabel M k 0 (M-q) = q'))
    (H : Tri (initial M Y q) (derived M d R)) :
    ∃ T, Tri (initial M Y q') T ∧ Renamed M R row (changeLabel M k 0) T := by
  let e := Equiv.ofBijective (changeLabel M k c) (bij hM hk)
  have el (i : Nat) : e i < M ↔ i < M := lt hM
  have values (x : Nat) : inRow M Y q x ↔ inRow M Y q' (changeLabel M k 0 x) := by
    let f := changeLabel M k 0
    have hf : Function.Injective f := inj hM hk
    have zero : f 0 = 0 := by simp [f, changeLabel]
    have eq (y : Nat) : f x = f y ↔ x = y := hf.eq_iff
    by_cases hx : x < M
    · have fx : f x < M := (lt hM).mpr hx
      have pos : 0 < f x ↔ 0 < x := by
        have ez := eq 0
        rw [zero] at ez
        omega
      change inRow M Y q x ↔ inRow M Y q' (f x)
      simp only [inRow, hx, fx, pos, Nat.not_le.mpr hx, Nat.not_le.mpr fx,
        false_and, or_false, true_and]
      have eq₁ := eq q
      have eq₂ := eq (M-q)
      change (f q = q' ∧ f (M-q) = M-q') ∨ (f q = M-q' ∧ f (M-q) = q') at gaps
      grind only
    · simp [changeLabel, inRow, hx]
  have adj (i j : Nat) : initial M Y q i j ↔ initial M Y q' (e i) (e j) := by
    by_cases hi : i < M
    · rw [initial.numeric hi, initial.numeric ((el i).mpr hi), values]
      exact (congrArg (inRow M Y q') (difference k c hi j).symm).to_iff
    · have fixed : e i = i := by show changeLabel M k c i = i; simp [changeLabel, hi]
      simp [initial, fixed, hi, el]
  refine ⟨_, H.rename e adj, ?_⟩
  intro u v w x y hv h hx hy
  have vi := (el (e.symm v)).mp (by simpa)
  have eq (j a : Nat) (ha : changeLabel M k 0 a = diff M v j) :
      diff M (e.symm v) (e.symm j) = a := by
    apply inj hM hk (c := 0)
    rw [← difference k c vi, ha]
    change diff M (e (e.symm v)) (e (e.symm j)) = _
    simp
  have label : row v = e.symm v%d := by
    rw [← hr _ vi]
    change row v = row (e (e.symm v))
    simp
  rw [label] at h
  simp only [derived, vi, ↓reduceIte, eq _ _ hx, eq _ _ hy, h]

theorem four (odd : M%2 = 1) : M.Coprime 4 := by
  have h : Nat.Coprime 2 M := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, odd]
    decide
  exact (h.pow_left 2).symm

theorem negative (hM : 6 ≤ M) (h : M%6 = 1) : M.Coprime (M-6) := by
  have hk : Nat.Coprime 6 M := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, h]
    decide
  have h' := Nat.coprime_add_self_left.mpr ((Nat.coprime_sub_self_right hM).mpr hk)
  rwa [Nat.add_sub_of_le hM] at h'

theorem scale8 (hM : 6 ≤ M) : changeLabel M (M-6) 0 = minusSix M := by
  funext x
  unfold changeLabel minusSix
  split
  · rw [Nat.add_zero, Nat.mul_sub_right_distrib]
    apply Nat.ModEq.sub (Nat.mul_le_mul_right x hM) (Nat.le_of_lt (Nat.mod_lt _ (by omega)))
    · simp [Nat.ModEq]
    · exact (Nat.mod_modEq _ _).symm
  · rfl

end Rename

open Rename

variable {s Y : Nat} {R : Rows}

/-- For residues 4, 6 and 7 replace each numerical label i by 4i+1. -/
theorem renameJoint (H : Tri (initial (12*s+3) Y 0) (derived (12*s+3) 3 R)) :
    ∃ T, Tri (initial (12*s+3) Y 0) T ∧
      Renamed (12*s+3) R (fun v => (v+2)%3) (timesFour (12*s+3)) T := by
  apply transform (k := 4) (c := 1) (by omega) (four (by omega)) _ _ _ H
  · intro i hi
    simp only [changeLabel, hi, ↓reduceIte]
    rw [← Nat.mod_add_mod, Nat.mod_mod_of_dvd _ (show 3 ∣ 12*s+3 by omega)]
    omega
  · left
    simp [changeLabel]

/-- In residue 11 multiplication by four sends 3s+2 to -1. -/
theorem renameEleven (H : Tri (initial (12*s+9) 2 (3*s+2)) (derived (12*s+9) 3 R)) :
    ∃ T, Tri (initial (12*s+9) 2 1) T ∧
      Renamed (12*s+9) R (fun v => v%3) (timesFour (12*s+9)) T := by
  apply transform (k := 4) (c := 0) (by omega) (four (by omega)) _ _ _ H
  · intro i hi
    simp only [changeLabel, hi, ↓reduceIte]
    rw [Nat.mod_mod_of_dvd _ (show 3 ∣ 12*s+9 by omega)]
    omega
  · right
    constructor
    · rw [changeLabel, ite_eq_left (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [changeLabel, ite_eq_left (by omega)]
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega

/-- In residue 8 the diagram uses the labels obtained by multiplying by -6. -/
theorem renameEight (H : Tri (initial (12*s+7) 0 0) (derived (12*s+7) 1 R)) :
    ∃ T, Tri (initial (12*s+7) 0 0) T ∧
      Renamed (12*s+7) R (fun _ => 0) (minusSix (12*s+7)) T := by
  rw [← scale8 (M := 12*s+7) (by omega)]
  apply transform (c := 0) (by omega) (negative (by omega) (by omega)) _ _ _ H
  · intro i _
    exact (Nat.mod_one i).symm
  · left
    simp [changeLabel]

end Genus
end

/-! ## Reading prescribed faces -/

@[expose] public section
namespace Genus.Certificate
open Form

inductive Labels where
  | original | joint | eleven | eight

def Labels.row : Labels → Nat → Nat
  | .joint => fun p => (p+2)%3
  | .eight => fun _ => 0
  | _ => id

def Labels.scale (M : Nat) : Labels → Nat → Nat
  | .original => id
  | .eight => minusSix M
  | _ => timesFour M

def imageCheck (k : Labels) (M x y : Form) : Bool :=
  match k with
  | .original => x == y
  | .eight => lt x M && lt y M && 0 < y.b &&
      congruent M (add (mul 6 x) y) (const 0)
  | _ => (x.b ≥ M.b && x.k ≥ M.k && x == y) ||
      (lt x M && lt y M && congruent M (mul 4 x) y)

theorem image_sound {k : Labels} {M x y : Form} {t : Nat} (h : imageCheck k M x y) :
    k.scale (eval t M) (eval t x) = eval t y := by
  cases k <;> simp only [Labels.scale,imageCheck,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq,beq_iff_eq] at *
  case original => exact congrArg (eval t) h
  case eight =>
    obtain ⟨⟨⟨hx,hy⟩,pos⟩,he⟩ := h
    have h₁ := congruent_sound (t := t) he
    simp only [evAdd,evMul,evConst,Nat.zero_mod] at h₁
    have h₂ := evLt (t := t) hy
    have h₃ : 0 < eval t y := Nat.lt_of_lt_of_le pos (Nat.le_add_right ..)
    have h₄ := Nat.mod_lt (6*eval t x) (Nat.lt_trans h₃ h₂)
    rw [minusSix,ite_eq_left (evLt hx)]
    rw [← Nat.mod_add_mod] at h₁
    have e : (6*eval t x)%eval t M + eval t y = eval t M := by
      by_cases z : (6*eval t x)%eval t M + eval t y < eval t M
      · rw [Nat.mod_eq_of_lt z] at h₁; omega
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at h₁
      omega
    rw [show eval t M - (6*eval t x)%eval t M = eval t y by omega,Nat.mod_eq_of_lt h₂]
  all_goals
    rcases h with ⟨⟨a,b⟩,rfl⟩|⟨⟨hx,hy⟩,he⟩
    · exact ite_eq_right (Nat.not_lt.mpr (evGe a b))
    · have hc := congruent_sound (t := t) he
      rw [evMul,Nat.mod_eq_of_lt (evLt hy)] at hc
      rw [timesFour,ite_eq_left (evLt hx),hc]

abbrev Need := List (Nat × Form × Form)

def atStep (t : Nat) (N : Need) :=
  N.map fun (p,x,y) => (p, eval t x, eval t y)

def available (k : Labels) (d : Data) (N : Need) : Bool :=
  N.all fun (p,x,y) =>
    (d.line (k.row p)).any fun (a,b) =>
      imageCheck k d.layout.M a x && imageCheck k d.layout.M b y

def Supplies (M d : Nat) (T : Triangles) (L : List (Nat × Nat × Nat)) : Prop :=
  ∀ u v w, v < M → (v%d, diff M v u, diff M v w) ∈ L → T u v w

theorem realize {k : Labels} {d : Data} {t M i : Nat} {N : Need} {T : Triangles}
    {L : List (Nat × Nat × Nat)}
    (size : eval t d.layout.M = M)
    (rename : Renamed M (rows d.layout d.line t) (fun v => k.row (v%i)) (Labels.scale M k) T)
    (ok : available k d N) (eq : atStep t N = L) : Supplies M i T L := by
  intro u v w hv mem
  rw [← eq] at mem
  obtain ⟨⟨p,x,y⟩,hm,he⟩ := List.mem_map.mp mem
  simp only [Prod.mk.injEq] at he
  rcases he with ⟨rfl,hx,hy⟩
  have ha := List.all_eq_true.mp ok _ hm
  obtain ⟨⟨a,b⟩,hab,h⟩ := List.any_eq_true.mp ha
  have ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  subst M
  exact rename hv (outside (D := d.layout) (E := d.line) (t := t) hab)
    ((image_sound h₁).trans hx) ((image_sound h₂).trans hy)

theorem plain (M d : Nat) (R : Rows) :
    Renamed M R (fun v => Labels.original.row (v%d)) (Labels.scale M .original)
      (derived M d R) := by
  intro u v w x y hv hr hx hy
  change x = _ at hx
  change y = _ at hy
  rw [derived,ite_eq_left hv,← hx,← hy]
  exact hr
end Genus.Certificate

namespace Genus.Certificate

def Ready (M d Y q : Nat) (L : List (Nat × Nat × Nat)) : Prop :=
  ∃ T, Tri (initial M Y q) T ∧ Supplies M d T L

def Change (k : Labels) (M i Y q q' : Nat) : Prop :=
  ∀ R, Tri (initial M Y q) (derived M i R) →
    ∃ T, Tri (initial M Y q') T ∧ Renamed M R (fun v => k.row (v%i)) (Labels.scale M k) T

theorem noChange {M i Y q : Nat} : Change .original M i Y q q :=
  fun R H => ⟨_,H,plain M i R⟩

theorem jointChange {s Y : Nat} : Change .joint (12*s+3) 3 Y 0 0 := by
  intro R H
  obtain ⟨T,h,r⟩ := renameJoint H
  refine ⟨T,h,?_⟩
  intro u v w x y hv hr hx hy
  exact r hv (by simpa [Labels.row,Nat.mod_add_mod] using hr) hx hy
theorem eightChange {s : Nat} : Change .eight (12*s+7) 1 0 0 0 :=
  fun _ H => renameEight H

theorem elevenChange {s : Nat} : Change .eleven (12*s+9) 3 2 (3*s+2) 1 :=
  fun _ H => renameEleven H

theorem build {k : Labels} {D : Data} {t M i Y q q' : Nat} {N : Need}
    {L : List (Nat × Nat × Nat)}
    (matchL : Matches D.layout t) (ok : D.check) (changeL : Change k M i Y q q')
    (hm : Form.eval t D.layout.M = M) (hd : D.layout.d = i)
    (hy : D.layout.Y = Y) (hq : Form.eval t D.layout.q = q)
    (seen : available k D N) (eq : atStep t N = L) :
    Ready M i Y q' L := by
  have h := Data.surface matchL ok
  rw [hm,hd,hy,hq] at h
  obtain ⟨T,H,ren⟩ := changeL _ h
  exact ⟨T,H,realize hm ren seen eq⟩
end Genus.Certificate
end
