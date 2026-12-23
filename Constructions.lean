module

public import Currents
import Mathlib.Tactic.IntervalCases
public import Mathlib.Data.Nat.ModEq

/-! ## Strips for residues 5, 1, 8 and 3 -/

@[expose] public section
namespace Genus

/-- Reduce a nonnegative label below twice the modulus. -/
def wrap (M z : Nat) := if z < M then z else z-M

/-- Start at 2s and add 1-6s at each step. -/
def one (s i : Nat) := wrap (12*s) (if i%2 = 0 then 2*s+i else 8*s+i)

/-- Start with 0, 4s+1, 4s+3, 2 and add four in each new block. -/
def three (s i : Nat) :=
  wrap (12*s) (if i%4 = 0 then i else if i%4 = 3 then i-1
    else if i%4 = 1 then 4*s+i else 4*s+i+1)

/-- The first twelve labels shifted up by M to accommodate subtraction. -/
def column (M j : Nat) :=
  if j = 0 then M else if j = 1 then M+8 else if j = 2 then M+18 else
  if j = 3 then M-5 else if j = 4 then M+13 else if j = 5 then M+3 else
  if j = 6 then M-10 else if j = 7 then M+4 else if j = 8 then M+10 else
  if j = 9 then M+11 else if j = 10 then M-3 else M+17

def eight (s i : Nat) :=
  wrap (12*s+7) (column (12*s+7) (i%12) - 12*(i/12))

structure ThreeFaces (s : Nat) (T : Triangles) : Prop where
  first : T (4*s+1) (4*s-1) (12*s)
  second : T (4*s-1) (4*s+1) (12*s+1)
  left : T (4*s-1) (12*s-2) 0
  right : T (12*s-2) (4*s+1) 0

variable {n k s m : Nat} {T : Triangles} {w : Nat → Nat}

/-- Match two partial listings by a permutation that fixes every index from n on. -/
theorem extendPartial (x y : Nat → Nat) (hx : Set.InjOn x (Set.Iio k))
    (hy : Set.InjOn y (Set.Iio k)) (bx : ∀ i, i < k → x i < n)
    (by' : ∀ i, i < k → y i < n) :
    ∃ e : Equiv.Perm Nat, (∀ i, n ≤ i → e i = i) ∧ ∀ i, i < k → e (x i) = y i := by
  induction k with
  | zero => exact ⟨Equiv.refl _, fun _ _ => rfl, by simp⟩
  | succ k ih =>
    obtain ⟨e, fixed, agree⟩ := ih (hx.mono (Set.Iio_subset_Iio (Nat.le_succ _)))
      (hy.mono (Set.Iio_subset_Iio (Nat.le_succ _)))
      (fun i h => bx i (Nat.lt_succ_of_lt h)) (fun i h => by' i (Nat.lt_succ_of_lt h))
    refine ⟨e.trans (Equiv.swap (e (x k)) (y k)), ?_, ?_⟩
    · intro i hi
      have ne : e i ≠ e (x k) := e.injective.ne (by have := bx k (by omega); omega)
      have ne' : e i ≠ y k := by rw [fixed _ hi]; have := by' k (by omega); omega
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne ne ne', fixed _ hi]
    · intro i hi
      rw [Equiv.trans_apply]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
      · have ne : e (x i) ≠ e (x k) :=
          e.injective.ne (fun eq => lt.ne (hx hi (Nat.lt_succ_self _) eq))
        have ne' : e (x i) ≠ y k := by
          rw [agree i lt]
          exact fun eq => lt.ne (hy hi (Nat.lt_succ_self _) eq)
        rw [Equiv.swap_apply_of_ne_of_ne ne ne', agree i lt]
      · exact Equiv.swap_apply_left _ _

theorem injOne (hs : 3 ≤ s) : Set.InjOn (one s) (Set.Iio (12*s-2)) := by
  intro i hi j hj eq
  simp only [Set.mem_Iio] at hi hj
  unfold one wrap at eq
  split_ifs at eq <;> omega

theorem injThree (hs : 4 ≤ s) : Set.InjOn (three s) (Set.Iio (12*s)) := by
  intro i hi j hj eq
  simp only [Set.mem_Iio] at hi hj
  unfold three wrap at eq
  split_ifs at eq <;> omega

-- These labels occur exactly when wrap subtracts M. This lets us
-- recover the unreduced label from the vertex. Since M ≡ 19 modulo 12,
-- column 19 gives the same column residues for every s.
private def wrapped (a : Nat) : Prop :=
  a = 0 ∨ a = 1 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨
  a = 8 ∨ a = 10 ∨ a = 11 ∨ a = 13 ∨ a = 17 ∨ a = 18

private theorem eightInfo (hs : 7 ≤ s) (i : Nat) (hi : i < 12*s+5) :
    let c := column (12*s+7) (i%12)
    let a := c - 12*(i/12)
    12*(i/12) ≤ c ∧ (a%12 = column 19 (i%12)%12) ∧
      (wrapped (eight s i) ↔ 12*s+7 ≤ a) ∧ eight s i < 12*s+7 := by
  unfold eight wrap wrapped
  have h := Nat.mod_lt i (show 0 < 12 by decide)
  generalize he : i%12 = j at *
  interval_cases j <;> simp only [column, Nat.reduceEqDiff, ↓reduceIte] <;>
    split_ifs <;> omega

theorem injEight (hs : 7 ≤ s) : Set.InjOn (eight s) (Set.Iio (12*s+5)) := by
  intro i hi j hj eq
  simp only [Set.mem_Iio] at hi hj
  obtain ⟨a, b, c, _⟩ := eightInfo hs i hi
  obtain ⟨d, e, f, _⟩ := eightInfo hs j hj
  rw [eq, f] at c
  have same : column (12*s+7) (i%12) - 12*(i/12) = column (12*s+7) (j%12) - 12*(j/12) := by
    unfold eight wrap at eq
    split_ifs at eq <;> omega
  have tab : ∀ p q : Fin 12, column 19 p.val%12 = column 19 q.val%12 → p.val = q.val :=
    by decide +kernel
  have h := tab ⟨i%12, by omega⟩ ⟨j%12, by omega⟩ (by rw [← b, ← e, same])
  change i%12 = j%12 at h
  rw [h] at same a
  omega

-- Place the strip at cycle positions 1, ..., m, leaving positions 0 and
-- m+1 for the two outside vertices. In residue 3 the missing edge joins
-- the last vertex to the first, so move the first to the end.
private def position (gap : Bool) (m i : Nat) :=
  if gap then if i = 0 then m else i else i+1

private def source (gap : Bool) (w : Nat → Nat) (m : Nat) : Graph := fun u v =>
  u < m+2 ∧ v < m+2 ∧ u ≠ v ∧ ¬ (gap ∧ pair (w (m-1)) (w 0) u v)

private def leftovers (gap : Bool) (m : Nat) : List (Nat × Nat) :=
  if gap then [(0, 1), (m-2, m-1), (m, m+1)] else [(0, 1), (1, 2), (m-1, m), (m, m+1)]

private def template (gap : Bool) (m : Nat) : Graph :=
  stripGraph (source gap (position gap m) m) (position gap m) m (m+2)

private theorem position_onto {gap : Bool} {i : Nat} (hi : 1 ≤ i) (hi' : i ≤ m) :
    ∃ k, k < m ∧ i = position gap m k := by
  cases gap
  · exact ⟨i-1, by omega, by simp [position]; omega⟩
  · by_cases h : i = m
    · exact ⟨0, by omega, by simp [position, h]⟩
    · exact ⟨i, by omega, by simp [position, show i ≠ 0 by omega]⟩

private theorem included {gap : Bool} (hm : 3 ≤ m) {i j : Nat}
    (h : cycleGraph (m+3) i j) : template gap m i j := by
  obtain ⟨hi, hj, h⟩ := h
  rw [cycle_mod hi hj] at h
  by_cases old : i < m+2 ∧ j < m+2
  · left
    constructor
    · cases gap <;> simp [source, pair, position, show m-1 ≠ 0 by omega] <;>
        split at h <;> omega
    · rintro ⟨k, hk, hl, p⟩
      unfold pair position at p
      split_ifs at * <;> omega
  right
  by_cases hx : i = m+2
  · obtain ⟨k, hk, eq⟩ := position_onto (gap := gap) (m := m) (i := j)
      (by split at h <;> omega) (by split at h <;> omega)
    exact ⟨k, hk, .inr ⟨hx, eq⟩⟩
  · obtain ⟨k, hk, eq⟩ := position_onto (gap := gap) (m := m) (i := i)
      (by split at h <;> omega) (by split at h <;> omega)
    exact ⟨k, hk, .inl ⟨eq, by omega⟩⟩

private theorem extras (gap : Bool) (hm : 3 ≤ m) :
    Extra (template gap m) (cycleGraph (m+3)) (leftovers gap m) := by
  rintro i j (⟨⟨hi, hj, ne, avoid⟩, keep⟩|⟨k, hk, h⟩)
  · have skip (r : Nat) (bounds : if gap then 1 ≤ r ∧ r+2 < m else 2 ≤ r ∧ r+1 < m) :
        ¬ pair r (r+1) i j := by
      intro p
      apply keep
      cases gap
      · simp only [Bool.false_eq_true, ↓reduceIte] at bounds
        refine ⟨r-1, by omega, by omega, ?_⟩
        simpa [position, show r-1+1 = r by omega] using p
      · simp only [↓reduceIte] at bounds
        refine ⟨r, by omega, by omega, ?_⟩
        simpa [position, show r ≠ 0 by omega] using p
    have hit (r : Nat) (hr : r < m+1) (p : pair r (r+1) i j) :
        ∃ a ∈ leftovers gap m, pair a.1 a.2 i j := by
      refine ⟨(r, r+1), ?_, p⟩
      have cut := mt (skip r) (not_not.mpr p)
      cases gap
      · simp [leftovers] at cut ⊢
        omega
      · have ne : r ≠ m-1 := by
          rintro rfl
          apply avoid
          simpa [position, show m-1 ≠ 0 by omega, show m-1+1 = m by omega] using p
        simp [leftovers] at cut ⊢
        omega
    by_cases p : i+1 = j
    · exact .inr (hit i (by omega) (.inl ⟨rfl, p.symm⟩))
    by_cases q : j+1 = i
    · exact .inr (hit j (by omega) (.inr ⟨q.symm, rfl⟩))
    left
    refine ⟨by omega, by omega, ?_⟩
    rw [cycle_mod (show i < m+3 by omega) (show j < m+3 by omega)]
    split <;> omega
  · left
    unfold pair position at h
    have hi : i < m+3 := by split_ifs at h <;> omega
    have hj : j < m+3 := by split_ifs at h <;> omega
    refine ⟨hi, hj, ?_⟩
    rw [cycle_mod hi hj]
    split_ifs at * <;> omega

private theorem finishStrip {gap : Bool} (hm : 3 ≤ m)
    (H : Tri (source gap w m) T) (inj : Set.InjOn w (Set.Iio m))
    (bw : ∀ i, i < m → w i < m+2)
    (strip : ∀ i, i+2 < m → stripFace T w true i)
    (size : (leftovers gap m).length ≤ excess (m+3)) :
    Embeds (m+3) (cycleGraph (m+3)) (lower (m+3)) := by
  have distinct : Set.InjOn (position gap m) (Set.Iio m) := by
    intro i hi j hj eq
    simp only [Set.mem_Iio] at hi hj
    unfold position at eq
    split_ifs at eq <;> omega
  -- The missing two labels fill the ends of the path in either order.
  obtain ⟨e, fixed, num⟩ := extendPartial _ _ distinct inj
    (by intro i hi; unfold position; split_ifs <;> omega) bw
  have bound (k : Nat) (hk : m+2 ≤ k) (i : Nat) : e i < k ↔ i < k := by
    by_cases hi : i < k
    · have ei : e i < k := by
        by_contra! h
        have := e.injective (fixed (e i) (hk.trans h))
        omega
      exact iff_of_true ei hi
    · rw [fixed i (by omega)]
  obtain ⟨U, result⟩ := H.insertStrip hm inj strip
    (x := m+2) (by intro y h; exact Nat.lt_irrefl _ h.1)
  let A := stripGraph (source gap w m) w m (m+2)
  let B := fun u v => cycleGraph (m+3) (e.symm u) (e.symm v)
  have eq (i j : Nat) : A (e i) (e j) ↔ template gap m i j := by
    have interior_eq : interior w m (e i) (e j) ↔ interior (position gap m) m i j := by
      refine exists_congr fun k => and_congr_right fun hk => and_congr_right fun _ => ?_
      rw [← num k (by omega), ← num (k+1) (by omega)]
      simp [pair]
    unfold A template stripGraph
    rw [interior_eq]
    refine or_congr (and_congr_left fun _ => ?_) ?_
    · unfold source
      rw [← num (m-1) (by omega), ← num 0 (by omega)]
      simp [pair, bound]
    · refine exists_congr fun k => and_congr_right fun hk => ?_
      rw [← num k hk]
      have he (a : Nat) : e a = m+2 ↔ a = m+2 := by
        conv => lhs; rhs; rw [← fixed (m+2) le_rfl]
        simp
      simp [pair, he]
  let edges := (leftovers gap m).map fun p => (e p.1, e p.2)
  refine result.tri.finish (by omega) ?_ (B := B) ⟨e, ?_, ?_⟩ ?_
    (edges := edges) ?_ (by simpa [edges] using size)
  · rintro u v (⟨a, _⟩|⟨i, hi, p⟩)
    · have := a.1
      omega
    · have := bw i hi
      unfold pair at p
      omega
  · intro i
    exact (bound _ (by omega) i).symm
  · intro i j
    simp [B]
  · intro u v h
    simpa using (eq _ _).mpr (included hm h)
  · intro u v h
    obtain ⟨i, rfl⟩ := e.surjective u
    obtain ⟨j, rfl⟩ := e.surjective v
    rcases extras gap hm i j ((eq i j).mp h) with g|⟨p, hp, t⟩
    · exact .inl (by simpa [B])
    · exact .inr ⟨(e p.1, e p.2), List.mem_map.mpr ⟨p, hp, rfl⟩, by simpa [pair] using t⟩

private theorem complete {M : Nat} (hm : 3 ≤ m) (eq : M = m+2)
    (H : Tri (initial M 0 0) T) (inj : Set.InjOn w (Set.Iio m))
    (bw : ∀ i, i < m → w i < M)
    (strip : ∀ i, i+2 < m → stripFace T w true i) (size : 4 ≤ excess (M+1)) :
    Embeds (M+1) (cycleGraph (M+1)) (lower (M+1)) := by
  subst M
  have a : initial (m+2) 0 0 = source false w m := by
    funext i j
    apply propext
    simp only [initial, inRow, diff, source, Bool.false_eq_true, false_and, not_false_eq_true,
      and_true]
    split_ifs <;> omega
  rw [a] at H
  exact finishStrip hm H inj bw strip size

theorem fullFive (hs : 2 ≤ s) (H : Tri (initial (12*s+4) 0 0) T)
    (strip : ∀ i, i+2 < 12*s+2 → stripFace T id true i) :
    Embeds (12*s+5) (cycleGraph (12*s+5)) (lower (12*s+5)) :=
  complete (by omega) rfl H (fun _ _ _ _ h => h) (by intro i hi; omega) strip
    (by rw [excess_eq (s := s) (r := 5) (by omega) (by decide)])

theorem fullOne (hs : 3 ≤ s) (H : Tri (initial (12*s) 0 0) T)
    (strip : ∀ i, i+2 < 12*s-2 → stripFace T (one s) true i) :
    Embeds (12*s+1) (cycleGraph (12*s+1)) (lower (12*s+1)) :=
  complete (by omega) (by omega) H (injOne hs)
    (by intro i hi; unfold one wrap; split_ifs <;> omega) strip
    (by rw [excess_eq (s := s) (r := 1) (by omega) (by decide)])

theorem fullEight (hs : 7 ≤ s) (H : Tri (initial (12*s+7) 0 0) T)
    (strip : ∀ i, i+2 < 12*s+5 → stripFace T (eight s) true i) :
    Embeds (12*s+8) (cycleGraph (12*s+8)) (lower (12*s+8)) :=
  complete (by omega) rfl H (injEight hs) (fun i hi => (eightInfo hs i hi).2.2.2) strip
    (by rw [excess_eq (s := s) (r := 8) (by omega) (by decide)])

-- The first flip fills the gap between the two letters. The second
-- moves the gap to the pair consisting of the first and last strip labels.
private theorem gapGraph (hm : 6 ≤ m) (head : w 0 = 0) (last : w (m-1) = m-2)
    {a b : Nat} (ha : 0 < a) (hb : 0 < b) (ha' : a < m-2) (hb' : b < m-2) (hne : a ≠ b) :
    flipGraph (flipGraph (initial m 2 0) a b m (m+1)) (m-2) 0 b a = source true w m := by
  funext u v
  apply propext
  have old : initial m 2 0 u v ↔
      u < m+2 ∧ v < m+2 ∧ u ≠ v ∧ ¬pair m (m+1) u v := by
    unfold initial inRow diff pair
    split_ifs <;> omega
  simp only [flipGraph, old, source, head, last, true_and]
  unfold pair
  omega

private theorem keepFaces (hm : 6 ≤ m) (head : w 0 = 0) (last : w (m-1) = m-2)
    (inj : Set.InjOn w (Set.Iio m)) (bw : ∀ i, i < m → w i < m)
    {a b : Nat} (strip : ∀ i, i+2 < m → stripFace T w true i) :
    ∀ i, i+2 < m →
      stripFace (flipFaces (flipFaces T a b m (m+1)) (m-2) 0 b a) w true i := by
  intro i hi
  have keep {p q r : Nat} (hp : i ≤ p ∧ p ≤ i+2) (hq : i ≤ q ∧ q ≤ i+2)
      (hr : i ≤ r ∧ r ≤ i+2) (f : T (w p) (w q) (w r)) :
      flipFaces (flipFaces T a b m (m+1)) (m-2) 0 b a (w p) (w q) (w r) := by
    have lp := bw p (by omega)
    have lq := bw q (by omega)
    have lr := bw r (by omega)
    refine .inl ⟨.inl ⟨f, ?_⟩, ?_⟩
    · unfold triangle
      omega
    · by_cases h : i = 0
      · have avoid (j) (hj : i ≤ j ∧ j ≤ i+2) : w j ≠ m-2 := by
          intro e
          have := inj (show j < m by omega) (show m-1 < m by omega) (e.trans last.symm)
          omega
        simp [triangle, avoid p hp, avoid q hq, avoid r hr]
      · have avoid (j) (hj : i ≤ j ∧ j ≤ i+2) : w j ≠ 0 := by
          intro e
          have := inj (show j < m by omega) (show 0 < m by omega) (e.trans head.symm)
          omega
        simp [triangle, avoid p hp, avoid q hq, avoid r hr]
  have f := strip i hi
  unfold stripFace at *
  split at f <;> split <;> first | contradiction | exact keep (by omega) (by omega) (by omega) f

theorem fullThree (hs : 4 ≤ s) (H : Tri (initial (12*s) 2 0) T)
    (strip : ∀ i, i+2 < 12*s → stripFace T (three s) true i) (faces : ThreeFaces s T) :
    Embeds (12*s+3) (cycleGraph (12*s+3)) (lower (12*s+3)) := by
  let m := 12*s
  let a := 4*s+1
  let b := 4*s-1
  have hm : 6 ≤ m := by unfold m; omega
  have order : 0 < b ∧ b < a ∧ a < m-2 := by unfold a b m; omega
  have head : three s 0 = 0 := by simp [three, wrap]
  have last : three s (m-1) = m-2 := by
    unfold three wrap m
    split_ifs <;> omega
  have bw (i : Nat) (hi : i < m) : three s i < m := by
    unfold m at *
    unfold three wrap
    split_ifs <;> omega
  have first := H.flip faces.first faces.second (by omega) (by unfold initial; omega)
  let F := flipFaces T a b m (m+1)
  have left : F (m-2) 0 b := by
    refine .inl ⟨H.turn faces.left, ?_⟩
    unfold triangle
    omega
  have right : F 0 (m-2) a := by
    refine .inl ⟨H.turn (H.turn faces.right), ?_⟩
    unfold triangle
    omega
  have second := first.flip left right (by omega) (by unfold flipGraph pair; omega)
  rw [gapGraph hm head last (by omega) (by omega) (by omega) (by omega) (by omega)] at second
  refine finishStrip (by omega) second (injThree hs) (fun i hi => (bw i hi).trans (by omega))
    (keepFaces hm head last (injThree hs) bw strip) ?_
  rw [excess_eq (s := s) (r := 3) (by omega) (by decide)]
  exact Nat.le_refl 3

end Genus
end

/-! ## The turns along each strip -/

@[expose] public section
namespace Genus

/-- A triple (p,x,y) records the consecutive entries x,y in row p. -/
def Prescribed (M d : Nat) (L : List (Nat × Nat × Nat)) (T : Triangles) : Prop :=
  ∀ {u v w}, v < M → (v%d, diff M v u, diff M v w) ∈ L → T u v w

def pairsFive (s : Nat) :=
  [(1,12*s+3,1), (1,12*s+2,12*s+3)]

def pairsOne (s : Nat) :=
  [(1,6*s-1,6*s+1), (3,12*s-2,6*s-1), (3,6*s-1,6*s+1), (1,12*s-2,6*s-1)]

def pairsThree (s : Nat) :=
  [(1,8*s-1,2), (2,4*s-1,4*s+1), (2,4*s+1,2), (1,8*s-3,8*s-1)]

def pairsEight (s : Nat) :=
  let M := 12*s+7
  [(0,M-8,10), (0,13,23), (0,23,18), (0,M-1,M-14), (0,M-14,6),
   (0,M-7,M-1), (0,M-20,M-29), (0,21,M-8)]

variable {s M d : Nat} {T : Triangles} {A : Graph}

-- Work before reduction modulo M so that both differences stay linear.
private theorem wrappedDiff {u v x : Nat} (hu : u < 2*M) (hv : v < 2*M) (hx : x < M)
    (e : v+x = u ∨ v+x = M+u) : diff M (wrap M v) (wrap M u) = x := by
  unfold diff wrap
  split_ifs <;> omega

private theorem corner {L : List (Nat × Nat × Nat)} (H : Prescribed M d L T)
    (k : Nat) (hk : k < L.length) {u v w : Nat}
    (small : u < 2*M ∧ v < 2*M ∧ w < 2*M)
    (row : wrap M v % d = L[k].1)
    (prev : L[k].2.1 < M ∧ (v+L[k].2.1 = u ∨ v+L[k].2.1 = M+u))
    (next : L[k].2.2 < M ∧ (v+L[k].2.2 = w ∨ v+L[k].2.2 = M+w)) :
    T (wrap M u) (wrap M v) (wrap M w) := by
  apply H (by unfold wrap; split <;> omega)
  rw [row,wrappedDiff small.1 small.2.1 prev.1 prev.2,
    wrappedDiff small.2.2 small.2.1 next.1 next.2]
  exact List.getElem_mem hk

theorem stripFive (_hs : 2 ≤ s) (H : Prescribed (12*s+4) 2 (pairsFive s) T) :
    ∀ i, i+2 < 12*s+2 → stripFace T id true i := by
  intro i hi
  simp [stripFace]
  split <;> apply H (by simp; omega) <;>
    simp only [pairsFive,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,diff] <;>
    split_ifs <;> omega

theorem stripOne (hs : 3 ≤ s) (H : Prescribed (12*s) 4 (pairsOne s) T) :
    ∀ i, i+2 < 12*s-2 → stripFace T (one s) true i := by
  intro i hi
  have rem : i%4 = 0 ∨ i%4 = 1 ∨ i%4 = 2 ∨ i%4 = 3 := by omega
  simp [stripFace,one]
  split <;> apply corner H (i%4) (by simp [pairsOne]; omega)
  all_goals rcases rem with h|h|h|h <;> (try simp [h,pairsOne,wrap]) <;> (try split_ifs) <;> omega

theorem stripThree (hs : 4 ≤ s) (H : Prescribed (12*s) 4 (pairsThree s) T) :
    ∀ i, i+2 < 12*s → stripFace T (three s) true i := by
  intro i hi
  have h₁ : (i+1)%4 = (i%4+1)%4 := by omega
  have h₂ : (i+2)%4 = (i%4+2)%4 := by omega
  have rem : i%4 = 0 ∨ i%4 = 1 ∨ i%4 = 2 ∨ i%4 = 3 := by omega
  simp [stripFace]
  unfold three
  rw [h₁,h₂]
  split <;> apply corner H (i%4) (by simp [pairsThree]; omega)
  all_goals rcases rem with h|h|h|h <;> simp [h,pairsThree,wrap] <;> (try split_ifs) <;> omega

-- In a block of twelve faces, four repeat an earlier face by translation.
theorem stripEight (hs : 7 ≤ s) (tri : Tri A T)
    (H : Prescribed (12*s+7) 1 (pairsEight s) T) :
    ∀ i, i+2 < 12*s+5 → stripFace T (eight s) true i := by
  intro i hi
  have h₁ : (i+1)%12 = (i%12+1)%12 := by omega
  have h₂ : (i+2)%12 = (i%12+2)%12 := by omega
  have par : i%2 = i%12%2 := by omega
  simp [stripFace]
  unfold eight
  rw [h₁,h₂,par]
  have h : i%12 < 12 := by omega
  generalize he : i%12 = j at h ⊢
  interval_cases j <;> simp [column]
  case' «0» | «3» => apply corner H 0 (by simp [pairsEight])
  case' «1» => apply corner H 1 (by simp [pairsEight])
  case' «2» => apply corner H 2 (by simp [pairsEight])
  case' «4» => apply tri.turn; apply tri.turn; apply corner H 1 (by simp [pairsEight])
  case' «5» | «8» => apply corner H 3 (by simp [pairsEight])
  case' «6» => apply corner H 4 (by simp [pairsEight])
  case' «7» => apply corner H 5 (by simp [pairsEight])
  case' «9» => apply tri.turn; apply corner H 4 (by simp [pairsEight])
  case' «10» => apply corner H 6 (by simp [pairsEight])
  case' «11» => apply corner H 7 (by simp [pairsEight])
  all_goals (try simp [pairsEight]); omega

end Genus
end

/-! ## The common strip for residues 4, 6 and 7 -/

@[expose] public section
namespace Genus

/-- Read each block of six in the order 1,0,3,5,2,4. -/
def joint (i : Nat) : Nat :=
  if i%6 = 0 ∨ i%6 = 2 then i+1 else
  if i%6 = 3 then i+2 else if i%6 = 4 then i-2 else i-1

def JointStrip (s : Nat) (T : Triangles) :=
  ∀ i, i+2 < 12*s+2 → stripFace T joint false i

/-- Additional faces used in the two constructions with letters.
M = 12s + 3. -/
structure JointFaces (M : Nat) (T : Triangles) : Prop where
  ear : T (M-4) (M-5) M
  first : T (M-5) (M-3) (M-6)
  second : T (M-3) (M-1) (M-6)
  third : T (M-3) (M-4) (M-1)

structure SevenFaces (M : Nat) (T : Triangles) : Prop extends JointFaces M T where
  earV : T 0 5 (M+1)
  left : T (M-2) 3 (M+1)
  right : T 3 (M-2) (M+2)
  upper : T 6 8 3
  lower : T 6 5 8
  back : T 8 1 (M+1)
  front : T 1 6 (M+1)

variable {s : Nat} {T : Triangles}

namespace Joint

-- Number the strip by positions and leave the labels after it fixed.
private def index (i : Nat) : Nat :=
  if i%6 = 0 ∨ i%6 = 4 then i+1 else
  if i%6 = 2 then i+2 else if i%6 = 5 then i-2 else i-1

private theorem joint_lt (s i : Nat) (hi : i < 12*s+2) : joint i < 12*s+2 := by
  unfold joint
  split_ifs <;> omega

private theorem index_lt (s i : Nat) (hi : i < 12*s+2) : index i < 12*s+2 := by
  unfold index
  split_ifs <;> omega

private theorem index_joint (i : Nat) : index (joint i) = i := by
  unfold index joint
  split_ifs <;> omega

private theorem joint_index (i : Nat) : joint (index i) = i := by
  unfold index joint
  split_ifs <;> omega

private def chart (s : Nat) : Equiv.Perm Nat where
  toFun i := if i < 12*s+2 then joint i else i
  invFun i := if i < 12*s+2 then index i else i
  left_inv i := by
    by_cases hi : i < 12*s+2
    · simp [hi, joint_lt s i hi, index_joint]
    · simp [hi]
  right_inv i := by
    by_cases hi : i < 12*s+2
    · simp [hi, index_lt s i hi, joint_index]
    · simp [hi]

private theorem chart_lt {n : Nat} (hn : 12*s+2 ≤ n) (i : Nat) : chart s i < n ↔ i < n := by
  change (if i < 12*s+2 then joint i else i) < n ↔ i < n
  split
  · next hi => have := joint_lt s i hi; omega
  · rfl

private theorem chart_joint (i : Nat) (hi : i < 12*s+2) : chart s i = joint i :=
  ite_eq_left hi

private theorem joint_inj (s : Nat) : Set.InjOn joint (Set.Iio (12*s+2)) :=
  fun _ _ _ _ eq => by simpa only [index_joint] using congrArg index eq

-- G uses positions in the strip. A uses numerical labels as in the paper.
private def Models (s : Nat) (A G : Graph) : Prop := ∀ i j, A (chart s i) (chart s j) ↔ G i j

private def near (n i j : Nat) := i+1 = j ∨ j+1 = i ∨ i = 0 ∧ j+1 = n ∨ j = 0 ∧ i+1 = n

private theorem near_symm {n i j : Nat} : near n i j ↔ near n j i := by unfold near; tauto

private theorem near_iff {n i j : Nat} (hi : i < n) (hj : j < n) :
    cycleGraph n i j ↔ i ≠ j ∧ ¬near n i j := by
  unfold cycleGraph near
  rw [cycle_mod hi hj]
  split <;> omega

variable {A G : Graph} {n : Nat}

-- Check the final graph using positions in the proposed Hamiltonian cycle.
private theorem finish (tri : Tri A T) (model : Models s A G) (hn : 12*s+4 ≤ n)
    (bound : ∀ {i j}, G i j → i < n) (p : Nat → Nat) (hb : ∀ i, i < n → p i < n)
    (inj : Set.InjOn p (Set.Iio n)) (edges : List (Nat × Nat)) (len : edges.length ≤ excess n)
    (sub : ∀ i j, i < j → j < n → ¬G i j → near n (p i) (p j))
    (extra : ∀ i j, i < j → j < n → G i j → near n (p i) (p j) →
      ∃ a ∈ edges, pair a.1 a.2 i j) (hn' : 5 ≤ n) :
    Embeds n (cycleGraph n) (lower n) := by
  obtain ⟨q,hq,eq⟩ := extendOrder p inj hb
  let e := (chart s).symm.trans q
  let B : Graph := fun u v => cycleGraph n (e u) (e v)
  have onchart (i : Nat) : e (chart s i) = q i := by simp [e]
  have onB (i j : Nat) (hi : i < n) (hj : j < n) :
      B (chart s i) (chart s j) ↔ i ≠ j ∧ ¬near n (p i) (p j) := by
    rw [show B (chart s i) (chart s j) = cycleGraph n (q i) (q j) by simp [B,onchart],
      near_iff ((hq _).mp hi) ((hq _).mp hj), ne_eq, q.apply_eq_iff_eq,eq _ hi,eq _ hj]
  have en (u : Nat) : e u < n ↔ u < n := by
    obtain ⟨i,rfl⟩ := (chart s).surjective u
    rw [onchart, ← hq, chart_lt (by omega)]
  have cy : CycleComplement n B := by
    refine ⟨e.symm, fun i => ?_, fun i j => ?_⟩
    · simpa using en (e.symm i)
    · simp [B]
  have gb {u v} (h : A u v) : u < n := by
    obtain ⟨i,rfl⟩ := (chart s).surjective u
    obtain ⟨j,rfl⟩ := (chart s).surjective v
    exact (chart_lt (by omega) _).mpr (bound ((model _ _).mp h))
  have symm {i j} (h : G i j) : G j i := (model _ _).mp (tri.symm ((model _ _).mpr h))
  refine tri.finish hn' gb cy ?_ (edges := edges.map (Prod.map (chart s) (chart s))) ?_
    (by simpa using len)
  · intro u v h
    obtain ⟨i,rfl⟩ := (chart s).surjective u
    obtain ⟨j,rfl⟩ := (chart s).surjective v
    have hi := (hq i).mpr (by rw [← onchart]; exact h.1)
    have hj := (hq j).mpr (by rw [← onchart]; exact h.2.1)
    obtain ⟨ne,far⟩ := (onB _ _ hi hj).mp h
    apply (model _ _).mpr
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact by_contra fun no => far (sub _ _ lt hj no)
    · exact symm (by_contra fun no => far (near_symm.mp (sub _ _ gt hi no)))
  · intro u v h
    obtain ⟨i,rfl⟩ := (chart s).surjective u
    obtain ⟨j,rfl⟩ := (chart s).surjective v
    have g := (model _ _).mp h
    have ne : i ≠ j := by rintro rfl; exact tri.loopless _ h
    have hi := bound g
    have hj := bound (symm g)
    by_cases far : near n (p i) (p j)
    · right
      have someEdge : ∃ a ∈ edges, pair a.1 a.2 i j := by
        rcases lt_or_gt_of_ne ne with lt|gt
        · exact extra _ _ lt hj g far
        · obtain ⟨a,ha,ht⟩ := extra _ _ gt hi (symm g) (near_symm.mp far)
          exact ⟨a,ha,by grind [pair]⟩
      obtain ⟨⟨a,b⟩,ha,ht⟩ := someEdge
      refine ⟨_, List.mem_map.mpr ⟨(a,b),ha,rfl⟩, ?_⟩
      change pair a b i j at ht
      change pair (chart s a) (chart s b) (chart s i) (chart s j)
      grind [pair]
    · exact .inl ((onB _ _ hi hj).mpr ⟨ne,far⟩)

private def stair (t i j : Nat) :=
  (1 ≤ i ∧ i < t ∧ j = i+1) ∨ (1 ≤ j ∧ j < t ∧ i = j+1)

-- In strip coordinates the missing edges are the internal path, pairs
-- of letters (including x), and the edge joining −1 to x.
private def base (t y : Nat) : Graph := fun i j =>
  i < t+4+y ∧ j < t+4+y ∧ i ≠ j ∧ ¬stair t i j ∧
    ¬(t+3 ≤ i ∧ t+3 ≤ j) ∧ ¬pair (t+2) (t+3+y) i j

private theorem stair_iff (s i j : Nat) :
    interior joint (12*s+2) (chart s i) (chart s j) ↔ stair (12*s) i j := by
  have p (k : Nat) (hk : k < 12*s) :
      pair (joint k) (joint (k+1)) (chart s i) (chart s j) ↔ pair k (k+1) i j := by
    rw [← chart_joint k (s := s) (by omega), ← chart_joint (k+1) (s := s) (by omega)]
    simp only [pair,Equiv.apply_eq_iff_eq]
  constructor
  · rintro ⟨k,hk,hl,t⟩
    have := (p k (by omega)).mp t
    unfold pair at this
    unfold stair
    omega
  · rintro (⟨hi,hj,rfl⟩|⟨hi,hj,rfl⟩)
    · exact ⟨i,by omega,hi,(p i hj).mpr (.inl ⟨rfl,rfl⟩)⟩
    · exact ⟨j,by omega,hi,(p j hj).mpr (.inr ⟨rfl,rfl⟩)⟩

private theorem initial_iff (M y i j : Nat) :
    initial M y 0 i j ↔ i < M+y ∧ j < M+y ∧ i ≠ j ∧ ¬(M ≤ i ∧ M ≤ j) := by
  unfold initial inRow diff
  split_ifs <;> omega

private theorem chart_end (s z : Nat) (h : 12*s+2 ≤ z) : chart s z = z :=
  ite_eq_right (by omega)

private theorem base_model (s y : Nat) :
    Models s (stripGraph (initial (12*s+3) y 0) joint (12*s+2) (12*s+3+y)) (base (12*s) y) := by
  intro i j
  have spoke : (∃ k, k < 12*s+2 ∧ pair (joint k) (12*s+3+y) (chart s i) (chart s j)) ↔
      (i < 12*s+2 ∧ j = 12*s+3+y) ∨ (j < 12*s+2 ∧ i = 12*s+3+y) := by
    have p (k : Nat) (hk : k < 12*s+2) :
        pair (joint k) (12*s+3+y) (chart s i) (chart s j) ↔ pair k (12*s+3+y) i j := by
      have endx (l : Nat) : chart s l = 12*s+3+y ↔ l = 12*s+3+y := by
        simpa only [chart_end s (12*s+3+y) (by omega)] using
          ((chart s).apply_eq_iff_eq (x := l) (y := 12*s+3+y))
      rw [← chart_joint _ hk]
      simp only [pair,endx,Equiv.apply_eq_iff_eq]
    constructor
    · rintro ⟨k,hk,t⟩
      have := (p k hk).mp t
      unfold pair at this
      omega
    · rintro (⟨hi,rfl⟩|⟨hj,rfl⟩)
      · exact ⟨i,hi,(p i hi).mpr (.inl ⟨rfl,rfl⟩)⟩
      · exact ⟨j,hj,(p j hj).mpr (.inr ⟨rfl,rfl⟩)⟩
  rw [stripGraph,initial_iff,stair_iff,spoke,chart_lt (by omega),chart_lt (by omega)]
  have h₁ (i : Nat) : 12*s+3 ≤ chart s i ↔ 12*s+3 ≤ i := by
    simpa using not_congr (chart_lt (n := 12*s+3) (s := s) (by omega) i)
  rw [h₁,h₁,ne_eq, Equiv.apply_eq_iff_eq]
  unfold base stair pair
  omega

private theorem Models.flip {a b c d i j k l : Nat} (h : Models s A G)
    (ha : chart s i = a) (hb : chart s j = b) (hc : chart s k = c) (hd : chart s l = d) :
    Models s (flipGraph A a b c d) (flipGraph G i j k l) := by
  intro u v
  rw [← ha, ← hb, ← hc, ← hd]
  simp only [flipGraph,h u v,pair,Equiv.apply_eq_iff_eq]

private theorem Models.absent {a b i j : Nat} (h : Models s A G)
    (ha : chart s i = a) (hb : chart s j = b) (hn : ¬ G i j) : ¬ A a b := by
  rw [← ha, ← hb, h i j]
  exact hn

private theorem start {y : Nat} (h : Tri (initial (12*s+3) y 0) T) (hs : 4 ≤ s)
    (strip : JointStrip s T) :
    ∃ U, StripResult (initial (12*s+3) y 0) T joint (12*s+2) (12*s+3+y) false U := by
  apply h.insertStrip (by omega) (joint_inj s) strip
  intro v
  rw [initial_iff]
  omega

end Joint

open Joint

theorem jointFour (hs : 4 ≤ s) (h : Tri (initial (12*s+3) 0 0) T) (strip : JointStrip s T) :
    Embeds (12*s+4) (cycleGraph (12*s+4)) (lower (12*s+4)) := by
  obtain ⟨U,result⟩ := start h hs strip
  refine finish result.tri (base_model s 0) (by omega) (fun h => h.1) id (fun _ h => h)
    (fun _ _ _ _ e => e) [(0,1),(12*s,12*s+1),(12*s+1,12*s+2),(12*s+3,0)] ?_ ?_ ?_ (by omega)
  · rw [excess_eq (by omega) (by decide)]
    simp
  · intro i j hij hj g
    simp only [base,stair,pair] at g
    unfold near id
    omega
  · intro i j hij hj g e
    simp only [base,stair,pair] at g
    unfold near id at e
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,exists_eq_left,pair]
    grind only

namespace Joint

-- Write t = 12s and y for the number of letters. The two ears are the
-- triangles on {−4,−5,u} and {0,5,v} attached to the strip.
private def ear (t y : Nat) := flipGraph (base t y) (t-3) (t-1) (t+3) (t+3+y)
private def both (t : Nat) := flipGraph (ear t 3) 1 3 (t+4) (t+6)
private def pent (t : Nat) (G : Graph) :=
  flipGraph (flipGraph G (t+1) (t+2) (t-4) (t-3)) (t+1) (t-4) (t-1) (t-3)
private def six (t : Nat) := pent t (ear t 2)
private def seven (t : Nat) :=
  flipGraph (flipGraph (flipGraph (pent t (both t)) t 2 (t+4) (t+5)) 7 10 2 3) (t+4) 0 7 10

private def avoids (a b i j k : Nat) :=
  (i ≠ a ∧ j ≠ a ∧ k ≠ a) ∨ (i ≠ b ∧ j ≠ b ∧ k ≠ b)

private theorem saved {a b c d i j k : Nat} (f : T i j k) (h : avoids a b i j k) :
    flipFaces T a b c d i j k := by
  exact .inl ⟨f,by grind [avoids,triangle],by grind [avoids,triangle]⟩

private theorem outside {a b c : Nat} (h : 12*s+2 ≤ a ∨ 12*s+2 ≤ b ∨ 12*s+2 ≤ c) :
    ¬ inStrip joint (12*s+2) false a b c := by
  intro H
  obtain ⟨j,hj,g⟩ := H.window
  have small (y : Nat) (hy : y = a ∨ y = b ∨ y = c) : y < 12*s+2 := by
    rcases g y hy with rfl|rfl|rfl
    · exact joint_lt _ _ (by omega)
    · exact joint_lt _ _ (by omega)
    · exact joint_lt _ _ hj
  have := small a (.inl rfl)
  have := small b (.inr (.inl rfl))
  have := small c (.inr (.inr rfl))
  omega

private theorem separated {a b c : Nat} (h : index a + 3 ≤ index b ∨ index b + 3 ≤ index a) :
    ¬ inStrip joint (12*s+2) false a b c := by
  intro H
  obtain ⟨j,hj,g⟩ := H.window
  have ix (y : Nat) (hy : y = a ∨ y = b ∨ y = c) : j ≤ index y ∧ index y ≤ j+2 := by
    rcases g y hy with rfl|rfl|rfl <;> rw [index_joint] <;> omega
  have := ix a (.inl rfl)
  have := ix b (.inr (.inl rfl))
  omega

-- The pentagon and the six extra faces for residue seven, after insertion.
private structure Pentagon (M : Nat) (U : Triangles) : Prop where
  first : U (M-5) (M-3) (M-6)
  second : U (M-3) (M-1) (M-6)
  third : U (M-3) (M-4) (M-1)

private structure LastFaces (M : Nat) (U : Triangles) : Prop where
  left : U (M-2) 3 (M+1)
  right : U 3 (M-2) (M+2)
  upper : U 6 8 3
  lower : U 8 6 5
  back : U 1 (M+1) 8
  front : U (M+1) 1 6

private theorem attach {y : Nat} (hs : 4 ≤ s) (hy : 2 ≤ y)
    (h : Tri (initial (12*s+3) y 0) T) (strip : JointStrip s T) (fs : JointFaces (12*s+3) T) :
    ∃ A U, Tri A U ∧ Models s A (ear (12*s) y) ∧ Pentagon (12*s+3) U ∧
      (∀ i j k, T i j k → ¬ inStrip joint (12*s+2) false i j k →
         avoids (12*s+3-4) (12*s+3-5) i j k → U i j k) ∧ U 5 0 (12*s+3+y) := by
  obtain ⟨U,r⟩ := start h hs strip
  have e := r.keep fs.ear (outside (by omega))
  have left : joint (12*s-3) = 12*s+3-4 := by unfold joint; split_ifs <;> omega
  have right : joint (12*s-3+2) = 12*s+3-5 := by unfold joint; split_ifs <;> omega
  have side := r.side (joint_inj s) (12*s-3) (by omega)
  rw [ite_eq_left (by simp; omega),left,right] at side
  have m := base_model s y
  have il : chart s (12*s-3) = 12*s+3-4 := (chart_joint _ (by omega)).trans left
  have ir : chart s (12*s-1) = 12*s+3-5 := by
    rw [chart_joint _ (by omega), show 12*s-1 = 12*s-3+2 by omega, right]
  have ic := chart_end s (12*s+3) (by omega)
  have ix := chart_end s (12*s+3+y) (by omega)
  have no := m.absent ic ix (by unfold base; omega)
  have f := r.tri.flip e side (by omega) no
  refine ⟨_,_, f, m.flip il ir ic ix, ⟨?_,?_,?_⟩, ?_, ?_⟩
  · have t := r.keep (h.turn fs.first) (separated (by unfold index; split_ifs <;> omega))
    exact saved (r.tri.turn (r.tri.turn t)) (by unfold avoids; omega)
  · exact saved (r.keep fs.second (outside (by omega))) (by unfold avoids; omega)
  · exact saved (r.keep fs.third (outside (by omega))) (by unfold avoids; omega)
  · exact fun _ _ _ t p a => saved (r.keep t p) a
  · have t : U 5 0 (12*s+3+y) := r.side (joint_inj s) 1 (by omega)
    exact saved t (by unfold avoids; omega)

private theorem attachV (hs : 4 ≤ s) (h : Tri (initial (12*s+3) 3 0) T) (strip : JointStrip s T)
    (fs : SevenFaces (12*s+3) T) :
    ∃ A U, Tri A U ∧ Models s A (both (12*s)) ∧ Pentagon (12*s+3) U ∧ LastFaces (12*s+3) U := by
  obtain ⟨B,U,tri,m,p,keep,rim⟩ := attach hs (by decide) h strip fs.toJointFaces
  have e := keep _ _ _ fs.earV (outside (by omega)) (by unfold avoids; omega)
  have ia : chart s 1 = 0 := chart_joint _ (by omega)
  have ib : chart s 3 = 5 := chart_joint _ (by omega)
  have iv := chart_end s (12*s+4) (by omega)
  have ix := chart_end s (12*s+6) (by omega)
  have no := m.absent iv ix (by unfold ear flipGraph base pair; omega)
  have f := tri.flip e rim (by omega) no
  refine ⟨_,_,f,m.flip ia ib iv ix,⟨?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_⟩⟩
  · exact saved p.first (by unfold avoids; omega)
  · exact saved p.second (by unfold avoids; omega)
  · exact saved p.third (by unfold avoids; omega)
  · exact saved (keep _ _ _ fs.left (outside (by omega)) (by unfold avoids; omega))
      (by unfold avoids; omega)
  · exact saved (keep _ _ _ fs.right (outside (by omega)) (by unfold avoids; omega))
      (by unfold avoids; omega)
  · exact saved (keep _ _ _ fs.upper (separated (by decide)) (by unfold avoids; omega))
      (by unfold avoids; omega)
  · exact saved (keep _ _ _ (h.turn (h.turn fs.lower)) (separated (by decide)) (by unfold avoids; omega))
      (by unfold avoids; omega)
  · exact saved (keep _ _ _ (h.turn fs.back) (outside (by omega)) (by unfold avoids; omega))
      (by unfold avoids; omega)
  · exact saved (keep _ _ _ (h.turn (h.turn fs.front)) (outside (by omega)) (by unfold avoids; omega))
      (by unfold avoids; omega)

-- Flip the two diagonals at −3 in the pentagon.
private theorem move (hs : 4 ≤ s) (tri : Tri A T) (m : Models s A G)
    (p : Pentagon (12*s+3) T)
    (gap : ¬ G (12*s-4) (12*s-3)) (earGap : ¬ G (12*s-1) (12*s-3)) :
    ∃ A U, Tri A U ∧ Models s A (pent (12*s) G) ∧
      (LastFaces (12*s+3) T → LastFaces (12*s+3) U) := by
  have i₃ : chart s (12*s+1) = 12*s+3-3 := by
    rw [chart_joint _ (by omega)]; unfold joint; split_ifs <;> omega
  have i₁ : chart s (12*s+2) = 12*s+3-1 := by rw [chart_end s _ (by omega)]; omega
  have i₆ : chart s (12*s-4) = 12*s+3-6 := by
    rw [chart_joint _ (by omega)]; unfold joint; split_ifs <;> omega
  have i₄ : chart s (12*s-3) = 12*s+3-4 := by
    rw [chart_joint _ (by omega)]; unfold joint; split_ifs <;> omega
  have i₅ : chart s (12*s-1) = 12*s+3-5 := by
    rw [chart_joint _ (by omega)]; unfold joint; split_ifs <;> omega
  have t := tri.flip p.second (tri.turn (tri.turn p.third)) (by omega) (m.absent i₆ i₄ gap)
  have m' := m.flip i₃ i₁ i₆ i₄
  have no := m'.absent i₅ i₄ (by unfold flipGraph pair; grind only)
  have u := t.flip (saved (tri.turn p.first) (by unfold avoids; omega))
    (.inr (.inr (.inr (.inr ⟨rfl,rfl,rfl⟩)))) (by omega) no
  refine ⟨_,_,u,m'.flip i₃ i₆ i₅ i₄,?_⟩
  intro f
  constructor
  · exact saved (saved f.left (by unfold avoids; omega)) (by unfold avoids; omega)
  · exact saved (saved f.right (by unfold avoids; omega)) (by unfold avoids; omega)
  · exact saved (saved f.upper (by unfold avoids; omega)) (by unfold avoids; omega)
  · exact saved (saved f.lower (by unfold avoids; omega)) (by unfold avoids; omega)
  · exact saved (saved f.back (by unfold avoids; omega)) (by unfold avoids; omega)
  · exact saved (saved f.front (by unfold avoids; omega)) (by unfold avoids; omega)

-- The last three flips for residue seven.
private theorem restore (hs : 4 ≤ s) (tri : Tri A T) (m : Models s A (pent (12*s) (both (12*s))))
    (fs : LastFaces (12*s+3) T) : ∃ A U, Tri A U ∧ Models s A (seven (12*s)) := by
  have i₂ : chart s (12*s) = 12*s+3-2 := by
    rw [chart_joint _ (by omega)]; unfold joint; split_ifs <;> omega
  have c₁ : chart s 0 = 1 := chart_joint _ (by omega)
  have c₃ : chart s 2 = 3 := chart_joint _ (by omega)
  have c₅ : chart s 3 = 5 := chart_joint _ (by omega)
  have c₆ : chart s 7 = 6 := chart_joint _ (by omega)
  have c₈ : chart s 10 = 8 := chart_joint _ (by omega)
  have v := chart_end s (12*s+4) (by omega)
  have w := chart_end s (12*s+5) (by omega)
  have no := m.absent v w (by simp only [pent,both,ear,flipGraph,base,pair]; grind only)
  have t := tri.flip fs.left fs.right (by omega) no
  have m' := m.flip i₂ c₃ v w
  have missing := m'.absent c₃ c₅ (by simp only [pent,both,ear,flipGraph,base,stair,pair]; grind only)
  have u := t.flip (saved fs.upper (by unfold avoids; omega))
    (saved fs.lower (by unfold avoids; omega)) (by decide) missing
  have m'' := m'.flip c₆ c₈ c₃ c₅
  have gap := m''.absent c₆ c₈ (by simp [flipGraph,pair])
  have z := u.flip
    (saved (saved fs.front (by unfold avoids; omega)) (by unfold avoids; omega))
    (saved (saved fs.back (by unfold avoids; omega)) (by unfold avoids; omega)) (by decide) gap
  exact ⟨_,_,z,m''.flip v c₁ c₆ c₈⟩

-- The input i is a strip position, the output its position in the
-- Hamiltonian cycle. In both cycles the four vertices at the end of
-- the internal path move to positions 1 through 4, just after vertex 1.
private def position (t y i : Nat) : Nat :=
  if i = 0 then 0
  else if i ≤ t-4 then
    if y = 3 ∧ i = 1 then 6 else if y = 3 ∧ i = 2 then 5 else i+4
  else if i ≤ t then i+4-t
  else if i ≤ t+2 then i
  else if i = t+3 then t+5
  else if i = t+4 then t+2*y
  else if i = t+3+y then t+3 else t+4

private theorem position_bound {t y i : Nat} (ht : 48 ≤ t) (hy : y = 2 ∨ y = 3) (hi : i < t+4+y) :
    position t y i < t+4+y := by
  unfold position
  split_ifs <;> omega

private theorem position_inj {t y : Nat} (ht : 48 ≤ t) (hy : y = 2 ∨ y = 3) :
    Set.InjOn (position t y) (Set.Iio (t+4+y)) := by
  intro i hi j hj h
  change i < t+4+y at hi
  change j < t+4+y at hj
  unfold position at h
  grind only

-- Missing edges after all flips, with i < j in strip coordinates.
private def gap (t y i j : Nat) :=
  (1 ≤ i ∧ i < t ∧ i ≠ t-4 ∧ (y = 2 ∨ i ≠ 2) ∧ j = i+1) ∨
  (i = t-4 ∧ j = t+1) ∨ (i = t+1 ∧ j = t+2) ∨ (i = t+2 ∧ j = t+3+y) ∨
  (i = t+3 ∧ j = t+4) ∨ (i = t+2+y ∧ j = t+3+y) ∨
  (y = 3 ∧ ((i = t+3 ∧ j = t+5) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = t) ∨ (i = 0 ∧ j = t+4)))

private theorem forward {i j : Nat} (hij : i < j) (a b : Nat) (h : a < b) :
    pair a b i j ↔ i = a ∧ j = b := by unfold pair; omega

private theorem backward {i j : Nat} (hij : i < j) (a b : Nat) (h : b < a) :
    pair a b i j ↔ i = b ∧ j = a := by unfold pair; omega

private theorem gap_six {t i j : Nat} (ht : 48 ≤ t) (hij : i < j) (hj : j < t+6) :
    ¬ six t i j ↔ gap t 2 i j := by
  unfold six pent ear flipGraph base stair gap
  simp (disch := omega) only [forward hij, backward hij]
  grind only

set_option maxHeartbeats 1000000 in
private theorem gap_seven {t i j : Nat} (ht : 48 ≤ t) (hij : i < j) (hj : j < t+7) :
    ¬ seven t i j ↔ gap t 3 i j := by
  unfold seven pent both ear flipGraph base stair gap
  simp (disch := omega) only [forward hij, backward hij]
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 7 ∨ i = t-4 ∨ i = t-3 ∨ i = t ∨
      i = t+1 ∨ i = t+2 ∨ i = t+3 ∨ i = t+4 ∨ i = t+5 ∨
      (i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 7 ∧ i ≠ t-4 ∧ i ≠ t-3 ∧ i ≠ t ∧ i < t) := by omega
  rcases cases with h|h|h|h|h|h|h|h|h|h|h|h|h <;> grind only

private theorem edgesSix {t i j : Nat} (ht : 48 ≤ t) (hij : i < j) (hj : j < t+6) :
    near (t+6) (position t 2 i) (position t 2 j) ↔
      gap t 2 i j ∨ (i = 0 ∧ j = t-3) ∨ (i = 1 ∧ j = t) ∨ (i = 0 ∧ j = t+3) := by
  unfold near position gap
  grind only

private theorem edgesSeven {t i j : Nat} (ht : 48 ≤ t) (hij : i < j) (hj : j < t+7) :
    near (t+7) (position t 3 i) (position t 3 j) ↔ gap t 3 i j ∨ (i = 0 ∧ j = t-3) := by
  unfold near position gap
  grind only

private theorem six_end (hs : 4 ≤ s) (tri : Tri A T) (m : Models s A (six (12*s))) :
    Embeds (12*s+6) (cycleGraph (12*s+6)) (lower (12*s+6)) := by
  have ht : 48 ≤ 12*s := by omega
  refine finish tri m (by omega) ?_ (position (12*s) 2)
    (fun _ hi => position_bound ht (.inl rfl) hi) (position_inj ht (.inl rfl))
    [(0,12*s-3),(1,12*s),(0,12*s+3)] ?_ ?_ ?_ (by omega)
  · intro i j h
    unfold six pent ear flipGraph base pair at h
    grind only
  · rw [excess_eq (by omega) (by decide)]
    simp
  · intro i j hij hj g
    exact (edgesSix ht hij hj).mpr (.inl ((gap_six ht hij hj).mp g))
  · intro i j hij hj g e
    have gap' := (edgesSix ht hij hj).mp e
    rw [← gap_six ht hij hj] at gap'
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,exists_eq_left,pair]
    grind only

private theorem seven_end (hs : 4 ≤ s) (tri : Tri A T) (m : Models s A (seven (12*s))) :
    Embeds (12*s+7) (cycleGraph (12*s+7)) (lower (12*s+7)) := by
  have ht : 48 ≤ 12*s := by omega
  refine finish tri m (by omega) ?_ (position (12*s) 3)
    (fun _ hi => position_bound ht (.inr rfl) hi) (position_inj ht (.inr rfl))
    [(0,12*s-3)] ?_ ?_ ?_ (by omega)
  · intro i j h
    unfold seven pent both ear flipGraph base pair at h
    grind only
  · rw [excess_eq (by omega) (by decide)]
    simp
  · intro i j hij hj g
    exact (edgesSeven ht hij hj).mpr (.inl ((gap_seven ht hij hj).mp g))
  · intro i j hij hj g e
    have gap' := (edgesSeven ht hij hj).mp e
    rw [← gap_seven ht hij hj] at gap'
    simp only [List.mem_cons,List.not_mem_nil,or_false,exists_eq_left,pair]
    grind only

end Joint

theorem jointSix (hs : 4 ≤ s) (h : Tri (initial (12*s+3) 2 0) T)
    (strip : JointStrip s T) (faces : JointFaces (12*s+3) T) :
    Embeds (12*s+6) (cycleGraph (12*s+6)) (lower (12*s+6)) := by
  obtain ⟨A,U,tri,m,p,_⟩ := attach hs (by decide) h strip faces
  obtain ⟨_,_,t,m',_⟩ := move hs tri m p
    (by unfold ear flipGraph base stair pair; grind only)
    (by unfold ear flipGraph base stair pair; grind only)
  exact six_end hs t m'

theorem jointSeven (hs : 4 ≤ s) (h : Tri (initial (12*s+3) 3 0) T)
    (strip : JointStrip s T) (faces : SevenFaces (12*s+3) T) :
    Embeds (12*s+7) (cycleGraph (12*s+7)) (lower (12*s+7)) := by
  obtain ⟨A,U,tri,m,p,f⟩ := attachV hs h strip faces
  obtain ⟨_,_,t,m',keep⟩ := move hs tri m p
    (by unfold both ear flipGraph base stair pair; grind only)
    (by unfold both ear flipGraph base stair pair; grind only)
  obtain ⟨_,_,u,m''⟩ := restore hs t m' (keep f)
  exact seven_end hs u m''

end Genus
end

/-! ## Turns for the common strip and flips -/

@[expose] public section
namespace Genus

-- Each entry gives the row and the two consecutive differences at
-- the middle vertex, after the relabeling i ↦ 4i+1.
def jointPairs (s : Nat) : List (Nat × Nat × Nat) :=
  let M := 12*s+3
  [(0,M-2,M-3), (0,M-3,2), (2,1,3), (2,3,2), (1,M-5,M-3), (1,M-3,M-1)]

def sixPairs (s : Nat) : List (Nat × Nat × Nat) :=
  let M := 12*s+3
  (2,M,M-1) :: jointPairs s

def sevenPairs (s : Nat) : List (Nat × Nat × Nat) :=
  let M := 12*s+3
  [(0,M+1,5), (1,M+1,5), (0,M+2,M-5), (2,M+1,M-7)] ++ sixPairs s

def JointTurns (s : Nat) (L : List (Nat × Nat × Nat)) (T : Triangles) : Prop :=
  ∀ u v w, v < 12*s+3 → (v%3, diff (12*s+3) v u, diff (12*s+3) v w) ∈ L → T u v w

variable {s Y : Nat} {T : Triangles}

theorem jointStripOfTurns (hs : 4 ≤ s) (turns : JointTurns s (jointPairs s) T) :
    JointStrip s T := by
  intro i hi
  have cases : i%6 = 0 ∨ i%6 = 1 ∨ i%6 = 2 ∨ i%6 = 3 ∨ i%6 = 4 ∨ i%6 = 5 := by omega
  have next : (i+1)%6 = (i%6+1)%6 := by rw [Nat.mod_add_mod]
  have last : (i+2)%6 = (i%6+2)%6 := by rw [Nat.mod_add_mod]
  have parity : i%2 = (i%6)%2 := by omega
  rcases cases with r|r|r|r|r|r <;>
    simp [stripFace,joint,next,last,parity,r] <;>
    refine turns _ _ _ (by omega) ?_ <;>
    simp only [jointPairs, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, diff] <;>
    grind only

-- Rotate a face to put its prescribed turn at a numerical vertex.
theorem jointFacesOfTurns (hs : 4 ≤ s) (H : Tri (initial (12*s+3) Y 0) T)
    (turns : JointTurns s (sixPairs s) T) : JointStrip s T ∧ JointFaces (12*s+3) T := by
  have strip := jointStripOfTurns (T := T) hs (fun u v w hv h =>
    turns u v w hv (List.mem_cons_of_mem _ h))
  refine ⟨strip, H.turn ?_, ?_, H.turn ?_, ?_⟩
  all_goals
    refine turns _ _ _ (by omega) ?_
    simp only [sixPairs,jointPairs,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,diff]
    grind only

theorem sevenFacesOfTurns (hs : 4 ≤ s) (H : Tri (initial (12*s+3) Y 0) T)
    (turns : JointTurns s (sevenPairs s) T) : JointStrip s T ∧ SevenFaces (12*s+3) T := by
  obtain ⟨strip,base⟩ := jointFacesOfTurns hs H (fun u v w hv h =>
    turns u v w hv (List.mem_append_right _ h))
  refine ⟨strip, base, H.turn ?_, H.turn ?_, H.turn ?_, H.turn ?_, ?_, H.turn ?_, H.turn ?_⟩
  all_goals
    refine turns _ _ _ (by omega) ?_
    simp only [sevenPairs,sixPairs,jointPairs,List.mem_append,List.mem_cons,
      List.not_mem_nil,Prod.mk.injEq,diff]
    grind only

end Genus
end

/-! ## Joining paths for residues 2, 10 and 11 -/

@[expose] public section
namespace Genus

/-- The steps at u and v in the four-triangle strip. Here q represents
the directed step of the missing cycles and b represents a-q. -/
def fourFaces (T : Triangles) (M q a b : Nat) : Prop :=
  T b 0 M ∧ T 0 a M ∧ T q a (M+1) ∧ T a 0 (M+1)

/-- The six faces after multiplying numerical labels by four. -/
def sixFaces (T : Triangles) (M : Nat) : Prop :=
  T 0 8 M ∧ T 8 1 M ∧ T 2 7 (M+1) ∧ T 7 3 (M+1) ∧ T 2 0 7 ∧ T 0 2 8

namespace Short

variable {n M h q a b i j z : Nat} {A : Graph} {T : Triangles}

/-- Close a Hamiltonian path in the complement by deleting a single edge. -/
private theorem finishPath (H : Tri A T) (hn : 5 ≤ n) (ex : excess n = 1)
    (bound : ∀ {u v}, A u v → u < n) (p : Nat → Nat)
    (small : ∀ i, i < n → p i < n)
    (inj : ∀ i j, i < j → j < n → p i ≠ p j)
    (path : ∀ i j, i < j → j < n → (A (p i) (p j) ↔ i+1 < j)) :
    Embeds n (cycleGraph n) (lower n) := by
  obtain ⟨e,eb,ep⟩ := extendOrder p (by
    intro i hi j hj eq
    exact le_antisymm (le_of_not_gt fun gt => inj j i gt hi eq.symm)
      (le_of_not_gt fun gt => inj i j gt hj eq)) small
  let B : Graph := fun u v => cycleGraph n (e.symm u) (e.symm v)
  have cy : CycleComplement n B := ⟨e,eb,by simp [B]⟩
  have edge (u v : Nat) :
      A (e u) (e v) ↔ cycleGraph n u v ∨ pair 0 (n-1) u v := by
    by_cases hu : u < n
    · by_cases hv : v < n
      · rw [ep u hu,ep v hv]
        rcases lt_trichotomy u v with h|h|h
        · rw [path u v h hv]
          unfold cycleGraph pair
          rw [cycle_mod hu hv]
          split <;> omega
        · subst v
          have no := H.loopless (p u)
          unfold cycleGraph pair
          rw [cycle_mod hu hu]
          simp only [no,false_iff]; split <;> omega
        · rw [show A (p u) (p v) ↔ A (p v) (p u) from ⟨H.symm,H.symm⟩,path v u h hu]
          unfold cycleGraph pair
          rw [cycle_mod hu hv]
          split <;> omega
      · have no : ¬ A (e u) (e v) := fun h => hv ((eb _).mpr (bound (H.symm h)))
        unfold cycleGraph pair
        simp only [no,false_iff]; omega
    · have no : ¬ A (e u) (e v) := fun h => hu ((eb _).mpr (bound h))
      unfold cycleGraph pair
      simp only [no,false_iff]; omega
  refine H.finish hn bound cy ?_ (edges := [(e 0,e (n-1))]) ?_ (by simp [ex])
  · intro u v hv
    obtain ⟨x,rfl⟩ := e.surjective u
    obtain ⟨y,rfl⟩ := e.surjective v
    exact (edge x y).mpr (.inl (by simpa [B] using hv))
  · intro u v hv
    obtain ⟨x,rfl⟩ := e.surjective u
    obtain ⟨y,rfl⟩ := e.surjective v
    simpa [B,pair] using (edge x y).mp hv

-- Follow the step q around its cycle, starting at z.
private def walk (M q z i : Nat) := (z + i*q)%M

private theorem inject (hm : M = 2*h) (hh : 0 < h) (hg : M.gcd q = 2)
    (hi : i < h) (hj : j < h) :
    walk M q z i = walk M q z j ↔ i = j := by
  refine ⟨fun eq => ?_, by rintro rfl; rfl⟩
  have eq' : z+i*q ≡ z+j*q [MOD M] := eq
  have e := (eq'.add_left_cancel' z).cancel_right_div_gcd (by omega)
  rw [hg,show M/2 = h by omega] at e
  exact (Nat.mod_eq_of_lt hi).symm.trans (Eq.trans e (Nat.mod_eq_of_lt hj))

private theorem walkStep (M q z i : Nat) :
    (walk M q z i + q)%M = walk M q z (i+1) := by
  unfold walk
  rw [Nat.mod_add_mod, Nat.succ_mul, Nat.add_assoc]

private theorem walkEnd (hm : M = 2*h) (hq : q%2 = 0) (hz : z < M) :
    walk M q z h = z := by
  have e : h*q = M*(q/2) := by
    calc h*q = h*(2*(q/2)) := by rw [show 2*(q/2) = q by omega]
         _ = M*(q/2) := by rw [hm]; ring
  unfold walk
  rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hz]

private theorem forward (hm : M = 2*h) (hh : 2 < h) (hg : M.gcd q = 2)
    (hq : q%2 = 0) (hq' : q < M) (hz : z < M) (hi : i < h) (hj : j < h) :
    diff M (walk M q z i) (walk M q z j) = q ↔
      i+1 = j ∨ i+1 = h ∧ j = 0 := by
  let x := walk M q z i
  let y := walk M q z j
  have hx : x < M := Nat.mod_lt _ (by omega)
  have same : diff M x y = q ↔ (x+q)%M = y := by
    rw [show (x+q)%M = advance M x q by simp [advance,hq'.not_ge]]
    exact ⟨fun e => by rw [← e,advance_diff hx], fun e => by rw [← e,diff_advance hx]⟩
  rw [same,walkStep]
  by_cases last : i+1 = h
  · rw [last,walkEnd hm hq hz]
    have start : walk M q z 0 = z := by simp [walk,Nat.mod_eq_of_lt hz]
    have eq := inject (z := z) hm (by omega) hg (show 0 < h by omega) hj
    rw [start] at eq
    rw [eq]
    omega
  · rw [inject hm (by omega) hg (by omega) hj]
    omega

private theorem walkAdj (hm : M = 2*h) (hh : 2 < h) (hg : M.gcd q = 2)
    (hq : q%2 = 0) (hq' : q < M) (hz : z < M) (ij : i < j) (hj : j < h) :
    initial M 2 q (walk M q z i) (walk M q z j) ↔
      i+1 < j ∧ ¬ (i = 0 ∧ j+1 = h) := by
  have hi := ij.trans hj
  have neq := (inject (z := z) hm (by omega) hg hi hj).not.mpr ij.ne
  have small (k : Nat) : walk M q z k < M := Nat.mod_lt _ (by omega)
  have forw := forward hm hh hg hq hq' hz hi hj
  have back := forward hm hh hg hq hq' hz hj hi
  rw [diff_reverse (small i) (small j) neq] at back
  have pos : 0 < diff M (walk M q z i) (walk M q z j) := by
    have x := small i
    have y := small j
    unfold diff
    split_ifs <;> omega
  have lt := (diff_lt (small i)).mpr (small j)
  rw [initial.numeric (small i)]
  unfold inRow
  omega

private theorem parity (hm : M = 2*h) (hq : q%2 = 0) (z i : Nat) :
    walk M q z i % 2 = z%2 := by
  unfold walk
  rw [Nat.mod_mod_of_dvd _ (show 2 ∣ M from ⟨h,hm⟩),Nat.add_mod, Nat.mul_mod, hq]
  simp

-- The two broken cycles run q,...,0 and a,...,b. The two letters
-- inserted between them are M and M+1.
structure Parts (M h q a b : Nat) : Prop where
  size : M = 2*h
  long : 2 < h
  gcd : M.gcd q = 2
  even : q%2 = 0
  pos : 0 < q
  small : q < M
  odd : a%2 = 1
  start : a < M
  last : b < M
  join : (b+q)%M = a

private def order (M h q a i : Nat) :=
  if i < h then walk M q q i
  else if i < h+2 then M+(i-h)
  else walk M q a (i-(h+2))

private def joined (M q a b : Nat) :=
  flipGraph (flipGraph (initial M 2 q) 0 M b a) a (M+1) q 0

namespace Parts

variable (P : Parts M h q a b)
include P

private theorem atEnd {x : Nat} (hx : x < M) (hz : z < M)
    (e : (x+q)%M = z) (hi : i < h) : walk M q z i = x ↔ i+1 = h := by
  have hh := P.long
  have lt : h-1 < h := by omega
  have f : (walk M q z (h-1)+q)%M = z := by
    rw [walkStep,Nat.sub_add_cancel (by omega),walkEnd P.size P.even hz]
  have eq : walk M q z (h-1) = x := by
    have c : walk M q z (h-1)+q ≡ x+q [MOD M] := f.trans e.symm
    have r := c.add_right_cancel' q
    unfold Nat.ModEq at r
    rwa [Nat.mod_eq_of_lt (show walk M q z (h-1) < M from Nat.mod_lt _ (by omega)),
      Nat.mod_eq_of_lt hx] at r
  have k := inject (z := z) P.size (by omega) P.gcd hi lt
  rw [eq] at k
  rw [k]
  omega

private theorem atStart (hz : z < M) (hi : i < h) : walk M q z i = z ↔ i = 0 := by
  have hh := P.long
  have k := inject (z := z) P.size (by omega) P.gcd hi (show 0 < h by omega)
  rwa [show walk M q z 0 = z by simp [walk,Nat.mod_eq_of_lt hz]] at k

private theorem evenWalk (hi : i < h) :
    walk M q q i < M ∧ walk M q q i%2 = 0 ∧
    (walk M q q i = q ↔ i = 0) ∧ (walk M q q i = 0 ↔ i+1 = h) := by
  have lt := P.small
  exact ⟨Nat.mod_lt _ (by omega), (parity P.size P.even q i).trans P.even,
    P.atStart lt hi, P.atEnd (by omega) lt (by simp [Nat.mod_eq_of_lt lt]) hi⟩

private theorem oddWalk (hi : i < h) :
    walk M q a i < M ∧ walk M q a i%2 = 1 ∧
    (walk M q a i = a ↔ i = 0) ∧ (walk M q a i = b ↔ i+1 = h) := by
  have lt := P.start
  exact ⟨Nat.mod_lt _ (by omega), (parity P.size P.even a i).trans P.odd,
    P.atStart lt hi, P.atEnd P.last lt P.join hi⟩

private theorem oddLast : b%2 = 1 := by
  have hh := P.long
  obtain ⟨_,p,_,e⟩ := P.oddWalk (show h-1 < h by omega)
  rw [e.mpr (by omega)] at p
  exact p

private theorem smallOrder (i : Nat) (hi : i < M+2) : order M h q a i < M+2 := by
  have size := P.size
  unfold order
  split_ifs
  · have := (P.evenWalk (show i < h by assumption)).1
    omega
  · omega
  · have := (P.oddWalk (show i-(h+2) < h by omega)).1
    omega

private theorem injectOrder (i j : Nat) (ij : i < j) (hj : j < M+2) :
    order M h q a i ≠ order M h q a j := by
  have size := P.size
  have long := P.long
  unfold order
  split_ifs
  · exact (inject P.size (by omega) P.gcd (by omega) (by omega)).not.mpr ij.ne
  · have := P.evenWalk (show i < h by omega)
    omega
  · have := P.evenWalk (show i < h by omega)
    have := P.oddWalk (show j-(h+2) < h by omega)
    omega
  · omega
  · omega
  · have := P.oddWalk (show j-(h+2) < h by omega)
    omega
  · omega
  · omega
  · exact (inject P.size (by omega) P.gcd (by omega) (by omega)).not.mpr (by omega)

-- On a single cycle the flip restores its wraparound edge. The only
-- missing consecutive pairs across different blocks are 0,u and v,a.
private theorem path (i j : Nat) (ij : i < j) (hj : j < M+2) :
    joined M q a b (order M h q a i) (order M h q a j) ↔ i+1 < j := by
  have size := P.size
  have long := P.long
  have even := P.even
  have odd := P.odd
  have last := P.oddLast
  have small := P.small
  have start := P.start
  have end' := P.last
  unfold order joined flipGraph pair
  split_ifs
  · have left := P.evenWalk (show i < h by omega)
    have right := P.evenWalk (show j < h by omega)
    rw [walkAdj P.size P.long P.gcd P.even P.small P.small ij (by omega)]
    grind
  · have left := P.evenWalk (show i < h by omega)
    grind [initial,inRow,diff]
  · have left := P.evenWalk (show i < h by omega)
    have right := P.oddWalk (show j-(h+2) < h by omega)
    grind [initial,inRow,diff]
  · omega
  · grind [initial,inRow,diff]
  · have right := P.oddWalk (show j-(h+2) < h by omega)
    grind [initial,inRow,diff]
  · omega
  · omega
  · have left := P.oddWalk (show i-(h+2) < h by omega)
    have right := P.oddWalk (show j-(h+2) < h by omega)
    rw [walkAdj P.size P.long P.gcd P.even P.small P.start
      (show i-(h+2) < j-(h+2) by omega) (by omega)]
    grind

private theorem finish (H : Tri (initial M 2 q) T) (faces : fourFaces T M q a b)
    (ex : excess (M+2) = 1) : Embeds (M+2) (cycleGraph (M+2)) (lower (M+2)) := by
  obtain ⟨f₁,f₂,f₃,f₄⟩ := faces
  have big : 5 ≤ M := by have := P.size; have := P.long; omega
  have hs := P.small
  have hp := P.pos
  have ha := P.start
  have hb := P.last
  have ho := P.odd
  have hl := P.oddLast
  have he := P.even
  have diffBA : diff M b a = q := by
    have eq : advance M b q = a := by simp [advance,hs.not_ge,P.join]
    rw [←eq,diff_advance hb]
  -- Replace 0,u by b,a and then a,v by q,0.
  have h₁ := H.flip (H.turn f₁) (H.turn (H.turn f₂))
    (by intro h; rw [h] at diffBA; unfold diff at diffBA; split_ifs at diffBA <;> omega)
    (by rw [initial.numeric hb,diffBA]; unfold inRow; omega)
  have h₂ := h₁.flip (a := a) (b := M+1) (c := q) (d := 0)
    (.inl ⟨H.turn f₃,by unfold triangle; omega,by unfold triangle; omega⟩)
    (.inl ⟨H.turn (H.turn f₄),by unfold triangle; omega,by unfold triangle; omega⟩)
    (by omega) (by unfold flipGraph pair initial inRow diff; split_ifs <;> omega)
  have bound {u v} (e : joined M q a b u v) : u < M+2 := by
    unfold joined flipGraph initial pair at e
    omega
  exact finishPath h₂ (by omega) ex bound _ P.smallOrder P.injectOrder P.path

end Parts
end Short

theorem shortTwo {s : Nat} (hs : 4 ≤ s) {T : Triangles}
    (H : Tri (initial (12*s) 2 2) T)
    (faces : fourFaces T (12*s) (12*s-2) (4*s+1) (4*s+3)) :
    Embeds (12*s+2) (cycleGraph (12*s+2)) (lower (12*s+2)) := by
  have P : Short.Parts (12*s) (6*s) (12*s-2) (4*s+1) (4*s+3) := by
    constructor
    · omega
    · omega
    · nth_rw 1 [show 12*s = 2+(12*s-2) by omega]
      rw [Nat.gcd_add_self_left]
      exact Nat.gcd_eq_left (Nat.dvd_of_mod_eq_zero (by omega))
    all_goals try omega
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  have eq : initial (12*s) 2 2 = initial (12*s) 2 (12*s-2) := by
    funext u v
    apply propext
    unfold initial inRow
    omega
  rw [eq] at H
  exact P.finish H faces (by rw [excess_eq (by omega) (by decide : 2 < 12)])

theorem shortTen {s : Nat} (hs : 3 ≤ s) {T : Triangles}
    (H : Tri (initial (12*s+8) 2 (4*s+2)) T)
    (faces : fourFaces T (12*s+8) (4*s+2) (8*s+5) (4*s+3)) :
    Embeds (12*s+10) (cycleGraph (12*s+10)) (lower (12*s+10)) := by
  have P : Short.Parts (12*s+8) (6*s+4) (4*s+2) (8*s+5) (4*s+3) := by
    constructor
    · omega
    · omega
    · rw [show 12*s+8 = 2+3*(4*s+2) by omega,Nat.gcd_comm,Nat.gcd_add_mul_right_right,Nat.gcd_comm]
      exact Nat.gcd_eq_left (Nat.dvd_of_mod_eq_zero (by omega))
    all_goals try omega
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  exact P.finish H faces (by rw [excess_eq (by omega) (by decide : 10 < 12)])

namespace Short
-- In reverse order the path is 3,4,5,6,7,v,u,8,9,...,M-1,0,2,1.
private def order11 (M i : Nat) :=
  if i < 5 then i+3 else if i < 7 then M+6-i else
  if i < M-1 then i+1 else if i = M-1 then 0 else M+2-i

private def opened (M : Nat) :=
  flipGraph (flipGraph (flipGraph (initial M 2 1) 8 M 0 1) 7 (M+1) 2 3) 2 0 7 8

private theorem path11 (hm : 12 ≤ M) (i j : Nat) (ij : i < j) (hj : j < M+2) :
    opened M (order11 M i) (order11 M j) ↔ i+1 < j := by
  unfold order11
  split_ifs <;> unfold opened flipGraph pair initial inRow diff <;> grind

private theorem finish11 (hm : 12 ≤ M) (ex : excess (M+2) = 1)
    (H : Tri (initial M 2 1) T) (faces : sixFaces T M) :
    Embeds (M+2) (cycleGraph (M+2)) (lower (M+2)) := by
  obtain ⟨f₁,f₂,f₃,f₄,f₅,f₆⟩ := faces
  -- Replace 8,u by 0,1 and 7,v by 2,3. Then flip 2,0 to 7,8.
  have H₁ := H.flip (H.turn f₁) (H.turn (H.turn f₂)) (by decide)
    (by unfold initial inRow diff; split_ifs <;> omega)
  have H₂ := H₁.flip (a := 7) (b := M+1) (c := 2) (d := 3)
    (.inl ⟨H.turn f₃,by unfold triangle; omega,by unfold triangle; omega⟩)
    (.inl ⟨H.turn (H.turn f₄),by unfold triangle; omega,by unfold triangle; omega⟩)
    (by decide) (by unfold flipGraph pair initial inRow diff; split_ifs <;> omega)
  have H₃ := H₂.flip (a := 2) (b := 0) (c := 7) (d := 8)
    (.inl ⟨.inl ⟨f₅,by unfold triangle; omega,by unfold triangle; omega⟩,
      by unfold triangle; omega,by unfold triangle; omega⟩)
    (.inl ⟨.inl ⟨f₆,by unfold triangle; omega,by unfold triangle; omega⟩,
      by unfold triangle; omega,by unfold triangle; omega⟩)
    (by decide) (by unfold flipGraph pair initial inRow diff; split_ifs <;> omega)
  have bound {u v} (e : opened M u v) : u < M+2 := by
    unfold opened flipGraph initial pair at e
    omega
  refine finishPath H₃ (by omega) ex bound (order11 M) ?_ ?_ (path11 hm)
  · intro i hi
    unfold order11
    split_ifs <;> omega
  · intro i j ij hj
    unfold order11
    split_ifs <;> omega
end Short

theorem shortEleven {s : Nat} (hs : 4 ≤ s) {T : Triangles}
    (H : Tri (initial (12*s+9) 2 1) T)
    (faces : sixFaces T (12*s+9)) :
    Embeds (12*s+11) (cycleGraph (12*s+11)) (lower (12*s+11)) :=
  Short.finish11 (by omega) (by rw [excess_eq (by omega) (by decide : 11 < 12)]) H faces

end Genus
end

/-! ## Turns used by the flips -/

@[expose] public section
namespace Genus

-- A triple (p,a,b) records the consecutive entries a,b in row p.
-- In residue 11 these are the entries after multiplying by four.
def threePairs (s : Nat) : List (Nat × Nat × Nat) :=
  [(3, 2, 12*s), (1, 12*s-2, 12*s+1),
   (2, 4*s+1, 2), (1, 8*s-3, 8*s-1)]

def twoPairs (s : Nat) : List (Nat × Nat × Nat) :=
  [(0, 4*s+3, 12*s), (1, 8*s-1, 12*s),
   (1, 8*s-3, 12*s+1), (0, 4*s+1, 12*s+1)]

def tenPairs (s : Nat) : List (Nat × Nat × Nat) :=
  [(0, 4*s+3, 12*s+8), (1, 4*s+3, 12*s+8),
   (1, 8*s+5, 12*s+9), (0, 8*s+5, 12*s+9)]

def elevenPairs (s : Nat) : List (Nat × Nat × Nat) :=
  [(2, 12*s+1, 12*s+9), (1, 7, 12*s+9), (1, 12*s+4, 12*s+10),
   (0, 4, 12*s+10), (0, 2, 7), (2, 12*s+7, 6)]

variable {s : Nat} {T : Triangles}

theorem threeTurns (hs : 4 ≤ s) (h : ∀ u v w, v < 12*s →
    (v%4, diff (12*s) v u, diff (12*s) v w) ∈ threePairs s → T u v w) :
    ThreeFaces s T := by
  constructor <;> refine h _ _ _ (by omega) ?_
  all_goals simp [threePairs, diff]
  all_goals first | omega | split_ifs <;> omega

theorem twoTurns (hs : 4 ≤ s) (h : ∀ u v w, v < 12*s →
    (v%4, diff (12*s) v u, diff (12*s) v w) ∈ twoPairs s → T u v w) :
    fourFaces T (12*s) (12*s-2) (4*s+1) (4*s+3) := by
  repeat' apply And.intro
  all_goals refine h _ _ _ (by omega) ?_
  all_goals simp [twoPairs, diff]
  all_goals first | omega | split_ifs <;> omega

theorem tenTurns (hs : 3 ≤ s) (h : ∀ u v w, v < 12*s+8 →
    (v%4, diff (12*s+8) v u, diff (12*s+8) v w) ∈ tenPairs s → T u v w) :
    fourFaces T (12*s+8) (4*s+2) (8*s+5) (4*s+3) := by
  repeat' apply And.intro
  all_goals refine h _ _ _ (by omega) ?_
  all_goals simp [tenPairs, diff]
  all_goals first | omega | split_ifs <;> omega

theorem elevenTurns (hs : 4 ≤ s) (h : ∀ u v w, v < 12*s+9 →
    (v%3, diff (12*s+9) v u, diff (12*s+9) v w) ∈ elevenPairs s → T u v w) :
    sixFaces T (12*s+9) := by
  repeat' apply And.intro
  all_goals refine h _ _ _ (by omega) ?_
  all_goals simp [elevenPairs, diff]

end Genus
end
