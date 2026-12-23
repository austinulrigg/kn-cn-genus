module

public import Small
public import Constructions
meta import Currents
meta import Constructions
meta import Lean

/-! ## Reading the current graphs -/

section
namespace Genus.Certificate
open Lean Elab

meta section

instance : ToExpr Form where
  toTypeExpr := mkConst ``Form
  toExpr f := mkApp2 (mkConst ``Form.mk) (mkRawNatLit f.b) (mkRawNatLit f.k)

instance : ToExpr Layout where
  toTypeExpr := mkConst ``Layout
  toExpr x := mkAppN (mkConst ``Layout.mk) #[toExpr x.M,toExpr x.Y,toExpr x.d,toExpr x.q,
    toExpr x.m,toExpr x.c,toExpr x.u,toExpr x.l,toExpr x.paths,toExpr x.intervals]

instance : ToExpr Data where
  toTypeExpr := mkConst ``Data
  toExpr d := mkApp4 (mkConst ``Data.mk) (toExpr d.layout) (toExpr d.exterior)
    (toExpr d.trace) (toExpr d.walks)

-- Read two values to obtain the coefficients. The proofs check the
-- resulting affine expressions for every parameter, independently of parsing.
def form (a b : Nat) : Form := ⟨a,b-a⟩

def arcs (xs ys : Turns) : Arcs :=
  xs.zipWith (fun (a,b) (x,y) => (form a x, form b y)) ys

def parameters (r s : Nat) : Nat × Nat × Nat × Ladder :=
  match r with
  | 5  => (2,0,0,⟨12*s+4,2*s-4,2*s-1,2*s+2,6*s+1⟩)
  | 1  => (4,0,0,⟨12*s,2*s-6,2*s-3,2*s+2,6*s-2⟩)
  | 8  => (1,0,0,⟨12*s+7,2*s-14,2*s-9,2*s+7,6*s-2⟩)
  | 4 | 6 | 7 => (3,r-4,0,⟨12*s+3,2*s-8,2*s,2*s+1,6*s⟩)
  | 2 | 3 => (4,2,if r=2 then 2 else 0,⟨12*s,2*s-8,2*s-4,2*s+1,6*s-1⟩)
  | 10 => (4,2,4*s+2,⟨12*s+8,2*s-5,2*s-2,2*s+3,8*s+3⟩)
  | _ => (3,2,3*s+2,⟨12*s+9,2*s-7,2*s-2,2*s+4,6*s+2⟩)

def layout (r s : Nat) : Layout :=
  let (d,Y,q,L) := parameters r s
  let (_,_,q',K) := parameters r (s+d)
  ⟨form L.M K.M,Y,d,form q q',form L.m K.m,form L.c K.c,form L.u K.u,form L.l K.l,
   arcs L.passage K.passage, arcs (bands L) (bands K)⟩

def number (s : Nat) (str : String) : CoreM Int := do
  let parse (z : String) : CoreM Int := do
    let some n := z.toInt? | throwError "bad coefficient {z}"
    return n
  match str.splitOn "s" with
  | [n] => parse n
  | [a,b] =>
    let c ← if a == "" then pure 1 else if a == "-" then pure (-1) else parse a
    let k ← if b == "" then pure 0 else parse (b.dropPrefix "+").toString
    return c*s+k
  | _ => throwError "bad form {str}"

def readVertex (r s : Nat) (D : Layout) (tokens : List String) : CoreM Walk :=
  tokens.mapM fun token => do
    let [x,y] := token.splitOn ":" | throwError "bad dart {token}"
    let p := ((← number s y) % D.d).toNat
    let label (a M : Nat) : CoreM Nat := do
      let b ← number a x
      return ((b * (if r == 8 then 2*(a:Int)+1 else 1)) % M).toNat
    return (p,form (← label s D.M.b) (← label (s+D.d) (D.M.b+D.M.k)))

def route (xs : Arcs) : CoreM (List Form) := do
  let some (start,_) := xs.head? | throwError "empty row"
  let mut a := start
  let mut path := []
  for _ in xs do
    path := a :: path
    let some b := xs.lookup a | throwError "broken circuit {repr a}"
    a := b
  return path.reverse

def readGraph (r s : Nat) : CoreM Data := do
  let dir := (System.FilePath.mk (← readThe Core.Context).fileName).parent.getD "."
  let file ← IO.FS.readFile (dir / "graphs.txt")
  let D := layout r s
  let parity := if D.d % 2 == 1 then "all" else if s%2 == 0 then "even" else "odd"
  let key := s!"r {r} {parity}\n"
  let some block := (file.trimAscii.toString.splitOn "\n\n").find? (·.startsWith key)
    | throwError "missing {key}"
  let mut table : Array Arcs := Array.replicate D.d []
  let mut walks := #[]
  for line in (block.splitOn "\n").drop 1 do
    let words := (line.splitToList Char.isWhitespace).filter (· != "")
    let named := ["u","v","w"].contains (words.headD "")
    let vertex ← readVertex r s D (if named then words.drop 1 else words)
    let y := Form.add D.M (Form.const walks.size)
    if named then walks := walks.push vertex
    for (_,a) in vertex, (p,b) in vertex.rotateLeft do
      let x := sub D.M a
      let ts := if named then [(x,y),(y,b)] else [(x,b)]
      table := table.modify p (ts ++ ·)
  let order ← table.toList.mapM fun xs => route (xs ++ D.paths)
  return ⟨D,table.toList,order,walks.toList⟩

elab "drawing " r:num s:num : term => do
  return toExpr (← readGraph r.getNat s.getNat)

end

set_option maxHeartbeats 0
set_option maxRecDepth 4096

-- Match the formulas for the four passages and the five intervals
-- and their negatives, then check the finite exterior.
macro "verify_layout " g:ident : tactic => `(tactic| (
  unfold $g
  constructor
  · constructor <;> simp [Layout.ladder,Form.eval] <;> omega
  · simp [Form.eval] <;> omega
  · simp [Form.eval] <;> omega
  · simp [Layout.missing,Form.eval] <;> omega
  · simp [values,Layout.ladder,Ladder.passage,Ladder.U,Ladder.V,Form.eval]
      <;> (try split_ifs) <;> (try simp [*]) <;> omega
  · simp [values,Layout.ladder,bands,half,Form.eval] <;> omega
  · decide
  · decide))

@[expose] public section

def g5_2 := drawing 5 2
theorem g5_2_check : g5_2.check := by decide +kernel
theorem g5_2_layout (t : Nat) : Matches g5_2.layout t := by verify_layout g5_2

def g5_3 := drawing 5 3
theorem g5_3_check : g5_3.check := by decide +kernel
theorem g5_3_layout (t : Nat) : Matches g5_3.layout t := by verify_layout g5_3

def g1_3 := drawing 1 3
theorem g1_3_check : g1_3.check := by decide +kernel
theorem g1_3_layout (t : Nat) : Matches g1_3.layout t := by verify_layout g1_3

def g1_4 := drawing 1 4
theorem g1_4_check : g1_4.check := by decide +kernel
theorem g1_4_layout (t : Nat) : Matches g1_4.layout t := by verify_layout g1_4

def g1_5 := drawing 1 5
theorem g1_5_check : g1_5.check := by decide +kernel
theorem g1_5_layout (t : Nat) : Matches g1_5.layout t := by verify_layout g1_5

def g1_6 := drawing 1 6
theorem g1_6_check : g1_6.check := by decide +kernel
theorem g1_6_layout (t : Nat) : Matches g1_6.layout t := by verify_layout g1_6

def g8_7 := drawing 8 7
theorem g8_7_check : g8_7.check := by decide +kernel
theorem g8_7_layout (t : Nat) : Matches g8_7.layout t := by verify_layout g8_7

def g4_4 := drawing 4 4
theorem g4_4_check : g4_4.check := by decide +kernel
theorem g4_4_layout (t : Nat) : Matches g4_4.layout t := by verify_layout g4_4

def g4_5 := drawing 4 5
theorem g4_5_check : g4_5.check := by decide +kernel
theorem g4_5_layout (t : Nat) : Matches g4_5.layout t := by verify_layout g4_5

def g4_6 := drawing 4 6
theorem g4_6_check : g4_6.check := by decide +kernel
theorem g4_6_layout (t : Nat) : Matches g4_6.layout t := by verify_layout g4_6

def g6_4 := drawing 6 4
theorem g6_4_check : g6_4.check := by decide +kernel
theorem g6_4_layout (t : Nat) : Matches g6_4.layout t := by verify_layout g6_4

def g6_5 := drawing 6 5
theorem g6_5_check : g6_5.check := by decide +kernel
theorem g6_5_layout (t : Nat) : Matches g6_5.layout t := by verify_layout g6_5

def g6_6 := drawing 6 6
theorem g6_6_check : g6_6.check := by decide +kernel
theorem g6_6_layout (t : Nat) : Matches g6_6.layout t := by verify_layout g6_6

def g7_4 := drawing 7 4
theorem g7_4_check : g7_4.check := by decide +kernel
theorem g7_4_layout (t : Nat) : Matches g7_4.layout t := by verify_layout g7_4

def g7_5 := drawing 7 5
theorem g7_5_check : g7_5.check := by decide +kernel
theorem g7_5_layout (t : Nat) : Matches g7_5.layout t := by verify_layout g7_5

def g7_6 := drawing 7 6
theorem g7_6_check : g7_6.check := by decide +kernel
theorem g7_6_layout (t : Nat) : Matches g7_6.layout t := by verify_layout g7_6

def g3_4 := drawing 3 4
theorem g3_4_check : g3_4.check := by decide +kernel
theorem g3_4_layout (t : Nat) : Matches g3_4.layout t := by verify_layout g3_4

def g3_5 := drawing 3 5
theorem g3_5_check : g3_5.check := by decide +kernel
theorem g3_5_layout (t : Nat) : Matches g3_5.layout t := by verify_layout g3_5

def g3_6 := drawing 3 6
theorem g3_6_check : g3_6.check := by decide +kernel
theorem g3_6_layout (t : Nat) : Matches g3_6.layout t := by verify_layout g3_6

def g3_7 := drawing 3 7
theorem g3_7_check : g3_7.check := by decide +kernel
theorem g3_7_layout (t : Nat) : Matches g3_7.layout t := by verify_layout g3_7

def g2_4 := drawing 2 4
theorem g2_4_check : g2_4.check := by decide +kernel
theorem g2_4_layout (t : Nat) : Matches g2_4.layout t := by verify_layout g2_4

def g2_5 := drawing 2 5
theorem g2_5_check : g2_5.check := by decide +kernel
theorem g2_5_layout (t : Nat) : Matches g2_5.layout t := by verify_layout g2_5

def g2_6 := drawing 2 6
theorem g2_6_check : g2_6.check := by decide +kernel
theorem g2_6_layout (t : Nat) : Matches g2_6.layout t := by verify_layout g2_6

def g2_7 := drawing 2 7
theorem g2_7_check : g2_7.check := by decide +kernel
theorem g2_7_layout (t : Nat) : Matches g2_7.layout t := by verify_layout g2_7

def g10_3 := drawing 10 3
theorem g10_3_check : g10_3.check := by decide +kernel
theorem g10_3_layout (t : Nat) : Matches g10_3.layout t := by verify_layout g10_3

def g10_4 := drawing 10 4
theorem g10_4_check : g10_4.check := by decide +kernel
theorem g10_4_layout (t : Nat) : Matches g10_4.layout t := by verify_layout g10_4

def g10_5 := drawing 10 5
theorem g10_5_check : g10_5.check := by decide +kernel
theorem g10_5_layout (t : Nat) : Matches g10_5.layout t := by verify_layout g10_5

def g10_6 := drawing 10 6
theorem g10_6_check : g10_6.check := by decide +kernel
theorem g10_6_layout (t : Nat) : Matches g10_6.layout t := by verify_layout g10_6

def g11_4 := drawing 11 4
theorem g11_4_check : g11_4.check := by decide +kernel
theorem g11_4_layout (t : Nat) : Matches g11_4.layout t := by verify_layout g11_4

def g11_5 := drawing 11 5
theorem g11_5_check : g11_5.check := by decide +kernel
theorem g11_5_layout (t : Nat) : Matches g11_5.layout t := by verify_layout g11_5

def g11_6 := drawing 11 6
theorem g11_6_check : g11_6.check := by decide +kernel
theorem g11_6_layout (t : Nat) : Matches g11_6.layout t := by verify_layout g11_6

end
end Genus.Certificate
end

/-! ## The required faces in each family -/

section
namespace Genus.Certificate
open Lean Elab

-- The turns needed for the strip and the diagonal flips.
meta def required (r s : Nat) : List (Nat × Nat × Nat) :=
  match r with
  | 5 => pairsFive s
  | 1 => pairsOne s
  | 8 => pairsEight s
  | 4 => jointPairs s
  | 6 => sixPairs s
  | 7 => sevenPairs s
  | 3 => pairsThree s ++ threePairs s
  | 2 => twoPairs s
  | 10 => tenPairs s
  | _ => elevenPairs s

elab "targets " r:num s:num d:num : term => do
  let first := required r.getNat s.getNat
  let second := required r.getNat (s.getNat+d.getNat)
  let N : Need := first.zipWith
    (fun (p,x,y) (_,a,b) => (p,⟨x,a-x⟩,⟨y,b-y⟩)) second
  return toExpr N

set_option maxHeartbeats 0
set_option maxRecDepth 4096

macro "assemble " r:num b:num i:num g:ident layout:ident check:ident changeL:ident t:ident :
    tactic => `(tactic| (
  refine build (N := targets $r $b $i) ($layout $t) $check $changeL ?_ rfl rfl ?_ ?_ ?_
  · unfold $g; simp [Form.eval] <;> omega
  · unfold $g; simp [Form.eval] <;> omega
  · decide +kernel
  · simp [atStep,Form.eval,pairsFive,pairsOne,pairsEight,jointPairs,sixPairs,
      sevenPairs,pairsThree,threePairs,twoPairs,tenPairs,elevenPairs] <;> omega))

@[expose] public section

theorem readyFive {s : Nat} (hs : 2 ≤ s) :
    Ready (12*s+4) 2 0 0 (pairsFive s) := by
  let t := (s-2)/2
  have h : s = 2+2*t ∨ s = 3+2*t := by unfold t; omega
  rcases h with h|h <;> rw [h]
  · assemble 5 2 2 g5_2 g5_2_layout g5_2_check noChange t
  · assemble 5 3 2 g5_3 g5_3_layout g5_3_check noChange t

theorem readyOne {s : Nat} (hs : 3 ≤ s) :
    Ready (12*s) 4 0 0 (pairsOne s) := by
  let t := (s-3)/4
  have h : s = 3+4*t ∨ s = 4+4*t ∨ s = 5+4*t ∨ s = 6+4*t := by unfold t; omega
  rcases h with h|h|h|h <;> rw [h]
  · assemble 1 3 4 g1_3 g1_3_layout g1_3_check noChange t
  · assemble 1 4 4 g1_4 g1_4_layout g1_4_check noChange t
  · assemble 1 5 4 g1_5 g1_5_layout g1_5_check noChange t
  · assemble 1 6 4 g1_6 g1_6_layout g1_6_check noChange t

theorem readyEight {s : Nat} (hs : 7 ≤ s) :
    Ready (12*s+7) 1 0 0 (pairsEight s) := by
  let t := (s-7)/1
  have h : s = 7+1*t := by unfold t; omega
  rcases h with h; rw [h]
  · assemble 8 7 1 g8_7 g8_7_layout g8_7_check eightChange t

theorem readyFour {s : Nat} (hs : 4 ≤ s) :
    Ready (12*s+3) 3 0 0 (jointPairs s) := by
  let t := (s-4)/3
  have h : s = 4+3*t ∨ s = 5+3*t ∨ s = 6+3*t := by unfold t; omega
  rcases h with h|h|h <;> rw [h]
  · assemble 4 4 3 g4_4 g4_4_layout g4_4_check jointChange t
  · assemble 4 5 3 g4_5 g4_5_layout g4_5_check jointChange t
  · assemble 4 6 3 g4_6 g4_6_layout g4_6_check jointChange t

theorem readySix {s : Nat} (hs : 4 ≤ s) :
    Ready (12*s+3) 3 2 0 (sixPairs s) := by
  let t := (s-4)/3
  have h : s = 4+3*t ∨ s = 5+3*t ∨ s = 6+3*t := by unfold t; omega
  rcases h with h|h|h <;> rw [h]
  · assemble 6 4 3 g6_4 g6_4_layout g6_4_check jointChange t
  · assemble 6 5 3 g6_5 g6_5_layout g6_5_check jointChange t
  · assemble 6 6 3 g6_6 g6_6_layout g6_6_check jointChange t

theorem readySeven {s : Nat} (hs : 4 ≤ s) :
    Ready (12*s+3) 3 3 0 (sevenPairs s) := by
  let t := (s-4)/3
  have h : s = 4+3*t ∨ s = 5+3*t ∨ s = 6+3*t := by unfold t; omega
  rcases h with h|h|h <;> rw [h]
  · assemble 7 4 3 g7_4 g7_4_layout g7_4_check jointChange t
  · assemble 7 5 3 g7_5 g7_5_layout g7_5_check jointChange t
  · assemble 7 6 3 g7_6 g7_6_layout g7_6_check jointChange t

theorem readyThree {s : Nat} (hs : 4 ≤ s) :
    Ready (12*s) 4 2 0 (pairsThree s ++ threePairs s) := by
  let t := (s-4)/4
  have h : s = 4+4*t ∨ s = 5+4*t ∨ s = 6+4*t ∨ s = 7+4*t := by unfold t; omega
  rcases h with h|h|h|h <;> rw [h]
  · assemble 3 4 4 g3_4 g3_4_layout g3_4_check noChange t
  · assemble 3 5 4 g3_5 g3_5_layout g3_5_check noChange t
  · assemble 3 6 4 g3_6 g3_6_layout g3_6_check noChange t
  · assemble 3 7 4 g3_7 g3_7_layout g3_7_check noChange t

theorem readyTwo {s : Nat} (hs : 4 ≤ s) :
    Ready (12*s) 4 2 2 (twoPairs s) := by
  let t := (s-4)/4
  have h : s = 4+4*t ∨ s = 5+4*t ∨ s = 6+4*t ∨ s = 7+4*t := by unfold t; omega
  rcases h with h|h|h|h <;> rw [h]
  · assemble 2 4 4 g2_4 g2_4_layout g2_4_check noChange t
  · assemble 2 5 4 g2_5 g2_5_layout g2_5_check noChange t
  · assemble 2 6 4 g2_6 g2_6_layout g2_6_check noChange t
  · assemble 2 7 4 g2_7 g2_7_layout g2_7_check noChange t

theorem readyTen {s : Nat} (hs : 3 ≤ s) :
    Ready (12*s+8) 4 2 (4*s+2) (tenPairs s) := by
  let t := (s-3)/4
  have h : s = 3+4*t ∨ s = 4+4*t ∨ s = 5+4*t ∨ s = 6+4*t := by unfold t; omega
  rcases h with h|h|h|h <;> rw [h]
  · assemble 10 3 4 g10_3 g10_3_layout g10_3_check noChange t
  · assemble 10 4 4 g10_4 g10_4_layout g10_4_check noChange t
  · assemble 10 5 4 g10_5 g10_5_layout g10_5_check noChange t
  · assemble 10 6 4 g10_6 g10_6_layout g10_6_check noChange t

theorem readyEleven {s : Nat} (hs : 4 ≤ s) :
    Ready (12*s+9) 3 2 1 (elevenPairs s) := by
  let t := (s-4)/3
  have h : s = 4+3*t ∨ s = 5+3*t ∨ s = 6+3*t := by unfold t; omega
  rcases h with h|h|h <;> rw [h]
  · assemble 11 4 3 g11_4 g11_4_layout g11_4_check elevenChange t
  · assemble 11 5 3 g11_5 g11_5_layout g11_5_check elevenChange t
  · assemble 11 6 3 g11_6 g11_6_layout g11_6_check elevenChange t

end
end Genus.Certificate
end

/-! ## Splitting cycles in a 2-factor -/

@[expose] public section

namespace Genus

/-- The directed cycle on the consecutive vertices from a through b−1. -/
def block (a b : Nat) : Graph := fun u v =>
  (a ≤ u ∧ u+1 < b ∧ u+1 = v) ∨ (u+1 = b ∧ v = a)

/-- A partition of [a,b) into k cycles, each of length at least three.
The numbering lists the vertices of each cycle in order, one cycle after another. -/
inductive Blocks : Nat → Nat → Nat → Graph → Prop
  | one {a b} (len : a+3 ≤ b) : Blocks a b 1 (block a b)
  | cons {a m b k D} (len : a+3 ≤ m) (tail : Blocks m b k D) :
      Blocks a b (k+1) (fun x y => block a m x y ∨ D x y)

private theorem Blocks.size {a b k D} (h : Blocks a b k D) : a+3 ≤ b ∧ 1 ≤ k := by
  induction h with
  | one => omega
  | cons => omega

/-- Remove each directed edge of D and its reverse from the complete graph. -/
def without (n : Nat) (D : Graph) : Graph := fun u v =>
  u < n ∧ v < n ∧ u ≠ v ∧ ¬D u v ∧ ¬D v u

-- Delete ab and cd and insert ad and cb. At each end exchange the
-- old neighbor and the new one, keeping the same slot in the rotation.
private def swap (a b x : Nat) : Nat := if x = a then b else if x = b then a else x

private theorem swap_twice (a b x : Nat) : swap a b (swap a b x) = x := by
  unfold swap
  split_ifs <;> omega

private def change (a b c d u v : Nat) : Nat :=
  if u = a ∨ u = c then swap b d v else
  if u = b ∨ u = d then swap a c v else v

private theorem change_twice (a b c d u v : Nat) :
    change a b c d u (change a b c d u v) = v := by
  unfold change
  split_ifs <;> simp [swap_twice]

private def cross (a b c d x y : Nat) : Prop :=
  ((x = a ∨ x = c) ∧ (y = b ∨ y = d)) ∨ ((x = b ∨ x = d) ∧ (y = a ∨ y = c))

private theorem change_eq {a b c d x y : Nat} (h : ¬cross a b c d x y) :
    change a b c d x y = y := by
  unfold change swap
  unfold cross at h
  split_ifs <;> omega

private theorem cycle_split {a m b x y : Nat} (ha : a+3 ≤ m) (hb : m+3 ≤ b)
    (h : ¬cross a (m-1) m (b-1) x y) :
    block a b x y ↔ block a m x y ∨ block m b x y := by
  unfold cross at h
  unfold block
  omega

private theorem split_adj {n a m b : Nat} (ha : a+3 ≤ m) (hb : m+3 ≤ b) (hn : b ≤ n)
    {P : Graph} (hp : ∀ x y, a ≤ x → ¬P x y) (x y : Nat) :
    without n (fun i j => P i j ∨ block a m i j ∨ block m b i j) x y ↔
      without n (fun i j => P i j ∨ block a b i j) x (change a (m-1) m (b-1) x y) := by
  by_cases h : cross a (m-1) m (b-1) x y
  · unfold cross at h
    rcases h with ⟨rfl|rfl,rfl|rfl⟩|⟨rfl|rfl,rfl|rfl⟩ <;>
      unfold change swap <;> split_ifs <;> try omega
    all_goals simp (disch := omega) [without, hp, block]
    all_goals omega
  · have h' : ¬cross a (m-1) m (b-1) y x := by unfold cross at *; tauto
    rw [change_eq h]
    simp only [without, cycle_split ha hb h, cycle_split ha hb h']

private theorem bridge {a b c d : Nat} (hab : a < b) (hbc : b < c) (hcd : c < d)
    {L : Nat → Nat → Nat} (h₁ : L a b = L c d) (h₂ : L d c = L b a)
    {u v : Nat} (huv : ¬(u = a ∧ v = b ∨ u = c ∧ v = d))
    (hvu : ¬(v = a ∧ u = b ∨ v = c ∧ u = d)) :
    L u (change a b c d u v) = L (change a b c d v u) v := by
  by_cases h : cross a b c d u v
  · have hac : c ≠ a := by omega
    have hbd : d ≠ b := by omega
    have ha : ¬(b = a ∨ b = c) := by omega
    have hc : ¬(d = a ∨ d = c) := by omega
    rcases h with ⟨rfl|rfl,rfl|rfl⟩|⟨rfl|rfl,rfl|rfl⟩ <;> try omega
    all_goals simp [change, swap, hac, hbd, ha, hc, h₁, h₂]
  · have h' : ¬cross a b c d v u := by unfold cross at *; tauto
    rw [change_eq h, change_eq h']

private theorem switch {n g a b c d : Nat} (hab : a < b) (hbc : b < c) (hcd : c < d)
    {A B : Graph} (adj : ∀ u v, B u v ↔ A u (change a b c d u v))
    (symmA : ∀ {u v}, A u v → A v u) (symm : ∀ {u v}, B u v → B v u)
    (cut₁ : ¬B a b) (cut₂ : ¬B c d)
    (he : Embeds n A g) : Embeds n B (g+1) := by
  obtain ⟨f,hf,R,⟨F⟩⟩ := he
  let σ := change a b c d
  have adj : ∀ u v, B u v ↔ A u (σ u v) := adj
  have inv (u v : Nat) : σ u (σ u v) = v := change_twice ..
  let T : Rotation B := {
    next := fun v u => σ v (R.next v (σ v u))
    closed := by
      intro v u hu
      rw [adj, inv]
      exact R.closed _ _ ((adj _ _).mp hu)
    cyclic := by
      intro v u w hu hw
      obtain ⟨k,hk⟩ := R.cyclic _ _ _ ((adj _ _).mp hu) ((adj _ _).mp hw)
      have h : Function.Semiconj (σ v) (R.next v) (fun x => σ v (R.next v (σ v x))) :=
        fun x => by simp only [inv]
      exact ⟨k, by simpa only [hk, inv] using ((h.iterate_right k) (σ v u)).symm⟩ }
  -- The four newly connected darts can be bridged by identifying two
  -- pairs of face labels, so at least f − 2 faces remain.
  let L := fun x y => merge (F.label a b) (F.label c d) (F.label x y)
  let J := fun x y => merge (L d c) (L b a) (L x y)
  have h₁ : J a b = J c d := congrArg (merge (L d c) (L b a)) (merge_same _ _)
  have h₂ : J d c = J b a := merge_same ..
  have cut {x y} (h : B x y) : ¬(x = a ∧ y = b ∨ x = c ∧ y = d) := by
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact cut₁ h
    · exact cut₂ h
  refine ⟨f-2, by omega, T, ⟨⟨fun u v => J u (σ u v), ?_, ?_⟩⟩⟩
  · intro u v huv
    rw [show σ v (T.next v u) = R.next v (σ v u) from inv _ _]
    refine (bridge hab hbc hcd h₁ h₂ (cut huv) (cut (symm huv))).trans ?_
    have h : A (σ v u) v := symmA ((adj _ _).mp (symm huv))
    exact congrArg ((merge (L d c) (L b a)) ∘ (merge (F.label a b) (F.label c d))) (F.step _ _ h)
  · intro i hi
    obtain ⟨j,hj,hji⟩ := merge_hit (f := f-1) (L d c) (L b a) hi
    obtain ⟨k,hk,hkj⟩ := merge_hit (F.label a b) (F.label c d) hj
    obtain ⟨u,v,huv,hkv⟩ := F.onto k hk
    refine ⟨u, σ u v, (adj _ _).mpr (by rw [inv]; exact huv), ?_⟩
    have hj' : L u v = j := by unfold L; rw [hkv,hkj]
    unfold J
    rw [inv, hj', hji]

-- P lists the cycles already separated from the final block [a,b).
private theorem split_all {n a b k g : Nat} {D P : Graph} (h : Blocks a b k D) (hn : b ≤ n)
    (hp : ∀ x y, a ≤ x → ¬P x y)
    (hr : Regular n (without n (fun i j => P i j ∨ block a b i j)))
    (he : Embeds n (without n (fun i j => P i j ∨ block a b i j)) g) :
    Regular n (without n (fun i j => P i j ∨ D i j)) ∧
    Embeds n (without n (fun i j => P i j ∨ D i j)) (g+k-1) := by
  induction h generalizing P g with
  | one => simpa using And.intro hr he
  | @cons a m b k D len tail ih =>
    obtain ⟨hb, hk⟩ := tail.size
    let Q : Graph := fun i j => P i j ∨ block a m i j
    let A := without n (fun i j => P i j ∨ block a b i j)
    let B := without n (fun i j => Q i j ∨ block m b i j)
    let σ := change a (m-1) m (b-1)
    have inv (u v : Nat) : σ u (σ u v) = v := change_twice ..
    have adj (u v : Nat) : B u v ↔ A u (σ u v) := by
      simpa only [B,A,Q,σ,or_assoc] using split_adj len hb hn hp u v
    have reg : Regular n B := by
      refine ⟨?_, fun h => h.1, fun u h => h.2.2.1 rfl, ?_⟩
      · rintro u v ⟨hu,hv,ne,uv,vu⟩
        exact ⟨hv,hu,Ne.symm ne,vu,uv⟩
      · intro u hu
        rw [← hr.degree _ hu]
        apply Set.ncard_congr (fun v _ => σ u v)
        · exact fun v h => (adj _ _).mp h
        · intro v w _ _ h
          simpa only [inv] using congrArg (σ u) h
        · intro v h
          exact ⟨σ u v, (adj _ _).mpr (by rw [inv]; exact h), inv _ _⟩
    have emb : Embeds n B (g+1) := by
      refine switch (by omega) (by omega) (by omega) adj hr.symm reg.symm ?_ ?_ he
      · exact fun h => h.2.2.2.2 (.inl (.inr (.inr ⟨by omega, rfl⟩)))
      · exact fun h => h.2.2.2.2 (.inr (.inr ⟨by omega, rfl⟩))
    have hq (x y : Nat) (hx : m ≤ x) : ¬ Q x y := by
      rintro (h|h)
      · exact hp x y (by omega) h
      · unfold block at h
        omega
    have done := ih hn hq reg emb
    rw [show g+1+k-1 = g+(k+1)-1 by omega] at done
    simpa only [Q, or_assoc] using done

private theorem oneBlock (n : Nat) : without n (block 0 n) = cycleGraph n := by
  funext u v
  apply propext
  unfold without block cycleGraph
  by_cases hu : u < n
  · by_cases hv : v < n
    · rw [cycle_mod hu hv]
      split <;> omega
    · simp [hv]
  · simp [hu]

/-- A complement of k disjoint cycles covering the n vertices.
The permutation gives the original names of the vertices. -/
def TwoFactorComplement (n k : Nat) (A : Graph) : Prop :=
  ∃ D, Blocks 0 n k D ∧ ∃ e : Equiv.Perm Nat, (∀ x, x < n ↔ e x < n) ∧
    ∀ x y, without n D x y ↔ A (e x) (e y)

/-- Splitting a Hamiltonian cycle into k cycles costs at most k−1 handles. -/
theorem factorBounds {n k : Nat} {A : Graph} (hn : 11 ≤ n) (H : TwoFactorComplement n k A)
    (hc : Embeds n (cycleGraph n) (lower n)) :
    Embeds n A (lower n + k - 1) ∧ ∀ g, Embeds n A g → lower n ≤ g := by
  obtain ⟨D,h,e,en,adj⟩ := H
  have reg := cycleRegular (n := n) h.size.1
  rw [← oneBlock] at reg hc
  have aux := split_all (P := fun _ _ => False) (g := lower n) h le_rfl (by simp)
    (by simpa using reg) (by simpa using hc)
  simp only [false_or] at aux
  exact ⟨relabel e adj aux.2, fun _ he => (aux.1.relabel e en adj).euler (by omega) he⟩

end Genus
end

/-! ## The genus formula -/

@[expose] public section
namespace Genus

-- At orders three and four there are no edges and two disjoint edges, respectively.
private theorem orderThree : Embeds 3 (cycleGraph 3) (answer 3) := by
  have no (u v) : ¬ cycleGraph 3 u v := by unfold cycleGraph; omega
  let R : Rotation (cycleGraph 3) :=
    ⟨fun _ u => u, fun _ _ h => h, fun _ _ _ h => (no _ _ h).elim⟩
  exact ⟨0, by decide, R, ⟨⟨fun _ _ => 0, fun _ _ _ => rfl, by intro i hi; omega⟩⟩⟩

private theorem orderFour : Embeds 4 (cycleGraph 4) (answer 4) := by
  let R : Rotation (cycleGraph 4) := {
    next := fun _ u => u
    closed := fun _ _ h => h
    cyclic := by
      intro v u w hu hw
      unfold cycleGraph at hu hw
      exact ⟨0, show u = w by omega⟩ }
  refine ⟨2,by decide,R,⟨⟨fun u _ => u%2,?_,?_⟩⟩⟩
  · intro u v h
    unfold cycleGraph at h
    omega
  · intro i hi
    refine ⟨i,i+2,?_,by omega⟩
    unfold cycleGraph
    omega

private theorem minimum {n g : Nat} (hn : 3 ≤ n) (E : Embeds n (cycleGraph n) g) :
    answer n ≤ g := by
  by_cases h7 : n = 7
  · subst n
    obtain ⟨f,hf,R,⟨F⟩⟩ := E
    have := Exceptional.seven R f F
    change 2 + 14 ≤ 7 + 2*g + f at hf
    change 1 ≤ g
    omega
  by_cases h10 : n = 10
  · subst n
    obtain ⟨f,hf,R,⟨F⟩⟩ := E
    have := Exceptional.ten R f F
    change 2 + 35 ≤ 10 + 2*g + f at hf
    change 3 ≤ g
    omega
  by_cases h : 5 ≤ n
  · simpa [answer,h7,h10] using (cycleRegular hn).euler h E
  rcases (show n = 3 ∨ n = 4 by omega) with rfl|rfl <;> exact Nat.zero_le _

-- The two previously published families.
def Sun : Prop :=
  ∀ s : Nat, 1 ≤ s → Embeds (12*s) (cycleGraph (12*s)) (lower (12*s))

def GrossAlpert : Prop :=
  ∀ s : Nat, Embeds (12*s+9) (cycleGraph (12*s+9)) (lower (12*s+9))

private structure Families : Prop where
  five   : ∀ s, 2 ≤ s → Embeds (12*s+5) (cycleGraph (12*s+5)) (lower (12*s+5))
  one    : ∀ s, 3 ≤ s → Embeds (12*s+1) (cycleGraph (12*s+1)) (lower (12*s+1))
  eight  : ∀ s, 7 ≤ s → Embeds (12*s+8) (cycleGraph (12*s+8)) (lower (12*s+8))
  four   : ∀ s, 4 ≤ s → Embeds (12*s+4) (cycleGraph (12*s+4)) (lower (12*s+4))
  six    : ∀ s, 4 ≤ s → Embeds (12*s+6) (cycleGraph (12*s+6)) (lower (12*s+6))
  seven  : ∀ s, 4 ≤ s → Embeds (12*s+7) (cycleGraph (12*s+7)) (lower (12*s+7))
  three  : ∀ s, 4 ≤ s → Embeds (12*s+3) (cycleGraph (12*s+3)) (lower (12*s+3))
  two    : ∀ s, 4 ≤ s → Embeds (12*s+2) (cycleGraph (12*s+2)) (lower (12*s+2))
  ten    : ∀ s, 3 ≤ s → Embeds (12*s+10) (cycleGraph (12*s+10)) (lower (12*s+10))
  eleven : ∀ s, 4 ≤ s → Embeds (12*s+11) (cycleGraph (12*s+11)) (lower (12*s+11))

open Certificate

private theorem constructions : Families := by
  constructor
  · intro s hs
    obtain ⟨T,h,r⟩ := readyFive hs
    exact fullFive hs h (stripFive hs (fun {u v w} => r u v w))
  · intro s hs
    obtain ⟨T,h,r⟩ := readyOne hs
    exact fullOne hs h (stripOne hs (fun {u v w} => r u v w))
  · intro s hs
    obtain ⟨T,h,r⟩ := readyEight hs
    exact fullEight hs h (stripEight hs h (fun {u v w} => r u v w))
  · intro s hs
    obtain ⟨T,h,r⟩ := readyFour hs
    exact jointFour hs h (jointStripOfTurns hs r)
  · intro s hs
    obtain ⟨T,h,r⟩ := readySix hs
    obtain ⟨strip,extra⟩ := jointFacesOfTurns hs h r
    exact jointSix hs h strip extra
  · intro s hs
    obtain ⟨T,h,r⟩ := readySeven hs
    obtain ⟨strip,extra⟩ := sevenFacesOfTurns hs h r
    exact jointSeven hs h strip extra
  · intro s hs
    obtain ⟨T,h,r⟩ := readyThree hs
    exact fullThree hs h (stripThree hs (fun {u v w} hv e => r u v w hv
      (List.mem_append_left _ e))) (threeTurns hs (fun u v w hv e => r u v w hv
      (List.mem_append_right _ e)))
  · intro s hs
    obtain ⟨T,h,r⟩ := readyTwo hs
    exact shortTwo hs h (twoTurns hs r)
  · intro s hs
    obtain ⟨T,h,r⟩ := readyTen hs
    exact shortTen hs h (tenTurns hs r)
  · intro s hs
    obtain ⟨T,h,r⟩ := readyEleven hs
    exact shortEleven hs h (elevenTurns hs r)

private theorem upper (sun : Sun) (ga : GrossAlpert)
    (n : Nat) (hn : 3 ≤ n) : Embeds n (cycleGraph n) (answer n) := by
  by_cases h : n ∈ [5, 6, 7, 8, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25,
      26, 27, 28, 30, 31, 32, 34, 35, 38, 39, 40, 42, 43, 44, 47, 56, 68, 80]
  · exact small n h
  by_cases h3 : n = 3
  · subst n; exact orderThree
  by_cases h4 : n = 4
  · subst n; exact orderFour
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  rw [show answer n = lower n by unfold answer; split <;> omega]
  let s := n/12
  have rem : n = 12*s ∨ n = 12*s+1 ∨ n = 12*s+2 ∨ n = 12*s+3 ∨ n = 12*s+4 ∨ n = 12*s+5 ∨
      n = 12*s+6 ∨ n = 12*s+7 ∨ n = 12*s+8 ∨ n = 12*s+9 ∨ n = 12*s+10 ∨ n = 12*s+11 := by
    unfold s
    omega
  rcases rem with e|e|e|e|e|e|e|e|e|e|e|e <;> rw [e]
  · exact sun s (by omega)
  · exact constructions.one s (by omega)
  · exact constructions.two s (by omega)
  · exact constructions.three s (by omega)
  · exact constructions.four s (by omega)
  · exact constructions.five s (by omega)
  · exact constructions.six s (by omega)
  · exact constructions.seven s (by omega)
  · exact constructions.eight s (by omega)
  · exact ga s
  · exact constructions.ten s (by omega)
  · exact constructions.eleven s (by omega)

/-- The orientable genus of the complement of a Hamiltonian cycle. -/
theorem genus (sun : Sun) (ga : GrossAlpert)
    (n : Nat) (hn : 3 ≤ n) : HasGenus n (cycleGraph n) (answer n) :=
  ⟨upper sun ga n hn, fun _ e => minimum hn e⟩

/-- Deleting a spanning union of k cycles gives genus between L(n) and L(n)+k−1. -/
theorem twoFactor (sun : Sun) (ga : GrossAlpert)
    {n k : Nat} {A : Graph} (hn : 11 ≤ n) (H : TwoFactorComplement n k A) :
    Embeds n A (lower n + k - 1) ∧ ∀ g, Embeds n A g → lower n ≤ g := by
  apply factorBounds hn H
  have eq : answer n = lower n := by unfold answer; split <;> omega
  rw [← eq]
  exact (genus sun ga n (by omega)).1

end Genus
end
