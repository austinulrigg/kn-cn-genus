import Std

-- Fix s modulo the index d. Each label is then b + k*t for t = 0, 1, ...
structure Lin where
  b : Int
  k : Int
  deriving BEq

instance : OfNat Lin n := ⟨⟨n, 0⟩⟩
instance : Add Lin := ⟨fun x y => ⟨x.b + y.b, x.k + y.k⟩⟩
instance : Neg Lin := ⟨fun x => ⟨-x.b, -x.k⟩⟩
instance : Sub Lin := ⟨fun x y => x + -y⟩
instance : HMul Int Lin Lin := ⟨fun c x => ⟨c * x.b, c * x.k⟩⟩
instance : HMul Nat Lin Lin := ⟨fun c x => (c : Int) * x⟩

-- Choose the representative in [0,M) at t = 0. Coverage below checks
-- that every log entry stays in [1,M) as t increases.
def modM (x M : Lin) := x - (x.b / M.b) * M

def readLin (s : Lin) (str : String) : Option Lin := do
  match str.splitOn "s" with
  | [n] => return ⟨← n.toInt?, 0⟩
  | [a,b] =>
    let c ← match a with
      | "" => some 1
      | "-" => some (-1)
      | _ => a.toInt?
    let e ← if b == "" then some 0 else (b.dropPrefix "+").toString.toInt?
    return c * s + ⟨e,0⟩
  | _ => none

def words (line : String) := (line.splitToList Char.isWhitespace).filter (· != "")

-- Residue, first s, index, M, m, c, u₀, ℓ₀, omitted difference, letters.
def families (s : Lin) : List (Nat × Nat × Nat × Lin × Lin × Lin × Lin × Lin × Lin × String) :=
  [(5, 2, 2, 12*s+4, 2*s-4,  2*s-1, 2*s+2, 6*s+1,  0,     ""),
   (1, 3, 4, 12*s,   2*s-6,  2*s-3, 2*s+2, 6*s-2,  0,     ""),
   (8, 7, 1, 12*s+7, 2*s-14, 2*s-9, 2*s+7, 6*s-2,  0,     ""),
   (4, 4, 3, 12*s+3, 2*s-8,  2*s,   2*s+1, 6*s,    0,     ""),
   (6, 4, 3, 12*s+3, 2*s-8,  2*s,   2*s+1, 6*s,    0,     "uv"),
   (7, 4, 3, 12*s+3, 2*s-8,  2*s,   2*s+1, 6*s,    0,     "uvw"),
   (3, 4, 4, 12*s,   2*s-8,  2*s-4, 2*s+1, 6*s-1,  0,     "uv"),
   (2, 4, 4, 12*s,   2*s-8,  2*s-4, 2*s+1, 6*s-1,  2,     "uv"),
   (10,3, 4, 12*s+8, 2*s-5,  2*s-2, 2*s+3, -4*s-5, 4*s+2, "uv"),
   (11,4, 3, 12*s+9, 2*s-7,  2*s-2, 2*s+4, 6*s+2,  3*s+2, "uv")]

-- An interval [a,b] starts at a and stops at b+1. Cancellation leaves
-- exactly the start at 1 and the stop at M if every current occurs once.
def covers (M : Lin) (parts : List (Lin × Lin)) : Bool :=
  parts.all (fun (a,b) => a.b ≤ b.b+1 && a.k ≤ b.k) &&
  (M :: parts.map Prod.fst).isPerm (1 :: parts.map (·.2 + 1))

def circuit [BEq α] (start : α) (turns : List (α × α)) : Bool := Id.run do
  let mut x := start
  let mut unused := turns
  for _ in turns do
    let some y := unused.lookup x | return false
    unused := unused.erase (x,y)
    x := y
  return x == start

def checkGraph (s : Lin) (r d : Nat) (M m c u l q : Lin) (letters : String)
    (lines : List String) : Except String Unit := do
  let rows := (List.range d).map Int.ofNat
  let mut names := ""
  let mut turns := []
  for line in lines do
    let tokens := words line
    let letter := ["u","v","w"].contains (tokens.headD "")
    if letter then names := names ++ tokens.headD ""
    let mut vertex := []
    for token in (if letter then tokens.drop 1 else tokens) do
      let [a,p] := token.splitOn ":" | throw token
      let some x := readLin s a | throw token
      let some y := readLin s p | throw token
      -- Undo the factor -6 in residue 8. For x = 6ks+b, the inverse
      -- sends x to b(2s+1)-ks modulo 12s+7.
      let mut current := x
      if r == 8 then
        unless x.k % 6 == 0 do throw token
        let b := x.b - x.k * s.b
        current := b * (2*s+1 : Lin) - (x.k / 6) * s
      vertex := vertex ++ [(current, y.b % d)]
    let sum := vertex.foldl (fun z (x,_) => z+x) (0 : Lin)
    if letter then
      unless (vertex.map Prod.snd).isPerm rows do throw s!"letter rows: {line}"
      -- In index three multiply by the unit 4. The total step is
      -- ±d, or ±2d with M/d odd, so its order is M/d.
      let step := if d == 3 then 4 * sum else sum
      let unit : Lin := ⟨d,0⟩
      let ok := fun a => modM (step-a) M == 0 || modM (step+a) M == 0
      unless ok unit || (d == 3 && M.b % 2 == 1 && M.k % 2 == 0 && ok (2*unit)) do
        throw s!"letter step: {line}"
    else if vertex.length == 1 then
      unless modM (3*sum) M == 0 do throw s!"leaf: {line}"
    else
      unless vertex.length == 3 && modM sum M == 0 do throw s!"current sum: {line}"
    for (a,p) in vertex, (b,j) in vertex.rotateLeft do
      unless (p+a.b) % d == j && a.k % d == 0 do throw s!"subscripts: {line}"
      -- On entering along the reverse of a, leave along b in row j.
      turns := (j, modM (-a) M, modM b M) :: turns
  unless names == letters do throw "letter list"

  -- Compress the ladder to its four passages in each row.
  let h : Lin := ⟨m.b/2, m.k/2⟩
  let n := m-h
  let odd := m.b % 2 == 1
  let U := if odd then u+c-n else u+h
  let L := if odd then l-c+n else l-h
  let paths := [(u, if odd then L else U), (l, if odd then U else L), (-U,-u), (-L,-l)]
  let paths := paths.map fun (a,b) => (modM a M, modM b M)
  let intervals := [(c-m,c-1), (u,u+h), (u+c-n,u+c-1), (l-c+1,l-c+n), (l-h,l)]
  let mut ladder := []
  for (a,b) in intervals do
    let shift := (a.b / M.b) * M
    ladder := (a-shift,b-shift) :: (M-b+shift,M-a+shift) :: ladder
  for p in rows do
    let row := (turns.filter (·.1 == p)).map Prod.snd
    let mut outside := row.map Prod.snd
    for (entry,_) in paths do
      unless outside.contains entry do throw s!"row {p}: ladder entry"
      outside := outside.erase entry
    let singles := if q == 0 then outside else q :: (M-q) :: outside
    unless covers M (ladder ++ singles.map fun a => (a,a)) do throw s!"row {p}: currents"
    let log := row.map fun (a,b) => (a, (paths.lookup b).getD b)
    unless (log.map Prod.fst).isPerm (log.map Prod.snd) do throw s!"row {p}: reverse darts"
    unless circuit U log do throw s!"row {p}: circuit"

-- Each corner (a,v,b) of a facial walk prescribes the turn a ↦ b at v.
def checkFaces (n : Nat) : IO Unit := do
  let fail := fun msg => IO.userError s!"n = {n}: {msg}"
  let file ← IO.FS.readFile s!"faces/n{n}.txt"
  let header :: lines := file.trimAscii.toString.splitOn "\n" | throw (fail "empty file")
  let mut turns := Array.replicate n ([] : List (Nat × Nat))
  for line in lines do
    let some walk := (words line).mapM String.toNat? | throw (fail line)
    unless walk.length ≥ 4 && walk.head? == walk.getLast? do throw (fail line)
    let face := walk.dropLast
    for a in face, v in face.rotateLeft, b in face.rotateLeft 2 do
      if h : v < turns.size then
        turns := turns.set v ((a,b) :: turns[v])
      else throw (fail line)
  for v in List.range n do
    let neighbors := (List.range n).filter fun a => 2 ≤ (n+a-v)%n && (n+a-v)%n ≤ n-2
    let row := turns[v]!
    unless (row.map Prod.fst).isPerm neighbors && circuit ((v+2)%n) row do
      throw (fail s!"rotation at {v}")
  let genus := (n*n + 23 - 9*n) / 12 + if n == 7 || n == 10 then 1 else 0
  unless n + lines.length + 2*genus == 2 + n*(n-3)/2 &&
      header.startsWith s!"Solution with {lines.length} cycles (genus {genus}) " do
    throw (fail "Euler characteristic")

def main : IO Unit := do
  let file ← IO.FS.readFile "graphs.txt"
  let mut blocks := file.trimAscii.toString.splitOn "\n\n"
  let mut small := []
  for (r,first,d,_) in families 0 do
    for i in List.range first do
      if 12*i+r ≥ 5 then small := (12*i+r) :: small
    let cases := if d % 2 == 0 then ["even","odd"] else ["all"]
    for parity in cases do
      let key := s!"r {r} {parity}"
      let some block := blocks.find? (·.startsWith (key ++ "\n")) | throw (IO.userError key)
      blocks := blocks.erase block
      for offset in List.range d do
        let s : Lin := ⟨first+offset,d⟩
        if parity != "all" && (s.b % 2 == 0) != (parity == "even") then continue
        let some (_,_,_,M,m,c,u,l,q,letters) := (families s).find? (·.1 == r) | unreachable!
        if let .error msg := checkGraph s r d M m c u l q letters ((block.splitOn "\n").drop 1) then
          throw (IO.userError s!"{key}, s = {s.b} + {d}t: {msg}")
      IO.println s!"{key}: ok"
  unless blocks.isEmpty do throw (IO.userError "unexpected graph")
  for n in small.mergeSort do checkFaces n
  IO.println s!"{small.length} small embeddings: ok"
