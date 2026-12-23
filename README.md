# The genus of a complete graph minus a Hamiltonian cycle

Supplementary materials for the paper by Alexander Metzger and Austin Ulrigg.

With [Lean](https://lean-lang.org/install/) installed, run this command from the repository root.

```sh
lean --run Check.lean
```

The program checks all 15 current graphs and 35 small embeddings. It uses only the Lean standard library.

## Current graphs

Write $n=12s+r$. Each block in [graphs.txt](graphs.txt) starts with the residue $r$ and the parity of $s$, or `all` if one drawing works for both parities.

Each subsequent line gives the outgoing darts at one vertex outside the ladder, in cyclic order. In `a:p`, $a$ is the current modulo $M$ and $p$ is the circuit number modulo the index $d$. For example, the first line of the even drawing for $r=5$ is

```text
1:0   1:1   -2:0
```

The two darts carrying $1$ belong to different circuits. The reverse of `a:p` is `-a:p+a`, so the labels determine which darts pair up. A dart equal to its reverse is a half-edge. A line with one dart represents a leaf. Lines beginning with `u`, `v` or `w` give the steps for the corresponding extra vertex.

[Check.lean](Check.lean) gives the ladder parameters and uses the four passages and five current intervals from the ladder lemma. It checks reverse darts, cyclic subscripts and current sums, then traces one circuit per row and checks that each required current occurs exactly once. At a leaf it checks that the current has order three. At each extra vertex it checks that the steps give one cyclic rotation.

For each possible remainder of $s$ modulo $d$, the program writes $s=s_0+dt$, starting at the first admissible $s_0$. It compares the constant and linear coefficients in $t$, covering every integer $t\ge 0$.

## Small embeddings

For $K_n-C_n$, label the vertices $0,\dots,n-1$ and remove the cycle in that order. In [faces](faces/), each line after the header is an oriented facial walk with its starting vertex repeated at the end. The checker reconstructs the rotation at each vertex, checks that it cycles through exactly its neighbors and computes the genus from Euler’s formula.

[results.csv](results.csv) records the [PAGE](https://github.com/SanderGi/Genus/tree/main/PAGE) runs. The column `formula` gives $\lceil(n^2-9n+12)/12\rceil$. In `face_lengths`, `3:50 4:1` means 50 triangles and one quadrilateral. The runs used 14 threads on an Apple M4 Pro.
