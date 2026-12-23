# The genus of a complete graph minus a Hamiltonian cycle

Supplementary materials for the paper by Alexander Metzger and Austin Ulrigg.

Label the vertices of the complete graph $K_n$ by $0,\ldots,n-1$ and remove the cycle $C_n$ through them in that order. For $n\ge 3$, the orientable genus of $K_n-C_n$ is

$$L(n)=\left\lceil\frac{n^2-9n+12}{12}\right\rceil$$

except at $n=7$ and $n=10$, where the genera are 1 and 3, respectively.

## Checking the data

With [Lean](https://lean-lang.org/install/) installed, run the following from the repository root.

```sh
lean --run Check.lean
```

This checks all 15 current graphs and 35 small embeddings using only the Lean standard library.

### Current graphs

Write $n=12s+r$. Each block in [graphs.txt](graphs.txt) starts with the residue $r$ and the parity of $s$, or `all` if one drawing works for both parities.

Each subsequent line lists the outgoing darts (directed edges) at one vertex outside the ladder, in cyclic order. A dart `a:p` carries current $a$ modulo $M$ and belongs to circuit $p$ modulo $d$, where $d$ is the number of circuits. For example, the first vertex in the even drawing for $r=5$ has darts

```text
1:0   1:1   -2:0
```

The two darts carrying $1$ belong to different circuits. The reverse of `a:p` is `-a:p+a`, so the labels determine which darts pair up. A dart equal to its reverse is a half-edge. A line with one dart represents a leaf. Lines beginning with `u`, `v` or `w` give the steps for the corresponding extra vertex.

The table `families` in [Check.lean](Check.lean) gives $M$, $d$ and the ladder parameters for each residue. The checker replaces the ladder by the four passages and five current intervals of the ladder lemma. It checks reverse darts, cyclic subscripts and current sums, then traces each circuit and checks that each required current occurs exactly once. At a leaf it checks that the current has order three. At each extra vertex it checks that the steps give one cyclic rotation.

For each remainder of $s$ modulo $d$, the checker writes $s=s_0+dt$ starting at the first admissible $s_0$. Comparing constant and linear coefficients in $t$ covers every integer $t\ge 0$.

### Small embeddings

Each line after the header in a [face file](faces/) gives an oriented facial walk with its starting vertex repeated at the end. The checker reconstructs the cyclic order of the neighbors at each vertex and computes the genus from Euler’s formula.

[results.csv](results.csv) records the [PAGE](https://github.com/SanderGi/Genus/tree/main/PAGE) runs. The column `formula` gives $L(n)$. In `face_lengths`, `3:50 4:1` means 50 triangles and one quadrilateral. The runs used 14 threads on an Apple M4 Pro.

## Checking the proof

To download the precompiled Mathlib dependencies and check the full proof, run

```sh
lake exe cache get
lake build
```

[Rotation.lean](Rotation.lean) defines genus using cyclic orders of neighbors. Following each incoming dart by the next outgoing dart traces a face. The least genus allowed by Euler’s formula over all such rotations is the orientable genus.

[Currents.lean](Currents.lean) proves the ladder lemma and constructs triangular embeddings from circuit logs. [Constructions.lean](Constructions.lean) gives the strips, vertex insertions and diagonal flips for the ten new residue classes. [Small.lean](Small.lean) checks the face files and proves the lower bounds at 7 and 10.

[Genus.lean](Genus.lean) reads the current graphs and combines the cases in `Genus.genus`. The two explicit hypotheses are the published embeddings of [Sun](https://doi.org/10.1016/j.ejc.2024.103974) for $n\equiv 0\pmod{12}$ and [Gross and Alpert](https://doi.org/10.1090/S0002-9904-1973-13270-7) for $n\equiv 9\pmod{12}$.

The final theorem, `Genus.twoFactor`, treats a spanning union $F$ of $k$ disjoint cycles. For $n\ge 11$, the genus of $K_n-F$ lies between $L(n)$ and $L(n)+k-1$.
