# Halperin’s conjecture for fibrations with arbitrary monodromy

Adam Henriksson · [Preprint](paper.pdf) · [Lean statements](Challenge.lean) · [Proofs](Solution.lean)

Let $X \to E \to B$ be a Serre fibration over a path-connected base. Suppose that $X$ is simply connected and rationally elliptic, with positive Euler characteristic. The rational cohomology Serre spectral sequence collapses at $E_2$ for every local system pulled back from $B$, with no restriction on its rank or on the monodromy.

The monodromy action on $H^i(X;\mathbb{Q})$ can have no nonzero fixed vector. Its action on the endomorphism space always fixes the identity. Taking coefficients in the dual of the local system of fibre cohomology puts this identity class on the second page.

If $B$ is simply connected, every rational cocycle of the fibre extends to the total space. In particular, restriction in cohomology is surjective. If each rational Betti number of $B$ is finite as well, then

$$
b_n(E) = \sum_{i=0}^n b_i(B) b_{n-i}(X).
$$

Collapse also holds when the cohomology algebra of the fibre over $k$ is a weighted Artinian complete intersection concentrated in even degrees. Here $k$ may be a field of characteristic zero or a finite field of characteristic $p$ with $\dim_k H^*(X;k) < p$.

## Formal statements

The comparison uses eight declarations in the namespace `Halperin`. The four algebraic statements belong to `Halperin.Algebraic`.

| Preprint | Statement | Lean declaration |
| --- | --- | --- |
| Theorem 1 | Rational collapse with arbitrary monodromy and local coefficients | `arbitrary_monodromy` |
| Theorem 1, simply connected base | Extension of rational cocycles | `cocycle_extension` |
| Theorem 1, finite Betti numbers and simply connected base | Betti numbers of the total space | `betti_formula` |
| Theorem 2 | Vanishing of derivations of negative weight | `negative_derivation` |
| Theorem 2 | Vanishing of nilpotent derivations of weight zero | `nilpotent_derivation` |
| Corollary 3 | The identity component of the graded automorphism group is a torus | `identity_component_torus` |
| Corollary 3 | Equivariant retractions over the ground field | `geometric_splitting` |
| Theorems 1 and 5 | Collapse for even complete intersections in characteristic zero and over finite fields | `complete_intersection` |

For a weighted Artinian complete intersection $A$, both derivation results hold in characteristic zero and over finite fields of characteristic greater than $\dim_k A$. The proof extends [Ma’s negative-weight argument](https://arxiv.org/abs/2612.21004v1) to nilpotent derivations of weight zero. The torus statement is over an algebraically closed field of characteristic zero. In characteristic zero, Galois descent gives an equivariant left inverse over the ground field for an equivariant injection of finite-dimensional rational representations defined over that field.

The Serre fibration hypothesis is the homotopy lifting property for finite cubes. The definition of `Collapse` expresses the vanishing of the differentials on singular cochains. For $r \ge 2$, if $x \in F^p$ and $dx \in F^{p+r}$, then there is a $z \in F^{p+1}$ such that $dx-dz \in F^{p+r+1}$. The [proof library](ArbitraryMonodromy/IntrinsicSerre.lean) identifies the second page and the associated graded groups and describes restriction to the fibre.

The examples of infinite monodromy and of sharpness at $\dim_k H^*(X;k)=p$ are outside the eight statements compared here.

## Verification

[Challenge.lean](Challenge.lean) imports only Mathlib. Each of its eight proof placeholders corresponds to a proof in [Solution.lean](Solution.lean), which imports the [proof library](ArbitraryMonodromy/) independently. [comparator.json](comparator.json) lists the targets and permitted axioms. [formalization.yaml](formalization.yaml) records the correspondence with the paper.

The project uses Lean 4.37.1 and a pinned revision of Mathlib. With elan, Git and Python 3.11 or later installed, run the following from the repository root.

```sh
python3 scripts/check.py
lake exe cache get
lake build Challenge Solution
python3 scripts/audit.py
```

The audit checks the transitive axiom dependencies of each declaration against `propext`, `Classical.choice` and `Quot.sound`. On Linux with Bubblewrap installed, `scripts/verify-comparator.sh` also runs the Lean comparator. The [preflight workflow](.github/workflows/preflight.yml) runs Palomar’s full mechanical checks.

[Source and licence information](NOTICE.md) · [CC BY 4.0](LICENSE)

[Zenodo v1](https://zenodo.org/records/25017770) · 9 December 2026<br>
[Zenodo v2](https://zenodo.org/records/25619736) · 25 December 2026<br>
[Zenodo v3](https://zenodo.org/records/25633129) · 25 December 2026
