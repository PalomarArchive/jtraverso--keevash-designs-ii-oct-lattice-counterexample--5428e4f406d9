# Keevash, *The existence of designs II*: a counterexample to Lemma 5.4 (`oct:lattice`)

A Lean 4 / Mathlib proof that Lemma 5.4 (`oct:lattice`, symmetric octahedral decomposition) of
P. Keevash, [*The existence of designs II*](https://arxiv.org/abs/1802.05900) (arXiv:1802.05900v1,
the only version), is false as stated.

The lemma says that for an `(ω, s)`-extendable `Σ`-adapted `R`-complex `Φ` (`s = 3r²`,
`n = |V(Φ)|` large, `ω > n^{-1/2}`), a symmetric subgroup `H ≤ G^{Σ^B}` of a finite abelian group
and a symmetric null `J ∈ H^{Φ_B}`, one has `J = ∂Ψ = ∑_{ψ*} χ(Ψ_{ψ*}, ψ*)` with
`Ψ ∈ H^{O^B(Φ)}`, where `χ(v, ψ*)_{ψ* ψ τ} = s(ψ) vτ`.

**`DesignsII.oct_lattice_sym_false`.** For every `n₀` there is `n ≥ n₀` such that, with
`R = B = Fin 2`, `Σ = Sym(Fin 2)`, `G = ZMod 2`, `H` the diagonal of `G^Σ` and `Φ` the complete
`[2]`-complex on `Fin n`: `Φ` is `Σ`-adapted, `(2^{-24}, 12)`-extendable, `|V(Φ)| = n`,
`n^{-1/2} < 2^{-24}`, `H` is symmetric, and some symmetric null `J ∈ H^{Φ_R}` is not `∂Ψ` for any
`Ψ ∈ H^{O^R(Φ)}`.

The vector `J` is the constant `1` on the ordered pairs of distinct vertices of `{0, 1, 2}` (a
triangle). The functional `ℓ(K) = ∑_{a<b} (K_{(a,b)})_{id}` vanishes on every `χ(v, ψ*)` with
`v ∈ H`, because an octahedron is a 4-cycle and `ℓ` counts each of its edges once. But
`ℓ(J) = 3 = 1`.

* **Challenge:** [`DesignsIIOctSymChallenge.lean`](DesignsIIOctSymChallenge.lean) — definitions
  (repeated verbatim from the dependency and from this library) and the statement.
* **Solution:** [`DesignsIIOctSymSolution.lean`](DesignsIIOctSymSolution.lean).

| File | Content |
|---|---|
| `DesignsIIOctSym/Octahedra.lean` | octahedra `O^B`, signs, boundaries, the complete complex |
| `DesignsIIOctSym/Counter.lean` | the symmetric statement (`OctLatticeSymProp`, `B = R`) and its failure for the triangle (`not_octLatticeSymProp`) |
| `DesignsIIOctSym/Ext.lean` | extendability of the complete complex (`complete_extendable`) and `oct_lattice_sym_false` |

Remarks not formalized here are recorded in [`formalization.yaml`](formalization.yaml):
* the same argument over `G = ℤ` with `H = ℤ·(1, −1)`;
* where the proof in the paper breaks: the extendability of `(Φ^{j−1}, L^j)` when `Σ` is
  nontrivial.

This entry makes no claim about the other results of the paper.

Depends on [keevash-designs-ii-extension-lemma](https://github.com/jtraverso/keevash-designs-ii-extension-lemma)
(PALOMAR-2026-11-17-000009) for labelled complexes, adapted complexes, embeddings and
extendability. Lean `v4.35.0-rc3`, Mathlib `c55e6e786f49471c72fbddbec5415808896aec1e`.

License: Apache 2.0. Author: Juan Pablo Traverso Gianini.
