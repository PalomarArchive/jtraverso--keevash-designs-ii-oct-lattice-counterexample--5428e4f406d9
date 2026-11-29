/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Challenge: the symmetric `oct:lattice` of *The existence of designs II* is false

The definitions of labelled complexes, adapted complexes, embeddings and extendability (repeated
verbatim from the dependency keevash-designs-ii-extension-lemma, `DesignsII/ExtDefs.lean` and
`DesignsII/Extension.lean`), of octahedra and the complete complex (verbatim from
`DesignsIIOctSym/Octahedra.lean`), of the symmetric statement of Lemma `oct:lattice` for `B = R`
and of the counterexample data (verbatim from `DesignsIIOctSym/Counter.lean`), followed by the
statement `DesignsII.oct_lattice_sym_false`.
-/

@[expose] public section

namespace DesignsII

open Finset

section Complex

variable {R V : Type*} [DecidableEq R]

/-- The domain of a labelled map. -/
def dom (φ : R → Option V) : Set R := {x | φ x ≠ none}

/-- A labelled map is injective on its domain. -/
def InjOnDom (φ : R → Option V) : Prop :=
  ∀ x y, φ x ≠ none → φ x = φ y → x = y

/-- The restriction of a labelled map to `B`. -/
def restrict (φ : R → Option V) (B : Finset R) : R → Option V :=
  fun x => if x ∈ B then φ x else none

theorem injOnDom_restrict {φ : R → Option V} (hφ : InjOnDom φ) (B : Finset R) :
    InjOnDom (restrict φ B) := by
  intro x y hx hxy
  unfold restrict at hx hxy
  by_cases h1 : x ∈ B
  · by_cases h2 : y ∈ B
    · simp only [h1, h2, ite_true] at hx hxy
      exact hφ x y hx hxy
    · simp only [h1, h2, ite_true, ite_false] at hx hxy
      exact absurd hxy hx
  · simp [h1] at hx

/-- An `R`-system on `V`: for each finite `B ⊆ R`, a set of injective labelled maps with domain
`B`. -/
structure RSystem (R V : Type*) [DecidableEq R] where
  maps : Finset R → Set (R → Option V)
  dom_eq : ∀ B, ∀ φ ∈ maps B, dom φ = B
  inj : ∀ B, ∀ φ ∈ maps B, InjOnDom φ

namespace RSystem

/-- An `R`-system is an `R`-complex if it is closed under restriction. -/
def IsComplex (Φ : RSystem R V) : Prop :=
  ∀ B B', B' ⊆ B → ∀ φ ∈ Φ.maps B, restrict φ B' ∈ Φ.maps B'

end RSystem

end Complex

section Adapted

variable {R V : Type*} [DecidableEq R]

/-- `φσ`: the relabelling of `φ` by `σ`, restricted to `B`. -/
def relabel (φ : R → Option V) (σ : Equiv.Perm R) (B : Finset R) : R → Option V :=
  fun x => if x ∈ B then φ (σ x) else none

/-- `Φ` is `Σ`-adapted: `φσ ∈ Φ_B` whenever `φ ∈ Φ_{σ(B)}` and `σ ∈ Σ`. -/
def IsAdapted (Φ : RSystem R V) (Sg : Subgroup (Equiv.Perm R)) : Prop :=
  ∀ σ ∈ Sg, ∀ B, ∀ φ ∈ Φ.maps (B.map σ.toEmbedding), relabel φ σ B ∈ Φ.maps B

/-- The orbit of `ψ ∈ Φ_B`: the relabellings `ψσ` with `σ ∈ Σ` and `σ(B') = B`. -/
def orbit (Sg : Subgroup (Equiv.Perm R)) (ψ : R → Option V) (B : Finset R) :
    Set (R → Option V) :=
  {χ | ∃ σ ∈ Sg, ∃ B', B'.map σ.toEmbedding = B ∧ χ = relabel ψ σ B'}

end Adapted

section Extension

variable {R V W : Type*} [DecidableEq R]

/-- `V(Φ)`: the vertices used by the maps of `Φ`. -/
def vertices (Φ : RSystem R V) : Set V := {v | ∃ B, ∃ φ ∈ Φ.maps B, ∃ x, φ x = some v}

/-- Composition of a labelled map with a map of values. -/
def comp (f : W → V) (ψ : R → Option W) : R → Option V := fun x => (ψ x).map f

/-- `f` is a `Φ`-embedding of `H`. -/
def IsEmbedding (H : RSystem R W) (Φ : RSystem R V) (f : W → V) : Prop :=
  Set.InjOn f (vertices H) ∧ ∀ B, ∀ ψ ∈ H.maps B, comp f ψ ∈ Φ.maps B

/-- The labelled maps `ψ : R → Option (R × S)` that are partite: `ψ i = some (i, x)`. -/
def IsPartite {S : Type*} (ψ : R → Option (R × S)) : Prop :=
  ∀ i p, ψ i = some p → p.1 = i

omit [DecidableEq R] in
theorem injOnDom_of_partite {S : Type*} {ψ : R → Option (R × S)} (h : IsPartite ψ) :
    InjOnDom ψ := by
  intro x y hx hxy
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hx
  rw [← h x p hp, h y p (hxy ▸ hp)]

/-- The complex `R(S)` of all partite maps. -/
def partiteMaps (R S : Type*) [DecidableEq R] : RSystem R (R × S) where
  maps B := {ψ | dom ψ = B ∧ IsPartite ψ}
  dom_eq _ _ h := h.1
  inj _ _ h := injOnDom_of_partite h.2

/-- `H[F]`: the maps of `H` with image in `F`. -/
def RSystem.induce (H : RSystem R W) (F : Set W) : RSystem R W where
  maps B := {ψ | ψ ∈ H.maps B ∧ ∀ x w, ψ x = some w → w ∈ F}
  dom_eq B ψ h := H.dom_eq B ψ h.1
  inj B ψ h := H.inj B ψ h.1

end Extension

section ExtCount

variable {R V W : Type*} [DecidableEq R]

variable [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

open Classical in
/-- `X_E(Φ)` for `E = (H, F, φ)`: the number of `Φ`-embeddings of `H` agreeing with `φ` on `F`,
counted by their restrictions to `V(H) = VH`. -/
noncomputable def extCount (H : RSystem R W) (VH F : Finset W) (φ : W → V) (Φ : RSystem R V) :
    ℕ :=
  ((univ.filter fun f : W → V => IsEmbedding H Φ f ∧ ∀ w ∈ F, f w = φ w).image
    fun f (w : VH) => f w).card

open Classical in
/-- `Φ` is `(ω, s)`-extendable: for every complex `H ⊆ R(Fin s)` (with vertex set `VH`), every
`F ⊆ V(H)` and every `Φ`-embedding `φ` of `H[F]`, `X_E(Φ) ≥ ω |V(Φ)|^{|V(H) ∖ F|}`. -/
def IsExtendable [Fintype R] (Φ : RSystem R V) (ω : ℝ) (s : ℕ) : Prop :=
  ∀ (H : RSystem R (R × Fin s)) (VH F : Finset (R × Fin s)) (φ : R × Fin s → V),
    H.IsComplex → (∀ B, H.maps B ⊆ (partiteMaps R (Fin s)).maps B) →
    vertices H = VH → F ⊆ VH → IsEmbedding (H.induce F) Φ φ →
    ω * ((vertices Φ).toFinset.card : ℝ) ^ (VH \ F).card ≤
      extCount H VH F φ Φ

end ExtCount

section Octahedra

variable {R V : Type*} [DecidableEq R]

/-- The partite map `ψ_x : i ↦ (i, x_i)` on `B`. -/
def octMap (B : Finset R) (x : R → Fin 2) : R → Option (R × Fin 2) :=
  fun i => if i ∈ B then some (i, x i) else none

/-- The sign `s(x) = (-1)^{#{i ∈ B : x_i = 1}}`. -/
def octSign (B : Finset R) (x : R → Fin 2) : ℤ :=
  (-1) ^ (B.filter fun i => x i = 1).card

/-- The coordinates `x : B → [2]` of the maps of `O^B`, as total maps with `x = 0` off `B`. -/
def octCoords (B : Finset R) [Fintype R] : Finset (R → Fin 2) :=
  univ.filter fun x => ∀ i, i ∉ B → x i = 0

/-- The boundary at `b`: the sum over the extensions of `ψ'` at `b`. -/
def bdAt [Fintype V] {G : Type*} [AddCommMonoid G] (J : (R → Option V) → G) (b : R)
    (ψ' : R → Option V) : G :=
  ∑ v : V, J (Function.update ψ' b (some v))

/-- The `O^B` system: partite maps into `R × Fin 2` with domain inside `B`. -/
def octSys (B : Finset R) : RSystem R (R × Fin 2) where
  maps B' := {θ | B' ⊆ B ∧ dom θ = ↑B' ∧ IsPartite θ}
  dom_eq _ _ h := h.2.1
  inj _ _ h := injOnDom_of_partite h.2.2

/-- The complete `R`-complex on `V`: all injective labelled maps. -/
def complete (R V : Type*) [DecidableEq R] : RSystem R V where
  maps B := {ψ | dom ψ = B ∧ InjOnDom ψ}
  dom_eq _ _ h := h.1
  inj _ _ h := h.2

end Octahedra

section Defs

variable {R V G : Type*} [DecidableEq R] [Fintype R] [Fintype V] [DecidableEq V] [AddCommGroup G]
variable (Sg : Subgroup (Equiv.Perm R))

/-- The right action `(v τ)_σ = v_{τσ}` of `Σ` on `G^Σ` (Definition `def:action`, `B = R`). -/
def symAct (v : Sg → G) (τ : Sg) : Sg → G := fun σ => v (τ * σ)

/-- Relabelling `ψσ = ψ ∘ σ` of a map with domain `R`. -/
def relab (ψ : R → Option V) (σ : Equiv.Perm R) : R → Option V := fun i => ψ (σ i)

/-- `H ≤ G^Σ` is symmetric (Definition `def:symm`). -/
def IsSymmSubgroup (H : AddSubgroup (Sg → G)) : Prop := ∀ v ∈ H, ∀ τ : Sg, symAct Sg v τ ∈ H

open Classical in
/-- The symmetric characteristic vector `χ(v, f)`: `χ(v, f)_{f ψ_x τ} = s(x) · vτ`. -/
noncomputable def chiSym (v : Sg → G) (f : R × Fin 2 → V) (ψ : R → Option V) : Sg → G :=
  ∑ x ∈ octCoords (univ : Finset R), ∑ τ : Sg,
    if relab (comp f (octMap univ x)) (τ : Equiv.Perm R) = ψ then octSign univ x • symAct Sg v τ
    else 0

/-- `J = ∂Ψ` for some `Ψ ∈ H^{O^R(Φ)}` (symmetric octahedral decomposition). -/
def OctSymDecomp (Φ : RSystem R V) (H : AddSubgroup (Sg → G))
    (J : (R → Option V) → (Sg → G)) : Prop :=
  ∃ Ψ : (R × Fin 2 → V) → (Sg → G), (∀ f, Ψ f ∈ H) ∧
    (∀ f, Ψ f ≠ 0 → IsEmbedding (octSys univ) Φ f) ∧ ∀ ψ, J ψ = ∑ f, chiSym Sg (Ψ f) f ψ

/-- The conclusion of Lemma `oct:lattice` for `B = R`: every symmetric null `J ∈ H^{Φ_R}` is
`∂Ψ` with `Ψ ∈ H^{O^R(Φ)}`. -/
def OctLatticeSymProp (Φ : RSystem R V) (H : AddSubgroup (Sg → G)) : Prop :=
  ∀ J : (R → Option V) → (Sg → G), (∀ b ψ', bdAt J b ψ' = 0) →
    (∀ ψ, J ψ ≠ 0 → ψ ∈ Φ.maps univ) →
    (∀ ψ ∈ Φ.maps univ, ∀ τ : Sg, J (relab ψ τ) = symAct Sg (J ψ) τ) →
    (∀ ψ, J ψ ∈ H) → OctSymDecomp Sg Φ H J

end Defs

section Counter

variable {n : ℕ}

/-- `Σ = Sym([2])`. -/
abbrev Sg2 : Subgroup (Equiv.Perm (Fin 2)) := ⊤

/-- The diagonal subgroup of `(ℤ/2)^Σ`. -/
def diagH : AddSubgroup (Sg2 → ZMod 2) where
  carrier := {v | ∀ σ τ, v σ = v τ}
  add_mem' {a b} ha hb σ τ :=
    show a σ + b σ = a τ + b τ from congrArg₂ (· + ·) (ha σ τ) (hb σ τ)
  zero_mem' _ _ := rfl
  neg_mem' {a} ha σ τ := show -a σ = -a τ from congrArg Neg.neg (ha σ τ)

end Counter

open Classical in
/-- **Lemma `oct:lattice` of *The existence of designs II* (arXiv:1802.05900v1) is false.**
For every `n₀` there is `n ≥ n₀` such that, with `r = |R| = 2`, `s = 3r² = 12`, `Σ = Sym([2])`,
`G = ℤ/2`, `H` = diagonal of `G^Σ` and `Φ` the complete `[2]`-complex on `n` vertices: `Φ` is
`Σ`-adapted and `(ω, s)`-extendable with `ω = 2^{-24} > n^{-1/2}`, `|V(Φ)| = n`, `H` is symmetric,
yet some symmetric null `J ∈ H^{Φ_R}` is not `∂Ψ` for any `Ψ ∈ H^{O^R(Φ)}`. -/
theorem oct_lattice_sym_false (n₀ : ℕ) :
    ∃ n ≥ n₀, IsAdapted (complete (Fin 2) (Fin n)) Sg2 ∧
      IsExtendable (complete (Fin 2) (Fin n)) ((1 / 2 : ℝ) ^ 24) 12 ∧
      (vertices (complete (Fin 2) (Fin n))).toFinset.card = n ∧
      (n : ℝ) ^ (-(1 / 2 : ℝ)) < (1 / 2 : ℝ) ^ 24 ∧
      IsSymmSubgroup Sg2 diagH ∧
      ¬ OctLatticeSymProp Sg2 (complete (Fin 2) (Fin n)) diagH := by
  sorry

end DesignsII
