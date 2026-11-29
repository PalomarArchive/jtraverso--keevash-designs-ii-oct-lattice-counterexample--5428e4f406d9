/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DesignsII.ExtDefs

/-!
# Octahedra, boundaries and the complete complex (Keevash, *The existence of designs II*, §5.1)

The `B`-octahedron is `O^B = B(2)`: its maps with domain `B` are the partite maps
`ψ_x : i ↦ (i, x_i)` for `x ∈ [2]^B` (`octMap`), with sign `s(x) = (-1)^{#{i : x_i = 1}}`
(`octSign`); `octSys B` is the system `O^B` of partite maps into `R × Fin 2` with domain inside
`B`. The boundary of a vector `J` on labelled maps at `b` is `(∂_b J)_{ψ'} = ∑_v J_{ψ' + (b ↦ v)}`
(`bdAt`). `complete R V` is the complete `R`-complex on `V` (all injective labelled maps).
-/

@[expose] public section

namespace DesignsII

open Finset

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

end DesignsII
