/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DesignsIIOctSym.Octahedra
public import DesignsII.Adapted

/-!
# A counterexample to the symmetric `oct:lattice` (Keevash, *The existence of designs II*, §5.1)

Lemma `oct:lattice` of arXiv:1802.05900v1 states: for an `(ω, s)`-extendable `Σ`-adapted
`R`-complex `Φ`, `B ⊆ R`, `n = |V(Φ)|` large, `ω > n^{-1/2}`, a symmetric subgroup `H ≤ G^{Σ^B}` of
a finite abelian group and a symmetric null `J ∈ H^{Φ_B}`, one has `J = ∂Ψ` for some
`Ψ ∈ H^{O^B(Φ)}`, where `∂Ψ = ∑_{ψ*} χ(Ψ_{ψ*}, ψ*)` and `χ(v, ψ*)_{ψ* ψ τ} = s(ψ) vτ`.

We formalise the statement for `B = R` (`OctLatticeSymProp`) and show that it **fails** for
`R = [2]`, `Σ = Sym([2])`, `G = ℤ/2`, `H` the diagonal of `G^Σ`, `Φ` the complete `[2]`-complex on
`n ≥ 3` vertices (`not_octLatticeSymProp`): the vector `J` of a triangle (all ordered pairs of
distinct vertices of `{0, 1, 2}` get the constant vector `1`) is symmetric, null and `H`-valued,
but the linear functional `ℓ(K) = ∑_{a < b} (K_{(a,b)})_{id}` vanishes on every `χ(v, ψ*)` with
`v ∈ H` (each octahedron is a `4`-cycle, and `ℓ` counts its four edges once each) while
`ℓ(J) = 3 = 1`.

The complete complex is `Sym([2])`-adapted and `(ω, s)`-extendable for every `s` once `n` is large
(`ω` a small constant), so no choice of `n_0` rescues the lemma.
-/

@[expose] public section

namespace DesignsII

open Finset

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

omit [Fintype V] in
theorem chiSym_zero (f : R × Fin 2 → V) (ψ : R → Option V) :
    chiSym (G := G) Sg 0 f ψ = 0 := by
  unfold chiSym symAct
  refine sum_eq_zero fun x _ => sum_eq_zero fun τ _ => ?_
  split_ifs
  · funext σ; simp
  · rfl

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

theorem diagH_symm : IsSymmSubgroup Sg2 diagH := fun _ hv τ σ σ' => hv (τ * σ) (τ * σ')

/-- The pairs of distinct vertices of `{0, 1, 2}`. -/
def triOK (ψ : Fin 2 → Option (Fin n)) : Prop :=
  (∀ i, ∃ a : Fin n, ψ i = some a ∧ a.val < 3) ∧ ψ 0 ≠ ψ 1

open Classical in
/-- The triangle vector: the constant `1` on the ordered pairs of distinct vertices of
`{0, 1, 2}`. -/
noncomputable def triJ (ψ : Fin 2 → Option (Fin n)) : Sg2 → ZMod 2 :=
  fun _ => if triOK ψ then 1 else 0

theorem triOK_iff (ψ : Fin 2 → Option (Fin n)) :
    triOK ψ ↔ (∃ a : Fin n, ψ 0 = some a ∧ a.val < 3) ∧ (∃ a : Fin n, ψ 1 = some a ∧ a.val < 3) ∧
      ψ 0 ≠ ψ 1 := by
  simp only [triOK, Fin.forall_fin_two, and_assoc]

theorem perm_two_cases (τ : Equiv.Perm (Fin 2)) :
    (τ 0 = 0 ∧ τ 1 = 1) ∨ (τ 0 = 1 ∧ τ 1 = 0) := by
  have hne : τ 0 ≠ τ 1 := τ.injective.ne (by decide)
  have key : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
  exact key _ _ hne

theorem triOK_relab (ψ : Fin 2 → Option (Fin n)) (τ : Equiv.Perm (Fin 2)) :
    triOK (relab ψ τ) ↔ triOK ψ := by
  rw [triOK_iff, triOK_iff]
  simp only [relab]
  rcases perm_two_cases τ with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0, h1]
  · rw [h0, h1]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, Ne.symm h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, Ne.symm h3⟩

theorem triJ_symm (ψ : Fin 2 → Option (Fin n)) (τ : Sg2) :
    triJ (relab ψ τ) = symAct Sg2 (triJ ψ) τ := by
  classical
  funext σ
  simp only [triJ, symAct, triOK_relab]

theorem triJ_mem (ψ : Fin 2 → Option (Fin n)) : triJ ψ ∈ diagH := fun _ _ => rfl

theorem triJ_supp (ψ : Fin 2 → Option (Fin n)) (h : triJ ψ ≠ 0) :
    ψ ∈ (complete (Fin 2) (Fin n)).maps univ := by
  classical
  have hok : triOK ψ := by
    by_contra hc
    exact h (funext fun _ => by simp [triJ, hc])
  obtain ⟨hall, hne⟩ := hok
  refine ⟨?_, ?_⟩
  · ext i
    obtain ⟨a, ha, -⟩ := hall i
    simp [dom, ha]
  · intro x y _ hxy
    by_contra hxy'
    have key : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
    rcases key x y hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne hxy
    · exact hne hxy.symm

/-- The vertices `{0, 1, 2}` of `Fin n`. -/
theorem card_filter_lt_three (hn : 3 ≤ n) :
    (univ.filter fun v : Fin n => v.val < 3).card = 3 := by
  have : (univ.filter fun v : Fin n => v.val < 3) =
      (univ : Finset (Fin 3)).image (Fin.castLE hn) := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hv; exact ⟨⟨v.val, hv⟩, Fin.ext rfl⟩
    · rintro ⟨i, rfl⟩; exact i.isLt
  rw [this, card_image_of_injective _ (Fin.castLE_injective hn)]
  simp

theorem card_filter_even (hn : 3 ≤ n) (o : Option (Fin n)) :
    (((univ.filter fun v : Fin n => v.val < 3 ∧ (∃ c : Fin n, o = some c ∧ c.val < 3) ∧
      some v ≠ o).card : ℕ) : ZMod 2) = 0 := by
  by_cases h : ∃ c : Fin n, o = some c ∧ c.val < 3
  · obtain ⟨c, rfl, hc⟩ := h
    have : (univ.filter fun v : Fin n => v.val < 3 ∧ (∃ c' : Fin n, some c = some c' ∧ c'.val < 3)
        ∧ some v ≠ some c) = (univ.filter fun v : Fin n => v.val < 3).erase c := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_erase, ne_eq, Option.some.injEq]
      constructor
      · rintro ⟨h1, -, h3⟩; exact ⟨h3, h1⟩
      · rintro ⟨h3, h1⟩; exact ⟨h1, ⟨c, rfl, hc⟩, h3⟩
    rw [this, card_erase_of_mem (by simp [hc]), card_filter_lt_three hn]
    decide
  · have : (univ.filter fun v : Fin n => v.val < 3 ∧ (∃ c : Fin n, o = some c ∧ c.val < 3) ∧
        some v ≠ o) = ∅ := by
      ext v; simp [h]
    rw [this]; simp

theorem triJ_null (hn : 3 ≤ n) (b : Fin 2) (ψ' : Fin 2 → Option (Fin n)) :
    bdAt (triJ (n := n)) b ψ' = 0 := by
  classical
  funext σ
  unfold bdAt
  rw [Finset.sum_apply]
  simp only [triJ, Pi.zero_apply]
  rw [Finset.sum_boole]
  have key : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide
  rcases key b with rfl | rfl
  · convert card_filter_even hn (ψ' 1) using 4
    rw [triOK_iff]
    simp [Function.update]
  · convert card_filter_even hn (ψ' 0) using 4
    rw [triOK_iff]
    simp only [Function.update, Fin.isValue, ↓reduceDIte,
      Option.some.injEq, exists_eq_left', ne_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, fun h => h3 h.symm⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, fun h => h3 h.symm⟩

open Classical in
/-- `ℓ(K) = ∑_{a < b} (K_{(a,b)})_{id}`: each edge counted once. -/
noncomputable def ellF (K : (Fin 2 → Option (Fin n)) → Sg2 → ZMod 2) : ZMod 2 :=
  ∑ ψ ∈ univ.filter (fun ψ : Fin 2 → Option (Fin n) =>
    ∃ a b : Fin n, ψ 0 = some a ∧ ψ 1 = some b ∧ a < b), K ψ 1

theorem ellF_sum {ι : Type*} (s : Finset ι) (K : ι → (Fin 2 → Option (Fin n)) → Sg2 → ZMod 2) :
    ellF (fun ψ => ∑ i ∈ s, K i ψ) = ∑ i ∈ s, ellF (K i) := by
  unfold ellF
  simp only [Finset.sum_apply]
  exact Finset.sum_comm

/-- The three edges of the triangle. -/
def triEdge (hn : 3 ≤ n) (a b : ℕ) (ha : a < 3) (hb : b < 3) : Fin 2 → Option (Fin n) :=
  fun i => if i = 0 then some ⟨a, by omega⟩ else some ⟨b, by omega⟩

theorem ellF_triJ (hn : 3 ≤ n) : ellF (triJ (n := n)) = 1 := by
  classical
  unfold ellF triJ
  rw [Finset.sum_boole, filter_filter]
  have hset : (univ.filter fun ψ : Fin 2 → Option (Fin n) =>
      (∃ a b : Fin n, ψ 0 = some a ∧ ψ 1 = some b ∧ a < b) ∧ triOK ψ) =
      {triEdge hn 0 1 (by decide) (by decide), triEdge hn 0 2 (by decide) (by decide),
        triEdge hn 1 2 (by decide) (by decide)} := by
    ext ψ
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨a, b, ha, hb, hab⟩, hok⟩
      rw [triOK_iff] at hok
      obtain ⟨⟨a', ha', ha3⟩, ⟨b', hb', hb3⟩, -⟩ := hok
      rw [ha, Option.some.injEq] at ha'
      rw [hb, Option.some.injEq] at hb'
      subst ha' hb'
      have hab' : a.val < b.val := hab
      have hcases : (a.val = 0 ∧ b.val = 1) ∨ (a.val = 0 ∧ b.val = 2) ∨ (a.val = 1 ∧ b.val = 2) := by
        omega
      have hψ : ∀ c d : ℕ, ∀ (hc : c < 3) (hd : d < 3), a.val = c → b.val = d →
          ψ = triEdge hn c d hc hd := by
        intro c d hc hd hac hbd
        funext i
        have key : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
        rcases key i with rfl | rfl
        · simp [triEdge, ha, Fin.ext_iff, hac]
        · simp [triEdge, hb, Fin.ext_iff, hbd]
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (hψ 0 1 _ _ h1 h2)
      · exact Or.inr (Or.inl (hψ 0 2 _ _ h1 h2))
      · exact Or.inr (Or.inr (hψ 1 2 _ _ h1 h2))
    · have mk : ∀ c d : ℕ, ∀ (hc : c < 3) (hd : d < 3), c < d →
          (∃ a b : Fin n, triEdge hn c d hc hd 0 = some a ∧ triEdge hn c d hc hd 1 = some b ∧ a < b)
          ∧ triOK (triEdge hn c d hc hd) := by
        intro c d hc hd hcd
        refine ⟨⟨⟨c, by omega⟩, ⟨d, by omega⟩, by simp [triEdge], by simp [triEdge],
          Fin.mk_lt_mk.2 hcd⟩, ?_⟩
        rw [triOK_iff]
        refine ⟨⟨⟨c, by omega⟩, by simp [triEdge], hc⟩, ⟨⟨d, by omega⟩, by simp [triEdge], hd⟩, ?_⟩
        simp [triEdge, Fin.ext_iff]; omega
      rintro (rfl | rfl | rfl)
      · exact mk 0 1 _ _ (by decide)
      · exact mk 0 2 _ _ (by decide)
      · exact mk 1 2 _ _ (by decide)
  rw [hset]
  have hne : ∀ c d c' d' : ℕ, ∀ (hc : c < 3) (hd : d < 3) (hc' : c' < 3) (hd' : d' < 3),
      (c ≠ c' ∨ d ≠ d') → triEdge hn c d hc hd ≠ triEdge hn c' d' hc' hd' := by
    intro c d c' d' hc hd hc' hd' h heq
    rcases h with h | h
    · have := congrFun heq 0; simp [triEdge] at this; exact h this
    · have := congrFun heq 1; simp [triEdge] at this; exact h this
  rw [card_insert_of_notMem, card_pair]
  · decide
  · exact hne _ _ _ _ _ _ _ _ (Or.inl (by decide))
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨hne _ _ _ _ _ _ _ _ (Or.inr (by decide)), hne _ _ _ _ _ _ _ _ (Or.inl (by decide))⟩

theorem octSign_smul_zmod2 (B : Finset (Fin 2)) (x : Fin 2 → Fin 2) (c : ZMod 2) :
    octSign B x • c = c := by
  unfold octSign
  generalize (B.filter fun i => x i = 1).card = k
  rw [zsmul_eq_mul]
  push_cast
  rcases neg_one_pow_eq_or (ZMod 2) k with h | h <;> rw [h]
  · rw [one_mul]
  · rw [neg_one_mul, ZMod.neg_eq_self_mod_two]

theorem sum_top_two {M : Type*} [AddCommMonoid M] [inst : Fintype Sg2]
    (F : Equiv.Perm (Fin 2) → M) :
    ∑ τ : Sg2, F τ = F 1 + F (Equiv.swap 0 1) := by
  rw [Fintype.sum_equiv Subgroup.topEquiv.toEquiv (fun τ : Sg2 => F τ) F (fun _ => rfl)]
  rw [show (univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} from by decide,
    sum_pair (by decide)]

theorem card_octCoords_two : (octCoords (univ : Finset (Fin 2))).card = 4 := by
  rw [show octCoords (univ : Finset (Fin 2)) = univ from by ext x; simp [octCoords]]
  rfl

theorem sep_of_embedding {f : Fin 2 × Fin 2 → Fin n}
    (hf : IsEmbedding (octSys univ) (complete (Fin 2) (Fin n)) f) (x : Fin 2 → Fin 2) :
    f (0, x 0) ≠ f (1, x 1) := by
  intro heq
  have hmem : octMap (univ : Finset (Fin 2)) x ∈ (octSys univ).maps univ := by
    refine ⟨subset_refl _, ?_, ?_⟩
    · ext i; simp [dom, octMap]
    · intro i p hp
      simp only [octMap, mem_univ, ite_true, Option.some.injEq] at hp
      rw [← hp]
  have hc := (hf.2 univ _ hmem).2
  have : (0 : Fin 2) = 1 :=
    hc 0 1 (by simp [comp, octMap]) (by simp [comp, octMap, heq])
  exact absurd this (by decide)

theorem ellF_chiSym {v : Sg2 → ZMod 2} (hv : v ∈ diagH) {f : Fin 2 × Fin 2 → Fin n}
    (hf : ∀ x : Fin 2 → Fin 2, f (0, x 0) ≠ f (1, x 1)) :
    ellF (chiSym Sg2 v f) = 0 := by
  classical
  have hvc : v = fun _ => v 1 := funext fun τ => hv τ 1
  generalize v 1 = c at hvc
  subst hvc
  unfold ellF chiSym
  simp only [Finset.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun ψ _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun τ _ =>
      (?h : _ = if relab (comp f (octMap univ x)) (τ : Equiv.Perm (Fin 2)) = ψ then c else 0)) ?main
  case h =>
    split_ifs
    · exact octSign_smul_zmod2 _ _ c
    · rfl
  refine Eq.trans Finset.sum_comm ?_
  refine Eq.trans (Finset.sum_congr rfl fun x _ => Finset.sum_comm) ?_
  simp only [Finset.sum_ite_eq, mem_filter, mem_univ, true_and]
  have hone : ∀ x : Fin 2 → Fin 2, (∑ τ : Sg2,
      if ∃ a b : Fin n, relab (comp f (octMap univ x)) (τ : Equiv.Perm (Fin 2)) 0 = some a ∧
        relab (comp f (octMap univ x)) (τ : Equiv.Perm (Fin 2)) 1 = some b ∧ a < b
      then c else 0) = c := by
    intro x
    rw [sum_top_two (fun τ => if ∃ a b : Fin n, relab (comp f (octMap univ x)) τ 0 = some a ∧
        relab (comp f (octMap univ x)) τ 1 = some b ∧ a < b then c else 0)]
    simp only [relab, comp, octMap, mem_univ, ite_true, Option.map_some, Option.some.injEq,
      exists_and_left, exists_eq_left', Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    rcases lt_or_gt_of_ne (hf x) with h | h
    · rw [if_pos h, if_neg (not_lt.2 h.le), add_zero]
    · rw [if_neg (not_lt.2 h.le), if_pos h, zero_add]
  rw [Finset.sum_congr rfl fun x _ => hone x, sum_const, card_octCoords_two]
  rw [nsmul_eq_mul]
  have : ((4 : ℕ) : ZMod 2) = 0 := by decide
  rw [this, zero_mul]

/-- **The symmetric `oct:lattice` fails** for `R = [2]`, `Σ = Sym([2])`, `G = ℤ/2`, `H` the
diagonal, `Φ` the complete `[2]`-complex on `n ≥ 3` vertices: the triangle vector is symmetric,
null and `H`-valued but is not `∂Ψ` for any `Ψ ∈ H^{O^R(Φ)}`. -/
theorem not_octLatticeSymProp (hn : 3 ≤ n) :
    ¬ OctLatticeSymProp Sg2 (complete (Fin 2) (Fin n)) diagH := by
  intro h
  obtain ⟨Ψ, hΨH, hΨemb, hJ⟩ := h triJ (triJ_null hn) triJ_supp (fun ψ _ τ => triJ_symm ψ τ)
    triJ_mem
  have h1 := ellF_triJ hn
  have h0 : ellF (triJ (n := n)) = 0 := by
    rw [show (triJ (n := n)) = fun ψ => ∑ f, chiSym Sg2 (Ψ f) f ψ from funext hJ, ellF_sum]
    refine sum_eq_zero fun f _ => ?_
    by_cases hf : Ψ f = 0
    · rw [hf, show chiSym Sg2 (0 : Sg2 → ZMod 2) f = 0 from
        funext fun ψ => chiSym_zero Sg2 f ψ]
      unfold ellF
      simp
    · exact ellF_chiSym (hΨH f) (sep_of_embedding (hΨemb f hf))
  rw [h0] at h1
  exact absurd h1 (by decide)

/-- The diagonal subgroup is symmetric and the complete complex is `Sym([2])`-adapted, so the
hypotheses of `oct:lattice` other than extendability hold verbatim. -/
theorem complete_isAdapted_two : IsAdapted (complete (Fin 2) (Fin n)) Sg2 := by
  intro σ _ B ψ hψ
  exact ⟨dom_relabel hψ.1, injOnDom_relabel hψ.2 σ B⟩

end Counter

end DesignsII
