/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DesignsIIOctSym.Counter
public import DesignsII.Extension

/-!
# The counterexample to the symmetric `oct:lattice` satisfies all its hypotheses

* `vertices_complete`, **`complete_extendable`**: the complete `R`-complex on `V` is
  `((1/2)^{|R| s}, s)`-extendable once `|V| ≥ 2|R|s` (every extension of an injective `φ` on `F`
  to an injection of `V(H)` is a `Φ`-embedding, and there are at least `(n - |V(H)|)^{|V(H) ∖ F|}`
  of them).
* **`oct_lattice_sym_false`**: for every `n₀` there is `n ≥ n₀` such that `Φ = K_n` (the complete
  `[2]`-complex on `n` vertices) is `Sym([2])`-adapted, `(ω, 3r²)`-extendable with `r = 2`,
  `ω = 2^{-24} > n^{-1/2}`, `|V(Φ)| = n`, `H` = diagonal of `(ℤ/2)^{Sym([2])}` is symmetric — and
  the conclusion of Lemma `oct:lattice` (`B = R`) fails.
-/

@[expose] public section

namespace DesignsII

open Finset

variable {R V : Type*} [DecidableEq R] [Fintype R] [Fintype V] [DecidableEq V]

omit [Fintype R] [Fintype V] [DecidableEq V] in
theorem vertices_complete [Nonempty R] : vertices (complete R V) = Set.univ := by
  ext v
  simp only [Set.mem_univ, iff_true]
  obtain ⟨i⟩ := ‹Nonempty R›
  refine ⟨{i}, fun x => if x = i then some v else none, ⟨?_, ?_⟩, i, by simp⟩
  · ext x; simp [dom]
  · intro x y hx hxy
    by_cases hx' : x = i <;> by_cases hy' : y = i <;> simp_all

omit [Fintype R] in
/-- In a complex, every vertex of `F ⊆ V(H)` is a vertex of `H[F]`. -/
theorem mem_vertices_induce {W : Type*} {H : RSystem R W} (hH : H.IsComplex) {F : Set W} {w : W}
    (hw : w ∈ vertices H) (hwF : w ∈ F) : w ∈ vertices (H.induce F) := by
  classical
  obtain ⟨B, ψ, hψ, x, hx⟩ := hw
  have hxB : x ∈ B := by
    have : x ∈ dom ψ := by simp [dom, hx]
    rw [H.dom_eq B ψ hψ] at this
    exact this
  refine ⟨{x}, restrict ψ {x}, ⟨hH B {x} (by simpa using hxB) ψ hψ, ?_⟩, x, by simp [restrict, hx]⟩
  intro y u hu
  unfold restrict at hu
  by_cases hy : y ∈ ({x} : Finset R)
  · rw [if_pos hy] at hu
    rw [mem_singleton.1 hy, hx, Option.some.injEq] at hu
    rw [← hu]; exact hwF
  · rw [if_neg hy] at hu; exact absurd hu (by simp)

theorem complete_extendable [Nonempty R] (s : ℕ)
    (hn : 2 * (Fintype.card R * s) ≤ Fintype.card V) :
    IsExtendable (complete R V) ((1 / 2 : ℝ) ^ (Fintype.card R * s)) s := by
  classical
  intro H VH F φ hH _ hVH hF hφ
  have hVc : (vertices (complete R V)).toFinset = univ := by
    ext v; simp [vertices_complete]
  rw [hVc, card_univ]
  -- `φ` is injective on `F`
  have hφinj : Set.InjOn φ (F : Set (R × Fin s)) := fun a ha b hb hab =>
    hφ.1 (mem_vertices_induce hH (by rw [hVH]; exact hF ha) ha)
      (mem_vertices_induce hH (by rw [hVH]; exact hF hb) hb) hab
  set D := VH \ F with hD
  set C := (univ : Finset V) \ F.image φ with hC
  -- each embedding `g : D ↪ C` gives an extension
  let ext : (D ↪ C) → (R × Fin s → V) := fun g w => if hw : w ∈ D then (g ⟨w, hw⟩ : V) else φ w
  have hextF : ∀ g, ∀ w ∈ F, ext g w = φ w := by
    intro g w hw
    have : w ∉ D := by rw [hD, mem_sdiff]; tauto
    simp [ext, this]
  have hextInj : ∀ g, Set.InjOn (ext g) (VH : Set (R × Fin s)) := by
    intro g a ha b hb hab
    by_cases haD : a ∈ D <;> by_cases hbD : b ∈ D
    · simp only [ext, haD, hbD, dite_true] at hab
      have := g.injective (Subtype.ext hab)
      simpa using this
    · have hbF : b ∈ F := by rw [hD, mem_sdiff] at hbD; tauto
      simp only [ext, haD, hbD, dite_true, dite_false] at hab
      have hgC : ((g ⟨a, haD⟩ : C) : V) ∉ F.image φ := (mem_sdiff.1 (g ⟨a, haD⟩).2).2
      exact absurd (mem_image.2 ⟨b, hbF, hab.symm⟩) hgC
    · have haF : a ∈ F := by rw [hD, mem_sdiff] at haD; tauto
      simp only [ext, haD, hbD, dite_true, dite_false] at hab
      have hgC : ((g ⟨b, hbD⟩ : C) : V) ∉ F.image φ := (mem_sdiff.1 (g ⟨b, hbD⟩).2).2
      exact absurd (mem_image.2 ⟨a, haF, hab⟩) hgC
    · have haF : a ∈ F := by rw [hD, mem_sdiff] at haD; tauto
      have hbF : b ∈ F := by rw [hD, mem_sdiff] at hbD; tauto
      simp only [ext, haD, hbD, dite_false] at hab
      exact hφinj haF hbF hab
  have hextEmb : ∀ g, IsEmbedding H (complete R V) (ext g) := by
    intro g
    refine ⟨by rw [hVH]; exact hextInj g, fun B ψ hψ => ⟨?_, ?_⟩⟩
    · rw [← H.dom_eq B ψ hψ]; ext x; simp [dom, comp]
    · intro x y hx hxy
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (by simpa [comp] using hx)
      have hy : ψ y ≠ none := by
        intro hy; simp [comp, ha, hy] at hxy
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hy
      simp only [comp, ha, hb, Option.map_some, Option.some.injEq] at hxy
      have haV : a ∈ VH := by rw [← mem_coe, ← hVH]; exact ⟨B, ψ, hψ, x, ha⟩
      have hbV : b ∈ VH := by rw [← mem_coe, ← hVH]; exact ⟨B, ψ, hψ, y, hb⟩
      have hab := hextInj g haV hbV hxy
      exact H.inj B ψ hψ x y (by rw [ha]; simp) (by rw [ha, hb, hab])
  -- counting
  have hcount : Fintype.card (D ↪ C) ≤ extCount H VH F φ (complete R V) := by
    unfold extCount
    rw [← card_univ]
    refine card_le_card_of_injOn (fun g (w : VH) => ext g w) (fun g _ => ?_) ?_
    · exact mem_image.2 ⟨ext g, mem_filter.2 ⟨mem_univ _, hextEmb g, hextF g⟩, rfl⟩
    · intro g _ g' _ hgg
      ext d
      have hdV : (d : R × Fin s) ∈ VH := (mem_sdiff.1 d.2).1
      have := congrFun hgg ⟨d, hdV⟩
      simpa [ext, d.2] using this
  rw [Fintype.card_embedding_eq] at hcount
  -- sizes
  have hVHle : VH.card ≤ Fintype.card R * s := by
    calc VH.card ≤ (univ : Finset (R × Fin s)).card := card_le_univ _
      _ = Fintype.card R * s := by simp
  have hk : D.card + F.card = VH.card := card_sdiff_add_card_eq_card hF
  have hCcard : Fintype.card V - F.card ≤ C.card := by
    rw [hC, card_sdiff, inter_univ, card_univ]
    exact Nat.sub_le_sub_left card_image_le _
  set n := Fintype.card V
  set k := D.card
  have hDc : Fintype.card D = k := by simp [k]
  have hCc : Fintype.card C = C.card := by simp
  rw [hDc, hCc] at hcount
  have hlow : (n - VH.card) ^ k ≤ C.card.descFactorial k := by
    calc (n - VH.card) ^ k ≤ (n - F.card + 1 - k) ^ k := by
          apply Nat.pow_le_pow_left; omega
      _ ≤ (n - F.card).descFactorial k := Nat.pow_sub_le_descFactorial _ _
      _ ≤ C.card.descFactorial k := Nat.descFactorial_le _ hCcard
  have hreal : ((n - VH.card : ℕ) : ℝ) ^ k ≤ (extCount H VH F φ (complete R V) : ℝ) := by
    exact_mod_cast hlow.trans hcount
  refine le_trans ?_ hreal
  have hk' : k ≤ Fintype.card R * s := by omega
  have hhalf : (n : ℝ) / 2 ≤ ((n - VH.card : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    have : (VH.card : ℝ) ≤ (n : ℝ) / 2 := by
      have h1 : (2 * VH.card : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * VH.card ≤ n)
      linarith
    linarith
  calc (1 / 2 : ℝ) ^ (Fintype.card R * s) * (n : ℝ) ^ k
      ≤ (1 / 2 : ℝ) ^ k * (n : ℝ) ^ k := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk'
    _ = ((n : ℝ) / 2) ^ k := by rw [← mul_pow, one_div_mul_eq_div]
    _ ≤ ((n - VH.card : ℕ) : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hhalf k

open Classical in
theorem card_vertices_complete {n : ℕ} :
    (vertices (complete (Fin 2) (Fin n))).toFinset.card = n := by
  classical
  have hVc : (vertices (complete (Fin 2) (Fin n))).toFinset = univ := by
    ext v; simp [vertices_complete]
  rw [hVc, card_univ, Fintype.card_fin]

theorem rpow_neg_half_lt {n : ℕ} (hn : 2 ^ 50 ≤ n) :
    (n : ℝ) ^ (-(1 / 2 : ℝ)) < (1 / 2 : ℝ) ^ 24 := by
  have hpos : (0 : ℝ) < n := by
    have : 0 < n := lt_of_lt_of_le (by positivity) hn
    exact_mod_cast this
  have hsq : (2 : ℝ) ^ 25 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    have h50 : ((2 : ℝ) ^ (50 : ℕ)) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ 25 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← h50]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn) (by norm_num)
  rw [Real.rpow_neg hpos.le]
  calc ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ ≤ ((2 : ℝ) ^ 25)⁻¹ :=
        inv_anti₀ (by positivity) hsq
    _ < (1 / 2 : ℝ) ^ 24 := by norm_num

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
  refine ⟨max n₀ (2 ^ 50), le_max_left _ _, complete_isAdapted_two, ?_, card_vertices_complete,
    rpow_neg_half_lt (le_max_right _ _), diagH_symm, not_octLatticeSymProp ?_⟩
  · have := complete_extendable (R := Fin 2) (V := Fin (max n₀ (2 ^ 50))) 12 (by
      simp only [Fintype.card_fin]
      exact le_trans (by norm_num) (le_max_right n₀ (2 ^ 50)))
    simpa using this
  · exact le_trans (by norm_num) (le_max_right n₀ (2 ^ 50))

end DesignsII
