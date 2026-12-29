module

public import CoreLean.WilsonLoop.FixedVolumeGap.Bianchi
public import CoreLean.WilsonLoop.FixedVolumeGap.FluxUnique
public import CoreLean.WilsonLoop.FixedVolumeGap.SheetCover

/-!
# Flux cocycles exist on the sparse event

[FV] §4 `lem:correction`, first sentence (upstream's `drafts/FINITE_VOLUME_MASS_GAP.tex`,
fv:226, fv:244–248): "On `𝓔 = 1` there is a two-cochain `c_b` with `d c_b = j`, determined
locally within bounded distance of the marks", so that `z - c_b` is a flux cocycle.

The construction, for a lift `Ũ` of a field `U` and a small threshold `δ`:
* `z_p ∈ Γ` with `Ũ(∂p) ∈ ι(z_p) V_δ` on every unmarked plaquette `p`
  (`UniversalCover.exists_cochain_forall_mem_sheet`, from
  `UniversalCover.exists_ι_inv_mul_mem_sheet`), and anything on the marked ones;
* the current `j = dz` vanishes on every three-cell farther than `1` from the marks
  (`UniversalCover.coboundary_eq_zero_of_forall_mem_sheet`, by the Bianchi identity,
  `UniversalCover.exists_coboundary_eq_zero_of_mem_sheet`);
* on the sparse event the marks fall into bounded clusters, and in dimension `d ≥ 4` the
  `3`-cocycle `j` is the coboundary of a `2`-cochain `c` supported within a fixed range of the
  marks (`TorusCochain.IsCocycle.exists_coboundary_eq_of_support_near`, the lattice Poincaré lemma
  in degree `3 < d` in a box around each cluster);
* `w = z - c` is a cocycle, equal to `z` away from the marks: a flux cocycle
  (`UniversalCover.exists_isFluxCocycle_of_isSparse`).

## Main statements

* `CoreLean.GaugeGroup.UniversalCover.exists_isFluxCocycle_of_isSparse`: on the sparse event every
  lift of the field has a flux cocycle, in dimension `d ≥ 4`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean

namespace GaugeGroup.UniversalCover

open WilsonLoop TorusCochain

variable {N : ℕ} {G : GaugeGroup N} (c : G.UniversalCover)

/-- **The centres of the unmarked plaquettes** ([FV] §4, fv:226: `z_p`, the element of `Γ`
nearest to the lifted plaquette product): for small `δ`, every lift `Ũ` of a field `U` has a
`2`-cochain `z` with `Ũ(∂p) ∈ ι(z_p) V_δ` on every unmarked plaquette `p = p_{μν}(x)`, `μ < ν`
(`exists_ι_inv_mul_mem_sheet`). -/
theorem exists_cochain_forall_mem_sheet :
    ∃ δ₀ > 0, ∀ δ ≤ δ₀, ∀ {d : ℕ} {n : Fin d → ℕ} (U : TorusField G n)
      (Ũ : TorusField c.cover n), c.IsLift Ũ U →
      ∃ z : TorusCochain c.Γ n, ∀ μ ν x, μ < ν → ¬ U.IsMarked δ μ ν x →
        (c.ι (z {μ, ν} x))⁻¹ * Ũ.plaq μ ν x ∈ c.sheet δ := by
  classical
  obtain ⟨δ₀, hδ₀, h⟩ := c.exists_ι_inv_mul_mem_sheet
  refine ⟨δ₀, hδ₀, fun δ hδ d n U Ũ hŨ ↦ ?_⟩
  have hex (μ ν x) (hm : ¬ U.IsMarked δ μ ν x) :
      ∃ γ : c.Γ, (c.ι γ)⁻¹ * Ũ.plaq μ ν x ∈ c.sheet δ :=
    h δ hδ _ (by rw [hŨ.proj_plaq]; exact not_le.1 hm)
  -- the centre of each unmarked plaquette `(μ, ν, x)`, and `0` on the others
  let g (μ ν : Fin d) (x : TorusSite n) : c.Γ :=
    if hm : U.IsMarked δ μ ν x then 0 else (hex μ ν x hm).choose
  refine ⟨fun S x ↦ if hS : ∃ μ ν, μ < ν ∧ S = {μ, ν} then
    g hS.choose hS.choose_spec.choose x else 0, fun μ ν x hμν hm ↦ ?_⟩
  have hS : ∃ μ' ν', μ' < ν' ∧ ({μ, ν} : Finset (Fin d)) = {μ', ν'} := ⟨μ, ν, hμν, rfl⟩
  obtain ⟨h₁, h₂⟩ := eq_and_eq_of_pair_eq_pair hμν hS.choose_spec.choose_spec.1
    hS.choose_spec.choose_spec.2
  have key {a b : Fin d} (ha : a = μ) (hb : b = ν) : g a b x = g μ ν x := by rw [ha, hb]
  simp only [hS, ↓reduceDIte]
  rw [key h₁.symm h₂.symm]
  simpa [g, hm] using (hex μ ν x hm).choose_spec

/-- **The current vanishes away from the marks** ([FV] §4, fv:226): for small `δ`, if `z` puts
every unmarked lifted plaquette on its sheet `ι(z_p) V_δ`, then `dz` vanishes on every three-cell
whose base point is farther than `1` from all the marked sites (all six faces of the cell are then
unmarked; `exists_coboundary_eq_zero_of_mem_sheet`). -/
theorem exists_coboundary_eq_zero_of_forall_mem_sheet :
    ∃ δ₀ > 0, ∀ δ ≤ δ₀, ∀ {d : ℕ} {n : Fin d → ℕ} [∀ i, NeZero (n i)] (U : TorusField G n)
      (Ũ : TorusField c.cover n) (z : TorusCochain c.Γ n), (∀ μ ν x, μ < ν → ¬ U.IsMarked δ μ ν x →
        (c.ι (z {μ, ν} x))⁻¹ * Ũ.plaq μ ν x ∈ c.sheet δ) →
      ∀ S x, S.card = 3 → coboundary z S x ≠ 0 →
        ∃ y ∈ U.markSites δ, TorusSite.IsWithin 1 x y := by
  obtain ⟨δ₀, hδ₀, h⟩ := c.exists_coboundary_eq_zero_of_mem_sheet
  refine ⟨δ₀, hδ₀, fun δ hδ d n _ U Ũ z hz S x hS hne ↦ ?_⟩
  obtain ⟨μ, ν, ρ, hμν, hνρ, rfl⟩ := card_eq_three_iff_exists_lt.1 hS
  by_contra hfar
  refine hne (h δ hδ Ũ z hμν hνρ x fun κ τ y hκτ hF ↦ hz κ τ y hκτ fun hm ↦ hfar ?_)
  exact ⟨y, TorusField.mem_markSites.2 ⟨κ, τ, hκτ, hm⟩, hF.isWithin.symm⟩

/-- **[FV] `lem:correction`, first sentence** (fv:244–248): on the sparse event, every lift of
the field has a flux cocycle, in dimension `d ≥ 4`.  For small thresholds `δ` and every bound `k`
there is a range `D₀` such that for every range `D ≥ D₀` there is a radius `R` such that, on
every periodic lattice with sides larger than `R`, every lift `Ũ` of a field on which no box of
radius `R` contains `k` marks has a flux cocycle at the range `D`.

With the centres `z` of the unmarked plaquettes (`exists_cochain_forall_mem_sheet`), the current
`j = dz` is a `3`-cocycle supported within `1` of the marks
(`exists_coboundary_eq_zero_of_forall_mem_sheet`); on the sparse event, and in degree `3 < d`, it
is the coboundary of a cochain `c` supported within `D₀ = 2(4(k - 2) + 1) + 1` of the marks
(`TorusCochain.IsCocycle.exists_coboundary_eq_of_support_near`, at the scale `2 · 1 + 2 = 4`);
then `w = z - c` is a cocycle, equal to `z` on the plaquettes farther than `D ≥ D₀` from the
marks, which are unmarked. -/
theorem exists_isFluxCocycle_of_isSparse {d : ℕ} (hd : 3 < d) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ≤ δ₀, ∀ k : ℕ, ∃ D₀ : ℕ, ∀ D, D₀ ≤ D → ∃ R : ℕ,
      ∀ (n : Fin d → ℕ) [∀ i, NeZero (n i)], (∀ i, R < n i) →
      ∀ U : TorusField G n, U.IsSparse δ R k → ∀ Ũ, c.IsLift Ũ U →
        ∃ w, c.IsFluxCocycle δ D U Ũ w := by
  obtain ⟨δ₁, hδ₁, hz⟩ := c.exists_cochain_forall_mem_sheet
  obtain ⟨δ₂, hδ₂, hj⟩ := c.exists_coboundary_eq_zero_of_forall_mem_sheet
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun δ hδ k ↦ ?_⟩
  set r := (k - 2) * (2 * 1 + 2) + 1
  refine ⟨2 * r + 1, fun D hD ↦ ⟨max ((k - 1) * (2 * 1 + 2)) (2 * r + 2),
    fun n _ hn U hU Ũ hŨ ↦ ?_⟩⟩
  obtain ⟨z, hzs⟩ := hz δ (hδ.trans (min_le_left _ _)) U Ũ hŨ
  -- the current `j = dz` is the coboundary of a cochain `c'` supported near the marks
  obtain ⟨c', hc'supp, hc'⟩ := (isCocycle_coboundary 3 z).exists_coboundary_eq_of_support_near
    hd (M := U.markSites δ) (K := k) (R := max ((k - 1) * (2 * 1 + 2)) (2 * r + 2))
    (hj δ (hδ.trans (min_le_right _ _)) U Ũ z hzs) hU.card_filter_markSites_lt
    (le_max_left _ _) fun i ↦ (le_max_right _ _).trans_lt (hn i)
  refine ⟨z - c', fun S hS ↦ ?_, fun μ ν x hμν hfar ↦ ?_⟩
  · rw [map_sub, Pi.sub_apply, hc' S hS, sub_self]
  -- away from the marks, `c' = 0` and the plaquette is unmarked
  have hc'0 : c' {μ, ν} x = 0 := by
    by_contra hne
    obtain ⟨y, hy, hxy⟩ := hc'supp _ _ hne
    exact hfar (TorusField.isNearMark_iff.2 ⟨y, hy, hxy.mono hD⟩)
  have hm : ¬ U.IsMarked δ μ ν x := fun hm ↦
    hfar ⟨μ, ν, x, hμν, hm, TorusSite.isWithin_refl D x⟩
  simpa [hc'0] using hzs μ ν x hμν hm

end GaugeGroup.UniversalCover

end CoreLean
