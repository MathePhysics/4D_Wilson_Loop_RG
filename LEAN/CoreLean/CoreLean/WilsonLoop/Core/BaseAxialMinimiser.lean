module

public import CoreLean.WilsonLoop.Core.LinkExtension
public import CoreLean.WilsonLoop.Core.LocalisedComparison
public import CoreLean.WilsonLoop.Core.FieldAverageLocality
public import CoreLean.WilsonLoop.Core.MinimiserBase

/-!
# The gauge field of a base as the minimiser of its own averages

Core, `def:evaluation-pairs`(i), `def:chain-base`(i), `prop:comparison`(i): the gauge field of a base is, up to a gauge transformation, the minimal configuration of a sequence of domains. In the axial gauge it is the minimiser of every sequence with smaller domains for its own averages.

* `MinimiserConstants.IsMinimiserBase.restrict_eq_axialMinimiser_averages`: the gauge field of a base in the axial gauge of a sequence `D'` is the minimiser of `D'` in the axial gauge for its averages.
* `DomainSeq.MinimiserUniquenessHyp.restrict_eq_axialMinimiser_of_averages_subset`: the same on a larger support, which adds bonds of the layer zero only.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo RetainedVariational SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- **The gauge field of a base is the minimiser of its own averages** (Core, `def:evaluation-pairs`(i), `prop:comparison`(i)): let `U` be the gauge field of a base on `X` for the domains `Λ`, and let `D'` be a sequence with a support `T'` in `X` whose domains lie in `Λ`. If `U` is in the axial gauge of `D'` on `T'`, and its averages are
regular there, then `U` is on `T'` the minimiser of `D'` in the axial gauge for these averages. -/
theorem MinimiserConstants.IsMinimiserBase.restrict_eq_axialMinimiser_averages (hK : K.IsMinimalOrbit hr hG) {S : Scales} {ϱ ε η : ℝ} {j : ℕ} {Λ : ℕ → Finset (Site S.size)} {X : Finset (Site S.size)} {U : GField G S.size} {W : Config N S.size}
    (h : K.IsMinimiserBase hr hG Kd S ϱ ε η j Λ X U.toConfig W) (hε : ε ≤ K.a₁v) {e' : ℕ} {he' : e' ≤ S.mT} {R' : ℕ} [NeZero R'] {D' : DomainSeq S e' he' R'} (hfit' : K.Fits D') {heM₁ : K.eM₁ ≤ S.mT + S.k} (T' : D'.Support K.eM₁ heM₁ K.R₂)
    (hT' : T'.sites ⊆ X) (hΛ : ∀ l ≤ j, D'.Ω l ⊆ Λ l) (hΛ₀ : ∀ l, j < l → D'.Ω l = ∅) (hreg : IsRegularData hr D' T'.sites (Data.averages hr U) K.a₁v)
    (hax : D'.IsAxialGaugeOn T'.sites (TransportRule.mean S hr hG) hr (Data.averages hr U) (restrict T'.sites U)) :
    restrict T'.sites U = axialMinimiser hr D' T'.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v (Data.averages hr U) := by
  obtain ⟨e, he, R, hR₀, D, heM₁', T, Z, V, g, u, ⟨hfit, -, -, -⟩, hΛD, hXT, hregZ, hcen, -, -, hU, -⟩ := h
  have H : D.MinimiserUniquenessHyp hr T.sites hG K.a₀v K.a₁v K.B₃ := (hK.minimiserHyp (D := D) hfit T).toMinimiserUniquenessHyp
  have H' : D'.MinimiserUniquenessHyp hr T'.sites hG K.a₀v K.a₁v K.B₃ := (hK.minimiserHyp (D := D') hfit' T').toMinimiserUniquenessHyp
  have hC : D.HasCollar T.sites := T.hasCollar hfit.two_le_R₂_mul
  have hC' : D'.HasCollar T'.sites := T'.hasCollar hfit'.two_le_R₂_mul
  have hΩ : ∀ l, D'.Ω l ⊆ D.Ω l := by
    intro l
    by_cases hl : l ≤ j
    · exact (hΛ l hl).trans (hΛD l hl)
    · rw [hΛ₀ l (not_le.1 hl)]
      exact empty_subset (D.Ω l)
  -- on the support the gauge field is the transform `F^u` of the minimal configuration `F`
  have hUF : ∀ b ∈ bondsIn T'.sites, U b.1 b.2 = (Z.field.gauge u) b.1 b.2 := fun b hb ↦
    Subtype.ext (hU b (bondsIn_mono hT' hb))
  have hres : restrict T'.sites U = (restrict T'.sites Z.field).gauge u := funext fun b : bondsIn T'.sites ↦ hUF b.1 b.2
  have havg : (Data.averages hr U).EqOnLayers D' T'.sites ((Data.averages hr Z.field).gauge u) := by
    refine ⟨fun i hi b hb hx hy ↦ ?_⟩
    have hcells : S.bondCells hi b ⊆ T'.sites := H'.containsLayerBlocks i hi b hb hx hy
    rw [← Data.averages_gauge, Data.averages_apply_of_le hr U hi, Data.averages_apply_of_le hr (Z.field.gauge u) hi]
    exact fieldAverage_apply_congr_of_bondCells S hr hi b (V := U) (V' := Z.field.gauge u) fun μ x hx₁ hx₂ ↦
      hUF (μ, x) (mem_bondsIn.2 ⟨hcells hx₁, hcells hx₂⟩)
  have hiff : IsRegularData hr D' T'.sites (Data.averages hr U) K.a₁v ↔ IsRegularData hr D' T'.sites ((Data.averages hr Z.field).gauge u) K.a₁v :=
    DomainSeq.isRegularData_congr_of_layerBonds (D := D') hfit'.two_mul_L_le hC'.Ω_one_subset (T'.isUnion_grid_one (one_le_two.trans K.two_le_eM₁)) havg.layer
  have hregF : IsRegularData hr D' T'.sites (Data.averages hr Z.field) K.a₁v := (isRegularData_gauge_iff hr D' T'.sites (Data.averages hr Z.field) u K.a₁v).1 (hiff.1 hreg)
  -- `F` is minimal for the smaller domains, and so is its transform
  have hF : restrict T'.sites Z.field = axialMinimiser hr D' T'.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v (Data.averages hr Z.field) :=
    H.restrict_eq_axialMinimiser_averages hC H' hC' (hT'.trans hXT) hΩ (V := Z.data) (hregZ.mono hε) hcen.restrict_field hregF
  have hmin : IsMinimal hr D' T'.sites hG K.a₀v (Data.averages hr Z.field) (restrict T'.sites Z.field) := by
    rw [hF]
    exact H'.isMinimal_axialMinimiser (TransportRule.mean S hr hG) hregF
  have hmin' : IsMinimal hr D' T'.sites hG K.a₀v ((Data.averages hr Z.field).gauge u) (restrict T'.sites U) := by
    rw [hres]
    exact (isMinimal_gauge_iff hr D' T'.sites hG K.a₀v (Data.averages hr Z.field) (restrict T'.sites Z.field) u).2 hmin
  rw [havg.axialMinimiser_eq_of_containsLayerBlocks (hG := hG) (𝔱 := TransportRule.mean S hr hG) (a₀v := K.a₀v) (a₁v := K.a₁v) hiff H'.containsLayerBlocks hC'.Ω_one_subset]
  exact H'.eq_axialMinimiser (TransportRule.mean S hr hG) (V := (Data.averages hr Z.field).gauge u) (hiff.1 hreg) (U := restrict T'.sites U) hmin'
    ((DomainSeq.isAxialGaugeOn_congr_of_Ω_one_subset (D := D') hC'.Ω_one_subset (Data.averages hr U) ((Data.averages hr Z.field).gauge u) (restrict T'.sites U)).1 hax)

/-- **The minimiser of the averages on a larger support** (Core, `lem:support`, `def:chain-pair`): let the sequence `D'` have the supports `W' ⊆ Y'`, and let the averages of the gauge field `U` be regular on `Y'`. If `U` is on `W'` the minimiser of `D'` in the axial gauge for them, then it is on `Y'`. The other bonds of `Y'` have no end in the first
domain, and the minimiser is there the average of the order `0`. -/
theorem DomainSeq.MinimiserUniquenessHyp.restrict_eq_axialMinimiser_of_averages_subset {S : Scales} {e' : ℕ} {he' : e' ≤ S.mT} {R' : ℕ} [NeZero R'] {D' : DomainSeq S e' he' R'} {𝔱 : TransportRule G S} {a₀v a₁v B₃ : ℝ} {W' Y' : Finset (Site S.size)}
    (H' : D'.MinimiserUniquenessHyp hr W' hG a₀v a₁v B₃) (hW' : D'.HasCollar W') (HY : D'.MinimiserUniquenessHyp hr Y' hG a₀v a₁v B₃) (hY' : D'.HasCollar Y') (hWY : W' ⊆ Y') {U : GField G S.size} (hreg : IsRegularData hr D' Y' (Data.averages hr U) a₁v)
    (h : restrict W' U = axialMinimiser hr D' W' hG 𝔱 a₀v a₁v (Data.averages hr U)) :
    restrict Y' U = axialMinimiser hr D' Y' hG 𝔱 a₀v a₁v (Data.averages hr U) := by
  have h₂ : axialMinimiser hr D' W' hG 𝔱 a₀v a₁v (Data.averages hr U) = restrict W' ((axialMinimiser hr D' Y' hG 𝔱 a₀v a₁v (Data.averages hr U)).extend (Data.averages hr U).background) :=
    HY.minimalOrbit.axialMinimiser_eq_restrict_extend (𝔱 := 𝔱) H'.minimalOrbit HY.two_mul_L_le hY' hW' hWY HY.a₁v_nonneg hreg
  have hY : axialMinimiser hr D' Y' hG 𝔱 a₀v a₁v (Data.averages hr U) ∈ fieldsWithData hr D' Y' (Data.averages hr U) := (HY.isMinimal_axialMinimiser 𝔱 hreg).1.2
  funext ⟨⟨μ, y⟩, hb⟩
  by_cases hbW : (μ, y) ∈ bondsIn W'
  · exact (congrFun (h.trans h₂) ⟨(μ, y), hbW⟩).trans (extend_of_mem _ _ hb)
  · have hy : y ∉ D'.Ω 1 := fun h ↦ hbW (H'.containsΩOneBonds (μ, y) (Or.inl h))
    have hye : y + unit _ μ ∉ D'.Ω 1 := fun h ↦ hbW (H'.containsΩOneBonds (μ, y) (Or.inr h))
    have h₃ := extend_background_apply_of_notMem_Ω_one hY hy hye
    rw [extend_of_mem _ _ hb, Data.background_averages] at h₃
    exact h₃.symm

end CoreLean.WilsonLoop

end
