module

public import CoreLean.WilsonLoop.Core.CentredMinimiserReal
public import CoreLean.WilsonLoop.Core.LabelDataAtRealPair
public import CoreLean.WilsonLoop.Core.PlainChainRecursion
public import CoreLean.WilsonLoop.Core.ReferenceCentreRegular

/-!
# The minimiser at a small move of the data of a reference centre is defined

Core, `lem:complex-minimisers`, `lem:collar-flow`: about a reference centre of a reference field with a
small constant the minimiser at the data `𝖣` is defined if `𝖣` is a small complex move of the data of
the centre.  At data with values in `G` it has values in `G`.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.exists_isMinimiserAtDefined_of_reference`.
* `CoreLean.WilsonLoop.DomainSeq.minimiserAt_mem`.

## References

* Core `lem:complex-minimisers`, `lem:collar-flow`, `def:chain-pair`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SequenceIndex RetainedVariational BlockFormDirichlet

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The minimiser at data with values in `G` has values in `G`** (Core, `def:chain-pair`(ii)), where it is
defined. -/
theorem DomainSeq.minimiserAt_mem {S : Scales} {e' : ℕ} {he' : e' ≤ S.mT} {R' : ℕ} [NeZero R']
    {D' : DomainSeq S e' he' R'} {hG : G.LieInput} {Y' : Finset (Site S.size)} {a₀v : ℝ}
    {Z : MinimiserCentre G S} {V : ComplexData N S} (hdef : D'.IsMinimiserAtDefined hG Y' a₀v Z V)
    (hV : ∀ i hi, ∀ b ∈ D'.layerBonds i hi, b ∈ S.bondsWithin i hi Y' → V i b.1 b.2 ∈ G.carrier)
    (μ : Fin 4) (x : Site S.size) : D'.minimiserAt hG Y' Z V μ x ∈ G.carrier := by
  refine hdef.complexAxialMinimiser_mem (fun c ↦ G.unitary _ ?_) μ x
  by_cases hc : ((c.1.2.2, D'.lbondSite c) : Fin 4 × Site (S.cellNum c.scale)) ∈
      S.bondsWithin c.scale c.2.1 Y'
  · have h : (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi Y') V
        Z.data.toComplex).toLayer D' c = V c.scale c.1.2.2 (D'.lbondSite c) :=
      ComplexData.piecewise_apply_of_mem (B := fun i hi ↦ S.bondsWithin i hi Y') (W := V)
        (W' := Z.data.toComplex) c.2.1 hc
    rw [h]
    exact hV c.scale c.2.1 _ (D'.mem_layerBonds_lbondSite c) hc
  · have h : (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi Y') V
        Z.data.toComplex).toLayer D' c = Z.data.toComplex c.scale c.1.2.2 (D'.lbondSite c) :=
      ComplexData.piecewise_apply_of_notMem (B := fun i hi ↦ S.bondsWithin i hi Y') (W := V)
        (W' := Z.data.toComplex) c.2.1 hc
    rw [h]
    exact (Z.data c.scale c.1.2.2 (D'.lbondSite c)).2

/-- **The minimiser at a small move of the data of a reference centre is defined** (Core,
`lem:complex-minimisers`): there is `ϑ > 0`, which depends on the numbers of the centre, such that for a
reference field which is regular with the constant `ϑ` the minimiser is defined at every move of the data of
the centre of the size `ϑ`. -/
theorem LocalisedSetting.exists_isMinimiserAtDefined_of_reference [CompactSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L) {K : MinimiserConstants G r L}
    (hK : K.IsMinimalOrbit hr hG) {ν : FlowNumbers} (hν₀ : ν.a₀v = K.a₀v) (hν₁ : ν.a₁v = K.a₁v)
    (hνr : 0 < ν.radius) (hνb : 0 ≤ ν.bound) :
    ∃ ϑ : ℝ, 0 < ϑ ∧
      ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R']
        (𝔖 : LocalisedSetting he R he' R'), K.Fits 𝔖.D' →
      ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k}, 𝔖.IsSupport K.eM₁ heM₁ K.R₂ →
      ∀ {U : SupportField G 𝔖.X}, U ∈ regularFields 𝔖.D 𝔖.X hG ϑ →
      ∀ {Z : MinimiserCentre G S}, 𝔖.IsReferenceCentre hr hG ν U Z →
      ∀ {V : ComplexData N S}, (∀ i (hi : i ≤ S.k),
        G.IsMoveOn (𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y) (Z.data.toComplex i) ϑ (V i)) →
      𝔖.D'.IsMinimiserAtDefined hG 𝔖.Y ν.a₀v Z V := by
  obtain ⟨cD, hcD, hdef⟩ := DomainSeq.exists_isComplexAxialMinimiserDefined (N := N) hG L
  obtain ⟨ϑ₁, s₁, hϑ₁, -, -, -, hreg⟩ := exists_regular_and_minimiser_eq (G := G) hr hG hL hK
    (ε₀ := cD) (M := 0) (ρm := 1) hcD le_rfl one_pos
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = min (min ν.radius (1 / 4)) (cD / (ν.bound + 1)) := ⟨_, rfl⟩
  have hsp : 0 < s := by rw [hs]; positivity
  have hsl := hs.le
  simp only [le_min_iff] at hsl
  obtain ⟨⟨hsr, hs₄⟩, hsB⟩ := hsl
  have hsB' : ν.bound * s ≤ cD := by
    have h := (le_div_iff₀' (by positivity : 0 < ν.bound + 1)).1 hsB
    linarith only [h, hsp]
  have hlog : (1 / 4 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  refine ⟨min ϑ₁ s, by positivity, ?_⟩
  intro S e e' he he' R R' _ 𝔖 hfit heM₁ hsupp U hU Z hZ V hV
  obtain rfl : S.L = L := hfit.L_eq
  have H := hK.minimiserHyp hfit hsupp.toSupport
  obtain ⟨-, hminreg, -, -⟩ := hreg 𝔖 hfit hsupp (regularFields_mono (min_le_left _ _) hU)
    hZ.data_eq
  have hZreg : 𝔖.D'.IsRegularCentre hr hG 𝔖.Y K.a₀v K.a₁v Z := by
    rw [← hν₀, ← hν₁]; exact hZ.toIsRegularCentre
  have hU₀ : SupportField.restrict 𝔖.Y Z.field ∈ regularFields 𝔖.D' 𝔖.Y hG cD := by
    rw [hZreg.restrict_field]; exact hminreg
  have hVs := fun i (hi : i ≤ S.k) ↦ (hV i hi).mono subset_rfl (min_le_right ϑ₁ s)
  have hrV := DomainSeq.centredRows_mem_rowPolydiscC hG hsp.le (hs₄.trans_lt hlog) hVs
  have hmv := DomainSeq.isMoveOn_piecewise_centre (D := 𝔖.D') (W := 𝔖.Y) hG hsp.le hVs
  rw [hν₀]
  refine hdef (S := S) rfl 𝔖.D' H.two_mul_L_le 𝔖.Y H.hasCollar K.a₀v Z.radius Z.bound Z.data Z.field
    hZreg.isBase cD hcD.le le_rfl hU₀ _ (fun c ↦ ?_)
    ⟨hrV.1, hrV.2.trans (hsr.trans hZ.radius_le)⟩ ?_
  · exact ((hmv _ c.2.1).norm_mul_inv_sub_one_le (by linarith only [hs₄])
      (𝔖.D'.mem_layerBonds_lbondSite c)).trans_lt (by linarith only [hs₄])
  · rw [hZ.bound_eq]
    exact (mul_le_mul_of_nonneg_left hrV.2 hνb).trans hsB'

end CoreLean.WilsonLoop
