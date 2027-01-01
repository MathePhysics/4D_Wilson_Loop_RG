module

public import CoreLean.WilsonLoop.Core.CollarFlowBase

/-!
# The flow at the bonds outside the first domain

At a bond of `Y'` with no end in `Ω'₁` the layer is the lattice itself, and the value of the minimiser is that of the
data: `W₁(c) = e^{iE(c)} e^{ia₀𝒜(c)} W₀(c)`, if the transformation is trivial at the two ends.  In particular the form of
the flow is `𝒜` there, if `E(c) = 0`.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.exists_flowConfig_eq_outside`.

## References

* Core `lem:collar-flow`(i), the last clause before the base.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.LocalisedSetting

open Blocks Lattices SequenceAverages SequenceIndex

/-- **The configuration at the bonds of `Y'` with no end in `Ω'₁`** (Core, `lem:collar-flow`(i)). -/
theorem exists_flowConfig_eq_outside {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L)
    {K : MinimiserConstants G r L} (hK : K.IsMinimalOrbit hr hG) {ν : FlowNumbers} (hν₀ : ν.a₀v = K.a₀v)
    (hν₁ : ν.a₁v = K.a₁v) (hνr : 0 < ν.radius) (hνb : 0 ≤ ν.bound) :
    ∃ ϑ : ℝ, 0 < ϑ ∧
      ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R]
        [NeZero R'] (𝔖 : LocalisedSetting he R he' R'), S.L = L → 27 ≤ R' →
        L * K.R₂ * K.M₁ ≤ S.L ^ e' →
        ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k}, 𝔖.IsSupport K.eM₁ heM₁ K.R₂ →
        ∀ {t : ℝ}, 0 ≤ t → t ≤ ϑ → ∀ {U : SupportField G 𝔖.X}, IsReferenceField 𝔖 hG t U →
        ∀ {Z : MinimiserCentre G S}, 𝔖.IsReferenceCentre hr hG ν U Z →
        ∀ {τ₀ ϑ' : ℝ} {I : FlowArgument N S}, 0 ≤ ϑ' → ϑ' ≤ ϑ → 𝔖.IsFlowArgument hG ν ϑ' U Z τ₀ I →
        ∀ {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {b : Fin 4 × Site S.size}, b ∈ bondsIn 𝔖.Y →
          b.2 ∉ 𝔖.D'.Ω 1 → b.2 + unit _ b.1 ∉ 𝔖.D'.Ω 1 → g b.2 = 1 → g (b.2 + unit _ b.1) = 1 →
          𝔖.flowConfig hG Z I ((1 : ℝ) : ℂ) g b.1 b.2 =
            expU (Complex.I • I.exponent 0 b.1 (b.2.cast S.cellNum_zero.symm)) *
              expMul (S.spacing 0 : ℂ) I.move I.config b.1 b.2 := by
  obtain ⟨cM, KM, hcM, hKM, hdat⟩ := exists_isMoveOn_dataAt (N := N) hr hG L
  obtain ⟨ϑ₄, hϑ₄, hav⟩ :=
    exists_complexAverages_minimiserAt_of_reference (N := N) hr hG hL hK hν₀ hν₁ hνr hνb
  have hKM₀ : 0 < KM := zero_lt_one.trans_le hKM
  refine ⟨min cM (ϑ₄ / KM), by positivity, ?_⟩
  intro S e e' he he' R R' _ _ 𝔖 hSL hR' hsize heM₁ hsupp t ht htϑ U hU Z hZ τ₀ ϑ' I hϑ' hϑ'ϑ hI g b hb h₁ h₂ hg₁ hg₂
  obtain rfl := hSL
  simp only [le_min_iff] at htϑ hϑ'ϑ
  have hq {z : ℝ} (hz : z ≤ ϑ₄ / KM) : KM * z ≤ ϑ₄ := by rwa [← le_div_iff₀' hKM₀]
  have ht₄ : t ≤ ϑ₄ := (le_mul_of_one_le_left ht hKM).trans (hq htϑ.2)
  have hMc : K.R₂ * K.M₁ ≤ S.L ^ e' :=
    (Nat.mul_le_mul_right K.M₁ (Nat.le_mul_of_pos_left K.R₂ S.L_pos)).trans hsize
  have hfit : K.Fits 𝔖.D' :=
    { L_eq := rfl
      eM₁_le := K.eM₁_le_of_mul_le hMc
      R₂_mul_le := hMc.trans (Nat.le_mul_of_pos_left _ (by omega))
      ten_mul_lt := K.ten_mul_lt_of_mul_le hMc he' }
  have hmT : 2 ≤ S.mT := K.two_le_eM₁.trans (hfit.eM₁_le.trans he')
  have H := hK.minimiserHyp hfit hsupp.toSupport
  have hsn : ‖((1 : ℝ) : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg zero_le_one]
  have hone : I.dataAt ((1 : ℝ) : ℂ) = I.data := by rw [Complex.ofReal_one]; exact I.dataAt_one
  have hdatI := hdat (S := S) rfl hmT 𝔖 (ν := ν) H.two_mul_L_le H.hasCollar hU ht htϑ.1 hZ (q := ϑ') hϑ'
    hϑ'ϑ.1 hI.isFlowBase.isBaseRep hI.le hI.isFlowSource (s := ((1 : ℝ) : ℂ)) (mul_le_of_le_one_left hϑ' hsn)
  have havM := hav 𝔖 hmT hfit hsupp (regularFields_mono ht₄ hU.mem_regularFields) hZ
    fun i hi ↦ (hdatI.2 i hi).mono subset_rfl (hq hϑ'ϑ.2)
  have hl : (b.1, b.2.cast S.cellNum_zero.symm) ∈ 𝔖.D'.layerBonds 0 (Nat.zero_le _) :=
    DomainSeq.mem_layerBonds_zero_cast_iff.2 ⟨h₁, h₂⟩
  have hbY : (b.1, b.2.cast S.cellNum_zero.symm) ∈ S.bondsWithin 0 (Nat.zero_le _) 𝔖.Y :=
    Scales.mem_bondsWithin.2 ⟨(S.centre_cells_zero_cast b.2).symm ▸ (mem_bondsIn.1 hb).1,
      (S.centre_cells_zero_cast_add_unit b.2 b.1).symm ▸ (mem_bondsIn.1 hb).2⟩
  have h₃ := havM 0 (Nat.zero_le _) _ hl hbY
  rw [complexAverages_zero_cast, hone, FlowArgument.data, complexAverages_zero_cast] at h₃
  have h₄ : 𝔖.flowConfig hG Z I ((1 : ℝ) : ℂ) g b.1 b.2 =
      ((𝔖.D'.minimiserAt hG 𝔖.Y Z (I.dataAt ((1 : ℝ) : ℂ))).gauge g) b.1 b.2 := ite_eq_left hb
  rw [h₄, Config.gauge, hg₁, hg₂, inv_one, one_mul, mul_one, hone, h₃]

end CoreLean.WilsonLoop.LocalisedSetting

end

end
