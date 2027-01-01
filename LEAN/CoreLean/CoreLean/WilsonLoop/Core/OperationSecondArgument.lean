module

public import CoreLean.WilsonLoop.Core.BodyFirstConfigReal
public import CoreLean.WilsonLoop.Core.ChainSecondConfig
public import CoreLean.WilsonLoop.Core.OperationFirstArgument

/-!
# The hypotheses of the second configuration at the argument of an operation

Core, `prop:second-configuration`, `eq:second-smallness`, `prop:membership-operation`: a member of the family of an argument, with the base of its root, the move `𝔄` over this base, the two boundary fields `𝐇₃` and `𝐇₂`, which satisfy `eq:boundary-field-condition`, and the reference data of the boxes at its configuration.

## Main statements

* `OperationSetting.IsArgumentFamily.isSecondArgument`: **the hypotheses of the second configuration**.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.OperationSetting.IsArgumentFamily

open RetainedVariational Transports Lattices SeqDom SequenceAverages PairConcrete RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}
  {S : OperationSetting G K T f c ϖ a C n} {Cb : ℝ} {𝒟 : Set S.t.1.label.ChainDomains} {Yp : Finset (C.pi n S.t.1.label.ord_le).Idx} {fc : Finset (C.pi n S.t.1.label.ord_le).Idx → Label.ComponentFields C n (S.op n).toOperationParams G}
  {p : PairData S.Φ.D₀.toSeqDom N} {Pz : ℂ → PairData S.Φ.D₀.toSeqDom N} {Fz : ℂ → BaseForms N S.Φ.D₀.toSeqDom}

/-- **The hypotheses of the second configuration** (Core, `prop:second-configuration`, `eq:second-smallness`) at a member of the family of an argument: the configuration `W₀` of the base of the root is a base for the second link, the move `𝔄` has the profile of the layers, the boundary fields have it near the boundaries
of their domains and are at most `h` and `h'` on every bond, and the reference data are those of the boxes at the configuration of the member. Then the sum of `eq:second-smallness` is at most `t + τ₀ + t_Λ + 3c_∂ρ_{0,n} + ϑ + e₃`. -/
theorem isSecondArgument (hA : S.IsArgumentFamily Cb 𝒟 Yp fc p Pz Fz) (hR : 8 ≤ C.R n) (hc : 0 ≤ c) (hc' : 12 * c ≤ K.cb) (hsm : 4 * (c * S.Φ.ρ.ρ₀ n) ≤ 1 / 4) (hmono₀ : ∀ i ≤ n, S.Φ.ρ.ρ₀ i ≤ S.Φ.ρ.ρ₀ n) (hmono₁ : ∀ i ≤ n, S.Φ.ρ.ρ₁ i ≤ S.Φ.ρ.ρ₁ n)
    {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) {D : S.t.1.label.ChainDomains} (hD : D ∈ 𝒟) {W₀ : Config N C.size} {form₀ 𝔄 : Form1 N C.size} {g₀ g₂ k₃ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h₀ : form₀ = Form1.cast S.Φ.D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ fineSet S.Φ.D₀.toSeqDom (Pz (y * Complex.I)).X) (Fz (y * Complex.I)).base)) (hW : W₀ = expMul (C.spacing 0 : ℂ) form₀ (S.A.centre.chainOf S.ξ.treated fc).base.toConfig)
    (h𝔄 : 𝔄 = logForm (S := C.toScales) W₀ ((Pz (y * Complex.I)).Ub.cast S.Φ.D₀.size_eq_N0.symm)) {Zr₂ : MinimiserCentre G C.toScales} {t τ₀ tΛ ϑ e₃ ς h h' : ℝ} (hτ₀ : 3 * S.Φ.ρ.ρ₁ n ≤ τ₀)
    (hB : (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).IsFlowBase S.A.𝔫.cubeTest.hG K.ν (SupportField.restrict (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).X (S.A.centre.chainOf S.ξ.treated fc).base) Zr₂ τ₀ ⟨W₀, form₀, g₂⟩)
    {A : S.t.1.label.ChainArguments N}
    (hV : ∀ X ∈ S.ξ.treated, X ⊆ D.Y₂ → ∀ b ∈ S.t.1.label.treatedBoxBonds (S.op n) X, A.cutReference n b.1 b.2 = S.t.1.label.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages A.config n) n b.1 b.2)
    (hH : ∀ μ x, C.spacing 0 * ‖A.form₃ μ x‖ ≤ h)
    (hH' : ∀ x ∈ (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).plusSites, x ∈ siteNbhd ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)ᶜ (7 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ n)) →
      unitNorm ((SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).X (S.A.centre.chainOf S.ξ.treated fc).base).extend 1).toConfig A.form₃ ((S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).D.spacingAt x) x + (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).unitHolder K.ν.βd ((SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).X (S.A.centre.chainOf S.ξ.treated fc).base).extend 1).toConfig A.form₃ x ≤ K.cb * S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ x)
    (hF : ∀ b ∈ bondsIn (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).X, A.form₂ b.1 b.2 ∈ G.lieC) (hF₀ : ∀ μ x, C.spacing 0 * ‖AdF1 (fun x ↦ (k₃ x)⁻¹) A.form₂ μ x‖ ≤ h')
    (hF' : ∀ x ∈ (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).plusSites, x ∈ siteNbhd ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)ᶜ (7 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ n)) →
      unitNorm ((SupportField.restrict (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).X (S.A.centre.chainOf S.ξ.treated fc).base).extend 1).toConfig (AdF1 (fun x ↦ (k₃ x)⁻¹) A.form₂) ((S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).D.spacingAt x) x + (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).unitHolder K.ν.βd ((SupportField.restrict (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).X (S.A.centre.chainOf S.ξ.treated fc).base).extend 1).toConfig (AdF1 (fun x ↦ (k₃ x)⁻¹) A.form₂) x ≤ K.cb * S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ x)
    (hς : t + τ₀ + tΛ + 3 * (K.cb * S.Φ.ρ.ρ₀ n) + (ϑ + e₃) ≤ ς) (hς' : S.Φ.ρ.ρ₁ n + K.cb * S.Φ.ρ.ρ₀ n + h + h' ≤ ς) :
    S.A.h𝒳.IsSecondArgument S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₃ D.Y₂ S.A.centre.box Zr₂ (S.A.centre.chainOf S.ξ.treated fc) t τ₀ tΛ ϑ e₃ ς ⟨W₀, form₀, g₀⟩ g₂ 𝔄 A k₃ := by
  have hv : S.Φ.ρ.IsValid N S.Φ.D₀.toSeqDom.L := S.hΦ.valid
  have hsc (x : Site C.size) : (S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x ≤ n := (S.A.h𝒳.chainNewSeq S.A.hL).sc_le_of_notMem (by simp [Label.AreSmallOld.chainNewSeq_Ω_succ (h𝒳 := S.A.h𝒳) (hL := S.A.hL)])
  obtain ⟨hf₁, -, -, -⟩ := hA.forms hy rfl h₀ rfl
  obtain ⟨-, hm₂, -, hm₄⟩ := hA.move hR hc hc' hsm hy hD (W₀ := W₀) (𝔄₀ := 𝔄) (by rw [hW, h₀]) h𝔄
  have hb : 0 ≤ K.cb * S.Φ.ρ.ρ₀ n := mul_nonneg K.hcb.le (hv.ρ₀_nonneg n)
  have hp (x : Site C.size) : K.cb * S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ x ≤ K.cb * S.Φ.ρ.ρ₀ n := mul_le_mul_of_nonneg_left (S.layerProfile_le hmono₀ x) K.hcb.le
  have he (x w : Site C.size) : Real.exp (-K.ν.rate * (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).D'.siteDist x w) ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 K.hν.2.2.1) (DomainSeq.siteDist_nonneg _ x w))
  exact {
    isFlowBase := hB
    unitNorm_form_le := fun x hx ↦ (hA.unitNorm_base_le hR hmono₁ hy hD h₀ x hx).trans hτ₀
    form_mem := hF
    cutReference_eq := hV
    exists_le := by
      refine ⟨2 * (K.cb * S.Φ.ρ.ρ₀ n), K.cb * S.Φ.ρ.ρ₀ n, S.isSourceBound hmono₀ hm₄ hH', mul_nonneg zero_le_two hb, hb, fun x _ ↦ (LocalisedSetting.unitNormOn_le_iff hb).2 fun w hw ↦ ?_, by linarith only [hς]⟩
      obtain ⟨hw₁, hw₂⟩ := mem_inter.1 hw
      have h₁ := hF' w hw₁ (siteNbhd_mono subset_rfl (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))) hw₂)
      have h₂ : 0 ≤ (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).unitHolder K.ν.βd ((SupportField.restrict (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).X (S.A.centre.chainOf S.ξ.treated fc).base).extend 1).toConfig (AdF1 (fun x ↦ (k₃ x)⁻¹) A.form₂) w := LocalisedSetting.unitHolder_nonneg
      exact (mul_le_of_le_one_left (unitNorm_nonneg (C.toScales.spacing_pos _).le) (he x w)).trans ((le_add_of_nonneg_right h₂).trans (h₁.trans (hp w)))
    norm_le := fun b _ ↦ by
      have h₁ : C.spacing 0 * ‖form₀ b.1 b.2‖ ≤ S.Φ.ρ.ρ₁ n := (mul_le_mul_of_nonneg_right (C.toScales.spacing_monotone (Nat.zero_le _)) (norm_nonneg _)).trans ((hf₁ b.1 b.2).2.trans (hmono₁ _ (hsc b.2)))
      have h₂ := (hm₂ b).2.1.trans (hp b.2)
      have h₃ := hH b.1 b.2
      have h₄ := hF₀ b.1 b.2
      dsimp only
      rw [mul_add, mul_add, mul_add]
      linarith only [h₁, h₂, h₃, h₄, hς'] }

end CoreLean.WilsonLoop.OperationSetting.IsArgumentFamily

end
