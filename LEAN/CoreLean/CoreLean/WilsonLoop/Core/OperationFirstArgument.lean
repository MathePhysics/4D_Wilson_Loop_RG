module

public import CoreLean.WilsonLoop.Core.ChainFirstConfig
public import CoreLean.WilsonLoop.Core.OperationPairForms
public import CoreLean.WilsonLoop.Core.OperationPairMove

/-!
# The hypotheses of the first configuration at the argument of an operation

Core, `prop:first-configuration`, `eq:first-smallness`, `prop:membership-operation`: a member of the family of an argument, with the base of its root, the move `𝔄` over this base, and a boundary field `𝐇₃` which satisfies `eq:boundary-field-condition`, has the hypotheses of the first configuration.

## Main statements

* `OperationSetting.isSourceBound`: **the sources of the first link are at most `2c_∂ρ_{0,n}`**.
* `OperationSetting.IsArgumentFamily.unitNorm_base_le`: the form of the base at the sites next to the domain.
* `OperationSetting.IsArgumentFamily.isFirstArgument`: **the hypotheses of the first configuration**.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.OperationSetting

open RetainedVariational Transports Lattices SeqDom SequenceAverages PairConcrete RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}

/-- The profile of the layers is at most `ρ_{0,n}`, if the radii increase with the layer. -/
theorem layerProfile_le (S : OperationSetting G K T f c ϖ a C n) (hmono : ∀ i ≤ n, S.Φ.ρ.ρ₀ i ≤ S.Φ.ρ.ρ₀ n) (x : Site C.size) : S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ x ≤ S.Φ.ρ.ρ₀ n := by
  have hv : S.Φ.ρ.IsValid N S.Φ.D₀.toSeqDom.L := S.hΦ.valid
  have hsc : (S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x ≤ n := (S.A.h𝒳.chainNewSeq S.A.hL).sc_le_of_notMem (by simp [Label.AreSmallOld.chainNewSeq_Ω_succ (h𝒳 := S.A.h𝒳) (hL := S.A.hL)])
  exact (mul_le_of_le_one_left (hv.ρ₀_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))).trans (hmono _ hsc)

/-- **The sources of the first link** (Core, `eq:first-smallness`): if the move `𝔄`, and the field `𝐇₃` near the boundary of `Y₃`, have the profile of the layers with the constant `c_∂`, then `n_𝔄(x) + n^∂_{𝐇₃}(x) ≤ 2c_∂ρ_{0,n}`. -/
theorem isSourceBound (S : OperationSetting G K T f c ϖ a C n) (hmono : ∀ i ≤ n, S.Φ.ρ.ρ₀ i ≤ S.Φ.ρ.ρ₀ n) {Y : Finset (C.pi n S.t.1.label.ord_le).Idx} {Z : S.t.1.label.ChainCentre G} {𝔄 H : Form1 N C.size}
    (h𝔄 : ∀ x ∈ (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites Y)).plusSites,
      unitNorm ((SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites Y)).X Z.base).extend 1).toConfig 𝔄 ((S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites Y)).D.spacingAt x) x ≤
        K.cb * S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ x)
    (hH : ∀ x ∈ (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites Y)).plusSites, x ∈ siteNbhd ((C.pi n S.t.1.label.ord_le).unionSites Y)ᶜ (7 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ n)) →
      unitNorm ((SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites Y)).X Z.base).extend 1).toConfig H ((S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites Y)).D.spacingAt x) x +
        (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites Y)).unitHolder K.ν.βd ((SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites Y)).X Z.base).extend 1).toConfig H x ≤
          K.cb * S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ x) :
    S.A.h𝒳.IsSourceBound S.A.hL S.A.𝔫 K.ν Y Z 𝔄 H (2 * (K.cb * S.Φ.ρ.ρ₀ n)) := fun x _ ↦ by
  have hv : S.Φ.ρ.IsValid N S.Φ.D₀.toSeqDom.L := S.hΦ.valid
  have hb : 0 ≤ K.cb * S.Φ.ρ.ρ₀ n := mul_nonneg K.hcb.le (hv.ρ₀_nonneg n)
  have hp (w : Site C.size) : K.cb * S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ w ≤ K.cb * S.Φ.ρ.ρ₀ n := mul_le_mul_of_nonneg_left (S.layerProfile_le hmono w) K.hcb.le
  have he (w : Site C.size) : Real.exp (-K.ν.rate * (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites Y)).D'.siteDist x w) ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 K.hν.2.2.1) (DomainSeq.siteDist_nonneg _ x w))
  rw [two_mul]
  refine add_le_add ((LocalisedSetting.weightedUnitNorm_le_iff hb).2 fun w hw ↦ ?_) ((LocalisedSetting.unitNormOn_le_iff hb).2 fun w hw ↦ ?_)
  · exact (mul_le_of_le_one_left (unitNorm_nonneg (C.toScales.spacing_pos _).le) (he w)).trans ((h𝔄 w hw).trans (hp w))
  · obtain ⟨hw₁, hw₂⟩ := mem_inter.1 hw
    have h₁ := hH w hw₁ (siteNbhd_mono subset_rfl (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))) hw₂)
    have h₂ : 0 ≤ (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites Y)).unitHolder K.ν.βd ((SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites Y)).X Z.base).extend 1).toConfig H w := LocalisedSetting.unitHolder_nonneg
    exact (mul_le_of_le_one_left (unitNorm_nonneg (C.toScales.spacing_pos _).le) (he w)).trans ((le_add_of_nonneg_right h₂).trans (h₁.trans (hp w)))

namespace IsArgumentFamily

variable {S : OperationSetting G K T f c ϖ a C n} {Cb : ℝ} {𝒟 : Set S.t.1.label.ChainDomains} {Yp : Finset (C.pi n S.t.1.label.ord_le).Idx} {fc : Finset (C.pi n S.t.1.label.ord_le).Idx → Label.ComponentFields C n (S.op n).toOperationParams G}
  {p : PairData S.Φ.D₀.toSeqDom N} {Pz : ℂ → PairData S.Φ.D₀.toSeqDom N} {Fz : ℂ → BaseForms N S.Φ.D₀.toSeqDom}

/-- **The form of the base at the sites next to the domain of the first link** (Core, `def:chain-base`(iii)): `N(𝐒₀; x) ≤ 3ρ_{1,n}`, if the radii increase with the layer. -/
theorem unitNorm_base_le (hA : S.IsArgumentFamily Cb 𝒟 Yp fc p Pz Fz) (hR : 8 ≤ C.R n) (hmono : ∀ i ≤ n, S.Φ.ρ.ρ₁ i ≤ S.Φ.ρ.ρ₁ n) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) {D : S.t.1.label.ChainDomains} (hD : D ∈ 𝒟) {form₀ : Form1 N C.size}
    (h₀ : form₀ = Form1.cast S.Φ.D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ fineSet S.Φ.D₀.toSeqDom (Pz (y * Complex.I)).X) (Fz (y * Complex.I)).base)) :
    ∀ x ∈ (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).plusSites,
      unitNorm ((SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).X (S.A.centre.chainOf S.ξ.treated fc).base).extend 1).toConfig form₀
        ((S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).D.spacingAt x) x ≤ 3 * S.Φ.ρ.ρ₁ n := fun x hx ↦ by
  obtain ⟨-, -, -, hY₄, -, -, -⟩ := (S.isPieceGeometry hR).outerStageDomains (D := D) (hA.stage D hD).1
  rw [(hA.stage D hD).2] at hY₄
  obtain ⟨h₁, h₂, -, -⟩ := hA.forms hy rfl h₀ rfl
  have hsc (w : Site C.size) : (S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc w ≤ n := (S.A.h𝒳.chainNewSeq S.A.hL).sc_le_of_notMem (by simp [Label.AreSmallOld.chainNewSeq_Ω_succ (h𝒳 := S.A.h𝒳) (hL := S.A.hL)])
  exact S.A.h𝒳.unitNorm_le_of_layers S.A.hL S.A.𝔫.toBoundaryParams hY₄ (U := (S.A.centre.chainOf S.ξ.treated fc).base) (c := form₀) (q := fun _ ↦ S.Φ.ρ.ρ₁ n)
    (fun μ w ↦ (mul_le_mul_of_nonneg_right (C.toScales.spacing_monotone (Nat.zero_le _)) (norm_nonneg _)).trans ((h₁ μ w).2.trans (hmono _ (hsc w)))) (fun μ w ↦ (h₁ μ w).2.trans (hmono _ (hsc w))) (fun μ ν w _ hw ↦ (h₂ μ ν w hw).trans (hmono _ (hsc w))) hx

/-- **The hypotheses of the first configuration at a member of the family** (Core, `prop:first-configuration`, `prop:membership-operation`): let `W₀ = e^{ia₀𝐒₀}U` be the base of a pair of the family, which is a base for the flow with the constant `τ₀`, let `𝔄` be the move of the pair over `W₀` and `A'` its form over `U`, and let the field `𝐇₃`
have values in `𝔤^c`, at most `h/a₀` on every bond, and satisfy `eq:boundary-field-condition`. If `t + τ₀ + 2c_∂ρ_{0,n} + 32000B₈M⁷ε ≤ ϑ₁` with `ε = C_bρ_{1,n}`, and `ρ_{1,n} + c_∂ρ_{0,n} + h ≤ ϑ₁`, then the pair has the hypotheses with these constants. -/
theorem isFirstArgument (hA : S.IsArgumentFamily Cb 𝒟 Yp fc p Pz Fz) (hR : 8 ≤ C.R n) (hc : 0 ≤ c) (hc' : 12 * c ≤ K.cb) (hsm : 4 * (c * S.Φ.ρ.ρ₀ n) ≤ 1 / 4) (hmono₀ : ∀ i ≤ n, S.Φ.ρ.ρ₀ i ≤ S.Φ.ρ.ρ₀ n) (hmono₁ : ∀ i ≤ n, S.Φ.ρ.ρ₁ i ≤ S.Φ.ρ.ρ₁ n)
    {C₃ ε : ℝ} (hC₃ : 0 ≤ C₃) (hCb₃ : 2 * C₃ ≤ Cb) (hCα : 2 * K.Cα ≤ Cb) (hε : ε = Cb * S.Φ.ρ.ρ₁ n) (hreg : S.Φ.ρ.ρ₀ n ≤ regAvgSmallConst G B.r B.L) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) {D : S.t.1.label.ChainDomains} (hD : D ∈ 𝒟)
    {W₀ : Config N C.size} {form₀ 𝔄 A' : Form1 N C.size} {g₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h₀ : form₀ = Form1.cast S.Φ.D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ fineSet S.Φ.D₀.toSeqDom (Pz (y * Complex.I)).X) (Fz (y * Complex.I)).base)) (hW : W₀ = expMul (C.spacing 0 : ℂ) form₀ (S.A.centre.chainOf S.ξ.treated fc).base.toConfig)
    (h𝔄 : 𝔄 = logForm (S := C.toScales) W₀ ((Pz (y * Complex.I)).Ub.cast S.Φ.D₀.size_eq_N0.symm)) (hA' : A' = Form1.cast S.Φ.D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ fineSet S.Φ.D₀.toSeqDom (Pz (y * Complex.I)).X) (Fz (y * Complex.I)).A))
    {Zr : MinimiserCentre G C.toScales} {t τ₀ h ϑ₁ : ℝ} (hτ₀ : 0 ≤ τ₀)
    (hB : (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).IsFlowBase S.A.𝔫.cubeTest.hG K.ν
      (SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).X (S.A.centre.chainOf S.ξ.treated fc).base) Zr τ₀ ⟨W₀, form₀, g₀⟩)
    {A : S.t.1.label.ChainArguments N} (hconf : A.config = (Pz (y * Complex.I)).Ub.cast S.Φ.D₀.size_eq_N0.symm)
    (hbox : ∀ X ∈ S.ξ.treated, X ⊆ D.Y₃ → ∀ b ∈ S.t.1.label.treatedBoxBonds (S.op n) X, A.boxField b.1 b.2 = S.t.1.label.boxPairBackgroundAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages A.config n) b.1 b.2)
    (hH : ∀ μ x, A.form₃ μ x ∈ G.lieC ∧ C.spacing 0 * ‖A.form₃ μ x‖ ≤ h)
    (hH' : ∀ x ∈ (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).plusSites, x ∈ siteNbhd ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)ᶜ (7 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ n)) →
      unitNorm ((SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).X (S.A.centre.chainOf S.ξ.treated fc).base).extend 1).toConfig A.form₃
          ((S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).D.spacingAt x) x +
        (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).unitHolder K.ν.βd
          ((SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).X (S.A.centre.chainOf S.ξ.treated fc).base).extend 1).toConfig A.form₃ x ≤ K.cb * S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ x)
    (hϑ : t + τ₀ + 2 * (K.cb * S.Φ.ρ.ρ₀ n) + 32000 * K.B₈ * (C.M : ℝ) ^ 7 * ε ≤ ϑ₁) (hϑ' : S.Φ.ρ.ρ₁ n + K.cb * S.Φ.ρ.ρ₀ n + h ≤ ϑ₁) :
    S.A.h𝒳.IsFirstArgument S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₃ S.A.centre.box Zr (S.A.centre.chainOf S.ξ.treated fc) B.hr K.c₉ K.B₈ (B.Kd.trivialRadius B.Kₘ.a₁v) B.Kd.B₆ C₃ t τ₀ ε ϑ₁ ⟨W₀, form₀, g₀⟩ 𝔄 A' A := by
  have hv : S.Φ.ρ.IsValid N S.Φ.D₀.toSeqDom.L := S.hΦ.valid
  have hsc (x : Site C.size) : (S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x ≤ n := (S.A.h𝒳.chainNewSeq S.A.hL).sc_le_of_notMem (by simp [Label.AreSmallOld.chainNewSeq_Ω_succ (h𝒳 := S.A.h𝒳) (hL := S.A.hL)])
  obtain ⟨-, -, -, hY₄, -, -, -⟩ := (S.isPieceGeometry hR).outerStageDomains (D := D) (hA.stage D hD).1
  have hYY : D.Y₃ ⊆ Yp := fun d hd ↦ by
    rw [(hA.stage D hD).2] at hY₄
    have hc₁ : (C.pi n S.t.1.label.ord_le).centre d ∈ (C.pi n S.t.1.label.ord_le).unionSites D.Y₃ := CubeGrid.mem_unionSites.2 (by rwa [CubeGrid.cubeOf_centre])
    have hc₂ := CubeGrid.mem_unionSites.1 (hY₄ (CubeGrid.subset_enlargeSites _ 1 _ hc₁))
    rwa [CubeGrid.cubeOf_centre] at hc₂
  obtain ⟨hf₁, -, hf₃, hf₄⟩ := hA.forms hy rfl h₀ hA'
  obtain ⟨hm₁, hm₂, -, hm₄⟩ := hA.move hR hc hc' hsm hy hD (W₀ := W₀) (𝔄₀ := 𝔄) (by rw [hW, h₀]) h𝔄
  have hp (x : Site C.size) : K.cb * S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ x ≤ K.cb * S.Φ.ρ.ρ₀ n := mul_le_mul_of_nonneg_left (S.layerProfile_le hmono₀ x) K.hcb.le
  exact {
    nonneg := hτ₀
    isFlowBase := hB
    fluctuation_mem := fun b _ ↦ (hm₂ b).1
    form_mem := fun b _ ↦ (hH b.1 b.2).1
    move_mem := fun b _ ↦ (hf₃ b.1 b.2).1
    config_eq := hconf.trans hm₁
    config_eq_move := fun b _ ↦ by rw [hconf, hf₄]
    isBoxArgument := (hA.isBoxArgument hy hC₃ hCb₃ hCα hε hreg hYY hA').1
    boxField_eq := hbox
    exists_le := ⟨2 * (K.cb * S.Φ.ρ.ρ₀ n), mul_nonneg zero_le_two (mul_nonneg K.hcb.le (hv.ρ₀_nonneg n)), S.isSourceBound hmono₀ hm₄ hH', hϑ⟩
    norm_le := fun b _ ↦ by
      have h₁ : C.spacing 0 * ‖form₀ b.1 b.2‖ ≤ S.Φ.ρ.ρ₁ n := (mul_le_mul_of_nonneg_right (C.toScales.spacing_monotone (Nat.zero_le _)) (norm_nonneg _)).trans ((hf₁ b.1 b.2).2.trans (hmono₁ _ (hsc b.2)))
      have h₂ := (hm₂ b).2.1.trans (hp b.2)
      have h₃ := (hH b.1 b.2).2
      dsimp only
      rw [mul_add, mul_add]
      linarith only [h₁, h₂, h₃, hϑ'] }

end IsArgumentFamily

end CoreLean.WilsonLoop.OperationSetting

end
