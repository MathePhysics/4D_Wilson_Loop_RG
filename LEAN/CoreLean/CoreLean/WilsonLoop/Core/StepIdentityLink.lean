module

public import CoreLean.LACubeSplit
public import CoreLean.WilsonLoop.Core.OldTermsLink
public import CoreLean.WilsonLoop.Core.StepGeometrySupport
public import CoreLean.WilsonLoop.Core.StepRemainderLink

@[expose] public section

/-!
# The identity of the localised action at a step

Core (`BALABAN_CORE.tex`), the proof of `lem:step-term` with `prop:localised-action`(i): at a step whose support and data satisfy the conditions of
`def:step-setting`, the remainder `𝐏^{(n)}(g_n; A)` of the density together with the differences of the old terms at the two backgrounds is the sum of the
potentials `𝐕(Y; A)`.

* `HistoryTests.BoundaryChangeStep.fieldForm`: the fluctuation `A` as a form of the lattice of the scale `n`.
* `HistoryTests.BoundaryChangeStep.exists_fluctRemainder_add_eq`: the identity; and the old background is the minimal configuration for the moved data in every coordinate
  setting at the field of the step.
* `Label.regularPart_sub_eq`: the difference of the regular parts of the action of a term at two fields which agree on the support.
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace
open Lattices SeqDom SequenceIndex SequenceAverages MultiscaleAverages RetainedUnit RetainedGauge RetainedVariational RelativeAverage WalkFamilies
open RetainedSmallField

namespace HistoryTests.BoundaryChangeStep

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {ℓ : Label C n}
  {hk : n < C.k} {σ : ℓ.StepChoice hk}

omit [NeZero N] in
/-- **The fluctuation `A` as a form of the lattice of the scale `n`** of the sequence of the step. -/
def fieldForm {eM₁ R₂ : ℕ} (S : H.BoundaryChangeStep eM₁ R₂ σ) (A : S.unitBonds → LieSpace S.P.hG) :
    Form1 N (nn (hS (ℓ.stepSeq S.hLR σ.region).toSeqDom) (ℓ.stepSeq S.hLR σ.region).toSeqDom.mT (ℓ.stepSeq S.hLR σ.region).toSeqDom.k n) :=
  Form1.cast ((ℓ.stepSeq S.hLR σ.region).nn_toSeqDom_eq_L_mul_cellNum hk).symm (lieForm S.P.hG S.unitBonds A)

omit [NeZero N] in
theorem fluctForm_eq_smul {eM₁ R₂ : ℕ} (S : H.BoundaryChangeStep eM₁ R₂ σ) (A : S.unitBonds → LieSpace S.P.hG) :
    S.fluctForm A = (S.g : ℂ) • S.fieldForm A := by
  rw [fluctForm, S.lieForm_stepScaledFluct A, fieldForm, map_smul]
  funext μ z
  obtain ⟨z, rfl⟩ := Site.cast_surjective ((ℓ.stepSeq S.hLR σ.region).nn_toSeqDom_eq_L_mul_cellNum hk).symm z
  rw [Pi.smul_apply, Pi.smul_apply, Form1.cast_apply_cast, Form1.cast_apply_cast]
  exact (Complex.coe_smul _ _).symm

omit [NeZero N] in
/-- The form of the fluctuation has its values in `𝔤`. -/
theorem fieldForm_mem_lie {eM₁ R₂ : ℕ} (S : H.BoundaryChangeStep eM₁ R₂ σ) (A : S.unitBonds → LieSpace S.P.hG) (μ : Fin 4)
    (z : Site (nn (hS (ℓ.stepSeq S.hLR σ.region).toSeqDom) (ℓ.stepSeq S.hLR σ.region).toSeqDom.mT (ℓ.stepSeq S.hLR σ.region).toSeqDom.k n)) :
    S.fieldForm A μ z ∈ G.lie := by
  obtain ⟨z, rfl⟩ := Site.cast_surjective ((ℓ.stepSeq S.hLR σ.region).nn_toSeqDom_eq_L_mul_cellNum hk).symm z
  rw [fieldForm, Form1.cast_apply_cast]
  exact lieForm_apply_mem A _ _

/-- The form of the fluctuation vanishes off the bonds `𝖻^*(𝒪)`. -/
theorem fieldForm_of_notMem {eM₁ R₂ : ℕ} (S : H.BoundaryChangeStep eM₁ R₂ σ) (A : S.unitBonds → LieSpace S.P.hG) {μ : Fin 4}
    {z : Site (nn (hS (ℓ.stepSeq S.hLR σ.region).toSeqDom) (ℓ.stepSeq S.hLR σ.region).toSeqDom.mT (ℓ.stepSeq S.hLR σ.region).toSeqDom.k n)}
    (hb : (μ, z) ∉ bStarO (ℓ.stepSeq S.hLR σ.region).toSeqDom n) : S.fieldForm A μ z = 0 := by
  refine ActStep.formOf_of_notMem (S := (ℓ.stepSeq S.hLR σ.region).toSeqDom) ((ℓ.stepSeq S.hLR σ.region).nn_toSeqDom_eq_L_mul_cellNum hk) A (b := (μ, z))
    fun hb' ↦ hb ?_
  rw [← (ℓ.stepSeq S.hLR σ.region).bondsOf_unitStarBonds hk, Label.stepSeq_Ω_succ]
  exact hb'

/-- **The identity (i) of `prop:localised-action` at a step** (Core, the proof of `lem:step-term`). -/
theorem exists_fluctRemainder_add_eq {r : ℝ} {L : ℕ} (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} {K : MinimiserConstants G r L}
      {eMc : ℕ} (S : H.BoundaryChangeStep K.eM₁ K.R₂ σ) (_ : H.MinimiserSetting K hr hG eMc) (_ : H.cubeTest.r = r) {ε a₈ : ℝ}
      (_ : H.newDataConstant ε ≤ H.cubeTest.a₁v) (_ : S.IsCoordinateStep ε a₈) (_ : H.𝔱 = TransportRule.mean C.toScales H.cubeTest.hr H.cubeTest.hG)
      {R₀ : SeqDom} {P₀ : DerivedConstants S.P.hG R₀.L} {ν : SettingNumbers} {κ mm B₃ εBF cloc ε₁ : ℝ} {ΩD : Set (Tor (ellT (ℓ.step σ S.hLR).toDomainSeq.toSeqDom.L (ℓ.step σ S.hLR).toDomainSeq.toSeqDom.mT))} (_ : ΩD = S.ΩD)
      (hst : S.W.IsStepSupport H.cubeTest.hr S.P.hG H.cubeTest.a₀v H.cubeTest.a₁v B₃ εBF cloc (Data.afterStep H.cubeTest.hr n hk S.V S.Vn) ε₁ n ν.mc ν.mw ν.RW
        ΩD) (hL : C.L = R₀.L) (Q : PairSetting S.P.hG (ℓ.step σ S.hLR).toDomainSeq.toSeqDom) (hQ : Q.HasNumbers P₀ ν κ)
      (OD : OldTermData (ℓ.step σ S.hLR).toDomainSeq.toSeqDom n) (hNt : IsLeast {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ mm} OD.Nt)
      {ρ₀ : RefNumbers} {α₀ α₁ E₀ : ℝ} (𝒞 : StepCouplings ρ₀ (hst.toStepGeometry hL Q hQ OD hNt) α₀ α₁ E₀) (_ : 𝒞.g = S.g) {a₈' εf : ℝ}
      {Wp : Set (hst.toStepGeometry hL Q hQ OD hNt).Tr → Potential (hst.toStepGeometry hL Q hQ OD hNt)}
      (_ : IdentityAt (hst.toStepGeometry hL Q hQ OD hNt) 𝒞 (avgHoloRadius H.cubeTest.r C.L) a₈' εf Wp)
      (_ : n ≠ 0 → S.W.sites = ℓ.supportPlus) (A : S.unitBonds → LieSpace S.P.hG)
      (_ : IsMinimal H.cubeTest.hr ℓ.toDomainSeq S.W.sites H.cubeTest.hG H.cubeTest.a₀v (S.fieldData A) (SupportField.restrict S.W.sites (S.oldBackground A)))
      (_ : ∀ τ : CoordSetting G (r0 (hS (ℓ.step σ S.hLR).toDomainSeq.toSeqDom) (avgHoloRadius H.cubeTest.r C.L)) (hS (ℓ.step σ S.hLR).toDomainSeq.toSeqDom)
          (ℓ.step σ S.hLR).toDomainSeq.toSeqDom.mT (ℓ.step σ S.hLR).toDomainSeq.toSeqDom.k n,
        τ.Vref = averaged (ℓ.step σ S.hLR).toDomainSeq.toSeqDom (S.supportBackground.toConfig.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0) n → τ.IsReal →
        (∀ c, c ∈ τ.cset ↔ c ∈ cO (ℓ.step σ S.hLR).toDomainSeq.toSeqDom n) → (∀ b, b ∈ τ.bset ↔ b ∈ bO (ℓ.step σ S.hLR).toDomainSeq.toSeqDom n) →
        (RetainedUnit.unitForm S.P.hG (ℓ.step σ S.hLR).toDomainSeq.toSeqDom n ΩD
          (S.supportBackground.toConfig.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0)
          (current (PairConcrete.aC (oldSeq (ℓ.step σ S.hLR).toDomainSeq.toSeqDom n)) S.P.hG
            (S.supportBackground.toConfig.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0)) τ (τ.Cmap (S.fluctForm A))).im = 0)
      (_ : ‖lieForm H.cubeTest.hG _ (H.stepScaledFluct ℓ S.hLR σ.region S.g A)‖ ≤ a₈) (_ : S.g * ‖S.fieldForm A‖ < εf) {b : ℝ}
      (_ : ‖S.moveField A‖ ≤ b) (_ : b < ρ)
      (_ : Real.sqrt N * (6 * (((C.L - 1) / 2 : ℕ) : ℝ) ^ 2 * (2 * (B₃ * ε₁) + 8 * b)) ≤ GaugeGroup.meanRadiusOf H.cubeTest.r),
      S.fluctRemainder A + ∑ᶠ (t : OldTerm (ℓ.step σ S.hLR).toDomainSeq.toSeqDom) (_ : t.Mem OD),
          (t.value S.P.hG OD (fun j => (𝒞.T j).E) 𝒞.β ((S.oldBackground A).toConfig.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0) -
            t.value S.P.hG OD (fun j => (𝒞.T j).E) 𝒞.β (S.supportBackground.toConfig.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0)) =
        ∑ᶠ (Y : Set (hst.toStepGeometry hL Q hQ OD hNt).Tr) (_ : (hst.toStepGeometry hL Q hQ OD hNt).YMeets Y), (Wp Y).V (S.fieldForm A) ∧
      (hst.toStepGeometry hL Q hQ OD hNt).IsRealField 𝒞.g εf (S.fieldForm A) ∧
      ∀ τ : CoordSetting G (r0 (hS (ℓ.step σ S.hLR).toDomainSeq.toSeqDom) (avgHoloRadius H.cubeTest.r C.L)) (hS (ℓ.step σ S.hLR).toDomainSeq.toSeqDom)
          (ℓ.step σ S.hLR).toDomainSeq.toSeqDom.mT (ℓ.step σ S.hLR).toDomainSeq.toSeqDom.k n,
        τ.Vref = (hst.toStepGeometry hL Q hQ OD hNt).D.Vn n → (∀ c, c ∈ τ.cset ↔ c ∈ cO (ℓ.step σ S.hLR).toDomainSeq.toSeqDom n) →
        (∀ b, b ∈ τ.bset ↔ b ∈ bO (ℓ.step σ S.hLR).toDomainSeq.toSeqDom n) →
        SupportedMinimalField (oldSeq (hst.toStepGeometry hL Q hQ OD hNt).S n) S.P.hG (hst.toStepGeometry hL Q hQ OD hNt).W H.cubeTest.a₀v
          (movedData (hst.toStepGeometry hL Q hQ OD hNt).S n (hst.toStepGeometry hL Q hQ OD hNt).D.U (Bprime τ ((𝒞.g : ℂ) • S.fieldForm A)))
          (restrictSupport (oldSeq (hst.toStepGeometry hL Q hQ OD hNt).S n) (hst.toStepGeometry hL Q hQ OD hNt).W
            ((S.oldBackground A).toConfig.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0)) := by
  obtain ⟨ρ, hρ, hJ⟩ := exists_log_jacobianRatio_eq (N := N) (G := G) hr hG
  refine ⟨min ρ 1, lt_min hρ one_pos, ?_⟩
  intro C H n ℓ hk σ K eMc S hms hrr ε a₈ hε hp h𝔱 R₀ P₀ ν κ mm B₃ εBF cloc ε₁ ΩD hΩD hst hL Q hQ OD hNt ρ₀ α₀ α₁ E₀ 𝒞 hg a₈' εf Wp hI hW A hX him hA hAf b hb hbρ
    hρb
  subst hΩD
  obtain ⟨m₁, hm, τ, α, a₄, B_H, C₆, d, hV, hcs, hbs, hre, -, h₂, h₃⟩ := hI
  have hB0 : 0 ≤ B₃ * ε₁ := mul_nonneg (zero_le_one.trans hst.one_le_B₃) hst.nonneg
  obtain ⟨hmin, hax, hregX⟩ := DomainSeq.Support.axialMinimiser_facts H.cubeTest.hr S.P.hG hst.two_le_R₂ hst.two_mul_L_le hst.minimalOrbit hst.isRegularData
    hst.nonneg hst.le_a₁v
  have hbgX : SupportField.restrict S.W.sites S.background = axialMinimiser H.cubeTest.hr (ℓ.step σ S.hLR).toDomainSeq S.W.sites H.cubeTest.hG
      (TransportRule.mean C.toScales H.cubeTest.hr H.cubeTest.hG) H.cubeTest.a₀v H.cubeTest.a₁v (Data.afterStep H.cubeTest.hr n hk S.V S.Vn) := by
    rw [background, HistoryTests.stepMinimiser, stepBackgroundField, SupportField.restrict_extend, h𝔱]
  have hU : (hst.toStepGeometry hL Q hQ OD hNt).D.U = S.supportBackground.toConfig.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 := by
    rw [supportBackground, hbgX]
    rfl
  have hUV : SupportField.restrict S.W.sites S.background ∈
      fieldsWithData H.cubeTest.hr (ℓ.step σ S.hLR).toDomainSeq S.W.sites (Data.afterStep H.cubeTest.hr n hk S.V S.Vn) := hbgX ▸ hmin.1.2
  have hreg : SupportField.restrict S.W.sites S.background ∈ regularFields (ℓ.stepSeq S.hLR σ.region) S.W.sites H.cubeTest.hG (B₃ * ε₁) := hbgX ▸ hregX
  have hV' : τ.Vref = averaged (ℓ.stepSeq S.hLR σ.region).toSeqDom (S.supportBackground.toConfig.cast (ℓ.stepSeq S.hLR σ.region).size_eq_N0) n :=
    hV.trans (congrArg (fun U ↦ averaged (ℓ.stepSeq S.hLR σ.region).toSeqDom U n) hU)
  have hsets := S.isUnitFormSetting_backgrounds (τ := τ) hst.two_le_R₂ hB0 hst.B₃_mul_le hreg hcs hV'
  have hLk := S.isCoordinateLink hms hε hp hsets.2 fun b hb ↦ (hbs b).2 hb
  have hfl := S.fluctForm_eq_smul A
  have hbgE : S.background = (axialMinimiser H.cubeTest.hr (ℓ.step σ S.hLR).toDomainSeq S.W.sites H.cubeTest.hG
      (TransportRule.mean C.toScales H.cubeTest.hr H.cubeTest.hG) H.cubeTest.a₀v H.cubeTest.a₁v (Data.afterStep H.cubeTest.hr n hk S.V S.Vn)).extend
        (Data.afterStep H.cubeTest.hr n hk S.V S.Vn).background := by
    rw [background, HistoryTests.stepMinimiser, stepBackgroundField, h𝔱]
  have hax' : (ℓ.stepSeq S.hLR σ.region).IsAxialGauge (TransportRule.mean C.toScales H.cubeTest.hr H.cubeTest.hG) H.cubeTest.hr S.background := hbgE ▸ hax
  have hP : ∀ x ν κ, plaqCorners x ν κ ⊆ (ℓ.stepSeq S.hLR σ.region).Ω (n + 1) →
      (plaqDev S.background (x, ν, κ) : ℝ) ≤ B₃ * ε₁ * (C.spacing 0 / C.spacing n) ^ 2 := fun x ν κ hx ↦ by
    rw [hbgE]
    exact plaqDev_extend_le_of_mem_regularFields (ℓ.stepSeq S.hLR σ.region) H.cubeTest.hG hB0 hregX _ hk.le (subset_inter
      (hx.trans (((ℓ.stepSeq S.hLR σ.region).Ω_anti (Nat.le_add_left 1 n)).trans S.W.Ω_one_subset))
      (hx.trans ((ℓ.stepSeq S.hLR σ.region).Ω_anti (Nat.le_succ n))))
  have hgf := S.gaugeFixing_eq_gaugeFix_Vref A hp hsets.2 hLk hA h𝔱 hax' hB0 hst.B₃_mul_le hP hb (hbρ.le.trans (min_le_right _ _)) hρb
  have hJ' := hJ S hrr hp hLk A hA ((hb.trans_lt hbρ).trans_le (min_le_left _ _))
  have hact := S.action_oldBackground_sub (A := A) hst.two_le_R₂ fun μ x ↦ S.oldBackground_eq_background_of_notMem hW hUV hX.1.2
  have hq := S.coe_gaussForm_eq (τ := τ) hsets.1 hcs (fun b hb ↦ (hbs b).2 hb) A (him τ hV' hre hcs hbs)
  have hA' : (hst.toStepGeometry hL Q hQ OD hNt).IsRealField 𝒞.g εf (S.fieldForm A) :=
    ⟨⟨fun μ x hb ↦ S.fieldForm_of_notMem A hb, fun μ x ↦ G.lie_subset_lieC (S.fieldForm_mem_lie A μ x), by rw [hg]; exact hAf⟩,
      S.fieldForm_mem_lie A⟩
  have hbase := S.supportedMinimalField_oldBackground (A := A) hst.two_le_R₂ hB0 hst.B₃_mul_le hst.a₀v_nonneg hst.a₀v_le hreg hUV hX
  rw [SupportField.toSupported_restrict] at hbase
  have hflC : S.fluctForm A = (𝒞.g : ℂ) • S.fieldForm A := by rw [hg]; exact hfl
  -- the old background is the minimal configuration for the moved data in every setting of the bonds at the field of the step
  have hUn : ∀ τ' : CoordSetting G (r0 (hS (ℓ.step σ S.hLR).toDomainSeq.toSeqDom) (avgHoloRadius H.cubeTest.r C.L)) (hS (ℓ.step σ S.hLR).toDomainSeq.toSeqDom)
      (ℓ.step σ S.hLR).toDomainSeq.toSeqDom.mT (ℓ.step σ S.hLR).toDomainSeq.toSeqDom.k n, τ'.Vref = (hst.toStepGeometry hL Q hQ OD hNt).D.Vn n →
      (∀ c, c ∈ τ'.cset ↔ c ∈ cO (ℓ.step σ S.hLR).toDomainSeq.toSeqDom n) → (∀ b, b ∈ τ'.bset ↔ b ∈ bO (ℓ.step σ S.hLR).toDomainSeq.toSeqDom n) →
      SupportedMinimalField (oldSeq (hst.toStepGeometry hL Q hQ OD hNt).S n) S.P.hG (hst.toStepGeometry hL Q hQ OD hNt).W H.cubeTest.a₀v
        (movedData (hst.toStepGeometry hL Q hQ OD hNt).S n (hst.toStepGeometry hL Q hQ OD hNt).D.U (Bprime τ' ((𝒞.g : ℂ) • S.fieldForm A)))
        (restrictSupport (oldSeq (hst.toStepGeometry hL Q hQ OD hNt).S n) (hst.toStepGeometry hL Q hQ OD hNt).W
          ((S.oldBackground A).toConfig.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0)) := fun τ' h1 h2 h3 ↦
    have hs := S.isUnitFormSetting_backgrounds (τ := τ') hst.two_le_R₂ hB0 hst.B₃_mul_le hreg h2
      (h1.trans (congrArg (fun U ↦ averaged (ℓ.stepSeq S.hLR σ.region).toSeqDom U n) hU))
    have hB := (S.cast_moveField_eq_Bprime A hp (S.isCoordinateLink hms hε hp hs.2 fun b hb ↦ (h3 b).2 hb) hA).trans (congrArg (Bprime τ') hflC)
    Eq.mp (congrArg₂ (fun U B ↦ SupportedMinimalField (oldSeq (ℓ.step σ S.hLR).toDomainSeq.toSeqDom n) S.P.hG
      (Site.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 '' (S.W.sites : Set (Site C.size))) H.cubeTest.a₀v
      (movedData (ℓ.step σ S.hLR).toDomainSeq.toSeqDom n U B)
      (restrictSupport (oldSeq (ℓ.step σ S.hLR).toDomainSeq.toSeqDom n) (Site.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 '' (S.W.sites : Set (Site C.size)))
        ((S.oldBackground A).toConfig.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0))) hU.symm hB) hbase
  have h₂' := h₂ _ hA' _ (hUn τ hV hcs hbs)
  have h₃' := h₃ _ hA' _ (hUn τ hV hcs hbs)
  have hP' := S.fluctRemainder_eq_of (hg ▸ 𝒞.g_pos.ne')
    (hact.trans (congrArg (fun U ↦ actionOn (ℓ.step σ S.hLR).toDomainSeq.toSeqDom
        (Site.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 '' (S.W.sites : Set (Site C.size)))
        ((S.oldBackground A).toConfig.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0) -
      actionOn (ℓ.step σ S.hLR).toDomainSeq.toSeqDom (Site.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 '' (S.W.sites : Set (Site C.size))) U) hU.symm))
    (hgf.trans (congrArg (fun F ↦ gaugeFix (ℓ.stepSeq S.hLR σ.region).toSeqDom n τ.Vref (Bprime τ F)) hflC))
    (hJ'.trans (congrArg (fun F ↦ ∑ c ∈ τ.cset, Jc τ hG (τ.Cmap F) c + ∑ b ∈ τ.bset, Complex.log (detC hG (Bprime τ F b.1 b.2))) hflC))
    (hq.trans (congrArg₂ (fun U F ↦ RetainedUnit.unitForm S.P.hG (ℓ.stepSeq S.hLR σ.region).toSeqDom n S.ΩD U
      (current (PairConcrete.aC (oldSeq (ℓ.stepSeq S.hLR σ.region).toSeqDom n)) S.P.hG U) τ (τ.Cmap F)) hU.symm hflC))
    (P := RetainedUnit.fluctRemainder S.P.hG (hst.toStepGeometry hL Q hQ OD hNt).S n m₁ hm τ (hst.toStepGeometry hL Q hQ OD hNt).D.U d 𝒞.g (S.fieldForm A))
    (by rw [← hg]; exact h₂')
  refine ⟨?_, hA', hUn⟩
  rw [hP', ← h₃']
  refine congrArg (_ + ·) (finsum_congr fun t ↦ finsum_congr fun _ ↦ congrArg (_ - ·) ?_)
  exact congrArg (fun U ↦ t.value S.P.hG OD (fun j ↦ (𝒞.T j).E) 𝒞.β U) hU.symm

end HistoryTests.BoundaryChangeStep

/-- The value of an old term reads the families and the numbers at its scale, `1 ≤ j ≤ n`, only. -/
theorem _root_.CoreLean.RetainedSmallField.OldTerm.value_congr_family {N : ℕ} [NeZero N] {G : GaugeGroup N} {T : SeqDom} (hG : G.LieInput) {n : ℕ}
    (OD : OldTermData T n) {E E' : ℕ → TermFamily (N := N) T} {β β' : ℕ → ℝ} (hE : ∀ j, 1 ≤ j → j ≤ n → E j = E' j) (hβ : ∀ j, 1 ≤ j → j ≤ n → β j = β' j)
    {t : OldTerm T} (ht : t.Mem OD) (U : Config N (SequenceAverages.N0 T)) : t.value hG OD E β U = t.value hG OD E' β' U := by
  rcases t with ⟨j, X, z⟩ | ⟨j, z⟩
  · simp only [OldTerm.value, hE j ht.1 ht.2.1]
  · simp only [OldTerm.value, hβ j ht.1 ht.2.1]

/-- **The difference of the regular parts of the action of a term** (Core, `def:density`(ii), `def:old-terms`, the proof of `prop:inner-exponent`): at two
fields `U` and `V` it is the sum of the differences of the old terms of the two families, with `V` replaced by a field which agrees with it on the
support. -/
theorem Label.regularPart_sub_eq {N : ℕ} [NeZero N] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {P : Type*} (h : ℓ.IsNested)
    (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) (T : TermAction N C P) (Dc : DensityCouplings N C) {G : GaugeGroup N} (hG : G.LieInput)
    (hφ : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → ℓ.IsCutoff j hj (T.cutoff j)) (Nt : ℕ) {W : Set (Site (SequenceAverages.N0 (ℓ.step σ hLR).toDomainSeq.toSeqDom))}
    (hW : SupportCollar (ℓ.step σ hLR).toDomainSeq.toSeqDom W) (U : Config N C.size) {V V' : Config N C.size}
    (hV : ∀ μ x, x ∈ SequenceOperators.bondsOf W μ →
      V.cast (ℓ.step σ hLR).toDomainSeq.size_eq_N0 μ x = V'.cast (ℓ.step σ hLR).toDomainSeq.size_eq_N0 μ x) :
    T.regularPart Dc ℓ (PairConcrete.aC (ℓ.step σ hLR).toDomainSeq.toSeqDom) hG U - T.regularPart Dc ℓ (PairConcrete.aC (ℓ.step σ hLR).toDomainSeq.toSeqDom) hG V =
      ∑ᶠ (t : OldTerm (ℓ.step σ hLR).toDomainSeq.toSeqDom) (_ : t.Mem (ℓ.oldTermData h σ hLR hφ Nt)),
          (t.value hG (ℓ.oldTermData h σ hLR hφ Nt) (regularTermFamily (ℓ.step σ hLR).toDomainSeq Dc.E) Dc.β (U.cast (ℓ.step σ hLR).toDomainSeq.size_eq_N0) -
            t.value hG (ℓ.oldTermData h σ hLR hφ Nt) (regularTermFamily (ℓ.step σ hLR).toDomainSeq Dc.E) Dc.β
              (V'.cast (ℓ.step σ hLR).toDomainSeq.size_eq_N0)) +
        ∑ᶠ (t : OldTerm (ℓ.step σ hLR).toDomainSeq.toSeqDom) (_ : t.Mem (ℓ.oldTermData h σ hLR hφ Nt)),
          (t.value hG (ℓ.oldTermData h σ hLR hφ Nt) (regularTermFamily (ℓ.step σ hLR).toDomainSeq Dc.Ec) Dc.βc (U.cast (ℓ.step σ hLR).toDomainSeq.size_eq_N0) -
            t.value hG (ℓ.oldTermData h σ hLR hφ Nt) (regularTermFamily (ℓ.step σ hLR).toDomainSeq Dc.Ec) Dc.βc
              (V'.cast (ℓ.step σ hLR).toDomainSeq.size_eq_N0)) := by
  have hf := oldTerms_finite (S := (ℓ.step σ hLR).toDomainSeq.toSeqDom) hk.le (ℓ.oldTermData h σ hLR hφ Nt)
  have key : ∀ (E : (j : ℕ) → (hj : j ≤ C.k) → RegularFamily N (C.pi j hj) (C.cells j hj)) (β : ℕ → ℝ),
      ∑ᶠ (t : OldTerm (ℓ.step σ hLR).toDomainSeq.toSeqDom) (_ : t.Mem (ℓ.oldTermData h σ hLR hφ Nt)),
          (t.value hG (ℓ.oldTermData h σ hLR hφ Nt) (regularTermFamily (ℓ.step σ hLR).toDomainSeq E) β (U.cast (ℓ.step σ hLR).toDomainSeq.size_eq_N0) -
            t.value hG (ℓ.oldTermData h σ hLR hφ Nt) (regularTermFamily (ℓ.step σ hLR).toDomainSeq E) β
              (V'.cast (ℓ.step σ hLR).toDomainSeq.size_eq_N0)) =
        ∑ᶠ (t : OldTerm (ℓ.step σ hLR).toDomainSeq.toSeqDom) (_ : t.Mem (ℓ.oldTermData h σ hLR hφ Nt)),
          t.value hG (ℓ.oldTermData h σ hLR hφ Nt) (regularTermFamily (ℓ.step σ hLR).toDomainSeq E) β (U.cast (ℓ.step σ hLR).toDomainSeq.size_eq_N0) -
        ∑ᶠ (t : OldTerm (ℓ.step σ hLR).toDomainSeq.toSeqDom) (_ : t.Mem (ℓ.oldTermData h σ hLR hφ Nt)),
          t.value hG (ℓ.oldTermData h σ hLR hφ Nt) (regularTermFamily (ℓ.step σ hLR).toDomainSeq E) β (V.cast (ℓ.step σ hLR).toDomainSeq.size_eq_N0) :=
    fun E β ↦ (finsum_mem_sub_distrib _ _ hf).trans (congrArg (_ - ·) (finsum_congr fun t ↦ finsum_congr fun ht ↦
      (OldTerm.value_congr hG hk.le _ _ _ hW (fun μ x hx ↦ hV μ x hx) ht).symm))
  rw [key, key, ℓ.regularPart_eq_oldTerms h σ hLR T Dc hG hφ Nt U rfl rfl, ℓ.regularPart_eq_oldTerms h σ hLR T Dc hG hφ Nt V rfl rfl]
  ring

end WilsonLoop

end CoreLean

end
