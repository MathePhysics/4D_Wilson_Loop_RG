module

public import CoreLean.WilsonLoop.Core.NewDataConstantBounds
public import CoreLean.WilsonLoop.Core.MinimiserSettingLocalised
public import CoreLean.WilsonLoop.Core.DensityConstants
public import CoreLean.WilsonLoop.Core.StepLayerIncrement

/-!
# The layer `0` of the background after the first step — `prop:history-regular`(ii)

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), in the proof of `prop:history-regular`(ii),
"the first step", bounds the plaquettes of the layer `0` of the background `U` after a step from a
label of the order `0`: "the minimal configuration of the sequence of the order `0` for the data
`V₀` is `V₀` itself, with `A₀(V₀) ≤ ε₀`, and `lem:step-plaquettes` for `n = 0` and `j = 0` gives
`A₀(U) ≤ ε₀ + C₃₄ ε₀`".

## Main statements

* `IsRegularData.plaqDev_background_le`: the plaquettes of the datum `V₀` off `Ω₁` are at most the
  constant of the regularity of the data.
* `DomainSeq.eq_restrict_background_of_Ω_one_eq_empty`: a sequence with `Ω₁ = ∅` has one layer,
  holding all the bonds, so that its constraint fixes the field on a set: it is the datum `V₀`.
* `DomainSeq.isCritical_restrict_background_of_Ω_one_eq_empty`: so the datum `V₀` on a set is
  critical for such a sequence, under the hypotheses of `thm:minimiser`.
* `DensityConstants.firstStepLayer`: the layer `0` after the first step
  (`HistoryNumbers.FirstStepLayer`), with `C₃₄ = 40 C_c C₁₂`.

## References

* Core, `prop:history-regular`(ii) and its proof, `lem:step-plaquettes`, `lem:two-minimisers`(ii),
  `lem:old-tests`(i), `def:minimal`, `def:support`.
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

/-! ### The plaquettes of the datum `V₀` -/

section Regular

variable [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {W : Finset (Site S.size)} {V : Data G S}
  {ε : ℝ}

/-- **The plaquettes of the datum `V₀` off `Ω₁`** (`def:regular-data` at the layer `0`): for data
regular on `W` with the constant `ε`, `|V₀(∂p) - 1| ≤ ε` at a plaquette `p` of the fine lattice
with its corners in `W` and off `Ω₁`, a plaquette of the data of the layer `0`. -/
theorem IsRegularData.plaqDev_background_le (hV : IsRegularData hr D W V ε) {x : Site S.size}
    {μ ν : Fin 4} (hμν : μ ≠ ν) (hW : plaqCorners x μ ν ⊆ W)
    (hΩ : ∀ z ∈ plaqCorners x μ ν, z ∉ D.Ω 1) :
    (plaqDev V.background (x, μ, ν) : ℝ) ≤ ε := by
  have hc := S.plaqCornerSites_zero_cast (Nat.zero_le _) x μ ν
  have h := hV.plaqDev_le_of_isDataPlaquette hr (Nat.zero_le _) hμν
    ⟨⟨x, hc ▸ (by simp [plaqCorners]), by rw [D.Ω_zero]; exact mem_univ _⟩, hc ▸ hΩ⟩ (hc ▸ hW)
  have hx : plaqDev V.background (x, μ, ν) = plaqDev ((V 0).cast S.cellNum_zero)
      ((x.cast S.cellNum_zero.symm).cast S.cellNum_zero, μ, ν) := by
    rw [Site.cast_cast_symm]; rfl
  rw [hx, plaqDev_cast_apply_cast]
  exact h

end Regular

/-! ### The sequences with one layer -/

namespace DomainSeq

variable [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {W : Finset (Site S.size)}

/-- **A sequence with `Ω₁ = ∅` fixes the field by its data** (Core, `def:minimal`, at the order
`0`): its layer `0` holds all the bonds, on which the average of the order `0` is the field itself,
so that a field on `W` with the data `V` is the datum `V₀` on `W`. -/
theorem eq_restrict_background_of_Ω_one_eq_empty (hΩ : D.Ω 1 = ∅) {V : Data G S}
    {U : SupportField G W} (hU : U ∈ fieldsWithData hr D W V) :
    U = SupportField.restrict W V.background := by
  funext ⟨⟨μ, x⟩, hb⟩
  obtain ⟨hx, hx'⟩ := mem_bondsIn.1 hb
  have h₁ := S.centre_cells_zero_cast x
  have h₂ := S.centre_cells_zero_cast_add_unit x μ
  have h := hU 0 (Nat.zero_le _) (μ, x.cast S.cellNum_zero.symm)
    ((D.mem_layerBonds).2 ⟨Or.inl (by rw [D.Ω_zero]; exact mem_univ _), by simp [hΩ], by simp [hΩ]⟩)
    ((congrArg (· ∈ W) h₁).mpr hx) ((congrArg (· ∈ W) h₂).mpr hx')
  have h₀ : fieldAverage S hr 0 (Nat.zero_le _) (U.extend V.background) μ
      (x.cast S.cellNum_zero.symm) =
        U.extend V.background μ ((x.cast S.cellNum_zero.symm).cast S.cellNum_zero) :=
    GField.cast_apply_eq (S.fineSize_cellNum (j := 0) (by omega)) _ μ _
  dsimp only at h
  rw [h₀, Site.cast_cast_symm, SupportField.extend_of_mem _ _ hb] at h
  rw [h, SupportField.restrict, Data.background_apply]

/-- **The datum `V₀` on a set is critical for a sequence with `Ω₁ = ∅`** (Core, the proof of
`prop:history-regular`(ii), "the first step": "the minimal configuration of the sequence of the
order `0` for the data `V₀` is `V₀` itself"): under the hypotheses of `thm:minimiser` on `W`, for
data regular with a constant `0 ≤ ε ≤ a^v_1`, the axial minimiser is critical
(`MinimalOrbit.isCritical_of_isMinimal`), and it is the datum `V₀` on `W`, the only field with the
data (`eq_restrict_background_of_Ω_one_eq_empty`). -/
theorem isCritical_restrict_background_of_Ω_one_eq_empty [NeZero N] [NeZero R]
    (hΩ : D.Ω 1 = ∅) {hG : G.LieInput} {a₀v a₁v B₃ ε : ℝ}
    (H : D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃) (hε₀ : 0 ≤ ε) (hε : ε ≤ a₁v)
    {V : Data G S} (hV : IsRegularData hr D W V ε) :
    IsCritical hr D W hG a₀v V (SupportField.restrict W V.background) := by
  have hmin := H.isMinimal_axialMinimiser (TransportRule.mean S hr hG) (hV.mono hε)
  rw [← eq_restrict_background_of_Ω_one_eq_empty hΩ hmin.1.2]
  exact H.minimalOrbit.isCritical_of_isMinimal hε₀ hε hV hmin

end DomainSeq

/-! ### The layer `0` after the first step -/

namespace OperationConstants

variable {C : CubeSystem} [NeZero N] [CompactSpace G.carrier] (c : OperationConstants C G)

/-- **The plaquettes of the layer `0` after the first step** (Core, the proof of
`prop:history-regular`(ii), "the first step", with `lem:step-plaquettes` at `n = j = 0`): under the
hypotheses of `stepLayerIncrement` at the order `0` (when `k ≥ 1`, so that there is a first step)
and the condition `ε_0 ≤ c_p` of `lem:step-plaquettes` on the old plaquette, the background `U`
after the first step has `|U(∂p) - 1| ≤ (1 + C₃₄) ε_0` at the plaquettes `p` of `W⁺` with a corner
in the layer `0` (`HistoryNumbers.FirstStepLayer`), with `C₃₄ = 40 C_c C₁₂`.

The old sequence, of the order `0`, has `Ω₁ = ∅`: the set `W⁺` of the new label is a support of
it, on which its minimal configuration for the data `V^o` is the datum `V₀` itself
(`DomainSeq.isCritical_restrict_background_of_Ω_one_eq_empty`), with plaquettes at most `ε_0` on
`Ω^∼_1 ⊇ W⁺` (`lem:old-tests`(i), `PlaquetteTestsHold.isRegularData_zero_of_le`,
`IsRegularData.plaqDev_background_le`).  The new background, restricted to `W⁺`, is critical for
the old sequence with its averages (`Label.isCritical_restrict_of_step`), which agree with `V^o`
off `𝖻(Ω_1)` (`Label.averages_backgroundField_step_apply`) and are `C₁₂ ε_0`-close to it on
`𝖻(Ω_1)` (`NewBackgroundHolds.bondDeviation_backgroundField_step_le`); `lem:step-plaquettes`
(`TwoMinimisersComparison.stepPlaquettes`) at `j = 0` adds `C₃₄ ε_0`. -/
theorem firstStepLayer {O : OldTestsConstants} {δ : ℕ → ℝ} (h : c.OldTestsAlongSteps O δ)
    {Kd : BackgroundFieldNumbers} {Q : LocalisedBackgroundConstants}
    (h₂ : c.minimiser.TwoMinimisersComparison c.hr c.hG c.eMc Kd Q)
    (hδ₂ : 32 * Real.log C.L ≤ 27 * Q.δ₂ * (C.L : ℝ) ^ c.eMc)
    (hεStar : 0 < C.k → δ 0 ≤ c.minimiser.εStar Kd c.eMc)
    (hcp : 0 < C.k → (c.ε 0).toReal ≤ twoMinimisersThreshold N)
    (hrG : 0 < C.k → O.C₁₂ * (c.ε 0).toReal ≤ c.r)
    (hsmall : 0 < C.k → 4 * (O.C₁₂ * (c.ε 0).toReal) ≤ 8 * Q.Cs * c.minimiser.B₃ * Q.aCirc) :
    c.historyNumbers.FirstStepLayer ((1 + 40 * Q.Cc * O.C₁₂) * (c.ε 0).toReal) := by
  intro ℓ f hk σ hLR V hV _ x μ ν hμν hW _
  obtain ⟨Vn, hVa, -, -, hT, W, hWs, hOR⟩ := h.exists_oldTestsRegular f hk σ hLR hV
  have hn := h.oldTestsNumbers 0 hk
  have hS := h.minimiserSetting hk
  have hH := h.holds hk
  have hΩ : ℓ.toDomainSeq.Ω 1 = ∅ := ℓ.Ω_of_lt 1 zero_lt_one
  set Wn := (ℓ.step σ hLR).supportPlus
  -- `δ_0 ≤ ε' ≤ a^v_1`
  have hδ₀ := h.δ_nonneg hk
  have hδε := c.historyTests.self_le_newDataConstant hn.κs_pos.le hδ₀
  have ha₁ : c.historyTests.newDataConstant (δ 0) ≤ c.historyTests.cubeTest.a₁v :=
    (h.isOldTestsChoice.isC₈Choice.newDataConstant_le_a₁v hS.L_eq hn
      hOR.toOldTestsParams).trans_eq hS.a₁v_eq.symm
  -- `W⁺ ⊆ Ω^∼_1`, on which the old data are regular with `ε_0 ≤ δ_0` (`lem:old-tests`(i))
  have hWW : Wn ⊆ W.sites :=
    hWs ▸ ℓ.supportPlus_step_subset_stepSupport (hn.fifty_le_R.trans' (by norm_num)) σ
  have hWΩ : Wn ⊆ (C.r (0 + 1) hk).unionSites (Cubes.enlarge (σ.region : Finset _)) :=
    hWW.trans (hWs.trans (ℓ.stepSupport_zero σ.region)).le
  have hε₀ : c.ε 0 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h.ε_le 0 hk)
  have hregε : IsRegularData c.hr ℓ.toDomainSeq Wn (Function.update V 0 Vn) (c.ε 0).toReal :=
    fun i hi p hp hpW ↦ hH.toPlaquetteTestsHold.isRegularData_zero_of_le hn
      (V := Function.update V 0 Vn) (by rwa [Function.update_self])
      (ENNReal.ofReal_toReal hε₀).ge i hi p hp (hpW.trans hWΩ)
  have hreg₁ : IsRegularData c.hr ℓ.toDomainSeq Wn (Function.update V 0 Vn) (δ 0) :=
    hregε.mono (ENNReal.toReal_le_of_le_ofReal hδ₀ (h.ε_le 0 hk))
  -- the new data are regular on `W⁺` with `ε'` (`lem:old-tests`(ii))
  have hVeq : (Data.afterStep c.historyTests.cubeTest.hr 0 hk V Vn).EqOnLayers
      (ℓ.step σ hLR).toDomainSeq Wn V := ⟨fun i hi b hb _ _ ↦ hVa i hi b hb⟩
  have hnew := (hH.oldTestsNewRegular hn hT.plaquetteTestProduct_ne_zero hOR).isRegularData
  have hreg₂ : IsRegularData c.hr (ℓ.step σ hLR).toDomainSeq Wn V
      (c.historyTests.newDataConstant (δ 0)) :=
    (hVeq.isRegularData_iff C.two_mul_L_le_mul_pow_eM (ℓ.step σ hLR).hasCollar_supportPlus).1
      fun i hi p hp hpW ↦ hnew i hi p hp (hpW.trans hWW)
  -- `thm:minimiser` on `W⁺` for the two sequences, and on `W`
  obtain ⟨Wp', hWp'⟩ := hS.exists_support_toDomainSeq_eq_supportPlus (ℓ.step σ hLR)
  set Wp := (Wp'.ofΩOneSubset (D := ℓ.toDomainSeq) (by rw [hΩ]; exact empty_subset _)).copy Wn
    hWp'.symm
  have Hold := (hS.minimiserHyp hS.eMc_le_eM _ Wp).toMinimiserUniquenessHyp
  have Hnew := (hS.minimiserHyp_supportPlus (ℓ.step σ hLR)).toMinimiserUniquenessHyp
  have HW := (hS.minimiserHyp hS.eMc_le_eM _ W).toMinimiserUniquenessHyp
  have hreg := hnew.mono ha₁
  -- the two critical configurations: `V₀` on `W⁺`, and the new background on `W⁺`
  have hU₁ := ℓ.toDomainSeq.isCritical_restrict_background_of_Ω_one_eq_empty hΩ Hold hδ₀
    (hδε.trans ha₁) hreg₁
  have hU₂ : IsCritical c.hr ℓ.toDomainSeq Wn c.hG c.historyTests.cubeTest.a₀v
      (Data.averages c.hr ((ℓ.step σ hLR).backgroundField c.historyTests.cubeTest
        c.historyTests.𝔱 V))
      (SupportField.restrict Wn ((ℓ.step σ hLR).backgroundField c.historyTests.cubeTest
        c.historyTests.𝔱 V)) := by
    refine ℓ.isCritical_restrict_of_step σ hLR (V := V) (ℓ.step σ hLR).hasCollar_supportPlus
      (Wp.hasCollar c.minimiser.two_le_R₂_mul_M₁) subset_rfl ?_
    rw [Label.backgroundField, SupportField.restrict_extend]
    exact (ℓ.step σ hLR).isCritical_background (Nat.succ_ne_zero 0) c.historyTests.cubeTest
      c.historyTests.𝔱 Hnew (hδ₀.trans hδε) ha₁ hreg₂
  -- the bonds `𝖻(Ω_1)`, the data off them and their deviation on them
  set 𝒪 := C.bondsMeetingFamily ((ℓ.step σ hLR).Ω (0 + 1))
  have hVO : ∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi, b ∉ 𝒪 i →
      (C.cells i hi).centre b.2 ∈ Wp.sites → (C.cells i hi).centre (b.2 + unit _ b.1) ∈ Wp.sites →
        Data.averages c.hr
          ((ℓ.step σ hLR).backgroundField c.historyTests.cubeTest c.historyTests.𝔱 V) i
          b.1 b.2 = (Function.update V 0 Vn) i b.1 b.2 := fun i hi b hb hb𝒪 h₁ h₂ ↦
    ℓ.averages_backgroundField_step_apply σ hLR ((ℓ.step σ hLR).isMinimal_background
      (Nat.succ_ne_zero 0) c.historyTests.cubeTest c.historyTests.𝔱 Hnew ha₁ hreg₂).1.2
      (Vn := Vn) (fun b hb ↦ by rw [← hVa 0 hk.le b hb, Data.afterStep_self]) hi hb
      ((Scales.mem_bondsMeetingFamily hi).not.1 hb𝒪) h₁ h₂
  have hdev : ∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi, b ∈ 𝒪 i →
      bondDeviation ((Function.update V 0 Vn) i) (Data.averages c.hr
        ((ℓ.step σ hLR).backgroundField c.historyTests.cubeTest c.historyTests.𝔱 V) i) b ≤
        ENNReal.ofReal (O.C₁₂ * (c.ε 0).toReal) := by
    intro i hi b hb hb𝒪
    rw [Scales.mem_bondsMeetingFamily hi] at hb𝒪
    obtain rfl := ℓ.eq_of_mem_layerBonds_of_mem_bondsMeeting σ hLR hi hb hb𝒪
    rw [ℓ.step_Ω_succ σ hLR] at hb𝒪
    rw [Function.update_self, Data.averages_apply_of_le _ _ hi,
      ENNReal.ofReal_mul O.C₁₂_nonneg, ENNReal.ofReal_toReal hε₀]
    exact hH.toNewBackgroundHolds.bondDeviation_backgroundField_step_le W hn hT hOR hVeq
      c.minimiser.two_le_R₂_mul_M₁ hWW HW Hnew hreg hb𝒪
  -- the plaquettes of `V₀` on `W⁺` are at most `ε_0 ≤ c_p`
  have hp : (plaqDev (Data.background (Function.update V 0 Vn)) (x, μ, ν) : ℝ) ≤
      (c.ε 0).toReal :=
    hregε.plaqDev_background_le hμν hW (by simp [hΩ])
  have hU₁' : (SupportField.restrict Wp.sites (Data.background (Function.update V 0 Vn))).extend
      (Data.background (Function.update V 0 Vn)) = Data.background (Function.update V 0 Vn) :=
    SupportField.extend_restrict _
  -- `lem:step-plaquettes` at `n = j = 0`; the corners lie in the layer `0` of the old sequence
  have hstep := h₂.stepPlaquettes hδ₂ rfl Wp (hS.fits hS.eMc_le_eM (by norm_num) _)
    hS.eMc_le_eM le_rfl hU₁ hU₂ (hreg₁.mono (hεStar hk)) 𝒪 (n := 0)
    (fun _ _ _ _ _ _ _ ↦ Nat.zero_le _) hVO (mul_nonneg O.C₁₂_nonneg ENNReal.toReal_nonneg) hdev
    (hrG hk) (hsmall hk) (j := 0) hW (fun z _ ↦ ⟨Nat.zero_le _, (ℓ.sc_le z).trans zero_le_one⟩)
    (by rw [hU₁', pow_zero, one_pow, one_mul]; exact hp.trans (hcp hk))
  -- `U_1` on `W⁺`, continued by the datum of its averages, is `U_1`
  have hU : (SupportField.restrict Wn
      ((ℓ.step σ hLR).backgroundField c.historyNumbers.cubeTest c.historyNumbers.𝔱 V)).extend
      (Data.averages c.hr ((ℓ.step σ hLR).backgroundField c.historyNumbers.cubeTest
        c.historyNumbers.𝔱 V)).background =
      (ℓ.step σ hLR).backgroundField c.historyNumbers.cubeTest c.historyNumbers.𝔱 V := by
    rw [Data.background_averages, SupportField.extend_restrict]
  rw [hU₁', pow_zero, one_pow, one_mul, one_mul] at hstep
  simp only [oldLayerDecay, Nat.zero_sub, mul_zero, pow_zero, inv_one, mul_one] at hstep
  rw [← hU]
  exact hstep.trans (by linarith)

end OperationConstants

end WilsonLoop

end CoreLean
