module

public import CoreLean.WilsonLoop.Core.AdmissibleStepNumbers
public import CoreLean.WilsonLoop.Core.TorusAgreement
public import CoreLean.WilsonLoop.Proof.FamilyCoefficientDictionary
public import CoreLean.WilsonLoop.Proof.StepWorldPolarisation
public import CoreLean.WilsonLoop.Proof.TubeSettingCover

/-!
# The run of a tube and the step of the Core: tori, numbers, reference coefficients

Core `thm:step-density` is stated for a cube system, admissible numbers of the steps, all the tori
above a given one, and a reference length on each torus (`StepDensityTheorem.lean`,
`exists_stepWorld_tori`).  [WL] `thm:densities` applies it to the run of a tube on the tori which
admit the last step (`ParameterConstants.TubeSetting`).  This file supplies the four translations
which the application needs.

## Main statements

* `ParameterConstants.TubeSetting.cubeSystem_cover`, `onTorus_eq_cubeSystem_cover`: the covers of
  the torus of a tube setting are the larger tori of the Core (`CubeSystem.onTorus`).
* `ParameterConstants.TubeSetting.isAdmissible_stepNumbers`, `isAdmissible_stepNumbers_of_le`: the
  numbers of a history of the tube are admissible numbers of the steps.
* `ParameterConstants.TubeSetting.Admits.refLength_mem_window`: on the tori above one which admits
  the last step half the side is a reference length.
* `StepWorld.norm_div_sub_polBeta_le_iff`: the error of `β / N` for upstream's coefficient is
  `N⁻¹` times that of `β` for ours.
* `StepFrame.refCoeff`: the constant `N C_* M⁶ C₉` of the error of a reference coefficient.
* `StepFrame.isCoefficient_iff_norm_sub_familyCoeff_le`: a reference coefficient of the Core's step
  is a number near the coefficient `β(𝐄)` of our torus.
* `DensityConstants.isRefCoeff_iff_isCoefficient`: the two notions of a reference coefficient agree.

## Implementation notes

* **Units of length.**  The sequences of domains of the Core's step measure lengths in the units
  `a_k = 1` of the last scale (`Lattices.ellT L m = 2 L^m`), our cube systems in the units `a₀ = 1`
  (`CubeSystem.size = 2 L^{m + k}`).  So a reference length `ℓ` of the step is `L^k ℓ` for
  `CubeSystem.refBound` (`TubeSetting.cast_size`).
* **Normalisation.**  `StepFrame.IsCoefficient` divides the number by `N`, as its coefficient is
  that of the trace form `Tr XY`; ours is that of `⟨X, Y⟩ = N⁻¹ Tr XY`.  So one number `β` is a
  coefficient in both senses, and the constant of the error is multiplied by `N`.
* **The rate.**  The rate of the Core's step is `¼ min{δ₆, M⁻¹}`; ours is `(4M)⁻¹`, its value for
  the block sizes with `δ₆ M ≥ 1` (Core `def:block-size`).

## References

* Core `thm:step-density`, `def:admissible`, `def:reference-coefficient`, `def:polarisation`,
  `def:block-size`.
* [WL] `prop:construction-admissible`, `thm:densities`, `sec:flow-coefficients`.
-/

@[expose] public section

open Set

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceIndex RetainedSmallField

/-! ### The tori and the numbers of a tube setting -/

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting)

/-- **The cover `L^c 𝕋` is the larger torus of the Core** ([WL] `sec:flow-coefficients`; Core
`thm:step-density`(iii)): the cube system of the cover is that of `S` on the torus of side
`2 L^{m_𝕋 + c}`. -/
theorem cubeSystem_cover (c : ℕ) :
    (S.cover c).cubeSystem = S.cubeSystem.onTorus (S.mT + c) (Nat.le_add_right _ _) :=
  rfl

/-- **Every larger torus of the Core is a cover** of the torus of `S`. -/
theorem onTorus_eq_cubeSystem_cover (m : ℕ) (h : S.cubeSystem.mT ≤ m) :
    S.cubeSystem.onTorus m h = (S.cover (m - S.mT)).cubeSystem := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [cubeSystem_mT, Nat.add_sub_cancel_left]
  rfl

variable {S}

/-- **The numbers of a history of the tube are admissible numbers of the steps** ([WL]
`prop:construction-admissible`, Core `def:admissible`), with the reference couplings of the tube. -/
theorem isAdmissible_stepNumbers {x : ℕ → ℝ} (h : S.tube.IsHistory S.K S.k x) :
    ((S.parameterSystem x).stepNumbers S.ref).IsAdmissible PC.admissibleConstants.thresholdData
      S.cubeSystem :=
  (S.isAdmissible_parameterSystem h).stepNumbers

/-- The numbers of a history are admissible with every bound `γ` of the reference couplings, the
form in which the step of the Core takes them (`exists_stepWorld_tori`). -/
theorem isAdmissible_stepNumbers_of_le {x : ℕ → ℝ} (h : S.tube.IsHistory S.K S.k x) {γ : ℝ}
    (hγ : 0 < γ) (hle : ∀ j ≤ S.k, S.ref j ≤ γ) :
    ((S.parameterSystem x).stepNumbers S.ref).IsAdmissible
      { PC.admissibleConstants.thresholdData with γ := γ, γ_pos := hγ } S.cubeSystem :=
  (isAdmissible_stepNumbers h).of_ref_le hγ hle

/-! ### The reference length -/

variable (S) in
/-- **The side of the torus in the two units of length**: `2 L^{m_𝕋 + k}` in the units `a₀ = 1` is
`L^k` times the side `2 L^{m_𝕋}` in the units `a_k = 1` of the last scale. -/
theorem cast_size : (S.cubeSystem.size : ℝ) = (L : ℝ) ^ S.k * ellT L S.mT := by
  rw [Scales.size, ellT]
  push_cast [cubeSystem_L, cubeSystem_mT, cubeSystem_k]
  ring

/-- **Half the side is a reference length** on every torus above one which admits the last step
([WL] `sec:flow-coefficients`; Core `def:reference-coefficient`): `32 M a_k ≤ ½ℓ_𝕋 ≤ ℓ_𝕋`, in the
units `a_k = 1`.  In particular it lies in the window `M ≤ ℓ_r ≤ ℓ_𝕋` of `exists_stepWorld_tori`. -/
theorem Admits.refLength_mem_window (h : S.Admits) {m : ℕ} (hm : S.mT ≤ m) :
    ellT L m / 2 ∈ Set.Icc (32 * (S.cubeSystem.M : ℝ)) (ellT L m) := by
  have hL : (3 : ℝ) ≤ L := by exact_mod_cast PC.three_le_L
  have he : PC.m + 4 ≤ m := by have := S.admits_iff.1 h; omega
  have hM : (0 : ℝ) < (L : ℝ) ^ PC.m := by positivity
  have h4 : (32 : ℝ) ≤ (L : ℝ) ^ 4 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL 4)
  have hpow : (L : ℝ) ^ PC.m * (L : ℝ) ^ 4 ≤ (L : ℝ) ^ m := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by linarith) he
  have hMe : (S.cubeSystem.M : ℝ) = (L : ℝ) ^ PC.m := by
    rw [CubeSystem.M, cubeSystem_L, cubeSystem_eM, Nat.cast_pow]
  rw [ellT, hMe]
  constructor <;> nlinarith

/-- The lower bound in the units `a₀ = 1`: `32 M a_k ≤ ½ℓ_𝕋` with `a_k = L^k`. -/
theorem Admits.thirtyTwo_mul_le_half_size (h : S.Admits) :
    32 * (S.cubeSystem.M : ℝ) * (L : ℝ) ^ S.k ≤ S.cubeSystem.size / 2 := by
  rw [S.cast_size, mul_comm, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (h.refLength_mem_window le_rfl).1 (by positivity)

end ParameterConstants.TubeSetting

/-! ### The two notions of a reference coefficient -/

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}
  {Φ : StepFrame C G} {E : (j : ℕ) → (hj : j ≤ C.k) → RegularFamily N (C.pi j hj) (C.cells j hj)}
  {j : ℕ} {hj : j + 1 ≤ C.k} {E₀ : ℝ}

/-- The pair setting of a step meets the five conditions of Core `prop:polarisation`. -/
theorem StepWorld.isPolarisationSetting (𝒲 : StepWorld Φ) :
    Φ.Q₀.IsPolarisationSetting 𝒲.P₀ where
  L_eq := 𝒲.L_eq
  sameNumbers := 𝒲.numbers.P_eq
  ϱ_le_layer := 𝒲.ϱ_le_layer
  blockSize_le := 𝒲.blockSize_le
  βd_le_βb := 𝒲.βd_le_βb

/-- Core `prop:polarisation` gives trace coefficients in every chart of an old family
at a step, with the constants and rate of that step. -/
theorem StepWorld.exists_isPolarisationCoeff (𝒲 : StepWorld Φ) (hE₀ : 0 < E₀)
    (ch : ZoneChart Φ.D₀.toSeqDom Φ.Q₀ univ (j + 1) hj)
    (T : OldFamily Φ.Q₀ (j + 1) Φ.c.ᾱ₀ Φ.c.ᾱ₁ E₀ Φ.c.κ) :
    ∃ P, IsPolarisationCoeff Φ.D₀.toSeqDom ch T.E P := by
  have hQ := 𝒲.isPolarisationSetting
  obtain ⟨_, _, _, _, -, -, -, -, hpol⟩ := prop_polarisation G Φ.c.hG G.isClosed_mats
    𝒲.connected 𝒲.R₀ 𝒲.P₀ 𝒲.good (𝒲.simple.simpleLie Φ.c.hG)
  obtain ⟨P, hP, -⟩ := hpol Φ.D₀.toSeqDom Φ.Q₀ hQ.L_eq hQ.sameNumbers hQ.ϱ_le_layer
    hQ.blockSize_le hQ.βd_le_βb (Nat.le_add_left 1 j) hj ch 𝒲.ᾱ₀_pos 𝒲.ᾱ₁_pos hE₀
    𝒲.polarisation_rate_le T
  exact ⟨P, hP⟩

/-- **The error for the trace form is `N⁻¹` times ours** (Core `def:polarisation`): for a frame with
the numbers of the steps, a family of old terms whose terms are those of `𝐄` at the scale `j + 1`,
and the coefficients `P` of its polarisation for the trace form `Tr XY`, the number `β / N` is
within `e` of upstream's coefficient `β(P)` if and only if `β` is within `N e` of `β(𝐄)`. -/
theorem StepWorld.norm_div_sub_polBeta_le_iff (𝒲 : StepWorld Φ) (hE₀ : 0 < E₀)
    {T : OldFamily Φ.Q₀ (j + 1) Φ.c.ᾱ₀ Φ.c.ᾱ₁ E₀ Φ.c.κ}
    (hT : T.E = regularTermFamily Φ.D₀ E (j + 1))
    {ch : ZoneChart Φ.D₀.toSeqDom Φ.Q₀ univ (j + 1) hj}
    {P : LBond (zoneT Φ.D₀.toSeqDom Φ.Q₀ univ (j + 1) hj) →
      LBond (zoneT Φ.D₀.toSeqDom Φ.Q₀ univ (j + 1) hj) → ℂ}
    (hP : IsPolarisationCoeff Φ.D₀.toSeqDom ch T.E P)
    (β e : ℝ) :
    ‖((β / N : ℝ) : ℂ) - Cover.polBeta Φ.D₀.toSeqDom Φ.Q₀ hj P‖ ≤ e ↔
      ‖(β : ℂ) - Φ.c.familyCoeff hj (E (j + 1) hj)‖ ≤ N * e := by
  have h : (β : ℂ) - N * Cover.polBeta Φ.D₀.toSeqDom Φ.Q₀ hj P =
      N * (((β / N : ℝ) : ℂ) - Cover.polBeta Φ.D₀.toSeqDom Φ.Q₀ hj P) := by
    push_cast
    rw [mul_sub, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne N))]
  rw [Φ.c.familyCoeff_eq_mul_polBeta E hj 𝒲.setting.isMinimalOrbit 𝒲.connected 𝒲.simple 𝒲.good
    𝒲.isPolarisationSetting ch 𝒲.ᾱ₀_pos 𝒲.ᾱ₁_pos hE₀
    𝒲.polarisation_rate_le T hT hP, h, norm_mul, Complex.norm_natCast,
    mul_le_mul_iff_right₀ (Nat.cast_pos.2 (NeZero.pos N))]

variable (Φ) in
/-- **The constant `N C_* M⁶ C₉` of a family of bound one** (Core `eq:reference-coefficient`), in
the normalised trace convention: the number `K₉` of `CubeSystem.refBound` for the frame `Φ`. It is
common to the two families of the frame. -/
def StepFrame.refCoeff : ℝ :=
  N * (Φ.ref.Cs * (C.M : ℝ) ^ 6 *
    Cover.polC9 Φ.ref.a₆ Φ.ref.C₂₀ Φ.ref.δ₆ Φ.ref.Ct Φ.c.ᾱ₀ Φ.c.ᾱ₁ 1 C.M)

variable (Φ) in
/-- **The error prefactor is linear in the bound of the family** (Core `eq:reference-coefficient`):
`N C_* M⁶ C₉(E) = StepFrame.refCoeff Φ · E`. -/
theorem StepFrame.refCoeff_mul (E : ℝ) :
    Φ.refCoeff * E = N * (Φ.ref.Cs * (C.M : ℝ) ^ 6 *
      Cover.polC9 Φ.ref.a₆ Φ.ref.C₂₀ Φ.ref.δ₆ Φ.ref.Ct Φ.c.ᾱ₀ Φ.c.ᾱ₁ E C.M) := by
  obtain ⟨a, ha⟩ := RetainedUnit.refBound_linear Φ.ref.a₆ Φ.ref.C₂₀ Φ.ref.δ₆ Φ.ref.Ct
    Φ.ref.Cs Φ.c.ᾱ₀ Φ.c.ᾱ₁ C.M 1
  simp only [mul_one] at ha
  rw [StepFrame.refCoeff, ha 1, ha E, one_mul, mul_assoc, mul_comm a]

/-- **The reference coefficients of the step of the Core are the numbers near the coefficient of
our torus** (Core `def:reference-coefficient`, `def:polarisation`): for a frame with the numbers of
the steps and a family whose terms of the scale `j + 1` are those of a family of old terms, `β` is a
reference coefficient in the sense of the step if and only if
`|β - β(𝐄)| ≤ N C_* M⁶ C₉E₀ e^{-δ₄ ℓ_r/(4 a_{j+1})}`, `δ₄ = ¼ min{δ₆, M⁻¹}`, with `β(𝐄)` read at our
minimal configurations (`DensityConstants.familyCoeff`) and `N C_* M⁶ C₉ = StepFrame.refCoeff Φ`. -/
theorem StepFrame.isCoefficient_iff_norm_sub_familyCoeff_le (𝒲 : StepWorld Φ) (hE₀ : 0 < E₀)
    (T : OldFamily Φ.Q₀ (j + 1) Φ.c.ᾱ₀ Φ.c.ᾱ₁ E₀ Φ.c.κ)
    (hT : T.E = regularTermFamily Φ.D₀ E (j + 1)) (β : ℝ) :
    Φ.IsCoefficient E E₀ β (j + 1) hj ↔
      ‖(β : ℂ) - Φ.c.familyCoeff hj (E (j + 1) hj)‖ ≤ Φ.refCoeff * E₀ *
        Real.exp (-(min Φ.ref.δ₆ (C.M : ℝ)⁻¹ / 4) * (Φ.ℓr / (4 * sp C.L C.k (j + 1)))) := by
  rw [Φ.refCoeff_mul E₀, mul_assoc (N : ℝ)]
  have hQ := 𝒲.isPolarisationSetting
  have hj1 : 1 ≤ j + 1 := Nat.le_add_left 1 j
  rw [show (C.M : ℝ) = (C.L : ℝ) ^ C.eM by rw [CubeSystem.M, Nat.cast_pow]]
  constructor
  · rintro ⟨T', hT', ch, -, h⟩
    obtain ⟨P, hP⟩ := 𝒲.exists_isPolarisationCoeff hE₀ ch T'
    exact (𝒲.norm_div_sub_polBeta_le_iff hE₀ hT' hP β _).1 (h P hP)
  · intro h
    obtain ⟨ch⟩ := zone_chart_univ Φ.c.hG G.isClosed_mats 𝒲.R₀ 𝒲.P₀ 𝒲.good Φ.D₀.toSeqDom Φ.Q₀
      hQ.L_eq hQ.sameNumbers hQ.ϱ_le_layer hQ.blockSize_le hj1 hj
    exact ⟨T, hT, ch, 𝒲.ℓr_le, fun P hP ↦ (𝒲.norm_div_sub_polBeta_le_iff hE₀ hT hP β _).2 h⟩

/-- **The two notions of a reference coefficient agree** (Core `def:reference-coefficient`,
`eq:reference-coefficient`): in the setting of
`StepFrame.isCoefficient_iff_norm_sub_familyCoeff_le`, for a block size with `δ₆ M ≥ 1` (Core
`def:block-size`) and the number `K₉ = N C_* M⁶ C₉` (`StepFrame.refCoeff`), a number `β` is a
coefficient of the family of the scale `j + 1` in our sense (`DensityConstants.IsRefCoeff`), with
the reference length `L^k ℓ_r` in the units `a₀ = 1`, if and only if it is one in the sense of the
step of the Core, with the reference length `ℓ_r` in the units `a_k = 1`. -/
theorem DensityConstants.isRefCoeff_iff_isCoefficient (𝒲 : StepWorld Φ) (hE₀ : 0 < E₀)
    (hδ : (C.M : ℝ)⁻¹ ≤ Φ.ref.δ₆) (T : OldFamily Φ.Q₀ (j + 1) Φ.c.ᾱ₀ Φ.c.ᾱ₁ E₀ Φ.c.κ)
    (hT : T.E = regularTermFamily Φ.D₀ E (j + 1)) (β : ℝ) :
    Φ.c.IsRefCoeff Φ.refCoeff ((C.L : ℝ) ^ C.k * Φ.ℓr) hj (E (j + 1) hj) E₀ β ↔
      Φ.IsCoefficient E E₀ β (j + 1) hj := by
  have hL : (0 : ℝ) < C.L := Nat.cast_pos.2 C.L_pos
  have hM : (0 : ℝ) < C.M := Nat.cast_pos.2 (pow_pos C.L_pos _)
  have hexp : -(min Φ.ref.δ₆ (C.M : ℝ)⁻¹ / 4) * (Φ.ℓr / (4 * sp C.L C.k (j + 1))) =
      -((C.L : ℝ) ^ C.k * Φ.ℓr / (16 * C.M * C.L ^ (j + 1))) := by
    rw [min_eq_right hδ, sp, eta]
    field_simp
    ring
  rw [StepFrame.isCoefficient_iff_norm_sub_familyCoeff_le 𝒲 hE₀ T hT, IsRefCoeff,
    CubeSystem.refBound, hexp]

end CoreLean.WilsonLoop
