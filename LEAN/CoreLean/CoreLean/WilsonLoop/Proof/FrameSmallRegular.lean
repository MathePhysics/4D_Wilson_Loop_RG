module

public import CoreLean.WilsonLoop.Core.InvariantTorusTotal
public import CoreLean.WilsonLoop.Proof.FrameFirstFamily

/-!
# The coefficient of a family of a frame which is regular at the small fields

Core (`BALABAN_CORE.tex`), `def:reference-coefficient`: a reference coefficient of a family of a
frame is a coefficient of the total of the family at the minimal configurations of the torus, the
form in which it enters Core `lem:cell-energy`. Here the family is regular at the small fields
(`RegularFamily.IsSmallRegular`), so that the statement applies to the families of both kinds
(`def:regular-terms`, `def:derived-terms`), and the bound `E₀` has any sign.

## Main statements

* `StepFrame.IsCoefficient.isRefCoeff_of_isSmallRegular`: families regular at the small fields.
* `StepFrame.IsCoefficient.isRefCoeff_of_isRegular`: families of regular terms.

## Implementation notes

`StepFrame.IsCoefficient.isRefCoeff` (`Proof/FrameFirstFamily.lean`) is the case of a family of
regular terms with `0 < E₀`. It has its own proof.

## References

* Core `def:reference-coefficient`, `prop:polarisation`, `lem:cell-energy`.
-/

@[expose] public section

open Set Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedSmallField
  RetainedGauge RetainedVariational Polarisation _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]
  {C : CubeSystem} {Φ : StepFrame C G}

/-- **A reference coefficient of a family of a frame is a coefficient of the total of the family**
(Core `def:reference-coefficient`, `prop:polarisation`), for a family which is regular at the small
fields and a bound `E₀ > 0`. -/
private theorem StepFrame.IsCoefficient.isRefCoeff_of_isSmallRegular_of_pos (hsimple : G.IsSimple)
    {P₀ : DerivedConstants Φ.Pd.setting.hG C.L} (hP₀ : P₀.Good)
    (hP : Φ.Pd.setting.consts.SameNumbers P₀) (hβd : Φ.Pd.βd ≤ P₀.βb) (hL : 28 ≤ C.L)
    (hK : Φ.c.minimiser.IsMinimalOrbit Φ.c.hr Φ.c.hG) (hδ : (C.M : ℝ)⁻¹ ≤ Φ.ref.δ₆)
    {E : (j : ℕ) → (hj : j ≤ C.k) → RegularFamily N (C.pi j hj) (C.cells j hj)} {E₀ β : ℝ} {j : ℕ}
    {hj : j + 1 ≤ C.k} {ρ κ : ℝ} (hρ : 0 < ρ) (hE₀ : 0 < E₀)
    (hα₀ : 0 < Φ.c.ᾱ₀) (hα₁ : 0 < Φ.c.ᾱ₁)
    (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ Φ.c.κ)
    (hE : (E (j + 1) hj).IsSmallRegular Φ.Pd ρ E₀ κ)
    (hcov : Φ.c.IsCovariantFamily hj (E (j + 1) hj)) (hc : Φ.IsCoefficient E E₀ β (j + 1) hj) :
    Φ.c.IsRefCoeff (N * (Φ.ref.Cs * (C.M : ℝ) ^ 6 * Cover.polC9 Φ.ref.a₆ Φ.ref.C₂₀ Φ.ref.δ₆
      Φ.ref.Ct Φ.c.ᾱ₀ Φ.c.ᾱ₁ 1 C.M)) ((C.L : ℝ) ^ C.k * Φ.ℓr) hj (E (j + 1) hj) E₀ β := by
  have : NeZero Φ.c.minimiser.R₂ := ⟨Φ.c.minimiser.R₂_pos.ne'⟩
  obtain ⟨T, hT, ch, -, hc⟩ := hc
  -- the chart over the sequence of the torus
  obtain ⟨c, hc'⟩ : ∃ c : ZoneChart C.seqDom Φ.Pd.setting.pair univ (j + 1) hj,
      polPhi C.seqDom c (E (j + 1) hj).toTermFamily = polPhi Φ.D₀.toSeqDom ch T.E := by
    refine ⟨ZoneChart.changeDomains (S := Φ.D₀.toSeqDom) (Q := Φ.Q₀) (Ω' := C.pairSeq.toSeqDom.Ω)
      (h0 := C.pairSeq.toSeqDom.Ω_zero) (h1 := C.pairSeq.toSeqDom.Ω_succ)
      (h2 := C.pairSeq.toSeqDom.Ω_top) (h3 := C.pairSeq.toSeqDom.cubes)
      (h4 := C.pairSeq.toSeqDom.sep) (hR' := C.pairSeq.toSeqDom.one_le_R) ch, funext fun B ↦ ?_⟩
    rw [hT]
    exact Finset.sum_congr rfl fun y _ ↦ finsum_congr fun X ↦ finsum_congr fun _ ↦
      toTermFamily_levelPoint Φ.D₀ E hj X _ y
  obtain ⟨a, c₀, C₀, -, -, -, hnear⟩ :=
    exists_hasNearBounds_of_isSmallRegular Φ.Pd.setting.hG C.seqDom P₀ hP₀
  have han := (hnear Φ.Pd rfl hP hL hβd c hρ hE).analyticAt_polPhi
  obtain ⟨𝔘, hinv, h𝔘⟩ := hE.exists_isInvariant
  have hR : 27 ≤ Φ.c.minimiser.R₂ := by
    have h1 := Φ.c.minimiser.twentyOne_mul_le_R₂
    have h2 := Φ.c.minimiser.one_lt_L
    omega
  have hLe : C.L ≤ C.L ^ Φ.c.eMc := by
    refine le_trans ?_ Φ.c.L_mul_R₂_add_one_mul_M₁_le
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) Φ.c.minimiser.M₁_pos)
  have hF := hinv.eventually_torusTotal_eq_polPhi h𝔘 hP₀ hP hL hK (Φ.c.fits_torus hj) hR hLe c
  have hsymm := fun h : LatticeSymm (C.cellNum (j + 1)) ↦ hinv.eventually_polPhi_fieldEquiv h𝔘
    hP₀ hP hL hK (Φ.c.fits_torus hj) hR hLe c (hcov h)
  -- the polarisation
  obtain ⟨a₆, C₂₀, δ, Ct, -, -, -, -, hpol⟩ :=
    _root_.CoreLean.Cover.prop_polarisation_property G Φ.Pd.setting.hG G.isClosed_mats
      G.isConnected_carrier C.seqDom P₀ hP₀ (hsimple.simpleLie Φ.Pd.setting.hG)
  obtain ⟨P, hPT, -⟩ := hpol Φ.D₀.toSeqDom Φ.Q₀ rfl hP Φ.Pd.setting.layer_ϱb.ge
    (Φ.Pd.setting.pair.two_mul_mul_pow_mc_le (by rw [C.seqDom_L]; omega))
    (hβd.trans_eq hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm) (Nat.succ_pos j) hj ch hα₀ hα₁ hE₀ hκ T
  have hb := hc P hPT
  have hPc : ∀ B₁ B₂ : LBond (zoneT C.seqDom Φ.Pd.setting.pair univ (j + 1) hj) →
      G.lieCSubmodule Φ.Pd.setting.hG,
      polForm C.seqDom c (E (j + 1) hj).toTermFamily B₁ B₂ = ∑ b, ∑ b', P b b' * Matrix.trace
        ((B₁ b : Matrix (Fin N) (Fin N) ℂ) * (B₂ b' : Matrix (Fin N) (Fin N) ℂ)) := fun B₁ B₂ ↦
    (congrArg (fun F ↦ iteratedFDeriv ℂ 2 F 0 ![B₁, B₂]) hc').trans (hPT B₁ B₂)
  have h1 : Φ.c.familyCoeff hj (E (j + 1) hj) =
      N * Cover.polBeta C.seqDom Φ.Pd.setting.pair hj P := by
    have h2 := polBeta_eq_sum_polK_zero_one (hsimple.simpleLie Φ.Pd.setting.hG)
      (C.pairSeq.cellNum_eq_nn hj).symm han hPc hsymm
    exact (polarisationBeta_eq_mul hsimple (C.pairSeq.cellNum_eq_nn hj).symm han.contDiffAt hF
      hPc).trans (congrArg (fun z : ℂ ↦ (N : ℂ) * z) h2.symm)
  -- the bound
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hM : ((Φ.D₀.toSeqDom.L : ℝ) ^ Φ.D₀.toSeqDom.mM) = C.M := by
    change (C.L : ℝ) ^ C.eM = ((C.L ^ C.eM : ℕ) : ℝ)
    exact (Nat.cast_pow _ _).symm
  rw [hM, min_eq_right hδ] at hb
  have hL0 : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  have hM0 : (0 : ℝ) < C.M := by exact_mod_cast pow_pos C.L_pos _
  have hexp : -((C.M : ℝ)⁻¹ / 4) * (Φ.ℓr / (4 * sp Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.k (j + 1))) =
      -((C.L : ℝ) ^ C.k * Φ.ℓr / (16 * C.M * C.L ^ (j + 1))) := by
    have h2 : sp Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.k (j + 1) = (C.L : ℝ) ^ (j + 1) / C.L ^ C.k := by
      rw [Φ.D₀.sp_toSeqDom, Scales.spacing, zpow_sub₀ hL0.ne', zpow_natCast, zpow_natCast]
    rw [h2]
    field_simp
    ring
  have h3 : ((β : ℝ) : ℂ) - Φ.c.familyCoeff hj (E (j + 1) hj) =
      N * (((β / N : ℝ) : ℂ) - Cover.polBeta Φ.D₀.toSeqDom Φ.Q₀ hj P) := by
    rw [h1, mul_sub, Complex.ofReal_div, Complex.ofReal_natCast,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne N))]
    rfl
  rw [DensityConstants.IsRefCoeff, h3, norm_mul, Complex.norm_natCast, CubeSystem.refBound]
  refine (mul_le_mul_of_nonneg_left hb hN.le).trans_eq ?_
  have h4 : ∀ a₆ C₂₀ δ Ct α₀ α₁ M : ℝ, Cover.polC9 a₆ C₂₀ δ Ct α₀ α₁ E₀ M =
      Cover.polC9 a₆ C₂₀ δ Ct α₀ α₁ 1 M * E₀ := fun _ _ _ _ _ _ _ ↦ by
    simp only [Cover.polC9, mul_one, mul_assoc]
  rw [hexp, h4]
  ring

/-- **A reference coefficient of a family of a frame is a coefficient of the total of the family**
(Core `def:reference-coefficient`, `prop:polarisation`), with the reference length in the units of
`a₀`: for a block size `M ≥ δ₆⁻¹` the number `K₉` depends on `M`, the numbers of the reference
coefficients, and the radii. The family is of either kind (`RegularFamily.IsSmallRegular`). If
`E₀ = 0`, the coefficient is exact, hence it is a reference coefficient with the number `C_* = 0`
and the bound `1`. -/
theorem StepFrame.IsCoefficient.isRefCoeff_of_isSmallRegular (hsimple : G.IsSimple)
    {P₀ : DerivedConstants Φ.Pd.setting.hG C.L} (hP₀ : P₀.Good)
    (hP : Φ.Pd.setting.consts.SameNumbers P₀) (hβd : Φ.Pd.βd ≤ P₀.βb) (hL : 28 ≤ C.L)
    (hK : Φ.c.minimiser.IsMinimalOrbit Φ.c.hr Φ.c.hG) (hδ : (C.M : ℝ)⁻¹ ≤ Φ.ref.δ₆)
    {E : (j : ℕ) → (hj : j ≤ C.k) → RegularFamily N (C.pi j hj) (C.cells j hj)} {E₀ β : ℝ} {j : ℕ}
    {hj : j + 1 ≤ C.k} {ρ κ : ℝ} (hρ : 0 < ρ)
    (hα₀ : 0 < Φ.c.ᾱ₀) (hα₁ : 0 < Φ.c.ᾱ₁)
    (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ Φ.c.κ)
    (hE : (E (j + 1) hj).IsSmallRegular Φ.Pd ρ E₀ κ)
    (hcov : Φ.c.IsCovariantFamily hj (E (j + 1) hj)) (hc : Φ.IsCoefficient E E₀ β (j + 1) hj) :
    Φ.c.IsRefCoeff (N * (Φ.ref.Cs * (C.M : ℝ) ^ 6 * Cover.polC9 Φ.ref.a₆ Φ.ref.C₂₀ Φ.ref.δ₆
      Φ.ref.Ct Φ.c.ᾱ₀ Φ.c.ᾱ₁ 1 C.M)) ((C.L : ℝ) ^ C.k * Φ.ℓr) hj (E (j + 1) hj) E₀ β := by
  obtain h₀ | rfl := (hE.nonneg hρ.le).lt_or_eq
  · exact hc.isRefCoeff_of_isSmallRegular_of_pos hsimple hP₀ hP hβd hL hK hδ hρ h₀ hα₀ hα₁ hκ hE
      hcov
  let Ψ : StepFrame C G := { Φ with ref := { Φ.ref with Cs := 0 } }
  have hΨ : Ψ.ref.Cs = 0 := rfl
  have hc' : Ψ.IsCoefficient E 1 β (j + 1) hj := by
    obtain ⟨F, hF, ch, hℓ, hb⟩ := hc
    exact ⟨F.weaken zero_le_one, hF, ch, hℓ, fun P hP ↦
      (hb P hP).trans_eq (by simp only [Cover.polC9, hΨ, mul_zero, zero_mul])⟩
  have h := hc'.isRefCoeff_of_isSmallRegular_of_pos (Φ := Ψ) hsimple hP₀ hP hβd hL hK hδ hρ one_pos
    hα₀ hα₁ hκ (hE.mono le_rfl zero_le_one) hcov
  refine le_trans h (le_of_eq ?_)
  simp only [CubeSystem.refBound, hΨ, mul_zero, zero_mul]

/-- **A reference coefficient of a family of regular terms of a frame is a coefficient of the total
of the family** (Core `def:reference-coefficient`, `def:regular-terms`), for a bound `E₀` of any
sign: the form of `StepFrame.IsCoefficient.isRefCoeff` without the hypothesis `0 < E₀`. -/
theorem StepFrame.IsCoefficient.isRefCoeff_of_isRegular (hsimple : G.IsSimple)
    {P₀ : DerivedConstants Φ.Pd.setting.hG C.L} (hP₀ : P₀.Good)
    (hP : Φ.Pd.setting.consts.SameNumbers P₀) (hβd : Φ.Pd.βd ≤ P₀.βb) (hL : 28 ≤ C.L)
    (hK : Φ.c.minimiser.IsMinimalOrbit Φ.c.hr Φ.c.hG) (hδ : (C.M : ℝ)⁻¹ ≤ Φ.ref.δ₆)
    {E : (j : ℕ) → (hj : j ≤ C.k) → RegularFamily N (C.pi j hj) (C.cells j hj)} {E₀ β : ℝ} {j : ℕ}
    {hj : j + 1 ≤ C.k}
    (hα₀ : 0 < Φ.c.ᾱ₀) (hα₁ : 0 < Φ.c.ᾱ₁)
    (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ Φ.c.κ)
    (hE : (E (j + 1) hj).IsRegular G (fun X ↦ pairSpace Φ.Pd (j + 1)
      ((C.pi (j + 1) hj).unionSites X) Φ.c.ᾱ₀ Φ.c.ᾱ₁ Φ.c.ᾱ₀) E₀ Φ.c.κ)
    (hcov : Φ.c.IsCovariantFamily hj (E (j + 1) hj)) (hc : Φ.IsCoefficient E E₀ β (j + 1) hj) :
    Φ.c.IsRefCoeff (N * (Φ.ref.Cs * (C.M : ℝ) ^ 6 * Cover.polC9 Φ.ref.a₆ Φ.ref.C₂₀ Φ.ref.δ₆
      Φ.ref.Ct Φ.c.ᾱ₀ Φ.c.ᾱ₁ 1 C.M)) ((C.L : ℝ) ^ C.k * Φ.ℓr) hj (E (j + 1) hj) E₀ β := by
  obtain ⟨a, c, ha, hc₀, H⟩ := exists_isSmallRegular Φ.Pd.setting.hG C.seqDom P₀ hP₀
  exact hc.isRefCoeff_of_isSmallRegular hsimple hP₀ hP hβd hL hK hδ
    (mul_pos hc₀ (lt_min (lt_min hα₀ hα₁) ha)) hα₀ hα₁ hκ (H Φ.Pd rfl hP hL hα₀ hα₁ hE) hcov

end CoreLean.WilsonLoop

end
