module

public import CoreLean.WilsonLoop.Core.AffineFieldAtSite
public import CoreLean.WilsonLoop.Core.BaseAffineForm
public import CoreLean.WilsonLoop.Core.DomSeqNearScales
public import CoreLean.WilsonLoop.Core.RotatedForm

/-!
# The interpolation of the logarithm of the gauge at a block centre

Let `y` be a site of `Y'` and `l₀` a matrix.  There is a function `λ̃` on the sites with `λ̃(y) = l₀`, which vanishes
beyond the unit of `y` and whose covariant differences for the reference field satisfy
`a‖∇_Uλ̃‖ ≤ C‖l₀‖` and `a²‖∇_U∇_Uλ̃‖ ≤ C‖l₀‖` in the unit `a(y)` and in the unit of each site (Core,
`lem:collar-flow`, `eq:gauge-interpolation`, at one site).

If the unit of `y` contains at least six sites, `λ̃` is the affine function at `y` of a function whose covariant first
differences vanish at `y`, cut off at half the unit; otherwise it is the function supported at `y`.

## Implementation notes

The text constructs one function for all block centres from a partition of unity.  Its second covariant
differences contain the differences of the transports along different shortest paths, for which the bounds of the
reference field are not sufficient.  The function here is constructed for one block, and the estimates of
`lem:collar-flow`(ii) at a site use the function of the block of this site.

## Main statements

* `CoreLean.WilsonLoop.IsReferenceField.exists_interpolation`
* `CoreLean.WilsonLoop.LocalisedSetting.IsInterpolationAt.spacing_mul_norm_le`: the differences in the unit of each
  site.

## References

* Core `lem:collar-flow`, `eq:gauge-interpolation`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports Finset

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  {R R' : ℕ} {𝔖 : LocalisedSetting he R he' R'}

/-- **The interpolation at a site** (Core, `eq:gauge-interpolation`, at one site). -/
structure LocalisedSetting.IsInterpolationAt (𝔖 : LocalisedSetting he R he' R') (G : GaugeGroup N)
    (U : Config N S.size) (y : Site S.size) (l₀ : Matrix (Fin N) (Fin N) ℂ) (l : Form0 N S.size) : Prop where
  /-- The value at the centre. -/
  eq_self : l y = l₀
  /-- The function vanishes beyond the unit. -/
  eq_zero : ∀ z, S.L ^ 𝔖.D.toDomSeq.sc y < dinf z y → l z = 0
  /-- The values. -/
  norm_le : ∀ z, ‖l z‖ ≤ 10 * ‖l₀‖
  /-- The first differences in the unit of the centre. -/
  norm_Dfw_le : ∀ ν z, 𝔖.D.spacingAt y * ‖Dfw (S.spacing 0 : ℂ) U ν l z‖ ≤ 60 * ‖l₀‖
  /-- The second differences in the unit of the centre. -/
  norm_Dfw_Dfw_le : ∀ ν i z,
    𝔖.D.spacingAt y ^ 2 * ‖Dfw (S.spacing 0 : ℂ) U ν (Dfw (S.spacing 0 : ℂ) U i l) z‖ ≤ 620 * ‖l₀‖
  /-- The values lie in `𝔤^c`. -/
  mem_lieC : ∀ z, l z ∈ G.lieC

/-- **The interpolation exists at every site of `Y'`** (Core, `eq:gauge-interpolation`). -/
theorem IsReferenceField.exists_interpolation [CompactSpace G.carrier] [ConnectedSpace G.carrier] {hG : G.LieInput}
    {t : ℝ} (ht : t ≤ 1 / 4)
    (hsize : 4 * S.L ^ S.k ≤ S.size) {U : SupportField G 𝔖.X} (hU : IsReferenceField 𝔖 hG t U) {y : Site S.size}
    (hy : y ∈ 𝔖.Y) {l₀ : Matrix (Fin N) (Fin N) ℂ} (hl₀ : l₀ ∈ G.lieC) :
    ∃ l, 𝔖.IsInterpolationAt G (U.extend 1).toConfig y l₀ l := by
  have hGF := (U.extend 1).isGField_toConfig
  have h₀ := S.spacing_pos 0
  have ha := 𝔖.D.spacingAt_pos y
  have ha' : 𝔖.D.spacingAt y = ((S.L ^ 𝔖.D.toDomSeq.sc y : ℕ) : ℝ) * S.spacing 0 := by
    push_cast; exact S.spacing_eq_pow_mul _
  have hpos : 0 < S.L ^ 𝔖.D.toDomSeq.sc y := pow_pos S.L_pos _
  have hl₀n := norm_nonneg l₀
  have hzero : (0 : Matrix (Fin N) (Fin N) ℂ) ∈ G.lieC := (G.lieCSubmodule hG).zero_mem
  have hAd (ν : Fin 4) (z : Site S.size) (X : Matrix (Fin N) (Fin N) ℂ) :
      ‖Ad ((U.extend 1).toConfig ν z) X‖ = ‖X‖ := G.opNorm_Ad (hGF ν z) X
  rcases Nat.lt_or_ge (S.L ^ 𝔖.D.toDomSeq.sc y) 6 with h6 | h6
  · -- a unit of at most five sites
    obtain ⟨l, hl⟩ : ∃ l : Form0 N S.size, l = fun z ↦ if z = y then l₀ else 0 := ⟨_, rfl⟩
    have hln (z : Site S.size) : ‖l z‖ ≤ ‖l₀‖ := by
      rw [hl]
      change ‖if z = y then l₀ else 0‖ ≤ ‖l₀‖
      split_ifs
      · exact le_rfl
      · rw [norm_zero]; exact hl₀n
    have hD (f : Form0 N S.size) (q : ℝ) (hf : ∀ z, ‖f z‖ ≤ q) (ν : Fin 4) (z : Site S.size) :
        ‖Dfw (S.spacing 0 : ℂ) (U.extend 1).toConfig ν f z‖ ≤ (S.spacing 0)⁻¹ * (2 * q) := by
      rw [Dfw, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h₀.le]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (inv_nonneg.2 h₀.le)
      rw [hAd]
      linarith only [hf z, hf (z + unit S.size ν)]
    have ha₅ : 𝔖.D.spacingAt y ≤ 5 * S.spacing 0 := by
      rw [ha']
      refine mul_le_mul_of_nonneg_right ?_ h₀.le
      exact_mod_cast (by omega : S.L ^ 𝔖.D.toDomSeq.sc y ≤ 5)
    refine ⟨l, ⟨by rw [hl]; exact ite_eq_left rfl, fun z hz ↦ ?_, fun z ↦ (hln z).trans (by linarith only [hl₀n]),
      fun ν z ↦ ?_, fun ν i z ↦ ?_, fun z ↦ ?_⟩⟩
    · rw [hl]
      refine ite_eq_right fun h ↦ ?_
      rw [h, dinf_self] at hz
      exact Nat.not_lt_zero _ hz
    · have h₁ := mul_le_mul ha₅ (hD l ‖l₀‖ hln ν z) (norm_nonneg _) (by positivity)
      have h₂ : 5 * S.spacing 0 * ((S.spacing 0)⁻¹ * (2 * ‖l₀‖)) = 10 * ‖l₀‖ := by field_simp; ring
      linarith only [h₁, h₂, hl₀n]
    · have h₁ := hD _ _ (hD l ‖l₀‖ hln i) ν z
      have h₂ := mul_le_mul (pow_le_pow_left₀ ha.le ha₅ 2) h₁ (norm_nonneg _) (by positivity)
      have h₃ : (5 * S.spacing 0) ^ 2 * ((S.spacing 0)⁻¹ * (2 * ((S.spacing 0)⁻¹ * (2 * ‖l₀‖)))) = 100 * ‖l₀‖ := by
        field_simp; ring
      linarith only [h₂, h₃, hl₀n]
    · rw [hl]
      change (if z = y then l₀ else 0) ∈ G.lieC
      split_ifs
      · exact hl₀
      · exact hzero
  · -- the affine function at `y`
    have hn : 4 * S.L ^ 𝔖.D.toDomSeq.sc y ≤ S.size :=
      (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right S.L_pos (𝔖.D.toDomSeq.sc_le y))).trans hsize
    have hQ : ∀ z, dinf z y ≤ S.L ^ 𝔖.D.toDomSeq.sc y + 2 → z ∈ 𝔖.D.unitCube y := fun z hz ↦
      (DomainSeq.mem_unitCube 𝔖.D).2 (by omega)
    -- a function with the value `l₀` whose first differences vanish at `y`
    obtain ⟨f, hf⟩ : ∃ f : Form0 N S.size, f = fun z ↦
      if z = y then l₀ else ∑ ν, if z = y + unit S.size ν then Ad ((U.extend 1).toConfig ν y)⁻¹ l₀ else 0 := ⟨_, rfl⟩
    have hne (ν : Fin 4) : y + unit S.size ν ≠ y := add_unit_ne (by omega : 1 < S.size) y ν
    have hinj {ν ν' : Fin 4} (h : y + unit S.size ν = y + unit S.size ν') : ν = ν' := by
      by_contra hνν
      have h₁ : unit S.size ν ν = unit S.size ν' ν := congrFun (add_left_cancel h) ν
      have h₂ : Fact (1 < S.size) := ⟨by omega⟩
      have h₃ : unit S.size ν ν = 1 := by simp [unit]
      have h₄ : unit S.size ν' ν = 0 := by simp [unit, hνν]
      rw [h₃, h₄] at h₁
      exact one_ne_zero h₁
    have hf₀ : f y = l₀ := by rw [hf]; exact ite_eq_left rfl
    have hf₁ (ν : Fin 4) : f (y + unit S.size ν) = Ad ((U.extend 1).toConfig ν y)⁻¹ l₀ := by
      rw [hf]
      change (if y + unit S.size ν = y then l₀ else _) = _
      rw [ite_eq_right (hne ν), Finset.sum_eq_single ν]
      · exact ite_eq_left rfl
      · exact fun ν' _ h ↦ ite_eq_right fun h' ↦ h (hinj h').symm
      · exact fun h ↦ absurd (Finset.mem_univ ν) h
    have hdf (ν : Fin 4) : Dfw (S.spacing 0 : ℂ) (U.extend 1).toConfig ν f y = 0 := by
      rw [Dfw, hf₁, hf₀, ← Ad_mul, mul_inv_cancel, Ad_one, sub_self, smul_zero]
    obtain ⟨g, g₁, -, g₃, g₄, g₅, g₆, g₇⟩ := (hU.unitGauge y hy).exists_affine hG hGF ht h₀ ha' h6 hn hQ (f := f)
      (T := 𝔖.D.spacingAt y * ‖l₀‖) (by rw [hf₀]) (fun ν ↦ by rw [hdf, norm_zero, mul_zero]; positivity)
    refine ⟨g, ⟨g₁.trans hf₀, fun z hz ↦ g₃ z (by omega), fun z ↦ ?_, fun ν z ↦ ?_, fun ν i z ↦ ?_, g₇ ?_ ?_⟩⟩
    · exact le_of_mul_le_mul_left ((g₄ z).trans_eq (by ring)) ha
    · exact le_of_mul_le_mul_left ((by ring : _ = _).trans_le ((g₅ ν z).trans_eq (by ring))) ha
    · exact le_of_mul_le_mul_left ((by ring : _ = _).trans_le ((g₆ ν i z).trans_eq (by ring))) ha
    · rw [hf₀]; exact hl₀
    · exact fun ν ↦ by
        rw [hf₁]
        exact G.Ad_mem_lieC hG (G.carrier_le_complexified (G.carrier.inv_mem (hGF ν y))) hl₀

/-- **The differences of the interpolation in the unit of each site** (Core, `eq:gauge-interpolation`): at the sites
near the support of `λ̃` the unit is at most `L` times that of the centre. -/
theorem LocalisedSetting.IsInterpolationAt.spacing_mul_norm_le {U : Config N S.size} {y : Site S.size}
    {l₀ : Matrix (Fin N) (Fin N) ℂ} {l : Form0 N S.size} (h : 𝔖.IsInterpolationAt G U y l₀ l)
    (hRM : 3 ≤ R * S.L ^ e) (z : Site S.size) :
    (∀ ν, 𝔖.D.spacingAt z * ‖Dfw (S.spacing 0 : ℂ) U ν l z‖ ≤ 60 * S.L * ‖l₀‖) ∧
      ∀ ν i, 𝔖.D.spacingAt z ^ 2 * ‖Dfw (S.spacing 0 : ℂ) U ν (Dfw (S.spacing 0 : ℂ) U i l) z‖ ≤
        620 * (S.L : ℝ) ^ 2 * ‖l₀‖ := by
  have hL₀ : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  have hpos : 1 ≤ S.L ^ 𝔖.D.toDomSeq.sc y := Nat.one_le_pow _ _ S.L_pos
  have hl₀n := norm_nonneg l₀
  have hstep (w : Site S.size) (ν : Fin 4) : dinf w y ≤ dinf (w + unit S.size ν) y + 1 := by
    have h₁ := dinf_triangle w (w + unit S.size ν) y
    have h₂ : dinf w (w + unit S.size ν) ≤ 1 := dinf_self_add_unit w ν
    omega
  have hz₁ (w : Site S.size) (hw : S.L ^ 𝔖.D.toDomSeq.sc y + 1 < dinf w y) (ν : Fin 4) :
      Dfw (S.spacing 0 : ℂ) U ν l w = 0 := by
    have h₁ := hstep w ν
    rw [Dfw, h.eq_zero w (by omega), h.eq_zero (w + unit S.size ν) (by omega), BlockAverageTransports.Ad_zero, sub_zero,
      smul_zero]
  by_cases hfar : S.L ^ 𝔖.D.toDomSeq.sc y + 2 < dinf z y
  · refine ⟨fun ν ↦ ?_, fun ν i ↦ ?_⟩
    · rw [hz₁ z (by omega) ν, norm_zero, mul_zero]; positivity
    · have h₁ := hstep z ν
      rw [Dfw, hz₁ z (by omega) i, hz₁ (z + unit S.size ν) (by omega) i, BlockAverageTransports.Ad_zero, sub_zero,
        smul_zero, norm_zero, mul_zero]
      positivity
  · have hsc : 𝔖.D.toDomSeq.sc z ≤ 𝔖.D.toDomSeq.sc y + 1 := by
      have hRM' : 𝔖.D.toDomSeq.RM = ((R * S.L ^ e : ℕ) : ℝ) := 𝔖.D.toDomSeq_RM
      refine 𝔖.D.toDomSeq.sc_le_succ_of_dinf_le (x := y) (y := z) (by rw [hRM']; positivity) ?_
      rw [hRM']
      have h₁ : dinf y z ≤ R * S.L ^ e * S.L ^ 𝔖.D.toDomSeq.sc y := by
        rw [dinf_comm]
        have h₂ := Nat.mul_le_mul_right (S.L ^ 𝔖.D.toDomSeq.sc y) hRM
        omega
      exact_mod_cast h₁
    have ha : 𝔖.D.spacingAt z ≤ S.L * 𝔖.D.spacingAt y := by
      have h₁ : 𝔖.D.spacingAt z = (S.L : ℝ) ^ 𝔖.D.toDomSeq.sc z * S.spacing 0 := S.spacing_eq_pow_mul _
      have h₂ : 𝔖.D.spacingAt y = (S.L : ℝ) ^ 𝔖.D.toDomSeq.sc y * S.spacing 0 := S.spacing_eq_pow_mul _
      rw [h₁, h₂, ← mul_assoc, ← pow_succ']
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast S.L_pos) hsc) (S.spacing_pos 0).le
    have hz := (𝔖.D.spacingAt_pos z).le
    refine ⟨fun ν ↦ ?_, fun ν i ↦ ?_⟩
    · have h₁ := mul_le_mul_of_nonneg_right ha (norm_nonneg (Dfw (S.spacing 0 : ℂ) U ν l z))
      have h₂ := mul_le_mul_of_nonneg_left (h.norm_Dfw_le ν z) hL₀.le
      linarith only [h₁, h₂]
    · have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz ha 2)
        (norm_nonneg (Dfw (S.spacing 0 : ℂ) U ν (Dfw (S.spacing 0 : ℂ) U i l) z))
      have h₂ := mul_le_mul_of_nonneg_left (h.norm_Dfw_Dfw_le ν i z) (sq_nonneg (S.L : ℝ))
      rw [mul_pow] at h₁
      linarith only [h₁, h₂]

end CoreLean.WilsonLoop

end

end
