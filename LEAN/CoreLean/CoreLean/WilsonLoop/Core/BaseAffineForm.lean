module

public import CoreLean.WilsonLoop.Core.AffineFieldAtSite
public import CoreLean.WilsonLoop.Core.SecondDifferencesAtBase
public import CoreLean.WilsonLoop.Core.BaseCurrentUnit

/-!
# The affine form of a field at a site, at a base

In the proof of Core, `lem:collar-response` a form `c` is split at a site `x` of `Y` into an affine form `c̃`, which
agrees with `c` at `x` and its neighbours, and a rest. This file gives `c̃` in a localised setting: it vanishes
beyond half the unit `a = a(x)`, and with `T ≥ N(c; x)` its values are at most `10T/a`, its first differences at
most a multiple of `T/a²`, and its second differences at most a multiple of `T/a³`. The differences are bounded
with the gauge field `U` and with the configuration `V` of a base.

## Main definitions

* `CoreLean.WilsonLoop.LocalisedSetting.IsAffineFormAt`: the affine form with its bounds.

## Main statements

* `CoreLean.WilsonLoop.IsReferenceField.exists_isAffineFormAt`: its existence.
* `CoreLean.WilsonLoop.LocalisedSetting.IsAffineFormAt.norm_Dfw_cutConfig_le`,
  `CoreLean.WilsonLoop.LocalisedSetting.IsAffineFormAt.norm_Dfw_Dfw_cutConfig_le`: the differences at a base.

## References

* Core, `lem:collar-response`, `eq:unit-gauge`, `eq:base`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  {R R' : ℕ} {𝔖 : LocalisedSetting he R he' R'}

/-- **The affine form `g` of `c` at the site `x`** (Core, the proof of `lem:collar-response`), with the bound `T` of
the unit norm of `c` at `x`. -/
structure LocalisedSetting.IsAffineFormAt (𝔖 : LocalisedSetting he R he' R') (G : GaugeGroup N)
    (U : Config N S.size) (c : Form1 N S.size) (x : Site S.size) (T : ℝ) (g : Form1 N S.size) : Prop where
  /-- The form agrees with `c` at `x`. -/
  eq_self : ∀ κ, g κ x = c κ x
  /-- The form agrees with `c` at the neighbours of `x`. -/
  eq_add : ∀ κ ν, g κ (x + unit S.size ν) = c κ (x + unit S.size ν)
  /-- The form vanishes beyond half the unit. -/
  eq_zero : ∀ κ z, S.L ^ 𝔖.D.toDomSeq.sc x ≤ 2 * dinf z x → g κ z = 0
  /-- The values. -/
  norm_le : ∀ κ z, 𝔖.D.spacingAt x * ‖g κ z‖ ≤ 10 * T
  /-- The first differences. -/
  norm_Dfw_le : ∀ κ ν z, 𝔖.D.spacingAt x ^ 2 * ‖Dfw (S.spacing 0 : ℂ) U ν (g κ) z‖ ≤ 60 * T
  /-- The second differences. -/
  norm_Dfw_Dfw_le : ∀ κ ν i z,
    𝔖.D.spacingAt x ^ 3 * ‖Dfw (S.spacing 0 : ℂ) U ν (Dfw (S.spacing 0 : ℂ) U i (g κ)) z‖ ≤ 620 * T
  /-- The values lie in `𝔤^c`. -/
  mem_lieC : ∀ κ z, g κ z ∈ G.lieC

/-- **The affine form of a field exists** at every site of `Y` whose unit contains at least six sites. -/
theorem IsReferenceField.exists_isAffineFormAt {hG : G.LieInput} {t : ℝ} (ht : t ≤ 1 / 4)
    (hsize : 4 * S.L ^ S.k ≤ S.size) {U : SupportField G 𝔖.X} (hU : IsReferenceField 𝔖 hG t U)
    {c : Form1 N S.size} (hc : ∀ b ∈ bondsIn 𝔖.X, c b.1 b.2 ∈ G.lieC) {x : Site S.size} (hx : x ∈ 𝔖.Y)
    (h6 : 6 ≤ S.L ^ 𝔖.D.toDomSeq.sc x) {T : ℝ}
    (hT : unitNorm (U.extend 1).toConfig c (𝔖.D.spacingAt x) x ≤ T) :
    ∃ g, 𝔖.IsAffineFormAt G (U.extend 1).toConfig c x T g := by
  have ha := 𝔖.D.spacingAt_pos x
  have ha' : 𝔖.D.spacingAt x = ((S.L ^ 𝔖.D.toDomSeq.sc x : ℕ) : ℝ) * S.spacing 0 := by
    push_cast; exact S.spacing_eq_pow_mul _
  have hn : 4 * S.L ^ 𝔖.D.toDomSeq.sc x ≤ S.size :=
    (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right S.L_pos (𝔖.D.toDomSeq.sc_le x))).trans hsize
  have hQ : ∀ z, dinf z x ≤ S.L ^ 𝔖.D.toDomSeq.sc x + 2 → z ∈ 𝔖.D.unitCube x := fun z hz ↦
    (DomainSeq.mem_unitCube 𝔖.D).2 (by omega)
  have h₁ : ∀ κ, 𝔖.D.spacingAt x * ‖c κ x‖ ≤ T := fun κ ↦ by
    have h₂ := mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun κ ↦ c κ x) κ) ha.le
    have h₃ : 0 ≤ 𝔖.D.spacingAt x ^ 2 * ‖fun i ↦ gradU (S.spacing 0 : ℂ) (U.extend 1).toConfig c i x‖ := by
      positivity
    unfold unitNorm at hT
    linarith only [h₂, h₃, hT]
  have h₂ : ∀ κ ν, 𝔖.D.spacingAt x ^ 2 * ‖Dfw (S.spacing 0 : ℂ) (U.extend 1).toConfig ν (c κ) x‖ ≤ T :=
    fun κ ν ↦ by
      have h₂ := mul_le_mul_of_nonneg_left
        (norm_le_pi_norm (fun i ↦ gradU (S.spacing 0 : ℂ) (U.extend 1).toConfig c i x) (ν, κ))
        (sq_nonneg (𝔖.D.spacingAt x))
      have h₃ : 0 ≤ 𝔖.D.spacingAt x * ‖fun κ ↦ c κ x‖ := by positivity
      have h₄ : gradU (S.spacing 0 : ℂ) (U.extend 1).toConfig c (ν, κ) x =
        Dfw (S.spacing 0 : ℂ) (U.extend 1).toConfig ν (c κ) x := rfl
      unfold unitNorm at hT
      rw [h₄] at h₂
      linarith only [h₂, h₃, hT]
  have key := fun κ ↦ (hU.unitGauge x hx).exists_affine hG (U.extend 1).isGField_toConfig ht (S.spacing_pos 0)
    ha' h6 hn hQ (f := c κ) (h₁ κ) (h₂ κ)
  choose g g₁ g₂ g₃ g₄ g₅ g₆ g₇ using key
  have hball : ∀ z, dinf z x ≤ 2 → z ∈ 𝔖.X := fun z hz ↦ 𝔖.unitCube_subset x hx (hQ z (by omega))
  have hd : ∀ (z : Site S.size) (κ : Fin 4), dinf (z + unit S.size κ) x ≤ dinf z x + 1 := fun z κ ↦ by
    have h₁ := dinf_triangle (z + unit S.size κ) z x
    have h₂ := dinf_add_unit z κ
    omega
  have hxx : dinf x x = 0 := dinf_self x
  refine ⟨g, g₁, g₂, g₃, g₄, fun κ ν z ↦ g₅ κ ν z, fun κ ν i z ↦ g₆ κ ν i z, fun κ z ↦ g₇ κ ?_ (fun ν ↦ ?_) z⟩
  · exact hc (κ, x) (mem_bondsIn.2 ⟨hball x (by omega), hball (x + unit S.size κ) (by have := hd x κ; omega)⟩)
  · exact hc (κ, x + unit S.size ν) (mem_bondsIn.2 ⟨hball (x + unit S.size ν) (by have := hd x ν; omega),
      hball (x + unit S.size ν + unit S.size κ)
        (by have := hd x ν; have := hd (x + unit S.size ν) κ; omega)⟩)

namespace LocalisedSetting.IsAffineFormAt

variable [NeZero N] {hG : G.LieInput} {βd τ T : ℝ} {U W : Config N S.size} {A c g : Form1 N S.size}
  {x : Site S.size}

/-- The unit at a site near `x` is at least the unit at `x` divided by `L`. -/
theorem unit_le (hRM : S.L ≤ R * S.L ^ e) {z : Site S.size}
    (hz : dinf z x ≤ S.L ^ 𝔖.D.toDomSeq.sc x) : 𝔖.D.spacingAt x ≤ S.L * 𝔖.D.spacingAt z := by
  have hRM' : (𝔖.D.toDomSeq.L : ℝ) ≤ 𝔖.D.toDomSeq.RM := by
    rw [𝔖.D.toDomSeq_RM]; exact_mod_cast hRM
  have h₁ : 𝔖.D.toDomSeq.sc x ≤ 𝔖.D.toDomSeq.sc z + 1 :=
    𝔖.D.toDomSeq.sc_le_succ_of_dinf_le_pow hRM' (x := z) (y := x) hz
  change S.spacing (𝔖.D.toDomSeq.sc x) ≤ S.L * S.spacing (𝔖.D.toDomSeq.sc z)
  rw [← S.spacing_succ]
  exact S.spacing_monotone h₁

/-- The form of a base near `x`, in the unit at `x`. -/
private theorem norm_base_le (hRM : S.L ≤ R * S.L ^ e) (hτ : 0 ≤ τ) (hW : IsBaseRep 𝔖 hG βd τ U A W)
    {z : Site S.size} (hzY : z ∈ 𝔖.Y) (hz : dinf z x ≤ S.L ^ 𝔖.D.toDomSeq.sc x) (κ ν : Fin 4) :
    ‖A κ z‖ ≤ (S.L : ℝ) ^ 2 * τ / 𝔖.D.spacingAt x ∧
      ‖Dfw (S.spacing 0 : ℂ) U ν (A κ) z‖ ≤ (S.L : ℝ) ^ 2 * τ / 𝔖.D.spacingAt x ^ 2 := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have ha := 𝔖.D.spacingAt_pos x
  have haz := 𝔖.D.spacingAt_pos z
  have hu := unit_le (𝔖 := 𝔖) hRM hz
  have h₁ := hW.unitNorm_le z hzY
  unfold unitNorm at h₁
  have p₁ : 0 ≤ 𝔖.D.spacingAt z ^ 2 * ‖fun i ↦ gradU (S.spacing 0 : ℂ) U A i z‖ := by positivity
  have p₂ : 0 ≤ 𝔖.D.spacingAt z * ‖fun μ ↦ A μ z‖ := by positivity
  constructor
  · have h₂ := mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun κ ↦ A κ z) κ) haz.le
    rw [le_div_iff₀' ha]
    calc 𝔖.D.spacingAt x * ‖A κ z‖ ≤ S.L * 𝔖.D.spacingAt z * ‖A κ z‖ :=
          mul_le_mul_of_nonneg_right hu (norm_nonneg _)
      _ = S.L * (𝔖.D.spacingAt z * ‖A κ z‖) := by ring
      _ ≤ (S.L : ℝ) ^ 2 * τ :=
          mul_le_mul (le_self_pow₀ hL two_ne_zero) (by linarith only [h₁, h₂, p₁])
            (mul_nonneg haz.le (norm_nonneg _)) (by positivity)
  · have h₂ := mul_le_mul_of_nonneg_left
      (norm_le_pi_norm (fun i ↦ gradU (S.spacing 0 : ℂ) U A i z) (ν, κ)) (sq_nonneg (𝔖.D.spacingAt z))
    have h₃ : gradU (S.spacing 0 : ℂ) U A (ν, κ) z = Dfw (S.spacing 0 : ℂ) U ν (A κ) z := rfl
    rw [h₃] at h₂
    rw [le_div_iff₀' (pow_pos ha 2)]
    calc 𝔖.D.spacingAt x ^ 2 * ‖Dfw (S.spacing 0 : ℂ) U ν (A κ) z‖
        ≤ (S.L * 𝔖.D.spacingAt z) ^ 2 * ‖Dfw (S.spacing 0 : ℂ) U ν (A κ) z‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hu 2) (norm_nonneg _)
      _ = (S.L : ℝ) ^ 2 * (𝔖.D.spacingAt z ^ 2 * ‖Dfw (S.spacing 0 : ℂ) U ν (A κ) z‖) := by ring
      _ ≤ (S.L : ℝ) ^ 2 * τ := mul_le_mul_of_nonneg_left (by linarith only [h₁, h₂, p₂]) (sq_nonneg _)

/-- The cut-off configuration on a bond of `Y`. -/
theorem cutConfig_eq {κ : Fin 4} {z : Site S.size} (hz : z ∈ 𝔖.Y) (hz' : z + unit S.size κ ∈ 𝔖.Y) :
    𝔖.cutConfig U A κ z = expU ((Complex.I * (S.spacing 0 : ℂ)) • A κ z) * U κ z := by
  unfold LocalisedSetting.cutConfig LocalisedSetting.cutForm
  rw [ite_eq_left ⟨hz, hz'⟩, smul_smul]

/-- **The first differences of the affine form at a base**: `a²‖D_{V,ν}g‖ ≤ 70T`. -/
theorem norm_Dfw_cutConfig_le (hg : 𝔖.IsAffineFormAt G U c x T g) (hRM : S.L ≤ R * S.L ^ e)
    (h6 : 6 ≤ S.L ^ 𝔖.D.toDomSeq.sc x) (hT : 0 ≤ T) (hτ : 0 ≤ τ) (hτL : (S.L : ℝ) ^ 2 * τ ≤ 1 / 32)
    (hU : LatticeKappa.IsGField G U) (hW : IsBaseRep 𝔖 hG βd τ U A W) (κ ν : Fin 4) (z : Site S.size) :
    𝔖.D.spacingAt x ^ 2 * ‖Dfw (S.spacing 0 : ℂ) (𝔖.cutConfig U A) ν (g κ) z‖ ≤ 70 * T := by
  have ha := 𝔖.D.spacingAt_pos x
  have h₀ := S.spacing_pos 0
  have hUg := hg.norm_Dfw_le κ ν z
  by_cases hY : z ∈ 𝔖.Y ∧ z + unit S.size ν ∈ 𝔖.Y
  swap
  · have h₁ : 𝔖.cutConfig U A ν z = U ν z := by
      unfold LocalisedSetting.cutConfig LocalisedSetting.cutForm
      rw [ite_eq_right hY, smul_zero, expU_zero, one_mul]
    have h₂ : Dfw (S.spacing 0 : ℂ) (𝔖.cutConfig U A) ν (g κ) z = Dfw (S.spacing 0 : ℂ) U ν (g κ) z := by
      unfold Dfw; rw [h₁]
    rw [h₂]
    linarith only [hUg, hT]
  by_cases hz : dinf z x ≤ S.L ^ 𝔖.D.toDomSeq.sc x
  swap
  · have h₁ : dinf z x ≤ dinf (z + unit S.size ν) x + 1 := by
      have h₁ := dinf_triangle z (z + unit S.size ν) x
      have h₂ := dinf_add_unit z ν
      rw [dinf_comm] at h₂
      omega
    unfold Dfw
    rw [hg.eq_zero κ z (by omega), hg.eq_zero κ (z + unit S.size ν) (by omega)]
    simp only [Ad, mul_zero, zero_mul, sub_zero, smul_zero, norm_zero]
    positivity
  obtain ⟨hA, -⟩ := norm_base_le (x := x) hRM hτ hW hY.1 hz ν ν
  have hs : S.spacing 0 * ((S.L : ℝ) ^ 2 * τ / 𝔖.D.spacingAt x) ≤ 1 / 32 := by
    refine le_trans (mul_le_mul_of_nonneg_right (S.spacing_monotone (Nat.zero_le _) :
      S.spacing 0 ≤ 𝔖.D.spacingAt x) (by positivity)) ?_
    exact (mul_div_cancel₀ _ ha.ne').le.trans hτL
  have h₁ := norm_Dfw_base_sub_le (G := G) (V := 𝔖.cutConfig U A) (S := A) hU h₀ hs hA (cutConfig_eq hY.1 hY.2)
    (g κ)
  have h₂ := norm_le_norm_add_norm_sub' (Dfw (S.spacing 0 : ℂ) (𝔖.cutConfig U A) ν (g κ) z)
    (Dfw (S.spacing 0 : ℂ) U ν (g κ) z)
  have h₃ := hg.norm_le κ (z + unit S.size ν)
  have h₄ : 𝔖.D.spacingAt x ^ 2 * (8 * ((S.L : ℝ) ^ 2 * τ / 𝔖.D.spacingAt x) * ‖g κ (z + unit S.size ν)‖) =
      8 * ((S.L : ℝ) ^ 2 * τ) * (𝔖.D.spacingAt x * ‖g κ (z + unit S.size ν)‖) := by field_simp
  have h₅ : 8 * ((S.L : ℝ) ^ 2 * τ) * (𝔖.D.spacingAt x * ‖g κ (z + unit S.size ν)‖) ≤
      8 * (1 / 32) * (10 * T) := by gcongr
  have h₆ := mul_le_mul_of_nonneg_left (h₂.trans (add_le_add le_rfl h₁)) (sq_nonneg (𝔖.D.spacingAt x))
  rw [mul_add, h₄] at h₆
  linarith only [h₆, h₅, hUg, hT]

/-- **The second differences of the affine form at a base**: `a³‖D_{V,ν}D_{V,i}g‖ ≤ 800T` at a site `z` whose
bonds in the directions `ν` and `i` and whose bond in the direction `i` at `z + e_ν` lie in `Y`. -/
theorem norm_Dfw_Dfw_cutConfig_le (hg : 𝔖.IsAffineFormAt G U c x T g) (hRM : S.L ≤ R * S.L ^ e)
    (h6 : 6 ≤ S.L ^ 𝔖.D.toDomSeq.sc x) (hT : 0 ≤ T) (hτ : 0 ≤ τ) (hτL : (S.L : ℝ) ^ 2 * τ ≤ 1 / 32)
    (hU : LatticeKappa.IsGField G U) (hW : IsBaseRep 𝔖 hG βd τ U A W) (κ ν i : Fin 4) {z : Site S.size}
    (hz₁ : z ∈ 𝔖.Y) (hz₂ : z + unit S.size ν ∈ 𝔖.Y) (hz₃ : z + unit S.size i ∈ 𝔖.Y)
    (hz₄ : z + unit S.size ν + unit S.size i ∈ 𝔖.Y) :
    𝔖.D.spacingAt x ^ 3 * ‖Dfw (S.spacing 0 : ℂ) (𝔖.cutConfig U A) ν
      (Dfw (S.spacing 0 : ℂ) (𝔖.cutConfig U A) i (g κ)) z‖ ≤ 800 * T := by
  have ha := 𝔖.D.spacingAt_pos x
  have h₀ := S.spacing_pos 0
  have hstep : ∀ (z : Site S.size) (κ : Fin 4), dinf (z + unit S.size κ) x ≤ dinf z x + 1 ∧
      dinf z x ≤ dinf (z + unit S.size κ) x + 1 := fun z κ ↦ by
    have h₁ := dinf_triangle (z + unit S.size κ) z x
    have h₂ := dinf_triangle z (z + unit S.size κ) x
    have h₃ := dinf_add_unit z κ
    have h₄ := h₃
    rw [dinf_comm] at h₄
    omega
  have k₁ := hstep z ν
  have k₂ := hstep z i
  have k₃ := hstep (z + unit S.size ν) i
  by_cases hz : dinf z x + 1 ≤ S.L ^ 𝔖.D.toDomSeq.sc x
  swap
  · unfold Dfw
    rw [hg.eq_zero κ z (by omega), hg.eq_zero κ (z + unit S.size ν) (by omega),
      hg.eq_zero κ (z + unit S.size i) (by omega), hg.eq_zero κ (z + unit S.size ν + unit S.size i) (by omega)]
    simp only [Ad, mul_zero, zero_mul, sub_zero, smul_zero, norm_zero]
    positivity
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = (S.L : ℝ) ^ 2 * τ := ⟨_, rfl⟩
  have hσ₀ : 0 ≤ σ := by rw [hσ]; positivity
  have a₁ := (norm_base_le (x := x) (z := z) hRM hτ hW hz₁ (by omega) ν ν).1
  obtain ⟨a₂, a₃⟩ := norm_base_le (x := x) (z := z) hRM hτ hW hz₁ (by omega) i ν
  have a₄ := (norm_base_le (x := x) (z := z + unit S.size ν) hRM hτ hW hz₂ (by omega) i ν).1
  rw [← hσ] at a₁ a₂ a₃ a₄ hτL
  have hs : S.spacing 0 * (σ / 𝔖.D.spacingAt x) ≤ 1 / 32 := by
    refine le_trans (mul_le_mul_of_nonneg_right (S.spacing_monotone (Nat.zero_le _) :
      S.spacing 0 ≤ 𝔖.D.spacingAt x) (by positivity)) ?_
    exact (mul_div_cancel₀ _ ha.ne').le.trans hτL
  have m₀ : ∀ w, ‖g κ w‖ ≤ 10 * T / 𝔖.D.spacingAt x := fun w ↦ by
    rw [le_div_iff₀' ha]; exact hg.norm_le κ w
  have m₁ : ∀ j w, ‖Dfw (S.spacing 0 : ℂ) U j (g κ) w‖ ≤ 60 * T / 𝔖.D.spacingAt x ^ 2 := fun j w ↦ by
    rw [le_div_iff₀' (pow_pos ha 2)]; exact hg.norm_Dfw_le κ j w
  have m₂ : ‖Dfw (S.spacing 0 : ℂ) U ν (Dfw (S.spacing 0 : ℂ) U i (g κ)) z‖ ≤
      620 * T / 𝔖.D.spacingAt x ^ 3 := by
    rw [le_div_iff₀' (pow_pos ha 3)]; exact hg.norm_Dfw_Dfw_le κ ν i z
  have key := norm_Dfw_Dfw_base_le (G := G) (V := 𝔖.cutConfig U A) (S := A) hU h₀ hs a₁ a₂ a₄ a₃
    (cutConfig_eq hz₁ hz₂) (cutConfig_eq hz₁ hz₃) (cutConfig_eq hz₂ hz₄) m₀ m₁ m₂
  refine (mul_le_mul_of_nonneg_left key (pow_pos ha 3).le).trans ?_
  have e₁ : 𝔖.D.spacingAt x ^ 3 * (620 * T / 𝔖.D.spacingAt x ^ 3 +
      80 * (σ / 𝔖.D.spacingAt x * (60 * T / 𝔖.D.spacingAt x ^ 2) +
        (σ / 𝔖.D.spacingAt x ^ 2 + (σ / 𝔖.D.spacingAt x) ^ 2) * (10 * T / 𝔖.D.spacingAt x))) =
      620 * T + 5600 * (σ * T) + 800 * (σ * σ * T) := by field_simp; ring
  have p₁ : σ * T ≤ 1 / 32 * T := mul_le_mul_of_nonneg_right hτL hT
  have p₂ : σ * σ * T ≤ 1 / 32 * (1 / 32) * T :=
    mul_le_mul_of_nonneg_right (mul_le_mul hτL hτL hσ₀ (by norm_num)) hT
  rw [e₁]
  linarith only [p₁, p₂, hT]

end LocalisedSetting.IsAffineFormAt

end CoreLean.WilsonLoop
