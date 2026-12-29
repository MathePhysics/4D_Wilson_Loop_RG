module

public import CoreLean.WilsonLoop.Core.AxialSmallnessOp
public import CoreLean.WilsonLoop.Core.CentralBondClose
public import CoreLean.WilsonLoop.Core.LinfDist
public import CoreLean.WilsonLoop.Core.RegularFields
public import CoreLean.WilsonLoop.Lattice.AxialGauge

/-!
# A field with small plaquettes in a box extends to the torus with small plaquettes

A gauge field whose plaquettes in the ball of radius `ρ` about a site are at most `η` agrees on the
bonds of the ball with a field all of whose plaquettes are at most `24 ρ √N η`: in the axial gauge of
the ball its bonds are within `6 ρ √N η` of `1`, and in this gauge the extension is `1` on the other
bonds.  If the ball is the whole torus, the field is its own extension.

The Core uses at a failed test the background of the whole term, which is regular only if the
fields outside the component are.  This extension gives a regular background which reads the fields
near the test only.

## Main statements

* `CoreLean.WilsonLoop.exists_eqOnBondsIn_siteBox_plaqDev_le`: the extension.

## References

* Core, `lem:step-component-factor`, `lem:component-configurations`, `lem:deviation-test-action`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticePaths

variable {N m : ℕ} [NeZero N] [NeZero m] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The box with the sites of the ball of radius `ρ` about `c`. -/
def ballBox (c : Site m) (ρ : ℕ) (hρ : 2 * ρ + 1 < m) : LatticeBox m where
  corner := fun μ ↦ c μ - (ρ : ZMod m)
  side := 2 * ρ
  side_lt := by omega

variable {c : Site m} {ρ : ℕ}

/-- The displacements of the sites of the ball from the corner of its box. -/
theorem val_sub_ballBox_corner_le (hρ : 2 * ρ + 1 < m) {y : Site m} (hy : y ∈ siteBox c ρ)
    (μ : Fin 4) : (y μ - (ballBox c ρ hρ).corner μ).val ≤ 2 * ρ := by
  have h : (y μ - c μ).valMinAbs.natAbs ≤ ρ := dinf_le_iff.1 (mem_siteBox.1 hy) μ
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ (y μ - c μ).valMinAbs + ρ)
  have e : y μ - (ballBox c ρ hρ).corner μ = (k : ZMod m) := by
    have h1 : (((y μ - c μ).valMinAbs + ρ : ℤ) : ZMod m) = ((k : ℤ) : ZMod m) := congrArg _ hk
    rw [Int.cast_add, ZMod.coe_valMinAbs, Int.cast_natCast, Int.cast_natCast] at h1
    rw [← h1, ballBox]
    ring
  rw [e, ZMod.val_natCast_of_lt (by omega)]
  omega

/-- The sites of the box lie in the ball. -/
theorem mem_siteBox_of_mem_ballBox (hρ : 2 * ρ + 1 < m) {y : Site m}
    (hy : y ∈ (ballBox c ρ hρ).sites) : y ∈ siteBox c ρ := by
  obtain ⟨k, hk, rfl⟩ := hy
  refine mem_siteBox.2 (dinf_le_iff.2 fun μ ↦ ?_)
  have e : ofs (ballBox c ρ hρ).corner k μ - c μ = ((k μ - ρ : ℤ) : ZMod m) := by
    simp only [ofs, ballBox, Pi.add_apply]
    push_cast
    ring
  have h1 := hk μ
  simp only [ballBox, Pi.zero_apply, Nat.cast_mul, Nat.cast_ofNat] at h1
  rw [e]
  exact (cd_intCast_le _).trans (by omega)

/-- A bond with both ends in the ball is a bond of the box, whose side is less than the period by
two at least. -/
theorem isBond_ballBox (hρ : 2 * ρ + 1 < m) {y : Site m} {ν : Fin 4} (hy : y ∈ siteBox c ρ)
    (hy' : y + unit m ν ∈ siteBox c ρ) : (ballBox c ρ hρ).IsBond ⟨y, ν, true⟩ := by
  have h1 := val_sub_ballBox_corner_le hρ hy
  refine ⟨fun μ ↦ ((y μ - (ballBox c ρ hρ).corner μ).val : ℤ), fun μ ↦ ⟨Int.natCast_nonneg _,
    Int.ofNat_le.2 (h1 μ)⟩, fun μ ↦ ?_, ?_⟩
  · by_cases hμ : μ = ν
    · subst hμ
      have h2 := val_sub_ballBox_corner_le hρ hy' μ
      have e : (y + unit m μ) μ - (ballBox c ρ hρ).corner μ =
          (((y μ - (ballBox c ρ hρ).corner μ).val + 1 : ℕ) : ZMod m) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one, Pi.add_apply]
        simp only [unit, Pi.single_eq_same]
        ring
      have h3 := h1 μ
      rw [e, ZMod.val_natCast_of_lt (by omega)] at h2
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply, ite_true]
      exact ⟨by positivity, by exact_mod_cast h2⟩
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hμ, add_zero, Pi.zero_apply]
      exact ⟨Int.natCast_nonneg _, by exact_mod_cast h1 μ⟩
  · funext μ
    simp only [ofs, Pi.add_apply, Int.cast_natCast, ZMod.natCast_zmod_val]
    ring

/-- **A field with small plaquettes in a ball extends to the torus with small plaquettes**, by a
field which is `1` on the bonds with both ends outside the ball. -/
theorem exists_eqOnBondsIn_siteBox_plaqDev_le (hρ : 1 ≤ ρ) (V : GField G m) {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ p ∈ plaquettesIn (siteBox c ρ), (plaqDev V p : ℝ) ≤ η) :
    ∃ V' : GField G m, EqOnBondsIn (siteBox c ρ) V' V ∧
      (∀ μ, ∀ y ∉ siteBox c ρ, y + unit m μ ∉ siteBox c ρ → V' μ y = 1) ∧
      ∀ p : Site m × Fin 4 × Fin 4, p.2.1 < p.2.2 →
        (plaqDev V' p : ℝ) ≤ 24 * ρ * (Real.sqrt N * η) := by
  classical
  have hN : 1 ≤ Real.sqrt N := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)
  have hρ' : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hNη : 0 ≤ Real.sqrt N * η := mul_nonneg (Real.sqrt_nonneg _) hη
  rcases Nat.lt_or_ge (2 * ρ + 1) m with hm | hm
  swap
  · -- the ball is the torus
    have hu : ∀ x, x ∈ siteBox c ρ := fun x ↦ mem_siteBox.2 (dinf_le_iff.2 fun μ ↦
      (cd_le_half _).trans (by omega))
    refine ⟨V, fun _ _ ↦ rfl, fun _ y hy ↦ absurd (hu y) hy, fun p hp ↦ (h p (mem_plaquettesIn.2 ⟨hp, fun x _ ↦ hu x⟩)).trans ?_⟩
    have h1 := mul_le_mul_of_nonneg_right hN hη
    have h2 := mul_le_mul_of_nonneg_right hρ' hNη
    linarith only [h1, h2, hNη]
  -- the plaquettes of the box
  set B := ballBox c ρ hm with hB
  have hU : PlaqBound V.toConfig B.sites (Real.sqrt N * η) := fun μ ν x hμν hx ↦ by
    have hc : plaqCorners x μ ν ⊆ siteBox c ρ := fun w hw ↦ by
      simp only [plaqCorners, mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      exacts [mem_siteBox_of_mem_ballBox hm hx.1, mem_siteBox_of_mem_ballBox hm hx.2.1,
        mem_siteBox_of_mem_ballBox hm hx.2.2.1, mem_siteBox_of_mem_ballBox hm hx.2.2.2]
    refine (norm_plaq_sub_one_le_sqrt_mul_plaqDev V (x, μ, ν)).trans
      (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    rcases lt_or_gt_of_ne hμν with hlt | hlt
    · exact h _ (mem_plaquettesIn.2 ⟨hlt, hc⟩)
    · rw [← plaqDev_swap]
      exact h _ (mem_plaquettesIn.2 ⟨hlt, plaqCorners_comm x μ ν ▸ hc⟩)
  -- the field which is that of the axial gauge on the bonds of the ball and `1` on the others
  set u : Site m → G.carrier := fun y ↦ if y ∈ siteBox c ρ then B.axialGauge V y else 1 with hu
  set W : GField G m := fun μ y ↦
    if y ∈ siteBox c ρ ∧ y + unit m μ ∈ siteBox c ρ then V.gauge u μ y else 1 with hW
  have hWn : ∀ σ w, ‖((W σ w : GLN) : Mat) - (((1 : GField G m) σ w : G.carrier) : GLN)‖ ≤
      6 * ρ * (Real.sqrt N * η) := fun σ w ↦ by
    by_cases hw : w ∈ siteBox c ρ ∧ w + unit m σ ∈ siteBox c ρ
    · have h1 := LatticeBox.norm_axialGauge_smul_val_sub_one_le hU (isBond_ballBox hm hw.1 hw.2)
      rw [GField.val_pos] at h1
      have h2 : W σ w = (B.axialGauge V • V) σ w := by
        refine (ite_eq_left hw).trans ?_
        change u w * V σ w * (u (w + unit m σ))⁻¹ = _
        simp only [hu, ite_eq_left hw.1, ite_eq_left hw.2]
        rfl
      rw [h2]
      refine le_trans h1 (le_of_eq ?_)
      rw [hB, ballBox]
      push_cast
      ring
    · have h2 : W σ w = 1 := ite_eq_right hw
      rw [h2]
      refine (le_of_eq ?_).trans (by positivity : (0 : ℝ) ≤ 6 * ρ * (Real.sqrt N * η))
      exact (congrArg norm (sub_self _)).trans norm_zero
  refine ⟨W.gauge u⁻¹, fun b hb ↦ ?_, fun μ y hy hy' ↦ ?_, fun p _ ↦ ?_⟩
  · have hb' := mem_bondsIn.1 hb
    have e : V = (V.gauge u).gauge u⁻¹ := by
      rw [GField.gauge_gauge, inv_mul_cancel, GField.gauge_one]
    conv_rhs => rw [e]
    exact (GField.gauge_apply_eq_iff _ _ _ _ _).2 (ite_eq_left hb')
  · change (u y)⁻¹ * W μ y * ((u (y + unit m μ))⁻¹)⁻¹ = 1
    have h1 : W μ y = 1 := ite_eq_right fun h1 ↦ hy h1.1
    simp only [hu, h1, ite_eq_right hy, ite_eq_right hy', inv_one, mul_one]
  · rw [plaqDev_gauge]
    refine (plaqDev_le_add_four_mul (V := 1) fun σ w _ _ ↦ hWn σ w).trans (le_of_eq ?_)
    rw [plaqDev_one, NNReal.coe_zero]
    ring

end CoreLean.WilsonLoop

end

end
