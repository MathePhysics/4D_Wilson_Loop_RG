module

public import CoreLean.WilsonLoop.Core.TwoRunMovedAverage
import CoreLean.WilsonLoop.Core.GradientMeanAverage
import CoreLean.WilsonLoop.Core.TwoRunMovedRemainder

/-!
# The field and the gradient of the moved field at a site

The field `Y_V(ξ) = Q₁ξ + a₀⁻¹C(V; a₋₁ξ)` of Supplement `eq:moved-average-field` and its covariant
gradient at a site of the coarse lattice are bounded by the field and the gradient of `ξ` near the
centre of the block of the site.

## Main statements

* `MultiscaleAverages.exists_sample_firstMovedField_le`:
  `t ‖Y_V(ξ)_κ(y)‖ + t² ‖(D_{M(V),κ'} Y_V(ξ)_κ)(y)‖ ≤ C ϱ` for all `κ`, `κ'`, if the plaquettes of
  `V` are at most `ϱ (a/t)²` and the same sum for `ξ` is at most `ϱ`, within `6L` of the centre.

## Implementation notes

The linear part is bounded by `exists_norm_Qstep_le_of_plaqBoundHS` and
`exists_norm_Dfw_Qstep_le_of_plaqBoundHS`, which read the cube of half-width `6L`, and the remainder
by `exists_norm_grad_firstRemainder_le`. The directions `κ = κ'` are included.

## References

Supplement `lem:moved-average`(iii), `eq:moved-average-field`, `lem:regular-averages`(ii),
`lem:artefact-increment`.
-/

public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.MultiscaleAverages

open Blocks LatticePaths RegularAverages RelativeAverage BlockHolonomies Transports LatticeKappa

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "toRunA" => Site.cast (nn_succ_succ _ _ _ 0)
local notation "M₁" => firstAverage (fun _ ↦ True) (fun W ↦ LogM (W : Mat))

/-- **The moved field and its gradient at a site** (Supplement `lem:moved-average`(iii) and
`lem:regular-averages`(ii), for the condition on `Y_V(ξ)` in `lem:artefact-increment`). Here `a` is
the fine spacing, `La ≤ t`, and `L = 2h + 1`. If within `6L` of the centre of the block of `y` the
plaquettes of `V` are at most `ϱ (a/t)²` and `t ‖ξ‖ + t² ‖∇_V ξ‖ ≤ ϱ`, then the moved field
satisfies at `y` the second bound with `C ϱ` and the transports of the average `M(V)`. -/
theorem exists_sample_firstMovedField_le [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k : ℕ},
      2 * (6 * ((2 * h + 1 : ℕ) : ℤ)) + 2 ≤ nn h m (k + 1) 0 →
      ∀ (V : Config N (nn h m (k + 1) 0)), IsGField G V →
      ∀ (ξ : Form1 N (nn h m (k + 1) 0)) {a t ρ : ℝ}, 0 < a → ((2 * h + 1 : ℕ) : ℝ) * a ≤ t →
      0 ≤ ρ → ρ ≤ c → ∀ (y : Site (nn h m (k + 1) 1)),
      (∀ κ κ' z, dinf z (up h m (k + 1) 0 y) ≤ 6 * (2 * h + 1) →
        hs (((plaq V κ κ' z : GLN) : Mat) - 1) ≤ ρ * (a / t) ^ 2) →
      (∀ κ κ' z, dinf z (up h m (k + 1) 0 y) ≤ 6 * (2 * h + 1) →
        t * ‖ξ κ z‖ + t ^ 2 * ‖Dfw (a : ℂ) V κ' (ξ κ) z‖ ≤ ρ) →
      ∀ κ κ', t * ‖firstMovedField V a ξ κ (toRunA y)‖ +
        t ^ 2 * ‖Dfw ((((2 * h + 1 : ℕ) : ℝ) * a : ℝ) : ℂ) (M₁ V) κ' (firstMovedField V a ξ κ)
          (toRunA y)‖ ≤ C * ρ := by
  obtain ⟨c₁, C₁, hc₁, hC₁, Hsup⟩ := exists_norm_Qstep_le_of_plaqBoundHS G hG h
  obtain ⟨c₂, C₂, hc₂, hC₂, Hgrad⟩ := exists_norm_Dfw_Qstep_le_of_plaqBoundHS G hG h
  obtain ⟨c₃, C₃, hc₃, hC₃, Hrem⟩ := exists_norm_grad_firstRemainder_le G hG h hh
  refine ⟨min (min c₁ c₂) (min c₃ 1), (1 + C₁) + (1 + C₂) + 2 * C₃, by positivity,
    by positivity, ?_⟩
  intro m k hn V hV ξ a t ρ ha hat hρ hρc y hP hξ κ κ'
  obtain ⟨⟨hρ₁, hρ₂⟩, hρ₃, hρ₄⟩ : (ρ ≤ c₁ ∧ ρ ≤ c₂) ∧ ρ ≤ c₃ ∧ ρ ≤ 1 := by
    simpa only [le_min_iff] using hρc
  have hmk : 1 ≤ m + k := by
    by_contra! h₀
    obtain ⟨rfl, rfl⟩ : m = 0 ∧ k = 0 := by omega
    simp only [nn, zero_add, Nat.sub_zero, pow_one] at hn
    omega
  set L : ℝ := ((2 * h + 1 : ℕ) : ℝ) with hL
  have hL₁ : 1 ≤ L := by rw [hL]; exact_mod_cast Nat.le_add_left 1 (2 * h)
  have ht : 0 < t := (mul_pos (by positivity) ha).trans_le hat
  have hq : a / t ≤ 1 := (div_le_one ht).2 ((le_mul_of_one_le_left ha.le hL₁).trans hat)
  have hqL : L * a / t ≤ 1 := (div_le_one ht).2 hat
  have hq' : a / t ≤ L * a / t := by
    rw [mul_div_assoc]
    exact le_mul_of_one_le_left (by positivity) hL₁
  set y₀ := up h m (k + 1) 0 y
  set R := boxR y₀ (fun _ ↦ -(6 * ((2 * h + 1 : ℕ) : ℤ))) (fun _ ↦ 6 * ((2 * h + 1 : ℕ) : ℤ))
  set ω := ρ * (a / t) ^ 2 with hω
  have hω₀ : 0 ≤ ω := by positivity
  have hω₁ : ω ≤ ρ := mul_le_of_le_one_right hρ (pow_le_one₀ (by positivity) hq)
  have hbox {z} (hz : z ∈ R) : dinf z y₀ ≤ 6 * (2 * h + 1) :=
    dinf_le_of_mem_boxR_of_bounds hz fun _ ↦ by push_cast; omega
  have hξ₁ (i z) (hz : dinf z y₀ ≤ 6 * (2 * h + 1)) : ‖ξ i z‖ ≤ ρ / t :=
    (le_div_iff₀' ht).2 (le_of_add_le_of_nonneg_left (hξ i 0 z hz) (by positivity))
  have hξ₂ (i j z) (hz : dinf z y₀ ≤ 6 * (2 * h + 1)) :
      t ^ 2 * ‖Dfw (a : ℂ) V j (ξ i) z‖ ≤ ρ :=
    le_of_add_le_of_nonneg_right (hξ i j z hz) (by positivity)
  have ha₀ : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb₀ : ((L * a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : L * a ≠ 0)
  have hVξ (i z) (hz : z ∈ R) (_ : z + unit _ i ∈ R) : V i z ∈ G.carrier ∧ ‖ξ i z‖ ≤ ρ / t :=
    ⟨hV i z, hξ₁ i z (hbox hz)⟩
  have hPR : PlaqBoundHS V R ω := fun i j z hz ↦ hP i j z (hbox hz.1)
  -- the linear part
  have hsup := Hsup (Nat.succ_pos k) hn hVξ hω₀ (hω₁.trans hρ₁) (by positivity) hPR κ
  have hgrad := Hgrad (Nat.succ_pos k) hn hVξ hω₀ (hω₁.trans hρ₂) (by positivity) hPR
    (V' := Mcfg h m (k + 1) (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) 0 V) (μ := κ') (ν := κ)
    (K := a * (ρ / t ^ 2)) (Mcfg_LogM h m (k + 1) 0 V κ' y) fun z hz ↦ by
      rw [WalkLocal.Dfw_one_eq ha₀, norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
      exact mul_le_mul_of_nonneg_left ((le_div_iff₀' (by positivity)).2
        (hξ₂ κ κ' z (hbox hz.1))) ha.le
  rw [WalkLocal.Dfw_one_eq hb₀, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)] at hgrad
  -- the remainder
  have hωc₃ : ω ≤ c₃ * (L * a / t) := by
    have h₁ : ω ≤ ρ * (a / t) := by
      rw [hω, sq]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hq) hρ
    exact h₁.trans (mul_le_mul hρ₃ hq' (by positivity) hc₃.le)
  have hboxes {z} (hz : z ∈ Set.union (boxR y₀ (loD h) (hiD h κ κ))
      (boxR (cPlus y₀ κ' h) (loD h) (hiD h κ κ))) : dinf z y₀ ≤ 6 * (2 * h + 1) := by
    refine (dinf_le_of_mem_boxR_union_cPlus_ite hz).trans ?_
    split_ifs <;> omega
  obtain ⟨-, hr₁, hr₂⟩ := Hrem hmk V hV a t ρ ω ha hat hρ
    ((mul_le_of_le_one_left hρ hq).trans hρ₃) hωc₃ ξ κ κ' y
    (fun i j z hz ↦ hP i j z (hboxes hz.1))
    (fun i z hz _ ↦ (le_div_iff₀' ht).1 (hξ₁ i z (hboxes hz)))
    fun i z hz ↦ hξ₂ i κ' z (hboxes hz.1)
  have hLinv : L⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hL₁)
  have hsmall : C₃ * L⁻¹ ^ 2 * (L * a / t) * ρ ^ 2 ≤ C₃ * ρ := by
    calc C₃ * L⁻¹ ^ 2 * (L * a / t) * ρ ^ 2 ≤ C₃ * 1 * 1 * (1 * ρ) := by
          rw [sq ρ]; gcongr
      _ = C₃ * ρ := by ring
  -- the sum of the two parts
  have e₁ : firstMovedField V (a : ℂ) ξ = firstQ V ξ + firstRemainder V a ξ :=
    firstMovedField_eq V (a : ℂ) ξ ha₀
  have e₂ : firstQ V ξ κ (toRunA y) = Qstep h m (k + 1) 0 V ξ κ y := by
    rw [firstQ_apply, Form1.castₗ_apply]
    exact Form1.cast_apply_cast _ _ _ _
  have e₃ : Dfw ((L * a : ℝ) : ℂ) (M₁ V) κ' (firstMovedField V a ξ κ) (toRunA y) =
      Dfw ((L * a : ℝ) : ℂ) (Mcfg h m (k + 1) (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) 0 V) κ'
          (Qstep h m (k + 1) 0 V ξ κ) y +
        gradU ((2 * h + 1 : ℕ) * (a : ℂ)) (M₁ V) (firstRemainder V a ξ) (κ', κ) (toRunA y) := by
    have hadd := RetainedSmallField.gradU_add_smul ((L * a : ℝ) : ℂ) (M₁ V) (firstQ V ξ)
      (firstRemainder V a ξ) 1 (κ', κ) (toRunA y)
    have hcast : gradU ((L * a : ℝ) : ℂ) (M₁ V) (firstQ V ξ) (κ', κ) (toRunA y) = _ :=
      WilsonLoop.Dfw_cast _ _ _ (Qstep h m (k + 1) 0 V ξ) κ' κ y
    have hb : ((L * a : ℝ) : ℂ) = (2 * h + 1 : ℕ) * (a : ℂ) := by rw [hL]; push_cast; rfl
    rw [one_smul, one_smul, hcast, ← e₁] at hadd
    rw [← hb]
    exact hadd
  have h₁ : t * ‖firstMovedField V a ξ κ (toRunA y)‖ ≤ (1 + C₁ + C₃) * ρ := by
    rw [e₁, Pi.add_apply, Pi.add_apply, e₂]
    have hlin : t * (ρ / t + C₁ * ω * (ρ / t)) ≤ (1 + C₁) * ρ := by
      calc t * (ρ / t + C₁ * ω * (ρ / t)) = (1 + C₁ * ω) * ρ := by field_simp
        _ ≤ (1 + C₁ * 1) * ρ := by gcongr; exact hω₁.trans hρ₄
        _ = (1 + C₁) * ρ := by rw [mul_one]
    calc _ ≤ t * (‖Qstep h m (k + 1) 0 V ξ κ y‖ + ‖firstRemainder V a ξ κ (toRunA y)‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) ht.le
      _ ≤ (1 + C₁) * ρ + C₃ * ρ := by
          rw [mul_add]
          exact add_le_add ((mul_le_mul_of_nonneg_left hsup ht.le).trans hlin) (hr₁.trans hsmall)
      _ = _ := by ring
  have h₂ : t ^ 2 * ‖Dfw ((L * a : ℝ) : ℂ) (M₁ V) κ' (firstMovedField V a ξ κ) (toRunA y)‖ ≤
      (1 + C₂ + C₃) * ρ := by
    have hlin : t ^ 2 * ((L * (a * (ρ / t ^ 2)) + C₂ * ω * (ρ / t)) / (L * a)) ≤
        (1 + C₂) * ρ := by
      calc _ = ρ + C₂ * (ρ * (a / t / L)) * ρ := by rw [hω]; field_simp
        _ ≤ ρ + C₂ * (1 * 1) * ρ := by
            gcongr
            exact div_le_one_of_le₀ (hq.trans hL₁) (by positivity)
        _ = (1 + C₂) * ρ := by ring
    rw [e₃]
    calc _ ≤ t ^ 2 * (‖Dfw ((L * a : ℝ) : ℂ) (Mcfg h m (k + 1) (fun _ ↦ True)
              (fun W ↦ LogM (W : Mat)) 0 V) κ' (Qstep h m (k + 1) 0 V ξ κ) y‖ +
            ‖gradU ((2 * h + 1 : ℕ) * (a : ℂ)) (M₁ V) (firstRemainder V a ξ) (κ', κ)
              (toRunA y)‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg t)
      _ ≤ (1 + C₂) * ρ + C₃ * ρ := by
          rw [mul_add]
          exact add_le_add ((mul_le_mul_of_nonneg_left ((le_div_iff₀' (by positivity)).2 hgrad)
            (sq_nonneg t)).trans hlin) (hr₂.trans hsmall)
      _ = _ := by ring
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end CoreLean.MultiscaleAverages
