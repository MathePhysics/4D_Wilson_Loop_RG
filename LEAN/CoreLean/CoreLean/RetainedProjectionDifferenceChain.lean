module

public import CoreLean.RetainedProjectionDifferenceBlocks

@[expose] public section

/-! A separated three-factor chain with both an endpoint and a gap gain. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SmallFieldBlocks SFBounds BlockCalc
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom}
local notation "Form[" N "]" => Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ
local notation "a" => SequenceAverages.a0 S
local notation "spacing[" y "]" => (a * aB S y)
local notation "eps" => (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))

/-- In a chain through either complementary cutoff, one quarter of
the common rate is available for the gap and one quarter for the
distance between the endpoints. -/
theorem retained_projection_separated_chain
    (y p : Bp S) (I J : Finset (Bp S)) {ρ cSum D : ℝ} {m : ℤ}
    (hρ : 0 ≤ ρ) (hm : m.natAbs ≤ 2)
    (hε : 6 * eps ≤ ρ / 4)
    (hSum : ∀ z : Bp S, ∑ w : Bp S, Real.exp (-(ρ / 4 * dB S z w)) ≤ cSum)
    (hFar : ∀ u ∈ I, ∀ v ∈ J, D ≤ dB S y u + dB S u v + dB S v p) :
    (∑ u ∈ I, ∑ v ∈ J, Real.exp (-(ρ * dB S y u)) * spacing[u]^(-4 : ℤ) *
      Real.exp (-(ρ * dB S u v)) * spacing[v]^m * Real.exp (-(ρ * dB S v p))) ≤
    cSum^2 * (S.L : ℝ)^6 * spacing[y]^(-4 + m) *
      Real.exp (-(ρ / 4 * D)) * Real.exp (-(ρ / 4 * dB S y p)) := by
  classical
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL0 := zero_le_one.trans hL
  have he : 0 ≤ eps := div_nonneg (Real.log_nonneg hL) S.RMS_pos.le
  have ha := SequenceAverages.a0_pos S
  have hpos (z : Bp S) : 0 < spacing[z] := mul_pos ha (aB_pos S z)
  have hnon := dB_nonneg S
  have hUp (u v : Bp S) : spacing[v] ≤ S.L * spacing[u] * Real.exp (eps * dB S u v) := by
    exact (mul_le_mul_of_nonneg_left (aB_up S u v) ha.le).trans_eq (by ring)
  have hDn (u v : Bp S) : spacing[v]⁻¹ ≤ S.L * spacing[u]⁻¹ * Real.exp (eps * dB S u v) := by
    rw [mul_inv, mul_inv]
    exact (mul_le_mul_of_nonneg_left (aB_dn S u v) (inv_nonneg.mpr ha.le)).trans_eq (by ring)
  have hPower (k : ℤ) (u v : Bp S) := zpow_ratio_le hpos hnon hL he hUp hDn k u v
  let B := (S.L : ℝ)^6 * spacing[y]^(-4 + m) * Real.exp (-(ρ / 4 * D)) *
    Real.exp (-(ρ / 4 * dB S y p))
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hL0 _) (zpow_pos (hpos y) _).le)
      (Real.exp_pos _).le) (Real.exp_pos _).le
  have hc : 0 ≤ cSum := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hSum y)
  have hRow (u : Bp S) (A : Finset (Bp S)) :
      (∑ v ∈ A, Real.exp (-(ρ / 4 * dB S u v))) ≤ cSum :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => (Real.exp_pos _).le).trans
      (hSum u)
  have hEntry (u : Bp S) (hu : u ∈ I) (v : Bp S) (hv : v ∈ J) :
      Real.exp (-(ρ * dB S y u)) * spacing[u]^(-4 : ℤ) *
        Real.exp (-(ρ * dB S u v)) * spacing[v]^m * Real.exp (-(ρ * dB S v p)) ≤
      B * Real.exp (-(ρ / 4 * dB S y u)) * Real.exp (-(ρ / 4 * dB S u v)) := by
    have hA := hPower (-4) y u
    rw [show (-4 : ℤ).natAbs = 4 by norm_num, Nat.cast_ofNat] at hA
    have hM := hPower m y v
    have hPow : (S.L : ℝ)^m.natAbs ≤ (S.L : ℝ)^2 := pow_le_pow_right₀ hL hm
    have hm' : (m.natAbs : ℝ) ≤ 2 := by exact_mod_cast hm
    have hDst := S.dF_triangle y.1 u.1 v.1
    have hMix : (m.natAbs : ℝ) * eps * dB S y v ≤
        2 * eps * (dB S y u + dB S u v) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm' he) (hnon _ _)).trans
        (mul_le_mul_of_nonneg_left hDst (by positivity))
    have hV : spacing[v]^m ≤ (S.L : ℝ)^2 * spacing[y]^m *
        Real.exp (2 * eps * (dB S y u + dB S u v)) := by
      refine hM.trans (mul_le_mul (mul_le_mul_of_nonneg_right hPow (zpow_pos (hpos y) _).le)
        (Real.exp_le_exp.mpr hMix) (Real.exp_pos _).le ?_)
      exact mul_nonneg (pow_nonneg hL0 _) (zpow_pos (hpos y) _).le
    let s := dB S y u
    let t := dB S u v
    let w := dB S v p
    have hs : 0 ≤ s := hnon _ _
    have ht : 0 ≤ t := hnon _ _
    have hw : 0 ≤ w := hnon _ _
    have hEnd : dB S y p ≤ s + t + w :=
      (S.dF_triangle y.1 v.1 p.1).trans (add_le_add hDst le_rfl)
    have hGap : D ≤ s + t + w := hFar u hu v hv
    have hGain : -(ρ * s) + 4 * eps * s - ρ * t + 2 * eps * (s + t) - ρ * w ≤
        -(ρ / 4 * D) - ρ / 4 * dB S y p - ρ / 4 * s - ρ / 4 * t := by
      have h1 := mul_le_mul_of_nonneg_right hε hs
      have h2 := mul_le_mul_of_nonneg_right (show 2 * eps ≤ ρ / 4 by linarith only [he, hε]) ht
      have h3 := mul_le_mul_of_nonneg_left hEnd (show 0 ≤ ρ / 4 by positivity)
      have h4 := mul_le_mul_of_nonneg_left hGap (show 0 ≤ ρ / 4 by positivity)
      have h5 := mul_nonneg hρ hw
      nlinarith only [h1, h2, h3, h4, h5]
    calc
      _ ≤ Real.exp (-(ρ * s)) * ((S.L : ℝ)^4 * spacing[y]^(-4 : ℤ) *
            Real.exp (4 * eps * s)) * Real.exp (-(ρ * t)) *
          ((S.L : ℝ)^2 * spacing[y]^m * Real.exp (2 * eps * (s + t))) * Real.exp (-(ρ * w)) := by
        gcongr
        exact (zpow_pos (hpos v) _).le
      _ = (S.L : ℝ)^6 * spacing[y]^(-4 + m) *
          Real.exp (-(ρ * s) + 4 * eps * s - ρ * t + 2 * eps * (s + t) - ρ * w) := by
        rw [zpow_add₀ (hpos y).ne']
        simp only [sub_eq_add_neg, Real.exp_add]
        ring
      _ ≤ (S.L : ℝ)^6 * spacing[y]^(-4 + m) *
          Real.exp (-(ρ / 4 * D) - ρ / 4 * dB S y p - ρ / 4 * s - ρ / 4 * t) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hGain)
          (mul_nonneg (pow_nonneg hL0 _) (zpow_pos (hpos y) _).le)
      _ = _ := by dsimp only [B, s, t]; simp only [sub_eq_add_neg, Real.exp_add]; ring
  calc
    _ ≤ ∑ u ∈ I, ∑ v ∈ J, B * Real.exp (-(ρ / 4 * dB S y u)) * Real.exp (-(ρ / 4 * dB S u v)) :=
      Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => hEntry u hu v hv
    _ ≤ ∑ u ∈ I, B * Real.exp (-(ρ / 4 * dB S y u)) * cSum := by
      refine Finset.sum_le_sum fun u _ => ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hRow u J) (by positivity)
    _ = (B * cSum) * ∑ u ∈ I, Real.exp (-(ρ / 4 * dB S y u)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hRow y I) (by positivity)).trans_eq
      (by dsimp only [B]; ring)

/-- Compose the three pointwise factors after selecting their allowed
intermediate blocks. The outer orders cover both signed and plain factors. -/
theorem retained_projection_three_factors {N : ℕ}
    (y p : Bp S) (I J : Finset (Bp S)) (L M R : Form[N] → Form[N]) (g : Form[N])
    {bL bM bR ρ cSum D : ℝ} {l r : ℤ}
    (hbL : 0 ≤ bL) (hbM : 0 ≤ bM) (hbR : 0 ≤ bR)
    (hρ : 0 ≤ ρ) (hr : r.natAbs ≤ 2) (hε : 6 * eps ≤ ρ / 4)
    (hSum : ∀ z : Bp S, ∑ w : Bp S, Real.exp (-(ρ / 4 * dB S z w)) ≤ cSum)
    (hFar : ∀ u ∈ I, ∀ v ∈ J, D ≤ dB S y u + dB S u v + dB S v p)
    (hL : nrmB S (L (M (R g))) y ≤ bL * spacing[y]^l *
      ∑ u ∈ I, Real.exp (-(ρ * dB S y u)) * nrmB S (M (R g)) u)
    (hM : ∀ u ∈ I, nrmB S (M (R g)) u ≤ bM * spacing[u]^(-4 : ℤ) *
      ∑ v ∈ J, Real.exp (-(ρ * dB S u v)) * nrmB S (R g) v)
    (hR : ∀ v ∈ J, nrmB S (R g) v ≤
      bR * spacing[v]^r * Real.exp (-(ρ * dB S v p)) * ‖g‖) :
    nrmB S (L (M (R g))) y ≤ cSum^2 * (S.L : ℝ)^6 * (bL * bM * bR) *
      Real.exp (-(ρ / 4 * D)) * spacing[y]^(l + (-4 + r)) *
      Real.exp (-(ρ / 4 * dB S y p)) * ‖g‖ := by
  classical
  let A := bL * spacing[y]^l
  let Q := bM * bR * ‖g‖
  let k (u v : Bp S) := Real.exp (-(ρ * dB S y u)) * spacing[u]^(-4 : ℤ) *
    Real.exp (-(ρ * dB S u v)) * spacing[v]^r * Real.exp (-(ρ * dB S v p))
  have ha (z : Bp S) : 0 < spacing[z] := mul_pos (SequenceAverages.a0_pos S) (aB_pos S z)
  have hA : 0 ≤ A := mul_nonneg hbL (zpow_pos (ha y) _).le
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hOne (u : Bp S) (hu : u ∈ I) :
      Real.exp (-(ρ * dB S y u)) * nrmB S (M (R g)) u ≤
        Q * ∑ v ∈ J, k u v := by
    refine (mul_le_mul_of_nonneg_left (hM u hu) (Real.exp_pos _).le).trans ?_
    have h := Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hR v hv)
      (Real.exp_pos (-(ρ * dB S u v))).le
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
      (mul_nonneg hbM (zpow_pos (ha u) _).le)) (Real.exp_pos _).le).trans_eq ?_
    dsimp only [Q, k]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  refine hL.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u hu => hOne u hu) hA).trans ?_)
  rw [← Finset.mul_sum, ← mul_assoc]
  have hK := retained_projection_separated_chain y p I J hρ hr hε hSum hFar
  refine (mul_le_mul_of_nonneg_left hK (mul_nonneg hA hQ)).trans_eq ?_
  dsimp only [A, Q]
  simp only [zpow_add₀ (ha y).ne']
  ring

end

end CoreLean.WalkLocal
