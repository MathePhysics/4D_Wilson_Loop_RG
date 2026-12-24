module

public import CoreLean.NearSecond
public import CoreLean.CubicGradient
public import CoreLean.CubicBound

@[expose] public section

/-! # `prop:near-pairs`, NP23: the second derivative of `𝓗`, the operator `D^*D`

Proof of `prop:near-pairs`, `eq:near-second-derivative`, the third term: "`a_i³‖(D^*DK₂)(x)‖ ⩽ (2B₆/b)
e^{−½δ₂(d_j(y, c_{1,−}) + d_j(y, c_{2,−}))}‖δB₁‖_∞‖δB₂‖_∞`". The same argument as for the value and the gradient
(`near_second_deriv`, `near_second_deriv_sym`), with the continuous linear map `K ↦ (D^*D K)(x)` (`dsX`) and the
second line of the chart's first-derivative bounds (`a³‖(D^*DK)(x)‖ + a³‖(ΔK)(x)‖ ⩽ B₆e^{−δd}‖δB‖`).
* `dsX`, `dsX_apply`, `near_second_deriv_ds`, `near_second_deriv_sym_ds`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators LatticePaths PairConcrete RetainedVariational StepCubes
  WalkLocal SequenceIndex RetainedGauge MultiscaleAverages BlockFormDirichlet SmallFieldBlocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `D^*D` of a form at `x`, `i ↦ (D^*_U D_U K)_i(x)`, as a continuous linear map. -/
def dsX {m : ℕ} [NeZero m] (a : ℂ) (U : Config N m) (x : Site m) : Form1 N m →L[ℂ] (Fin 4 → Mat) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun K i => Ds2 a U (D1 a U K) i x
      map_add' := fun K K' => by
        have e : D1 a U (K + K') = D1 a U K + (1 : ℂ) • D1 a U K' := by
          funext μ ν y; rw [one_smul]; exact D1_add a U K K' μ ν y
        funext i
        rw [e, Ds2_add_smul, one_smul]
        rfl
      map_smul' := fun r K => by
        funext i
        rw [D1_smul_form, Ds2_smul]
        rfl }

omit [NeZero N] in
theorem dsX_apply {m : ℕ} [NeZero m] (a : ℂ) (U : Config N m) (x : Site m) (K : Form1 N m) :
    dsX a U x K = fun i => Ds2 a U (D1 a U K) i x := rfl

/-- **`eq:near-second-derivative`, the term `D^*D`**, one direction (as `near_second_deriv`). -/
theorem near_second_deriv_ds {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {n : ℕ}
    {k : Fin 4 → Fin (stepQ S n)} {j : ℕ} {hj : j ≤ S.k} (c : NearChart S Q n k j hj)
    (B v w : LBond (nearT S Q n k j hj) → Mat) (hBl : ∀ d, B d ∈ G.lieC) (hvl : ∀ d, v d ∈ G.lieC)
    (hwl : ∀ d, w d ∈ G.lieC) (c₂ : LBond (nearT S Q n k j hj)) (hw : ∀ d ≠ c₂, w d = 0) {ρ : ℝ} (hρ : 0 < ρ)
    (hr : ‖B‖ + ρ * ‖v‖ ≤ Q.P.C_d * cubeEps S Q) (y : Bp (nearT S Q n k j hj)) (x : Site (SequenceAverages.N0 S))
    (hx : bc (nearT S Q n k j hj).toDomSeq x = y.val) :
    sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) ^ 3 *
        ‖dsX (aC S) (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
          (nearOne S Q n k j hj)) x (fderiv ℂ (fderiv ℂ (nearφ c)) B v w)‖ ≤
      Q.P.B₆ * Real.exp (-Q.P.δ * (nearT S Q n k j hj).dF y.val (crd (nearT S Q n k j hj) 0 c₂.val.2.1)) *
        ‖w‖ / ρ := by
  obtain ⟨-, hAll⟩ := c.inner
  obtain ⟨a, ha⟩ : ∃ a, a = sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = Real.exp (-Q.P.δ * (nearT S Q n k j hj).dF y.val
    (crd (nearT S Q n k j hj) 0 c₂.val.2.1)) := ⟨_, rfl⟩
  rw [← ha, ← he]
  have hapos : 0 < a := by rw [ha]; exact Lattices.sp_pos (k := S.k) S.Lpos _
  have he0 : 0 ≤ e := by rw [he]; exact (Real.exp_pos _).le
  have hline : ∀ t : ℂ, ‖t‖ ≤ ρ → (∀ d, (B + t • v) d ∈ G.lieC) ∧ ‖B + t • v‖ ≤ Q.P.C_d * cubeEps S Q := fun t ht =>
    ⟨fun d => (G.lieCSubmodule hG).add_mem (hBl d) ((G.lieCSubmodule hG).smul_mem t (hvl d)),
      ((norm_add_le _ _).trans (by rw [norm_smul]; gcongr)).trans hr⟩
  have hφ : ∀ t : ℂ, ‖t‖ ≤ ρ → AnalyticAt ℂ (nearφ c) (B + t • v) := fun t ht =>
    (hAll (B + t • v) (hline t ht).1 (hline t ht).2).1
  have ha3 : 0 < a ^ 3 := by positivity
  have h := NearCauchy.second_deriv_cauchy (nearφ c) B v hρ hφ
    (dsX (aC S) (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
      (nearOne S Q n k j hj)) x) w
    (M := Q.P.B₆ * e * ‖w‖ / a ^ 3) fun t ht => by
      have h1 : a ^ 3 * ‖fun i => Ds2 (aC S) (supportedConfigValue (nearT S Q n k j hj)
            (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) (nearOne S Q n k j hj))
            (D1 (aC S) (supportedConfigValue (nearT S Q n k j hj)
              (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) (nearOne S Q n k j hj))
              (fderiv ℂ (nearφ c) (B + t • v) w)) i x‖ +
          a ^ 3 * ‖fun i => Lap (aC S) (supportedConfigValue (nearT S Q n k j hj)
            (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) (nearOne S Q n k j hj))
            (fderiv ℂ (nearφ c) (B + t • v) w i) x‖ ≤ Q.P.B₆ * e * ‖w‖ := by
        rw [ha, he]
        exact ((hAll (B + t • v) (hline t ht.le).1 (hline t ht.le).2).2.2.2.2 c₂ w hwl hw y).1 x hx |>.2
      rw [le_div_iff₀ ha3, mul_comm]
      have h2 : 0 ≤ a ^ 3 * ‖fun i => Lap (aC S) (supportedConfigValue (nearT S Q n k j hj)
          (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) (nearOne S Q n k j hj))
          (fderiv ℂ (nearφ c) (B + t • v) w i) x‖ := mul_nonneg ha3.le (norm_nonneg _)
      exact le_trans (le_add_of_nonneg_right h2) h1
  rw [div_div] at h
  calc a ^ 3 * ‖dsX (aC S) (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
        (nearOne S Q n k j hj)) x (fderiv ℂ (fderiv ℂ (nearφ c)) B v w)‖ ≤
        a ^ 3 * (Q.P.B₆ * e * ‖w‖ / (a ^ 3 * ρ)) := mul_le_mul_of_nonneg_left h ha3.le
    _ = Q.P.B₆ * e * ‖w‖ / ρ := by field_simp

/-- **`eq:near-second-derivative`, the term `D^*D`**, symmetric (as `near_second_deriv_sym`). -/
theorem near_second_deriv_sym_ds {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {n : ℕ}
    {k : Fin 4 → Fin (stepQ S n)} {j : ℕ} {hj : j ≤ S.k} (c : NearChart S Q n k j hj)
    (B v w : LBond (nearT S Q n k j hj) → Mat) (hBl : ∀ d, B d ∈ G.lieC) (hvl : ∀ d, v d ∈ G.lieC)
    (hwl : ∀ d, w d ∈ G.lieC) (c₁ c₂ : LBond (nearT S Q n k j hj)) (hv : ∀ d ≠ c₁, v d = 0)
    (hw : ∀ d ≠ c₂, w d = 0) (hR : ‖B‖ < Q.P.C_d * cubeEps S Q) (y : Bp (nearT S Q n k j hj))
    (x : Site (SequenceAverages.N0 S)) (hx : bc (nearT S Q n k j hj).toDomSeq x = y.val) :
    sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) ^ 3 *
        ‖dsX (aC S) (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
          (nearOne S Q n k j hj)) x (fderiv ℂ (fderiv ℂ (nearφ c)) B v w)‖ ≤
      Q.P.B₆ * ‖v‖ * ‖w‖ / (Q.P.C_d * cubeEps S Q - ‖B‖) *
        Real.exp (-Q.P.δ * (((nearT S Q n k j hj).dF y.val (crd (nearT S Q n k j hj) 0 c₁.val.2.1) +
          (nearT S Q n k j hj).dF y.val (crd (nearT S Q n k j hj) 0 c₂.val.2.1)) / 2)) := by
  obtain ⟨-, hAll⟩ := c.inner
  obtain ⟨R, hRd⟩ : ∃ R, R = Q.P.C_d * cubeEps S Q - ‖B‖ := ⟨_, rfl⟩
  rw [← hRd]
  have hR0 : 0 < R := by rw [hRd]; linarith only [hR]
  have hM0 : 0 ≤ Q.P.B₆ * ‖v‖ * ‖w‖ / R :=
    div_nonneg (mul_nonneg (mul_nonneg Q.P.B₆_nonneg (norm_nonneg _)) (norm_nonneg _)) hR0.le
  have hsymm : fderiv ℂ (fderiv ℂ (nearφ c)) B w v = fderiv ℂ (fderiv ℂ (nearφ c)) B v w :=
    ((hAll B hBl hR.le).1.contDiffAt.isSymmSndFDerivAt_of_omega).eq w v
  rcases eq_or_ne v 0 with hv0 | hv0
  · subst hv0
    have h0 : fderiv ℂ (fderiv ℂ (nearφ c)) B 0 w = 0 := by
      rw [map_zero, ContinuousLinearMap.zero_apply]
    rw [h0]
    erw [map_zero]
    simp
  rcases eq_or_ne w 0 with hw0 | hw0
  · subst hw0
    erw [map_zero, map_zero]
    simp
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hrv : ‖B‖ + R / ‖v‖ * ‖v‖ ≤ Q.P.C_d * cubeEps S Q := by
    rw [div_mul_cancel₀ _ hvn.ne', hRd]; linarith only
  have hrw : ‖B‖ + R / ‖w‖ * ‖w‖ ≤ Q.P.C_d * cubeEps S Q := by
    rw [div_mul_cancel₀ _ hwn.ne', hRd]; linarith only
  have h₂ := near_second_deriv_ds c B v w hBl hvl hwl c₂ hw (div_pos hR0 hvn) hrv y x hx
  have h₁ := near_second_deriv_ds c B w v hBl hwl hvl c₁ hv (div_pos hR0 hwn) hrw y x hx
  rw [hsymm] at h₁
  have e₂ : ∀ E : ℝ, Q.P.B₆ * E * ‖w‖ / (R / ‖v‖) = Q.P.B₆ * ‖v‖ * ‖w‖ / R * E := fun E => by
    field_simp
  have e₁ : ∀ E : ℝ, Q.P.B₆ * E * ‖v‖ / (R / ‖w‖) = Q.P.B₆ * ‖v‖ * ‖w‖ / R * E := fun E => by
    field_simp
  rw [e₂] at h₂
  rw [e₁] at h₁
  have ha := Lattices.sp_pos (k := S.k) S.Lpos ((nearT S Q n k j hj).toDomSeq.sc y.val)
  exact le_exp_half_sum (mul_nonneg (pow_nonneg ha.le 3) (norm_nonneg _)) hM0 h₁ h₂

end RetainedSmallField
end CoreLean

end
