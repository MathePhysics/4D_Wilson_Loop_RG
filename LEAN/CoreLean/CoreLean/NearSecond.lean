module

public import CoreLean.NearPairsStatement
public import CoreLean.NearCauchy

@[expose] public section

/-! # `prop:near-pairs`, NP6: the second derivative of the inner background field

Proof of `prop:near-pairs`, `eq:near-second-derivative`: for the inner solution `φ` of the chart of the order `j`
(`nearφ`, the solution `retainedSupportedComparisonSolution` whose bounds are `RetainedSupportedInnerBackgroundAt`), data
`B` and directions `v`, `w` in `𝔤^c`, `w` supported on the bond `c₂`, and `ρ > 0` with `‖B‖ + ρ‖v‖ ⩽ C_dε`: at a fine
site `x` of the block of a point `y`, with `a = a_{sc(y)}` and `e = e^{−δ d(y, c₂)}`,
`a‖D²φ(B)[v, w](x)‖ ⩽ B₆e‖w‖/ρ` and `a²‖∇_{id}D²φ(B)[v, w](x)‖ ⩽ B₆e‖w‖/ρ` (`∇` with respect to the real part of the chart,
which is `id`, `nearOne_value`).

The first-derivative bounds of the chart, `a‖Dφ(B')w(x)‖ + a²‖∇Dφ(B')w(x)‖ ⩽ B₆e‖w‖`, hold at the points `B' = B + tv`,
`|t| ⩽ ρ`, which lie in `𝔤^c` and in the ball of radius `C_dε`; Cauchy's estimate along the line (`second_deriv_cauchy`)
for the evaluation at `x` (`evalX`) and the gradient at `x` (`gradX`), continuous linear maps of the form, gives the
bounds: `near_second_deriv`. With the exchange of `v` and `w` (the second derivative of a holomorphic function is
symmetric) and the geometric mean of the two bounds, `eq:near-second-derivative` follows: `near_second_deriv_sym`.
* `nearφ`, `evalX`, `gradX`, `near_second_deriv`, `le_exp_half_sum`, `near_second_deriv_sym`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete RetainedVariational
  StepCubes WalkLocal SmallFieldBlocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The inner solution `φ` of the chart.** -/
def nearφ {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {n : ℕ} {k : Fin 4 → Fin (stepQ S n)} {j : ℕ}
    {hj : j ≤ S.k} (c : NearChart S Q n k j hj) :
    (LBond (nearT S Q n k j hj) → Mat) → Form1 N (SequenceAverages.N0 S) :=
  retainedSupportedComparisonSolution hG (nearΩ S Q n k j hj)
    (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
      (nearOne S Q n k j hj)) (nearV0 S Q n k j hj) c.D c.F₀

/-- The evaluation of a form at `x`. -/
def evalX {m : ℕ} (x : Site m) : Form1 N m →L[ℂ] (Fin 4 → Mat) :=
  ContinuousLinearMap.pi fun i => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site m => Mat) x).comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Site m → Mat) i)

omit [NeZero N] in
theorem evalX_apply {m : ℕ} (x : Site m) (K : Form1 N m) : evalX x K = fun i => K i x := rfl

/-- The gradient `∇_U` of a form at `x`, `(i, ν) ↦ D_{U,i}K_ν(x)`. -/
def gradX {m : ℕ} [NeZero m] (a : ℂ) (U : Config N m) (x : Site m) : Form1 N m →L[ℂ] (Fin 4 × Fin 4 → Mat) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun K i => Dfw a U i.1 (K i.2) x
      map_add' := fun K K' => by
        funext i
        simp only [Dfw, Pi.add_apply, Ad_add]
        rw [← smul_add]
        congr 1
        abel
      map_smul' := fun r K => by
        funext i
        simp only [Dfw, Pi.smul_apply, Ad_smul, RingHom.id_apply, smul_sub]
        rw [smul_comm a⁻¹ r, smul_comm a⁻¹ r] }

omit [NeZero N] in
theorem gradX_apply {m : ℕ} [NeZero m] (a : ℂ) (U : Config N m) (x : Site m) (K : Form1 N m) :
    gradX a U x K = fun i => Dfw a U i.1 (K i.2) x := rfl

/-- **`eq:near-second-derivative`**, one direction (see the module documentation). -/
theorem near_second_deriv {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {n : ℕ}
    {k : Fin 4 → Fin (stepQ S n)} {j : ℕ} {hj : j ≤ S.k} (c : NearChart S Q n k j hj)
    (B v w : LBond (nearT S Q n k j hj) → Mat) (hBl : ∀ d, B d ∈ G.lieC) (hvl : ∀ d, v d ∈ G.lieC)
    (hwl : ∀ d, w d ∈ G.lieC) (c₂ : LBond (nearT S Q n k j hj)) (hw : ∀ d ≠ c₂, w d = 0) {ρ : ℝ} (hρ : 0 < ρ)
    (hr : ‖B‖ + ρ * ‖v‖ ≤ Q.P.C_d * cubeEps S Q) (y : Bp (nearT S Q n k j hj)) (x : Site (SequenceAverages.N0 S))
    (hx : bc (nearT S Q n k j hj).toDomSeq x = y.val) :
    sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) * ‖evalX x (fderiv ℂ (fderiv ℂ (nearφ c)) B v w)‖ ≤
        Q.P.B₆ * Real.exp (-Q.P.δ * (nearT S Q n k j hj).dF y.val (crd (nearT S Q n k j hj) 0 c₂.val.2.1)) *
          ‖w‖ / ρ ∧
      sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) ^ 2 *
        ‖gradX (aC S) (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) (nearOne S Q n k j hj)) x (fderiv ℂ (fderiv ℂ (nearφ c)) B v w)‖ ≤
        Q.P.B₆ * Real.exp (-Q.P.δ * (nearT S Q n k j hj).dF y.val (crd (nearT S Q n k j hj) 0 c₂.val.2.1)) *
          ‖w‖ / ρ := by
  obtain ⟨-, hAll⟩ := c.inner
  obtain ⟨a, ha⟩ : ∃ a, a = sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = Real.exp (-Q.P.δ * (nearT S Q n k j hj).dF y.val
    (crd (nearT S Q n k j hj) 0 c₂.val.2.1)) := ⟨_, rfl⟩
  rw [← ha, ← he]
  have hapos : 0 < a := by rw [ha]; exact Lattices.sp_pos (k := S.k) S.Lpos _
  have he0 : 0 ≤ e := by rw [he]; exact (Real.exp_pos _).le
  -- the points of the line lie in `𝔤^c` and in the ball of the chart
  have hline : ∀ t : ℂ, ‖t‖ ≤ ρ → (∀ d, (B + t • v) d ∈ G.lieC) ∧ ‖B + t • v‖ ≤ Q.P.C_d * cubeEps S Q := fun t ht =>
    ⟨fun d => (G.lieCSubmodule hG).add_mem (hBl d) ((G.lieCSubmodule hG).smul_mem t (hvl d)),
      ((norm_add_le _ _).trans (by rw [norm_smul]; gcongr)).trans hr⟩
  have hφ : ∀ t : ℂ, ‖t‖ ≤ ρ → AnalyticAt ℂ (nearφ c) (B + t • v) := fun t ht =>
    (hAll (B + t • v) (hline t ht).1 (hline t ht).2).1
  -- the first-derivative bounds on the circle
  have hD : ∀ t : ℂ, ‖t‖ = ρ →
      a * ‖fun i => fderiv ℂ (nearφ c) (B + t • v) w i x‖ +
        a ^ 2 * ‖fun i : Fin 4 × Fin 4 => Dfw (aC S) (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) (nearOne S Q n k j hj)) i.1 (fderiv ℂ (nearφ c) (B + t • v) w i.2) x‖ ≤
          Q.P.B₆ * e * ‖w‖ := fun t ht => by
    have h := ((hAll (B + t • v) (hline t ht.le).1 (hline t ht.le).2).2.2.2.2 c₂ w hwl hw y).1 x hx
    rw [ha, he]
    exact h.1
  have hB6 : 0 ≤ Q.P.B₆ * e * ‖w‖ := mul_nonneg (mul_nonneg Q.P.B₆_nonneg he0) (norm_nonneg _)
  constructor
  · have h := NearCauchy.second_deriv_cauchy (nearφ c) B v hρ hφ (evalX x) w
      (M := Q.P.B₆ * e * ‖w‖ / a) fun t ht => by
        have h1 := hD t ht
        rw [le_div_iff₀ hapos, evalX_apply]
        have h2 : 0 ≤ a ^ 2 * ‖fun i : Fin 4 × Fin 4 => Dfw (aC S) (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) (nearOne S Q n k j hj)) i.1
            (fderiv ℂ (nearφ c) (B + t • v) w i.2) x‖ := mul_nonneg (pow_nonneg hapos.le 2) (norm_nonneg _)
        linarith only [h1, h2]
    rw [div_div] at h
    calc a * ‖evalX x (fderiv ℂ (fderiv ℂ (nearφ c)) B v w)‖ ≤ a * (Q.P.B₆ * e * ‖w‖ / (a * ρ)) :=
          mul_le_mul_of_nonneg_left h hapos.le
      _ = Q.P.B₆ * e * ‖w‖ / ρ := by field_simp
  · have ha2 : 0 < a ^ 2 := by positivity
    have h := NearCauchy.second_deriv_cauchy (nearφ c) B v hρ hφ
      (gradX (aC S) (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
        (nearOne S Q n k j hj)) x) w
      (M := Q.P.B₆ * e * ‖w‖ / a ^ 2) fun t ht => by
        have h1 := hD t ht
        rw [le_div_iff₀ ha2, mul_comm]
        have h2 : 0 ≤ a * ‖fun i => fderiv ℂ (nearφ c) (B + t • v) w i x‖ := mul_nonneg hapos.le (norm_nonneg _)
        exact le_trans (le_add_of_nonneg_left h2) h1
    rw [div_div] at h
    calc a ^ 2 * ‖gradX (aC S) (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) (nearOne S Q n k j hj)) x
          (fderiv ℂ (fderiv ℂ (nearφ c)) B v w)‖ ≤ a ^ 2 * (Q.P.B₆ * e * ‖w‖ / (a ^ 2 * ρ)) :=
          mul_le_mul_of_nonneg_left h ha2.le
      _ = Q.P.B₆ * e * ‖w‖ / ρ := by field_simp

omit [NeZero N] in
/-- **The minimum of two bounds is at most their geometric mean**: `X ⩽ Me^{−δd₁}` and `X ⩽ Me^{−δd₂}` give
`X ⩽ Me^{−δ(d₁+d₂)/2}`. -/
theorem le_exp_half_sum {X M δ d₁ d₂ : ℝ} (hX : 0 ≤ X) (hM : 0 ≤ M) (h₁ : X ≤ M * Real.exp (-δ * d₁))
    (h₂ : X ≤ M * Real.exp (-δ * d₂)) : X ≤ M * Real.exp (-δ * ((d₁ + d₂) / 2)) := by
  have e : Real.exp (-δ * ((d₁ + d₂) / 2)) ^ 2 = Real.exp (-δ * d₁) * Real.exp (-δ * d₂) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hsq : X ^ 2 ≤ (M * Real.exp (-δ * ((d₁ + d₂) / 2))) ^ 2 := by
    rw [mul_pow, e]
    calc X ^ 2 = X * X := sq X
      _ ≤ (M * Real.exp (-δ * d₁)) * (M * Real.exp (-δ * d₂)) :=
          mul_le_mul h₁ h₂ hX (le_trans hX h₁)
      _ = M ^ 2 * (Real.exp (-δ * d₁) * Real.exp (-δ * d₂)) := by ring
  exact (pow_le_pow_iff_left₀ hX (by positivity) two_ne_zero).1 hsq

/-- **`eq:near-second-derivative`**: for `v`, `w` supported on `c₁`, `c₂` and `R = C_dε − ‖B‖ > 0`,
`a‖D²φ(B)[v, w](x)‖` and `a²‖∇D²φ(B)[v, w](x)‖` are at most `B₆‖v‖‖w‖/R · e^{−δ(d(y, c₁) + d(y, c₂))/2}`: the bounds of
`near_second_deriv` along `v` (radius `R/‖v‖`) and, by the symmetry of the second derivative of a holomorphic
function, along `w` (radius `R/‖w‖`), and their geometric mean (`le_exp_half_sum`). -/
theorem near_second_deriv_sym {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {n : ℕ}
    {k : Fin 4 → Fin (stepQ S n)} {j : ℕ} {hj : j ≤ S.k} (c : NearChart S Q n k j hj)
    (B v w : LBond (nearT S Q n k j hj) → Mat) (hBl : ∀ d, B d ∈ G.lieC) (hvl : ∀ d, v d ∈ G.lieC)
    (hwl : ∀ d, w d ∈ G.lieC) (c₁ c₂ : LBond (nearT S Q n k j hj)) (hv : ∀ d ≠ c₁, v d = 0)
    (hw : ∀ d ≠ c₂, w d = 0) (hR : ‖B‖ < Q.P.C_d * cubeEps S Q) (y : Bp (nearT S Q n k j hj))
    (x : Site (SequenceAverages.N0 S)) (hx : bc (nearT S Q n k j hj).toDomSeq x = y.val) :
    sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) * ‖evalX x (fderiv ℂ (fderiv ℂ (nearφ c)) B v w)‖ ≤
        Q.P.B₆ * ‖v‖ * ‖w‖ / (Q.P.C_d * cubeEps S Q - ‖B‖) *
          Real.exp (-Q.P.δ * (((nearT S Q n k j hj).dF y.val (crd (nearT S Q n k j hj) 0 c₁.val.2.1) +
            (nearT S Q n k j hj).dF y.val (crd (nearT S Q n k j hj) 0 c₂.val.2.1)) / 2)) ∧
      sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) ^ 2 *
        ‖gradX (aC S) (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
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
  -- the symmetry of the second derivative at `B`
  have hsymm : fderiv ℂ (fderiv ℂ (nearφ c)) B w v = fderiv ℂ (fderiv ℂ (nearφ c)) B v w :=
    ((hAll B hBl hR.le).1.contDiffAt.isSymmSndFDerivAt_of_omega).eq w v
  -- a direction `0` gives the derivative `0`
  rcases eq_or_ne v 0 with hv0 | hv0
  · subst hv0
    have h0 : fderiv ℂ (fderiv ℂ (nearφ c)) B 0 w = 0 := by
      rw [map_zero, ContinuousLinearMap.zero_apply]
    rw [h0]
    refine ⟨by simp, ?_⟩
    erw [map_zero]
    simp
  rcases eq_or_ne w 0 with hw0 | hw0
  · subst hw0
    refine ⟨by simp, ?_⟩
    erw [map_zero, map_zero]
    simp
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hrv : ‖B‖ + R / ‖v‖ * ‖v‖ ≤ Q.P.C_d * cubeEps S Q := by
    rw [div_mul_cancel₀ _ hvn.ne', hRd]; linarith only
  have hrw : ‖B‖ + R / ‖w‖ * ‖w‖ ≤ Q.P.C_d * cubeEps S Q := by
    rw [div_mul_cancel₀ _ hwn.ne', hRd]; linarith only
  have h₂ := near_second_deriv c B v w hBl hvl hwl c₂ hw (div_pos hR0 hvn) hrv y x hx
  have h₁ := near_second_deriv c B w v hBl hwl hvl c₁ hv (div_pos hR0 hwn) hrw y x hx
  rw [hsymm] at h₁
  have e₂ : ∀ E : ℝ, Q.P.B₆ * E * ‖w‖ / (R / ‖v‖) = Q.P.B₆ * ‖v‖ * ‖w‖ / R * E := fun E => by
    field_simp
  have e₁ : ∀ E : ℝ, Q.P.B₆ * E * ‖v‖ / (R / ‖w‖) = Q.P.B₆ * ‖v‖ * ‖w‖ / R * E := fun E => by
    field_simp
  rw [e₂] at h₂
  rw [e₁] at h₁
  have ha := Lattices.sp_pos (k := S.k) S.Lpos ((nearT S Q n k j hj).toDomSeq.sc y.val)
  exact ⟨le_exp_half_sum (mul_nonneg ha.le (norm_nonneg _)) hM0 h₁.1 h₂.1,
    le_exp_half_sum (mul_nonneg (pow_nonneg ha.le 2) (norm_nonneg _)) hM0 h₁.2 h₂.2⟩

end RetainedSmallField
end CoreLean

end
