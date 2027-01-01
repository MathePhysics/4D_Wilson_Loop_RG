module

public import CoreLean.WilsonLoop.Core.MovedCurvature
public import CoreLean.WilsonLoop.Core.TwoRunFields
import CoreLean.WilsonLoop.Core.MovedCurvatureCurl
import CoreLean.WilsonLoop.Core.TwoRunCurlHolder
import CoreLean.WilsonLoop.Core.TwoRunResponseSamples

/-!
# The Hölder bound of the curl source of run B

Let `X` be a one-form of run B and `H = T^B(X)` the field which moves `U^B`.  The first entry of the
source of the gradient is `K^B = F(e^{iaH} U^B) - F(U^B) - D_{U^B} X`.  Its norm at the plaquettes
of `Y(σ)` is at most a number times `‖H‖^B + ‖X‖^B`, if `H` has values in `𝔤` and is small.

## Main statements

* `TwoRunStep.movedCurvatureBounds`: the hypotheses of Supplement `lem:moved-curvature` in `Y(σ)`,
  at `V = U^B`, `ϱ₀ = α` and `ϱ₁ = ‖H‖^B`, for a form `H` with values in `𝔤`.
* `TwoRunStep.norm_transport_regularIncrement_sub_D1_le`: the transported bound of the regular part
  of `K^B` along every shortest path of physical length at most `a_n`.
* `TwoRunStep.holder_gradientSourceB_le_of_unshift`: the bound of `K^B` with its constant.
* `TwoRunStep.exists_holder_gradientSourceB_le_of_unshift`: the same with a constant which is chosen
  before the step.

## Implementation notes

The bound is linear in `‖H‖^B` and `‖X‖^B`.  The curvature of `U^B` enters through the small part of
`K^B` only, at the plaquettes of `Y(σ)`.  The regular part does not contain it, so the paths of the
Hölder quotients may leave `Y(σ)`.

That `H` has values in `𝔤` and is small is assumed here.  In Supplement `prop:two-run-gradients` the
size is that of (T1) at the exponent `β₀`, `‖T^B(X)‖^B ≤ 2‖X‖^B`.

## References

Supplement `prop:two-run-gradients`, `eq:gradient-representation`, `eq:two-run-gradients`,
`lem:moved-curvature`, `eq:moved-curvature`.
-/

public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.TwoRunStep

open Lattices SequenceAverages WalkLocal PairConcrete LatticePaths Transports MovedCurvature

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}
  (T : TwoRunStep hG ν) {Yc : Set (Tor (ellT T.A.L T.A.mT))} {σ : Finset (Tor (ellT T.A.L T.A.mT))}
  {s : Tor (ellT T.A.L T.A.mT) → ℂ} {X H : Form1 N (SequenceAverages.N0 T.shift.fine)}

/-- `a_n ‖X_i(x)‖ ≤ ‖X‖^B_{1,β₀}`. -/
theorem spacing_mul_norm_le_normB (X : Form1 N (SequenceAverages.N0 T.shift.fine)) (i : Fin 4)
    (x : Site (SequenceAverages.N0 T.shift.fine)) : T.spacing * ‖X i x‖ ≤ T.normB X :=
  (le_add_of_nonneg_right (by positivity)).trans (T.sample_le_normB X i i x x)

/-- `a_n² ‖(∇_{U^B}X)_i(x)‖ ≤ ‖X‖^B_{1,β₀}`. -/
theorem spacing_sq_mul_norm_gradU_le_normB (X : Form1 N (SequenceAverages.N0 T.shift.fine))
    (i : Fin 4 × Fin 4) (x : Site (SequenceAverages.N0 T.shift.fine)) :
    T.spacing ^ 2 * ‖gradU (aC T.shift.fine) T.quadB.U X i x‖ ≤ T.normB X :=
  (le_add_of_nonneg_left (mul_nonneg T.spacing_pos.le (norm_nonneg _))).trans
    (T.sample_le_normB X i.2 i.1 x x)

include T in
/-- `1 ≤ 6L²`, the factor in the transported bound of a gradient. -/
private theorem one_le_six_mul_sq : 1 ≤ 6 * (ν.L : ℝ) ^ 2 := by
  have h : (1 : ℝ) ≤ ν.L := by
    rw [← T.numB.L_eq]
    exact_mod_cast T.shift.fine.Lpos
  nlinarith only [h]

/-- **The hypotheses of Supplement `lem:moved-curvature` in `Y(σ)`**, for `V = U^B`, a form `H`
with values in `𝔤`, `ϱ₀ = α` and `ϱ₁ = ‖H‖^B_{1,β₀}`. -/
theorem movedCurvatureBounds (hs : T.IsParameter Yc σ s) (hH : ∀ μ x, H μ x ∈ G.lie) :
    Bounds G (a0 T.shift.fine) T.spacing T.α (T.normB H) (T.sitesB Yc σ) T.quadB.U H where
  gauge i z _ _ := T.gauge i z
  field i z _ _ := ⟨hH i z, T.spacing_mul_norm_le_normB H i z⟩
  gradient i j z _ := T.spacing_sq_mul_norm_gradU_le_normB H (i, j) z
  plaquette i j z _ hz :=
    have hY := hs.region_subset
    T.curvature i j z ⟨hY hz.1, hY hz.2.1, hY hz.2.2.1, hY hz.2.2.2⟩

/-- **The transported bound of the regular part of `K^B`** (Supplement `eq:moved-curvature`, for
`eq:two-run-gradients`), along every shortest path of physical length at most `a_n`.  The path may
leave `Y(σ)`.  The form `H` has values in `𝔤` and `6L²‖H‖^B ≤ 1`, and `X` is arbitrary. -/
theorem norm_transport_regularIncrement_sub_D1_le (hH : ∀ μ x, H μ x ∈ G.lie)
    (hle : 6 * (ν.L : ℝ) ^ 2 * T.normB H ≤ 1) (μ μ' : Fin 4)
    {x y : Site (SequenceAverages.N0 T.shift.fine)}
    {γ : List (Bond (SequenceAverages.N0 T.shift.fine))} (hγ : IsShortest x y γ)
    (hd : a0 T.shift.fine * Blocks.d1 x y ≤ T.spacing) :
    T.spacing ^ 2 * ‖Ad (T.quadB.U.hol γ) ((regularIncrement (a0 T.shift.fine) hG T.quadB.U H -
          D1 (aC T.shift.fine) T.quadB.U X) μ μ' y) -
        (regularIncrement (a0 T.shift.fine) hG T.quadB.U H -
          D1 (aC T.shift.fine) T.quadB.U X) μ μ' x‖ ≤
      6 * (ν.L : ℝ) ^ 2 * (incrementConstant N * T.normB H + 2 * T.normB X) *
        (a0 T.shift.fine * Blocks.d1 x y / T.spacing) ^ ν.β₀ := by
  have h₀ := T.normB_nonneg H
  have h₁ : T.normB H ≤ 6 * (ν.L : ℝ) ^ 2 * T.normB H :=
    le_mul_of_one_le_left h₀ T.one_le_six_mul_sq
  have hβ : ν.β₀ ≤ 1 := by
    unfold TwoRunNumbers.β₀
    linarith only [ν.β_lt_one]
  refine (MovedCurvature.norm_transport_regularIncrement_sub_D1_le hG (a0_pos T.shift.fine)
    T.a0_fine_le_spacing ⟨h₀.trans h₁, hle⟩ hβ T.gauge
    (fun i z ↦ ⟨hH i z, (T.spacing_mul_norm_le_normB H i z).trans h₁⟩)
    (fun i z ↦ (T.spacing_sq_mul_norm_gradU_le_normB H i z).trans h₁) hγ hd
    (fun i _ ↦ T.gradU_transport_le_normB H i x y γ hγ hd)
    fun i _ ↦ T.gradU_transport_le_normB X i x y γ hγ hd).trans_eq ?_
  ring

/-- **The bound of `K^B` at `H = T^B(X)`** (Supplement `eq:two-run-gradients`, the first entry of
the source of run B), at the plaquettes of `Y(σ)`.  It is assumed here that `H` has values in `𝔤`
and that `6L²‖H‖^B ≤ 1`. -/
theorem holder_gradientSourceB_le_of_unshift (hs : T.IsParameter Yc σ s)
    (hHX : H = T.famB.unshift Yc σ s T.quadB X) (hH : ∀ μ x, H μ x ∈ G.lie)
    (hle : 6 * (ν.L : ℝ) ^ 2 * T.normB H ≤ 1) (μ μ' : Fin 4) :
    retainedTripleSetHolder (S := T.shift.fine) (T.plaquettesB Yc σ μ μ') T.quadB.U
        (fun _ ↦ 1) ν.β₀ (-2) (fun _ : Unit ↦ (T.gradientSourceB Yc σ s X).1 μ μ') ≤
      6 * (ν.L : ℝ) ^ 2 * (5 * incrementConstant N + 4) * (T.normB H + T.normB X) := by
  have hC := (incrementConstant_pos N).le
  have hH₀ := T.normB_nonneg H
  have hX₀ := T.normB_nonneg X
  have hα := T.α_nonneg
  have hD := T.one_le_six_mul_sq
  have ha := a0_pos T.shift.fine
  have hq : 1 ≤ (T.shift.fine.L : ℝ) ^ (T.n + 1) :=
    one_le_pow₀ (by exact_mod_cast T.shift.fine.Lpos)
  have hq₀ := one_pos.trans_le hq
  -- The physical distance in the unit `a_n` is the number of steps divided by `L^{n+1}`.
  have hscale (d : ℝ) : a0 T.shift.fine * d / T.spacing =
      d / (T.shift.fine.L : ℝ) ^ (T.n + 1) := by
    rw [← T.a0_fine_mul_pow, mul_div_mul_left _ _ ha.ne']
  have hsplit {x} (hx : PlaqIn (T.sitesB Yc σ) μ μ' x) :=
    (T.movedCurvatureBounds hs hH).curl_split hG ha T.a0_fine_le_spacing ⟨hα, T.α_le_one⟩
      ⟨hH₀, (le_mul_of_one_le_left hH₀ hD).trans hle⟩ hx (X := X) (b := T.normB X)
      fun i _ ↦ T.spacing_sq_mul_norm_gradU_le_normB X i x
  set M := incrementConstant N * T.normB H + 2 * T.normB X
  set B := incrementConstant N * T.α * T.normB H
  have hM : 0 ≤ M := by positivity
  have hB : 0 ≤ B := by positivity
  refine (T.holder_gradientSourceB_le_of_split (M := M) (H := 6 * (ν.L : ℝ) ^ 2 * M) (B := B)
    (R := (regularIncrement (a0 T.shift.fine) hG T.quadB.U H -
      D1 (aC T.shift.fine) T.quadB.U X) μ μ')
    (P := smallIncrement (a0 T.shift.fine) hG T.quadB.U H μ μ')
    hM (by positivity) hB (fun x hx ↦ ?_) (fun x hx ↦ (hsplit hx).2.1) (fun x hx ↦ ?_)
    fun x y γ _ _ hγ _ hd ↦ ?_).trans ?_
  · rw [← (hsplit hx).1, hHX]
    rfl
  · refine (hsplit hx).2.2.trans_eq ?_
    rw [← mul_one (a0 T.shift.fine), hscale, mul_one_div]
  · rw [← hscale]
    refine T.norm_transport_regularIncrement_sub_D1_le hH hle μ μ' hγ ?_
    rw [← T.a0_fine_mul_pow]
    gcongr
    exact_mod_cast hd
  · -- Both powers of `a_{-1}/a_n` are at most one, and `α ≤ 1`.
    have h₁ : B / (T.shift.fine.L : ℝ) ^ (T.n + 1) ≤ B := div_le_self hB hq
    have h₂ : 2 * B * ((T.shift.fine.L : ℝ) ^ (T.n + 1)) ^ (ν.β₀ - 1) ≤ 2 * B := by
      refine mul_le_of_le_one_right (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos hq ?_)
      unfold TwoRunNumbers.β₀
      linarith only [ν.β_lt_one]
    have h₃ : B ≤ incrementConstant N * T.normB H :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC T.α_le_one) hH₀
    have h₄ : M + 3 * B ≤ 6 * (ν.L : ℝ) ^ 2 * (M + 3 * B) :=
      le_mul_of_one_le_left (by positivity) hD
    calc
      _ ≤ 6 * (ν.L : ℝ) ^ 2 * (2 * M + 3 * B) := by linarith only [h₁, h₂, h₄]
      _ ≤ 6 * (ν.L : ℝ) ^ 2 * ((5 * incrementConstant N + 4) * (T.normB H + T.normB X)) := by
        gcongr
        simp only [M]
        nlinarith only [h₃, mul_nonneg hC hX₀, hH₀]
      _ = _ := by ring

variable (hG ν) in
/-- **The bound of the first entry of the source of run B**, `K^B` of Supplement
`eq:gradient-representation`, in the norm of `eq:two-run-gradients` at the plaquettes of `Y(σ)`:
at most `C (‖H‖^B + ‖X‖^B)` for `H = T^B(X)`.  The number `C` depends on `N` and `L` only.  It is
assumed here that `H` has values in `𝔤` and that `6L²‖H‖^B ≤ 1`; in `prop:two-run-gradients` the
size is expected from (T1). -/
theorem exists_holder_gradientSourceB_le_of_unshift :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
      (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ)
      (X H : Form1 N (SequenceAverages.N0 T.shift.fine)),
      T.IsParameter Yc σ s → H = T.famB.unshift Yc σ s T.quadB X →
      (∀ μ x, H μ x ∈ G.lie) → 6 * (ν.L : ℝ) ^ 2 * T.normB H ≤ 1 →
      ∀ μ μ', retainedTripleSetHolder (S := T.shift.fine) (T.plaquettesB Yc σ μ μ') T.quadB.U
        (fun _ ↦ 1) ν.β₀ (-2) (fun _ : Unit ↦ (T.gradientSourceB Yc σ s X).1 μ μ') ≤
          C * (T.normB H + T.normB X) := by
  have hC := (incrementConstant_pos N).le
  exact ⟨6 * (ν.L : ℝ) ^ 2 * (5 * incrementConstant N + 4), by positivity,
    fun T _ _ _ _ _ hs hHX hH hle ↦ T.holder_gradientSourceB_le_of_unshift hs hHX hH hle⟩

end CoreLean.WilsonLoop.TwoRunStep
