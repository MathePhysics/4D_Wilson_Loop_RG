module

public import CoreLean.WilsonLoop.Proof.MarkedWord
public import CoreLean.WilsonLoop.Proof.StepRemainder
import CoreLean.WilsonLoop.Core.InterpolatedPotentials

/-!
# The size of a marked activity — [WL] `prop:marked-size`

## Main definitions

* `MarkedWord.TensorEstimates` collects the pointwise inputs from `lem:tensor-size`,
  `lem:tensor-members` and `lem:tensor-parity` at one evaluation point.
* `MarkedWord.PairTensorEstimates` adds the common value and difference bounds for the two
  tori in the proof of `prop:torus-consistency`(iii).
* `MarkedWord.markedAmplitude` separates the single component without members.

## Main statements

* `IsActivitySetting.mono_εV` raises the potential bound to the ceiling.
* `MarkedScales.singleAmplitude_le_amplitudeConst_mul_rho` gives both comparisons with `c_a ρ_k`.
* `MarkedWord.norm_markedActivity_le` bounds the projective norm at the background or
  a quadruple of case (b), using the even cut-offs and the small potentials of `ℓ₀`.

## Implementation notes

Write `r = b_k / ε_H`, `r' = b_k / min ε_H r_α`, `e = c_ev ϑ_k²`. Thus `0 ≤ r ≤ r'`.
The radius hypotheses enter through `IsArcFamily.norm_groupTensor_le`,
`IsArcFamily.norm_groupTensor_le_prod_members` and `IsArcFamily.norm_groupTensor_parity`.
Their application to the word and its moved pairs belongs to the inductive step.
We allow arbitrary real upper bounds `B` for the member norms, including the step suprema.

## Plan for the term ℓ₀ in the inductive step

Work with each `D : Z.InductiveStepData …` for which `D.newTerm.label.NoLargeFields`. Several
indices may have this label. Identify the old term index `i` entering the step and take each
family and each component set of `lem:word-expansion` for `D.oldForm i`. The data currently give
the old forms and the new term. The word, its fluctuation data and the evaluation space
before construction of the new form have yet to be defined from them. Both statements
below need the same marked activity.

* **[WL] `prop:marked-polymers`** (planned `InductiveStepData.innerExpectation_prod_groupTensor`).
  Form the marked word from its groups, with `D_G` given by `MarkedWord.support`. Use
  `stepGeometry` with those marks, the even bond cutoffs, the potentials of the inner exponent
  and the tensors `Y_G` of this word. Identify the old inner integrals with and without the
  tensors up to the same nonzero scalar. With `eq:marked-data-conditions` prove the Core
  identity setting at the background and apply `MarkedScales.markedExpansion` to get `I(1) ≠ 0`
  and `eq:marked-expansion` for the normalized expectation. Include absolute convergence,
  `‖Ψ(M)‖ ≤ c #(M)` and the dependence of `Ĥ(M)` on its contained groups and of `Ψ_≥(T)` on `T`.
* **[WL] `prop:marked-size`** (planned `InductiveStepData.norm_markedActivity_le`). For each
  internally marked polymer `M`, construct the operators at the background and at every pair
  of the new step space whose quadruple on `M` is of case (b). In addition to the four data
  conditions and `eq:expansion-condition`, use `b_n ≤ ½ min(ε_H, r_α)` and
  `4 Λ̄ M c'_π 𝔯_{n+1} ≤ L`. Only the expansion and count conditions are currently in
  `ChainRunSetting.StepConditions`. Restrict the field by locality before applying
  `lem:tensor-parity` on the whole field. Derive `TensorEstimates` with the ratios above, then
  `eq:marked-size` with the product of `(D.oldForm i).toDressedLoopForm.stepNorm W` in `ℝ≥0∞`
  over the touched members. Derive the threshold comparisons of `eq:tube-threshold-ratio`
  to conclude both bounds by `c_a ρ_n`.

## References

[WL] `eq:marked-size-constants`, `eq:marked-size`, `eq:marked-size-ca`.
-/

@[expose] public section

noncomputable section

open Finset Metric

namespace CoreLean.WilsonLoop

open Cubes

/-- **Enlarging the potential bound** in [WL] `prop:marked-size`. The same kernels work
at any larger `ε_V` satisfying the last smallness condition of Core `eq:activity-conditions`. -/
theorem IsActivitySetting.mono_εV {T F P ι J E' Q : Type*} {E : J → Type*}
    [Fintype T] [Fintype ι] [Fintype J] [DecidableEq Q] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [MeasurableSpace F] [NormedAddCommGroup P] [NormedSpace ℂ P]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)] [∀ i, MeasurableSpace (E i)]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] {K : FluctuationGeometry T ι J Q}
    {D : FluctuationData T F P ι J E} {m : ContinuousMultilinearMap ℂ E E'}
    {ν : Seminorm ℝ F} {𝓛 : Set P} {κ E₀ εV εV' t κ₁ δI M X cA CA : ℝ}
    (h : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M X cA CA)
    (hε : εV ≤ εV') (hc : 2 * εV' * M ^ 8 ≤ cA) :
    IsActivitySetting K D m ν 𝓛 κ E₀ εV' t κ₁ δI M X cA CA :=
  { h with
    isData := h.isData.mono_εV h.E₀_pos.le hε
    εV_pos := h.εV_pos.trans_le hε
    εV_le := hc }

/-- **Potential bounds under reflection** in [WL] `prop:marked-size`. Combine the two kernels
at `A` and `−A` with the same coefficients as the potentials. -/
theorem DomainGeometry.HasPotentialBounds.add_reflection {T F P ι : Type*}
    [AddCommGroup F] [Module ℝ F] {Y : DomainGeometry T ι} {ν : Seminorm ℝ F}
    {𝓛 : Set P} {κ E₀ εV εV' t : ℝ} {V : ι → P → (T → F) → ℂ} {a b : ℂ}
    (h : Y.HasPotentialBounds ν 𝓛 κ E₀ εV t V) (hE : 0 ≤ E₀)
    (hab : (‖a‖ + ‖b‖) * εV ≤ εV') :
    Y.HasPotentialBounds ν 𝓛 κ E₀ εV' t (fun y l A ↦ a * V y l A + b * V y l (-A)) := by
  intro y l hl A hA
  have bound {x x' : ℂ} {z : ℝ} (hz : 0 ≤ z) (hx : ‖x‖ ≤ εV * z)
      (hx' : ‖x'‖ ≤ εV * z) : ‖a * x + b * x'‖ ≤ εV' * z := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hx' (norm_nonneg _))).trans
        (by rw [← add_mul, ← mul_assoc]; gcongr)
  obtain ⟨Q, hQ, hv⟩ := h y l hl A hA
  obtain ⟨Q', hQ', hv'⟩ := h y l hl (-A) (by simpa using hA)
  refine ⟨fun i j ↦ a • Q i j + b • Q' i j, ?_, ?_⟩
  · intro i j X Y
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, mul_assoc]
    exact bound (by positivity) (by simpa only [mul_assoc] using hQ i j X Y)
      (by simpa only [mul_assoc] using hQ' i j X Y)
  · simp only [Pi.neg_apply, map_neg, LinearMap.neg_apply, neg_neg] at hv'
    rw [mul_comm E₀, mul_assoc] at hv hv' ⊢
    have hb := bound (by positivity) hv hv'
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
    refine le_trans (le_of_eq (congrArg norm ?_)) hb
    ring

namespace MarkedScales

/-- The one-component amplitude `a⁽¹⁾_k` of [WL] `eq:marked-size-constants`. -/
def singleAmplitude (p : MarkedScales) (L : ℕ) (r e : ℝ) : ℝ :=
  e + 9 * p.C₁₀ * p.εf * p.M ^ p.q / p.ceiling L * (r + e)

/-- **[WL] `eq:marked-size-ca`** after the threshold comparisons, with
`a = 2c₀r_y/ε_H`, `f = max (5/3) r_y`, `R = r_k` and `ρ_k = C g² (1+R)⁴`. -/
theorem singleAmplitude_le {p : MarkedScales} {L : ℕ} {a c f ϑ g R C : ℝ}
    (hC : 0 < C) (ha : 0 ≤ a) (hc : 0 ≤ c) (ht : 0 ≤ ϑ) (hg : 0 ≤ g) (hg' : g ≤ 1)
    (hR : 0 ≤ R) (hϑ : ϑ ≤ g * R) (hf : p.εf ≤ f * (g * R))
    (hf' : 0 ≤ f) (hp : 0 ≤ 9 * p.C₁₀ * p.M ^ p.q / p.ceiling L) :
    max (p.singleAmplitude L (a * ϑ) (c * ϑ ^ 2)) ((a * ϑ) ^ 2) ≤
      (1 / C * max (c + 9 * p.C₁₀ * p.M ^ p.q * f / p.ceiling L * (a + c)) (a ^ 2)) *
        (C * g ^ 2 * (1 + R) ^ 4) := by
  set x := g * (1 + R) ^ 2
  set d := 9 * p.C₁₀ * p.M ^ p.q / p.ceiling L
  have hx : 0 ≤ x := by positivity
  have ht' : ϑ ≤ x := hϑ.trans (mul_le_mul_of_nonneg_left (by nlinarith) hg)
  have ht₂ : ϑ ^ 2 ≤ x := by
    calc
      _ ≤ (g * R) ^ 2 := by gcongr
      _ = g ^ 2 * R ^ 2 := mul_pow _ _ _
      _ ≤ x := mul_le_mul (by nlinarith) (by nlinarith) (by positivity) hg
  have hfx : p.εf ≤ f * x := hf.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (by nlinarith) hg) hf')
  have hfac : 9 * p.C₁₀ * p.M ^ p.q * f / p.ceiling L = d * f := by unfold d; ring
  rw [hfac, show C * g ^ 2 * (1 + R) ^ 4 = C * x ^ 2 by unfold x; ring,
    ← mul_assoc, mul_right_comm (1 / C), one_div, inv_mul_cancel₀ hC.ne', one_mul,
    max_mul_of_nonneg _ _ (sq_nonneg x)]
  refine max_le_max ?_ (by rw [mul_pow]; gcongr)
  unfold singleAmplitude
  rw [show 9 * p.C₁₀ * p.εf * p.M ^ p.q / p.ceiling L = d * p.εf by unfold d; ring]
  calc
    _ ≤ c * x ^ 2 + d * (f * x) * (a * x + c * x) := by gcongr
    _ = _ := by ring

/-- **[WL] `eq:marked-size-ca`**, the constant `c_a` for `a = 2c₀ r_y / ε_H` and `c = c_ev`.
Only construction constants enter, independently of the thresholds `ϑ_k` and `εᶠ`. -/
def amplitudeConst (p : MarkedScales) (L : ℕ) {A₁ p₀ : ℝ} (P : ClassParameterConstants A₁ p₀)
    (a c ry : ℝ) : ℝ :=
  1 / P.Cρ * max (c + 9 * p.C₁₀ * p.M ^ p.q * max (5 / 3) ry / p.ceiling L * (a + c)) (a ^ 2)

variable {p : MarkedScales} {L : ℕ}

/-- **The last assertion of [WL] `prop:marked-size`** with the class size `ρ_k` of
`eq:class-parameters`, given the comparisons from `eq:tube-threshold-ratio`. -/
theorem singleAmplitude_le_amplitudeConst_mul_rho {A₁ p₀ : ℝ} (P : ClassParameterConstants A₁ p₀)
    {a c ry ϑ g : ℝ} (hC : 0 < P.Cρ) (hA : 0 ≤ A₁) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (ht : 0 ≤ ϑ) (hg : 0 ≤ g) (hg' : g ≤ 1) (hϑ : ϑ ≤ g * cutoffRadius A₁ p₀ g)
    (hf : p.εf ≤ max (5 / 3) ry * (g * cutoffRadius A₁ p₀ g))
    (hp : 0 ≤ 9 * p.C₁₀ * p.M ^ p.q / p.ceiling L) :
    max (p.singleAmplitude L (a * ϑ) (c * ϑ ^ 2)) ((a * ϑ) ^ 2) ≤
      p.amplitudeConst L P a c ry * P.rho g := by
  exact singleAmplitude_le hC ha hc ht hg hg'
    (cutoffRadius_nonneg p₀ hA (by rwa [abs_of_nonneg hg])) hϑ hf
    (le_max_of_le_left (by norm_num)) hp

/-- The two radius comparisons in the first case of [WL] `prop:marked-size`. -/
theorem DataConditions.radius_bounds
    (hp : p.DataConditions L) (he : 0 < p.εV) :
    1 ≤ (p.ceiling L / p.εV - 1) / 2 ∧
    ((p.ceiling L / p.εV - 1) / 2)⁻¹ ≤ 9 * p.C₁₀ * p.εf * p.M ^ p.q / p.ceiling L := by
  have h := hp.three_mul_le.1.trans hp.small
  have hc : 0 < p.ceiling L := by linarith
  have h₃ := (le_div_iff₀ he).2 h
  refine ⟨by linarith, le_trans ?_ (div_le_div_of_nonneg_right hp.three_mul_le.1 hc.le)⟩
  rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < (p.ceiling L / p.εV - 1) / 2)]
  field_simp
  linarith

/-- The ceiling still satisfies the third inequality of Core `eq:activity-conditions`
([WL] `eq:marked-data-ceiling`). -/
theorem ceiling_le (hL : 1 ≤ L)
    (hM : 0 < p.M) (hc : 0 < p.cA) (hE : 0 ≤ p.E₀) (hk : 0 ≤ p.κ) :
    2 * p.ceiling L * p.M ^ 8 ≤ p.cA := by
  have hD := _root_.CoreLean.PolymerGrid.one_le_D7
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  unfold MarkedScales.ceiling
  field_simp
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hL')) hD)
    (Real.one_le_exp (by positivity))

end MarkedScales

variable {n : ℕ} [NeZero n] {g G : CubeGrid n} {U : Type*} [DecidableEq U]
  {F W : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  {T ι J P : Type} {E : J → Type} [Fintype T]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℂ (E i)] [∀ i, MeasurableSpace (E i)]
  {K : FluctuationGeometry T ι J g.Idx}
  {D : FluctuationData T F P ι J E} {c : FibrePairing F W}
  {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {l : P}
  {ν : Seminorm ℝ F} {𝓛 : Set P} {p : MarkedScales} {L : ℕ}

omit [NeZero n] in
/-- **The potential splitting** in [WL] `prop:marked-size`. Combine the two quadratic kernels
at opposite fields with coefficients `(1 ± u)/2`. -/
theorem MarkedScales.isEvenOddSplitting (h : D.IsData K.toDomainGeometry ν 𝓛 p.κ p.E₀ p.εV p.t)
    (hχ : D.IsEvenCutoffs) (hE : 0 ≤ p.E₀) (hε : 0 < p.εV) :
    D.IsEvenOddSplitting K.toDomainGeometry ν 𝓛 p.κ p.E₀ (p.ceiling L) p.t
      (fun y l ↦ evenPart (D.potential y l)) (fun y l ↦ oddPart (D.potential y l))
      (p.ceiling L / p.εV - 1) := by
  apply FluctuationData.IsEvenOddSplitting.of_parts hχ
  intro u hu
  have hab : (‖((1 + u) / 2)‖ + ‖((1 - u) / 2)‖) * p.εV ≤ p.ceiling L := by
    apply (le_div_iff₀ hε).mp
    rw [mem_ball_zero_iff] at hu
    simp only [norm_div, Complex.norm_ofNat]
    linarith [norm_add_le (1 : ℂ) u, norm_sub_le (1 : ℂ) u, norm_one (α := ℂ)]
  convert h.hasPotentialBounds.add_reflection hE hab using 1
  ext y l A
  simp only [Pi.add_apply, Pi.smul_apply, evenPart_apply, oddPart_apply, smul_eq_mul]
  ring

namespace MarkedWord

variable (w : MarkedWord g J U) (s : Finset J)

/-- The three cases of [WL] `eq:marked-size`, with `a` the parity amplitude. -/
def markedAmplitude (a r r' : ℝ) : ℝ :=
  if w.touched s = ∅ ∧ w.componentCount s = 1 then a
  else (if w.touched s = ∅ then r else r') ^ w.componentCount s

omit [NeZero n] in
/-- Nonnegativity of all three amplitudes of [WL] `eq:marked-size` at the data ceiling. -/
theorem markedAmplitude_nonneg {r r' e : ℝ} (hp : p.DataConditions L) (hε : 0 < p.εV)
    (hr : 0 ≤ r) (hr' : r ≤ r') (he : 0 ≤ e) :
    0 ≤ w.markedAmplitude s (p.singleAmplitude L r e) r r' := by
  have hu : 0 ≤ 9 * p.C₁₀ * p.εf * p.M ^ p.q := by linarith [hp.three_mul_le.1]
  have hc := hu.trans hp.small
  have hn := hr.trans hr'
  unfold markedAmplitude MarkedScales.singleAmplitude
  split_ifs <;> positivity

/-- The tensor inputs to [WL] `prop:marked-size` after bounding the background exponential
by `exp (#G)`. In the parity clause the target of `lem:tensor-parity` is the one-factor
tensor product. The cut-off hypothesis is local to the marked support. -/
structure TensorEstimates (K : FluctuationGeometry T ι J g.Idx)
    (D : FluctuationData T F P ι J E) (ν : Seminorm ℝ F) (𝓛 : Set P)
    (t κ₁ r r' e : ℝ) (B : U → ℝ) : Prop where
  /-- The marked cubes of `G` are the enlarged support `D_G`. -/
  support_eq : K.markedCubes = w.support
  /-- The ratio `r = b_k / ε_H` is nonnegative. -/
  nonneg : 0 ≤ r
  /-- The ratio `r′ = b_k / min(ε_H, r_α)` dominates `r`. -/
  le : r ≤ r'
  /-- The even amplitude `e = c_ev ϑ_k²` is nonnegative. -/
  even_nonneg : 0 ≤ e
  /-- Each bound `B W` for the member norm `‖Y_W‖_(k)` is nonnegative. -/
  member_nonneg : ∀ u, 0 ≤ B u
  /-- The bound for `Y_G` on the cutoff domain, with a factor `B W` per `W ∈ 𝔅(G)`. -/
  group : ∀ i ∈ s, ∀ l ∈ 𝓛, ∀ A : T → F, (∀ b ∈ D.markedBonds i, ν (A b) < t) →
    ‖D.marked i l A‖ ≤ (if w.members i = ∅ then r else r') ^ #(w.parts i) *
      Real.exp (-(κ₁ - 3) * #(w.cubes i)) * ∏ u ∈ w.members i, B u
  /-- The bounds for `𝒳_M^ev` and `𝒳_M^od` when `𝔅(M) = ∅` and `n(M) = 1`. -/
  parity : w.touched s = ∅ ∧ w.componentCount s = 1 →
    ∀ l ∈ 𝓛, ∀ A : T → F, (∀ b ∈ K.bondsIn (K.markedUnion s), ν (A b) < t) →
      ‖evenPart (fun A ↦ PiTensorProduct.tprodL ℂ fun i : s ↦ D.marked i l A) A‖ ≤
        e * Real.exp (-(κ₁ - 3) * w.cubeCount s) ∧
      ‖oddPart (fun A ↦ PiTensorProduct.tprodL ℂ fun i : s ↦ D.marked i l A) A‖ ≤
        (r + e) * Real.exp (-(κ₁ - 3) * w.cubeCount s)

open scoped NNReal in
/-- Tensor inputs for the proof of [WL] `prop:torus-consistency`(iii). In addition to
`TensorEstimates` on the first torus, we assume uniform bounds for both group tensors and
their difference below the cutoff, with a joint budget as in `lem:tensor-size`,
`lem:tensor-members` and `lem:pair-norm`(ii)–(iii). In applications take `B W` to be a bound
on the pair norm `𝒩` of the member `W` and its partner (`eq:pair-norm`). No field requires
this interpretation of `B`. The difference bound is required on all of `𝓛`, even when
`eq:pair-norm` compares only the lifted arguments. -/
structure PairTensorEstimates (K : FluctuationGeometry T ι J g.Idx)
    (D : FluctuationData T F P ι J E) (Y : (i : J) → P → (T → F) → E i)
    (ν : Seminorm ℝ F) (𝓛 : Set P) (t κ₁ r r' e : ℝ) (B : U → ℝ)
    (R : ℝ≥0) (a d : J → ℝ) : Prop extends w.TensorEstimates s K D ν 𝓛 t κ₁ r r' e B where
  /-- Nonnegative common bounds for the two values. -/
  value_nonneg : ∀ i, 0 ≤ a i
  /-- Nonnegative bounds for the differences. -/
  diff_nonneg : ∀ i, 0 ≤ d i
  /-- All three estimates use the same parameters and the marked bonds of the group. -/
  bounds : ∀ i ∈ s, ∀ l ∈ 𝓛, ∀ A : T → F, (∀ b ∈ D.markedBonds i, ν (A b) < t) →
    ‖D.marked i l A‖ ≤ a i ∧ ‖Y i l A‖ ≤ a i ∧ ‖D.marked i l A - Y i l A‖ ≤ d i
  /-- The group bound controls the sum of the value and the weighted difference bounds. -/
  budget : ∀ i ∈ s, a i + R * d i ≤ (if w.members i = ∅ then r else r') ^ #(w.parts i) *
    Real.exp (-(κ₁ - 3) * #(w.cubes i)) * ∏ u ∈ w.members i, B u
  /-- We assume the zero choice for every group without members, even in a mixed word.
  This choice is expected from equality of the local functions without insertion arguments
  in the proof of [WL] `prop:torus-consistency`(iii). -/
  diff_eq_zero : ∀ i ∈ s, w.members i = ∅ → d i = 0

variable {w s} {κ₁ r r' e t : ℝ} {B : U → ℝ}

omit [MeasurableSpace F] [NormedAddCommGroup P] [NormedSpace ℂ P]
  [∀ i, MeasurableSpace (E i)] in
/-- **The factor** in [WL] `prop:marked-size`. Each touched member is charged once. -/
theorem TensorEstimates.norm_prod_le (h : w.TensorEstimates s K D ν 𝓛 t κ₁ r r' e B)
    (hl : l ∈ 𝓛) (A : T → F) (hA : ∀ i : s, ∀ b ∈ D.markedBonds i, ν (A b) < t) :
    ‖PiTensorProduct.tprodL ℂ fun i : s ↦ D.marked i l A‖ ≤
      (if w.touched s = ∅ then r else r') ^ w.componentCount s *
        Real.exp (-(κ₁ - 3) * w.cubeCount s) * ∏ u ∈ w.touched s, B u := by
  refine (PiTensorProduct.projectiveSeminorm_tprod_le (𝕜 := ℂ)
    (fun i : s ↦ D.marked i l A)).trans ?_
  rw [prod_coe_sort s (fun i ↦ ‖D.marked i l A‖)]
  exact prod_groupBound_le h.nonneg h.le h.member_nonneg (fun _ _ ↦ norm_nonneg _)
    fun i hi ↦ h.group i hi l hl A (hA ⟨i, hi⟩)

variable [FiniteDimensional ℝ F] [BorelSpace F] [DecidableEq T] [Fintype ι] [Fintype J]
  [∀ i, FiniteDimensional ℂ (E i)] [∀ i, BorelSpace (E i)]

/-- **One component without members** in [WL] `prop:marked-size`. Use the even part
directly and charge the odd part only at the inverse Schwarz radius. -/
theorem norm_markedActivity_le_of_single {M : Finset G.Idx} {γf CB CA δI X : ℝ}
    (hc : IsActivityTermConstants.{0} c γf CB p.cA CA)
    (h : IsActivitySetting K D (PiTensorProduct.tprodL ℂ) ν 𝓛 p.κ p.E₀ (p.ceiling L) p.t
      (4 * p.κ) δI p.M X p.cA CA)
    (hO : IsActivityOperatorsOn c K O M (4 * p.κ) 𝓛 γf (p.cA / p.M ^ 4) CB)
    (hA : IsActivitySumSetting g G K p.κ (4 * p.κ))
    (hp : p.DataConditions L) (he : 0 < p.εV) (hl : l ∈ 𝓛)
    (hv : D.IsEvenOddSplitting K.toDomainGeometry ν 𝓛 p.κ p.E₀ (p.ceiling L) p.t
      (fun y l ↦ evenPart (D.potential y l)) (fun y l ↦ oddPart (D.potential y l))
      (p.ceiling L / p.εV - 1))
    (hε : 324 * markedActivityConstant 0 (G.side / g.side : ℕ) p.M p.κ p.E₀ (p.ceiling L)
      p.cA (cutoffWeight p.cA p.M p.t) ≤ 1)
    (hs : s = marksIn (K.markedCover g G) M)
    (hY : w.TensorEstimates s K D ν 𝓛 p.t κ₁ r r' e B)
    (h1 : w.touched s = ∅ ∧ w.componentCount s = 1) :
    ‖D.markedActivity K c O l M‖ ≤ K.markedActivityBound g G s 0 p.κ
      (p.singleAmplitude L r e * Real.exp (-(κ₁ - 3) * w.cubeCount s)) M := by
  subst s
  set s := marksIn (K.markedCover g G) M
  obtain ⟨hR, hinv⟩ := hp.radius_bounds he
  have hr : (p.ceiling L / p.εV - 1) / 2 < p.ceiling L / p.εV - 1 := by linarith
  borelize (PiTensorProduct ℂ (fun i : s ↦ E i))
  have hodd := hc.norm_activity_activityRestrict_restrictParamTerm_le_marked_odd
    (m' := PiTensorProduct.tprodL ℂ) h hO hA hε hl hv hR hr
    (fun l hl A hA ↦ (hY.parity h1 l hl A hA).1)
    (fun l hl A hA ↦ (hY.parity h1 l hl A hA).2)
  have hn := hY.nonneg
  have hev := hY.even_nonneg
  refine hodd.trans (FluctuationGeometry.markedActivityBound_mono (by positivity) ?_ le_rfl)
  rw [MarkedScales.singleAmplitude, add_mul e, mul_assoc _ (r + e)]
  gcongr

/-- **[WL] `prop:marked-size`**, at any evaluation with the Core operators of case (b),
including the background. The word rate `κ₁` is independent of the Core parameter `4κ`. -/
theorem norm_markedActivity_le {M : Finset G.Idx} {γf CB CA δI X : ℝ}
    (hc : IsActivityTermConstants.{0} c γf CB p.cA CA)
    (h : IsActivitySetting K D (PiTensorProduct.tprodL ℂ) ν 𝓛 p.κ p.E₀ p.εV p.t
      (4 * p.κ) δI p.M X p.cA CA)
    (hO : IsActivityOperatorsOn c K O M (4 * p.κ) 𝓛 γf (p.cA / p.M ^ 4) CB)
    (hA : IsActivitySumSetting g G K p.κ (4 * p.κ))
    (hp : p.DataConditions (G.side / g.side)) (hχ : D.IsEvenCutoffs) (hl : l ∈ 𝓛)
    (hM : IsInternallyMarked (K.markedCover g G) M)
    (hs : s = marksIn (K.markedCover g G) M)
    (hY : w.TensorEstimates s K D ν 𝓛 p.t κ₁ r r' e B) :
    ‖D.markedActivity K c O l M‖ ≤
      w.markedAmplitude s (p.singleAmplitude (G.side / g.side) r e) r r' *
        Real.exp (-(κ₁ - 3 - supportCost (G.side / g.side) p.κ) * w.cubeCount s) *
        Real.exp (-(p.κ / 360) * #M) * ∏ u ∈ w.touched s, B u := by
  subst s
  set s := marksIn (K.markedCover g G) M
  set L := G.side / g.side
  have hL : 1 ≤ L := le_trans (by norm_num : 1 ≤ 49) hA.le_ratio
  have hk := _root_.CoreLean.PolymerGrid.kappa2_nonneg.trans h.kappa2_le
  have hle : p.εV ≤ p.ceiling L := by linarith [hp.three_mul_le.1, hp.small, h.εV_pos]
  have h' := h.mono_εV hle (p.ceiling_le hL h.M_pos hc.cA_pos h.E₀_pos.le hk)
  have hε := hp.marked_le hL hc.cA_pos h.M_pos (θ := 0) (by norm_num)
  set a := w.markedAmplitude s (p.singleAmplitude L r e) r r'
  set d := Real.exp (-(κ₁ - 3) * w.cubeCount s)
  have ha := w.markedAmplitude_nonneg s hp h.εV_pos hY.nonneg hY.le hY.even_nonneg
  have hbound : ‖D.markedActivity K c O l M‖ ≤
      K.markedActivityBound g G s 0 p.κ (a * d * ∏ u ∈ w.touched s, B u) M := by
    by_cases h1 : w.touched s = ∅ ∧ w.componentCount s = 1
    · rw [show a = _ from ite_eq_left h1, h1.1, prod_empty, mul_one]
      exact norm_markedActivity_le_of_single hc h' hO hA hp h.εV_pos hl
        (MarkedScales.isEvenOddSplitting h.isData hχ h.E₀_pos.le h.εV_pos) hε rfl hY h1
    · rw [show a = _ from ite_eq_right h1]
      exact hc.norm_activity_activityRestrict_restrictParamTerm_le_marked
        (m' := PiTensorProduct.tprodL ℂ) h' hO hA
        (fun _ hl A hA ↦ hY.norm_prod_le hl A hA) hε hl
  have hd : 0 ≤ d := (Real.exp_pos _).le
  refine (hbound.trans (markedActivityBound_le hY.support_eq hM hk (by norm_num)
    (mul_nonneg (mul_nonneg ha hd) (prod_nonneg fun u _ ↦ hY.member_nonneg u)))).trans_eq ?_
  rw [neg_sub, sub_mul, Real.exp_sub]
  unfold d
  rw [neg_mul, Real.exp_neg]
  ring

end MarkedWord

end CoreLean.WilsonLoop
