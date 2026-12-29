module

public import CoreLean.WilsonLoop.Core.AdmissibleSystem
public import CoreLean.WilsonLoop.Core.PairAction
public import CoreLean.WilsonLoop.Core.PairSpaceGauge
public import CoreLean.WilsonLoop.Core.OuterVariables

/-!
# The neighbourhoods of the real configurations of a step — [WL] `eq:space-of-step`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `def:dressed-loop`(iii))
bounds the insertions of a dressed loop of the step `n` on the *space of the step*, which contains,
around every real configuration `U` of the step, the open set `𝒮_n(U)` of the pairs
`(e^{iα}U, 𝐉)`, `α` and `𝐉` fields on the fine bonds with values in `𝔤^c`, with
(`eq:space-of-step`)

`|α(b)| < 𝖺_n L^{-n}`, `|(δ_e α)(b)| < 𝖺_n L^{-2n}`, `|(e^{iα}U)(∂p) - 1| < c_F 𝖺_n L^{-2n}`,
`𝐉 = D^*_U K + D_U ψ + 𝗉` with the five numbers of `(K, ψ, 𝗉)` at the scale `n` less than `𝖺_n`,

the radius `𝖺_n = ½ c_𝖿 min(α_{0,n}, α_{1,n})` (`eq:step-radius`).  These are the sets on which
the estimates of Schwarz of `sec:new-deviation` and `sec:carried-complex` are made.  [WL] says that
they are the explicit conditions (E3), (E1), (E4) of Core `def:evaluation-pairs` on the top layer,
with the radius `𝖺_n`, and the real configurations of the step `k` of a term are the trivial
configuration, the backgrounds of the term on its support, and their transforms by gauge
transformations with values in `G`.

## Main definitions

* `CoreLean.WilsonLoop.IsStepNbhdRep G S β_d c_F n a U q A'`: the conditions `eq:space-of-step` at
  the scale `n` and the radius `a` on the bonds of a set `X`, for the pair `q` with the form `A'`
  (`α = a₀ A'`) about the configuration `U`.
* `CoreLean.WilsonLoop.stepNbhd G S β_d c_F n a U X`: the set `𝒮_n(U)|_X` of `eq:space-of-step`
  with the radius `a` in the place of `𝖺_n`.
* `CoreLean.WilsonLoop.stepRadius c_𝖿 α₀ α₁`: the radius `𝖺_n = ½ c_𝖿 min(α_{0,n}, α_{1,n})` of
  `eq:step-radius`.
* `CoreTerm.realPoints`: the real configurations of the step of a term, with their outer
  variables; `CoreTerm.stepNbhdPoints`: the pairs of the sets `𝒮_k(U)` about them.

## Main statements

* `CoreLean.WilsonLoop.stepNbhd_subset_of_le`: **[WL] `lem:space-inclusion`(i)**,
  `𝒮_k(U) ⊂ 𝒮_j(U)` for `j ≤ k` when the radii satisfy `𝖺_k L^{-k} ≤ 𝖺_j L^{-j}`.
* `CoreLean.WilsonLoop.stepRadius_le_mul`: the radii inherit `𝖺_n ≤ ϰ 𝖺_{n'}` from
  `α_{i,n} ≤ ϰ α_{i,n'}` ([WL] `sec:carried-complex`(d)).
* `CoreLean.WilsonLoop.eventually_couplingThreshold_lt_stepRadius`: a threshold of a smaller
  exponent is small against the radius `𝖺(g) = ½ c_𝖿 min(α_0(g), α_1(g))` for small couplings.
* `CoreLean.WilsonLoop.stepNbhd_subset_of_le_mul_sqrt`,
  `CoreLean.WilsonLoop.stepNbhd_stepRadius_subset`: `lem:space-inclusion`(i) with the radii of
  [WL], `𝖺_k ≤ κ (k - j)^{1/2} 𝖺_j` and `κ ≤ L` (`sec:carried-complex`(d),
  `eq:carried-blocking-condition`; `mul_spacing_div_le_of_le_mul_sqrt`).
* `CoreLean.WilsonLoop.IsStepNbhdRep.gauge`, `CoreLean.WilsonLoop.PairOn.smul_mem_stepNbhd_iff`,
  `CoreLean.WilsonLoop.smul_stepNbhd`: a gauge transformation `v` with values in `G` maps
  `𝒮_n(U)|_X` onto `𝒮_n(U^v)|_X` ([WL] `sec:carried-complex`);
  `CoreTerm.smul_mem_stepNbhdPoints`: the pairs about the real configurations are gauge invariant.
* `CoreLean.WilsonLoop.isStepNbhdRep_ofCurrent`, `CoreLean.WilsonLoop.ofCurrent_mem_stepNbhd`: the
  pair of a configuration with small plaquettes and a small current lies in its own set `𝒮_n(U)`
  ([WL] `sec:carried-complex`(b)).
* `CoreLean.WilsonLoop.trivial_mem_stepNbhd`, `CoreLean.WilsonLoop.PairOn.restrict_mem_stepNbhd`,
  `CoreLean.WilsonLoop.stepNbhd_mono`: the trivial pair lies in `𝒮_n(1)`, the sets restrict to
  smaller sets of sites and grow with the radius.

## Implementation notes

* **The conventions of the Core's explicit conditions.**  The conditions are written as the
  top-layer conditions of `IsLayerPairRep` (Core (E1), (E3), (E4)), with strict inequalities: the
  configuration is `𝐔 = e^{i a₀ A'} U` with the fine spacing `a₀` and a form `A'`, so that
  `α = a₀ A'` and `|α(b)| < 𝖺_n a₀/a_n` reads `a_n ‖A'(b)‖ < 𝖺_n`; the covariant difference of
  `α` is `a₀²` times the forward difference `Dfw` of `A'`, and `|(δ_e α)(b)| < 𝖺_n (a₀/a_n)²` reads
  `a_n² ‖D_{U,μ} A'_ν(x)‖ < 𝖺_n`; the plaquettes are measured by the Hilbert–Schmidt norm `hs` and
  the forms by operator norms, as in `IsLayerPairRep`.
* **The norm of the form.**  The form and its covariant differences are measured by the operator
  norm, as in Core (E3).  [WL] `eq:space-of-step` writes the norm `|·|` of the paper and restates
  the conditions, after `eq:space-of-step`, as `√N |A'|, √N |∇^ξ_U A'| < 𝖺_n`.  The set here lies
  between the two readings, within a factor `√N` in the radius, which the constant `c_𝖿` of
  `eq:step-radius` absorbs.
* **The covariant differences** are those `δ_{e_μ}` of the forward directions, at the bonds `b`
  of the plaquettes `p_{μν}(x)` in `X` (both orientations).  For a configuration `U` with values in
  `G` the difference in the backward direction at `b` is the conjugate by `U` of the forward one
  at `b - e`, and the norms are invariant under that conjugation, so that the conditions agree
  with [WL]'s.
* **The second entry** is of a size `γ ∈ [0, 𝖺_n)` in divergence form at the scale `n`
  (`HasDivergenceSize`): the five numbers are less than `𝖺_n`.  It is measured in the units of
  the fine spacing `a₀` of the scales: the current of a configuration enters as `current a₀`
  (`ofCurrent_mem_stepNbhd`), as in the dressed loops of the run (`IsEnsembleDressedAt`).  [WL]
  writes the same conditions in the units of the fine lattice, in which the current is
  `a₀³ current a₀`.
* The configuration `U` is any configuration on the torus; [WL] takes the real configurations of
  the step.

## References

* [WL] `def:dressed-loop`(iii), `eq:step-radius`, `eq:space-of-step`, `sec:carried-complex`,
  `lem:space-inclusion`.
* Core `def:evaluation-pairs` (E1), (E3), (E4), `def:local-divergence-form`.
-/

@[expose] public section

open Finset Matrix Complex

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open LatticePaths

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The radius of the step -/

/-- **The radius of the step** `𝖺_n = ½ c_𝖿 min(α_{0,n}, α_{1,n})` ([WL] `eq:step-radius`), for the
constant `c_𝖿` and the numbers `α_{0,n}`, `α_{1,n}` of the regular terms of the step. -/
def stepRadius (cf α₀ α₁ : ℝ) : ℝ := cf / 2 * min α₀ α₁

/-- The radius of the step is nonnegative for `c_𝖿 ≥ 0` and nonnegative numbers `α_{i,n}`. -/
theorem stepRadius_nonneg {cf α₀ α₁ : ℝ} (hcf : 0 ≤ cf) (h₀ : 0 ≤ α₀) (h₁ : 0 ≤ α₁) :
    0 ≤ stepRadius cf α₀ α₁ :=
  mul_nonneg (by positivity) (le_min h₀ h₁)

/-- The radius of the step is positive for `c_𝖿 > 0` and positive numbers `α_{i,n}`. -/
theorem stepRadius_pos {cf α₀ α₁ : ℝ} (hcf : 0 < cf) (h₀ : 0 < α₀) (h₁ : 0 < α₁) :
    0 < stepRadius cf α₀ α₁ :=
  mul_pos (by positivity) (lt_min h₀ h₁)

/-- **The radii of two steps** ([WL] `sec:carried-complex`(d)): if `α_{i,n} ≤ ϰ α_{i,n'}` for
`i = 0, 1` (`eq:tube-two-eight`, with `ϰ = ϰ_{n-n'}`), then `𝖺_n ≤ ϰ 𝖺_{n'}`. -/
theorem stepRadius_le_mul {cf α₀ α₁ α₀' α₁' ϰ : ℝ} (hcf : 0 ≤ cf) (hϰ : 0 ≤ ϰ)
    (h₀ : α₀ ≤ ϰ * α₀') (h₁ : α₁ ≤ ϰ * α₁') :
    stepRadius cf α₀ α₁ ≤ ϰ * stepRadius cf α₀' α₁' := by
  unfold stepRadius
  rw [mul_left_comm, mul_min_of_nonneg _ _ hϰ]
  exact mul_le_mul_of_nonneg_left (min_le_min h₀ h₁) (by positivity)

/-- A factor of the radius of the step is a factor of its constant `c_𝖿`. -/
theorem mul_stepRadius (c cf α₀ α₁ : ℝ) : c * stepRadius cf α₀ α₁ = stepRadius (c * cf) α₀ α₁ := by
  unfold stepRadius
  ring

/-- **A threshold of a smaller exponent is small against the radius `𝖺`** (`eq:step-radius`): for
`c_𝖿, c₀, c₁ > 0` and `p < q₀`, `p < q₁`, the threshold `c g (log g⁻²)^p` is less than
`𝖺(g) = ½ c_𝖿 min(c₀ g (log g⁻²)^{q₀}, c₁ g (log g⁻²)^{q₁})` for all small `g > 0`
(`eventually_couplingThreshold_lt`). -/
theorem eventually_couplingThreshold_lt_stepRadius (c : ℝ) {cf c₀ c₁ p q₀ q₁ : ℝ} (hcf : 0 < cf)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (h₀ : p < q₀) (h₁ : p < q₁) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), couplingThreshold c p g <
      stepRadius cf (couplingThreshold c₀ q₀ g) (couplingThreshold c₁ q₁ g) := by
  have hcf' : 0 < cf / 2 := half_pos hcf
  filter_upwards [eventually_couplingThreshold_lt c (mul_pos hcf' hc₀) h₀,
    eventually_couplingThreshold_lt c (mul_pos hcf' hc₁) h₁] with g h₀ h₁
  rw [stepRadius, mul_min_of_nonneg _ _ hcf'.le, mul_couplingThreshold, mul_couplingThreshold]
  exact lt_min h₀ h₁

/-! ### The neighbourhoods `𝒮_n(U)` -/

variable (G : GaugeGroup N) (S : Scales)

/-- **The conditions `eq:space-of-step`** ([WL] `def:dressed-loop`(iii)) on a pair `q = (𝐔, 𝐉)` on
the bonds of `X`, at the scale `n`, the radius `a` (the radius `𝖺_n` of the step) and the constant
`c_F`, about the configuration `U`, with the form `A'` (`α = a₀ A'`) and the Hölder exponent `β_d`
of the second entries:

* `𝐔 = e^{i a₀ A'} U` on the bonds of `X`, `A'` with values in `𝔤^c`, measured by the operator
  norm as in Core (E3) ([WL] reads `√N |A'|`; see the module docstring);
* `a_n ‖A'(b)‖ < a` on the bonds of `X` (`|α(b)| < 𝖺_n L^{-n}`);
* `a_n² ‖D_{U,μ} A'_ν(x)‖ < a` at the plaquettes in `X` (`|(δ_e α)(b)| < 𝖺_n L^{-2n}`);
* `|𝐔(∂p) - 1| < c_F a (a₀/a_n)²` at the plaquettes `p_{μν}(x)`, `μ ≠ ν`, in `X`;
* `𝐉` has its values in `𝔤^c` and is of a size `γ < a` in divergence form at the scale `n` on
  `X` with respect to `U` (the five numbers less than `𝖺_n`). -/
structure IsStepNbhdRep (βd cF : ℝ) (n : ℕ) (a : ℝ) {X : Finset (Site S.size)}
    (U : Config N S.size) (q : PairOn N X) (A' : Form1 N S.size) : Prop where
  /-- `𝐔 = e^{i a₀ A'} U` on the bonds of `X`. -/
  eq : ∀ b, q.U b = expU ((I * S.spacing 0) • A' b.1.1 b.1.2) * U b.1.1 b.1.2
  /-- `A'` has its values in `𝔤^c` on the bonds of `X`. -/
  form_mem : ∀ b ∈ bondsIn X, A' b.1 b.2 ∈ G.lieC
  /-- `|α(b)| < 𝖺_n L^{-n}`: `a_n ‖A'(b)‖ < a` on the bonds of `X`. -/
  form_lt : ∀ b ∈ bondsIn X, S.spacing n * ‖A' b.1 b.2‖ < a
  /-- `|(δ_e α)(b)| < 𝖺_n L^{-2n}`: `a_n² ‖D_{U,μ} A'_ν(x)‖ < a` at the plaquettes in `X`. -/
  grad_lt : ∀ x μ ν, plaqCorners x μ ν ⊆ X →
    S.spacing n ^ 2 * ‖Dfw (S.spacing 0 : ℂ) U μ (A' ν) x‖ < a
  /-- `|𝐔(∂p) - 1| < c_F 𝖺_n L^{-2n}` at the plaquettes `p_{μν}(x)`, `μ ≠ ν`, in `X`. -/
  plaq_lt : ∀ x μ ν, μ ≠ ν → plaqCorners x μ ν ⊆ X →
    hs (((plaq q.toConfig μ ν x : GLN) : Mat) - 1) < cF * a * (S.spacing 0 / S.spacing n) ^ 2
  /-- `𝐉` has its values in `𝔤^c` on the bonds of `X`. -/
  J_mem : ∀ b, q.J b ∈ G.lieC
  /-- `𝐉 = D^*_U K + D_U ψ + 𝗉` at the interior bonds of `X`, with the five numbers less than
  `a`. -/
  size : ∃ γ, 0 ≤ γ ∧ γ < a ∧ HasDivergenceSize G S U X n βd γ q.J

/-- **The set `𝒮_n(U)|_X`** ([WL] `eq:space-of-step`): the pairs on the bonds of `X` which satisfy
the conditions `eq:space-of-step` at the scale `n` with the radius `a` about the configuration `U`
(`IsStepNbhdRep`) for some form `A'`. -/
def stepNbhd (βd cF : ℝ) (n : ℕ) (a : ℝ) (U : Config N S.size) (X : Finset (Site S.size)) :
    Set (PairOn N X) :=
  {q | ∃ A', IsStepNbhdRep G S βd cF n a U q A'}

variable {G S} {βd cF : ℝ} {n : ℕ} {a a' : ℝ} {U : Config N S.size} {X Y : Finset (Site S.size)}
  {q : PairOn N X} {A' : Form1 N S.size}

@[simp]
theorem mem_stepNbhd :
    q ∈ stepNbhd G S βd cF n a U X ↔ ∃ A', IsStepNbhdRep G S βd cF n a U q A' :=
  Iff.rfl

namespace IsStepNbhdRep

/-- **The conditions grow with the radius.** -/
theorem mono (h : IsStepNbhdRep G S βd cF n a U q A') (ha : a ≤ a') (hcF : 0 ≤ cF) :
    IsStepNbhdRep G S βd cF n a' U q A' where
  eq := h.eq
  form_mem := h.form_mem
  form_lt b hb := (h.form_lt b hb).trans_le ha
  grad_lt x μ ν hp := (h.grad_lt x μ ν hp).trans_le ha
  plaq_lt x μ ν hμν hp := (h.plaq_lt x μ ν hμν hp).trans_le <|
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hcF) (sq_nonneg _)
  J_mem := h.J_mem
  size := let ⟨γ, hγ, hγa, hJ⟩ := h.size; ⟨γ, hγ, hγa.trans_le ha, hJ⟩

/-- **Restriction** ([WL] `def:dressed-loop`(iii): `𝒮_n(U)|_X` is defined by the conditions on the
bonds of `X`): the restriction to `Y ⊆ X` of a pair with its form satisfies the conditions on
`Y`. -/
theorem restrict (h : IsStepNbhdRep G S βd cF n a U q A') (hY : Y ⊆ X) :
    IsStepNbhdRep G S βd cF n a U (q.restrict hY) A' where
  eq b := by rw [PairOn.restrict_U, h.eq]
  form_mem b hb := h.form_mem b (bondsIn_mono hY hb)
  form_lt b hb := h.form_lt b (bondsIn_mono hY hb)
  grad_lt x μ ν hp := h.grad_lt x μ ν (hp.trans hY)
  plaq_lt x μ ν hμν hp := by
    rw [plaq_congr_of_bondsIn (PairOn.toConfig_restrict hY q) hp]
    exact h.plaq_lt x μ ν hμν (hp.trans hY)
  J_mem b := h.J_mem _
  size := let ⟨γ, hγ, hγa, hJ⟩ := h.size; ⟨γ, hγ, hγa, hJ.restrict hY⟩

/-- **[WL] `lem:space-inclusion`(i), for one representative**: the conditions at the scale `k` with
the radius `a'` imply those at a scale `j ≤ k` with the radius `a`, when
`a' a₀/a_k ≤ a a₀/a_j` (in the units of the fine lattice, `𝖺_k L^{-k} ≤ 𝖺_j L^{-j}`).  The powers
`L^{-2n}` of the differences and of the plaquettes and the factor `(a_j/a_k)²` of the five numbers
of the second entry (`HasDivergenceSize.of_scale_le`) are smaller still. -/
theorem of_scale_le {j k : ℕ} (h : IsStepNbhdRep G S βd cF k a' U q A') (hjk : j ≤ k)
    (ha' : 0 ≤ a') (hβ : 0 ≤ βd) (hcF : 0 ≤ cF)
    (ha : a' * (S.spacing 0 / S.spacing k) ≤ a * (S.spacing 0 / S.spacing j)) :
    IsStepNbhdRep G S βd cF j a U q A' := by
  have hj := S.spacing_pos j
  have hk := S.spacing_pos k
  have h0 := S.spacing_pos 0
  -- the ratio `r = a_j/a_k ∈ (0, 1]`, and `r a' ≤ a`
  set r := S.spacing j / S.spacing k with hr
  have hr₀ : 0 < r := div_pos hj hk
  have hr₁ : r ≤ 1 := (div_le_one hk).2 (S.spacing_monotone hjk)
  have hra : r * a' ≤ a := by
    have h2 := ha
    rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ hk hj] at h2
    rw [hr, div_mul_eq_mul_div, div_le_iff₀ hk]
    refine le_of_mul_le_mul_right ?_ h0
    calc S.spacing j * a' * S.spacing 0 = a' * S.spacing 0 * S.spacing j := by ring
      _ ≤ a * S.spacing 0 * S.spacing k := h2
      _ = a * S.spacing k * S.spacing 0 := by ring
  have hrr : r * r * a' ≤ a :=
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hr₀.le hr₁) ha').trans hra
  have ha₀ : 0 ≤ a := (mul_nonneg hr₀.le ha').trans hra
  refine
    { eq := h.eq
      form_mem := h.form_mem
      form_lt := fun b hb ↦ ?_
      grad_lt := fun x μ ν hp ↦ ?_
      plaq_lt := fun x μ ν hμν hp ↦ ?_
      J_mem := h.J_mem
      size := ?_ }
  · have hsp : S.spacing j = r * S.spacing k := by rw [hr, div_mul_cancel₀ _ hk.ne']
    calc S.spacing j * ‖A' b.1 b.2‖ = r * (S.spacing k * ‖A' b.1 b.2‖) := by rw [hsp, mul_assoc]
      _ < r * a' := mul_lt_mul_of_pos_left (h.form_lt b hb) hr₀
      _ ≤ a := hra
  · have hsp : S.spacing j ^ 2 = r * r * S.spacing k ^ 2 := by
      rw [hr]
      field_simp
    calc S.spacing j ^ 2 * ‖Dfw (S.spacing 0 : ℂ) U μ (A' ν) x‖ =
          r * r * (S.spacing k ^ 2 * ‖Dfw (S.spacing 0 : ℂ) U μ (A' ν) x‖) := by
          rw [hsp, mul_assoc]
      _ < r * r * a' := mul_lt_mul_of_pos_left (h.grad_lt x μ ν hp) (by positivity)
      _ ≤ a := hrr
  · refine (h.plaq_lt x μ ν hμν hp).trans_le ?_
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hcF
    have hq : S.spacing 0 / S.spacing k ≤ S.spacing 0 / S.spacing j :=
      div_le_div_of_nonneg_left h0.le hj (S.spacing_monotone hjk)
    rw [sq, sq, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul ha hq (div_nonneg h0.le hk.le) (mul_nonneg ha₀ (div_nonneg h0.le hj.le))
  · obtain ⟨γ, hγ, hγa, hJ⟩ := h.size
    refine ⟨(S.spacing j / S.spacing k) ^ 2 * γ, by positivity, ?_,
      hJ.of_scale_le hjk hγ hβ⟩
    rw [← hr, sq]
    calc r * r * γ ≤ r * γ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hr₀.le hr₁) hγ
      _ < r * a' := mul_lt_mul_of_pos_left hγa hr₀
      _ ≤ a := hra

end IsStepNbhdRep

/-- **The sets `𝒮_n(U)|_X` grow with the radius.** -/
theorem stepNbhd_mono (ha : a ≤ a') (hcF : 0 ≤ cF) :
    stepNbhd G S βd cF n a U X ⊆ stepNbhd G S βd cF n a' U X :=
  fun _ ⟨A', h⟩ ↦ ⟨A', h.mono ha hcF⟩

/-- **The restriction of a pair of `𝒮_n(U)|_X` lies in `𝒮_n(U)|_Y`**, for `Y ⊆ X`. -/
theorem PairOn.restrict_mem_stepNbhd (hq : q ∈ stepNbhd G S βd cF n a U X) (hY : Y ⊆ X) :
    q.restrict hY ∈ stepNbhd G S βd cF n a U Y :=
  let ⟨A', h⟩ := hq
  ⟨A', h.restrict hY⟩

/-- **[WL] `lem:space-inclusion`(i)**: `𝒮_k(U) ⊂ 𝒮_j(U)` for `j ≤ k`, when the radii satisfy
`𝖺_k L^{-k} ≤ 𝖺_j L^{-j}` (written `a' a₀/a_k ≤ a a₀/a_j`).  [WL] obtains the inequality of the
radii from `𝖺_k ≤ ϰ_{k-j} 𝖺_j` (`stepRadius_le_mul`) and `ϰ_m L^{-m} ≤ 1/20`
(`eq:carried-blocking-condition`). -/
theorem stepNbhd_subset_of_le {j k : ℕ} (hjk : j ≤ k) (ha' : 0 ≤ a') (hβ : 0 ≤ βd)
    (hcF : 0 ≤ cF) (ha : a' * (S.spacing 0 / S.spacing k) ≤ a * (S.spacing 0 / S.spacing j)) :
    stepNbhd G S βd cF k a' U X ⊆ stepNbhd G S βd cF j a U X :=
  fun _ ⟨A', h⟩ ↦ ⟨A', h.of_scale_le hjk ha' hβ hcF ha⟩

/-! ### The radii of two steps -/

/-- `κ √m ≤ L^m` for `κ ≤ L` and `L ≥ 2`: the bound `ϰ_m L^{-m} ≤ 1` of [WL] `sec:carried-complex`,
after `eq:carried-blocking-condition`, which uses `m^{1/2} L^{-(m-1)} ≤ 1` for `L ≥ 2`. -/
theorem mul_sqrt_le_pow {L κ : ℝ} (hL : 2 ≤ L) (hκ : κ ≤ L) (m : ℕ) : κ * √(m : ℝ) ≤ L ^ m := by
  rcases m with _ | m
  · simp
  have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 m
  have hs : √((m + 1 : ℕ) : ℝ) ≤ L ^ m := by
    calc √((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
          rw [Real.sqrt_le_iff]; constructor <;> nlinarith
      _ ≤ 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self
      _ ≤ L ^ m := pow_le_pow_left₀ zero_le_two hL m
  calc κ * √((m + 1 : ℕ) : ℝ) ≤ L * √((m + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hκ (Real.sqrt_nonneg _)
    _ ≤ L * L ^ m := mul_le_mul_of_nonneg_left hs (by linarith)
    _ = L ^ (m + 1) := by ring

/-- **The radii of two scales in the units of the fine lattice** ([WL] `lem:space-inclusion`(i),
its proof): if `𝖺_k ≤ κ (k - j)^{1/2} 𝖺_j` with `κ ≤ L` (`sec:carried-complex`(d), with
`κ = (1 + β₀)²` and `eq:carried-blocking-condition`, `L ≥ 20 (1 + β₀)²`), then
`𝖺_k L^{-k} ≤ 𝖺_j L^{-j}`, written `𝖺_k a₀/a_k ≤ 𝖺_j a₀/a_j`. -/
theorem mul_spacing_div_le_of_le_mul_sqrt {j k : ℕ} (hjk : j ≤ k) {κ : ℝ} (hκ : κ ≤ S.L)
    (ha : 0 ≤ a) (h : a' ≤ κ * √((k - j : ℕ) : ℝ) * a) :
    a' * (S.spacing 0 / S.spacing k) ≤ a * (S.spacing 0 / S.spacing j) := by
  have hL : (2 : ℝ) ≤ S.L := by exact_mod_cast S.one_lt_L
  have hLm : (0 : ℝ) < (S.L : ℝ) ^ (k - j) := pow_pos (by linarith) _
  -- `a_k = L^{k - j} a_j`
  have hk : S.spacing k = (S.L : ℝ) ^ (k - j) * S.spacing j := by
    rw [← div_eq_iff (S.spacing_pos j).ne', S.spacing_div_spacing, ← zpow_natCast,
      Nat.cast_sub hjk]
  have hr : 0 ≤ a * (S.spacing 0 / S.spacing j) / (S.L : ℝ) ^ (k - j) :=
    div_nonneg (mul_nonneg ha (div_nonneg (S.spacing_pos 0).le (S.spacing_pos j).le)) hLm.le
  have e : S.spacing 0 / S.spacing k =
      S.spacing 0 / S.spacing j / (S.L : ℝ) ^ (k - j) := by
    rw [hk, div_div, mul_comm]
  calc a' * (S.spacing 0 / S.spacing k)
      ≤ κ * √((k - j : ℕ) : ℝ) * a * (S.spacing 0 / S.spacing k) :=
        mul_le_mul_of_nonneg_right h (div_nonneg (S.spacing_pos 0).le (S.spacing_pos k).le)
    _ = κ * √((k - j : ℕ) : ℝ) * (a * (S.spacing 0 / S.spacing j) / (S.L : ℝ) ^ (k - j)) := by
        rw [e]; ring
    _ ≤ (S.L : ℝ) ^ (k - j) * (a * (S.spacing 0 / S.spacing j) / (S.L : ℝ) ^ (k - j)) :=
        mul_le_mul_of_nonneg_right (mul_sqrt_le_pow hL hκ _) hr
    _ = a * (S.spacing 0 / S.spacing j) := by field_simp

/-- **[WL] `lem:space-inclusion`(i), with the radii of [WL]**: `𝒮_k(U) ⊂ 𝒮_j(U)` for `j ≤ k` when
`𝖺_k ≤ κ (k - j)^{1/2} 𝖺_j` with `κ ≤ L` (`sec:carried-complex`(d) with
`eq:carried-blocking-condition`; `mul_spacing_div_le_of_le_mul_sqrt`). -/
theorem stepNbhd_subset_of_le_mul_sqrt {j k : ℕ} (hjk : j ≤ k) {κ : ℝ} (hκ : κ ≤ S.L)
    (ha : 0 ≤ a) (ha' : 0 ≤ a') (hβ : 0 ≤ βd) (hcF : 0 ≤ cF)
    (h : a' ≤ κ * √((k - j : ℕ) : ℝ) * a) :
    stepNbhd G S βd cF k a' U X ⊆ stepNbhd G S βd cF j a U X :=
  stepNbhd_subset_of_le hjk ha' hβ hcF (mul_spacing_div_le_of_le_mul_sqrt hjk hκ ha h)

/-- **[WL] `lem:space-inclusion`(i) for the radii `eq:step-radius`**: if
`α_{i,k} ≤ κ (k - j)^{1/2} α_{i,j}` for `i = 0, 1` (`sec:carried-complex`(d), by
`eq:tube-two-eight`) with `0 ≤ κ ≤ L` (`eq:carried-blocking-condition` for
`κ = (1 + β₀)²`), then `𝒮_k(U) ⊂ 𝒮_j(U)` for the radii `𝖺_k` and `𝖺_j`. -/
theorem stepNbhd_stepRadius_subset {j k : ℕ} (hjk : j ≤ k) {κ cf α₀ α₁ α₀' α₁' : ℝ}
    (hκ₀ : 0 ≤ κ) (hκ : κ ≤ S.L) (hcf : 0 ≤ cf) (h₀' : 0 ≤ α₀') (h₁' : 0 ≤ α₁')
    (hk₀ : 0 ≤ α₀) (hk₁ : 0 ≤ α₁) (hβ : 0 ≤ βd) (hcF : 0 ≤ cF)
    (h₀ : α₀ ≤ κ * √((k - j : ℕ) : ℝ) * α₀') (h₁ : α₁ ≤ κ * √((k - j : ℕ) : ℝ) * α₁') :
    stepNbhd G S βd cF k (stepRadius cf α₀ α₁) U X ⊆
      stepNbhd G S βd cF j (stepRadius cf α₀' α₁') U X :=
  stepNbhd_subset_of_le_mul_sqrt hjk hκ (stepRadius_nonneg hcf h₀' h₁')
    (stepRadius_nonneg hcf hk₀ hk₁) hβ hcF
    (stepRadius_le_mul hcf (mul_nonneg hκ₀ (Real.sqrt_nonneg _)) h₀ h₁)

/-- **The trivial pair lies in `𝒮_n(1)`** ([WL] `def:dressed-loop`(iii): the reference data is a
point of the space of the step), for a positive radius and `c_F > 0`: the form is `A' = 0`, the
plaquettes of `1` are `1`, and the second entry `0` is of the size `0`. -/
theorem isStepNbhdRep_trivial (ha : 0 < a) (hcF : 0 < cF) :
    IsStepNbhdRep G S βd cF n a (1 : Config N S.size) (PairOn.trivial : PairOn N X) 0 where
  eq b := by ext1; simp
  form_mem _ _ := GaugeGroup.lie_subset_lieC G.zero_mem_lie
  form_lt _ _ := by simpa using ha
  grad_lt _ _ _ _ := by simpa [Dfw, Ad] using ha
  plaq_lt _ _ _ _ _ := by
    have : 0 < cF * a * (S.spacing 0 / S.spacing n) ^ 2 := by
      have := S.spacing_pos 0
      have := S.spacing_pos n
      positivity
    simpa [PairOn.toConfig_trivial, hs, hs2, ntr] using this
  J_mem _ := GaugeGroup.lie_subset_lieC G.zero_mem_lie
  size := ⟨0, le_rfl, ha, HasDivergenceSize.of_norm_le le_rfl fun _ _ ↦
    ⟨GaugeGroup.lie_subset_lieC G.zero_mem_lie, by simp⟩⟩

/-- **The trivial pair lies in `𝒮_n(1)|_X`**, for a positive radius and `c_F > 0`. -/
theorem trivial_mem_stepNbhd (ha : 0 < a) (hcF : 0 < cF) :
    (PairOn.trivial : PairOn N X) ∈ stepNbhd G S βd cF n a 1 X :=
  ⟨0, isStepNbhdRep_trivial ha hcF⟩

/-! ### Gauge covariance -/

namespace IsStepNbhdRep

/-- **The conditions `eq:space-of-step` are gauge covariant** ([WL] `sec:carried-complex`: "a gauge
transformation `v` with values in `G` maps `𝒮_n(U)|_X` onto `𝒮_n(U^v)|_X`, by the invariance of
the norm"): if the form `A'` represents `q` about `U`, then `Ad_u A'` represents `q^u` about `U^u`,
for a gauge transformation `u` with values in `G`.  The norms of the form, of its covariant
differences (`lem:covariance`) and of the plaquettes are invariant, and so is the size of the
second entry (`HasDivergenceSize.gauge`). -/
theorem gauge (h : IsStepNbhdRep G S βd cF n a U q A') (u : Site S.size → G.carrier) :
    IsStepNbhdRep G S βd cF n a (U.gauge fun x ↦ (u x : GLN)) (q.gauge fun x ↦ (u x : GLN))
      (AdF1 (fun x ↦ (u x : GLN)) A') where
  eq b := by
    rw [PairOn.gauge_U, h.eq, AdF1, ← Ad_smul, ← expU_conj]
    simp only [Config.gauge]
    group
  form_mem b hb := GaugeGroup.Ad_mem_lieC_of_mem (u _).2 (h.form_mem b hb)
  form_lt b hb := by
    rw [norm_AdF1_apply]
    exact h.form_lt b hb
  grad_lt x μ ν hp := by
    rw [show AdF1 (fun x ↦ (u x : GLN)) A' ν = AdF0 (fun x ↦ (u x : GLN)) (A' ν) from rfl,
      Dfw_gauge, AdF0, G.opNorm_Ad (u x).2]
    exact h.grad_lt x μ ν hp
  plaq_lt x μ ν hμν hp := by
    rw [hs_plaq_toConfig_gauge_sub_one (p := (x, μ, ν)) u hp]
    exact h.plaq_lt x μ ν hμν hp
  J_mem b := GaugeGroup.Ad_mem_lieC_of_mem (u _).2 (h.J_mem b)
  size := let ⟨γ, hγ, hγa, hJ⟩ := h.size; ⟨γ, hγ, hγa, hJ.gauge fun x _ ↦ (u x).2⟩

/-- **The conditions in the form of the gauge action**: if `A'` represents `q` about `U`, then
`Ad_v A'` represents `v • q` about `v • U`, for a gauge transformation `v` with values in `G`
(acting through `GaugeTransform.map G.carrier.subtype`). -/
theorem smul (h : IsStepNbhdRep G S βd cF n a U q A') (v : GaugeTransform G.carrier S.size) :
    IsStepNbhdRep G S βd cF n a (GaugeTransform.map G.carrier.subtype v • U)
      (GaugeTransform.map G.carrier.subtype v • q) (AdF1 (fun x ↦ (v x : GLN)) A') :=
  h.gauge v

end IsStepNbhdRep

/-- **A gauge transformation with values in `G` maps `𝒮_n(U)|_X` into `𝒮_n(U^v)|_X`** ([WL]
`sec:carried-complex`). -/
theorem PairOn.smul_mem_stepNbhd (hq : q ∈ stepNbhd G S βd cF n a U X)
    (v : GaugeTransform G.carrier S.size) :
    GaugeTransform.map G.carrier.subtype v • q ∈
      stepNbhd G S βd cF n a (GaugeTransform.map G.carrier.subtype v • U) X :=
  let ⟨_, h⟩ := hq
  ⟨_, h.smul v⟩

/-- **A pair lies in `𝒮_n(U)|_X` iff its transform lies in `𝒮_n(U^v)|_X`**, for a gauge
transformation `v` with values in `G`. -/
theorem PairOn.smul_mem_stepNbhd_iff (v : GaugeTransform G.carrier S.size) :
    GaugeTransform.map G.carrier.subtype v • q ∈
        stepNbhd G S βd cF n a (GaugeTransform.map G.carrier.subtype v • U) X ↔
      q ∈ stepNbhd G S βd cF n a U X := by
  refine ⟨fun h ↦ ?_, fun h ↦ PairOn.smul_mem_stepNbhd h v⟩
  have := PairOn.smul_mem_stepNbhd h v⁻¹
  rwa [← mul_smul, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul, one_smul] at this

open scoped Pointwise in
/-- **A gauge transformation with values in `G` maps `𝒮_n(U)|_X` onto `𝒮_n(U^v)|_X`** ([WL]
`sec:carried-complex`: "a gauge transformation `v` with values in `G` maps `𝒮_n(U)|_X` onto
`𝒮_n(U^v)|_X`, by the invariance of the norm"). -/
theorem smul_stepNbhd (v : GaugeTransform G.carrier S.size) :
    GaugeTransform.map G.carrier.subtype v • stepNbhd G S βd cF n a U X =
      stepNbhd G S βd cF n a (GaugeTransform.map G.carrier.subtype v • U) X := by
  ext q
  rw [Set.mem_smul_set_iff_inv_smul_mem, ← PairOn.smul_mem_stepNbhd_iff v, smul_inv_smul]

/-! ### The pair of a configuration with its current -/

/-- **The pair of a configuration with its current lies in its own set `𝒮_n(U)|_X`** ([WL]
`sec:carried-complex`(b): "the pair of `U_{k+1}` and its current `J_{k+1}` is a point of
`𝒮_{k+1}(U_{k+1})`"), with the form `A' = 0`, for a configuration with values in `G`, a current at
a real spacing `c`, a positive radius, plaquettes of `X` with `|U(∂p) - 1| < c_F 𝖺_n L^{-2n}`, and
a current of a size less than `𝖺_n` in divergence form on `X`.  These are the four conditions of
`eq:space-of-step` at `α = 0`; [WL] obtains the last two for the backgrounds of the run from Core
`lem:old-tests`(ii) and `lem:critical-current`, for `γ` small. -/
theorem isStepNbhdRep_ofCurrent {c : ℂ} (hc : c.im = 0) (hG : G.LieInput)
    (hU : LatticeKappa.IsGField G U) (ha : 0 < a)
    (hplaq : ∀ x μ ν, μ ≠ ν → plaqCorners x μ ν ⊆ X →
      hs (((plaq U μ ν x : GLN) : Mat) - 1) < cF * a * (S.spacing 0 / S.spacing n) ^ 2)
    (hJ : ∃ γ, 0 ≤ γ ∧ γ < a ∧ HasDivergenceSize G S U X n βd γ (PairOn.ofCurrent c hG X U).J) :
    IsStepNbhdRep G S βd cF n a U (PairOn.ofCurrent c hG X U) 0 where
  eq b := by simp [PairOn.ofCurrent]
  form_mem _ _ := GaugeGroup.lie_subset_lieC G.zero_mem_lie
  form_lt _ _ := by simpa using ha
  grad_lt _ _ _ _ := by simpa [Dfw, Ad] using ha
  plaq_lt x μ ν hμν hp := by
    rw [plaq_congr_of_bondsIn (U := (PairOn.ofCurrent c hG X U).toConfig)
      (PairOn.toConfig_ofConfig U _) hp]
    exact hplaq x μ ν hμν hp
  J_mem b := GaugeGroup.lie_subset_lieC (current_mem_lie_of_isGField hG hc hU _ _)
  size := hJ

/-- **The pair of a configuration with a small current lies in its own set `𝒮_n(U)|_X`**
(`isStepNbhdRep_ofCurrent`), for a current with `a_n³ |J(U)(b)| ≤ γ < 𝖺_n` at the interior bonds
of `X`: [WL]'s "a second entry with `√N |𝐉(b)| < 𝖺_n L^{-3n}` at every bond is the case `K = 0`,
`ψ = 0`" (`HasDivergenceSize.of_norm_le`). -/
theorem ofCurrent_mem_stepNbhd {c : ℂ} (hc : c.im = 0) (hG : G.LieInput)
    (hU : LatticeKappa.IsGField G U) (ha : 0 < a)
    (hplaq : ∀ x μ ν, μ ≠ ν → plaqCorners x μ ν ⊆ X →
      hs (((plaq U μ ν x : GLN) : Mat) - 1) < cF * a * (S.spacing 0 / S.spacing n) ^ 2)
    {γ : ℝ} (hγ : 0 ≤ γ) (hγa : γ < a)
    (hJ : ∀ b ∈ innerBondsIn X, S.spacing n ^ 3 * ‖current c hG U b.1 b.2‖ ≤ γ) :
    PairOn.ofCurrent c hG X U ∈ stepNbhd G S βd cF n a U X :=
  ⟨0, isStepNbhdRep_ofCurrent hc hG hU ha hplaq ⟨γ, hγ, hγa,
    HasDivergenceSize.of_norm_le hγ fun b hb ↦
      ⟨GaugeGroup.lie_subset_lieC (current_mem_lie_of_isGField hG hc hU _ _), hJ b hb⟩⟩⟩

/-! ### The real configurations of the step of a term -/

namespace CoreTerm

variable {C : CubeSystem} {G : GaugeGroup N} {k : ℕ} (t : CoreTerm C G k)

/-- **The real configurations of the step of a term, with their outer variables** ([WL]
`def:dressed-loop`(iii): "the trivial configuration, the backgrounds `U_k(V_k)` of the block
fields `V_k` in the support of the test functions of the term, and the transforms of these by
`G`-valued gauge transformations"): the gauge transforms `v • 1` of the trivial configuration with
the outer variables `0`, and the gauge transforms `v • U` of the backgrounds `U` of the term at the
fields of its support, with the outer variables of the term rotated by the adjoint action of `v`
(as in the covariance law of the insertions, `DressedLoopForm.IsDressed`). -/
def realPoints : Set (GField G C.size × ((j : ℕ) → Form1 N (C.cellNum j))) :=
  {p | ∃ v : GaugeTransform G.carrier C.size, p = (v • 1, 0) ∨ ∃ x, t.integrand x ≠ 0 ∧
    p = (v • t.backgroundField x, C.adLatticeForms (fun y ↦ (v y : GLN)) (t.outerVariables x))}

/-- The trivial configuration with the outer variables `0` is a real configuration of the step. -/
theorem one_mem_realPoints : ((1 : GField G C.size), 0) ∈ t.realPoints :=
  ⟨1, .inl (by rw [one_smul])⟩

/-- The background of the term at a field of its support, with the outer variables, is a real
configuration of the step. -/
theorem mem_realPoints_of_integrand_ne_zero {x : t.Field} (hx : t.integrand x ≠ 0) :
    (t.backgroundField x, t.outerVariables x) ∈ t.realPoints := by
  refine ⟨1, .inr ⟨x, hx, ?_⟩⟩
  have h1 : (fun y ↦ ((1 : GaugeTransform G.carrier C.size) y : GLN)) = 1 := rfl
  rw [one_smul, h1, C.adLatticeForms_one]

/-- **The real configurations are invariant under the gauge transformations with values in `G`**,
the outer variables rotating by the adjoint action. -/
theorem smul_mem_realPoints {p : GField G C.size × ((j : ℕ) → Form1 N (C.cellNum j))}
    (hp : p ∈ t.realPoints) (w : GaugeTransform G.carrier C.size) :
    (w • p.1, C.adLatticeForms (fun y ↦ (w y : GLN)) p.2) ∈ t.realPoints := by
  have hmul (v : GaugeTransform G.carrier C.size) :
      (fun y ↦ ((w * v) y : GLN)) = (fun y ↦ (w y : GLN)) * fun y ↦ (v y : GLN) := rfl
  obtain ⟨v, rfl | ⟨x, hx, rfl⟩⟩ := hp
  · exact ⟨w * v, .inl (by rw [mul_smul, Scales.adLatticeForms_zero])⟩
  · exact ⟨w * v, .inr ⟨x, hx, by rw [mul_smul, hmul, C.adLatticeForms_adLatticeForms]⟩⟩

/-- **The pairs of the sets `𝒮_k(U)` about the real configurations of the step** ([WL]
`def:dressed-loop`(iii): "The space of the step `k` contains the sets `𝒮_k(U)`"), with the outer
variables of the real configuration: the pairs `(q, o)` on the torus with `q ∈ 𝒮_k(U)` for a real
configuration `(U, o)` of the step (`realPoints`), with the radius `a` (the radius `𝖺_k` of the
step, `stepRadius`), the constant `c_F` and the Hölder exponent `β_d`. -/
def stepNbhdPoints (βd cF a : ℝ) :
    Set (PairOn N (univ : Finset (Site C.size)) × ((j : ℕ) → Form1 N (C.cellNum j))) :=
  {p | ∃ V, (V, p.2) ∈ t.realPoints ∧ p.1 ∈ stepNbhd G C.toScales βd cF k a V.toConfig univ}

/-- The pairs of `𝒮_k(U)` about a real configuration `(U, o)` of the step, with the outer variables
`o`, are pairs of `stepNbhdPoints`. -/
theorem mk_mem_stepNbhdPoints {βd cF a : ℝ} {V : GField G C.size}
    {o : (j : ℕ) → Form1 N (C.cellNum j)} (hV : (V, o) ∈ t.realPoints)
    {q : PairOn N (univ : Finset (Site C.size))}
    (hq : q ∈ stepNbhd G C.toScales βd cF k a V.toConfig univ) :
    (q, o) ∈ t.stepNbhdPoints βd cF a :=
  ⟨V, hV, hq⟩

/-- **The pair of a background with its current, with the outer variables, is a pair of
`stepNbhdPoints`** when it lies in `𝒮_k(U)` about the background ([WL] `sec:carried-complex`(b)):
the background at a field of the support is a real configuration of the step. -/
theorem ofCurrent_mem_stepNbhdPoints {βd cF a : ℝ} {c : ℂ} (hG : G.LieInput) {x : t.Field}
    (hx : t.integrand x ≠ 0)
    (h : PairOn.ofCurrent c hG univ (t.backgroundConfig x) ∈
      stepNbhd G C.toScales βd cF k a (t.backgroundConfig x) univ) :
    (PairOn.ofCurrent c hG univ (t.backgroundConfig x), t.outerVariables x) ∈
      t.stepNbhdPoints βd cF a :=
  t.mk_mem_stepNbhdPoints (t.mem_realPoints_of_integrand_ne_zero hx) h

/-- **The reference data is a point of `𝒮_k(1)`** ([WL] `def:dressed-loop`(iii)), for a positive
radius and `c_F > 0`. -/
theorem trivial_mem_stepNbhdPoints {βd cF a : ℝ} (ha : 0 < a) (hcF : 0 < cF) :
    (PairOn.trivial, 0) ∈ t.stepNbhdPoints βd cF a :=
  t.mk_mem_stepNbhdPoints t.one_mem_realPoints (by
    rw [GField.toConfig_one]
    exact trivial_mem_stepNbhd ha hcF)

/-- **The pairs of the sets `𝒮_k(U)` about the real configurations are gauge invariant** ([WL]
`sec:carried-complex`: a gauge transformation with values in `G` maps `𝒮_k(U)` onto `𝒮_k(U^v)`,
and the real configurations are invariant, `smul_mem_realPoints`), the outer variables rotating by
the adjoint action. -/
theorem smul_mem_stepNbhdPoints {βd cF a : ℝ}
    {p : PairOn N (univ : Finset (Site C.size)) × ((j : ℕ) → Form1 N (C.cellNum j))}
    (hp : p ∈ t.stepNbhdPoints βd cF a) (w : GaugeTransform G.carrier C.size) :
    (GaugeTransform.map G.carrier.subtype w • p.1,
      C.adLatticeForms (fun y ↦ (w y : GLN)) p.2) ∈ t.stepNbhdPoints βd cF a := by
  obtain ⟨V, hV, hq⟩ := hp
  refine ⟨w • V, t.smul_mem_realPoints hV w, ?_⟩
  rw [GField.toConfig_smul]
  exact PairOn.smul_mem_stepNbhd hq w

end CoreTerm

end CoreLean.WilsonLoop
