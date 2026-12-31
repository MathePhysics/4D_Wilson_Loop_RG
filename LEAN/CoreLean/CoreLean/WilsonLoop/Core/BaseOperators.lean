module

public import CoreLean.BlockExtensionFinal
public import CoreLean.LocalUnitsFinal
public import CoreLean.RetainedBaseOperators
public import CoreLean.RetainedDivergenceOperatorChart
public import CoreLean.RetainedLandauBox
public import CoreLean.WilsonLoop.Core.MovedPairForms
public import CoreLean.WilsonLoop.Core.ResponseOperator

/-!
# The operators at a base

The existence clause of Core, `lem:collar-kernels`, for a sequence of domains with the block size
`M₁` of the propagators: at a gauge field with the bounds `eq:base-setting` on a neighbourhood of the
Dirichlet domain, a complex form with the bounds `eq:base-setting-complex`, and a second entry which
is bounded pointwise, the operators of `def:operators`, `def:landau-operators` and
`def:fluctuation-propagator` exist, with their bounds.

## Main statements

* `CoreLean.WilsonLoop.BaseConstants`: the constants.
* `CoreLean.WilsonLoop.HasBaseOperators`: the operators at a pair with their bounds.
* `CoreLean.WilsonLoop.exists_operators_at_base`: `HasBaseOperators` with constants which depend on `L`,
  `G` and the Hölder exponent.

## Implementation notes

The second entry of a base is bounded by its size only. It is of the form `D^*K + Dψ + p` with
`K = 0`, `ψ = 0`, so that it satisfies the conditions with every Hölder exponent `β`. The exponent is
that of the bounds of the operators. The threshold depends on it; the bounds for `β` imply those for
the smaller exponents.

## References

* Core, `lem:collar-kernels`, `lem:base-setting`, `thm:propagators`, `thm:landau-operators`,
  `thm:fluctuation-propagator`.
-/

@[expose] public section

open Set

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom WalkLocal SFBounds SequenceOperators PairConcrete BlockFormDirichlet
  RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **A second entry which is bounded pointwise is a divergence source** with `K = 0`, `ψ = 0`. -/
theorem retainedPairDivergenceWitness_of_pointwise (hG : G.LieInput) (T : SeqDom)
    (V : Config N (SequenceAverages.N0 T)) {J : Form1 N (SequenceAverages.N0 T)} {β γ : ℝ}
    (hγ : 0 ≤ γ) (hJ : ∀ μ x, J μ x ∈ G.lieC)
    (hb : ∀ μ x, vectorBlockSpacing T x ^ 3 * ‖J μ x‖ ≤ γ) :
    RetainedPairDivergenceWitness (S := T) G V J β γ 0 0 J := by
  have h0 : (0 : Matrix (Fin N) (Fin N) ℂ) ∈ G.lieC := (G.lieCSubmodule hG).zero_mem
  refine ⟨fun _ _ _ ↦ h0, fun _ _ _ ↦ by simp, fun _ ↦ h0, hJ, ?_,
    fun y ↦ ⟨0, 0, le_rfl, le_rfl, by simpa using hγ, fun x _ i ↦ by simp,
      fun x x' γ' _ _ _ _ _ i ↦ by simp [Ad]⟩,
    fun y ↦ ⟨0, 0, le_rfl, le_rfl, by simpa using hγ, fun x _ i ↦ by simp,
      fun x x' γ' _ _ _ _ _ i ↦ by simp [Ad]⟩, hb⟩
  funext i x
  simp [landauDivergenceCurrent, Ds2, Dbw, Dfw, Ad, D0]

/-- **The constants of the operators at a base** (Core, `lem:collar-kernels`): the numbers `P` of the
propagators, the rate `θ` of the weights of the minimisers, the bound `Bd`, the constants of the averages
and of the comparison with the reference field, the lower bound `ϱ` of the separation, and the threshold
`ϑ` of the bounds of the field, of the form and of the current. -/
structure BaseConstants (N L : ℕ) where
  /-- The numbers of the propagators: block size, separation, rate and bounds. -/
  P : RetainedPropagatorCorollaryParameters L
  /-- The rate of the weights for the minimisers is `θ/2`. -/
  θ : ℝ
  /-- The bound of the operators. -/
  Bd : ℝ
  /-- The bound of the kernel of the averaged propagator at the reference field. -/
  κ : ℝ
  /-- The lower bound of the averaged propagator at the reference field. -/
  γb : ℝ
  /-- The constant of the difference of the averaged propagators. -/
  CT : ℝ
  /-- The bound of the projection on the gauge condition. -/
  CP : ℝ
  /-- The bound of the propagator after the transposed projection. -/
  CR : ℝ
  /-- The bound of the kernels of the averages. -/
  CQ : ℝ
  /-- The lower bound of the separation of the domains. -/
  ϱ : ℝ
  /-- The threshold of the bounds of the pair. -/
  ϑ : ℝ
  θ_pos : 0 < θ
  rate_pos : 0 < P.rate
  θ_le : θ ≤ P.rate / 16
  one_le_Bd : 1 ≤ Bd
  one_le_κ : 1 ≤ κ
  γb_pos : 0 < γb
  CT_nonneg : 0 ≤ CT
  three_le_CQ : 3 ≤ CQ
  coefficient_nonneg : 0 ≤ P.coefficient N
  ϑ_pos : 0 < ϑ

/-- **The operators at a pair with their bounds** (Core, `lem:collar-kernels`): the chart of the background
`(U, X)`, which contains the bounds of the averages and of the operators on functions, and the operators at
the pair with the second entry `J`, with their bounds in the weighted norms, for every decomposition
`J = D^*K + Dψ + p` with the bounds of `RetainedPairDivergenceWitness`. One decomposition exists. The operators
do not depend on it, but the data in which `Δ'_π` is of divergence form do. -/
structure HasBaseOperators (hG : G.LieInput) {L : ℕ} (C : BaseConstants N L) (S : SeqDom)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
    (X J : Form1 N (SequenceAverages.N0 S)) (α₁ β γ : ℝ) : Prop where
  chart : ∃ α₀ a : ℝ, RetainedDivergenceOperatorChartAt (S := S) hG C.P ΩD U X α₀ α₁ a C.θ C.CQ C.κ C.γb C.CT
    C.CP C.CR
  witness : ∃ (K : Form2 N (SequenceAverages.N0 S)) (ψ : Form0 N (SequenceAverages.N0 S))
    (p : Form1 N (SequenceAverages.N0 S)),
    RetainedPairDivergenceWitness (S := S) G (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) J β γ K ψ p
  divergence : ∀ (K : Form2 N (SequenceAverages.N0 S)) (ψ : Form0 N (SequenceAverages.N0 S))
    (p : Form1 N (SequenceAverages.N0 S)),
    RetainedPairDivergenceWitness (S := S) G (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) J β γ K ψ p →
    RetainedDivergenceOperatorsAt (S := S) hG ΩD U X K ψ p C.P.rate
      (retainedGlobalBoundConstant S C.P.rate (C.P.coefficient N)) C.θ C.Bd C.κ C.γb C.CT α₁ β γ C.CQ

namespace HasBaseOperators

variable {hG : G.LieInput} {L : ℕ} {C : BaseConstants N L} {S : SeqDom} {ΩD : Set (Tor (ellT S.L S.mT))}
  {U : Config N (SequenceAverages.N0 S)} {X J : Form1 N (SequenceAverages.N0 S)} {α₁ β γ : ℝ}

/-- The bounds of the operators at one decomposition of the current. -/
theorem exists_divergence (h : HasBaseOperators hG C S ΩD U X J α₁ β γ) :
    ∃ (K : Form2 N (SequenceAverages.N0 S)) (ψ : Form0 N (SequenceAverages.N0 S))
      (p : Form1 N (SequenceAverages.N0 S)),
      J = landauDivergenceCurrent (S := S) (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) K ψ p ∧
      RetainedDivergenceOperatorsAt (S := S) hG ΩD U X K ψ p C.P.rate
        (retainedGlobalBoundConstant S C.P.rate (C.P.coefficient N)) C.θ C.Bd C.κ C.γb C.CT α₁ β γ C.CQ := by
  obtain ⟨K, ψ, p, hw⟩ := h.witness
  exact ⟨K, ψ, p, hw.2.2.2.2.1, h.divergence K ψ p hw⟩

/-- The operators of Core, `prop:pair-operators`, at the pair. -/
theorem pair (h : HasBaseOperators hG C S ΩD U X J α₁ β γ) :
    RetainedPairOperatorsAt (S := S) hG ΩD U X J C.P.rate
      (retainedGlobalBoundConstant S C.P.rate (C.P.coefficient N)) C.θ C.Bd C.κ C.γb C.CT α₁ γ := by
  obtain ⟨K, ψ, p, hJ, h⟩ := h.exists_divergence
  rw [hJ]
  exact h.1.1

/-- The inputs of the identities of the response (Core, `lem:collar-kernels`(i), (ii)). -/
theorem response (h : HasBaseOperators hG C S ΩD U X J α₁ β γ) :
    HasResponseOperators (S := S) hG ΩD (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) J := by
  obtain ⟨α₀, a, hc⟩ := h.chart
  exact HasResponseOperators.of_chart hc h.pair

/-- The averages are bounded in the weighted norms. -/
theorem average (h : HasBaseOperators hG C S ΩD U X J α₁ β γ) :
    RetainedAverageWeighted S hG (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) C.P.rate C.CQ := by
  obtain ⟨α₀, a, hc⟩ := h.chart
  exact hc.average

/-- The operators on functions are bounded in the weighted norms (Core, `lem:collar-kernels`(v)). -/
theorem globalGreen (h : HasBaseOperators hG C S ΩD U X J α₁ β γ) :
    RetainedGlobalGreenClaims hG ΩD (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) C.P.rate
      (retainedGlobalBoundConstant S C.P.rate (C.P.coefficient N)) := by
  obtain ⟨α₀, a, hc⟩ := h.chart
  exact hc.globalGreen

end HasBaseOperators

/-- The chart depends on the rate and on the bounds of the propagators only, not on the block size, so that
the block size can be enlarged. -/
theorem _root_.CoreLean.WalkLocal.RetainedDivergenceOperatorChartAt.commonParameters {hG : G.LieInput}
    {S : SeqDom} {L : ℕ} (hL : 1 < (L : ℝ)) {P : RetainedPropagatorCorollaryParameters L} (mBox : ℕ)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}
    {X : Form1 N (SequenceAverages.N0 S)} {α₀ α₁ a θ CQ κ γb CT CP CR : ℝ}
    (h : RetainedDivergenceOperatorChartAt (S := S) hG P ΩD U X α₀ α₁ a θ CQ κ γb CT CP CR) :
    RetainedDivergenceOperatorChartAt (S := S) hG (retainedBaseCommonParameters hL P mBox) ΩD U X α₀ α₁ a θ
      CQ κ γb CT CP CR :=
  { h with }

/-- **A sequence reblocked to its own block size is the sequence**, for the statements on the operators:
the separation of the reblocked sequence is `R L^0 = R`. -/
theorem HasBaseOperators.of_reblock_self {hG : G.LieInput} {S : SeqDom} {m : ℕ} (hm : m ≤ S.mM)
    (hmm : S.mM = m) (hC : RetainedBaseCells S m) {L : ℕ} {C : BaseConstants N L}
    {ΩD : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}
    {X J : Form1 N (SequenceAverages.N0 S)} {α₁ β γ : ℝ}
    (h : HasBaseOperators hG C (retainedBaseReblock S m hm hC) ΩD U X J α₁ β γ) :
    HasBaseOperators hG C S ΩD U X J α₁ β γ := by
  subst hmm
  have key : ∀ (r : ℕ) (h₁ : 1 ≤ r) (h₂ : ∀ j, 1 ≤ j → j < S.k → (S.Ω j)ᶜ.Nonempty →
      (S.Ω (j + 1)).Nonempty → ((r * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k j < setDist (S.Ω j)ᶜ (S.Ω (j + 1))),
      r = S.R →
      HasBaseOperators hG C { S with R := r, one_le_R := h₁, sep := h₂ } ΩD U X J α₁ β γ →
      HasBaseOperators hG C S ΩD U X J α₁ β γ := by
    rintro r h₁ h₂ rfl h
    exact h
  exact key (S.R * S.L ^ (S.mM - S.mM)) (retainedBaseReblock S S.mM hm hC).one_le_R
    (retainedBaseReblock S S.mM hm hC).sep (by rw [Nat.sub_self, pow_zero, mul_one]) h

/-- **The operators at a base** (Core, `lem:collar-kernels`, the existence and the bounds of
`thm:propagators`, `thm:landau-operators` and `thm:fluctuation-propagator`), for `L ≥ 3` odd: there
are the numbers `P` of the propagators, bounds and a threshold `c > 0`, which depend on `L`, `G` and a
Hölder exponent `β` only, such that for every sequence with the block size `M₁ = L^{m₁}` and
`RM₁ ≥ ϱ`, every wide union `ΩD` of cubes which contains `Ω₁`, a gauge field with the bounds `eq:base-setting` on a neighbourhood
`Z` with `α ≤ c`, a complex form `X` with `eq:base-setting-complex` and `α₁ ≤ c`, and a second entry
`J` with `b³‖J‖ ≤ γ ≤ c`, the operators exist at the pair. -/
theorem exists_operators_at_base (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) {L : ℕ} (hL : 3 ≤ L)
    (hodd : Odd L) {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) :
    ∃ C : BaseConstants N L,
      ∀ (S : SeqDom) (hSL : S.L = L) (hm : C.P.size.m₁ ≤ S.mM), S.mM ≤ C.P.size.m₁ →
        10 * S.L ^ S.mM < S.L ^ S.mT → C.ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
        ∀ ΩD : Set (Tor (ellT S.L S.mT)), S.Ω 1 ⊆ ΩD → S.IsWide ΩD →
        (∃ C : Set (Tor (ellT S.L S.mT)), C ⊆ Lat (ellT S.L S.mT) (sM S 0) ∧
          ΩD = ⋃ x ∈ C, cell (sM S 0) x) →
        ∀ Z : Set (Site (SequenceAverages.N0 S)),
          RetainedBaseNeighbourhood S C.P.size.m₁ C.P.size.R_sf ΩD Z →
        ∀ (U : Config N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → α ≤ C.ϑ →
          (∀ μ x, x ∈ Z → x + unit _ μ ∈ Z → U μ x ∈ G.carrier) →
          RetainedBaseFieldBounds (S := S) hG Z U α →
        ∀ (X : Form1 N (SequenceAverages.N0 S)) (α₁ : ℝ), 0 ≤ α₁ → α₁ ≤ C.ϑ →
          RetainedBaseComplexBounds (S := S) G Z U X α₁ →
        ∀ (J : Form1 N (SequenceAverages.N0 S)) (γ : ℝ), 0 ≤ γ → γ ≤ C.ϑ →
          (∀ μ x, J μ x ∈ G.lieC) → (∀ μ x, vectorBlockSpacing S x ^ 3 * ‖J μ x‖ ≤ γ) →
          HasBaseOperators hG C S ΩD (retainedBaseGaugeExtension Z U) X J α₁ β γ := by
  have hcS : 0 < retainedVectorSchauderGaugeCutoff N := WalkFamilies.schauderGaugeCutoff_pos
  obtain ⟨a, ha, hDiv⟩ := retained_landau_divergence_with_global_constants_positive_uniform hG hGc hconn hL
  obtain ⟨P₀, cPair, θ, ϱ, CQ, κ, γb, CT, CP, CR, hcPair, hθ, hr, hθr, hCQ, hκ, hγb, hCT, hB₀, hOp⟩ :=
    retained_divergence_operators_with_chart hG hGc hconn (SeqDom.torus L hodd hL)
      (cS := retainedVectorSchauderGaugeCutoff N) le_rfl
      (retained_divergence_operator_uniform_chart G hGc hG hconn L hodd hL (cAvg := 1) one_pos ha 1
        (retainedVectorSchauderGaugeCutoff N)) hDiv
  obtain ⟨cDiv, Bd, hcDiv, -, hBd, hOp⟩ := hOp β hβ hβ₁
  obtain ⟨mBox, hBox⟩ := RetainedGauge.retained_landau_box_at_least (SeqDom.torus L hodd hL) G hG hGc hconn
  have hL₂ : (1 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 1 < L)
  obtain ⟨P, hP⟩ : ∃ P : RetainedPropagatorCorollaryParameters L,
    P = retainedBaseCommonParameters hL₂ P₀ mBox := ⟨_, rfl⟩
  obtain ⟨c₅, B₂, hc₅, hB₂, hGauge⟩ := hBox P.size.m₁ P.size.R_sf (hP ▸ le_max_right _ _)
    P.size.R_sf_ge hL hodd ((by have := P.size.R_sf_ge; omega : 2 ≤ P.size.R_sf).trans
      (Nat.le_mul_of_pos_right _ (pow_pos (by change 0 < L; omega) _)))
  have hSet := retained_base_setting_from_uniform_box hG hGc hconn P cPair 1 1
    (retainedVectorSchauderGaugeCutoff N) θ ϱ one_pos hB₂ hGauge
  -- the thresholds
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  obtain ⟨M₁, hM₁⟩ : ∃ M₁ : ℝ, M₁ = (L : ℝ) ^ P.size.m₁ := ⟨_, rfl⟩
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : ℝ, R₁ = (P.size.R_sf : ℝ) := ⟨_, rfl⟩
  have hM₁₀ : 0 < M₁ := hM₁ ▸ pow_pos hL₀ _
  have hR₁₀ : 0 ≤ R₁ := hR₁ ▸ Nat.cast_nonneg _
  obtain ⟨Creg, hCreg⟩ : ∃ Creg : ℝ, Creg = (1 + R₁ / 5) * B₂ * (L : ℝ) ^ 3 := ⟨_, rfl⟩
  have hCreg₀ : 0 ≤ Creg := hCreg ▸ by positivity
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = (20 * (L : ℝ) + 3 * R₁) * M₁ * (L : ℝ) ^ 3 := ⟨_, rfl⟩
  have hK₁₀ : 0 < K₁ := hK₁ ▸ by positivity
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℝ, K₂ = 30 * (N : ℝ) * (L : ℝ) ^ 3 * M₁ * Creg := ⟨_, rfl⟩
  have hK₂₀ : 0 ≤ K₂ := hK₂ ▸ by positivity
  obtain ⟨cR, hcR⟩ : ∃ cR : ℝ, cR = retainedRegularSettingCutoff (S := SeqDom.torus L hodd hL) P N cPair
      1 1 (retainedVectorSchauderGaugeCutoff N) := ⟨_, rfl⟩
  have hcR₀ : 0 < cR := hcR ▸ WalkFamilies.regCutoff_pos (T := SeqDom.torus L hodd hL) P hcPair one_pos
    one_pos hcS
  have hcSet : 0 < min (c₅ / K₁) (cR / (1 + K₂)) := lt_min (by positivity) (by positivity)
  obtain ⟨r₁, hr₁⟩ : ∃ r₁ : ℝ, r₁ = max 1 ((16 * Real.log L + 4) / (1 / 2 * (θ / 2))) := ⟨_, rfl⟩
  refine ⟨⟨P, θ, Bd, κ, γb, CT, CP, CR, CQ, max (21 * L * L ^ P.size.m₁) (max ϱ (max r₁ (6 * L * R₁ * M₁))),
    min (min (c₅ / K₁) (cR / (1 + K₂)) / 2) cDiv, hθ, by rw [hP]; exact hr, by rw [hP]; exact hθr, hBd, hκ,
    hγb, hCT, hCQ, by rw [hP]; exact hB₀, by positivity⟩, ?_⟩
  intro S hSL hm hm' hT hϱ ΩD hΩ hW hcell Z hZ U α hα hαc hU hUb X α₁ hα₁ hα₁c hX J γ hγ hγc hJ hJb
  subst hSL
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hm₂ : 2 ≤ P.size.m₁ := by
    have hL₂ : (1 : ℝ) < S.L := by exact_mod_cast (by omega : 1 < S.L)
    have h₀ : P.size.m_sf ≤ P.size.m₀ := (pow_le_pow_iff_right₀ hL₂).1
      (P.size.M₀star_ge.trans P.size.m₀_least.1)
    have h₁ : P.size.m₀ ≤ P.size.m₁ := (pow_le_pow_iff_right₀ hL₂).1 <| by
      refine le_trans ?_ ((le_max_right _ _).trans P.size.m₁_least.1)
      exact le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hL₁ (one_le_pow₀ hL₁))
    exact P.size.m_sf_two.trans (h₀.trans h₁)
  have hmm : S.mM = P.size.m₁ := le_antisymm hm' hm
  have hT₁₆ : 16 ≤ ellT S.L S.mT := by
    have h8 : 8 ≤ S.L ^ S.mT := by have := pow_pos S.Lpos S.mM; omega
    have h8' : (8 : ℝ) ≤ (S.L : ℝ) ^ S.mT := by exact_mod_cast h8
    change 16 ≤ 2 * (S.L : ℝ) ^ S.mT
    linarith only [h8']
  -- the smallness
  have hαset : α + α₁ ≤ min (c₅ / K₁) (cR / (1 + K₂)) := by
    have h₁ := hαc.trans (min_le_left _ _)
    have h₂ := hα₁c.trans (min_le_left _ _)
    linarith only [h₁, h₂]
  have hα₅ : K₁ * α ≤ c₅ := by
    have h : α ≤ c₅ / K₁ := (le_add_of_nonneg_right hα₁).trans (hαset.trans (min_le_left _ _))
    rwa [le_div_iff₀ hK₁₀, mul_comm] at h
  have hγD : γ ≤ cDiv := hγc.trans (min_le_right _ _)
  have hϱ₁ : max ϱ (max (S.toContSeq.r1 (1 / 2) (θ / 2)) (6 * (S.L : ℝ) * R₁ * M₁)) ≤
      ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h : S.toContSeq.r1 (1 / 2) (θ / 2) = r₁ := hr₁.symm
    rw [h]
    exact (le_max_right _ _).trans hϱ
  have h₆ : 6 * (S.L : ℝ) * R₁ * M₁ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hϱ₁
  subst hR₁ hM₁ hCreg hK₁ hK₂ hcR
  -- the theorems on the reblocked sequence
  obtain ⟨hC, hsf, -, -, hBg⟩ := hSet S rfl hm h₆ ΩD hΩ hcell Z hZ U α hα hU hUb hα₅
  obtain ⟨hBg, -⟩ := hBg hW hT₁₆ hϱ₁ X α₁ hα₁ hX hαset
  have hT' : 10 * S.L ^ P.size.m₁ < S.L ^ S.mT := by rw [hmm] at hT; exact hT
  subst hP
  have hBg₀ := retained_base_common_background (S := retainedBaseReblock S _ hm hC) hL₂ P₀ mBox ΩD
    (retainedBaseGaugeExtension Z U) X hBg
  have hwit := retainedPairDivergenceWitness_of_pointwise (β := β) hG (retainedBaseReblock S _ hm hC)
    (AverageHolo.moveC (retainedBaseGaugeExtension Z U) (truncD (retainedBaseReblock S _ hm hC)
      ((retainedBaseReblock S _ hm hC).ef ⁻¹' ΩD) X)) hγ hJ hJb
  have hall := fun (K : Form2 N (SequenceAverages.N0 S)) (ψ : Form0 N (SequenceAverages.N0 S))
      (p : Form1 N (SequenceAverages.N0 S))
      (hw : RetainedPairDivergenceWitness (S := retainedBaseReblock S _ hm hC) G
        (AverageHolo.moveC (retainedBaseGaugeExtension Z U) (truncD (retainedBaseReblock S _ hm hC)
          ((retainedBaseReblock S _ hm hC).ef ⁻¹' ΩD) X)) J β γ K ψ p) ↦
    hOp (retainedBaseReblock S _ hm hC) rfl ΩD (retainedBaseGaugeExtension Z U) X K ψ p _ α₁ _ γ hγ hγD hBg₀
      (.inl hT') (by rw [← hw.2.2.2.2.1]; exact hw)
  exact HasBaseOperators.of_reblock_self hm hmm hC
    ⟨⟨_, a, (hall 0 0 J hwit).1.commonParameters hL₂ mBox⟩, ⟨0, 0, J, hwit⟩, fun K ψ p hw ↦ (hall K ψ p hw).2⟩

end CoreLean.WilsonLoop
