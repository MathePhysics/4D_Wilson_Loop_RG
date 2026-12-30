module

public import CoreLean.WilsonLoop.Core.FixedPointPairExists
public import CoreLean.WilsonLoop.Core.ParameterFieldOnSupport
public import CoreLean.WilsonLoop.Core.SourceFieldAtOne

/-!
# The field with a source of a configuration on a support

The third field of the chain is formed with the walks of the sequence of the label, whose Dirichlet
domain is the support of the label, at a configuration which is regular near this support only
(Core, `def:chain-fields`).  At the parameters `(1, …, 1)` it is the function `𝓗(𝔟; G̃𝔧)` of the pair
of the configuration and its current (Core, `def:operator-triple`):

* the function reads the configuration on the sites of the walks only, so it is that of the
  continuation by `1` (`ParameterFamilies.sourceSolution_congr_of_enl_subset`);
* for the continuation, which is regular everywhere, it is `𝓗(𝔟; G̃𝔧)`
  (`ParameterFamilies.sourceSolution_one_eq`), which does not read the block size;
* `𝓗(𝔟; G̃𝔧)` reads the configuration near the Dirichlet domain only.

## Main statements

* `ParameterFamilies.exists_projectedGreen_current_le`: the source term `G̃𝐉` is at most `C₀α`.
* `ParameterFamilies.exists_sourceSolution_one_eq`: the numbers with which this holds for every
  configuration with small regularity constants, small data, and a small source.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Topology
open Filter

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators BlockFormDirichlet
  RetainedGauge WalkLocal PairConcrete SFBounds BlockFormDirichlet.LayerBump RetainedUnit

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom}
  {ΩD : Set (Tor (ellT S.L S.mT))} {U U' : Config N (SequenceAverages.N0 S)}
  {J J' : Form1 N (SequenceAverages.N0 S)}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

/-- **The pairs do not read the block size** of the sequence
(`IsFixedPointPair.of_retainedBaseReblock` in the other direction). -/
theorem IsFixedPointPair.retainedBaseReblock {m : ℕ} (hm : m ≤ S.mM) (hC : RetainedBaseCells S m)
    {a : ℝ} {C : Forms → retainedLayerBonds S ΩD → Mat} {F : Forms → Forms → Forms}
    (h : IsFixedPointPair (S := S) hG ΩD U J a C F) :
    IsFixedPointPair (S := WalkLocal.retainedBaseReblock S m hm hC) hG ΩD U J a C F := by
  obtain ⟨⟨r, hr, h₁, h₂, h₃⟩, hF⟩ := h
  refine ⟨⟨r, hr, h₁, ?_, ?_⟩, ?_⟩
  · rw [retainedLinearisingHpi_retainedBaseReblock]
    exact h₂
  · rw [retainedLinearisingHpi_retainedBaseReblock]
    exact h₃
  · unfold RetainedNestedDirichletFixedPointData
    rw [retainedNestedDirichletFixedMap_retainedBaseReblock]
    exact hF

/-- **The function `𝓗(μ; f)` reads the configuration and the current near the support** (Core,
`lem:nested-dirichlet`, `def:operator-triple`), for given maps `C` and `F`. -/
theorem retainedNestedDirichletSolution_congr_of_nearD (hΩ : S.IsWide ΩD) (hm : 2 ≤ S.mM)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hU : ∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U i x = U' i x)
    (hJ : ∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → J i x = J' i x) :
    retainedNestedDirichletSolution hG ΩD U J = retainedNestedDirichletSolution hG ΩD U' J' ∧
      retainedSecondProjectedGreen hG ΩD U J = retainedSecondProjectedGreen hG ΩD U' J' := by
  obtain ⟨-, -, -, -, -, hH, -, -, -, -, hH₀, -, hF⟩ :=
    retained_pair_operator_locality hG ΩD U U' J J'
      (retained_landau_wide_domain_conditions ΩD hΩ).1 hm (by exact_mod_cast hRM) hU hJ
  refine ⟨?_, hF⟩
  funext C F μ f
  unfold retainedNestedDirichletSolution retainedNestedDirichletTransform retainedLinearisingHpi
  rw [hH, hH₀]

/-- **The source term `G̃𝐉` reads the configuration near the support** (Core,
`lem:nested-dirichlet`), and so does its norm. -/
theorem projectedGreen_current_congr_of_nearD (hΩ : S.IsWide ΩD) (hm : 2 ≤ S.mM)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hU : ∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U i x = U' i x)
    (hJ : ∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) →
      current (aC S) hG U i x = current (aC S) hG U' i x) :
    landauFieldNorm U (fun _ ↦ 1)
        (retainedSecondProjectedGreen hG ΩD U (current (aC S) hG U) (current (aC S) hG U)) =
      landauFieldNorm U' (fun _ ↦ 1)
        (retainedSecondProjectedGreen hG ΩD U' (current (aC S) hG U') (current (aC S) hG U')) := by
  have h : retainedSecondProjectedGreen hG ΩD U (current (aC S) hG U) (current (aC S) hG U) =
      retainedSecondProjectedGreen hG ΩD U' (current (aC S) hG U') (current (aC S) hG U') := by
    rw [← (retainedDivergence_projected_green_support hG ΩD U _ _).2.1, piF1_congr_of_nearD hJ,
      (retainedNestedDirichletSolution_congr_of_nearD hΩ hm hRM hU hJ).2,
      (retainedDivergence_projected_green_support hG ΩD U' _ _).2.1]
  rw [h]
  exact landauFieldNorm_congr_of_nearD hU
    (retainedDivergence_projected_green_support hG ΩD U' _ _).1 _

end CoreLean.RetainedVariational

namespace CoreLean.WilsonLoop.ParameterFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies
  RetainedVariational RetainedUnit SequenceOperators BlockFormDirichlet PairConcrete RetainedGauge
  SFBounds

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The source term `G̃𝐉` of a regular configuration on a support is small** (Core,
`prop:divergence-operators`, `def:background-field`): in the setting of `exists_sourceSolution_one_eq`
its norm is at most `C₀α`, where `α` is the constant of the regularity of `U`, and `C₀` depends on `L`
and `G` only. -/
theorem exists_projectedGreen_current_le [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (hG : G.LieInput) (R₀ : SeqDom) (hL : 28 ≤ R₀.L) :
    ∃ w₀ : ℕ, ∃ c > 0, ∃ C₀ ≥ (0 : ℝ), ∀ w, w₀ ≤ w → ∀ {Q : SeqDom} {n m : ℕ} {κ : ℝ}
      (_ : ∀ j, n < j → Q.Ω j = ∅), Q.L = R₀.L →
    27 ≤ Q.R → (20 + 2 * (200 * R₀.L)) * R₀.L * R₀.L ^ w * R₀.L ≤ R₀.L ^ Q.mM →
    ∀ (hw : w ≤ Q.mM) (hC : RetainedBaseCells Q w)
      {E : ParameterFamilies (retainedBaseReblock Q w hw hC) hG m n κ}
      {Z : Set (Site (SequenceAverages.N0 Q))}, IsWalkSupport Q n w (200 * R₀.L + 1) E.ΩD Z →
    ∀ {U : Config N (SequenceAverages.N0 Q)} {α : ℝ}, LatticeKappa.IsGField G U → 0 ≤ α → α ≤ c →
      RetainedBaseFieldBounds (S := Q) hG Z U α →
      landauFieldNorm U (fun _ ↦ 1) (retainedSecondProjectedGreen (S := Q) hG E.ΩD U
        (current (aC Q) hG U) (current (aC Q) hG U)) ≤ C₀ * α := by
  obtain ⟨-, m₁, R₁, -, -, -, -, -, -, -, -, -, -, hm₂, -, -, -, -, -, -, -, -, -, -, -, -,
    ⟨-, P, ϱ, c₀, BBox, θ, Bd, c₄, κ', κ'', a₄, a₅, B₅, t, -, -, hc₀, hBBox, -, -, -, hBd, -, -, -,
      -, ha₅, -, -, hBg⟩, -⟩ :=
    retained_critical_supported_uniform_with_zero_slice_and_background_at_exponent R₀ hG
      G.isClosed_mats G.isConnected_carrier 0 (β := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨Cp, hCp⟩ : ∃ Cp, Cp = retainedPlaquetteCoefficient R₀.L R₁ BBox := ⟨_, rfl⟩
  obtain ⟨c, hc, h1, h2⟩ : ∃ c > (0 : ℝ), c < c₀ ∧ ((R₀.L : ℝ) ^ m₁ + 1) * (|Cp| * c) < a₅ := by
    have hev : ∀ᶠ c in 𝓝[>] (0 : ℝ), ((R₀.L : ℝ) ^ m₁ + 1) * (|Cp| * c) < a₅ :=
      nhdsWithin_le_nhds ((Continuous.continuousAt (by fun_prop)).eventually_lt continuousAt_const
        (by simpa using ha₅))
    obtain ⟨c, ⟨h1, h2⟩, hc⟩ := (((show ∀ᶠ c in 𝓝[>] (0 : ℝ), c < c₀ from
      nhdsWithin_le_nhds (Iio_mem_nhds hc₀)).and hev).and
      self_mem_nhdsWithin).exists
    exact ⟨c, hc, h1, h2⟩
  refine ⟨(24 + 5 * R₁) * R₀.L ^ m₁ + ⌈ϱ⌉₊, c, hc, 6 * Bd * (R₀.L : ℝ) ^ 3, by positivity, ?_⟩
  intro w hw₀ Q n m κ hQ hQL hR27 hb hw hC E Z hZs U α hU hα hαc hUb
  have hpow : (24 + 5 * R₁) * R₀.L ^ m₁ + ⌈ϱ⌉₊ ≤ R₀.L ^ w := hw₀.trans (Nat.lt_pow_self (by omega)).le
  obtain ⟨S, rfl⟩ : ∃ S, Q = oldSeq S n := ⟨Q, (oldSeq_eq_self hQ).symm⟩
  have hSL : S.L = R₀.L := hQL
  obtain ⟨hm₁w, -, hRM, h10, h16, hϱ⟩ := CoreLean.SeqDom.sizes_of_walkBlock_le (S := S) hSL hL hR27 hw hpow hb
  have hm₁ : m₁ ≤ S.mM := hm₁w.trans hw
  let Q₁ := oldSeq (reblockOf S m₁ hm₁) n
  have hRM₁e : Q₁.R * Q₁.L ^ Q₁.mM = S.R * S.L ^ S.mM := by
    change S.R * S.L ^ (S.mM - m₁) * S.L ^ m₁ = _
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hm₁]
  rw [← hRM₁e] at hϱ
  have hRM₁ : 2 * Q₁.L ≤ Q₁.R * Q₁.L ^ Q₁.mM := by
    rw [hRM₁e]
    exact hRM
  have hwide : Q₁.IsWide E.ΩD := E.isWide
  have hcollar : SupportCollar Q₁ (Q₁.ef ⁻¹' E.ΩD) := fun x y hy hx ↦
    retained_nested_wide_margin (S := Q₁) E.ΩD hwide y hy _ hx
  have hZs' : IsWalkSupport S n w (200 * R₀.L + 1) E.ΩD Z :=
    ⟨hZs.near_domain, fun j hj hjn x v hv hd ↦ hZs.near_layer j hj hjn x v
      (by rw [oldSeq_Ω_le S hjn]; exact hv) hd⟩
  have hN : RetainedBaseNeighbourhood Q₁ m₁ R₁ E.ΩD Z := hZs'.neighbourhood (by
    rw [hSL]
    exact (Nat.le_add_right _ _).trans hpow)
  obtain ⟨V, hVe⟩ : ∃ V : Config N (SequenceAverages.N0 S),
    V = retainedBaseGaugeExtension (S := Q₁) Z U := ⟨_, rfl⟩
  have hV := (hBg Q₁ hSL rfl hϱ h16 (hSL ▸ h10) E.ΩD hwide hcollar
    (gridDirichlet_cells (retainedBaseReblock (oldSeq S n) w hw hC) hm₁w E.hD) Z hN U α hα
      (hαc.trans h1.le) (fun i x _ ↦ hU i x) hUb (by
        rw [← hCp]
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h2.le
        exact mul_le_mul (le_abs_self _) hαc hα (abs_nonneg _))
    ).landauFieldNorm_projectedGreen_current_le hwide hm₂ hRM₁
  rw [← hVe] at hV
  have hUV (i x) (hx : x ∈ nearD Q₁ (Q₁.ef ⁻¹' E.ΩD)) : U i x = V i x := by
    rw [hVe]
    exact (retainedBaseGaugeExtension_eq_of_mem_nearD hN U i hx).symm
  have hJUV (i x) (hx : x ∈ nearD Q₁ (Q₁.ef ⁻¹' E.ΩD)) :
      current (aC Q₁) hG U i x = current (aC Q₁) hG V i x := by
    rw [hVe]
    exact (current_retainedBaseGaugeExtension hN U i hx).symm
  have hblock : retainedSecondProjectedGreen (S := Q₁) hG E.ΩD U (current (aC Q₁) hG U) =
      retainedSecondProjectedGreen (S := oldSeq S n) hG E.ΩD U (current (aC (oldSeq S n)) hG U) :=
    secondGreen_reblock (ΩD := E.ΩD) hG S n m₁ hm₁ U _
  have hnorm := projectedGreen_current_congr_of_nearD (hG := hG) (S := Q₁) (ΩD := E.ΩD) hwide hm₂
    hRM₁ hUV hJUV
  refine le_trans (le_of_eq ?_) (hV.trans (le_of_eq ?_))
  · refine Eq.trans ?_ hnorm
    exact congrArg (landauFieldNorm (S := Q₁) U (fun _ ↦ 1)) (LinearMap.congr_fun hblock.symm _)
  · change 6 * Bd * ((S.L : ℝ) ^ 3 * α) = _
    rw [hSL]
    ring

/-- **The function with a source at the parameters one, for a configuration on a support** (Core,
`def:chain-fields`, `def:operator-triple`).  The families expand the operators at the pair of `V`,
which agrees with that of `U'` on the sites of the walks, and `U` agrees with `V`, and so does its
current, near the Dirichlet domain.  Then for small data and a small source the function at the pair
of `U'` is `𝓗(𝔟; G̃𝔧)` for the pair of `U`. -/
theorem sourceSolution_ofPair_one_eq {hG : G.LieInput} {T : SeqDom} {m n : ℕ} {κ : ℝ}
    {E : ParameterFamilies T hG m n κ} {Yc : Set (Tor (ellT T.L T.mT))}
    {σ : Finset (Tor (ellT T.L T.mT))} {U U' V : Config N (SequenceAverages.N0 T)}
    {Wp : Set (Site (SequenceAverages.N0 T))} {𝔧 : Form1 N (SequenceAverages.N0 T)}
    {𝔟 : LBond T → Mat} (hκ : 0 < κ) (hmT : 2 ≤ T.mT) (hmM : 2 ≤ T.mM) (hγ : 0 ≤ E.γ)
    (hσ : (σ : Set (Tor (ellT T.L T.mT))) = WalkFamilies.paramCubes (S := T) m n Yc)
    (hW : ∀ q : Cube T E.hM E.hR, (toDomainsDirichlet T E.hM E.hR E.hD).InD q → ∀ r ≤ E.RW,
      enl q (r + 9) ⊆ Wp)
    (hdU : E.IsDefinedAt Yc σ (fun _ ↦ 1) (Quad.ofPair U' (current (aC T) hG U')))
    (hdV : E.IsDefinedAt Yc σ (fun _ ↦ 1) (Quad.ofPair V (current (aC T) hG V)))
    (hex : E.ExpandsAt (Quad.ofPair V (current (aC T) hG V)))
    (hUV : (Quad.ofPair U' (current (aC T) hG U') : Quad T N).EqOn
      (Quad.ofPair V (current (aC T) hG V)) Wp)
    (hU' : ∀ i x, x ∈ nearD T (T.ef ⁻¹' E.ΩD) → U' i x = V i x)
    (hU : ∀ i x, x ∈ nearD T (T.ef ⁻¹' E.ΩD) → U i x = V i x)
    (hJ : ∀ i x, x ∈ nearD T (T.ef ⁻¹' E.ΩD) →
      current (aC T) hG U i x = current (aC T) hG V i x)
    {α₀ a₄ B_H C₆ a : ℝ} (d : RetainedCriticalSolutionData hG V α₀ a₄ B_H C₆ E.ΩD)
    {C : Form1 N (SequenceAverages.N0 T) → retainedLayerBonds T E.ΩD → Mat}
    {F : Form1 N (SequenceAverages.N0 T) → Form1 N (SequenceAverages.N0 T) →
      Form1 N (SequenceAverages.N0 T)}
    (hF : IsFixedPointPair hG E.ΩD U (current (aC T) hG U) a C F) (h𝔟 : ∀ c, 𝔟 c ∈ G.lieC)
    {c t : ℝ} (hc : 0 ≤ c) (h𝔟c : ∀ c', c'.ac * ‖𝔟 c'‖ ≤ c)
    (h𝔧 : landauFieldNorm U (fun _ ↦ 1)
      (retainedSecondProjectedGreen hG E.ΩD U (current (aC T) hG U) 𝔧) ≤ c)
    (hc₁₂ : Real.exp (112 * κ) * (2 * c) ≤ E.c₁₂)
    (ht : t = E.C₁₉ * Real.exp (112 * κ) * (2 * c))
    (hsmall : 4 * t + E.C₁₉ * Real.exp (112 * κ) *
      (5 * (T.L : ℝ) ^ 4 * (T.L : ℝ) ^ (2 * E.β) * E.γ * t + t ^ 2) ≤
        min (E.a₃ / 2) (min E.a₅ (min a a₄))) :
    (E.sourceSolution Yc σ (fun _ ↦ 1) (Quad.ofPair U' (current (aC T) hG U')) 𝔧 𝔟).val =
      retainedNestedDirichletSolution hG E.ΩD U (current (aC T) hG U) C F 𝔟
        (retainedSecondProjectedGreen hG E.ΩD U (current (aC T) hG U) 𝔧) := by
  have hRM : 2 * T.L ≤ T.R * T.L ^ T.mM :=
    le_trans (by have := E.hR; omega) (Nat.le_mul_of_pos_right T.R (pow_pos T.Lpos T.mM))
  have hFV := hF.congr_base E.isWide hmM hRM hU hJ hJ
  obtain ⟨hsol, hgr⟩ := retainedNestedDirichletSolution_congr_of_nearD (hG := hG) E.isWide hmM hRM
    hU hJ
  have hnb : retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) (rowsOf _ 𝔟) ≤ c := by
    refine (retainedTripleSetLayerNorm_le _ _ _ hc).2 fun c' ↦ ?_
    refine le_trans (le_of_eq ?_) (h𝔟c c'.val)
    simp only [rowsOf, retainedAverageLayerWeight, one_mul, neg_neg, Real.rpow_one]
  rw [hgr] at h𝔧
  obtain ⟨f, hf⟩ : ∃ f, f = retainedSecondProjectedGreen hG E.ΩD V (current (aC T) hG V) 𝔧 :=
    ⟨_, rfl⟩
  rw [← hf] at h𝔧
  have hfs : piF1 hG (T.ef ⁻¹' E.ΩD) f = f := by
    rw [hf]
    exact (retainedDivergence_projected_green_support hG E.ΩD V _ 𝔧).1
  have hnf : landauFieldNorm V (fun _ ↦ 1) f ≤ c := by
    rwa [← landauFieldNorm_congr_of_nearD hU hfs]
  have hJV := WalkLocal.retained_divergence_value_only_current V (current (aC T) hG V)
  have hforce : (E.force Yc σ (fun _ ↦ 1) (Quad.ofPair V (current (aC T) hG V)) 𝔧).val = f :=
    (green_one_eq hσ hdV hex hJV 𝔧).trans hf.symm
  have hsV : E.IsSmallSource Yc σ (fun _ ↦ 1) (Quad.ofPair V (current (aC T) hG V)) 1 𝔧 𝔟 :=
    ⟨fun c' _ ↦ h𝔟 c', by
      rw [hforce, one_mul]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) hc₁₂
      rw [two_mul]
      exact add_le_add hnb hnf⟩
  have hsU : E.IsSmallSource Yc σ (fun _ ↦ 1) (Quad.ofPair U' (current (aC T) hG U')) 1 𝔧 𝔟 :=
    ⟨fun c' _ ↦ h𝔟 c', by
      refine le_trans (le_of_eq ?_) hsV.le
      rw [force_congr_of_enl_subset hW hdU hdV hUV, hforce]
      exact congrArg (fun x ↦ 1 * Real.exp (112 * κ) * (_ + x))
        (landauFieldNorm_congr_of_nearD hU' hfs _)⟩
  rw [sourceSolution_congr_of_enl_subset hW hdU hdV hUV hsU hsV, hsol, hgr]
  refine sourceSolution_one_eq hκ hmT hγ hσ hdV hex hJV d hFV h𝔟 (t := t) ?_ hsmall
  rw [ht, two_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add hnb ?_) (mul_nonneg E.hC (Real.exp_pos _).le)
  exact (congrArg (landauFieldNorm V fun _ ↦ 1) hf.symm).trans_le hnf

/-- **The function with a source at the parameters one is `𝓗(𝔟; G̃𝔧)`, for small constants** (Core,
`def:chain-fields`, `def:operator-triple`, `prop:parameter-field`, `lem:nested-dirichlet`).  For a
block size of the walks above a cutoff `w₀`, and given `κ`, `γ` and the radius `a` of a pair, there
is `c > 0` with the following property.

Let `Q` be a sequence with `Ω_j = ∅` for `j > n` and a large block size, let the families have the
Dirichlet domain `Ω_D`, and let `Z` contain the neighbourhoods of the walk cubes.  Let `U` be a gauge
field which is regular on `Z` with a constant `α ≤ c`, and `C`, `F` the linearising map and the fixed
point of the pair `(U, J(U))` on `Ω_D` for the radius `a`.  Then for all data `𝔟` with values in `𝔤ᶜ`
and all sources `𝔧` with `a_j‖𝔟‖ ≤ ρ` and `‖G̃𝔧‖_{∞,*} ≤ ρ`, `ρ ≤ c`, the function with the source `𝔧`
at the pair `(U', J(U'))`, with all parameters equal to one, is `𝓗(𝔟; G̃𝔧)`.  Here `U'` is any
configuration with values in `Gᶜ` which is `U` on the bonds of `Z`. -/
theorem exists_sourceSolution_one_eq [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (hG : G.LieInput) (R₀ : SeqDom) (hL : 28 ≤ R₀.L) :
    ∃ w₀ : ℕ, ∀ W : LocalisationWalkConstants R₀.L, w₀ ≤ W.w → ∀ {κ γ a : ℝ}, 0 < κ → 0 < γ →
    0 < a → ∃ c > 0, ∀ {Q : SeqDom} {n m : ℕ} (_ : ∀ j, n < j → Q.Ω j = ∅), Q.L = R₀.L → n ≤ Q.k →
    27 ≤ Q.R → (20 + 2 * (200 * R₀.L)) * R₀.L * R₀.L ^ W.w * R₀.L ≤ R₀.L ^ Q.mM →
    ∀ (hw : W.w ≤ Q.mM) (hC : RetainedBaseCells Q W.w)
      {E : ParameterFamilies (retainedBaseReblock Q W.w hw hC) hG m n κ}, W.IsSupplied γ E →
    ∀ {Z : Set (Site (SequenceAverages.N0 Q))},
      IsWalkSupport Q n W.w (200 * R₀.L + 1) E.ΩD Z →
    ∀ {U : Config N (SequenceAverages.N0 Q)} {α : ℝ}, LatticeKappa.IsGField G U → 0 ≤ α → α ≤ c →
      RetainedBaseFieldBounds (S := Q) hG Z U α →
    ∀ {U' : Config N (SequenceAverages.N0 Q)}, (∀ μ x, U' μ x ∈ G.complexified) →
      (∀ μ x, x ∈ Z → x + unit _ μ ∈ Z → U' μ x = U μ x) →
    ∀ {Yc : Set (Tor (ellT Q.L Q.mT))} {σ : Finset (Tor (ellT Q.L Q.mT))},
      (σ : Set (Tor (ellT Q.L Q.mT))) =
        WalkFamilies.paramCubes (S := retainedBaseReblock Q W.w hw hC) m n Yc →
    ∀ {C : Form1 N (SequenceAverages.N0 Q) → retainedLayerBonds Q E.ΩD → Mat}
      {F : Form1 N (SequenceAverages.N0 Q) → Form1 N (SequenceAverages.N0 Q) →
        Form1 N (SequenceAverages.N0 Q)},
      IsFixedPointPair (S := Q) hG E.ΩD U (current (aC Q) hG U) a C F →
    ∀ {𝔧 : Form1 N (SequenceAverages.N0 Q)} {𝔟 : LBond Q → Mat} {ρ : ℝ}, (∀ c, 𝔟 c ∈ G.lieC) →
      0 ≤ ρ → ρ ≤ c → (∀ c, c.ac * ‖𝔟 c‖ ≤ ρ) →
      landauFieldNorm U (fun _ ↦ 1)
        (retainedSecondProjectedGreen (S := Q) hG E.ΩD U (current (aC Q) hG U) 𝔧) ≤ ρ →
      (E.sourceSolution Yc σ (fun _ ↦ 1) (Quad.ofPair U' (current (aC Q) hG U')) 𝔧 𝔟).val =
        retainedNestedDirichletSolution (S := Q) hG E.ΩD U (current (aC Q) hG U) C F 𝔟
          (retainedSecondProjectedGreen (S := Q) hG E.ΩD U (current (aC Q) hG U) 𝔧) := by
  have hGc := G.isClosed_mats
  have hconn := G.isConnected_carrier
  obtain ⟨P, m₁, R₁, -, -, -, -, -, -, -, -, -, -, hm₂, -, -, -, -, -, -, -, -, -, -, -, -,
    ⟨ϱ, c₀, Cpf, a₄, B_H, C₆, a₅, B₅, hc₀, hCpf, ha₄, -, -, ha₅, -, hChart⟩, -⟩ :=
    retained_critical_supported_uniform_with_chart_facts R₀ hG hGc hconn 0
  obtain ⟨w₁, hw₁⟩ := exists_admitsBackground hG R₀ hL
  refine ⟨max w₁ ((24 + 5 * R₁) * R₀.L ^ m₁ + ⌈ϱ⌉₊), fun W hW κ γ a hκ hγ ha ↦ ?_⟩
  obtain ⟨c₄, hc₄, hAdm⟩ := hw₁ W ((le_max_left _ _).trans hW)
  have hpow : (24 + 5 * R₁) * R₀.L ^ m₁ + ⌈ϱ⌉₊ ≤ R₀.L ^ W.w :=
    ((le_max_right _ _).trans hW).trans (Nat.lt_pow_self (by omega)).le
  -- every condition is a bound by a positive number
  obtain ⟨A, hA⟩ : ∃ A, A = W.C₁₉ * Real.exp (112 * κ) := ⟨_, rfl⟩
  obtain ⟨Γ, hΓ⟩ : ∃ Γ, Γ = 5 * (R₀.L : ℝ) ^ 4 * (R₀.L : ℝ) ^ (2 * (1 / 2 : ℝ)) * γ := ⟨_, rfl⟩
  have hA₀ : 0 ≤ A := hA ▸ mul_nonneg W.C₁₉_nonneg (Real.exp_pos _).le
  obtain ⟨c, hc, h1, h2, h3, h4, h5, h6⟩ : ∃ c > (0 : ℝ), c < c₀ ∧ c < c₄ ∧
      (R₀.L : ℝ) ^ 3 * c < γ ∧ ((R₀.L : ℝ) ^ m₁ + 1) * (Cpf * c) < a₅ ∧
      Real.exp (112 * κ) * (2 * c) < W.c₁₂ ∧
      4 * (A * (2 * c)) + A * (Γ * (A * (2 * c)) + (A * (2 * c)) ^ 2) <
        min (W.a₃ κ / 2) (min (W.a₅ κ) (min a a₄)) := by
    have hlt {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 0) {b : ℝ} (hb : 0 < b) :
        ∀ᶠ c in 𝓝[>] (0 : ℝ), f c < b :=
      nhdsWithin_le_nhds (hf.continuousAt.eventually_lt continuousAt_const (by rwa [h0]))
    obtain ⟨hr₃, hr₅⟩ := W.radii_pos κ
    obtain ⟨c, h, hc⟩ := (((hlt continuous_id rfl hc₀).and <| (hlt continuous_id rfl hc₄).and <|
      (hlt (f := fun c ↦ (R₀.L : ℝ) ^ 3 * c) (by fun_prop) (by simp) hγ).and <|
      (hlt (f := fun c ↦ ((R₀.L : ℝ) ^ m₁ + 1) * (Cpf * c)) (by fun_prop) (by simp) ha₅).and <|
      (hlt (f := fun c ↦ Real.exp (112 * κ) * (2 * c)) (by fun_prop) (by simp) W.c₁₂_pos).and
        (hlt (f := fun c ↦ 4 * (A * (2 * c)) + A * (Γ * (A * (2 * c)) + (A * (2 * c)) ^ 2))
          (by fun_prop) (by simp) (lt_min (half_pos hr₃) (lt_min hr₅ (lt_min ha ha₄))))).and
      self_mem_nhdsWithin).exists
    exact ⟨c, hc, h⟩
  refine ⟨c, hc, ?_⟩
  intro Q n m hQ hQL hn hR27 hb hw hC E hE Z hZs U α hU hα hαc hUb U' hU' hUU' Yc σ hσ C F hF 𝔧 𝔟 ρ
    h𝔟 hρ hρc h𝔟ρ h𝔧
  have hCpf₀ : 0 ≤ Cpf := zero_le_one.trans hCpf
  have hαγ : (R₀.L : ℝ) ^ 3 * α < γ := lt_of_le_of_lt (by gcongr) h3
  have hαp : ((R₀.L : ℝ) ^ m₁ + 1) * (Cpf * α) ≤ a₅ := le_trans (by gcongr) h4.le
  obtain ⟨S, rfl⟩ : ∃ S, Q = oldSeq S n := ⟨Q, (oldSeq_eq_self hQ).symm⟩
  have hSL : S.L = R₀.L := hQL
  -- the block sizes
  obtain ⟨hm₁w, hmT, hRM, h10, h16, hϱ⟩ := CoreLean.SeqDom.sizes_of_walkBlock_le (S := S) hSL hL hR27 hw hpow hb
  have hm₁ : m₁ ≤ S.mM := hm₁w.trans hw
  let Q₁ := oldSeq (reblockOf S m₁ hm₁) n
  have hRM₁e : Q₁.R * Q₁.L ^ Q₁.mM = S.R * S.L ^ S.mM := by
    change S.R * S.L ^ (S.mM - m₁) * S.L ^ m₁ = _
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hm₁]
  rw [← hRM₁e] at hϱ
  have hwide : Q₁.IsWide E.ΩD := E.isWide
  have hcollar : SupportCollar Q₁ (Q₁.ef ⁻¹' E.ΩD) := fun x y hy hx ↦
    retained_nested_wide_margin (S := Q₁) E.ΩD hwide y hy _ hx
  have hZs' : IsWalkSupport S n W.w (200 * R₀.L + 1) E.ΩD Z :=
    ⟨hZs.near_domain, fun j hj hjn x v hv hd ↦ hZs.near_layer j hj hjn x v
      (by rw [oldSeq_Ω_le S hjn]; exact hv) hd⟩
  have hN : RetainedBaseNeighbourhood Q₁ m₁ R₁ E.ΩD Z := hZs'.neighbourhood (by
    rw [hSL]
    exact (Nat.le_add_right _ _).trans hpow)
  -- the continuation by `1`
  obtain ⟨hdefU, hdefV, hexV, hUVin, hZin⟩ := hAdm.isDefinedAt_ofPair hQ hQL hn hR27 hb hw hC
    hE hκ hZs hU hα (hαc.trans h2.le) hαγ hUb hU' hUU' hσ.le
  obtain ⟨V, hVe⟩ : ∃ V : Config N (SequenceAverages.N0 S),
    V = retainedBaseGaugeExtension (S := oldSeq S n) Z U := ⟨_, rfl⟩
  rw [← hVe] at hdefV hexV hUVin
  have hUV (i x) (hx : x ∈ nearD (oldSeq S n) ((oldSeq S n).ef ⁻¹' E.ΩD)) : U i x = V i x := by
    rw [hVe]
    exact (retainedBaseGaugeExtension_eq_of_mem_nearD hN U i hx).symm
  have hJUV (i x) (hx : x ∈ nearD (oldSeq S n) ((oldSeq S n).ef ⁻¹' E.ΩD)) :
      current (aC (oldSeq S n)) hG U i x = current (aC (oldSeq S n)) hG V i x := by
    rw [hVe]
    exact (current_retainedBaseGaugeExtension hN U i hx).symm
  have hU'V (i x) (hx : x ∈ nearD (oldSeq S n) ((oldSeq S n).ef ⁻¹' E.ΩD)) : U' i x = V i x := by
    have hnear {z} (hz : Blocks.dinf z x ≤ 2) : z ∈ Z := retained_base_near_sites_two E.ΩD Z hN x hx z hz
    rw [← hUV i x hx]
    exact hUU' i x (hnear (by rw [dinf_self'']; omega))
      (hnear ((dinf_add_unit x i).trans one_le_two))
  -- the chart and the pair at `V`
  obtain ⟨d, -⟩ : ∃ d : RetainedCriticalSolutionData (S := Q₁) hG V (Cpf * α) a₄ B_H C₆ E.ΩD,
      RetainedCriticalSupportedFacts d a₅ B₅ := by
    rw [hVe]
    exact (hChart Q₁ hSL rfl hϱ h16 (hSL ▸ h10) E.ΩD hwide hcollar
      (gridDirichlet_cells (retainedBaseReblock (oldSeq S n) W.w hw hC) hm₁w E.hD) Z hN U α hα
      (hαc.trans h1.le) (fun i x _ ↦ hU i x) hUb hαp).1
  let d' : RetainedCriticalSolutionData (S := retainedBaseReblock (oldSeq S n) W.w hw hC) hG V
    (Cpf * α) a₄ B_H C₆ E.ΩD := chartReblock hG S n d W.w hw
  -- the walk sequence
  have hgT : retainedSecondProjectedGreen (S := retainedBaseReblock (oldSeq S n) W.w hw hC) hG E.ΩD U
      (current (aC (oldSeq S n)) hG U) =
        retainedSecondProjectedGreen (S := oldSeq S n) hG E.ΩD U (current (aC (oldSeq S n)) hG U) :=
    congrFun (congrFun (congrFun
      (retainedSecondProjectedGreen_retainedBaseReblock hG (oldSeq S n) hw hC) _) _) _
  have key := sourceSolution_ofPair_one_eq (T := retainedBaseReblock (oldSeq S n) W.w hw hC) (𝔧 := 𝔧)
    (𝔟 := 𝔟) (c := c) hκ hmT (hm₂.trans hm₁w) (hE.γ_eq ▸ hγ.le) hσ
    (fun q hq r hr ↦ hZin.enl_subset hq hr) hdefU hdefV hexV hUVin hU'V hUV hJUV d'
    (hF.retainedBaseReblock hw hC) h𝔟 hc.le (fun c' ↦ (h𝔟ρ c').trans hρc)
    ((congrArg (landauFieldNorm (S := oldSeq S n) U fun _ ↦ 1)
      (LinearMap.congr_fun hgT 𝔧)).trans_le (h𝔧.trans hρc))
    (hE.c₁₂_eq ▸ h5.le) rfl (by
      rw [hE.C₁₉_eq, ← hA, hE.β_eq, hE.γ_eq, hE.a₃_eq, hE.a₅_eq]
      change 4 * (A * (2 * c)) + A * (5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * (1 / 2 : ℝ)) * γ *
        (A * (2 * c)) + (A * (2 * c)) ^ 2) ≤ _
      rw [hSL, ← hΓ]
      exact h6.le)
  refine key.trans ((congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun
    (retainedNestedDirichletSolution_retainedBaseReblock hG (oldSeq S n) hw hC) _) _) _) _) _) _)
      _).trans ?_)
  exact congrArg (retainedNestedDirichletSolution (S := oldSeq S n) hG E.ΩD U
    (current (aC (oldSeq S n)) hG U) C F 𝔟) (LinearMap.congr_fun hgT 𝔧)

end CoreLean.WilsonLoop.ParameterFamilies

end
