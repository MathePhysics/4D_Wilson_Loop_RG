module

public import CoreLean.WilsonLoop.Core.DataActionExpansion

/-!
# The derivative of the background field at its base

The derivative of `B ↦ 𝓗(𝔟_B)` at `B = 0` is the lift `H₁` applied to the derivative of the
constraint field (Core, `lem:complex-minimisers`(i), at a real critical base).

The fixed-point equation gives `A'_t = H₁b(t) + O(t²)` for the linearised field, and
`𝓗(𝔟_{tδ}) = A'_t - H_π(D(A'_t))`.  So the difference of `H₁μ` and of the derivative lies in the
range of `H_π`.  Its averages are `0`, and a field in the range of `H_π` with averages `0` is `0`.
No bound of `D` is used.

## Main statements

* `CoreLean.RetainedVariational.DataActionSlice.eq_dirichletH1`.

## References

* Core `lem:complex-minimisers`, `eq:fixed-point-maps`, `lem:functional`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices LatticePaths SeqDom SequenceIndex SequenceAverages SequenceOperators
  BlockFormDirichlet PairConcrete ConcretePairing CompressedInverse SFBounds Filter WalkLocal
  RetainedUnit WilsonLoop PotentialOrders
open scoped Matrix.Norms.L2Operator Topology

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}
  {Ω : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Rows" => (LBond S → Mat)
local notation "Lie" => lieForms (n := SequenceAverages.N0 S) hG
local notation "logM" => (fun W : Matˣ ↦ LogM (W : Mat))
local notation "J₀" => current (aC S) hG U

/-- The derivative at `0` of a curve which lies in a subspace near `0` lies in the subspace. -/
private theorem mem_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (V : Submodule ℂ E) {g : ℝ → E} {g' : E} (hg : HasDerivAt g g' 0)
    (hV : ∀ᶠ t in 𝓝 (0 : ℝ), g t ∈ V) : g' ∈ V := by
  have hclosed : IsClosed (V : Set E) := V.closed_of_finiteDimensional
  refine hclosed.mem_of_tendsto hg.tendsto_slope_zero ?_
  have h₀ : g 0 ∈ V := hV.self_of_nhds
  filter_upwards [hV.filter_mono nhdsWithin_le_nhds] with t ht
  rw [zero_add, ← Complex.coe_smul]
  exact V.smul_mem _ (V.sub_mem ht h₀)

/-- A function of order two at `0` has the derivative `0` there. -/
private theorem hasDerivAt_zero_of_order {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : Order g 2) : HasDerivAt g 0 0 := by
  obtain ⟨C, r, hC, hr, h⟩ := hg
  have h₀ : g 0 = 0 := norm_le_zero_iff.1 (by simpa using h 0 (by simpa using hr))
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, h₀, sub_zero, smul_zero]
  refine (Asymptotics.IsBigO.of_bound C ?_).trans_isLittleO
    (g := fun t : ℝ ↦ t ^ 2) (Asymptotics.isLittleO_pow_id one_lt_two)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with t ht
  rw [norm_pow]
  exact h t (mem_ball_zero_iff.1 ht)

/-- **The derivative of the background field at its base is the lift `H₁`** (Core,
`lem:complex-minimisers`(i), at a real critical base): if along the line `tδ` of the data the
constraint field has the derivative `μ` and the background field `φ` the derivative `K`, whose
averages on the retained rows are those of `μ`, then `K = H₁μ`. -/
theorem DataActionSlice.eq_dirichletH1 {φ : Rows → Forms} {δ μ : Rows} {b : ℝ → Rows}
    (h : DataActionSlice hG Ω U φ δ b) (hb : HasDerivAt b μ 0) (hμ : ∀ c, μ c ∈ G.lieC)
    {K : Forms} (hφ : HasDerivAt (fun t : ℝ ↦ φ (t • δ)) K 0)
    (hK : ∀ c ∈ retainedLayerBonds S Ω, Qseq S (fun _ ↦ True) logM U K c = μ c)
    (hπ : ∀ ν : retainedLayerBonds S Ω → Mat,
      (∀ c ∈ retainedLayerBonds S Ω, Qseq S (fun _ ↦ True) logM U
        (retainedLinearisingHpi hG Ω U J₀ ν) c = 0) → retainedLinearisingHpi hG Ω U J₀ ν = 0) :
    K = dirichletH1 hG Ω U J₀ μ := by
  obtain ⟨a, D, A, ha, -, hv, hA, hpath⟩ := h.path
  let f (X : Lie) := retainedPotentialPi hG Ω U J₀ D X.val
  let F := retainedFluctuationCovariance hG Ω U J₀
  let H := dirichletH1 hG Ω U J₀
  -- the nonlinear part of the fixed-point equation is of order two
  have hN : Order (fun t ↦ -F (retainedPotentialGradient hG f (A t))) 2 := by
    obtain ⟨C, r, hC, hr, hA⟩ := hA
    simp only [pow_one] at hA
    have han : AnalyticAt ℂ f 0 := by
      apply hv.1
      change landauValueNorm (S := S) (fun _ ↦ 1) (-1) (0 : Forms) < a
      rw [← retainedLinearisingFineScale_norm, map_zero, norm_zero]
      exact ha
    obtain ⟨h₀, h₁, h₂⟩ := hv.2.2.1
    have hK := ((((order_three_of_jets han h₀ h₁ h₂).fderiv_two han).clm_comp
      (retainedPotentialGradientL (S := S) hG)).clm_comp
        (LinearMap.toContinuousLinearMap (F : Forms →ₗ[ℂ] Forms))).neg.comp (g := A) hC hr hA
    simp only [retainedPotentialGradientL_apply] at hK
    exact hK
  have hA' : HasDerivAt (fun t : ℝ ↦ (A t).val) (H μ) 0 := by
    have h₁ : HasDerivAt (fun t : ℝ ↦ H (b t)) (H μ) 0 :=
      ((LinearMap.toContinuousLinearMap H).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hb
    have h₂ := (hasDerivAt_zero_of_order hN).add h₁
    rw [zero_add] at h₂
    refine h₂.congr_of_eventuallyEq ?_
    filter_upwards [hpath] with t ht
    rw [ht.2.2.2.1, h.critical, neg_zero, zero_sub]
    rfl
  -- the difference lies in the range of the lift
  have hmem : H μ - K ∈ LinearMap.range (retainedLinearisingHpi hG Ω U J₀) := by
    refine mem_of_hasDerivAt _ (hA'.sub hφ) ?_
    filter_upwards [hpath] with t ht
    exact ⟨D (A t).val, by rw [Pi.sub_apply, ht.2.2.2.2, sub_sub_cancel]⟩
  obtain ⟨ν, hν⟩ := hmem
  have hzero := hπ ν fun c hc ↦ by
    have h₁ : Qseq S (fun _ ↦ True) logM U (H μ) c = μ c :=
      (dirichletH1_averages h.operators.fine h.operators.layer h.average μ ⟨c, hc⟩).trans
        (RelativeAverage.piProj_self hG (hμ c))
    rw [hν, map_sub, Pi.sub_apply, h₁, hK c hc, sub_self]
  rw [hν] at hzero
  exact (sub_eq_zero.1 hzero).symm

end CoreLean.RetainedVariational
