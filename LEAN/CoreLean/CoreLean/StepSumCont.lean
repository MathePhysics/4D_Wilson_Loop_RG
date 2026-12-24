module

public import CoreLean.RetainedRegularTerms
public import CoreLean.PolarisationDef
import all CoreLean.RetainedVariationalMinimum

@[expose] public section

/-! # The sums of regular terms are continuous along a path

A function which is holomorphic on a set of pairs (`def:pair-families`) is continuous along every continuous family of
configurations whose pairs `(U|_X, J(U)|_X)` lie in the set (`HolomorphicOnPairs.continuous_path`), and so are the sums
`Σ_{z ∈ T^{(j)}}𝐄(U_s, z)` of a family of such terms (`continuous_sum_path`). They are used in the comparison of the sums along
the path of data in the proof of `thm:small-field-step`(i), "The covariance". -/

open Set Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational RetainedGauge WalkLocal

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The pairs of a continuous family of configurations are continuous** in the coordinates. -/
theorem continuous_pairCoords (hG : G.LieInput) (X : Set (Tor (ellT S.L S.mT))) {𝒯 : Type*} [TopologicalSpace 𝒯]
    {U : 𝒯 → Config N (SequenceAverages.N0 S)} (hU : Continuous U) :
    Continuous fun s => pairCoords S (currentPair S hG X (U s)) := by
  refine Continuous.prodMk (continuous_pi fun b => ?_) (continuous_pi fun b => ?_)
  · exact Units.continuous_val.comp ((continuous_apply b.val.2).comp ((continuous_apply b.val.1).comp hU))
  · exact (continuous_current_at_bond S hG b.val.1 b.val.2).comp hU

/-- **The action of a signed permutation and a translation on the configurations is continuous.** -/
theorem SignedPerm.continuous_config (P : SignedPerm) {M : ℕ} [NeZero M] (t : Site M) :
    Continuous fun U : Config N M => P.config t U := by
  have h : ∀ (μ : Fin 4) (z : Site M), Continuous fun U : Config N M => U μ z := fun μ z =>
    (continuous_apply z).comp (continuous_apply (A := fun _ : Fin 4 => Site M → GLN) μ)
  refine continuous_pi fun ν => continuous_pi fun y => ?_
  unfold SignedPerm.config
  split_ifs
  · exact (h _ _).inv
  · exact h _ _

/-- **A holomorphic function on a set of pairs is continuous along a path of configurations.** -/
theorem HolomorphicOnPairs.continuous_path (hG : G.LieInput) {X : Set (Tor (ellT S.L S.mT))} {f : PairOn (N := N) S X → ℂ}
    {𝔇 : Set (PairOn (N := N) S X)} (hf : HolomorphicOnPairs S G f 𝔇) (h𝔇 : 𝔇 ⊆ PairManifold S G X) {𝒯 : Type*} [TopologicalSpace 𝒯]
    {U : 𝒯 → Config N (SequenceAverages.N0 S)} (hU : Continuous U) (hm : ∀ s, currentPair S hG X (U s) ∈ 𝔇) :
    Continuous fun s => f (currentPair S hG X (U s)) := by
  obtain ⟨O, -, hsub, h⟩ := hf
  refine continuous_iff_continuousAt.2 fun s₀ => ?_
  obtain ⟨F, hF, hev⟩ := h _ (h𝔇 (hm s₀)) (hsub _ (hm s₀))
  have hc := (continuous_pairCoords hG X hU).continuousAt (x := s₀)
  have h1 : ContinuousAt (fun s => F (pairCoords S (currentPair S hG X (U s)))) s₀ :=
    ContinuousAt.comp (g := F) hF.continuousAt hc
  refine h1.congr ?_
  filter_upwards [hc.eventually hev] with s hs
  exact (hs _ (h𝔇 (hm s)) rfl).symm

/-- **The sums of a family of terms are continuous along a path of configurations** whose pairs lie in the spaces. -/
theorem continuous_sum_path (hG : G.LieInput) {Q : PairSetting hG S} {j : ℕ} (hj : j ≤ S.k) {α₀ α₁ : ℝ}
    (hman : ∀ X, pairSpace₂ Q j X α₀ α₁ ⊆ PairManifold S G X) {E : TermFamily (N := N) S}
    (hE : ∀ X, IsLocDomain S j X → ∀ z ∈ S.TL j ∩ X, HolomorphicOnPairs S G (fun q => E X q z) (pairSpace₂ Q j X α₀ α₁))
    {𝒯 : Type*} [TopologicalSpace 𝒯] {U : 𝒯 → Config N (SequenceAverages.N0 S)} (hU : Continuous U)
    (hm : ∀ s X, currentPair S hG X (U s) ∈ pairSpace₂ Q j X α₀ α₁) :
    Continuous fun s => ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j), regularSumAt hG j E (U s) z := by
  have hfin : ∀ z, {X : Set (Tor (ellT S.L S.mT)) | IsLocDomain S j X ∧ z ∈ X}.Finite := fun z =>
    (locDomains_finite S hj).subset fun X hX => hX.1
  have e : (fun s => ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j), regularSumAt hG j E (U s) z) = fun s =>
      ∑ z ∈ (S.finite_TL hj).toFinset, ∑ X ∈ (hfin z).toFinset, E X (currentPair S hG X (U s)) z := funext fun s => by
    rw [finsum_mem_eq_finite_toFinset_sum _ (S.finite_TL hj)]
    exact Finset.sum_congr rfl fun z _ => finsum_mem_eq_finite_toFinset_sum _ (hfin z)
  rw [e]
  refine continuous_finsetSum _ fun z hz => continuous_finsetSum _ fun X hX => ?_
  obtain ⟨h1, h2⟩ := (hfin z).mem_toFinset.1 hX
  exact (hE X h1 z ⟨(S.finite_TL hj).mem_toFinset.1 hz, h2⟩).continuous_path hG (hman X) hU fun s => hm s X

end RetainedSmallField
end CoreLean

end

end
