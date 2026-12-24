module

public import CoreLean.SBW47

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: tools for the family of `R_C`

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "the family of `R_C`" (l. 9944): "the union of the four
families is a family …, which is an expansion of `R_C` … by Lemma `walk-calculus`, the restrictions depending on the
index `□` of the last factor only". The expansion clause of `walk_calculus_T`(ii) is stated for restrictions which do
not depend on the index; it is applied, for each cube `□₀`, to the family of the last factor with the terms of the cubes
`□ ≠ □₀` replaced by `0` (`IsWalkFamily.single`), whose products are those of the full family over `□₀` and `0`
otherwise; the expansions are then added over the finitely many `□₀`. The signs of the four parts of `R_C` are carried by
`IsWalkFamily.neg`.
* `restCLM` (the restriction `1_X` of sources as a continuous linear map);
* `blk_neg`, `IsWalkFamily.neg`, `IsWalkFamily.single` (for families into sources). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge WalkLocal PartitionUnity SmallFieldBlocks
open scoped Classical

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)

/-- **The restriction `1_X` of sources** as a continuous linear map. -/
def restCLM (S : SeqDom) (N : ℕ) (X : Set (Site (SequenceAverages.N0 S))) :
    (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f x => if x ∈ X then f x else 0
      map_add' := fun f g => by
        funext x
        by_cases hx : x ∈ X <;> simp [hx]
      map_smul' := fun c f => by
        funext x
        by_cases hx : x ∈ X <;> simp [hx] }

omit [NeZero N] in
lemma restCLM_apply (X : Set Fine) (f : Fine → Mat) (x : Fine) :
    restCLM S N X f x = if x ∈ X then f x else 0 := by
  simp only [restCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]

omit [NeZero N] in
lemma restCLM_eq (X : Set Fine) (f : Fine → Mat) :
    restCLM S N X f = (sourceKind (N := N) (S := S)).rest X f := by
  funext x
  rw [restCLM_apply]
  rfl

/-- The block norm of sources is even. -/
lemma blk_neg (U : Config N (SequenceAverages.N0 S)) (g : Fine → Mat) (y : Bp S) :
    (sourceKind (N := N) (S := S)).blk U (-g) y = (sourceKind (N := N) (S := S)).blk U g y := by
  have hc : ∀ (H : Fine → Mat) x, ‖fun _ : Unit => H x‖ = ‖H x‖ := fun H x => pi_norm_const _
  refine le_antisymm (supSet_le _ _ (supSet_nonneg' _ _) fun x hx => ?_)
    (supSet_le _ _ (supSet_nonneg' _ _) fun x hx => ?_)
  · rw [hc (-g) x, Pi.neg_apply, norm_neg]
    exact le_supSet (fun _ : Unit => g) _ () hx
  · rw [hc g x, ← norm_neg, ← Pi.neg_apply]
    exact le_supSet (fun _ : Unit => -g) _ () hx

variable {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
  {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {G : GaugeGroup N}
  {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {B : ℝ} {p : ℤ} {δ : ℝ} {I : Type*}
  {ω : I → RWalk hD RW} {b : I → ℝ}

/-- **The negatives of a family into sources form a family** with the same constants. -/
theorem IsWalkFamily.neg {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] {κ₁ : ObjKind (S := S) E₁}
    {K : I → Quad S N → E₁ →L[ℂ] (Fine → Mat)}
    (h : IsWalkFamily G κ₁ (sourceKind (N := N) (S := S)) 𝔔 B p δ ω b K) :
    IsWalkFamily G κ₁ (sourceKind (N := N) (S := S)) 𝔔 B p δ ω b (fun ι Φ => -K ι Φ) := by
  refine ⟨h.b_nonneg, fun ι Φ hΦ f => ?_, fun ι Φ hΦ f y hy => ?_, fun ι Φ hΦ f y hy => ?_,
    fun ι Φ Φ' hE => by rw [h.local_quad ι Φ Φ' hE], fun ι U v W _ _ φ hv hΦ => (h.holo ι U v φ hv hΦ).neg,
    fun ι Φ u hu hΦ hΦu f => ?_, h.majorant⟩
  · simp only [ContinuousLinearMap.neg_apply]
    rw [h.reads_last ι Φ hΦ f]
  · simp only [ContinuousLinearMap.neg_apply]
    rw [blk_neg]
    exact h.vanishes_first ι Φ hΦ f y hy
  · simp only [ContinuousLinearMap.neg_apply]
    rw [blk_neg]
    exact h.bound ι Φ hΦ f y hy
  · simp only [ContinuousLinearMap.neg_apply]
    rw [h.covariant ι Φ u hu hΦ hΦu f]
    funext x
    simp [sourceKind, Ad]

/-- **The terms of one index of a family into sources, the others replaced by `0`**, form a family with the same
constants. -/
theorem IsWalkFamily.single {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] {κ₁ : ObjKind (S := S) E₁}
    {K : I → Quad S N → E₁ →L[ℂ] (Fine → Mat)}
    (h : IsWalkFamily G κ₁ (sourceKind (N := N) (S := S)) 𝔔 B p δ ω b K) (ι₀ : I) :
    IsWalkFamily G κ₁ (sourceKind (N := N) (S := S)) 𝔔 B p δ ω (fun ι => if ι = ι₀ then b ι else 0)
      (fun ι Φ => if ι = ι₀ then K ι Φ else 0) := by
  refine ⟨fun ι => ?_, fun ι Φ hΦ f => ?_, fun ι Φ hΦ f y hy => ?_, fun ι Φ hΦ f y hy => ?_,
    fun ι Φ Φ' hE => ?_, fun ι U v W _ _ φ hv hΦ => ?_, fun ι Φ u hu hΦ hΦu f => ?_, fun q r s hs => ?_⟩
  · by_cases hι : ι = ι₀
    · simp only [if_pos hι]
      exact h.b_nonneg ι
    · simp only [if_neg hι, le_refl]
  · by_cases hι : ι = ι₀
    · simp only [if_pos hι]
      exact h.reads_last ι Φ hΦ f
    · simp only [if_neg hι, ContinuousLinearMap.zero_apply]
  · by_cases hι : ι = ι₀
    · simp only [if_pos hι]
      exact h.vanishes_first ι Φ hΦ f y hy
    · simp only [if_neg hι, ContinuousLinearMap.zero_apply]
      exact source_zero _ _
  · by_cases hι : ι = ι₀
    · simp only [if_pos hι]
      exact h.bound ι Φ hΦ f y hy
    · simp only [if_neg hι, ContinuousLinearMap.zero_apply, zero_mul]
      exact (source_zero _ _).le
  · by_cases hι : ι = ι₀
    · simp only [if_pos hι]
      rw [h.local_quad ι Φ Φ' hE]
    · simp only [if_neg hι]
  · by_cases hι : ι = ι₀
    · simp only [if_pos hι]
      exact h.holo ι U v φ hv hΦ
    · simp only [if_neg hι]
      exact analyticAt_const
  · by_cases hι : ι = ι₀
    · simp only [if_pos hι]
      exact h.covariant ι Φ u hu hΦ hΦu f
    · simp only [if_neg hι, ContinuousLinearMap.zero_apply]
      funext x
      simp [sourceKind, Ad]
  · refine le_trans (Finset.sum_le_sum fun ι _ => ?_) (h.majorant q r s hs)
    by_cases hι : ι = ι₀
    · simp only [if_pos hι, le_refl]
    · simp only [if_neg hι]
      exact h.b_nonneg ι

end WalkFamilies
end CoreLean

end
