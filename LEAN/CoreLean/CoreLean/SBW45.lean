module

public import CoreLean.SBW43

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: data as sources

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks` (l. 9929–9947): the products and the series of the proof
(`lem:walk-calculus`(ii), `lem:walk-expansion-product`(ii)) are formed with block norms which dominate the norm of the
objects (`ObjKind.IsBlockNorm`, the third property of `def:block-bounds`). The data of the formalisation are functions on
all sites, and the norm `‖μ(y)‖` of `pointDataKind` sees their values at the points of `𝐁` only, so it does not dominate
the norm of a function with values off `𝐁`. The operators of the proof take values at the points of `𝐁` only, or are
followed by the restriction to them; on such functions the block norm of sources, `sup_{x ∈ Δ(y)}‖μ(x)‖`, is `‖μ(y)‖`,
since `y` is the only point of `𝐁` in its block (`src_eq_pt`). The families are therefore formed with `sourceKind`,
which is a block norm (`sourceKind_isBlockNorm`) and restricts blocks (`source_restrictsBlocks`), and are converted at
the end (`IsWalkFamily.to_pt`: a family of `sourceKind` composed with the restriction `P_𝐁` to the points of `𝐁` is a
family of `pointDataKind`).
* `pt_le_src`, `src_eq_pt`, `source_restrictsBlocks`;
* `IsWalkFamily.src_in` (inputs), `IsWalkFamily.src_out` (outputs vanishing off `𝐁`), `PB`, `IsWalkFamily.to_pt`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge WalkLocal PartitionUnity SmallFieldBlocks
open scoped Classical

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)

/-- A point of `𝐁` lies in its own block. -/
lemma self_mem_blockOf (y : Bp S) : y.1 ∈ blockOf y := by
  have h := mem_blockOf_bcB (S := S) y.1
  have hb : bcB S y.1 = y := Subtype.ext (SFBounds.bc_of_detB S y.2)
  rwa [hb] at h

/-- A point of `𝐁` in the block of `y` is `y`. -/
lemma detB_mem_blockOf {y : Bp S} {x : Fine} (hx : x ∈ blockOf y) (hxB : x ∈ detB S.toDomSeq) : x = y.1 := by
  have h1 := RetainedUnit.bc_eq_of_mem_blockC S y hx
  rwa [SFBounds.bc_of_detB S hxB] at h1

/-- The blocks of distinct points of `𝐁` are disjoint. -/
lemma blockOf_eq_of_mem {y y' : Bp S} {x : Fine} (hx : x ∈ blockOf y) (hx' : x ∈ blockOf y') : y = y' :=
  Subtype.ext ((RetainedUnit.bc_eq_of_mem_blockC S y hx).symm.trans (RetainedUnit.bc_eq_of_mem_blockC S y' hx'))

/-- `supSet` of a single function depends on its values on the set only. -/
lemma supSet_congr1 {F F' : Unit → Fine → Mat} {X : Set Fine} (h : ∀ x ∈ X, F () x = F' () x) :
    supSet F X = supSet F' X := by
  have hc : ∀ (H : Unit → Fine → Mat) x, ‖fun i => H i x‖ = ‖H () x‖ := fun H x => by
    rw [show (fun i => H i x) = fun _ => H () x from funext fun i => by cases i; rfl, pi_norm_const]
  refine le_antisymm (supSet_le _ _ (supSet_nonneg' _ _) fun x hx => ?_)
    (supSet_le _ _ (supSet_nonneg' _ _) fun x hx => ?_)
  · rw [hc, h x hx]
    exact le_supSet F' X () hx
  · rw [hc, ← h x hx]
    exact le_supSet F X () hx

/-- **`‖μ(y)‖ ≤ sup_{Δ(y)}‖μ‖`.** -/
lemma pt_le_src (U : Config N (SequenceAverages.N0 S)) (f : Fine → Mat) (y : Bp S) :
    (pointDataKind (N := N) (S := S)).blk U f y ≤ (sourceKind (N := N) (S := S)).blk U f y :=
  le_supSet (fun _ : Unit => f) _ () (self_mem_blockOf y)

/-- **On functions vanishing off `𝐁` the two block norms agree.** -/
lemma src_eq_pt (U : Config N (SequenceAverages.N0 S)) {f : Fine → Mat}
    (hf : ∀ x, x ∉ detB S.toDomSeq → f x = 0) (y : Bp S) :
    (sourceKind (N := N) (S := S)).blk U f y = (pointDataKind (N := N) (S := S)).blk U f y := by
  refine le_antisymm (supSet_le _ _ (norm_nonneg _) fun x hx => ?_) (pt_le_src U f y)
  rw [pi_norm_const]
  by_cases hxB : x ∈ detB S.toDomSeq
  · rw [detB_mem_blockOf hx hxB]
    exact le_rfl
  · rw [hf x hxB, norm_zero]
    exact norm_nonneg _

/-- **The restriction to the blocks of `Y` keeps the block norms of sources at the points of `Y`** and kills the
others. -/
lemma source_restrictsBlocks : (sourceKind (N := N) (S := S)).RestrictsBlocks := by
  intro U Y f y
  by_cases hy : y ∈ Y
  · rw [if_pos hy]
    refine supSet_congr1 fun x hx => ?_
    have : x ∈ ⋃ y' ∈ Y, (blockOf y' : Set Fine) := Set.mem_biUnion hy hx
    show (if x ∈ ⋃ y' ∈ Y, (blockOf y' : Set Fine) then f x else 0) = f x
    exact if_pos this
  · rw [if_neg hy]
    refine le_antisymm (supSet_le _ _ le_rfl fun x hx => ?_) (supSet_nonneg' _ _)
    have : x ∉ ⋃ y' ∈ Y, (blockOf y' : Set Fine) := by
      intro hmem
      obtain ⟨y', hy', hx'⟩ := Set.mem_iUnion₂.mp hmem
      exact hy (blockOf_eq_of_mem hx hx' ▸ hy')
    show ‖fun _ : Unit => (if x ∈ ⋃ y' ∈ Y, (blockOf y' : Set Fine) then f x else 0)‖ ≤ 0
    rw [if_neg this, pi_norm_const, norm_zero]

variable {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
  {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {G : GaugeGroup N}
  {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {B : ℝ} {p : ℤ} {δ : ℝ} {I : Type*}
  {ω : I → RWalk hD RW} {b : I → ℝ}

/-- **Inputs**: a family from data is a family from sources (the block norm of sources is the larger). -/
theorem IsWalkFamily.src_in {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] {κ₂ : ObjKind (S := S) E₂}
    {K : I → Quad S N → (Fine → Mat) →L[ℂ] E₂}
    (h : IsWalkFamily G (pointDataKind (N := N) (S := S)) κ₂ 𝔔 B p δ ω b K) :
    IsWalkFamily G (sourceKind (N := N) (S := S)) κ₂ 𝔔 B p δ ω b K := by
  refine ⟨h.b_nonneg, h.reads_last, h.vanishes_first, fun ι Φ hΦ f y hy => ?_, h.local_quad, h.holo,
    h.covariant, h.majorant⟩
  refine (h.bound ι Φ hΦ f y hy).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y' _ =>
    mul_le_mul_of_nonneg_left (pt_le_src _ _ _) (Real.exp_pos _).le) (mul_nonneg (h.b_nonneg ι)
      (zpow_nonneg (vectorBlockSpacing_pos S y.1).le p)))

/-- **Outputs**: a family into data whose values vanish off `𝐁` is a family into sources. -/
theorem IsWalkFamily.src_out {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] {κ₁ : ObjKind (S := S) E₁}
    {K : I → Quad S N → E₁ →L[ℂ] (Fine → Mat)}
    (h : IsWalkFamily G κ₁ (pointDataKind (N := N) (S := S)) 𝔔 B p δ ω b K)
    (hv : ∀ ι Φ f x, x ∉ detB S.toDomSeq → K ι Φ f x = 0) :
    IsWalkFamily G κ₁ (sourceKind (N := N) (S := S)) 𝔔 B p δ ω b K := by
  refine ⟨h.b_nonneg, h.reads_last, fun ι Φ hΦ f y hy => ?_, fun ι Φ hΦ f y hy => ?_, h.local_quad, h.holo,
    h.covariant, h.majorant⟩
  · rw [src_eq_pt _ (hv ι Φ f) y]
    exact h.vanishes_first ι Φ hΦ f y hy
  · rw [src_eq_pt _ (hv ι Φ f) y]
    exact h.bound ι Φ hΦ f y hy

/-- **The restriction `P_𝐁` to the points of `𝐁`.** -/
def PB (S : SeqDom) (N : ℕ) :
    (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f x => if x ∈ detB S.toDomSeq then f x else 0
      map_add' := fun f g => by
        funext x
        by_cases hx : x ∈ detB S.toDomSeq <;> simp [hx]
      map_smul' := fun c f => by
        funext x
        by_cases hx : x ∈ detB S.toDomSeq <;> simp [hx] }

omit [NeZero N] in
lemma PB_apply (f : Fine → Mat) (x : Fine) : PB S N f x = if x ∈ detB S.toDomSeq then f x else 0 := by
  simp only [PB, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]

/-- **A family of sources composed with `P_𝐁` is a family of data.** -/
theorem IsWalkFamily.to_pt {K : I → Quad S N → (Fine → Mat) →L[ℂ] (Fine → Mat)}
    (h : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 B p δ ω b K) :
    IsWalkFamily G (pointDataKind (N := N) (S := S)) pointDataKind 𝔔 B p δ ω b
      (fun ι Φ => (K ι Φ).comp (PB S N)) := by
  have hPr : ∀ X f, PB S N ((pointDataKind (N := N) (S := S)).rest X f) =
      (sourceKind (N := N) (S := S)).rest X (PB S N f) := fun X f => by
    funext x
    simp only [PB_apply, pointDataKind, sourceKind]
    by_cases h1 : x ∈ detB S.toDomSeq <;> by_cases h2 : x ∈ X <;> simp [h1, h2]
  have hPv : ∀ f x, x ∉ detB S.toDomSeq → PB S N f x = 0 := fun f x hx => by simp [PB_apply, hx]
  have hPb : ∀ U f (y : Bp S), (sourceKind (N := N) (S := S)).blk U (PB S N f) y =
      (pointDataKind (N := N) (S := S)).blk U f y := fun U f y => by
    rw [src_eq_pt U (hPv f) y]
    simp [pointDataKind, PB_apply, y.2]
  have hPa : ∀ (u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ) f,
      PB S N ((pointDataKind (N := N) (S := S)).act u f) = (sourceKind (N := N) (S := S)).act u (PB S N f) :=
    fun u f => by
      funext x
      simp only [PB_apply, pointDataKind, sourceKind]
      by_cases h1 : x ∈ detB S.toDomSeq
      · simp [h1]
      · simp [h1, Ad]
  refine ⟨h.b_nonneg, fun ι Φ hΦ f => ?_, fun ι Φ hΦ f y hy => ?_, fun ι Φ hΦ f y hy => ?_,
    fun ι Φ Φ' hE => by rw [h.local_quad ι Φ Φ' hE], fun ι U v W _ _ φ hv hΦ => ?_,
    fun ι Φ u hu hΦ hΦu f => ?_, h.majorant⟩
  · simp only [ContinuousLinearMap.coe_comp', Function.comp_apply]
    rw [hPr]
    exact h.reads_last ι Φ hΦ (PB S N f)
  · exact le_antisymm ((pt_le_src _ _ _).trans (h.vanishes_first ι Φ hΦ _ y hy).le) (norm_nonneg _)
  · refine (pt_le_src _ _ _).trans ((h.bound ι Φ hΦ (PB S N f) y hy).trans (le_of_eq ?_))
    congr 1
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [hPb]
  · exact (h.holo ι U v φ hv hΦ).clm_comp analyticAt_const
  · simp only [ContinuousLinearMap.coe_comp', Function.comp_apply]
    rw [hPa]
    exact h.covariant ι Φ u hu hΦ hΦu (PB S N f)

/-- The expansion of `K` gives the expansion of `K ∘ P_𝐁`. -/
lemma IsWalkExpansion.comp_PB {K : I → Quad S N → (Fine → Mat) →L[ℂ] (Fine → Mat)} {Φ : Quad S N}
    {Kop : (Fine → Mat) →L[ℂ] (Fine → Mat)} (h : IsWalkExpansion K Φ Kop) :
    IsWalkExpansion (fun ι Φ => (K ι Φ).comp (PB S N)) Φ (Kop.comp (PB S N)) :=
  fun f => h (PB S N f)

end WalkFamilies
end CoreLean

end
