module

public import CoreLean.SBW45

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: the families of `Q'G'` and `G'` as families of sources

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "the family of `R_C`" (l. 9944): the first factors of the
products are the families `Q'G'_ω` and `G'_ω` of `lem:sup-walks` (`𝒜 = a₀²Q'G'` from sources to data, `𝒢 = a₀²G'` from
sources to sources), taken on `𝔔_w` with a smaller `c_w` and at a smaller rate ("all families below are taken at the
rate `δ_b`, a family with a rate `δ' ≥ δ_b` being one with the rate `δ_b`"). The values of `Q'` lie at the points of `𝐁`
(`Qd_vanish`), so the family of `𝒜` is a family into sources (`IsWalkFamily.src_out`).
* `Qw_mono`, `Qd_vanish`, `famA_src`, `famG_src`, `sourceKind_nonneg`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge WalkLocal PartitionUnity SmallFieldBlocks
open scoped Classical

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)

omit [NeZero N] in
/-- **`𝔔_w` is increasing in `c_w`.** -/
lemma Qw_mono {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} (G : GaugeGroup N) {c c' : ℝ} (hc : c ≤ c') (q : Cube S hM hR)
    (r : ℕ) : Qw (hM := hM) (hR := hR) (N := N) G c q r ⊆ Qw (hM := hM) (hR := hR) (N := N) G c' q r := by
  intro Φ hΦ
  unfold Qw at hΦ ⊢
  split_ifs at hΦ ⊢ with h
  · obtain ⟨α, α₁, hα, hα₁, hlt, hs⟩ := hΦ
    exact ⟨α, α₁, hα, hα₁, hlt.trans_le hc, hs⟩
  · exact hΦ

/-- **The values of `Q'` lie at the points of `𝐁`.** -/
lemma Qd_vanish (U : Config N (SequenceAverages.N0 S)) (g : Fine → Mat) {x : Fine} (hx : x ∉ detB S.toDomSeq) :
    Qd S U g x = 0 := by
  show extB S _ x = 0
  simp only [extB, dif_neg hx]

lemma sourceKind_nonneg (U : Config N (SequenceAverages.N0 S)) (f : Fine → Mat) (y : Bp S) :
    0 ≤ (sourceKind (N := N) (S := S)).blk U f y :=
  supSet_nonneg' _ _

variable {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
  {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {G : GaugeGroup N} {B : ℝ} {p : ℤ} {δ : ℝ} {I : Type*}
  {ω : I → RWalk hD RW} {b : I → ℝ}

/-- **The family of `𝒜 = cQ'M` as a family of sources** on `𝔔_w` with a smaller `c_w` and a smaller rate. -/
theorem famA_src {c : ℂ} {M : I → Quad S N → Module.End ℂ (Fine → Mat)} {cw cw' δ' : ℝ}
    (h : IsWalkFamily G (sourceKind (N := N) (S := S)) pointDataKind (Qw (hM := hM) (hR := hR) (N := N) G cw')
      B p δ ω b (fun j Φ => LinearMap.toContinuousLinearMap (c • (Qd S Φ.U * M j Φ))))
    (hcw : cw ≤ cw') (hδ : δ' ≤ δ) :
    IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw) B p δ' ω b
      (fun j Φ => LinearMap.toContinuousLinearMap (c • (Qd S Φ.U * M j Φ))) := by
  refine ((h.mono (Qw_mono G hcw)).src_out fun j Φ f x hx => ?_).mono_rate sourceKind_nonneg hδ
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply, Module.End.mul_apply, Pi.smul_apply,
    Qd_vanish _ _ hx, smul_zero]

/-- **The family of `𝒢`** on `𝔔_w` with a smaller `c_w` and a smaller rate. -/
theorem famG_src {K : I → Quad S N → (Fine → Mat) →L[ℂ] (Fine → Mat)} {cw cw' δ' : ℝ}
    (h : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw')
      B p δ ω b K) (hcw : cw ≤ cw') (hδ : δ' ≤ δ) :
    IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw) B p δ' ω b K :=
  (h.mono (Qw_mono G hcw)).mono_rate sourceKind_nonneg hδ

end WalkFamilies
end CoreLean

end
