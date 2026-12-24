module

public import CoreLean.GD15

@[expose] public section

/-! # `lem:g-walks`: exponents, and `ρ₁` through `P_𝐁`

BALABAN_CORE.tex, proof of `lem:g-walks` (l. 9966–9984). The products (G4)–(G12) have different exponents `p`; they are
united at the smallest one: the block spacing `𝔞_y = a₀L^{s(y)}` is at most `1` (`s(y) ≤ k`, `a₀ = L^{-k}`), so a family
with the exponent `p'` is one with every `p ≤ p'` (`IsWalkFamily.mono_p`). The factor `ρ₁` of (G5) is a family of data;
the block inverse `C` reads its argument at the points of `𝐁` only (`C P_𝐁 = C`, `Cinv_PB`), so `C ρ₁ = C P_𝐁ρ₁` and
`P_𝐁ρ₁` is a family of sources (`famC_src`).
* `vbs_le_one`, `IsWalkFamily.mono_p`, `Cinv_PB`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SmallFieldDecay CompressedInverse WalkIdentities

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom}

local notation "Fine" => Site (SequenceAverages.N0 S)

omit [NeZero N] in
/-- **`𝔞_y ≤ 1`.** -/
lemma vbs_le_one (x : Fine) : vectorBlockSpacing S x ≤ 1 := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hk : S.toDomSeq.sc x ≤ S.k := by
    have := S.toDomSeq.sc_le x
    simpa using this
  unfold vectorBlockSpacing
  show ((S.L : ℝ) ^ S.k)⁻¹ * (S.L : ℝ) ^ S.toDomSeq.sc x ≤ 1
  have hpos : (0 : ℝ) < (S.L : ℝ) ^ S.k := by positivity
  rw [inv_mul_le_iff₀ hpos, mul_one]
  exact pow_le_pow_right₀ hL hk

/-- **A family with the exponent `p'` is a family with every `p ≤ p'`.** -/
lemma IsWalkFamily.mono_p {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
    {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {G : GaugeGroup N}
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] {κ₁ : ObjKind (S := S) E₁}
    {κ₂ : ObjKind (S := S) E₂} {B : ℝ} {p p' : ℤ} {δ : ℝ} {I : Type*} {ω : I → RWalk hD RW} {b : I → ℝ}
    {K : I → Quad S N → E₁ →L[ℂ] E₂} (h : IsWalkFamily G κ₁ κ₂ 𝔔 B p' δ ω b K)
    (hκ₁ : ∀ U f y, 0 ≤ κ₁.blk U f y) (hp : p ≤ p') : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K := by
  refine ⟨h.b_nonneg, h.reads_last, h.vanishes_first, fun ι Φ hΦ f y hy => ?_, h.local_quad, h.holo,
    h.covariant, h.majorant⟩
  refine (h.bound ι Φ hΦ f y hy).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (zpow_le_zpow_right_of_le_one₀ (vectorBlockSpacing_pos S y.1) (vbs_le_one y.1) hp) (h.b_nonneg ι))
    (Finset.sum_nonneg fun y' _ => mul_nonneg (Real.exp_pos _).le (hκ₁ _ _ _)))

variable {G : GaugeGroup N} (hG : G.LieInput)

local notation "DD" => S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))

omit [NeZero N] in
/-- **`C P_𝐁 = C`**: the block inverse reads its argument at the points of `𝐁`. -/
lemma Cinv_PB [NeZero N] (U : Config N (SequenceAverages.N0 S)) (f : Fine → Mat) :
    blockSiteInverse hG S DD U (PB S N f) = blockSiteInverse hG S DD U f := by
  unfold blockSiteInverse blockOnSites
  simp only [LinearMap.comp_apply]
  congr 2
  funext b
  show PB S N f (ptOfBP S b) = f (ptOfBP S b)
  obtain ⟨hb, -⟩ := ptOfBP_spec S b
  rw [PB_apply, if_pos hb]

end WalkFamilies
end CoreLean

end
