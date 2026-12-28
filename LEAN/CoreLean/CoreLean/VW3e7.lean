module

public import CoreLean.WalkTA6f
public import CoreLean.VW1b

@[expose] public section

/-! # `lem:vertex-walks`, term (b) on sources in divergence form

BALABAN_CORE.tex, proof of `lem:vertex-walks`, terms of one cube (b) (l. 10186): `𝒮_□u = h_□²u` from sources in
divergence form whose only component is the `0`-form `u` to sources, `‖h_□²u‖_{∞,Δ(y)} ≤ a_j[(0, u, 0)]_y`: `p = 1`.
The operator `𝔰 ↦ h_□²ψ'` reads the `0`-form of `𝔰 = (K', ψ', p')` only; with the point `y` itself the bound is
`‖h_□²ψ'‖_{∞,Δ(y)} ≤ a₀a_y[𝔰]_y` (`|h_□| ≤ 1`, `Δ(y) ⊆ Δ̃(y)`, `divKind_parts`), so that the constants are `(1, 1, δ)`.
* `SdivL`, `Sdiv_bound`, `Sdiv_family`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SFBounds SmallFieldBlocks

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Dv" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)

variable (hD : GridDirichlet S hM hR ΩD)

/-- `𝔰 = (K', ψ', p') ↦ h_□²ψ'`. -/
def SdivL (q : Cube S hM hR) : Dv →ₗ[ℂ] (Fine → Mat) :=
  (hmulL (h2D hD q)).comp ((LinearMap.fst ℂ _ _).comp (LinearMap.snd ℂ (Form2 N (SequenceAverages.N0 S)) _))

/-- **The bound of term (b) on sources in divergence form**: `[h_□²ψ']_y ≤ a₀a_y[𝔰]_y`. -/
lemma Sdiv_bound [NeZero N] (q : Cube S hM hR) (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (s : Dv)
    (y : WalkLocal.Bp S) :
    (sourceKind (N := N) (S := S)).blk U (hmulL (h2D hD q) s.2.1) y ≤
      1 * WalkLocal.vectorBlockSpacing S y.1 ^ (1 : ℤ) * (divKind (N := N) (S := S) β).blk U s y := by
  have hsp : 0 < SequenceAverages.a0 S * WalkLocal.aB S y :=
    mul_pos (SequenceAverages.a0_pos S) (WalkLocal.aB_pos S y)
  have hvs : WalkLocal.vectorBlockSpacing S y.1 = SequenceAverages.a0 S * WalkLocal.aB S y := rfl
  rw [one_mul, zpow_one, hvs]
  have hN0 : 0 ≤ (divKind (N := N) (S := S) β).blk U s y := divKind_blk_nonnegT β U s y
  have hparts := (divKind_parts β U s y (le_refl _)).2.2.1
  refine supSet_le_of _ _ (mul_nonneg hsp.le hN0) fun x hx => ?_
  have hxt : x ∈ blockTilde y := by
    have hx' : x ∈ SmallFieldBlocks.Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 := hx
    have h := SFBounds.dinf_lt_of_blk S hx'
    show Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1
    exact_mod_cast h
  have h2 := hparts x hxt
  have hh : |h2D hD q x| ≤ 1 := by
    have h' : 0 ≤ hWDir S hM hR hD q x ∧ hWDir S hM hR hD q x ≤ 1 :=
      (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S x)
    have : |hWDir S hM hR hD q x| ≤ 1 := by rw [abs_of_nonneg h'.1]; exact h'.2
    simp only [h2D, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) this
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hsp.le hN0)).2 fun _ => ?_
  show ‖(((h2D hD q x : ℝ)) : ℂ) • s.2.1 x‖ ≤ _
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  calc |h2D hD q x| * ‖s.2.1 x‖ ≤ 1 * ‖s.2.1 x‖ := mul_le_mul_of_nonneg_right hh (norm_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact h2

/-- **The family `𝒮_□`** (term (b)) from sources in divergence form to sources: `𝔰 ↦ h_□²ψ'` with the walks `(□)`
and the constants `(1, 1, δ)` for every `δ ≥ 0`, on any family of local domains. -/
theorem Sdiv_family [NeZero N] (RW : ℕ) {G : GaugeGroup N}
    (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) (β : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW)
    (hω : ∀ q, (ω q).cubes = [(q.1, 0)]) :
    IsWalkFamily G (divKind β) sourceKind 𝔔 1 1 δ ω (fun _ => 1)
      (fun q _ => LinearMap.toContinuousLinearMap (SdivL hD q.1)) := by
  refine oneCube_family_self (divKind β) sourceKind 𝔔 Subtype.val Subtype.val_injective ω hω _ zero_le_one 1 hδ
    (fun U s y => divKind_blk_nonnegT β U s y) (fun q Φ _ s => ?_) (fun q Φ _ s y hy => ?_)
    (fun q Φ _ s y _ => ?_) (fun q Φ Φ' _ => rfl) (fun q U v _ => analyticAt_const)
    (fun q Φ u _ _ _ s => ?_)
  · rw [LinearMap.coe_toContinuousLinearMap']
    funext x
    show (((h2D hD q.1 x : ℝ)) : ℂ) • s.2.1 x = (((h2D hD q.1 x : ℝ)) : ℂ) • ((divKind β).rest (enl q.1 4) s).2.1 x
    exact congrFun (Sfac_reads hD q.1 β s.2.1) x
  · rw [LinearMap.coe_toContinuousLinearMap']
    exact Sfac_van hD q.1 q.2 Φ.U s.2.1 y hy
  · rw [LinearMap.coe_toContinuousLinearMap']
    exact Sdiv_bound hD q.1 Φ.U β s y
  · rw [LinearMap.coe_toContinuousLinearMap']
    exact Sfac_cov hD q.1 u s.2.1

end WalkFamilies
end CoreLean

end
