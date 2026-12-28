module

public import CoreLean.LocalUnitsProof
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `lem:vertex-walks`: the term of one cube (b)

BALABAN_CORE.tex, proof of `lem:vertex-walks`, "terms of one cube" (b) (l. 10192): `𝒮_□u = h_□²u` from fields to
sources, `‖h_□²u‖_{∞,Δ(y)} ≤ La_j sup N_{y'}(u)`; here with the point `y` itself, `‖h²_□u‖_{∞,Δ(y)} ≤ a₀a_yN_y(u)`
(`|h_□| ≤ 1`, `blk_field_le`), so that the constants are `(1, 1, δ)` with the walk `(□)` (`oneCube_family_self`). The
operator does not depend on the quadruple, which gives (W2) at once; it reads its input on `□̃⁴` and vanishes at the
points of `𝐁` outside `□̃⁴`, where `h_□ = 0` on the block.
* `Sfac_reads`, `Sfac_van`, `Sfac_bound`, `Sfac_cov`, `Sfac_family`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators
open Classical

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section SFactor

variable (hD : GridDirichlet S hM hR ΩD) (q : Cube S hM hR)

/-- **(W1), reading**: `h²_□u` depends on `u` on `□̃⁴` only. -/
lemma Sfac_reads (β : ℝ) (f : Fine → Mat) :
    hmulL (h2D hD q) f = hmulL (h2D hD q) ((fieldKind (N := N) (S := S) β).rest (enl q 4) f) := by
  funext x
  show (((h2D hD q x : ℝ)) : ℂ) • f x = (((h2D hD q x : ℝ)) : ℂ) • (if x ∈ enl q 4 then f x else 0)
  split_ifs with hx
  · rfl
  · simp [h2D, hWDir_zero_of_not_mem hD hx]

/-- **(W1), vanishing**: the source norm of `h²_□u` vanishes at the points outside `□̃⁴`. -/
lemma Sfac_van (hq : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
    (f : Fine → Mat) (y : WalkLocal.Bp S) (hy : y.1 ∉ enl q 4) :
    (sourceKind (N := N) (S := S)).blk U (hmulL (h2D hD q) f) y = 0 := by
  refine le_antisymm (supSet_le_of _ _ le_rfl fun x hx => ?_) (supSet_nonneg _ _)
  have h0 := (hWDir_zero_blk_far hD hq y hy hx 0).1
  have e : hmulL (h2D hD q) f x = 0 := by
    show (((h2D hD q x : ℝ)) : ℂ) • f x = 0
    simp [h2D, h0]
  simp [e]

/-- **(W1), bound**: `[h²_□u]_y ≤ a₀a_yN_y(u)`. -/
lemma Sfac_bound [NeZero N] (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (f : Fine → Mat) (y : WalkLocal.Bp S) :
    (sourceKind (N := N) (S := S)).blk U (hmulL (h2D hD q) f) y ≤
      1 * WalkLocal.vectorBlockSpacing S y.1 ^ (1 : ℤ) * (fieldKind (N := N) (S := S) β).blk U f y := by
  have hsp : 0 < SequenceAverages.a0 S * WalkLocal.aB S y :=
    mul_pos (SequenceAverages.a0_pos S) (by unfold WalkLocal.aB; exact pow_pos (by exact_mod_cast S.Lpos) _)
  have hvs : WalkLocal.vectorBlockSpacing S y.1 = SequenceAverages.a0 S * WalkLocal.aB S y := rfl
  rw [one_mul, zpow_one, hvs]
  have hN0 : 0 ≤ (fieldKind (N := N) (S := S) β).blk U f y := field_nonneg U β _ y
  refine supSet_le_of _ _ (mul_nonneg hsp.le hN0) fun x hx => ?_
  have h1 := blk_field_le U β (fun _ : Fin 1 => f) y hx
  have h2 : ‖fun _ : Fin 1 => f x‖ ≤ SequenceAverages.a0 S * WalkLocal.aB S y *
      (fieldKind (N := N) (S := S) β).blk U f y := by
    have h3 : (SequenceAverages.a0 S * WalkLocal.aB S y)⁻¹ * ‖fun _ : Fin 1 => f x‖ ≤
        (fieldKind (N := N) (S := S) β).blk U f y :=
      le_trans (le_add_of_nonneg_right (norm_nonneg _)) h1
    rwa [inv_mul_le_iff₀ hsp] at h3
  have h4 : ‖f x‖ ≤ ‖fun _ : Fin 1 => f x‖ := norm_le_pi_norm (fun _ : Fin 1 => f x) 0
  have hh : |h2D hD q x| ≤ 1 := by
    have h' : 0 ≤ hWDir S hM hR hD q x ∧ hWDir S hM hR hD q x ≤ 1 :=
      (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S x)
    have : |hWDir S hM hR hD q x| ≤ 1 := by rw [abs_of_nonneg h'.1]; exact h'.2
    simp only [h2D, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) this
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hsp.le hN0)).2 fun _ => ?_
  show ‖(((h2D hD q x : ℝ)) : ℂ) • f x‖ ≤ _
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  calc |h2D hD q x| * ‖f x‖ ≤ 1 * ‖f x‖ := mul_le_mul_of_nonneg_right hh (norm_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact h4.trans h2

/-- **(W2), covariance**: `h²_□Ad_uu = Ad_u h²_□u`. -/
lemma Sfac_cov (u : Fine → GLN) (f : Fine → Mat) :
    hmulL (h2D hD q) (fun x => Ad (u x) (f x)) = fun x => Ad (u x) (hmulL (h2D hD q) f x) := by
  funext x
  show (((h2D hD q x : ℝ)) : ℂ) • Ad (u x) (f x) = Ad (u x) ((((h2D hD q x : ℝ)) : ℂ) • f x)
  rw [Ad_smul]

end SFactor

/-- **The family `𝒮_□ = h²_□`** (`lem:vertex-walks`, term (b)): with the walks `(□)`, a family of walk terms from
fields to sources with the constants `(1, 1, δ)` for every `δ ≥ 0`, on any family of local domains. -/
theorem Sfac_family [NeZero N] (hD : GridDirichlet S hM hR ΩD) (RW : ℕ) {G : GaugeGroup N}
    (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) (β : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW)
    (hω : ∀ q, (ω q).cubes = [(q.1, 0)]) :
    IsWalkFamily G (fieldKind β) sourceKind 𝔔 1 1 δ ω (fun _ => 1)
      (fun q _ => LinearMap.toContinuousLinearMap (hmulL (h2D hD q.1))) := by
  refine oneCube_family_self (fieldKind β) sourceKind 𝔔 Subtype.val Subtype.val_injective ω hω _ zero_le_one 1 hδ
    (fun U f y => field_nonneg U β _ y) (fun q Φ _ f => ?_) (fun q Φ _ f y hy => ?_)
    (fun q Φ _ f y _ => ?_) (fun q Φ Φ' _ => rfl) (fun q U v _ => analyticAt_const)
    (fun q Φ u _ _ _ f => ?_)
  · exact Sfac_reads hD q.1 β f
  · exact Sfac_van hD q.1 q.2 Φ.U f y hy
  · exact Sfac_bound hD q.1 Φ.U β f y
  · exact Sfac_cov hD q.1 u f

end WalkFamilies
end CoreLean

end
