module

public import CoreLean.LocalUnitsProof
public import CoreLean.KindsBlockNorm
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `lem:unit-second-entry`, US2a: the terms `𝒮_□ = h²_□` on `1`-forms

BALABAN_CORE.tex, proof of `lem:unit-second-entry`, "The projection": the terms `𝒮_□` of the proof of
`lem:vertex-walks`, from fields to sources with `p = 1`, here on `1`-forms (`fieldKind1 → sourceKind1`):
`‖h²_□A‖_{∞,Δ(y)} ≤ a₀a_yN_y(A)` (`|h_□| ≤ 1`, `blk_field_le`), so the constants are `(1, 1, δ)` with the walk `(□)`
(`oneCube_family_self`), as `Sfac_family` for `0`-forms. The operator does not depend on the quadruple.
* `hmul1L`, `Sfac1_reads`, `Sfac1_van`, `Sfac1_bound`, `Sfac1_cov`, `Sfac1_family`. -/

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
local notation "F1" => Form1 N (SequenceAverages.N0 S)

/-- **Multiplication of a `1`-form by a real function.** -/
def hmul1L (h : Fine → ℝ) : F1 →L[ℂ] F1 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A μ x => ((h x : ℝ) : ℂ) • A μ x
      map_add' := fun A B => by funext μ x; simp [smul_add]
      map_smul' := fun c A => by funext μ x; simp [smul_comm c] }

lemma hmul1L_apply (h : Fine → ℝ) (A : F1) (μ : Fin 4) (x : Fine) :
    hmul1L h A μ x = ((h x : ℝ) : ℂ) • A μ x := rfl

section SFactor

variable (hD : GridDirichlet S hM hR ΩD) (q : Cube S hM hR)

/-- **(W1), reading**: `h²_□A` depends on `A` on `□̃⁴` only. -/
lemma Sfac1_reads (β : ℝ) (A : F1) :
    hmul1L (h2D hD q) A = hmul1L (h2D hD q) ((fieldKind1 (N := N) (S := S) β).rest (enl q 4) A) := by
  funext μ x
  show (((h2D hD q x : ℝ)) : ℂ) • A μ x = (((h2D hD q x : ℝ)) : ℂ) • (if x ∈ enl q 4 then A μ x else 0)
  split_ifs with hx
  · rfl
  · simp [h2D, hWDir_zero_of_not_mem hD hx]

/-- **(W1), vanishing**: the source norm of `h²_□A` vanishes at the points outside `□̃⁴`. -/
lemma Sfac1_van (hq : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
    (A : F1) (y : WalkLocal.Bp S) (hy : y.1 ∉ enl q 4) :
    (sourceKind1 (N := N) (S := S)).blk U (hmul1L (h2D hD q) A) y = 0 := by
  refine le_antisymm (supSet_le_of _ _ le_rfl fun x hx => ?_) (supSet_nonneg _ _)
  have h0 := (hWDir_zero_blk_far hD hq y hy hx 0).1
  have e : (fun μ => hmul1L (h2D hD q) A μ x) = 0 := by
    funext μ
    show (((h2D hD q x : ℝ)) : ℂ) • A μ x = 0
    simp [h2D, h0]
  simp [e]

/-- **(W1), bound**: `[h²_□A]_y ≤ a₀a_yN_y(A)`. -/
lemma Sfac1_bound [NeZero N] (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (A : F1) (y : WalkLocal.Bp S) :
    (sourceKind1 (N := N) (S := S)).blk U (hmul1L (h2D hD q) A) y ≤
      1 * WalkLocal.vectorBlockSpacing S y.1 ^ (1 : ℤ) * (fieldKind1 (N := N) (S := S) β).blk U A y := by
  have hsp : 0 < SequenceAverages.a0 S * WalkLocal.aB S y :=
    mul_pos (SequenceAverages.a0_pos S) (by unfold WalkLocal.aB; exact pow_pos (by exact_mod_cast S.Lpos) _)
  have hvs : WalkLocal.vectorBlockSpacing S y.1 = SequenceAverages.a0 S * WalkLocal.aB S y := rfl
  rw [one_mul, zpow_one, hvs]
  have hN0 : 0 ≤ (fieldKind1 (N := N) (S := S) β).blk U A y := (fieldKind1_isBlockNorm β).nonneg U A y
  refine supSet_le_of _ _ (mul_nonneg hsp.le hN0) fun x hx => ?_
  have h1 := blk_field_le U β A y hx
  have h2 : ‖fun μ => A μ x‖ ≤ SequenceAverages.a0 S * WalkLocal.aB S y *
      (fieldKind1 (N := N) (S := S) β).blk U A y := by
    have h3 : (SequenceAverages.a0 S * WalkLocal.aB S y)⁻¹ * ‖fun μ => A μ x‖ ≤
        (fieldKind1 (N := N) (S := S) β).blk U A y :=
      le_trans (le_add_of_nonneg_right (norm_nonneg _)) h1
    rwa [inv_mul_le_iff₀ hsp] at h3
  have hh : |h2D hD q x| ≤ 1 := by
    have h' : 0 ≤ hWDir S hM hR hD q x ∧ hWDir S hM hR hD q x ≤ 1 :=
      (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S x)
    have : |hWDir S hM hR hD q x| ≤ 1 := by rw [abs_of_nonneg h'.1]; exact h'.2
    simp only [h2D, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) this
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hsp.le hN0)).2 fun μ => ?_
  show ‖(((h2D hD q x : ℝ)) : ℂ) • A μ x‖ ≤ _
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  calc |h2D hD q x| * ‖A μ x‖ ≤ 1 * ‖A μ x‖ := mul_le_mul_of_nonneg_right hh (norm_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact (norm_le_pi_norm (fun μ => A μ x) μ).trans h2

/-- **(W2), covariance**: `h²_□Ad_uA = Ad_u h²_□A`. -/
lemma Sfac1_cov (u : Fine → GLN) (A : F1) :
    hmul1L (h2D hD q) (fun μ x => Ad (u x) (A μ x)) = fun μ x => Ad (u x) (hmul1L (h2D hD q) A μ x) := by
  funext μ x
  show (((h2D hD q x : ℝ)) : ℂ) • Ad (u x) (A μ x) = Ad (u x) ((((h2D hD q x : ℝ)) : ℂ) • A μ x)
  rw [Ad_smul]

end SFactor

/-- **The family `𝒮_□ = h²_□` on `1`-forms**: with the walks `(□)`, a family of walk terms from fields to sources with
the constants `(1, 1, δ)` for every `δ ≥ 0`, on any family of local domains. -/
theorem Sfac1_family [NeZero N] (hD : GridDirichlet S hM hR ΩD) (RW : ℕ) {G : GaugeGroup N}
    (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) (β : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW)
    (hω : ∀ q, (ω q).cubes = [(q.1, 0)]) :
    IsWalkFamily G (fieldKind1 β) sourceKind1 𝔔 1 1 δ ω (fun _ => 1)
      (fun q _ => hmul1L (h2D hD q.1)) := by
  refine oneCube_family_self (fieldKind1 β) sourceKind1 𝔔 Subtype.val Subtype.val_injective ω hω _ zero_le_one 1 hδ
    (fun U f y => (fieldKind1_isBlockNorm β).nonneg U f y) (fun q Φ _ f => ?_) (fun q Φ _ f y hy => ?_)
    (fun q Φ _ f y _ => ?_) (fun q Φ Φ' _ => rfl) (fun q U v _ => analyticAt_const)
    (fun q Φ u _ _ _ f => ?_)
  · exact Sfac1_reads hD q.1 β f
  · exact Sfac1_van hD q.1 q.2 Φ.U f y hy
  · exact Sfac1_bound hD q.1 Φ.U β f y
  · exact Sfac1_cov hD q.1 u f

end WalkFamilies
end CoreLean

end
