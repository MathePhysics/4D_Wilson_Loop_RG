module

public import CoreLean.BlockInverseRef
public import CoreLean.WalkEnds0
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `cor:landau-block-inverse` at the actual operators, on one sequence

BALABAN_CORE.tex, `cor:landau-block-inverse` (l. 10363–10377), on a wide Dirichlet domain `Ω_D`, for one sequence: given families on `𝔔`
of `Qh²`, `G_π - G`, `Q^*h̄²` with the constants of `lem:local-units`(ii) and `lem:landau-walks`(ii), expansions of the
actual `Q`, `G_π - G`, `Q^*` at the quadruples of a predicate `good` (admissible for `𝔔`), and the family of `Y⁻¹` of
`lem:block-inverse-walks`(iv) on `𝔔_Y` (two-sided inverse of the shifted `Y + Σ𝒵`, terms depending on `𝐔` only):
(i) the products `Qh²·(G_π - G)·Q^*h̄²` form a family with `(θ_Z, 2, δ_π/4)`, an expansion of `Q(G_π - G)Q^*` (`lb_Z`);
(ii) under the conditions of `lem:perturbed-block-inverse` with `δ' = δ_π/4`, the family of that lemma
(`perturbed_block_inverse_T`) is, at every good quadruple, an expansion of a two-sided inverse `Inv` of
`Y + Σ𝒵 + Q(G_π - G)Q^* = QG_πQ^* + Σ𝒵`, and `(QG_πQ^*)^{-1} = cinv π (QG_πQ^*) = Inv∘π` (`cinv_eq_shifted`): the
proof of the core (`QG_πQ^* = Y + Q(G_π - G)Q^*`).
* `qgq_split`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators
  CompressedInverse ConcretePairing

variable {N : ℕ} [NeZero N] {S : SeqDom} {ΩD : Set (Tor (ellT S.L S.mT))} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {RW : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "E" => LBond S → Mat
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "DD" => S.ef ⁻¹' ΩD
local notation "lgM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Mat)

/-- `Y + Σ𝒵 + Q(G_π - G)Q^* = QG_πQ^* + Σ𝒵`. -/
lemma qgq_split (hG : G.LieInput) (m : ℝ) (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]
    (Φ : Quad S N) :
    yop S hG DD Φ.U + zsum hG m hD +
        (LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) lgM Φ.U)).comp
          ((LinearMap.toContinuousLinearMap (gpiD hG DD Φ -
            SFBounds.GsD S hG (fun _ => True) lgM Φ.U 1 DD (PairConcrete.aC_ne S))).comp
            (LinearMap.toContinuousLinearMap (QseqStar S (fun _ => True) lgM Φ.U))) =
      LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) lgM Φ.U ∘ₗ gpiD hG DD Φ ∘ₗ
        QseqStar S (fun _ => True) lgM Φ.U) + zsum hG m hD := by
  have key : ∀ a b c : E, a + c + (b - a) = b + c := fun a b c => by abel
  refine ContinuousLinearMap.ext fun x => ?_
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, yop_apply]
  have e2 : ((LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) lgM Φ.U)).comp
      ((LinearMap.toContinuousLinearMap (gpiD hG DD Φ -
        SFBounds.GsD S hG (fun _ => True) lgM Φ.U 1 DD (PairConcrete.aC_ne S))).comp
        (LinearMap.toContinuousLinearMap (QseqStar S (fun _ => True) lgM Φ.U)))) x =
      Qseq S (fun _ => True) lgM Φ.U (gpiD hG DD Φ (QseqStar S (fun _ => True) lgM Φ.U x)) -
        Qseq S (fun _ => True) lgM Φ.U (SFBounds.GsD S hG (fun _ => True) lgM Φ.U 1 DD (PairConcrete.aC_ne S)
          (QseqStar S (fun _ => True) lgM Φ.U x)) := by
    show Qseq S (fun _ => True) lgM Φ.U ((gpiD hG DD Φ -
      SFBounds.GsD S hG (fun _ => True) lgM Φ.U 1 DD (PairConcrete.aC_ne S)) (QseqStar S (fun _ => True) lgM Φ.U x)) = _
    rw [LinearMap.sub_apply, map_sub]
  rw [e2]
  exact key _ _ _

end WalkFamilies
end CoreLean

end
