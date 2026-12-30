module

public import CoreLean.WilsonLoop.Core.StayMoves
public import CoreLean.ParamFieldW
public import CoreLean.LADomGauge

/-!
# The gauge covariance of a chain of moves

A chain of moves of quadruples (Core, `BALABAN_CORE.tex`, `lem:component-weight`, proof) is taken by a gauge transformation with values in `G` to a chain of moves with the same cost, if the local domains are invariant. In the proof of `prop:lumped-real`, the kernels (K5), this gives the chain from the trivial
configuration to the configurations `U_ι(c₁)` in the gauge of one cube.

* `Quad.gauge_gauge`: the composition of two gauge transformations of a quadruple.
* `WalkMove.gauge_covariant`: the covariance of a chain.
-/

@[expose] public section

open Finset
open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity RetainedGauge RetainedUnit

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **Two gauge transformations of a quadruple** compose to one. -/
theorem Quad.gauge_gauge (Φ : Quad S N) (a b : Site (SequenceAverages.N0 S) → GLN) : (Φ.gauge a).gauge b = Φ.gauge fun x => b x * a x := by
  unfold Quad.gauge
  congr 1
  · exact RetainedVariational.cfg_gauge_gauge Φ.U a b
  · funext μ ν x
    exact (Ad_mul (b x) (a x) _).symm
  · funext x
    exact (Ad_mul (b x) (a x) _).symm
  · funext μ x
    exact (Ad_mul (b x) (a x) _).symm

/-- `Ad_u` on the entries of a moved quadruple, as a continuous linear map. -/
def adQL (u : Site (SequenceAverages.N0 S) → GLN) :
    (Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) →L[ℂ]
      (Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) :=
  LinearMap.toContinuousLinearMap
    { toFun := adQ u
      map_add' := fun v v' => by
        exact Prod.ext (funext fun μ => funext fun x => Ad_add _ _ _) (Prod.ext (funext fun μ => funext fun ν => funext fun x => Ad_add _ _ _)
          (Prod.ext (funext fun x => Ad_add _ _ _) (funext fun μ => funext fun x => Ad_add _ _ _)))
      map_smul' := fun c v => by
        exact Prod.ext (funext fun μ => funext fun x => Ad_smul _ _ _) (Prod.ext (funext fun μ => funext fun ν => funext fun x => Ad_smul _ _ _)
          (Prod.ext (funext fun x => Ad_smul _ _ _) (funext fun μ => funext fun x => Ad_smul _ _ _))) }

variable {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {G : GaugeGroup N} {hG : G.LieInput}
  {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {X : Set (Site (SequenceAverages.N0 S))}

/-- **A gauge transformation takes a chain of moves to a chain of moves with the same cost**, if it has values in `G` and preserves the admissible quadruples. -/
theorem WalkMove.gauge_covariant (hcx : G.carrier ≤ G.complexified) {u : Site (SequenceAverages.N0 S) → GLN} (hu : ∀ x, u x ∈ G.carrier)
    (hinv : ∀ Φ : Quad S N, Admissible hD RW 𝔔 X Φ → Admissible hD RW 𝔔 X (Φ.gauge u)) {Φ Φ' : Quad S N} {ε : ℝ} (h : WalkMove hD RW hG 𝔔 X Φ Φ' ε) :
    WalkMove hD RW hG 𝔔 X (Φ.gauge u) (Φ'.gauge u) ε := by
  induction h with
  | move U w hT hw hadm h0 h1 =>
    have hpt : ∀ t, pt hG (U.gauge u) (projQC hG (adQL u (liftQ hG (w t)))) = (pt hG U (w t)).gauge u := fun t =>
      (congrArg (Quad.move (U.gauge u)) (liftQ_projQ hG (lieCQuad_adQ hG (fun x => hcx (hu x)) (lieCQuad_liftQ hG (w t))))).trans (quad_move_gauge U u _).symm
    refine .move (U.gauge u) (fun t => projQC hG (adQL u (liftQ hG (w t)))) hT (fun t ht => ?_) (fun t ht => ?_) ?_ ?_
    · exact ((projQC hG).analyticAt _).comp (((adQL u).analyticAt _).comp (((liftQ hG).analyticAt _).comp (hw t ht)))
    · rw [hpt]; exact hinv _ (hadm t ht)
    · rw [hpt]; exact h0.gauge u
    · rw [hpt]; exact h1.gauge u
  | @gauge Φ Φ' v ρ hΦ hv hΦv hρ h1 =>
    have e : (Φ.gauge u).gauge (fun x => u x * v x * (u x)⁻¹) = (Φ.gauge v).gauge u := by
      rw [Quad.gauge_gauge, Quad.gauge_gauge]
      exact congrArg Φ.gauge (funext fun x => inv_mul_cancel_right _ _)
    refine .gauge (fun x => u x * v x * (u x)⁻¹) (hinv _ hΦ) (fun x => G.carrier.mul_mem (G.carrier.mul_mem (hu x) (hv x)) (G.carrier.inv_mem (hu x))) ?_ (fun x hx => ?_) ?_
    · rw [e]; exact hinv _ hΦv
    · have e1 : ((u x * v x * (u x)⁻¹ : GLN) : Mat) - 1 = Ad (u x) (((v x : GLN) : Mat) - 1) := by
        simp only [Ad, mul_sub, sub_mul, mul_one, Units.val_mul, Units.mul_inv]
      rw [e1, G.opNorm_Ad (hu x)]
      exact hρ x hx
    · rw [e]; exact h1.gauge u
  | symm _ ih => exact .symm ih
  | trans _ _ ih ih' => exact .trans ih ih'

end CoreLean.WalkFamilies

end
