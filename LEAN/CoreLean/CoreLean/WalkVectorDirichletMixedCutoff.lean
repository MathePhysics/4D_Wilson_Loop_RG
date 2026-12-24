module

public import CoreLean.WalkVectorDirichletBackwardSeries

@[expose] public section

/-! The product rule for a forward output difference and a backward
source difference on a vector Green factor with two cutoffs. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom PartitionUnity SequenceOperators
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms

/-- The mixed derivative of one term in the first approximation. The leading
term has one derivative on each end of the local Green operator. The other
three terms replace one or both derivatives by differences of the cutoff. -/
theorem vector_mixed_cutoff_split (U : Config N (SequenceAverages.N0 S))
    (a : ℂ) (ν κ : Fin 4) (h : Fine → ℝ) (P : Op) (J : Forms) :
    let hp (x : Fine) := h (x + unit _ ν)
    let dhp (x : Fine) := hp x - h x
    let dhm (x : Fine) := h (x - unit _ κ) - h x
    let Jm : Forms := fun i x => Ad (U κ (x - unit _ κ))⁻¹ (J i (x - unit _ κ))
    let v := P (vectorDbw a U κ (HL h J))
    let w := P (HL dhm Jm)
    vectorDfw a U ν (HL h (P (HL h (vectorDbw a U κ J)))) =
      HL hp (vectorDfw a U ν v) - a⁻¹ • HL hp (vectorDfw a U ν w) +
        a⁻¹ • HL dhp v - (a⁻¹ * a⁻¹) • HL dhp w := by
  dsimp only
  let hp (x : Fine) := h (x + unit _ ν)
  let dhp (x : Fine) := hp x - h x
  let dhm (x : Fine) := h (x - unit _ κ) - h x
  let Jm : Forms := fun i x => Ad (U κ (x - unit _ κ))⁻¹ (J i (x - unit _ κ))
  have hinput : HL h (vectorDbw a U κ J) =
      vectorDbw a U κ (HL h J) - a⁻¹ • HL dhm Jm := by
    funext i x
    simp only [HL_apply, vectorDbw_apply, Pi.sub_apply, Pi.smul_apply, Dbw, hmul,
      Config.val, Bool.false_eq_true, ite_false, Ad_smul, dhm, Jm]
    push_cast
    module
  have houtput (f : Forms) : vectorDfw a U ν (HL h f) =
      HL hp (vectorDfw a U ν f) + a⁻¹ • HL dhp f := by
    funext i x
    simp only [HL_apply, vectorDfw_apply, Pi.add_apply, Pi.smul_apply, Dfw, hmul,
      Ad_smul, dhp, hp]
    push_cast
    module
  rw [hinput, houtput]
  simp only [map_sub, map_smul, smul_sub, smul_smul]
  rw [← add_sub_assoc]

end WalkLocal
end CoreLean
