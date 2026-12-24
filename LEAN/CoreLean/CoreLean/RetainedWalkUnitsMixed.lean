module

public import CoreLean.RetainedWalkUnitsHolderRemainder
public import CoreLean.RetainedWalkUnitsCutoff

@[expose] public section

/-! Physical estimates for the scalar walk factor with input and output differences. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge SmallFieldBlocks SequenceAverages Transports SFBounds SequenceOperators PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "J" => Form0 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
set_option quotPrecheck false in
local notation "block[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1

/-- A single signed source direction in the mixed physical Green bound. -/
theorem retained_walk_unit_mixed_signed_pointwise {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {V U : Cfg} {δ β₀ ε B₀ Bβ Bε₀ Bεβ : ℝ}
    (hBounds : ScalarPhysicalPropagatorClaims hG ΩD V U δ β₀ ε B₀ Bβ Bε₀ Bεβ)
    (y p : Bp S) (x : Fine) (hx : x ∈ block[y])
    (f : J) {A H : ℝ} (hA : 0 ≤ A) (hH : 0 ≤ H)
    (hfLie : ∀ z, f z ∈ G.lieC)
    (hfSupp : ∀ z, aB S p ≤ (Blocks.dinf z p.1 : ℝ) → f z = 0)
    (hfVal : ∀ z, ‖f z‖ ≤ A)
    (hfHolder : holderNorm S.L (S.toDomSeq.sc p.1) V ε (fun (_ : Unit) => f) ≤ H)
    (b d : Bool) (κ i : Fin 4) :
    let G' := Gp S hG (fun _ => True) logM U 1 (S.ef ⁻¹' ΩD)
    ‖signedDiff (T := S) b (aC S) U κ (G' (signedDiff (T := S) d (aC S) U i f)) x‖ ≤
      Bε₀ * Real.exp (-(δ * dB S y p)) * (H + A) := by
  classical
  intro G'
  let g : Fin 4 → J := Pi.single i f
  have hZero : (0 : Mat) ∈ G.lieC := (G.lieCSubmodule hG).zero_mem
  have hg (k : Fin 4) : g k = if k = i then f else 0 := by
    by_cases hk : k = i
    · subst k
      simp [g]
    · simp only [g, Pi.single_eq_of_ne hk, ite_eq_right hk]
  have hgLie (k : Fin 4) (z : Fine) : g k z ∈ G.lieC := by
    rw [hg]
    split
    · exact hfLie z
    · exact hZero
  have hgVal (k : Fin 4) (z : Fine) : ‖g k z‖ ≤ A := by
    rw [hg]
    split
    · exact hfVal z
    · simpa only [Pi.zero_apply, norm_zero] using hA
  have hgSupp (k : Fin 4) (z : Fine) (hz : aB S p ≤ (Blocks.dinf z p.1 : ℝ)) : g k z = 0 := by
    rw [hg]
    split
    · exact hfSupp z hz
    · rfl
  have hgHold (k : Fin 4) : holderNorm S.L (S.toDomSeq.sc p.1) V ε (fun (_ : Unit) => g k) ≤ H := by
    rw [hg]
    split
    · exact hfHolder
    · refine (holderNorm_le_iff hH).mpr fun _ z z' γ _ _ _ => ?_
      simpa only [Pi.zero_apply, Ad, mul_zero, zero_mul, sub_self, norm_zero, mul_zero] using hH
  have h := (hBounds.sourcePointwise y p x hx b d κ g A hA hgLie hgVal).2 hgSupp H hH hgHold
  have hD : physicalScalarDivergence S U d g = signedDiff (T := S) d (aC S) U i f :=
    physical_scalar_divergence_single U d i f
  change ‖physicalScalarDifference S U b κ (G' (physicalScalarDivergence S U d g)) x‖ ≤ _ at h
  rw [hD, physicalScalarDifference_apply (S := S)] at h
  exact h

end

end CoreLean.WalkLocal
