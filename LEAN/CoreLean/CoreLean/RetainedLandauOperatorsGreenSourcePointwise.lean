import CoreLean.RetainedLandauOperatorsRoughDifference
import CoreLean.RetainedLandauOperatorsStatement

/-! The physical pointwise Green estimates at a divergence source. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators PairConcrete SmallFieldBlocks SFBounds Blocks
  BlockFormDirichlet VecUnits Transports
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Tensor" => Fin 4 → Forms
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "spacing[" p "]" => (a0 S * aB S p)
set_option quotPrecheck false in
local notation "block[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
-- Add the original physical source pointwise estimates to those of the smooth difference.
/-- The weighted correction difference gives the full pointwise
divergence-source field of the Landau Green bounds. -/
theorem retained_landau_source_pointwise_of_difference {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    (F : Module.End ℂ Forms) {r σ δ β₀ ε B₀ Bβ B'₀ B'β C : ℝ}
    (hProp : VectorPhysicalPropagatorClaims hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hδr : δ ≤ r) (hB₀ : 0 ≤ B₀) (hB'₀ : 0 ≤ B'₀) (hC : 0 ≤ C)
    (hScale : 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ σ - δ) :
    let G₀ := GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S)
    (∀ (p : Bp S) (d : Bool) (J : Tensor) (M : ℝ), 0 ≤ M → (∀ ν i x, ‖J ν i x‖ ≤ M) →
      (∀ ν i z, aB S p ≤ (Blocks.dinf z p.1 : ℝ) → J ν i z = 0) →
      let f := physicalVectorDivergence d (aC S) V J
      dirichletWeightedFieldNorm V σ p (F f - G₀ f) ≤ C * spacing[p]^2 * M) →
    ∀ (y p : Bp S) (x : Fine), x ∈ block[y] → ∀ (b d : Bool) (i κ : Fin 4)
      (f : Tensor) (M : ℝ), 0 ≤ M → (∀ ν j z, ‖f ν j z‖ ≤ M) →
      let g := F (physicalVectorDivergence d (aC S) V f)
      ((∀ ν, SuppIn (↑block[p] : Set Fine) (f ν)) →
        ‖g i x‖ ≤ ((B₀ + C * (S.L : ℝ)^2) * Real.exp (-(δ * dB S y p))) * (spacing[y] * M)) ∧
      ((∀ ν j z, aB S p ≤ (Blocks.dinf z p.1 : ℝ) → f ν j z = 0) → ∀ H : ℝ, 0 ≤ H →
        (∀ ν j, holderNorm S.L (S.toDomSeq.sc p.1) U ε (fun (_ : Unit) z => f ν j z) ≤ H) →
        ‖vectorSignedDiff b (aC S) V κ g i x‖ ≤
          ((B'₀ + C * (S.L : ℝ)^2) * Real.exp (-(δ * dB S y p))) * (H + M)) := by
  intro G₀ hDiff y p x hx b d i κ J M hM hJ g
  let f := physicalVectorDivergence d (aC S) V J
  let a := G₀ f
  let E := g - a
  let w := Real.exp (-(δ * dB S y p))
  have hg : g = a + E := by dsimp only [E]; abel
  have hExp : Real.exp (-(r * dB S y p)) ≤ w :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hδr (dB_nonneg S y p)))
  have hw : 0 ≤ w := (Real.exp_pos _).le
  have hs : 0 ≤ spacing[y] := mul_nonneg (a0_pos S).le (aB_pos S y).le
  have hCoeff : 0 ≤ C * (S.L : ℝ)^2 * w := by positivity
  have hSrc :
      ((∀ ν, SuppIn (↑block[p] : Set Fine) (J ν)) →
        ‖a i x‖ ≤ B₀ * Real.exp (-(r * dB S y p)) * (spacing[y] * M)) ∧
      ((∀ ν j z, aB S p ≤ (Blocks.dinf z p.1 : ℝ) → J ν j z = 0) → ∀ H : ℝ, 0 ≤ H →
        (∀ ν j, holderNorm S.L (S.toDomSeq.sc p.1) U ε (fun (_ : Unit) z => J ν j z) ≤ H) →
        ‖vectorSignedDiff b (aC S) V κ a i x‖ ≤ B'₀ * Real.exp (-(r * dB S y p)) * (H + M)) :=
    hProp.sourcePointwise y p x hx b d i κ J M hM hJ
  have hE (hSupp : ∀ ν j z, aB S p ≤ (Blocks.dinf z p.1 : ℝ) → J ν j z = 0) :
      ‖E i x‖ ≤ C * (S.L : ℝ)^2 * w * (spacing[y] * M) ∧
      ‖vectorSignedDiff b (aC S) V κ E i x‖ ≤ C * (S.L : ℝ)^2 * w * M :=
    retained_landau_rough_difference_pointwise V E hC hM hScale y p x hx b i κ
      (hDiff p d J M hM hJ hSupp)
  constructor
  · intro hSupp
    have hBig (ν j : Fin 4) (z : Fine) (hz : aB S p ≤ (Blocks.dinf z p.1 : ℝ)) : J ν j z = 0 := by
      refine hSupp ν j z ?_
      intro h
      have ht := dinf_le_half_j S h
      have hh := two_half_add_one S.L_odd (S.toDomSeq.sc p.1)
      have hp : S.L ^ S.toDomSeq.sc p.1 ≤ Blocks.dinf z p.1 := by
        exact_mod_cast (show (S.L : ℝ)^S.toDomSeq.sc p.1 ≤ (Blocks.dinf z p.1 : ℝ) from hz)
      omega
    have hBase : ‖a i x‖ ≤ B₀ * w * (spacing[y] * M) :=
      (hSrc.1 hSupp).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp hB₀)
        (mul_nonneg hs hM))
    have hSum : ‖g i x‖ ≤ ‖a i x‖ + ‖E i x‖ := by
      change ‖g i x‖ ≤ _
      calc
        _ = ‖a i x + E i x‖ := by
          have he : g i x = a i x + E i x := congrFun (congrFun hg i) x
          exact congrArg norm he
        _ ≤ _ := norm_add_le _ _
    exact hSum.trans ((add_le_add hBase (hE hBig).1).trans_eq (by dsimp only [w]; ring))
  · intro hSupp H hH hHolder
    have hBase : ‖vectorSignedDiff b (aC S) V κ a i x‖ ≤ B'₀ * w * (H + M) :=
      (hSrc.2 hSupp H hH hHolder).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp hB'₀)
        (add_nonneg hH hM))
    have hSum : ‖vectorSignedDiff b (aC S) V κ g i x‖ ≤
        ‖vectorSignedDiff b (aC S) V κ a i x‖ + ‖vectorSignedDiff b (aC S) V κ E i x‖ := by
      calc
        _ = ‖vectorSignedDiff b (aC S) V κ a i x + vectorSignedDiff b (aC S) V κ E i x‖ := by
          exact (congrArg (fun A : Forms => ‖vectorSignedDiff b (aC S) V κ A i x‖) hg).trans
            (by rw [map_add, Pi.add_apply, Pi.add_apply])
        _ ≤ _ := norm_add_le _ _
    have hE' := (hE hSupp).2.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hH) hCoeff)
    exact hSum.trans ((add_le_add hBase hE').trans_eq (by dsimp only [w]; ring))

end

end CoreLean.WalkLocal
