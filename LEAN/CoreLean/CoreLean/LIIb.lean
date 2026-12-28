module

public import CoreLean.RetainedLandauGaugeFixedPoint
public import CoreLean.LIIa

@[expose] public section

/-! # `lem:layer-pair`(ii), LIIb: a solution of the two correction equations is a fixed point

The converse of `correctionFixedPoint_solves`. Let `λ` be supported in `Ω_D`, with `Q'λ + Y₂λ = 0` (the admissibility
equation) and `R(D^*_{U₀}A') = 0` for the corrected field `A'` (the Landau equation), where `Y₂λ` is supported
coarse data. With `H = correctionLift`, `v := λ + H(Y₂λ)` is supported with `Q'v = 0` (`Q'H = π_B`), so
`Δ'v = Lop v` and `G'(Lop v) = v` (the compressed inverse, `cinv_T_P`); the correction of `R` vanishes on
`Lop v` (it starts with `Q'G'`), so `G'R(Lop v) = v`. The source of the map is `D^*A' − Lop v`, whose image under
`R` is `−R(Lop v)`; hence the map sends `λ` to `−H(Y₂λ) + v = λ`.
* `correctionFixedPoint_of_solves`. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators
  PairConcrete SFBounds SmallFieldBlocks WalkBridge WalkLocal CompressedInverse ConcretePairing
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Scalars[" S "]" => Form0 N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Coarse[" S "]" => BPt S → Mat
local notation "logUnit" => fun W : Matˣ => LogM (W : Mat)

/-- **A supported solution of the two equations is a fixed point of the correction map.** -/
theorem correctionFixedPoint_of_solves (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ : Cfg[S]) (A₁ : Forms[S])
    (Y₂ : Scalars[S] → Coarse[S]) {B_R C_H : ℝ}
    (hK0 : SequenceSymmetry.UnitG' S hG
      (⟨fun _ => True, logUnit, U₀, 0, 1, S.ef ⁻¹' ΩD⟩ : Data S N))
    (hOps : GaugeStepOperatorProperties S hG ΩD U₀ B_R C_H)
    (lam : Scalars[S]) (hSupp : piF0 hG (S.ef ⁻¹' ΩD) lam = lam)
    (hYsupp : piB S hG (S.ef ⁻¹' ΩD) (Y₂ lam) = Y₂ lam)
    (hEq : Qpseq S (fun _ => True) logUnit U₀ lam + Y₂ lam = 0)
    (hLandau : InLandauGauge S hG ΩD U₀ (correctedField S U₀ A₁ lam)) :
    correctionFixedPointMap S hG ΩD U₀ A₁ Y₂ lam = lam := by
  let D := S.ef ⁻¹' ΩD
  let P₀ := piF0 hG D
  let Dp := DeltaP S (fun _ => True) logUnit U₀ 1
  let F := Gp S hG (fun _ => True) logUnit U₀ 1 D
  let R := RsD S hG (fun _ => True) logUnit U₀ 1 D
  let Q := Qpseq S (fun _ => True) logUnit U₀
  let Qs := QpseqStar S (fun _ => True) logUnit U₀
  let Lop := Ds1L (aC S) U₀ ∘ₗ D0L (aC S) U₀
  let H := correctionLift S hG ΩD U₀ (Y₂ lam)
  let v := lam + H
  -- `v` is supported and `Q'v = 0`
  have hQH : Q H = Y₂ lam := (hOps.1 (Y₂ lam)).trans hYsupp
  have hQv : Q v = 0 := by
    change Q (lam + H) = 0
    rw [map_add, hQH]
    exact hEq
  have hHsupp : P₀ H = H := by
    change P₀ (F (F (Qs (blockInvD S hG (fun _ => True) logUnit U₀ 1 D (Y₂ lam))))) = _
    exact P_cinv (piF0_idem hG D) _
  have hvsupp : P₀ v = v := by
    change P₀ (lam + H) = lam + H
    rw [map_add, hSupp, hHsupp]
  -- `Δ'v = Lop v` and `G'(Lop v) = v`
  have hDp : Dp v = Lop v := by
    change Lop v + Qs (mulW (fun y : BPt S => ((aseq 1 S.L y.1.1 : ℝ) : ℂ) *
      (((y.ay : ℝ) : ℂ) ^ 2)⁻¹) (Q v)) = _
    rw [hQv, map_zero, map_zero, add_zero]
  have hGL : F (Lop v) = v := by
    rw [← hDp, ← hvsupp]
    change cinv P₀ Dp (Dp (P₀ v)) = P₀ v
    exact cinv_T_P (piF0_idem hG D) hK0 v
  -- `G'R(Lop v) = v`
  have hGR : F (R (Lop v)) = v := by
    change F ((P₀ - Xop (piB S hG D) F Q Qs) (Lop v)) = v
    rw [LinearMap.sub_apply, map_sub, Xop_apply, hGL, hQv]
    simp only [map_zero, sub_zero]
    change cinv P₀ Dp (P₀ (Lop v)) = v
    rw [cinv_P (piF0_idem hG D)]
    exact hGL
  -- the source
  have hSrc : R (Ds1 (aC S) U₀ A₁ + divergenceRemainder S U₀ A₁ lam - Lop H) = -R (Lop v) := by
    have e : Ds1 (aC S) U₀ A₁ + divergenceRemainder S U₀ A₁ lam - Lop H =
        Ds1 (aC S) U₀ (correctedField S U₀ A₁ lam) - Lop v := by
      change Ds1 (aC S) U₀ A₁ + (Ds1 (aC S) U₀ (correctedField S U₀ A₁ lam) - Ds1 (aC S) U₀ A₁ -
        Lop lam) - Lop H = Ds1 (aC S) U₀ (correctedField S U₀ A₁ lam) - Lop (lam + H)
      rw [map_add]
      abel
    rw [e, map_sub]
    have hL : R (Ds1 (aC S) U₀ (correctedField S U₀ A₁ lam)) = 0 := hLandau
    rw [hL, zero_sub]
  change -H - F (R (Ds1 (aC S) U₀ A₁ + divergenceRemainder S U₀ A₁ lam - Lop H)) = lam
  rw [hSrc, map_neg, hGR]
  change -H - -(lam + H) = lam
  abel

end

end CoreLean.RetainedGauge
