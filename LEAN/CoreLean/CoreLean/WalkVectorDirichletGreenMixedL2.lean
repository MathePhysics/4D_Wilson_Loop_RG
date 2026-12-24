module

public import CoreLean.WalkVectorDirichletFirstGradientL2
public import CoreLean.WalkVectorDirichletL2Series
public import CoreLean.NeumannSeries

@[expose] public section

/-! The mixed Hilbert–Schmidt bound for the full compressed vector Green
operator, from the corresponding estimate on the differentiated remainder. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SFBounds SmallFieldBlocks VecUnits BlockCalc WalkBridge PartitionUnity
  SequenceOperators CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms
local notation "block(" y ")" => Blk S.toDomSeq (S.toDomSeq.sc y) y
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

-- Isolate the differentiated remainder by the right Neumann identity.
/-- The mixed block Hilbert–Schmidt bound for the actual compressed
vector Green inverse. The first approximation supplies the leading
term. In the correction term its forward derivative cancels the
inverse-spacing profile propagated by the Neumann sum. -/
theorem vector_dirichlet_green_mixed_l2_of_remainder
    (U : Config N (SequenceAverages.N0 S)) (hM3 : 3 ≤ S.mM)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤
      MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (hUnit : ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piF1 hG (scalarCubeDir hM hR hme heM hD q))
        (vectorCubeOp hM hR hme heM hD hG U q)))
    {Ccut ρ τ C b δ cR cT B : ℝ}
    (hCcut : 0 ≤ Ccut) (hLip : ∀ x z, |prof x - prof z| ≤ Ccut * |x - z|)
    (hτ : 0 ≤ τ) (hρ : 2 * τ ≤ ρ) (hC : 0 ≤ C)
    (hb : 0 ≤ b) (hcR : 0 ≤ cR) (hcT : 0 ≤ cT) (hB : 0 ≤ B) (hSmall : b * S.L * cR < 1)
    (hRate : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) + 2 * τ ≤ δ)
    (hsum : ∀ y : Bp S, ∑ p : Bp S, Real.exp (-(τ * S.dF y.1 p.1)) ≤ cR)
    (hKernel : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) ∧
      τ + Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) ≤ ρ ∧
      ClippedVectorL2Kernel T U (vectorCubeGreen hM hR hme heM hD hG U q) ρ C ∧
      ∀ p : Bp T, ∑ i : Bp T, Real.exp (-(τ * T.dF p.1 i.1)) ≤ cT)
    (y p : Bp S) (ν κ : Fin 4) (J : Forms) (hJ : SuppIn (↑(block(p.1)) : Set Fine) J)
    (htransport : ∀ x Z, hs (Ad (U κ x)⁻¹ Z) ≤ 2 * hs Z) :
    let D := S.ef ⁻¹' ΩD
    let P : Op := piF1 hG D
    let A := Asop S hG U
    let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U
    let R := P * WalkIdentities.RG A (A - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U) H F * P
    let s := SequenceAverages.a0 S
    let Jd := vectorDbw (s : ℂ) U κ J
    let k := 776 * max Ccut 3 * (S.L : ℝ) + 3
    let E := Real.exp (τ * (8 * S.L + 2))
    let Ch := max 1 (k * S.L)
    let C₀ := 48 * (6 * (E * cT) * Ch ^ 2 * (S.L * E) * (3 * S.L * C * Real.exp (4 * ρ)))
    let C₁ := 48 * C * Real.exp (4 * ρ) * (3 * S.L + k * S.L)
    ‖LinearMap.toContinuousLinearMap R‖ < 1 →
    (∀ z p' : Bp S, ∀ f : Forms, SuppIn (↑(block(p'.1)) : Set Fine) f →
      n2 (restr (↑(block(z.1)) : Set Fine) (R f)) ≤ b * Real.exp (-(δ * S.dF z.1 p'.1)) * n2 f) →
    (∀ z : Bp S, n2 (restr (↑(block(z.1)) : Set Fine) (R Jd)) ≤
      (s * aB S z)⁻¹ * (B * n2 J) * Real.exp (-(τ * S.dF z.1 p.1))) →
    n2 (restr (↑(block(y.1)) : Set Fine) (vectorDfw (s : ℂ) U ν (cinv P Δ Jd))) ≤
      (C₀ + C₁ * cR * B / (1 - b * S.L * cR)) * Real.exp (-(τ * S.dF y.1 p.1)) * n2 J := by
  classical
  dsimp only
  intro hNorm hRow hSource
  let D := S.ef ⁻¹' ΩD
  let P := piF1 hG D
  let A := Asop S hG U
  let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
  let F := vectorCubeGreen hM hR hme heM hD hG U
  let R := P * WalkIdentities.RG A (A - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U) H F * P
  let T := LinearMap.toContinuousLinearMap R
  let Z : Forms →L[ℂ] Forms := ∑' n : ℕ, T ^ n
  let G₀ := WalkIdentities.G0 H F
  let s := SequenceAverages.a0 S
  let Jd := vectorDbw (s : ℂ) U κ J
  let Dν := vectorDfw (s : ℂ) U ν
  let Y := (↑(block(y.1)) : Set Fine)
  let k := 776 * max Ccut 3 * (S.L : ℝ) + 3
  let E := Real.exp (τ * (8 * S.L + 2))
  let Ch := max 1 (k * S.L)
  let C₀ := 48 * (6 * (E * cT) * Ch ^ 2 * (S.L * E) * (3 * S.L * C * Real.exp (4 * ρ)))
  let C₁ := 48 * C * Real.exp (4 * ρ) * (3 * S.L + k * S.L)
  let W := Real.exp (-(τ * S.dF y.1 p.1))
  have hSum := NeumannSeries.summable hNorm
  have hInv := (vector_series_cubes hM hR hme heM hD hG U (by omega) hRM hn
    (fun q hq => (hKernel q hq).1) hUnit hNorm).2
  have hZ (f : Forms) : Z f = f + Z (R f) := by
    have he := congrArg (fun L : Forms →L[ℂ] Forms => L f) (WalkProduct.one_sub_inverse T hSum).1
    change Z (f - R f) = f at he
    rw [map_sub] at he
    calc
      _ = (Z f - Z (R f)) + Z (R f) := (sub_add_cancel _ _).symm
      _ = _ := by rw [he]
  have hSplit : Dν (cinv P Δ Jd) = Dν (G₀ Jd) + Dν (G₀ (Z (R Jd))) := by
    rw [hInv]
    change Dν (G₀ (Z Jd)) = _
    rw [hZ Jd, map_add, map_add]
  have hRest (f g : Forms) : restr Y (f + g) = restr Y f + restr Y g := by
    funext i x
    simp only [restr, Pi.add_apply]
    split_ifs <;> simp
  let g (x : Fine) : ℝ := if x ∈ block(y.1) then 1 else 0
  have hg : IsWt Y g 1 := by
    constructor
    · intro x hx
      change x ∉ block(y.1) at hx
      simp [g, hx]
    · intro x
      dsimp only [g]
      split_ifs <;> norm_num
  have hMask (f : Forms) : HL g f = restr Y f := by
    funext i x
    by_cases hx : x ∈ block(y.1) <;> simp [g, Y, HL_apply, hmul, restr, hx]
  have hLeading := vector_dirichlet_first_approx_mixed_l2 hM hR hme heM hD hG U hM3
    hCcut hLip hτ hC hcT ν κ hKernel y p g (by norm_num : (0 : ℝ) ≤ 1) hg J hJ htransport
  change n2 (HL g (Dν (G₀ Jd))) ≤
    48 * (6 * (E * cT) * Ch ^ 2 * (S.L * E) * (3 * S.L * C * Real.exp (4 * ρ) * 1 * W * n2 J)) at hLeading
  rw [hMask] at hLeading
  have hLead : n2 (restr Y (Dν (G₀ Jd))) ≤ C₀ * W * n2 J :=
    hLeading.trans_eq (by dsimp only [C₀]; ring)
  let M := B * n2 J
  let b₁ := M / (1 - b * S.L * cR)
  have hAmp : 0 ≤ M := mul_nonneg hB (n2_nonneg _)
  have hb₁ : 0 ≤ b₁ := div_nonneg hAmp (sub_nonneg.mpr hSmall.le)
  have hzProf (z : Bp S) := vector_remainder_neumann_l2_inverse_spacing_profile R hb hτ hcR hAmp
    hSmall hNorm hRate hRow p hsum (R Jd) hSource z
  have hCorr := vector_dirichlet_first_approx_Dfw_l2_profile hM hR hme heM hD hG U hM3
    hCcut hLip hτ (le_refl (2 * τ)) hρ hC hb₁ ν (fun q hq => (hKernel q hq).2.2.1)
    y p (hsum y) (Z (R Jd)) hzProf
  change n2 (restr Y (Dν (G₀ (Z (R Jd))))) ≤ C₁ * cR * b₁ * W at hCorr
  change n2 (restr Y (Dν (cinv P Δ Jd))) ≤ (C₀ + C₁ * cR * B / (1 - b * S.L * cR)) * W * n2 J
  rw [hSplit, hRest]
  refine (n2_add _ _).trans ((add_le_add hLead hCorr).trans_eq ?_)
  dsimp only [M, b₁]
  ring

end WalkLocal
end CoreLean
