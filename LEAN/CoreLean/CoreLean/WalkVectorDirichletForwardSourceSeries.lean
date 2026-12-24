module

public import CoreLean.WalkVectorDirichletSourceSeries

@[expose] public section

/-! The forward source difference of the retained vector inverse. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds
  SequenceOperators CompressedInverse BlockCalc SequenceSymmetry PairConcrete
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Op" => Module.End ℂ Forms
local notation "CLM" => Forms →L[ℂ] Forms
-- The source is shifted before invoking the backward-difference estimate.
/-- Interchange the source forward difference with a backward
difference of the transported and shifted source. -/
theorem vector_dirichlet_green_source_Dfw (U : Config N (SequenceAverages.N0 S))
    (hGroup : ∀ i x, U i x ∈ G.complexified)
    (hM3 : 3 ≤ S.mM) (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤
      MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (hRMT : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    {Bv Bg ρ σ C c b τ cR : ℝ} (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hρ : 0 ≤ ρ)
    (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ / 2) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hLip : ∀ x y, |prof x - prof y| ≤ C * |x - y|)
    (hlink : ∀ κ z (Z : Mat), ‖Ad (U κ z) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U κ z)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hKernel : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ρ ≤ 7 / 8 * dsf1 T N ∧
        ClippedVectorKernel T U (vectorCubeGreen hM hR hme heM hD hG U q) Bv Bg ∧
        ∀ y : Bp T, ∑ z : Bp T, Real.exp (-(ρ / 2 * dB T y z)) ≤ c)
    (hb : 0 ≤ b) (hcR : 0 ≤ cR)
    (hστ : σ + Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ τ / 2)
    (hsumR : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(τ / 2 * dB S y z)) ≤ cR)
    (hsmall : b * (S.L : ℝ) * cR ≤ 1 / 2)
    (p : Bp S) (J : Forms) {m : ℝ} (hm : 0 ≤ m)
    (hJ : ∀ i x, ‖J i x‖ ≤ m * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)))
    (κ : Fin 4) :
    let D := S.ef ⁻¹' ΩD
    let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, D⟩
    let P : Op := piF1 hG D
    let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
    let Rt : Op := ∑ q, P * vectorDirichletFactorT hG hM hR hme heM hD U q * P
    let Rc := LinearMap.toContinuousLinearMap Rt
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U
    let G₀ := WalkIdentities.G0 H F
    let Jd := vectorDfw (SequenceAverages.a0 S : ℂ) U κ J
    let w (x : Fine) := Real.exp (σ * S.dF (bc S.toDomSeq x) p.1) / vectorBlockSpacing S x
    UnitG' S hG d → UnitMD S hG d → IsUnit (ckern P Δ) →
    (∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let C := scalarCubeDir (S := S) hM hR hme heM hD q
      let dT : Data T N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, C⟩
      UnitG' T hG dT ∧ UnitMD T hG dT ∧
        IsUnit (ckern (piF1 hG C) (vectorCubeOp hM hR hme heM hD hG U q))) →
    (∀ (p : Bp S) (J : Forms) (m : ℝ), (∀ i x, ‖J i x‖ ≤ m) →
      (∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0) →
      ∀ i x, ‖Rt J i x‖ ≤ b * Real.exp (-(τ * S.dF (bc S.toDomSeq x) p.1)) * m) →
    Summable (fun n : ℕ => ‖((fun i x => (w x : ℂ) • ((Rc ^ n) (G₀ Jd)) i x) : Forms)‖) ∧
    ∀ i x, ‖cinv P Δ Jd i x‖ ≤ 192 * Real.exp (5 * σ) * vectorCutoffSourceConstant S N Bv ρ σ C * c *
      m * vectorBlockSpacing S x * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) := by
  classical
  dsimp only
  intro hG' hBlock hInv hCube hRemainder
  let J' : Forms := fun i x => -Ad (U κ x) (J i (x + unit _ κ))
  let a := SequenceAverages.a0 S
  let m' := 2 * Real.exp (5 * σ) * m
  have hm' : 0 ≤ m' := by dsimp only [m']; positivity
  have hJ' (i : Fin 4) (x : Fine) : ‖J' i x‖ ≤
      m' * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) := by
    let z := x + unit _ κ
    have hd : S.dF (bc S.toDomSeq x) p.1 ≤ 5 + S.dF (bc S.toDomSeq z) p.1 := by
      have h₁ := dF_bc_le (S := S) x
      rw [S.dF_comm] at h₁
      have h₂ : S.dF x z ≤ 1 := (dF_nbr_le hRMS x κ).1
      have h₃ := dF_bc_le (S := S) z
      have h₄ := S.dF_triangle (bc S.toDomSeq x) x p.1
      have h₅ := S.dF_triangle x z p.1
      have h₆ := S.dF_triangle z (bc S.toDomSeq z) p.1
      linarith only [h₁, h₂, h₃, h₄, h₅, h₆]
    have he : Real.exp (-(σ * S.dF (bc S.toDomSeq z) p.1)) ≤
        Real.exp (5 * σ) * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hd hσ])
    change ‖-Ad (U κ x) (J i z)‖ ≤ _
    rw [norm_neg]
    refine ((hlink κ x _).1.trans (mul_le_mul_of_nonneg_left (hJ i z) (by norm_num))).trans ?_
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hm) (by norm_num)).trans_eq
      (by dsimp only [m']; ring)
  have hD' : vectorDfw (a : ℂ) U κ J = vectorDbw (a : ℂ) U κ J' := by
    funext i x
    rw [vectorDfw_apply, vectorDbw_apply, Dfw_scale (a : ℂ) U κ (J i),
      Dbw_scale (a : ℂ) U κ (J' i), Dfw_eq_Dbw S]
  obtain ⟨hSum, hValue⟩ := vector_dirichlet_green_source_Dbw hG hM hR hme heM hD U hGroup
    hM3 hRMS hn hRMT hBv hBg hρ hσ hσρ hC hc hLip (fun i z Z => (hlink i z Z).2) hKernel
    hb hcR hστ hsumR hsmall p J' hm' hJ' κ hG' hBlock hInv hCube hRemainder
  rw [hD']
  refine ⟨hSum, fun i x => (hValue i x).trans_eq ?_⟩
  dsimp only [m']
  ring

end WalkLocal
end CoreLean
