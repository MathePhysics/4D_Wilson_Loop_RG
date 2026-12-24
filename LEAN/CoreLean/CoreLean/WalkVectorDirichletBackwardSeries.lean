module

public import CoreLean.WalkVectorDirichletGradientSeries
public import CoreLean.SFSecondBw

@[expose] public section

/-! The backward difference of the retained vector series. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds
  SequenceOperators CompressedInverse BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
variable {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms
local notation "CLM" => Forms →L[ℂ] Forms

/-- The physical backward difference on each component of a vector form. -/
noncomputable def vectorDbw (a : ℂ) (U : Config N (SequenceAverages.N0 S)) (κ : Fin 4) : Op :=
  LinearMap.pi fun i => (a⁻¹ • DbwL S U κ) ∘ₗ LinearMap.proj i

theorem vectorDbw_apply [NeZero N] (a : ℂ) (U : Config N (SequenceAverages.N0 S)) (κ : Fin 4)
    (J : Forms) (i : Fin 4) (x : Fine) :
    vectorDbw a U κ J i x = Dbw a U κ (J i) x := by
  change a⁻¹ • DbwL S U κ (J i) x = _
  rw [DbwL_apply, Dbw_scale a U κ (J i), Pi.smul_apply]

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
-- Translate the site by one bond while keeping the same source block.
/-- The backward differentiated vector series has the same weighted
decay and output order as the forward one. -/
theorem vector_dirichlet_green_Dbw_weighted (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlink : ∀ k z (Z : Mat), ‖Ad (U k z)⁻¹ Z‖ ≤ 2 * ‖Z‖) {Bv Bg ρ C τ σ c cR b : ℝ}
    (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hρ : 0 ≤ ρ) (hC : 0 ≤ C)
    (hLip : ∀ x y, |prof x - prof y| ≤ C * |x - y|)
    (hKernel : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ρ ≤ 7 / 8 * dsf1 T N ∧
        ClippedVectorKernel T U (vectorCubeGreen hM hR hme heM hD hG U q) Bv Bg)
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ / 2) (hστ : σ ≤ τ / 2)
    (hb : 0 ≤ b) (hcR : 0 ≤ cR) (hsmall : b * cR ≤ 1 / 2)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 2 * dB S y z)) ≤ c)
    (hsumR : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(τ / 2 * dB S y z)) ≤ cR)
    (p : Bp S) (J : Forms) {m : ℝ} (hm : 0 ≤ m)
    (hJ : ∀ j z, ‖J j z‖ ≤ m * Real.exp (-(σ * S.dF (bc S.toDomSeq z) p.1)))
    (i κ : Fin 4) (x : Fine) :
    let a := SequenceAverages.a0 S
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U
    let D := S.ef ⁻¹' ΩD
    let P : Op := piF1 hG D
    let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
    let A := Asop S hG U
    let R := (P * WalkIdentities.RG A (A - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U) H F) * P
    let Rc : CLM := LinearMap.toContinuousLinearMap R
    let G₀ := WalkIdentities.G0 H F
    let Dκ := vectorDbw (a : ℂ) U κ
    ‖Rc‖ < 1 →
    cinv P Δ = G₀ * ((∑' n : ℕ, Rc ^ n : CLM) : Op) →
    (∀ (p : Bp S) (J : Forms) (m : ℝ), (∀ i x, ‖J i x‖ ≤ m) →
      (∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0) →
      ∀ i x, ‖R J i x‖ ≤ b * Real.exp (-(τ * S.dF (bc S.toDomSeq x) p.1)) * m) →
    Summable (fun n : ℕ => ‖Dκ (G₀ ((Rc ^ n) J)) i x‖) ∧
      ‖Dκ (cinv P Δ J) i x‖ ≤
        (192 * (S.L : ℝ) * Real.exp (5 * σ) * vectorCutoffGradientConstant S N Bv Bg ρ C *
          a * (S.L : ℝ) ^ S.toDomSeq.sc x * c *
          Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) * m) := by
  classical
  dsimp only
  intro hRn hInverse hRemainder
  let a := SequenceAverages.a0 S
  let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
  let F := vectorCubeGreen hM hR hme heM hD hG U
  let D := S.ef ⁻¹' ΩD
  let P : Op := piF1 hG D
  let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  let A := Asop S hG U
  let R := (P * WalkIdentities.RG A (A - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U) H F) * P
  let Rc : CLM := LinearMap.toContinuousLinearMap R
  let G₀ := WalkIdentities.G0 H F
  let z := x - unit _ κ
  have hShift (f : Forms) : ‖vectorDbw (a : ℂ) U κ f i x‖ ≤
      2 * ‖vectorDfw (a : ℂ) U κ f i z‖ := by
    rw [vectorDbw_apply, vectorDfw_apply, Dbw_eq_Dfw_a S, norm_neg]
    exact hlink κ z _
  obtain ⟨hSum, hF⟩ := vector_dirichlet_green_Dfw_weighted hG hM hR hme heM hD U hM3
    hBv hBg hρ hC hLip hKernel hτ hσ hσρ hστ hb hcR hsmall hsum hsumR p J hm hJ
    i κ z hRn hInverse hRemainder
  have hTerm (n : ℕ) : ‖vectorDbw (a : ℂ) U κ (G₀ ((Rc ^ n) J)) i x‖ ≤
      2 * ‖vectorDfw (a : ℂ) U κ (G₀ ((Rc ^ n) J)) i z‖ := hShift _
  refine ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hTerm (hSum.mul_left 2), ?_⟩
  have hRM₁ : 1 ≤ S.R * S.L ^ S.mM :=
    Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one S.one_le_R))
      (pow_ne_zero _ S.Lpos.ne'))
  have hsc := (S.sc_sub_le hRM₁ z κ).1
  have he : z + unit _ κ = x := sub_add_cancel _ _
  rw [he] at hsc
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hScale : (S.L : ℝ) ^ S.toDomSeq.sc z ≤ (S.L : ℝ) ^ S.toDomSeq.sc x * S.L := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ hL₁ hsc
  have hdist : S.dF (bc S.toDomSeq x) p.1 ≤ 5 + S.dF (bc S.toDomSeq z) p.1 := by
    have h₁ := dF_bc_le (S := S) x
    rw [S.dF_comm] at h₁
    have h₂ : S.dF x z ≤ 1 := (dF_nbr_le hRM x κ).2
    have h₃ := dF_bc_le (S := S) z
    have h₄ := S.dF_triangle (bc S.toDomSeq x) x p.1
    have h₅ := S.dF_triangle x z p.1
    have h₆ := S.dF_triangle z (bc S.toDomSeq z) p.1
    linarith only [h₁, h₂, h₃, h₄, h₅, h₆]
  have hEx : Real.exp (-(σ * S.dF (bc S.toDomSeq z) p.1)) ≤
      Real.exp (5 * σ) * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hdist hσ])
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans
    (hsum ⟨bc S.toDomSeq x, bc_mem_detB S x⟩)
  have hB : 0 ≤ vectorCutoffGradientConstant S N Bv Bg ρ C := by
    have hk : (0 : ℝ) ≤ max C 3 := le_max_of_le_right (by norm_num)
    unfold vectorCutoffGradientConstant
    positivity
  have ha : 0 ≤ a := (SequenceAverages.a0_pos S).le
  refine (hShift _).trans ((mul_le_mul_of_nonneg_left hF (by norm_num)).trans ?_)
  calc
    _ ≤ 2 * ((96 * vectorCutoffGradientConstant S N Bv Bg ρ C *
        a * ((S.L : ℝ) ^ S.toDomSeq.sc x * S.L) * c *
        (Real.exp (5 * σ) * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)))) * m) := by gcongr
    _ = _ := by ring

end WalkLocal
end CoreLean
