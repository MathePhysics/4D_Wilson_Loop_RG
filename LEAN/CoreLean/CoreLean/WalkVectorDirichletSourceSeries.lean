module

public import CoreLean.WalkVectorDirichletSourceFirst
public import CoreLean.WalkVectorDirichletScaledWeight
public import CoreLean.WalkVectorDirichletSeriesLeft
public import CoreLean.NeumannSeries

@[expose] public section

/-! A source difference in the retained vector Neumann inverse. -/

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

-- The transposed remainder preserves the scale and weight of the differentiated first approximation.
/-- The retained vector inverse applied to a backward source
difference. The left series is absolutely summable in the weighted
supremum norm with one physical output block spacing. -/
theorem vector_dirichlet_green_source_Dbw (U : Config N (SequenceAverages.N0 S))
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
    (hlink : ∀ κ z (Z : Mat), ‖Ad (U κ z)⁻¹ Z‖ ≤ 2 * ‖Z‖)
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
    let Jd := vectorDbw (SequenceAverages.a0 S : ℂ) U κ J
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
    ∀ i x, ‖cinv P Δ Jd i x‖ ≤ 96 * vectorCutoffSourceConstant S N Bv ρ σ C * c *
      m * vectorBlockSpacing S x * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) := by
  classical
  dsimp only
  intro hG' hBlock hInv hCube hRemainder
  let D := S.ef ⁻¹' ΩD
  let P : Op := piF1 hG D
  let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  let Rt : Op := ∑ q, P * vectorDirichletFactorT hG hM hR hme heM hD U q * P
  let Rc := LinearMap.toContinuousLinearMap Rt
  let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
  let F := vectorCubeGreen hM hR hme heM hD hG U
  let G₀ := WalkIdentities.G0 H F
  let Jd := vectorDbw (SequenceAverages.a0 S : ℂ) U κ J
  let f₀ := G₀ Jd
  let r := b * (S.L : ℝ) * cR
  let B := 48 * vectorCutoffSourceConstant S N Bv ρ σ C * c * m
  let t (x : Fine) := σ * S.dF (bc S.toDomSeq x) p.1
  let w (x : Fine) := Real.exp (t x) / vectorBlockSpacing S x
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have hr' : r < 1 := hsmall.trans_lt (by norm_num)
  have hε : 0 ≤ Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast S.Lpos : (1 : ℝ) ≤ S.L)) (by positivity)
  have hτ : 0 ≤ τ := by linarith
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hNorm : ‖Rc‖ ≤ b * cR := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hb hcR) fun f => ?_
    have hf : 0 ≤ b * cR * ‖f‖ := by positivity
    apply (pi_norm_le_iff_of_nonneg hf).2
    intro i
    apply (pi_norm_le_iff_of_nonneg hf).2
    intro x
    have hF (j : Fin 4) (z : Fine) :
        ‖f j z‖ ≤ ‖f‖ * Real.exp (-(0 * S.dF (bc S.toDomSeq z) p.1)) := by
      simpa only [zero_mul, neg_zero, Real.exp_zero, mul_one] using
        (norm_le_pi_norm (f j) z).trans (norm_le_pi_norm f j)
    have h := vector_operator_weighted_profile S Rt hb hτ (σ := 0) le_rfl (by linarith) hsumR hRemainder
      p f (norm_nonneg _) hF i x
    change ‖Rt f i x‖ ≤ _
    simpa only [zero_mul, neg_zero, Real.exp_zero, mul_one] using h
  have hBound : b * cR ≤ r := by
    dsimp only [r]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hb hL) hcR
  have hRn : ‖Rc‖ < 1 := (hNorm.trans hBound).trans_lt hr'
  have hInverse := vector_dirichlet_series_left hG hM hR hme heM hD U hGroup
    (by omega : 2 ≤ S.mM) hRMS hn hRMT hG' hBlock hInv hCube hRn
  have hB : 0 ≤ B := by
    have hk : (0 : ℝ) ≤ max C 3 := le_max_of_le_right (by norm_num)
    dsimp only [B, vectorCutoffSourceConstant]
    positivity
  have hf₀ (i x) : ‖f₀ i x‖ ≤ B * vectorBlockSpacing S x * Real.exp (-(t x)) := by
    have h := vector_dirichlet_first_approx_source_Dbw hG hM hR hme heM hD U hRMS hM3
      hBv hBg hρ hσ hσρ hC hc hLip hlink hKernel p J hm hJ i κ x
    exact h.trans_eq (by dsimp only [B, vectorBlockSpacing, t]; ring)
  have hpow (n : ℕ) (i : Fin 4) (x : Fine) :
      ‖(Rc ^ n) f₀ i x‖ ≤ (r ^ n * B) * vectorBlockSpacing S x * Real.exp (-(t x)) := by
    induction n generalizing i x with
    | zero => simpa only [pow_zero, one_mul, one_apply_eq_self] using hf₀ i x
    | succ n ih =>
      have h := vector_operator_scaled_profile S Rt 1 hb hσ
        (by simpa only [Nat.cast_one, one_mul] using hστ) hsumR hRemainder
        p ((Rc ^ n) f₀) (mul_nonneg (pow_nonneg hr _) hB) (by simpa only [pow_one, t] using ih) i x
      rw [pow_succ', mul_apply_eq_comp]
      refine h.trans_eq ?_
      simp only [pow_one, t]
      change r * (r ^ n * B) * vectorBlockSpacing S x * Real.exp (-(t x)) = _
      ring
  let term (n : ℕ) : Forms := fun i x => (w x : ℂ) • ((Rc ^ n) f₀) i x
  have hterm (n : ℕ) : ‖term n‖ ≤ B * r ^ n := by
    have hn := mul_nonneg hB (pow_nonneg hr n)
    apply (pi_norm_le_iff_of_nonneg hn).2
    intro i
    apply (pi_norm_le_iff_of_nonneg hn).2
    intro x
    have ha := vectorBlockSpacing_pos S x
    have hw : 0 ≤ w x := div_nonneg (Real.exp_pos _).le ha.le
    change ‖(w x : ℂ) • ((Rc ^ n) f₀) i x‖ ≤ _
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hw]
    refine (mul_le_mul_of_nonneg_left (hpow n i x) hw).trans_eq ?_
    dsimp only [w]
    have he : Real.exp (t x) * Real.exp (-(t x)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc
      _ = (Real.exp (t x) * Real.exp (-(t x))) * (B * r ^ n) := by field_simp [ha.ne']
      _ = _ := by rw [he, one_mul]
  have hgeom := summable_geometric_of_lt_one hr hr'
  refine ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (hgeom.mul_left B), ?_⟩
  intro i x
  let Bx := B * vectorBlockSpacing S x * Real.exp (-(t x))
  have hterms (n : ℕ) : ‖(Rc ^ n) f₀ i x‖ ≤ Bx * r ^ n :=
    (hpow n i x).trans_eq (by dsimp only [Bx]; ring)
  have hbound := hgeom.mul_left Bx
  have hnorm := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterms hbound
  let Ev : CLM →L[ℂ] Mat :=
    (ContinuousLinearMap.proj x).comp
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.apply ℂ Forms f₀))
  have hvalue : cinv P Δ Jd i x = ∑' n, (Rc ^ n) f₀ i x := by
    rw [hInverse]
    change Ev (∑' n, Rc ^ n) = ∑' n, Ev (Rc ^ n)
    exact (NeumannSeries.hasSum_map hRn Ev).tsum_eq.symm
  change ‖cinv P Δ Jd i x‖ ≤ _
  rw [hvalue]
  have hBx : 0 ≤ Bx := mul_nonneg (mul_nonneg hB (vectorBlockSpacing_pos S x).le) (Real.exp_pos _).le
  calc
    _ ≤ ∑' n, ‖(Rc ^ n) f₀ i x‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n, Bx * r ^ n := Summable.tsum_le_tsum hterms hnorm hbound
    _ = Bx * (1 - r)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr hr']
    _ ≤ Bx * 2 := mul_le_mul_of_nonneg_left
      ((inv_le_comm₀ (by linarith : 0 < 1 - r) (by norm_num : (0 : ℝ) < 2)).2 (by linarith [hsmall])) hBx
    _ = _ := by dsimp only [Bx, B, t]; ring

end WalkLocal
end CoreLean
