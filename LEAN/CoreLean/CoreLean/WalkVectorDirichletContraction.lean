import CoreLean.WalkVectorDirichletElliptic
import CoreLean.WalkVectorDirichletProjectionCommGlobal
import CoreLean.WalkVectorDirichletProjectionUniformForward
import CoreLean.WalkDirichletEllipticInputs

/-! Single-block bounds and contraction for the retained vector remainder. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox
  SmallPlaquettes SequenceOperators CompressedInverse BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

omit [NeZero N] in
/-- An order-zero vector block bound controls each component on a
single-block source. -/
theorem vector_BB_zero_single (S : SeqDom) (A : Module.End ℂ (Form1 N (SequenceAverages.N0 S)))
    (Yo Yi : Finset (Bp S)) {b δ m : ℝ} (hb : 0 ≤ b) (hm : 0 ≤ m)
    (hA : BB (aB S) (dB S) A (nrmB1 S) (nrmB1 S) Yo Yi b 0 δ)
    (p : Bp S) (J : Form1 N (SequenceAverages.N0 S)) (hJ : ∀ i x, ‖J i x‖ ≤ m)
    (hsrc : ∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0) (i : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    ‖A J i x‖ ≤ 4 * b * Real.exp (-(δ * S.dF (bc S.toDomSeq x) p.1)) * m := by
  classical
  let y : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  have hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 := mem_blk_bc S x
  have hnorm : ‖A J i x‖ ≤ nrmB1 S (A J) y :=
    (norm_le_nrmB (A J i) y hx).trans
      (Finset.single_le_sum (f := fun j => nrmB S (A J j) y)
        (fun _ _ => nrmB_nonneg _ _) (Finset.mem_univ i))
  have hJb (v : Bp S) : nrmB1 S J v ≤ 4 * m := by
    unfold nrmB1
    calc
      _ ≤ ∑ _i : Fin 4, m := Finset.sum_le_sum fun j _ =>
        nrmB_le_of (S := S) (v := J j) (y := v) hm (fun z _ => hJ j z)
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hzero (v : Bp S) (hv : v ≠ p) : nrmB1 S J v = 0 := by
    unfold nrmB1
    refine Finset.sum_eq_zero fun j _ =>
      le_antisymm (nrmB_le_of (S := S) (v := J j) (y := v) le_rfl (fun z hz => ?_)) (nrmB_nonneg _ _)
    have hbc := bc_of_mem_blk S.toDomSeq v.2 hz
    have he : bc S.toDomSeq z ≠ p.1 := fun e => hv (Subtype.ext (hbc.symm.trans e))
    rw [hsrc j z he, norm_zero]
  have hR : 0 ≤ 4 * b * Real.exp (-(δ * dB S y p)) * m := by positivity
  refine hnorm.trans ?_
  by_cases hy : y ∈ Yo
  swap
  · rw [(hA J y).1 hy]
    exact hR
  refine ((hA J y).2 hy).trans ?_
  simp only [zpow_zero, mul_one]
  by_cases hp : p ∈ Yi
  · rw [Finset.sum_eq_single_of_mem p hp]
    · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hJb p) (Real.exp_pos _).le) hb).trans_eq
        (by change _ = 4 * b * Real.exp (-(δ * dB S y p)) * m; ring)
    · intro v _ hv
      rw [hzero v hv, mul_zero]
  · have he : ∑ v ∈ Yi, Real.exp (-(δ * dB S y v)) * nrmB1 S J v = 0 :=
      Finset.sum_eq_zero fun v hv => by rw [hzero v (fun e => hp (e ▸ hv)), mul_zero]
    rw [he, mul_zero]
    exact hR

/-- The coefficient in the forward elliptic bound, with its conversion
to the distance between original determining blocks. -/
noncomputable def vectorEllipticConstant (S : SeqDom) (N : ℕ) (ω K ρ C1 C2 Bv Bg : ℝ) : ℝ :=
  let L := (S.L : ℝ)
  let k₁ := 776 * max C1 3 * L + 3
  let k₂ := (1000 * C2 + 6000000 * max C1 3 ^ 2) * L ^ 2
  let V := 2 * Real.sqrt N * Bv * Real.exp (2 * ρ)
  let G' := 2 * Real.sqrt N * Bg * Real.exp (2 * ρ)
  (160 * k₁ * L ^ 2 * G' + (10 * k₂ * L ^ 4 +
    504 * ((N : ℝ) * Real.sqrt N) * ω * k₁ * L ^ 3 +
    768 * N * K ^ 2 * k₁ * L ^ 4) * V) * Real.exp ((16 * L + 2) * ρ)

/-- The coefficient of the local projection commutator after composing
with the clipped Green kernel. -/
noncomputable def vectorProjectionCommutatorConstant (S : SeqDom) (N : ℕ)
    (b Bv C ρ γ c : ℝ) : ℝ :=
  16 * c * (S.L : ℝ) ^ 4 * Real.sqrt N * b * Bv *
    (776 * max C 3 * S.L + 3) * Real.exp (5 * (ρ + γ)) / γ

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {G : GaugeGroup N} (hG : G.LieInput)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms

set_option maxHeartbeats 4300000 in
-- Combine the three actual forward terms before projecting their sum.
/-- The projected forward factor has a single-block estimate with the
sum of the three uniform coefficients and one inverse block-size factor. -/
theorem projected_vector_dirichlet_factor_bound
    (U : Config N (SequenceAverages.N0 S)) (hGroup : ∀ i x, U i x ∈ G.complexified)
    (hM3 : 3 ≤ S.mM) (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM)
    (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (hFine : 1 < SequenceAverages.N0 S)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (J : Forms) (p : Bp S) {m : ℝ} (hm : 0 ≤ m) (hJ : ∀ i x, ‖J i x‖ ≤ m)
    (hsrc : ∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0)
    {bP bQ Bv Bg ω K ρ γ c C1 C2 : ℝ}
    (hbP : 0 ≤ bP) (hbQ : 0 ≤ bQ) (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hc : 0 ≤ c)
    (hω₀ : 0 ≤ ω) (hω : ω ≤ 1 / 2) (hK : 0 ≤ K)
    (hρ : 0 ≤ ρ) (hγ : 0 < γ) (hγρ : γ ≤ ρ / 2)
    (hγS : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ γ / 2)
    (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|)
    (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C2 * (|a| * |b|))
    (hlink : ∀ μ z (Z : Mat), ‖Ad (U μ z) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ z)⁻¹ Z‖ ≤ 2 * ‖Z‖) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := S.ef ⁻¹' ΩD
    let C := scalarCubeDir (S := S) hM hR hme heM hD q
    let H : Op := HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U q
    let P := vectorDirichletDP hG S U D
    let Q : Op := vectorDirichletDP hG T U C
    let M := (S.L : ℝ) ^ S.mM
    (18 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ)) →
    ρ ≤ 7 / 8 * dsf1 T N → ClippedVectorKernel T U F Bv Bg →
    2 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ ρ / 8 →
    (∀ y : Bp T, ∑ z : Bp T, Real.exp (-(ρ / 8 * dB T y z)) ≤ c) →
    BB (aB T) (dB T) Q (nrmB1 T) (nrmB1 T) Finset.univ Finset.univ
      ((SequenceAverages.a0 T ^ 2)⁻¹ * bQ) (-2) ρ →
    BB (aB S) (dB S) ((P - Q) * H * F * H : Op) (nrmB1 S) (nrmB1 S)
      Finset.univ Finset.univ (bP / M) 0 (ρ / 4) →
    (∀ μ x, S.ef x ∈ ΩD → S.ef (x + unit _ μ) ∈ ΩD → ∀ μ' ν' y, μ' < ν' → Contains μ' ν' y μ x →
      ‖((plaq U μ' ν' y : GLN) : Mat) - 1‖ ≤ ω * ((T.L : ℝ) ^ T.toDomSeq.sc x)⁻¹) →
    (∀ (F : Form1 N (SequenceAverages.N0 T)) (q : ℕ × Site (SequenceAverages.N0 T) × Fin 4),
      q ∈ QB T → ‖Qat T U F q‖ ≤ K * (((T.L : ℝ) ^ q.1) ^ 4)⁻¹ *
        ∑ b ∈ Bq T q.1 q.2.1 q.2.2, ‖F b.2 b.1‖) →
    ∀ i x, ‖(piF1 hG D * vectorDirichletFactor hM hR hme heM hD hG U q) J i x‖ ≤
      Real.sqrt N * (vectorEllipticConstant S N ω K ρ C1 C2 Bv Bg + 4 * bP +
        vectorProjectionCommutatorConstant S N bQ Bv C1 ρ γ c) / M *
      Real.exp (-(ρ / 4 * S.dF (bc S.toDomSeq x) p.1)) * m := by
  classical
  dsimp only
  intro hRMT hρv hkernel hε hsum hQ hP hcurv hQat i x
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let D := S.ef ⁻¹' ΩD
  let P := vectorDirichletDP hG S U D
  let Q : Op := vectorDirichletDP hG T U (scalarCubeDir (S := S) hM hR hme heM hD q)
  let H : Op := HL (hWDir S hM hR hD q)
  let F := vectorCubeGreen hM hR hme heM hD hG U q
  let V := F (H J)
  let A := Asop S hG U
  let M := (S.L : ℝ) ^ S.mM
  let bE := vectorEllipticConstant S N ω K ρ C1 C2 Bv Bg
  let bC := vectorProjectionCommutatorConstant S N bQ Bv C1 ρ γ c
  let E := Real.exp (-(ρ / 4 * S.dF (bc S.toDomSeq x) p.1))
  have hk : 0 ≤ max C1 (3 : ℝ) := le_max_of_le_right (by norm_num)
  have hbE : 0 ≤ bE := by dsimp only [bE, vectorEllipticConstant]; positivity
  have hbC : 0 ≤ bC := by dsimp only [bC, vectorProjectionCommutatorConstant]; positivity
  change ‖(bondsOf D i).indicator (fun z =>
    piProj hG (vectorDirichletFactor hM hR hme heM hD hG U q J i z)) x‖ ≤ _
  by_cases hx : x ∈ bondsOf D i
  swap
  · rw [Set.indicator_of_notMem hx, norm_zero]
    positivity
  rw [Set.indicator_of_mem hx]
  have hF := vector_factor_dirichlet hG hM hR hme heM hD U hGroup q hq J
  have hFactor : vectorDirichletFactor hM hR hme heM hD hG U q J =
      (H (A V) - A (H V)) + (P - Q) (H V) + (Q (H V) - H (Q V)) := hF
  have hE₀ := vector_dirichlet_elliptic_bound hG hM hR hme heM hD U
    (by omega : 2 ≤ S.mM) hM3 hML hRMS hn q hq hRMT hFine J i x p hx.1
    hBv hBg hm hJ hsrc hω₀ hω hK hρ hρv hkernel hC10 hC1 hC20 hC2 hlink (hcurv i x hx.1 hx.2) hQat
  have hE' : ‖(H (A V) - A (H V)) i x‖ ≤ bE / M * E * m := by
    have he : Real.exp (-(ρ * S.dF (bc S.toDomSeq x) p.1)) ≤ E := by
      apply Real.exp_le_exp.mpr
      have ht := mul_le_mul_of_nonneg_right (show ρ / 4 ≤ ρ by linarith)
        (S.dF_nonneg (bc S.toDomSeq x) p.1)
      exact neg_le_neg ht
    refine hE₀.trans ?_
    change _ ≤ bE / M * E * m
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
      (div_nonneg hbE (by positivity : 0 ≤ M))) hm
    refine le_trans ?_ h
    dsimp only [bE, vectorEllipticConstant, M]
    ring_nf
    exact le_rfl
  have hP' : ‖((P - Q) (H V)) i x‖ ≤ (4 * bP / M) * E * m := by
    have hp := vector_BB_zero_single S ((P - Q) * H * F * H) Finset.univ Finset.univ
      (div_nonneg hbP (by positivity : 0 ≤ M)) hm hP p J hJ hsrc i x
    refine hp.trans_eq ?_
    change 4 * (bP / M) * E * m = _
    ring
  have hC' : ‖(Q (H V) - H (Q V)) i x‖ ≤ bC / M * E * m :=
    vector_dirichlet_projection_commutator_global hG hM hR hme heM hD U hM3 q hq
      J p hm hJ hsrc hbQ hBv hBg hc hC10 hC1 hρ hγ hγρ hγS hρv hkernel hε hsum hQ i x
  refine (WalkGSeries.norm_piProj_le hG _).trans ?_
  rw [hFactor, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply]
  have h := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hE' hP')) hC')
  exact (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans_eq (by
    change Real.sqrt N * (bE / M * E * m + 4 * bP / M * E * m + bC / M * E * m) =
      Real.sqrt N * (bE + 4 * bP + bC) / M * E * m
    ring)

set_option maxHeartbeats 4200000 in
-- The size condition is applied after summing the retained cube factors.
/-- The uniform forward estimates yield contraction of the compressed
vector remainder and the Neumann inverse on the retained bonds. -/
theorem vector_dirichlet_contraction_and_series
    (U : Config N (SequenceAverages.N0 S)) (hGroup : ∀ i x, U i x ∈ G.complexified)
    (hM3 : 3 ≤ S.mM) (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM)
    (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (hFine : 1 < SequenceAverages.N0 S)
    {bP bQ Bv Bg ω K ρ γ c cR C1 C2 : ℝ}
    (hbP : 0 ≤ bP) (hbQ : 0 ≤ bQ) (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hc : 0 ≤ c) (hcR : 0 ≤ cR)
    (hω₀ : 0 ≤ ω) (hω : ω ≤ 1 / 2) (hK : 0 ≤ K)
    (hρ : 0 ≤ ρ) (hγ : 0 < γ) (hγρ : γ ≤ ρ / 2)
    (hγS : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ γ / 2)
    (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|)
    (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C2 * (|a| * |b|))
    (hlink : ∀ μ z (Z : Mat), ‖Ad (U μ z) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ z)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hsumR : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 4 * dB S y z)) ≤ cR)
    (hSize : 48 * (N : ℝ) *
      (vectorEllipticConstant S N ω K ρ C1 C2 Bv Bg + 4 * bP +
        vectorProjectionCommutatorConstant S N bQ Bv C1 ρ γ c) * cR < (S.L : ℝ) ^ S.mM)
    (hLocal : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := S.ef ⁻¹' ΩD
      let C := scalarCubeDir (S := S) hM hR hme heM hD q
      let H : Op := HL (hWDir S hM hR hD q)
      let F := vectorCubeGreen hM hR hme heM hD hG U q
      let P := vectorDirichletDP hG S U D
      let Q : Op := vectorDirichletDP hG T U C
      let M := (S.L : ℝ) ^ S.mM
      18 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) ∧
      IsUnit (ckern (piF1 hG C) (vectorCubeOp hM hR hme heM hD hG U q)) ∧
      ρ ≤ 7 / 8 * dsf1 T N ∧ ClippedVectorKernel T U F Bv Bg ∧
      2 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ ρ / 8 ∧
      (∀ y : Bp T, ∑ z : Bp T, Real.exp (-(ρ / 8 * dB T y z)) ≤ c) ∧
      BB (aB T) (dB T) Q (nrmB1 T) (nrmB1 T) Finset.univ Finset.univ
        ((SequenceAverages.a0 T ^ 2)⁻¹ * bQ) (-2) ρ ∧
      BB (aB S) (dB S) ((P - Q) * H * F * H : Op) (nrmB1 S) (nrmB1 S)
        Finset.univ Finset.univ (bP / M) 0 (ρ / 4) ∧
      (∀ μ x, S.ef x ∈ ΩD → S.ef (x + unit _ μ) ∈ ΩD → ∀ μ' ν' y, μ' < ν' → Contains μ' ν' y μ x →
        ‖((plaq U μ' ν' y : GLN) : Mat) - 1‖ ≤ ω * ((T.L : ℝ) ^ T.toDomSeq.sc x)⁻¹) ∧
      (∀ (F : Form1 N (SequenceAverages.N0 T)) (q : ℕ × Site (SequenceAverages.N0 T) × Fin 4),
        q ∈ QB T → ‖Qat T U F q‖ ≤ K * (((T.L : ℝ) ^ q.1) ^ 4)⁻¹ *
          ∑ b ∈ Bq T q.1 q.2.1 q.2.2, ‖F b.2 b.1‖)) :
    let D := S.ef ⁻¹' ΩD
    let P : Op := piF1 hG D
    let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
    let A := Asop S hG U
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let Gq := vectorCubeGreen hM hR hme heM hD hG U
    let Pq := vectorCubeProjectionPart hM hR hme heM hD hG U
    let R := (P * WalkIdentities.RG A (A - Δ) Pq H Gq) * P
    ‖LinearMap.toContinuousLinearMap R‖ < 1 ∧ IsUnit (ckern P Δ) ∧ cinv P Δ =
      WalkIdentities.G0 H Gq *
        ((∑' n : ℕ, LinearMap.toContinuousLinearMap R ^ n : Forms →L[ℂ] Forms) : Op) := by
  classical
  dsimp only
  let B := vectorEllipticConstant S N ω K ρ C1 C2 Bv Bg + 4 * bP +
    vectorProjectionCommutatorConstant S N bQ Bv C1 ρ γ c
  let b := Real.sqrt N * B / (S.L : ℝ) ^ S.mM
  have hk : 0 ≤ max C1 (3 : ℝ) := le_max_of_le_right (by norm_num)
  have hb : 0 ≤ b := by dsimp only [b, B, vectorEllipticConstant, vectorProjectionCommutatorConstant]; positivity
  have hsmall : 48 * b * cR * Real.sqrt N < 1 := by
    have he : 48 * b * cR * Real.sqrt N = 48 * (Real.sqrt N * Real.sqrt N) * B * cR / (S.L : ℝ) ^ S.mM := by
      dsimp only [b]
      ring
    have hL₀ : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
    rw [he, Real.mul_self_sqrt (Nat.cast_nonneg N), div_lt_one (pow_pos hL₀ _)]
    exact hSize
  have hf : ∀ q (p : Bp S) (J : Forms) (m : ℝ), (∀ i x, ‖J i x‖ ≤ m) →
      (∀ i x, (⟨bc S.toDomSeq x, bc_mem_detB S x⟩ : Bp S) ≠ p → J i x = 0) →
      ∀ i x, ‖(piF1 hG (S.ef ⁻¹' ΩD) * vectorDirichletFactor hM hR hme heM hD hG U q) J i x‖ ≤
        b * Real.exp (-(ρ / 4 * S.dF (bc S.toDomSeq x) p.1)) * m := by
    intro q p J m hJ hs i x
    by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
    · obtain ⟨hRMT, -, hρv, hkernel, hε, hsum, hQ, hP, hcurv, hQat⟩ := hLocal q hq
      exact projected_vector_dirichlet_factor_bound hM hR hme heM hD hG U hGroup hM3 hML
        hRMS hn hFine q hq J p ((norm_nonneg _).trans (hJ i x)) hJ
        (fun j z hz => hs j z (fun e => hz (congrArg Subtype.val e)))
        hbP hbQ hBv hBg hc hω₀ hω hK hρ hγ hγρ hγS hC10 hC1 hC20 hC2 hlink
        hRMT hρv hkernel hε hsum hQ hP hcurv hQat i x
    · have hzero : HL (hWDir S hM hR hD q) J = 0 := by
        funext j z
        change (hWDir S hM hR hD q z : ℂ) • J j z = 0
        simp [hWDir, Domains.hpu, hq]
      have hf : vectorDirichletFactor hM hR hme heM hD hG U q J = 0 := by
        simp only [vectorDirichletFactor, mul_apply_eq_comp, hzero, map_zero]
      rw [mul_apply_eq_comp, hf, map_zero, Pi.zero_apply, Pi.zero_apply, norm_zero]
      exact mul_nonneg (mul_nonneg hb (Real.exp_pos _).le) ((norm_nonneg _).trans (hJ i x))
  have hc₀ := vector_remainder_compressed_norm_lt_one hM hR hme heM hD hG U hM3 hb hcR hsumR hf hsmall
  have hRM₂ (q) (hq : (toDomainsDirichlet S hM hR hD).InD q) :
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    dsimp only
    have h := (hLocal q hq).1
    have hL : (0 : ℝ) ≤ S.L := by positivity
    change 18 * (S.L : ℝ) ≤ _ at h
    linarith
  have hu (q) (hq : (toDomainsDirichlet S hM hR hD).InD q) :
      IsUnit (ckern (piF1 hG (scalarCubeDir hM hR hme heM hD q))
        (vectorCubeOp hM hR hme heM hD hG U q)) := (hLocal q hq).2.1
  exact ⟨hc₀, vector_series_cubes hM hR hme heM hD hG U (by omega) hRMS hn hRM₂ hu hc₀⟩

/-- A scale-adjusted curvature estimate in the global frame also
bounds the plaquettes read by a retained forward factor. -/
theorem vector_dirichlet_curvature_for_cube (G : GaugeGroup N)
    (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hqWide : WideDom S (S.ef ⁻¹' ΩD)) {X : Forms} {α : ℝ}
    (hX : RegFieldOn S (S.ef ⁻¹' ΩD) X α) (hα : 0 ≤ α) (hα' : α ≤ 1 / 512)
    (U : Config N (SequenceAverages.N0 S)) (g : Fine → GLN)
    (hg : ∀ z, (g z : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hAgree : ∀ μ z, z ∈ nearD S (S.ef ⁻¹' ΩD) → U μ z = (cfgX X).gauge g μ z)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    ∀ μ x, S.ef x ∈ ΩD → S.ef (x + unit _ μ) ∈ ΩD →
      ∀ μ' ν' y, μ' < ν' → Contains μ' ν' y μ x →
        ‖((plaq U μ' ν' y : GLN) : Mat) - 1‖ ≤
          (10 * α * S.L) * ((T.L : ℝ) ^ T.toDomSeq.sc x)⁻¹ := by
  dsimp only
  intro μ x hx hx' μ' ν' y _ hContains
  have hcurv := dirichlet_plaquette_curvature_bound S G hRMS hqWide hX hα hα' U g hg hAgree hx hx' hContains
  have hsc := sc_cube_le hM hR (inD_of_inDdir S hM hR hD hq) hme heM x
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hp := pow_le_pow_right₀ hL hsc
  have hS : (0 : ℝ) < S.L := zero_lt_one.trans_le hL
  exact hcurv.trans (mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hS _) hp) (by positivity))

/-- The block-size threshold for the vector contraction can be chosen
at fixed lattice ratio and fixed analytic coefficients. -/
theorem exists_vector_dirichlet_contraction_size (L N : ℕ) (hL : 3 ≤ L)
    (bP bQ Bv Bg ω K ρ γ c cR C1 C2 : ℝ) :
    ∃ m₀ : ℕ, 3 ≤ m₀ ∧ ∀ (S : SeqDom), S.L = L → m₀ ≤ S.mM →
      48 * (N : ℝ) *
        (vectorEllipticConstant S N ω K ρ C1 C2 Bv Bg + 4 * bP +
          vectorProjectionCommutatorConstant S N bQ Bv C1 ρ γ c) * cR < (S.L : ℝ) ^ S.mM := by
  by_cases h : ∃ S₀ : SeqDom, S₀.L = L
  swap
  · exact ⟨3, le_rfl, fun S hS => (h ⟨S, hS⟩).elim⟩
  obtain ⟨S₀, hS₀⟩ := h
  let C := 48 * (N : ℝ) *
    (vectorEllipticConstant S₀ N ω K ρ C1 C2 Bv Bg + 4 * bP +
      vectorProjectionCommutatorConstant S₀ N bQ Bv C1 ρ γ c) * cR
  have hL₁ : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hL₁
  refine ⟨max 3 n, le_max_left _ _, fun S hS hm => ?_⟩
  have hEq : S.L = S₀.L := hS.trans hS₀.symm
  have hd : 48 * (N : ℝ) *
      (vectorEllipticConstant S N ω K ρ C1 C2 Bv Bg + 4 * bP +
        vectorProjectionCommutatorConstant S N bQ Bv C1 ρ γ c) * cR = C := by
    simp only [C, vectorEllipticConstant, vectorProjectionCommutatorConstant, hEq]
  rw [hd, hS]
  exact hn.trans_le (pow_le_pow_right₀ hL₁.le ((le_max_right _ _).trans hm))

end WalkLocal
end CoreLean
