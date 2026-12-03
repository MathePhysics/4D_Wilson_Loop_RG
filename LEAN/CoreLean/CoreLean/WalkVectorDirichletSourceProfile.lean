import CoreLean.WalkClippedVectorProfiles
import CoreLean.WalkVecDiv
import CoreLean.WalkVectorDirichletCutoff
import CoreLean.WalkVectorDirichletFactors

/-! Bounds for divergence sources of a clipped vector Green operator. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option maxHeartbeats 1800000 in
-- The application of the clipped kernel uses both Hilbert–Schmidt bounds.
/-- Physical site bounds for a clipped Green operator applied to a
covariant divergence of a source supported in one determining block. -/
theorem clipped_vector_divergence_site_profile (T : SeqDom) (U : Config N (SequenceAverages.N0 T))
    (F : Module.End ℂ (Form1 N (SequenceAverages.N0 T)))
    {Bv Bg ρ : ℝ} (hBv : 0 ≤ Bv) (hρ : 0 ≤ ρ)
    (hρ' : ρ ≤ 7 / 8 * dsf1 T N) (hK : ClippedVectorKernel T U F Bv Bg)
    (y₀ : Bp T) (K : Fin 4 → Form1 N (SequenceAverages.N0 T)) {m : ℝ}
    (hm : 0 ≤ m) (hKm : ∀ ν k x, ‖K ν k x‖ ≤ m)
    (hsupp : ∀ ν k x, bc T.toDomSeq x ≠ y₀.1 → K ν k x = 0) :
    ∀ k z, ‖F (DsUc U K) k z‖ ≤ SequenceAverages.a0 T ^ 2 *
      (T.L : ℝ) ^ T.toDomSeq.sc z * (2 * Real.sqrt N * Bv * m * Real.exp (2 * ρ)) *
        Real.exp (-(ρ * T.dF z y₀.1)) := by
  classical
  let a := SequenceAverages.a0 T
  have hsrc (ν : Fin 4) (k : Fin 4) (x : Site (SequenceAverages.N0 T))
      (hx : (T.L : ℝ) ^ T.toDomSeq.sc y₀.1 ≤ (Blocks.dinf x y₀.1 : ℝ)) : K ν k x = 0 := by
    apply hsupp ν k x
    intro he
    have h := mem_blk_bc T x
    rw [he] at h
    exact (not_le_of_gt (dinf_lt_of_blk T h)) hx
  have hnsq (ν : Fin 4) (x : Site (SequenceAverages.N0 T)) :
      nsq (fun k => K ν k x) ≤ (2 * m) ^ 2 := by
    unfold nsq
    calc
      _ ≤ ∑ k : Fin 4, m ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h := (hs_le_opNorm (NeZero.pos N) (K ν k x)).trans (hKm ν k x)
        rw [← Real.sq_sqrt (hs2_nonneg (K ν k x))]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hExp (z : Site (SequenceAverages.N0 T)) :
      Real.exp (-(7 / 8 * dsf1 T N * T.dF (bc T.toDomSeq z) y₀.1)) ≤
        Real.exp (2 * ρ) * Real.exp (-(ρ * T.dF z y₀.1)) := by
    refine (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right hρ' (T.dF_nonneg _ _)))).trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hd := (T.dF_triangle z (bc T.toDomSeq z) y₀.1).trans
      (add_le_add (dF_bc_le T z) le_rfl)
    linarith only [mul_le_mul_of_nonneg_left hd hρ]
  intro k z
  have hv := hK.values (bc_mem_detB T z) y₀.2 (mem_blk_bc T z) (J := 0) (K := K)
    (F := 0) le_rfl (by positivity : 0 ≤ 2 * m) (fun _ _ _ => rfl) hsrc
    (by intro x; simp [nsq, hs2, ntr]) hnsq
  rw [zero_add, mul_zero, zero_add, sc_bc] at hv
  refine (opNorm_le_sqrt_mul_hs _).trans
    ((mul_le_mul_of_nonneg_left ((hs_le_sqrt_nsq (fun i => F (DsUc U K) i z) k).trans hv)
      (Real.sqrt_nonneg _)).trans ?_)
  calc
    _ ≤ Real.sqrt N * (a ^ 2 * (Bv * (Real.exp (2 * ρ) * Real.exp (-(ρ * T.dF z y₀.1))) *
        ((T.L : ℝ) ^ T.toDomSeq.sc z * (2 * m)))) := by
      gcongr
      exact hExp z
    _ = _ := by dsimp only [a]; ring

/-- A physical backward difference on the source costs one inverse
spacing. The Green estimate for a divergence supplies the remaining
factor of the physical block spacing. -/
theorem clipped_vector_backward_source_profile (T : SeqDom)
    (U : Config N (SequenceAverages.N0 T)) (F : Module.End ℂ (Form1 N (SequenceAverages.N0 T)))
    {Bv Bg ρ : ℝ} (hBv : 0 ≤ Bv) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 7 / 8 * dsf1 T N)
    (hK : ClippedVectorKernel T U F Bv Bg) (y₀ : Bp T) (ν : Fin 4)
    (J : Form1 N (SequenceAverages.N0 T)) {m : ℝ}
    (hm : 0 ≤ m) (hJ : ∀ i x, ‖J i x‖ ≤ m)
    (hsupp : ∀ i x, bc T.toDomSeq x ≠ y₀.1 → J i x = 0) :
    let a := SequenceAverages.a0 T
    ∀ k z, ‖F (fun i => Dbw (a : ℂ) U ν (J i)) k z‖ ≤
      a * (T.L : ℝ) ^ T.toDomSeq.sc z * (2 * Real.sqrt N * Bv * m * Real.exp (2 * ρ)) *
        Real.exp (-(ρ * T.dF z y₀.1)) := by
  classical
  dsimp only
  let a := SequenceAverages.a0 T
  let K : Fin 4 → Form1 N (SequenceAverages.N0 T) := Pi.single ν J
  have ha : 0 < a := SequenceAverages.a0_pos T
  have hKm (μ i x) : ‖K μ i x‖ ≤ m := by
    by_cases h : μ = ν
    · subst μ
      simpa [K] using hJ i x
    · simpa [K, Pi.single_eq_of_ne h] using hm
  have hKs (μ i x) (hx : bc T.toDomSeq x ≠ y₀.1) : K μ i x = 0 := by
    by_cases h : μ = ν
    · subst μ
      simpa [K] using hsupp i x hx
    · simp [K, Pi.single_eq_of_ne h]
  have hD : (fun i => Dbw (a : ℂ) U ν (J i)) = (a : ℂ)⁻¹ • DsUc U K := by
    funext i x
    rw [Dbw_scale]
    simp only [Pi.smul_apply, DsUc]
    congr 1
    rw [Finset.sum_eq_single ν]
    · simp [K]
    · intro μ _ hμ
      simp [K, Pi.single_eq_of_ne hμ, Dbw, Ad]
    · simp
  intro k z
  rw [hD, map_smul, Pi.smul_apply, Pi.smul_apply, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg ha.le]
  have hv := clipped_vector_divergence_site_profile T U F hBv hρ hρ' hK y₀ K hm hKm hKs k z
  refine (mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr ha.le)).trans_eq ?_
  dsimp only [a]
  field_simp [ha.ne']

/-- Sum the physical source-difference estimate over the blocks met by a
coefficient. The support is checked before taking the backward difference. -/
theorem clipped_vector_backward_source_blocks (T : SeqDom)
    (U : Config N (SequenceAverages.N0 T)) (F : Module.End ℂ (Form1 N (SequenceAverages.N0 T)))
    {Bv Bg ρ : ℝ} (hBv : 0 ≤ Bv) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 7 / 8 * dsf1 T N)
    (hK : ClippedVectorKernel T U F Bv Bg) (s : Finset (Bp T)) (ν : Fin 4)
    (J : Form1 N (SequenceAverages.N0 T)) (m : Bp T → ℝ)
    (hm : ∀ y ∈ s, 0 ≤ m y)
    (hJ : ∀ i x, ‖J i x‖ ≤ m ⟨bc T.toDomSeq x, bc_mem_detB T x⟩)
    (hsupp : ∀ i x, (⟨bc T.toDomSeq x, bc_mem_detB T x⟩ : Bp T) ∉ s → J i x = 0) :
    let a := SequenceAverages.a0 T
    ∀ k z, ‖F (fun i => Dbw (a : ℂ) U ν (J i)) k z‖ ≤
      (a * (T.L : ℝ) ^ T.toDomSeq.sc z * (2 * Real.sqrt N * Bv * Real.exp (2 * ρ))) *
        ∑ y ∈ s, Real.exp (-(ρ * T.dF z y.1)) * m y := by
  classical
  dsimp only
  let a := SequenceAverages.a0 T
  let bl (x : Site (SequenceAverages.N0 T)) : Bp T := ⟨bc T.toDomSeq x, bc_mem_detB T x⟩
  let Jb (y : Bp T) : Form1 N (SequenceAverages.N0 T) := fun i x =>
    if bl x = y then J i x else 0
  let D : Module.End ℂ (Form1 N (SequenceAverages.N0 T)) :=
    LinearMap.pi fun i => ((a : ℂ)⁻¹ • WalkLocal.DbwL T U ν).comp (LinearMap.proj i)
  have hD (A : Form1 N (SequenceAverages.N0 T)) : D A = fun i => Dbw (a : ℂ) U ν (A i) := by
    funext i x
    rw [Dbw_scale]
    change (a : ℂ)⁻¹ • WalkLocal.DbwL T U ν (A i) x = (a : ℂ)⁻¹ • Dbw 1 U ν (A i) x
    rw [WalkLocal.DbwL_apply]
  have hsum : ∑ y ∈ s, Jb y = J := by
    funext i x
    simp only [Finset.sum_apply, Jb]
    by_cases hx : bl x ∈ s
    · rw [Finset.sum_eq_single_of_mem (bl x) hx]
      · simp
      · intro y _ hy
        simp [Ne.symm hy]
    · rw [hsupp i x hx]
      simp
  intro k z
  rw [← hD J, ← hsum, map_sum, map_sum, Finset.sum_apply, Finset.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  have hJb (i x) : ‖Jb y i x‖ ≤ m y := by
    dsimp only [Jb]
    split_ifs with h
    · simpa only [← h] using hJ i x
    · rw [norm_zero]
      exact hm y hy
  rw [hD]
  refine (clipped_vector_backward_source_profile T U F hBv hρ hρ' hK y ν
    (Jb y) (hm y hy) hJb ?_ k z).trans_eq (by ring)
  intro i x hx
  exact ite_eq_right fun h => hx (congrArg Subtype.val h)

/-- Interchange a forward source difference with a backward difference
of the transported coefficient. The block set covers the shifted
coefficient, including when the original block is a single site. -/
theorem clipped_vector_forward_source_blocks (T : SeqDom)
    (U : Config N (SequenceAverages.N0 T)) (F : Module.End ℂ (Form1 N (SequenceAverages.N0 T)))
    {Bv Bg ρ : ℝ} (hBv : 0 ≤ Bv) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 7 / 8 * dsf1 T N)
    (hK : ClippedVectorKernel T U F Bv Bg) (s : Finset (Bp T)) (ν : Fin 4)
    (J : Form1 N (SequenceAverages.N0 T)) (m : Bp T → ℝ)
    (hm : ∀ y ∈ s, 0 ≤ m y)
    (hJ : ∀ i x, ‖Ad (U ν x) (J i (x + unit _ ν))‖ ≤ m ⟨bc T.toDomSeq x, bc_mem_detB T x⟩)
    (hsupp : ∀ i x, (⟨bc T.toDomSeq x, bc_mem_detB T x⟩ : Bp T) ∉ s →
      J i (x + unit _ ν) = 0) :
    let a := SequenceAverages.a0 T
    ∀ k z, ‖F (fun i => Dfw (a : ℂ) U ν (J i)) k z‖ ≤
      (a * (T.L : ℝ) ^ T.toDomSeq.sc z * (2 * Real.sqrt N * Bv * Real.exp (2 * ρ))) *
        ∑ y ∈ s, Real.exp (-(ρ * T.dF z y.1)) * m y := by
  dsimp only
  let a := SequenceAverages.a0 T
  let J' : Form1 N (SequenceAverages.N0 T) := fun i x => -Ad (U ν x) (J i (x + unit _ ν))
  have he (i : Fin 4) : Dfw (a : ℂ) U ν (J i) = Dbw (a : ℂ) U ν (J' i) := by
    rw [Dfw_scale, Dbw_scale, Dfw_eq_Dbw T]
  intro k z
  rw [show (fun i => Dfw (a : ℂ) U ν (J i)) = (fun i => Dbw (a : ℂ) U ν (J' i)) from funext he]
  exact clipped_vector_backward_source_blocks T U F hBv hρ hρ' hK s ν J' m hm
    (fun i x => (norm_neg _).trans_le (hJ i x))
    (fun i x hx => by simp [J', hsupp i x hx, Ad]) k z

open WalkCommutators in
omit [NeZero N] in
/-- In the divergence part, the mixed contributions of the Hessian
and gradient–divergence cancel. Only the componentwise Laplacian
contributes source derivatives. -/
private theorem vector_elliptic_divergence_cancel (T : SeqDom)
    (U : Config N (SequenceAverages.N0 T)) (a : ℂ) (h : Site (SequenceAverages.N0 T) → ℂ)
    (J : Form1 N (SequenceAverages.N0 T)) (i : Fin 4) (x : Site (SequenceAverages.N0 T)) :
    (∑ ν, if ν ≠ i then divPart a (sBw U ν) (sFw U ν) h (J i) x -
        divPart a (sBw U ν) (sFw U i) h (J ν) x else 0) +
      ∑ ν, divPart a (sFw U i) (sBw U ν) h (J ν) x =
    ∑ ν, divPart a (sBw U ν) (sFw U ν) h (J i) x := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have he : divPart a (sFw U i) (sBw U ν) h (J ν) x =
      divPart a (sBw U ν) (sFw U i) h (J ν) x := by
    simp only [divPart, Pi.sub_apply, Pi.neg_apply]
    abel
  by_cases hν : ν = i
  · subst ν
    simp [he]
  · simp [hν, he]

open WalkCommutators in
/-- The physical elliptic commutator written as differences of cutoff
coefficients plus the terms with no derivative on the input form. -/
theorem vector_elliptic_commutator_divergence (T : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 T)) (h : Site (SequenceAverages.N0 T) → ℝ)
    (J : Form1 N (SequenceAverages.N0 T)) (i : Fin 4) (x : Site (SequenceAverages.N0 T)) :
    let a := ((SequenceAverages.a0 T : ℝ) : ℂ)
    let f (z : Site (SequenceAverages.N0 T)) : ℂ := h z
    let B := SequenceAverages.constraintOp T (fun _ => True) (fun W => LogM (W : Mat)) U 1
    let K := HL h (Asop T hG U J) - Asop T hG U (HL h J)
    K i x =
      (∑ ν, divPart a (sBw U ν) (sFw U ν) f (J i) x) +
      (((∑ ν, if ν ≠ i then restPart a (sBw U ν) (sFw U ν) f (J i) x -
          restPart a (sBw U ν) (sFw U i) f (J ν) x else 0) +
        ∑ ν, restPart a (sFw U i) (sBw U ν) f (J ν) x) +
        (f x • hessOp' a hG U J i x - hessOp' a hG U (HL h J) i x) +
        (f x • B J i x - B (HL h J) i x)) := by
  classical
  have he := Kvec_div ((SequenceAverages.a0 T : ℝ) : ℂ) hG U
    (SequenceAverages.constraintOp T (fun _ => True) (fun W => LogM (W : Mat)) U 1)
    (fun z => (h z : ℂ)) J i x
  rw [vector_elliptic_divergence_cancel T U] at he
  exact he

open WalkCommutators in
omit [NeZero N] in
/-- The two signed differences combine into one backward difference
of the cutoff slope times the original and transported source. -/
theorem vector_laplacian_divpart_as_backward (T : SeqDom)
    (U : Config N (SequenceAverages.N0 T)) (a : ℂ) (ν : Fin 4)
    (h : Site (SequenceAverages.N0 T) → ℂ) (u : Form0 N (SequenceAverages.N0 T)) :
    divPart a (sBw U ν) (sFw U ν) h u =
      Dbw a U ν (fun z =>
        -(WalkCommutators.dfw a ν h z) • (u z + Ad (U ν z) (u (z + unit _ ν)))) := by
  simp only [divPart, Dbw_eq]
  rw [← Dbw_Tfw, ← Shift.D_sub, Shift.T_mulF, Tfw_Tbw]
  congr 1
  funext z
  simp only [Pi.sub_apply, mulF, shF, sFw, sBw, WalkCommutators.dfw, WalkCommutators.dF,
    add_sub_cancel_right, Shift.T, smul_add]
  have he : a⁻¹ * (h z - h (z + unit _ ν)) = -(a⁻¹ * (h (z + unit _ ν) - h z)) := by ring
  rw [he, neg_smul, neg_smul]
  abel

set_option maxHeartbeats 1800000 in
-- Each term uses the Green bound for a source supported in a union of blocks.
open WalkCommutators in
/-- The divergence part of the vector elliptic commutator gains a
physical block spacing from the Green operator. The source block set
covers the source and its one-step translates. -/
theorem clipped_vector_elliptic_divergence_bound (T : SeqDom)
    (U : Config N (SequenceAverages.N0 T)) (F : Module.End ℂ (Form1 N (SequenceAverages.N0 T)))
    {Bv Bg ρ : ℝ} (hBv : 0 ≤ Bv) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 7 / 8 * dsf1 T N)
    (hK : ClippedVectorKernel T U F Bv Bg) (s : Finset (Bp T))
    (h : Site (SequenceAverages.N0 T) → ℂ) (J : Form1 N (SequenceAverages.N0 T))
    {m H : ℝ} (hm : 0 ≤ m) (hH : 0 ≤ H) (hJ : ∀ i x, ‖J i x‖ ≤ H)
    (hU : ∀ ν x Z, ‖Ad (U ν x) Z‖ ≤ 2 * ‖Z‖)
    (hsupp : ∀ i x, (⟨bc T.toDomSeq x, bc_mem_detB T x⟩ : Bp T) ∉ s →
      J i x = 0 ∧ ∀ ν, J i (x + unit _ ν) = 0) :
    let a := SequenceAverages.a0 T
    (∀ ν x, ‖WalkCommutators.dfw (a : ℂ) ν h x‖ ≤ m) →
    ∀ k z, ‖F (fun i x => ∑ ν, divPart (a : ℂ) (sBw U ν) (sFw U ν) h (J i) x) k z‖ ≤
      (12 * a * (T.L : ℝ) ^ T.toDomSeq.sc z * (2 * Real.sqrt N * Bv * Real.exp (2 * ρ))) *
        (m * H) * ∑ y ∈ s, Real.exp (-(ρ * T.dF z y.1)) := by
  classical
  dsimp only
  intro hLip k z
  let a := SequenceAverages.a0 T
  let K (ν : Fin 4) : Form1 N (SequenceAverages.N0 T) := fun i x =>
    -(WalkCommutators.dfw (a : ℂ) ν h x) • (J i x + Ad (U ν x) (J i (x + unit _ ν)))
  let A (ν : Fin 4) : Form1 N (SequenceAverages.N0 T) := fun i => Dbw (a : ℂ) U ν (K ν i)
  have he : (fun i x => ∑ ν, divPart (a : ℂ) (sBw U ν) (sFw U ν) h (J i) x) = ∑ ν, A ν := by
    funext i x
    simp only [Finset.sum_apply, A]
    exact Finset.sum_congr rfl fun ν _ =>
      congrFun (vector_laplacian_divpart_as_backward T U (a : ℂ) ν h (J i)) x
  have hKm (ν i x) : ‖K ν i x‖ ≤ 3 * m * H := by
    simp only [K, norm_smul, norm_neg]
    calc
      _ ≤ m * (‖J i x‖ + ‖Ad (U ν x) (J i (x + unit _ ν))‖) :=
        mul_le_mul (hLip ν x) (norm_add_le _ _) (norm_nonneg _) hm
      _ ≤ m * (H + 2 * H) :=
        mul_le_mul_of_nonneg_left (add_le_add (hJ i x)
          ((hU ν x _).trans (mul_le_mul_of_nonneg_left (hJ i _) (by norm_num)))) hm
      _ = _ := by ring
  have hKs (ν i x) (hx : (⟨bc T.toDomSeq x, bc_mem_detB T x⟩ : Bp T) ∉ s) : K ν i x = 0 := by
    obtain ⟨h₁, h₂⟩ := hsupp i x hx
    simp [K, h₁, h₂ ν, Ad]
  rw [he, map_sum, Finset.sum_apply, Finset.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ν : Fin 4,
        (a * (T.L : ℝ) ^ T.toDomSeq.sc z * (2 * Real.sqrt N * Bv * Real.exp (2 * ρ))) *
          ∑ y ∈ s, Real.exp (-(ρ * T.dF z y.1)) * (3 * m * H) := by
      refine Finset.sum_le_sum fun ν _ => ?_
      exact clipped_vector_backward_source_blocks T U F hBv hρ hρ' hK s ν (K ν)
        (fun _ => 3 * m * H) (fun _ _ => by positivity) (hKm ν) (hKs ν) k z
    _ = _ := by
      simp only [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

set_option maxHeartbeats 2400000 in
-- The shifted source uses the weighted distance estimate for the expanded block.
open WalkCommutators in
/-- The divergence part for a single-block source. The neighboring
blocks are summed with the same exponential distance as the original
source, up to a factor depending on the scale ratio and decay exponent. -/
theorem clipped_vector_elliptic_divergence_single (T : SeqDom)
    (U : Config N (SequenceAverages.N0 T)) (F : Module.End ℂ (Form1 N (SequenceAverages.N0 T)))
    {Bv Bg ρ C : ℝ} (hBv : 0 ≤ Bv) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 7 / 8 * dsf1 T N)
    (hK : ClippedVectorKernel T U F Bv Bg)
    (hRM : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    (y₀ : Bp T) (hsum : ∑ y : Bp T, Real.exp (-(ρ * T.dF y₀.1 y.1)) ≤ C)
    (h : Site (SequenceAverages.N0 T) → ℂ) (J : Form1 N (SequenceAverages.N0 T))
    {m H : ℝ} (hm : 0 ≤ m) (hH : 0 ≤ H) (hJ : ∀ i x, ‖J i x‖ ≤ H)
    (hU : ∀ ν x Z, ‖Ad (U ν x) Z‖ ≤ 2 * ‖Z‖)
    (hsupp : ∀ i x, bc T.toDomSeq x ≠ y₀.1 → J i x = 0) :
    let a := SequenceAverages.a0 T
    (∀ ν x, ‖WalkCommutators.dfw (a : ℂ) ν h x‖ ≤ m) →
    ∀ k z, ‖F (fun i x => ∑ ν, divPart (a : ℂ) (sBw U ν) (sFw U ν) h (J i) x) k z‖ ≤
      (12 * a * (T.L : ℝ) ^ T.toDomSeq.sc z * (2 * Real.sqrt N * Bv * Real.exp (2 * ρ))) *
        (m * H) * (Real.exp (2 * ρ * (8 * T.L + 2)) * C * Real.exp (-(ρ * T.dF z y₀.1))) := by
  classical
  dsimp only
  intro hLip k z
  let a := SequenceAverages.a0 T
  let R : ℝ := 8 * T.L + 2
  let s := Finset.univ.filter (fun y : Bp T => T.dF y₀.1 y.1 ≤ R)
  have h₁ : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  have hu : (1 : ℝ) ≤ (T.L : ℝ) ^ T.toDomSeq.sc y₀.1 := one_le_pow₀ h₁
  have hnear (x w : Site (SequenceAverages.N0 T)) (hbc : bc T.toDomSeq w = y₀.1)
      (hxw : Blocks.dinf x w ≤ 1) : T.dF y₀.1 (bc T.toDomSeq x) ≤ R := by
    have hw := mem_blk_bc T w
    rw [hbc] at hw
    have hd := dinf_lt_of_blk T hw
    have htri := Blocks.dinf_triangle x w y₀.1
    have hxr : (Blocks.dinf x y₀.1 : ℝ) ≤ 1 + (Blocks.dinf w y₀.1 : ℝ) := by
      exact_mod_cast (htri.trans (Nat.add_le_add_right hxw _))
    have hdy := dF_cube_le (S := T) hRM (y := y₀.1) (z := x) (by linarith only [hd, hxr, hu])
    have hp := dF_bc_le (S := T) x
    have ht := T.dF_triangle y₀.1 x (bc T.toDomSeq x)
    dsimp only [R]
    linarith
  have hS (i x) (hx : (⟨bc T.toDomSeq x, bc_mem_detB T x⟩ : Bp T) ∉ s) :
      J i x = 0 ∧ ∀ ν, J i (x + unit _ ν) = 0 := by
    have hx' : ¬ T.dF y₀.1 (bc T.toDomSeq x) ≤ R := by simpa [s] using hx
    refine ⟨hsupp i x (fun e => hx' (hnear x x e ?_)), fun ν => hsupp i _ (fun e => hx' (hnear x _ e ?_))⟩
    · rw [dinf_self'' T]
      omega
    · rw [Blocks.dinf_comm]
      exact dinf_add_unit' T x ν
  have hb := clipped_vector_elliptic_divergence_bound T U F hBv hρ hρ' hK s h J
    hm hH hJ hU hS hLip k z
  have hs : ∑ y ∈ s, Real.exp (-(ρ * T.dF z y.1)) ≤
      Real.exp (2 * ρ * R) * C * Real.exp (-(ρ * T.dF z y₀.1)) := by
    let E := Real.exp (2 * ρ * R) * Real.exp (-(ρ * T.dF z y₀.1))
    calc
      _ ≤ ∑ y ∈ s, E * Real.exp (-(ρ * T.dF y₀.1 y.1)) := by
        refine Finset.sum_le_sum fun y hy => ?_
        have hy' : T.dF y₀.1 y.1 ≤ R := (Finset.mem_filter.mp hy).2
        have htri := T.dF_triangle z y.1 y₀.1
        rw [T.dF_comm y.1 y₀.1] at htri
        dsimp only [E]
        rw [← Real.exp_add, ← Real.exp_add]
        have ht := mul_le_mul_of_nonneg_left htri hρ
        have hr := mul_le_mul_of_nonneg_left hy' hρ
        exact Real.exp_le_exp.mpr (by linarith only [ht, hr])
      _ ≤ ∑ y : Bp T, E * Real.exp (-(ρ * T.dF y₀.1 y.1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ E)).trans_eq (by dsimp only [E]; ring)
  have ha := (SequenceAverages.a0_pos T).le
  exact hb.trans (mul_le_mul_of_nonneg_left hs (by positivity))

set_option maxHeartbeats 3000000 in
-- The local sequence is identified with the original sequence on the cutoff support.
open WalkBridge PartitionUnity WalkCommutators in
/-- The derivative-source part of the transposed elliptic commutator
on a retained cube. The local block spacing from the Green operator
combines with the cutoff slope to give the inverse-large-block factor. -/
theorem vector_dirichlet_transposed_elliptic_divergence
    {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ}
    (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (U : Config N (SequenceAverages.N0 S)) (J : Form1 N (SequenceAverages.N0 S))
    {Bv Bg ρ C H C₁ : ℝ} (hBv : 0 ≤ Bv) (hρ : 0 ≤ ρ) (hC : 0 ≤ C)
    (hH : 0 ≤ H) (hJ : ∀ i x, ‖J i x‖ ≤ H)
    (hU : ∀ ν x Z, ‖Ad (U ν x) Z‖ ≤ 2 * ‖Z‖)
    (hC₁ : 0 ≤ C₁) (hprof : ∀ x y, |prof x - prof y| ≤ C₁ * |x - y|) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let a := SequenceAverages.a0 T
    let h := hWDir S hM hR hD q
    let F := vectorCubeGreen hM hR hme heM hD hG U q
    let k₁ := 776 * max C₁ 3 * S.L + 3
    (2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ)) →
    ρ ≤ 7 / 8 * dsf1 T N → ClippedVectorKernel T U F Bv Bg →
    ∀ p : Bp T, (∑ y : Bp T, Real.exp (-(ρ * T.dF p.1 y.1)) ≤ C) →
      (∀ i x, bc T.toDomSeq x ≠ p.1 → J i x = 0) →
      ∀ k z, ‖HL h (F (fun i x =>
        ∑ ν, divPart (a : ℂ) (sBw U ν) (sFw U ν) (fun x => (h x : ℂ)) (J i) x)) k z‖ ≤
        (12 * k₁ * S.L / (S.L : ℝ) ^ S.mM) * (2 * Real.sqrt N * Bv * Real.exp (2 * ρ)) * H *
          (Real.exp (2 * ρ * (8 * S.L + 2)) * C * Real.exp (-(ρ * T.dF z p.1))) := by
  classical
  dsimp only
  intro hRM hρ' hKernel p hsum hJs k z
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let a := SequenceAverages.a0 T
  let h := hWDir S hM hR hD q
  let F := vectorCubeGreen hM hR hme heM hD hG U q
  let k₁ := 776 * max C₁ 3 * (S.L : ℝ) + 3
  let s := sM S q.1
  let m := k₁ / s
  let D : Form1 N (SequenceAverages.N0 S) := fun i x =>
    ∑ ν, divPart (a : ℂ) (sBw U ν) (sFw U ν) (fun x => (h x : ℂ)) (J i) x
  let V := 2 * Real.sqrt N * Bv * Real.exp (2 * ρ)
  let E := Real.exp (2 * ρ * (8 * S.L + 2)) * C * Real.exp (-(ρ * T.dF z p.1))
  have hk₁ : 0 ≤ k₁ := by
    have h₃ : (0 : ℝ) ≤ max C₁ 3 := le_max_of_le_right (by norm_num)
    dsimp only [k₁]
    positivity
  have ha : 0 < a := SequenceAverages.a0_pos T
  have hs : 0 < s := sM_pos (S := S) q.1
  have hm : 0 ≤ m := div_nonneg hk₁ hs.le
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hfirst (ν : Fin 4) (x : Site (SequenceAverages.N0 T)) :
      ‖WalkCommutators.dfw (a : ℂ) ν (fun x => (h x : ℂ)) x‖ ≤ m := by
    have hb := dir_cutoff_signed_first hM hR hD hC₁ hprof q x true ν
    have hb' : |h (x + unit _ ν) - h x| ≤ m * a := by
      simp only [sh, ite_true] at hb
      exact hb
    simp only [WalkCommutators.dfw, WalkCommutators.dF, norm_mul, norm_inv,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    calc
      _ ≤ a⁻¹ * (m * a) := mul_le_mul_of_nonneg_left hb' (inv_nonneg.mpr ha.le)
      _ = _ := by field_simp [ha.ne']
  change ‖(h z : ℂ) • F D k z‖ ≤
    (12 * k₁ * S.L / (S.L : ℝ) ^ S.mM) * V * H * E
  by_cases hz : h z = 0
  · simp only [hz, Complex.ofReal_zero, zero_smul, norm_zero]
    positivity
  have hmem : h z ∈ Set.Icc (0 : ℝ) 1 :=
    (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S z)
  have hzNear : dist (S.ef z) (cubeC (S := S) hM hR (q := q)) < 2 / 3 * s := by
    apply lt_of_not_ge fun hn => hz (hWDir_support S hM hR hD q ?_)
    have heq : dT (WalkBridge.toScales S hM hR).hℓ (WalkBridge.lift S z)
        (cen ((WalkBridge.toScales S hM hR).s q.1) q.2) =
        dist (S.ef z) (cubeC (S := S) hM hR (q := q)) := by
      rw [dT_eq, dist_eq_norm]
      rfl
    rwa [heq]
  have hsc : T.toDomSeq.sc z ≤ (q.1 : ℕ) + 1 := by
    rw [sc_near_eq hM hR hqt hme heM (le_of_lt (hzNear.trans_le (by linarith)))]
    exact sc_le_of_near hM hR hqt (by linarith)
  have hL₀ : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
  have hL₁ : 1 ≤ (S.L : ℝ) := by exact_mod_cast S.Lpos
  have hr : 0 < (S.L : ℝ) ^ (q.1 : ℕ) := pow_pos hL₀ _
  have hMs : 0 < (S.L : ℝ) ^ S.mM := pow_pos hL₀ _
  have hsEq : s = (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ) * a := by
    change sM S q.1 = _ * _ * eta S.L S.k
    simp only [sM, sp, Nat.cast_pow]
    ring
  have hscale : a * (T.L : ℝ) ^ T.toDomSeq.sc z * m ≤ k₁ * S.L / (S.L : ℝ) ^ S.mM := by
    have hp : (T.L : ℝ) ^ T.toDomSeq.sc z ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) :=
      pow_le_pow_right₀ hL₁ hsc
    calc
      _ ≤ a * ((S.L : ℝ) ^ ((q.1 : ℕ) + 1)) * m :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp ha.le) hm
      _ = _ := by
        rw [pow_succ, show m = k₁ / s from rfl, hsEq]
        field_simp [ha.ne', hr.ne', hMs.ne'] <;> ring
  have hb := clipped_vector_elliptic_divergence_single T U F hBv hρ hρ' hKernel hRM
    p hsum (fun x => (h x : ℂ)) J hm hH hJ hU hJs hfirst k z
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hmem.1]
  calc
    _ ≤ ‖F D k z‖ := mul_le_of_le_one_left (norm_nonneg _) hmem.2
    _ ≤ 12 * (a * (T.L : ℝ) ^ T.toDomSeq.sc z * m) * V * H * E := hb.trans_eq (by ring)
    _ ≤ _ := by
      have hr := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale (by norm_num : 0 ≤ (12 : ℝ)))
          hV) hH) hE
      exact hr.trans_eq (by ring)

end WalkLocal
end CoreLean
