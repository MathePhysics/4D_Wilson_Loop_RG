import CoreLean.WalkVectorDirichletLaplacianL2
import CoreLean.WalkVectorDirichletEllipticRemainder

/-! The localized Hilbert–Schmidt estimate for the mixed and Hessian
curvature terms in the vector elliptic cutoff commutator. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SFBounds SFBox PartitionUnity SmallFieldBlocks
  SmallPlaquettes WalkBridge VecUnits LocalLaplacian
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "block(" y ")" => Blk S.toDomSeq (S.toDomSeq.sc y) y

/-- The two order-zero curvature terms of the physical commutator. -/
noncomputable def curvatureCutoffComm (U : Config N (SequenceAverages.N0 S))
    (h : Fine → ℝ) (v : Forms) : Forms := fun i x =>
  let a : ℂ := SequenceAverages.a0 S
  ((h x : ℂ) • Kop a U v i x - Kop a U (HL h v) i x) +
    ((h x : ℂ) • hessOp' a hG U v i x - hessOp' a hG U (HL h v) i x)

private def InCurvatureStencil (x z : Fine) : Prop :=
  ∃ e ∈ Eoff, z = x + castS e

private theorem stencil_self (x : Fine) : InCurvatureStencil x x :=
  ⟨0, SFBounds.zero_mem_Eoff, by rw [castS_zero' S, add_zero]⟩

private theorem stencil_add (x : Fine) (i : Fin 4) : InCurvatureStencil x (x + unit _ i) :=
  ⟨e4 i, e4_mem_Eoff i, by rw [castS_e4 S]⟩

private theorem stencil_sub (x : Fine) (i : Fin 4) : InCurvatureStencil x (x - unit _ i) :=
  ⟨-e4 i, neg_e4_mem_Eoff i, by rw [castS_neg S, castS_e4 S, sub_eq_add_neg]⟩

private theorem stencil_add_sub (x : Fine) {i j : Fin 4} (hij : i ≠ j) :
    InCurvatureStencil x (x + unit _ i - unit _ j) :=
  ⟨e4 i - e4 j, e4_sub_mem_Eoff hij, by rw [castS_sub S, castS_e4 S, castS_e4 S, add_sub_assoc]⟩

private theorem stencil_plaquette {i j k : Fin 4} {z x : Fine} (hij : i < j) (hx : Contains i j z k x) :
    InCurvatureStencil x z ∧ InCurvatureStencil x (z + unit _ i) ∧ InCurvatureStencil x (z + unit _ j) := by
  have hz : z = x ∨ z = x - unit _ j ∨ z = x - unit _ i := by
    rcases hx with ⟨_, rfl | hh⟩ | ⟨_, hh | rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (eq_sub_of_add_eq hh))
    · exact Or.inr (Or.inr (eq_sub_of_add_eq hh))
    · exact Or.inl rfl
  rcases hz with rfl | rfl | rfl
  · exact ⟨stencil_self _, stencil_add _ _, stencil_add _ _⟩
  · rw [sub_add_cancel, show x - unit _ j + unit _ i = x + unit _ i - unit _ j by abel]
    exact ⟨stencil_sub _ _, stencil_add_sub _ hij.ne, stencil_self _⟩
  · rw [sub_add_cancel, show x - unit _ i + unit _ j = x + unit _ j - unit _ i by abel]
    exact ⟨stencil_sub _ _, stencil_self _, stencil_add_sub _ hij.ne.symm⟩

set_option maxHeartbeats 2900000 in
-- Control each site by the squared sum over the 81 translations and then sum the output.
/-- The localized block curvature estimate. The input norm is taken on
the finitely many translates of the output set, with a constant
independent of the number of sites in the block. -/
theorem curvature_cutoff_comm_l2 (U : Config N (SequenceAverages.N0 S))
    (hn : 1 < SequenceAverages.N0 S) (h : Fine → ℝ)
    (y : Bp S) (Y : Finset Fine) (hY : Y ⊆ block(y.1)) (v : Forms)
    {m ω B : ℝ} (hm : 0 ≤ m) (hω₀ : 0 ≤ ω) (hω : ω ≤ 1 / 48) (hB : 0 ≤ B)
    (hLip : ∀ x ∈ Y, ∀ z, Blocks.dinf z x ≤ 1 →
      |h x - h z| ≤ SequenceAverages.a0 S * m * (Blocks.dinf x z : ℝ))
    (hlink : ∀ i x Z, ‖Ad (U i x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U i x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hP : ∀ i x, x ∈ Y → ∀ μ ν z, μ < ν → Contains μ ν z i x →
      ‖((plaq U μ ν z : Matˣ) : Mat) - 1‖ ≤ ω * ((S.L : ℝ) ^ S.toDomSeq.sc y.1)⁻¹)
    (hPK : ∀ i x, x ∈ Y → ∀ j, j ≠ i →
      ‖((plaq U j i (x - unit _ j) : Matˣ) : Mat) - 1‖ ≤ ω * ((S.L : ℝ) ^ S.toDomSeq.sc y.1)⁻¹)
    (hV : ∀ e ∈ Eoff, n2 (restr (↑(Y.image fun x => x + castS e) : Set Fine) v) ≤ B) :
    let a := SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc y.1
    n2 (restr (↑Y : Set Fine) (curvatureCutoffComm hG U h v)) ≤
      18 * (2 * (60 + 252 * (N : ℝ) * Real.sqrt N) * m * ω / a) * Real.sqrt N * B := by
  classical
  let s := SequenceAverages.a0 S
  let a : ℂ := s
  let u := (S.L : ℝ) ^ S.toDomSeq.sc y.1
  let ω' := ω * u⁻¹
  let C := 2 * (60 + 252 * (N : ℝ) * Real.sqrt N) * m * ω / (s * u)
  let P (x : Fine) := ∑ e ∈ Eoff, ∑ i, hs2 (v i (x + castS e))
  let M (x : Fine) := Real.sqrt N * √(P x)
  have hs : 0 < s := SequenceAverages.a0_pos S
  have hL₀ : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hu : 0 < u := pow_pos hL₀ _
  have hu₁ : 1 ≤ u := one_le_pow₀ hL
  have hω' : ω' ≤ 1 / 48 := by
    dsimp only [ω']
    rw [← div_eq_mul_inv]
    exact (div_le_self hω₀ hu₁).trans hω
  have hP₀ (x : Fine) : 0 ≤ P x :=
    Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun i _ => hs2_nonneg _
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hnorma : ‖a‖ = s := by simp [a, Real.norm_of_nonneg hs.le]
  have hvAt (x z : Fine) (hz : InCurvatureStencil x z) (k : Fin 4) : ‖v k z‖ ≤ M x := by
    obtain ⟨e, he, rfl⟩ := hz
    refine (opNorm_le_sqrt_mul_hs _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    rw [← Real.sqrt_sq (hs_nonneg _), hs_sq]
    exact Real.sqrt_le_sqrt
      ((Finset.single_le_sum (fun i _ => hs2_nonneg (v i (x + castS e))) (Finset.mem_univ k)).trans
        (Finset.single_le_sum (fun d _ => Finset.sum_nonneg fun i _ => hs2_nonneg (v i (x + castS d))) he))
  have hcut (x : Fine) (hx : x ∈ Y) (z : Fine) (hz : InCurvatureStencil x z) :
      ‖(h x : ℂ) - (h z : ℂ)‖ ≤ 2 * ‖a‖ * m := by
    obtain ⟨e, he, rfl⟩ := hz
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hnorma]
    refine (hLip x hx _ (dinf_add_castS_le S x he)).trans ?_
    have hd : (Blocks.dinf x (x + castS e) : ℝ) ≤ 1 := by
      rw [Blocks.dinf_comm]
      exact_mod_cast dinf_add_castS_le S x he
    exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans (by nlinarith [mul_nonneg hs.le hm])
  have hrow (x : Fine) (hx : x ∈ Y) (i : Fin 4) : ‖curvatureCutoffComm hG U h v i x‖ ≤ C * M x := by
    have hK := Kop_cutoff_commutator_bound S U (fun x => (h x : ℂ)) v a i x hω' hm
      (hPK i x hx) hlink
      (fun j hj => hcut x hx _ (stencil_add_sub x hj.symm))
      (fun j hj => hvAt x _ (stencil_add_sub x hj.symm) j)
    have hH := curv_site hG (Complex.ofReal_ne_zero.mpr hs.ne') hn U (fun x => (h x : ℂ)) v i x hm
      (hω'.trans (by norm_num : (1 : ℝ) / 48 ≤ 1 / 2)) (hP i x hx)
      (fun μ ν z _ _ w => ⟨(hlink μ z w).1, (hlink ν z w).1⟩)
      (fun μ ν z hlt hb => by
        obtain ⟨h₁, h₂, h₃⟩ := stencil_plaquette hlt hb
        exact ⟨hcut x hx _ h₁, hcut x hx _ h₂, hcut x hx _ h₃⟩)
      (fun μ ν z hlt hb => by
        obtain ⟨h₁, h₂, h₃⟩ := stencil_plaquette hlt hb
        exact ⟨hvAt x _ h₁ μ, hvAt x _ h₂ ν, hvAt x _ h₃ μ, hvAt x _ h₁ ν⟩)
    refine ((norm_add_le _ _).trans (add_le_add hK hH)).trans_eq ?_
    rw [hnorma]
    dsimp only [C, ω']
    field_simp [hs.ne', hu.ne'] <;> ring
  have hsq (x : Fine) (hx : x ∈ Y) (i : Fin 4) :
      hs2 (curvatureCutoffComm hG U h v i x) ≤ (C * Real.sqrt N) ^ 2 * P x := by
    have h := (hs_le_opNorm (Nat.pos_of_ne_zero (NeZero.ne N)) _).trans (hrow x hx i)
    rw [← hs_sq]
    refine (pow_le_pow_left₀ (hs_nonneg _) h 2).trans_eq ?_
    dsimp only [M]
    rw [← mul_assoc, mul_pow, Real.sq_sqrt (hP₀ x)]
  have hShift (e : Fin 4 → ℤ) (he : e ∈ Eoff) :
      ∑ x ∈ Y, ∑ i, hs2 (v i (x + castS e)) ≤ B ^ 2 := by
    have h := hV e he
    rw [n2_restr_finset, Finset.sum_image (fun _ _ _ _ heq => add_right_cancel heq)] at h
    have h₀ : 0 ≤ ∑ x ∈ Y, ∑ i, hs2 (v i (x + castS e)) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hs2_nonneg _
    exact (Real.sq_sqrt h₀).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2)
  have hSum : ∑ x ∈ Y, P x ≤ 81 * B ^ 2 := by
    dsimp only [P]
    rw [Finset.sum_comm]
    exact (Finset.sum_le_sum hShift).trans_eq (by
      rw [Finset.sum_const, LocalLaplacian.card_Eoff, nsmul_eq_mul, Nat.cast_ofNat])
  have hOut : (∑ x ∈ Y, ∑ i, hs2 (curvatureCutoffComm hG U h v i x)) ≤
      (18 * C * Real.sqrt N * B) ^ 2 := by
    calc
      _ ≤ ∑ x ∈ Y, ∑ _i : Fin 4, (C * Real.sqrt N) ^ 2 * P x :=
        Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun i _ => hsq x hx i
      _ = 4 * (C * Real.sqrt N) ^ 2 * ∑ x ∈ Y, P x := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
          mul_assoc, ← Finset.mul_sum]
      _ ≤ 4 * (C * Real.sqrt N) ^ 2 * (81 * B ^ 2) := mul_le_mul_of_nonneg_left hSum (by positivity)
      _ = _ := by ring
  rw [n2_restr_finset]
  exact (Real.sqrt_le_sqrt hOut).trans_eq (Real.sqrt_sq (by positivity))

set_option maxHeartbeats 2600000 in
-- Reverse plaquettes use the inverse bound and the translates stay in a fixed determining-block ball.
/-- The curvature estimate for a field with an order-one block value
profile. The ordered plaquette bounds also control the reversed
plaquettes used by the mixed curvature term. -/
theorem curvature_cutoff_comm_profile_l2 (U : Config N (SequenceAverages.N0 S))
    (hn : 1 < SequenceAverages.N0 S) (h : Fine → ℝ)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (y p₀ : Bp S) (Y : Finset Fine) (hY : Y ⊆ block(y.1)) (v : Forms)
    {m ω σ A c : ℝ} (hm : 0 ≤ m) (hω₀ : 0 ≤ ω) (hω : ω ≤ 1 / 96)
    (hσ : 0 ≤ σ) (hA : 0 ≤ A) (hc : 0 ≤ c)
    (hLip : ∀ x ∈ Y, ∀ z, Blocks.dinf z x ≤ 1 →
      |h x - h z| ≤ SequenceAverages.a0 S * m * (Blocks.dinf x z : ℝ))
    (hlink : ∀ i x Z, ‖Ad (U i x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U i x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hP : ∀ i x, x ∈ Y → ∀ μ ν z, μ < ν → Contains μ ν z i x →
      ‖((plaq U μ ν z : Matˣ) : Mat) - 1‖ ≤ ω * ((S.L : ℝ) ^ S.toDomSeq.sc y.1)⁻¹)
    (hsum : ∑ p : Bp S, Real.exp (-(σ * S.dF y.1 p.1)) ≤ c)
    (hV : ∀ p : Bp S, n2 (restr (↑(block(p.1)) : Set Fine) v) ≤
      (SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc p.1) * A * Real.exp (-(σ * S.dF p.1 p₀.1))) :
    let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    n2 (restr (↑Y : Set Fine) (curvatureCutoffComm hG U h v)) ≤
      72 * (60 + 252 * (N : ℝ) * Real.sqrt N) * Real.sqrt N * m * ω *
        (Real.exp (16 * σ) * c * (S.L * Real.exp (8 * ε)) * A) *
        Real.exp (-(σ * S.dF y.1 p₀.1)) := by
  classical
  let a (p : Bp S) := SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc p.1
  let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let u := (S.L : ℝ) ^ S.toDomSeq.sc y.1
  let T := (S.L : ℝ) * Real.exp (8 * ε)
  let Q := Real.exp (-(σ * S.dF y.1 p₀.1))
  let B := Real.exp (16 * σ) * c * (T * a y * A) * Q
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL₀ : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have ha₀ := SequenceAverages.a0_pos S
  have ha (p : Bp S) : 0 < a p := mul_pos ha₀ (pow_pos hL₀ _)
  have hu : 1 ≤ u := one_le_pow₀ hL
  have hu₀ : 0 < u := zero_lt_one.trans_le hu
  have hε : 0 ≤ ε := div_nonneg (Real.log_nonneg hL) (by positivity)
  have hωu : ω * u⁻¹ ≤ 1 / 96 := by
    rw [← div_eq_mul_inv]
    exact (div_le_self hω₀ hu).trans hω
  have hωu₀ : 0 ≤ ω * u⁻¹ := mul_nonneg hω₀ (inv_nonneg.mpr hu₀.le)
  have hPK (i : Fin 4) (x : Fine) (hx : x ∈ Y) (j : Fin 4) (hj : j ≠ i) :
      ‖((plaq U j i (x - unit _ j) : Matˣ) : Mat) - 1‖ ≤ (2 * ω) * u⁻¹ := by
    let z := x - unit (SequenceAverages.N0 S) j
    have hz : z + unit _ j = x := sub_add_cancel _ _
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · have hh := hP i x hx j i z hlt (Or.inr ⟨rfl, Or.inl hz⟩)
      exact hh.trans (by linarith only [hωu₀])
    · let W := plaq U i j z
      have hh : ‖(W : Mat) - 1‖ ≤ ω * u⁻¹ :=
        hP i x hx i j z hgt (Or.inl ⟨rfl, Or.inr hz⟩)
      have hW₀ : ‖(W : Mat) - 1‖ < 1 := by linarith only [hh, hωu]
      have hinv := norm_inv_le W hW₀
      have hi : ‖((W⁻¹ : Matˣ) : Mat)‖ ≤ 2 := by
        have hp : (1 : ℝ) / 2 ≤ 1 - ‖(W : Mat) - 1‖ := by linarith only [hh, hωu]
        have hprod := mul_le_mul_of_nonneg_left hp (norm_nonneg ((W⁻¹ : Matˣ) : Mat))
        linarith only [hprod, hinv]
      have he : ((W⁻¹ : Matˣ) : Mat) - 1 =
          -(((W⁻¹ : Matˣ) : Mat) * ((W : Mat) - 1)) := by
        rw [mul_sub, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one, neg_sub]
      change ‖((plaq U j i z : Matˣ) : Mat) - 1‖ ≤ _
      rw [plaq_swap U i j z, he, norm_neg]
      exact ((opNorm_mul_le _ _).trans (mul_le_mul hi hh (norm_nonneg _) (by norm_num))).trans_eq (by ring)
  have hV' (p : Bp S) (hp : S.dF y.1 p.1 ≤ 8) :
      n2 (restr (↑(block(p.1)) : Set Fine) v) ≤ (T * a y * A) * Real.exp (-(σ * S.dF p.1 p₀.1)) := by
    have hpow := (pow_sc_le_dF S y.1 p.1).1
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp hε)
    have ha' : a p ≤ T * a y := by
      have hk := mul_le_mul_of_nonneg_left
        (hpow.trans (mul_le_mul_of_nonneg_left he (by positivity))) ha₀.le
      simpa only [a, T, mul_assoc, mul_left_comm, mul_comm] using hk
    exact (hV p).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha' hA) (Real.exp_nonneg _))
  have hShift (e : Fin 4 → ℤ) (he : e ∈ Eoff) :
      n2 (restr (↑(Y.image fun x => x + castS e) : Set Fine) v) ≤ B := by
    have ht (x : Fine) (_ : x ∈ Y) : S.dF x (x + castS e) ≤ 4 := by
      have hd : (Blocks.dinf x (x + castS e) : ℝ) ≤ 1 := by
        rw [Blocks.dinf_comm]
        exact_mod_cast dinf_add_castS_le S x he
      have hu' : (1 : ℝ) ≤ (S.L : ℝ) ^ S.toDomSeq.sc x := one_le_pow₀ hL
      have hdist := S.dF_le_near hRM x (x + castS e) (by linarith only [hd, hu'])
      have hd₁ : (Blocks.d1 x (x + castS e) : ℝ) ≤ 4 * Blocks.dinf x (x + castS e) := by
        exact_mod_cast d1_le_four_dinf S x (x + castS e)
      exact hdist.trans ((div_le_self (by positivity) (one_le_pow₀ hL)).trans (by linarith only [hd₁, hd]))
    have hk := n2_translated_block_profile_le y p₀ Y hY (castS e) v ht hσ
      (by dsimp only [T]; positivity : 0 ≤ T * a y * A) hsum
      (fun p hp => hV' p (by linarith only [hp]))
    refine hk.trans_eq ?_
    dsimp only [B, Q]
    congr 2
    ring
  have hB : 0 ≤ B := by dsimp only [B, T, Q]; positivity
  have h := curvature_cutoff_comm_l2 hG U hn h y Y hY v hm (by positivity : 0 ≤ 2 * ω)
    (by linarith only [hω] : 2 * ω ≤ 1 / 48) hB hLip hlink
    (fun i x hx μ ν z hlt hb => (hP i x hx μ ν z hlt hb).trans (by linarith only [hωu₀])) hPK hShift
  refine h.trans_eq ?_
  change 18 * (2 * (60 + 252 * (N : ℝ) * Real.sqrt N) * m * (2 * ω) / a y) * Real.sqrt N * B = _
  dsimp only [B, T, Q, ε]
  field_simp [(ha y).ne']
  <;> ring

variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

set_option maxHeartbeats 2600000 in
-- Only sites near the cutoff require the inverse-size slope estimate.
/-- The physical curvature term for the retained walk cutoff on an
original output block. Its bound gains (M^{-1}) at the inverse output
spacing when the input has one power of its block spacing. -/
theorem vector_dirichlet_curvature_comm_l2
    (U : Config N (SequenceAverages.N0 S)) (hn : 1 < SequenceAverages.N0 S) (hM3 : 3 ≤ S.mM)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (q : (WalkBridge.toScales S hM hR).Idx)
    (y p₀ : Bp S) (Y : Finset Fine) (hY : Y ⊆ block(y.1)) (v : Forms)
    {C ω σ A c : ℝ} (hC : 0 ≤ C) (hω₀ : 0 ≤ ω) (hω : ω ≤ 1 / 96)
    (hσ : 0 ≤ σ) (hA : 0 ≤ A) (hc : 0 ≤ c)
    (hLip : ∀ x z, |prof x - prof z| ≤ C * |x - z|)
    (hlink : ∀ i x Z, ‖Ad (U i x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U i x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hP : ∀ i x, x ∈ Y → ∀ μ ν z, μ < ν → Contains μ ν z i x →
      ‖((plaq U μ ν z : Matˣ) : Mat) - 1‖ ≤ ω * ((S.L : ℝ) ^ S.toDomSeq.sc y.1)⁻¹)
    (hsum : ∑ p : Bp S, Real.exp (-(σ * S.dF y.1 p.1)) ≤ c)
    (hV : ∀ p : Bp S, n2 (restr (↑(block(p.1)) : Set Fine) v) ≤
      (SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc p.1) * A * Real.exp (-(σ * S.dF p.1 p₀.1))) :
    let a := SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc y.1
    let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    let k := 776 * max C 3 * (S.L : ℝ) + 3
    n2 (restr (↑Y : Set Fine) (curvatureCutoffComm hG U (hWDir S hM hR hD q) v)) ≤
      72 * (60 + 252 * (N : ℝ) * Real.sqrt N) * Real.sqrt N *
        (k * S.L / ((S.L : ℝ) ^ S.mM * a)) * ω *
        (Real.exp (16 * σ) * c * (S.L * Real.exp (8 * ε)) * A) *
        Real.exp (-(σ * S.dF y.1 p₀.1)) := by
  let h := hWDir S hM hR hD q
  let s := sM S q.1
  let a₀ := SequenceAverages.a0 S
  let a := a₀ * (S.L : ℝ) ^ S.toDomSeq.sc y.1
  let M := (S.L : ℝ) ^ S.mM
  let k := 776 * max C 3 * (S.L : ℝ) + 3
  let m := k * S.L / (M * a)
  have hL₀ : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hs : 0 < s := sM_pos (S := S) q.1
  have ha₀ : 0 < a₀ := SequenceAverages.a0_pos S
  have ha : 0 < a := mul_pos ha₀ (pow_pos hL₀ _)
  have hM₀ : 0 < M := pow_pos hL₀ _
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  have hm : 0 ≤ m := by dsimp only [m]; positivity
  refine curvature_cutoff_comm_profile_l2 hG U hn h hRM y p₀ Y hY v
    hm hω₀ hω hσ hA hc ?_ hlink hP hsum hV
  intro x hx z hzx
  by_cases hzero : h x = 0 ∧ h z = 0
  · simp only [hzero.1, hzero.2, sub_zero, abs_zero]
    exact mul_nonneg (mul_nonneg ha₀.le hm) (by positivity)
  have hex : ∃ w : Fine, Blocks.dinf w x ≤ 1 ∧ h w ≠ 0 := by
    by_cases hx₀ : h x = 0
    · exact ⟨z, hzx, fun hz₀ => hzero ⟨hx₀, hz₀⟩⟩
    · exact ⟨x, by rw [dinf_self'' S]; omega, hx₀⟩
  obtain ⟨w, hwx, hw⟩ := hex
  have hq : (toDomainsDirichlet S hM hR hD).InD q := by
    by_contra he
    exact hw (by simp [h, hWDir, Domains.hpu, he])
  let hqt := inD_of_inDdir S hM hR hD hq
  have hyQ : y.1 ∈ ptsQ hM hR (q := q) := Finset.mem_filter.mpr
    ⟨y.2, x, bc_of_mem_blk S.toDomSeq y.2 (hY hx), w, hwx, dir_cutoff_ne_zero hM hR hD hw⟩
  have hsc : S.toDomSeq.sc y.1 ≤ (q.1 : ℕ) + 1 := by
    rw [← sc_of_mem_blk S y.2 (hY hx)]
    have hnear := near_of_ptsQ hM hR hqt hM3 hyQ (bc_of_mem_blk S.toDomSeq y.2 (hY hx))
    exact sc_le_of_near hM hR hqt (x := x) (by linarith only [hnear, hs])
  have hse : s = M * (S.L : ℝ) ^ (q.1 : ℕ) * a₀ := by
    dsimp only [s, M, sM, sp, a₀]
    change _ = _ * _ * eta S.L S.k
    push_cast
    ring
  have hgain : k / s ≤ m := by
    refine (div_le_div_iff₀ hs (mul_pos hM₀ ha)).2 ?_
    rw [hse]
    calc
      _ = (k * M * a₀) * (S.L : ℝ) ^ S.toDomSeq.sc y.1 := by dsimp only [a]; ring
      _ ≤ (k * M * a₀) * (S.L : ℝ) ^ ((q.1 : ℕ) + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hsc) (by positivity)
      _ = _ := by rw [pow_succ]; ring
  refine (hWDir_lip S hM hR hD hC hLip q x z).trans ?_
  change k / s * ((Blocks.dinf x z : ℝ) * a₀) ≤ a₀ * m * (Blocks.dinf x z : ℝ)
  rw [show a₀ * m * (Blocks.dinf x z : ℝ) = m * ((Blocks.dinf x z : ℝ) * a₀) by ring]
  exact mul_le_mul_of_nonneg_right hgain (by positivity)

end WalkLocal
end CoreLean
