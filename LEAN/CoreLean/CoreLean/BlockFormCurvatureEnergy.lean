module

public import CoreLean.BlockFormBumpTest
public import CoreLean.SFHessComp

@[expose] public section

/-! The curvature contribution to the test-field energy from the scaled
plaquette bound on the actual fine lattice. -/

namespace CoreLean
namespace BlockFormDirichlet
namespace LayerBump

open Lattices SequenceAverages BlockHolonomies LatticePaths SFBounds SequenceOperators
open scoped Matrix.Norms.L2Operator

variable (S : SeqDom) {N : ℕ}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "a" => SequenceAverages.a0 S
set_option quotPrecheck false in
local notation "jₓ" => (S.toDomSeq).sc

private lemma sp_le_two {i j : ℕ} (h : i ≤ j + 2) :
    sp S.L S.k i ≤ (S.L : ℝ) ^ 2 * sp S.L S.k j := by
  refine (S.sp_mono h).trans (le_of_eq ?_)
  rw [show j + 2 = (j + 1) + 1 from rfl, SeqDom.sp_succ, SeqDom.sp_succ]
  ring

private abbrev NeighborIndex := Fin 4 × Fin 4 × Fin 4 × Fin 3 × Fin 3

private def neighbor (x : Fine) (q : NeighborIndex) : Fine :=
  nbz S x q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2

private noncomputable def neighborMass (f : Form1 N (SequenceAverages.N0 S)) (x : Fine) : ℝ :=
  ∑ q : NeighborIndex, hs (f q.1 (neighbor S x q))

private lemma nearby_scales (hRM : (S.L : ℝ) < ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (x : Fine) (q : NeighborIndex) :
    jₓ x ≤ jₓ (neighbor S x q) + 2 ∧ jₓ (neighbor S x q) ≤ jₓ x + 2 := by
  have h := nbz_le S hRM (δ := 0) le_rfl (by simp) (fun _ => (0 : ℝ))
    (fun _ _ => by simp) x q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
  exact ⟨h.1, h.2.1⟩

private theorem plaquette_in_nearD_of_contains {D : Set Fine} {i κ μ : Fin 4} {y x : Fine}
    (hx : x ∈ bondsOf D μ) (hc : Contains i κ y μ x) : PlaqIn (nearD S D) i κ y := by
  have near_add {z : Fine} (hz : z ∈ D) (ν : Fin 4) : z + unit _ ν ∈ nearD S D :=
    ⟨z, hz, dinf_add_unit z ν⟩
  have near_sub {z : Fine} (hz : z ∈ D) (ν : Fin 4) : z - unit _ ν ∈ nearD S D :=
    ⟨z, hz, dinf_sub_unit z ν⟩
  rcases hc with ⟨hμ, rfl | hy⟩ | ⟨hμ, hy | rfl⟩ <;> subst μ
  · exact ⟨mem_nearD_of_mem hx.1, mem_nearD_of_mem hx.2, near_add hx.1 κ, near_add hx.2 κ⟩
  · have hy₀ : y = x - unit _ κ := eq_sub_of_add_eq hy
    have hy₁ : y + unit _ i = (x + unit _ i) - unit _ κ := by rw [hy₀]; abel
    have hy₃ : y + unit _ i + unit _ κ = x + unit _ i := by rw [add_right_comm, hy]
    exact ⟨hy₀.symm ▸ near_sub hx.1 κ, hy₁.symm ▸ near_sub hx.2 κ,
      hy.symm ▸ mem_nearD_of_mem hx.1, hy₃.symm ▸ mem_nearD_of_mem hx.2⟩
  · have hy₀ : y = x - unit _ i := eq_sub_of_add_eq hy
    have hy₂ : y + unit _ κ = (x + unit _ κ) - unit _ i := by rw [hy₀]; abel
    have hy₃ : y + unit _ i + unit _ κ = x + unit _ κ := by rw [hy]
    exact ⟨hy₀.symm ▸ near_sub hx.1 i, hy.symm ▸ mem_nearD_of_mem hx.1,
      hy₂.symm ▸ near_sub hx.2 i, hy₃.symm ▸ mem_nearD_of_mem hx.2⟩
  · refine ⟨mem_nearD_of_mem hx.1, near_add hx.1 i, mem_nearD_of_mem hx.2, ?_⟩
    rw [add_right_comm]
    exact near_add hx.2 i

private theorem hessian_row_le [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (hRM : (S.L : ℝ) < ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (U : Config N (SequenceAverages.N0 S)) (hU : U.IsGaugeField)
    {εp : ℝ} (hε : 0 ≤ εp) (hsmall : Real.sqrt N * εp ≤ 1 / 2)
    {D : Set Fine} (hP : ∀ j ≤ S.k, PlaqBoundHS U ((S.toDomSeq).Ω j ∩ nearD S D)
      (εp * (a / sp S.L S.k j) ^ 2))
    (f : Form1 N (SequenceAverages.N0 S)) (μ : Fin 4) (x : Fine) (hx : x ∈ bondsOf D μ) :
    ‖hessOp' (a : ℂ) hG U f μ x‖ ≤
      (252 * (N : ℝ) ^ 2 * (S.L : ℝ) ^ 4 * εp) *
        (sp S.L S.k (jₓ x) ^ 2)⁻¹ * neighborMass S f x := by
  let j := jₓ x - 2
  let s := sp S.L S.k (jₓ x)
  let s' := sp S.L S.k j
  let ω := (S.L : ℝ) ^ 4 * εp * (a / s) ^ 2
  have has : 0 < a := a0_pos S
  have hsp : 0 < s := SeqDom.sp_pos S.Lpos _
  have hsp' : 0 < s' := SeqDom.sp_pos S.Lpos _
  have hj : j ≤ S.k := (Nat.sub_le _ _).trans (S.toDomSeq.sc_le x)
  have hcorner (z : Fine) (hz : ∃ d e u v, z = nbz S x d e u v) : z ∈ (S.toDomSeq).Ω j := by
    obtain ⟨d, e, u, v, rfl⟩ := hz
    have hnear := (nearby_scales S hRM x ⟨0, d, e, u, v⟩).1
    exact S.toDomSeq.Ω_anti (show j ≤ jₓ (nbz S x d e u v) by dsimp [j, neighbor] at *; omega)
      (S.toDomSeq.mem_sc _)
  have hr₀ : a / s' ≤ 1 := by
    apply (div_le_one hsp').mpr
    change a ≤ sp S.L S.k j
    simpa only [sp, pow_zero, one_mul] using S.sp_mono (Nat.zero_le j)
  have hstep : s ≤ (S.L : ℝ) ^ 2 * s' := sp_le_two S (by dsimp [j]; omega)
  have hr : a / s' ≤ (S.L : ℝ) ^ 2 * (a / s) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hsp' hsp]
    calc
      _ ≤ a * ((S.L : ℝ) ^ 2 * s') := mul_le_mul_of_nonneg_left hstep has.le
      _ = _ := by ring
  have hp (i κ : Fin 4) (y : Fine) (_ : i < κ) (hc : Contains i κ y μ x) :
      ‖(plaq U i κ y : Mat) - 1‖ ≤ 1 / 2 ∧ hs ((plaq U i κ y : Mat) - 1) ≤ ω := by
    obtain ⟨h₀, h₁, h₂, h₃⟩ := corners_nbz S hc
    obtain ⟨n₀, n₁, n₂, n₃⟩ := plaquette_in_nearD_of_contains S hx hc
    have H := hP j hj i κ y ⟨⟨hcorner y h₀, n₀⟩, ⟨hcorner _ h₁, n₁⟩,
      ⟨hcorner _ h₂, n₂⟩, ⟨hcorner _ h₃, n₃⟩⟩
    change hs ((plaq U i κ y : Mat) - 1) ≤ εp * (a / s') ^ 2 at H
    have hratio0 : 0 ≤ a / s' := div_nonneg has.le hsp'.le
    constructor
    · exact (opNorm_le_sqrt_mul_hs _).trans ((mul_le_mul_of_nonneg_left
        (H.trans (mul_le_of_le_one_right hε (pow_le_one₀ hratio0 hr₀))) (Real.sqrt_nonneg _)).trans hsmall)
    · refine H.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hratio0 hr 2) hε).trans
        (le_of_eq ?_))
      dsimp [ω]
      ring
  have hAd (i κ : Fin 4) (y : Fine) (_ : i < κ) (_ : Contains i κ y μ x) (Z : Mat) :
      ‖Ad (U i y) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U κ y) Z‖ ≤ 2 * ‖Z‖ := by
    rw [SupportCont.opNorm_Ad_unitary (hU i y), SupportCont.opNorm_Ad_unitary (hU κ y)]
    exact ⟨by linarith [norm_nonneg Z], by linarith [norm_nonneg Z]⟩
  have hA (i κ : Fin 4) (y : Fine) (_ : i < κ) (c : Contains i κ y μ x) :
      ‖f i y‖ ≤ m0 S f x ∧ ‖f κ (y + unit _ i)‖ ≤ m0 S f x ∧
      ‖f i (y + unit _ κ)‖ ≤ m0 S f x ∧ ‖f κ y‖ ≤ m0 S f x := by
    obtain ⟨⟨d₀, e₀, u₀, v₀, h₀⟩, ⟨d₁, e₁, u₁, v₁, h₁⟩, ⟨d₂, e₂, u₂, v₂, h₂⟩, _⟩ :=
      corners_nbz S c
    exact ⟨h₀ ▸ le_m0 S f x i d₀ e₀ u₀ v₀,
      h₁ ▸ le_m0 S f x κ d₁ e₁ u₁ v₁,
      h₂ ▸ le_m0 S f x i d₂ e₂ u₂ v₂,
      h₀ ▸ le_m0 S f x κ d₀ e₀ u₀ v₀⟩
  have hmass : m0 S f x ≤ Real.sqrt N * neighborMass S f x := by
    unfold m0 neighborMass
    simp only [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun ρ _ => Finset.sum_le_sum fun d _ =>
      Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    exact opNorm_le_sqrt_mul_hs _
  have hl := norm_hessOp'_le (a : ℂ) hG (Complex.ofReal_ne_zero.mpr has.ne')
    (one_lt_NF S) U f μ x hp hAd hA
  rw [Complex.norm_real, Real.norm_of_nonneg has.le] at hl
  refine hl.trans ((mul_le_mul_of_nonneg_left hmass (by dsimp [ω]; positivity)).trans (le_of_eq ?_))
  have hcoef : ((N : ℝ) * Real.sqrt N) * Real.sqrt N = (N : ℝ) ^ 2 := by
    rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _), pow_two]
  calc
    _ = 252 * (((N : ℝ) * Real.sqrt N) * Real.sqrt N) * (a ^ 2)⁻¹ * ω *
        neighborMass S f x := by ring
    _ = _ := by
      rw [hcoef]
      change 252 * (N : ℝ) ^ 2 * (a ^ 2)⁻¹ * ((S.L : ℝ) ^ 4 * εp * (a / s) ^ 2) *
        neighborMass S f x = 252 * (N : ℝ) ^ 2 * (S.L : ℝ) ^ 4 * εp * (s ^ 2)⁻¹ *
        neighborMass S f x
      field_simp

noncomputable def fineSiteWeight (x : Fine) : ℝ :=
  a ^ 4 * (sp S.L S.k (jₓ x) ^ 2)⁻¹

/-- The scale-weighted squared norm of a fine `1`-form. -/
noncomputable def fineWeightedSq (f : Form1 N (SequenceAverages.N0 S)) : ℝ :=
  ∑ μ : Fin 4, ∑ x : Fine, fineSiteWeight S x * hs2 (f μ x)

lemma fineWeightedSq_apply (f : Form1 N (SequenceAverages.N0 S)) :
    fineWeightedSq S f = ∑ μ : Fin 4, ∑ x : Fine,
      (a ^ 4 / sp S.L S.k (jₓ x) ^ 2) * hs2 (f μ x) := by
  simp only [fineWeightedSq, fineSiteWeight, div_eq_mul_inv]

private lemma near_weight_le (hRM : (S.L : ℝ) < ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (x : Fine) (q : NeighborIndex) :
    fineSiteWeight S x ≤ (S.L : ℝ) ^ 4 * fineSiteWeight S (neighbor S x q) := by
  let r := sp S.L S.k (jₓ x)
  let s := sp S.L S.k (jₓ (neighbor S x q))
  have hr : 0 < r := SeqDom.sp_pos S.Lpos _
  have hs : 0 < s := SeqDom.sp_pos S.Lpos _
  have h := sp_le_two S (nearby_scales S hRM x q).2
  have hpow : s ^ 2 ≤ (S.L : ℝ) ^ 4 * r ^ 2 := by
    calc s ^ 2 ≤ ((S.L : ℝ) ^ 2 * r) ^ 2 := pow_le_pow_left₀ hs.le h 2
      _ = _ := by ring
  have hinv : (r ^ 2)⁻¹ ≤ (S.L : ℝ) ^ 4 * (s ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (sq_pos_of_pos hr) (sq_pos_of_pos hs), one_mul]
    exact hpow
  change a ^ 4 * (r ^ 2)⁻¹ ≤ (S.L : ℝ) ^ 4 * (a ^ 4 * (s ^ 2)⁻¹)
  simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ a ^ 4)

private lemma neighbor_form_le (hRM : (S.L : ℝ) < ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (f : Form1 N (SequenceAverages.N0 S)) :
    (∑ μ : Fin 4, ∑ x : Fine, fineSiteWeight S x * hs (f μ x) * neighborMass S f x) ≤
      2304 * (1 + (S.L : ℝ) ^ 4) * fineWeightedSq S f := by
  classical
  let w := fineSiteWeight S
  have hw (x : Fine) : 0 ≤ w x := by dsimp [w, fineSiteWeight]; positivity
  have hcomponent (i : Fin 4) : (∑ x : Fine, w x * hs2 (f i x)) ≤ fineWeightedSq S f := by
    unfold fineWeightedSq
    exact Finset.single_le_sum (f := fun j : Fin 4 => ∑ x : Fine, w x * hs2 (f j x))
      (fun _ _ => Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (hs2_nonneg _)) (Finset.mem_univ i)
  have hq (μ : Fin 4) (q : NeighborIndex) :
      ∑ x : Fine, w x * hs (f μ x) * hs (f q.1 (neighbor S x q)) ≤
        (1 + (S.L : ℝ) ^ 4) * fineWeightedSq S f := by
    have hx (x : Fine) : w x * hs (f μ x) * hs (f q.1 (neighbor S x q)) ≤
        w x * hs2 (f μ x) + (S.L : ℝ) ^ 4 *
          (w (neighbor S x q) * hs2 (f q.1 (neighbor S x q))) := by
      let p := hs (f μ x)
      let r := hs (f q.1 (neighbor S x q))
      have hp : p ^ 2 = hs2 (f μ x) := hs_sq _
      have hr : r ^ 2 = hs2 (f q.1 (neighbor S x q)) := hs_sq _
      rw [← hp, ← hr]
      change w x * p * r ≤ w x * p ^ 2 + (S.L : ℝ) ^ 4 * (w (neighbor S x q) * r ^ 2)
      have hpr : p * r ≤ p ^ 2 + r ^ 2 := by nlinarith only [sq_nonneg (p - r), sq_nonneg p, sq_nonneg r]
      calc
        _ = w x * (p * r) := by ring
        _ ≤ w x * (p ^ 2 + r ^ 2) := mul_le_mul_of_nonneg_left hpr (hw x)
        _ = w x * p ^ 2 + w x * r ^ 2 := by ring
        _ ≤ _ := by
          rw [← mul_assoc]
          exact add_le_add_right (mul_le_mul_of_nonneg_right (near_weight_le S hRM x q) (sq_nonneg r)) _
    refine (Finset.sum_le_sum fun x _ => hx x).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have ht : (∑ x : Fine, w (neighbor S x q) * hs2 (f q.1 (neighbor S x q))) =
        ∑ x : Fine, w x * hs2 (f q.1 x) :=
      sum_nbz S (fun x => w x * hs2 (f q.1 x)) q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
    rw [ht, add_mul, one_mul]
    exact add_le_add (hcomponent μ) (mul_le_mul_of_nonneg_left (hcomponent q.1) (by positivity))
  change ∑ μ : Fin 4, ∑ x : Fine, w x * hs (f μ x) * neighborMass S f x ≤ _
  calc
    _ = ∑ μ : Fin 4, ∑ q : NeighborIndex, ∑ x : Fine,
        w x * hs (f μ x) * hs (f q.1 (neighbor S x q)) := by
      refine Finset.sum_congr rfl fun μ _ => ?_
      simp only [neighborMass, Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ ∑ _μ : Fin 4, ∑ _q : NeighborIndex,
        (1 + (S.L : ℝ) ^ 4) * fineWeightedSq S f := by
      exact Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun q _ => hq μ q
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_prod, nsmul_eq_mul]
      norm_num
      ring

/-- The supported curvature energy uses only the scaled plaquette bounds
within one fine step of the support. -/
theorem curvature_energy_le_weighted_on [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (hRM : (S.L : ℝ) < ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (D : Set Fine) (U : Config N (SequenceAverages.N0 S)) (hU : U.IsGaugeField)
    {εp : ℝ} (hε : 0 ≤ εp) (hsmall : Real.sqrt N * εp ≤ 1 / 2)
    (hsize : (252 * (N : ℝ) ^ 2 * (S.L : ℝ) ^ 4 * εp) *
      (2304 * (1 + (S.L : ℝ) ^ 4)) ≤ 1)
    (hP : ∀ j ≤ S.k, PlaqBoundHS U ((S.toDomSeq).Ω j ∩ nearD S D)
      (εp * (a / sp S.L S.k j) ^ 2))
    (f : Form1 N (SequenceAverages.N0 S)) (hf : ∀ μ x, f μ x ∈ G.lieC)
    (hfD : ∀ μ x, x ∉ bondsOf D μ → f μ x = 0) :
    |(hessBil (a : ℂ) f f U).re| ≤ fineWeightedSq S f := by
  let H := hessOp' (a : ℂ) hG U f
  let K := 252 * (N : ℝ) ^ 2 * (S.L : ℝ) ^ 4 * εp
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have ha := a0_pos S
  have hterm (i : Fin 4) (x : Fine) : ‖(a : ℂ) ^ 4 * ntr (f i x * H i x)‖ ≤
      K * (fineSiteWeight S x * hs (f i x) * neighborMass S f x) := by
    by_cases hx : x ∈ bondsOf D i
    swap
    · simp [hfD i x hx, ntr, CoreLean.SupportCont.hs_zero]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha.le]
    have hh := (hs_le_opNorm (NeZero.pos N) (H i x)).trans
      (hessian_row_le S hG hRM U hU hε hsmall hP f i x hx)
    calc
      _ ≤ a ^ 4 * (hs (f i x) * hs (H i x)) :=
        mul_le_mul_of_nonneg_left (norm_ntr_mul_le _ _) (by positivity)
      _ ≤ a ^ 4 * (hs (f i x) * (K * (sp S.L S.k (jₓ x) ^ 2)⁻¹ * neighborMass S f x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (hs_nonneg _)) (by positivity)
      _ = _ := by dsimp only [fineSiteWeight]; ring
  have hnorm : ‖hessBil (a : ℂ) f f U‖ ≤
      K * ∑ i : Fin 4, ∑ x : Fine, fineSiteWeight S x * hs (f i x) * neighborMass S f x := by
    rw [← pair1_hessOp' (a : ℂ) hG (Complex.ofReal_ne_zero.mpr ha.ne') U f hf]
    simp only [pair1, pair0, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => hterm i x)
  have hW : 0 ≤ fineWeightedSq S f := by
    unfold fineWeightedSq
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun x _ =>
      mul_nonneg (by dsimp [fineSiteWeight]; positivity) (hs2_nonneg _)
  calc
    _ ≤ ‖hessBil (a : ℂ) f f U‖ := Complex.abs_re_le_norm _
    _ ≤ _ := hnorm
    _ ≤ K * (2304 * (1 + (S.L : ℝ) ^ 4) * fineWeightedSq S f) :=
      mul_le_mul_of_nonneg_left (neighbor_form_le S hRM f) hK
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_of_le_one_left hW hsize

/-- Under a sufficiently small scaled plaquette bound, the curvature energy
on the torus is bounded by the scale-weighted squared norm of the field. -/
theorem curvature_energy_le_weighted [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (hRM : (S.L : ℝ) < ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (U : Config N (SequenceAverages.N0 S)) (hU : U.IsGaugeField)
    {εp : ℝ} (hε : 0 ≤ εp) (hsmall : Real.sqrt N * εp ≤ 1 / 2)
    (hsize : (252 * (N : ℝ) ^ 2 * (S.L : ℝ) ^ 4 * εp) *
      (2304 * (1 + (S.L : ℝ) ^ 4)) ≤ 1)
    (hP : ∀ j ≤ S.k, PlaqBoundHS U ((S.toDomSeq).Ω j) (εp * (a / sp S.L S.k j) ^ 2))
    (f : Form1 N (SequenceAverages.N0 S)) (hf : ∀ μ x, f μ x ∈ G.lieC) :
    |(hessBil (a : ℂ) f f U).re| ≤ fineWeightedSq S f := by
  refine curvature_energy_le_weighted_on S hG hRM Set.univ U hU hε hsmall hsize ?_ f hf ?_
  · intro j hj i κ y hy
    exact hP j hj i κ y ⟨hy.1.1, hy.2.1.1, hy.2.2.1.1, hy.2.2.2.1⟩
  · intro μ x hx
    exact (hx ⟨Set.mem_univ _, Set.mem_univ _⟩).elim

end LayerBump
end BlockFormDirichlet
end CoreLean
