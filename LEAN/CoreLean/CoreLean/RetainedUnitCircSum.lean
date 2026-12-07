import CoreLean.RetainedUnitCircCompare
import CoreLean.RetainedUnitEnergyLocal
import CoreLean.SFConstraintBound
import CoreLean.RetainedUnitPairSum

/-! # `thm:unit-lattice`(i), step 4 (4g): the sum over the plaquettes

* The regions of the bonds of `T^{(j)}` lie in the boxes `X_c` (`region_Xc'`, `ell1_le_Bq'`, without the hypothesis
  that the bond is a bond of the layers), and a bond of `T^{(0)}` lies in the boxes `X_c` of at most two bonds
  `c = (κ, y)` of `T^{(j)}` with a given direction (`sum_Bq_ups_le`).
* The one step of the line averages at `id` (`Bq_oneC_succ`), and the elementary inequalities of `hs2`. -/

open Finset
open scoped Matrix.Norms.L2Operator Matrix

noncomputable section

namespace CoreLean
namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity
  SequenceOperators PartitionUnity RegularAverages AxialStraightLattice BoxGeometry

variable (S : SeqDom)

set_option hygiene false in
local notation "NF" => SequenceAverages.N0 S

/-- `region_Xc` for any bond of `T^{(j)}`, `j ≤ k`. -/
lemma region_Xc' {j : ℕ} (hjk : j ≤ S.k) {y : Site NF} (hlat : InLat S.L j y) (μ : Fin 4) (x : Fin 4 → ℤ)
    (hx : RelativeAverage.Rg (SequenceAverages.hS S) j μ 0 x) :
    (y + fun σ => ((x σ : ℤ) : ZMod NF)) ∈ Xc S j y μ := by
  set H : ℤ := ((half S.L j : ℕ) : ℤ)
  have hHz : (2 * H + 1 : ℤ) = (S.L : ℤ) ^ j := by simp only [H]; exact_mod_cast two_half_add_one S.L_odd j
  have hb : ∀ σ, -H ≤ x σ ∧ x σ ≤ (if σ = μ then (S.L : ℤ) ^ j else 0) + H := by
    intro σ
    have h := hx σ
    rw [Hw_zero, Lz_hS] at h
    simp only [or_self] at h
    exact h
  unfold Xc
  rw [mem_union]
  by_cases hxm : x μ ≤ H
  · left
    refine add_mem_Blk S (by omega) hlat x fun σ => ?_
    have h := hb σ
    by_cases hσ : σ = μ
    · subst hσ; simp only [if_true] at h; exact ⟨h.1, hxm⟩
    · simp only [hσ, if_false, zero_add] at h; exact h
  · right
    set v : Fin 4 → ℤ := x - (S.L : ℤ) ^ j • Pi.single μ 1
    have hv := add_mem_Blk S (by omega) (inLat_ynext S hlat μ) v fun σ => by
      have h := hb σ
      by_cases hσ : σ = μ
      · subst hσ
        simp only [if_true] at h
        simp only [v, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        constructor <;> linarith
      · simp only [hσ, if_false, zero_add] at h
        simp only [v, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_of_ne hσ, smul_eq_mul, mul_zero, sub_zero]
        exact h
    have e : (ynext S j y μ + fun σ => ((v σ : ℤ) : ZMod NF)) = y + fun σ => ((x σ : ℤ) : ZMod NF) := by
      funext σ
      simp only [ynext, v, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, CoreLean.unit, smul_eq_mul]
      by_cases hσ : σ = μ
      · subst hσ; simp only [Pi.single_eq_same, mul_one]; push_cast; ring
      · simp only [Pi.single_eq_of_ne hσ, mul_zero, sub_zero, add_zero]
    rwa [e] at hv

open Classical in
/-- `ell1_le_Bq` for any bond of `T^{(j)}`, `j ≤ k`. -/
lemma ell1_le_Bq' {j : ℕ} (hjk : j ≤ S.k) {y : Site NF} (hlat : InLat S.L j y) (μ : Fin 4)
    (g : Fin 4 → Site NF → ℝ) (hg : ∀ ν z, 0 ≤ g ν z) :
    RelativeAverage.ell1 (SequenceAverages.hS S) j μ 0 (fun x ν => g ν (y + fun σ => ((x σ : ℤ) : ZMod NF))) ≤
      ∑ b ∈ Bq S j y μ, g b.2 b.1 := by
  set P := RelativeAverage.boxPts (SequenceAverages.hS S) j 0
  set e : (Fin 4 → ℤ) × Fin 4 → Site NF × Fin 4 := fun p => (y + fun σ => ((p.1 σ : ℤ) : ZMod NF), p.2)
  set F := (P ×ˢ (univ : Finset (Fin 4))).filter fun p => RelativeAverage.RB (SequenceAverages.hS S) j μ 0 p.1 p.2
  have h1 : RelativeAverage.ell1 (SequenceAverages.hS S) j μ 0
      (fun x ν => g ν (y + fun σ => ((x σ : ℤ) : ZMod NF))) = ∑ p ∈ F, g (e p).2 (e p).1 := by
    unfold RelativeAverage.ell1
    rw [sum_filter, sum_product]
  have hinj : Set.InjOn e F := by
    intro p hp p' hp' hpp
    simp only [e, Prod.mk.injEq] at hpp
    have hp1 := (mem_product.1 (mem_filter.1 hp).1).1
    have hp1' := (mem_product.1 (mem_filter.1 hp').1).1
    exact Prod.ext (boxPts_inj S hjk y hp1 hp1' hpp.1) hpp.2
  rw [h1, ← sum_image (f := fun b : Site NF × Fin 4 => g b.2 b.1) hinj]
  refine sum_le_sum_of_subset_of_nonneg (fun b hb => ?_) fun b _ _ => hg _ _
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hb
  obtain ⟨-, hRB⟩ := mem_filter.1 hp
  obtain ⟨-, hR1, hR2⟩ := hRB
  simp only [Bq, mem_filter, mem_product, mem_univ, true_and, e]
  refine ⟨region_Xc' S hjk hlat μ _ hR1, ?_⟩
  have := region_Xc' S hjk hlat μ _ hR2
  convert this using 1
  funext σ
  simp only [Pi.add_apply, pow_zero, one_smul, CoreLean.unit]
  by_cases hσ : σ = p.2
  · subst hσ; simp; ring
  · simp [Pi.single_eq_of_ne hσ]

end SFBounds

namespace RetainedUnit

open MultiscaleAverages AxialStraightLattice AxialReference SFLocality BoxGeometry RegularAverages SFCov
  LatticePaths AverageHolo RelativeAverage BlockPaths

variable {N : ℕ}

/-! ### The fine sites of the sites of `T^{(j)}` -/

lemma ups_eq_upTo (h m k : ℕ) : ∀ j (y : Site (nn h m k j)), ups h m k j y = upTo h m k j y
  | 0, _ => rfl
  | j + 1, y => ups_eq_upTo h m k j (up h m k j y)

lemma ups_baseOf (h m k j : ℕ) (hjk : j ≤ k) (c : Fin 4 → ℤ) :
    ∀ l, l ≤ j → ups h m k l (LevelsBridge.baseOf h m k c j l) = LevelsBridge.baseOf h m k c j 0
  | 0, _ => rfl
  | l + 1, hl => by
      show ups h m k l (up h m k l (LevelsBridge.baseOf h m k c j (l + 1))) = _
      rw [LevelsBridge.base_up h m k c j l (by omega) (by omega)]
      exact ups_baseOf h m k j hjk c l (by omega)

lemma ups_eq_baseOf (h m k j : ℕ) (hjk : j ≤ k) (y : Site (nn h m k j)) :
    ups h m k j y = LevelsBridge.baseOf h m k (cOf h m k y) j 0 := by
  have := ups_baseOf h m k j hjk (cOf h m k y) j le_rfl
  rwa [baseOf_top] at this

lemma ups_injective' (h m k : ℕ) : ∀ j, j ≤ k → Function.Injective (ups h m k j)
  | 0, _ => fun _ _ e => e
  | j + 1, hj => (ups_injective' h m k j (by omega)).comp (up_injective h m k j (by omega))

lemma img_zero_eq {n : ℕ} [NeZero n] (h : ℕ) (b : Site n) (x : Fin 4 → ℤ) :
    img h b 0 x = b + fun σ => ((x σ : ℤ) : ZMod n) := by
  funext σ; simp [img, qt, ofs]

/-! ### Elementary inequalities of `hs2` -/

lemma hs2_add_theta (X Y : Matrix (Fin N) (Fin N) ℂ) {θ : ℝ} (hθ : 0 < θ) :
    hs2 (X + Y) ≤ (1 + θ) * hs2 X + (1 + θ⁻¹) * hs2 Y := by
  have hθ0 := hθ.ne'
  have key : ∀ a b : ℂ, ‖a + b‖ ^ 2 ≤ (1 + θ) * ‖a‖ ^ 2 + (1 + θ⁻¹) * ‖b‖ ^ 2 := by
    intro a b
    have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
    have h2 : 0 ≤ θ⁻¹ * (θ * ‖a‖ - ‖b‖) ^ 2 := by positivity
    have e : θ⁻¹ * (θ * ‖a‖ - ‖b‖) ^ 2 = θ * ‖a‖ ^ 2 - 2 * ‖a‖ * ‖b‖ + θ⁻¹ * ‖b‖ ^ 2 := by
      field_simp; ring
    have h3 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith
  rw [SFBounds.hs2_entries, SFBounds.hs2_entries, SFBounds.hs2_entries]
  have hN : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
  have hs : ∑ a, ∑ b, ‖(X + Y) a b‖ ^ 2 ≤
      (1 + θ) * ∑ a, ∑ b, ‖X a b‖ ^ 2 + (1 + θ⁻¹) * ∑ a, ∑ b, ‖Y a b‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun b _ => by rw [Matrix.add_apply]; exact key _ _
  calc (N : ℝ)⁻¹ * ∑ a, ∑ b, ‖(X + Y) a b‖ ^ 2 ≤
        (N : ℝ)⁻¹ * ((1 + θ) * ∑ a, ∑ b, ‖X a b‖ ^ 2 + (1 + θ⁻¹) * ∑ a, ∑ b, ‖Y a b‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hs hN
    _ = _ := by ring

lemma hs2_le_sq (hN : 0 < N) (X : Matrix (Fin N) (Fin N) ℂ) : hs2 X ≤ ‖X‖ ^ 2 := by
  rw [← hs_sq]
  exact pow_le_pow_left₀ (hs_nonneg X) (hs_le_opNorm hN X) 2

lemma norm_sq_le_hs2 (X : Matrix (Fin N) (Fin N) ℂ) : ‖X‖ ^ 2 ≤ N * hs2 X := by
  have h := opNorm_le_sqrt_mul_hs X
  calc ‖X‖ ^ 2 ≤ (Real.sqrt N * hs X) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = N * hs2 X := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hs_sq]

/-- A sum over the ordered pairs of directions of a symmetric function vanishing on the diagonal. -/
lemma sum_ordered (f : Fin 4 → Fin 4 → ℝ) (hsym : ∀ μ ν, f ν μ = f μ ν) (hdiag : ∀ μ, f μ μ = 0) :
    ∑ μ, ∑ ν, f μ ν = 2 * ∑ μ, ∑ ν, if μ < ν then f μ ν else 0 := by
  simp only [Fin.sum_univ_four, hdiag]
  have h1 := hsym 0 1; have h2 := hsym 0 2; have h3 := hsym 0 3
  have h4 := hsym 1 2; have h5 := hsym 1 3; have h6 := hsym 2 3
  norm_num
  linarith

/-! ### The energy `‖D_UA‖²` as the sum over the ordered plaquettes -/

lemma D1_swap {n : ℕ} [NeZero n] (a : ℂ) (U : Config N n) (A : Form1 N n) (μ ν : Fin 4) (x : Site n) :
    D1 a U A ν μ x = -D1 a U A μ ν x := by
  simp only [D1, neg_sub]

lemma D1_diag {n : ℕ} [NeZero n] (a : ℂ) (U : Config N n) (A : Form1 N n) (μ : Fin 4) (x : Site n) :
    D1 a U A μ μ x = 0 := by
  simp only [D1, sub_self]

lemma D1_smul {n : ℕ} [NeZero n] (a c : ℂ) (U : Config N n) (A : Form1 N n) (μ ν : Fin 4) (x : Site n) :
    D1 a U (c • A) μ ν x = c • D1 a U A μ ν x := by
  simp only [D1, Dfw, Pi.smul_apply, Ad_smul, smul_sub, smul_comm c a⁻¹]

lemma D1_hermitian {n : ℕ} [NeZero n] (r : ℝ) (U : Config N n)
    (hU : ∀ μ x, ((U μ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (A : Form1 N n) (hA : ∀ μ x, (A μ x)ᴴ = A μ x) (μ ν : Fin 4) (x : Site n) :
    (D1 (r : ℂ) U A μ ν x)ᴴ = D1 (r : ℂ) U A μ ν x := by
  simp only [D1, Dfw, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    SmallFieldDecay.Ad_conjTranspose (hU _ _), hA]
  have hs : star ((r : ℂ)⁻¹) = (r : ℂ)⁻¹ := by rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [hs]

/-- **`Σ_q|a₀D_U(a₀A)(q)|² = 2‖D_UA‖²`** over the ordered plaquettes, for `U` unitary and `A` Hermitian. -/
lemma sum_hs2_D1 [NeZero N] {n : ℕ} [NeZero n] (r : ℝ) (U : Config N n)
    (hU : ∀ μ x, ((U μ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (A : Form1 N n) (hA : ∀ μ x, (A μ x)ᴴ = A μ x) :
    ∑ q : Fin 4 × Fin 4 × Site n, hs2 ((r : ℂ) • D1 (r : ℂ) U ((r : ℂ) • A) q.1 q.2.1 q.2.2) =
      2 * (pair2 (r : ℂ) (D1 (r : ℂ) U A) (D1 (r : ℂ) U A)).re := by
  have hterm : ∀ μ ν x, hs2 ((r : ℂ) • D1 (r : ℂ) U ((r : ℂ) • A) μ ν x) = r ^ 4 * hs2 (D1 (r : ℂ) U A μ ν x) :=
    fun μ ν x => by
      rw [D1_smul, smul_smul, RegularAverages.hs2_smul]
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [mul_pow, sq_abs]; ring
  simp only [Fintype.sum_prod_type, hterm]
  rw [sum_ordered (fun μ ν => ∑ x, r ^ 4 * hs2 (D1 (r : ℂ) U A μ ν x))
    (fun μ ν => Finset.sum_congr rfl fun x _ => by rw [D1_swap, hs2_neg])
    (fun μ => Finset.sum_eq_zero fun x _ => by rw [D1_diag]; simp [SFBounds.hs2_entries])]
  congr 1
  simp only [pair2, pair0, Complex.re_sum]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  split_ifs
  · rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show ((r : ℂ) ^ 4 * ntr (D1 (r : ℂ) U A μ ν x * D1 (r : ℂ) U A μ ν x)) =
      ((r ^ 4 : ℝ) : ℂ) * ntr (D1 (r : ℂ) U A μ ν x * D1 (r : ℂ) U A μ ν x) by push_cast; ring,
      Complex.re_ofReal_mul, ntr_self_of_hermitian (D1_hermitian r U hU A hA μ ν x)]
  · simp

/-- The weight `ω(x) = L^{-2j(x)}` of the layers. -/
def omegaL (S : Lattices.SeqDom) (x : Site (SequenceAverages.N0 S)) : ℝ :=
  (((S.L : ℝ) ^ S.toDomSeq.sc x) ^ 2)⁻¹

lemma omegaL_nonneg (S : Lattices.SeqDom) (x : Site (SequenceAverages.N0 S)) : 0 ≤ omegaL S x := by
  unfold omegaL; positivity

/-- **The weighted error is at most `N‖a⁻¹A‖²`**: `Σ_xω(x)Σ_ν‖a₀A_ν(x)‖² ≤ N·wnorm(A)`. -/
lemma omegaL_wnorm (S : Lattices.SeqDom) (A : Form1 N (SequenceAverages.N0 S)) :
    ∑ x, ∑ ν, omegaL S x * ‖(((SequenceAverages.a0 S : ℝ) : ℂ) • A) ν x‖ ^ 2 ≤ N * wnorm S A := by
  unfold wnorm
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have ha0 : 0 < SequenceAverages.a0 S := SequenceAverages.a0_pos S
  have hL : 0 < (S.L : ℝ) ^ S.toDomSeq.sc x := pow_pos (by exact_mod_cast S.Lpos) _
  have hv : WalkLocal.vectorBlockSpacing S x = SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc x := rfl
  have hterm : ∀ ν, omegaL S x * ‖(((SequenceAverages.a0 S : ℝ) : ℂ) • A) ν x‖ ^ 2 ≤
      N * (SequenceAverages.a0 S ^ 4 * (WalkLocal.vectorBlockSpacing S x ^ 2)⁻¹ * hs2 (A ν x)) := fun ν => by
    rw [Pi.smul_apply, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0, hv]
    have h1 := norm_sq_le_hs2 (A ν x)
    have e : N * (SequenceAverages.a0 S ^ 4 * ((SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc x) ^ 2)⁻¹ *
        hs2 (A ν x)) = omegaL S x * SequenceAverages.a0 S ^ 2 * (N * hs2 (A ν x)) := by
      unfold omegaL; field_simp
    rw [e, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (mul_nonneg (omegaL_nonneg S x) (sq_nonneg _))
  calc ∑ ν, omegaL S x * ‖(((SequenceAverages.a0 S : ℝ) : ℂ) • A) ν x‖ ^ 2
      ≤ ∑ ν, N * (SequenceAverages.a0 S ^ 4 * (WalkLocal.vectorBlockSpacing S x ^ 2)⁻¹ * hs2 (A ν x)) :=
        Finset.sum_le_sum fun ν _ => hterm ν
    _ = N * (SequenceAverages.a0 S ^ 4 * (WalkLocal.vectorBlockSpacing S x ^ 2)⁻¹ * ∑ i, hs2 (A i x)) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]

/-! ### The line averages at `id` -/

lemma Bq_oneC_succ (h m k j : ℕ) (B : Form1 N (nn h m k 0)) :
    Bq h m k oneC (j + 1) B = tstep h m k j (Bq h m k oneC j B) := by
  funext κ y
  have hQ := Qlin_oneC (N := N) (up h m k j y) κ h
  simp only [Bq, tstep, Pi.smul_apply, Qcomp_succ, LinearMap.comp_apply, Qstep_apply, LevelsBridge.mpow_oneC,
    map_smul]
  rw [← hQ, ContinuousLinearMap.smul_apply, smul_smul]
  congr 1

lemma Bq_zero (h m k : ℕ) (U : Config N (nn h m k 0)) (B : Form1 N (nn h m k 0)) : Bq h m k U 0 B = B := by
  simp [Bq]

/-- **The localised energy of the averages at `id`**: `|∂(LʲQ_j(id)B)(p')|² ≤ Σ_qw_j(p', q)|∂B(q)|²`. -/
lemma circ_Bq_le (h m k j : ℕ) (hjk : j ≤ k) (B : Form1 N (nn h m k 0)) (p : Pl h m k j) :
    hs2 (circ (Bq h m k oneC j B) p.1 p.2.1 p.2.2) ≤
      ∑ q : Pl h m k 0, wLoc h m k j p q * hs2 (circ B q.1 q.2.1 q.2.2) := by
  have := circ_le_wLoc h m k (fun l => Bq h m k oneC l B) (fun l _ => Bq_oneC_succ h m k l B) j hjk p
  simpa only [Bq_zero] using this

/-- **The flat circulation at a plaquette of `T^{(0)}`** ((4f)): if `U^w = e^{iX}` on the two bonds from `x` with
`‖X‖ ≤ s ≤ 1/32`, then `|∂(Ad_wA)(p)|² ≤ (1 + θ)|aD_UA(p)|² + (1 + θ⁻¹)·72(s²‖A‖² + s²‖A‖²)` with `s² ≤ t'²ω`. -/
lemma flat_plaq_le {n : ℕ} [NeZero n] (G : GaugeGroup N) (hN : 0 < N) (a : ℂ) (ha : a ≠ 0) (U : Config N n)
    {w : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hw : ∀ x, w x ∈ G.carrier) (A X : Form1 N n) (μ ν : Fin 4)
    (x : Site n) {s t' ω1 ω2 θ : ℝ} (hθ : 0 < θ)
    (h1 : U.gauge w μ x = moveC (oneC (N := N)) X μ x) (h2 : U.gauge w ν x = moveC (oneC (N := N)) X ν x)
    (hX1 : ‖X μ x‖ ≤ s) (hX2 : ‖X ν x‖ ≤ s) (hs : s ≤ 1 / 32) (hs1 : s ^ 2 ≤ t' ^ 2 * ω1)
    (hs2' : s ^ 2 ≤ t' ^ 2 * ω2) :
    hs2 (circ (AdF1 w A) μ ν x) ≤ (1 + θ) * hs2 (a • D1 a U A μ ν x) +
      (1 + θ⁻¹) * (72 * t' ^ 2 * (ω1 * ‖A ν (x + unit n μ)‖ ^ 2 + ω2 * ‖A μ (x + unit n ν)‖ ^ 2)) := by
  have hc := circ_D1_compare a ha (U.gauge w) (AdF1 w A) μ ν x (Xμ := X μ x) (Xν := X ν x)
    (by rw [h1]; simp [moveC, oneC]) (by rw [h2]; simp [moveC, oneC]) (hX1.trans hs) (hX2.trans hs)
  have hA1 : ‖AdF1 w A ν (x + unit n μ)‖ = ‖A ν (x + unit n μ)‖ := SmallPlaquettes.norm_Ad_unitary G (hw _) _
  have hA2 : ‖AdF1 w A μ (x + unit n ν)‖ = ‖A μ (x + unit n ν)‖ := SmallPlaquettes.norm_Ad_unitary G (hw _) _
  rw [hA1, hA2] at hc
  have hD : a • D1 a (U.gauge w) (AdF1 w A) μ ν x = Ad (w x) (a • D1 a U A μ ν x) := by
    rw [D1_gauge]; simp only [AdF2, Ad_smul]
  have hDn : hs2 (a • D1 a (U.gauge w) (AdF1 w A) μ ν x) = hs2 (a • D1 a U A μ ν x) := by
    rw [hD]; exact SFBounds.hs2_Ad_unitary (G.unitary _ (hw x)) _
  have e : circ (AdF1 w A) μ ν x = a • D1 a (U.gauge w) (AdF1 w A) μ ν x +
      (circ (AdF1 w A) μ ν x - a • D1 a (U.gauge w) (AdF1 w A) μ ν x) := by abel
  rw [e]
  refine (hs2_add_theta _ _ hθ).trans ?_
  rw [hDn]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (hs2_le_sq hN _).trans ?_
  rw [norm_sub_rev]
  set a1 := ‖A ν (x + unit n μ)‖
  set a2 := ‖A μ (x + unit n ν)‖
  have ha1 : 0 ≤ a1 := norm_nonneg _
  have ha2 : 0 ≤ a2 := norm_nonneg _
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hX1
  have hb : ‖a • D1 a (U.gauge w) (AdF1 w A) μ ν x - circ (AdF1 w A) μ ν x‖ ≤ 6 * s * a1 + 6 * s * a2 := by
    refine hc.trans ?_
    have := mul_le_mul_of_nonneg_right hX1 ha1
    have := mul_le_mul_of_nonneg_right hX2 ha2
    nlinarith
  have hn0 := norm_nonneg (a • D1 a (U.gauge w) (AdF1 w A) μ ν x - circ (AdF1 w A) μ ν x)
  calc ‖a • D1 a (U.gauge w) (AdF1 w A) μ ν x - circ (AdF1 w A) μ ν x‖ ^ 2 ≤ (6 * s * a1 + 6 * s * a2) ^ 2 :=
        pow_le_pow_left₀ hn0 hb 2
    _ ≤ 72 * (s ^ 2 * a1 ^ 2) + 72 * (s ^ 2 * a2 ^ 2) := by nlinarith [sq_nonneg (s * a1 - s * a2)]
    _ ≤ 72 * (t' ^ 2 * ω1 * a1 ^ 2) + 72 * (t' ^ 2 * ω2 * a2 ^ 2) := by
        have := mul_le_mul_of_nonneg_right hs1 (sq_nonneg a1)
        have := mul_le_mul_of_nonneg_right hs2' (sq_nonneg a2)
        nlinarith
    _ = 72 * t' ^ 2 * (ω1 * a1 ^ 2 + ω2 * a2 ^ 2) := by ring

/-! ### The gauge of a plaquette: the regions of its bonds and the supports of its weights lie in `R(p')` -/

lemma two_Hs (h : ℕ) : ∀ j, 2 * Hs h j + 1 = (2 * h + 1) ^ j
  | 0 => by simp [Hs]
  | j + 1 => by
      simp only [Hs]
      rw [pow_succ, ← two_Hs h j]
      ring

lemma Lz_pow_Hs (h j : ℕ) : Lz h ^ j = 2 * (Hs h j : ℤ) + 1 := by
  have := two_Hs h j
  unfold Lz
  exact_mod_cast this.symm

lemma Hw_eq_Hs (h j : ℕ) : Hw h j 0 = (Hs h j : ℤ) := by
  have e := two_Hw h j 0
  rw [pow_zero, Lz_pow_Hs] at e
  linarith

lemma inRp_ofs {n : ℕ} [NeZero n] {H : ℕ} (hn : 4 * H + 4 ≤ n) (y₀ : Site n) {μ ν : Fin 4} {v : Fin 4 → ℤ}
    (hv : LatticePaths.InBox (loR H) (hiR H μ ν) v) : InRp y₀ H μ ν (ofs y₀ v) := by
  unfold InRp
  have hn' : (4 * H + 4 : ℤ) ≤ n := by exact_mod_cast hn
  rw [rep_ofs y₀ H fun σ => by
    have := hv σ
    simp only [loR, hiR] at this
    constructor
    · exact this.1
    · split_ifs at this <;> linarith [this.2]]
  exact hv

lemma box_of_region {H : ℕ} {μ ν κ : Fin 4} (hμν : μ ≠ ν) {e : Fin 4 → ℤ}
    (hcase : (κ = μ ∧ (e = 0 ∨ e = Pi.single ν 1)) ∨ (κ = ν ∧ (e = 0 ∨ e = Pi.single μ 1)))
    {x' : Fin 4 → ℤ} (hx : ∀ σ, -(H : ℤ) ≤ x' σ ∧ x' σ ≤ (if σ = κ then 2 * (H : ℤ) + 1 else 0) + H) :
    LatticePaths.InBox (loR H) (hiR H μ ν) ((2 * (H : ℤ) + 1) • e + x') := by
  intro σ
  have hx' := hx σ
  simp only [loR, hiR, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h1 : σ = μ
  · subst h1
    have h2 : σ ≠ ν := hμν
    rcases hcase with ⟨rfl, he⟩ | ⟨rfl, he⟩
    · rcases he with rfl | rfl
      · simp only [if_true] at hx'; simp only [Pi.zero_apply, mul_zero, zero_add, true_or, if_true]
        constructor <;> linarith [hx'.1, hx'.2]
      · simp only [if_true] at hx'
        simp only [Pi.single_eq_of_ne h2, mul_zero, zero_add, true_or, if_true]
        constructor <;> linarith [hx'.1, hx'.2]
    · simp only [if_neg h2, zero_add] at hx'
      rcases he with rfl | rfl
      · simp only [Pi.zero_apply, mul_zero, zero_add, true_or, if_true]; constructor <;> linarith [hx'.1, hx'.2]
      · simp only [Pi.single_eq_same, mul_one, true_or, if_true]; constructor <;> linarith [hx'.1, hx'.2]
  · by_cases h2 : σ = ν
    · subst h2
      rcases hcase with ⟨rfl, he⟩ | ⟨rfl, he⟩
      · simp only [if_neg h1, zero_add] at hx'
        rcases he with rfl | rfl
        · simp only [Pi.zero_apply, mul_zero, zero_add, or_true, if_true]; constructor <;> linarith [hx'.1, hx'.2]
        · simp only [Pi.single_eq_same, mul_one, or_true, if_true]; constructor <;> linarith [hx'.1, hx'.2]
      · simp only [if_true] at hx'
        rcases he with rfl | rfl
        · simp only [Pi.zero_apply, mul_zero, zero_add, or_true, if_true]; constructor <;> linarith [hx'.1, hx'.2]
        · simp only [Pi.single_eq_of_ne h1, mul_zero, zero_add, or_true, if_true]
          constructor <;> linarith [hx'.1, hx'.2]
    · have hσκ : σ ≠ κ := by rcases hcase with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
      simp only [if_neg hσκ, zero_add] at hx'
      have he : e σ = 0 := by
        rcases hcase with ⟨-, rfl | rfl⟩ | ⟨-, rfl | rfl⟩
        · rfl
        · exact Pi.single_eq_of_ne h2 _
        · rfl
        · exact Pi.single_eq_of_ne h1 _
      simp only [he, mul_zero, zero_add, if_neg (not_or.2 ⟨h1, h2⟩)]
      exact hx'

/-- **The regions of the bonds of `p_{μν}(y)` lie in `R(p')`.** -/
lemma plaqBond_region (h m k j : ℕ) (hjk : j ≤ k) {μ ν : Fin 4} (hμν : μ ≠ ν) {y : Site (nn h m k j)} {κ : Fin 4}
    {z : Site (nn h m k j)} (hb : PlaqBond μ ν y κ z) (hn : 4 * Hs h j + 4 ≤ nn h m k 0) (x' : Fin 4 → ℤ)
    (hx : Rg h j κ 0 x') :
    InRp (ups h m k j y) (Hs h j) μ ν (img h (LevelsBridge.baseOf h m k (cOf h m k z) j 0) 0 x') := by
  rw [← ups_eq_baseOf h m k j hjk z, img_zero_eq]
  obtain ⟨e, hz, hcase⟩ : ∃ e : Fin 4 → ℤ, z = ofs y e ∧
      ((κ = μ ∧ (e = 0 ∨ e = Pi.single ν 1)) ∨ (κ = ν ∧ (e = 0 ∨ e = Pi.single μ 1))) := by
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, (ofs_zero _).symm, Or.inl ⟨rfl, Or.inl rfl⟩⟩
    · refine ⟨Pi.single μ 1, ?_, Or.inr ⟨rfl, Or.inr rfl⟩⟩
      rw [show (Pi.single μ 1 : Fin 4 → ℤ) = 0 + Pi.single μ 1 by rw [zero_add], ofs_add_single, ofs_zero, one_smul]
    · refine ⟨Pi.single ν 1, ?_, Or.inl ⟨rfl, Or.inr rfl⟩⟩
      rw [show (Pi.single ν 1 : Fin 4 → ℤ) = 0 + Pi.single ν 1 by rw [zero_add], ofs_add_single, ofs_zero, one_smul]
    · exact ⟨0, (ofs_zero _).symm, Or.inr ⟨rfl, Or.inl rfl⟩⟩
  have hu : ups h m k j z = ofs (ups h m k j y) ((((2 * h + 1 : ℕ) : ℤ)) ^ j • e) := by
    rw [ups_eq_upTo, ups_eq_upTo, hz, upTo_ofs h m k j hjk]
  have hsite : ups h m k j z + (fun σ => ((x' σ : ℤ) : ZMod (nn h m k 0))) =
      ofs (ups h m k j y) ((((2 * h + 1 : ℕ) : ℤ)) ^ j • e + x') := by
    rw [hu, ← ofs_ofs]; rfl
  rw [hsite]
  have hL : (((2 * h + 1 : ℕ) : ℤ)) ^ j = 2 * (Hs h j : ℤ) + 1 := by rw [← Lz_pow_Hs]; unfold Lz; push_cast; ring
  rw [hL]
  refine inRp_ofs hn _ (box_of_region hμν hcase fun σ => ?_)
  have := hx σ
  rw [Hw_eq_Hs, Lz_pow_Hs] at this
  simp only [or_self] at this
  exact this

/-- **The supports of the weights of `p_{μν}(y)` lie in `R(p')`**: the plaquettes `q` with `w_j(p', q) ≠ 0` are
`p_{μν}(L^jy + d)`, `d` in the box of `p'`, and their two bonds from the base point lie in `R(p')`. -/
lemma wLoc_support_box (h m k j : ℕ) (hjk : j ≤ k) {μ ν : Fin 4} (hμν : μ ≠ ν) (y : Site (nn h m k j))
    (hn : 4 * Hs h j + 4 ≤ nn h m k 0) (q : Pl h m k 0) (hq : wLoc h m k j (μ, ν, y) q ≠ 0) :
    q.1 = μ ∧ q.2.1 = ν ∧ InRp (ups h m k j y) (Hs h j) μ ν q.2.2 ∧
      InRp (ups h m k j y) (Hs h j) μ ν (q.2.2 + unit _ μ) ∧ InRp (ups h m k j y) (Hs h j) μ ν (q.2.2 + unit _ ν) := by
  obtain ⟨h1, h2, d, hd, hqd⟩ := wLoc_support h m k j hjk (μ, ν, y) q hμν hq
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · rw [hqd, ← ups_eq_upTo]
    refine inRp_ofs hn _ fun σ => ?_
    have := hd σ
    simp only [loR, hiR]
    split_ifs at this ⊢ <;> constructor <;> linarith [this.1, this.2]
  · rw [hqd, ← ups_eq_upTo, ← one_smul ℤ (unit _ μ), ← ofs_add_single]
    refine inRp_ofs hn _ fun σ => ?_
    have := hd σ
    simp only [loR, hiR, Pi.add_apply, Pi.single_apply]
    split_ifs at this ⊢ <;> first | (constructor <;> linarith [this.1, this.2]) | (exfalso; tauto)
  · rw [hqd, ← ups_eq_upTo, ← one_smul ℤ (unit _ ν), ← ofs_add_single]
    refine inRp_ofs hn _ fun σ => ?_
    have := hd σ
    simp only [loR, hiR, Pi.add_apply, Pi.single_apply]
    split_ifs at this ⊢ <;> first | (constructor <;> linarith [this.1, this.2]) | (exfalso; tauto)

/-- **The gauge of a plaquette** ((4a) with the regions and the supports): the axial gauge `w` from `L^jy` on `R(p')`
(`plaq_axial_gauge`) gives `U^w = e^{iX}` with `‖X‖ ≤ t'L^{-j}` on the regions of the four bonds of `p'` and on the two
bonds from the base point of every plaquette `q` with `w_j(p', q) ≠ 0`, whose ends lie in `R(p')`. -/
theorem plaq_gauge_hyps (h : ℕ) (G : GaugeGroup N) (hGc : IsClosed G.mats) :
    ∃ rA : ℝ, 0 < rA ∧ ∀ (m k j : ℕ), j ≤ k → ∀ (U : Config N (nn h m k 0)), LatticeKappa.IsGField G U →
      ∀ (μ ν : Fin 4), μ ≠ ν → ∀ (y : Site (nn h m k j)) (α t' : ℝ), 4 * Hs h j + 4 ≤ nn h m k 0 → 0 ≤ α →
      (∀ μ' ν' x, PlaqIn (boxR (ups h m k j y) (loR (Hs h j)) (hiR (Hs h j) μ ν)) μ' ν' x →
        hs (((plaq U μ' ν' x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ α) →
      Real.sqrt N * (8 * Hs h j + 2) * α ≤ rA →
      Real.pi / 2 * (Real.sqrt N * (8 * Hs h j + 2) * α) ≤ t' * ((((2 * h + 1 : ℕ) : ℝ)) ^ j)⁻¹ →
      ∃ X : Form1 N (nn h m k 0),
        (∀ x, axialUR U (ups h m k j y) (Hs h j) x ∈ G.carrier) ∧
        (∀ κ z, PlaqBond μ ν y κ z →
          RegionExpX h m k j (U.gauge (axialUR U (ups h m k j y) (Hs h j))) X t' κ z) ∧
        (∀ q : Pl h m k 0, wLoc h m k j (μ, ν, y) q ≠ 0 →
          U.gauge (axialUR U (ups h m k j y) (Hs h j)) q.1 q.2.2 = moveC (oneC (N := N)) X q.1 q.2.2 ∧
          U.gauge (axialUR U (ups h m k j y) (Hs h j)) q.2.1 q.2.2 = moveC (oneC (N := N)) X q.2.1 q.2.2 ∧
          ‖X q.1 q.2.2‖ ≤ t' * ((((2 * h + 1 : ℕ) : ℝ)) ^ j)⁻¹ ∧
          ‖X q.2.1 q.2.2‖ ≤ t' * ((((2 * h + 1 : ℕ) : ℝ)) ^ j)⁻¹ ∧
          InRp (ups h m k j y) (Hs h j) μ ν (q.2.2 + unit _ q.1) ∧
          InRp (ups h m k j y) (Hs h j) μ ν (q.2.2 + unit _ q.2.1)) := by
  obtain ⟨rA, hrA, hax⟩ := plaq_axial_gauge G hGc
  refine ⟨rA, hrA, ?_⟩
  intro m k j hjk U hU μ ν hμν y α t' hn hα hP hr hb
  obtain ⟨X, hX, hwG, -⟩ := hax U hU (ups h m k j y) (Hs h j) μ ν α hn hα hP hr
  have hbond : ∀ ρ z, InRp (ups h m k j y) (Hs h j) μ ν z → InRp (ups h m k j y) (Hs h j) μ ν (z + unit _ ρ) →
      U.gauge (axialUR U (ups h m k j y) (Hs h j)) ρ z = moveC (oneC (N := N)) X ρ z ∧
        ‖X ρ z‖ ≤ t' * ((((2 * h + 1 : ℕ) : ℝ)) ^ j)⁻¹ := fun ρ z h1 h2 => by
    obtain ⟨-, hn', he⟩ := hX ρ z h1 h2
    exact ⟨by rw [he]; simp [moveC, oneC], hn'.trans hb⟩
  refine ⟨X, hwG, ?_, ?_⟩
  · intro κ z hbz ρ x' _ h1 h2
    have i1 := plaqBond_region h m k j hjk hμν hbz hn x' h1
    have i2 := plaqBond_region h m k j hjk hμν hbz hn _ h2
    have e : img h (LevelsBridge.baseOf h m k (cOf h m k z) j 0) 0 (x' + Lz h ^ 0 • Pi.single ρ 1) =
        img h (LevelsBridge.baseOf h m k (cOf h m k z) j 0) 0 x' + unit _ ρ := by
      rw [img_zero_eq, img_zero_eq]
      funext σ
      simp only [Pi.add_apply, pow_zero, one_smul, unit]
      by_cases hσ : σ = ρ
      · subst hσ; simp only [Pi.single_eq_same]; push_cast; ring
      · simp [Pi.single_eq_of_ne hσ]
    rw [e] at i2
    exact hbond ρ _ i1 i2
  · intro q hq
    obtain ⟨e1, e2, i0, i1, i2⟩ := wLoc_support_box h m k j hjk hμν y hn q hq
    have e1' : q.1 = μ := e1
    have e2' : q.2.1 = ν := e2
    rw [e1', e2']
    exact ⟨(hbond μ _ i0 i1).1, (hbond ν _ i0 i2).1, (hbond μ _ i0 i1).2, (hbond ν _ i0 i2).2, i1, i2⟩

section SeqDomPart

variable (S : Lattices.SeqDom)

set_option hygiene false in
local notation "NF" => SequenceAverages.N0 S
set_option hygiene false in
local notation "hh" => SequenceAverages.hS S

lemma inLat_ups {j : ℕ} (hjk : j ≤ S.k) (y : Site (nn hh S.mT S.k j)) :
    Blocks.InLat S.L j (ups hh S.mT S.k j y) := by
  rw [ups_eq_baseOf hh S.mT S.k j hjk y]
  intro ν
  refine ⟨((y ν).val : ℤ), ?_⟩
  simp only [LevelsBridge.baseOf, cOf, Nat.sub_zero, SFBounds.Lz_hS S]
  push_cast
  ring

lemma ellB_le_Bq {j : ℕ} (hjk : j ≤ S.k) (A : Form1 N NF) (κ : Fin 4) (y : Site (nn hh S.mT S.k j)) :
    ellB hh S.mT S.k j A κ y ≤ ∑ b ∈ SFBounds.Bq S j (ups hh S.mT S.k j y) κ, ‖A b.2 b.1‖ := by
  have := SFBounds.ell1_le_Bq' S hjk (inLat_ups S hjk y) κ (fun ν z => ‖A ν z‖) (fun _ _ => norm_nonneg _)
  unfold ellB
  rw [← ups_eq_baseOf hh S.mT S.k j hjk y]
  simp only [img_zero_eq]
  exact this

/-- **Cauchy–Schwarz on a region**: `(ℓ¹_{region}(A))² ≤ 8L^{4j}Σ_{b ∈ X_c}‖A(b)‖²`. -/
lemma ellB_sq_le {j : ℕ} (hjk : j ≤ S.k) (A : Form1 N NF) (κ : Fin 4) (y : Site (nn hh S.mT S.k j)) :
    ellB hh S.mT S.k j A κ y ^ 2 ≤
      8 * ((S.L : ℝ) ^ j) ^ 4 * ∑ b ∈ SFBounds.Bq S j (ups hh S.mT S.k j y) κ, ‖A b.2 b.1‖ ^ 2 := by
  have h0 := ellB_nonneg hh S.mT S.k j A κ y
  have h1 := ellB_le_Bq S hjk A κ y
  have hcs := sq_sum_le_card_mul_sum_sq (s := SFBounds.Bq S j (ups hh S.mT S.k j y) κ)
    (f := fun b => ‖A b.2 b.1‖)
  have hc := SFBounds.card_Bq S hjk (inLat_ups S hjk y) κ
  have hc' : ((SFBounds.Bq S j (ups hh S.mT S.k j y) κ).card : ℝ) ≤ 8 * ((S.L : ℝ) ^ j) ^ 4 := by
    exact_mod_cast hc
  have hs0 : 0 ≤ ∑ b ∈ SFBounds.Bq S j (ups hh S.mT S.k j y) κ, ‖A b.2 b.1‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => by positivity
  calc ellB hh S.mT S.k j A κ y ^ 2 ≤ (∑ b ∈ SFBounds.Bq S j (ups hh S.mT S.k j y) κ, ‖A b.2 b.1‖) ^ 2 :=
        pow_le_pow_left₀ h0 h1 2
    _ ≤ _ := hcs
    _ ≤ _ := mul_le_mul_of_nonneg_right hc' hs0

open Classical in
/-- The blocks of the fine sites of the sites of `T^{(j)}` are disjoint. -/
lemma sum_Blk_ups_le {j : ℕ} (hjk : j ≤ S.k) (G : Site NF → ℝ) (hG : ∀ x, 0 ≤ G x) :
    ∑ y : Site (nn hh S.mT S.k j), ∑ x ∈ SmallFieldBlocks.Blk S.toDomSeq j (ups hh S.mT S.k j y), G x ≤ ∑ x, G x := by
  have e : ∀ y : Site (nn hh S.mT S.k j), ∑ x ∈ SmallFieldBlocks.Blk S.toDomSeq j (ups hh S.mT S.k j y), G x =
      ∑ x, if Blocks.cen S.L j x = ups hh S.mT S.k j y then G x else 0 := fun y => by
    unfold SmallFieldBlocks.Blk; rw [sum_filter]; rfl
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_filter]
  have hcard : (univ.filter fun y : Site (nn hh S.mT S.k j) =>
      Blocks.cen S.L j x = ups hh S.mT S.k j y).card ≤ 1 := by
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    simp only [mem_filter, mem_univ, true_and] at ha hb
    exact ups_injective' hh S.mT S.k j hjk (ha.symm.trans hb)
  rw [Finset.sum_const, nsmul_eq_mul]
  have : ((univ.filter fun y : Site (nn hh S.mT S.k j) =>
      Blocks.cen S.L j x = ups hh S.mT S.k j y).card : ℝ) ≤ 1 := by
    exact_mod_cast hcard
  nlinarith [hG x]

lemma ups_add_unit {j : ℕ} (hjk : j ≤ S.k) (y : Site (nn hh S.mT S.k j)) (κ : Fin 4) :
    ups hh S.mT S.k j (y + unit _ κ) = SFBounds.ynext S j (ups hh S.mT S.k j y) κ := by
  rw [ups_eq_upTo, ups_eq_upTo, upTo_add hh S.mT S.k j hjk, upTo_unit hh S.mT S.k j hjk]
  simp only [SFBounds.ynext, SequenceAverages.L_eq S]
  rw [nsmul_eq_mul, ← smul_eq_mul]
  push_cast
  rfl

/-- **A fine bond lies in the boxes `X_c` of at most two bonds of a direction**:
`Σ_yΣ_{b ∈ X_{(κ, y)}}g(b) ≤ 2Σ_xΣ_νg(x, ν)`. -/
lemma sum_Bq_ups_le {j : ℕ} (hjk : j ≤ S.k) (κ : Fin 4) (g : Fin 4 → Site NF → ℝ) (hg : ∀ ν x, 0 ≤ g ν x) :
    ∑ y : Site (nn hh S.mT S.k j), ∑ b ∈ SFBounds.Bq S j (ups hh S.mT S.k j y) κ, g b.2 b.1 ≤
      2 * ∑ x, ∑ ν, g ν x := by
  classical
  set G : Site NF → ℝ := fun x => ∑ ν, g ν x
  have hG : ∀ x, 0 ≤ G x := fun x => Finset.sum_nonneg fun ν _ => hg ν x
  have hstep : ∀ y : Site (nn hh S.mT S.k j), ∑ b ∈ SFBounds.Bq S j (ups hh S.mT S.k j y) κ, g b.2 b.1 ≤
      ∑ x ∈ SmallFieldBlocks.Blk S.toDomSeq j (ups hh S.mT S.k j y), G x +
        ∑ x ∈ SmallFieldBlocks.Blk S.toDomSeq j (ups hh S.mT S.k j (y + unit _ κ)), G x := fun y => by
    have hsub : SFBounds.Bq S j (ups hh S.mT S.k j y) κ ⊆ SFBounds.Xc S j (ups hh S.mT S.k j y) κ ×ˢ univ :=
      fun b hb => by
        simp only [SFBounds.Bq, mem_filter, mem_product, mem_univ, true_and] at hb
        exact mem_product.2 ⟨hb.1, mem_univ _⟩
    calc ∑ b ∈ SFBounds.Bq S j (ups hh S.mT S.k j y) κ, g b.2 b.1
        ≤ ∑ b ∈ SFBounds.Xc S j (ups hh S.mT S.k j y) κ ×ˢ (univ : Finset (Fin 4)), g b.2 b.1 :=
          sum_le_sum_of_subset_of_nonneg hsub fun b _ _ => hg _ _
      _ = ∑ x ∈ SFBounds.Xc S j (ups hh S.mT S.k j y) κ, G x := by rw [sum_product]
      _ ≤ _ := by
          unfold SFBounds.Xc
          rw [ups_add_unit S hjk y κ]
          have hu := Finset.sum_union_inter (s₁ := SmallFieldBlocks.Blk S.toDomSeq j (ups hh S.mT S.k j y))
            (s₂ := SmallFieldBlocks.Blk S.toDomSeq j (SFBounds.ynext S j (ups hh S.mT S.k j y) κ)) (f := G)
          have h0 : 0 ≤ ∑ x ∈ SmallFieldBlocks.Blk S.toDomSeq j (ups hh S.mT S.k j y) ∩
              SmallFieldBlocks.Blk S.toDomSeq j (SFBounds.ynext S j (ups hh S.mT S.k j y) κ), G x :=
            Finset.sum_nonneg fun x _ => hG x
          linarith
  calc ∑ y : Site (nn hh S.mT S.k j), ∑ b ∈ SFBounds.Bq S j (ups hh S.mT S.k j y) κ, g b.2 b.1
      ≤ ∑ y : Site (nn hh S.mT S.k j), (∑ x ∈ SmallFieldBlocks.Blk S.toDomSeq j (ups hh S.mT S.k j y), G x +
          ∑ x ∈ SmallFieldBlocks.Blk S.toDomSeq j (ups hh S.mT S.k j (y + unit _ κ)), G x) :=
          sum_le_sum fun y _ => hstep y
    _ = ∑ y : Site (nn hh S.mT S.k j), ∑ x ∈ SmallFieldBlocks.Blk S.toDomSeq j (ups hh S.mT S.k j y), G x +
          ∑ y : Site (nn hh S.mT S.k j), ∑ x ∈ SmallFieldBlocks.Blk S.toDomSeq j (ups hh S.mT S.k j y), G x := by
        rw [sum_add_distrib]
        congr 1
        exact Fintype.sum_equiv (Equiv.addRight (unit _ κ)) _ _ fun y => rfl
    _ ≤ ∑ x, G x + ∑ x, G x := add_le_add (sum_Blk_ups_le S hjk G hG) (sum_Blk_ups_le S hjk G hG)
    _ = 2 * ∑ x, ∑ ν, g ν x := by ring

/-! ### One plaquette: the energy inequality -/

/-- The weighted error at a plaquette `q = (μ, ν, x)` of `T^{(0)}`. -/
def errQ (ω : Site NF → ℝ) (A : Form1 N NF) (q : Pl hh S.mT S.k 0) : ℝ :=
  ω (q.2.2 + unit _ q.1) * ‖A q.2.1 (q.2.2 + unit _ q.1)‖ ^ 2 +
    ω (q.2.2 + unit _ q.2.1) * ‖A q.1 (q.2.2 + unit _ q.2.1)‖ ^ 2

/-- The weighted energy in the boxes `X_c` of the four bonds of a plaquette of `T^{(j)}`. -/
def errB (j : ℕ) (ω : Site NF → ℝ) (A : Form1 N NF) (p : Pl hh S.mT S.k j) : ℝ :=
  ∑ b ∈ SFBounds.Bq S j (ups hh S.mT S.k j p.2.2) p.1, ω b.1 * ‖A b.2 b.1‖ ^ 2 +
  ∑ b ∈ SFBounds.Bq S j (ups hh S.mT S.k j (p.2.2 + unit _ p.1)) p.2.1, ω b.1 * ‖A b.2 b.1‖ ^ 2 +
  ∑ b ∈ SFBounds.Bq S j (ups hh S.mT S.k j (p.2.2 + unit _ p.2.1)) p.1, ω b.1 * ‖A b.2 b.1‖ ^ 2 +
  ∑ b ∈ SFBounds.Bq S j (ups hh S.mT S.k j p.2.2) p.2.1, ω b.1 * ‖A b.2 b.1‖ ^ 2

lemma errQ_nonneg {ω : Site NF → ℝ} (hω : ∀ x, 0 ≤ ω x) (A : Form1 N NF) (q : Pl hh S.mT S.k 0) :
    0 ≤ errQ S ω A q := by
  unfold errQ; have := hω (q.2.2 + unit _ q.1); have := hω (q.2.2 + unit _ q.2.1); positivity

lemma errB_nonneg (j : ℕ) {ω : Site NF → ℝ} (hω : ∀ x, 0 ≤ ω x) (A : Form1 N NF) (p : Pl hh S.mT S.k j) :
    0 ≤ errB S j ω A p := by
  unfold errB
  have h : ∀ (s : Finset (Site NF × Fin 4)), 0 ≤ ∑ b ∈ s, ω b.1 * ‖A b.2 b.1‖ ^ 2 := fun s =>
    Finset.sum_nonneg fun b _ => mul_nonneg (hω _) (sq_nonneg _)
  have := h (SFBounds.Bq S j (ups hh S.mT S.k j p.2.2) p.1)
  have := h (SFBounds.Bq S j (ups hh S.mT S.k j (p.2.2 + unit _ p.1)) p.2.1)
  have := h (SFBounds.Bq S j (ups hh S.mT S.k j (p.2.2 + unit _ p.2.1)) p.1)
  have := h (SFBounds.Bq S j (ups hh S.mT S.k j p.2.2) p.2.1)
  linarith

lemma Lcast : ((2 * hh + 1 : ℕ) : ℝ) = (S.L : ℝ) := by exact_mod_cast (SequenceAverages.L_eq S).symm

/-- `L^{-6j}·8L^{4j}Σ_{X_c}‖A‖² ≤ 8Σ_{X_c}ω‖A‖²` where `ω ≥ L^{-2j}` on `X_c`. -/
lemma ellB_sq_weighted {j : ℕ} (hjk : j ≤ S.k) (A : Form1 N NF) (κ : Fin 4) (y : Site (nn hh S.mT S.k j))
    {ω : Site NF → ℝ} (hω : ∀ x ∈ SFBounds.Xc S j (ups hh S.mT S.k j y) κ, (((S.L : ℝ) ^ j) ^ 2)⁻¹ ≤ ω x) :
    ((((((2 * hh + 1 : ℕ) : ℝ)) ^ 3)⁻¹) ^ j) ^ 2 * ellB hh S.mT S.k j A κ y ^ 2 ≤
      8 * ∑ b ∈ SFBounds.Bq S j (ups hh S.mT S.k j y) κ, ω b.1 * ‖A b.2 b.1‖ ^ 2 := by
  rw [Lcast S]
  have hL : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (by exact_mod_cast S.Lpos) _
  have hP : (((S.L : ℝ) ^ 3)⁻¹) ^ j = (((S.L : ℝ) ^ j) ^ 3)⁻¹ := by
    rw [inv_pow, ← pow_mul, ← pow_mul, mul_comm]
  rw [hP]
  have h1 := ellB_sq_le S hjk A κ y
  have h2 : (((S.L : ℝ) ^ j) ^ 3)⁻¹ ^ 2 * (8 * ((S.L : ℝ) ^ j) ^ 4) = 8 * (((S.L : ℝ) ^ j) ^ 2)⁻¹ := by
    field_simp
  have h3 : ∑ b ∈ SFBounds.Bq S j (ups hh S.mT S.k j y) κ, (((S.L : ℝ) ^ j) ^ 2)⁻¹ * ‖A b.2 b.1‖ ^ 2 ≤
      ∑ b ∈ SFBounds.Bq S j (ups hh S.mT S.k j y) κ, ω b.1 * ‖A b.2 b.1‖ ^ 2 :=
    Finset.sum_le_sum fun b hb => by
      have hb' : b.1 ∈ SFBounds.Xc S j (ups hh S.mT S.k j y) κ := by
        simp only [SFBounds.Bq, mem_filter, mem_product, mem_univ, true_and] at hb; exact hb.1
      exact mul_le_mul_of_nonneg_right (hω b.1 hb') (sq_nonneg _)
  calc (((S.L : ℝ) ^ j) ^ 3)⁻¹ ^ 2 * ellB hh S.mT S.k j A κ y ^ 2
      ≤ (((S.L : ℝ) ^ j) ^ 3)⁻¹ ^ 2 *
          (8 * ((S.L : ℝ) ^ j) ^ 4 * ∑ b ∈ SFBounds.Bq S j (ups hh S.mT S.k j y) κ, ‖A b.2 b.1‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 8 * ∑ b ∈ SFBounds.Bq S j (ups hh S.mT S.k j y) κ, (((S.L : ℝ) ^ j) ^ 2)⁻¹ * ‖A b.2 b.1‖ ^ 2 := by
        rw [← mul_assoc, h2, mul_assoc, Finset.mul_sum]
    _ ≤ 8 * ∑ b ∈ SFBounds.Bq S j (ups hh S.mT S.k j y) κ, ω b.1 * ‖A b.2 b.1‖ ^ 2 :=
        mul_le_mul_of_nonneg_left h3 (by norm_num)

/-- **`eq:unit-circulations` at one plaquette** (step 4 of `thm:unit-lattice`(i)): under the gauge `w` of the
plaquette `p` of `T^{(j)}` (`U^w = e^{iX}` with `‖X‖ ≤ t'L^{-j}` on the regions of its bonds and at the plaquettes of
`T^{(0)}` where its weights do not vanish) and `ω ≥ L^{-2j}` there,
`|∂_V B(p)|² ≤ (1 + θ)²Σ_qw_j(p, q)|aD_UA(q)|² + θ⁻¹t'²(288Σ_qw_j(p, q)err(q) + K·err_X(p))`. -/
theorem plaq_energy (h : ℕ) (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (hh1 : 1 ≤ h) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ S : Lattices.SeqDom, SequenceAverages.hS S = h →
      ∀ j, j ≤ S.k → (∀ l, 4 * hh + 4 ≤ nn hh S.mT S.k l) →
      ∀ (a : ℂ), a ≠ 0 → ∀ (U : Config N NF) (A X : Form1 N NF) (w : Site NF → (Matrix (Fin N) (Fin N) ℂ)ˣ)
        (t' θ : ℝ) (ω : Site NF → ℝ) (p : Pl hh S.mT S.k j),
      (∀ x, w x ∈ G.carrier) → (∀ x, 0 ≤ ω x) →
      (∀ κ z, PlaqBond p.1 p.2.1 p.2.2 κ z → RegionExpX hh S.mT S.k j (U.gauge w) X t' κ z ∧
        QGood1 hh S.mT S.k U j κ z) →
      (∀ q : Pl hh S.mT S.k 0, wLoc hh S.mT S.k j p q ≠ 0 →
        U.gauge w q.1 q.2.2 = moveC (oneC (N := N)) X q.1 q.2.2 ∧
        U.gauge w q.2.1 q.2.2 = moveC (oneC (N := N)) X q.2.1 q.2.2 ∧
        ‖X q.1 q.2.2‖ ≤ t' * ((S.L : ℝ) ^ j)⁻¹ ∧ ‖X q.2.1 q.2.2‖ ≤ t' * ((S.L : ℝ) ^ j)⁻¹ ∧
        (((S.L : ℝ) ^ j) ^ 2)⁻¹ ≤ ω (q.2.2 + unit _ q.1) ∧ (((S.L : ℝ) ^ j) ^ 2)⁻¹ ≤ ω (q.2.2 + unit _ q.2.1)) →
      (∀ κ z, PlaqBond p.1 p.2.1 p.2.2 κ z →
        ∀ x ∈ SFBounds.Xc S j (ups hh S.mT S.k j z) κ, (((S.L : ℝ) ^ j) ^ 2)⁻¹ ≤ ω x) →
      0 ≤ t' → t' ≤ c → 0 < θ → θ ≤ 1 →
      hs2 (circV (Vq hh S.mT S.k U j) p.1 p.2.1 p.2.2 (Bq hh S.mT S.k U j A)) ≤
        (1 + θ) ^ 2 * ∑ q : Pl hh S.mT S.k 0, wLoc hh S.mT S.k j p q * hs2 (a • D1 a U A q.1 q.2.1 q.2.2) +
          θ⁻¹ * t' ^ 2 * (288 * ∑ q : Pl hh S.mT S.k 0, wLoc hh S.mT S.k j p q * errQ S ω A q +
            K * errB S j ω A p) := by
  obtain ⟨c0, K1, hc0, hK1, hpc⟩ := plaq_compare h G hGc hN hh1
  refine ⟨min c0 (1 / 32), 64 * K1 ^ 2, lt_min hc0 (by norm_num), by positivity, ?_⟩
  intro S hSh j hjk hn a ha U A X w t' θ ω p hw hω hyp4 hypQ hypB ht0 htc hθ hθ1
  subst hSh
  have hN0 : 0 < N := by omega
  have htc0 : t' ≤ c0 := htc.trans (min_le_left _ _)
  have ht32 : t' ≤ 1 / 32 := htc.trans (min_le_right _ _)
  have hL1 : (1 : ℝ) ≤ (S.L : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hL0 : (0 : ℝ) < (S.L : ℝ) ^ j := by linarith
  have hcmp := hpc S.mT S.k j hjk hn U w A X t' p.1 p.2.1 p.2.2 hw hyp4 ht0 htc0
  -- the split into the flat part and the error
  set Wc := circ (Bq hh S.mT S.k oneC j (AdF1 w A)) p.1 p.2.1 p.2.2
  set E := circV (Vq hh S.mT S.k U j) p.1 p.2.1 p.2.2 (Bq hh S.mT S.k U j A) - Ad (w (ups hh S.mT S.k j p.2.2))⁻¹ Wc
  have hsplit : circV (Vq hh S.mT S.k U j) p.1 p.2.1 p.2.2 (Bq hh S.mT S.k U j A) =
      Ad (w (ups hh S.mT S.k j p.2.2))⁻¹ Wc + E := by simp only [E]; abel
  have hAd : hs2 (Ad (w (ups hh S.mT S.k j p.2.2))⁻¹ Wc) = hs2 Wc :=
    SFBounds.hs2_Ad_unitary (G.unitary _ (G.carrier.inv_mem (hw _))) _
  -- the flat part
  have hflat : hs2 Wc ≤ ∑ q : Pl hh S.mT S.k 0, wLoc hh S.mT S.k j p q *
      ((1 + θ) * hs2 (a • D1 a U A q.1 q.2.1 q.2.2) + (1 + θ⁻¹) * (72 * t' ^ 2 * errQ S ω A q)) := by
    refine (circ_Bq_le hh S.mT S.k j hjk (AdF1 w A) p).trans (Finset.sum_le_sum fun q _ => ?_)
    by_cases hq : wLoc hh S.mT S.k j p q = 0
    · rw [hq, zero_mul, zero_mul]
    obtain ⟨g1, g2, x1, x2, o1, o2⟩ := hypQ q hq
    have hs0 : 0 ≤ t' * ((S.L : ℝ) ^ j)⁻¹ := by positivity
    have hs32 : t' * ((S.L : ℝ) ^ j)⁻¹ ≤ 1 / 32 :=
      (mul_le_of_le_one_right ht0 (inv_le_one_of_one_le₀ hL1)).trans ht32
    have hsq : (t' * ((S.L : ℝ) ^ j)⁻¹) ^ 2 = t' ^ 2 * (((S.L : ℝ) ^ j) ^ 2)⁻¹ := by rw [mul_pow, inv_pow]
    have hs1 : (t' * ((S.L : ℝ) ^ j)⁻¹) ^ 2 ≤ t' ^ 2 * ω (q.2.2 + unit _ q.1) := by
      rw [hsq]; exact mul_le_mul_of_nonneg_left o1 (sq_nonneg _)
    have hs2' : (t' * ((S.L : ℝ) ^ j)⁻¹) ^ 2 ≤ t' ^ 2 * ω (q.2.2 + unit _ q.2.1) := by
      rw [hsq]; exact mul_le_mul_of_nonneg_left o2 (sq_nonneg _)
    have := flat_plaq_le G hN0 a ha U hw A X q.1 q.2.1 q.2.2 hθ g1 g2 x1 x2 hs32 hs1 hs2'
    exact mul_le_mul_of_nonneg_left this (wLoc_nonneg _ _ _ _ _ _)
  -- the error
  set P : ℝ := ((((((2 * hh + 1 : ℕ) : ℝ)) ^ 3)⁻¹) ^ j) with hPdef
  have hP0 : 0 ≤ P := by positivity
  set e1 := ellB hh S.mT S.k j A p.1 p.2.2
  set e2 := ellB hh S.mT S.k j A p.2.1 (p.2.2 + unit _ p.1)
  set e3 := ellB hh S.mT S.k j A p.1 (p.2.2 + unit _ p.2.1)
  set e4 := ellB hh S.mT S.k j A p.2.1 p.2.2
  have he0 : 0 ≤ e1 + e2 + e3 + e4 := by
    have := ellB_nonneg hh S.mT S.k j A p.1 p.2.2
    have := ellB_nonneg hh S.mT S.k j A p.2.1 (p.2.2 + unit _ p.1)
    have := ellB_nonneg hh S.mT S.k j A p.1 (p.2.2 + unit _ p.2.1)
    have := ellB_nonneg hh S.mT S.k j A p.2.1 p.2.2
    linarith
  have hw1 := ellB_sq_weighted S hjk A p.1 p.2.2 (hypB p.1 p.2.2 (plaqBond_1 _ _ _))
  have hw2 := ellB_sq_weighted S hjk A p.2.1 (p.2.2 + unit _ p.1) (hypB _ _ (plaqBond_2 _ _ _))
  have hw3 := ellB_sq_weighted S hjk A p.1 (p.2.2 + unit _ p.2.1) (hypB _ _ (plaqBond_3 _ _ _))
  have hw4 := ellB_sq_weighted S hjk A p.2.1 p.2.2 (hypB _ _ (plaqBond_4 _ _ _))
  have hPS : P ^ 2 * (e1 + e2 + e3 + e4) ^ 2 ≤ 32 * errB S j ω A p := by
    have h4 : (e1 + e2 + e3 + e4) ^ 2 ≤ 4 * (e1 ^ 2 + e2 ^ 2 + e3 ^ 2 + e4 ^ 2) := by
      nlinarith [sq_nonneg (e1 - e2), sq_nonneg (e1 - e3), sq_nonneg (e1 - e4), sq_nonneg (e2 - e3),
        sq_nonneg (e2 - e4), sq_nonneg (e3 - e4)]
    have hP2 : 0 ≤ P ^ 2 := sq_nonneg _
    calc P ^ 2 * (e1 + e2 + e3 + e4) ^ 2 ≤ P ^ 2 * (4 * (e1 ^ 2 + e2 ^ 2 + e3 ^ 2 + e4 ^ 2)) :=
          mul_le_mul_of_nonneg_left h4 hP2
      _ = 4 * (P ^ 2 * e1 ^ 2 + P ^ 2 * e2 ^ 2 + P ^ 2 * e3 ^ 2 + P ^ 2 * e4 ^ 2) := by ring
      _ ≤ 32 * errB S j ω A p := by unfold errB; linarith
  have hE : hs2 E ≤ 32 * K1 ^ 2 * t' ^ 2 * errB S j ω A p := by
    refine (hs2_le_sq hN0 E).trans ?_
    have hE0 := norm_nonneg E
    have hcmp' : ‖E‖ ≤ K1 * t' * (P * (e1 + e2 + e3 + e4)) := hcmp
    calc ‖E‖ ^ 2 ≤ (K1 * t' * (P * (e1 + e2 + e3 + e4))) ^ 2 := pow_le_pow_left₀ hE0 hcmp' 2
      _ = K1 ^ 2 * t' ^ 2 * (P ^ 2 * (e1 + e2 + e3 + e4) ^ 2) := by ring
      _ ≤ K1 ^ 2 * t' ^ 2 * (32 * errB S j ω A p) := mul_le_mul_of_nonneg_left hPS (by positivity)
      _ = 32 * K1 ^ 2 * t' ^ 2 * errB S j ω A p := by ring
  -- the sum
  rw [hsplit]
  refine (hs2_add_theta _ _ hθ).trans ?_
  rw [hAd]
  set F := ∑ q : Pl hh S.mT S.k 0, wLoc hh S.mT S.k j p q * hs2 (a • D1 a U A q.1 q.2.1 q.2.2)
  set Rq := ∑ q : Pl hh S.mT S.k 0, wLoc hh S.mT S.k j p q * errQ S ω A q
  have hRq0 : 0 ≤ Rq := Finset.sum_nonneg fun q _ =>
    mul_nonneg (wLoc_nonneg _ _ _ _ _ _) (errQ_nonneg S hω A q)
  have hB0 := errB_nonneg S j hω A p
  have hfl : hs2 Wc ≤ (1 + θ) * F + (1 + θ⁻¹) * (72 * t' ^ 2 * Rq) := by
    refine hflat.trans (le_of_eq ?_)
    simp only [F, Rq, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    refine congrArg₂ _ (Finset.sum_congr rfl fun q _ => by ring) (Finset.sum_congr rfl fun q _ => by ring)
  have hθi : 1 ≤ θ⁻¹ := one_le_inv₀ hθ |>.2 hθ1
  have hθθ : θ ≤ θ⁻¹ := hθ1.trans hθi
  have hc1 : (1 + θ) * (1 + θ⁻¹) ≤ 4 * θ⁻¹ := by
    have : (1 + θ) * (1 + θ⁻¹) = 2 + θ + θ⁻¹ := by field_simp; ring
    rw [this]; linarith
  have hc2 : 1 + θ⁻¹ ≤ 2 * θ⁻¹ := by linarith
  have ht2 : 0 ≤ t' ^ 2 := sq_nonneg _
  have hF0 : 0 ≤ F := Finset.sum_nonneg fun q _ => mul_nonneg (wLoc_nonneg _ _ _ _ _ _) (hs2_nonneg _)
  calc (1 + θ) * hs2 Wc + (1 + θ⁻¹) * hs2 E
      ≤ (1 + θ) * ((1 + θ) * F + (1 + θ⁻¹) * (72 * t' ^ 2 * Rq)) +
          (1 + θ⁻¹) * (32 * K1 ^ 2 * t' ^ 2 * errB S j ω A p) :=
        add_le_add (mul_le_mul_of_nonneg_left hfl (by linarith))
          (mul_le_mul_of_nonneg_left hE (by positivity))
    _ = (1 + θ) ^ 2 * F + ((1 + θ) * (1 + θ⁻¹)) * (72 * t' ^ 2 * Rq) +
          (1 + θ⁻¹) * (32 * K1 ^ 2 * t' ^ 2 * errB S j ω A p) := by ring
    _ ≤ (1 + θ) ^ 2 * F + (4 * θ⁻¹) * (72 * t' ^ 2 * Rq) +
          (2 * θ⁻¹) * (32 * K1 ^ 2 * t' ^ 2 * errB S j ω A p) := by
        have h1 := mul_le_mul_of_nonneg_right hc1 (by positivity : 0 ≤ 72 * t' ^ 2 * Rq)
        have h2 := mul_le_mul_of_nonneg_right hc2 (by positivity : 0 ≤ 32 * K1 ^ 2 * t' ^ 2 * errB S j ω A p)
        linarith
    _ = (1 + θ) ^ 2 * F + θ⁻¹ * t' ^ 2 * (288 * Rq + 64 * K1 ^ 2 * errB S j ω A p) := by ring

/-! ### The sum over the plaquettes -/

lemma sum_shift {n : ℕ} [NeZero n] (e : Site n) (f : Site n → ℝ) : ∑ x, f (x + e) = ∑ x, f x :=
  Fintype.sum_equiv (Equiv.addRight e) _ _ fun _ => rfl

/-- `Σ_q err(q) = 8Σ_xΣ_νω(x)‖A_ν(x)‖²`. -/
lemma sum_errQ (ω : Site NF → ℝ) (A : Form1 N NF) :
    ∑ q : Pl hh S.mT S.k 0, errQ S ω A q = 8 * ∑ x, ∑ ν, ω x * ‖A ν x‖ ^ 2 := by
  simp only [errQ, Fintype.sum_prod_type, Finset.sum_add_distrib]
  have e1 : ∀ μ ν : Fin 4, ∑ x : Site NF, ω (x + unit _ μ) * ‖A ν (x + unit _ μ)‖ ^ 2 =
      ∑ x, ω x * ‖A ν x‖ ^ 2 := fun μ ν => sum_shift (unit _ μ) (fun x => ω x * ‖A ν x‖ ^ 2)
  have e2 : ∀ μ ν : Fin 4, ∑ x : Site NF, ω (x + unit _ ν) * ‖A μ (x + unit _ ν)‖ ^ 2 =
      ∑ x, ω x * ‖A μ x‖ ^ 2 := fun μ ν => sum_shift (unit _ ν) (fun x => ω x * ‖A μ x‖ ^ 2)
  simp only [e1, e2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_comm (s := (univ : Finset (Site NF)))]
  simp only [← Finset.mul_sum]
  ring

/-- `Σ_{p'}err_X(p') ≤ 128Σ_xΣ_νω(x)‖A_ν(x)‖²` (`sum_Bq_ups_le` for the four bonds). -/
lemma sum_errB_le {j : ℕ} (hjk : j ≤ S.k) {ω : Site NF → ℝ} (hω : ∀ x, 0 ≤ ω x) (A : Form1 N NF) :
    ∑ p : Pl hh S.mT S.k j, errB S j ω A p ≤ 128 * ∑ x, ∑ ν, ω x * ‖A ν x‖ ^ 2 := by
  set g : Fin 4 → Site NF → ℝ := fun ν x => ω x * ‖A ν x‖ ^ 2
  have hg : ∀ ν x, 0 ≤ g ν x := fun ν x => mul_nonneg (hω x) (sq_nonneg _)
  have hB := fun κ => sum_Bq_ups_le S hjk κ g hg
  have hsh : ∀ (e : Site (nn hh S.mT S.k j)) (κ : Fin 4),
      ∑ y : Site (nn hh S.mT S.k j), ∑ b ∈ SFBounds.Bq S j (ups hh S.mT S.k j (y + e)) κ, g b.2 b.1 =
        ∑ y : Site (nn hh S.mT S.k j), ∑ b ∈ SFBounds.Bq S j (ups hh S.mT S.k j y) κ, g b.2 b.1 := fun e κ =>
    sum_shift e (fun y => ∑ b ∈ SFBounds.Bq S j (ups hh S.mT S.k j y) κ, g b.2 b.1)
  have hp : ∀ μ ν : Fin 4, ∑ y : Site (nn hh S.mT S.k j), errB S j ω A (μ, ν, y) ≤
      8 * ∑ x, ∑ ν, ω x * ‖A ν x‖ ^ 2 := fun μ ν => by
    simp only [errB, Finset.sum_add_distrib]
    have h1 := hB μ
    have h2 := hB ν
    have e2 := hsh (unit _ μ) ν
    have e3 := hsh (unit _ ν) μ
    simp only [g] at h1 h2 e2 e3
    rw [e2, e3]
    linarith
  rw [Fintype.sum_prod_type]
  calc ∑ μ : Fin 4, ∑ q : Fin 4 × Site (nn hh S.mT S.k j), errB S j ω A (μ, q)
      = ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ y : Site (nn hh S.mT S.k j), errB S j ω A (μ, ν, y) := by
        simp only [Fintype.sum_prod_type]
    _ ≤ ∑ μ : Fin 4, ∑ ν : Fin 4, 8 * ∑ x, ∑ ν, ω x * ‖A ν x‖ ^ 2 :=
        Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => hp μ ν
    _ = 128 * ∑ x, ∑ ν, ω x * ‖A ν x‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **`eq:unit-circulations`** (step 4 of `thm:unit-lattice`(i)): for a set `P` of plaquettes of `T^{(j)}`, each with
its gauge `w_p` and field `X_p` as in `plaq_energy`,
`Σ_{p' ∈ P}|∂_VB(p')|² ≤ (1 + θ)²Σ_q|aD_UA(q)|² + Kθ⁻¹t'²Σ_xω(x)Σ_ν‖A_ν(x)‖²`. -/
theorem circ_sum (h : ℕ) (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (hh1 : 1 ≤ h) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ S : Lattices.SeqDom, SequenceAverages.hS S = h →
      ∀ j, j ≤ S.k → (∀ l, 4 * hh + 4 ≤ nn hh S.mT S.k l) →
      ∀ (a : ℂ), a ≠ 0 → ∀ (U : Config N NF) (A : Form1 N NF) (X : Pl hh S.mT S.k j → Form1 N NF)
        (w : Pl hh S.mT S.k j → Site NF → (Matrix (Fin N) (Fin N) ℂ)ˣ)
        (t' θ : ℝ) (ω : Site NF → ℝ) (Pset : Finset (Pl hh S.mT S.k j)),
      (∀ p ∈ Pset, ∀ x, w p x ∈ G.carrier) → (∀ x, 0 ≤ ω x) →
      (∀ p ∈ Pset, ∀ κ z, PlaqBond p.1 p.2.1 p.2.2 κ z →
        RegionExpX hh S.mT S.k j (U.gauge (w p)) (X p) t' κ z ∧ QGood1 hh S.mT S.k U j κ z) →
      (∀ p ∈ Pset, ∀ q : Pl hh S.mT S.k 0, wLoc hh S.mT S.k j p q ≠ 0 →
        U.gauge (w p) q.1 q.2.2 = moveC (oneC (N := N)) (X p) q.1 q.2.2 ∧
        U.gauge (w p) q.2.1 q.2.2 = moveC (oneC (N := N)) (X p) q.2.1 q.2.2 ∧
        ‖X p q.1 q.2.2‖ ≤ t' * ((S.L : ℝ) ^ j)⁻¹ ∧ ‖X p q.2.1 q.2.2‖ ≤ t' * ((S.L : ℝ) ^ j)⁻¹ ∧
        (((S.L : ℝ) ^ j) ^ 2)⁻¹ ≤ ω (q.2.2 + unit _ q.1) ∧ (((S.L : ℝ) ^ j) ^ 2)⁻¹ ≤ ω (q.2.2 + unit _ q.2.1)) →
      (∀ p ∈ Pset, ∀ κ z, PlaqBond p.1 p.2.1 p.2.2 κ z →
        ∀ x ∈ SFBounds.Xc S j (ups hh S.mT S.k j z) κ, (((S.L : ℝ) ^ j) ^ 2)⁻¹ ≤ ω x) →
      0 ≤ t' → t' ≤ c → 0 < θ → θ ≤ 1 →
      ∑ p ∈ Pset, hs2 (circV (Vq hh S.mT S.k U j) p.1 p.2.1 p.2.2 (Bq hh S.mT S.k U j A)) ≤
        (1 + θ) ^ 2 * ∑ q : Pl hh S.mT S.k 0, hs2 (a • D1 a U A q.1 q.2.1 q.2.2) +
          K * θ⁻¹ * t' ^ 2 * ∑ x, ∑ ν, ω x * ‖A ν x‖ ^ 2 := by
  obtain ⟨c, K, hc, hK, hpe⟩ := plaq_energy h G hGc hN hh1
  refine ⟨c, 2304 + 128 * K, hc, by positivity, ?_⟩
  intro S hSh j hjk hn a ha U A X w t' θ ω Pset hw hω hyp4 hypQ hypB ht0 htc hθ hθ1
  set T := ∑ x, ∑ ν, ω x * ‖A ν x‖ ^ 2
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun ν _ => mul_nonneg (hω x) (sq_nonneg _)
  have hcol : ∀ q : Pl hh S.mT S.k 0, ∑ p ∈ Pset, wLoc hh S.mT S.k j p q ≤ 1 := fun q => by
    rw [← sum_wLoc hh S.mT S.k j hjk q]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ => wLoc_nonneg _ _ _ _ _ _
  have hper := fun p (hp : p ∈ Pset) => hpe S hSh j hjk hn a ha U A (X p) (w p) t' θ ω p (hw p hp) hω (hyp4 p hp)
    (hypQ p hp) (hypB p hp) ht0 htc hθ hθ1
  set Fq : Pl hh S.mT S.k 0 → ℝ := fun q => hs2 (a • D1 a U A q.1 q.2.1 q.2.2)
  have hF : ∑ p ∈ Pset, ∑ q : Pl hh S.mT S.k 0, wLoc hh S.mT S.k j p q * Fq q ≤ ∑ q, Fq q := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun q _ => ?_
    rw [← Finset.sum_mul]
    have := hcol q
    have := hs2_nonneg (a • D1 a U A q.1 q.2.1 q.2.2)
    nlinarith
  have hR : ∑ p ∈ Pset, ∑ q : Pl hh S.mT S.k 0, wLoc hh S.mT S.k j p q * errQ S ω A q ≤ 8 * T := by
    rw [Finset.sum_comm, ← sum_errQ S ω A]
    refine Finset.sum_le_sum fun q _ => ?_
    rw [← Finset.sum_mul]
    have := hcol q
    have := errQ_nonneg S hω A q
    nlinarith
  have hB : ∑ p ∈ Pset, errB S j ω A p ≤ 128 * T :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ => errB_nonneg S j hω A p).trans
      (sum_errB_le S hjk hω A)
  have hθ' : 0 ≤ θ⁻¹ * t' ^ 2 := by positivity
  calc ∑ p ∈ Pset, hs2 (circV (Vq hh S.mT S.k U j) p.1 p.2.1 p.2.2 (Bq hh S.mT S.k U j A))
      ≤ ∑ p ∈ Pset, ((1 + θ) ^ 2 * ∑ q : Pl hh S.mT S.k 0, wLoc hh S.mT S.k j p q * Fq q +
          θ⁻¹ * t' ^ 2 * (288 * ∑ q : Pl hh S.mT S.k 0, wLoc hh S.mT S.k j p q * errQ S ω A q +
            K * errB S j ω A p)) := Finset.sum_le_sum fun p hp => hper p hp
    _ = (1 + θ) ^ 2 * ∑ p ∈ Pset, ∑ q : Pl hh S.mT S.k 0, wLoc hh S.mT S.k j p q * Fq q +
          θ⁻¹ * t' ^ 2 * (288 * ∑ p ∈ Pset, ∑ q : Pl hh S.mT S.k 0, wLoc hh S.mT S.k j p q * errQ S ω A q +
            K * ∑ p ∈ Pset, errB S j ω A p) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ (1 + θ) ^ 2 * ∑ q, Fq q + θ⁻¹ * t' ^ 2 * (288 * (8 * T) + K * (128 * T)) := by
        refine add_le_add (mul_le_mul_of_nonneg_left hF (by positivity))
          (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hR (by norm_num))
            (mul_le_mul_of_nonneg_left hB hK)) hθ')
    _ = (1 + θ) ^ 2 * ∑ q, Fq q + (2304 + 128 * K) * θ⁻¹ * t' ^ 2 * T := by ring

/-! ### The circulations of `eq:unit-pairs` -/

open Classical in
/-- The plaquettes `p_{μν}(z)`, `μ ≠ ν`, of `T^{(n)}` whose sites have their parents in the ends of `𝖼(𝒪)`. -/
def PsetC (n : ℕ) : Finset (Pl hh S.mT S.k n) :=
  univ.filter fun p => p.1 ≠ p.2.1 ∧ RetainedInteriorParentChain.parent S n p.2.2 ∈ Wends S n

open Classical in
/-- `P_circ` is the sum over `PsetC`, the plaquettes with `μ = ν` contributing `0` (`circV_self`). -/
lemma Pcirc_eq (n : ℕ) (V : Config N (nn hh S.mT S.k n)) (B : Form1 N (nn hh S.mT S.k n)) :
    Pcirc S n V B = ∑ p ∈ PsetC S n, hs2 (circV V p.1 p.2.1 p.2.2 B) := by
  unfold Pcirc PsetC
  rw [Finset.sum_filter]
  simp only [Fintype.sum_prod_type]
  have hL : ∀ z : Site (nn hh S.mT S.k n),
      (if RetainedInteriorParentChain.parent S n z ∈ Wends S n then
        ∑ μ : Fin 4, ∑ ν : Fin 4, hs2 (circV V μ ν z B) else 0) =
      ∑ μ : Fin 4, ∑ ν : Fin 4, if μ ≠ ν ∧ RetainedInteriorParentChain.parent S n z ∈ Wends S n then
        hs2 (circV V μ ν z B) else 0 := fun z => by
    split_ifs with hz
    · refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
      by_cases hμν : μ = ν
      · subst hμν
        rw [circV_self]
        simp [SFBounds.hs2_entries]
      · rw [if_pos ⟨hμν, hz⟩]
    · simp only [hz, and_false, ite_false, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl fun z _ => hL z, Finset.sum_comm]
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_comm

/-- **The circulations of `eq:unit-pairs` at the background** (`eq:unit-circulations` for `P_circ`): with
`V = M^n(U)` and `B = LⁿQ_n(U)A` on the bonds of the plaquettes of `PsetC`, under the hypotheses of `circ_sum`,
`P_circ ≤ (1 + θ)²Σ_q|aD_UA(q)|² + Kθ⁻¹t'²Σ_xω(x)Σ_ν‖A_ν(x)‖²`. -/
theorem Pcirc_le (h : ℕ) (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (hh1 : 1 ≤ h) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ S : Lattices.SeqDom, SequenceAverages.hS S = h →
      ∀ n, n ≤ S.k → (∀ l, 4 * hh + 4 ≤ nn hh S.mT S.k l) →
      ∀ (a : ℂ), a ≠ 0 → ∀ (U : Config N NF) (A : Form1 N NF) (B : Form1 N (nn hh S.mT S.k n))
        (X : Pl hh S.mT S.k n → Form1 N NF) (w : Pl hh S.mT S.k n → Site NF → (Matrix (Fin N) (Fin N) ℂ)ˣ)
        (t' θ : ℝ) (ω : Site NF → ℝ),
      (∀ p ∈ PsetC S n, ∀ κ z, PlaqBond p.1 p.2.1 p.2.2 κ z → B κ z = Bq hh S.mT S.k U n A κ z) →
      (∀ p ∈ PsetC S n, ∀ x, w p x ∈ G.carrier) → (∀ x, 0 ≤ ω x) →
      (∀ p ∈ PsetC S n, ∀ κ z, PlaqBond p.1 p.2.1 p.2.2 κ z →
        RegionExpX hh S.mT S.k n (U.gauge (w p)) (X p) t' κ z ∧ QGood1 hh S.mT S.k U n κ z) →
      (∀ p ∈ PsetC S n, ∀ q : Pl hh S.mT S.k 0, wLoc hh S.mT S.k n p q ≠ 0 →
        U.gauge (w p) q.1 q.2.2 = moveC (oneC (N := N)) (X p) q.1 q.2.2 ∧
        U.gauge (w p) q.2.1 q.2.2 = moveC (oneC (N := N)) (X p) q.2.1 q.2.2 ∧
        ‖X p q.1 q.2.2‖ ≤ t' * ((S.L : ℝ) ^ n)⁻¹ ∧ ‖X p q.2.1 q.2.2‖ ≤ t' * ((S.L : ℝ) ^ n)⁻¹ ∧
        (((S.L : ℝ) ^ n) ^ 2)⁻¹ ≤ ω (q.2.2 + unit _ q.1) ∧ (((S.L : ℝ) ^ n) ^ 2)⁻¹ ≤ ω (q.2.2 + unit _ q.2.1)) →
      (∀ p ∈ PsetC S n, ∀ κ z, PlaqBond p.1 p.2.1 p.2.2 κ z →
        ∀ x ∈ SFBounds.Xc S n (ups hh S.mT S.k n z) κ, (((S.L : ℝ) ^ n) ^ 2)⁻¹ ≤ ω x) →
      0 ≤ t' → t' ≤ c → 0 < θ → θ ≤ 1 →
      Pcirc S n (Vq hh S.mT S.k U n) B ≤
        (1 + θ) ^ 2 * ∑ q : Pl hh S.mT S.k 0, hs2 (a • D1 a U A q.1 q.2.1 q.2.2) +
          K * θ⁻¹ * t' ^ 2 * ∑ x, ∑ ν, ω x * ‖A ν x‖ ^ 2 := by
  obtain ⟨c, K, hc, hK, hcs⟩ := circ_sum h G hGc hN hh1
  refine ⟨c, K, hc, hK, ?_⟩
  intro S hSh n hnk hn a ha U A B X w t' θ ω hBA hw hω hyp4 hypQ hypB ht0 htc hθ hθ1
  rw [Pcirc_eq]
  have e : ∑ p ∈ PsetC S n, hs2 (circV (Vq hh S.mT S.k U n) p.1 p.2.1 p.2.2 B) =
      ∑ p ∈ PsetC S n, hs2 (circV (Vq hh S.mT S.k U n) p.1 p.2.1 p.2.2 (Bq hh S.mT S.k U n A)) :=
    Finset.sum_congr rfl fun p hp => by rw [circV_congr_B _ (hBA p hp)]
  rw [e]
  exact hcs S hSh n hnk hn a ha U A X w t' θ ω (PsetC S n) hw hω hyp4 hypQ hypB ht0 htc hθ hθ1

end SeqDomPart

end RetainedUnit
end CoreLean
