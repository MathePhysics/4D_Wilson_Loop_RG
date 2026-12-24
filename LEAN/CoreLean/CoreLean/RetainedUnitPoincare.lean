module

public import CoreLean.RetainedUnitSchur
public import CoreLean.RetainedUnitLatticeFirst
public import CoreLean.RetainedLandauOperatorsStatement
public import CoreLean.RetainedFluctuationPropagatorReal

@[expose] public section

/-! # `thm:unit-lattice`(i), step 3: the bound of Poincaré (`eq:unit-poincare`)

The kernel bound of a symmetric Green operator `F` on the blocks (the pointwise clause of
`RetainedLandauGreenBounds`) gives, by the test of Schur over the blocks (`UnitSchur.cell_quadratic_le`) and the
summation over the determining set, `|⟨u, Fu⟩| ≤ C Σ_x a(x)² hs2(u(x))`. For `F` the compressed inverse of an
operator `T` which, with `F`, preserves the real supported forms and has `⟨Fu, u⟩ ≥ 0` on them, the inequality of
Cauchy–Schwarz for the form `(u, v) ↦ re⟨u, Fv⟩`, applied to `a⁻²A` and `TA`, gives
`‖a⁻¹A‖₂² ≤ C re⟨A, TA⟩` for the real supported forms `A`. -/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace CoreLean
namespace RetainedUnit

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

open Lattices SequenceAverages SequenceIndex CompressedInverse SequenceOperators ConcretePairing

local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)

/-- `⟨u, v⟩ = a₀⁴ Σ_x Σ_i ntr(u_i(x)v_i(x))`. -/
lemma pairForm1_aC_eq (S : SeqDom) (u v : Forms[S]) :
    pairForm1 (PairConcrete.aC S) u v = ((a0 S ^ 4 : ℝ) : ℂ) * ∑ x, ∑ i, ntr (u i x * v i x) := by
  rw [pairForm1_apply']
  simp only [wpair_apply, PairConcrete.aC]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

/-- The symmetry for `⟨·,·⟩` in the form of the test of Schur. -/
lemma sym_sum_of_pairForm1 (S : SeqDom) (F : Module.End ℂ (Forms[S]))
    (hF : ∀ A B, pairForm1 (PairConcrete.aC S) (F A) B = pairForm1 (PairConcrete.aC S) A (F B)) :
    ∀ f φ : Forms[S], ∑ x, ∑ i, ntr (F f i x * φ i x) = ∑ x, ∑ i, ntr (f i x * F φ i x) := by
  intro f φ
  have h := hF f φ
  rw [pairForm1_aC_eq, pairForm1_aC_eq] at h
  have ha : ((a0 S ^ 4 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos (a0_pos S) 4).ne'
  exact mul_left_cancel₀ ha h

/-- The block of a point of the determining set. -/
noncomputable abbrev blockC (S : SeqDom) (y : WalkLocal.Bp S) : Finset (Site (SequenceAverages.N0 S)) :=
  SmallFieldBlocks.Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1

lemma bc_eq_of_mem_blockC (S : SeqDom) (y : WalkLocal.Bp S) {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ blockC S y) : SmallFieldBlocks.bc S.toDomSeq x = y.1 := by
  obtain ⟨z, _, hz⟩ := Finset.mem_image.mp y.2
  apply ((SmallFieldBlocks.fiber_eq S.toDomSeq z x).2 ?_).trans hz
  rw [hz]
  exact (Finset.mem_filter.mp hx).2

/-- The blocks partition the sites. -/
lemma blockC_partition (S : SeqDom) (x : Site (SequenceAverages.N0 S)) :
    ∃! y : WalkLocal.Bp S, x ∈ blockC S y := by
  refine ⟨⟨SmallFieldBlocks.bc S.toDomSeq x, SFBounds.bc_mem_detB S x⟩, SFBounds.mem_blk_bc S x, ?_⟩
  intro y hy
  exact Subtype.ext (bc_eq_of_mem_blockC S y hy).symm

lemma vectorBlockSpacing_of_mem (S : SeqDom) (y : WalkLocal.Bp S) {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ blockC S y) : WalkLocal.vectorBlockSpacing S x = a0 S * WalkLocal.aB S y := by
  rw [WalkLocal.vectorBlockSpacing, WalkLocal.aB, SFBounds.sc_of_mem_blk S y.2 hx]

/-- A sum over the blocks of the sums over the blocks, weighted by the spacing, is the sum over the sites. -/
lemma sum_blocks_spacing (S : SeqDom) (k : ℕ) (g : Site (SequenceAverages.N0 S) → ℝ) :
    ∑ y : WalkLocal.Bp S, (a0 S * WalkLocal.aB S y) ^ k * ∑ x ∈ blockC S y, g x =
      ∑ x, WalkLocal.vectorBlockSpacing S x ^ k * g x := by
  rw [UnitSchur.sum_cells (blockC S) (blockC_partition S)
    (fun x => WalkLocal.vectorBlockSpacing S x ^ k * g x)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x hx => by rw [vectorBlockSpacing_of_mem S y hx]

/-- **The test of Schur for a Green operator**: `|Σ ntr(u·Fu)| ≤ N²Bc Σ_x a(x)² Σ_i hs2(u_i(x))`. -/
theorem green_cell_le (S : SeqDom) (U V : Config N (SequenceAverages.N0 S)) (F : Module.End ℂ (Forms[S]))
    {δ β₀ ε B Bβ B'₀ B'β : ℝ} (hGB : WalkLocal.RetainedLandauGreenBounds U V F δ β₀ ε B Bβ B'₀ B'β)
    (hB : 0 ≤ B)
    (hF : ∀ A C, pairForm1 (PairConcrete.aC S) (F A) C = pairForm1 (PairConcrete.aC S) A (F C))
    {c : ℝ} (hsum : ∀ y : WalkLocal.Bp S, ∑ z : WalkLocal.Bp S, Real.exp (-(δ * WalkLocal.dB S y z)) ≤ c)
    (u : Forms[S]) :
    ‖∑ x, ∑ i, ntr (u i x * F u i x)‖ ≤
      (N : ℝ) ^ 2 * (B * c) * ∑ x, WalkLocal.vectorBlockSpacing S x ^ 2 * ∑ i, hs2 (u i x) := by
  classical
  have hdB (y z : WalkLocal.Bp S) : WalkLocal.dB S y z = WalkLocal.dB S z y := S.dF_comm _ _
  have h := UnitSchur.cell_quadratic_le F (sym_sum_of_pairForm1 S F hF) (blockC S) (blockC_partition S)
    (fun y => a0 S * WalkLocal.aB S y) (fun y p => B * Real.exp (-(δ * WalkLocal.dB S y p)))
    (fun _ _ => mul_nonneg hB (Real.exp_pos _).le) ?_ (c := B * c) ?_ ?_ u
  · rwa [sum_blocks_spacing S 2 (fun x => ∑ i, hs2 (u i x))] at h
  · intro p q f M hf hfs x hx i
    have hM : 0 ≤ M := (norm_nonneg _).trans (hf i x)
    have h1 := (hGB.pointwise p q x hx false i i f M hM hf
      (fun μ z hz => hfs μ z (fun h' => hz (Finset.mem_coe.2 h')))).1
    calc ‖F f i x‖ ≤ (B * Real.exp (-(δ * WalkLocal.dB S p q))) * ((a0 S * WalkLocal.aB S p) ^ 2 * M) := h1
      _ = _ := by ring
  · intro p
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hsum p) hB
  · intro q
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hB
    simpa only [hdB _ q] using hsum q

/-- The weighted norm `‖a⁻¹A‖₂² = Σ_x a₀⁴ a(x)⁻² Σ_i hs2(A_i(x))`. -/
noncomputable def wnorm (S : SeqDom) (A : Forms[S]) : ℝ :=
  ∑ x, a0 S ^ 4 * (WalkLocal.vectorBlockSpacing S x ^ 2)⁻¹ * ∑ i, hs2 (A i x)

lemma wnorm_nonneg (S : SeqDom) (A : Forms[S]) : 0 ≤ wnorm S A :=
  Finset.sum_nonneg fun x _ => mul_nonneg (mul_nonneg (pow_nonneg (a0_pos S).le _)
    (inv_nonneg.2 (sq_nonneg _))) (Finset.sum_nonneg fun _ _ => hs2_nonneg _)

/-- The inequality of Cauchy–Schwarz from a nonnegative quadratic polynomial. -/
lemma real_cs {a b c : ℝ} (hc : 0 ≤ c) (h : ∀ t : ℝ, 0 ≤ a - 2 * b * t + c * t ^ 2) : b ^ 2 ≤ a * c := by
  rcases hc.lt_or_eq with hc | hc
  · have h1 := h (b / c)
    have e : a - 2 * b * (b / c) + c * (b / c) ^ 2 = a - b ^ 2 / c := by field_simp; ring
    rw [e] at h1
    have h2 : b ^ 2 / c ≤ a := by linarith
    rw [div_le_iff₀ hc] at h2
    linarith
  · rw [← hc, mul_zero]
    by_contra hb
    have hb0 : b ≠ 0 := by intro h0; apply hb; rw [h0]; norm_num
    have h1 := h ((a + 1) / (2 * b))
    rw [← hc] at h1
    have e : a - 2 * b * ((a + 1) / (2 * b)) + 0 * ((a + 1) / (2 * b)) ^ 2 = -1 := by
      field_simp; ring
    linarith

lemma hs2_real_smul (r : ℝ) (M : Matrix (Fin N) (Fin N) ℂ) : hs2 ((r : ℂ) • M) = r ^ 2 * hs2 M := by
  unfold hs2 ntr
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_smul_comm, Matrix.trace_smul,
    smul_eq_mul, ← mul_assoc, mul_comm _ ((r : ℂ) * r), mul_assoc, ← Complex.ofReal_mul,
    Complex.re_ofReal_mul]
  ring

lemma ntr_self_of_hermitian {M : Matrix (Fin N) (Fin N) ℂ} (hM : Mᴴ = M) : (ntr (M * M)).re = hs2 M := by
  unfold hs2
  rw [hM]

/-- **The bound of Poincaré for a compressed inverse**: for the real supported forms `A`,
`‖a⁻¹A‖₂² ≤ C re⟨A, TA⟩`, from the test of Schur for `F = (PTP)^{-1}`. -/
theorem poincare_of_green (S : SeqDom) (ΩD : Set (Tor (ellT S.L S.mT))) (Top : Module.End ℂ (Forms[S]))
    (hK : IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD)) Top))
    (hTop : ∀ A ∈ WalkLocal.retainedRealForms hG ΩD,
      piF1 hG (S.ef ⁻¹' ΩD) (Top A) ∈ WalkLocal.retainedRealForms hG ΩD)
    (hsym : ∀ A C, pairForm1 (PairConcrete.aC S) (cinv (piF1 hG (S.ef ⁻¹' ΩD)) Top A) C =
      pairForm1 (PairConcrete.aC S) A (cinv (piF1 hG (S.ef ⁻¹' ΩD)) Top C))
    (hpos : ∀ A ∈ WalkLocal.retainedRealForms hG ΩD,
      0 ≤ (pairForm1 (PairConcrete.aC S) (cinv (piF1 hG (S.ef ⁻¹' ΩD)) Top A) A).re)
    {CG : ℝ} (hCG : 0 ≤ CG)
    (hcell : ∀ u : Forms[S], ‖∑ x, ∑ i, ntr (u i x * cinv (piF1 hG (S.ef ⁻¹' ΩD)) Top u i x)‖ ≤
      CG * ∑ x, WalkLocal.vectorBlockSpacing S x ^ 2 * ∑ i, hs2 (u i x))
    (A : Forms[S]) (hA : A ∈ WalkLocal.retainedRealForms hG ΩD) :
    wnorm S A ≤ CG * (pairForm1 (PairConcrete.aC S) A (Top A)).re := by
  classical
  set P := piF1 hG (S.ef ⁻¹' ΩD) with hPdef
  set F := cinv P Top with hFdef
  set X := WalkLocal.retainedRealForms hG ΩD with hX
  have hP := piF1_idem hG (S.ef ⁻¹' ΩD)
  have hPA : P A = A := hA.1
  set s : Site (SequenceAverages.N0 S) → ℝ := fun x => (WalkLocal.vectorBlockSpacing S x ^ 2)⁻¹ with hs
  set w : Forms[S] := fun i x => ((s x : ℝ) : ℂ) • A i x with hw
  -- `w = a⁻²A` is a real supported form
  have hwX : w ∈ X := by
    refine ⟨?_, fun i x => G.smul_mem_lie (hA.2 i x) _⟩
    funext i z
    have hAz := congrFun (congrFun hPA i) z
    show piF1 hG (S.ef ⁻¹' ΩD) (fun i x => ((s x : ℝ) : ℂ) • A i x) i z = ((s z : ℝ) : ℂ) • A i z
    by_cases hz : z ∈ bondsOf (S.ef ⁻¹' ΩD) i
    · show (bondsOf (S.ef ⁻¹' ΩD) i).indicator (fun x => CoreLean.piProj hG (((s x : ℝ) : ℂ) • A i x)) z = _
      rw [Set.indicator_of_mem hz]
      exact RelativeAverage.piProj_self hG (GaugeGroup.lie_subset_lieC (G.smul_mem_lie (hA.2 i z) (s z)))
    · have h0 : A i z = 0 := by
        rw [← hAz, hPdef]
        simp [piF1, Set.indicator_apply, hz]
      simp [piF1, Set.indicator_apply, hz, h0]
  -- `h = PTA` is real supported and `Fh = A`
  set h := P (Top A) with hh
  have hhX : h ∈ X := hTop A hA
  have hFh : F h = A := by
    have e1 : F h = F (Top A) := cinv_P hP (Top A)
    have e2 : F (Top (P A)) = P A := cinv_T_P hP hK A
    rw [hPA] at e2
    rw [e1, e2]
  -- the bilinear form `β(u, v) = re⟨u, Fv⟩`
  set β : Forms[S] → Forms[S] → ℝ := fun u v => (pairForm1 (PairConcrete.aC S) u (F v)).re with hβ
  have hβsym (u v : Forms[S]) : β u v = β v u := by
    simp only [hβ]
    rw [← hsym u v, pairForm1_symm]
  have hβpos (u : Forms[S]) (hu : u ∈ X) : 0 ≤ β u u := by
    simp only [hβ]
    rw [← hsym u u]
    exact hpos u hu
  have hCS : β w h ^ 2 ≤ β w w * β h h := by
    refine real_cs (hβpos h hhX) fun t => ?_
    have hmem : w - t • h ∈ X := X.sub_mem hwX (X.smul_mem t hhX)
    have h0 := hβpos _ hmem
    have hsm : (t • h : Forms[S]) = (t : ℂ) • h := by
      funext i x; ext r q; simp [Complex.real_smul]
    have e : β (w - t • h) (w - t • h) = β w w - 2 * β w h * t + β h h * t ^ 2 := by
      simp only [hβ, hsm, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have := hβsym h w
      simp only [hβ] at this
      rw [this]
      ring
    linarith
  -- `β(w, h) = ‖a⁻¹A‖₂²`
  have hwh : β w h = wnorm S A := by
    simp only [hβ]
    rw [hFh, pairForm1_aC_eq, Complex.re_ofReal_mul, Complex.re_sum, wnorm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.re_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hw, smul_mul_assoc, ntr, Matrix.trace_smul, smul_eq_mul]
    rw [mul_left_comm, Complex.re_ofReal_mul]
    have := ntr_self_of_hermitian ((hA.2 i x).1)
    unfold ntr at this
    rw [this]
    ring
  -- `β(h, h) = re⟨A, TA⟩`
  have hhh : β h h = (pairForm1 (PairConcrete.aC S) A (Top A)).re := by
    simp only [hβ]
    rw [hFh, hh, CriticalSequence.piF1_symm hG, hPA, pairForm1_symm]
  -- `β(w, w) ≤ C‖a⁻¹A‖₂²`
  have hww : β w w ≤ CG * wnorm S A := by
    have h1 : β w w ≤ a0 S ^ 4 * ‖∑ x, ∑ i, ntr (w i x * F w i x)‖ := by
      simp only [hβ]
      rw [pairForm1_aC_eq, Complex.re_ofReal_mul]
      exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (pow_nonneg (a0_pos S).le _)
    have h2 : ∑ x, WalkLocal.vectorBlockSpacing S x ^ 2 * ∑ i, hs2 (w i x) =
        ∑ x, (WalkLocal.vectorBlockSpacing S x ^ 2)⁻¹ * ∑ i, hs2 (A i x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [hw, hs2_real_smul, hs, ← Finset.mul_sum]
      have hv : WalkLocal.vectorBlockSpacing S x ^ 2 ≠ 0 := (pow_pos (WalkLocal.vectorBlockSpacing_pos S x) 2).ne'
      field_simp
    have h3 := hcell w
    rw [h2] at h3
    calc β w w ≤ a0 S ^ 4 * ‖∑ x, ∑ i, ntr (w i x * F w i x)‖ := h1
      _ ≤ a0 S ^ 4 * (CG * ∑ x, (WalkLocal.vectorBlockSpacing S x ^ 2)⁻¹ * ∑ i, hs2 (A i x)) :=
        mul_le_mul_of_nonneg_left h3 (pow_nonneg (a0_pos S).le _)
      _ = CG * wnorm S A := by
        rw [wnorm, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
  -- conclusion
  have hn := wnorm_nonneg S A
  have hq : 0 ≤ β h h := hβpos h hhX
  rw [← hhh]
  rw [hwh] at hCS
  rcases hn.lt_or_eq with hpos' | h0
  · have : wnorm S A ^ 2 ≤ (CG * β h h) * wnorm S A := by
      calc wnorm S A ^ 2 ≤ β w w * β h h := hCS
        _ ≤ (CG * wnorm S A) * β h h := mul_le_mul_of_nonneg_right hww hq
        _ = (CG * β h h) * wnorm S A := by ring
    nlinarith
  · rw [← h0]
    exact mul_nonneg hCG hq

end RetainedUnit
end CoreLean
