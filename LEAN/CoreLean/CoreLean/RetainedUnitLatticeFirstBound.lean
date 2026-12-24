module

public import CoreLean.RetainedUnitLatticeG2Bound

@[expose] public section

/-! # `thm:unit-lattice`(ii), (E4): the first term of the matrix

`|(embB Cδ_{b_i}e, ((QG₁Q^*)⁻¹ − 𝖺) embB Cδ_{b_j}e')_w| ≤ (Be^{(2 + 4(3h+1))δ} + e^{4(3h+1)δ})K₁²N·e^{−δ|b_i − b_j|_∞}`:
by `first_pair_le`, the layer bonds seen by `embB` are those of the layer `n` (all with the spacing `a_n`), the
centres of their blocks are at least `|b − b'|_∞ − 2` apart (`dB_layer_ge`), the supports of `Cδ_be` lie within
`2(3h + 1)` of `b` (`Cmap_deltaB_near`), and `Σ_ca_c‖embB B(c)‖ ≤ Σ_b‖B(b)‖` (`sum_embB_le`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceIndex SequenceAverages ConcretePairing MultiscaleAverages RetainedGauge

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The layer bonds of `embB`: `c` comes from a bond `b ∈ 𝖻(𝒪)` of the layer `n`. -/
def FromBO (S : SeqDom) (n : ℕ) (c : LBond (oldSeq S n)) : Prop :=
  ∃ b ∈ bO S n, ((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.1

open Classical in
/-- **The value of `embB`** at a layer bond coming from `𝖻(𝒪)`: `a_c⁻¹B(b_c)`, with the same bond `b_c` for every
form. -/
lemma embB_of_fromBO (S : SeqDom) (n : ℕ) (B : Form1 N (nn (hS S) S.mT S.k n)) (c : LBond (oldSeq S n))
    (hc : FromBO S n c) : embB S n B c = (((c.ac : ℝ) : ℂ))⁻¹ • B hc.choose.1 hc.choose.2 := by
  unfold embB
  exact dif_pos hc

open Classical in
lemma embB_eq_zero_of_not (S : SeqDom) (n : ℕ) (B : Form1 N (nn (hS S) S.mT S.k n)) (c : LBond (oldSeq S n))
    (hc : ¬ FromBO S n c) : embB S n B c = 0 := by
  unfold embB
  exact dif_neg hc

lemma scale_of_fromBO (S : SeqDom) (n : ℕ) (c : LBond (oldSeq S n)) (hc : FromBO S n c) : c.scale = n := by
  obtain ⟨b, _, hb⟩ := hc
  unfold LBond.scale
  rw [← hb]

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- **The pointwise bound of a term of the first term**: for the fields `f = Cδ_{b_i}e`, `f' = Cδ_{b_j}e'` and layer
bonds `c`, `p`, `a_c²e^{−δd(y_c, y_p)}‖embB f(c)‖‖embB f'(p)‖ ≤ e^{(2 + 4(3h+1))δ}e^{−δ|b_i − b_j|_∞}(a_c‖embB f(c)‖)(a_p‖embB f'(p)‖)`. -/
lemma first_term_pt (S : SeqDom) (n : ℕ) (hn : n < S.k) (hh : 1 ≤ hS S) (hm : 1 ≤ S.mT) {rM : ℝ}
    (hrM : 0 < rM) (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (b b' : Fin 4 × Site (nn (hS S) S.mT S.k n))
    (X Y : Mat) {δ : ℝ} (hδ : 0 ≤ δ) (c p : LBond (oldSeq S n)) :
    c.ac ^ 2 * Real.exp (-(δ * WalkLocal.dB (oldSeq S n) (WalkLocal.layerInitialCenter c)
        (WalkLocal.layerInitialCenter p))) * ‖embB S n (σ.Cmap (deltaB b X)) c‖ *
          ‖embB S n (σ.Cmap (deltaB b' Y)) p‖ ≤
      Real.exp (δ * (2 + 4 * (3 * hS S + 1) : ℕ)) * Real.exp (-(δ * Blocks.dinf b.2 b'.2)) *
        ((c.ac * ‖embB S n (σ.Cmap (deltaB b X)) c‖) * (p.ac * ‖embB S n (σ.Cmap (deltaB b' Y)) p‖)) := by
  classical
  have hac := c.ac_pos
  have hap := p.ac_pos
  by_cases h0 : embB S n (σ.Cmap (deltaB b X)) c = 0 ∨ embB S n (σ.Cmap (deltaB b' Y)) p = 0
  · rcases h0 with h0 | h0 <;> simp [h0]
  push_neg at h0
  obtain ⟨hμ, hν⟩ := h0
  have hc : FromBO S n c := by
    by_contra hc; exact hμ (embB_eq_zero_of_not S n _ c hc)
  have hp : FromBO S n p := by
    by_contra hp; exact hν (embB_eq_zero_of_not S n _ p hp)
  -- the bonds of the layer `n` behind `c` and `p`
  set bc := hc.choose with hbc
  set bp := hp.choose with hbp
  have hbc1 : c.1.2.1 = levelPoint S n bc.2 := by
    have := hc.choose_spec.2; rw [← this]
  have hbp1 : p.1.2.1 = levelPoint S n bp.2 := by
    have := hp.choose_spec.2; rw [← this]
  have hfc : σ.Cmap (deltaB b X) bc.1 bc.2 ≠ 0 := fun h' => hμ (by rw [embB_of_fromBO S n _ c hc, ← hbc, h', smul_zero])
  have hfp : σ.Cmap (deltaB b' Y) bp.1 bp.2 ≠ 0 := fun h' => hν (by rw [embB_of_fromBO S n _ p hp, ← hbp, h', smul_zero])
  have d1 := Cmap_deltaB_near σ hh hm hn hrM b X hfc
  have d2 := Cmap_deltaB_near σ hh hm hn hrM b' Y hfp
  have hdB := dB_layer_ge S n hn.le c p bc bp hbc1 hbp1
  -- `|b − b'|_∞ ≤ |b_c − b_p|_∞ + 4(3h + 1)`
  have t1 := Blocks.dinf_triangle b.2 bc.2 b'.2
  have t2 := Blocks.dinf_triangle bc.2 bp.2 b'.2
  rw [Blocks.dinf_comm b.2 bc.2] at t1
  have hD : (Blocks.dinf b.2 b'.2 : ℝ) ≤ Blocks.dinf bc.2 bp.2 + (4 * (3 * hS S + 1) : ℕ) := by
    have : Blocks.dinf b.2 b'.2 ≤ Blocks.dinf bc.2 bp.2 + 4 * (3 * hS S + 1) := by omega
    exact_mod_cast this
  have hdec : Real.exp (-(δ * WalkLocal.dB (oldSeq S n) (WalkLocal.layerInitialCenter c)
      (WalkLocal.layerInitialCenter p))) ≤
      Real.exp (δ * (2 + 4 * (3 * hS S + 1) : ℕ)) * Real.exp (-(δ * Blocks.dinf b.2 b'.2)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    push_cast at hD ⊢
    nlinarith
  -- the spacings agree
  have hsc : c.ac = p.ac := by
    unfold LBond.ac
    have e1 := scale_of_fromBO S n c hc
    have e2 := scale_of_fromBO S n p hp
    unfold LBond.scale at e1 e2
    rw [e1, e2]
  have hm0 := norm_nonneg (embB S n (σ.Cmap (deltaB b X)) c)
  have hn0 := norm_nonneg (embB S n (σ.Cmap (deltaB b' Y)) p)
  calc c.ac ^ 2 * Real.exp (-(δ * WalkLocal.dB (oldSeq S n) (WalkLocal.layerInitialCenter c)
        (WalkLocal.layerInitialCenter p))) * ‖embB S n (σ.Cmap (deltaB b X)) c‖ *
          ‖embB S n (σ.Cmap (deltaB b' Y)) p‖
      = Real.exp (-(δ * WalkLocal.dB (oldSeq S n) (WalkLocal.layerInitialCenter c)
          (WalkLocal.layerInitialCenter p))) *
          ((c.ac * ‖embB S n (σ.Cmap (deltaB b X)) c‖) * (p.ac * ‖embB S n (σ.Cmap (deltaB b' Y)) p‖)) := by
        rw [← hsc]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hdec (by positivity)

/-- **The diagonal part (`−𝖺`)**: `a_c²‖embB f(c)‖‖embB f'(c)‖ ≤ e^{4(3h+1)δ}e^{−δ|b_i − b_j|_∞}(a_c‖embB f(c)‖)(a_c‖embB f'(c)‖)`;
it vanishes unless both fields are nonzero at the same bond `b_c`, which forces `|b_i − b_j|_∞ ≤ 4(3h + 1)`. -/
lemma first_diag_pt (S : SeqDom) (n : ℕ) (hn : n < S.k) (hh : 1 ≤ hS S) (hm : 1 ≤ S.mT) {rM : ℝ}
    (hrM : 0 < rM) (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (b b' : Fin 4 × Site (nn (hS S) S.mT S.k n))
    (X Y : Mat) {δ : ℝ} (hδ : 0 ≤ δ) (c : LBond (oldSeq S n)) :
    c.ac ^ 2 * ‖embB S n (σ.Cmap (deltaB b X)) c‖ * ‖embB S n (σ.Cmap (deltaB b' Y)) c‖ ≤
      Real.exp (δ * (4 * (3 * hS S + 1) : ℕ)) * Real.exp (-(δ * Blocks.dinf b.2 b'.2)) *
        ((c.ac * ‖embB S n (σ.Cmap (deltaB b X)) c‖) * (c.ac * ‖embB S n (σ.Cmap (deltaB b' Y)) c‖)) := by
  classical
  have hac := c.ac_pos
  by_cases h0 : embB S n (σ.Cmap (deltaB b X)) c = 0 ∨ embB S n (σ.Cmap (deltaB b' Y)) c = 0
  · rcases h0 with h0 | h0 <;> simp [h0]
  push_neg at h0
  obtain ⟨hμ, hν⟩ := h0
  have hc : FromBO S n c := by
    by_contra hc; exact hμ (embB_eq_zero_of_not S n _ c hc)
  have hfc : σ.Cmap (deltaB b X) hc.choose.1 hc.choose.2 ≠ 0 := fun h' =>
    hμ (by rw [embB_of_fromBO S n _ c hc, h', smul_zero])
  have hfc' : σ.Cmap (deltaB b' Y) hc.choose.1 hc.choose.2 ≠ 0 := fun h' =>
    hν (by rw [embB_of_fromBO S n _ c hc, h', smul_zero])
  have d1 := Cmap_deltaB_near σ hh hm hn hrM b X hfc
  have d2 := Cmap_deltaB_near σ hh hm hn hrM b' Y hfc'
  have t1 := Blocks.dinf_triangle b.2 hc.choose.2 b'.2
  rw [Blocks.dinf_comm b.2 hc.choose.2] at t1
  have hD : (Blocks.dinf b.2 b'.2 : ℝ) ≤ ((4 * (3 * hS S + 1) : ℕ) : ℝ) := by
    have : Blocks.dinf b.2 b'.2 ≤ 4 * (3 * hS S + 1) := by omega
    exact_mod_cast this
  have hexp : 1 ≤ Real.exp (δ * (4 * (3 * hS S + 1) : ℕ)) * Real.exp (-(δ * Blocks.dinf b.2 b'.2)) := by
    rw [← Real.exp_add]
    refine Real.one_le_exp ?_
    nlinarith
  have hm0 := norm_nonneg (embB S n (σ.Cmap (deltaB b X)) c)
  have hn0 := norm_nonneg (embB S n (σ.Cmap (deltaB b' Y)) c)
  calc c.ac ^ 2 * ‖embB S n (σ.Cmap (deltaB b X)) c‖ * ‖embB S n (σ.Cmap (deltaB b' Y)) c‖
      = 1 * ((c.ac * ‖embB S n (σ.Cmap (deltaB b X)) c‖) * (c.ac * ‖embB S n (σ.Cmap (deltaB b' Y)) c‖)) := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hexp (by positivity)

/-- `(Σ_b‖Cδ_{b_i}e_i(b)‖)(Σ_b‖Cδ_{b_j}e_j(b)‖) ≤ K₁²N`. -/
lemma sum_Cmap_fld_prod_le (S : SeqDom) (n : ℕ) (hn : n < S.k) (hh : 1 ≤ hS S) (hm : 1 ≤ S.mT) {rM : ℝ}
    (hrM : 0 < rM) (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (Λ : Set (Tor (ellT S.L S.mT)))
    (i i' : Idx hG S n σ Λ) :
    (∑ b : Fin 4 × Site (nn (hS S) S.mT S.k n), ‖σ.Cmap (fld hG S n σ Λ i) b.1 b.2‖) *
        ∑ b : Fin 4 × Site (nn (hS S) S.mT S.k n), ‖σ.Cmap (fld hG S n σ Λ i') b.1 b.2‖ ≤
      (1 + 16 * Lr (hS S) ^ 3 / r0 (hS S) rM) ^ 2 * N := by
  have hr0 := r0_pos (h := hS S) hrM
  set K₁ : ℝ := 1 + 16 * Lr (hS S) ^ 3 / r0 (hS S) rM with hK₁
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; unfold Lr; positivity
  have hl1 : ∀ i₀ : Idx hG S n σ Λ,
      ∑ b : Fin 4 × Site (nn (hS S) S.mT S.k n), ‖σ.Cmap (fld hG S n σ Λ i₀) b.1 b.2‖ ≤
        K₁ * ‖((hsBasis hG i₀.2 : ↥(lieSub hG)) : Mat)‖ := fun i₀ =>
    sum_norm_Cmap_deltaB_le σ hh hm hn hrM i₀.1.1 _
  have he : ∀ i₀ : Idx hG S n σ Λ, ‖((hsBasis hG i₀.2 : ↥(lieSub hG)) : Mat)‖ ≤ Real.sqrt N := fun i₀ => by
    have h2 := norm_sq_hsBasis_le hG i₀.2
    have h0 := norm_nonneg ((hsBasis hG i₀.2 : ↥(lieSub hG)) : Mat)
    calc ‖((hsBasis hG i₀.2 : ↥(lieSub hG)) : Mat)‖ = Real.sqrt (‖((hsBasis hG i₀.2 : ↥(lieSub hG)) : Mat)‖ ^ 2) :=
          (Real.sqrt_sq h0).symm
      _ ≤ Real.sqrt N := Real.sqrt_le_sqrt h2
  calc _ ≤ (K₁ * Real.sqrt N) * (K₁ * Real.sqrt N) :=
        mul_le_mul ((hl1 i).trans (mul_le_mul_of_nonneg_left (he i) hK₁0))
          ((hl1 i').trans (mul_le_mul_of_nonneg_left (he i') hK₁0))
          (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
    _ = K₁ ^ 2 * N := by
        rw [show (K₁ * Real.sqrt N) * (K₁ * Real.sqrt N) = K₁ ^ 2 * (Real.sqrt N * Real.sqrt N) by ring,
          Real.mul_self_sqrt (Nat.cast_nonneg _)]

/-- **(E4), the first term of the matrix, for a second field with values in `𝔤^c`**: with `K₁ = 1 + 16L³/r₀`, for
`δ ≥ 0`, the kernel bound `eq:layer-kernel` of `F` with the constants `δ, B`, and `Cδ_{b_j}e_j` with values in `𝔤^c`,
`|(embB Cδ_{b_i}e_i, ((QG₁Q^*)⁻¹ − 𝖺) embB Cδ_{b_j}e_j)_w| ≤ (Be^{(2+4(3h+1))δ} + e^{4(3h+1)δ})K₁²N·e^{−δ|b_i − b_j|_∞}`. -/
theorem first_fld_bound_of_lieC (S : SeqDom) (n : ℕ) (hn : n < S.k) (hh : 1 ≤ hS S) (hm : 1 ≤ S.mT) {rM : ℝ}
    (hrM : 0 < rM) (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 (oldSeq S n))}
    {F : Module.End ℂ (Form1 N (SequenceAverages.N0 (oldSeq S n)))} {δ B : ℝ} (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hK : WalkLocal.RetainedLandauLayerKernelBounds (S := oldSeq S n) hG ΩD U F δ B)
    (Λ : Set (Tor (ellT S.L S.mT))) (i i' : Idx hG S n σ Λ)
    (hlie : ∀ μ' z, σ.Cmap (fld hG S n σ Λ i') μ' z ∈ G.lieC) :
    ‖pairLB (oldSeq S n) N (embB S n (σ.Cmap (fld hG S n σ Λ i)))
        (firstL (S := oldSeq S n) hG ΩD U F (embB S n (σ.Cmap (fld hG S n σ Λ i'))))‖ ≤
      (B * Real.exp (δ * (2 + 4 * (3 * hS S + 1) : ℕ)) + Real.exp (δ * (4 * (3 * hS S + 1) : ℕ))) *
        ((1 + 16 * Lr (hS S) ^ 3 / r0 (hS S) rM) ^ 2 * N) * Real.exp (-(δ * Blocks.dinf i.1.1.2 i'.1.1.2)) := by
  set f := σ.Cmap (fld hG S n σ Λ i) with hf
  set f' := σ.Cmap (fld hG S n σ Λ i') with hf'
  set μ := embB S n f with hμ
  set ν := embB S n f' with hν
  set D : ℝ := (Blocks.dinf i.1.1.2 i'.1.1.2 : ℝ) with hD
  set E₁ : ℝ := Real.exp (δ * (2 + 4 * (3 * hS S + 1) : ℕ)) with hE₁
  set E₂ : ℝ := Real.exp (δ * (4 * (3 * hS S + 1) : ℕ)) with hE₂
  set dec : ℝ := Real.exp (-(δ * D)) with hdec
  have hνlie : ∀ p, ν p ∈ G.lieC := embB_mem_lieC hG S n hlie
  have h1 := first_pair_le hG hB hK μ ν hνlie
  -- the sums of the weighted values
  set Sμ : ℝ := ∑ c : LBond (oldSeq S n), c.ac * ‖μ c‖ with hSμ
  set Sν : ℝ := ∑ c : LBond (oldSeq S n), c.ac * ‖ν c‖ with hSν
  have hSμ0 : 0 ≤ Sμ := Finset.sum_nonneg fun c _ => mul_nonneg c.ac_pos.le (norm_nonneg _)
  have hSν0 : 0 ≤ Sν := Finset.sum_nonneg fun c _ => mul_nonneg c.ac_pos.le (norm_nonneg _)
  have hSS : Sμ * Sν ≤ (1 + 16 * Lr (hS S) ^ 3 / r0 (hS S) rM) ^ 2 * N :=
    (mul_le_mul (sum_embB_le S n f) (sum_embB_le S n f') hSν0
      (Finset.sum_nonneg fun _ _ => norm_nonneg _)).trans (sum_Cmap_fld_prod_le hG S n hn hh hm hrM σ Λ i i')
  -- the Green part
  have hT1 : ∑ c : LBond (oldSeq S n), ∑ p : LBond (oldSeq S n), B * c.ac ^ 2 *
      Real.exp (-(δ * WalkLocal.dB (oldSeq S n) (WalkLocal.layerInitialCenter c) (WalkLocal.layerInitialCenter p))) *
        ‖μ c‖ * ‖ν p‖ ≤ B * E₁ * dec * (Sμ * Sν) := by
    rw [hSμ, hSν, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have := first_term_pt S n hn hh hm hrM σ i.1.1 i'.1.1 ((hsBasis hG i.2 : ↥(lieSub hG)) : Mat)
      ((hsBasis hG i'.2 : ↥(lieSub hG)) : Mat) hδ c p
    calc B * c.ac ^ 2 * Real.exp (-(δ * WalkLocal.dB (oldSeq S n) (WalkLocal.layerInitialCenter c)
          (WalkLocal.layerInitialCenter p))) * ‖μ c‖ * ‖ν p‖
        = B * (c.ac ^ 2 * Real.exp (-(δ * WalkLocal.dB (oldSeq S n) (WalkLocal.layerInitialCenter c)
          (WalkLocal.layerInitialCenter p))) * ‖μ c‖ * ‖ν p‖) := by ring
      _ ≤ B * (E₁ * dec * ((c.ac * ‖μ c‖) * (p.ac * ‖ν p‖))) := mul_le_mul_of_nonneg_left this hB
      _ = _ := by ring
  -- the diagonal part
  have hT2 : ∑ c : LBond (oldSeq S n), c.ac ^ 2 * ‖μ c‖ * ‖ν c‖ ≤ E₂ * dec * (Sμ * Sν) := by
    have hpt : ∀ c : LBond (oldSeq S n), c.ac ^ 2 * ‖μ c‖ * ‖ν c‖ ≤ E₂ * dec * ((c.ac * ‖μ c‖) * (c.ac * ‖ν c‖)) :=
      fun c => first_diag_pt S n hn hh hm hrM σ i.1.1 i'.1.1 ((hsBasis hG i.2 : ↥(lieSub hG)) : Mat)
        ((hsBasis hG i'.2 : ↥(lieSub hG)) : Mat) hδ c
    have hdiag : ∑ c : LBond (oldSeq S n), (c.ac * ‖μ c‖) * (c.ac * ‖ν c‖) ≤ Sμ * Sν := by
      rw [hSμ, Finset.sum_mul]
      refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (mul_nonneg c.ac_pos.le (norm_nonneg _))
      exact Finset.single_le_sum (f := fun p : LBond (oldSeq S n) => p.ac * ‖ν p‖)
        (fun p _ => mul_nonneg p.ac_pos.le (norm_nonneg _)) (Finset.mem_univ c)
    calc ∑ c : LBond (oldSeq S n), c.ac ^ 2 * ‖μ c‖ * ‖ν c‖
        ≤ ∑ c : LBond (oldSeq S n), E₂ * dec * ((c.ac * ‖μ c‖) * (c.ac * ‖ν c‖)) := Finset.sum_le_sum fun c _ => hpt c
      _ = E₂ * dec * ∑ c : LBond (oldSeq S n), (c.ac * ‖μ c‖) * (c.ac * ‖ν c‖) := by rw [Finset.mul_sum]
      _ ≤ E₂ * dec * (Sμ * Sν) := mul_le_mul_of_nonneg_left hdiag (by positivity)
  calc _ ≤ _ := h1
    _ ≤ B * E₁ * dec * (Sμ * Sν) + E₂ * dec * (Sμ * Sν) := add_le_add hT1 hT2
    _ = (B * E₁ + E₂) * dec * (Sμ * Sν) := by ring
    _ ≤ (B * E₁ + E₂) * dec * ((1 + 16 * Lr (hS S) ^ 3 / r0 (hS S) rM) ^ 2 * N) :=
        mul_le_mul_of_nonneg_left hSS (by positivity)
    _ = _ := by ring

/-- **(E4), the first term of the matrix**: with `K₁ = 1 + 16L³/r₀`, for `δ ≥ 0` and the kernel bound
`eq:layer-kernel` of `F` with the constants `δ, B`,
`|(embB Cδ_{b_i}e_i, ((QG₁Q^*)⁻¹ − 𝖺) embB Cδ_{b_j}e_j)_w| ≤ (Be^{(2+4(3h+1))δ} + e^{4(3h+1)δ})K₁²N·e^{−δ|b_i − b_j|_∞}`;
in a real setting `Cδ_{b_j}e_j` has values in `𝔤` (`Cmap_mem_lie`). -/
theorem first_fld_bound (S : SeqDom) (n : ℕ) (hn : n < S.k) (hh : 1 ≤ hS S) (hm : 1 ≤ S.mT) {rM r : ℝ}
    (hrM : 0 < rM) (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (hGc : IsClosed G.mats) (hr : 0 < r)
    (hLog : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r →
      (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie)
    (hrMG : rM ≤ r / (16 * Lr (hS S))) (hreal : σ.IsReal)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 (oldSeq S n))}
    {F : Module.End ℂ (Form1 N (SequenceAverages.N0 (oldSeq S n)))} {δ B : ℝ} (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hK : WalkLocal.RetainedLandauLayerKernelBounds (S := oldSeq S n) hG ΩD U F δ B)
    (Λ : Set (Tor (ellT S.L S.mT))) (i i' : Idx hG S n σ Λ) :
    ‖pairLB (oldSeq S n) N (embB S n (σ.Cmap (fld hG S n σ Λ i)))
        (firstL (S := oldSeq S n) hG ΩD U F (embB S n (σ.Cmap (fld hG S n σ Λ i'))))‖ ≤
      (B * Real.exp (δ * (2 + 4 * (3 * hS S + 1) : ℕ)) + Real.exp (δ * (4 * (3 * hS S + 1) : ℕ))) *
        ((1 + 16 * Lr (hS S) ^ 3 / r0 (hS S) rM) ^ 2 * N) * Real.exp (-(δ * Blocks.dinf i.1.1.2 i'.1.1.2)) :=
  first_fld_bound_of_lieC hG S n hn hh hm hrM σ hB hδ hK Λ i i' fun μ' z => GaugeGroup.lie_subset_lieC
    (Cmap_mem_lie σ hh hm hn hG hGc hreal hLog hrM hrMG (deltaB_mem_lie_any i'.1.1 (hsBasis hG i'.2).2) μ' z)

end RetainedUnit
end CoreLean

end
