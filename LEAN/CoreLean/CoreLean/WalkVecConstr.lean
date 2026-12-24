/-
The constraint term of `lem:vector-commutator` of BALABAN_CORE.tex: "Let `b` be a positive bond of the domain,
`Z ∈ 𝔤^c`, and `B` the `1`-form with `B(b) = Z` which vanishes on the other positive bonds. By `eq:constraint-forms`,
polarised, and since `Q` is linear, `a₀⁴tr(Z([h, Q^*𝖺Q]A)(b)) = 𝖺Σ_ca_c²tr((Q(h_cB))(c)(QA)(c) - (QB)(c)(Q(h_cA))(c))`
… with `h_c ≔ h - h(c₋)`. The values at `c` depend on the forms on `𝖡_c`, where `|h_c| ≤ 2m_ha_c`; the bond `b` lies in
`𝖡_c` for at most sixteen bonds `c` … `‖(QB')(c)‖ ≤ C_Q(a₀/a_c)⁴‖B'(b)‖` … `‖(QA')(c)‖ ≤ 2sup‖A'‖` … the choice `Z = Y^*`
gives the bound." On the fine model: the polarised constraint form is `pair1V_constraintOp_QBUc`; the boxes `𝖡_c` are
`Bq`, with `|Bq| ≤ 8a_c⁴` (`card_Bq`); the kernel bound of `Q` at the configuration against the box is the hypothesis
`hQ` (which contains the locality: a form vanishing on the box has `Qat = 0`), and the variation of `h` on the boxes
through `b` is the hypothesis `hη` (`2m_ha_c` in the core).

* `Qat_add`, `Qat_smul`, `sgl`, `pair1V_sgl`;
* `comm_constraint_bound`: `‖([h, Q^*𝖺Q]A)(b)‖ ≤ N|𝖺|a₀^{-2}Σ_{c : b ∈ 𝖡_c}a_c²a_c^{-4}·16K²η_cM`.
-/
module

public import CoreLean.SFConstraintBound

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity
  SequenceOperators PartitionUnity RegularAverages AxialStraightLattice BoxGeometry

variable (S : SeqDom) {N : ℕ}

set_option hygiene false in
local notation "NF" => SequenceAverages.N0 S

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

lemma emb_zero_loc : emb (N := N) (0 : Mat) = 0 := embL.map_zero

lemma Qat_add (U : Config N NF) (B C : Fin 4 → Site NF → Mat) (q : ℕ × Site NF × Fin 4) :
    Qat S U (B + C) q = Qat S U B q + Qat S U C q := by
  unfold Qat; split_ifs <;> simp [map_add]

lemma Qat_smul (U : Config N NF) (c : ℂ) (B : Fin 4 → Site NF → Mat) (q : ℕ × Site NF × Fin 4) :
    Qat S U (c • B) q = c • Qat S U B q := by
  unfold Qat; split_ifs <;> simp [map_smul]

/-- The `1`-form with the value `Y` on the bond `(x₀, μ₀)` and `0` on the other bonds. -/
def sgl (μ₀ : Fin 4) (x₀ : Site NF) (Y : Mat) : Fin 4 → Site NF → Mat :=
  fun μ x => if μ = μ₀ ∧ x = x₀ then Y else 0

lemma pair1V_sgl (μ₀ : Fin 4) (x₀ : Site NF) (Y : Mat) (F : Fin 4 → Site NF → Mat) :
    pair1V S (sgl S μ₀ x₀ Y) F = inner ℂ (emb (N := N) Y) (emb (F μ₀ x₀)) := by
  unfold pair1V
  rw [Finset.sum_eq_single μ₀, Finset.sum_eq_single x₀]
  · simp [sgl]
  · intro x _ hx; simp [sgl, hx, emb_zero_loc]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro μ _ hμ
    exact Finset.sum_eq_zero fun x _ => by simp [sgl, hμ, emb_zero_loc]
  · intro h; exact absurd (Finset.mem_univ _) h

open scoped Classical in
/-- **The constraint term of `lem:vector-commutator`**: with the kernel bound `hQ` of `Q` at the configuration
against the boxes, the variation `η_c` of `h` on the boxes through `b = (x₀, μ₀)`, and `‖A‖ ≤ M` there,
`‖([h, Q^*𝖺Q]A)(b)‖ ≤ N|𝖺|a₀^{-2}Σ_{c : b ∈ 𝖡_c}a_c²a_c^{-4}·16K²η_cM`. -/
theorem comm_constraint_bound [NeZero N] (U : Config N NF) (aa : ℂ) (h : Site NF → ℝ)
    (A : Fin 4 → Site NF → Mat) (μ₀ : Fin 4) (x₀ : Site NF) {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (η : ℕ × Site NF × Fin 4 → ℝ)
    (hQ : ∀ (B : Fin 4 → Site NF → Mat) (q : ℕ × Site NF × Fin 4), q ∈ QB S →
      ‖Qat S U B q‖ ≤ K * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ * ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖B b.2 b.1‖)
    (hη : ∀ q ∈ QB S, (x₀, μ₀) ∈ Bq S q.1 q.2.1 q.2.2 → ∀ b ∈ Bq S q.1 q.2.1 q.2.2, |h b.1 - h q.2.1| ≤ η q)
    (hA : ∀ q ∈ QB S, (x₀, μ₀) ∈ Bq S q.1 q.2.1 q.2.2 → ∀ b ∈ Bq S q.1 q.2.1 q.2.2, ‖A b.2 b.1‖ ≤ M) :
    ‖((h x₀ : ℝ) : ℂ) • SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) U aa A μ₀ x₀ -
        SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) U aa
          (fun μ z => ((h z : ℝ) : ℂ) • A μ z) μ₀ x₀‖ ≤
      N * ‖aa‖ * ((SequenceAverages.a0 S) ^ 2)⁻¹ *
        ∑ q ∈ (QB S).filter (fun q => (x₀, μ₀) ∈ Bq S q.1 q.2.1 q.2.2),
          ((S.L : ℝ) ^ q.1) ^ 2 * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ * (16 * K ^ 2 * η q * M) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hsN := Real.sqrt_nonneg (N : ℝ)
  have ha0 := SequenceAverages.a0_pos S
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  set O := SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) U aa with hO
  set hA' : Fin 4 → Site NF → Mat := fun μ z => ((h z : ℝ) : ℂ) • A μ z with hhA
  set Y := ((h x₀ : ℝ) : ℂ) • O A μ₀ x₀ - O hA' μ₀ x₀ with hY
  set B := sgl S μ₀ x₀ Y with hB
  set κ : ℂ := aa * ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹ with hκ
  -- the pairing with the form of `Y`
  have hP : inner ℂ (emb (N := N) Y) (emb Y) =
      ((h x₀ : ℝ) : ℂ) * (κ * QBUc S U B A) - κ * QBUc S U B hA' := by
    have e1 : inner ℂ (emb (N := N) Y) (emb Y) =
        ((h x₀ : ℝ) : ℂ) * pair1V S B (O A) - pair1V S B (O hA') := by
      rw [pair1V_sgl, pair1V_sgl, hY, emb_sub', emb_smul', inner_sub_right, inner_smul_right]
    rw [e1, hO, pair1V_constraintOp_QBUc, pair1V_constraintOp_QBUc]
  -- the terms of `QBUc`
  set X : ℕ × Site NF × Fin 4 → Mat := fun q => Qat S U (Bstar S B) q with hX
  set V : ℕ × Site NF × Fin 4 → Mat := fun q => ((h x₀ : ℝ) : ℂ) • Qat S U A q - Qat S U hA' q with hV
  have hQB : ((h x₀ : ℝ) : ℂ) * (κ * QBUc S U B A) - κ * QBUc S U B hA' =
      κ * ∑ q ∈ QB S, (((S.L ^ q.1 : ℕ) : ℝ) ^ 2 : ℂ) * inner ℂ (emb (N := N) (X q)ᴴ) (emb (V q)) := by
    unfold QBUc
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [hV, hX, emb_sub', emb_smul', inner_sub_right, inner_smul_right]
    ring
  -- `X q = 0` unless `b ∈ 𝖡_c`, and `‖X q‖ ≤ Ka_c^{-4}‖Y‖`
  have hBs : ∀ b : Site NF × Fin 4, ‖Bstar S B b.2 b.1‖ = if b = (x₀, μ₀) then ‖Y‖ else 0 := fun b => by
    obtain ⟨x, μ⟩ := b
    simp only [Bstar, hB, sgl, Prod.mk.injEq]
    by_cases h1 : μ = μ₀ ∧ x = x₀
    · rw [if_pos h1, if_pos ⟨h1.2, h1.1⟩, Matrix.l2_opNorm_conjTranspose]
    · rw [if_neg h1, if_neg (fun h2 => h1 ⟨h2.2, h2.1⟩), Matrix.conjTranspose_zero, norm_zero]
  have hXb : ∀ q ∈ QB S, ‖X q‖ ≤ K * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ *
      (if (x₀, μ₀) ∈ Bq S q.1 q.2.1 q.2.2 then ‖Y‖ else 0) := fun q hq => by
    refine (hQ _ q hq).trans (le_of_eq ?_)
    congr 1
    simp only [hBs]
    rw [Finset.sum_ite_eq']
  -- `‖V q‖ ≤ 16Kη_cM` for `b ∈ 𝖡_c`
  have hVb : ∀ q ∈ QB S, (x₀, μ₀) ∈ Bq S q.1 q.2.1 q.2.2 → ‖V q‖ ≤ 16 * K * η q * M := fun q hq hb => by
    have hq' := hq
    simp only [QB, mem_filter, mem_product, mem_range, mem_univ, true_and] at hq'
    obtain ⟨hjk, hlat, -⟩ := hq'
    have hcard : ((Bq S q.1 q.2.1 q.2.2).card : ℝ) ≤ 8 * ((S.L : ℝ) ^ q.1) ^ 4 := by
      exact_mod_cast card_Bq S (Nat.lt_succ_iff.1 hjk.1) hlat q.2.2
    have hpos : 0 < ((S.L : ℝ) ^ q.1) ^ 4 := by positivity
    have hη0 : 0 ≤ η q := (abs_nonneg _).trans (hη q hq hb _ hb)
    -- `V q = (h(x₀) - h(y))QA - Q((h - h(y))A)`
    set hy := h q.2.1 with hhy
    have hsplit : hA' = ((hy : ℝ) : ℂ) • A + (fun μ z => ((h z - hy : ℝ) : ℂ) • A μ z) := by
      funext μ z
      show ((h z : ℝ) : ℂ) • A μ z = ((hy : ℝ) : ℂ) • A μ z + ((h z - hy : ℝ) : ℂ) • A μ z
      rw [← add_smul]; push_cast; ring_nf
    have hVe : V q = ((h x₀ - hy : ℝ) : ℂ) • Qat S U A q - Qat S U (fun μ z => ((h z - hy : ℝ) : ℂ) • A μ z) q := by
      simp only [hV]
      rw [hsplit, Qat_add, Qat_smul]
      push_cast
      rw [sub_smul]
      abel
    have hQA : ‖Qat S U A q‖ ≤ 8 * K * M := by
      refine (hQ A q hq).trans ?_
      calc K * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ * ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖A b.2 b.1‖
          ≤ K * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ * ((Bq S q.1 q.2.1 q.2.2).card * M) := by
            gcongr
            calc ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖A b.2 b.1‖ ≤ ∑ _b ∈ Bq S q.1 q.2.1 q.2.2, M :=
                  Finset.sum_le_sum fun b hb' => hA q hq hb b hb'
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ K * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ * (8 * ((S.L : ℝ) ^ q.1) ^ 4 * M) := by gcongr
        _ = 8 * K * M := by field_simp
    have hQhA : ‖Qat S U (fun μ z => ((h z - hy : ℝ) : ℂ) • A μ z) q‖ ≤ 8 * K * η q * M := by
      refine (hQ _ q hq).trans ?_
      calc K * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ * ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖((h b.1 - hy : ℝ) : ℂ) • A b.2 b.1‖
          ≤ K * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ * ((Bq S q.1 q.2.1 q.2.2).card * (η q * M)) := by
            gcongr
            calc ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖((h b.1 - hy : ℝ) : ℂ) • A b.2 b.1‖
                ≤ ∑ _b ∈ Bq S q.1 q.2.1 q.2.2, η q * M := Finset.sum_le_sum fun b hb' => by
                  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
                  exact mul_le_mul (hη q hq hb b hb') (hA q hq hb b hb') (norm_nonneg _) hη0
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ K * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ * (8 * ((S.L : ℝ) ^ q.1) ^ 4 * (η q * M)) := by gcongr
        _ = 8 * K * η q * M := by field_simp
    have hx0 : |h x₀ - hy| ≤ η q := hη q hq hb _ hb
    rw [hVe]
    calc ‖((h x₀ - hy : ℝ) : ℂ) • Qat S U A q - Qat S U (fun μ z => ((h z - hy : ℝ) : ℂ) • A μ z) q‖
        ≤ |h x₀ - hy| * ‖Qat S U A q‖ + ‖Qat S U (fun μ z => ((h z - hy : ℝ) : ℂ) • A μ z) q‖ := by
          refine (norm_sub_le _ _).trans (le_of_eq ?_)
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ η q * (8 * K * M) + 8 * K * η q * M := by gcongr
      _ = 16 * K * η q * M := by ring
  -- the bound of `‖emb Y‖²`
  set T := ‖aa‖ * ((SequenceAverages.a0 S) ^ 2)⁻¹ *
    ∑ q ∈ (QB S).filter (fun q => (x₀, μ₀) ∈ Bq S q.1 q.2.1 q.2.2),
      ((S.L : ℝ) ^ q.1) ^ 2 * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ * (16 * K ^ 2 * η q * M) with hT
  have hT0 : 0 ≤ T := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun q hq => ?_)
    obtain ⟨hq1, hq2⟩ := Finset.mem_filter.1 hq
    have := (abs_nonneg _).trans (hη q hq1 hq2 _ hq2)
    positivity
  have hE : ‖emb (N := N) Y‖ ^ 2 ≤ N * ‖Y‖ * T := by
    have e : ((‖emb (N := N) Y‖ ^ 2 : ℝ) : ℂ) = inner ℂ (emb (N := N) Y) (emb Y) := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    have h1 : ‖emb (N := N) Y‖ ^ 2 = ‖inner ℂ (emb (N := N) Y) (emb Y)‖ := by
      rw [← e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [h1, hP, hQB, norm_mul]
    have hκn : ‖κ‖ = ‖aa‖ * ((SequenceAverages.a0 S) ^ 2)⁻¹ := by
      rw [hκ, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
    rw [hκn]
    have hsum : ‖∑ q ∈ QB S, (((S.L ^ q.1 : ℕ) : ℝ) ^ 2 : ℂ) * inner ℂ (emb (N := N) (X q)ᴴ) (emb (V q))‖ ≤
        ∑ q ∈ (QB S).filter (fun q => (x₀, μ₀) ∈ Bq S q.1 q.2.1 q.2.2),
          ((S.L : ℝ) ^ q.1) ^ 2 * (N * (K * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ * ‖Y‖) * (16 * K * η q * M)) := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun q hq => ?_
      rw [norm_mul]
      have hw : ‖(((S.L ^ q.1 : ℕ) : ℝ) ^ 2 : ℂ)‖ = ((S.L : ℝ) ^ q.1) ^ 2 := by
        rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        push_cast; ring
      rw [hw]
      have hin : ‖inner ℂ (emb (N := N) (X q)ᴴ) (emb (V q))‖ ≤ N * ‖X q‖ * ‖V q‖ := by
        refine (norm_inner_le_norm _ _).trans ?_
        rw [norm_emb, norm_emb, hs_conjTranspose]
        calc Real.sqrt N * hs (X q) * (Real.sqrt N * hs (V q))
            = (Real.sqrt N * Real.sqrt N) * hs (X q) * hs (V q) := by ring
          _ ≤ (Real.sqrt N * Real.sqrt N) * ‖X q‖ * ‖V q‖ :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hs_le_opNorm hN0 _) (by positivity)) (hs_le_opNorm hN0 _)
                (hs_nonneg _) (by positivity)
          _ = N * ‖X q‖ * ‖V q‖ := by rw [Real.mul_self_sqrt hN.le]
      split_ifs with hb
      · refine mul_le_mul_of_nonneg_left (hin.trans ?_) (by positivity)
        have hx := hXb q hq
        rw [if_pos hb] at hx
        gcongr
        exact hVb q hq hb
      · have hx := hXb q hq
        rw [if_neg hb, mul_zero] at hx
        have hX0 : X q = 0 := norm_le_zero_iff.1 hx
        rw [hX0, Matrix.conjTranspose_zero, emb_zero_loc, inner_zero_left, norm_zero, mul_zero]
    calc ‖aa‖ * ((SequenceAverages.a0 S) ^ 2)⁻¹ *
          ‖∑ q ∈ QB S, (((S.L ^ q.1 : ℕ) : ℝ) ^ 2 : ℂ) * inner ℂ (emb (N := N) (X q)ᴴ) (emb (V q))‖
        ≤ ‖aa‖ * ((SequenceAverages.a0 S) ^ 2)⁻¹ *
          ∑ q ∈ (QB S).filter (fun q => (x₀, μ₀) ∈ Bq S q.1 q.2.1 q.2.2),
            ((S.L : ℝ) ^ q.1) ^ 2 * (N * (K * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ * ‖Y‖) * (16 * K * η q * M)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = N * ‖Y‖ * T := by
          rw [hT]
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          ring
  -- `‖Y‖ ≤ N T`
  have hYs : ‖Y‖ ≤ Real.sqrt N * hs Y := opNorm_le_sqrt_mul_hs Y
  have hE' : N * hs Y ^ 2 ≤ N * (Real.sqrt N * hs Y) * T := by
    have := hE
    rw [norm_emb, mul_pow, Real.sq_sqrt hN.le] at this
    exact this.trans (by gcongr)
  have hs1 : hs Y ≤ Real.sqrt N * T := by
    by_cases h0 : hs Y = 0
    · rw [h0]; positivity
    · have hpos : 0 < hs Y := lt_of_le_of_ne (hs_nonneg Y) (Ne.symm h0)
      have : hs Y ^ 2 ≤ Real.sqrt N * hs Y * T := by
        have := hE'
        rw [mul_assoc (N : ℝ)] at this
        exact le_of_mul_le_mul_left this hN
      nlinarith
  calc ‖Y‖ ≤ Real.sqrt N * hs Y := hYs
    _ ≤ Real.sqrt N * (Real.sqrt N * T) := mul_le_mul_of_nonneg_left hs1 hsN
    _ = N * T := by rw [← mul_assoc, Real.mul_self_sqrt hN.le]
    _ = _ := by rw [hT]; ring

end SFBounds
end CoreLean

end
