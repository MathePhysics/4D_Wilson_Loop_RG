module

public import CoreLean.WalkSupportSet
public import CoreLean.LPV1a
public import CoreLean.P3B15
public import CoreLean.LPV1b

@[expose] public section

/-! # `lem:layer-pair`(vi), LPV2: the hypotheses of `lem:argument-admissible`(ii) from (i)

The proof of (vi) (core l. 9512) applies `lem:argument-admissible`(ii) with `Y^♯ = Y^{∼−2}`, whose neighbourhood
`Y^{♯∼}` lies in `Y^{∼−1}` (`tilde_tildeNeg_two`), the gauge field `U₀`, the form `𝓗`, `K = ψ = 0`, and
`p = J(𝐔^Y)` at the interior bonds of `Y^{∼−2}`. The bounds of (i) on `Y^{∼−1}` are in the units `plaqUnit` and
`bondUnit`, at least `a(x)/L` (`plaqUnit_ge`, `bondUnit_ge`); so `eq:argument-regular` and the five numbers hold with
`t = γ₀ = L³C(α₀+α₁)`, and the bound of the form with `n' = 2Cα₁` (the two terms of the sum separately).
* `vi_hypotheses`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge PairConcrete
  RetainedSmallField LatticePaths RetainedVariational AverageHolo

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **The hypotheses of `lem:argument-admissible`(ii) from (i)** (see the module documentation). -/
theorem vi_hypotheses {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    {n : ℕ} (hnk : n ≤ S.k) (Y Ys : Set (Tor (ellT S.L S.mT)))
    (W : Set (Site (SequenceAverages.N0 S))) (hYW : Y ∩ latSupport S W ⊆ Ys)
    (U₀ UY : Config N (SequenceAverages.N0 S)) (H : Form1 N (SequenceAverages.N0 S)) {C s α₁ : ℝ} (hCs : 0 ≤ C * s)
    (hfield : ∀ x ∈ fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) n) 1 Y ∩ Ys), ∀ μ ν,
      vectorBlockSpacing S x * ‖H μ x‖ + vectorBlockSpacing S x ^ 2 *
        ‖(((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ • (Ad (U₀ ν x) (H μ (x + unit _ ν)) - H μ x)‖ ≤ C * α₁)
    (hplaq : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) n) 1 Y ∩ Ys)) μ ν x →
      hs ((plaq U₀ μ ν x : Mat) - 1) ≤ C * s * (SequenceAverages.a0 S / plaqUnit S μ ν x) ^ 2)
    (hcur0 : ∀ μ x, x ∈ bondsOf (fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) n) 1 Y ∩ Ys)) μ →
      SupportCont.Six (PlaqIn (fineSet S Ys)) μ x →
      bondUnit S μ x ^ 3 * ‖current (PairConcrete.aC S) hG U₀ μ x‖ ≤ C * s)
    (hcurY : ∀ μ x, x ∈ bondsOf (fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) n) 1 Y ∩ Ys)) μ →
      SupportCont.Six (PlaqIn (fineSet S Ys)) μ x →
      bondUnit S μ x ^ 3 * ‖current (PairConcrete.aC S) hG UY μ x‖ ≤ C * s) (βd : ℝ) :
    let Ysh := tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Y
    let Yt := tilde S (gridSide S (S.L ^ S.mM) n) Ysh ∩ latSupport S W
    let p : Form1 N (SequenceAverages.N0 S) := fun μ x =>
      if IsInteriorBond S (fineSet S (Ysh ∩ latSupport S W)) μ x then current (PairConcrete.aC S) hG UY μ x else 0
    (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S Yt) μ ν x →
      hs ((plaq U₀ μ ν x : Mat) - 1) ≤ (S.L : ℝ) ^ 3 * (C * s) * (SequenceAverages.a0 S / vectorBlockSpacing S x) ^ 2) ∧
    (∀ μ x, IsInteriorBond S (fineSet S Yt) μ x →
      vectorBlockSpacing S x ^ 3 * ‖current (PairConcrete.aC S) hG U₀ μ x‖ ≤ (S.L : ℝ) ^ 3 * (C * s)) ∧
    (∀ x ∈ fineSet S (Ysh ∩ latSupport S W), vectorBlockSpacing S x * ‖fun μ => H μ x‖ +
      vectorBlockSpacing S x ^ 2 * ‖fun q : Fin 4 × Fin 4 => Transports.gradU (PairConcrete.aC S) U₀ H q x‖ ≤
        2 * (C * α₁)) ∧
    LocalSizeAt Yt U₀ βd ((S.L : ℝ) ^ 3 * (C * s)) 0 0 p := by
  intro Ysh Yt p
  have hs : 0 < gridSide S (S.L ^ S.mM) n := by
    have hLM : (0 : ℝ) < ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast pow_pos S.Lpos _
    simp only [gridSide]; exact mul_pos hLM (Lattices.sp_pos S.Lpos (k := S.k) n)
  have hp := ellT_eq_grid S hnk
  have hM0 : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + n)) := Nat.mul_pos (by norm_num) (pow_pos S.Lpos _)
  have hYt1 : fineSet S Yt ⊆ fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) n) 1 Y ∩ Ys) := fun x hx =>
    have h1 := tilde_tildeNeg_two S hs hM0 hp Y hx.1
    ⟨h1, hYW ⟨tildeNeg_subset S hs hM0 hp Y h1, hx.2⟩⟩
  have hSix : ∀ μ x, IsInteriorBond S (fineSet S Yt) μ x → SupportCont.Six (PlaqIn (fineSet S Ys)) μ x :=
    fun μ x hI ν hν => by
      have h1 := hI.2 ν hν
      have hf : ∀ y ∈ fineSet S Yt, y ∈ fineSet S Ys := fun y hy => (hYt1 hy).2
      exact ⟨⟨hf _ h1.1.1, hf _ h1.1.2.2.1, hf _ h1.1.2.1, by rw [add_right_comm]; exact hf _ h1.1.2.2.2⟩,
        ⟨hf _ h1.2.1, hf _ h1.2.2.2.1, hf _ h1.2.2.1, by rw [add_right_comm]; exact hf _ h1.2.2.2.2⟩⟩
  have hsh : fineSet S (Ysh ∩ latSupport S W) ⊆ fineSet S Yt := fun x hx => ⟨Or.inl hx.1, hx.2⟩
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL3 : (S.L : ℝ) ^ 2 ≤ (S.L : ℝ) ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
  have ha0 := SequenceAverages.a0_pos S
  -- the bonds of `Y^{♯∼}` in `Y^{∼−1}`, in the unit `a(x)`
  have hbond : ∀ (V : Config N (SequenceAverages.N0 S)) μ x, IsInteriorBond S (fineSet S Yt) μ x →
      bondUnit S μ x ^ 3 * ‖current (PairConcrete.aC S) hG V μ x‖ ≤ C * s →
      vectorBlockSpacing S x ^ 3 * ‖current (PairConcrete.aC S) hG V μ x‖ ≤ (S.L : ℝ) ^ 3 * (C * s) := by
    intro V μ x _ h
    have hb := bondUnit_ge S hRM x μ
    have hv := vectorBlockSpacing_pos S x
    have h3 : vectorBlockSpacing S x ^ 3 ≤ (S.L : ℝ) ^ 3 * bondUnit S μ x ^ 3 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hv.le hb 3
    calc vectorBlockSpacing S x ^ 3 * ‖current (PairConcrete.aC S) hG V μ x‖ ≤
          ((S.L : ℝ) ^ 3 * bondUnit S μ x ^ 3) * ‖current (PairConcrete.aC S) hG V μ x‖ :=
        mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
      _ = (S.L : ℝ) ^ 3 * (bondUnit S μ x ^ 3 * ‖current (PairConcrete.aC S) hG V μ x‖) := by ring
      _ ≤ (S.L : ℝ) ^ 3 * (C * s) := mul_le_mul_of_nonneg_left h (by positivity)
  refine ⟨fun μ ν x hμν hP => ?_, fun μ x hI => hbond U₀ μ x hI (hcur0 μ x ⟨hYt1 hI.1.1, hYt1 hI.1.2⟩ (hSix μ x hI)),
    fun x hx => ?_, localSize_of_p U₀ βd (by positivity) p fun x _ μ hI => ?_⟩
  · -- the plaquettes
    have hP1 : PlaqIn (fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) n) 1 Y ∩ Ys)) μ ν x :=
      ⟨hYt1 hP.1, hYt1 hP.2.1, hYt1 hP.2.2.1, hYt1 hP.2.2.2⟩
    have hu := plaqUnit_ge S hRM x hμν
    have hv := vectorBlockSpacing_pos S x
    have hpu : 0 < plaqUnit S μ ν x := by
      have : 0 < (S.L : ℝ) * plaqUnit S μ ν x := lt_of_lt_of_le hv hu
      exact pos_of_mul_pos_right this (by positivity)
    have hq : SequenceAverages.a0 S / plaqUnit S μ ν x ≤ (S.L : ℝ) * (SequenceAverages.a0 S / vectorBlockSpacing S x) := by
      rw [mul_div_assoc', div_le_div_iff₀ hpu hv]
      nlinarith
    have hq2 : (SequenceAverages.a0 S / plaqUnit S μ ν x) ^ 2 ≤
        (S.L : ℝ) ^ 2 * (SequenceAverages.a0 S / vectorBlockSpacing S x) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hq 2
    refine (hplaq μ ν x hμν hP1).trans ?_
    calc C * s * (SequenceAverages.a0 S / plaqUnit S μ ν x) ^ 2 ≤
          C * s * ((S.L : ℝ) ^ 2 * (SequenceAverages.a0 S / vectorBlockSpacing S x) ^ 2) :=
        mul_le_mul_of_nonneg_left hq2 hCs
      _ ≤ C * s * ((S.L : ℝ) ^ 3 * (SequenceAverages.a0 S / vectorBlockSpacing S x) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL3 (by positivity)) hCs
      _ = (S.L : ℝ) ^ 3 * (C * s) * (SequenceAverages.a0 S / vectorBlockSpacing S x) ^ 2 := by ring
  · -- the form
    have hx1 := hYt1 (hsh hx)
    have hv := vectorBlockSpacing_pos S x
    have h1 : vectorBlockSpacing S x * ‖fun μ => H μ x‖ ≤ C * α₁ := by
      have hc0 : 0 ≤ C * α₁ := by
        have := hfield x hx1 0 0
        have : 0 ≤ vectorBlockSpacing S x * ‖H 0 x‖ + vectorBlockSpacing S x ^ 2 *
            ‖(((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ • (Ad (U₀ 0 x) (H 0 (x + unit _ 0)) - H 0 x)‖ := by positivity
        linarith
      rw [mul_comm, ← le_div_iff₀ hv]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ => ?_
      rw [le_div_iff₀ hv, mul_comm]
      have := hfield x hx1 μ μ
      have : 0 ≤ vectorBlockSpacing S x ^ 2 *
          ‖(((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ • (Ad (U₀ μ x) (H μ (x + unit _ μ)) - H μ x)‖ := by positivity
      linarith
    have h2 : vectorBlockSpacing S x ^ 2 *
        ‖fun q : Fin 4 × Fin 4 => Transports.gradU (PairConcrete.aC S) U₀ H q x‖ ≤ C * α₁ := by
      have hv2 : 0 < vectorBlockSpacing S x ^ 2 := by positivity
      have hc0 : 0 ≤ C * α₁ := by
        have := hfield x hx1 0 0
        have : 0 ≤ vectorBlockSpacing S x * ‖H 0 x‖ + vectorBlockSpacing S x ^ 2 *
            ‖(((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ • (Ad (U₀ 0 x) (H 0 (x + unit _ 0)) - H 0 x)‖ := by positivity
        linarith
      rw [mul_comm, ← le_div_iff₀ hv2]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun q => ?_
      rw [le_div_iff₀ hv2, mul_comm]
      obtain ⟨ν, μ⟩ := q
      have h := hfield x hx1 μ ν
      have e : Transports.gradU (PairConcrete.aC S) U₀ H (ν, μ) x =
          (((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ • (Ad (U₀ ν x) (H μ (x + unit _ ν)) - H μ x) := rfl
      rw [e]
      have : 0 ≤ vectorBlockSpacing S x * ‖H μ x‖ := by positivity
      linarith
    linarith
  · -- the second entry `p`
    by_cases hI' : IsInteriorBond S (fineSet S (Ysh ∩ latSupport S W)) μ x
    · have e : p μ x = current (PairConcrete.aC S) hG UY μ x := by simp only [p, if_pos hI']
      rw [e]
      exact hbond UY μ x hI (hcurY μ x ⟨hYt1 hI.1.1, hYt1 hI.1.2⟩ (hSix μ x hI))
    · have e : p μ x = 0 := by simp only [p, if_neg hI']
      rw [e, norm_zero, mul_zero]; positivity

end WalkFamilies
end CoreLean

end
