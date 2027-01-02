module

public import CoreLean.WilsonLoop.Core.TwoRunTransposeArgPairing
public import CoreLean.WilsonLoop.Core.TwoRunConstraintTranspose
import CoreLean.WilsonLoop.Core.ParameterLineariseTranspose
import CoreLean.WilsonLoop.Core.TwoRunCubicTranspose
import CoreLean.WilsonLoop.Core.TwoRunGradientDataA
import CoreLean.WilsonLoop.Core.TwoRunLiftTransposeSupport
import CoreLean.WilsonLoop.Core.TwoRunMassBounds
import CoreLean.WilsonLoop.Core.TwoRunOperatorDefects
import CoreLean.WilsonLoop.Core.TwoRunQuadraticDefect
import CoreLean.WilsonLoop.Core.TwoRunTransposeBounds

/-!
# The transposed terms in the value entries of two runs

The value entry of Supplement `eq:gradient-representation` contains the transposes of the
derivatives of `𝖣` and of its cubic part `𝖣₃`, applied to `μ₁` and `μ₂`. This file compares
these terms in the two runs, after `𝓛ᵀ` has carried those of run B to run A.

## Main statements

* `TwoRunStep.constraintTranspose_eq_zero_of_far`: the transpose of a linear map which
  reads the bonds of the averages only vanishes farther than `2a_n` from `Z^B(σ)`.
* `TwoRunStep.exists_transposeTerms_sub_le`: both differences are at most
  `C ε_n (α + γ + ‖A'‖^B)` in the value norm of order `-3`.

## Implementation notes

The data `μ^A` on the rows of run A are extended by zero to those of run B (`rowsAT`), and
`𝓛ᵀF_Bᵀμ^B - F_Aᵀμ^A` is split into `𝓛ᵀF_Bᵀ(μ^B - μ^A)` and `(𝓛ᵀF_Bᵀ - F_Aᵀ)μ^A`. The two
terms of the gradient are instances of one estimate for linear maps `F_B`, `F_A`.

## References

* Supplement `prop:two-run-gradients`, `eq:gradient-representation`, `lem:form-lift`.
-/

public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.TwoRunStep

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages WalkLocal
  WalkFamilies PairConcrete ConcretePairing SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **A transpose from the rows of `Z^B(σ)` is supported near `Z^B(σ)`** (Supplement
`prop:two-run-gradients`): if a linear map `F` from the forms of run B to the data vanishes at the
forms which are zero at the bonds of the averages, then `Fᵀη` vanishes at the bonds which begin
farther than `2a_n` from `Z^B(σ)`, for all data `η`. -/
theorem constraintTranspose_eq_zero_of_far {T : TwoRunStep hG ν}
    {Yc : Set (Tor (ellT T.A.L T.A.mT))} {σ : Finset (Tor (ellT T.A.L T.A.mT))}
    (F : Form1 N (SequenceAverages.N0 T.shift.fine) →ₗ[ℂ]
      (retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ) → Mat))
    (hF : ∀ X, (∀ μ x, averageBonds (S := T.shift.fine) (T.zB Yc σ) μ x → X μ x = 0) → F X = 0)
    (η : retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ) → Mat) (i : Fin 4)
    (x : Site (SequenceAverages.N0 T.shift.fine))
    (hx : ∀ z ∈ T.zB Yc σ, 2 * T.spacing < dist (T.shift.fine.ef x) z) :
    retainedTripleSetConstraintTranspose (S := T.shift.fine) (T.zB Yc σ) F η i x = 0 := by
  refine WalkLocal.retainedConstraintTransposeOn_apply_eq_zero (S := T.shift.fine) _ F η
    fun M ↦ hF _ ?_
  rintro μ z ⟨b, hb⟩
  refine ite_eq_right ?_
  rintro ⟨rfl, rfl⟩
  exact (hx _ b.property).not_ge ((T.isFullB.dist_le_of_mem_layerAverageSupport b.val hb).trans_eq
    (congrArg (2 * ·) T.sp_fine_eq_spacing))

variable (hG ν) in
/-- **The difference of two transposes at different data** (Supplement `prop:two-run-gradients`):
for `α ≤ c` and linear maps `F_B`, `F_A` from the forms of the two runs to the data, of which `F_B`
reads the bonds of the averages only, `‖𝓛ᵀF_Bᵀμ^B - F_Aᵀμ^A‖_{∞,(-3)} ≤ C b m + e a`, where `b`
bounds `F_Bᵀ`, `m` bounds the difference of `μ^B` and `μ^A`, the latter extended by zero to the rows
of `Z^B(σ)` (`rowsAT`), `e` bounds `𝓛ᵀF_Bᵀ - F_Aᵀ` on the data of run A (extended in the same way
for `F_Bᵀ`), and `a` bounds `μ^A`, all in the norms of order `-3`. -/
private theorem exists_firstFormLiftT_constraintTranspose_sub_le :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ (FB : Form1 N (SequenceAverages.N0 T.shift.fine) →ₗ[ℂ]
          (retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ) → Mat))
        (FA : Form1 N (SequenceAverages.N0 T.A) →ₗ[ℂ]
          (retainedTripleSetRows (S := T.A) (T.zA Yc σ) → Mat))
        (μB : retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ) → Mat)
        (μA : retainedTripleSetRows (S := T.A) (T.zA Yc σ) → Mat) (b m e a : ℝ), 0 ≤ b → 0 ≤ e →
      (∀ X, (∀ μ x, averageBonds (S := T.shift.fine) (T.zB Yc σ) μ x → X μ x = 0) → FB X = 0) →
      (∀ η, landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-3)
          (retainedTripleSetConstraintTranspose (S := T.shift.fine) (T.zB Yc σ) FB η) ≤
        b * retainedTripleSetLayerOrderThreeNorm (S := T.shift.fine) (T.zB Yc σ) (fun _ ↦ 1) η) →
      retainedTripleSetLayerOrderThreeNorm (S := T.shift.fine) (T.zB Yc σ) (fun _ ↦ 1)
        (μB - T.rowsAT Yc σ μA) ≤ m →
      (∀ η, landauValueNorm (S := T.A) (fun _ ↦ 1) (-3)
          (firstFormLiftT (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
              (retainedTripleSetConstraintTranspose (S := T.shift.fine) (T.zB Yc σ) FB
                (T.rowsAT Yc σ η)) -
            retainedTripleSetConstraintTranspose (S := T.A) (T.zA Yc σ) FA η) ≤
        e * retainedTripleSetLayerOrderThreeNorm (S := T.A) (T.zA Yc σ) (fun _ ↦ 1) η) →
      retainedTripleSetLayerOrderThreeNorm (S := T.A) (T.zA Yc σ) (fun _ ↦ 1) μA ≤ a →
      landauValueNorm (S := T.A) (fun _ ↦ 1) (-3)
        (firstFormLiftT (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
            (retainedTripleSetConstraintTranspose (S := T.shift.fine) (T.zB Yc σ) FB μB) -
          retainedTripleSetConstraintTranspose (S := T.A) (T.zA Yc σ) FA μA) ≤
        C * (b * m) + e * a := by
  obtain ⟨c, hc, C, hC, H⟩ := exists_landauValueNorm_firstFormLiftT_le_of_support hG ν
  refine ⟨c, hc, C, hC, fun T hT Yc σ s hs FB FA μB μA b m e a hb he hF hFB hm hFA ha ↦ ?_⟩
  set tB := retainedTripleSetConstraintTranspose (S := T.shift.fine) (T.zB Yc σ) FB
  set lT := firstFormLiftT (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
  have hsplit : lT (tB μB) = lT (tB (μB - T.rowsAT Yc σ μA)) + lT (tB (T.rowsAT Yc σ μA)) :=
    (congrArg lT ((congrArg tB (sub_add_cancel _ _)).symm.trans (map_add tB _ _))).trans
      (map_add lT _ _)
  have h₁ := (H T hT Yc σ s hs (tB (μB - T.rowsAT Yc σ μA)) fun i x hx ↦ by
    by_contra! hfar
    exact hx (constraintTranspose_eq_zero_of_far FB hF _ i x hfar)).trans
      (mul_le_mul_of_nonneg_left ((hFB _).trans (mul_le_mul_of_nonneg_left hm hb)) hC)
  have h₂ := (hFA μA).trans (mul_le_mul_of_nonneg_left ha he)
  rw [hsplit, add_sub_assoc]
  exact (landauValueNorm_add_le _ (fun _ ↦ zero_le_one) _ _ _).trans (add_le_add h₁ h₂)

variable (hG) in
/-- **The transposed data of run A are small** (Supplement `prop:two-run-gradients`): for
`α + γ ≤ c`, real parameters and a small `𝔤`-valued `A'`, both `μ₁^A` and `μ₂^A` are at most
`C (α + γ + ‖A'‖^B)` in the norm of order `-3`. Linearising numbers are assumed here (expected
from `def:two-run-step`). -/
private theorem exists_liftTransposeA_le (hGc : IsClosed G.mats) (hν : ν.IsLinearising hG) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s → (∀ c ∈ σ, (s c).im = 0) →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine), (∀ μ x, A' μ x ∈ G.lie) →
        T.normB A' ≤ c →
        retainedTripleSetLayerOrderThreeNorm (S := T.A) (T.zA Yc σ) (fun _ ↦ 1)
            (retainedTripleSetLiftTranspose (S := T.A) hG _ (T.opsA Yc σ s)
              (T.famA.firstTransposeArg Yc σ s T.quadA (T.shiftedArgument Yc σ s A'))) ≤
          C * (T.α + T.γ + T.normB A') ∧
        retainedTripleSetLayerOrderThreeNorm (S := T.A) (T.zA Yc σ) (fun _ ↦ 1)
            (retainedTripleSetLiftTranspose (S := T.A) hG _ (T.opsA Yc σ s) T.quadA.J) ≤
          C * (T.α + T.γ + T.normB A') := by
  obtain ⟨c, hc, C, hC, H⟩ := exists_isSmallArgumentAt_A hG ν hGc hν
  obtain ⟨B⟩ := hν.exists_rowBounds
  have hB : 0 ≤ ν.Bs := zero_le_one.trans B.linearising.one_le_Bs
  let K := divergenceTransposeConst N ν.L ν.Bs ν.θ (ν.θ / 2)
  have hK : 0 ≤ K := divergenceTransposeConst_nonneg N ν.L _ _ hB
  refine ⟨min c (1 / (2 * (C + 1))), by positivity, K * ((36 + √N) * C), by positivity,
    fun T hT Yc σ s hs him A' hA' hr ↦ ?_⟩
  obtain ⟨hT₁, hT₂⟩ := le_min_iff.1 hT
  obtain ⟨hr₁, hr₂⟩ := le_min_iff.1 hr
  have hδ : 0 ≤ T.α + T.γ + T.normB A' :=
    add_nonneg (add_nonneg T.α_nonneg T.γ_nonneg) (T.normB_nonneg A')
  have he : C * (T.α + T.γ + T.normB A') ≤ 1 := by
    have h₁ := (le_div_iff₀' (by positivity)).1 (add_le_add hT₂ hr₂ |>.trans_eq
      (by field_simp; norm_num : _ = 1 / (C + 1)))
    linarith
  obtain ⟨h₁, h₂⟩ := (H T hT₁ Yc σ s hs him A' hA' hr₁).liftTranspose_le T.termsA T.twelve_le_L
    T.vectorBlockSpacing_A he (fun μ μ' x _ ↦ hs.isDefinedAtA.skew μ μ' x) hB
    (T.numA.θ_eq.symm ▸ T.tripleA Yc σ s hs ν.β (Or.inl rfl))
  have hKA : divergenceTransposeConst N T.A.L ν.Bs T.famA.θ (T.famA.θ / 2) = K := by
    rw [T.numA.L_eq, T.numA.θ_eq]
  rw [hKA] at h₁ h₂
  refine ⟨h₁.trans_eq (by ring), h₂.trans ?_⟩
  rw [mul_assoc K, mul_assoc (36 + √N)]
  refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (mul_nonneg hC hδ) ?_) hK
  linarith [Real.sqrt_nonneg N]

variable (hG) in
/-- **The two transposed terms of the value entry in the two runs** (Supplement
`prop:two-run-gradients`, `eq:gradient-representation`): for `α + γ ≤ c`, real parameters and a
form `A'` of run B with values in `𝔤` and `‖A'‖^B ≤ c`, the difference of `𝓛ᵀ𝔇^B(A')ᵀμ₁^B` and
`𝔇^A(A'')ᵀμ₁^A`, and the like difference of `𝔇₃` and `μ₂`, are at most `C ε_n (α + γ + ‖A'‖^B)`
in the value norm of order `-3`, on all bonds of run A. Here `μᵢ` are the transposes of `H` at
`firstTransposeArg` and at the current. Linearising numbers and closeness of the operators are
assumed here (expected from `def:two-run-step` and `lem:two-run-parameter-operators`). -/
theorem exists_transposeTerms_sub_le (hGc : IsClosed G.mats) (hν : ν.IsLinearising hG)
    {D : ℝ} (hD : 0 ≤ D) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s → (∀ c ∈ σ, (s c).im = 0) →
      T.HasCloseOperators Yc σ s (D * T.ε) →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine), (∀ μ x, A' μ x ∈ G.lie) →
        T.normB A' ≤ c →
        landauValueNorm (S := T.A) (fun _ ↦ 1) (-3)
          (firstFormLiftT (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
              (T.famB.liftTranspose Yc σ s T.quadB
                (fderiv ℂ (T.famB.linearise Yc σ s T.quadB) A')
                (T.famB.firstTransposeArg Yc σ s T.quadB A')) -
            T.famA.liftTranspose Yc σ s T.quadA
              (fderiv ℂ (T.famA.linearise Yc σ s T.quadA) (T.shiftedArgument Yc σ s A'))
              (T.famA.firstTransposeArg Yc σ s T.quadA (T.shiftedArgument Yc σ s A'))) ≤
          C * T.ε * (T.α + T.γ + T.normB A') ∧
        landauValueNorm (S := T.A) (fun _ ↦ 1) (-3)
          (firstFormLiftT (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
              (T.famB.liftTranspose Yc σ s T.quadB
                (fderiv ℂ (fun X ↦ T.famB.linearise Yc σ s T.quadB X -
                  retainedTripleSetQuadratic (S := T.shift.fine) (T.zB Yc σ) T.quadB.U
                    (retainedLieProjection (S := T.shift.fine) hG X).val
                    (retainedLieProjection (S := T.shift.fine) hG X).val) A') T.quadB.J) -
            T.famA.liftTranspose Yc σ s T.quadA
              (fderiv ℂ (fun X ↦ T.famA.linearise Yc σ s T.quadA X -
                  retainedTripleSetQuadratic (S := T.A) (T.zA Yc σ) T.quadA.U
                    (retainedLieProjection (S := T.A) hG X).val
                    (retainedLieProjection (S := T.A) hG X).val)
                (T.shiftedArgument Yc σ s A')) T.quadA.J) ≤
          C * T.ε * (T.α + T.γ + T.normB A') := by
  classical
  obtain ⟨B⟩ := hν.exists_rowBounds
  obtain ⟨c₀, hc₀, C₀, hC₀, H₀⟩ := exists_firstFormLiftT_constraintTranspose_sub_le hG ν
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ := exists_pair_transposeArgs_sub_le hG hGc hν hD
  obtain ⟨c₂, hc₂, C₂, hC₂, H₂⟩ :=
    ParameterFamilies.exists_constraintTranspose_le_of_isNumbersOf hν
  obtain ⟨c₃, hc₃, C₃, hC₃, H₃⟩ := exists_constraintTranspose_linearise_sub_le hG hGc hν
  obtain ⟨c₄, hc₄, C₄, hC₄, H₄⟩ := exists_constraintTranspose_lineariseCubic_sub_le hG hGc hν hD
  obtain ⟨c₅, hc₅, C₅, hC₅, H₅⟩ := exists_liftTransposeA_le hG hGc hν
  refine ⟨min (min c₀ (min c₁ c₂)) (min (min c₃ c₄) (min c₅ 1)), by positivity,
    C₀ * (C₂ * (N * C₁)) + (C₃ + C₄) * C₅, by positivity, fun T hT Yc σ s hs him hcl A' hA' hr ↦ ?_⟩
  simp only [le_min_iff] at hT hr
  obtain ⟨⟨hT₀, hT₁, -⟩, ⟨hT₃, hT₄⟩, hT₅, -⟩ := hT
  obtain ⟨⟨-, hr₁, hr₂⟩, ⟨hr₃, hr₄⟩, hr₅, hr₆⟩ := hr
  have hα := T.α_nonneg
  have hγ := T.γ_nonneg
  have hε := T.ε_pos.le
  have hr₀ := T.normB_nonneg A'
  have hA'c (μ x) : A' μ x ∈ G.lieC := G.lie_subset_lieC (hA' μ x)
  have hu := T.landauValueNorm_le_normB A'
  have hu₀ := landauValueNorm_nonneg (S := T.shift.fine) (fun _ ↦ 1) (fun _ ↦ zero_le_one) (-1) A'
  have hu₁ := hu.trans hr₆
  have hpair := H₁ T (by linarith) Yc σ s hs him hcl
  have hdB := (H₂ T.numB T.termsB.three_le hs.isDefinedAtB
    (T.tripleB Yc σ s hs ν.β₀ (Or.inr rfl))).1 A' hA'c (hu.trans hr₂)
  obtain ⟨hμ₁, hμ₂⟩ := H₅ T hT₅ Yc σ s hs him A' hA' hr₅
  have hrow := (B.linearising.rowBounds B.rows T.numB T.termsB.three_le hs.isDefinedAtB).1
  set δ := T.α + T.γ + T.normB A' with hδ
  have hδ₀ : 0 ≤ δ := by positivity
  -- The data of the two runs differ by `C ε_n δ`.
  have hm₁ := layerOrderThreeNorm_liftTranspose_sub_rowsAT_le hs (T.opsB Yc σ s) (T.opsA Yc σ s)
    _ _ (K := C₁ * T.ε * δ) (by positivity) fun row Z ↦
      ((hpair row Z).1 A' hA' hr₁).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        (mul_nonneg T.spacing_pos.le (norm_nonneg Z)))
  have hm₂ := layerOrderThreeNorm_liftTranspose_sub_rowsAT_le hs (T.opsB Yc σ s) (T.opsA Yc σ s)
    _ _ (K := C₁ * T.ε * δ) (by positivity) fun row Z ↦
      (hpair row Z).2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        (mul_nonneg T.spacing_pos.le (norm_nonneg Z)))
  have hsum {K : ℝ} (hK : 0 ≤ K) (hle : K ≤ C₃ + C₄) :
      C₀ * (C₂ * (N * (C₁ * T.ε * δ))) + K * T.ε * T.normB A' * (C₅ * δ) ≤
        (C₀ * (C₂ * (N * C₁)) + (C₃ + C₄) * C₅) * T.ε * δ := by
    have h : K * T.ε * T.normB A' * (C₅ * δ) ≤ (C₃ + C₄) * T.ε * 1 * (C₅ * δ) := by gcongr
    linarith
  rw [ParameterFamilies.liftTranspose_eq, ParameterFamilies.liftTranspose_eq,
    ParameterFamilies.liftTranspose_eq, ParameterFamilies.liftTranspose_eq]
  constructor
  · refine (H₀ T (by linarith) Yc σ s hs _ _ _ _ C₂ _ (C₃ * T.ε * T.normB A') _ hC₂
      (by positivity) (fun X hX ↦ ?_) (fun η ↦ (hdB η).1.trans ?_) hm₁
      (H₃ T (by linarith) Yc σ s hs A' hA'c hr₃) hμ₁).trans (hsum hC₃ (by linarith))
    · exact ParameterFamilies.fderiv_linearise_apply_eq_zero T.termsB T.twelve_le_L hX
    · exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC₂ hu₁)
        (retainedTripleSetLayerOrderThreeNorm_nonneg _ _ (fun _ ↦ zero_le_one) η)
  · refine (H₀ T (by linarith) Yc σ s hs _ _ _ _ C₂ _ (C₄ * T.ε * T.normB A') _ hC₂
      (by positivity) (fun X hX ↦ ?_) (fun η ↦ (hdB η).2.trans ?_) hm₂
      (H₄ T (by linarith) Yc σ s hs hcl A' hA'c hr₄) hμ₂).trans (hsum hC₄ (by linarith))
    · exact ParameterFamilies.fderiv_lineariseCubic_apply_eq_zero T.termsB T.twelve_le_L
        (fun b ↦ (hrow b).analytic_zero.contDiffAt) hX
    · exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC₂ (pow_le_one₀ hu₀ hu₁))
        (retainedTripleSetLayerOrderThreeNorm_nonneg _ _ (fun _ ↦ zero_le_one) η)

end CoreLean.WilsonLoop.TwoRunStep
