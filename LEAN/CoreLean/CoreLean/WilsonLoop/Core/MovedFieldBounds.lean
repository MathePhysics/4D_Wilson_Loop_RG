module

public import CoreLean.WilsonLoop.Core.MovedFamilyConstants

/-!
# The image of the moved forms under the first average

In the proof of Supplement `lem:moved-families` the form `A''` of the moved pairs of run B is
mapped by the first average to `Y'' = Y_U(A'')`, and the moved pairs of run A are formed with the
inverse product field `𝐀^P` with `e^{ia₀𝐀^P}e^{ia₀Y'} = e^{ia₀Y''}`.

## Main statements

* `fieldBounds_firstMovedField_sub`: the three numbers of `Y_U(A' + Z) - Y_U(A')` are at most
  `6Cρ` plus the bound of the remainders, from Supplement `lem:regular-averages`(ii) and (iii).
  The bound `7Cρ` of `lem:moved-families` also needs the smallness conditions of that lemma and
  is not proved here.
* `exists_movedForm_eq`: the inverse product field `𝐀^P`, with its three numbers at most `2ϱ`
  when those of `Y'' - Y'` are at most `ϱ`.
* `fieldBounds_movedForm_neg`, `fieldBounds_of_movedForm_eq`: the two steps of its proof.

## Implementation notes

`𝐀^P` is the product field of `Y''` and `-Y'`. The estimate of `lem:product-field` for this pair
bounds its first two numbers by `1/8`. The same estimate for the pair `𝐀^P`, `Y'`, whose product
field is `Y''`, then gives the factor `2`, as `208ϱ_Pσ ≤ ϱ_P/2`.

## References

Supplement `lem:moved-families`, `lem:product-field`, `lem:regular-averages`,
`eq:moved-average-field`. Core `lem:logarithm`.
-/

@[expose] public section

noncomputable section

open Set
open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceOperators MultiscaleAverages RetainedSmallField
  RetainedVariational PairConcrete LatticePaths WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

namespace WilsonLoop

/-! ### The numbers of a field on a domain -/

section Numbers

variable {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))}

/-- `‖A + B‖_∞ ≤ ‖A‖_∞ + ‖B‖_∞` over the bonds of `X`. -/
theorem sup1On_add_le (A B : Form1 N (SequenceAverages.N0 S)) :
    sup1On S X (A + B) ≤ sup1On S X A + sup1On S X B :=
  supOn_add_le (fun q : Fin 4 × _ ↦ A q.1 q.2) (fun q : Fin 4 × _ ↦ B q.1 q.2)

/-- `‖∇_U(A + B)‖_∞ ≤ ‖∇_UA‖_∞ + ‖∇_UB‖_∞` over the cells of `X`. -/
theorem supGradOn_add_le (U : Config N (SequenceAverages.N0 S))
    (A B : Form1 N (SequenceAverages.N0 S)) :
    supGradOn S X U (A + B) ≤ supGradOn S X U A + supGradOn S X U B := by
  have hg (q : Fin 4 × Fin 4) (y : Site (SequenceAverages.N0 S)) :
      Transports.gradU (aC S) U (A + B) q y =
        Transports.gradU (aC S) U A q y + Transports.gradU (aC S) U B q y := by
    simpa only [one_smul] using gradU_add_smul (aC S) U A B 1 q y
  simp only [supGradOn, hg]
  exact supOn_add_le (fun q : Fin 4 × Fin 4 × _ ↦ Transports.gradU (aC S) U A (q.1, q.2.1) q.2.2)
    (fun q : Fin 4 × Fin 4 × _ ↦ Transports.gradU (aC S) U B (q.1, q.2.1) q.2.2)

@[simp] theorem sup1On_neg (A : Form1 N (SequenceAverages.N0 S)) :
    sup1On S X (-A) = sup1On S X A := by
  simp only [sup1On, Pi.neg_apply, norm_neg]

@[simp] theorem supGradOn_neg (U : Config N (SequenceAverages.N0 S))
    (A : Form1 N (SequenceAverages.N0 S)) : supGradOn S X U (-A) = supGradOn S X U A := by
  have hg (q : Fin 4 × Fin 4) (y : Site (SequenceAverages.N0 S)) :
      Transports.gradU (aC S) U (-A) q y = -Transports.gradU (aC S) U A q y := by
    simpa only [neg_one_smul] using gradU_smul (aC S) U A (-1) q y
  simp only [supGradOn, hg, norm_neg]

/-- `a_j‖B‖_∞ ≤ s + t` if `a_j‖A‖_∞ ≤ s` and `a_j‖B - A‖_∞ ≤ t`, over the bonds of `X`. -/
theorem sup1On_le_add {A B : Form1 N (SequenceAverages.N0 S)} {j : ℕ} {s t : ℝ}
    (hA : sp S.L S.k j * sup1On S X A ≤ s) (hB : sp S.L S.k j * sup1On S X (B - A) ≤ t) :
    sp S.L S.k j * sup1On S X B ≤ s + t := by
  have h := mul_le_mul_of_nonneg_left (sup1On_add_le (X := X) A (B - A))
    (Lattices.sp_pos (k := S.k) S.Lpos j).le
  rw [add_sub_cancel, mul_add] at h
  exact h.trans (add_le_add hA hB)

/-- `a_j²‖∇_UB‖_∞ ≤ s + t` if `a_j²‖∇_UA‖_∞ ≤ s` and `a_j²‖∇_U(B - A)‖_∞ ≤ t`, over the cells of
`X`. -/
theorem supGradOn_le_add {U : Config N (SequenceAverages.N0 S)}
    {A B : Form1 N (SequenceAverages.N0 S)} {j : ℕ} {s t : ℝ}
    (hA : sp S.L S.k j ^ 2 * supGradOn S X U A ≤ s)
    (hB : sp S.L S.k j ^ 2 * supGradOn S X U (B - A) ≤ t) :
    sp S.L S.k j ^ 2 * supGradOn S X U B ≤ s + t := by
  have h := mul_le_mul_of_nonneg_left (supGradOn_add_le (X := X) U A (B - A))
    (sq_nonneg (sp S.L S.k j))
  rw [add_sub_cancel, mul_add] at h
  exact h.trans (add_le_add hA hB)

/-- The smallest boxes of the pairs of a Hölder number at a scale `1 ≤ j ≤ k` do not wrap around
the torus: `2(L^j + 2) < n₀`, the hypothesis of `FieldBounds.congr`. -/
theorem two_mul_pow_add_two_lt_N0 {j : ℕ} (hj₀ : 1 ≤ j) (hj : j ≤ S.k) :
    2 * (S.L ^ j + 2) < SequenceAverages.N0 S := by
  have hL := S.three_le_L
  have h₁ : 3 ≤ S.L ^ j := hL.trans (Nat.le_self_pow (by omega) _)
  have h₂ : S.L ^ j ≤ S.L ^ S.k := Nat.pow_le_pow_right S.Lpos hj
  have h₃ : 3 ≤ S.L ^ S.mT := hL.trans (Nat.le_self_pow (by have := S.one_le_mT; omega) _)
  have h₄ : 3 * S.L ^ S.k ≤ S.L ^ S.mT * S.L ^ S.k := Nat.mul_le_mul_right _ h₃
  rw [SequenceAverages.N0_eq, pow_add]
  omega

end Numbers

/-! ### The image under the first average -/

/-- **`Y_U(A' + Z) - Y_U(A')`** has the three numbers at most
`6Cρ + C(a₀/a_j)^{1-β}(2σ + 4ρ)4ρ`, if the sum of the first two numbers of `A'` is at most `σ`, the
three numbers of `Z` are at most `2ρ`, and `2σ + 4ρ ≤ c` (Supplement `lem:moved-families`, the
image under `P`). The first term bounds the linear part, by `lem:regular-averages`(ii) and
`α_r ≤ c ≤ 1 ≤ C`, and the second the difference of the remainders, by (iii). The numbers `C, c` of
`lem:regular-averages` are assumed here (`RegularAverageConstants`). -/
theorem fieldBounds_firstMovedField_sub [NeZero N] {C c : ℝ} {A : SeqDom} (s : A.IsLocalShift)
    (hR : RegularAverageConstants G A.L C c) {j : ℕ} {X : Set (Tor (ellT A.L A.mT))}
    {U : Config N (SequenceAverages.N0 s.fine)} {αr : ℝ}
    (hset : IsRegularAverageSetting G s j X U αr) (hαrc : αr ≤ c) {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1)
    {A' Z : Form1 N (SequenceAverages.N0 s.fine)} {σ ρ : ℝ}
    (hA' : sp A.L A.k j * sup1On s.fine (plusDomain A X) A' +
      sp A.L A.k j ^ 2 * supGradOn s.fine (plusDomain A X) U A' ≤ σ)
    (hZ : FieldBounds s.fine (plusDomain A X) (j + 1) U β (2 * ρ) Z)
    (hsmall : 2 * σ + 4 * ρ ≤ c) :
    FieldBounds A X j (s.twoRunAverage U) β
      (6 * C * ρ + C * (a0 A / sp A.L A.k j) ^ (1 - β) * (2 * σ + 4 * ρ) * (4 * ρ))
      (firstMovedField U (aC s.fine) (A' + Z) - firstMovedField U (aC s.fine) A') := by
  have ha : aC s.fine ≠ 0 := Complex.ofReal_ne_zero.2 (a0_pos s.fine).ne'
  have hsp : sp s.fine.L s.fine.k (j + 1) = sp A.L A.k j := A.sp_shift j
  have hsj := Lattices.sp_pos (k := A.k) A.Lpos j
  have hρ : 0 ≤ 2 * ρ := hZ.nonneg
  have hC := hR.one_le
  have hα := hset.nonneg
  have hα₁ : αr ≤ 1 := hαrc.trans hR.le_one
  have hr₀ : 0 ≤ a0 A / sp A.L A.k j := div_nonneg (a0_pos A).le hsj.le
  have hr₁ : a0 A / sp A.L A.k j ≤ 1 := (div_le_one hsj).2 (a0_le_sp j)
  have hZ₁ := hZ.sup
  have hZ₂ := hZ.grad
  have hZ₃ := hZ.holder
  rw [hsp] at hZ₁ hZ₂ hZ₃
  -- The loss `C α_r t` of the gradient and of the Hölder number is at most `C`.
  have loss {t : ℝ} (ht₀ : 0 ≤ t) (ht : t ≤ 1) : C * αr * t ≤ C := by
    rw [mul_assoc]
    exact mul_le_of_le_one_right (by linarith) ((mul_le_of_le_one_right hα ht).trans hα₁)
  have hC₀ : 0 ≤ C := by linarith
  have hCρ : ρ ≤ C * ρ := le_mul_of_one_le_left (by linarith) hC
  -- The linear part.
  have hQ : FieldBounds A X j (s.twoRunAverage U) β (6 * C * ρ) (firstQ U Z) := by
    obtain ⟨h₁, h₂, h₃⟩ := hR.field s rfl hset hαrc hβ Z
    refine ⟨?_, h₂.trans ?_, h₃.trans ?_⟩
    · calc sp A.L A.k j * sup1On A X (firstQ U Z)
          ≤ sp A.L A.k j * (C * sup1On s.fine (plusDomain A X) Z) := by gcongr
        _ = C * (sp A.L A.k j * sup1On s.fine (plusDomain A X) Z) := by ring
        _ ≤ C * (2 * ρ) := by gcongr
        _ ≤ 6 * C * ρ := by linarith
    · have := mul_le_mul (loss hr₀ hr₁) hZ₁
        (mul_nonneg hsj.le (supOn_nonneg fun _ ↦ norm_nonneg _)) hC₀
      linarith
    · have := mul_le_mul (loss (Real.rpow_nonneg hr₀ _)
        (Real.rpow_le_one hr₀ hr₁ (sub_nonneg.2 hβ.2.le))) (add_le_add hZ₁ hZ₂)
        (add_nonneg (mul_nonneg hsj.le (supOn_nonneg fun _ ↦ norm_nonneg _))
          (mul_nonneg (sq_nonneg _) (supOn_nonneg fun _ ↦ norm_nonneg _))) hC₀
      linarith
  -- The remainder.
  have hr := hR.remainder s rfl hset hαrc hβ hA'
    (show _ ≤ 4 * ρ by linarith) hsmall
  rw [firstMovedField_eq U _ _ ha, firstMovedField_eq U _ _ ha, map_add, add_sub_add_comm,
    add_sub_cancel_left]
  exact hQ.add hr

/-! ### The inverse product field -/

section ProductField

variable [NeZero N] {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))} {j : ℕ}
  {V : Config N (SequenceAverages.N0 S)} {β σ ϱ : ℝ}
  {Y' Y'' AP : Form1 N (SequenceAverages.N0 S)}

/-- **The numbers of a factor of a product** (Supplement `lem:product-field`): if `𝐀^P` and `Y'`
have the product field `Y''` (`movedForm 𝐀^P Y' = Y''`, so `e^{ia₀𝐀^P}e^{ia₀Y'} = e^{ia₀Y''}`) on
the bonds of `X`, the first two numbers of `Y'` are at most `σ ≤ 1/416`, those of `𝐀^P` are at most
`1/8`, and the three numbers of `Y'' - Y'` are at most `ϱ`, then the three numbers of `𝐀^P` are at
most `2ϱ`: those of the defect `Y'' - Y' - 𝐀^P` are at most `208ϱ_Pσ ≤ ϱ_P/2`, with `ϱ_P` the larger
of the first two numbers of `𝐀^P`. -/
theorem fieldBounds_of_movedForm_eq (hj₀ : 1 ≤ j) (hj : j ≤ S.k)
    (hV : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, IsU (V μ x)) (hβ : β ∈ Icc (0 : ℝ) 1)
    (hY'1 : sp S.L S.k j * sup1On S X Y' ≤ σ) (hY'2 : sp S.L S.k j ^ 2 * supGradOn S X V Y' ≤ σ)
    (hσ : 416 * σ ≤ 1) (hd : FieldBounds S X j V β ϱ (Y'' - Y'))
    (hP₁ : sp S.L S.k j * sup1On S X AP ≤ 1 / 8)
    (hP₂ : sp S.L S.k j ^ 2 * supGradOn S X V AP ≤ 1 / 8)
    (hP : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ,
      RetainedSmallField.movedForm S AP Y' μ x = Y'' μ x) :
    FieldBounds S X j V β (2 * ϱ) AP := by
  have hsj := Lattices.sp_pos (k := S.k) S.Lpos j
  obtain ⟨P, hPdef⟩ : ∃ P, P = max (sp S.L S.k j * sup1On S X AP)
    (sp S.L S.k j ^ 2 * supGradOn S X V AP) := ⟨_, rfl⟩
  have hP1 : sp S.L S.k j * sup1On S X AP ≤ P := hPdef ▸ le_max_left _ _
  have hP2 : sp S.L S.k j ^ 2 * supGradOn S X V AP ≤ P := hPdef ▸ le_max_right _ _
  have hP₀ : 0 ≤ P := (mul_nonneg hsj.le (supOn_nonneg fun _ ↦ norm_nonneg _)).trans hP1
  have hσ₀ : 0 ≤ σ := (mul_nonneg hsj.le (supOn_nonneg fun _ ↦ norm_nonneg _)).trans hY'1
  have hdefect := fieldBounds_productDefect hj₀ hj hβ hV ⟨hP₀, hPdef ▸ max_le hP₁ hP₂⟩
    ⟨hσ₀, by linarith⟩ hP1 hP2 hY'1 hY'2
  -- `𝐀^P = (Y'' - Y') - (Y'' - 𝐀^P - Y')` on the bonds of `X`.
  have heq (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : x ∈ bondsOf (fineSet S X) μ) :
      ((Y'' - Y') + (-1 : ℂ) • (RetainedSmallField.movedForm S AP Y' - AP - Y')) μ x =
        AP μ x := by
    rw [neg_one_smul]
    change Y'' μ x - Y' μ x + -(RetainedSmallField.movedForm S AP Y' μ x - AP μ x - Y' μ x) = _
    rw [hP μ x hx]
    abel
  have hAP : FieldBounds S X j V β (ϱ + 1 * (208 * (P * σ))) AP :=
    (hd.add (hdefect.smul (s := -1) (by rw [norm_neg, norm_one]))).congr
      (two_mul_pow_add_two_lt_N0 hj₀ hj) heq
  have hhalf : P * (416 * σ) ≤ P := mul_le_of_le_one_right hP₀ hσ
  have hP₃ : P ≤ ϱ + 1 * (208 * (P * σ)) := hPdef.trans_le (max_le hAP.sup hAP.grad)
  exact hAP.of_le (by linarith)

/-- **The first bounds of the inverse product field** (Supplement `lem:product-field` for the two
fields `Y''` and `-Y'`): if the first two numbers of `Y'` are at most `σ`, the three numbers of
`Y'' - Y'` are at most `ϱ`, and `σ + ϱ ≤ 1/8`, then the three numbers of the product field
`movedForm Y'' (-Y') = (ia₀)⁻¹ log(e^{ia₀Y''}e^{-ia₀Y'})` are at most `ϱ + 208(σ + ϱ)σ`. -/
theorem fieldBounds_movedForm_neg (hj₀ : 1 ≤ j) (hj : j ≤ S.k)
    (hV : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, IsU (V μ x)) (hβ : β ∈ Icc (0 : ℝ) 1)
    (hY'1 : sp S.L S.k j * sup1On S X Y' ≤ σ) (hY'2 : sp S.L S.k j ^ 2 * supGradOn S X V Y' ≤ σ)
    (hσϱ : σ + ϱ ≤ 1 / 8) (hd : FieldBounds S X j V β ϱ (Y'' - Y')) :
    FieldBounds S X j V β (ϱ + 208 * ((σ + ϱ) * σ))
      (RetainedSmallField.movedForm S Y'' (-Y')) := by
  have hsj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hσ₀ : 0 ≤ σ := (mul_nonneg hsj.le (supOn_nonneg fun _ ↦ norm_nonneg _)).trans hY'1
  have hϱ₀ := hd.nonneg
  have h := fieldBounds_productDefect hj₀ hj hβ hV ⟨add_nonneg hσ₀ hϱ₀, hσϱ⟩
    ⟨hσ₀, (le_add_of_nonneg_right hϱ₀).trans hσϱ⟩ (sup1On_le_add hY'1 hd.sup)
    (supGradOn_le_add hY'2 hd.grad) ((sup1On_neg Y').symm ▸ hY'1)
    ((supGradOn_neg V Y').symm ▸ hY'2)
  have e : (Y'' - Y') + (RetainedSmallField.movedForm S Y'' (-Y') - Y'' - -Y') =
      RetainedSmallField.movedForm S Y'' (-Y') := by abel
  exact e ▸ hd.add h

end ProductField

/-- **The inverse product field** (Supplement `lem:product-field` and Core `lem:logarithm`(i)): for
`Y', Y''` with values in `𝔤^c` on the bonds of `X`, the first two numbers of `Y'` at most
`σ ≤ 1/416` and the three numbers of `Y'' - Y'` at most `ϱ ≤ 1/16`, there is a field `𝐀^P` with
values in `𝔤^c`, zero off the bonds of `X`, such that `𝐀^P` and `Y'` have the product field `Y''`
on these bonds (`movedForm 𝐀^P Y' = Y''`, so `e^{ia₀𝐀^P}e^{ia₀Y'} = e^{ia₀Y''}`), and its three
numbers are at most `2ϱ`. -/
theorem exists_movedForm_eq [NeZero N] (hG : G.LieInput) {S : SeqDom}
    {X : Set (Tor (ellT S.L S.mT))}
    {j : ℕ} (hj₀ : 1 ≤ j) (hj : j ≤ S.k) {V : Config N (SequenceAverages.N0 S)}
    (hV : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, V μ x ∈ G.carrier) {β σ ϱ : ℝ}
    (hβ : β ∈ Icc (0 : ℝ) 1) {Y' Y'' : Form1 N (SequenceAverages.N0 S)}
    (hY'm : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, Y' μ x ∈ G.lieC)
    (hY''m : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, Y'' μ x ∈ G.lieC)
    (hY'1 : sp S.L S.k j * sup1On S X Y' ≤ σ) (hY'2 : sp S.L S.k j ^ 2 * supGradOn S X V Y' ≤ σ)
    (hσ : 416 * σ ≤ 1) (hϱ : ϱ ≤ 1 / 16)
    (hd : FieldBounds S X j V β ϱ (Y'' - Y')) :
    ∃ AP : Form1 N (SequenceAverages.N0 S), (∀ μ x, AP μ x ∈ G.lieC) ∧
      (∀ μ x, x ∉ bondsOf (fineSet S X) μ → AP μ x = 0) ∧
      (∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, RetainedSmallField.movedForm S AP Y' μ x = Y'' μ x) ∧
      FieldBounds S X j V β (2 * ϱ) AP := by
  classical
  have ha := a0_pos S
  have haC : aC S ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hsj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hσ₀ : 0 ≤ σ := (mul_nonneg hsj.le (supOn_nonneg fun _ ↦ norm_nonneg _)).trans hY'1
  have hϱ₀ := hd.nonneg
  have hU : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, IsU (V μ x) :=
    fun μ x hx ↦ G.unitary _ (hV μ x hx)
  have hY''1 : sp S.L S.k j * sup1On S X Y'' ≤ σ + ϱ := sup1On_le_add hY'1 hd.sup
  have hsmall {Y : Form1 N (SequenceAverages.N0 S)} {e : ℝ}
      (h : sp S.L S.k j * sup1On S X Y ≤ e) (he : e < 1 / 4) {μ : Fin 4}
      {x : Site (SequenceAverages.N0 S)} (hx : x ∈ bondsOf (fineSet S X) μ) :
      a0 S * ‖Y μ x‖ < 1 / 4 := (a0_mul_norm_le_of_sup1On_le h hx).trans_lt he
  have hY'neg : sp S.L S.k j * sup1On S X (-Y') ≤ σ := by rwa [sup1On_neg]
  -- The field `(ia₀)⁻¹ log(e^{ia₀Y''}e^{-ia₀Y'})`, cut off outside the bonds of `X`.
  obtain ⟨AP, hAPx, hAP0⟩ : ∃ AP : Form1 N (SequenceAverages.N0 S),
      (∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ,
        AP μ x = RetainedSmallField.movedForm S Y'' (-Y') μ x) ∧
      ∀ μ x, x ∉ bondsOf (fineSet S X) μ → AP μ x = 0 :=
    ⟨fun μ x ↦ if x ∈ bondsOf (fineSet S X) μ then
      RetainedSmallField.movedForm S Y'' (-Y') μ x else 0,
      fun _ _ hx ↦ ite_eq_left hx, fun _ _ hx ↦ ite_eq_right hx⟩
  have hAP : FieldBounds S X j V β (ϱ + 208 * ((σ + ϱ) * σ)) AP :=
    (fieldBounds_movedForm_neg hj₀ hj hU hβ hY'1 hY'2 (by linarith) hd).congr
      (two_mul_pow_add_two_lt_N0 hj₀ hj) fun μ x hx ↦ (hAPx μ x hx).symm
  have h8 : ϱ + 208 * ((σ + ϱ) * σ) ≤ 1 / 8 := by
    have := mul_le_of_le_one_right (add_nonneg hσ₀ hϱ₀) hσ
    linarith
  have hprod : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ,
      RetainedSmallField.movedForm S AP Y' μ x = Y'' μ x := fun μ x hx ↦ by
    have norm_smul_lt {Z : Matrix (Fin N) (Fin N) ℂ} (h : a0 S * ‖Z‖ < 1 / 4) :
        ‖aC S • Z‖ < 1 / 4 := by rwa [Complex.norm_ofReal_smul_of_nonneg ha.le]
    have hlog : ‖aC S • Y'' μ x‖ + ‖-(aC S • Y' μ x)‖ < Real.log 2 := by
      rw [norm_neg]
      linarith [Real.log_two_gt_d9, norm_smul_lt (hsmall hY''1 (by linarith) hx),
        norm_smul_lt (hsmall hY'1 (by linarith) hx)]
    have hinv := RetainedUnit.psi_psi_neg hlog
    rw [neg_neg] at hinv
    rw [RetainedSmallField.movedForm, hAPx μ x hx, RetainedSmallField.movedForm,
      smul_inv_smul₀ haC, Pi.neg_apply, Pi.neg_apply, smul_neg, hinv, inv_smul_smul₀ haC]
  refine ⟨AP, fun μ x ↦ ?_, hAP0, hprod,
    fieldBounds_of_movedForm_eq hj₀ hj hU hβ hY'1 hY'2 hσ hd (hAP.sup.trans h8)
      (hAP.grad.trans h8) hprod⟩
  by_cases hx : x ∈ bondsOf (fineSet S X) μ
  · rw [hAPx μ x hx]
    exact psiField_mem_lieC (A₁ := Y'' μ) (A₂ := (-Y') μ) hG ha.le (hY''m μ x hx)
      ((GaugeGroup.lieCSubmodule hG).neg_mem (hY'm μ x hx)) (hsmall hY''1 (by linarith) hx)
      (hsmall hY'neg (by linarith) hx)
  · rw [hAP0 μ x hx]
    exact (GaugeGroup.lieCSubmodule hG).zero_mem

end WilsonLoop

end CoreLean
