module

public import CoreLean.StepFluct
public import CoreLean.StepActMeanW

/-!
# The potentials of the regular terms at an outer field

`lem:outer-potentials` (Core, `BALABAN_CORE.tex`): in the setting of `prop:localised-action`(v), with the
region `𝒪 = Ω_{n+1}` and the potentials `𝐕(Y; A)` at the background, let `Λ' ⊂ 𝒪` be a union of cubes of
`π_{n+1}`, and let the field on the bonds of `𝖻^*(𝒪)` outside `𝖻^*(Λ')` be a fixed function `A^out`. The
sum of the potentials splits into the part of the domains which do not meet `Λ'`, which does not depend on
`A^in`, and potentials of `A^in` with the bounds of `def:fluctuation-data`(ii) for the constant
`ε°_V = C₁₀ ε^f M^q (1 + 64 M⁸ t^out (t^in + t^out))`.

* `norm_outer_form_le`: the two terms of the quadratic form with the outer field.
* `outer_potentials_sum`: the split `eq:outer-potentials`.
* `Potential.Bounds.outer_form`: the form and the bounds of a potential at the sum of two fields.
* `outer_potentials_isPot`: the form and the bounds of the potentials of the domains which meet `Λ'`.
-/

@[expose] public section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal MultiscaleAverages RetainedUnit
  RetainedGauge RetainedSmallField Contracted Contracted.Grid WalkFamilies

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- **The terms of the quadratic form with the outer field** (Core, the proof of `lem:outer-potentials`):
for a form `𝒬` with `‖𝒬(b, b')‖ ≤ K`, and fields `A`, `B` with values at most `t`, `t'` which vanish off a
set of at most `m` bonds, `½⟨A + B, 𝒬(A + B)⟩ - ½⟨A, 𝒬A⟩` is at most `m² (t t' + ½ t'²) K`. -/
theorem norm_outer_form_le {S : SeqDom} {n : ℕ} (Q : Bd S n → Bd S n → Mat →L[ℂ] Mat →L[ℂ] ℂ) {K t t' m : ℝ}
    (hK : 0 ≤ K) (ht : 0 ≤ t) (ht' : 0 ≤ t') (hQ : ∀ b b', ‖Q b b'‖ ≤ K) (A B : Fd N S n) (P : Finset (Bd S n))
    (hP : (P.card : ℝ) ≤ m) (hA : ∀ b : Bd S n, ‖A b.1 b.2‖ ≤ t) (hB : ∀ b : Bd S n, ‖B b.1 b.2‖ ≤ t')
    (hA0 : ∀ b ∉ P, A b.1 b.2 = 0) (hB0 : ∀ b ∉ P, B b.1 b.2 = 0) :
    ‖1 / 2 * ∑ b, ∑ b', Q b b' ((A + B) b.1 b.2) ((A + B) b'.1 b'.2) -
      1 / 2 * ∑ b, ∑ b', Q b b' (A b.1 b.2) (A b'.1 b'.2)‖ ≤ m ^ 2 * ((t * t' + 1 / 2 * t' ^ 2) * K) := by
  have hterm : ∀ b b', ‖Q b b' ((A + B) b.1 b.2) ((A + B) b'.1 b'.2) - Q b b' (A b.1 b.2) (A b'.1 b'.2)‖ ≤
      if b ∈ P ∧ b' ∈ P then (2 * (t * t') + t' ^ 2) * K else 0 := by
    intro b b'
    have hbd : ∀ X Y : Mat, ‖Q b b' X Y‖ ≤ K * ‖X‖ * ‖Y‖ := fun X Y ↦
      ((Q b b' X).le_opNorm Y).trans (mul_le_mul_of_nonneg_right
        (((Q b b').le_opNorm X).trans (mul_le_mul_of_nonneg_right (hQ b b') (norm_nonneg _))) (norm_nonneg _))
    have e : Q b b' ((A + B) b.1 b.2) ((A + B) b'.1 b'.2) - Q b b' (A b.1 b.2) (A b'.1 b'.2) =
        Q b b' (A b.1 b.2) (B b'.1 b'.2) + Q b b' (B b.1 b.2) (A b'.1 b'.2) +
          Q b b' (B b.1 b.2) (B b'.1 b'.2) := by
      simp only [Pi.add_apply, map_add, _root_.add_apply]; ring
    rw [e]
    split_ifs with h
    · refine norm_add₃_le.trans ?_
      have hprod : ∀ {X Y : Mat} {x y : ℝ}, ‖X‖ ≤ x → ‖Y‖ ≤ y → 0 ≤ x → ‖Q b b' X Y‖ ≤ K * (x * y) :=
        fun {X Y x y} hX hY hx ↦ (hbd X Y).trans (by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul hX hY (norm_nonneg _) hx) hK)
      linarith only [hprod (hA b) (hB b') ht, hprod (hB b) (hA b') ht', hprod (hB b) (hB b') ht']
    · have h0 : (A b.1 b.2 = 0 ∧ B b.1 b.2 = 0) ∨ (A b'.1 b'.2 = 0 ∧ B b'.1 b'.2 = 0) := by
        rcases not_and_or.1 h with h1 | h1
        · exact Or.inl ⟨hA0 _ h1, hB0 _ h1⟩
        · exact Or.inr ⟨hA0 _ h1, hB0 _ h1⟩
      rcases h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  have hP' : (P.card : ℝ) ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hP 2
  have hc : 0 ≤ (2 * (t * t') + t' ^ 2) * K := by positivity
  have hsum : ∑ b, ∑ b', (if b ∈ P ∧ b' ∈ P then (2 * (t * t') + t' ^ 2) * K else 0) =
      (P.card : ℝ) ^ 2 * ((2 * (t * t') + t' ^ 2) * K) := by
    have h1 : ∀ b, ∑ b', (if b ∈ P ∧ b' ∈ P then (2 * (t * t') + t' ^ 2) * K else 0) =
        if b ∈ P then (P.card : ℝ) * ((2 * (t * t') + t' ^ 2) * K) else 0 := fun b ↦ by
      by_cases hb : b ∈ P
      · simp [hb, Finset.sum_ite_mem]
      · simp [hb]
    simp only [h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul]
  simp only [← Finset.sum_sub_distrib]
  have h2 : ‖∑ b, ∑ b', (Q b b' ((A + B) b.1 b.2) ((A + B) b'.1 b'.2) - Q b b' (A b.1 b.2) (A b'.1 b'.2))‖ ≤
      (P.card : ℝ) ^ 2 * ((2 * (t * t') + t' ^ 2) * K) := by
    rw [← hsum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun b' _ ↦ hterm b b'))
  have h3 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h3]
  have h4 := h2.trans (mul_le_mul_of_nonneg_right hP' hc)
  linarith only [h4]

variable {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L}
  {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀)
  (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀)

/-- The potential `𝐕(Y; A)` at the background, for a set `Y` of cubes of `π_n`. -/
def bgPotential (Y : Finset (scaleGrid 𝒢.S n).Idx) (A : 𝒢.Fld) : ℂ := (𝒱.Vb 𝒢 𝒞 (gset 𝒢.S n Y)).V A

/-- **The constant `ε°_V`** (`eq:outer-potentials-constant`). -/
def outerPotentialConst (𝔫 : FluctNums) (M tin tout : ℝ) : ℝ :=
  𝔫.C₁₀ * 𝔫.εf * M ^ 𝔫.q * (1 + 64 * M ^ 8 * tout * (tin + tout))

variable {𝒢} {𝒞} {Λ₀ Λ' : Finset (scaleGrid 𝒢.S (n + 1)).Idx} {tin tout : ℝ} {Aout : 𝒢.Fld}

/-- The bonds `𝖻^*(Λ')`. -/
abbrev innerBonds (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM)
    (Λ' : Finset (scaleGrid 𝒢.S (n + 1)).Idx) : Set (Bd 𝒢.S n) := bStarΛ 𝒢.S n (gset 𝒢.S (n + 1) Λ')

/-- The field `A^in + A^out` is a real field of the step. -/
theorem isRealField_add (hbs : 𝒢.bs = bStarO 𝒢.S n) (hεf : 0 < 𝔫.εf)
    (hin : 𝒞.g * tin ≤ 𝔫.εf) (hout : 𝒞.g * tout ≤ 𝔫.εf)
    (hAout : Aout ∈ SmallFd G (bStarO 𝒢.S n \ innerBonds 𝒢 Λ') tout) {A : 𝒢.Fld}
    (hA : A ∈ SmallFd G (innerBonds 𝒢 Λ') tin) : 𝒢.IsRealField 𝒞.g 𝔫.εf (A + Aout) := by
  have hg := 𝒞.g_pos
  have hle : ∀ {t : ℝ}, 𝒞.g * t ≤ 𝔫.εf → t ≤ 𝔫.εf / 𝒞.g := fun h ↦ by rwa [le_div_iff₀ hg, mul_comm]
  refine FluctStep.real_of_lt hg hεf (fun μ y ↦ (G.lieSubmodule hG).add_mem (hA.1 μ y) (hAout.1 μ y)) (fun μ y h ↦ ?_)
    fun μ y ↦ ?_
  · rw [hbs] at h
    rw [Pi.add_apply, Pi.add_apply, hA.2.1 μ y fun h' ↦ h h'.1, hAout.2.1 μ y fun h' ↦ h h'.1, add_zero]
  · rw [Pi.add_apply, Pi.add_apply]
    by_cases h : (μ, y) ∈ innerBonds 𝒢 Λ'
    · rw [hAout.2.1 μ y fun h' ↦ h'.2 h, add_zero]
      exact (hA.2.2 μ y).trans_le (hle hin)
    · rw [hA.2.1 μ y h, zero_add]
      exact (hAout.2.2 μ y).trans_le (hle hout)

/-- **`eq:outer-potentials`**: the potentials of the domains which do not meet `Λ'` are their values at the
outer field, which do not depend on `A^in`. -/
theorem outer_potentials_sum (hargs : BgArgs 𝒢.OD 𝒞.T 𝒢.D.U) (hbs : 𝒢.bs = bStarO 𝒢.S n) (hΛ₀ : gset 𝒢.S (n + 1) Λ₀ = 𝒢.Λ) (hΛ' : Λ' ⊆ Λ₀)
    (hεf : 0 < 𝔫.εf) (htin : 0 < tin) (hin : 𝒞.g * tin ≤ 𝔫.εf) (hout : 𝒞.g * tout ≤ 𝔫.εf)
    (hAout : Aout ∈ SmallFd G (bStarO 𝒢.S n \ innerBonds 𝒢 Λ') tout) {A : 𝒢.Fld}
    (hA : A ∈ SmallFd G (innerBonds 𝒢 Λ') tin) :
    ∑ Y ∈ Finset.univ.filter (Meets Λ₀), bgPotential 𝒱 𝒢 𝒞 Y (A + Aout) =
      ∑ Y ∈ Finset.univ.filter (fun Y ↦ Meets Λ₀ Y ∧ Disjoint (gset 𝒢.S n Y) (gset 𝒢.S (n + 1) Λ')),
          bgPotential 𝒱 𝒢 𝒞 Y Aout +
        ∑ Y ∈ Finset.univ.filter (Meets Λ'), bgPotential 𝒱 𝒢 𝒞 Y (A + Aout) := by
  have hn := 𝒢.step.lt_k.le
  have hzero : (0 : 𝒢.Fld) ∈ SmallFd G (innerBonds 𝒢 Λ') tin :=
    ⟨fun _ _ ↦ G.zero_mem_lie, fun _ _ _ ↦ rfl, fun _ _ ↦ by simpa using htin⟩
  have hr := isRealField_add hbs hεf hin hout hAout hA
  have hr0 := isRealField_add hbs hεf hin hout hAout hzero
  rw [zero_add] at hr0
  rw [← Finset.sum_filter_add_sum_filter_not _ fun Y ↦ Disjoint (gset 𝒢.S n Y) (gset 𝒢.S (n + 1) Λ'),
    Finset.filter_filter, Finset.filter_filter]
  congr 1
  · refine Finset.sum_congr rfl fun Y hY ↦ ?_
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hY
    refine (((𝒱.clauses 𝒢).1 𝒞 hargs).2.2 _ (yMeets_gset hn hΛ₀ h1) _ hr).2 _ hr0 (fun μ x hx _ ↦ ?_) |>.1
    rw [Pi.add_apply, Pi.add_apply, hA.2.1 μ x fun h ↦ Set.disjoint_left.1 h2 hx h.2.1, zero_add]
  · refine Finset.sum_congr (Finset.filter_congr fun Y _ ↦ ⟨fun h ↦ ⟨h.1.1, ?_⟩, fun h ↦ ⟨⟨h.1, ?_⟩, ?_⟩⟩)
      fun _ _ ↦ rfl
    · exact Set.not_disjoint_iff_nonempty_inter.1 h.2
    · exact h.2.mono (Set.inter_subset_inter_right _ (gset_mono hΛ'))
    · exact Set.not_disjoint_iff_nonempty_inter.2 h.2

/-- **The form and the bounds of a potential at the sum of two fields** on the bonds of `𝖻^*_n` in `Y`, as a function of the first (Core, the proofs of
`lem:outer-potentials` and `prop:inner-pairs`): the terms of the quadratic form with the second field `B` are added to the third part, and the form keeps its bound. -/
theorem _root_.CoreLean.RetainedUnit.Potential.Bounds.outer_form {W : Potential 𝒢} {Y : Finset (scaleGrid 𝒢.S n).Idx} {A B : 𝒢.Fld}
    (hb : W.Bounds (gset 𝒢.S n Y) 𝔫.C₁₀ E₀ 𝔫.εf 𝔫.q (A + B)) (hM : 6 ≤ (𝒢.S.L : ℝ) ^ 𝒢.S.mM) (hκ : 1 ≤ κ) (hE : 1 ≤ E₀) (hC : 0 < 𝔫.C₁₀) (hεf : 0 < 𝔫.εf)
    (htin : 0 < tin) (htout : 0 < tout) (hA : ∀ μ y, ‖A μ y‖ ≤ tin) (hB : ∀ μ y, ‖B μ y‖ ≤ tout) (hA0 : ∀ μ y, (μ, y) ∉ S₀ 𝒢.S n 𝒢.bs Y → A μ y = 0)
    (hB0 : ∀ μ y, (μ, y) ∉ S₀ 𝒢.S n 𝒢.bs Y → B μ y = 0) :
    ∃ (Qf : Bd 𝒢.S n → Bd 𝒢.S n → Mat →L[ℂ] Mat →L[ℂ] ℂ) (V'' : ℂ),
      W.V (A + B) = 1 / 2 * ∑ b, ∑ b', Qf b b' (A b.1 b.2) (A b'.1 b'.2) + V'' ∧
      (∀ b b', ‖Qf b b'‖ ≤ 𝔫.C₁₀ * 𝔫.εf * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ 𝔫.q * Real.exp (-2 * κ * (dn Y + Y.card))) ∧
      ‖V''‖ ≤ E₀ * outerPotentialConst 𝔫 ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) tin tout * Real.exp (-(4 / 5) * κ * dn Y) := by
  have hn := 𝒢.step.lt_k.le
  set M : ℝ := (𝒢.S.L : ℝ) ^ 𝒢.S.mM with hMdef
  have eM : M = (R₀.L : ℝ) ^ mM := by rw [hMdef, 𝒢.L_eq, 𝒢.mM_eq]
  have hM0 : 0 ≤ M := by linarith only [hM]
  set e₀ : ℝ := 𝔫.C₁₀ * 𝔫.εf * M ^ 𝔫.q with he₀
  have he₀0 : 0 ≤ e₀ := by positivity
  set X : ℝ := 64 * M ^ 8 * tout * (tin + tout) with hX
  have hX0 : 0 ≤ X := by positivity
  have hd0 : 0 ≤ dn Y := (scaleGrid 𝒢.S n).d_nonneg Y ∅
  have hform : ∀ b b', ‖W.Qf (A + B) b b'‖ ≤ e₀ * Real.exp (-2 * κ * (dn Y + Y.card)) := fun b b' ↦ by
    have h1 := hb.form b b'
    rw [linearSize_gset hn, show 𝒢.card (gset 𝒢.S n Y) = Y.card from ncard_gset hn Y, ← eM] at h1
    exact h1
  have hrest : ‖W.V'' (A + B)‖ ≤ E₀ * e₀ * Real.exp (-(4 / 5) * κ * dn Y) := by
    have h1 := hb.rest
    rw [linearSize_gset hn, ← eM] at h1
    exact h1.trans_eq (by rw [he₀]; ring)
  set P : Finset (Bd 𝒢.S n) := Finset.univ.filter fun b ↦ b ∈ S₀ 𝒢.S n 𝒢.bs Y with hP
  have hcard : (P.card : ℝ) ≤ 8 * M ^ 4 * Y.card := card_S₀_le 𝒢.S hn hM 𝒢.bs Y
  have hout0 := norm_outer_form_le (W.Qf (A + B)) (K := e₀ * Real.exp (-2 * κ * (dn Y + Y.card)))
    (by positivity) htin.le htout.le hform A B P hcard (fun b ↦ hA b.1 b.2)
    (fun b ↦ hB b.1 b.2)
    (fun b h ↦ hA0 b.1 b.2 fun h' ↦ h (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩))
    (fun b h ↦ hB0 b.1 b.2 fun h' ↦ h (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩))
  set Δ : ℂ := 1 / 2 * ∑ b, ∑ b', W.Qf (A + B) b b' ((A + B) b.1 b.2) ((A + B) b'.1 b'.2) -
    1 / 2 * ∑ b, ∑ b', W.Qf (A + B) b b' (A b.1 b.2) (A b'.1 b'.2) with hΔ
  have hconst : outerPotentialConst 𝔫 M tin tout = e₀ * (1 + X) := by rw [outerPotentialConst]
  refine ⟨W.Qf (A + B), Δ + W.V'' (A + B), ?_, hform, ?_⟩
  · refine hb.eq.trans ?_
    rw [Potential.quad, hΔ]
    ring
  · -- `#(Y)² e^{-2κ#(Y)} ≤ 1`
    have hcardexp : (Y.card : ℝ) ^ 2 * Real.exp (-2 * κ * (dn Y + Y.card)) ≤
        Real.exp (-(4 / 5) * κ * dn Y) := by
      have h1 : (Y.card : ℝ) ≤ Real.exp Y.card := by linarith only [Real.add_one_le_exp (Y.card : ℝ)]
      have h2 : (Y.card : ℝ) ^ 2 ≤ Real.exp (2 * Y.card) := by
        refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2).trans_eq ?_
        rw [← Real.exp_nat_mul]; norm_num
      refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h3 := mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg (α := ℝ) Y.card)
      have h4 : 0 ≤ κ * dn Y := mul_nonneg (zero_le_one.trans hκ) hd0
      linarith only [h3, h4]
    have hΔ' : ‖Δ‖ ≤ e₀ * X * Real.exp (-(4 / 5) * κ * dn Y) := by
      refine hout0.trans ?_
      have h1 : tin * tout + 1 / 2 * tout ^ 2 ≤ tout * (tin + tout) := by
        linarith only [sq_nonneg tout]
      calc _ = 64 * M ^ 8 * (tin * tout + 1 / 2 * tout ^ 2) * e₀ *
            ((Y.card : ℝ) ^ 2 * Real.exp (-2 * κ * (dn Y + Y.card))) := by ring
        _ ≤ 64 * M ^ 8 * (tout * (tin + tout)) * e₀ * Real.exp (-(4 / 5) * κ * dn Y) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1
              (by positivity)) he₀0) hcardexp (by positivity) (by positivity)
        _ = _ := by rw [hX]; ring
    rw [hconst]
    have hexp := (Real.exp_pos (-(4 / 5) * κ * dn Y)).le
    have h5 : e₀ * X * Real.exp (-(4 / 5) * κ * dn Y) ≤ E₀ * (e₀ * X * Real.exp (-(4 / 5) * κ * dn Y)) :=
      le_mul_of_one_le_left (by positivity) hE
    refine (norm_add_le _ _).trans ?_
    linarith only [hΔ', hrest, h5]

/-- **`lem:outer-potentials`, the potentials `𝐕°(Y; A^in) = 𝐕(Y; A^in + A^out)`** of the domains which meet
`Λ'` have the form and the bounds of `def:fluctuation-data`(ii) for the constants `(κ, E₀, ε°_V)`. -/
theorem outer_potentials_isPot (hargs : BgArgs 𝒢.OD 𝒞.T 𝒢.D.U) (hbs : 𝒢.bs = bStarO 𝒢.S n) (hΛ₀ : gset 𝒢.S (n + 1) Λ₀ = 𝒢.Λ) (hΛ' : Λ' ⊆ Λ₀)
    (hM : 6 ≤ (𝒢.S.L : ℝ) ^ 𝒢.S.mM) (hκ : 1 ≤ κ) (hE : 1 ≤ E₀) (hC : 0 < 𝔫.C₁₀) (hεf : 0 < 𝔫.εf)
    (htin : 0 < tin) (htout : 0 < tout) (hin : 𝒞.g * tin ≤ 𝔫.εf) (hout : 𝒞.g * tout ≤ 𝔫.εf)
    (hAout : Aout ∈ SmallFd G (bStarO 𝒢.S n \ innerBonds 𝒢 Λ') tout)
    {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] (𝓛 : Set Pr) :
    IsPot G Λ' (innerBonds 𝒢 Λ') 𝓛 κ E₀ (outerPotentialConst 𝔫 ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) tin tout) tin
      (fun Y _ A ↦ bgPotential 𝒱 𝒢 𝒞 Y (A + Aout)) := by
  have hn := 𝒢.step.lt_k.le
  have hsub : ∀ Y, SmallFd G (S₀ 𝒢.S n (innerBonds 𝒢 Λ') Y) tin ⊆ SmallFd G (innerBonds 𝒢 Λ') tin :=
    fun Y A hA ↦ ⟨hA.1, fun μ y h ↦ hA.2.1 μ y fun h' ↦ h h'.1, hA.2.2⟩
  have hmeets : ∀ Y, Meets Λ' Y → 𝒢.YMeets (gset 𝒢.S n Y) := fun Y hY ↦ yMeets_gset hn hΛ₀
    ⟨hY.1, hY.2.mono (Set.inter_subset_inter_right _ (gset_mono hΛ'))⟩
  refine ⟨fun Y hY l _ ↦ ?_, fun _ _ _ _ ↦ analyticOnNhd_const, fun Y hY l _ A hA ↦ ?_⟩
  · -- the measurability
    have h1 := ((𝒱.clauses 𝒢).1 𝒞 hargs).2.1 _ (hmeets Y hY)
    have h2 : ContinuousOn (fun A : 𝒢.Fld ↦ bgPotential 𝒱 𝒢 𝒞 Y (A + Aout))
        (SmallFd G (S₀ 𝒢.S n (innerBonds 𝒢 Λ') Y) tin) :=
      h1.comp (continuous_id.add continuous_const).continuousOn fun A hA ↦
        isRealField_add hbs hεf hin hout hAout (hsub Y hA)
    have : OpensMeasurableSpace (Fd N 𝒢.S n) := opensMeasurable_fd
    rw [← piecewise_eq_indicator]
    exact h2.measurable_piecewise continuousOn_const (measurableSet_smallFd hG _ _)
  · -- the form and the bounds
    have hr := isRealField_add hbs hεf hin hout hAout (hsub Y hA)
    set B : 𝒢.Fld := WalkFamilies.cut (S₀ 𝒢.S n 𝒢.bs Y) Aout with hB
    have hcut : WalkFamilies.cut (S₀ 𝒢.S n 𝒢.bs Y) (A + Aout) = A + B := by
      funext μ y
      simp only [hB, WalkFamilies.cut, Pi.add_apply]
      split_ifs with h
      · rfl
      · rw [hA.2.1 μ y fun h' ↦ h ⟨by rw [hbs]; exact h'.1.1, h'.2⟩, add_zero]
    have hr' : 𝒢.IsRealField 𝒞.g 𝔫.εf (A + B) := hcut ▸ FluctStep.cut_real hr 𝒞.g_pos hεf Y
    obtain ⟨hb, hag⟩ := ((𝒱.clauses 𝒢).1 𝒞 hargs).2.2 _ (hmeets Y hY) _ hr'
    have hV : bgPotential 𝒱 𝒢 𝒞 Y (A + Aout) = bgPotential 𝒱 𝒢 𝒞 Y (A + B) := by
      refine ((hag _ hr fun μ x hx hx' ↦ ?_).1).symm
      rw [← hcut]
      by_cases h : (μ, x) ∈ 𝒢.bs
      · exact ite_eq_left ⟨h, hx, hx'⟩
      · rw [hr.1.supp μ x h]
        exact ite_eq_right fun h' ↦ h h'.1
    obtain ⟨Qf, V'', e, hQ, hV''⟩ := hb.outer_form hM hκ hE hC hεf htin htout (fun μ y ↦ (hA.2.2 μ y).le) (fun μ y ↦ by
        rw [hB, WalkFamilies.cut]
        split_ifs
        · exact (hAout.2.2 μ y).le
        · rw [norm_zero]; exact htout.le)
      (fun μ y h ↦ hA.2.1 μ y fun h' ↦ h ⟨by rw [hbs]; exact h'.1.1, h'.2⟩) (fun μ y h ↦ ite_eq_right h)
    refine ⟨Qf, V'', hV.trans e, fun b b' ↦ (hQ b b').trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le), hV''⟩
    unfold outerPotentialConst
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))

end CoreLean.WilsonLoop

end
