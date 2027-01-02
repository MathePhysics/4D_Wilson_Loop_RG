module

public import CoreLean.WilsonLoop.Proof.StoppingTermsBasic

/-!
# Sums over terms with an old component

## Main definitions

* `StoppingTerms.oldComponentFactor` adds the factors in the two bounds of [WL] `eq:old-component`.

## Main statements

* `LargeFieldWeightWith.summable_and_tsum_indicator_le` bounds the weighted mass of a set of
  nontrivial terms, each with a component of volume at least `p`.
* `NumeratorBoundWith.summable_and_tsum_indicator_norm_le` bounds the sum of masses and absolute
  numerators from the integrated bound and the large-field weight estimate.
* `StoppingTerms.summable_and_tsum_indicator_norm_le` takes the volumes from the labels.

## Implementation notes

Raise one component weight per term as in [WL] `eq:old-component-proof`.  The two applications
use exponents `C_P` for the mass and `C_P - 1` for the numerator.

## References

[WL] `prop:large-field-weight`, `eq:term-bound`, `lem:old-component`, `eq:old-component`.
-/

@[expose] public section

noncomputable section

open Set

namespace CoreLean.WilsonLoop.StoppingTerms

variable {W : ℂ} {L K' : ℕ} {T : StoppingTerms W L K'}

/-- **The sums of [WL] `lem:old-component`**, with general weights and the volumes `P`: for weights
`1 ≤ ω(X) ≤ e^{(B_h - c) P(X)}` with `c ≥ 0` and a set `S` of terms other than `ℓ₀`, each with a
component of history volume at least `p`,
`∑_{ℓ ∈ S} Z_ℓ ∏_X ω(X) ≤ e^{-c p} δ_LF Z_{ℓ₀}`: raise the weight of one component of history
volume at least `p` of each term of `S` by `e^{c P(X)}` and apply `prop:large-field-weight`
(`eq:old-component-proof`). -/
theorem LargeFieldWeightWith.summable_and_tsum_indicator_le {P : ∀ ℓ, T.Component ℓ → ℕ}
    {Bh δ c p : ℝ} (hLF : T.LargeFieldWeightWith P Bh δ) (hc : 0 ≤ c)
    (ω : ∀ ℓ, T.Component ℓ → ℝ) (hω₁ : ∀ ℓ X, 1 ≤ ω ℓ X)
    (hω : ∀ ℓ X, ω ℓ X ≤ Real.exp ((Bh - c) * P ℓ X)) {S : Set T.expansion.Index}
    (hS₀ : T.trivialTerm ∉ S) (hS : ∀ ℓ ∈ S, ∃ X, p ≤ P ℓ X) :
    Summable (S.indicator fun ℓ ↦ T.mass ℓ * ∏ X, ω ℓ X) ∧
      ∑' ℓ, S.indicator (fun ℓ ↦ T.mass ℓ * ∏ X, ω ℓ X) ℓ ≤
        Real.exp (-(c * p)) * (δ * T.mass T.trivialTerm) := by
  classical
  -- the raised weights
  let raise : ∀ ℓ, T.Component ℓ → ℝ := fun ℓ X ↦
    if h : ℓ ∈ S then (if X = (hS ℓ h).choose then Real.exp (c * P ℓ X) else 1)
    else 1
  have hraise₁ : ∀ ℓ X, 1 ≤ raise ℓ X := fun ℓ X ↦ by
    simp only [raise]
    split_ifs
    · exact Real.one_le_exp (mul_nonneg hc (Nat.cast_nonneg (P ℓ X)))
    all_goals exact le_rfl
  have hraise : ∀ ℓ X, raise ℓ X ≤ Real.exp (c * P ℓ X) := fun ℓ X ↦
    (by simp only [raise]; split_ifs <;> simp [mul_nonneg hc (Nat.cast_nonneg (P ℓ X))])
  have hprod : ∀ ℓ (h : ℓ ∈ S), ∏ X, raise ℓ X =
      Real.exp (c * P ℓ (hS ℓ h).choose) := fun ℓ h ↦ by
    simp [raise, h, Finset.prod_ite_eq']
  set ω' : ∀ ℓ, T.Component ℓ → ℝ := fun ℓ X ↦ ω ℓ X * raise ℓ X
  have hω'₁ : ∀ ℓ X, 1 ≤ ω' ℓ X := fun ℓ X ↦ one_le_mul_of_one_le_of_one_le (hω₁ ℓ X) (hraise₁ ℓ X)
  have hω' : ∀ ℓ X, ω' ℓ X ≤ Real.exp (Bh * P ℓ X) := fun ℓ X ↦ by
    calc ω' ℓ X ≤ Real.exp ((Bh - c) * P ℓ X) * Real.exp (c * P ℓ X) :=
          mul_le_mul (hω ℓ X) (hraise ℓ X) (zero_le_one.trans (hraise₁ ℓ X)) (Real.exp_pos _).le
      _ = Real.exp (Bh * P ℓ X) := by rw [← Real.exp_add]; ring_nf
  obtain ⟨hsum, hle⟩ := hLF.summable_and_tsum_le ω' hω'₁ hω'
  have hprod_nonneg : ∀ ℓ, 0 ≤ ∏ X, ω ℓ X := fun ℓ ↦
    Finset.prod_nonneg fun X _ ↦ zero_le_one.trans (hω₁ ℓ X)
  -- termwise comparison with the raised weights
  have hterm : ∀ ℓ, S.indicator (fun ℓ ↦ T.mass ℓ * ∏ X, ω ℓ X) ℓ ≤
      Real.exp (-(c * p)) * ({T.trivialTerm}ᶜ : Set T.expansion.Index).indicator
        (fun ℓ ↦ T.mass ℓ * ∏ X, ω' ℓ X) ℓ := fun ℓ ↦ by
    by_cases h : ℓ ∈ S
    · have hne : ℓ ∈ ({T.trivialTerm}ᶜ : Set T.expansion.Index) := fun h' ↦ hS₀ (h' ▸ h)
      rw [Set.indicator_of_mem h, Set.indicator_of_mem hne]
      simp only [ω', Finset.prod_mul_distrib, hprod ℓ h]
      have hp : Real.exp (c * p) ≤ Real.exp (c * P ℓ (hS ℓ h).choose) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hS ℓ h).choose_spec hc)
      have hm := mul_nonneg (T.mass_nonneg ℓ) (hprod_nonneg ℓ)
      calc T.mass ℓ * ∏ X, ω ℓ X
          = Real.exp (-(c * p)) * (Real.exp (c * p) * (T.mass ℓ * ∏ X, ω ℓ X)) := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        _ ≤ Real.exp (-(c * p)) * (Real.exp (c * P ℓ (hS ℓ h).choose) *
              (T.mass ℓ * ∏ X, ω ℓ X)) := by gcongr
        _ = _ := by ring
    · rw [Set.indicator_of_notMem h]
      exact mul_nonneg (Real.exp_pos _).le (Set.indicator_nonneg (fun ℓ _ ↦ mul_nonneg
        (T.mass_nonneg ℓ) (Finset.prod_nonneg fun X _ ↦ zero_le_one.trans (hω'₁ ℓ X))) ℓ)
  have hsum' : Summable fun ℓ ↦ Real.exp (-(c * p)) *
      ({T.trivialTerm}ᶜ : Set T.expansion.Index).indicator (fun ℓ ↦ T.mass ℓ * ∏ X, ω' ℓ X) ℓ :=
    (hsum.indicator _).mul_left _
  have hS' : Summable (S.indicator fun ℓ ↦ T.mass ℓ * ∏ X, ω ℓ X) :=
    hsum'.of_nonneg_of_le (Set.indicator_nonneg fun ℓ _ ↦
      mul_nonneg (T.mass_nonneg ℓ) (hprod_nonneg ℓ)) hterm
  refine ⟨hS', (hS'.tsum_le_tsum hterm hsum').trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le

/-- **The sums of [WL] `lem:old-component`**, with general weights: for weights
`1 ≤ ω(X) ≤ e^{(B_h - c) P(X)}` with `c ≥ 0` and a set `S` of terms other than `ℓ₀`, each with a
component of history volume at least `p`,
`∑_{ℓ ∈ S} Z_ℓ ∏_X ω(X) ≤ e^{-c p} δ_LF Z_{ℓ₀}`
(`LargeFieldWeightWith.summable_and_tsum_indicator_le` with the volumes read from the labels). -/
theorem LargeFieldWeight.summable_and_tsum_indicator_le {Bh δ c p : ℝ}
    (hLF : T.LargeFieldWeight Bh δ) (hc : 0 ≤ c) (ω : ∀ ℓ, T.Component ℓ → ℝ)
    (hω₁ : ∀ ℓ X, 1 ≤ ω ℓ X) (hω : ∀ ℓ X, ω ℓ X ≤ Real.exp ((Bh - c) * T.historyVolume ℓ X))
    {S : Set T.expansion.Index} (hS₀ : T.trivialTerm ∉ S)
    (hS : ∀ ℓ ∈ S, ∃ X, p ≤ T.historyVolume ℓ X) :
    Summable (S.indicator fun ℓ ↦ T.mass ℓ * ∏ X, ω ℓ X) ∧
      ∑' ℓ, S.indicator (fun ℓ ↦ T.mass ℓ * ∏ X, ω ℓ X) ℓ ≤
        Real.exp (-(c * p)) * (δ * T.mass T.trivialTerm) :=
  (largeFieldWeightWith_iff.2 hLF).summable_and_tsum_indicator_le hc ω hω₁ hω hS₀ hS

/-- The number `e^{-C_P p} + e^{B + I} e^{-(C_P - 1) p}` of the two bounds of [WL]
`lem:old-component`, `eq:old-component`, for the history volume `p`. -/
def oldComponentFactor (B I CP p : ℝ) : ℝ :=
  Real.exp (-(CP * p)) + Real.exp (B + I) * Real.exp (-((CP - 1) * p))

/-- The factor of [WL] `eq:old-component` depends on `B` and `I` only through `B + I`. -/
theorem oldComponentFactor_add_zero (B I CP p : ℝ) :
    oldComponentFactor (B + I) 0 CP p = oldComponentFactor B I CP p := by
  simp [oldComponentFactor]

/-- The factor of [WL] `eq:old-component` is nonnegative for all real parameters. -/
theorem oldComponentFactor_nonneg (B I CP p : ℝ) : 0 ≤ oldComponentFactor B I CP p := by
  unfold oldComponentFactor
  positivity

/-- **The sums of [WL] `lem:old-component`** (`eq:old-component`) from the integrated numerator
bound and `LargeFieldWeightWith P Bh δ` ([WL] `prop:large-field-weight`).  For a set `S` of terms
other than `ℓ₀`, each with a component of history volume at least `p`, the sum over `S` of
`|Z_ℓ| + |Z_ℓ ⟨Ŵ_ℓ⟩_ℓ|` is at most `(e^{-C_P p} + e^B e^{-(C_P - 1) p}) δ_LF Z_{ℓ₀}`.
In [WL] `B = B_E + I_*` (`eq:term-bound`) and `B_h - C_w ≥ C_P`, so
`C_P ≤ C_P + C_w ≤ B_h ≤ B_h + 1` since `C_w ≥ 0`. -/
theorem NumeratorBoundWith.summable_and_tsum_indicator_norm_le {P : ∀ ℓ, T.Component ℓ → ℕ}
    {B Cw Bh CP δ p : ℝ} (hT : T.NumeratorBoundWith P B Cw) (hLF : T.LargeFieldWeightWith P Bh δ)
    (hCP : 1 ≤ CP) (hBh : CP ≤ Bh) (hCw : CP + Cw ≤ Bh + 1) {S : Set T.expansion.Index}
    (hS₀ : T.trivialTerm ∉ S) (hS : ∀ ℓ ∈ S, ∃ X, p ≤ P ℓ X) :
    Summable (S.indicator fun ℓ ↦ ‖T.mass ℓ‖ + ‖T.termNumerator ℓ‖) ∧
      ∑' ℓ, S.indicator (fun ℓ ↦ ‖T.mass ℓ‖ + ‖T.termNumerator ℓ‖) ℓ ≤
        oldComponentFactor B 0 CP p * δ * T.mass T.trivialTerm := by
  obtain ⟨h₁, h₁'⟩ := hLF.summable_and_tsum_indicator_le (zero_le_one.trans hCP)
    (fun _ _ ↦ 1) (fun _ _ ↦ le_rfl) (fun ℓ X ↦ Real.one_le_exp
      (mul_nonneg (sub_nonneg.2 hBh) (Nat.cast_nonneg (P ℓ X)))) hS₀ hS
  obtain ⟨h₂, h₂'⟩ := hLF.summable_and_tsum_indicator_le (sub_nonneg.2 hCP)
    (fun ℓ X ↦ Real.exp (Cw * P ℓ X))
    (fun _ _ ↦ Real.one_le_exp (mul_nonneg hT.weightConstant_nonneg (Nat.cast_nonneg _)))
    (fun _ _ ↦ Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)))
    hS₀ hS
  simp only [Finset.prod_const_one, mul_one] at h₁ h₁'
  have hterm : ∀ ℓ, S.indicator (fun ℓ ↦ ‖T.mass ℓ‖ + ‖T.termNumerator ℓ‖) ℓ ≤
      S.indicator T.mass ℓ +
        Real.exp B * S.indicator (fun ℓ ↦ T.mass ℓ * ∏ X, Real.exp (Cw * P ℓ X)) ℓ := fun ℓ ↦ by
    by_cases h : ℓ ∈ S
    · simpa only [indicator_of_mem h, Real.norm_of_nonneg (mass_nonneg ℓ), mul_left_comm]
        using add_le_add_right (hT.norm_termNumerator_le ℓ) _
    · simp [indicator_of_notMem h]
  have hsum := h₁.add (h₂.mul_left (Real.exp B))
  have hS' := hsum.of_nonneg_of_le (indicator_nonneg fun ℓ _ ↦ by positivity) hterm
  refine ⟨hS', (hS'.tsum_le_tsum hterm hsum).trans ?_⟩
  rw [h₁.tsum_add (h₂.mul_left _), tsum_mul_left, oldComponentFactor, add_zero]
  nlinarith [mul_le_mul_of_nonneg_left h₂' (Real.exp_pos B).le]

/-- **[WL] `lem:old-component`** with the volumes `P`, from the pointwise bound `eq:term-bound`
and `LargeFieldWeightWith P Bh δ` ([WL] `prop:large-field-weight`). -/
theorem DressedLoopBoundWith.summable_and_tsum_indicator_norm_le {P : ∀ ℓ, T.Component ℓ → ℕ}
    {B I Cw Bh CP δ p : ℝ} (hT : T.DressedLoopBoundWith P (B + I) Cw)
    (hLF : T.LargeFieldWeightWith P Bh δ) (hCP : 1 ≤ CP) (hBh : CP ≤ Bh) (hCw : CP + Cw ≤ Bh + 1)
    {S : Set T.expansion.Index} (hS₀ : T.trivialTerm ∉ S) (hS : ∀ ℓ ∈ S, ∃ X, p ≤ P ℓ X) :
    Summable (S.indicator fun ℓ ↦ ‖T.mass ℓ‖ + ‖T.termNumerator ℓ‖) ∧
      ∑' ℓ, S.indicator (fun ℓ ↦ ‖T.mass ℓ‖ + ‖T.termNumerator ℓ‖) ℓ ≤
        oldComponentFactor B I CP p * δ * T.mass T.trivialTerm := by
  simpa only [oldComponentFactor_add_zero] using
    hT.numeratorBoundWith.summable_and_tsum_indicator_norm_le hLF hCP hBh hCw hS₀ hS

/-- **[WL] `lem:old-component`** (`eq:old-component`), with the volumes `P`, from `lem:term-bound`
(`DressedLoopBoundWith.summable_and_tsum_indicator_norm_le`). -/
theorem TermBoundWith.summable_and_tsum_indicator_norm_le {P : ∀ ℓ, T.Component ℓ → ℕ}
    {B I Cw Bh CP δ p : ℝ} (hT : T.TermBoundWith P B I Cw) (hLF : T.LargeFieldWeightWith P Bh δ)
    (hCP : 1 ≤ CP) (hBh : CP ≤ Bh) (hCw : CP + Cw ≤ Bh + 1) {S : Set T.expansion.Index}
    (hS₀ : T.trivialTerm ∉ S) (hS : ∀ ℓ ∈ S, ∃ X, p ≤ P ℓ X) :
    Summable (S.indicator fun ℓ ↦ ‖T.mass ℓ‖ + ‖T.termNumerator ℓ‖) ∧
      ∑' ℓ, S.indicator (fun ℓ ↦ ‖T.mass ℓ‖ + ‖T.termNumerator ℓ‖) ℓ ≤
        oldComponentFactor B I CP p * δ * T.mass T.trivialTerm :=
  hT.dressedLoopBoundWith.summable_and_tsum_indicator_norm_le hLF hCP hBh hCw hS₀ hS

/-- **[WL] `lem:old-component`** (`eq:old-component`): for a set `S` of terms other than `ℓ₀`, each
with a component of history volume at least `p`, `∑_{ℓ ∈ S} Z_ℓ ≤ e^{-C_P p} δ_LF Z_{ℓ₀}` and
`∑_{ℓ ∈ S} Z_ℓ |⟨Ŵ_ℓ⟩_ℓ| ≤ e^{B + I} e^{-(C_P - 1) p} δ_LF Z_{ℓ₀}`; here the two together, for the
masses and the numerators `Z_ℓ ⟨Ŵ_ℓ⟩_ℓ` of the terms
(`TermBoundWith.summable_and_tsum_indicator_norm_le` with the volumes read from the labels).

[WL] assumes `B_h - C_w ≥ C_P` (the proof: "Each weight is at most `e^{B_h P(X)}`, and
`B_h - C_w ≥ C_P`"), which gives the two hypotheses `C_P ≤ B_h` (for the first bound) and
`C_P + C_w ≤ B_h + 1` (for the second), since `C_w ≥ 0`. -/
theorem summable_and_tsum_indicator_norm_le {B I Cw Bh CP δ p : ℝ} (hT : T.TermBound B I Cw)
    (hLF : T.LargeFieldWeight Bh δ) (hCP : 1 ≤ CP) (hBh : CP ≤ Bh) (hCw : CP + Cw ≤ Bh + 1)
    {S : Set T.expansion.Index} (hS₀ : T.trivialTerm ∉ S)
    (hS : ∀ ℓ ∈ S, ∃ X, p ≤ T.historyVolume ℓ X) :
    Summable (S.indicator fun ℓ ↦ ‖T.mass ℓ‖ + ‖T.termNumerator ℓ‖) ∧
      ∑' ℓ, S.indicator (fun ℓ ↦ ‖T.mass ℓ‖ + ‖T.termNumerator ℓ‖) ℓ ≤
        oldComponentFactor B I CP p * δ * T.mass T.trivialTerm :=
  (termBoundWith_iff.2 hT).summable_and_tsum_indicator_norm_le (largeFieldWeightWith_iff.2 hLF)
    hCP hBh hCw hS₀ hS

end CoreLean.WilsonLoop.StoppingTerms
