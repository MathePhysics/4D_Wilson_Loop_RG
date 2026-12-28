module

public import CoreLean.StepFluct
public import CoreLean.OldTermsLinear

@[expose] public section

/-!
# The potentials of the second family of regular terms

Core (`BALABAN_CORE.tex`), `cor:second-family-background`, `cor:second-family-pairs`. Let `𝐄^{(j)}_c`, `β^c_j` be families of old terms with the constant
`E' > 0`. The potentials of `prop:localised-action` are formed for the families `±𝐄^{(j)}_c/E'` and the numbers `±β^c_j/E'`, which have the constant `1`.
Their quadratic forms are those of the action and agree, and so do the remainders of the fluctuation in the identity (i), so that the function
`𝐕_c = ½E'(𝐕[𝐄_c/E'] - 𝐕[-𝐄_c/E'])` has the bound of the third part of a potential, and the sum of the `𝐕_c(Y; A)` is the difference of the old terms.

* `secondPot`, `secondPairPot`: the functions `𝐕_c(Y; A)` at the background and at a pair in the layers.
* `second_family_background`: the identity, the bound, the continuity in `A`, and the dependence on `A` in `Y` only.
* `second_family_background_cont`: the continuity in a parameter.
* `second_family_pairs`: the bound, the invariance, the holomorphy, and the value at the background.
-/

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal MultiscaleAverages RetainedUnit
  RetainedGauge RetainedSmallField RetainedVariational WalkFamilies

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {G : GaugeGroup N} {hG : G.LieInput}
variable {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
  {ρ : RefNumbers} {α₀ α₁ E' : ℝ} {𝔫 : FluctNums} (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ 1)
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}

/-- The couplings with the families `𝐄/E'` and the numbers `β_j/E'`. -/
def unitCouplings (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E') (hE : 0 < E') : StepCouplings ρ 𝒢 α₀ α₁ 1 :=
  𝒞.scale (a := E'⁻¹) (inv_ne_zero hE.ne') (by rw [abs_of_pos (inv_pos.2 hE), inv_mul_cancel₀ hE.ne'])

/-- The couplings with the families `-𝐄/E'` and the numbers `-β_j/E'`. -/
def negUnitCouplings (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E') (hE : 0 < E') : StepCouplings ρ 𝒢 α₀ α₁ 1 :=
  𝒞.scale (a := -E'⁻¹) (neg_ne_zero.2 (inv_ne_zero hE.ne')) (by rw [abs_neg, abs_of_pos (inv_pos.2 hE), inv_mul_cancel₀ hE.ne'])

/-- **The function `𝐕_c(Y; A)`** of `cor:second-family-background`. -/
def secondPot (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E') (hE : 0 < E') (Y : Set 𝒢.Tr) (A : 𝒢.Fld) : ℂ :=
  (E' / 2 : ℝ) * ((𝒱.Vb 𝒢 (unitCouplings 𝒞 hE) Y).V A - (𝒱.Vb 𝒢 (negUnitCouplings 𝒞 hE) Y).V A)

/-- **The function `𝐕_c(Y; (𝐔, 𝐉), A)`** of `cor:second-family-pairs`, at the restriction `r` of the pair to `Y`. -/
def secondPairPot (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E') (hE : 0 < E') (Y : Set 𝒢.Tr) (r : RetainedSmallField.PairOn (N := N) 𝒢.S Y) (A : 𝒢.Fld) : ℂ :=
  (E' / 2 : ℝ) * ((𝒱.Vl 𝒢 (unitCouplings 𝒞 hE) Y r).V A - (𝒱.Vl 𝒢 (negUnitCouplings 𝒞 hE) Y r).V A)

/-- The bound of the difference of two potentials with the same quadratic form. -/
theorem norm_half_sub_le (hE : 0 < E') {V W : Potential 𝒢} {Y : Set 𝒢.Tr} {C εf : ℝ} {q : ℕ} {A : 𝒢.Fld} (hV : V.Bounds Y C 1 εf q A)
    (hW : W.Bounds Y C 1 εf q A) (hQ : W.Qf = V.Qf) :
    ‖((E' / 2 : ℝ) : ℂ) * (V.V A - W.V A)‖ ≤ C * E' * εf * ((R₀.L : ℝ) ^ mM) ^ q * Real.exp (-(4 / 5) * κ * linearSize 𝒢.S n Y) := by
  have h1 : V.V A - W.V A = V.V'' A - W.V'' A := by
    rw [hV.eq, hW.eq, show W.quad A = V.quad A by unfold Potential.quad; rw [hQ]]
    ring
  rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hE)]
  have h2 := (norm_sub_le (V.V'' A) (W.V'' A)).trans (add_le_add hV.rest hW.rest)
  refine (mul_le_mul_of_nonneg_left h2 (half_pos hE).le).trans (le_of_eq ?_)
  ring

/-- **`cor:second-family-background`**: the identity, for every setting `σ` of the bonds at `V^{(n)}` and every minimal configuration `U_n` for the data
with the field, the continuity in `A`, the bound, and the dependence on the values of `A` in `Y` only. -/
theorem second_family_background (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E') (hE : 0 < E') (hargs : BgArgs 𝒢.OD 𝒞.T 𝒢.D.U) :
    (∀ σ : CoordSetting G (r0 (hS 𝒢.S) 𝔫.rM) (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n, σ.Vref = 𝒢.D.Vn n → (∀ c, c ∈ σ.cset ↔ c ∈ cO 𝒢.S n) →
      (∀ b, b ∈ σ.bset ↔ b ∈ bO 𝒢.S n) → ∀ A, 𝒢.IsRealField 𝒞.g 𝔫.εf A → ∀ Un,
      SupportedMinimalField (oldSeq 𝒢.S n) hG 𝒢.W aV0 (movedData 𝒢.S n 𝒢.D.U (Bprime σ ((𝒞.g : ℂ) • A)))
        (restrictSupport (oldSeq 𝒢.S n) 𝒢.W Un) →
        ∑ᶠ (τ : OldTerm 𝒢.S) (_ : τ.Mem 𝒢.OD),
            (τ.value hG 𝒢.OD (fun j => (𝒞.T j).E) 𝒞.β Un - τ.value hG 𝒢.OD (fun j => (𝒞.T j).E) 𝒞.β 𝒢.D.U) =
          ∑ᶠ (Y : Set 𝒢.Tr) (_ : 𝒢.YMeets Y), secondPot 𝒱 𝒞 hE Y A) ∧
    (∀ Y, 𝒢.YMeets Y → ContinuousOn (secondPot 𝒱 𝒞 hE Y) {A | 𝒢.IsRealField 𝒞.g 𝔫.εf A}) ∧
    ∀ Y, 𝒢.YMeets Y → ∀ A, 𝒢.IsRealField 𝒞.g 𝔫.εf A →
      ‖secondPot 𝒱 𝒞 hE Y A‖ ≤ 𝔫.C₁₀ * E' * 𝔫.εf * ((R₀.L : ℝ) ^ mM) ^ 𝔫.q * Real.exp (-(4 / 5) * κ * linearSize 𝒢.S n Y) ∧
      ∀ A', 𝒢.IsRealField 𝒞.g 𝔫.εf A' → 𝒢.AgreeOn Y A A' → secondPot 𝒱 𝒞 hE Y A = secondPot 𝒱 𝒞 hE Y A' := by
  obtain ⟨h1, h2, h3⟩ := (𝒱.clauses 𝒢).1 (unitCouplings 𝒞 hE) hargs
  obtain ⟨k1, k2, k3⟩ := (𝒱.clauses 𝒢).1 (negUnitCouplings 𝒞 hE) hargs
  have hQ := ((𝒱.clauses 𝒢).2.2.2.2.2.2.1 (unitCouplings 𝒞 hE) (negUnitCouplings 𝒞 hE) rfl).1
  refine ⟨fun σ hV hc hb A hA Un hUn => ?_, fun Y hY => ((h2 Y hY).sub (k2 Y hY)).const_mul _, fun Y hY A hA =>
    ⟨norm_half_sub_le hE (h3 Y hY A hA).1 (k3 Y hY A hA).1 (hQ Y), fun A' hA' hAA => ?_⟩⟩
  · obtain ⟨Un, rfl⟩ : ∃ Un' : Config N (SequenceAverages.N0 𝒢.S), Un' = Un := ⟨Un, rfl⟩
    have hsub := h1.sub k1 rfl hV hc hb hA hUn
    have hfY : {Y | 𝒢.YMeets Y}.Finite := (locDomains_finite 𝒢.S 𝒢.step.lt_k.le).subset fun Y hY => hY.1
    have hfτ := oldTerms_finite 𝒢.step.lt_k.le 𝒢.OD
    have eY : ∀ f : Set 𝒢.Tr → ℂ, ∑ᶠ (Y : Set 𝒢.Tr) (_ : 𝒢.YMeets Y), f Y = ∑ Y ∈ hfY.toFinset, f Y := fun f =>
      finsum_mem_eq_finite_toFinset_sum f hfY
    have eτ : ∀ f : OldTerm 𝒢.S → ℂ, ∑ᶠ (τ : OldTerm 𝒢.S) (_ : τ.Mem 𝒢.OD), f τ = ∑ τ ∈ hfτ.toFinset, f τ := fun f =>
      finsum_mem_eq_finite_toFinset_sum f hfτ
    have hv : ∀ (τ : OldTerm 𝒢.S) (U : Config N (SequenceAverages.N0 𝒢.S)),
        τ.value hG 𝒢.OD (fun j => ((unitCouplings 𝒞 hE).T j).E) (unitCouplings 𝒞 hE).β U =
          ((E'⁻¹ : ℝ) : ℂ) * τ.value hG 𝒢.OD (fun j => (𝒞.T j).E) 𝒞.β U := fun τ U => OldTerm.value_scale _ _ _ _ _ _
    have hv' : ∀ (τ : OldTerm 𝒢.S) (U : Config N (SequenceAverages.N0 𝒢.S)),
        τ.value hG 𝒢.OD (fun j => ((negUnitCouplings 𝒞 hE).T j).E) (negUnitCouplings 𝒞 hE).β U =
          ((-E'⁻¹ : ℝ) : ℂ) * τ.value hG 𝒢.OD (fun j => (𝒞.T j).E) 𝒞.β U := fun τ U => OldTerm.value_scale _ _ _ _ _ _
    simp only [hv, hv', ← mul_sub] at hsub
    rw [eY, eY, eτ, eτ, ← Finset.mul_sum, ← Finset.mul_sum] at hsub
    rw [eY, eτ]
    unfold secondPot
    rw [← Finset.mul_sum, Finset.sum_sub_distrib (s := hfY.toFinset), ← hsub]
    have hE0 : (E' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hE.ne'
    push_cast
    field_simp
    ring
  · unfold secondPot
    rw [((h3 Y hY A hA).2 A' hA' hAA).1, ((k3 Y hY A hA).2 A' hA' hAA).1]

/-- **The continuity of `𝐕_c(Y; A)` in a parameter** on which the families and the numbers depend as in `prop:localised-action`(iv). -/
theorem second_family_background_cont {Pm : Type} [MetricSpace Pm] {𝒞 : Pm → StepCouplings ρ 𝒢 α₀ α₁ E'} (hE : 0 < E') (hC : Couplings.Cont 𝒢 𝒞)
    (hargs : ∀ h, BgArgs 𝒢.OD (𝒞 h).T 𝒢.D.U) (h₀ : Pm) {A : 𝒢.Fld} (hA : 𝒢.IsRealField (𝒞 h₀).g 𝔫.εf A) {Y : Set 𝒢.Tr} (hY : 𝒢.YMeets Y) :
    ContinuousAt (fun h => secondPot 𝒱 (𝒞 h) hE Y A) h₀ :=
  ((((𝒱.clauses 𝒢).2.1 (fun h => unitCouplings (𝒞 h) hE) (hC.scale _ _) h₀ A hA).1 hargs Y hY).sub
    (((𝒱.clauses 𝒢).2.1 (fun h => negUnitCouplings (𝒞 h) hE) (hC.scale _ _) h₀ A hA).1 hargs Y hY)).const_mul _

/-- **`cor:second-family-pairs`**, in the setting of `prop:localised-action`(v): for a representative of a pair in the layers whose restrictions are
arguments of the classes, the bound, and the invariance if the families are invariant or the pair is real (F626); the holomorphy in a parameter and in `A` at a fixed gauge field;
and the value at the background. -/
theorem second_family_pairs (hbs : 𝒢.bs = bStarO 𝒢.S n) (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E') (hE : 0 < E') {t n' γ₀' : ℝ} (ht : 0 < t) (hn : 0 < n')
    (hγ : 0 < γ₀') (hs : t + n' + γ₀' ≤ 𝔫.cly) {Y : Set 𝒢.Tr} (hY : 𝒢.YMeets Y) :
    (∀ q' U A' K ψ p, 𝒢.LayerRep Y t n' γ₀' q' U A' K ψ p → PairArgs 𝒢.OD 𝒞.T Y q' U → ∀ A, 𝒢.IsField 𝒞.g 𝔫.εf A →
      ‖secondPairPot 𝒱 𝒞 hE Y (restrictPairTo 𝒢.S (tilde 𝒢.S 𝒢.side Y) Y q') A‖ ≤
        𝔫.C₁₀ * E' * 𝔫.εf * ((R₀.L : ℝ) ^ mM) ^ 𝔫.q * Real.exp (-(4 / 5) * κ * linearSize 𝒢.S n Y) ∧
      ((∀ j, (𝒞.T j).IsInvariant) ∨ 𝒢.PairReal q' → ∀ w : Site (SequenceAverages.N0 𝒢.S) → GLN, (∀ x, w x ∈ G.carrier) → 𝒢.IsField 𝒞.g 𝔫.εf (𝒢.adField w A) →
        secondPairPot 𝒱 𝒞 hE Y (restrictPairTo 𝒢.S (tilde 𝒢.S 𝒢.side Y) Y (gaugePair 𝒢.S w q')) (𝒢.adField w A) =
          secondPairPot 𝒱 𝒞 hE Y (restrictPairTo 𝒢.S (tilde 𝒢.S 𝒢.side Y) Y q') A) ∧
      ∀ w : Site (SequenceAverages.N0 𝒢.S) → GLN, (∀ x, w x ∈ G.carrier) →
        (∀ j, (𝒞.T j).IsInvariant) ∨ RealOnSupport G 𝒢.S 𝒢.Wp Y q' ∨ (∀ x, w x = 1) →
        ∀ q'' U₂ A₂ K₂ ψ₂ p₂, 𝒢.LayerRep Y t n' γ₀' q'' U₂ A₂ K₂ ψ₂ p₂ → AgreeOnSupport 𝒢.S 𝒢.Wp Y (gaugePair 𝒢.S w q') q'' →
        secondPairPot 𝒱 𝒞 hE Y (restrictPairTo 𝒢.S (tilde 𝒢.S 𝒢.side Y) Y q'') (𝒢.adField w A) =
          secondPairPot 𝒱 𝒞 hE Y (restrictPairTo 𝒢.S (tilde 𝒢.S 𝒢.side Y) Y q') A) ∧
    (∀ (m : ℕ) (O : Set (Fin m → ℂ)), IsOpen O → ∀ (U : SupportedConfig 𝒢.S (fineSet 𝒢.S (tilde 𝒢.S 𝒢.side Y)) N)
      (q' : (Fin m → ℂ) → RetainedSmallField.PairOn (N := N) 𝒢.S (tilde 𝒢.S 𝒢.side Y)) (A' : (Fin m → ℂ) → Form1 N (SequenceAverages.N0 𝒢.S))
      (K : (Fin m → ℂ) → Form2 N (SequenceAverages.N0 𝒢.S)) (ψ : (Fin m → ℂ) → Form0 N (SequenceAverages.N0 𝒢.S))
      (p : (Fin m → ℂ) → Form1 N (SequenceAverages.N0 𝒢.S)) (A : (Fin m → ℂ) → 𝒢.Fld),
      AnalyticOnNhd ℂ A' O → AnalyticOnNhd ℂ K O → AnalyticOnNhd ℂ ψ O → AnalyticOnNhd ℂ p O → AnalyticOnNhd ℂ A O →
      (∀ z ∈ O, PairArgs 𝒢.OD 𝒞.T Y (q' z) U) →
      (∀ z ∈ O, 𝒢.LayerRep Y t n' γ₀' (q' z) U (A' z) (K z) (ψ z) (p z) ∧ 𝒢.IsField 𝒞.g 𝔫.εf (A z)) →
      AnalyticOnNhd ℂ (fun z => secondPairPot 𝒱 𝒞 hE Y (restrictPairTo 𝒢.S (tilde 𝒢.S 𝒢.side Y) Y (q' z)) (A z)) O) ∧
    ∀ A, 𝒢.IsRealField 𝒞.g 𝔫.εf A → secondPairPot 𝒱 𝒞 hE Y (𝒢.bg Y) A = secondPot 𝒱 𝒞 hE Y A := by
  obtain ⟨h1, h2⟩ := (𝒱.clauses 𝒢).2.2.2.1 hbs (unitCouplings 𝒞 hE) t n' γ₀' ht hn hγ hs Y hY
  obtain ⟨k1, k2⟩ := (𝒱.clauses 𝒢).2.2.2.1 hbs (negUnitCouplings 𝒞 hE) t n' γ₀' ht hn hγ hs Y hY
  have hQ := ((𝒱.clauses 𝒢).2.2.2.2.2.2.1 (unitCouplings 𝒞 hE) (negUnitCouplings 𝒞 hE) rfl).2 fun _ => rfl
  have hbg := ((𝒱.clauses 𝒢).2.2.2.2.1 hbs Y hY).2
  refine ⟨fun q' U A' K ψ p hr ha A hA => ⟨norm_half_sub_le hE (h1 q' U A' K ψ p hr ha A hA).1 (k1 q' U A' K ψ p hr ha A hA).1 (hQ Y _),
    fun hinv w hw hAw => ?_, fun w hw hinv q'' U₂ A₂ K₂ ψ₂ p₂ hr₂ hag => ?_⟩, fun m O hO U q' A' K ψ p A h3 h4 h5 h6 h7 h8 h9 => ?_, fun A hA => ?_⟩
  · have e1 : |E'⁻¹| * E' = 1 := by rw [abs_of_pos (inv_pos.2 hE), inv_mul_cancel₀ hE.ne']
    have e2 : |(-E'⁻¹)| * E' = 1 := by rw [abs_neg, e1]
    unfold secondPairPot
    rw [(h1 q' U A' K ψ p hr ha A hA).2.1 (hinv.imp (fun h j => (h j).scale _ e1) id) w hw hAw,
      (k1 q' U A' K ψ p hr ha A hA).2.1 (hinv.imp (fun h j => (h j).scale _ e2) id) w hw hAw]
  · have e1 : |E'⁻¹| * E' = 1 := by rw [abs_of_pos (inv_pos.2 hE), inv_mul_cancel₀ hE.ne']
    have e2 : |(-E'⁻¹)| * E' = 1 := by rw [abs_neg, e1]
    unfold secondPairPot
    rw [(h1 q' U A' K ψ p hr ha A hA).2.2 w hw (hinv.imp (fun h j => (h j).scale _ e1) id) q'' U₂ A₂ K₂ ψ₂ p₂ hr₂ hag,
      (k1 q' U A' K ψ p hr ha A hA).2.2 w hw (hinv.imp (fun h j => (h j).scale _ e2) id) q'' U₂ A₂ K₂ ψ₂ p₂ hr₂ hag]
  · exact analyticOnNhd_const.mul ((h2 m O hO U q' A' K ψ p A h3 h4 h5 h6 h7 h8 h9).sub (k2 m O hO U q' A' K ψ p A h3 h4 h5 h6 h7 h8 h9))
  · unfold secondPairPot secondPot
    rw [hbg (unitCouplings 𝒞 hE) A hA, hbg (negUnitCouplings 𝒞 hE) A hA]

end CoreLean.WilsonLoop

end
