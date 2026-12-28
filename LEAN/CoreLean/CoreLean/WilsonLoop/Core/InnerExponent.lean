module

public import CoreLean.WilsonLoop.Core.ExponentParts
public import CoreLean.WilsonLoop.Core.OuterPotentials
public import CoreLean.RemRowsMemBall

/-!
# The exponent of the inner integral at the background

`prop:inner-exponent` (Core, `BALABAN_CORE.tex`): in the setting of `prop:localised-action`(v) with the region `𝒪 = Ω_{n+1}`, let `Λ' ⊂ 𝒪`
be a union of cubes of `π_{n+1}`, let the field on the bonds of `𝖻^*(𝒪)` outside `𝖻^*(Λ')` be a fixed function `A^out`, and let the exponent
be the sum of the potentials of the regular terms of the first family and of a further part with the bound of Cauchy
(`IsExponentPart`: the second family, the terms of the operation, the weight, the boundary terms and the relic terms, added with
`IsExponentPart.add`). Then the exponent is `Θ^out + Σ_Y 𝐕°(Y; A^in)`, the sum over the domains which meet `Λ'`, and the potentials
`𝐕°(Y; A^in)` have the form and the bounds of `def:fluctuation-data`(ii) with the constant `ε°_V` of `eq:inner-exponent-constant`.

* `inner_exponent_sum`: the split of the exponent, with `Θ^out` the sum of the potentials at `A^out` over the domains which do not meet `Λ'`.
* `inner_exponent_isPot`: the form and the bounds.
* `StepObjs.continuousAt_rowsQ`: at the background the rows `𝔟(A)` are continuous in `A` where `‖gA‖ < a₈`, the hypothesis of the
  instances of `IsExponentPart` on the rows.
-/

@[expose] public section

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open BlockFormDirichlet Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal MultiscaleAverages RetainedUnit
  RetainedGauge RetainedSmallField RetainedVariational Contracted Contracted.Grid WalkFamilies

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {G : GaugeGroup N} {hG : G.LieInput}

/-- **The rows are continuous in the field at the background.** -/
theorem StepObjs.continuousAt_rowsQ {S : SeqDom} {n : ℕ} {rM : ℝ} {F : WalkNums} {hj : n < S.k} {mw : ℕ}
    {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {Q : PairSetting hG S}
    {U : Config N (SequenceAverages.N0 S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
    {ΩD : Set (Tor (ellT (WalkFamilies.walkSeq S n mw hmw' hC).L (WalkFamilies.walkSeq S n mw hmw' hC).mT))} [Fact (S.IsWide ΩD)] (O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇) (hh : 1 ≤ hS S) (hmT : 1 ≤ S.mT) (hrM : 0 < rM)
    {q : Quad (WalkFamilies.walkSeq S n mw hmw' hC) N} (hq : q.U = U) {g a8 : ℝ}
    (ha8 : (2 + 4 * Lr (hS S) ^ 3 * Cul (hS S) rM) * a8 ≤ a7 (hS S) rM) {A : Form1 N (nn (hS S) S.mT S.k n)}
    (hA : ‖(g : ℂ) • A‖ < a8) :
    ContinuousAt (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g q) A := by
  have hL0 : 0 ≤ Lr (hS S) := (Lr_pos (hS S)).le
  have hCul : 0 ≤ Cul (hS S) rM := by unfold Cul; positivity
  have ha7 := a7_pos (h := hS S) hrM
  have hC1 : ‖O.σ.Cmap ((g : ℂ) • A)‖ < a7 (hS S) rM := by
    have h1 := norm_Cmap_le O.σ hh hmT hj hrM ((g : ℂ) • A)
    have h2 : (1 + 2 * Lr (hS S) ^ 3 * Cul (hS S) rM) * ‖(g : ℂ) • A‖ ≤ (1 + 2 * Lr (hS S) ^ 3 * Cul (hS S) rM) * a8 :=
      mul_le_mul_of_nonneg_left hA.le (by positivity)
    have h3 : 0 ≤ (1 + 2 * Lr (hS S) ^ 3 * Cul (hS S) rM) * a8 := le_trans (by positivity) h2
    linarith only [h1, h2, h3, ha8, ha7]
  have hB := (Bprime_analyticAt_of O.σ hh hmT hj hrM g A hC1).continuousAt
  let L := (rowsAllL (WalkFamilies.walkSeq S n mw hmw' hC)).comp
    ((rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG).comp (constraintRowL S n))
  have e : rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g q = fun A => L (Bprime O.σ ((g : ℂ) • A)) := funext fun A => by
    have hV : Vq (hS S) S.mT S.k q.U n = O.σ.Vref := by rw [O.σ_ref, hq]; rfl
    unfold rowsQ
    rw [hV]
    rfl
  rw [e]
  exact ContinuousAt.comp (x := A) (f := fun A => Bprime O.σ ((g : ℂ) • A)) L.continuous.continuousAt hB

variable {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
  {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}
  {Λ₀ Λ' : Finset (scaleGrid 𝒢.S (n + 1)).Idx} {tin tout : ℝ} {Aout : 𝒢.Fld} {ε : ℝ} {E : 𝒢.Fld → ℂ}
  {V : Finset (scaleGrid 𝒢.S n).Idx → 𝒢.Fld → ℂ}

/-- The sum over the domains which meet the region is a sum over sets of cubes. -/
theorem finsum_yMeets_eq (hΛ₀ : gset 𝒢.S (n + 1) Λ₀ = 𝒢.Λ) (f : Set 𝒢.Tr → ℂ) :
    ∑ᶠ (Y : Set 𝒢.Tr) (_ : 𝒢.YMeets Y), f Y = ∑ Y ∈ Finset.univ.filter (Meets Λ₀), f (gset 𝒢.S n Y) := by
  have hn := 𝒢.step.lt_k.le
  have e : {Y | 𝒢.YMeets Y} = gset 𝒢.S n '' ↑(Finset.univ.filter (Meets Λ₀)) := by
    ext Y
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : gset 𝒢.S n (scaleCubesIn 𝒢.S hn Y) = Y := gset_cubesIn hn h1.isCubeUnion
      refine ⟨scaleCubesIn 𝒢.S hn Y, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _,
        conn_cubesIn hn h1 (h2.mono Set.inter_subset_left), ?_⟩), h3⟩
      rw [h3, hΛ₀]
      exact h2
    · rintro ⟨Y', hY', rfl⟩
      exact yMeets_gset hn hΛ₀ (Finset.mem_filter.1 (Finset.mem_coe.1 hY')).2
  have h1 : ∑ᶠ (Y : Set 𝒢.Tr) (_ : 𝒢.YMeets Y), f Y = ∑ᶠ (Y : Set 𝒢.Tr) (_ : Y ∈ {Y | 𝒢.YMeets Y}), f Y := rfl
  rw [h1, e, finsum_mem_image fun Y _ Y' _ h ↦ by rw [← cubesIn_gset hn Y, ← cubesIn_gset hn Y', h]]
  exact finsum_mem_coe_finset _ _

/-- **`prop:inner-exponent`, the identity**: `Θ(A^in + A^out) = Θ^out + Σ_Y 𝐕°(Y; A^in)`, where `Θ^out` is the sum of the potentials at `A^out`
over the domains which do not meet `Λ'`. -/
theorem inner_exponent_sum (hargs : BgArgs 𝒢.OD 𝒞.T 𝒢.D.U) (hbs : 𝒢.bs = bStarO 𝒢.S n) (hΛ₀ : gset 𝒢.S (n + 1) Λ₀ = 𝒢.Λ) (hΛ' : Λ' ⊆ Λ₀)
    (hεf : 0 < 𝔫.εf) (htin : 0 < tin) (hin : 𝒞.g * tin ≤ 𝔫.εf) (hout : 𝒞.g * tout ≤ 𝔫.εf)
    (hAout : Aout ∈ SmallFd G (bStarO 𝒢.S n \ innerBonds 𝒢 Λ') tout)
    (hp : IsExponentPart {A : 𝒢.Fld | 𝒢.IsRealField 𝒞.g 𝔫.εf A} κ ε E V) {A : 𝒢.Fld}
    (hA : A ∈ SmallFd G (innerBonds 𝒢 Λ') tin) :
    ∑ᶠ (Y : Set 𝒢.Tr) (_ : 𝒢.YMeets Y), (𝒱.Vb 𝒢 𝒞 Y).V (A + Aout) + E (A + Aout) =
      (∑ Y ∈ Finset.univ.filter (fun Y ↦ Meets Λ₀ Y ∧ Disjoint (gset 𝒢.S n Y) (gset 𝒢.S (n + 1) Λ')),
          bgPotential 𝒱 𝒢 𝒞 Y Aout +
        ∑ Y ∈ (Cubes.domains (scaleCells 𝒢.S n)).filter (fun Y ↦ Disjoint (gset 𝒢.S n Y) (gset 𝒢.S (n + 1) Λ')), V Y Aout) +
        ∑ Y ∈ Finset.univ.filter (Meets Λ'), (bgPotential 𝒱 𝒢 𝒞 Y (A + Aout) + V Y (A + Aout)) := by
  have hr := isRealField_add hbs hεf hin hout hAout hA
  have h1 := outer_potentials_sum (𝒱 := 𝒱) hargs hbs hΛ₀ hΛ' hεf htin hin hout hAout hA
  have h2 : ∑ᶠ (Y : Set 𝒢.Tr) (_ : 𝒢.YMeets Y), (𝒱.Vb 𝒢 𝒞 Y).V (A + Aout) =
      ∑ Y ∈ Finset.univ.filter (Meets Λ₀), bgPotential 𝒱 𝒢 𝒞 Y (A + Aout) :=
    finsum_yMeets_eq hΛ₀ fun Y ↦ (𝒱.Vb 𝒢 𝒞 Y).V (A + Aout)
  have hf : ((Cubes.domains (scaleCells 𝒢.S n)).filter
      (fun Y ↦ ¬ Disjoint (gset 𝒢.S n Y) (gset 𝒢.S (n + 1) Λ')) : Finset (Finset (scaleGrid 𝒢.S n).Idx)) =
        Finset.univ.filter (Meets Λ') := Finset.ext fun Y ↦ by
    refine Finset.mem_filter.trans ((and_congr Cubes.mem_domains Set.not_disjoint_iff_nonempty_inter).trans ?_)
    exact (Finset.mem_filter_univ (p := Meets Λ') Y).symm
  have h3 : E (A + Aout) = ∑ Y ∈ (Cubes.domains (scaleCells 𝒢.S n)).filter
      (fun Y ↦ Disjoint (gset 𝒢.S n Y) (gset 𝒢.S (n + 1) Λ')), V Y Aout +
        ∑ Y ∈ Finset.univ.filter (Meets Λ'), V Y (A + Aout) := by
    rw [← hp.sum _ hr, ← Finset.sum_filter_add_sum_filter_not (Cubes.domains (scaleCells 𝒢.S n))
      (fun Y ↦ Disjoint (gset 𝒢.S n Y) (gset 𝒢.S (n + 1) Λ')) fun Y ↦ V Y (A + Aout)]
    refine congrArg₂ (fun a b : ℂ ↦ a + b) (Finset.sum_congr rfl fun Y hY ↦ ?_) (Finset.sum_congr ?_ fun _ _ ↦ rfl)
    · have hd := (Finset.mem_filter.1 hY).2
      have hr0 : 𝒢.IsRealField 𝒞.g 𝔫.εf Aout := (congrArg (𝒢.IsRealField 𝒞.g 𝔫.εf) (zero_add Aout)).mp
        (isRealField_add hbs hεf hin hout hAout ⟨fun _ _ ↦ G.zero_mem_lie, fun _ _ _ ↦ rfl, fun _ _ ↦ (norm_zero (E := Matrix (Fin N) (Fin N) ℂ)).trans_lt htin⟩)
      refine hp.congr Y (Cubes.mem_domains.1 (Finset.mem_filter.1 hY).1) _ hr _ hr0 fun μ z hz _ ↦ ?_
      rw [Pi.add_apply, Pi.add_apply, hA.2.1 μ z fun h ↦ Set.disjoint_left.1 hd hz h.2.1, zero_add]
    · exact hf
  rw [h2, h1, h3, Finset.sum_add_distrib]
  ring

/-- **`prop:inner-exponent`, the bounds**: the potentials `𝐕°(Y; A^in)` of the domains which meet `Λ'` have the form and the bounds of
`def:fluctuation-data`(ii) with the constant `ε°_V`, the sum of that of `lem:outer-potentials` and of `ε/E₀`. -/
theorem inner_exponent_isPot (hargs : BgArgs 𝒢.OD 𝒞.T 𝒢.D.U) (hbs : 𝒢.bs = bStarO 𝒢.S n) (hΛ₀ : gset 𝒢.S (n + 1) Λ₀ = 𝒢.Λ) (hΛ' : Λ' ⊆ Λ₀)
    (hM : 6 ≤ (𝒢.S.L : ℝ) ^ 𝒢.S.mM) (hκ : 1 ≤ κ) (hE : 1 ≤ E₀) (hC : 0 < 𝔫.C₁₀) (hεf : 0 < 𝔫.εf)
    (htin : 0 < tin) (htout : 0 < tout) (hin : 𝒞.g * tin ≤ 𝔫.εf) (hout : 𝒞.g * tout ≤ 𝔫.εf)
    (hAout : Aout ∈ SmallFd G (bStarO 𝒢.S n \ innerBonds 𝒢 Λ') tout) (hε : 0 ≤ ε)
    (hp : IsExponentPart {A : 𝒢.Fld | 𝒢.IsRealField 𝒞.g 𝔫.εf A} κ ε E V)
    {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] (𝓛 : Set Pr) :
    IsPot G Λ' (innerBonds 𝒢 Λ') 𝓛 κ E₀ (outerPotentialConst 𝔫 ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) tin tout + ε / E₀) tin
      (fun Y _ A ↦ bgPotential 𝒱 𝒢 𝒞 Y (A + Aout) + V Y (A + Aout)) := by
  have h := outer_potentials_isPot (𝒱 := 𝒱) hargs hbs hΛ₀ hΛ' hM hκ hE hC hεf htin htout hin hout hAout 𝓛
  have hE0 : 0 < E₀ := zero_lt_one.trans_le hE
  have hsub : ∀ Y, ∀ A ∈ SmallFd G (S₀ 𝒢.S n (innerBonds 𝒢 Λ') Y) tin, 𝒢.IsRealField 𝒞.g 𝔫.εf (A + Aout) := fun Y A hA ↦
    isRealField_add hbs hεf hin hout hAout ⟨hA.1, fun μ y h ↦ hA.2.1 μ y fun h' ↦ h h'.1, hA.2.2⟩
  refine ⟨fun Y hY l hl ↦ ?_, fun _ _ _ _ ↦ analyticOnNhd_const, fun Y hY l hl A hA ↦ ?_⟩
  · have h2 : ContinuousOn (fun A : 𝒢.Fld ↦ V Y (A + Aout)) (SmallFd G (S₀ 𝒢.S n (innerBonds 𝒢 Λ') Y) tin) :=
      (hp.cont Y hY.1).comp (continuous_id.add continuous_const).continuousOn (hsub Y)
    have : OpensMeasurableSpace (Fd N 𝒢.S n) := opensMeasurable_fd
    have h3 : Measurable ((SmallFd G (S₀ 𝒢.S n (innerBonds 𝒢 Λ') Y) tin).indicator fun A : 𝒢.Fld ↦ V Y (A + Aout)) := by
      rw [← piecewise_eq_indicator]
      exact h2.measurable_piecewise continuousOn_const (measurableSet_smallFd hG _ _)
    rw [show (fun A : 𝒢.Fld ↦ bgPotential 𝒱 𝒢 𝒞 Y (A + Aout) + V Y (A + Aout)) =
      (fun A : 𝒢.Fld ↦ bgPotential 𝒱 𝒢 𝒞 Y (A + Aout)) + fun A : 𝒢.Fld ↦ V Y (A + Aout) from rfl, Set.indicator_add']
    exact (h.meas Y hY l hl).add h3
  · obtain ⟨Qf, V'', e, hQ, hV⟩ := h.bd Y hY l hl A hA
    refine ⟨Qf, V'' + V Y (A + Aout), by rw [e, add_assoc], fun b b' ↦ (hQ b b').trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (div_nonneg hε hE0.le)) (Real.exp_pos _).le), ?_⟩
    have h4 := hp.bound Y hY.1 _ (hsub Y A hA)
    rw [linearSize_gset 𝒢.step.lt_k.le] at h4
    refine (norm_add_le _ _).trans ((add_le_add hV h4).trans_eq ?_)
    rw [mul_add E₀, mul_div_cancel₀ _ hE0.ne', add_mul, neg_mul, neg_mul]

end CoreLean.WilsonLoop

end
