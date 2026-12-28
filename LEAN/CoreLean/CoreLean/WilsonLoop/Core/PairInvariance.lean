module

public import CoreLean.WilsonLoop.Core.PairPotentials
public import CoreLean.WilsonLoop.Core.ConstituentPotTransform
public import CoreLean.WilsonLoop.Core.ConstituentPotHolo

/-!
# The invariance and the holomorphy of the potentials at pairs

`prop:r-potentials-pairs`(i) (Core, `BALABAN_CORE.tex`), for the potentials `layerPot` of any terms which are functions of the forms.

* `analyticAt_cauchyConstituent_joint`: the function of a constituent is holomorphic in the form and in a parameter of the term.
* `cauchyConstituent_transform`: two terms which agree at the transformed forms near the segment have the same constituents.
* `layerPot_transform`: the potentials at a quadruple which agrees on `Y` with the transform of another one.
* `analyticAt_layerPot`: the potentials are holomorphic in a parameter of the quadruple, of the data, and of the terms.
* `PairPotSetting.pairPot_gauge`: the invariance for terms which are invariant along the family of the moved pairs.
-/

@[expose] public section

open scoped Classical Matrix.Norms.L2Operator
open Finset MeasureTheory

noncomputable section

namespace CoreLean.WilsonLoop

section Constituents

variable {N n : ℕ} [NeZero n]
local notation "Forms" => Form1 N n

/-- **The function `eq:cauchy-constituent` is holomorphic in the form and in a parameter of the term.** -/
theorem analyticAt_cauchyConstituent_joint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {Φ : E → Forms → ℂ} (ζ : Site n → ℝ) {w₀ : E} {H₀ : Forms}
    (hΦ : ∀ t ∈ Set.Icc (0 : ℝ) 1, AnalyticAt ℂ (fun x : E × Forms => Φ x.1 x.2) (w₀, (t : ℂ) • H₀)) :
    AnalyticAt ℂ (fun x : E × Forms => cauchyConstituent (Φ x.1) ζ x.2) (w₀, H₀) := by
  set Ψ : E × Forms → ℂ := fun x => Φ x.1 x.2 with hΨ
  have hseg : Continuous fun p : (E × Forms) × ℝ => (p.1.1, (p.2 : ℂ) • p.1.2) :=
    (continuous_fst.comp continuous_fst).prodMk
      ((Complex.continuous_ofReal.comp continuous_snd).smul (continuous_snd.comp continuous_fst))
  have hΩ : IsOpen {p : (E × Forms) × ℝ | AnalyticAt ℂ Ψ (p.1.1, (p.2 : ℂ) • p.1.2)} :=
    (isOpen_analyticAt ℂ Ψ).preimage hseg
  obtain ⟨O, V, hO, -, hH₀, hV, hOV⟩ := generalized_tube_lemma (isCompact_singleton (x := (w₀, H₀)))
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) hΩ (fun p hp ↦ by
      obtain ⟨h1, h2⟩ := Set.mem_prod.1 hp
      rw [Set.mem_singleton_iff] at h1
      change AnalyticAt ℂ Ψ (p.1.1, (p.2 : ℂ) • p.1.2)
      rw [h1]; exact hΦ _ h2)
  have hO' : ∀ x ∈ O, ∀ t ∈ Set.uIcc (0 : ℝ) 1, AnalyticAt ℂ Ψ (x.1, (t : ℂ) • x.2) := fun x hx t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact hOV (Set.mk_mem_prod hx (hV ht))
  set D : E × Forms →L[ℂ] E × Forms :=
    (0 : E × Forms →L[ℂ] E).prod ((scaleForm fun x ↦ (ζ x : ℂ)).comp (ContinuousLinearMap.snd ℂ E Forms)) with hD
  set F : E × Forms → ℝ → ℂ := fun x t ↦ fderiv ℂ Ψ (x.1, (t : ℂ) • x.2) (D x) with hF
  have hF₁ : ContinuousOn (Function.uncurry F) (O ×ˢ Set.uIcc (0 : ℝ) 1) := fun p hp ↦ by
    have h1 : ContinuousAt (fun p : (E × Forms) × ℝ ↦ fderiv ℂ Ψ (p.1.1, (p.2 : ℂ) • p.1.2)) p :=
      ContinuousAt.comp (g := fderiv ℂ Ψ) (f := fun p : (E × Forms) × ℝ ↦ (p.1.1, (p.2 : ℂ) • p.1.2))
        (hO' p.1 hp.1 p.2 hp.2).fderiv.continuousAt hseg.continuousAt
    exact (h1.clm_apply (D.continuous.comp continuous_fst).continuousAt).continuousWithinAt
  have hF₂ : ∀ t ∈ Set.uIcc (0 : ℝ) 1, AnalyticOnNhd ℂ (fun x ↦ F x t) O := fun t ht x hx ↦ by
    have h0 : AnalyticAt ℂ (fun x : E × Forms ↦ (x.1, (t : ℂ) • x.2)) x :=
      analyticAt_fst.prod (analyticAt_snd.const_smul (c := (t : ℂ)))
    have h1 : AnalyticAt ℂ (fun x : E × Forms ↦ fderiv ℂ Ψ (x.1, (t : ℂ) • x.2)) x :=
      AnalyticAt.comp (g := fderiv ℂ Ψ) (f := fun x : E × Forms ↦ (x.1, (t : ℂ) • x.2)) (hO' x hx t ht).fderiv h0
    exact h1.clm_apply (D.analyticAt x)
  have h1 : (fun x ↦ ∫ t in Set.uIoc (0 : ℝ) 1, F x t) =ᶠ[nhds (w₀, H₀)] fun x : E × Forms => cauchyConstituent (Φ x.1) ζ x.2 := by
    filter_upwards [hO.mem_nhds (hH₀ rfl)] with x hx
    rw [Set.uIoc_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one]
    refine (intervalIntegral.integral_congr fun t ht ↦ ?_).symm
    have h2 := (hO' x hx t ht).differentiableAt
    have h3 := h2.hasFDerivAt.comp ((t : ℂ) • x.2) ((hasFDerivAt_const x.1 _).prodMk (hasFDerivAt_id (𝕜 := ℂ) ((t : ℂ) • x.2)))
    exact (deriv_scaleForm (Φ := Φ x.1) ζ h3.differentiableAt).trans (congrArg (fun L => L ((scaleForm fun x ↦ (ζ x : ℂ)) x.2)) h3.fderiv)
  refine AnalyticAt.congr ?_ h1
  obtain ⟨R, hR, hRO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds (hH₀ rfl))
  haveI : ProperSpace (E × Forms) := FiniteDimensional.proper ℂ _
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (w₀, H₀) R).prod isCompact_uIcc).exists_bound_of_continuousOn
    (hF₁.mono (Set.prod_mono hRO subset_rfl))
  have hsub : Metric.ball (w₀, H₀) R ⊆ O := Metric.ball_subset_closedBall.trans hRO
  refine AnalyticIntegral.analyticAt_integral (M := fun _ ↦ C) hR ?_ ?_ ?_ fun x hx ↦ ?_
  · exact (ae_restrict_mem measurableSet_uIoc).mono fun t ht ↦ (hF₂ t (Set.uIoc_subset_uIcc ht)).mono hsub
  · exact (ae_restrict_mem measurableSet_uIoc).mono fun t ht x hx ↦
      hC (x, t) ⟨Metric.ball_subset_closedBall hx, Set.uIoc_subset_uIcc ht⟩
  · rw [Set.uIoc_of_le zero_le_one]
    exact integrable_const C
  · have h2 : ContinuousOn (fun t ↦ F x t) (Set.uIoc (0 : ℝ) 1) :=
      hF₁.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ⟨hsub hx, Set.uIoc_subset_uIcc ht⟩
    exact h2.aestronglyMeasurable measurableSet_uIoc

/-- **The invariance of a constituent** under a map `L` of the forms which acts at the sites, for two terms with
`Φ'(L 𝐇) = Φ(𝐇)` at the forms near the segment from `0` to `H`. -/
theorem cauchyConstituent_transform {Φ Φ' : Forms → ℂ} (ζ : Site n → ℝ) (L : Forms → Forms)
    (hL : ∀ (w : Site n → ℂ) (H : Forms), L (scaleForm w H) = scaleForm w (L H)) {H : Forms}
    (hΦ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ᶠ τ : ℂ in nhds 0, Φ' (L (scaleForm (fun x ↦ (t : ℂ) + τ * ζ x) H)) =
      Φ (scaleForm (fun x ↦ (t : ℂ) + τ * ζ x) H)) :
    cauchyConstituent Φ' ζ (L H) = cauchyConstituent Φ ζ H := by
  unfold cauchyConstituent
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  refine Filter.EventuallyEq.deriv_eq ((hΦ t ht).mono fun τ hτ => ?_)
  show Φ' (scaleForm _ (L H)) = _
  rw [← hL]; exact hτ

end Constituents

section Potentials

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {hG : G.LieInput} {S : SeqDom} {n : ℕ} {rM : ℝ} {F : WalkNums} {hj : n < S.k} {mw : ℕ}
  {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {Q : PairSetting hG S}
  {U : Config N (SequenceAverages.N0 S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC
set_option hygiene false in
local notation "gT" => wcells S n mw hmw' hC

variable {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {U₁ U' Ug : Config N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))}
  {v₁ v' vg : Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
    Form2 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
      Form0 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
        Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))} {g : ℝ}
  {A A₂ : Form1 N (nn (hS S) S.mT S.k n)} {V : Config N (SequenceAverages.N0 S)} {A' : Form1 N (SequenceAverages.N0 S)}
  {α Bb κ η ts cζ : ℝ} {ϱ : Fin (n + 1) → ℝ} {T : Finset (FinerIdx hj.le)} {lay : FinerIdx hj.le → ℕ}
  {Φ Φ' : FinerIdx hj.le → Form1 N (SequenceAverages.N0 S) → ℂ} {Y : Finset (scaleGrid S n).Idx}
  {u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}

omit [NeZero N] in
lemma AdF1_scaleForm (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (w : Site (SequenceAverages.N0 S) → ℂ)
    (H : Form1 N (SequenceAverages.N0 S)) : AdF1 u (scaleForm w H) = scaleForm w (AdF1 u H) := by
  funext μ x
  exact Ad_smul (u x) (w x) (H μ x)

/-- **The invariance and the locality of the potentials** (`prop:r-potentials-pairs`(i)): the potentials at a quadruple `q'` which
agrees on `Y` with the transform by `u` of `q`, with terms `Φ'_i(Ad_u𝐇) = Φ_i(𝐇)` at the forms of the family, are those at `q`. The
hypotheses on the data are those of `constituentPot_transform`. -/
theorem layerPot_transform (h : LayerSetting O U₁ v₁ g A V A' α T Φ lay κ Bb η ts cζ ϱ Y) (hκ : 0 < κp)
    (hT' : ∀ i ∈ T, Cubes.IsConn i.2 ∧ FormReads i.dom (Φ' i))
    (hd' : ∀ i ∈ T, i.hat ⊆ Y → FieldData O U' v' g A₂ i.hat (Y \ i.hat))
    (hvg : LieCQuad G vg) (hskewg : ∀ μ ν x, vg.2.1 μ ν x = -vg.2.1 ν μ x) (hu : ∀ x, u x ∈ G.complexified)
    (hu16 : ∀ x (Y : Mat), ‖Ad (u x) Y‖ ≤ 16 * ‖Y‖) (hg : (Quad.move U₁ v₁).gauge u = Quad.move Ug vg)
    (hEq : (Quad.move Ug vg).EqOn (Quad.move U' v') ((TT).ef ⁻¹' gset S n Y))
    (h16 : ∀ i ∈ T, i.hat ⊆ Y → 16 * Real.exp (112 * κp) * retainedTripleSetLayerNorm
      (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT i.hat)) (gT (Y \ i.hat))) (fun _ => 1)
        (rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT i.hat)) (gT (Y \ i.hat)))
          (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U₁ v₁) A)) ≤ c₁₂)
    (hrow : ∀ i ∈ T, i.hat ⊆ Y → ∀ b : retainedTripleSetRows (S := TT)
      (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT i.hat)) (gT (Y \ i.hat))),
      rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U' v') A₂ b.val =
        Ad (u (BlockFormDirichlet.LayerBump.initialFine (TT) b.val))
          (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U₁ v₁) A b.val))
    (hΦ : ∀ i ∈ T, i.hat ⊆ Y → ∀ H : Form1 N (SequenceAverages.N0 S), (∀ ν x, H ν x ∈ G.lieC) → ∀ h < ts,
      FieldBounds S i.dom n V F.β h H → Φ' i (AdF1 u H) = Φ i H) :
    layerPot O (Quad.move U' v') g A₂ T Φ' hT' Y = layerPot O (Quad.move U₁ v₁) g A T Φ h.conn_reads Y := by
  have hc := h.conn_reads
  set c : (Σ _ : {i // i ∈ T}, Fin 4 → Fin (StepCubes.stepQ S n)) → StepConstituent N S n := fun x =>
    (layerCauchyTerm x.1.1 (hc x.1.1 x.1.2).1 (Φ x.1.1) (hc x.1.1 x.1.2).2).constituent (mem_stepSupp hj.le) x.2 with hcdef
  set c' : (Σ _ : {i // i ∈ T}, Fin 4 → Fin (StepCubes.stepQ S n)) → StepConstituent N S n := fun x =>
    (layerCauchyTerm x.1.1 (hT' x.1.1 x.1.2).1 (Φ' x.1.1) (hT' x.1.1 x.1.2).2).constituent (mem_stepSupp hj.le) x.2 with hcdef'
  exact constituentPot_transform (c := c) (T := T.attach.sigma fun i => stepActive S n i.1.natural) (Y := Y) hκ
    (K' := fun x => (c' x).K) (fun x => (c' x).reads) (fun x => (c' x).vanishes)
    (fun x _ hX => h.data x.1.1 x.1.2 hX) (fun x _ hX => hd' x.1.1 x.1.2 hX) hvg hskewg hu hu16 hg hEq
    (fun x _ hX => h16 x.1.1 x.1.2 hX) (fun x _ hX => hrow x.1.1 x.1.2 hX) fun x _ hX p hp => by
      obtain ⟨⟨i, hi⟩, k⟩ := x
      have hb := h.fieldBounds hi hX hp
      have hR := rangedField_mem_lieC O (Quad.move U₁ v₁) g A i.hat (Y \ i.hat) p
      have hη : 0 < η * ((S.L : ℝ) ^ 3 * layerOmega S F) ^ (n - lay i - 1) :=
        mul_pos h.η_pos (h.factor_mem _).1
      have hlt := h.lt_ts (n - lay i - 1)
      refine cauchyConstituent_transform (StepCubes.stepZeta S n k) (AdF1 u) (AdF1_scaleForm u) fun t ht => ?_
      have ht1 : ‖((t : ℝ) : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2
      have hc0 := h.cζ_nonneg
      have hr : 0 < (ts - η * ((S.L : ℝ) ^ 3 * layerOmega S F) ^ (n - lay i - 1)) /
          ((1 + 3 * cζ) * (η * ((S.L : ℝ) ^ 3 * layerOmega S F) ^ (n - lay i - 1))) :=
        div_pos (sub_pos.2 hlt) (by positivity)
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with τ hτ
      obtain ⟨h', h1, h2⟩ := FieldFam.fieldBounds_scaleForm (ts := ts) hj.le h.V_mem h.β_le hη hc0 hb (h.zeta k i.dom) ht1
        (mem_ball_zero_iff.1 hτ)
      exact hΦ i hi hX _ (FieldFam.scaleForm_mem hR hG _) h' h1 h2

/-- **The potentials are holomorphic in a parameter** `w` of the quadruple, the data `A`, and the terms
(`prop:r-potentials-pairs`(i)). -/
theorem analyticAt_layerPot {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {φ : E →L[ℂ] (Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
      Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))}
    {Aw : E → Form1 N (nn (hS S) S.mT S.k n)} {w₀ : E} {Φw : E → FinerIdx hj.le → Form1 N (SequenceAverages.N0 S) → ℂ}
    (h : LayerSetting O U₁ (v₁ + φ w₀) g (Aw w₀) V A' α T (Φw w₀) lay κ Bb η ts cζ ϱ Y) (hκ : 0 < κp)
    (hT : ∀ w, ∀ i ∈ T, Cubes.IsConn i.2 ∧ FormReads i.dom (Φw w i))
    (hlie : ∀ w, LieCQuad G (v₁ + φ w)) (hskew : ∀ w μ ν x, (v₁ + φ w).2.1 μ ν x = -(v₁ + φ w).2.1 ν μ x)
    (hrows : ∀ i ∈ T, i.hat ⊆ Y → AnalyticAt ℂ (fun w => rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT i.hat)) (gT (Y \ i.hat)))
      (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U₁ (v₁ + φ w)) (Aw w))) w₀)
    (hΦ : ∀ i ∈ T, i.hat ⊆ Y → ∀ H : Form1 N (SequenceAverages.N0 S), (∀ ν x, H ν x ∈ G.lieC) → ∀ h < ts,
      FieldBounds S i.dom n V F.β h H → AnalyticAt ℂ (fun x : E × Form1 N (SequenceAverages.N0 S) => Φw x.1 i x.2) (w₀, H)) :
    AnalyticAt ℂ (fun w => layerPot O (Quad.move U₁ (v₁ + φ w)) g (Aw w) T (Φw w) (hT w) Y) w₀ := by
  set c : E → (Σ _ : {i // i ∈ T}, Fin 4 → Fin (StepCubes.stepQ S n)) → StepConstituent N S n := fun w x =>
    (layerCauchyTerm x.1.1 (hT w x.1.1 x.1.2).1 (Φw w x.1.1) (hT w x.1.1 x.1.2).2).constituent (mem_stepSupp hj.le) x.2 with hcdef
  refine analyticAt_constituentPot (c := c w₀) (T := T.attach.sigma fun i => stepActive S n i.1.natural) (Y := Y) hκ
    (K := fun w x => (c w x).K) (fun w x => (c w x).reads) (fun w x => (c w x).vanishes)
    (fun x _ hX => h.data x.1.1 x.1.2 hX) hlie hskew (fun x _ hX => hrows x.1.1 x.1.2 hX) fun x _ hX p hp => ?_
  obtain ⟨⟨i, hi⟩, k⟩ := x
  refine analyticAt_cauchyConstituent_joint (Φ := fun w => Φw w i) (StepCubes.stepZeta S n k) fun t ht => ?_
  have ht1 : ‖((t : ℝ) : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2
  exact hΦ i hi hX _ (fun ν x => (G.lieCSubmodule hG).smul_mem _ (rangedField_mem_lieC O _ g _ _ _ p ν x)) _
    (by rw [one_mul]; exact h.lt_ts _) ((h.fieldBounds hi hX hp).smul ht1)

/-- **The gauge invariance of the potentials at pairs** (`prop:r-potentials-pairs`(i)): `q'` agrees on `Y` with the transform by a
gauge transformation `u` with values in `G` of the quadruple `q`, its pair is the transform of the pair of `q` on the domains, and the
terms are invariant along the family of the moved pairs of `q`. -/
theorem PairPotSetting.pairPot_gauge {m : MoveNums} {P : FinerIdx hj.le → BaseForms N S}
    {𝔇 : FinerIdx hj.le → Set (Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))}
    {f : FinerIdx hj.le → Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ}
    (h : PairPotSetting O U₁ v₁ g A V A' α T P 𝔇 f m κ Bb η cζ ϱ Y) (hκ : 0 < κp)
    (hd' : ∀ i ∈ T, i.hat ⊆ Y → FieldData O U' v' g A₂ i.hat (Y \ i.hat))
    (hvg : LieCQuad G vg) (hskewg : ∀ μ ν x, vg.2.1 μ ν x = -vg.2.1 ν μ x) (huG : ∀ x, u x ∈ G.carrier)
    (hu : ∀ x, u x ∈ G.complexified) (hg : (Quad.move U₁ v₁).gauge u = Quad.move Ug vg)
    (hEq : (Quad.move Ug vg).EqOn (Quad.move U' v') ((TT).ef ⁻¹' gset S n Y))
    (h16 : ∀ i ∈ T, i.hat ⊆ Y → 16 * Real.exp (112 * κp) * retainedTripleSetLayerNorm
      (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT i.hat)) (gT (Y \ i.hat))) (fun _ => 1)
        (rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT i.hat)) (gT (Y \ i.hat)))
          (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U₁ v₁) A)) ≤ c₁₂)
    (hrow : ∀ i ∈ T, i.hat ⊆ Y → ∀ b : retainedTripleSetRows (S := TT)
      (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT i.hat)) (gT (Y \ i.hat))),
      rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U' v') A₂ b.val =
        Ad (u (BlockFormDirichlet.LayerBump.initialFine (TT) b.val))
          (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U₁ v₁) A b.val))
    (hcfg : ∀ i ∈ T, i.hat ⊆ Y → ∀ μ, ∀ x ∈ bondsOf (fineSet S i.dom) μ,
      (quadPair (Quad.move U' v')).1 μ x = (quadPair (Quad.move U₁ v₁)).1.gauge u μ x)
    (hsec : ∀ i ∈ T, i.hat ⊆ Y → ∀ μ x, IsInteriorBond S (fineSet S i.dom) μ x →
      (quadPair (Quad.move U' v')).2 μ x = Ad (u x) ((quadPair (Quad.move U₁ v₁)).2 μ x))
    (hinv : ∀ i ∈ T, i.hat ⊆ Y → ∀ H : Form1 N (SequenceAverages.N0 S), (∀ ν x, H ν x ∈ G.lieC) → ∀ h < m.ts,
      FieldBounds S i.dom n V F.β h H → ∀ p' : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S),
        (∀ μ, ∀ x ∈ bondsOf (fineSet S i.dom) μ, p'.1 μ x = (pairMove hG (quadPair (Quad.move U₁ v₁)) H).1.gauge u μ x) →
          (∀ μ x, IsInteriorBond S (fineSet S i.dom) μ x → p'.2 μ x = Ad (u x) ((pairMove hG (quadPair (Quad.move U₁ v₁)) H).2 μ x)) →
            f i p' = f i (pairMove hG (quadPair (Quad.move U₁ v₁)) H))
    (hT' : ∀ i ∈ T, Cubes.IsConn i.2 ∧ FormReads i.dom (pairFn hG (quadPair (Quad.move U' v')) (f i))) :
    layerPot O (Quad.move U' v') g A₂ T (fun i => pairFn hG (quadPair (Quad.move U' v')) (f i)) hT' Y =
      layerPot O (Quad.move U₁ v₁) g A T (fun i => pairFn hG (quadPair (Quad.move U₁ v₁)) (f i)) h.layerSetting.conn_reads Y := by
  refine layerPot_transform h.layerSetting hκ hT' hd' hvg hskewg hu (fun x M => ?_) hg hEq h16 hrow fun i hi hX H hH h' hh hb => ?_
  · rw [SmallPlaquettes.norm_Ad_unitary G (huG x)]; linarith only [norm_nonneg M]
  · have hH' : ∀ ν x, AdF1 u H ν x ∈ G.lieC := fun ν x =>
      GaugeGroup.Ad_mem_lieC_of_mem_lieCStabilizer (GaugeGroup.carrier_le_lieCStabilizer (huG x)) (hH ν x)
    show f i (pairMove hG _ (projF hG S (AdF1 u H))) = f i (pairMove hG _ (projF hG S H))
    rw [projF_of_mem hH, projF_of_mem hH']
    set q := quadPair (Quad.move U₁ v₁) with hq
    set q' := quadPair (Quad.move U' v') with hq'
    have e1 : ∀ μ, ∀ x ∈ bondsOf (fineSet S i.dom) μ, expMul (aC S) (AdF1 u H) q'.1 μ x = (expMul (aC S) H q.1).gauge u μ x :=
      fun μ x hx => by
        have e : (expMul (aC S) H q.1).gauge u = expMul (aC S) (AdF1 u H) (q.1.gauge u) :=
          (DirectAction.expMul_gauge' (aC S) q.1 H u).symm
        rw [e]
        show expU _ * q'.1 μ x = expU _ * q.1.gauge u μ x
        rw [hcfg i hi hX μ x hx]
    refine hinv i hi hX H hH h' hh hb _ e1 fun μ x hx => ?_
    show movedSecond S hG q'.1 q'.2 (AdF1 u H) 0 μ x = Ad (u x) (movedSecond S hG q.1 q.2 H 0 μ x)
    rw [movedSecond_zero, movedSecond_zero, hsec i hi hX μ x hx, current_congr_interior hG e1 hx,
      current_congr_interior hG (hcfg i hi hX) hx, current_gauge_of_mem_carrier (aC S) hG _ huG,
      current_gauge_of_mem_carrier (aC S) hG _ huG, Ad_add, Ad_sub]
    rfl

end Potentials

end CoreLean.WilsonLoop

end
