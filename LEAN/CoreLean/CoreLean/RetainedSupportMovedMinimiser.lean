module

public import CoreLean.RetainedSupportMovedLayer
public import CoreLean.RetainedSupportAscent
public import CoreLean.RetainedSupportedInnerBackground

@[expose] public section

/-! The supported moved minimiser assembled at the physical inner chart. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedGauge WalkLocal
  PairConcrete BlockFormDirichlet LayerBump RelativeAverage SequenceOperators
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Rows[" S "]" => LBond S → Mat
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))

/-- The moved minimiser on the support, using the actual supported
Dirichlet fluctuation and the explicit exterior term. -/
def RetainedSupportMovedMinimiserAt (hG : G.LieInput) (W : Set (Fine[S])) (Ω : Set (Torus[S]))
    (hΩ : S.IsWide Ω) (U : Cfg[S]) (V₀ : LBond S → Matˣ)
    (D : Forms[S] → retainedLayerBonds S Ω → Mat) (F₀ : lieForms (n := SequenceAverages.N0 S) hG → Forms[S])
    (r aV0 Cmm : ℝ) : Prop :=
  let A := retainedSupportMovedForm hG W Ω hΩ U V₀ D F₀
  let Z (B : Rows[S]) := AverageHolo.moveC U (aC S • A B)
  let u (B : Rows[S]) := principalAdmissibleTransformation S .mean U (Z B)
  let C (B : Rows[S]) := (Z B).gauge (u B)
  let n₃ := landauValueNorm (S := S) (fun _ => 1) (-3)
  A 0 = 0 ∧ u 0 = (fun _ => 1) ∧
  ∀ B : Rows[S], ‖B‖ < r → (∀ c, B c ∈ G.lieC) →
    AnalyticAt ℂ A B ∧ (∀ i x, A B i x ∈ G.lieC) ∧
    (∀ x, AnalyticAt ℂ (fun B => (u B x : Mat)) B ∧ u B x ∈ G.complexified) ∧
    (∀ x ∉ S.toDomSeq.Ω 1, u B x = 1) ∧ InLandauGauge S hG Ω U (A B) ∧
    landauFieldNorm U (fun _ => 1) (A B) + n₃ (Ds2 (aC S) U (D1 (aC S) U (A B))) +
      n₃ (fun i => Lap (aC S) U (A B i)) ≤ Cmm * ‖B‖ ∧
    InAxialGauge S .mean U (C B) ∧
    (∀ c ∈ retainedLayerBonds S (S.ef '' W), layerData S (C B) c = retainedBackgroundMovedData V₀ B c) ∧
    ((∀ c, B c ∈ G.lie) → (∀ i x, A B i x ∈ G.lie) ∧ (∀ x, u B x ∈ G.carrier) ∧
      RetainedGauge.Admissible S .mean U (u B) ∧ SupportedMinimalField S hG W aV0 (retainedBackgroundMovedData V₀ B)
        (restrictSupport S W (C B))) ∧
    ((∀ c ∈ retainedLayerBonds S (S.ef '' W) \ retainedLayerBonds S Ω, B c = 0) →
      let H := retainedSupportedComparisonSolution hG Ω U V₀ D F₀ B
      A B = H ∧ u B = principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S • H)))

private theorem support_moved_chart_lie (hG : G.LieInput) (W : Set (Fine[S])) (Ω : Set (Torus[S]))
    (B : Rows[S]) (hB : ∀ c, B c ∈ G.lieC) : (∀ c, (B - retainedSupportExteriorData W Ω B) c ∈ G.lieC) := by
  classical
  intro c
  simp only [Pi.sub_apply, retainedSupportExteriorData]
  split_ifs
  · rw [sub_self]
    exact (G.lieCSubmodule hG).zero_mem
  · simpa only [sub_zero] using hB c

/-- The physical inner estimates and the real supported variational
conclusions give the moved minimiser on the full support. -/
theorem retained_support_moved_minimiser_of_inner_orbit_continued (hG : G.LieInput) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ cGauge cLayer : ℝ, 0 < cGauge ∧ 0 < cLayer ∧ ∀ S : SeqDom, S.L = L →
    (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 5 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (W : Set (Fine[S])), SupportCollar S W → ∀ (Ω : Set (Torus[S])) (hΩ : S.IsWide Ω),
    S.ef ⁻¹' Ω ⊆ W → ∀ (U : Cfg[S]) (V₀ : LBond S → Matˣ) (α aV0 r δ βb B₆ B₆' : ℝ),
    0 ≤ α → (S.L : ℝ)^2 * α ≤ cGauge → α ≤ cLayer → LatticeKappa.IsGField G U →
      SupportedRegularField S hG W (restrictSupport S W U) α →
    0 < r → 0 ≤ B₆ → (B₆ + 50) * r ≤ min (cGauge / 4) cLayer →
    ∀ (D : Forms[S] → retainedLayerBonds S Ω → Mat) (F₀ : lieForms (n := SequenceAverages.N0 S) hG → Forms[S]),
    let A := retainedSupportMovedForm hG W Ω hΩ U V₀ D F₀
    let C (B : Rows[S]) := let Z := AverageHolo.moveC U (aC S • A B)
      Z.gauge (principalAdmissibleTransformation S .mean U Z)
    RetainedNestedDirichletPairData hG Ω U (current (aC S) hG U) →
    RetainedSupportedInnerBackgroundAt hG Ω U V₀ D F₀ r δ βb B₆ B₆' →
    (∀ B : Rows[S], ‖B‖ < r → (∀ c, B c ∈ G.lie) →
      let BInt := B - retainedSupportExteriorData W Ω B
      let H := retainedSupportedComparisonSolution hG Ω U V₀ D F₀ BInt
      let Z := AverageHolo.moveC U (aC S • H)
      let Q := Z.gauge (principalAdmissibleTransformation S .mean U Z)
      (∀ i x, H i x ∈ G.lie) ∧
      (∀ c ∈ retainedLayerBonds S (S.ef '' W), layerData S Q c = retainedBackgroundMovedData V₀ BInt c) ∧
      CriticalField S hG Q ∧ SupportedRegularField S hG W (restrictSupport S W (C B)) aV0) →
    (∀ B : Rows[S], ‖B‖ < r → (∀ c, B c ∈ G.lie) →
      let V := retainedBackgroundMovedData V₀ B
      ∀ Q : SupportedConfig S W N, Q ∈ SupportedDataFibre S W V →
      SupportedRegularField S hG W Q aV0 → SupportedCriticalField S hG W Q → SupportedMinimalField S hG W aV0 V Q) →
    RetainedSupportMovedMinimiserAt hG W Ω hΩ U V₀ D F₀ r aV0 (B₆ + 50) := by
  obtain ⟨cGauge, hg, hGauge⟩ := retained_background_gauge_chart_on_blocks G hGc L hL
  obtain ⟨cLayer, hl, hLayer⟩ := retained_support_moved_layer_chart_at G hG hGc L hL
  refine ⟨cGauge, cLayer, hg, hl, ?_⟩
  intro S hSL hSize hRM W hW Ω hΩ hΩW U V₀ α aV0 r δ βb B₆ B₆' hα hαG hαL hU hReg hr hB₆ hSmall
    D F₀ A C hData hInner hReal hMin
  let P (B : Rows[S]) := B - retainedSupportExteriorData W Ω B
  let φ := retainedSupportedComparisonSolution hG Ω U V₀ D F₀
  have hRM₂ : 2 * S.L ≤ S.R * S.L ^ S.mM := (by omega : 2 * S.L ≤ 5 * S.L).trans hRM
  have hRM₄ : 4 * S.L ≤ S.R * S.L ^ S.mM := (by omega : 4 * S.L ≤ 5 * S.L).trans hRM
  have hBase := retained_support_bounds_of_restriction hG S W U hReg
  have hDetermining := retained_support_continued_determining_plaquettes S hG hW hRM₂ U hα hBase
  have hChart := hGauge S hSL U α hα hαG hU hDetermining
  have hLayerChart := hLayer S hSL hSize hRM₄ W Ω hΩ hΩW U α hα hαL hU hBase
  have hINorm (B : Rows[S]) (hB : ‖B‖ < r) : ‖P B‖ ≤ r :=
    (retained_support_inner_data_norm W Ω B).trans hB.le
  have hI (B : Rows[S]) (hB : ‖B‖ < r) (hLie : ∀ c, B c ∈ G.lieC) :=
    hInner.2 (P B) (support_moved_chart_lie hG W Ω B hLie) (hINorm B hB)
  have hZero : A 0 = 0 := retained_support_moved_form_zero hG W Ω hΩ U V₀ D F₀ hInner.1
  have hAna (B : Rows[S]) (hB : ‖B‖ < r) (hLie : ∀ c, B c ∈ G.lieC) : AnalyticAt ℂ A B :=
    retained_support_moved_form_analytic hG W Ω hΩ U V₀ D F₀ B (hI B hB hLie).1
  let n₃ : Forms[S] → ℝ := landauValueNorm (S := S) (fun _ => 1) (-3)
  have hBounds (B : Rows[S]) (hB : ‖B‖ < r) (hLie : ∀ c, B c ∈ G.lieC) :
      landauFieldNorm U (fun _ => 1) (A B) + n₃ (Ds2 (aC S) U (D1 (aC S) U (A B))) +
        n₃ (fun i => Lap (aC S) U (A B i)) ≤ (B₆ + 50) * ‖B‖ :=
    retained_support_moved_bounds hG W Ω hΩ U hU V₀ D F₀ B B₆ hB₆ (hI B hB hLie).2.2.2.1
  have hField (B : Rows[S]) (hB : ‖B‖ < r) (hLie : ∀ c, B c ∈ G.lieC) :
      landauFieldNorm U (fun _ => 1) (A B) ≤ min (cGauge / 4) cLayer := by
    have h₁ := landauValueNorm_nonneg (fun _ : Bp S => (1 : ℝ)) (fun _ => zero_le_one) (-3)
      (Ds2 (aC S) U (D1 (aC S) U (A B)))
    have h₂ := landauValueNorm_nonneg (fun _ : Bp S => (1 : ℝ)) (fun _ => zero_le_one) (-3)
      (fun i => Lap (aC S) U (A B i))
    calc
      _ ≤ (B₆ + 50) * ‖B‖ := by linarith only [h₁, h₂, hBounds B hB hLie]
      _ ≤ (B₆ + 50) * r := mul_le_mul_of_nonneg_left hB.le (by positivity)
      _ ≤ _ := hSmall
  have hBReal (B : Rows[S]) (hB : ‖B‖ < r) (hLie : ∀ c, B c ∈ G.lie) := by
    have hI₀ := hI B hB (fun c => G.lie_subset_lieC (hLie c))
    obtain ⟨hHReal, hDataB, hCrit, hRegB⟩ := hReal B hB hLie
    have hSupport (i : Fin 4) (x : Fine[S]) (hx : x ∉ bondsOf (S.ef ⁻¹' Ω) i) : φ (P B) i x = 0 := by
      have hFixed := congrFun (congrFun hI₀.2.1 i) x
      change (bondsOf (S.ef ⁻¹' Ω) i).indicator (fun x => piProj hG (φ (P B) i x)) x = φ (P B) i x at hFixed
      rwa [Set.indicator_of_notMem hx, eq_comm] at hFixed
    obtain ⟨_, hLayerB, hCritB⟩ := retained_support_moved_from_inner hG W Ω hΩ hRM U V₀ D F₀ B hSupport hDataB
    exact And.intro hHReal (And.intro hLayerB (And.intro (hCritB hCrit) hRegB))
  have hAllData := retained_support_moved_layer_eq_of_real hG hGc W U V₀ A hr hAna
    (fun B hB hLie c _ => hLayerChart (A B) ((hField B hB hLie).trans (min_le_right _ _)) c)
    (fun B hB hLie => (hChart (A B) ((hField B hB hLie).trans (min_le_left _ _))).1)
    (fun B hB hLie => (hBReal B hB hLie).2.1)
  refine ⟨hZero, ?_, ?_⟩
  · change principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S • A 0)) = _
    simp only [hZero, smul_zero, moveC_zero, principalAdmissibleTransformation_self]
  · intro B hB hLie
    have hI₀ := hI B hB hLie
    obtain ⟨hGaugeB, hRep, _, hComplex, hRealGauge⟩ := hChart (A B) ((hField B hB hLie).trans (min_le_left _ _))
    have hALie (i : Fin 4) (x : Fine[S]) : A B i x ∈ G.lieC := by
      have hH : φ (P B) i x ∈ G.lieC := by
        have hFixed : piF1 hG (S.ef ⁻¹' Ω) (φ (P B)) = φ (P B) := hI₀.2.1
        rw [← hFixed]
        exact QLieC.piF1_mem hG (S.ef ⁻¹' Ω) (φ (P B)) i x
      exact (G.lieCSubmodule hG).add_mem hH ((retained_support_exterior_form_lie G hG W Ω hΩ B).1 hLie i x)
    have hGroup := hComplex hALie
    refine ⟨hAna B hB hLie, hALie, fun x => ⟨(hGaugeB x).comp_of_eq (hAna B hB hLie) rfl, hGroup x⟩,
      ?_, retained_support_moved_in_landau hG W Ω hΩ U V₀ D F₀ B hData hI₀.2.2.1,
      hBounds B hB hLie, hRep.1, hAllData B hB hLie, ?_, ?_⟩
    · intro x hx
      exact retained_support_moved_identity_at_zero_layer S U _ x hx
    · intro hLieR
      obtain ⟨hHReal, hRows, hCritical, hRegular⟩ := hBReal B hB hLieR
      have hAReal (i : Fin 4) (x : Fine[S]) : A B i x ∈ G.lie :=
        G.add_mem_lie hGc (hHReal i x) ((retained_support_exterior_form_lie G hG W Ω hΩ B).2 hLieR i x)
      have hFibre : restrictSupport S W (C B) ∈ SupportedDataFibre S W (retainedBackgroundMovedData V₀ B) := by
        intro c hc
        exact (supportSetting_restricted_data S W hW hRM₂ (C B) c hc).trans (hRows c hc)
      exact ⟨hAReal, hRealGauge hAReal, hRep.2.1,
        hMin B hB hLieR _ hFibre hRegular ((retained_support_critical_iff S hG W hW hRM₂ (C B)).mp hCritical)⟩
    · intro hBint H
      have hEq := retained_support_moved_form_of_inner_data hG W Ω hΩ U V₀ D F₀ B hBint
      exact ⟨hEq, congrArg (fun A => principalAdmissibleTransformation S .mean U
        (AverageHolo.moveC U (aC S • A))) hEq⟩

/-- The physical inner estimates and the real supported variational
conclusions give the moved minimiser on the full support. -/
theorem retained_support_moved_minimiser_of_inner_orbit (hG : G.LieInput) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ cGauge cLayer : ℝ, 0 < cGauge ∧ 0 < cLayer ∧ ∀ S : SeqDom, S.L = L →
    (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 5 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (W : Set (Fine[S])), SupportCollar S W → ∀ (Ω : Set (Torus[S])) (hΩ : S.IsWide Ω),
    S.ef ⁻¹' Ω ⊆ W → ∀ (U₀ : SupportedConfig S W N) (V₀ : LBond S → Matˣ) (α aV0 r δ βb B₆ B₆' : ℝ),
    0 ≤ α → (S.L : ℝ)^2 * α ≤ cGauge → α ≤ cLayer → SupportedRegularField S hG W U₀ α →
    0 < r → 0 ≤ B₆ → (B₆ + 50) * r ≤ min (cGauge / 4) cLayer →
    ∀ (D : Forms[S] → retainedLayerBonds S Ω → Mat) (F₀ : lieForms (n := SequenceAverages.N0 S) hG → Forms[S]),
    let U := supportedConfigValue S W U₀
    let A := retainedSupportMovedForm hG W Ω hΩ U V₀ D F₀
    let C (B : Rows[S]) := let Z := AverageHolo.moveC U (aC S • A B)
      Z.gauge (principalAdmissibleTransformation S .mean U Z)
    RetainedNestedDirichletPairData hG Ω U (current (aC S) hG U) →
    RetainedSupportedInnerBackgroundAt hG Ω U V₀ D F₀ r δ βb B₆ B₆' →
    (∀ B : Rows[S], ‖B‖ < r → (∀ c, B c ∈ G.lie) →
      let BInt := B - retainedSupportExteriorData W Ω B
      let H := retainedSupportedComparisonSolution hG Ω U V₀ D F₀ BInt
      let Z := AverageHolo.moveC U (aC S • H)
      let Q := Z.gauge (principalAdmissibleTransformation S .mean U Z)
      (∀ i x, H i x ∈ G.lie) ∧
      (∀ c ∈ retainedLayerBonds S (S.ef '' W), layerData S Q c = retainedBackgroundMovedData V₀ BInt c) ∧
      CriticalField S hG Q ∧ SupportedRegularField S hG W (restrictSupport S W (C B)) aV0) →
    (∀ B : Rows[S], ‖B‖ < r → (∀ c, B c ∈ G.lie) →
      let V := retainedBackgroundMovedData V₀ B
      ∀ Q : SupportedConfig S W N, Q ∈ SupportedDataFibre S W V →
      SupportedRegularField S hG W Q aV0 → SupportedCriticalField S hG W Q → SupportedMinimalField S hG W aV0 V Q) →
    RetainedSupportMovedMinimiserAt hG W Ω hΩ U V₀ D F₀ r aV0 (B₆ + 50) := by
  obtain ⟨cGauge,cLayer,hg,hl,hMove⟩ := retained_support_moved_minimiser_of_inner_orbit_continued hG hGc L hL
  refine ⟨cGauge,cLayer,hg,hl,?_⟩
  intro S hSL hSize hRM W hW Ω hΩ hΩW U₀ V₀ α aV0 r δ βb B₆ B₆'
    hα hαG hαL hReg hr hB₆ hSmall D F₀ U A C hData hInner hReal hMin
  have hU := supportedConfigValue_isGField S G W U₀ hReg.1
  have hRegU : SupportedRegularField S hG W (restrictSupport S W U) α := by
    change SupportedRegularField S hG W (restrictSupport S W (supportedConfigValue S W U₀)) α
    rwa [support_config_restrict]
  exact hMove S hSL hSize hRM W hW Ω hΩ hΩW U V₀ α aV0 r δ βb B₆ B₆'
    hα hαG hαL hU hRegU hr hB₆ hSmall D F₀ hData hInner hReal hMin

/-- The original inner-assembly entry with a minimum provider on every
supported data fibre. -/
theorem retained_support_moved_minimiser_of_inner (hG : G.LieInput) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ cGauge cLayer : ℝ, 0 < cGauge ∧ 0 < cLayer ∧ ∀ S : SeqDom, S.L = L →
    (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 5 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (W : Set (Fine[S])), SupportCollar S W → ∀ (Ω : Set (Torus[S])) (hΩ : S.IsWide Ω),
    S.ef ⁻¹' Ω ⊆ W → ∀ (U₀ : SupportedConfig S W N) (V₀ : LBond S → Matˣ) (α aV0 r δ βb B₆ B₆' : ℝ),
    0 ≤ α → (S.L : ℝ)^2 * α ≤ cGauge → α ≤ cLayer → SupportedRegularField S hG W U₀ α →
    0 < r → 0 ≤ B₆ → (B₆ + 50) * r ≤ min (cGauge / 4) cLayer →
    ∀ (D : Forms[S] → retainedLayerBonds S Ω → Mat) (F₀ : lieForms (n := SequenceAverages.N0 S) hG → Forms[S]),
    let U := supportedConfigValue S W U₀
    let A := retainedSupportMovedForm hG W Ω hΩ U V₀ D F₀
    let C (B : Rows[S]) := let Z := AverageHolo.moveC U (aC S • A B)
      Z.gauge (principalAdmissibleTransformation S .mean U Z)
    RetainedNestedDirichletPairData hG Ω U (current (aC S) hG U) →
    RetainedSupportedInnerBackgroundAt hG Ω U V₀ D F₀ r δ βb B₆ B₆' →
    (∀ B : Rows[S], ‖B‖ < r → (∀ c, B c ∈ G.lie) →
      let BInt := B - retainedSupportExteriorData W Ω B
      let H := retainedSupportedComparisonSolution hG Ω U V₀ D F₀ BInt
      let Z := AverageHolo.moveC U (aC S • H)
      let Q := Z.gauge (principalAdmissibleTransformation S .mean U Z)
      (∀ i x, H i x ∈ G.lie) ∧
      (∀ c ∈ retainedLayerBonds S (S.ef '' W), layerData S Q c = retainedBackgroundMovedData V₀ BInt c) ∧
      CriticalField S hG Q ∧ SupportedRegularField S hG W (restrictSupport S W (C B)) aV0) →
    (∀ (V : LBond S → Matˣ) (Q : SupportedConfig S W N), Q ∈ SupportedDataFibre S W V →
      SupportedRegularField S hG W Q aV0 → SupportedCriticalField S hG W Q → SupportedMinimalField S hG W aV0 V Q) →
    RetainedSupportMovedMinimiserAt hG W Ω hΩ U V₀ D F₀ r aV0 (B₆ + 50) := by
  obtain ⟨cGauge,cLayer,hg,hl,hMove⟩ := retained_support_moved_minimiser_of_inner_orbit hG hGc L hL
  refine ⟨cGauge,cLayer,hg,hl,?_⟩
  intro S hSL hSize hRM W hW Ω hΩ hΩW U₀ V₀ α aV0 r δ βb B₆ B₆'
    hα hαG hαL hReg hr hB₆ hSmall D F₀ U A C hData hInner hReal hMin
  exact hMove S hSL hSize hRM W hW Ω hΩ hΩW U₀ V₀ α aV0 r δ βb B₆ B₆'
    hα hαG hαL hReg hr hB₆ hSmall D F₀ hData hInner hReal
    (fun B _ _ Q => hMin (retainedBackgroundMovedData V₀ B) Q)

end

end CoreLean.RetainedVariational
