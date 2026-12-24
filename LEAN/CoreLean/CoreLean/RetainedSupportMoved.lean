module

public import CoreLean.RetainedComparison
public import CoreLean.RetainedSupportMovedAssembly
public import CoreLean.RetainedSupportExteriorConstraint
public import CoreLean.RetainedSupportExteriorBounds
public import CoreLean.RetainedBackgroundHolomorphicIdentity

@[expose] public section

/-! The moved fluctuation built from the physical inner fixed point and the exterior data. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators WalkLocal RetainedGauge
  PairConcrete BlockFormDirichlet LayerBump RelativeAverage LatticeKappa SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "TorS" => Tor (ellT S.L S.mT)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Rows" => LBond S → Mat

omit [NeZero N] in
private theorem support_exterior_data_analytic (W : Set Fine) (Ω : Set TorS) (B : Rows) :
    AnalyticAt ℂ (retainedSupportExteriorData W Ω) B := by
  classical
  refine analyticAt_pi_iff.2 fun c => ?_
  simp only [retainedSupportExteriorData]
  split_ifs
  · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond S => Mat) c).analyticAt B
  · exact analyticAt_const

omit [NeZero N] in
private theorem support_exterior_data_zero_of (W : Set Fine) (Ω : Set TorS) (B : Rows)
    (hB : ∀ c ∈ retainedLayerBonds S (S.ef '' W) \ retainedLayerBonds S Ω, B c = 0) :
    retainedSupportExteriorData W Ω B = 0 := by
  classical
  funext c
  simp only [retainedSupportExteriorData, Pi.zero_apply]
  split_ifs with h
  · exact hB _ h
  · rfl

omit [NeZero N] in
/-- Removing the exterior rows cannot increase the norm of the prescribed change. -/
theorem retained_support_inner_data_norm (W : Set Fine) (Ω : Set TorS) (B : Rows) :
    ‖B - retainedSupportExteriorData W Ω B‖ ≤ ‖B‖ := by
  classical
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg B)).2 fun c => ?_
  simp only [Pi.sub_apply, retainedSupportExteriorData]
  split_ifs
  · simpa only [sub_self, norm_zero] using norm_nonneg B
  · simpa only [sub_zero] using norm_le_pi_norm B c

/-- The actual inner fluctuation together with the explicit exterior move. -/
def retainedSupportMovedForm (hG : G.LieInput) (W : Set Fine) (Ω : Set TorS) (hΩ : S.IsWide Ω)
    (U : Cfg) (V₀ : LBond S → Matˣ) (D : Forms → retainedLayerBonds S Ω → Mat)
    (F₀ : lieForms (n := SequenceAverages.N0 S) hG → Forms) (B : Rows) : Forms :=
  retainedSupportedComparisonSolution hG Ω U V₀ D F₀ (B - retainedSupportExteriorData W Ω B) +
    retainedSupportExteriorForm W Ω hΩ B

/-- The combined field is holomorphic wherever the physical inner
solution is holomorphic at the prescribed interior data. -/
theorem retained_support_moved_form_analytic (hG : G.LieInput) (W : Set Fine) (Ω : Set TorS) (hΩ : S.IsWide Ω)
    (U : Cfg) (V₀ : LBond S → Matˣ) (D : Forms → retainedLayerBonds S Ω → Mat)
    (F₀ : lieForms (n := SequenceAverages.N0 S) hG → Forms) (B : Rows)
    (hφ : AnalyticAt ℂ (retainedSupportedComparisonSolution hG Ω U V₀ D F₀)
      (B - retainedSupportExteriorData W Ω B)) :
    AnalyticAt ℂ (retainedSupportMovedForm hG W Ω hΩ U V₀ D F₀) B := by
  have hInner : AnalyticAt ℂ (fun B => B - retainedSupportExteriorData W Ω B) B :=
    analyticAt_id.sub (support_exterior_data_analytic W Ω B)
  exact (hφ.comp_of_eq hInner rfl).add (retained_support_exterior_form_analytic W Ω hΩ B)

/-- The complete form has zero value at the zero move. -/
theorem retained_support_moved_form_zero (hG : G.LieInput) (W : Set Fine) (Ω : Set TorS) (hΩ : S.IsWide Ω)
    (U : Cfg) (V₀ : LBond S → Matˣ) (D : Forms → retainedLayerBonds S Ω → Mat)
    (F₀ : lieForms (n := SequenceAverages.N0 S) hG → Forms)
    (hZero : retainedSupportedComparisonSolution hG Ω U V₀ D F₀ 0 = 0) :
    retainedSupportMovedForm hG W Ω hΩ U V₀ D F₀ 0 = 0 := by
  classical
  have hData : retainedSupportExteriorData W Ω (0 : Rows) = 0 := by
    funext c; simp [retainedSupportExteriorData]
  have hForm : retainedSupportExteriorForm W Ω hΩ (0 : Rows) = 0 := by
    funext i x; simp [retainedSupportExteriorForm]
  simp only [retainedSupportMovedForm, hData, sub_zero, hZero, hForm, add_zero]

/-- On data supported in the inner domain, the full fluctuation reduces
to the actual inner fixed-point solution. -/
theorem retained_support_moved_form_of_inner_data (hG : G.LieInput) (W : Set Fine) (Ω : Set TorS)
    (hΩ : S.IsWide Ω) (U : Cfg) (V₀ : LBond S → Matˣ) (D : Forms → retainedLayerBonds S Ω → Mat)
    (F₀ : lieForms (n := SequenceAverages.N0 S) hG → Forms) (B : Rows)
    (hB : ∀ c ∈ retainedLayerBonds S (S.ef '' W) \ retainedLayerBonds S Ω, B c = 0) :
    retainedSupportMovedForm hG W Ω hΩ U V₀ D F₀ B = retainedSupportedComparisonSolution hG Ω U V₀ D F₀ B := by
  rw [retainedSupportMovedForm, support_exterior_data_zero_of W Ω B hB,
    retained_support_exterior_form_zero_of W Ω hΩ B hB, sub_zero, add_zero]

/-- A Dirichlet domain containing the support has no exterior rows. -/
theorem retained_support_moved_form_full_domain (hG : G.LieInput) (W : Set Fine) (Ω : Set TorS)
    (hΩ : S.IsWide Ω) (hW : S.ef '' W ⊆ Ω) (U : Cfg) (V₀ : LBond S → Matˣ)
    (D : Forms → retainedLayerBonds S Ω → Mat) (F₀ : lieForms (n := SequenceAverages.N0 S) hG → Forms) :
    retainedSupportMovedForm hG W Ω hΩ U V₀ D F₀ = retainedSupportedComparisonSolution hG Ω U V₀ D F₀ := by
  funext B
  refine retained_support_moved_form_of_inner_data hG W Ω hΩ U V₀ D F₀ B fun c hc => ?_
  exact (hc.2 ⟨hW hc.1.1,hW hc.1.2⟩).elim

private def supportMovedNorm (U : Cfg) (A : Forms) : ℝ :=
  let n₃ : Forms → ℝ := landauValueNorm (S := S) (fun _ => 1) (-3)
  landauFieldNorm U (fun _ => 1) A + n₃ (Ds2 (aC S) U (D1 (aC S) U A)) + n₃ (fun i => Lap (aC S) U (A i))

private theorem support_moved_norm_add_exterior (W : Set Fine) (Ω : Set TorS)
    (hΩ : S.IsWide Ω) (U : Cfg) (hU : IsGField G U) (B : Rows) (H : Forms) :
    supportMovedNorm U (H + retainedSupportExteriorForm W Ω hΩ B) ≤ supportMovedNorm U H + 50 * ‖B‖ := by
  let E := retainedSupportExteriorForm W Ω hΩ B
  let n₃ : Forms → ℝ := landauValueNorm (S := S) (fun _ => 1) (-3)
  have hD1 : D1 (aC S) U (H + E) = D1 (aC S) U H + D1 (aC S) U E := by
    simpa only [one_smul] using D1_add_smul (aC S) U H E (1 : ℂ)
  have hD2 : Ds2 (aC S) U (D1 (aC S) U (H + E)) =
      Ds2 (aC S) U (D1 (aC S) U H) + Ds2 (aC S) U (D1 (aC S) U E) := by
    rw [hD1]
    simpa only [one_smul] using Ds2_add_smul (aC S) U (D1 (aC S) U H) (D1 (aC S) U E) (1 : ℂ)
  have hLap : (fun i => Lap (aC S) U ((H + E) i)) =
      (fun i => Lap (aC S) U (H i)) + (fun i => Lap (aC S) U (E i)) := by
    funext i
    exact (Ds1L (aC S) U ∘ₗ D0L (aC S) U).map_add (H i) (E i)
  have hField : landauFieldNorm U (fun _ => 1) (H + E) ≤ landauFieldNorm U (fun _ => 1) H + 2 * ‖B‖ := by
    refine (landauFieldNorm_add_le U (fun _ => 1) (fun _ => zero_le_one) H E).trans ?_
    exact add_le_add le_rfl (retained_support_exterior_first_bounds W Ω hΩ U hU B)
  obtain ⟨hExtD2, hExtLap⟩ := retained_support_exterior_second_bounds W Ω hΩ U hU B
  have hSecond : n₃ (Ds2 (aC S) U (D1 (aC S) U (H + E))) ≤ n₃ (Ds2 (aC S) U (D1 (aC S) U H)) + 32 * ‖B‖ := by
    rw [hD2]
    refine (landauValueNorm_add_le (N := N) (S := S) (ι := Fin 4) (fun _ => 1) (fun _ => zero_le_one) (-3)
      (Ds2 (aC S) U (D1 (aC S) U H)) (Ds2 (aC S) U (D1 (aC S) U E))).trans ?_
    exact add_le_add le_rfl hExtD2
  have hLaplacian : n₃ (fun i => Lap (aC S) U ((H + E) i)) ≤ n₃ (fun i => Lap (aC S) U (H i)) + 16 * ‖B‖ := by
    rw [hLap]
    refine (landauValueNorm_add_le (N := N) (S := S) (ι := Fin 4) (fun _ => 1) (fun _ => zero_le_one) (-3)
      (fun i => Lap (aC S) U (H i)) (fun i => Lap (aC S) U (E i))).trans ?_
    exact add_le_add le_rfl hExtLap
  change landauFieldNorm U (fun _ => 1) (H + E) + n₃ (Ds2 (aC S) U (D1 (aC S) U (H + E))) +
    n₃ (fun i => Lap (aC S) U ((H + E) i)) ≤
      landauFieldNorm U (fun _ => 1) H + n₃ (Ds2 (aC S) U (D1 (aC S) U H)) +
        n₃ (fun i => Lap (aC S) U (H i)) + 50 * ‖B‖
  linarith only [hField, hSecond, hLaplacian]

/-- The second-difference and first-order bounds for the inner solution
give the same bounds for the joined form with a fixed extra coefficient. -/
theorem retained_support_moved_bounds (hG : G.LieInput) (W : Set Fine) (Ω : Set TorS)
    (hΩ : S.IsWide Ω) (U : Cfg) (hU : IsGField G U) (V₀ : LBond S → Matˣ)
    (D : Forms → retainedLayerBonds S Ω → Mat) (F₀ : lieForms (n := SequenceAverages.N0 S) hG → Forms)
    (B : Rows) (C : ℝ) (hC : 0 ≤ C) :
    let BInt := B - retainedSupportExteriorData W Ω B
    let H := retainedSupportedComparisonSolution hG Ω U V₀ D F₀ BInt
    let A := retainedSupportMovedForm hG W Ω hΩ U V₀ D F₀ B
    let n₃ := landauValueNorm (S := S) (fun _ => 1) (-3)
    landauFieldNorm U (fun _ => 1) H + n₃ (Ds2 (aC S) U (D1 (aC S) U H)) +
      n₃ (fun i => Lap (aC S) U (H i)) ≤ C * ‖BInt‖ →
    landauFieldNorm U (fun _ => 1) A + n₃ (Ds2 (aC S) U (D1 (aC S) U A)) +
      n₃ (fun i => Lap (aC S) U (A i)) ≤ (C + 50) * ‖B‖ := by
  intro BInt H A n₃ hInner
  change supportMovedNorm U H ≤ C * ‖BInt‖ at hInner
  change supportMovedNorm U A ≤ _
  have hSmall : ‖BInt‖ ≤ ‖B‖ := retained_support_inner_data_norm W Ω B
  calc
    _ ≤ supportMovedNorm U H + 50 * ‖B‖ := support_moved_norm_add_exterior W Ω hΩ U hU B H
    _ ≤ C * ‖B‖ + 50 * ‖B‖ := add_le_add (hInner.trans (mul_le_mul_of_nonneg_left hSmall hC)) le_rfl
    _ = _ := by ring

/-- The Landau condition of the interior fixed point is also the Landau
condition of the complete move. -/
theorem retained_support_moved_in_landau (hG : G.LieInput) (W : Set Fine) (Ω : Set TorS)
    (hΩ : S.IsWide Ω) (U : Cfg) (V₀ : LBond S → Matˣ) (D : Forms → retainedLayerBonds S Ω → Mat)
    (F₀ : lieForms (n := SequenceAverages.N0 S) hG → Forms) (B : Rows)
    (hData : RetainedNestedDirichletPairData hG Ω U (current (aC S) hG U))
    (hH : InLandauGauge S hG Ω U
      (retainedSupportedComparisonSolution hG Ω U V₀ D F₀ (B - retainedSupportExteriorData W Ω B))) :
    InLandauGauge S hG Ω U (retainedSupportMovedForm hG W Ω hΩ U V₀ D F₀ B) := by
  have hE := retained_support_exterior_in_landau hG W Ω hΩ U (current (aC S) hG U) B hData
  unfold InLandauGauge at hH hE ⊢
  rw [← Ds1L_apply] at hH hE ⊢
  rw [retainedSupportMovedForm, map_add, map_add, hH, hE, add_zero]

/-- An inner solution with the prescribed interior data yields the
complete moved configuration and transports stationarity to the support. -/
theorem retained_support_moved_from_inner (hG : G.LieInput) (W : Set Fine) (Ω : Set TorS)
    (hΩ : S.IsWide Ω) (hRM : 5 * S.L ≤ S.R * S.L ^ S.mM)
    (U : Cfg) (V₀ : LBond S → Matˣ) (D : Forms → retainedLayerBonds S Ω → Mat)
    (F₀ : lieForms (n := SequenceAverages.N0 S) hG → Forms) (B : Rows) :
    let BInt := B - retainedSupportExteriorData W Ω B
    let H := retainedSupportedComparisonSolution hG Ω U V₀ D F₀ BInt
    let A := retainedSupportMovedForm hG W Ω hΩ U V₀ D F₀ B
    let Z := AverageHolo.moveC U (aC S • H)
    let V := AverageHolo.moveC U (aC S • A)
    let u := principalAdmissibleTransformation S .mean U V
    let w := principalAdmissibleTransformation S .mean U Z
    (∀ i x, x ∉ bondsOf (S.ef ⁻¹' Ω) i → H i x = 0) →
    (∀ c ∈ retainedLayerBonds S (S.ef '' W),
      layerData S (Z.gauge w) c = retainedBackgroundMovedData V₀ BInt c) →
    u = w ∧
    (∀ c ∈ retainedLayerBonds S (S.ef '' W),
      layerData S (V.gauge u) c = retainedBackgroundMovedData V₀ B c) ∧
    (CriticalField S hG (Z.gauge w) → CriticalField S hG (V.gauge u)) := by
  intro BInt H A Z V u w hH hData
  exact ⟨retained_support_moved_gauge_eq W Ω hΩ hRM U B H,
    retained_support_moved_assemble hG W Ω hΩ hRM U V₀ B H hH hData⟩

/-- The combined configuration and a configuration constructed using a
continuation agree on the support once both real branches are the unique
axial representative for the prescribed data. -/
theorem retained_support_moved_continuation_eq (hG : G.LieInput) (hGc : IsClosed G.mats)
    (W : Set Fine) (Ω : Set TorS) (hΩ : S.IsWide Ω) (U : Cfg) (V₀ : LBond S → Matˣ)
    (D : Forms → retainedLayerBonds S Ω → Mat) (F₀ : lieForms (n := SequenceAverages.N0 S) hG → Forms)
    (C : Rows → Cfg) {r α : ℝ} (hr : 0 < r) :
    let V (B : Rows) := AverageHolo.moveC U (aC S • retainedSupportMovedForm hG W Ω hΩ U V₀ D F₀ B)
    let U' (B : Rows) := (V B).gauge (principalAdmissibleTransformation S .mean U (V B))
    (∀ b : supportBondSet S W, ∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lieC) →
      AnalyticAt ℂ (fun B => (U' B b.val.1 b.val.2 : Mat)) B) →
    (∀ b : supportBondSet S W, ∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lieC) →
      AnalyticAt ℂ (fun B => (C B b.val.1 b.val.2 : Mat)) B) →
    (∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lie) →
      let F := retainedBackgroundMovedData V₀ B
      SupportedMinimalField S hG W α F (restrictSupport S W (U' B)) ∧ InAxialGauge S .mean U (U' B) ∧
      SupportedMinimalField S hG W α F (restrictSupport S W (C B)) ∧ InAxialGauge S .mean U (C B)) →
    (∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lie) → ∀ U₁ U₂ : Cfg,
      let F := retainedBackgroundMovedData V₀ B
      SupportedMinimalField S hG W α F (restrictSupport S W U₁) → InAxialGauge S .mean U U₁ →
      SupportedMinimalField S hG W α F (restrictSupport S W U₂) → InAxialGauge S .mean U U₂ →
      restrictSupport S W U₁ = restrictSupport S W U₂) →
    ∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lieC) →
      restrictSupport S W (U' B) = restrictSupport S W (C B) := by
  intro V U' hU' hC hReal hUnique B hB hLie
  funext b
  apply Units.ext
  apply retained_background_extend_real_lie_identity hG hGc hr
    (fun B => (U' B b.val.1 b.val.2 : Mat)) (fun B => (C B b.val.1 b.val.2 : Mat)) (hU' b) (hC b) _ B hB hLie
  intro D hD hRealD
  obtain ⟨hMin, hAx, hMin', hAx'⟩ := hReal D hD hRealD
  exact congrArg (fun u : Matˣ => (u : Mat))
    (congrFun (hUnique D hD hRealD (U' D) (C D) hMin hAx hMin' hAx') b)

end

end CoreLean.RetainedVariational
