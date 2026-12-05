import CoreLean.RetainedContinuationIndependence
import CoreLean.RetainedBackgroundFieldStatement

/-! The explicit scale-zero part of a move on a support. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators WalkLocal RetainedGauge
  PairConcrete BlockFormDirichlet LayerBump RelativeAverage SFBounds LatticePaths SupportCont ConcretePairing
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "TorS" => Tor (ellT S.L S.mT)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Rows" => LBond S → Mat
local notation "logUnit" => (fun W : Matˣ => LogM (W : Mat))

/-- The change in the prescribed data on the fine part of the support
outside its inner domain. -/
def retainedSupportExteriorData (W : Set Fine) (Ω : Set TorS) (B : Rows) : Rows := by
  classical
  exact fun c => if c ∈ retainedLayerBonds S (S.ef '' W) \ retainedLayerBonds S Ω then B c else 0

private theorem support_exterior_off_active (Ω : Set TorS) (hΩ : S.IsWide Ω)
    (i : Fin 4) (x : Fine) (hx : x ∉ bondsOf (S.ef ⁻¹' Ω) i) : (i, x) ∉ supportInteriorBonds S :=
  retained_nested_outside_scale_zero Ω (retained_landau_wide_domain_conditions Ω hΩ).1 i x hx

/-- Two configurations in the same supported data fibre agree on every
exterior bond of a wide inner domain. -/
theorem retained_support_fibre_exterior_agrees [NeZero N] (W : Set Fine) (Ω : Set TorS) (hΩ : S.IsWide Ω)
    (V₀ : LBond S → Matˣ) (U U' : SupportedConfig S W N)
    (hU : U ∈ SupportedDataFibre S W V₀) (hU' : U' ∈ SupportedDataFibre S W V₀) :
    ∀ i x, x ∉ bondsOf (S.ef ⁻¹' Ω) i → supportedConfigValue S W U i x = supportedConfigValue S W U' i x := by
  classical
  intro i x hx
  by_cases hw : (i, x) ∈ supportBondSet S W
  · have ho := support_exterior_off_active Ω hΩ i x hx
    let c := supportZeroBond S i x ho
    have hi : initialFine S c = x := crd_zero_emb S x
    have hd : c.val.2.2 = i := rfl
    have hc : c ∈ retainedLayerBonds S (S.ef '' W) := (support_zero_row_retained S c rfl).mpr (by
      change (c.val.2.2, initialFine S c) ∈ supportBondSet S W
      simpa only [hi, hd] using hw)
    exact (support_layerData_exterior S (supportedConfigValue S W U) i x ho).symm.trans
      ((hU c hc).trans ((hU' c hc).symm.trans (support_layerData_exterior S (supportedConfigValue S W U') i x ho)))
  · simp only [supportedConfigValue, dite_eq_right hw]

/-- The exterior part of the move in fine-spacing units. -/
def retainedSupportExteriorForm (W : Set Fine) (Ω : Set TorS) (hΩ : S.IsWide Ω) (B : Rows) : Forms := by
  classical
  exact fun i x =>
    if hx : x ∈ bondsOf W i ∧ x ∉ bondsOf (S.ef ⁻¹' Ω) i then
      (aC S)⁻¹ • B (supportZeroBond S i x (support_exterior_off_active Ω hΩ i x hx.2))
    else 0

/-- The exterior form at a fine site reads only data starting at that site. -/
theorem retained_support_exterior_form_local (W : Set Fine) (Ω : Set TorS) (hΩ : S.IsWide Ω)
    (B B' : Rows) (i : Fin 4) (x : Fine) (h : ∀ c, initialFine S c = x → B c = B' c) :
    retainedSupportExteriorForm W Ω hΩ B i x = retainedSupportExteriorForm W Ω hΩ B' i x := by
  classical
  simp only [retainedSupportExteriorForm]
  split_ifs with hx
  · let c := supportZeroBond S i x (support_exterior_off_active Ω hΩ i x hx.2)
    change (aC S)⁻¹ • B c = (aC S)⁻¹ • B' c
    rw [h c (crd_zero_emb S x)]
  · rfl

/-- The explicit exterior move preserves every link of the inner domain. -/
theorem retained_support_exterior_move_on_inner (W : Set Fine) (Ω : Set TorS) (hΩ : S.IsWide Ω)
    (U : Cfg) (B : Rows) (i : Fin 4) (x : Fine) (hx : x ∈ bondsOf (S.ef ⁻¹' Ω) i) :
    AverageHolo.moveC U (aC S • retainedSupportExteriorForm W Ω hΩ B) i x = U i x := by
  classical
  simp [AverageHolo.moveC, retainedSupportExteriorForm, hx]

/-- The explicit exterior fluctuation is holomorphic in the layer data. -/
theorem retained_support_exterior_form_analytic (W : Set Fine) (Ω : Set TorS) (hΩ : S.IsWide Ω) (B : Rows) :
    AnalyticAt ℂ (retainedSupportExteriorForm W Ω hΩ) B := by
  classical
  refine analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun x => ?_
  simp only [retainedSupportExteriorForm]
  split_ifs with hx
  · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond S => Mat)
      (supportZeroBond S i x (support_exterior_off_active Ω hΩ i x hx.2))).analyticAt B).fun_const_smul
  · exact analyticAt_const

/-- After multiplication by the fine spacing, the explicit exterior form
has the same supremum bound as the prescribed data. -/
theorem retained_support_exterior_form_size (W : Set Fine) (Ω : Set TorS) (hΩ : S.IsWide Ω) (B : Rows) :
    ‖aC S • retainedSupportExteriorForm W Ω hΩ B‖ ≤ ‖B‖ := by
  classical
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg B)).2 fun i =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg B)).2 fun x => ?_
  simp only [Pi.smul_apply, retainedSupportExteriorForm]
  split_ifs with hx
  · rw [smul_smul, mul_inv_cancel₀ (aC_ne S), one_smul]
    exact norm_le_pi_norm B _
  · simp only [smul_zero, norm_zero, norm_nonneg]

/-- Exterior data in the Lie algebra give an exterior form in the same algebra. -/
theorem retained_support_exterior_form_lie (G : GaugeGroup N) (hG : G.LieInput)
    (W : Set Fine) (Ω : Set TorS) (hΩ : S.IsWide Ω) (B : Rows) :
    ((∀ c, B c ∈ G.lieC) → ∀ i x, retainedSupportExteriorForm W Ω hΩ B i x ∈ G.lieC) ∧
    ((∀ c, B c ∈ G.lie) → ∀ i x, retainedSupportExteriorForm W Ω hΩ B i x ∈ G.lie) := by
  classical
  constructor
  · intro hB i x
    unfold retainedSupportExteriorForm
    split_ifs
    · exact (G.lieCSubmodule hG).smul_mem _ (hB _)
    · exact (G.lieCSubmodule hG).zero_mem
  · intro hB i x
    unfold retainedSupportExteriorForm
    split_ifs with hx
    · simpa only [aC, Complex.ofReal_inv] using
        G.smul_mem_lie (hB (supportZeroBond S i x (support_exterior_off_active Ω hΩ i x hx.2))) (a0 S)⁻¹
    · exact G.zero_mem_lie

private theorem support_exterior_zero_row_inner (Ω : Set TorS) (c : LBond S) (hc : c.scale = 0) :
    c ∈ retainedLayerBonds S Ω ↔ initialFine S c ∈ bondsOf (S.ef ⁻¹' Ω) c.val.2.2 := by
  have hStart := ef_initialFine S c
  have hEnd := ef_add_unit S (initialFine S c) c.val.2.2
  rw [hStart] at hEnd
  change (c.val.2.1 ∈ Ω ∧ S.bend c.scale c.val.2.1 c.val.2.2 ∈ Ω) ↔
    (S.ef (initialFine S c) ∈ Ω ∧ S.ef (initialFine S c + unit _ c.val.2.2) ∈ Ω)
  rw [hStart, hEnd, hc]

private theorem support_exterior_zero_row_eq (c : LBond S) (hc : c.scale = 0)
    (hOff : (c.val.2.2, initialFine S c) ∉ supportInteriorBonds S) :
    supportZeroBond S c.val.2.2 (initialFine S c) hOff = c := by
  apply Subtype.ext
  exact Prod.ext hc.symm (Prod.ext (ef_initialFine S c) rfl)

/-- Extend a supported configuration by its prescribed exterior scale-zero data. -/
def retainedSupportFibreExtension (W : Set Fine) (hW : SupportCollar S W)
    (V : LBond S → Matˣ) (U : SupportedConfig S W N) : Cfg := by
  classical
  exact fun i x => if hb : (i, x) ∈ supportBondSet S W then U ⟨(i, x), hb⟩
    else V (supportZeroBond S i x (fun hc => hb (support_active_subset S hW hc)))

theorem retained_support_fibre_extension_restrict (W : Set Fine) (hW : SupportCollar S W)
    (V : LBond S → Matˣ) (U : SupportedConfig S W N) :
    restrictSupport S W (retainedSupportFibreExtension W hW V U) = U := by
  classical
  funext b
  simp only [restrictSupport, retainedSupportFibreExtension, dite_eq_left b.property]

/-- The extension is group valued when the supported links and exterior data are. -/
theorem retained_support_fibre_extension_group (G : GaugeGroup N) (W : Set Fine) (hW : SupportCollar S W)
    (V : LBond S → Matˣ) (U : SupportedConfig S W N) (hV : ∀ c, V c ∈ G.carrier)
    (hU : ∀ b, U b ∈ G.carrier) : LatticeKappa.IsGField G (retainedSupportFibreExtension W hW V U) := by
  classical
  intro i x
  unfold retainedSupportFibreExtension
  split_ifs
  · exact hU _
  · exact hV _

/-- The exterior data attachment retains the full data fibre needed by
the comparison between adjacent truncations. -/
theorem retained_support_fibre_extension_layerData [NeZero N] (W : Set Fine) (hW : SupportCollar S W)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (V : LBond S → Matˣ) (U : SupportedConfig S W N)
    (hU : U ∈ SupportedDataFibre S W V) : layerData S (retainedSupportFibreExtension W hW V U) = V := by
  classical
  let F := retainedSupportFibreExtension W hW V U
  funext c
  by_cases hc : c ∈ retainedLayerBonds S (S.ef '' W)
  · have hRead := supportSetting_restricted_data S W hW hRM F c hc
    rw [retained_support_fibre_extension_restrict W hW V U] at hRead
    exact hRead.symm.trans (hU c hc)
  · have hz : c.scale = 0 := by
      by_contra hp
      exact hc (support_positive_row S hW hRM c (Nat.pos_of_ne_zero hp))
    have hOff : (c.val.2.2, initialFine S c) ∉ supportBondSet S W :=
      fun hb => hc ((support_zero_row_retained S c hz).mpr hb)
    rw [support_layerData_zero S F c hz]
    simp only [F, retainedSupportFibreExtension, dite_eq_right hOff, support_exterior_zero_row_eq c hz]

/-- Data supported on the inner rows require no exterior fluctuation. -/
theorem retained_support_exterior_form_zero_of (W : Set Fine) (Ω : Set TorS) (hΩ : S.IsWide Ω) (B : Rows)
    (hB : ∀ c ∈ retainedLayerBonds S (S.ef '' W) \ retainedLayerBonds S Ω, B c = 0) :
    retainedSupportExteriorForm W Ω hΩ B = 0 := by
  classical
  funext i x
  simp only [retainedSupportExteriorForm, Pi.zero_apply]
  split_ifs with hx
  · let c := supportZeroBond S i x (support_exterior_off_active Ω hΩ i x hx.2)
    have hStart : initialFine S c = x := crd_zero_emb S x
    have hDir : c.val.2.2 = i := rfl
    have hZero : c.scale = 0 := rfl
    have hcW : c ∈ retainedLayerBonds S (S.ef '' W) := (support_zero_row_retained S c hZero).mpr (by
      change initialFine S c ∈ bondsOf W c.val.2.2
      rw [hStart, hDir]
      exact hx.1)
    have hcΩ : c ∉ retainedLayerBonds S Ω := by
      intro hc
      have he := (support_exterior_zero_row_inner Ω c hZero).mp hc
      exact hx.2 (by simpa only [hStart, hDir] using he)
    change (aC S)⁻¹ • B c = 0
    rw [hB c ⟨hcW, hcΩ⟩, smul_zero]
  · rfl

/-- Before the interior solve, the moved field has exactly the exterior
part of the prescribed data change. -/
theorem retained_support_exterior_move_data [NeZero N] (W : Set Fine) (Ω : Set TorS) (hΩ : S.IsWide Ω)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (U : Cfg) (B : Rows) (c : LBond S)
    (hc : c ∈ retainedLayerBonds S (S.ef '' W)) :
    layerData S (AverageHolo.moveC U (aC S • retainedSupportExteriorForm W Ω hΩ B)) c =
      retainedBackgroundMovedData (layerData S U) (retainedSupportExteriorData W Ω B) c := by
  classical
  let A := retainedSupportExteriorForm W Ω hΩ B
  let Z := AverageHolo.moveC U (aC S • A)
  change layerData S Z c = _
  by_cases hScale : c.scale = 0
  · let i := c.val.2.2
    let x := initialFine S c
    have hx : x ∈ bondsOf W i := (support_zero_row_retained S c hScale).mp hc
    have hInner := support_exterior_zero_row_inner Ω c hScale
    rw [support_layerData_zero S Z c hScale, retainedBackgroundMovedData, support_layerData_zero S U c hScale]
    change expU (Complex.I • (aC S • A i x)) * U i x =
      expU (Complex.I • retainedSupportExteriorData W Ω B c) * U i x
    by_cases h : x ∈ bondsOf (S.ef ⁻¹' Ω) i
    · have hRow : c ∉ retainedLayerBonds S (S.ef '' W) \ retainedLayerBonds S Ω := fun hn => hn.2 (hInner.mpr h)
      have hOff : ¬(x ∈ bondsOf W i ∧ x ∉ bondsOf (S.ef ⁻¹' Ω) i) := fun hn => hn.2 h
      have hForm : A i x = 0 := by
        simp only [A, retainedSupportExteriorForm, dif_neg hOff]
      rw [hForm, smul_zero, retainedSupportExteriorData, if_neg hRow]
    · have hRow : c ∈ retainedLayerBonds S (S.ef '' W) \ retainedLayerBonds S Ω :=
        ⟨hc, fun hc' => h (hInner.mp hc')⟩
      have hForm : aC S • A i x = B c := by
        have hBoth : x ∈ bondsOf W i ∧ x ∉ bondsOf (S.ef ⁻¹' Ω) i := ⟨hx, h⟩
        simp only [A, retainedSupportExteriorForm, dif_pos hBoth, smul_smul, mul_inv_cancel₀ (aC_ne S), one_smul]
        rw [support_exterior_zero_row_eq c hScale]
      rw [hForm, retainedSupportExteriorData, if_pos hRow]
  · have hMargin (y : TorS) (hy : y ∈ S.Ω 1) (x : TorS) (hx : dist x y ≤ 2 * sp S.L S.k 1) : x ∈ Ω :=
      retained_nested_wide_margin Ω hΩ y hy x hx
    have hInnerCollar : SupportCollar S (S.ef ⁻¹' Ω) := fun x y hy hx => hMargin y hy _ hx
    have hRetained := support_positive_row S hInnerCollar hRM c (Nat.pos_of_ne_zero hScale)
    have hLinks : ∀ i x, x ∈ bondsOf (S.ef ⁻¹' Ω) i → Z i x = U i x :=
      retained_support_exterior_move_on_inner W Ω hΩ U B
    have hRead := support_layerData_local S hInnerCollar hRM Z U hLinks c hRetained
    have hRow : c ∉ retainedLayerBonds S (S.ef '' W) \ retainedLayerBonds S Ω := by
      intro hn
      exact hn.2 ⟨Set.image_preimage_subset _ _ hRetained.1, Set.image_preimage_subset _ _ hRetained.2⟩
    rw [hRead, retainedBackgroundMovedData, retainedSupportExteriorData, if_neg hRow]
    simp

/-- The exterior change in the actual current, after compression to the
inner domain, is supported on the boundary stencils. -/
theorem retained_support_exterior_current_boundary [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (W : Set Fine) (Ω : Set TorS) (hΩ : S.IsWide Ω) (U : Cfg) (B : Rows) :
    let Z := AverageHolo.moveC U (aC S • retainedSupportExteriorForm W Ω hΩ B)
    RetainedContinuationBoundarySupport Ω
      (piF1 hG (S.ef ⁻¹' Ω) (current (aC S) hG Z - current (aC S) hG U)) := by
  intro Z i x hOff
  let D := S.ef ⁻¹' Ω
  change (bondsOf D i).indicator (fun y => piProj hG (current (aC S) hG Z i y - current (aC S) hG U i y)) x = 0
  by_cases hx : x ∈ bondsOf D i
  · have hPlaq (κ : Fin 4) (hκ : κ ≠ i) (z : Fine) (hz : (i, x) ∈ supportPlaquetteLinks S κ i z) :
        PlaqIn D κ i z := by
      by_contra hP
      exact hOff ⟨hx, κ, i, hκ, z, hz, hP⟩
    have hStar : Six (PlaqIn D) i x := by
      intro κ hκ
      refine ⟨hPlaq κ hκ x ?_, hPlaq κ hκ (x - unit _ κ) ?_⟩
      · simp [supportPlaquetteLinks]
      · simp [supportPlaquetteLinks]
    have hInside := (supportCurrentLinks_inside S D i x).mpr hStar
    have hEq := support_current_local S hG Z U i x
      (fun b hb => retained_support_exterior_move_on_inner W Ω hΩ U B b.1 b.2 (hInside hb))
    rw [Set.indicator_of_mem hx, hEq, sub_self]
    exact piProj_self hG (GaugeGroup.lieCSubmodule hG).zero_mem
  · exact Set.indicator_of_notMem hx _

/-- The projected inner source ignores exactly the current change caused
by the exterior move. -/
theorem retained_support_exterior_projected_current_eq [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (W : Set Fine) (Ω : Set TorS) (hΩ : S.IsWide Ω) (U : Cfg) (B : Rows)
    (V : Cfg) (J : Forms) (hData : RetainedNestedDirichletPairData hG Ω V J) :
    let Z := AverageHolo.moveC U (aC S • retainedSupportExteriorForm W Ω hΩ B)
    retainedSecondProjectedGreen hG Ω V J (current (aC S) hG Z) =
      retainedSecondProjectedGreen hG Ω V J (current (aC S) hG U) := by
  intro Z
  have hEq := retained_continuation_boundary_source_zero hG Ω hΩ V J
    (current (aC S) hG Z - current (aC S) hG U) hData (retained_support_exterior_current_boundary hG W Ω hΩ U B)
  rwa [map_sub, sub_eq_zero] at hEq

/-- The exterior move leaves the linearised averaging constraint unchanged.
The zero-scale rows are identities, and the other rows lie in the inner domain. -/
theorem retained_support_exterior_Qseq [NeZero N] (W : Set Fine) (Ω : Set TorS) (hΩ : S.IsWide Ω)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (U : Cfg) (B : Rows) (A : Forms) :
    let Z := AverageHolo.moveC U (aC S • retainedSupportExteriorForm W Ω hΩ B)
    Qseq S (fun _ => True) logUnit Z A = Qseq S (fun _ => True) logUnit U A := by
  intro Z
  have hCollar : SupportCollar S (S.ef ⁻¹' Ω) :=
    fun x y hy hx => retained_nested_wide_margin Ω hΩ y hy (S.ef x) hx
  funext c
  by_cases hc : c.scale = 0
  · rw [Qseq_scale_zero S _ _ Z A c hc, Qseq_scale_zero S _ _ U A c hc]
  · exact support_Qseq_local S hCollar hRM Z U
      (retained_support_exterior_move_on_inner W Ω hΩ U B) A c
      (support_positive_row S hCollar hRM c (Nat.pos_of_ne_zero hc))

/-- The exterior move preserves the physical stationarity condition because
no permissible test form has a component on a changed current stencil. -/
theorem retained_support_exterior_critical [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (W : Set Fine) (Ω : Set TorS) (hΩ : S.IsWide Ω) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (U : Cfg) (B : Rows) (hCrit : CriticalField S hG U) :
    CriticalField S hG (AverageHolo.moveC U (aC S • retainedSupportExteriorForm W Ω hΩ B)) := by
  let Z := AverageHolo.moveC U (aC S • retainedSupportExteriorForm W Ω hΩ B)
  change CriticalField S hG Z
  intro A hA hQ
  rw [retained_support_exterior_Qseq W Ω hΩ hRM U B A] at hQ
  have hCollar : SupportCollar S (S.ef ⁻¹' Ω) :=
    fun x y hy hx => retained_nested_wide_margin Ω hΩ y hy (S.ef x) hx
  have hPair : pairForm1 (aC S) A (current (aC S) hG Z) = pairForm1 (aC S) A (current (aC S) hG U) := by
    rw [pairForm1_apply', pairForm1_apply']
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [wpair_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : (i, x) ∈ supportInteriorBonds S
    · have hLinks := (supportCurrentLinks_inside S _ i x).mpr (support_active_current_inside S hCollar i x h)
      rw [support_current_local S hG Z U i x fun b hb =>
        retained_support_exterior_move_on_inner W Ω hΩ U B b.1 b.2 (hLinks hb)]
    · have hZero : A i x = 0 := by rw [← support_Qseq_exterior S U A i x h, hQ]; rfl
      rw [hZero]
      simp
  exact hPair.trans (hCrit A hA hQ)

/-- The disjoint interior and exterior fluctuations multiply in either
order on each bond. -/
theorem retained_support_exterior_move_split (W : Set Fine) (Ω : Set TorS) (hΩ : S.IsWide Ω)
    (U : Cfg) (B : Rows) (H : Forms) (hH : ∀ i x, x ∉ bondsOf (S.ef ⁻¹' Ω) i → H i x = 0) :
    let A := retainedSupportExteriorForm W Ω hΩ B
    AverageHolo.moveC U (aC S • (H + A)) =
      AverageHolo.moveC (AverageHolo.moveC U (aC S • A)) (aC S • H) := by
  classical
  intro A
  funext i x
  by_cases h : x ∈ bondsOf (S.ef ⁻¹' Ω) i
  · simp [AverageHolo.moveC, A, retainedSupportExteriorForm, h]
  · simp [AverageHolo.moveC, hH i x h]

end

end CoreLean.RetainedVariational
