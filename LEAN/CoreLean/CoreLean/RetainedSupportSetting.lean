module

public import CoreLean.RetainedSupportStencils

@[expose] public section

/-! The physical action, fibre and regularity as an instance of support restriction. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths SupportCont
  BlockFormDirichlet LayerBump RetainedGauge WalkLocal SFBounds PairConcrete BlockHolonomies
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable (S : SeqDom) {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Link" => Fin 4 × Fine
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-- The local conditions read by the physical regular class. -/
inductive SupportCondition (S : SeqDom)
  | value (μ : Fin 4) (x : Site (SequenceAverages.N0 S))
  | plaquette (j : ℕ) (μ ν : Fin 4) (x : Site (SequenceAverages.N0 S))
  | current (j : ℕ) (μ : Fin 4) (x : Site (SequenceAverages.N0 S))

def supportConditionLinks : SupportCondition S → Set Link
  | .value μ x => {(μ, x)}
  | .plaquette _ μ ν x => supportPlaquetteLinks S μ ν x
  | .current _ μ x => supportCurrentLinks S μ x

def supportCondition (hG : G.LieInput) (ε : ℝ) (U : Cfg) : SupportCondition S → Prop
  | .value μ x => U μ x ∈ G.carrier
  | .plaquette j μ ν x => j ≤ S.k → PlaqIn (S.toDomSeq.Ω j) μ ν x →
      hs ((plaq U μ ν x : Mat) - 1) ≤ ε * (a0 S / sp S.L S.k j)^2
  | .current j μ x => j ≤ S.k → x ∈ bondsOf (S.toDomSeq.Ω j) μ →
      ‖current (aC S) hG U μ x‖ ≤ ε / (sp S.L S.k j)^3

def supportLocalConditions (W : Set Fine) : Set (SupportCondition S) :=
  {q | match q with
    | .value μ x => x ∈ bondsOf W μ
    | .plaquette _ μ ν x => PlaqIn W μ ν x
    | .current _ μ x => Six (PlaqIn W) μ x}

theorem supportCondition_inside (W : Set Fine) (q : SupportCondition S) :
    q ∈ supportLocalConditions S W ↔ supportConditionLinks S q ⊆ supportBondSet S W := by
  cases q with
  | value μ x =>
    change (μ, x) ∈ supportBondSet S W ↔ ({(μ, x)} : Set Link) ⊆ supportBondSet S W
    exact Set.singleton_subset_iff.symm
  | plaquette j μ ν x => exact (supportPlaquetteLinks_inside S W μ ν x).symm
  | current j μ x => exact (supportCurrentLinks_inside S W μ x).symm

theorem supportCondition_off_active {W : Set Fine} (hW : SupportCollar S W)
    (q : SupportCondition S) (hq : q ∉ supportLocalConditions S W) :
    ∀ b ∈ supportConditionLinks S q, b ∉ supportInteriorBonds S := by
  cases q with
  | value μ x =>
    intro b hb hin
    have he : b = (μ, x) := hb
    subst b
    exact hq (support_active_subset S hW hin)
  | plaquette j μ ν x => exact supportPlaquetteLinks_off_active S hW μ ν x hq
  | current j μ x => exact supportCurrentLinks_off_active S hW μ x hq

theorem supportCondition_local (hG : G.LieInput) (ε : ℝ) (U U' : Cfg)
    (q : SupportCondition S) (h : ∀ b ∈ supportConditionLinks S q, U b.1 b.2 = U' b.1 b.2) :
    supportCondition S hG ε U q ↔ supportCondition S hG ε U' q := by
  cases q with
  | value μ x =>
    change (U μ x ∈ G.carrier) ↔ U' μ x ∈ G.carrier
    rw [h (μ, x) (by simp [supportConditionLinks])]
  | plaquette j μ ν x =>
    simp only [supportCondition]
    rw [support_plaq_local S U U' μ ν x h]
  | current j μ x =>
    simp only [supportCondition]
    rw [support_current_local S hG U U' μ x h]

def supportToConfig (U : Link → GLN) : Cfg := fun μ x => U (μ, x)

private def supportFromConfig (U : Cfg) : Link → GLN := fun b => U b.1 b.2

private theorem supportToConfig_from (U : Cfg) : supportToConfig (N := N) S (supportFromConfig S U) = U := rfl

private theorem supportFromConfig_to (U : Link → GLN) : supportFromConfig S (supportToConfig S U) = U := rfl

/-- The abstract restriction lemma with the physical link and plaquette stencils. -/
def supportSetting (hG : G.LieInput) (W : Set Fine) (hW : SupportCollar S W)
    (V : LBond S → GLN) (ε : ℝ) : Support.Setting Link GLN (SupportCondition S) (Fine × Fin 4 × Fin 4) where
  W := supportBondSet S W
  E₁ := supportInteriorBonds S
  E₁_sub := support_active_subset S hW
  supp := supportConditionLinks S
  cond q U := supportCondition S hG ε (supportToConfig S U) q
  cond_local q U U' h := supportCondition_local S hG ε _ _ q fun b hb => h (b.1, b.2) hb
  ιW := supportLocalConditions S W
  supp_W q hq := (supportCondition_inside S W q).mp hq
  supp_out q hq := supportCondition_off_active S hW q hq
  Cons U := U ∈ SupportedDataFibre S W V
  bp p := supportPlaquetteLinks S p.2.1 p.2.2 p.1
  f p U := if p.2.1 < p.2.2 then (actionTerm (supportToConfig S U) p.2.1 p.2.2 p.1).re else 0
  f_local p U U' h := by
    have he := support_plaq_local S (supportToConfig S U) (supportToConfig S U') p.2.1 p.2.2 p.1
      (fun b hb => h (b.1,b.2) hb)
    simp only [actionTerm, he]
  PW := {p | PlaqIn W p.2.1 p.2.2 p.1}
  bp_out p hp := supportPlaquetteLinks_off_active S hW p.2.1 p.2.2 p.1 hp

private theorem supportSetting_full_regular (hG : G.LieInput) (W : Set Fine)
    (hW : SupportCollar S W) (V : LBond S → GLN) {ε : ℝ} (hε : 0 ≤ ε) (U : Cfg) :
    supportFromConfig S U ∈ (supportSetting S hG W hW V ε).UU ↔
      RegularField S hG U ε := by
  change (∀ q, supportCondition S hG ε U q) ↔ _
  constructor
  · intro h
    refine ⟨fun i x => h (.value i x), fun j hj => ⟨?_, ?_⟩⟩
    · intro μ ν x _ hp
      apply h (.plaquette j μ ν x) hj
      simpa only [PlaqIn, S.mem_toDomSeq_Ω, Set.mem_preimage] using hp
    · intro μ x h₀ h₁
      exact h (.current j μ x) hj ⟨S.mem_toDomSeq_Ω.mpr h₀, S.mem_toDomSeq_Ω.mpr h₁⟩
  · intro h q
    cases q with
    | value i x => exact h.1 i x
    | plaquette j μ ν x =>
      intro hj hp
      by_cases he : μ = ν
      · subst ν
        rw [plaq_self]
        simpa only [Units.val_one, sub_self, hs_zero] using mul_nonneg hε (sq_nonneg _)
      exact (h.2 j hj).1 μ ν x he
        (by simpa only [PlaqIn, S.mem_toDomSeq_Ω, Set.mem_preimage] using hp)
    | current j μ x =>
      intro hj hx
      exact (h.2 j hj).2 μ x (S.mem_toDomSeq_Ω.mp hx.1) (S.mem_toDomSeq_Ω.mp hx.2)

private theorem supportSetting_ext_agrees (hG : G.LieInput) (W : Set Fine)
    (hW : SupportCollar S W) (V : LBond S → GLN) (ε : ℝ) (U₀ : Cfg)
    (U : SupportedConfig S W N) (μ : Fin 4) (x : Fine) (hx : x ∈ bondsOf W μ) :
    supportToConfig S ((supportSetting S hG W hW V ε).ext (supportFromConfig S U₀) U) μ x =
      supportedConfigValue S W U μ x := by
  have hb : (μ, x) ∈ supportBondSet S W := hx
  simp [supportToConfig, Support.Setting.ext, supportSetting, supportedConfigValue, hb]

private theorem supportSetting_supported_regular (hG : G.LieInput) (W : Set Fine)
    (hW : SupportCollar S W) (V : LBond S → GLN) (ε : ℝ) (U₀ : Cfg)
    (U : SupportedConfig S W N) :
    U ∈ (supportSetting S hG W hW V ε).UW (supportFromConfig S U₀) ↔
      SupportedRegularField S hG W U ε := by
  let K := supportSetting S hG W hW V ε
  have hLocal (q : SupportCondition S) (hq : q ∈ supportLocalConditions S W) :
      supportCondition S hG ε (supportToConfig S (K.ext (supportFromConfig S U₀) U)) q ↔
      supportCondition S hG ε (supportedConfigValue S W U) q :=
    supportCondition_local S hG ε _ _ q fun b hb =>
      supportSetting_ext_agrees S hG W hW V ε U₀ U b.1 b.2 ((supportCondition_inside S W q).mp hq hb)
  change (∀ q ∈ supportLocalConditions S W,
    supportCondition S hG ε (supportToConfig S (K.ext (supportFromConfig S U₀) U)) q) ↔ _
  have he : (∀ q ∈ supportLocalConditions S W,
    supportCondition S hG ε (supportToConfig S (K.ext (supportFromConfig S U₀) U)) q) ↔
    (∀ q ∈ supportLocalConditions S W, supportCondition S hG ε (supportedConfigValue S W U) q) :=
    ⟨fun h q hq => (hLocal q hq).mp (h q hq), fun h q hq => (hLocal q hq).mpr (h q hq)⟩
  rw [he]
  constructor
  · intro h
    refine ⟨?_, fun j hj => ⟨?_, ?_⟩⟩
    · rintro ⟨⟨μ, x⟩, hx⟩
      have hz := h (.value μ x) hx
      simpa [supportCondition, supportedConfigValue, hx] using hz
    · intro μ ν x hp
      exact h (.plaquette j μ ν x) ⟨hp.1.1, hp.2.1.1, hp.2.2.1.1, hp.2.2.2.1⟩ hj
        ⟨hp.1.2, hp.2.1.2, hp.2.2.1.2, hp.2.2.2.2⟩
    · intro μ x h₀ h₁ hs
      exact h (.current j μ x) hs hj ⟨h₀.2, h₁.2⟩
  · intro h q hq
    cases q with
    | value μ x =>
      have hx : (μ, x) ∈ supportBondSet S W := hq
      have h' := h.1 ⟨(μ, x), hx⟩
      simpa [supportCondition, supportedConfigValue, hx] using h'
    | plaquette j μ ν x =>
      intro hj hp
      have hw : PlaqIn W μ ν x := hq
      exact (h.2 j hj).1 μ ν x
        ⟨⟨hw.1, hp.1⟩, ⟨hw.2.1, hp.2.1⟩, ⟨hw.2.2.1, hp.2.2.1⟩, ⟨hw.2.2.2, hp.2.2.2⟩⟩
    | current j μ x =>
      intro hj hx
      have hs : Six (PlaqIn W) μ x := hq
      obtain ⟨ν, hν⟩ := exists_ne μ
      exact (h.2 j hj).2 μ x ⟨(hs ν hν).1.1, hx.1⟩ ⟨(hs ν hν).1.2.2.1, hx.2⟩ hs

theorem supportSetting_restricted_data (W : Set Fine) (hW : SupportCollar S W)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (U : Cfg)
    (c : LBond S) (hc : c ∈ retainedLayerBonds S (S.ef '' W)) :
    layerData S (supportedConfigValue S W (restrictSupport S W U)) c = layerData S U c := by
  apply support_layerData_local S hW hRM _ _ ?_ c hc
  intro i x hx
  have hb : (i, x) ∈ supportBondSet S W := hx
  simp [supportedConfigValue, restrictSupport, hb]

private theorem supportSetting_full_fibre (hG : G.LieInput) (W : Set Fine)
    (hW : SupportCollar S W) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (V : LBond S → GLN) (ε : ℝ) (U₀ U : Cfg) (hU₀ : layerData S U₀ = V) :
    supportFromConfig S U ∈ (supportSetting S hG W hW V ε).VV (supportFromConfig S U₀) ↔
      layerData S U = V := by
  change ((∀ b, b ∉ supportInteriorBonds S → U b.1 b.2 = U₀ b.1 b.2) ∧
    restrictSupport S W U ∈ SupportedDataFibre S W V) ↔ _
  constructor
  · rintro ⟨he, hV⟩
    funext c
    by_cases hc : c ∈ retainedLayerBonds S (S.ef '' W)
    · rw [← supportSetting_restricted_data S W hW hRM U c hc]
      exact hV c hc
    · have hz : c.scale = 0 := by
        by_contra hp
        exact hc (support_positive_row S hW hRM c (Nat.pos_of_ne_zero hp))
      rw [support_layerData_zero S U c hz, he (c.val.2.2, initialFine S c) (support_zero_row_bond S c hz),
        ← support_layerData_zero S U₀ c hz, hU₀]
  · intro h
    constructor
    · rintro ⟨i, x⟩ hb
      have h₀ := congrFun h (supportZeroBond S i x hb)
      have h₁ := congrFun hU₀ (supportZeroBond S i x hb)
      rw [support_layerData_exterior S U i x hb] at h₀
      rw [support_layerData_exterior S U₀ i x hb] at h₁
      exact h₀.trans h₁.symm
    · intro c hc
      rw [supportSetting_restricted_data S W hW hRM U c hc, h]

private theorem supportSetting_supported_fibre (hG : G.LieInput) (W : Set Fine)
    (hW : SupportCollar S W) (V : LBond S → GLN) (ε : ℝ) (U₀ : Cfg)
    (U : SupportedConfig S W N) (hU₀ : layerData S U₀ = V) :
    U ∈ (supportSetting S hG W hW V ε).VW (supportFromConfig S U₀) ↔
      U ∈ SupportedDataFibre S W V := by
  change ((∀ b : supportBondSet S W, b.val ∉ supportInteriorBonds S → U b = U₀ b.val.1 b.val.2) ∧
    U ∈ SupportedDataFibre S W V) ↔ _
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rintro ⟨⟨i, x⟩, hb⟩ hz
  let c := supportZeroBond S i x hz
  have hc : c ∈ retainedLayerBonds S (S.ef '' W) := by
    apply (support_zero_row_retained S c rfl).mpr
    change (i, crd S 0 (S.ef x)) ∈ supportBondSet S W
    rwa [crd_zero_emb S x]
  have h₀ := h c hc
  have h₁ := congrFun hU₀ c
  rw [support_layerData_exterior S (supportedConfigValue S W U) i x hz] at h₀
  rw [support_layerData_exterior S U₀ i x hz] at h₁
  simpa [supportedConfigValue, hb] using h₀.trans h₁.symm

private theorem supportSetting_action (hG : G.LieInput) (W : Set Fine)
    (hW : SupportCollar S W) (V : LBond S → GLN) (ε : ℝ) (U : Cfg) :
    (supportSetting S hG W hW V ε).A (supportFromConfig S U) = (action U).re := by
  simp only [Support.Setting.A, supportSetting, supportToConfig_from, Fintype.sum_prod_type,
    action, Complex.re_sum, apply_ite Complex.re, Complex.zero_re]

private theorem supportSetting_supported_action (hG : G.LieInput) (W : Set Fine)
    (hW : SupportCollar S W) (V : LBond S → GLN) (ε : ℝ) (U₀ : Cfg)
    (U : SupportedConfig S W N) :
    (supportSetting S hG W hW V ε).AW (supportFromConfig S U₀) U = supportAction S W U := by
  simp only [Support.Setting.AW, Finset.sum_filter, Fintype.sum_prod_type, supportAction]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  let Y := supportToConfig S ((supportSetting S hG W hW V ε).ext (supportFromConfig S U₀) U)
  change (if PlaqIn W μ ν x then if μ < ν then (actionTerm Y μ ν x).re else 0 else 0) =
    if μ < ν ∧ PlaqIn W μ ν x then (actionTerm (supportedConfigValue S W U) μ ν x).re else 0
  by_cases hp : PlaqIn W μ ν x
  · have he := support_plaq_local S Y (supportedConfigValue S W U) μ ν x fun b hb =>
        supportSetting_ext_agrees S hG W hW V ε U₀ U b.1 b.2
          ((supportPlaquetteLinks_inside S W μ ν x).mpr hp hb)
    simp only [hp, and_true, if_true, actionTerm, he]
  · simp [hp]

/-- Restriction transfers regularity, the data fibre, the action
difference and minimality by the physical instance of the abstract lemma. -/
theorem retained_support_regular_action (hG : G.LieInput) (W : Set Fine)
    (hW : SupportCollar S W) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (V : LBond S → GLN) {ε : ℝ} (hε : 0 ≤ ε) (U₀ : Cfg) :
    let D := DataFibre S G V ∩ {U' | RegularField S hG U' ε}
    let DW := SupportedDataFibre S W V ∩ {U' | SupportedRegularField S hG W U' ε}
    U₀ ∈ D →
      restrictSupport S W U₀ ∈ DW ∧
      Set.BijOn (restrictSupport S W) D DW ∧
      (∀ U' ∈ D, (action U').re - supportAction S W (restrictSupport S W U') =
        (action U₀).re - supportAction S W (restrictSupport S W U₀)) ∧
      (MinimalField S hG ε V U₀ ↔ SupportedMinimalField S hG W ε V (restrictSupport S W U₀)) := by
  intro D DW hU₀
  let K := supportSetting S hG W hW V ε
  let B := supportFromConfig S U₀
  have hFull (U : Cfg) : supportFromConfig S U ∈ K.UU ∩ K.VV B ↔ U ∈ D := by
    have hr := supportSetting_full_regular S hG W hW V hε U
    have hv := supportSetting_full_fibre S hG W hW hRM V ε U₀ U hU₀.1.2
    constructor
    · intro h
      exact ⟨⟨(hr.mp h.1).1, hv.mp h.2⟩, hr.mp h.1⟩
    · intro h
      exact ⟨hr.mpr h.2, hv.mpr h.1.2⟩
  have hSupp (U : SupportedConfig S W N) : U ∈ K.UW B ∩ K.VW B ↔ U ∈ DW := by
    have hr := supportSetting_supported_regular S hG W hW V ε U₀ U
    have hv := supportSetting_supported_fibre S hG W hW V ε U₀ U hU₀.1.2
    constructor
    · intro h
      exact ⟨hv.mp h.2, hr.mp h.1⟩
    · intro h
      exact ⟨hr.mpr h.2, hv.mpr h.1⟩
  have hB : B ∈ K.UU ∩ K.VV B := (hFull U₀).mpr hU₀
  have hBij := K.restrict_bijOn hB
  have hMaps : Set.MapsTo (restrictSupport S W) D DW := by
    intro U hU
    exact (hSupp _).mp (hBij.mapsTo ((hFull U).mpr hU))
  have hInj : Set.InjOn (restrictSupport S W) D := by
    intro U hU U' hU' h
    have he := hBij.injOn ((hFull U).mpr hU) ((hFull U').mpr hU') h
    exact congrArg (supportToConfig S) he
  have hSurj : Set.SurjOn (restrictSupport S W) D DW := by
    intro U hU
    obtain ⟨u, hu, hEq⟩ := hBij.surjOn ((hSupp U).mpr hU)
    refine ⟨supportToConfig S u, (hFull _).mp (by simpa only [supportFromConfig_to] using hu), ?_⟩
    exact hEq
  have hUW := hMaps hU₀
  have hA (U : Cfg) : K.A (supportFromConfig S U) = (action U).re :=
    supportSetting_action S hG W hW V ε U
  have hAW (U : SupportedConfig S W N) : K.AW B U = supportAction S W U :=
    supportSetting_supported_action S hG W hW V ε U₀ U
  have hRes (U : Cfg) : K.r (supportFromConfig S U) = restrictSupport S W U := rfl
  have hDiff (U' : Cfg) (hU' : U' ∈ D) :
      (action U').re - supportAction S W (restrictSupport S W U') =
        (action U₀).re - supportAction S W (restrictSupport S W U₀) := by
    have h := K.action_diff hB.2 ((hFull U').mpr hU').2
    simpa only [B, hA, hRes, hAW] using h
  refine ⟨hUW, ⟨hMaps, hInj, hSurj⟩, hDiff, ?_⟩
  constructor
  · intro h
    refine ⟨hUW.1, hUW.2, ?_⟩
    intro U hU hReg
    have hmin : ∀ u ∈ K.UU ∩ K.VV B, K.A B ≤ K.A u := by
      intro u hu
      have hU' := (hFull (supportToConfig S u)).mp (by simpa only [supportFromConfig_to] using hu)
      have he := h.2.2 (supportToConfig S u) hU'.1 hU'.2
      rw [← hA U₀, ← hA (supportToConfig S u), supportFromConfig_to] at he
      exact he
    have h' := (K.minimal_iff hB).mp hmin U ((hSupp U).mpr ⟨hU, hReg⟩)
    simpa only [B, hRes, hAW] using h'
  · intro h
    refine ⟨hU₀.1, hU₀.2, ?_⟩
    intro U hU hReg
    have hmin : ∀ u ∈ K.UW B ∩ K.VW B, K.AW B (K.r B) ≤ K.AW B u := by
      intro u hu
      have hU' := (hSupp u).mp hu
      calc
        _ = supportAction S W (restrictSupport S W U₀) := hAW (K.r B)
        _ ≤ supportAction S W u := h.2.2 u hU'.1 hU'.2
        _ = _ := (hAW u).symm
    have h' := (K.minimal_iff hB).mpr hmin (supportFromConfig S U) ((hFull U).mpr ⟨hU, hReg⟩)
    simpa only [B, hA] using h'

end

end CoreLean.RetainedVariational
