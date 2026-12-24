module

public import CoreLean.RetainedSupportMovedMinimiserUniform
public import CoreLean.RetainedSupportedMinimalOrbit
public import CoreLean.RetainedSupportedTripleReference
public import CoreLean.RetainedSupportDataLocality
public import CoreLean.RetainedSupportedBackgroundIdentity

@[expose] public section

/-! The supported moved minimiser on the common physical reference grid. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedGauge WalkLocal
  PairConcrete BlockFormDirichlet LayerBump SequenceOperators SFBounds BlockHolonomies
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" T "]" => Site (SequenceAverages.N0 T)
local notation "Cfg[" T "]" => Config N (SequenceAverages.N0 T)
local notation "Forms[" T "]" => Form1 N (SequenceAverages.N0 T)
local notation "Torus[" T "]" => Tor (ellT (SeqDom.L T) (SeqDom.mT T))
local notation "Rows[" T "]" => (LBond T → Mat)
local notation "Layer[" T "," Ω "]" => (retainedLayerBonds T Ω → Mat)
local notation "Lie[" T "," hG "]" => lieForms (n := SequenceAverages.N0 T) hG
local notation "RM[" T "]" => ((SeqDom.R T * SeqDom.L T ^ SeqDom.mM T : ℕ) : ℝ)

omit [NeZero N] in
private theorem supported_background_rows_in_region (Ω : Set (Torus[S])) (Z : Set (Fine[S]))
    (hZ : S.ef ⁻¹' Ω ⊆ Z) : retainedLayerBonds S Ω ⊆ retainedLayerBonds S (S.ef '' Z) := by
  intro c hc
  have h₀ := ef_initialFine S c
  have h₁ : S.ef (ynext S c.scale (initialFine S c) c.val.2.2) =
      S.bend c.scale c.val.2.1 c.val.2.2 := by
    rw [ef_ynext,ef_initialFine]
    rfl
  have hx₀ : initialFine S c ∈ S.ef ⁻¹' Ω := by
    change S.ef (initialFine S c) ∈ Ω
    rw [h₀]
    exact hc.1
  have hx₁ : ynext S c.scale (initialFine S c) c.val.2.2 ∈ S.ef ⁻¹' Ω := by
    change S.ef (ynext S c.scale (initialFine S c) c.val.2.2) ∈ Ω
    rw [h₁]
    exact hc.2
  exact ⟨⟨_,hZ hx₀,h₀⟩,⟨_,hZ hx₁,h₁⟩⟩

private theorem supported_background_neighbourhood (Ω : Set (Torus[S])) (Z : Set (Fine[S]))
    (U : Cfg[S]) (hΩ : S.IsWide Ω) {m R₁ : ℕ} (hZ : RetainedBaseNeighbourhood S m R₁ Ω Z)
    (hRM : 2*S.L ≤ S.R*S.L^S.mM) :
    CriticalCurrentSupport S Z U ∧ retainedLayerBonds S Ω ⊆ retainedLayerBonds S (S.ef '' Z) ∧
      (∀ x : Fine[S], S.ef x ∈ Ω → x ∈ Z ∧ ∀ i : Fin 4, x+unit _ i ∈ Z ∧ x-unit _ i ∈ Z) ∧
      ∀ x : Fine[S], S.ef x ∈ Ω → ∀ z, Blocks.d1 x z ≤ 2 → z ∈ Z := by
  have hSub := retained_plaquette_neighbourhood_contains_support S m R₁ Ω Z hZ
  have hCollar : SupportCollar S Z := fun x y hy hx =>
    hSub (retained_nested_wide_margin Ω hΩ y hy (S.ef x) hx)
  have hLocal (x : Fine[S]) (hx : S.ef x ∈ Ω) (z : Fine[S]) (hz : Blocks.dinf z x ≤ 2) : z ∈ Z :=
    retained_base_near_sites_two Ω Z hZ x (mem_nearD_of_mem hx) _ hz
  refine ⟨support_chart_test_support S hCollar hRM U,supported_background_rows_in_region Ω Z hSub,?_,?_⟩
  · intro x hx
    exact ⟨hSub hx,fun i => ⟨hLocal x hx _ ((dinf_add_unit x i).trans (by decide)),
      hLocal x hx _ ((dinf_sub_unit x i).trans (by decide))⟩⟩
  · intro x hx z hz
    exact hLocal x hx z ((Blocks.dinf_comm z x).trans_le ((Blocks.dinf_le_d1 x z).trans hz))

private theorem supported_background_parameters_cast {L L' : ℕ} (e : L = L')
    (P : RetainedPropagatorCorollaryParameters L) :
    let P' : RetainedPropagatorCorollaryParameters L' := e ▸ P
    P'.size.m₁ = P.size.m₁ ∧ P'.size.R_sf = P.size.R_sf := by
  cases e
  exact ⟨rfl,rfl⟩

omit [NeZero N] in
private theorem supported_background_gauge_extension_self (W : Set (Fine[S]))
    (U₀ : SupportedConfig S W N) :
    retainedBaseGaugeExtension W (supportedConfigValue S W U₀) = supportedConfigValue S W U₀ := by
  classical
  funext i x
  by_cases hx : x ∈ bondsOf W i
  · exact ite_eq_left hx
  · have hb : (i,x) ∉ supportBondSet S W := hx
    simp only [retainedBaseGaugeExtension,supportedConfigValue,dite_eq_right hb,ite_self]

/-- The normalized reference supplies a uniform moved-data chart on
either the full Dirichlet domain or the wide inner domain. -/
def RetainedSupportedMovedBackgroundOnGrid (hG : G.LieInput) (L m₁ R₁ : ℕ)
    (βb : ℝ := 1/2) : Prop :=
  ∃ a ε₀ r t δ B₆ B₆' ϱ δMax : ℝ,
    0 < a ∧ 0 < ε₀ ∧ 0 < r ∧ 0 < t ∧ 0 < δ ∧ δ ≤ δMax ∧ 0 ≤ B₆ ∧ 0 ≤ B₆' ∧
    ∀ S : SeqDom, S.L = L → S.mM = m₁ → R₁ ≤ S.R → ϱ ≤ RM[S] → 16 ≤ ellT S.L S.mT →
      10*S.L^m₁ < S.L^S.mT →
    ∀ (W Ω : Set (Torus[S])) (Z : Set (Fine[S])),
      S.IsWide W → S.IsWide Ω → Ω ⊆ W → SupportCollar S (S.ef ⁻¹' W) → SupportCollar S (S.ef ⁻¹' Ω) →
      (∃ C : Set (Torus[S]), C ⊆ Lat (ellT S.L S.mT) (sM S 0) ∧ Ω = ⋃ x ∈ C, cell (sM S 0) x) →
      S.ef ⁻¹' W ⊆ Z → RetainedBaseNeighbourhood S m₁ R₁ Ω Z →
    ∀ (U : Cfg[S]) (V₀ : LBond S → Matˣ) (ε : ℝ),
      0 ≤ ε → ε ≤ ε₀ → LatticeKappa.IsGField G U → RetainedBaseFieldBounds hG Z U a →
      let V := retainedBaseGaugeExtension Z U
      let Wf := S.ef ⁻¹' W
      (∀ c ∈ retainedLayerBonds S (S.ef '' Wf), V₀ c = layerData S V c) →
      RegularDataOn S W (layerData S V) ε →
      SupportedCriticalField S hG Wf (restrictSupport S Wf V) →
      ∃ (D : Forms[S] → Layer[S,Ω]) (F₀ : Lie[S,hG] → Forms[S]),
        RetainedSupportMovedInnerCharts hG Wf Ω V V₀ D F₀ r t δ βb B₆ B₆'

/-- The common chart retains both fixed-point reconstructions and identifies
them on the same closed complex data ball. -/
def RetainedSupportedMovedBackgroundOnGridWithReconstruction (hG : G.LieInput) (L m₁ R₁ : ℕ)
    (βb : ℝ) : Prop :=
  ∃ a ε₀ r t δ B₆ B₆' ϱ δMax : ℝ,
    0 < a ∧ 0 < ε₀ ∧ 0 < r ∧ 0 < t ∧ 0 < δ ∧ δ ≤ δMax ∧ 0 ≤ B₆ ∧ 0 ≤ B₆' ∧
    ∀ S : SeqDom, S.L = L → S.mM = m₁ → R₁ ≤ S.R → ϱ ≤ RM[S] → 16 ≤ ellT S.L S.mT →
      10*S.L^m₁ < S.L^S.mT →
    ∀ (W Ω : Set (Torus[S])) (Z : Set (Fine[S])),
      S.IsWide W → S.IsWide Ω → Ω ⊆ W → SupportCollar S (S.ef ⁻¹' W) → SupportCollar S (S.ef ⁻¹' Ω) →
      (∃ C : Set (Torus[S]), C ⊆ Lat (ellT S.L S.mT) (sM S 0) ∧ Ω = ⋃ x ∈ C, cell (sM S 0) x) →
      S.ef ⁻¹' W ⊆ Z → RetainedBaseNeighbourhood S m₁ R₁ Ω Z →
    ∀ (U : Cfg[S]) (V₀ : LBond S → Matˣ) (ε : ℝ),
      0 ≤ ε → ε ≤ ε₀ → LatticeKappa.IsGField G U → RetainedBaseFieldBounds hG Z U a →
      let V := retainedBaseGaugeExtension Z U
      let Wf := S.ef ⁻¹' W
      (∀ c ∈ retainedLayerBonds S (S.ef '' Wf), V₀ c = layerData S V c) →
      RegularDataOn S W (layerData S V) ε →
      SupportedCriticalField S hG Wf (restrictSupport S Wf V) →
      ∃ (D : Forms[S] → Layer[S,Ω]) (F₀ : Lie[S,hG] → Forms[S]),
        RetainedSupportMovedInnerCharts hG Wf Ω V V₀ D F₀ r t δ βb B₆ B₆' ∧
        ∃ (F₁ : Lie[S,hG] → Forms[S]) (Ccf : ℝ),
          RetainedBackgroundConstraintAt (layerData S V) r Ccf ∧
          (∀ B : Rows[S], (∀ c, B c ∈ G.lieC) → ‖B‖ ≤ r →
            retainedSupportedComparisonSolution hG Ω V V₀ D F₀ B =
              retainedDivergenceFixedSolution hG Ω V (current (aC S) hG V) D F₁
                (dirichletH1 hG Ω V (current (aC S) hG V) ∘ₗ retainedLayerExtendL Ω)
                (retainedLayerRestrictL Ω (retainedBackgroundConstraint V₀ B))) ∧
          (∃ α a₅ B₅ : ℝ, 0 < a₅ ∧ RetainedPlaquetteCriticalSupportedConclusion hG Ω V D F₀ F₁ α a₅ B₅) ∧
          (∀ B : Rows[S], ‖B‖ < r → (∀ c, B c ∈ G.lie) →
            retainedLinearisingConstraint Ω V (retainedSupportedComparisonSolution hG Ω V V₀ D F₀ B) =
              retainedLayerRestrictL Ω (retainedBackgroundConstraint V₀ B)) ∧
          ∃ Bd a₄ : ℝ, RetainedSupportedFirstSolutionAnalyticAt hG Ω V D F₁ Bd a₄

/-- At the prescribed Hölder exponent, use one physical reference for
the regional triple, real critical solution, and principal layer chart. -/
theorem retained_supported_moved_background_on_critical_grid_with_reconstruction_at_exponent
    (R : SeqDom) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    {m₁ R₁ : ℕ} (hm₁ : 2 ≤ m₁) (hR₁ : 21*R.L ≤ R₁) {βb : ℝ}
    (hRaw : RetainedSupportedCriticalBackgroundOnGrid hG R.L m₁ R₁ (β := βb)) :
    RetainedSupportedMovedBackgroundOnGridWithReconstruction hG R.L m₁ R₁ βb := by
  let L := R.L
  have hL : 3 ≤ L := R.three_le_L
  have hLp : 0 < (L : ℝ) := by exact_mod_cast R.Lpos
  have hBLo : (1 : ℝ) ≤ L := by exact_mod_cast (Nat.one_le_of_lt R.Lpos)
  obtain ⟨P,ϱ,cRef,BBox,θ,Bd,c₄,κ,κ',a₄,a₅,B₅,t,hPM,hPR,hcRef,hBBox,hRate,hθ,hθRate,
    hBd,hc₄,hκ,hκ',ha₄,ha₅,hB₅,ht,hReference⟩ := hRaw
  have hθδ : θ/2 ≤ P.rate/8 := by linarith only [hθRate,hRate]
  obtain ⟨aT,B',cTr,κTr,κ'Tr,aTr,C₇,haT,hBB',hcTr,hκTr,hκ'Tr,haTr,hC₇,hRad,hTriple⟩ :=
    retained_supported_reference_triple_uniform hG hGc hconn L hL (β := βb) hθ hBd hθδ
  obtain ⟨aData,ε₀,rCf,Ccf,haData,hε₀,hrCf,hCcf,hData⟩ := retained_supported_background_principal_chart G hGc L hL
  obtain ⟨aInner,haInner,hInner⟩ := retained_support_moved_inner_charts_uniform_on_continuation hG hGc hconn L hL
  let Cpf := retainedPlaquetteCoefficient L R₁ BBox
  have hCpf : 1 ≤ Cpf := le_max_left _ _
  have hCoef : 0 < ((L : ℝ)^m₁+1)*Cpf :=
    mul_pos (add_pos (pow_pos hLp _) zero_lt_one) (zero_lt_one.trans_le hCpf)
  let a := min cRef (min aT (min aData (min aInner (a₅/(((L : ℝ)^m₁+1)*Cpf)))))
  have ha : 0 < a := lt_min hcRef (lt_min haT (lt_min haData (lt_min haInner (div_pos ha₅ hCoef))))
  have haRef : a ≤ cRef := min_le_left _ _
  have haTri : a ≤ aT := (min_le_right _ _).trans (min_le_left _ _)
  have haD : a ≤ aData := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have haI : a ≤ aInner := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have haCrit : ((L : ℝ)^m₁+1)*(Cpf*a) ≤ a₅ := by
    have h : a ≤ a₅/(((L : ℝ)^m₁+1)*Cpf) := (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h' := (le_div_iff₀ hCoef).1 h
    linarith only [h']
  let rReal := min rCf (a₅/(Ccf+1))
  have hrReal : 0 < rReal := lt_min hrCf (div_pos ha₅ (by positivity))
  have hrRealCf : rReal ≤ rCf := min_le_left _ _
  have hrReal₅ : Ccf*rReal ≤ a₅ := by
    have h := (le_div_iff₀ (by positivity : 0 < Ccf+1)).1
      (show rReal ≤ a₅/(Ccf+1) from min_le_right _ _)
    linarith only [h,hrReal.le]
  let Bg := retainedGlobalBoundConstant R P.rate (P.coefficient N)
  let γmax := (L : ℝ)^3*a
  have hBd₀ : 0 < Bd := zero_lt_one.trans_le hBd
  have hrLin : 0 < retainedLinearisingRadius L c₄ κ κ' Bd := by
    unfold retainedLinearisingRadius
    positivity
  have hrTr : 0 < retainedLinearisingRadius L cTr κTr κ'Tr B' :=
    (mul_pos (by norm_num) haTr).trans_le hRad
  obtain ⟨r,δ,B₆,B₆',hr,hδ,hδMax,h₆,h₆',hAt⟩ := hInner
    (BG := Bg) (β := βb) (θ₀ := θ/2) (γmax := γmax) (t := t) ha.le haI hRate
    (zero_le_one.trans hBd) hBB' (half_pos hθ) ha₄ haTr (zero_le_one.trans hC₇) hrCf hrReal hCcf.le hrLin hrTr
  have hBC : 0 ≤ Bd*Ccf := mul_nonneg hBd₀.le hCcf.le
  have hDen : 0 < Bd*Ccf+1 := add_pos_of_nonneg_of_pos hBC zero_lt_one
  let rId := min rReal (a₄/(Bd*Ccf+1))
  have hrId : 0 < rId := lt_min hrReal (div_pos ha₄ hDen)
  have hrIdReal : rId ≤ rReal := min_le_left _ _
  have hrIdCf : rId ≤ rCf := hrIdReal.trans hrRealCf
  have hrId₅ : Ccf*rId ≤ a₅ := (mul_le_mul_of_nonneg_left hrIdReal hCcf.le).trans hrReal₅
  have hrId₄ : Bd*(Ccf*rId) ≤ a₄ := by
    have h := (le_div_iff₀ hDen).1 (show rId ≤ a₄/(Bd*Ccf+1) from min_le_right _ _)
    rw [mul_comm rId,add_mul,one_mul] at h
    rw [← mul_assoc]
    exact (le_add_of_nonneg_right hrId.le).trans h
  let rOut := min r (rId/2)
  have hrOut : 0 < rOut := lt_min hr (half_pos hrId)
  have hrOutInner : rOut ≤ r := min_le_left _ _
  have hrOutId : rOut < rId := (min_le_right _ _).trans_lt (half_lt_self hrId)
  refine ⟨a,ε₀,rOut,t,δ,B₆,B₆',ϱ,P.rate/8,ha,hε₀,hrOut,ht,hδ,hδMax,h₆,h₆',?_⟩
  intro S hSL hSM hSR hSep hTor hLarge W Ω Z hWideW hΩ hΩW hW hCollar hGrid hWZ hZ
    U V₀ ε hε hε₀' hU hBase V Wf hV₀ hDataV hCritical
  have hU' (i x) (_ : SupportCont.BondOf Z i x) : U i x ∈ G.carrier := hU i x
  have hRef := hReference S hSL hSM hSep hTor hLarge Ω hΩ hCollar hGrid Z hZ U a ha.le haRef hU' hBase haCrit
  have hV := hRef.group
  have hRM₈ := hRef.geometry.1
  have hL' : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hRM₂r : 2*(S.L : ℝ) ≤ RM[S] :=
    (show 2*(S.L : ℝ) ≤ 8*(S.L : ℝ)^2 by nlinarith only [hL']).trans hRM₈
  have hRM₂ : 2*S.L ≤ S.R*S.L^S.mM := by
    exact_mod_cast hRM₂r
  have hRM₄ : 4*S.L ≤ S.R*S.L^S.mM := by
    exact_mod_cast (show 4*(S.L : ℝ) ≤ RM[S] from
      (show 4*(S.L : ℝ) ≤ 8*(S.L : ℝ)^2 by nlinarith only [show (3 : ℝ) ≤ S.L by exact_mod_cast S.three_le_L]).trans hRM₈)
  have hRM₂₇ : 27*(S.L : ℝ) ≤ RM[S] := by
    have hS : 21*S.L ≤ S.R := (hSL.symm ▸ hR₁).trans hSR
    have hS' : (21 : ℝ)*S.L ≤ S.R := by exact_mod_cast hS
    have hM : (S.L : ℝ)^2 ≤ (S.L : ℝ)^S.mM :=
      pow_le_pow_right₀ (by linarith only [hL']) (hSM.symm ▸ hm₁)
    calc
      27*(S.L : ℝ) ≤ (21*(S.L : ℝ)^2)*S.L :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hL']) (Nat.cast_nonneg _)
      _ = (21*(S.L : ℝ))*(S.L : ℝ)^2 := by ring
      _ ≤ (S.R : ℝ)*(S.L : ℝ)^S.mM :=
        mul_le_mul hS' hM (by positivity) (Nat.cast_nonneg _)
      _ = RM[S] := by norm_cast
  have hBaseZ : RetainedBaseFieldBounds hG Z V a := by
    have hReg := retained_supported_regular_of_base_bounds hG S Z U hU hBase
    have hEq : restrictSupport S Z V = restrictSupport S Z U := by
      funext b
      exact ite_eq_left b.property
    exact retained_support_bounds_of_restriction hG S Z V (hEq.symm ▸ hReg)
  have hBaseW : RetainedBaseFieldBounds hG Wf V a := by
    intro j hj
    obtain ⟨hP,hJ⟩ := hBaseZ j hj
    have hAt (x : Fine[S]) (hx : x ∈ Wf ∩ S.toDomSeq.Ω j) : x ∈ Z ∩ S.toDomSeq.Ω j :=
      ⟨hWZ hx.1,hx.2⟩
    refine ⟨fun i k x hx => hP i k x ⟨hAt _ hx.1,hAt _ hx.2.1,hAt _ hx.2.2.1,hAt _ hx.2.2.2⟩,?_⟩
    intro i x hx hx' hStar
    exact hJ i x (hAt _ hx) (hAt _ hx') (fun k hk => by
      obtain ⟨hp,hp'⟩ := hStar k hk
      exact ⟨⟨hWZ hp.1,hWZ hp.2.1,hWZ hp.2.2.1,hWZ hp.2.2.2⟩,
        ⟨hWZ hp'.1,hWZ hp'.2.1,hWZ hp'.2.2.1,hWZ hp'.2.2.2⟩⟩)
  have hSize := CoreLean.SFBounds.hn_of_mM S (by rwa [hSM])
  have hBlock := retained_support_continued_determining_plaquettes S hG hW hRM₂ V ha.le hBaseW
  obtain ⟨hVdata,hChart,hDataReal⟩ := hData S hSL hSize hRM₂ W hWideW V a ε ha.le haD hε hε₀' hV hRef.rows hDataV
  obtain ⟨D,F₀,F₁,hFix,hReal,hFirst⟩ := hRef.reconstructions
  obtain ⟨hJ,hPhase,hRelative⟩ := retained_support_moved_inner_real_from_critical hG Ω Wf
    hW hCollar hRM₂ V (layerData S V) D F₀ F₁ hrRealCf hCcf.le hrReal₅ hChart
    (fun B hB => hDataReal B hB.le) hCritical hReal
  obtain ⟨hZS,hRowsZ,hStep,hStencil⟩ := supported_background_neighbourhood Ω Z V hΩ hZ hRM₂
  let P' : RetainedPropagatorCorollaryParameters S.L := hSL.symm ▸ P
  obtain ⟨hPM',hPR'⟩ := supported_background_parameters_cast hSL.symm P
  have hPm : P'.size.m₁ ≤ S.mM := by rw [hPM',hSM]; exact hPM
  have hPRs : P'.size.R_sf ≤ S.R := by
    rw [hPR',hPR]
    exact hSR
  have hGeo : RetainedTripleSetGeometry Ω P' θ 0 (θ/2) := by
    refine ⟨hΩ,hPRs,?_,hRef.geometry.2,hTor,Or.inl hPm⟩
    refine max_le (Nat.cast_nonneg _) (max_le ?_ hRef.geometry.2)
    exact (by nlinarith only [show 0 ≤ (S.L : ℝ)^2 by positivity] : 4*(S.L : ℝ)^2 ≤ 8*(S.L : ℝ)^2).trans hRM₈
  have hBudget : 12*(S.L : ℝ) ≤ (20+5*(R₁ : ℝ))*(S.L : ℝ)^m₁ := by
    have hR : 21*(L : ℝ) ≤ R₁ := by exact_mod_cast hR₁
    have h : 12*(L : ℝ) ≤ 20+5*(R₁ : ℝ) := by linarith only [hR,hLp]
    have he : 12*(S.L : ℝ) ≤ 20+5*(R₁ : ℝ) := by rwa [hSL]
    exact he.trans (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by exact_mod_cast S.Lpos)))
  have hBg : retainedGlobalBoundConstant S P.rate (P.coefficient N) = Bg := by
    simp only [Bg,retainedGlobalBoundConstant,Summation.ContSeq.c1,hSL,
      show S.toContSeq.L = S.L from rfl,show R.toContSeq.L = R.L from rfl]
  obtain ⟨κRef,γb,CT₀,CQ,hOps⟩ := hRef.operators
  let p := truncD S (S.ef ⁻¹' Ω) (current (aC S) hG V)
  have hp (i x) (hx : x ∈ nearD S (S.ef ⁻¹' Ω)) : current (aC S) hG V i x = p i x :=
    (truncD_of_mem hx).symm
  obtain ⟨hT1,hT⟩ := hTriple S hSL hRM₄ Ω Z P' V p m₁ R₁ θ 0 a hGeo hPm hBudget hZ hV ha.le haTri hBaseZ hp hOps
  have hRows := supported_background_rows_in_region Ω Wf (Set.preimage_mono hΩW)
  have hγ : 0 ≤ (S.L : ℝ)^3*a := by positivity
  have hγmax : (S.L : ℝ)^3*a ≤ γmax := by rw [hSL]
  have hGreen : RetainedGlobalGreenClaims hG Ω V P.rate Bg := hBg ▸ hRef.green
  have hInnerCharts := hAt S hSL hSize Ω Wf Z V V₀ D F₀ hΩ hV hZS hRows hRowsZ hV₀ hStep hStencil
    hRM₂₇ hRM₈ hγ hγmax (fun j hj => (hBaseZ j hj).1) hGreen hBlock hRef.rows hVdata hChart
    (fun B hB => hDataReal B hB.le) hFix hT1 hT hJ hRef.nested hRef.nearby hPhase hRelative
  have hChartId : RetainedBackgroundConstraintAt (layerData S V) rId Ccf :=
    ⟨hChart.1,fun B hB => hChart.2.1 B (hB.trans hrIdCf),hChart.2.2⟩
  have hId := retained_supported_background_eq_first_solution hG hGc Ω V (layerData S V) D F₀ F₁
    hrId hCcf.le hBd₀.le hrId₄ hrId₅ hChartId
    (fun B hB => hDataReal B (hB.le.trans hrIdCf)) hFix hReal hFirst
  have hRowsEq (c : LBond S) (hc : c ∈ retainedLayerBonds S Ω) : V₀ c = layerData S V c :=
    hV₀ c (hRows hc)
  have hSolution := retained_supported_inner_solution_congr_base hG Ω hΩ hRM₂ V V₀ (layerData S V) hRowsEq D F₀
  refine ⟨D,F₀,⟨hInnerCharts.nested,hInnerCharts.nearby,
    ⟨hInnerCharts.inner.1,fun B hBL hB => hInnerCharts.inner.2 B hBL (hB.trans hrOutInner)⟩,
    fun B hB => hInnerCharts.phase B (hB.trans_le hrOutInner),
    fun B hB => hInnerCharts.rows B (hB.trans_le hrOutInner)⟩,
    F₁,Ccf,⟨hChartId.1,fun B hB => hChartId.2.1 B (hB.trans hrOutId.le),hChartId.2.2⟩,?_,
    ⟨_,a₅,B₅,ha₅,hReal⟩,?_,Bd,a₄,hFirst⟩
  · intro B hBL hB
    rw [hSolution,retained_supported_principal_constraint_congr_base Ω hΩ hRM₂ V₀ (layerData S V) hRowsEq B]
    exact hId B (hB.trans_lt hrOutId) hBL
  · intro B hB hBL
    rw [hSolution,retained_supported_principal_constraint_congr_base Ω hΩ hRM₂ V₀ (layerData S V) hRowsEq B]
    exact hRelative B (hB.trans_le (hrOutId.le.trans hrIdReal)) hBL

/-- The analytic and quantitative chart obtained from the common reconstruction. -/
theorem RetainedSupportedMovedBackgroundOnGridWithReconstruction.toChart
    {hG : G.LieInput} {L m₁ R₁ : ℕ} {βb : ℝ}
    (h : RetainedSupportedMovedBackgroundOnGridWithReconstruction hG L m₁ R₁ βb) :
    RetainedSupportedMovedBackgroundOnGrid hG L m₁ R₁ (βb := βb) := by
  obtain ⟨a,ε₀,r,t,δ,B₆,B₆',ϱ,δMax,ha,hε₀,hr,ht,hδ,hδMax,hB₆,hB₆',hAt⟩ :=
    h
  refine ⟨a,ε₀,r,t,δ,B₆,B₆',ϱ,δMax,ha,hε₀,hr,ht,hδ,hδMax,hB₆,hB₆',?_⟩
  intro S hSL hSM hSR hSep hTor hLarge W Ω Z hWideW hΩ hΩW hW hCollar hGrid hWZ hZ
    U V₀ ε hε hε₀' hU hBase V Wf hV₀ hData hCrit
  obtain ⟨D,F₀,hChart,_⟩ := hAt S hSL hSM hSR hSep hTor hLarge W Ω Z hWideW hΩ hΩW hW hCollar hGrid hWZ hZ
    U V₀ ε hε hε₀' hU hBase hV₀ hData hCrit
  exact ⟨D,F₀,hChart⟩

theorem retained_supported_moved_background_on_critical_grid_at_exponent (R : SeqDom) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    {m₁ R₁ : ℕ} (hm₁ : 2 ≤ m₁) (hR₁ : 21*R.L ≤ R₁) {βb : ℝ}
    (hRaw : RetainedSupportedCriticalBackgroundOnGrid hG R.L m₁ R₁ (β := βb)) :
    RetainedSupportedMovedBackgroundOnGrid hG R.L m₁ R₁ (βb := βb) :=
  (retained_supported_moved_background_on_critical_grid_with_reconstruction_at_exponent
    R hG hGc hconn hm₁ hR₁ hRaw).toChart

/-- The background provider at the original half-exponent. -/
theorem retained_supported_moved_background_on_critical_grid (R : SeqDom) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    {m₁ R₁ : ℕ} (hm₁ : 2 ≤ m₁) (hR₁ : 21*R.L ≤ R₁)
    (hRaw : RetainedSupportedCriticalBackgroundOnGrid hG R.L m₁ R₁) :
    RetainedSupportedMovedBackgroundOnGrid hG R.L m₁ R₁ :=
  retained_supported_moved_background_on_critical_grid_at_exponent R hG hGc hconn hm₁ hR₁ hRaw

/-- A common physical chart with an additional property of its selected
reconstruction. The property may use the regularity of the actual data. -/
def RetainedSupportedMovedBackgroundOnGridWithProperty (hG : G.LieInput) (L m₁ R₁ : ℕ)
    (βb : ℝ) (Q : RetainedSupportInnerChartProperty hG) : Prop :=
  ∃ a ε₀ r t δ B₆ B₆' ϱ δMax : ℝ,
    0 < a ∧ 0 < ε₀ ∧ 0 < r ∧ 0 < t ∧ 0 < δ ∧ δ ≤ δMax ∧ 0 ≤ B₆ ∧ 0 ≤ B₆' ∧
    ∀ S : SeqDom, S.L = L → S.mM = m₁ → R₁ ≤ S.R → ϱ ≤ RM[S] → 16 ≤ ellT S.L S.mT →
      10*S.L^m₁ < S.L^S.mT →
    ∀ (W Ω : Set (Torus[S])) (Z : Set (Fine[S])),
      S.IsWide W → S.IsWide Ω → Ω ⊆ W → SupportCollar S (S.ef ⁻¹' W) → SupportCollar S (S.ef ⁻¹' Ω) →
      (∃ C : Set (Torus[S]), C ⊆ Lat (ellT S.L S.mT) (sM S 0) ∧ Ω = ⋃ x ∈ C, cell (sM S 0) x) →
      S.ef ⁻¹' W ⊆ Z → RetainedBaseNeighbourhood S m₁ R₁ Ω Z →
    ∀ (U : Cfg[S]) (V₀ : LBond S → Matˣ) (ε : ℝ),
      0 ≤ ε → ε ≤ ε₀ → LatticeKappa.IsGField G U → RetainedBaseFieldBounds hG Z U a →
      (∀ c, V₀ c ∈ G.carrier) → RegularDataOn S W V₀ ε →
      let V := retainedBaseGaugeExtension Z U
      let Wf := S.ef ⁻¹' W
      (∀ c ∈ retainedLayerBonds S (S.ef '' Wf), V₀ c = layerData S V c) →
      RegularDataOn S W (layerData S V) ε →
      SupportedCriticalField S hG Wf (restrictSupport S Wf V) →
      ∃ (D : Forms[S] → Layer[S,Ω]) (F₀ : Lie[S,hG] → Forms[S]),
        RetainedSupportMovedInnerCharts hG Wf Ω V V₀ D F₀ r t δ βb B₆ B₆' ∧
        Q S Ω V V₀ D F₀ r

/-- The covariance data of the inner chart: the real phase of the comparison solution `φ`, its constraint rows
`Q(φ(B)) = ν(B)` at real data, and the critical reconstruction with its uniqueness clause, all at the chart's `D`
and `F₀`. -/
def RetainedSupportInnerCovariance (hG : G.LieInput) : RetainedSupportInnerChartProperty hG :=
  fun T Ω U V₀ D F₀ r =>
    RetainedSupportedInnerRealPhase (S := T) hG Ω U V₀ D F₀ r ∧
    (∀ B : Rows[T], ‖B‖ < r → (∀ c, B c ∈ G.lie) →
      retainedLinearisingConstraint (S := T) Ω U (retainedSupportedComparisonSolution hG Ω U V₀ D F₀ B) =
        retainedLayerRestrictL (S := T) Ω (retainedBackgroundConstraint V₀ B)) ∧
    ∃ (F₁ : Lie[T,hG] → Forms[T]) (α a₅ B₅ : ℝ), 0 < a₅ ∧
      RetainedPlaquetteCriticalSupportedConclusion (S := T) hG Ω U D F₀ F₁ α a₅ B₅

/-- The covariance data persist at smaller radii. -/
theorem RetainedSupportInnerCovariance.mono {hG : G.LieInput} {T : SeqDom} {Ω : Set (Torus[T])} {U : Cfg[T]}
    {V₀ : LBond T → Matˣ} {D : Forms[T] → Layer[T,Ω]} {F₀ : Lie[T,hG] → Forms[T]} {r r' : ℝ} (hr : r' ≤ r)
    (h : RetainedSupportInnerCovariance hG T Ω U V₀ D F₀ r) : RetainedSupportInnerCovariance hG T Ω U V₀ D F₀ r' :=
  ⟨fun B hB => h.1 B (hB.trans_le hr), fun B hB => h.2.1 B (hB.trans_le hr), h.2.2⟩

/-- The common reconstruction carries the covariance data of its inner chart. -/
theorem RetainedSupportedMovedBackgroundOnGridWithReconstruction.toCovariance
    {hG : G.LieInput} {L m₁ R₁ : ℕ} {βb : ℝ}
    (h : RetainedSupportedMovedBackgroundOnGridWithReconstruction hG L m₁ R₁ βb) :
    RetainedSupportedMovedBackgroundOnGridWithProperty hG L m₁ R₁ βb (RetainedSupportInnerCovariance hG) := by
  obtain ⟨a,ε₀,r,t,δ,B₆,B₆',ϱ,δMax,ha,hε₀,hr,ht,hδ,hδMax,hB₆,hB₆',hAt⟩ := h
  refine ⟨a,ε₀,r,t,δ,B₆,B₆',ϱ,δMax,ha,hε₀,hr,ht,hδ,hδMax,hB₆,hB₆',?_⟩
  intro S hSL hSM hSR hSep hTor hLarge W Ω Z hWideW hΩ hΩW hW hCollar hGrid hWZ hZ
    U V₀ ε hε hε₀' hU hBase _ _ V Wf hV₀ hData hCrit
  obtain ⟨D,F₀,hChart,F₁,_,_,_,⟨α,a₅,B₅,ha₅,hConcl⟩,hRowsQ,_⟩ := hAt S hSL hSM hSR hSep hTor hLarge W Ω Z
    hWideW hΩ hΩW hW hCollar hGrid hWZ hZ U V₀ ε hε hε₀' hU hBase hV₀ hData hCrit
  exact ⟨D,F₀,hChart,hChart.phase,hRowsQ,F₁,α,a₅,B₅,ha₅,hConcl⟩

/-- Preserve an additional property of the actual inner chart through
the supported moved-minimiser assembly. -/
theorem retained_support_moved_minimiser_from_background_grid_with (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ))
    {L m₁ R₁ R₂ : ℕ} (hL : 3 ≤ L) (hM : 2 ≤ m₁) (hR₁₂ : R₁ ≤ R₂)
    (hR₂ : L*(20+5*R₁)+6 ≤ R₂)
    (Q : RetainedSupportInnerChartProperty hG)
    (hQmono : ∀ T Ω U V₀ D F₀ {r r' : ℝ}, r' ≤ r → Q T Ω U V₀ D F₀ r → Q T Ω U V₀ D F₀ r')
    {aV0 aV1 B₃ C_d C_d' βb : ℝ} (haV0 : 0 < aV0) (haV1 : 0 < aV1)
    (hB₃ : 1 ≤ B₃) (hC_d : 1 ≤ C_d) (hC_d' : 0 < C_d')
    (hFullOrbit : ∀ S : SeqDom, S.L = L → S.mM = m₁ → R₂ ≤ S.R → 10*S.L^S.mM < S.L^S.mT →
      ∀ W : Set (Torus[S]), RetainedSupportWideCollar S m₁ R₂ W →
      ∀ (V : LBond S → Matˣ) (ε : ℝ), 0 ≤ ε → ε ≤ aV1 → (∀ c, V c ∈ G.carrier) →
        SupportedRegularData S (S.ef ⁻¹' W) V ε →
          RetainedSupportedMinimalOrbitAt hG S (S.ef ⁻¹' W) V aV0 (B₃*ε))
    (hChartProvider : RetainedSupportedMovedBackgroundOnGridWithProperty hG L m₁ R₁ βb Q) :
    ∃ δMax : ℝ, 0 < δMax ∧
      RetainedSupportMovedMinimiserUniformTheoremWith hG L m₁ R₁ R₂ aV0 aV1 B₃ C_d C_d' βb δMax Q := by
  have hR₂₅ : 5*L ≤ R₂ := by
    have h : 5*L ≤ L*(20+5*R₁) := by
      rw [Nat.mul_comm 5 L]
      exact Nat.mul_le_mul_left L (by omega)
    exact h.trans ((Nat.le_add_right _ _).trans hR₂)
  obtain ⟨a,ε₀,r,t,δ,B₆,B₆',ϱ,δMax,ha,hε₀,hr,ht,hδ,hδMax,hB₆,hB₆',hAt⟩ := hChartProvider
  refine ⟨δMax,hδ.trans_le hδMax,?_⟩
  let εCharts := min ε₀ (min aV1 (a/B₃))
  have hB₃' : 0 < B₃ := zero_lt_one.trans_le hB₃
  have hεCharts : 0 < εCharts := lt_min hε₀ (lt_min haV1 (div_pos ha hB₃'))
  let ϱMove := max ϱ ((20+5*(R₁ : ℝ))*(L : ℝ)^m₁*L)
  refine retained_support_moved_minimiser_uniform_of_charts_with hG hGc hconn hL hM hR₂₅ Q hQmono
    haV0 haV1 hB₃ hC_d hC_d' hr ht hδ hδMax hB₆ hB₆' hεCharts (ϱ := ϱMove) hFullOrbit ?_
  intro S hSL hm hMesh hR hSep hTorus W hW T Ω Wf ε hε hε' V₀ U₀ hV₀ hVData hReg hMin
  let U := supportedConfigValue T Wf U₀
  have hTL : T.L = L := hSL
  have hTR : R₂ ≤ T.R := retained_background_reblocked_separation S hm hMesh
  have hR₁T : R₁ ≤ T.R := hR₁₂.trans hTR
  have hRM₂ : 2*T.L ≤ T.R*T.L^T.mM :=
    ((show 2*T.L ≤ 5*T.L by omega).trans ((hTL.symm ▸ hR₂₅).trans hTR)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos T.Lpos _))
  have hS3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hPow : (9 : ℝ) ≤ (S.L : ℝ)^m₁ := by
    calc
      _ ≤ (S.L : ℝ)^2 := by nlinarith only [hS3]
      _ ≤ _ := pow_le_pow_right₀ (by linarith only [hS3]) hM
  have hSpace : 4*a0 S < (S.L : ℝ)^m₁*a0 S :=
    mul_lt_mul_of_pos_right ((by norm_num : (4 : ℝ) < 9).trans_le hPow) (a0_pos S)
  have hR₂S : S.L*(20+5*R₁)+6 ≤ R₂ := by rwa [hSL]
  have hSepI : (20+5*(R₁ : ℝ))*(S.L : ℝ)^m₁*S.L ≤ RM[S] := by
    calc
      _ = (20+5*(R₁ : ℝ))*(L : ℝ)^m₁*L := by rw [hSL]
      _ ≤ RM[S] := (le_max_right _ _).trans hSep
  obtain ⟨hΩ,hΩCollar,hGrid,hZ⟩ := retained_support_inner_reblocked_of_spacing S m₁ R₁ R₂
    (by omega) hm hSpace hR₂S hSepI W hW
  have hΩW : Ω ⊆ W := retained_support_inner_subset S m₁ R₁ W
  have hWideW : T.IsWide W := by
    rcases hΩ with e | h
    · refine Or.inl (Set.eq_univ_of_forall fun x => hΩW ?_)
      change x ∈ retainedSupportInner S m₁ R₁ W
      rw [e]
      exact Set.mem_univ x
    · exact Or.inr fun x hx => hΩW (h x hx)
  have hWCollar : SupportCollar T Wf := fun x y hy hx => hΩW (retained_nested_wide_margin Ω hΩ y hy (T.ef x) hx)
  have hProd : RM[T] = RM[S] := by
    exact_mod_cast retained_plaquette_reblock_product S hm (retained_base_cells hm)
  have hSepT : ϱ ≤ RM[T] := by rw [hProd]; exact (le_max_left _ _).trans hSep
  have hLargeT : 10*T.L^m₁ < T.L^T.mT :=
    (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right S.Lpos hm)).trans_lt hTorus
  have hTor : 16 ≤ ellT T.L T.mT := by
    have h10 : 10 < T.L^T.mT := (Nat.le_mul_of_pos_right 10 (pow_pos T.Lpos _)).trans_lt hLargeT
    unfold ellT
    exact_mod_cast (show 16 ≤ 2*T.L^T.mT by omega)
  have hε₀' : ε ≤ ε₀ := hε'.trans (min_le_left _ _)
  have hε₁ : ε ≤ aV1 := hε'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα : B₃*ε ≤ a := by
    have h := (le_div_iff₀ (zero_lt_one.trans_le hB₃)).1
      (hε'.trans ((min_le_right _ _).trans (min_le_right _ _)))
    simpa only [mul_comm] using h
  have hWT : RetainedSupportWideCollar T m₁ R₂ W := hW
  obtain ⟨X,_,_,_,hCrit⟩ := hFullOrbit T hTL rfl hTR hLargeT W hWT V₀ ε hε hε₁ hV₀ hVData
  have hCrit₀ := hCrit U₀ hMin
  have hU : LatticeKappa.IsGField G U := supportedConfigValue_isGField T G Wf U₀ hReg.1
  have hReg' := retained_supported_regularField_mono hG T Wf U₀ hα hReg
  have hR : restrictSupport T Wf U = U₀ := support_config_restrict T Wf U₀
  have hBase := retained_support_bounds_of_restriction hG T Wf U (hR.symm ▸ hReg')
  have hU₀data : RegularDataOn T W (layerData T U) ε :=
    retained_support_layerData_regular_on_of_supported T W hWideW hRM₂ V₀ U₀ hMin.1 hVData
  have he : retainedBaseGaugeExtension (S := T) Wf U = U :=
    supported_background_gauge_extension_self (S := T) Wf U₀
  have hVold (c : LBond T) (hc : c ∈ retainedLayerBonds T (T.ef '' Wf)) : V₀ c = layerData T U c :=
    (hMin.1 c hc).symm
  have hAtt := hAt T hTL rfl hR₁T hSepT hTor hLargeT W Ω Wf hWideW hΩ hΩW hWCollar hΩCollar hGrid
    Set.Subset.rfl hZ U V₀ ε hε hε₀' hU hBase hV₀
    (retained_support_regular_data_on T W V₀ hVData)
  have hCritU : SupportedCriticalField T hG Wf (restrictSupport T Wf U) := by
    rw [hR]
    exact hCrit₀
  have hOut := hAtt (by rw [he]; exact hVold) (by rw [he]; exact hU₀data) (by
    rw [he]
    exact hCritU)
  rw [he] at hOut
  obtain ⟨D,F₀,hCharts,hProperty⟩ := hOut
  exact ⟨D,F₀,hΩ,hCharts,hProperty⟩

/-- The moved minimiser uses the same selected grid, orbit and background chart. -/
theorem retained_support_moved_minimiser_from_background_grid (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ))
    {L m₁ R₁ R₂ : ℕ} (hL : 3 ≤ L) (hM : 2 ≤ m₁) (hR₁₂ : R₁ ≤ R₂)
    (hR₂ : L*(20+5*R₁)+6 ≤ R₂)
    {aV0 aV1 B₃ C_d C_d' βb : ℝ} (haV0 : 0 < aV0) (haV1 : 0 < aV1)
    (hB₃ : 1 ≤ B₃) (hC_d : 1 ≤ C_d) (hC_d' : 0 < C_d')
    (hFullOrbit : ∀ S : SeqDom, S.L = L → S.mM = m₁ → R₂ ≤ S.R → 10*S.L^S.mM < S.L^S.mT →
      ∀ W : Set (Torus[S]), RetainedSupportWideCollar S m₁ R₂ W →
      ∀ (V : LBond S → Matˣ) (ε : ℝ), 0 ≤ ε → ε ≤ aV1 → (∀ c, V c ∈ G.carrier) →
        SupportedRegularData S (S.ef ⁻¹' W) V ε →
          RetainedSupportedMinimalOrbitAt hG S (S.ef ⁻¹' W) V aV0 (B₃*ε))
    (hChartProvider : RetainedSupportedMovedBackgroundOnGrid hG L m₁ R₁ (βb := βb)) :
    ∃ δMax : ℝ, 0 < δMax ∧
      RetainedSupportMovedMinimiserUniformTheorem hG L m₁ R₁ R₂ aV0 aV1 B₃ C_d C_d' βb δMax := by
  have hChart : RetainedSupportedMovedBackgroundOnGridWithProperty hG L m₁ R₁ βb
      (fun _ _ _ _ _ _ _ => True) := by
    obtain ⟨a,ε₀,r,t,δ,B₆,B₆',ϱ,δMax,ha,hε₀,hr,ht,hδ,hδMax,hB₆,hB₆',hAt⟩ := hChartProvider
    refine ⟨a,ε₀,r,t,δ,B₆,B₆',ϱ,δMax,ha,hε₀,hr,ht,hδ,hδMax,hB₆,hB₆',?_⟩
    intro S hSL hSM hSR hSep hTor hLarge W Ω Z hWideW hΩ hΩW hW hCollar hGrid hWZ hZ
      U V₀ ε hε hε₀' hU hBase _ _ V Wf hV₀ hDataV hCritical
    obtain ⟨D,F₀,hPointwise⟩ := hAt S hSL hSM hSR hSep hTor hLarge W Ω Z hWideW hΩ hΩW
      hW hCollar hGrid hWZ hZ U V₀ ε hε hε₀' hU hBase hV₀ hDataV hCritical
    exact ⟨D,F₀,hPointwise,True.intro⟩
  obtain ⟨δMax,hδMax,h⟩ := retained_support_moved_minimiser_from_background_grid_with hG hGc hconn
    hL hM hR₁₂ hR₂ _ (by intros; trivial) haV0 haV1 hB₃ hC_d hC_d' hFullOrbit hChart
  obtain ⟨aV1',Cmm,B₆,B₆',δ,ϱ,haV1',hCap,hB₆,hB₆',hCmm,hδ,hδ',hAt⟩ := h
  refine ⟨δMax,hδMax,aV1',Cmm,B₆,B₆',δ,ϱ,haV1',hCap,hB₆,hB₆',hCmm,hδ,hδ',?_⟩
  intro S hSL hm hMesh hR hSep hTor W hW T Ω Wf ε hε hε' V₀ U₀ hV₀ hVData hReg hMin U
  obtain ⟨hΩ,D,F₀,hMove,hInner,hContinuation,_⟩ :=
    hAt S hSL hm hMesh hR hSep hTor W hW ε hε hε' V₀ U₀ hV₀ hVData hMin
  exact ⟨hΩ,D,F₀,hMove,hInner,hContinuation⟩

/-- The supported moved minimiser without a continuation, with its
continued background chart on the same grid as the supported orbit. -/
theorem retained_support_moved_minimiser (R : SeqDom) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) (mMin : ℕ)
    {C_d C_d' : ℝ} (hC_d : 1 ≤ C_d) (hC_d' : 0 < C_d') {βb : ℝ} (hβb : 0 < βb) (hβb' : βb < 1) :
    ∃ (m₁ R₁ R₂ : ℕ) (aV0 aV1 B₃ δMax : ℝ),
      mMin ≤ m₁ ∧ 2 ≤ m₁ ∧ 21*R.L ≤ R₁ ∧ R.L*(20+5*R₁)+6 ≤ R₂ ∧
      0 < aV0 ∧ 0 < aV1 ∧ 1 ≤ B₃ ∧
      (∃ ρZero cZero aZero rReal : ℝ, 0 < cZero ∧ 0 < aZero ∧ 0 < rReal ∧
        RetainedSupportedZeroSliceOnDomain hG R.L m₁ R₁ ρZero cZero aZero rReal) ∧
      (∀ S : SeqDom, S.L = R.L → S.mM = m₁ → R₂ ≤ S.R → 10*S.L^S.mM < S.L^S.mT →
        ∀ W : Set (Torus[S]), RetainedSupportWideCollar S m₁ R₂ W →
        ∀ (V : LBond S → Matˣ) (ε : ℝ), 0 ≤ ε → ε ≤ aV1 → (∀ c, V c ∈ G.carrier) →
        SupportedRegularData S (S.ef ⁻¹' W) V ε →
          RetainedSupportedMinimalOrbitAt hG S (S.ef ⁻¹' W) V aV0 (B₃*ε)) ∧
      RetainedSupportedMovedBackgroundOnGrid hG R.L m₁ R₁ (βb := βb) ∧
      RetainedSupportMovedMinimiserUniformTheoremWith hG R.L m₁ R₁ R₂ aV0 aV1 B₃ C_d C_d' βb δMax
        (RetainedSupportInnerCovariance hG) := by
  let L := R.L
  have hL : 3 ≤ L := R.three_le_L
  obtain ⟨mReg,hReg⟩ := retained_supported_critical_regular_at_least R hG hGc hconn
  let m := max mMin mReg
  obtain ⟨m₁,R₁,ρCore,cBox,BBox,hm,hM,hR₁,_,hcBox,hBBox,hBox,⟨hZero,hBackground⟩,hP36⟩ :=
    retained_plaquette_fields_of_critical_provider_with R hG hGc hconn m
      (fun m₁ R₁ => (∃ ρZero cZero aZero rReal : ℝ, 0 < cZero ∧ 0 < aZero ∧ 0 < rReal ∧
        RetainedSupportedZeroSliceOnDomain hG L m₁ R₁ ρZero cZero aZero rReal) ∧
        RetainedSupportedCriticalBackgroundOnGrid hG L m₁ R₁ (β := βb))
      (fun q _ => retained_critical_supported_uniform_with_zero_slice_and_background_at_exponent R hG hGc hconn q
        hβb hβb')
  obtain ⟨ρZero,cZero,aZero,rReal,hcZero,haZero,hrReal,hZeroAt⟩ := hZero
  obtain ⟨_,_,_,_,_,_,_,_,hSupported,_⟩ :=
    retained_supported_minimal_orbit_from_common_grid R hG hGc hconn m₁ R₁ hM hR₁ ρCore cBox BBox hcBox hBBox
      hBox (hReg m₁ R₁ ((le_max_right _ _).trans hm)) hP36 ρZero cZero aZero rReal hcZero haZero hrReal hZeroAt
  obtain ⟨RMin,aV0,aV1,B₃,hRMin,_,haV0,haV1,hB₃,_,_,_,_,_,_,_,_,_,hOrbit⟩ := hSupported
  let R₂ := max RMin (L*(20+5*R₁)+6)
  have hR₂ : L*(20+5*R₁)+6 ≤ R₂ := le_max_right _ _
  have hFullOrbit (S : SeqDom) (hSL : S.L = L) (hSM : S.mM = m₁) (hSR : R₂ ≤ S.R)
      (hST : 10*S.L^S.mM < S.L^S.mT) (W : Set (Torus[S])) (hW : RetainedSupportWideCollar S m₁ R₂ W)
      (V : LBond S → Matˣ) (ε : ℝ) (hε : 0 ≤ ε) (hε₁ : ε ≤ aV1)
      (hV : ∀ c, V c ∈ G.carrier) (hData : SupportedRegularData S (S.ef ⁻¹' W) V ε) :
      RetainedSupportedMinimalOrbitAt hG S (S.ef ⁻¹' W) V aV0 (B₃*ε) := by
    have hW' : RetainedSupportWideCollar S m₁ RMin W := by
      intro x hx y hy
      have hle : (RMin : ℝ) ≤ R₂ := by exact_mod_cast (show RMin ≤ R₂ from le_max_left _ _)
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity))
        (Lattices.sp_pos S.Lpos 1).le).trans_lt (hW x hx y hy)
    exact (hOrbit S hSL hSM ((le_max_left _ _).trans hSR) hST W hW' V hV ε hε hε₁ hData).orbit hG S W
  have hRec := retained_supported_moved_background_on_critical_grid_with_reconstruction_at_exponent
    R hG hGc hconn hM hR₁ hBackground
  have hChartProvider := hRec.toChart
  have hR₁₂ : R₁ ≤ R₂ := hRMin.trans (le_max_left _ _)
  obtain ⟨δMax,_,hMinimiser⟩ := retained_support_moved_minimiser_from_background_grid_with
    hG hGc hconn hL hM hR₁₂ hR₂ (RetainedSupportInnerCovariance hG) (fun _ _ _ _ _ _ _ _ hr h => h.mono hr)
    haV0 haV1 hB₃ hC_d hC_d' hFullOrbit hRec.toCovariance
  exact ⟨m₁,R₁,R₂,aV0,aV1,B₃,δMax,(le_max_left _ _).trans hm,hM,hR₁,hR₂,haV0,haV1,hB₃,
    ⟨ρZero,cZero,aZero,rReal,hcZero,haZero,hrReal,hZeroAt⟩,hFullOrbit,hChartProvider,hMinimiser⟩

end

end CoreLean.RetainedVariational
