import CoreLean.RetainedSupportMovedRealRegular
import CoreLean.RetainedSupportedInnerRows
import CoreLean.RetainedSupportCovariance
import CoreLean.RetainedSupportedOrbitStep

/-! The real inner and exterior branches of the supported moved minimiser. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge WalkLocal
  PairConcrete BlockFormDirichlet LatticeKappa BlockHolonomies Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows" => (LBond S → Mat)
local notation "Dir[" Ω "]" => (retainedLayerBonds S Ω → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG

/-- The real premise of the moved minimiser at its prescribed inner
reconstruction and explicit exterior move. -/
def RetainedSupportMovedRealAt (hG : G.LieInput) (W : Set Fine) (Ω : Set Torus)
    (hΩ : S.IsWide Ω) (U : Cfg) (V₀ : LBond S → Matˣ)
    (D : Forms → Dir[Ω]) (F₀ : Lie[hG] → Forms) (r aV0 : ℝ) : Prop :=
  ∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lie) →
    let BInt := B - retainedSupportExteriorData W Ω B
    let H := retainedSupportedComparisonSolution hG Ω U V₀ D F₀ BInt
    let Q := constraintChartMove S U H
    let C := constraintChartMove S U (retainedSupportMovedForm hG W Ω hΩ U V₀ D F₀ B)
    (∀ i x, H i x ∈ G.lie) ∧
    (∀ c ∈ retainedLayerBonds S (S.ef '' W), layerData S Q c = retainedBackgroundMovedData V₀ BInt c) ∧
    CriticalField S hG Q ∧ SupportedRegularField S hG W (restrictSupport S W C) aV0

/-- Gauge covariance applies to the restriction of the actual
configuration, and its supported critical equation lifts back. -/
theorem retained_support_moved_gauge_transport (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ S : SeqDom, S.L = L → 4*S.L ≤ S.R*S.L^S.mM →
    ∀ (W : Set (Site (SequenceAverages.N0 S))), SupportCollar S W →
    ∀ {α : ℝ}, 0 ≤ α → α ≤ δ →
    ∀ (Z : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → Matˣ),
      (∀ x, u x ∈ G.carrier) →
      SupportedRegularField S hG W (restrictSupport S W Z) α →
      CriticalField S hG Z →
      SupportedRegularField S hG W (restrictSupport S W (Z.gauge u)) α ∧
        CriticalField S hG (Z.gauge u) := by
  obtain ⟨δ,hδ,hCov⟩ := retained_support_problem_covariance hG hGc hconn L hL
  refine ⟨δ,hδ,?_⟩
  intro T hTL hRM W hW α hα hαδ Z u hu hReg hCrit
  let U := restrictSupport T W Z
  let V := layerData T Z
  have hRM₂ : 2*T.L ≤ T.R*T.L^T.mM := (Nat.mul_le_mul_right T.L (by decide : 2 ≤ 4)).trans hRM
  have hData : U ∈ SupportedDataFibre T W V := by
    intro c hc
    exact support_layerData_local T hW hRM₂ _ Z (support_config_value_on T W Z) c hc
  have hSame : gaugeSupportedConfig T W u U = restrictSupport T W (Z.gauge u) := by
    funext b
    change u b.val.2 * supportedConfigValue T W U b.val.1 b.val.2 *
      (u (b.val.2+unit _ b.val.1))⁻¹ =
        u b.val.2 * Z b.val.1 b.val.2 * (u (b.val.2+unit _ b.val.1))⁻¹
    rw [support_config_value_on T W Z b.val.1 b.val.2 b.property]
  obtain ⟨hMap,_,hCovCrit,_,_⟩ := hCov T hTL hRM W hW α hα hαδ V u hu
  have hMem : U ∈ SupportedDataFibre T W V ∩ {A | SupportedRegularField T hG W A α} := ⟨hData,hReg⟩
  have hReg' := (hMap.1 hMem).2
  have hCrit' := hCovCrit U hMem ((retained_support_critical_iff T hG W hW hRM₂ Z).1 hCrit)
  rw [hSame] at hReg' hCrit'
  exact ⟨hReg',(retained_support_critical_iff T hG W hW hRM₂ (Z.gauge u)).2 hCrit'⟩

omit [NeZero N] in
private theorem support_moved_real_budgets (L : ℕ) {c C δ t aV0 B₆ r₀ gCap lCap : ℝ}
    (hc : 0 < c) (hδ : 0 < δ) (ht : 0 < t) (haV0 : 0 < aV0) (hr₀ : 0 < r₀)
    (hg : 0 < gCap) (hl : 0 < lCap) :
    ∃ r : ℝ, 0 < r ∧ r ≤ r₀ ∧
      (L : ℝ)^2*r ≤ gCap ∧ r ≤ lCap ∧ (B₆+50)*r ≤ min (gCap/4) lCap ∧
      let ρ := B₆*r
      let b := Real.sqrt N*r+10*((L : ℝ)^2*ρ)
      let α := C*b
      ρ < t ∧ Real.sqrt N*r ≤ 1/512 ∧ (L : ℝ)^2*ρ ≤ 1/512 ∧
      b ≤ c ∧ α ≤ δ ∧ Real.sqrt N*α ≤ 1/512 ∧ (L : ℝ)^2*(2*r) ≤ 1/512 ∧
      α+6*(N : ℝ)*(Real.sqrt N*α+10*((L : ℝ)^2*(2*r))) ≤ aV0 := by
  let b₀ := Real.sqrt N+10*((L : ℝ)^2*B₆)
  let α₀ := C*b₀
  let E := α₀+6*(N : ℝ)*(Real.sqrt N*α₀+20*(L : ℝ)^2)
  let p : List (ℝ × ℝ) :=
    [(1,r₀),((L : ℝ)^2,gCap),(1,lCap),(B₆+50,min (gCap/4) lCap),
      (B₆,t),(Real.sqrt N,1/512),((L : ℝ)^2*B₆,1/512),(b₀,c),(α₀,δ),
      (Real.sqrt N*α₀,1/512),(2*(L : ℝ)^2,1/512),(E,aV0)]
  have hp : ∀ q ∈ p, 0 < q.2 := by
    simp only [p,List.mem_cons,List.not_mem_nil,or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> positivity
  have hNear (ps : List (ℝ × ℝ)) (hps : ∀ q ∈ ps, 0 < q.2) :
      ∀ᶠ r in 𝓝 (0 : ℝ), ∀ q ∈ ps, q.1*r < q.2 := by
    induction ps with
    | nil => exact .of_forall (by simp)
    | cons q tail ih =>
      have hq : ∀ᶠ r in 𝓝 (0 : ℝ), q.1*r < q.2 :=
        (continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const
          (by change q.1*0 < q.2; rw [mul_zero]; exact hps q (List.mem_cons_self ..))
      filter_upwards [hq, ih (fun v hv => hps v (List.mem_cons_of_mem _ hv))] with r h₁ h₂
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact h₁
      · exact h₂ v hv
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.1 (hNear p hp)
  let r := ε/2
  have hr : 0 < r := half_pos hε
  have hMem : r ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hr]
    exact half_lt_self hε
  have hAt (k v : ℝ) (hkv : (k,v) ∈ p) : k*r < v := hBall hMem (k,v) hkv
  have hB : Real.sqrt N*r+10*((L : ℝ)^2*(B₆*r)) = b₀*r := by unfold b₀; ring
  have hA : C*(Real.sqrt N*r+10*((L : ℝ)^2*(B₆*r))) = α₀*r := by rw [hB]; unfold α₀; ring
  refine ⟨r,hr,?_,(hAt _ _ (by simp [p])).le,?_,(hAt _ _ (by simp [p])).le,?_⟩
  · simpa only [one_mul] using (hAt 1 r₀ (by simp [p])).le
  · simpa only [one_mul] using (hAt 1 lCap (by simp [p])).le
  dsimp only
  refine ⟨hAt _ _ (by simp [p]), (hAt _ _ (by simp [p])).le, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← mul_assoc]
    exact (hAt _ _ (by simp [p])).le
  · rw [hB]
    exact (hAt _ _ (by simp [p])).le
  · rw [hA]
    exact (hAt _ _ (by simp [p])).le
  · rw [hA,← mul_assoc]
    exact (hAt _ _ (by simp [p])).le
  · calc
      (L : ℝ)^2*(2*r) = (2*(L : ℝ)^2)*r := by ring
      _ ≤ 1/512 := (hAt _ _ (by simp [p])).le
  · rw [hA]
    have h := (hAt E aV0 (by simp [p])).le
    convert h using 1
    unfold E
    ring

/-- The same small data radius gives the inner real phase, its prescribed
rows, and regularity of the joined principal representative. -/
theorem retained_support_moved_real_join_continued (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L)
    {r₀ t B₆ aV0 gCap lCap : ℝ} (hr₀ : 0 < r₀) (ht : 0 < t) (hB₆ : 0 ≤ B₆)
    (haV0 : 0 < aV0) (hg : 0 < gCap) (hl : 0 < lCap) :
    ∃ r : ℝ, 0 < r ∧ r ≤ r₀ ∧ (L : ℝ)^2*r ≤ gCap ∧ r ≤ lCap ∧ (B₆+50)*r ≤ min (gCap/4) lCap ∧
    ∀ S : SeqDom, S.L = L → 5*S.L ≤ S.R*S.L^S.mM →
    ∀ (W : Set (Site (SequenceAverages.N0 S))) (Ω : Set (Tor (ellT S.L S.mT))) (hΩ : S.IsWide Ω),
      SupportCollar S W →
    ∀ (U : Config N (SequenceAverages.N0 S)) (V₀ : LBond S → Matˣ),
    ∀ (D : Form1 N (SequenceAverages.N0 S) → retainedLayerBonds S Ω → Mat)
      (F₀ : lieForms (n := SequenceAverages.N0 S) hG → Form1 N (SequenceAverages.N0 S)) (δ βb B₆' : ℝ),
    LatticeKappa.IsGField G U →
    SupportedRegularField S hG W (restrictSupport S W U) r →
    RetainedCriticalNearbyChartAt S G U t →
    RetainedSupportedInnerBackgroundAt hG Ω U V₀ D F₀ r₀ δ βb B₆ B₆' →
    RetainedSupportedInnerRealPhase hG Ω U V₀ D F₀ r₀ →
    RetainedSupportedInnerRowsAt hG W Ω U V₀ D F₀ r₀ →
    RetainedSupportedInnerBackgroundAt hG Ω U V₀ D F₀ r δ βb B₆ B₆' ∧
      RetainedSupportMovedRealAt hG W Ω hΩ U V₀ D F₀ r aV0 := by
  obtain ⟨c,C,hc,hC,hRegMove⟩ := retained_critical_supported_moved_base_bounds hG hGc L hL
  obtain ⟨δg,hδg,hGauge⟩ := retained_support_moved_gauge_transport hG hGc hconn L hL
  obtain ⟨r,hr,hr₀',hrg,hrl,hrSize,hSmall⟩ :=
    support_moved_real_budgets (N := N) (C := C) (B₆ := B₆) L hc hδg ht haV0 hr₀ hg hl
  obtain ⟨hρt,hrN,hρL,hbc,hαδ,hαN,hrL,hFinal⟩ := hSmall
  refine ⟨r,hr,hr₀',hrg,hrl,hrSize,?_⟩
  intro T hTL hRM W Ω hΩ hW U V₀ D F₀ δ βb B₆' hU hReg hNearby hInner hPhase hRows
  have hRM₄ : 4*T.L ≤ T.R*T.L^T.mM := (Nat.mul_le_mul_right T.L (by decide : 4 ≤ 5)).trans hRM
  have hRM₂ : 2*T.L ≤ T.R*T.L^T.mM := (Nat.mul_le_mul_right T.L (by decide : 2 ≤ 4)).trans hRM₄
  have hBase := retained_support_bounds_of_restriction hG T W U hReg
  refine ⟨⟨hInner.1,fun B hBL hB => hInner.2 B hBL (hB.trans hr₀')⟩,?_⟩
  intro B hB hLie BInt H Q Y
  have hBInt : ‖BInt‖ ≤ ‖B‖ := retained_support_inner_data_norm W Ω B
  have hBInt₀ : ‖BInt‖ < r₀ := (hBInt.trans_lt hB).trans_le hr₀'
  have hBIntLie (d : LBond T) : BInt d ∈ G.lie := by
    classical
    change B d - (if d ∈ retainedLayerBonds T (T.ef '' W) \ retainedLayerBonds T Ω then B d else 0) ∈ G.lie
    split_ifs
    · rw [sub_self]
      exact G.zero_mem_lie
    · simpa only [sub_zero] using hLie d
  obtain ⟨hHP,_,hHReal,hHCrit⟩ := hPhase BInt hBInt₀ hBIntLie
  have hHOff := retained_critical_projection_zero_off T hG (T.ef ⁻¹' Ω) H hHP
  have hHBound := (hInner.2 BInt (fun d => G.lie_subset_lieC (hBIntLie d)) hBInt₀.le).2.2.2.1
  have hCurl : 0 ≤ landauValueNorm (fun _ => 1) (-3) (Ds2 (aC T) U (D1 (aC T) U H)) :=
    landauValueNorm_nonneg (fun _ => 1) (fun _ => zero_le_one) (-3) _
  have hLap : 0 ≤ landauValueNorm (fun _ => 1) (-3) (fun i => Lap (aC T) U (H i)) :=
    landauValueNorm_nonneg (fun _ => 1) (fun _ => zero_le_one) (-3) _
  let ρ := B₆*r
  have hρ : 0 ≤ ρ := mul_nonneg hB₆ hr.le
  have hNorm : landauFieldNorm U (fun _ => 1) H ≤ ρ := by
    have hFirst : landauFieldNorm U (fun _ => 1) H ≤ B₆*‖BInt‖ := by
      linarith only [hCurl,hLap,hHBound]
    exact hFirst.trans (mul_le_mul_of_nonneg_left (hBInt.trans hB.le) hB₆)
  let Z := AverageHolo.moveC U (aC T • H)
  let u := principalAdmissibleTransformation T .mean U Z
  have hZ : IsGField G Z := fun i x => G.carrier.mul_mem
    (RelativeAverage.exp_mem_of_lie G (G.smul_mem_lie (hHReal i x) (a0 T))) (hU i x)
  have hVal : landauValueNorm (fun _ => 1) (-1) H ≤ landauFieldNorm U (fun _ => 1) H :=
    le_max_left _ _
  have hHSmall : landauValueNorm (fun _ => 1) (-1) H < t :=
    (hVal.trans hNorm).trans_lt hρt
  have hu : ∀ x, u x ∈ G.carrier := (hNearby.representative H hHReal hHSmall).1
  have hQ : IsGField G Q := by
    intro i x
    change u x * Z i x * (u (x+unit _ i))⁻¹ ∈ G.carrier
    exact G.carrier.mul_mem (G.carrier.mul_mem (hu x) (hZ i x)) (G.carrier.inv_mem (hu _))
  let b := Real.sqrt N*r+10*((T.L : ℝ)^2*ρ)
  let α := C*b
  have hρL' : (T.L : ℝ)^2*ρ ≤ 1/512 := by rwa [hTL]
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hα : 0 ≤ α := mul_nonneg (zero_le_one.trans hC) hb
  have hbc' : b ≤ c := by dsimp only [b]; rwa [hTL]
  have hαδ' : α ≤ δg := by dsimp only [α,b]; rwa [hTL]
  have hαN' : Real.sqrt N*α ≤ 1/512 := by dsimp only [α,b]; rwa [hTL]
  have hRaw := hRegMove T hTL hRM₄ W W hW Set.Subset.rfl U H r ρ hU hHReal hr.le hρ hNorm
    (fun j hj => (hBase j hj).1) hrN hρL' hbc'
    ((retained_support_critical_iff T hG W hW hRM₂ Z).1 hHCrit)
  have hRawReg := retained_supported_regular_of_base_bounds hG T W Z hZ hRaw
  obtain ⟨hQReg,hQCrit⟩ := hGauge T hTL hRM₄ W hW hα hαδ' Z u hu hRawReg hHCrit
  have hExtSmall : (T.L : ℝ)^2*(2*‖B‖) ≤ 1/512 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB.le (by norm_num)) (sq_nonneg (T.L : ℝ))).trans
      (by rwa [hTL])
  have hJoined := retained_support_moved_real_regular hG W Ω hΩ hRM U B hLie H hHOff hα hαN' hExtSmall hQ hQReg
  have hAtRadius : α+6*(N : ℝ)*(Real.sqrt N*α+10*((T.L : ℝ)^2*(2*r))) ≤ aV0 := by
    dsimp only [α,b]
    rwa [hTL]
  have hLast : α+6*(N : ℝ)*(Real.sqrt N*α+10*((T.L : ℝ)^2*(2*‖B‖))) ≤ aV0 := by
    have hN : 10*((T.L : ℝ)^2*(2*‖B‖)) ≤ 10*((T.L : ℝ)^2*(2*r)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB.le (by norm_num)) (sq_nonneg (T.L : ℝ)))
        (by norm_num)
    have hCoef : 0 ≤ 6*(N : ℝ) := by positivity
    have hBand := add_le_add (le_refl (Real.sqrt N*α)) hN
    exact (add_le_add (le_refl α) (mul_le_mul_of_nonneg_left hBand hCoef)).trans hAtRadius
  exact ⟨hHReal,hRows B (hB.trans_le hr₀') hLie,hQCrit,
    retained_supported_regularField_mono hG T W (restrictSupport T W Y) hLast hJoined⟩

/-- The same small data radius gives the inner real phase, its prescribed
rows, and regularity of the joined principal representative. -/
theorem retained_support_moved_real_join (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L)
    {r₀ t B₆ aV0 gCap lCap : ℝ} (hr₀ : 0 < r₀) (ht : 0 < t) (hB₆ : 0 ≤ B₆)
    (haV0 : 0 < aV0) (hg : 0 < gCap) (hl : 0 < lCap) :
    ∃ r : ℝ, 0 < r ∧ r ≤ r₀ ∧ (L : ℝ)^2*r ≤ gCap ∧ r ≤ lCap ∧ (B₆+50)*r ≤ min (gCap/4) lCap ∧
    ∀ S : SeqDom, S.L = L → 5*S.L ≤ S.R*S.L^S.mM →
    ∀ (W : Set (Site (SequenceAverages.N0 S))) (Ω : Set (Tor (ellT S.L S.mT))) (hΩ : S.IsWide Ω),
      SupportCollar S W →
    ∀ (U₀ : SupportedConfig S W N) (V₀ : LBond S → Matˣ),
    ∀ (D : Form1 N (SequenceAverages.N0 S) → retainedLayerBonds S Ω → Mat)
      (F₀ : lieForms (n := SequenceAverages.N0 S) hG → Form1 N (SequenceAverages.N0 S)) (δ βb B₆' : ℝ),
    let U := supportedConfigValue S W U₀
    SupportedRegularField S hG W U₀ r →
    RetainedCriticalNearbyChartAt S G U t →
    RetainedSupportedInnerBackgroundAt hG Ω U V₀ D F₀ r₀ δ βb B₆ B₆' →
    RetainedSupportedInnerRealPhase hG Ω U V₀ D F₀ r₀ →
    RetainedSupportedInnerRowsAt hG W Ω U V₀ D F₀ r₀ →
    RetainedSupportedInnerBackgroundAt hG Ω U V₀ D F₀ r δ βb B₆ B₆' ∧
      RetainedSupportMovedRealAt hG W Ω hΩ U V₀ D F₀ r aV0 := by
  obtain ⟨r,hr,hr₀',hrg,hrl,hrSize,hJoin⟩ :=
    retained_support_moved_real_join_continued hG hGc hconn L hL hr₀ ht hB₆ haV0 hg hl
  refine ⟨r,hr,hr₀',hrg,hrl,hrSize,?_⟩
  intro S hSL hRM W Ω hΩ hW U₀ V₀ D F₀ δ βb B₆' U hReg hNearby hInner hPhase hRows
  have hU := supportedConfigValue_isGField S G W U₀ hReg.1
  have hRegU : SupportedRegularField S hG W (restrictSupport S W U) r := by
    change SupportedRegularField S hG W (restrictSupport S W (supportedConfigValue S W U₀)) r
    rwa [support_config_restrict]
  exact hJoin S hSL hRM W Ω hΩ hW U V₀ D F₀ δ βb B₆' hU hRegU hNearby hInner hPhase hRows

end

end CoreLean.RetainedVariational
