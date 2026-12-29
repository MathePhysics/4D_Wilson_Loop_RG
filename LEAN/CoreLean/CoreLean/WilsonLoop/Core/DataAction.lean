module

public import CoreLean.NearActionAnalytic
public import CoreLean.NearDataPoint
public import CoreLean.RAF14
public import CoreLean.RetainedFluctuationCoordinates
public import CoreLean.RetainedSupportMovedMinimiser
public import CoreLean.WilsonLoop.Core.BackgroundField
public import CoreLean.WilsonLoop.Core.LandauLinePairDomain
public import CoreLean.WilsonLoop.Lattice.WeightedAction

/-!
# Least action on a support as a function of the data

## Main definitions and statements

* `supportActionC` is the complex action on the plaquettes of a support.
* `dataAction` is the increment `Φ` of Core `eq:data-action`. For the fluctuation of the
  supported moved minimiser it is holomorphic and gives the difference of the two minima on
  real rows (`RetainedSupportMovedMinimiserAt.dataAction_eq`, Core `lem:data-action`(i)).
* `fderiv_dataAction` computes its derivative when the fluctuation derivative vanishes on
  scale-zero bonds (Core `lem:data-action`(ii)).
* `RetainedSupportMovedMinimiserAt.fderiv_movedForm_of_scale_pos` verifies this vanishing and
  transfers the inner derivative estimate to the full supported move.

## Implementation notes

The row variables are matrices as in `rowPolydiscC`. The analytic extension to ambient matrices
lets us use the Fréchet derivative even on the boundary. The action uses only plaquettes of
the support. In the derivative, the other plaquettes are constant on the tangent line.
The adjoint average in the Core's pairing acts on the current here (`gradAction`).

## References

Core, `lem:action`, `eq:action-expansion`, `lem:support-moved-minimiser`, `lem:data-action`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SequenceAverages SequenceIndex LatticePaths PairConcrete WalkLocal
  BlockFormDirichlet WilsonLoop
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} {S : SeqDom} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Rows" => (LBond S → Mat)

open Classical in
/-- The complex action `A_W` of Core `eq:data-action`, with plaquette weight `1` on `W`. -/
def supportActionC (W : Set Fine) (U : Cfg) : ℂ :=
  plaquetteAction (fun p ↦ if PlaqIn W p.2.1 p.2.2 p.1 then 1 else 0) U

/-- The complex gauge invariance of `A_W` (Core `lem:action`(ii)). -/
theorem supportActionC_gauge (W : Set Fine) (U : Cfg) (u : Fine → Matˣ) :
    supportActionC W (U.gauge u) = supportActionC W U :=
  plaquetteAction_gauge _ U u

/-- On gauge fields the complex action agrees with the real supported action
(Core `lem:action`(i), `thm:support`). -/
theorem supportActionC_eq [NeZero N] (W : Set Fine) (U : Cfg)
    (hU : ∀ b, restrictSupport S W U b ∈ G.carrier) :
    supportActionC W U = (supportAction S W (restrictSupport S W U) : ℂ) := by
  classical
  let V := supportedConfigValue S W (restrictSupport S W U)
  have hV := (supportedConfigValue_isGField S G W _ hU).gauge
  unfold supportActionC plaquetteAction supportAction
  simp only [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun μ _ ↦
    Finset.sum_congr rfl fun ν _ ↦ ?_
  by_cases h : μ < ν ∧ PlaqIn W μ ν x
  · have hp := support_plaq_local S V U μ ν x fun b hb ↦
      support_config_value_on S W U b.1 b.2 ((supportPlaquetteLinks_inside S W μ ν x).mpr h.2 hb)
    have he : actionTerm V μ ν x = actionTerm U μ ν x := by rw [actionTerm, actionTerm, hp]
    simp only [ite_eq_left h, ite_eq_left h.1, ite_eq_left h.2, Complex.ofReal_one, one_mul, ← he]
    exact Complex.ext rfl (im_actionTerm_eq_zero (plaq_mem_unitary hV μ ν x))
  · by_cases hμ : μ < ν
    · simp [hμ, show ¬PlaqIn W μ ν x from fun hp ↦ h ⟨hμ, hp⟩]
    · simp [hμ]

/-- The action increment of Core `eq:data-action` for a fluctuation `φ(B) = 𝓗(𝔟_B)`. -/
def dataAction (W : Set Fine) (U : Cfg) (φ : Rows → Forms) (B : Rows) : ℂ :=
  supportActionC W (expMul (aC S) (φ B) U) - supportActionC W U

variable {W : Set (Site (SequenceAverages.N0 S))} {U : Config N (SequenceAverages.N0 S)}
  {φ : (LBond S → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 S)}
  {B : (LBond S → Matrix (Fin N) (Fin N) ℂ)}

/-- Normalisation at unchanged data (Core `eq:data-action`). -/
@[simp] theorem dataAction_zero (W : Set Fine) (U : Cfg) (hφ : φ 0 = 0) :
    dataAction W U φ 0 = 0 := by
  rw [dataAction, hφ, expMul_eq_moveC, smul_zero, RelativeAverage.moveC_zero, sub_self]

/-- Holomorphy in the fluctuation (Core `lem:action`(iii)). -/
theorem analyticAt_supportActionC_expMul (W : Set Fine) (U : Cfg) (A : Forms) :
    AnalyticAt ℂ (fun X ↦ supportActionC W (expMul (aC S) X U)) A := by
  classical
  unfold supportActionC plaquetteAction
  refine Finset.analyticAt_fun_sum _ fun x _ ↦ Finset.analyticAt_fun_sum _ fun μ _ ↦
    Finset.analyticAt_fun_sum _ fun ν _ ↦ ?_
  split_ifs
  all_goals first | exact analyticAt_const.mul (analyticAt_actionTerm_expMul _ _ _ _ _ _)
                  | exact analyticAt_const

/-- Holomorphy of the least action in the data (Core `lem:data-action`(i)). -/
theorem analyticAt_dataAction (W : Set Fine) (U : Cfg) (hφ : AnalyticAt ℂ φ B) :
    AnalyticAt ℂ (dataAction W U φ) B :=
  ((analyticAt_supportActionC_expMul W U (φ B)).comp hφ).sub analyticAt_const

variable [NeZero N] {hG : G.LieInput} {Ω : Set (Tor (ellT S.L S.mT))} {hΩ : S.IsWide Ω}
  {V : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {D : Form1 N (SequenceAverages.N0 S) → retainedLayerBonds S Ω → (Matrix (Fin N) (Fin N) ℂ)}
  {F : lieForms (n := SequenceAverages.N0 S) hG → Form1 N (SequenceAverages.N0 S)} {r a C : ℝ}

/-- At real rows, a minimiser exists for the moved data and `Φ` gives the difference of
the actions for **any** such minimiser (Core `lem:data-action`(i)). -/
theorem RetainedSupportMovedMinimiserAt.dataAction_eq
    (h : RetainedSupportMovedMinimiserAt hG W Ω hΩ U V D F r a C)
    (hU : SupportedMinimalField S hG W a V (restrictSupport S W U))
    (hB : ∀ c, B c ∈ G.lie) (hr : ‖B‖ < r) :
    let M := SupportedMinimalField S hG W a (retainedBackgroundMovedData V B)
    (∃ X, M X) ∧ ∀ X, M X →
      dataAction W U (retainedSupportMovedForm hG W Ω hΩ U V D F) B =
        ((supportAction S W X - supportAction S W (restrictSupport S W U) : ℝ) : ℂ) := by
  obtain ⟨_, _, _, _, _, _, _, _, hm, _⟩ :=
    h.2.2 B hr (fun c ↦ GaugeGroup.lie_subset_lieC (hB c))
  obtain ⟨_, _, _, hY⟩ := hm hB
  refine ⟨⟨_, hY⟩, fun X hX ↦ ?_⟩
  have he := le_antisymm (hY.2.2 X hX.1 hX.2.1) (hX.2.2 _ hY.1 hY.2.1)
  have hval := supportActionC_eq W _ (G := G) hY.2.1.1
  rw [supportActionC_gauge, he] at hval
  rw [dataAction, expMul_eq_moveC, hval, supportActionC_eq W U hU.2.1.1, Complex.ofReal_sub]

/-- The supported action and the action change by the same amount between configurations
which agree on the links of every plaquette not in the support (Core `lem:data-action`). -/
theorem supportActionC_sub_of_eq_off (U V : Cfg)
    (he : ∀ μ ν x, ¬PlaqIn W μ ν x → ∀ b ∈ supportPlaquetteLinks S μ ν x, V b.1 b.2 = U b.1 b.2) :
    supportActionC W V - supportActionC W U = action V - action U := by
  classical
  simp only [supportActionC, plaquetteAction, action, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun μ _ ↦
    Finset.sum_congr rfl fun ν _ ↦ ?_
  by_cases hp : PlaqIn W μ ν x
  · simp [hp]
  · simp [hp, actionTerm, support_plaq_local S V U μ ν x (he μ ν x hp)]

/-- The discarded plaquettes have constant action along variations on the active bonds
(Core `lem:data-action`(ii), complex version of `supportAction_offset_of_eq_off_active`). -/
theorem supportActionC_sub_of_eq_off_active (hW : SupportCollar S W) (U V : Cfg)
    (he : ∀ μ x, (μ, x) ∉ supportInteriorBonds S → V μ x = U μ x) :
    supportActionC W V - supportActionC W U = action V - action U :=
  supportActionC_sub_of_eq_off U V fun μ ν x hp b hb ↦
    he b.1 b.2 (supportPlaquetteLinks_off_active S hW μ ν x hp b hb)

/-- The derivative of `Φ` is the current paired with the background derivative, with the
differential of the exponential transferred to the current (Core `lem:data-action`(ii),
`eq:action-expansion`). -/
theorem fderiv_dataAction (hG : G.LieInput) (hW : SupportCollar S W)
    (hU : ∀ μ x, U μ x ∈ G.complexified) (hφ : AnalyticAt ℂ φ B)
    (hA : ∀ μ x, φ B μ x ∈ G.lieC) (δ : Rows)
    (hK : ∀ μ x, fderiv ℂ φ B δ μ x ∈ G.lieC)
    (hz : ∀ μ x, (μ, x) ∉ supportInteriorBonds S → fderiv ℂ φ B δ μ x = 0) :
    fderiv ℂ (dataAction W U φ) B δ =
      pair1 (aC S) (fderiv ℂ φ B δ) (gradAction (aC S) hG U (φ B)) := by
  let K := fderiv ℂ φ B δ
  let A := φ B
  let f (X : Forms) := supportActionC W (expMul (aC S) X U)
  have hf := (analyticAt_supportActionC_expMul W U A).differentiableAt.hasFDerivAt
  have hd := ((hf.comp B hφ.differentiableAt.hasFDerivAt).sub_const (supportActionC W U))
  rw [show fderiv ℂ (dataAction W U φ) B δ = fderiv ℂ f A K from
    DFunLike.congr_fun hd.fderiv δ]
  have hl : HasDerivAt (fun z : ℂ ↦ A + z • K) K 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const K).const_add A
  have ht := hf.comp_hasDerivAt_of_eq 0 hl (by simp)
  have h := hasDerivAt_action_add (aC S) hG (aC_ne S) hU hA hK
  apply (ht.sub_const (f A)).unique
  apply (h.sub_const (action (expMul (aC S) A U))).congr_of_eventuallyEq
  refine Filter.Eventually.of_forall fun z ↦ supportActionC_sub_of_eq_off_active hW _ _ ?_
  intro μ x hx
  simp [expMul, K, hz μ x hx]

open Filter SequenceOperators
open scoped Topology

/-- The zero-layer data determine the move on every inactive supported link, since the
axial gauge transformation is the identity at both ends (Core `lem:data-action`(ii)). -/
private theorem movedForm_eq_off_active
    (h : RetainedSupportMovedMinimiserAt hG W Ω hΩ U V D F r a C)
    {B' : Rows} (hB : ∀ c, B c ∈ G.lieC) (hr : ‖B‖ < r)
    (hB' : ∀ c, B' c ∈ G.lieC) (hr' : ‖B'‖ < r)
    (hsmall : C * ‖B‖ < Real.log 2) (hsmall' : C * ‖B'‖ < Real.log 2)
    (he : ∀ c : LBond S, c.scale = 0 → B' c = B c)
    (μ : Fin 4) (x : Fine) (hx : (μ, x) ∉ supportInteriorBonds S)
    (hw : (μ, x) ∈ supportBondSet S W) :
    retainedSupportMovedForm hG W Ω hΩ U V D F B' μ x =
      retainedSupportMovedForm hG W Ω hΩ U V D F B μ x := by
  let c := supportZeroBond S μ x hx
  let A := retainedSupportMovedForm hG W Ω hΩ U V D F
  have hc : c ∈ retainedLayerBonds S (S.ef '' W) := by
    apply (support_zero_row_retained S c rfl).mpr
    change (μ, crd S 0 (S.ef x)) ∈ supportBondSet S W
    rwa [crd_zero_emb]
  have link (P : Rows) (hp : ∀ d, P d ∈ G.lieC) (hn : ‖P‖ < r)
      (hs : C * ‖P‖ < Real.log 2) :
      ‖aC S • A P μ x‖ < Real.log 2 ∧
      expU (Complex.I • (aC S • A P μ x)) * U μ x = expU (Complex.I • P c) * V c := by
    obtain ⟨_, _, _, hu, _, hb, _, hd, _⟩ := h.2.2 P hn hp
    constructor
    · rw [RetainedSmallField.norm_aC_smul]
      exact (mul_norm_le_backgroundFieldNorm (a0_le_vectorBlockSpacing S x) μ).trans_lt
        (lt_of_le_of_lt hb hs)
    · have hd' := hd c hc
      rw [support_layerData_exterior] at hd'
      beta_reduce at hu hd'
      rw [Config.gauge, hu x (fun h ↦ hx (.inl h)),
        hu _ (fun h ↦ hx (.inr h)), one_mul, inv_one, mul_one] at hd'
      exact hd'
  obtain ⟨hn, hv⟩ := link B hB hr hsmall
  obtain ⟨hn', hv'⟩ := link B' hB' hr' hsmall'
  rw [he c rfl] at hv'
  exact smul_right_injective _ (aC_ne S)
    (RetainedUnit.exp_I_inj hn' hn (congrArg Units.val (mul_right_cancel (hv'.trans hv.symm))))

/-- For a single row above scale zero the explicit exterior move has zero derivative.
The interior derivative retains its decay and vanishes on all inactive bonds
(Core `lem:support-moved-minimiser`, `eq:background-derivative`, `lem:data-action`(ii)). -/
theorem RetainedSupportMovedMinimiserAt.fderiv_movedForm_of_scale_pos
    (h : RetainedSupportMovedMinimiserAt hG W Ω hΩ U V D F r a C)
    {δ₂ β B₆ B₆' : ℝ} (hi : RetainedSupportedInnerBackgroundAt hG Ω U V D F r δ₂ β B₆ B₆')
    (hΩW : S.ef ⁻¹' Ω ⊆ W) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hB : ∀ c, B c ∈ G.lieC) (hr : ‖B‖ < r) (hs : C * ‖B‖ < Real.log 2)
    {c : LBond S} (hc : 0 < c.scale) {δ : Rows}
    (hδ : ∀ d, δ d ∈ G.lieC) (hsupp : ∀ d ≠ c, δ d = 0) :
    let K := fderiv ℂ (retainedSupportMovedForm hG W Ω hΩ U V D F) B δ
    (∀ μ x, K μ x ∈ G.lieC) ∧ (∀ μ x, (μ, x) ∉ supportInteriorBonds S → K μ x = 0) ∧
    RetainedBackgroundDerivativeBounds U c δ₂ β B₆ B₆' ‖δ‖ K := by
  classical
  let A := retainedSupportMovedForm hG W Ω hΩ U V D F
  let I := retainedSupportedComparisonSolution hG Ω U V D F
  let P := B - retainedSupportExteriorData W Ω B
  let K := fderiv ℂ I P δ
  have hn := (retained_support_inner_data_norm W Ω B).trans_lt hr
  have hp (d) : P d ∈ G.lieC := by
    simp only [P, Pi.sub_apply, retainedSupportExteriorData]
    split_ifs
    · rw [sub_self]
      exact (G.lieCSubmodule hG).zero_mem
    · simpa only [sub_zero] using hB d
  have line (X : Rows) : HasDerivAt (fun z : ℂ ↦ X + z • δ) δ 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const δ).const_add X
  have mem (X : Rows) (hX : ∀ d, X d ∈ G.lieC) (z : ℂ) (d) : (X + z • δ) d ∈ G.lieC :=
    (G.lieCSubmodule hG).add_mem (hX d) ((G.lieCSubmodule hG).smul_mem z (hδ d))
  obtain ⟨ha, _, _, _, hd⟩ := hi.2 P hp hn.le
  have hk : HasDerivAt (fun z : ℂ ↦ I (P + z • δ)) K 0 :=
    ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line P) (by simp)
  have hproj : piF1 hG (S.ef ⁻¹' Ω) K = K := by
    apply (retained_supported_background_derivative_phase hG Ω U _ K hk _).1
    filter_upwards [(line P).continuousAt.norm.eventually (gt_mem_nhds (by simpa using hn))]
      with z hz
    have h' := hi.2 _ (mem P hp z) hz.le
    exact ⟨h'.2.1, h'.2.2.1⟩
  have he (z : ℂ) (d : LBond S) (hd : d.scale = 0) : (B + z • δ) d = B d := by
    have hdc : d ≠ c := by rintro rfl; omega
    simp [hsupp d hdc]
  have hline : HasDerivAt (fun z : ℂ ↦ A (B + z • δ)) K 0 := by
    apply (hk.add_const (retainedSupportExteriorForm W Ω hΩ B)).congr_of_eventuallyEq
    refine Eventually.of_forall fun z ↦ ?_
    have hE : retainedSupportExteriorData W Ω (B + z • δ) = retainedSupportExteriorData W Ω B := by
      funext d
      simp only [retainedSupportExteriorData]
      split_ifs with hrow
      · apply he z d
        by_contra h0
        exact hrow.2 (retained_of_scale_pos S Ω hRM (retained_nested_wide_margin Ω hΩ)
          d (Nat.pos_of_ne_zero h0))
      · rfl
    have hF : retainedSupportExteriorForm W Ω hΩ (B + z • δ) =
        retainedSupportExteriorForm W Ω hΩ B := by
      funext i x
      simp only [retainedSupportExteriorForm]
      split_ifs
      · rw [he z _ rfl]
      · rfl
    simp only [A, retainedSupportMovedForm, hE, hF, add_sub_right_comm, P, I]
  have hA := (h.2.2 B hr hB).1.differentiableAt.hasFDerivAt
  have hK := (hA.comp_hasDerivAt_of_eq 0 (line B) (by simp)).unique hline
  dsimp only
  rw [hK]
  refine ⟨?_, ?_, hd c δ hδ hsupp⟩
  · intro μ x
    rw [← hproj]
    simp only [piF1, LinearMap.coe_mk, AddHom.coe_mk, Set.indicator_apply]
    split_ifs
    · exact proj_mem hG _
    · exact (G.lieCSubmodule hG).zero_mem
  · intro μ x hx
    by_cases hw : (μ, x) ∈ supportBondSet S W
    · have hl := hasDerivAt_pi.mp (hasDerivAt_pi.mp hline μ) x
      apply hl.unique
      apply (hasDerivAt_const (0 : ℂ) (A B μ x)).congr_of_eventuallyEq
      have ht := (line B).continuousAt.norm
      filter_upwards [ht.eventually (gt_mem_nhds (by simpa using hr)),
        (ht.const_mul C).eventually (gt_mem_nhds (by simpa using hs))] with z hz hz'
      exact movedForm_eq_off_active h hB hr (mem B hB z) hz hs hz' (he z) μ x hx hw
    · have hxs : x ∉ bondsOf (S.ef ⁻¹' Ω) μ := fun hy ↦ hw ⟨hΩW hy.1, hΩW hy.2⟩
      rw [← hproj]
      simp [piF1, hxs]

end CoreLean.RetainedVariational
