module

public import CoreLean.WilsonLoop.Core.FreeActionStationary
public import CoreLean.WilsonLoop.Core.LabelDataAverages
public import CoreLean.WilsonLoop.Core.LabelDataOrders
public import CoreLean.WilsonLoop.Core.LabelDataZeroCoordinates
public import CoreLean.WilsonLoop.Core.StageActionSupport
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.LocalExtrOfReal

/-!
# The action of the first configuration of the label is stationary in the coordinates of the stages

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `prop:wilson-local-complex`, Step B, (B1)(i): the
sum over the plaquettes in `X` of the first order of the action of `c^{(0)}_X` in the directions
`δB_j`, at `B = 0`, vanishes, for all data `𝖵^{(N)}_X` of the last stage, also for the complex ones.

For data with values in `G` the configurations `c^{(0)}_X[B]` all lie in `𝔙_X(𝖵^{(N)}_X)`, and at
`B = 0` one has the minimal configuration for `𝖵^{(N)}_X`; so the action has a local minimum there.
The first order is a holomorphic function of the data and vanishes at those with values in `G`.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.exists_isLocalMin_action_realLabelConfig`: the minimum.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_hasFDerivAt_action_pairLabelConfig`: the
  first order at complex data.

## References

* Core, `prop:wilson-local-complex`, `def:label-data`, `lem:label-data-complex`, `thm:minimiser`(i),
  `thm:fluctuation-coordinates`(i).
-/

@[expose] public section

open Finset Filter Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup SupportField RetainedVariational AverageHolo

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Data with values in `G` -/

/-- **At real data the action of `c^{(0)}_X` has a local minimum at `B = 0`** (Core,
`prop:wilson-local-complex`, Step B, (B1)(i)).  There is `c > 0`, depending on `G`, `r_G` and `L`
only, with the following property.  Let `thm:minimiser` hold at the numbers of the tests, let `V` be
data with values in `G`, and let `B(p)` be a family of coordinates with `B(p₀) = 0` such that near
`p₀` the data of every stage are regular on `X` with a constant `0 ≤ a ≤ a^v_1`, `B₃a ≤ c`,
`‖B_j(p)‖_∞ ≤ c`, and `c^{(0)}_X[B(p)]` is continuous at `p₀`.  Then `p ↦ A_X(c^{(0)}_X[B(p)])` has
a local minimum at `p₀`. -/
theorem Label.IsSmallOld.exists_isLocalMin_action_realLabelConfig (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {K : MinimiserConstants G r L} {eMc : ℕ} {C : CubeSystem}
      {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc → ∀ {n : ℕ} {ℓ : Label C n}
      {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
      (hL : 28 ≤ C.L) {V : Data G C.toScales} {a : ℝ}, 0 ≤ a → a ≤ K.a₁v → K.B₃ * a ≤ c →
      ∀ {E : Type*} [TopologicalSpace E] {B : E → ℓ.StageCoordinates P X 𝔫.cubeTest.hG} {p₀ : E},
      B p₀ = (fun _ _ ↦ 0) →
      (∀ᶠ p in 𝓝 p₀, (∀ m, P.oldOrder n + m ≤ n → IsRegularData 𝔫.cubeTest.hr
        (hX.stageLocalSeq hL 𝔫 m) (ℓ.componentSupport X)
          (hX.realLabelData hL 𝔫 V (B p) m) a) ∧ ∀ m hm, ‖(B p).toForms m hm‖ ≤ c) →
      ContinuousAt (fun p ↦ hX.realLabelConfig hL 𝔫 V (B p) 0) p₀ →
      IsLocalMin (fun p ↦ (hX.realLabelConfig hL 𝔫 V (B p) 0).action) p₀ := by
  obtain ⟨c₁, hc₁, hmem⟩ := exists_realLabelConfig_mem_fieldsWithData hr L
  obtain ⟨c₂, hc₂, hzero⟩ := exists_realLabelConfig_eq_succ hr hG L
  refine ⟨min c₁ c₂, by positivity, ?_⟩
  intro K eMc C 𝔫 hS n ℓ P X hX hL V a ha haK hac E _ B p₀ hB₀ hreg hcont
  obtain ⟨hac₁, hac₂⟩ := le_min_iff.1 hac
  have hdepth : P.oldOrder n + P.depth = n := Nat.sub_add_cancel hX.isActive.depth_lt.le
  have H := hS.minimiserHyp_stageLocalSeq hX hL P.depth
  have hreg₀ := hreg.self_of_nhds.1
  have hlast (p : E) : hX.realLabelData hL 𝔫 V (B p) P.depth = V :=
    hX.realLabelData_of_not_lt hL 𝔫 (by omega)
  -- at `p₀` the configuration is that of the last stage
  have hU₀ : hX.realLabelConfig hL 𝔫 V (B p₀) 0 = hX.localMinimiser hL 𝔫 P.depth V := by
    have key : ∀ m ≤ P.depth, hX.realLabelConfig hL 𝔫 V (B p₀) m =
        hX.localMinimiser hL 𝔫 P.depth V := fun m hm ↦ by
      induction hm using Nat.decreasingInduction with
      | self => rw [realLabelConfig, hlast]
      | of_succ m hm ih =>
        rw [← ih]
        exact hzero hS (by omega) ha haK hac₂ (hreg₀ (m + 1) (by omega))
          ((hreg₀ m (by omega)).mono haK) (by rw [hB₀])
    exact key 0 (Nat.zero_le _)
  have hV := hreg₀ P.depth hdepth.le
  rw [hlast] at hV
  have hmin := H.isMinimal_axialMinimiser 𝔫.𝔱 (hV.mono (haK.trans hS.a₁v_eq.ge))
  rw [← H.toMinimiserUniquenessHyp.measurableAxialMinimiser_eq] at hmin
  have hreg' := (localMinimiser_mem_regularFields_inter_fieldsWithData hS hX hL ha haK hV).1
  -- near `p₀` the configurations satisfy the constraints of the problem for `V`
  have hnear : ∀ᶠ p in 𝓝 p₀, hX.realLabelConfig hL 𝔫 V (B p) 0 ∈
      regularFields (hX.stageLocalSeq hL 𝔫 P.depth) (ℓ.componentSupport X)
        𝔫.cubeTest.hG 𝔫.cubeTest.a₀v := by
    exact hcont.eventually (eventually_mem_regularFields_of_lt (Set.mem_of_eq_of_mem hU₀ hreg')
      ((K.B₃_mul_lt_a₀v haK).trans_eq hS.a₀v_eq.symm))
  filter_upwards [hnear, hreg] with p hp hp'
  have hdata := hmem hS hX hL ha haK hac₁ hp'.1 (fun m hm ↦ (hp'.2 m hm).trans (min_le_left _ _))
    (Nat.zero_le P.depth) hdepth.le
  rw [hlast] at hdata
  rw [hU₀]
  exact hmin.2 ⟨hp, hdata⟩

/-! ### Complex data -/

section Coordinates

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {hG : G.LieInput}

omit [NeZero N] [CompactSpace G.carrier] in
/-- The forms of coordinates with values in `𝔤`, read as complex coordinates. -/
theorem Label.ComplexStageCoordinates.toForms_smul_toLieC (t : ℝ)
    (β : (j : Finset.Ico (P.oldOrder n) n) →
      (ℓ.stageCoordinateSets P X j (Finset.mem_Ico.mp j.2).2).starBonds → LieSpace hG) :
    Label.ComplexStageCoordinates.toForms (ℓ := ℓ) (P := P) (X := X) (hG := hG)
        ((t : ℂ) • fun j b ↦ LieSpace.toLieC hG (β j b)) =
      Label.StageCoordinates.toForms (ℓ := ℓ) (P := P) (X := X) (hG := hG) fun m hm b ↦
        t • β ⟨P.oldOrder n + m, Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, hm⟩⟩ b := by
  funext m hm μ x
  simp only [toForms, StageCoordinates.toForms, lieForm, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with h
  · rw [extendLieC_apply_of_mem _ h, map_smul]
    exact Complex.coe_smul t _
  · exact extendLieC_apply_of_notMem _ h

end Coordinates

omit [NeZero N] [CompactSpace G.carrier] in
/-- A family of fields on a support is continuous if its values are. -/
theorem SupportField.continuousAt_of_forall {m : ℕ} [NeZero m] {W : Finset (Site m)} {E : Type*}
    [TopologicalSpace E] {U : E → SupportField G W} {p₀ : E}
    (h : ∀ b, ContinuousAt (fun p ↦ ((U p b : GLN) : Mat)) p₀) : ContinuousAt U p₀ :=
  continuousAt_pi.2 fun b ↦ Topology.IsInducing.subtypeVal.continuousAt_iff.2
    (isInducing_units_val.continuousAt_iff.2 (h b))

variable {L : ℕ}

/-- **The first order of the action of `c^{(0)}_X` in the coordinates of the stages vanishes at
`B = 0`, for all complex data of the last stage** (Core, `prop:wilson-local-complex`, Step B,
(B1)(i)): for the mean transports there are `K_⋄ ≥ 1` and `c₀ > 0`, and for every `a > 0` with
`2a ≤ c₀` a number `c_⋄ > 0`, chosen before the lattice, the label and the fields, with the
following property.  Let the data at the real centre `Z` be regular with the constant `2a` at every
stage, and its coordinates at most `y > 0`, `K_⋄^N y ≤ c_⋄`.  Let the data `W` of the last stage be
a move of those of the centre by at most `y`.  Then `A ↦ A_X(c^{(0)}_X[W, A])`, a holomorphic
function of the coordinates `A = (g_jB_j)_j` with values in `𝔤^c` near `0`, has the derivative `0`
at `A = 0`.  The sum is over all plaquettes of `X`, with the weight `1`. -/
theorem HasSupportMovedMinimiser.exists_hasFDerivAt_action_pairLabelConfig {K : MinimiserConstants
    G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers} {eMc : ℕ}
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) :
    ∃ Kc c₀ : ℝ, 1 ≤ Kc ∧ 0 < c₀ ∧ ∀ a : ℝ, 0 < a → 2 * a ≤ c₀ →
      ∃ c : ℝ, 0 < c ∧ ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P X} {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG},
      hX.IsRegularCentre hL 𝔫 Kd (2 * a) Z →
      ∀ {y : ℝ}, 0 < y → Kc ^ P.depth * y ≤ c → (∀ m hm, ‖Z.coord.toForms m hm‖ ≤ y) →
      ∀ {W : ComplexData N C.toScales},
      (∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi)
        (Z.data.toComplex i) y (W i)) →
      HasFDerivAt (fun A : ℓ.ComplexStageCoordinates P X 𝔫.cubeTest.hG ↦
        plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) 1
          (hX.pairLabelConfig hL 𝔫 Z W A.toForms 0)) (0 : _ →L[ℂ] ℂ) 0 := by
  obtain ⟨Kc, Cgm, c₁, hKc, -, hc₁, hrec⟩ := hS.exists_isMovedStage
  replace hrec := @hrec eMc hMc
  obtain ⟨c₂, A₀, hc₂, hA₀, hreal⟩ := hS.exists_pairLabelData_eq_of_isMoveOn
  replace hreal := @hreal eMc hMc
  obtain ⟨c₃, hc₃, hmin⟩ := Label.IsSmallOld.exists_isLocalMin_action_realLabelConfig hr hG L
  have hA₀' : 0 < A₀ := by linarith
  have hB₃ := K.B₃_pos
  have ha₁ := K.a₁v_pos
  have hCd' := Kd.Cd'_pos
  refine ⟨Kc, min (min c₁ (K.a₁v / Kd.Cd')) (min c₂ (min (K.a₁v / A₀) (c₃ / (K.B₃ * A₀)))), hKc,
    by positivity, fun a ha hac ↦ ?_⟩
  simp only [le_min_iff] at hac
  obtain ⟨⟨hac₁, haK⟩, hac₂, hac₃, hac₄⟩ := hac
  rw [le_div_iff₀' hCd'] at haK
  rw [le_div_iff₀' hA₀'] at hac₃
  rw [le_div_iff₀' (by positivity), mul_assoc] at hac₄
  obtain ⟨c, hc, hrec⟩ := hrec a ha hac₁
  refine ⟨min (min (c / 2) (1 / 18)) (min c₁ (min (a / 2) (min c₂ c₃))), by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX Z hZ y hy hyc hZc W hW
  simp only [le_min_iff] at hyc
  obtain ⟨⟨hyc, hyc₉⟩, hyc₁, hya, hyc₂, hyc₃⟩ := hyc
  have hyy : y ≤ Kc ^ P.depth * y := le_mul_of_one_le_left hy.le (one_le_pow₀ hKc)
  -- the family of the rows of the data of the last stage
  obtain ⟨ι, _, V, hVan, hVmove, hVreal, hVall⟩ := Data.exists_moveFamily hG Z.data
    fun i hi ↦ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi
  obtain ⟨v, hv, hvW⟩ := hVall y hy.le W hW
  have hstage (v) (hv : v ∈ rowPolydiscC G ι y) (A : ℓ.ComplexStageCoordinates P X 𝔫.cubeTest.hG)
      (hA : ‖A‖ ≤ y) := hrec h𝔫 hZ (fun m hm ↦ (hZc m hm).trans (hyy.trans hyc₁))
    (by positivity : 0 < 2 * y) (by linarith) (W := V v) (A := A.toForms)
    (fun i hi ↦ (hVmove y hy.le v hv i hi).mono subset_rfl (by linarith))
    (fun m hm μ x ↦ extendLieC_mem_lieC _ _) (fun m hm ↦ (norm_sub_le _ _).trans
      ((add_le_add ((A.norm_toForms_le m hm).trans hA) (hZc m hm)).trans_eq (two_mul y).symm))
  have hdepth : P.oldOrder n + P.depth = n := Nat.sub_add_cancel hX.isActive.depth_lt.le
  obtain ⟨F, hF⟩ : ∃ F : (ι → Mat) × ℓ.ComplexStageCoordinates P X 𝔫.cubeTest.hG → ℂ, F = fun e ↦
    plaquetteActionOn (ℓ.componentSupport X) 1
      (hX.pairLabelConfig hL 𝔫 Z (V e.1) e.2.toForms 0) := ⟨_, rfl⟩
  have hconf (v) (hv : v ∈ rowPolydiscC G ι y) (b) (hb : b ∈ bondsIn
      (ℓ.componentSupport X)) : AnalyticAt ℂ
        (fun e : (ι → Mat) × ℓ.ComplexStageCoordinates P X 𝔫.cubeTest.hG ↦
          (hX.pairLabelConfig hL 𝔫 Z (V e.1) e.2.toForms 0 b.1 b.2 : Mat)) (v, 0) :=
    ((hstage v hv 0 (by rw [norm_zero]; exact hy.le)).1.analyticAt_of_data (e₀ := (v, 0))
      (W := fun e : (ι → Mat) × ℓ.ComplexStageCoordinates P X 𝔫.cubeTest.hG ↦ V e.1)
      (A := fun e ↦ e.2.toForms)
      (fun i _ b _ ↦ (hVan i b.1 b.2 v).comp_of_eq analyticAt_fst rfl)
      (fun m hm ↦ Label.ComplexStageCoordinates.analyticAt_toForms analyticAt_snd m hm)
      (Nat.zero_le _)).2 b (bondsIn_mono (ℓ.componentSupport_subset X) hb)
  have hFan (v) (hv : v ∈ rowPolydiscC G ι y) : AnalyticAt ℂ F (v, 0) := by
    rw [hF]
    exact analyticOnNhd_plaquetteActionOn (s := {(v, 0)}) _ 1
      (fun μ x hx e he ↦ (Set.mem_singleton_iff.1 he) ▸ hconf v hv (μ, x) hx) _ rfl
  -- at real rows the derivative vanishes in the real directions, by the minimality
  have hzero (β : (j : Finset.Ico (P.oldOrder n) n) →
      (ℓ.stageCoordinateSets P X j (Finset.mem_Ico.mp j.2).2).starBonds → LieSpace 𝔫.cubeTest.hG)
      (v) (hv : v ∈ rowPolydisc G ι y) :
      fderiv ℂ F (v, 0) (0, fun j b ↦ LieSpace.toLieC 𝔫.cubeTest.hG (β j b)) = 0 := by
    have hv' := rowPolydisc_subset_rowPolydiscC hv
    obtain ⟨V', hV'⟩ := hVreal y v hv
    obtain ⟨δ, hδ⟩ : ∃ δ : ℓ.ComplexStageCoordinates P X 𝔫.cubeTest.hG,
      δ = fun j b ↦ LieSpace.toLieC 𝔫.cubeTest.hG (β j b) := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B : ℝ → ℓ.StageCoordinates P X 𝔫.cubeTest.hG, B = fun t m hm b ↦
      t • β ⟨P.oldOrder n + m, Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, hm⟩⟩ b := ⟨_, rfl⟩
    have hBt (t : ℝ) : Label.ComplexStageCoordinates.toForms ((t : ℂ) • δ) = (B t).toForms := by
      rw [hδ, hB]
      exact Label.ComplexStageCoordinates.toForms_smul_toLieC t β
    have hline : ContinuousAt (fun t : ℝ ↦ (v, (t : ℂ) • δ)) 0 := by fun_prop
    have hsmall : ∀ᶠ t : ℝ in 𝓝 0, ‖(t : ℂ) • δ‖ ≤ y := by
      have : ContinuousAt (fun t : ℝ ↦ ‖(t : ℂ) • δ‖) 0 := by fun_prop
      refine (this.eventually (gt_mem_nhds ?_)).mono fun t ht ↦ ht.le
      simpa using hy
    have hBn (t : ℝ) (ht : ‖(t : ℂ) • δ‖ ≤ y) (m) (hm) : ‖(B t).toForms m hm‖ ≤ y := by
      rw [← hBt]
      exact (Label.ComplexStageCoordinates.norm_toForms_le _ m hm).trans ht
    -- near `t = 0` the recursion is that with values in `G`
    have key (t : ℝ) (ht : ‖(t : ℂ) • δ‖ ≤ y) := hreal h𝔫 h𝔱 (by positivity : 0 ≤ 2 * a) hac₂ hZ
      (V := V') (B := B t) (fun m hm ↦ (hBn t ht m hm).trans (hyy.trans hyc₂))
      (η := Kc ^ P.depth * (2 * y)) (by positivity) (by linarith) fun m hm i hi ↦ by
        have h := ((hstage v hv' _ ht).2 m (by omega)).isMoveOn i hi
        rw [hV', hBt] at h
        exact h.mono subset_rfl (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hKc (Nat.sub_le _ _)) (by positivity))
    have hconfR (t : ℝ) (ht : ‖(t : ℂ) • δ‖ ≤ y) (b) (hb : b ∈ bondsIn
        (ℓ.componentSupport X)) : hX.pairLabelConfig hL 𝔫 Z (V v)
          (Label.ComplexStageCoordinates.toForms ((t : ℂ) • δ)) 0 b.1 b.2 =
            (hX.realLabelConfig hL 𝔫 V' (B t) 0 ⟨b, hb⟩ : GLN) := by
      rw [hV', hBt]
      exact ((key t ht 0).2 (by omega)).2 b hb
    have hcont : ContinuousAt (fun t ↦ hX.realLabelConfig hL 𝔫 V' (B t) 0) 0 := by
      refine SupportField.continuousAt_of_forall fun b ↦ ?_
      have h := (hconf v hv' b.1 b.2).continuousAt
      have h' : ContinuousAt (fun t : ℝ ↦ (hX.pairLabelConfig hL 𝔫 Z (V v)
          (Label.ComplexStageCoordinates.toForms ((t : ℂ) • δ)) 0 b.1.1 b.1.2 : Mat)) 0 :=
        ContinuousAt.comp_of_eq (f := fun t : ℝ ↦ (v, (t : ℂ) • δ)) (g := fun e ↦
          (hX.pairLabelConfig hL 𝔫 Z (V e.1) e.2.toForms 0 b.1.1 b.1.2 : Mat)) h hline (by simp)
      exact h'.congr (hsmall.mono fun t ht ↦ congrArg Units.val (hconfR t ht b.1 b.2))
    have hloc := hmin h𝔫 hX hL (V := V') (a := A₀ * (2 * a)) (B := B) (p₀ := (0 : ℝ))
      (by positivity) hac₃ hac₄ (by rw [hB]; funext m hm b; exact zero_smul ℝ _)
      (hsmall.mono fun t ht ↦ ⟨fun m hm ↦ ((key t ht m).2 hm).1,
        fun m hm ↦ (hBn t ht m hm).trans (hyy.trans hyc₃)⟩) hcont
    have hd : HasDerivAt (fun t : ℝ ↦ F (v, (t : ℂ) • δ)) (fderiv ℂ F (v, 0) (0, δ)) 0 := by
      have h₁ : HasDerivAt (fun t : ℝ ↦ ((v, (t : ℂ) • δ) :
          (ι → Mat) × ℓ.ComplexStageCoordinates P X 𝔫.cubeTest.hG)) (0, δ) 0 := by
        have h := (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).smul_const δ
        simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] at h
        exact (hasDerivAt_const _ _).prodMk h
      have h₂ := ((hFan v hv').differentiableAt.hasFDerivAt).restrictScalars ℝ
      exact HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h₂ h₁ (by simp)
    rw [← hδ]
    refine hd.eq_zero_of_isLocalMin_ofReal (hsmall.mono fun t ht ↦ ?_) hloc
    rw [hF]
    dsimp only
    rw [ofReal_action_eq_plaquetteActionOn]
    refine plaquetteActionOn_eq_of_eqOnBondsIn_gauge (u := 1) fun b hb ↦ ?_
    rw [Config.gauge_one, hconfR t ht b hb]
    exact congrArg Subtype.val (extend_of_mem 1 _ hb).symm
  have hzeroC (β : (j : Finset.Ico (P.oldOrder n) n) →
      (ℓ.stageCoordinateSets P X j (Finset.mem_Ico.mp j.2).2).starBonds → LieSpace 𝔫.cubeTest.hG) :
      fderiv ℂ F (v, 0) (0, fun j b ↦ LieSpace.toLieC 𝔫.cubeTest.hG (β j b)) = 0 := by
    refine eqOn_zero_rowPolydiscC (f := fun v ↦ fderiv ℂ F (v, 0)
      (0, fun j b ↦ LieSpace.toLieC 𝔫.cubeTest.hG (β j b))) hG (fun v hv ↦ ?_) (hzero β) hv
    exact ((hFan v hv).fderiv.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl).clm_apply
      analyticAt_const
  have hL₀ : (fderiv ℂ F (v, 0)).comp (ContinuousLinearMap.inr ℂ (ι → Mat)
      (ℓ.ComplexStageCoordinates P X 𝔫.cubeTest.hG)) = 0 := by
    ext A
    -- `A` is a sum `A₁ + iA₂` of real directions
    have hsplit (j) (b) : ∃ X₁ X₂ : LieSpace 𝔫.cubeTest.hG, A j b =
        LieSpace.toLieC 𝔫.cubeTest.hG X₁ + Complex.I • LieSpace.toLieC 𝔫.cubeTest.hG X₂ := by
      obtain ⟨A₁, h₁, A₂, h₂, h⟩ := (A j b).2
      exact ⟨LieSpace.mk A₁ h₁, LieSpace.mk A₂ h₂, Subtype.ext h⟩
    choose A₁ A₂ hA using hsplit
    have hA' : A = (fun j b ↦ LieSpace.toLieC 𝔫.cubeTest.hG (A₁ j b)) +
        Complex.I • fun j b ↦ LieSpace.toLieC 𝔫.cubeTest.hG (A₂ j b) := funext₂ hA
    rw [hA', map_add, map_smul]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    rw [hzeroC A₁, hzeroC A₂]
    simp
  have hD : HasFDerivAt (fun A : ℓ.ComplexStageCoordinates P X 𝔫.cubeTest.hG ↦ F (v, A))
      ((fderiv ℂ F (v, 0)).comp (ContinuousLinearMap.inr ℂ _ _)) 0 :=
    (hFan v hv).differentiableAt.hasFDerivAt.comp _ (hasFDerivAt_prodMk_right v 0)
  rw [hL₀] at hD
  -- the plaquettes of `X` off `W⁺` do not depend on the coordinates
  have hoff : ∀ᶠ A : ℓ.ComplexStageCoordinates P X 𝔫.cubeTest.hG in 𝓝 0,
      plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) 1
        (hX.pairLabelConfig hL 𝔫 Z (V v) A.toForms 0) = F (v, A) +
          (plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) 1 (hX.pairLabelConfig hL 𝔫 Z (V v)
            (0 : ℓ.ComplexStageCoordinates P X 𝔫.cubeTest.hG).toForms 0) - F (v, 0)) := by
    have hball : ∀ᶠ A : ℓ.ComplexStageCoordinates P X 𝔫.cubeTest.hG in 𝓝 0, ‖A‖ ≤ y :=
      (continuous_norm.continuousAt.eventually (gt_mem_nhds (by simpa using hy))).mono
        fun A hA ↦ hA.le
    refine hball.mono fun A hA ↦ ?_
    have hmv (B : ℓ.ComplexStageCoordinates P X 𝔫.cubeTest.hG) (hB : ‖B‖ ≤ y) :=
      ((hstage v hv B hB).2 0 (by omega)).isMoveOn
    have h := hS.plaquetteActionOn_pairLabelConfig_sub_eq hMc h𝔫 (by positivity : 0 ≤ 2 * a) haK hZ
      (by omega : P.oldOrder n + 0 ≤ n) (s := Kc ^ (P.depth - 0) * (2 * y)) (by positivity)
      (by rw [Nat.sub_zero]; nlinarith only [Kd.one_le_Cd, hya, ha])
      (by rw [Nat.sub_zero]; linarith only [hyc₉])
      (hmv 0 (by rw [norm_zero]; exact hy.le)) (hmv A hA) ((C.pi n ℓ.ord_le).unionSites X) 1
    change _ = plaquetteActionOn (ℓ.componentSupport X) 1 _ -
      plaquetteActionOn (ℓ.componentSupport X) 1 _ at h
    simp only [hF]
    linear_combination h
  convert (hD.add_const _).congr_of_eventuallyEq hoff using 1
  funext A
  rw [(hX.pairLabelData_congr hL Z A.toForms hvW (Nat.zero_le _)).2]

end CoreLean.WilsonLoop
