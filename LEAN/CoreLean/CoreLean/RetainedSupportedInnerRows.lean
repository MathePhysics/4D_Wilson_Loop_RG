module

public import CoreLean.RetainedSupportedInnerReal
public import CoreLean.RetainedSupportExteriorConstraint
public import CoreLean.RetainedLandauConstraintDataBound
public import CoreLean.RetainedSupportMoved

@[expose] public section

/-! Recovery of the prescribed data of the principal inner solution. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators
  BlockFormDirichlet LayerBump PairConcrete RetainedGauge WalkLocal SFBounds MultiscaleAverages
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows" => (LBond S → Mat)
local notation "Dir[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG

/-- The physical principal representative of the inner Dirichlet
solution has the prescribed layer data on the full support. -/
def RetainedSupportedInnerRowsAt (hG : G.LieInput) (W : Set Fine) (ΩD : Set Torus)
    (U : Cfg) (V₀ : LBond S → Matˣ) (D : Forms → Dir[ΩD]) (F₀ : Lie[hG] → Forms) (r : ℝ) : Prop :=
  ∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lie) →
    let Bᵢ := B - retainedSupportExteriorData W ΩD B
    let A := retainedSupportedComparisonSolution hG ΩD U V₀ D F₀ Bᵢ
    ∀ c ∈ retainedLayerBonds S (S.ef '' W),
      layerData S (constraintChartMove S U A) c = retainedBackgroundMovedData V₀ Bᵢ c

omit [NeZero N] in
/-- The restricted principal constraint depends only on the base data
on the retained rows of the wide domain. -/
theorem retained_supported_principal_constraint_congr_base (ΩD : Set Torus)
    (hΩ : S.IsWide ΩD) (hRM : 2*S.L ≤ S.R*S.L^S.mM) (V₀ V₁ : LBond S → Matˣ)
    (hV : ∀ c ∈ retainedLayerBonds S ΩD, V₀ c = V₁ c) (B : Rows) :
    retainedLayerRestrictL ΩD (retainedBackgroundConstraint V₀ B) =
      retainedLayerRestrictL ΩD (retainedBackgroundConstraint V₁ B) := by
  funext c
  apply retained_principal_constraint_local _ _ _ _ c.val
  · intro b hb
    change expU (Complex.I•B b)*V₀ b = expU (Complex.I•B b)*V₁ b
    rw [hV b (retained_support_constraint_reads_inside ΩD hΩ hRM c.val b c.property hb)]
  · intro b hb
    exact hV b (retained_support_constraint_reads_inside ΩD hΩ hRM c.val b c.property hb)

/-- The inner reconstruction reads its base data only on the retained
rows of the wide domain. -/
theorem retained_supported_inner_solution_congr_base (hG : G.LieInput) (ΩD : Set Torus)
    (hΩ : S.IsWide ΩD) (hRM : 2*S.L ≤ S.R*S.L^S.mM) (U : Cfg) (V₀ V₁ : LBond S → Matˣ)
    (hV : ∀ c ∈ retainedLayerBonds S ΩD, V₀ c = V₁ c)
    (D : Forms → Dir[ΩD]) (F₀ : Lie[hG] → Forms) :
    retainedSupportedComparisonSolution hG ΩD U V₀ D F₀ =
      retainedSupportedComparisonSolution hG ΩD U V₁ D F₀ := by
  funext B
  let J := current (aC S) hG U
  let H₀ := dirichletH0 hG ΩD U ∘ₗ retainedLayerExtendL ΩD
  exact congrArg (retainedDivergenceFixedSolution hG ΩD U J D F₀ H₀)
    (retained_supported_principal_constraint_congr_base ΩD hΩ hRM V₀ V₁ hV B)

/-- The analytic, quantitative and differentiated conclusions therefore
transfer to any base data with the same retained readings. -/
theorem retained_supported_inner_background_congr_base (hG : G.LieInput) (ΩD : Set Torus)
    (hΩ : S.IsWide ΩD) (hRM : 2*S.L ≤ S.R*S.L^S.mM) (U : Cfg) (V₀ V₁ : LBond S → Matˣ)
    (hV : ∀ c ∈ retainedLayerBonds S ΩD, V₀ c = V₁ c)
    (D : Forms → Dir[ΩD]) (F₀ : Lie[hG] → Forms) (r δ β B₆ B₆' : ℝ) :
    RetainedSupportedInnerBackgroundAt hG ΩD U V₀ D F₀ r δ β B₆ B₆' ↔
      RetainedSupportedInnerBackgroundAt hG ΩD U V₁ D F₀ r δ β B₆ B₆' := by
  unfold RetainedSupportedInnerBackgroundAt
  rw [retained_supported_inner_solution_congr_base hG ΩD hΩ hRM U V₀ V₁ hV D F₀]

/-- The local chart for a principal representative identifies its
constraint and recovers the actual endpoint-normalized quotient. -/
def RetainedInnerPrincipalRowChart (U : Cfg) (A : Forms) : Prop :=
  let V₀ := layerData S U
  let V := layerData S (constraintChartMove S U A)
  relativeAverage S U A = principalConstraintField S V V₀ ∧
  ∀ c, expU (Complex.I • ((c.ac : ℂ) • relativeAverage S U A c)) =
    constraintQuotientWithFactor S (principalConstraintFactor S V₀) V V₀ c

private theorem supported_principal_data_recovery (U : Cfg) (A : Forms) (B : Rows)
    (hChart : RetainedInnerPrincipalRowChart U A)
    (hTarget : RetainedBackgroundConstraintDomain (layerData S U)
      (retainedBackgroundMovedData (layerData S U) B))
    (hEq : relativeAverage S U A = retainedBackgroundConstraint (layerData S U) B) :
    layerData S (constraintChartMove S U A) = retainedBackgroundMovedData (layerData S U) B := by
  let V₀ := layerData S U
  let V := layerData S (constraintChartMove S U A)
  let W := retainedBackgroundMovedData V₀ B
  let Q (R : LBond S → Matˣ) := constraintQuotientWithFactor S (principalConstraintFactor S V₀) R V₀
  let lg (X : Matˣ) := Logarithm.principalLog (X : Mat)
  have hExp (c : LBond S) : expU (lg (Q V c)) = Q V c := by
    have h := hChart.2 c
    have hB := congrFun hChart.1 c
    let z : ℂ := Complex.I * (c.ac : ℂ)
    have hz : z ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr c.ac_pos.ne')
    change relativeAverage S U A c = z⁻¹ • lg (Q V c) at hB
    change expU (Complex.I • ((c.ac : ℂ) • relativeAverage S U A c)) = Q V c at h
    rw [smul_smul,hB] at h
    change expU (z • (z⁻¹ • lg (Q V c))) = Q V c at h
    rwa [smul_smul,mul_inv_cancel₀ hz,one_smul] at h
  have hW (c : LBond S) : expU (lg (Q W c)) = Q W c :=
    Units.ext (Logarithm.exp_principalLog (hTarget.1 c))
  have hField := hChart.1.symm.trans hEq
  refine constraintWithFactor_injective S V W V₀ (principalConstraintFactor S V₀) lg ?_ hExp hW (congrFun hField)
  intro D E j hDE
  cases j with
  | zero => rfl
  | succ n =>
      have he := layerConfig_congr_of_layer S D E n (fun c hc => hDE c (by rw [hc]; exact Nat.lt_succ_self n))
      funext y
      simp only [principalConstraintFactor,he]

omit [NeZero N] in
/-- The wide domain contains all positive rows. On its missing scale-zero
rows, both the supported relative average and the truncated data are zero. -/
theorem retained_supported_relative_principal_rows (hG : G.LieInput) (ΩD : Set Torus)
    (hΩ : S.IsWide ΩD) (hRM : 2*S.L ≤ S.R*S.L^S.mM)
    (U : Cfg) (V₀ : LBond S → Matˣ) (A : Forms) (B : Rows)
    (hA : piF1 hG (S.ef ⁻¹' ΩD) A = A)
    (hZ : retainedBackgroundConstraint V₀ 0 = 0)
    (hQ : retainedLinearisingConstraint ΩD U A = retainedLayerRestrictL ΩD (retainedBackgroundConstraint V₀ B)) :
    let Bᵢ : Rows := fun c => if c ∈ retainedLayerBonds S ΩD then B c else 0
    relativeAverage S U A = retainedBackgroundConstraint V₀ Bᵢ := by
  classical
  intro Bᵢ
  funext c
  by_cases hc : c ∈ retainedLayerBonds S ΩD
  · have he := congrFun hQ ⟨c,hc⟩
    change relativeAverage S U A c = retainedBackgroundConstraint V₀ B c at he
    rw [he]
    apply retained_background_constraint_local
    intro b hb
    exact (ite_eq_left (retained_support_constraint_reads_inside ΩD hΩ hRM c b hc hb)).symm
  have hScale : c.scale = 0 := by
    by_contra h
    exact hc (retained_of_scale_pos S ΩD hRM (retained_nested_wide_margin ΩD hΩ) c (Nat.pos_of_ne_zero h))
  have hOff : initialFine S c ∉ bondsOf (S.ef ⁻¹' ΩD) c.val.2.2 := by
    intro h
    apply hc
    have hStart := h.1
    have hEnd := h.2
    change S.ef (initialFine S c) ∈ ΩD at hStart
    change S.ef (initialFine S c+unit _ c.val.2.2) ∈ ΩD at hEnd
    rw [ef_initialFine] at hStart
    rw [ef_add_unit,ef_initialFine,← hScale] at hEnd
    exact ⟨hStart,hEnd⟩
  have hZeroA : relativeAverage S U A c = 0 := (relativeAverage_scale_zero U A c hScale).trans
    (retained_critical_projection_zero_off S hG _ A hA _ _ hOff)
  rw [hZeroA]
  have he : retainedBackgroundConstraint V₀ Bᵢ c = retainedBackgroundConstraint V₀ 0 c := by
    apply retained_background_constraint_local
    intro b hb
    rcases hb with rfl | ⟨n,hn,_,_⟩
    · exact ite_eq_right hc
    · omega
  rw [he,hZ]
  rfl

private theorem supported_inner_rows_of_recovery (hG : G.LieInput) (W : Set Fine) (ΩD : Set Torus)
    (hΩ : S.IsWide ΩD) (hRM : 2*S.L ≤ S.R*S.L^S.mM) (U : Cfg) (V₀ : LBond S → Matˣ)
    (hRows : retainedLayerBonds S ΩD ⊆ retainedLayerBonds S (S.ef '' W))
    (hV₀ : ∀ c ∈ retainedLayerBonds S (S.ef '' W), V₀ c = layerData S U c)
    (D : Forms → Dir[ΩD]) (F₀ : Lie[hG] → Forms) {r : ℝ} (P : Forms → Prop)
    (hZ : retainedBackgroundConstraint (layerData S U) 0 = 0)
    (hRecover : ∀ B : Rows, ‖B‖ ≤ r → (∀ c, B c ∈ G.lie) → ∀ A : Forms, P A →
      relativeAverage S U A = retainedBackgroundConstraint (layerData S U) B →
      layerData S (constraintChartMove S U A) = retainedBackgroundMovedData (layerData S U) B) :
    let φ := retainedSupportedComparisonSolution hG ΩD U V₀ D F₀
    (∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lie) →
      let A := φ B
      piF1 hG (S.ef ⁻¹' ΩD) A = A ∧
      retainedLinearisingConstraint ΩD U A = retainedLayerRestrictL ΩD (retainedBackgroundConstraint V₀ B) ∧
      P A) →
    RetainedSupportedInnerRowsAt hG W ΩD U V₀ D F₀ r := by
  classical
  intro φ hA B hB hBL Bᵢ A
  let B' : Rows := fun c => if c ∈ retainedLayerBonds S ΩD then Bᵢ c else 0
  have hBᵢ : ‖Bᵢ‖ < r := (retained_support_inner_data_norm W ΩD B).trans_lt hB
  have hBᵢL (c : LBond S) : Bᵢ c ∈ G.lie := by
    change B c - (if c ∈ retainedLayerBonds S (S.ef '' W) \ retainedLayerBonds S ΩD then B c else 0) ∈ G.lie
    split_ifs
    · rw [sub_self]
      exact G.zero_mem_lie
    · simpa only [sub_zero] using hBL c
  obtain ⟨hP,hQ,hLocal⟩ := hA Bᵢ hBᵢ hBᵢL
  have hB' : ‖B'‖ ≤ ‖Bᵢ‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg Bᵢ)).2
    intro c
    dsimp only [B']
    split_ifs
    · exact norm_le_pi_norm Bᵢ c
    · rw [norm_zero]
      exact norm_nonneg _
  have hB'L (c : LBond S) : B' c ∈ G.lie := by
    dsimp only [B']
    split_ifs
    · exact hBᵢL c
    · exact G.zero_mem_lie
  have hQ' : retainedLinearisingConstraint ΩD U A =
      retainedLayerRestrictL ΩD (retainedBackgroundConstraint (layerData S U) Bᵢ) := by
    rw [hQ]
    funext c
    apply retained_principal_constraint_local _ _ _ _ c.val
    · intro b hb
      have he := hV₀ b (hRows (retained_support_constraint_reads_inside ΩD hΩ hRM c.val b c.property hb))
      change expU (Complex.I•Bᵢ b)*V₀ b = expU (Complex.I•Bᵢ b)*layerData S U b
      rw [he]
    · intro b hb
      exact hV₀ b (hRows (retained_support_constraint_reads_inside ΩD hΩ hRM c.val b c.property hb))
  have hFull := retained_supported_relative_principal_rows hG ΩD hΩ hRM U (layerData S U) A Bᵢ hP hZ hQ'
  have hEq := hRecover B' (hB'.trans hBᵢ.le) hB'L A hLocal hFull
  intro c hc
  have he : B' c = Bᵢ c := by
    by_cases hi : c ∈ retainedLayerBonds S ΩD
    · exact ite_eq_left hi
    · have hExt : c ∈ retainedLayerBonds S (S.ef '' W) \ retainedLayerBonds S ΩD := ⟨hc,hi⟩
      change (if c ∈ retainedLayerBonds S ΩD then Bᵢ c else 0) = B c -
        (if c ∈ retainedLayerBonds S (S.ef '' W) \ retainedLayerBonds S ΩD then B c else 0)
      rw [ite_eq_right hi,ite_eq_left hExt,sub_self]
  exact (congrFun hEq c).trans (by
    change expU (Complex.I•B' c)*layerData S U c = expU (Complex.I•Bᵢ c)*V₀ c
    rw [he,hV₀ c hc])

/-- Give the physical principal inner move its prescribed rows by the
actual supported critical solution and its real chart. -/
theorem retained_supported_inner_rows_of_chart (hG : G.LieInput) (W : Set Fine) (ΩD : Set Torus)
    (hΩ : S.IsWide ΩD) (hRM : 2*S.L ≤ S.R*S.L^S.mM) (U : Cfg) (V₀ : LBond S → Matˣ)
    (hRows : retainedLayerBonds S ΩD ⊆ retainedLayerBonds S (S.ef '' W))
    (hV₀ : ∀ c ∈ retainedLayerBonds S (S.ef '' W), V₀ c = layerData S U c)
    (D : Forms → Dir[ΩD]) (F₀ : Lie[hG] → Forms) {r Ccf : ℝ}
    (hChart : RetainedBackgroundConstraintAt (layerData S U) r Ccf) :
    let φ := retainedSupportedComparisonSolution hG ΩD U V₀ D F₀
    (∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lie) →
      let A := φ B
      piF1 hG (S.ef ⁻¹' ΩD) A = A ∧
      retainedLinearisingConstraint ΩD U A = retainedLayerRestrictL ΩD (retainedBackgroundConstraint V₀ B) ∧
      RetainedInnerPrincipalRowChart U A) →
    RetainedSupportedInnerRowsAt hG W ΩD U V₀ D F₀ r :=
  supported_inner_rows_of_recovery hG W ΩD hΩ hRM U V₀ hRows hV₀ D F₀
    (RetainedInnerPrincipalRowChart U) hChart.1
    (fun B hB _ A hA hEq => supported_principal_data_recovery U A B hA (hChart.2.1 B hB).1 hEq)

private theorem supported_series_data_recovery (U : Cfg) (A : Forms) (B : Rows)
    {α₁ rG : ℝ} (hα : 480*(S.L : ℝ)*α₁ < Real.log 2) (hrG : rG < 1)
    (hChart : ∀ c, LayerConstraintIdentityAt S U A
      (principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S•A))) c)
    (hTarget : LayerConstraintDataBoundAt S U (retainedBackgroundMovedData (layerData S U) B) α₁ rG)
    (hEq : relativeAverage S U A = retainedBackgroundConstraint (layerData S U) B) :
    layerData S (constraintChartMove S U A) = retainedBackgroundMovedData (layerData S U) B := by
  let V₀ := layerData S U
  let V := layerData S (constraintChartMove S U A)
  let W := retainedBackgroundMovedData V₀ B
  have hSmall (c : LBond S) : ‖(c.ac : ℂ) • relativeAverage S U A c‖ < Real.log 2 := by
    rw [congrFun hEq c]
    exact (hTarget c).2.1.trans_lt hα
  apply constraintField_injective_on_chart S V W V₀
  · intro c
    change ‖(layerConstraintQuotient S U (constraintChartMove S U A) c : Mat) - 1‖ < 1
    unfold constraintChartMove
    rw [← (hChart c).1,expU_val]
    apply norm_exp_sub_one_lt_one
    rw [norm_smul,Complex.norm_I,one_mul]
    exact hSmall c
  · intro c
    exact (hTarget c).1.trans_lt hrG
  · funext c
    exact ((hChart c).2 (hSmall c)).symm.trans ((congrFun hEq c).trans (hTarget c).2.2.1)

/-- The inner rows can also be recovered from the representative's
series quotient, using the logarithm chart only on the prescribed data. -/
theorem retained_supported_inner_rows_of_series_chart (hG : G.LieInput) (W : Set Fine) (ΩD : Set Torus)
    (hΩ : S.IsWide ΩD) (hRM : 2*S.L ≤ S.R*S.L^S.mM) (U : Cfg) (V₀ : LBond S → Matˣ)
    (hRows : retainedLayerBonds S ΩD ⊆ retainedLayerBonds S (S.ef '' W))
    (hV₀ : ∀ c ∈ retainedLayerBonds S (S.ef '' W), V₀ c = layerData S U c)
    (D : Forms → Dir[ΩD]) (F₀ : Lie[hG] → Forms) {r Ccf α₁ rG : ℝ}
    (hChart : RetainedBackgroundConstraintAt (layerData S U) r Ccf)
    (hα : 480*(S.L : ℝ)*α₁ < Real.log 2) (hrG : rG < 1)
    (hTarget : ∀ B : Rows, ‖B‖ ≤ r → (∀ c, B c ∈ G.lie) →
      LayerConstraintDataBoundAt S U (retainedBackgroundMovedData (layerData S U) B) α₁ rG) :
    let φ := retainedSupportedComparisonSolution hG ΩD U V₀ D F₀
    (∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lie) →
      let A := φ B
      piF1 hG (S.ef ⁻¹' ΩD) A = A ∧
      retainedLinearisingConstraint ΩD U A = retainedLayerRestrictL ΩD (retainedBackgroundConstraint V₀ B) ∧
      ∀ c, LayerConstraintIdentityAt S U A
        (principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S•A))) c) →
    RetainedSupportedInnerRowsAt hG W ΩD U V₀ D F₀ r :=
  supported_inner_rows_of_recovery hG W ΩD hΩ hRM U V₀ hRows hV₀ D F₀
    (fun A => ∀ c, LayerConstraintIdentityAt S U A
      (principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S•A))) c) hChart.1
    (fun B hB hBL A hA hEq => supported_series_data_recovery U A B hα hrG hA (hTarget B hB hBL) hEq)

/-- The small real prescribed move has the series quotient certificate
from the base row plaquettes alone. -/
theorem retained_supported_inner_target_row_chart (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ c r α₁ rG : ℝ, 0 < c ∧ 0 < r ∧ 480*(L : ℝ)*α₁ < Real.log 2 ∧ rG < 1 ∧
    ∀ (S : SeqDom), S.L = L →
      (∀ l, 4*hS S+4 ≤ nn (hS S) S.mT S.k l) → 2*S.L ≤ S.R*S.L^S.mM →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α : ℝ),
      0 ≤ α → α ≤ c → LatticeKappa.IsGField G U → LayerConstraintRowPlaquettes S U α →
      (∀ d, layerData S U d ∈ G.carrier) →
    ∀ B : LBond S → Mat, ‖B‖ ≤ r → (∀ d, B d ∈ G.lie) →
      LayerConstraintDataBoundAt S U (retainedBackgroundMovedData (layerData S U) B) α₁ rG := by
  let h := (L-1)/2
  have hh : 1 ≤ h := by dsimp only [h]; omega
  obtain ⟨c,rG,hc,_,hrG,hBound⟩ := retained_layerConstraintData_bound_of_row_plaquettes G hGc h hh
  let r := min (c/2) (min 1 (Real.log 2/(1920*(L : ℝ))))
  have hLr : 0 < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hr : 0 < r := lt_min (half_pos hc) (lt_min zero_lt_one (div_pos hLog (by positivity)))
  have hCaps : 480*(L : ℝ)*(2*r) < Real.log 2 := by
    have hR : r ≤ Real.log 2/(1920*(L : ℝ)) := (min_le_right _ _).trans (min_le_right _ _)
    have h := (le_div_iff₀ (by positivity : 0 < 1920*(L : ℝ))).1 hR
    nlinarith only [h,hLog]
  refine ⟨c,r,2*r,rG,hc,hr,hCaps,hrG.trans_lt (by norm_num),?_⟩
  intro T hTL hN hRM U α hα hαc hU hP hData B hB hLie
  have hhT : hS T = h := by simp only [hS,hTL,h]
  have hrC : 2*r ≤ c := by
    have h := min_le_left (c/2) (min 1 (Real.log 2/(1920*(L : ℝ))))
    linarith only [h]
  have hr₁ : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  apply hBound T hhT hN hRM U _ α (2*r) hα hαc (mul_nonneg (by norm_num) hr.le) hrC hU hP
  · intro d
    exact G.carrier.mul_mem (RelativeAverage.exp_mem_of_lie G (hLie d)) (hData d)
  · intro d
    let Z := Complex.I•B d
    have hZ : ‖Z‖ ≤ r := by
      rw [show ‖Z‖ = ‖B d‖ by simp [Z,norm_smul]]
      exact (norm_le_pi_norm B d).trans hB
    have he : retainedBackgroundMovedData (layerData T U) B d*(layerData T U d)⁻¹ = expU Z := by
      change expU Z*layerData T U d*(layerData T U d)⁻¹ = expU Z
      group
    rw [he,expU_val]
    exact (BakerCampbellHausdorff.norm_exp_sub_one_le ℂ Z).trans
      ((exp_sub_one_le_two_mul' (norm_nonneg Z) (hZ.trans hr₁)).trans
        (mul_le_mul_of_nonneg_left hZ (by norm_num)))

/-- The actual representative's row identity holds on the same
supported base charts used for its nearby real phase. -/
theorem retained_supported_inner_series_row_identity (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (S : SeqDom), S.L = L →
      2*S.L ≤ S.R*S.L^S.mM →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α : ℝ),
      0 ≤ α → (S.L : ℝ)^2*α ≤ ε → LatticeKappa.IsGField G U →
      (∀ p : BPt S, 1 ≤ p.val.1 → DeterminingBlockPlaquetteChart S p U α) →
      LayerConstraintRowPlaquettes S U α →
    ∀ A : Form1 N (SequenceAverages.N0 S), landauValueNorm (S := S) (fun _ => 1) (-1) A < ε →
      ∀ c, LayerConstraintIdentityAt S U A
        (principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S•A))) c := by
  let h := (L-1)/2
  have hh : 1 ≤ h := by dsimp only [h]; omega
  obtain ⟨ε,hε,hChart⟩ := retained_constraintChart_data_fibre_and_row_identity_of_local_charts G hGc h hh
  refine ⟨ε,hε,?_⟩
  intro T hTL hRM U α hα hαe hU hBlock hP A hA
  have hT : hS T = h := by simp only [hS,hTL,h]
  have hRows := hChart T hT hRM U α hα hαe hU hBlock (fun c i j x hij hx => by
    by_cases hc : 0 < c.scale
    · exact hP c hc i j x hij hx
    · exact False.elim (no_plaquette_at_scale_zero T c (by omega) i j x hij
        ⟨hx.1.2,hx.2.1.2,hx.2.2.1.2,hx.2.2.2.2⟩))
  refine hRows.1 A (fun i x => ?_)
  have hBound := (landauValue_sample_le (fun _ => 1) (-1) A i x).trans_lt hA
  simpa only [landauSiteWeight,neg_neg,Real.rpow_one,one_mul] using hBound

/-- The supported principal move reads the prescribed data using only
the wide base charts and the real inner reconstruction. -/
theorem retained_supported_inner_rows (hG : G.LieInput) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ ε rData : ℝ, 0 < ε ∧ 0 < rData ∧
    ∀ (S : SeqDom), S.L = L → (∀ l, 4*hS S+4 ≤ nn (hS S) S.mT S.k l) →
      2*S.L ≤ S.R*S.L^S.mM →
    ∀ (W : Set (Site (SequenceAverages.N0 S))) (ΩD : Set (Tor (ellT S.L S.mT)))
      (U : Config N (SequenceAverages.N0 S)) (V₀ : LBond S → Matˣ),
      S.IsWide ΩD → retainedLayerBonds S ΩD ⊆ retainedLayerBonds S (S.ef '' W) →
      (∀ c ∈ retainedLayerBonds S (S.ef '' W), V₀ c = layerData S U c) →
    ∀ α, 0 ≤ α → (S.L : ℝ)^2*α ≤ ε → LatticeKappa.IsGField G U →
      (∀ p : BPt S, 1 ≤ p.val.1 → DeterminingBlockPlaquetteChart S p U α) →
      LayerConstraintRowPlaquettes S U α → (∀ c, layerData S U c ∈ G.carrier) →
    ∀ (D : Form1 N (SequenceAverages.N0 S) → retainedLayerBonds S ΩD → Mat)
      (F₀ : lieForms (n := SequenceAverages.N0 S) hG → Form1 N (SequenceAverages.N0 S)) {r Ccf : ℝ},
      r ≤ rData → RetainedBackgroundConstraintAt (layerData S U) r Ccf →
    let φ := retainedSupportedComparisonSolution hG ΩD U V₀ D F₀
    (∀ B : LBond S → Mat, ‖B‖ < r → (∀ c, B c ∈ G.lie) →
      let A := φ B
      piF1 hG (S.ef ⁻¹' ΩD) A = A ∧
      retainedLinearisingConstraint ΩD U A = retainedLayerRestrictL ΩD (retainedBackgroundConstraint V₀ B) ∧
      landauValueNorm (S := S) (fun _ => 1) (-1) A < ε) →
    RetainedSupportedInnerRowsAt hG W ΩD U V₀ D F₀ r := by
  obtain ⟨e,he,hActual⟩ := retained_supported_inner_series_row_identity G hGc L hL
  obtain ⟨c,rData,α₁,rG,hc,hrData,hα₁,hrG,hTarget⟩ := retained_supported_inner_target_row_chart G hGc L hL
  let ε := min e c
  refine ⟨ε,rData,lt_min he hc,hrData,?_⟩
  intro S hSL hSize hRM W ΩD U V₀ hΩ hRows hV₀ α hα hαε hU hBlock hP hU₀ D F₀ r Ccf hR hChart φ hRe
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hαc : α ≤ c := (le_mul_of_one_le_left hα (one_le_pow₀ hL₁)).trans (hαε.trans (min_le_right _ _))
  have hαE : (S.L : ℝ)^2*α ≤ e := hαε.trans (min_le_left _ _)
  have hα₁' : 480*(S.L : ℝ)*α₁ < Real.log 2 := by rwa [hSL]
  refine retained_supported_inner_rows_of_series_chart hG W ΩD hΩ hRM U V₀ hRows hV₀ D F₀
    hChart hα₁' hrG (fun B hB hBL => hTarget S hSL hSize hRM U α hα hαc hU hP hU₀ B (hB.trans hR) hBL) ?_
  intro B hB hBL
  obtain ⟨hPφ,hQφ,hNφ⟩ := hRe B hB hBL
  exact ⟨hPφ,hQφ,hActual S hSL hRM U α hα hαE hU hBlock hP (φ B) (hNφ.trans_le (min_le_left _ _))⟩

end

end CoreLean.RetainedVariational
