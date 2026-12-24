module

public import CoreLean.RetainedAdmissiblePairChartBounds
public import CoreLean.RetainedAdmissiblePairComplexGroup

@[expose] public section

/-! The admissible transformation over a small complex field. -/

namespace CoreLean.RetainedAdmissiblePair

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages LatticePaths
  LatticeKappa RelativeAverage PairConcrete RetainedGauge WalkLocal Set AverageHolo
  RetainedGaugedBound RetainedInteriorParentChain BlockPaths LevelsBridge
  RegularAverages AxialStraightLattice BoxGeometry RetainedAxialRepresentative
open scoped Matrix.Norms.L2Operator

noncomputable section
variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "embedSite[" S "]" => up (hS S) (SeqDom.mT S) (SeqDom.k S)
local notation "liftSite[" S "]" => SFCov.ups (hS S) (SeqDom.mT S) (SeqDom.k S)
local notation "Lreal[" h "]" => (((2 * h + 1 : ℕ) : ℝ))

private theorem real_move (G : GaugeGroup N) (S : SeqDom) (V : Cfg[S]) (A : Forms[S])
    (hV : IsGField G V) (hA : ∀ μ x, A μ x ∈ G.lie) :
    IsGField G (moveC V (aC S • A)) := fun μ x =>
  G.carrier.mul_mem (exp_mem_of_lie G (G.smul_mem_lie (hA μ x) (a0 S))) (hV μ x)

-- Use the exact block supremum for each of the two moves and transfer all chart facts back.
/-- The retained pair conclusions using the plaquette charts of the positive determining blocks. -/
theorem retained_admissible_pair_small_fields_of_block_charts (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ c₄ c₄' cSmall C₁ C₂ : ℝ, 0 < c₄ ∧ 0 < c₄' ∧ 0 < cSmall ∧ 0 < C₁ ∧ 0 < C₂ ∧
      cSmall ≤ c₄' / Lreal[h] ∧ cSmall ≤ 1 / 64 ∧ cSmall ≤ (4 * Lreal[h] * C₂)⁻¹ ∧
      ∀ (S : SeqDom), hS S = h →
        ∀ (U₀ : Cfg[S]) (A H : Forms[S]) (α : ℝ), 0 ≤ α → (S.L : ℝ) ^ 2 * α ≤ cSmall →
          IsGField G U₀ →
          (∀ p : BPt S, 1 ≤ p.val.1 → DeterminingBlockPlaquetteChart S p U₀ α) →
          (∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ ≤ cSmall / 2 ∧
            vectorBlockSpacing S x * ‖H μ x‖ ≤ cSmall / 2) →
          AdmissiblePairAt G S U₀ A H c₄ C₁ C₂ ∧
            ∀ x : Fine[S], ‖(pairTransformation S U₀ A H x : Mat) - 1‖ ≤ r₀ := by
  obtain ⟨δOrder, C₂old, hδOrder, hC₂old, hOrder⟩ := admissiblePair_order_levels G hGc h hh
  obtain ⟨rMean, hrMean, hMean, _⟩ := G_radius G hGc
  obtain ⟨rReal, hrReal, hReal⟩ := admissibleTransformation_mem_on_group_chart G hGc
  obtain ⟨rAxial, hrAxial, hAxial⟩ := retained_mean_transports_on_group_chart G hGc
  let rBase := min r₀ (min rMean (min rReal (1 / 131072)))
  let r := min rBase rAxial
  have hrBase : r ≤ rBase := min_le_left _ _
  have hr : 0 < r := lt_min (lt_min hr₀ (lt_min hrMean (lt_min hrReal (by norm_num)))) hrAxial
  have hr0 : r ≤ r₀ := hrBase.trans (min_le_left _ _)
  have hrM : r ≤ rMean := hrBase.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrR : r ≤ rReal := hrBase.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hrP : r ≤ 1 / 131072 := hrBase.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have hrS : r ≤ 1 / 4096 := hrP.trans (by norm_num)
  let C₂ := C₂old + 1
  have hC₂ : 0 < C₂ := by dsimp only [C₂]; linarith
  obtain ⟨δChart, hδChart, hGroupChart⟩ := pair_group_chart_of_order_levels G hGc h hr hC₂.le
  let c₄ := min δOrder δChart
  have hc₄ : 0 < c₄ := lt_min hδOrder hδChart
  let L : ℝ := Lreal[h]
  let C := 4 * (2 * C₂ + 5)
  let M := 384 * L
  let C₁ := 1 + M + 192 * L * C
  let C₁' := 3 * C₁
  have hL : 1 ≤ L := by dsimp only [L]; exact_mod_cast (by omega : 1 ≤ 2 * h + 1)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hC₁ : 0 < C₁ := by dsimp only [C₁]; positivity
  let P := 12 * (h : ℝ) ^ 2 * Real.sqrt N
  let T₀ := 2 ^ 9 * L * C
  let T₁ := 2 ^ 9 * L * 2
  let Cb := pairSizeConstant c₄ C₁ C₂
  have hCb : 0 ≤ Cb :=
    (by positivity : 0 ≤ 32 * C₁ + 4 * C₂).trans (le_max_left _ _)
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hT₀ : 0 ≤ T₀ := by dsimp only [T₀]; positivity
  have hT₁ : 0 ≤ T₁ := by dsimp only [T₁]; positivity
  let K := 1 + P + T₀ + T₁ + C₂ + 2 * M + 108 * C₁ + Cb + 4 * L * C₂
  have hLC₂ : 0 ≤ 4 * L * C₂ := by positivity
  have hK : 0 < K := by dsimp only [K]; positivity
  let cSmall := min (c₄ / L) (r / K)
  have hSmall : 0 < cSmall := lt_min (by positivity) (by positivity)
  have hBudget {a D : ℝ} (ha : 0 ≤ a) (ha' : a ≤ cSmall) (hD : D ≤ K) : D * a ≤ r := calc
    _ ≤ K * a := mul_le_mul_of_nonneg_right hD ha
    _ ≤ K * (r / K) := mul_le_mul_of_nonneg_left (ha'.trans (min_le_right _ _)) hK.le
    _ = r := by field_simp
  have hs₄ : cSmall ≤ c₄ := (min_le_left _ _).trans (div_le_self hc₄.le hL)
  have hs₁ : cSmall ≤ 1 / 64 := by
    have e := hBudget hSmall.le le_rfl (show (1 : ℝ) ≤ K by dsimp only [K]; linarith)
    simpa only [one_mul] using e.trans (hrS.trans (by norm_num : (1 : ℝ) / 4096 ≤ 1 / 64))
  have hs₂ : cSmall ≤ (4 * L * C₂)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
    have h := hBudget hSmall.le le_rfl (show 4 * L * C₂ ≤ K by dsimp only [K]; linarith)
    linarith
  have hC₁' : 0 < C₁' := mul_pos (by norm_num) hC₁
  refine ⟨c₄, c₄, cSmall, C₁', C₂, hc₄, hc₄, hSmall, hC₁', hC₂,
    min_le_left _ _, hs₁, hs₂, ?_⟩
  intro S hSh U₀ A H α hα hαc hU₀ hPla hForms
  let U := moveC U₀ (aC S • A)
  let W := moveC U (aC S • H)
  let u := pairTransformation S U₀ A H
  have hLEq : (S.L : ℝ) = L := by
    dsimp only [L]
    rw [← hSh]
    exact_mod_cast L_eq S
  have hBlock (p : BPt S) (hp : 1 ≤ p.val.1) :
      let t := admissibleBlockFieldSize S p H
      let t' := admissibleBlockFieldSize S p A
      AdmissibleTransformationGroupChart S .mean U W p r ∧
      (∀ j ≤ p.val.1, ∀ y : Level[S,j], levelPoint S j y ∈ S.Δy p.val →
        ∃ Z : Mat, (admissibleFactorData S .mean U W j).2 y = expU (Complex.I • Z) ∧
          ‖Z‖ ≤ C₂ * t) ∧
      ∀ x : Fine[S], S.ef x ∈ S.Δy p.val →
        ‖(u x : Mat) - 1‖ ≤ 28 * C₁ * t ∧ ‖((u x)⁻¹ : GLN) - (1 : Mat)‖ ≤ 28 * C₁ * t ∧
        ∀ X : Mat, ‖Ad (u x) X‖ ≤ (1 + 3 * (28 * C₁ * t)) * ‖X‖ ∧
          ‖Ad (u x)⁻¹ X‖ ≤ (1 + 3 * (28 * C₁ * t)) * ‖X‖ := by
    intro t t'
    obtain ⟨ht, htc, hHt⟩ := admissibleBlockFieldSize_bounds S p H (by positivity)
      (fun μ x => (hForms μ x).2)
    obtain ⟨ht', ht'c, hAt⟩ := admissibleBlockFieldSize_bounds S p A (by positivity)
      (fun μ x => (hForms μ x).1)
    have htS : t ≤ cSmall := htc.trans (by linarith)
    have ht'S : t' ≤ cSmall := ht'c.trans (by linarith)
    let A' := determiningBlockForm S p A
    let H' := determiningBlockForm S p H
    let U' := moveC U₀ (aC S • A')
    let W' := moveC U' (aC S • H')
    let α' := (S.L : ℝ) ^ 2 * α
    have hα' : 0 ≤ α' := by dsimp only [α']; positivity
    obtain ⟨c, hCentre, hBaseP⟩ := hPla p hp
    have hSize (j : ℕ) (hj : j < p.val.1) : 4 * hS S + 4 ≤ nn (hS S) S.mT S.k j :=
      RetainedInteriorAveragesStep.level_size S (hj.trans_le p.property.1)
    have hSize' (j : ℕ) (hj : j < p.val.1) : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j :=
      (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans (hSize j hj)
    have hδS : cSmall ≤ δOrder := hs₄.trans (min_le_left _ _)
    have hδC : cSmall ≤ δChart := hs₄.trans (min_le_right _ _)
    have hLevels := hOrder S hSh U₀ hU₀ p.val.1 p.property.1 0 c α' t' t hSize
      hα' (hαc.trans hδS) ht' (ht'S.trans hδS) ht (htS.trans hδS) hBaseP (aC S • A') (aC S • H')
      (fun μ _ _ => determiningBlockForm_scaled_le S p A ht' hAt μ _)
      (fun μ _ _ => determiningBlockForm_scaled_le S p H ht hHt μ _)
    have hLevels' := admissiblePairOrderLevels_mono G S U₀ (aC S • A') (aC S • H') p.val.1 0 c
      (C₂' := C₂) ht' ht (by dsimp only [C₂]; linarith) hLevels
    have hP' : 6 * (hS S : ℝ) ^ 2 * (Real.sqrt N * (2 * α')) ≤ min r (1 / 131072) := by
      rw [hSh, show 6 * (h : ℝ) ^ 2 * (Real.sqrt N * (2 * α')) = P * α' by dsimp only [P]; ring]
      exact (hBudget hα' hαc (by dsimp only [K]; linarith)).trans (le_min le_rfl hrP)
    have hT₀' : 2 ^ 9 * (S.L : ℝ) * (4 * (2 * C₂ + 5) * t') ≤ 1 / 4096 := by
      rw [hLEq, show 2 ^ 9 * L * (4 * (2 * C₂ + 5) * t') = T₀ * t' by dsimp only [T₀, C]; ring]
      exact (hBudget ht' ht'S (by dsimp only [K]; linarith)).trans hrS
    have hT₁' : 2 ^ 9 * (S.L : ℝ) * (2 * t) ≤ 1 / 2048 := by
      rw [hLEq, show 2 ^ 9 * L * (2 * t) = T₁ * t by dsimp only [T₁]; ring]
      exact (hBudget ht htS (by dsimp only [K]; linarith)).trans (hrS.trans (by norm_num))
    have hSmallF : C₂ * t ≤ 1 / 32 :=
      (hBudget ht htS (by dsimp only [K]; linarith)).trans (hrS.trans (by norm_num))
    have hRatio : 2 * (384 * (S.L : ℝ) * t) ≤ r := by
      rw [hLEq]
      have h := hBudget ht htS (show 2 * M ≤ K by dsimp only [K]; linarith)
      dsimp only [M] at h
      linarith
    have hLog : 7 * C₁ * t < Real.log 2 := by
      have e := hBudget ht htS (show 36 * C₁ ≤ K by dsimp only [K]; linarith)
      linarith [log_two_gt_eighth, mul_nonneg hC₁.le ht]
    have hC₁' : 384 * (S.L : ℝ) ≤ C₁ := by
      rw [hLEq]
      change M ≤ C₁
      dsimp only [C₁]
      linarith [show 0 ≤ 192 * L * C by positivity]
    have hC₁'' : 192 * (S.L : ℝ) * (4 * (2 * C₂ + 5)) ≤ C₁ := by
      rw [hLEq]
      change 192 * L * C ≤ C₁
      dsimp only [C₁]
      linarith
    obtain ⟨hStep, hR⟩ := pairChainStepData_of_order_levels G hGc S p U₀ (aC S • A') (aC S • H') c
      hU₀ hα' ht' ht hC₂.le hCentre hLevels'
      (fun hV hQ => hMean hV (fun i => (hQ i).trans hrM))
      hP' hT₀' hT₁' hSmallF hC₁' hC₁'' hLog hRatio hrS
    have hMaskedChart := hGroupChart S hSh p U₀ (aC S • A') (aC S • H') c α' t' t
      hU₀ hα' (hαc.trans hδC) ht' (ht'S.trans hδC) ht (htS.trans hδC) hCentre hLevels' hR
    have hA' : AgreesOnBlockForms S p A' A := by
      intro μ y hy hy'
      exact ite_eq_left ⟨hy, hy'⟩
    have hH' : AgreesOnBlockForms S p H' H := by
      intro μ y hy hy'
      exact ite_eq_left ⟨hy, hy'⟩
    have hU' : AgreesOnDeterminingBlock S p 0 U' U := by
      intro μ y hy hy'
      simp only [U', U, moveC, Pi.smul_apply, hA' μ y hy hy']
    have hW' : AgreesOnDeterminingBlock S p 0 W' W := by
      intro μ y hy hy'
      simp only [W', W, U', U, moveC, Pi.smul_apply, hA' μ y hy hy', hH' μ y hy hy']
    refine ⟨admissiblePair_groupChart_of_agreement S p U' U W' W hU' hW' hMaskedChart, ?_, ?_⟩
    · intro j hj y hy
      obtain ⟨z, hz, _, he⟩ := determiningBlock_img S p c hCentre j hj y hy
      obtain ⟨Z, hZ, hZn⟩ := hLevels'.2.2.2 j hj z hz.1 hz.2.1
      have he' := (admissibleFactorData_congr_on_determining_block S .mean p hSize' hU' hW' j hj).2 y hy
      rw [← he, he'] at hZ
      refine ⟨Z, hZ, hZn.trans (mul_le_of_le_one_right (by positivity) ?_)⟩
      have hL' : (1 : ℝ) ≤ Lreal[hS S] := by exact_mod_cast (by omega : 1 ≤ 2 * hS S + 1)
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hL')
    · intro x hx
      have he := pairTransformation_local S U₀ U₀ A' H' A H p
        (fun _ _ _ _ => rfl) hA' hH' x hx
      change admissibleTransformation S .mean U' W' x = u x at he
      have htB : Cb * t ≤ 1 := (hBudget ht htS (by dsimp only [K]; linarith)).trans
        (hrS.trans (by norm_num))
      have ht'B : Cb * t' ≤ 1 := (hBudget ht' ht'S (by dsimp only [K]; linarith)).trans
        (hrS.trans (by norm_num))
      simpa only [he] using admissible_pair_size_of_chain_data_ge_three S p U' W'
        hC₁.le hC₂.le ht' ht htB ht'B hStep x hx
  have hChart (p : BPt S) : AdmissibleTransformationGroupChart S .mean U W p r := by
    by_cases hp : 1 ≤ p.val.1
    · exact (hBlock p hp).1
    · intro j hj
      omega
  have hNorm {p : BPt S} (x : Fine[S]) (hx : S.ef x ∈ S.Δy p.val) :
      ‖(u x : Mat) - 1‖ ≤ r₀ ∧ ∀ X : Mat, ‖Ad (u x) X‖ ≤ 2 * ‖X‖ := by
    by_cases hp : 1 ≤ p.val.1
    · have hB := (hBlock p hp).2.2 x hx
      have ht := admissibleBlockFieldSize_bounds S p H (show 0 ≤ cSmall / 2 by positivity)
        (fun μ x => (hForms μ x).2)
      have hb := hBudget ht.1 (ht.2.1.trans (by linarith))
        (show 84 * C₁ ≤ K by dsimp only [K]; linarith)
      refine ⟨hB.1.trans ?_, fun X => (hB.2.2 X).1.trans ?_⟩
      · linarith only [hb, hr0, mul_nonneg hC₁.le ht.1]
      · exact mul_le_mul_of_nonneg_right (by linarith only [hb, hrS]) (norm_nonneg X)
    · have he := pairTransformation_scale_zero S U₀ A H p (by omega) x hx
      change u x = 1 at he
      rw [he]
      refine ⟨by simp only [Units.val_one, sub_self, norm_zero]; exact hr₀.le, fun X => ?_⟩
      rw [Ad_one]
      linarith [norm_nonneg X]
  have hDomain : AdmissibleTransformationDomain S .mean U W u := by
    intro p j hj y hy
    have hp : 1 ≤ p.val.1 := by omega
    let z := embedSite[S] j y
    have hZ : levelPoint S j z ∈ S.Δy p.val := by
      change levelPoint S j (embedSite[S] j y) ∈ _
      rwa [levelPoint_up S (hj.trans_le p.property.1)]
    have hFine : S.ef (liftSite[S] j z) ∈ S.Δy p.val := by
      change levelPoint S 0 _ ∈ _
      rw [levelPoint_ups S ((hj.trans_le p.property.1).le)]
      exact hZ
    obtain ⟨Z, hZ', hZn⟩ := (hBlock p hp).2.1 j hj.le z hZ
    have ht := admissibleBlockFieldSize_bounds S p H (show 0 ≤ cSmall / 2 by positivity)
      (fun μ x => (hForms μ x).2)
    have hb := hBudget ht.1 (ht.2.1.trans (by linarith)) (show C₂ ≤ K by dsimp only [K]; linarith)
    have hZn' : ‖Z‖ ≤ 1 / 32 := hZn.trans (hb.trans (hrS.trans (by norm_num)))
    refine ⟨⟨(hNorm (liftSite[S] j z) hFine).2, ?_⟩, ⟨?_, ?_⟩⟩
    · intro q i
      exact (norm_le_pi_norm _ i).trans ((expsG_bound_of_quot hr.le hrS
        ((hChart p j hj).2.2.2.2.1 y hy q)).trans (by linarith))
    · intro X
      rw [hZ']
      exact (norm_adjoint_of_small_exp Z X hZn').trans
        (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg X))
    · intro q i
      exact (norm_le_pi_norm _ i).trans ((expsG_bound_of_quot hr.le hrS
        ((hChart p j hj).2.2.2.2.2.1 y hy q)).trans (by linarith))
  have hAnalytic (p : BPt S) := admissiblePair_analyticChart_of_groupChart S p U W hr.le hrS (hChart p)
  refine ⟨⟨admissibleTransformation_spec S .mean U W hDomain, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hAnalytic⟩, ?_⟩
  · intro p U₀' A' H' hU hA hH x hx
    exact pairTransformation_local S U₀ U₀' A H A' H' p hU hA hH x hx
  · intro x
    let p := determiningBlockOfFine S x
    exact pairTransformation_analyticAt_of_chart S U₀ A H p (hAnalytic p) x
      (mem_determiningBlockOfFine S x)
  · intro hA hH x
    have hU := real_move G S U₀ A hU₀ hA
    exact hReal S .mean U W
      (fun p j hj => (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans
        (RetainedInteriorAveragesStep.level_size S (hj.trans_le p.property.1)))
      hU (real_move G S U H hU hH) (fun p => admissiblePair_groupChart_mono S p U W hrR (hChart p)) x
  · rintro rfl x
    exact pairTransformation_zero S U₀ A x
  · intro v hv
    exact pairTransformation_covariant_of_chart S U₀ A H v hv hAnalytic
  · intro p hp _ _ _ _ x hx
    let t := admissibleBlockFieldSize S p H
    have ht : 0 ≤ t := (admissibleBlockFieldSize_bounds S p H (show 0 ≤ cSmall / 2 by positivity)
      (fun μ z => (hForms μ z).2)).1
    have hsize : 28 * C₁ * t ≤ 12 * C₁' * t := by
      calc
        _ ≤ 36 * C₁ * t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hC₁.le) ht
        _ = _ := by dsimp only [C₁']; ring
    have hadj : 1 + 3 * (28 * C₁ * t) ≤ 1 + 36 * C₁' * t := by
      calc
        _ ≤ 1 + 3 * (12 * C₁' * t) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hsize (by norm_num))
        _ = _ := by ring
    obtain ⟨hu, hu', hAd⟩ := (hBlock p hp).2.2 x hx
    exact ⟨hu.trans hsize, hu'.trans hsize, fun X =>
      ⟨(hAd X).1.trans (mul_le_mul_of_nonneg_right hadj (norm_nonneg X)),
        (hAd X).2.trans (mul_le_mul_of_nonneg_right hadj (norm_nonneg X))⟩⟩
  · intro p hp x hx
    exact pairTransformation_scale_zero S U₀ A H p hp x hx
  · intro x
    let p := determiningBlockOfFine S x
    change principalAdmissibleTransformation S .mean U W x = admissibleTransformation S .mean U W x
    have hsize (j : ℕ) (hj : j < p.val.1) : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j :=
      (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans
        (RetainedInteriorAveragesStep.level_size S (hj.trans_le p.property.1))
    exact principalAdmissibleTransformation_eq_series_on_block S .mean U W p hsize
      (hrS.trans_lt (by norm_num)) (hChart p) x (mem_determiningBlockOfFine S x)
  · intro hA hH
    have hUreal := real_move G S U₀ A hU₀ hA
    have hWreal := real_move G S U H hUreal hH
    have hrAx : r ≤ rAxial := min_le_right _ _
    have hRaw (V : Cfg[S]) (hV : IsGField G V)
        (hAv : ∀ p j, j < p.val.1 → BlockAveragingGroupChart S p j r (averaged S V j))
        (hTr : ∀ p j, j < p.val.1 → BlockTransportGroupChart S .mean p j r (averaged S V j)) :
        AxialTransportData G S .mean V := by
      have hLocal (p : BPt S) (j : ℕ) (hj : j < p.val.1) (x : Level[S,j])
          (hx : levelPoint S j x ∈ S.Δy p.val) :=
        hAxial S V p hV
          (fun l hl => (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans
            (RetainedInteriorAveragesStep.level_size S (hl.trans_le p.property.1)))
          (fun l hl μ y hy hy' q Γ Γ' => (hAv p l hl μ y hy hy' q Γ Γ').trans hrAx)
          (fun l hl y hy q i => (hTr p l hl y hy q i).trans hrAx)
          j hj (parent S j x) (parent_mem_determining_block S p hj x hx) (parentCoordinate S j x)
      exact ⟨fun p j hj x hx => (hLocal p j hj x hx).1,
        fun p j hj x hx _ i => ((hLocal p j hj x hx).2 i).trans (by norm_num)⟩
    exact ⟨hRaw U hUreal (fun p j hj => (hChart p j hj).1)
      (fun p j hj => (hChart p j hj).2.2.2.1),
      hRaw W hWreal (fun p j hj => (hChart p j hj).2.1)
      (fun p j hj => (hChart p j hj).2.2.2.2.1)⟩
  · intro x
    exact (hNorm (p := determiningBlockOfFine S x) x (mem_determiningBlockOfFine S x)).1

/-- The retained pair conclusions on the torus for all odd lattice spacings, with a uniform
bound on the displacement from the identity. -/
theorem retained_admissible_pair_small_fields_all_scales (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ c₄ c₄' cSmall C₁ C₂ : ℝ, 0 < c₄ ∧ 0 < c₄' ∧ 0 < cSmall ∧ 0 < C₁ ∧ 0 < C₂ ∧
      cSmall ≤ c₄' / Lreal[h] ∧ cSmall ≤ 1 / 64 ∧ cSmall ≤ (4 * Lreal[h] * C₂)⁻¹ ∧
      ∀ (S : SeqDom), hS S = h →
        2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
        ∀ (U₀ : Cfg[S]) (A H : Forms[S]) (α : ℝ), 0 ≤ α → (S.L : ℝ) ^ 2 * α ≤ cSmall →
          IsGField G U₀ →
          (∀ j ≤ S.k, ∀ μ ν x, μ ≠ ν → PlaqIn (S.ef ⁻¹' S.Ω j) μ ν x →
            hs ((plaq U₀ μ ν x : Mat) - 1) ≤ α * (a0 S / sp S.L S.k j) ^ 2) →
          (∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ ≤ cSmall / 2 ∧
            vectorBlockSpacing S x * ‖H μ x‖ ≤ cSmall / 2) →
          AdmissiblePairAt G S U₀ A H c₄ C₁ C₂ ∧
            ∀ x : Fine[S], ‖(pairTransformation S U₀ A H x : Mat) - 1‖ ≤ r₀ := by
  obtain ⟨c₄, c₄', cSmall, C₁, C₂, h₄, h₄', hs, h₁, h₂, hs₁, hs₂, hs₃, h⟩ :=
    retained_admissible_pair_small_fields_of_block_charts G hGc h hh hr₀
  refine ⟨c₄, c₄', cSmall, C₁, C₂, h₄, h₄', hs, h₁, h₂, hs₁, hs₂, hs₃, ?_⟩
  intro S hSh hRM U₀ A H α hα hαc hU₀ hPla hForms
  exact h S hSh U₀ A H α hα hαc hU₀
    (fun p hp => determiningBlock_chart_plaquettes S p hp hRM U₀ hα hPla) hForms

/-- The original large-spacing interface is a specialisation of the
small-field chart for all odd lattice spacings. -/
theorem retained_admissible_pair_small_fields (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ c₄ c₄' cSmall C₁ C₂ : ℝ, 0 < c₄ ∧ 0 < c₄' ∧ 0 < cSmall ∧ 0 < C₁ ∧ 0 < C₂ ∧
      cSmall ≤ c₄' / Lreal[h] ∧ cSmall ≤ 1 / 64 ∧ cSmall ≤ (4 * Lreal[h] * C₂)⁻¹ ∧
      ∀ (S : SeqDom), hS S = h → 11 ≤ S.L →
        2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
        ∀ (U₀ : Cfg[S]) (A H : Forms[S]) (α : ℝ), 0 ≤ α → (S.L : ℝ) ^ 2 * α ≤ cSmall →
          IsGField G U₀ →
          (∀ j ≤ S.k, ∀ μ ν x, μ ≠ ν → PlaqIn (S.ef ⁻¹' S.Ω j) μ ν x →
            hs ((plaq U₀ μ ν x : Mat) - 1) ≤ α * (a0 S / sp S.L S.k j) ^ 2) →
          (∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ ≤ cSmall / 2 ∧
            vectorBlockSpacing S x * ‖H μ x‖ ≤ cSmall / 2) →
          AdmissiblePairAt G S U₀ A H c₄ C₁ C₂ ∧
            ∀ x : Fine[S], ‖(pairTransformation S U₀ A H x : Mat) - 1‖ ≤ r₀ := by
  obtain ⟨c₄, c₄', cSmall, C₁, C₂, h₄, h₄', hs, h₁, h₂, hs₁, hs₂, hs₃, h⟩ :=
    retained_admissible_pair_small_fields_all_scales G hGc h hh hr₀
  exact ⟨c₄, c₄', cSmall, C₁, C₂, h₄, h₄', hs, h₁, h₂, hs₁, hs₂, hs₃,
    fun S hS' _ => h S hS'⟩

/-- The admissible transformation over a complex configuration, with
all three clauses and the assertion on the sites of the first layer. -/
theorem retained_admissible_pair (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) : RetainedAdmissiblePairStatement G h := by
  obtain ⟨r, hr, _, hComplex⟩ := pairTransformation_mem_complexified_of_real_chart G hGc
  obtain ⟨c₄, c₄', cSmall, C₁, C₂, hc₄, hc₄', hc, hC₁, hC₂, h₁, h₂, h₃, hField⟩ :=
    retained_admissible_pair_small_fields G hGc h hh hr
  refine ⟨c₄, c₄', cSmall, C₁, C₂, hc₄, hc₄', hc, hC₁, hC₂, h₁, h₂, h₃, ?_⟩
  intro S hS hL hRM U₀ A H α hα hαc hU₀ hPla hLie hNorm
  obtain ⟨D, hOpen, hConvex, hZero, hMem⟩ :=
    exists_pair_weighted_open_chart (N := N) S (cSmall / 2) (by positivity)
  have hD : (A, H) ∈ D := (hMem (A, H)).2 (fun μ x =>
    ⟨(hNorm μ x).1.trans_lt (by linarith), (hNorm μ x).2.trans_lt (by linarith)⟩)
  have hFields (p : Forms[S] × Forms[S]) (hp : p ∈ D) :=
    hField S hS hL hRM U₀ p.1 p.2 α hα hαc hU₀ hPla (fun μ x =>
      ⟨((hMem p).1 hp μ x).1.le, ((hMem p).1 hp μ x).2.le⟩)
  refine ⟨(hFields (A, H) hD).1, ?_⟩
  intro x
  exact hComplex S U₀ D hOpen hConvex hZero x
    (fun p hp => (hFields p hp).1.holomorphic x)
    (fun p hp => (hFields p hp).2 x)
    (fun p hp hA hH => (hFields p hp).1.real hA hH x)
    (A, H) hD (fun μ y => (hLie μ y).1) (fun μ y => (hLie μ y).2)

end
end CoreLean.RetainedAdmissiblePair
