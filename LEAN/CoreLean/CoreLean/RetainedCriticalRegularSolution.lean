import CoreLean.RetainedCriticalRegularConstraint
import CoreLean.RetainedCriticalConfigurations
import CoreLean.RetainedLandauBox

/-! The continued critical field in the flat Landau chart. -/

namespace CoreLean.RetainedVariational

open Lattices LatticePaths SeqDom SequenceAverages SequenceIndex RelativeAverage SFCov
  RetainedGauge WalkLocal PairConcrete BlockFormDirichlet SequenceOperators Blocks SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Ω[" S "]" => (Set.univ : Set (Tor (ellT (SeqDom.L S) (SeqDom.mT S))))
local notation "logUnit" => (fun W : Matˣ => LogM (W : Mat))

omit [NeZero N] in
/-- The identity field has zero second-order wide-class norm. -/
theorem critical_regular_trivial_wide (S : SeqDom) (G : GaugeGroup N) :
    S.toDomSeq.RegWide G S.mM (oneC : Cfg[S]) 0 Set.univ true := by
  intro j hj c size hc hSites
  refine ⟨fun _ => 1, 0, fun _ _ => G.carrier.one_mem, ?_, ?_, ?_⟩
  · intro μ x hx hx'
    simp [oneC, G.zero_mem_lie]
  · intros
    simp
  · intros
    simp [Blocks.DomSeq.DsDA, Blocks.DomSeq.DA]

theorem critical_regular_field_norm_of_regional (S : SeqDom) (U : Cfg[S]) (A : Forms[S])
    {B : ℝ} (hReg : RegionalGaugeBounds S U A B) :
    landauFieldNorm U (fun _ => 1) A ≤ B := by
  have atSite (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
      vectorBlockSpacing S x * ‖A μ x‖ ≤ B ∧
      ∀ ν, vectorBlockSpacing S x ^ 2 * ‖Dfw (aC S) U ν (A μ) x‖ ≤ B := by
    let j := S.toDomSeq.sc x
    have hj : j ≤ S.k := S.toDomSeq.sc_le x
    have hx : S.ef x ∈ S.Ω j := S.mem_toDomSeq_Ω.mp (S.toDomSeq.mem_sc x)
    obtain ⟨hV, hD, _, _⟩ := hReg j hj μ x hx
    simpa only [sp, vectorBlockSpacing, mul_comm] using And.intro hV hD
  refine max_le ?_ ?_
  · apply landauValueNorm_le
    intro μ x
    simpa only [landauSiteWeight, one_mul, neg_neg, Real.rpow_one] using (atSite μ x).1
  · apply landauValueNorm_le
    intro p x
    simpa only [landauSiteWeight, one_mul, neg_neg, Real.rpow_ofNat] using (atSite p.2 x).2 p.1

/-- The physical lift (H_0) has values in the complexified Lie algebra. -/
theorem critical_regular_lift_lieForms (S : SeqDom) (hG : G.LieInput) (U : Cfg[S])
    (b : retainedLayerBonds S Ω[S] → Mat) :
    retainedCriticalLiftZero hG U b ∈ lieForms hG := by
  let H := retainedCriticalLiftZero hG U b
  let D := S.ef ⁻¹' Ω[S]
  have hPi : piF1 hG D H = H := CompressedInverse.P_cinv (piF1_idem hG D) _
  intro μ x
  have hp := congrFun (congrFun hPi μ) x
  rw [SFBounds.piF1_apply_mem S hG (ΩD := D) H (μ := μ) (x := x)
    (Set.mem_univ _) (Set.mem_univ _)] at hp
  change H μ x ∈ G.lieC
  rw [← hp]
  exact proj_mem hG _

/-- On the observation sequence the Landau representative of the
continued field is the same physical second solution used by the
weighted response estimate. -/
theorem critical_regular_landau_solution (S : SeqDom) (hG : G.LieInput)
    (hComplex : G.carrier ≤ G.complexified) (W : Cfg[S])
    {a₄ B_H C₆ a₅ B₅ ε B₂ : ℝ}
    (d : RetainedCriticalSolutionData hG (oneC : Cfg[S]) 0 a₄ B_H C₆)
    (hSol : RetainedCriticalConfigurationsConclusion d a₅ B₅)
    (hLandau : RetainedLandauGaugeAt S hG Ω[S] oneC W ε B₂) (hSmall : B₂ * ε ≤ a₅)
    (hCrit : CriticalField S hG W)
    (hRows : ∀ c : LBond S, QGood1 (hS S) S.mT S.k W c.scale c.val.2.2
      (crd S c.scale c.val.2.1)) :
    ∃ u : Site (SequenceAverages.N0 S) → Matˣ, (∀ x, u x ∈ G.carrier) ∧
      W.gauge (fun x => (u x)⁻¹) = AverageHolo.moveC oneC
        (aC S • retainedCriticalSolution d
          (fun c => constraintField S .mean (layerData S W) (layerData S oneC) c.val)) := by
  obtain ⟨u, A, hu, _, hA, hMove, hGauge, hBounds, hRel⟩ := hLandau
  let v := fun x => (u x)⁻¹
  have hv (x) : v x ∈ G.carrier := G.carrier.inv_mem (hu x)
  have hCov (x : Site (SequenceAverages.N0 S)) (X : Mat) : ‖Ad (v x) X‖ ≤ 2 * ‖X‖ := by
    rw [GaugeGroup.opNorm_Ad (hv x)]
    linarith only [norm_nonneg X]
  have hCritV := hCrit.gauge_of_rows hComplex v hv
    (Qseq_gauge_loc_active S W v hCov (fun _ hj => RetainedInteriorAveragesStep.level_size S hj) hRows)
  have hCritA : CriticalField S hG (AverageHolo.moveC oneC (fun i x => aC S • A i x)) := by
    change CriticalField S hG (AverageHolo.moveC oneC (aC S • A))
    rw [← hMove]
    exact hCritV
  have hNorm := (critical_regular_field_norm_of_regional S oneC A hBounds).trans hSmall
  have hEq := hSol.2.1 A hA hGauge hNorm hCritA
  have hConstraint : retainedLinearisingConstraint Ω[S] oneC A =
      (fun c => constraintField S .mean (layerData S W) (layerData S oneC) c.val) := by
    funext c
    rw [retained_critical_torus_constraint, hRel]
  rw [hConstraint] at hEq
  exact ⟨u, hu, hEq ▸ hMove⟩

/-- The weighted response bounds the original fine plaquette read from
the observation field. -/
theorem critical_regular_plaquette_of_observation_solution (S T : SeqDom)
    (hG : G.LieInput) (hL : T.L = S.L) (hk : T.k = S.k)
    (hComplex : G.carrier ≤ G.complexified) (U : Cfg[S])
    (P : Set CoverSite) (w : Site (SequenceAverages.N0 T) → Matˣ)
    (hw : ∀ x, w x ∈ G.carrier) (hInj : Set.InjOn (reduceCover (SequenceAverages.N0 T)) P)
    {a₄ B_H C₆ a₅ B₅ ε B₂ : ℝ} (d : RetainedCriticalSolutionData hG (oneC : Cfg[T]) 0 a₄ B_H C₆)
    (hSol : RetainedCriticalConfigurationsConclusion d a₅ B₅)
    (hEst : RetainedCriticalSolutionEstimates d 0)
    (z : Site (SequenceAverages.N0 T)) (r θ θb B K κ β : ℝ)
    (hθ : 0 ≤ θ) (hθb : θ ≤ θb / 2) (hB : 0 ≤ B) (hK : 0 ≤ K) (hκ : 0 ≤ κ) (hβ : 0 ≤ β)
    (hC₆ : 0 ≤ C₆)
    (hLift : RetainedPairMinimiserBound Ω[T] (oneC : Cfg[T]) (dirichletH0 hG Ω[T] oneC) θb B)
    (i k : Fin 4) (p : CoverSite) (hp : CoverPlaqIn P i k p) (m : ℕ)
    (inside : retainedLayerBonds T Ω[T] → Prop) :
    let W := gaugedCoverExtension P (fun i x => U i (reduceCover (SequenceAverages.N0 S) x)) w
    let b := fun c : retainedLayerBonds T Ω[T] =>
      constraintField T .mean (layerData T W) (layerData T oneC) c.val
    let X := B * (K * β)
    let C₅ := (1 + d.κ') * (1 + d.B) * (2 * d.κ + 18 * d.κ' + 72 * T.L / d.c₄)
    let ρ := B * (K * max κ (Real.exp (-θ * (r - 2)) * β)) / Real.exp (-θ * (12 * T.L)) +
      (C₆ + 4 * C₅) * X ^ 2
    RetainedLandauGaugeAt T hG Ω[T] oneC W ε B₂ →
    B₂ * ε ≤ a₅ → CriticalField T hG W →
    (∀ c : LBond T, QGood1 (hS T) T.mT T.k W c.scale c.val.2.2 (crd T c.scale c.val.2.1)) →
    (∀ c, c.val.ac * ‖b c‖ ≤ K * β) →
    (∀ c, inside c → c.val.ac * ‖b c‖ ≤ K * κ) →
    (∀ c, ¬ inside c → r - 2 ≤ T.dF (layerInitialCenter c.val).val z) →
    X ≤ a₄ → C₆ * X ≤ 1 → 0 ≤ C₅ → ρ ≤ 1 / 512 →
    (∀ x ∈ ({reduceCover (SequenceAverages.N0 T) p,
      reduceCover (SequenceAverages.N0 T) p + unit _ i,
      reduceCover (SequenceAverages.N0 T) p + unit _ k} : Set (Site (SequenceAverages.N0 T))),
      sp S.L S.k m ≤ vectorBlockSpacing T x ∧ T.dF (bc T.toDomSeq x) z ≤ 12 * T.L) →
    hs ((plaq U i k (reduceCover (SequenceAverages.N0 S) p) : Mat) - 1) ≤
      10 * ρ * (a0 S / sp S.L S.k m)^2 := by
  intro W b X C₅ ρ hLandau hSmall hCrit hRows hAll hNear hFar hXa hXC₆ hC₅ hρ hStencil
  obtain ⟨u, hu, hGauge⟩ := critical_regular_landau_solution T hG hComplex W d hSol hLandau hSmall hCrit hRows
  let x := reduceCover (SequenceAverages.N0 T) p
  let a := sp S.L S.k m
  have ha : 0 ≤ a := (Lattices.sp_pos S.Lpos m).le
  have hρ₀ : 0 ≤ ρ := by
    dsimp only [ρ]
    exact add_nonneg
      (div_nonneg (mul_nonneg hB (mul_nonneg hK (hκ.trans (le_max_left _ _)))) (Real.exp_pos _).le)
      (mul_nonneg (add_nonneg hC₆ (mul_nonneg (by norm_num) hC₅)) (sq_nonneg _))
  have hAt (y : Site (SequenceAverages.N0 T))
      (hy : y ∈ ({x, x + unit _ i, x + unit _ k} : Set (Site (SequenceAverages.N0 T)))) :=
    critical_regular_observation_response hG (oneC : Cfg[T]) d hEst b z r θ θb B K κ β hθ hθb hB hK hκ hβ
      hC₆ hLift inside hAll hNear hFar (critical_regular_lift_lieForms T hG oneC b)
      hXa hXC₆ hC₅ a ha y (hStencil y hy).1 (hStencil y hy).2
  have hx := hAt x (Set.mem_insert _ _)
  have hi := hAt (x + unit _ i) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hk' := hAt (x + unit _ k)
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  exact critical_regular_local_plaquette_from_gauge hG S T hL hk U P w u hw hu hInj
    (retainedCriticalSolution d b) hGauge i k p hp m hρ₀ hρ
    ⟨hx.1 i, hi.1 k, hk'.1 i, hx.1 k, hx.2 i k, hx.2 k i⟩

/-- Common constants for the axial-to-Landau theorem and the zero-current
critical chart. Both constructions use the same auxiliary sequence. -/
theorem critical_regular_flat_solution_settings (R : SeqDom) (G : GaugeGroup N)
    (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) :
    ∃ (M₁ R₁ : ℕ) (ϱ c₅ B₂ a₄ B_H C₆ a₅ B₅ θ C₅ : ℝ),
      10 ≤ M₁ ∧ 21 * R.L ≤ R₁ ∧ 0 < ϱ ∧ 0 < c₅ ∧ 0 ≤ B₂ ∧
      0 < a₄ ∧ 0 < B_H ∧ 1 ≤ C₆ ∧ 0 < a₅ ∧ 0 ≤ B₅ ∧ 0 < θ ∧ 0 ≤ C₅ ∧
    ∀ (T : SeqDom), T.L = R.L → M₁ ≤ T.L ^ T.mM → R₁ ≤ T.R →
      ϱ ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) → 10 * T.L ^ T.mM < T.L ^ T.mT →
      (∃ d : RetainedCriticalSolutionData hG (oneC : Cfg[T]) 0 a₄ B_H C₆,
        RetainedCriticalConfigurationsConclusion d a₅ B₅ ∧ RetainedCriticalSolutionEstimates d 0 ∧
        RetainedPairMinimiserBound Ω[T] (oneC : Cfg[T]) (dirichletH0 hG Ω[T] oneC) θ B_H ∧
        (1 + d.κ') * (1 + d.B) * (2 * d.κ + 18 * d.κ' + 72 * T.L / d.c₄) = C₅) ∧
      (∀ (W : Cfg[T]) (α β : ℝ), 0 < α → 0 ≤ β → RegularField T hG W α →
        InAxialGauge T .mean oneC W →
        (∀ c : LBond T, ‖(layerData T W c : Mat) - 1‖ ≤ β) →
        ((T.L : ℝ)^T.mM + 1) * α + β ≤ c₅ →
        RetainedLandauGaugeAt T hG Ω[T] oneC W (α + β) B₂) := by
  obtain ⟨M₁, R₁, ϱ₁, hϱ₁, c₅, B₂, hc₅, hB₂, hGauge⟩ :=
    retained_landau_gauge R G hG hGc hconn
  obtain ⟨M₂, R₂, ϱ₂, hM₂, hR₂, a₄, B_H, C₆, a₅, B₅, θ, C₅, ha₄, hBH,
    hC₆, ha₅, hB₅, hθ, hC₅, hCritical⟩ := retained_critical_configurations_with_estimates R hG hGc hconn
  refine ⟨max M₁ M₂, max R₁ R₂, max ϱ₁ ϱ₂, c₅, B₂, a₄, B_H, C₆, a₅, B₅, θ, C₅,
    hM₂.trans (le_max_right _ _), hR₂.trans (le_max_right _ _), hϱ₁.trans_le (le_max_left _ _),
    hc₅, hB₂, ha₄, hBH, hC₆, ha₅, hB₅, hθ, hC₅, ?_⟩
  intro T hL hM hR hϱ hLarge
  refine ⟨?_, ?_⟩
  · have hSmall : (((T.L ^ T.mM : ℕ) : ℝ) + 1) * 0 ≤ a₅ := by rw [mul_zero]; exact ha₅.le
    obtain ⟨d, hSol, hEst, hLift, hEq, -, -⟩ := hCritical T hL ((le_max_right _ _).trans hM)
      ((le_max_right _ _).trans hR) ((le_max_right _ _).trans hϱ) hLarge oneC 0 le_rfl
      (regular_oneC T hG 0 le_rfl) (critical_regular_trivial_wide T G) hSmall
    refine ⟨d, hSol, ?_, hLift, hEq⟩
    simpa only [mul_zero] using hEst
  · intro W α β hα hβ hReg hAx hData hSmall
    refine hGauge T hL ((le_max_left _ _).trans hM) ((le_max_left _ _).trans hR)
      ((le_max_left _ _).trans hϱ) hLarge Ω[T] (Or.inl rfl) (fun _ _ => Or.inl rfl) oneC W α β
      hα hβ (regular_oneC T hG α hα.le) hReg (fun m _ => regWide_oneC (T.truncate m) G α hα.le)
      hAx ?_ hSmall
    intro c
    have hOne : layerData T (oneC : Cfg[T]) c = 1 := by unfold layerData; rw [averaged_oneC]; rfl
    rw [hOne, _root_.inv_one, mul_one]
    exact hData c

/-- A single radius makes the contribution of exterior data as small
as the improvement requires. -/
theorem critical_regular_exterior_radius {θ A ε : ℝ} (hθ : 0 < θ)
    (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ r : ℕ, 4 ≤ r ∧ A * Real.exp (-θ * ((r : ℝ) - 2)) ≤ ε := by
  let b := ε / (A + 1)
  have hb : 0 < b := div_pos hε (by positivity)
  obtain ⟨r, hr⟩ := exists_nat_gt (max 4 (-Real.log b / θ + 2))
  have hr₀ : 4 ≤ r := by exact_mod_cast ((le_max_left _ _).trans hr.le : (4 : ℝ) ≤ r)
  have hr₁ := (le_max_right 4 (-Real.log b / θ + 2)).trans hr.le
  have hlog : -Real.log b / θ ≤ (r : ℝ) - 2 := by linarith only [hr₁]
  have hExp : Real.exp (-θ * ((r : ℝ) - 2)) ≤ b := by
    rw [← Real.exp_log hb, Real.exp_le_exp]
    have h := (div_le_iff₀ hθ).mp hlog
    linarith only [h, mul_comm ((r : ℝ) - 2) θ]
  refine ⟨r, hr₀, ?_⟩
  calc
    _ ≤ A * b := mul_le_mul_of_nonneg_left hExp hA
    _ ≤ (A + 1) * b := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hb.le
    _ = ε := by rw [mul_comm, show b = ε / (A + 1) from rfl, div_mul_cancel₀ _ (by positivity)]

/-- The estimate obtained with the maximum of the two data bounds
implies the manuscript's plaquette improvement coefficient. -/
theorem critical_regular_response_coefficient
    {L B K θ e Cax K₁ Cs α ε C₆ C₅ CJ : ℝ}
    (hL : 1 ≤ L) (hB : 0 ≤ B) (hK : 0 ≤ K) (he : 0 ≤ e) (hCax : 0 ≤ Cax)
    (hK₁ : 0 ≤ K₁) (hCs : 1 ≤ Cs) (hα : 0 ≤ α) (hε : 0 ≤ ε)
    (hC₆ : 0 ≤ C₆) (hC₅ : 0 ≤ C₅) (hCJ : 0 ≤ CJ) :
    let β := Cs * L^2 * α + K₁ * ε
    let κ := (Cax * L^2 + K₁) * ε
    let X := B * (K * β)
    let KH := max 1 (B * K / Real.exp (-θ * (12 * L)))
    let B' := 10 * KH * (Cax * L^2 + 2 * K₁) + K₁ + 1
    let ρ := B * (K * max κ (e * β)) / Real.exp (-θ * (12 * L)) + (C₆ + 4 * C₅) * X^2
    10 * KH * e * Cs * L^2 ≤ 1 / (8 * (1 + CJ)) →
    80 * (1 + CJ) * (C₆ + 4 * C₅) * Cs * L^2 * (B * K) * X ≤ 1 →
    10 * ρ ≤ max (2 * B' * ε) (α / (2 * (1 + CJ))) := by
  intro β κ X KH B' ρ hRadius hSmall
  have hβ : 0 ≤ β := by dsimp only [β]; positivity
  have hκ : 0 ≤ κ := by dsimp only [κ]; positivity
  have hKH : 1 ≤ KH := le_max_left _ _
  have hX : 0 ≤ X := mul_nonneg hB (mul_nonneg hK hβ)
  have hMax : max κ (e * β) ≤ κ + e * β :=
    max_le (le_add_of_nonneg_right (mul_nonneg he hβ)) (le_add_of_nonneg_left hκ)
  have hLin : B * (K * max κ (e * β)) / Real.exp (-θ * (12 * L)) ≤ KH * (κ + e * β) := by
    rw [← mul_assoc, mul_div_right_comm]
    exact mul_le_mul (le_max_right _ _) hMax (hκ.trans (le_max_left _ _))
      (hKH.trans' zero_le_one)
  have hConst : 1 ≤ 8 * (1 + CJ) * Cs * L^2 := by
    have h₁ : 1 ≤ (1 + CJ) * Cs := one_le_mul_of_one_le_of_one_le (by linarith) hCs
    have h₂ : 1 ≤ (1 + CJ) * Cs * L^2 :=
      one_le_mul_of_one_le_of_one_le h₁ (one_le_pow₀ hL)
    nlinarith only [h₂]
  have hρ := CriticalRegularArith.ten_rho (KH := KH) (e := e) (Cax := Cax)
    (Cs := Cs) (K₁ := K₁) (L := L) (ε₀ := α) (ε₁ := ε) (CJ := CJ)
    (Bb := B * K) (X := X) (C₆₅ := C₆ + 4 * C₅)
    (hKH.trans' zero_le_one) he (hCs.trans' zero_le_one) hK₁ hα hε (by positivity)
    (mul_nonneg hB hK) hX hCJ ((mul_assoc B K β).symm)
    hRadius hSmall hConst (by linarith only [hKH])
  have hTen : 10 * ρ ≤ 10 * (KH * (κ + e * β) + (C₆ + 4 * C₅) * X^2) :=
    mul_le_mul_of_nonneg_left (add_le_add hLin le_rfl) (by norm_num)
  exact hTen.trans (hρ.trans (CriticalRegularArith.eps_p (B' := B') hCJ).1)

end

end CoreLean.RetainedVariational
