module

public import CoreLean.RetainedPairOperatorsStatement
public import CoreLean.PairDirichletReferenceLayer
public import CoreLean.BlockFormWideTorusPositivity
public import CoreLean.RetainedVariationalSupportedKernel

@[expose] public section

/-! The reference block form at the unperturbed physical propagator. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators
  SmallFieldBlocks SFBounds ConcretePairing BlockFormDirichlet BlockHolonomies
  BlockFormDirichlet.LayerBump PairConcrete CompressedInverse MultiscaleAverages SequenceSymmetry
open scoped Classical Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "EN" => EuclideanSpace ℂ (Fin N × Fin N)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Layer[" ΩD "]" => retainedLayerBonds S ΩD
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

/-- The real transport and constraint average for the reference block use only
plaquettes in the neighbourhood of a wide Dirichlet domain. -/
theorem retained_pair_reference_real_of_local_plaquettes (hG : G.LieInput)
    (hGc : IsClosed G.mats) (L : ℕ) (hL : 3 ≤ L) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (T : SeqDom), T.L = L → 4 * T.L ≤ T.R * T.L ^ T.mM →
    ∀ (ΩD : Set (Tor (ellT T.L T.mT))), WideDom T (T.ef ⁻¹' ΩD) →
    ∀ (U : Config N (SequenceAverages.N0 T)), LatticeKappa.IsGField G U → ∀ εp : ℝ,
      0 ≤ εp → εp ≤ ε →
      (∀ l, 4 * hS T + 4 ≤ nn (hS T) T.mT T.k l) →
      (∀ j ≤ T.k, PlaqBoundHS U (T.toDomSeq.Ω j ∩ nearD T (T.ef ⁻¹' ΩD))
        (εp * (a0 T / sp T.L T.k j)^2)) →
      (∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y,
        (Wf T U y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) ∧
      (∀ (A : Form1 N (SequenceAverages.N0 T)), (∀ i x, A i x ∈ G.lie) →
        ∀ c, Qseq T (fun _ => True) logM U A c ∈ G.lie) := by
  let h := (L - 1) / 2
  have hh : 1 ≤ h := by dsimp only [h]; omega
  obtain ⟨cW, hcW, hW⟩ := Wf_mem_G_of_scaled_plaquettes_on h hh G hGc
  obtain ⟨cQ, hcQ, hQ⟩ := Qseq_mem_lie_of_plaquettes_uniform_on G hGc hG L hL
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  refine ⟨min (cW / (L : ℝ)^2) cQ, lt_min (div_pos hcW (pow_pos hLpos 2)) hcQ, ?_⟩
  intro T hTL hRM ΩD hWide U hU εp hεp hε hn hPlaquettes
  let D := T.ef ⁻¹' ΩD
  have hP (j : ℕ) (hj : j ≤ T.k) :
      PlaqBoundHS U (T.toDomSeq.Ω j ∩ D) (εp * (a0 T / sp T.L T.k j)^2) := by
    have hMem (x : Site (SequenceAverages.N0 T)) (hx : x ∈ T.toDomSeq.Ω j ∩ D) :
        x ∈ T.toDomSeq.Ω j ∩ nearD T D :=
      ⟨hx.1, mem_nearD_of_mem hx.2⟩
    intro i k x hx
    exact hPlaquettes j hj i k x ⟨hMem _ hx.1, hMem _ hx.2.1, hMem _ hx.2.2.1, hMem _ hx.2.2.2⟩
  have hR₂ : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * T.L ≤ T.R * T.L ^ T.mM by omega)
  have hTh : hS T = h := by simp only [hS, hTL, h]
  have hεW : εp * (T.L : ℝ)^2 ≤ cW := by
    rw [hTL]
    exact (le_div_iff₀ (pow_pos hLpos 2)).mp (hε.trans (min_le_left _ _))
  have hWG := hW T hTh hR₂ hn U hU εp hεp hεW D
    (fun y _ hy z hz => positive_average_region_retained hWide hR₂ hy (T.toDomSeq.mem_sc y) z hz) hP
  exact ⟨fun y hy x _ => G.unitary _ (hWG y hy x), hQ T hTL hRM hn U hU hεp
    (hε.trans (min_le_right _ _)) D (rowBox_subset_wide hWide hRM) hP⟩

/-- Coercivity of the actual reference block form from plaquettes local to the wide
Dirichlet domain, with the same test-field coefficient as on the torus. -/
theorem retained_pair_reference_coercive_of_local_plaquettes (hG : G.LieInput)
    (hGc : IsClosed G.mats) (L : ℕ) (hL : 3 ≤ L) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (T : SeqDom), T.L = L → 4 * T.L ≤ T.R * T.L ^ T.mM →
    ∀ (ΩD : Set (Tor (ellT T.L T.mT))), T.IsWide ΩD → WideDom T (T.ef ⁻¹' ΩD) →
    ∀ (U : Config N (SequenceAverages.N0 T)), LatticeKappa.IsGField G U →
      RetainedPropagatorInvertible hG ΩD U → RetainedPropagatorPositivity hG ΩD U →
    ∀ εp : ℝ, 0 ≤ εp → εp ≤ ε → (∀ l, 4 * hS T + 4 ≤ nn (hS T) T.mT T.k l) →
    (∀ j ≤ T.k, PlaqBoundHS U (T.toDomSeq.Ω j ∩ nearD T (T.ef ⁻¹' ΩD))
      (εp * (a0 T / sp T.L T.k j)^2)) →
    ∀ μ : retainedLayerBonds T ΩD → Mat, (∀ c, μ c ∈ G.lie) →
    let v := extendLayerData T μ
    let Q := Qseq T (fun _ => True) logM U
    let Qs := QseqStar T (fun _ => True) logM U
    let F := GsD T hG (fun _ => True) logM U 1 (T.ef ⁻¹' ΩD) (aC_ne T)
    (∑ c : retainedLayerBonds T ΩD, c.val.ac ^ 6 * hs2 (μ c)) /
      (4 * torusBlockEnergyCoefficient N 3) ≤ (pairLB T N v (Q (F (Qs v)))).re := by
  obtain ⟨eReal, heReal, hReal⟩ := retained_pair_reference_real_of_local_plaquettes hG hGc L hL
  obtain ⟨eTest, heTest, hTest⟩ := correctedField_estimates_of_row_plaquettes G hGc L hL
  let Kg := 18 * Real.sqrt N * (L : ℝ)^2
  let Kp := 2 * Real.sqrt N
  let Kc := 252 * (N : ℝ)^2 * (L : ℝ)^4 * (2304 * (1 + (L : ℝ)^4))
  let K := Kg + Kp + Kc + 1
  have hg₀ : 0 ≤ Kg := by dsimp only [Kg]; positivity
  have hp₀ : 0 ≤ Kp := by dsimp only [Kp]; positivity
  have hc₀ : 0 ≤ Kc := by dsimp only [Kc]; positivity
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨min (min eReal eTest) K⁻¹, lt_min (lt_min heReal heTest) (inv_pos.mpr hK), ?_⟩
  intro T hTL hRM ΩD hWide hWideFine U hU hUnit hPos εp hε₀ hε hn hP μ hμ
  let D := T.ef ⁻¹' ΩD
  let d : Data T N := ⟨fun _ => True, logM, U, 0, 1, D⟩
  have hMargin (z) (hz : z ∈ T.Ω 1) (x) (hx : dist x z ≤ 2 * sp T.L T.k 1) : x ∈ ΩD := by
    rcases hWide with rfl | hWide
    · trivial
    · exact hWide x ⟨z, hz, hx.trans (by linarith only [Lattices.sp_pos (k := T.k) T.Lpos 1])⟩
  have hCollar : RetainedVariational.SupportCollar T D := fun x z hz hx => hMargin z hz _ hx
  have hRM₂ : 2 * T.L ≤ T.R * T.L ^ T.mM := (Nat.mul_le_mul_right T.L (by decide : 2 ≤ 4)).trans hRM
  have hWSupport := RetainedVariational.support_chart_test_support T hCollar hRM₂ U
  have hDlayer : retainedLayerBonds T (T.ef '' D) = retainedLayerBonds T ΩD := by
    ext c
    have himage {z} (hz : z ∈ T.TL 0) : z ∈ T.ef '' D ↔ z ∈ ΩD := by
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro h
        have hx := ef_crd0 T hz
        exact ⟨crd T 0 z, show T.ef (crd T 0 z) ∈ ΩD from hx.symm ▸ h, hx⟩
    exact and_congr (himage (T_zero_of_mem T c.property.2.1))
      (himage (T_zero_of_mem T (T.bend_mem c.property.2.1 c.val.2.2)))
  have hPRow (b : LBond T) (hb : 0 < b.scale) :
      PlaqBoundHS U (rowBox T b) (εp * (a0 T / sp T.L T.k (b.scale - 1))^2) := by
    have hbox {x} (hx : x ∈ rowBox T b) : x ∈ T.toDomSeq.Ω (b.scale - 1) ∩ nearD T D :=
      ⟨rowBox_mem_prev T hRM b hx, mem_nearD_of_mem (rowBox_subset_wide hWideFine hRM b hb hx)⟩
    intro i j x hx
    exact hP _ ((Nat.sub_le _ _).trans b.property.1) i j x
      ⟨hbox hx.1, hbox hx.2.1, hbox hx.2.2.1, hbox hx.2.2.2⟩
  have hBudget : K * εp ≤ 1 := by
    have h : εp ≤ K⁻¹ := hε.trans (min_le_right _ _)
    rw [← one_div] at h
    exact mul_comm εp K ▸ (le_div_iff₀ hK).mp h
  have hGradSize : 18 * Real.sqrt N * (T.L : ℝ)^2 * εp ≤ 1 := by
    rw [hTL]
    exact (mul_le_mul_of_nonneg_right (show Kg ≤ K by dsimp only [K]; linarith) hε₀).trans hBudget
  have hPSize : Real.sqrt N * εp ≤ 1 / 2 := by
    have h := (mul_le_mul_of_nonneg_right (show Kp ≤ K by dsimp only [K]; linarith) hε₀).trans hBudget
    dsimp only [Kp] at h
    linarith only [h]
  have hCurvSize : (252 * (N : ℝ)^2 * (T.L : ℝ)^4 * εp) *
      (2304 * (1 + (T.L : ℝ)^4)) ≤ 1 := by
    rw [hTL]
    calc
      _ = Kc * εp := by dsimp only [Kc]; ring
      _ ≤ K * εp := mul_le_mul_of_nonneg_right (show Kc ≤ K by dsimp only [K]; linarith) hε₀
      _ ≤ 1 := hBudget
  obtain ⟨hW, hQ⟩ := hReal T hTL hRM ΩD hWideFine U hU εp hε₀
    (hε.trans ((min_le_left _ _).trans (min_le_left _ _))) hn hP
  let v := extendLayerData T μ
  let ν := testInput T v
  let ν' := (1 - raisingError T U) ν
  have hv (c : LBond T) : v c ∈ G.lie := extendLayerData_mem_lie T μ hμ c
  obtain ⟨hPair, hCorrected, hAverage⟩ := hTest T hTL hRM hn U hU hε₀
    (hε.trans ((min_le_left _ _).trans (min_le_right _ _))) hPRow v (fun c => (hv c).1)
  have hν (c : LBond T) (hc : c ∉ retainedLayerBonds T ΩD) : ν c = 0 := by
    simp only [ν, v, testInput, extendLayerData_zero T μ hc, smul_zero]
  have hν' : ∀ c ∉ retainedLayerBonds T (T.ef '' D), ν' c = 0 := by
    rw [hDlayer]
    exact correctedData_supported T hRM₂ hMargin U ν hν
  have hPInside (j : ℕ) (hj : j ≤ T.k) :
      PlaqBoundHS U (D ∩ T.toDomSeq.Ω j) (εp * (a0 T / sp T.L T.k j)^2) := by
    have hIn {x} (hx : x ∈ D ∩ T.toDomSeq.Ω j) : x ∈ T.toDomSeq.Ω j ∩ nearD T D :=
      ⟨hx.2, mem_nearD_of_mem hx.1⟩
    intro i j' x hx
    exact hP j hj i j' x ⟨hIn hx.1, hIn hx.2.1, hIn hx.2.2.1, hIn hx.2.2.2⟩
  have hGradient := RetainedVariational.supported_field_gradient_bound T hRM U hU hWSupport
    hε₀ hGradSize hPInside ν' hν'
  have hRML : (T.L : ℝ) < ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    exact_mod_cast (show T.L < T.R * T.L ^ T.mM by have := T.Lpos; omega)
  have hFpos (u : Form1 N (SequenceAverages.N0 T)) (huD : piF1 hG D u = u)
      (huR : ∀ i x, u i x ∈ G.lie) :
      0 ≤ (pairForm1 (aC T) u (DeltaAD T hG d.inN d.log U 1 D (aC_ne T) u)).re := by
    rw [pairForm1_symm]
    by_cases hu₀ : u = 0
    · simp [hu₀, pairForm1]
    · exact (hPos.2.2.2.2.2 u huD huR hu₀).2.le
  refine block_form_dirichlet_of_test_field_bounds T hG d rfl rfl rfl hMargin hRM hU le_rfl
    hUnit.1 hUnit.2.1 hUnit.2.2 hFpos hW hQ μ hμ hPair hCorrected hAverage hGradient ?_
  intro u huD huR
  apply curvature_energy_le_weighted_on T hG hRML D U hU.gauge hε₀ hPSize hCurvSize hP u
    (fun i x => GaugeGroup.lie_subset_lieC (huR i x))
  intro i x hx
  rw [← huD]
  change (bondsOf d.ΩD i).indicator (fun y => piProj hG (u i y)) x = 0
  exact Set.indicator_of_notMem hx _

/-- The real, symmetric reference layer form with its lower bound. -/
def RetainedPairReferencePhysical (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg) (CQ : ℝ) : Prop :=
    let Q := Qseq S (fun _ => True) logM U
    let Qs := QseqStar S (fun _ => True) logM U
    let F := GsD S hG (fun _ => True) logM U 1 (S.ef ⁻¹' ΩD) (aC_ne S)
    let Y (ν : Layer[ΩD] → Mat) := Q (F (Qs (extendLayerData S ν)))
    (∀ ν : Layer[ΩD] → Mat, (∀ c, ν c ∈ G.lie) → ∀ c : Layer[ΩD], Y ν c.val ∈ G.lie) ∧
    (∀ ν μ : Layer[ΩD] → Mat,
      pairLB S N (extendLayerData S ν) (Y μ) = pairLB S N (extendLayerData S μ) (Y ν)) ∧
    (∀ ν : Layer[ΩD] → Mat, (∀ c, ν c ∈ G.lie) →
      (4 * torusBlockEnergyCoefficient N CQ)⁻¹ * (∑ c : Layer[ΩD], c.val.ac ^ 6 * hs2 (ν c)) ≤
        (pairLB S N (extendLayerData S ν) (Y ν)).re)

private theorem retained_pair_reference_physical_of_coercivity (hG : G.LieInput)
    {ΩD : Set Torus} (U : Cfg) (hU : LatticeKappa.IsGField G U)
    (hUnit : RetainedPropagatorInvertible hG ΩD U)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S U y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hQ : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) →
      ∀ c, Qseq S (fun _ => True) logM U A c ∈ G.lie)
    {CQ : ℝ} (hCQ : 3 ≤ CQ)
    (hCoercive : ∀ ν : Layer[ΩD] → Mat, (∀ c, ν c ∈ G.lie) →
      let v := extendLayerData S ν
      let Q := Qseq S (fun _ => True) logM U
      let Qs := QseqStar S (fun _ => True) logM U
      let F := GsD S hG (fun _ => True) logM U 1 (S.ef ⁻¹' ΩD) (aC_ne S)
      (∑ c : Layer[ΩD], c.val.ac ^ 6 * hs2 (ν c)) / (4 * torusBlockEnergyCoefficient N 3) ≤
        (pairLB S N v (Q (F (Qs v)))).re) :
    RetainedPairReferencePhysical hG ΩD U CQ := by
  unfold RetainedPairReferencePhysical
  intro Q Qs F Y
  let D := S.ef ⁻¹' ΩD
  let d : Data S N := ⟨fun _ => True, logM, U, 0, 1, D⟩
  let P := piF1 hG D
  let Δ := DeltaAD S hG d.inN d.log U 1 D (aC_ne S)
  have hK : UnitG' S hG d := hUnit.1
  have hM : UnitMD S hG d := hUnit.2.1
  have hF : IsUnit (ckern P Δ) := hUnit.2.2
  have hEnergy := retained_vector_energy_real S hG d rfl rfl hU hK hM hW hQ
  have hGreen := GsD_mem_lie_of_pair_real S hG d hF hEnergy
  refine ⟨?_, ?_, ?_⟩
  · intro ν hν c
    have hSol := block_solution_mem_lie S hG d (fun A _ => hQ A) hGreen
      (extendLayerData S ν) (extendLayerData_mem_lie S ν hν)
    exact hQ _ hSol c.val
  · intro ν μ
    let v := extendLayerData S ν
    let m := extendLayerData S μ
    calc
      _ = pairForm1 (aC S) (Qs v) (F (Qs m)) := (QseqStar_spec S _ _ _ _ _).symm
      _ = pairForm1 (aC S) (F (Qs v)) (Qs m) := (GsD_symm S hG d hK hM hF _ _).symm
      _ = pairForm1 (aC S) (Qs m) (F (Qs v)) := pairForm1_symm _ _ _
      _ = _ := QseqStar_spec S _ _ _ _ _
  · intro ν hν
    let C₃ := torusBlockEnergyCoefficient N 3
    let C := torusBlockEnergyCoefficient N CQ
    let mass := ∑ c : Layer[ΩD], c.val.ac ^ 6 * hs2 (ν c)
    have hmass : 0 ≤ mass := Finset.sum_nonneg fun c _ =>
      mul_nonneg (pow_nonneg c.val.ac_pos.le _) (hs2_nonneg _)
    have hC₃ : 0 < C₃ := by unfold C₃ torusBlockEnergyCoefficient functionFieldC1; positivity
    have hC : C₃ ≤ C := by
      have hC₁ : 0 ≤ functionFieldC1 N 3 := by unfold functionFieldC1; positivity
      have hm : functionFieldC1 N 3 ≤ functionFieldC1 N CQ := by
        unfold functionFieldC1
        gcongr
      unfold C C₃ torusBlockEnergyCoefficient
      gcongr
    calc
      (4 * C)⁻¹ * mass = mass / (4 * C) := by rw [div_eq_mul_inv, mul_comm]
      _ ≤ mass / (4 * C₃) := div_le_div_of_nonneg_left hmass (by positivity) (by gcongr)
      _ ≤ _ := hCoercive ν hν

/-- The existing Dirichlet variational proof applies at the scalar, block,
and vector inverses supplied by the common propagator theorem. -/
theorem retained_pair_reference_physical (hG : G.LieInput) (hGc : IsClosed G.mats)
    {ΩD : Set Torus} (hWide : S.IsWide ΩD) (U : Cfg) (hU : LatticeKappa.IsGField G U)
    (hUnit : RetainedPropagatorInvertible hG ΩD U) (hPos : RetainedPropagatorPositivity hG ΩD U)
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S U y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hQ : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) →
      ∀ c, Qseq S (fun _ => True) logM U A c ∈ G.lie)
    {CQ εp : ℝ} (hCQ : 3 ≤ CQ) (hε : 0 ≤ εp)
    (hεb : εp ≤ LayerBump.blockFormPlaquetteThreshold S hG hGc)
    (hPlaq : ∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j) (εp * (a0 S / sp S.L S.k j)^2)) :
    RetainedPairReferencePhysical hG ΩD U CQ := by
  let D := S.ef ⁻¹' ΩD
  let d : Data S N := ⟨fun _ => True, logM, U, 0, 1, D⟩
  let P := piF1 hG D
  let Δ := DeltaAD S hG d.inN d.log U 1 D (aC_ne S)
  have hK : UnitG' S hG d := hUnit.1
  have hM : UnitMD S hG d := hUnit.2.1
  have hF : IsUnit (ckern P Δ) := hUnit.2.2
  have hMargin (z) (hz : z ∈ S.Ω 1) (x) (hx : dist x z ≤ 2 * sp S.L S.k 1) : x ∈ ΩD := by
    rcases hWide with rfl | hWide
    · trivial
    · exact hWide x ⟨z, hz, hx.trans (by linarith [Lattices.sp_pos (k := S.k) S.Lpos 1])⟩
  have hFpos (A : Forms) (hA : P A = A) (hAR : ∀ i x, A i x ∈ G.lie) :
      0 ≤ (pairForm1 (aC S) A (Δ A)).re := by
    rw [pairForm1_symm]
    by_cases hA₀ : A = 0
    · simp [hA₀]
    · exact (hPos.2.2.2.2.2 A hA hAR hA₀).2.le
  apply retained_pair_reference_physical_of_coercivity hG U hU hUnit hW hQ hCQ
  intro ν hν
  exact LayerBump.block_form_dirichlet_from_real_operators_at_threshold S hG d hGc
    rfl rfl rfl hMargin hRM hn hU le_rfl hK hM hF hFpos hW hε hεb hPlaq ν hν

/-- The real, symmetric and coercive reference block under the local
plaquette hypotheses of a wide Dirichlet pair. -/
theorem retained_pair_reference_physical_of_local_plaquettes (hG : G.LieInput)
    (hGc : IsClosed G.mats) (L : ℕ) (hL : 3 ≤ L) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (T : SeqDom), T.L = L → 4 * T.L ≤ T.R * T.L ^ T.mM →
    ∀ (ΩD : Set (Tor (ellT T.L T.mT))), T.IsWide ΩD → WideDom T (T.ef ⁻¹' ΩD) →
    ∀ (U : Config N (SequenceAverages.N0 T)), LatticeKappa.IsGField G U →
      RetainedPropagatorInvertible hG ΩD U → RetainedPropagatorPositivity hG ΩD U →
    ∀ εp : ℝ, 0 ≤ εp → εp ≤ ε → (∀ l, 4 * hS T + 4 ≤ nn (hS T) T.mT T.k l) →
    (∀ j ≤ T.k, PlaqBoundHS U (T.toDomSeq.Ω j ∩ nearD T (T.ef ⁻¹' ΩD))
      (εp * (a0 T / sp T.L T.k j)^2)) →
    ∀ CQ : ℝ, 3 ≤ CQ → RetainedPairReferencePhysical hG ΩD U CQ := by
  obtain ⟨eReal, heReal, hReal⟩ := retained_pair_reference_real_of_local_plaquettes hG hGc L hL
  obtain ⟨eLow, heLow, hLow⟩ := retained_pair_reference_coercive_of_local_plaquettes hG hGc L hL
  refine ⟨min eReal eLow, lt_min heReal heLow, ?_⟩
  intro T hTL hRM ΩD hWide hWideFine U hU hUnit hPos εp hε₀ hε hn hP CQ hCQ
  obtain ⟨hW, hQ⟩ := hReal T hTL hRM ΩD hWideFine U hU εp hε₀
    (hε.trans (min_le_left _ _)) hn hP
  exact retained_pair_reference_physical_of_coercivity hG U hU hUnit hW hQ hCQ
    (hLow T hTL hRM ΩD hWide hWideFine U hU hUnit hPos εp hε₀
      (hε.trans (min_le_right _ _)) hn hP)

omit [NeZero N] in
private theorem retainedPairReference_unscale {ΩD : Set Torus} (hG : G.LieInput)
    (μ : L2 Layer[ΩD] (lieCE hG)) (c : Layer[ΩD]) :
    retainedKernelValue (μ.ofLp c) = ((c.val.ac ^ 3 : ℝ) : ℂ) • retainedLayerUnscale hG μ c := by
  have ha : c.val.ac ^ 3 ≠ 0 := pow_ne_zero _ c.val.ac_pos.ne'
  dsimp only [retainedLayerUnscale, retainedKernelValue]
  rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ ha, Complex.ofReal_one, one_smul]

private theorem retainedPairReference_output {ΩD : Set Torus} (hG : G.LieInput)
    (U : Cfg) (F : Module.End ℂ Forms)
    (μ : L2 Layer[ΩD] (lieCE hG)) (c : Layer[ΩD])
    (hY : Qseq S (fun _ => True) logM U
      (F (QseqStar S (fun _ => True) logM U (extendLayerData S (retainedLayerUnscale hG μ)))) c.val ∈ G.lie) :
    retainedKernelValue ((kerApply (retainedLayerGreenKernel hG U F) μ).ofLp c) =
      (c.val.ac : ℂ) • Qseq S (fun _ => True) logM U
        (F (QseqStar S (fun _ => True) logM U (extendLayerData S (retainedLayerUnscale hG μ)))) c.val := by
  rw [retainedLayerGreenKernel_apply]
  change flat.symm (flat (piProj hG _)) = _
  rw [LinearEquiv.symm_apply_apply,
    RelativeAverage.piProj_self hG (GaugeGroup.lie_subset_lieC (G.smul_mem_lie hY c.val.ac))]

private theorem retainedPairReference_hs2 {ΩD : Set Torus} (hG : G.LieInput)
    (μ : L2 Layer[ΩD] (lieCE hG)) (c : Layer[ΩD]) :
    hs2 (retainedKernelValue (μ.ofLp c)) = c.val.ac ^ 6 * hs2 (retainedLayerUnscale hG μ c) := by
  rw [retainedPairReference_unscale hG μ c, RegularAverages.hs2_smul, Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg c.val.ac_pos.le _)]
  ring
/-- Convert the real Dirichlet block form to the normalized trace pairing
of the physical kernel inverse, leaving the analytic difference as a separate input. -/
theorem retained_pair_reference_block_of_physical (hG : G.LieInput) {ΩD : Set Torus}
    (U V : Cfg) (F₀ F : Module.End ℂ Forms) {δ₀ CQ γb CT α₁ : ℝ}
    (hA : RetainedAverageWeighted S hG U δ₀ CQ)
    {Bg : ℝ} (hG₀ : RetainedAverageGreenBound S δ₀ F₀ Bg)
    (hReal : ∀ ν : Layer[ΩD] → Mat, (∀ c, ν c ∈ G.lie) → ∀ c : Layer[ΩD],
      Qseq S (fun _ => True) logM U (F₀ (QseqStar S (fun _ => True) logM U (extendLayerData S ν))) c.val ∈ G.lie)
    (hSymm : ∀ ν μ : Layer[ΩD] → Mat,
      let Y (v : Layer[ΩD] → Mat) :=
        Qseq S (fun _ => True) logM U (F₀ (QseqStar S (fun _ => True) logM U (extendLayerData S v)))
      pairLB S N (extendLayerData S ν) (Y μ) = pairLB S N (extendLayerData S μ) (Y ν))
    (hLower : ∀ ν : Layer[ΩD] → Mat, (∀ c, ν c ∈ G.lie) →
      γb * (∑ c : Layer[ΩD], c.val.ac ^ 6 * hs2 (ν c)) ≤
        (pairLB S N (extendLayerData S ν) (Qseq S (fun _ => True) logM U
          (F₀ (QseqStar S (fun _ => True) logM U (extendLayerData S ν))))).re)
    (hCQ : 0 ≤ CQ)
    (hDiff : ∀ (y : Bp S) (r : ℝ), 0 ≤ r → r ≤ δ₀ / 16 →
      OpBound (V := lieCE hG) (conjKer (V := lieCE hG) r
        (fun c : Layer[ΩD] => dB S (layerInitialCenter c.val) y)
        (retainedLayerGreenKernel hG V F - retainedLayerGreenKernel hG U F₀)) (CT * α₁)) :
    RetainedPairReferenceBlock hG ΩD U V F₀ F δ₀
      (Real.sqrt N * retainedAverageEntryConstant (N := N) S δ₀ CQ * Bg) γb CT α₁ := by
  let R := Layer[ΩD]
  let K := retainedLayerGreenKernel hG U F₀ (ΩD := ΩD)
  let Y (ν : R → Mat) := Qseq S (fun _ => True) logM U
    (F₀ (QseqStar S (fun _ => True) logM U (extendLayerData S ν)))
  let unscale : L2 R (lieCE hG) → R → Mat := retainedLayerUnscale hG
  have hUnscale (μ : L2 R (lieCE hG)) (hμ : ∀ c, μ.ofLp c ∈ lieW hG) (c : R) :
      unscale μ c ∈ G.lie := G.smul_mem_lie (hμ c) _
  have hOut (μ : L2 R (lieCE hG)) (hμ : ∀ c, μ.ofLp c ∈ lieW hG) (c : R) :
      retainedKernelValue ((kerApply K μ).ofLp c) = (c.val.ac : ℂ) • Y (unscale μ) c.val :=
    retainedPairReference_output hG U F₀ μ c (hReal _ (hUnscale μ hμ) c)
  have hTrace (μ ν : L2 R (lieCE hG)) (hν : ∀ c, ν.ofLp c ∈ lieW hG) :
      (∑ c, ntr (retainedKernelValue (μ.ofLp c) * retainedKernelValue ((kerApply K ν).ofLp c))) =
        pairLB S N (extendLayerData S (unscale μ)) (Y (unscale ν)) := by
    rw [extendLayerData_pair]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hOut ν hν c, retainedPairReference_unscale hG μ c, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, ntr_smul, ← Complex.ofReal_mul, ← pow_succ]
  refine ⟨?_, ?_, ?_, ?_, hDiff⟩
  · intro c p
    let E := retainedAverageEntryConstant (N := N) S δ₀ CQ
    let e := Real.exp (-(δ₀ / 8 * dB S (layerInitialCenter c.val) (layerInitialCenter p.val)))
    have hE : 0 ≤ E := by dsimp only [E, retainedAverageEntryConstant]; positivity
    have hBg := hG₀.1
    have hb : 0 ≤ E * Bg * e := by positivity
    exact (retainedLayerGreenKernel_norm_le hG U F₀ c p hb (hA.scaled_entry F₀ Bg hG₀ c.val p.val)).trans_eq
      (by dsimp only [E, e]; ring)
  · intro μ hμ c
    have hY := G.smul_mem_lie (hReal _ (hUnscale μ hμ) c) c.val.ac
    rw [← hOut μ hμ c] at hY
    exact hY
  · intro μ ν hμ hν
    rw [hTrace μ ν hν, hTrace ν μ hμ]
    exact hSymm _ _
  · intro μ hμ
    change γb * (∑ c : R, hs2 (retainedKernelValue (μ.ofLp c))) ≤
      (∑ c : R, ntr (retainedKernelValue (μ.ofLp c) * retainedKernelValue ((kerApply K μ).ofLp c))).re
    simp only [hTrace μ μ hμ, retainedPairReference_hs2 hG μ]
    exact hLower (unscale μ) (hUnscale μ hμ)

end

end CoreLean.WalkLocal
