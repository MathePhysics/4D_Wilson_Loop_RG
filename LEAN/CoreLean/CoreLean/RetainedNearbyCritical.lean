import CoreLean.RetainedNearbyCriticalStatement
import CoreLean.RetainedCriticalTorusData
import CoreLean.RetainedLandauDivergenceInverse
import CoreLean.RetainedVariationalAveraging
import CoreLean.RetainedCriticalCurrentTorus
import CoreLean.NearbyCriticalArith
import CoreLean.RetainedCriticalMoveBounds

/-! The constraint and regularity of the critical configuration for nearby data. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge LatticePaths LatticeKappa
  PairConcrete SequenceOperators WalkLocal BlockHolonomies BlockFormDirichlet
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)

/-- The constraint of a small move determines its exact prescribed layer data. -/
theorem nearbyCritical_recover_data (S : SeqDom) (U : Cfg[S]) (A : Forms[S])
    (u : Fine[S] → GLN) (V : LBond S → GLN)
    (hDefined : ∀ c, expU (LogM (constraintDataQuotient S V (layerData S U) c : Mat)) =
      constraintDataQuotient S V (layerData S U) c)
    (hX : relativeAverage S U A = constraintField S .mean V (layerData S U))
    (hRows : ∀ c, LayerConstraintIdentityAt S U A u c)
    (hSmall : ∀ c, ‖(c.ac : ℂ) • relativeAverage S U A c‖ < Real.log 2) :
    layerData S ((AverageHolo.moveC U (aC S • A)).gauge u) = V := by
  let W := (AverageHolo.moveC U (aC S • A)).gauge u
  have hRecover (c : LBond S) :
      expU (LogM (constraintDataQuotient S (layerData S W) (layerData S U) c : Mat)) =
        constraintDataQuotient S (layerData S W) (layerData S U) c := by
    have hZ : ‖Complex.I • ((c.ac : ℂ) • relativeAverage S U A c)‖ < Real.log 2 := by
      simpa only [norm_smul, Complex.norm_I, one_mul] using hSmall c
    have h := (hRows c).1
    change expU (LogM (layerConstraintQuotient S U W c : Mat)) = layerConstraintQuotient S U W c
    rw [← h, expU_val, LogM_exp hZ]
  have hEq : constraintField S .mean (layerData S W) (layerData S U) =
      constraintField S .mean V (layerData S U) :=
    funext fun c => ((hRows c).2 (hSmall c)).symm.trans (congrFun hX c)
  exact constraintField_injective_of_exp_recovery S (layerData S W) V (layerData S U)
    hRecover hDefined hEq

omit [NeZero N] in
theorem nearbyCritical_layer_sample (S : SeqDom) (b : LBond S → Mat) (c : LBond S) :
    ‖(c.ac : ℂ) • b c‖ ≤ nearbyCriticalLayerNorm S b := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg c.ac_pos.le]
  exact le_csSup (Set.finite_range _).bddAbove ⟨c, rfl⟩

/-- The same cutoff places the actual gauge and the constraint identity of
every retained row in the small chart. -/
theorem nearbyCritical_representative (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c₄ : ℝ, 0 < c₄ ∧
    ∀ (S : SeqDom), hS S = h → 2 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (U : Cfg[S]) (A : Forms[S]) (α : ℝ),
      0 ≤ α → (S.L : ℝ)^2 * α ≤ c₄ → RegularField S hG U α →
      (S.L : ℝ) * landauFieldNorm U (fun _ => 1) A < c₄ → (∀ i x, A i x ∈ G.lie) →
      let W := AverageHolo.moveC U (aC S • A)
      let u := principalAdmissibleTransformation S .mean U W
      (∀ x, u x ∈ G.carrier) ∧ IsAdmissibleRepresentative S .mean U W u ∧
        ∀ c : LBond S, LayerConstraintIdentityAt S U A u c := by
  obtain ⟨ρ, hρ, hRow⟩ := retained_layerConstraintChart_of_plaquettes_active G hGc h hh
  obtain ⟨c, _, δ, C₁, C₂, _, _, hδ, _, _, _, _, _, hPair⟩ :=
    RetainedAdmissiblePair.retained_admissible_pair_small_fields_all_scales G hGc h hh
      (r₀ := 1) zero_lt_one
  let c₄ := min ρ (δ / 2)
  have hc₄ : 0 < c₄ := lt_min hρ (half_pos hδ)
  refine ⟨c₄, hc₄, ?_⟩
  intro S hS hRM U A α hα hP hReg hSmall hLie W u
  let t := c₄ / (S.L : ℝ)
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hLp : (0 : ℝ) < S.L := zero_lt_one.trans_le hL
  have ht : (S.L : ℝ) * t = c₄ := by
    dsimp [t]
    field_simp
  have ht₀ : 0 ≤ t := div_nonneg hc₄.le hLp.le
  have htδ : t ≤ δ / 2 := (div_le_self hc₄.le hL).trans (min_le_right _ _)
  have hN : landauFieldNorm U (fun _ => 1) A < t :=
    (lt_div_iff₀ hLp).2 (by simpa only [mul_comm] using hSmall)
  have hSample (i : Fin 4) (x : Fine[S]) : vectorBlockSpacing S x * ‖A i x‖ < t := by
    have hv := landauValue_sample_le (fun _ => 1) (-1) A i x
    simp only [landauSiteWeight, neg_neg, Real.rpow_one, one_mul] at hv
    exact (hv.trans (le_max_left _ _)).trans_lt hN
  have hRMreal : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hRM
  have hPδ : (S.L : ℝ)^2 * α ≤ δ :=
    (hP.trans (min_le_right _ _)).trans (half_le_self hδ.le)
  have hPlaq := fun j hj => (hReg.2 j hj).1
  have hPairAt : RetainedAdmissiblePair.AdmissiblePairAt G S U 0 A c C₁ C₂ :=
    (hPair S hS hRMreal U 0 A α hα hPδ hReg.1 hPlaq fun i x =>
      ⟨by simpa only [Pi.zero_apply, norm_zero, mul_zero] using (half_pos hδ).le,
        (hSample i x).le.trans htδ⟩).1
  have hu (x : Fine[S]) : u x = RetainedAdmissiblePair.pairTransformation S U 0 A x := by
    simpa only [W, u, smul_zero, RelativeAverage.moveC_zero] using hPairAt.principal x
  have huReal (x : Fine[S]) : u x ∈ G.carrier := by
    rw [hu x]
    exact hPairAt.real (fun _ _ => G.zero_mem_lie) hLie x
  have hAdm : IsAdmissibleRepresentative S .mean U W u := by
    simpa only [W, funext hu, smul_zero, RelativeAverage.moveC_zero] using hPairAt.defined
  refine ⟨huReal, hAdm, fun d => ?_⟩
  have htρ : (S.L : ℝ) * t ≤ ρ := by rw [ht]; exact min_le_left _ _
  obtain ⟨base, hBase, hChart⟩ := hRow S hS (fun _ hl => RetainedInteriorAveragesStep.level_size S hl)
    hRM U α t hα (hP.trans (min_le_left _ _)) hReg.1 hPlaq ht₀ htρ A hSample d
  exact constraintChartMove_series_identity S G U A hPairAt hRM d base hBase hChart

/-- Attach the exact data, principal gauge and improved regularity to the
real critical solution and its norm bound. -/
theorem retained_nearby_critical_of_solution (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set GLN)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ c₄ cb CJ : ℝ, 0 < c₄ ∧ 0 < cb ∧ 0 ≤ CJ ∧
    ∀ (S : SeqDom), S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (U : Cfg[S]) (V : LBond S → GLN) (α Cpf B₅ : ℝ),
      0 ≤ α → 1 ≤ Cpf → 0 ≤ B₅ → (S.L : ℝ)^2 * α ≤ c₄ → RegularField S hG U α →
      (∀ c, expU (LogM (constraintDataQuotient S V (layerData S U) c : Mat)) =
        constraintDataQuotient S V (layerData S U) c) →
      ∀ (H H₁ : (LBond S → Mat) → Forms[S]),
      let b := constraintField S .mean V (layerData S U)
      let s := Cpf * α + nearbyCriticalLayerNorm S b
      let A := H b
      (S.L : ℝ) * B₅ * s < c₄ → (1 + 10 * B₅) * s ≤ cb →
      512 * (B₅ + Real.sqrt N * Cpf) * s ≤ 1 →
      (A = H₁ b ∧ (∀ i x, A i x ∈ G.lie) ∧ relativeAverage S U A = b ∧
        CriticalField S hG (AverageHolo.moveC U (aC S • A)) ∧
        landauFieldNorm U (fun _ => 1) A +
          landauValueNorm (fun _ => 1) (-3) (Ds2 (aC S) U (D1 (aC S) U A)) ≤ B₅ * s) →
      RetainedNearbyCriticalConclusion hG S U V s B₅ CJ H H₁ := by
  let h := (L - 1) / 2
  have hh : 1 ≤ h := by dsimp [h]; omega
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  obtain ⟨c₄, hc₄, hRep⟩ := nearbyCritical_representative G hGc hG h hh
  obtain ⟨bc, CJ, hbc, hCJ, hRegular⟩ :=
    retained_regularField_of_critical_plaquettes hG hGc L hL
  obtain ⟨δ, hδ, hCov⟩ := variationalRowCharts_of_plaquettes G hGc h hh
  let cb := min bc (δ / (L : ℝ)^2)
  refine ⟨c₄, cb, CJ, hc₄, lt_min hbc (div_pos hδ (sq_pos_of_pos hLpos)), hCJ, ?_⟩
  intro S hSL hRM U V α Cpf B₅ hα hCpf hB₅ hα₄ hReg hDefined H H₁ b s A hBa hSmall hBudget hSolution
  obtain ⟨hSame, hLie, hX, hCritical, hNorm⟩ := hSolution
  have hb : 0 ≤ nearbyCriticalLayerNorm S b := by
    apply Real.sSup_nonneg
    rintro _ ⟨c, rfl⟩
    exact mul_nonneg c.ac_pos.le (norm_nonneg _)
  have hs : 0 ≤ s := add_nonneg (mul_nonneg (zero_le_one.trans hCpf) hα) hb
  let ρ := B₅ * s
  have hρ : 0 ≤ ρ := mul_nonneg hB₅ hs
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  obtain ⟨hSmallB, hLog, hαSmall, hρSmall⟩ :=
    NearbyCriticalArith.s_small hB₅ hN hCpf hα hb rfl hBudget
  let W := AverageHolo.moveC U (aC S • A)
  let u := principalAdmissibleTransformation S .mean U W
  have hNorm₂ : 0 ≤ landauValueNorm (fun _ => 1) (-3) (Ds2 (aC S) U (D1 (aC S) U A)) := by
    apply Real.sSup_nonneg
    rintro _ ⟨i, x, rfl⟩
    exact mul_nonneg (mul_nonneg zero_le_one (Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _))
      (norm_nonneg _)
  have hA : landauFieldNorm U (fun _ => 1) A ≤ ρ :=
    (le_add_of_nonneg_right hNorm₂).trans hNorm
  have hS : hS S = h := by rw [hS, hSL]
  have hRM₂ : 2 * S.L ≤ S.R * S.L ^ S.mM :=
    (by omega : 2 * S.L ≤ 4 * S.L).trans hRM
  have hAL : (S.L : ℝ) * landauFieldNorm U (fun _ => 1) A < c₄ := by
    have h := mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg S.L)
    exact h.trans_lt (by simpa only [ρ, mul_assoc] using hBa)
  obtain ⟨hu, hRepAt, hRows⟩ := hRep S hS hRM₂ U A α hα hα₄ hReg hAL hLie
  have hLogA (c : LBond S) : ‖(c.ac : ℂ) • relativeAverage S U A c‖ < Real.log 2 := by
    rw [hX]
    have hbS : nearbyCriticalLayerNorm S b ≤ s := le_add_of_nonneg_left (by positivity)
    exact ((nearbyCritical_layer_sample S b c).trans (hbS.trans hSmallB)).trans_lt hLog
  have hData : layerData S (W.gauge u) = V :=
    nearbyCritical_recover_data S U A u V hDefined hX hRows hLogA
  let β := (1 + 10 * B₅) * s
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hP₀ := nearbyCritical_moved_plaquettes hG S U A hα hReg hρ hA hαSmall hρSmall
  have hαs : α ≤ s :=
    (le_mul_of_one_le_left hα hCpf).trans (le_add_of_nonneg_right hb)
  have hP (j : ℕ) (hj : j ≤ S.k) :
      PlaqBoundHS W (S.toDomSeq.Ω j) (β * (a0 S / sp S.L S.k j)^2) := by
    intro i k x hx
    have hβ' : α + 10 * ρ ≤ β := by
      dsimp only [β, ρ]
      simpa only [mul_assoc] using (NearbyCriticalArith.moved_plaquette (B₅ := B₅) hαs)
    exact (hP₀ j hj i k x hx).trans (mul_le_mul_of_nonneg_right hβ' (sq_nonneg _))
  have hW : IsGField G W := fun i x =>
    G.carrier.mul_mem (RelativeAverage.exp_mem_of_lie G (G.smul_mem_lie (hLie i x) (a0 S))) (hReg.1 i x)
  have hRW : RegularField S hG W ((1 + CJ) * β) :=
    hRegular S hSL hRM W hW hCritical β hβ (hSmall.trans (min_le_left _ _)) hP
  have hComplex : G.carrier ≤ G.complexified := AverageHolo.carrier_le_complexified G hGc hconn
  have hβδ : (S.L : ℝ)^2 * β ≤ δ := by
    rw [hSL, mul_comm]
    exact (le_div_iff₀ (sq_pos_of_pos hLpos)).1 (hSmall.trans (min_le_right _ _))
  have hGood := hCov S hS hRM₂ W β hβ hβδ hW (fun j hj i k x _ hx =>
    hP j hj i k x
      ⟨S.mem_toDomSeq_Ω.mpr hx.1, S.mem_toDomSeq_Ω.mpr hx.2.1, S.mem_toDomSeq_Ω.mpr hx.2.2.1,
        S.mem_toDomSeq_Ω.mpr hx.2.2.2⟩)
  have hNewCrit : CriticalField S hG (W.gauge u) := by
    refine hCritical.gauge_of_rows hComplex u hu fun A' d => ?_
    apply SFCov.Qseq_gauge_loc_active S W u _ (fun _ hl => RetainedInteriorAveragesStep.level_size S hl) hGood
    intro x X
    rw [GaugeGroup.opNorm_Ad (hu x)]
    linarith only [norm_nonneg X]
  have hGauged := hRW.gauge hComplex u hu
  change RetainedNearbyCriticalConclusion hG S U V s B₅ CJ H H₁
  refine ⟨hSame, hLie, hNorm, hu, hRepAt, hNewCrit, ⟨hGauged.1, hData⟩, ?_⟩
  simpa only [β, mul_assoc] using hGauged

/-- Apply the nearby-data lemma to the two actual fixed-point solutions
from the critical-configuration theorem. -/
theorem retained_nearby_critical_of_critical_solution_data (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set GLN)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ c₄ cb CJ : ℝ, 0 < c₄ ∧ 0 < cb ∧ 0 ≤ CJ ∧
    ∀ (S : SeqDom), S.L = L → ∀ (m₁ R₁ : ℕ) (ρs cBox Cpf a₄ B_H C₆ a₅ B₅ : ℝ),
    1 ≤ Cpf → 0 ≤ B₅ → ∀ (U : Cfg[S]) (α : ℝ),
    ∀ d : RetainedCriticalSolutionData hG U (Cpf * α) a₄ B_H C₆,
    RetainedCriticalConfigurationsConclusion d a₅ B₅ →
    ∀ V : LBond S → GLN, RetainedNearbyCriticalAt hG S m₁ R₁ ρs cBox Cpf a₅ c₄ B₅ cb CJ U V
        (fun b => retainedCriticalSolution d (fun c => b c.val))
        (fun b => retainedCriticalSolutionOne d (fun c => b c.val)) α := by
  obtain ⟨c₄, cb, CJ, hc₄, hcb, hCJ, hAssemble⟩ :=
    retained_nearby_critical_of_solution G hGc hG hconn L hL
  refine ⟨c₄, cb, CJ, hc₄, hcb, hCJ, ?_⟩
  intro S hSL m₁ R₁ ρs cBox Cpf a₄ B_H C₆ a₅ B₅ hCpf hB₅ U α d hCrit
  obtain ⟨hForward, _, _⟩ := hCrit
  intro V hM hSep hα hReg _ _ hα₄ _ hDefined hbLie hbSmall hBa hSmall hBudget
  let b := constraintField S .mean V (layerData S U)
  let s := Cpf * α + nearbyCriticalLayerNorm S b
  let row := fun c : retainedLayerBonds S (Set.univ : Set (Tor (ellT S.L S.mT))) => b c.val
  let H := fun b' : LBond S → Mat => retainedCriticalSolution d (fun c => b' c.val)
  let H₁ := fun b' : LBond S → Mat => retainedCriticalSolutionOne d (fun c => b' c.val)
  let A := H b
  have hRM : 4 * S.L ≤ S.R * S.L ^ S.mM := by
    have h : 4 * (S.L : ℝ) ≤ ((S.R * S.L ^ m₁ : ℕ) : ℝ) := (le_max_right _ _).trans hSep
    rw [← hM] at h
    exact_mod_cast h
  have hRow : retainedLinearisingLayerNorm (Set.univ : Set (Tor (ellT S.L S.mT))) (fun _ => 1) row =
      nearbyCriticalLayerNorm S b := retained_critical_torus_layer_norm b
  obtain ⟨hEq, hLie, _, hX, hCritical, hNorm⟩ :=
    hForward row (fun c => hbLie c.val) (hRow.trans_le hbSmall)
  have hX' : relativeAverage S U A = b := by
    funext c
    let d' := retainedCriticalTorusRow c
    change relativeAverage S U A d'.val = row d'
    rw [← retained_critical_torus_constraint U A d']
    exact congrFun hX d'
  have hLap : 0 ≤ landauValueNorm (fun _ => 1) (-3) (fun i => Lap (aC S) U (A i)) := by
    apply Real.sSup_nonneg
    rintro _ ⟨i, x, rfl⟩
    exact mul_nonneg (mul_nonneg zero_le_one (Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _))
      (norm_nonneg _)
  have hBound : landauFieldNorm U (fun _ => 1) A +
      landauValueNorm (fun _ => 1) (-3) (Ds2 (aC S) U (D1 (aC S) U A)) ≤ B₅ * s := by
    rw [hRow] at hNorm
    exact (le_add_of_nonneg_right hLap).trans hNorm
  exact hAssemble S hSL hRM U V α Cpf B₅ hα hCpf hB₅ hα₄ hReg hDefined H H₁
    hBa hSmall hBudget ⟨hEq, hLie, hX', hCritical, hBound⟩

/-- The nearby-data result using the critical-configuration theorem at the chosen pair. -/
theorem retained_nearby_critical_of_critical_configurations (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set GLN)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ c₄ cb CJ : ℝ, 0 < c₄ ∧ 0 < cb ∧ 0 ≤ CJ ∧
    ∀ (S : SeqDom), S.L = L → ∀ (m₁ R₁ : ℕ) (ρs cBox Cpf a₄ B_H C₆ a₅ B₅ : ℝ),
    1 ≤ Cpf → 0 ≤ B₅ → ∀ (U : Cfg[S]) (α : ℝ),
    RetainedCriticalConfigurationsAt hG U (Cpf * α) a₄ B_H C₆ a₅ B₅ →
    ∃ d : RetainedCriticalSolutionData hG U (Cpf * α) a₄ B_H C₆,
      ∀ V : LBond S → GLN, RetainedNearbyCriticalAt hG S m₁ R₁ ρs cBox Cpf a₅ c₄ B₅ cb CJ U V
        (fun b => retainedCriticalSolution d (fun c => b c.val))
        (fun b => retainedCriticalSolutionOne d (fun c => b c.val)) α := by
  obtain ⟨c₄, cb, CJ, hc₄, hcb, hCJ, hMove⟩ :=
    retained_nearby_critical_of_critical_solution_data G hGc hG hconn L hL
  refine ⟨c₄, cb, CJ, hc₄, hcb, hCJ, ?_⟩
  intro S hSL m₁ R₁ ρs cBox Cpf a₄ B_H C₆ a₅ B₅ hCpf hB₅ U α hCrit
  obtain ⟨d, hd⟩ := hCrit
  exact ⟨d, hMove S hSL m₁ R₁ ρs cBox Cpf a₄ B_H C₆ a₅ B₅ hCpf hB₅ U α d hd⟩

end

end CoreLean.RetainedVariational
