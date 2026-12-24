module

public import CoreLean.RetainedCriticalTransformReal
public import CoreLean.RetainedVariationalRepresentative
public import CoreLean.RetainedVariationalFibre
public import CoreLean.RetainedLandauConstraintIdentity

@[expose] public section

/-! The real remainder and the fixed-data representative on a single
uniform small chart. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete RetainedGauge
  RetainedVariational BlockFormDirichlet SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
set_option quotPrecheck false in
local notation "Ω[" S "]" => (Set.univ : Set (Tor (ellT (SeqDom.L S) (SeqDom.mT S))))
local notation "𝑣[" S ", " A "]" => landauValueNorm (S := S) (fun _ => 1) (-1) A

/-- The real torus chart and the exact relation between chart constraints
and the physical data fibre. -/
structure RetainedCriticalChartsAt (S : SeqDom) (G : GaugeGroup N) (U : Cfg[S]) (t : ℝ) : Prop where
  remainder_real : ∀ A : Forms[S], (∀ i x, A i x ∈ G.lie) → 𝑣[S, A] < t →
    ∀ c : retainedLayerBonds S Ω[S], retainedConstraintRemainder Ω[S] U A c ∈ G.lie
  realAnalytic : ∀ A : Forms[S], (∀ i x, A i x ∈ G.lie) → 𝑣[S, A] < t →
    LatticeKappa.IsGField G (constraintChartMove S U A) ∧
      ∀ i x, AnalyticAt ℂ (fun B => (constraintChartMove S U B i x : Mat)) A
  same_data_iff : ∀ A B : Forms[S], 𝑣[S, A] < t → 𝑣[S, B] < t →
    (layerData S (constraintChartMove S U A) = layerData S (constraintChartMove S U B) ↔
     relativeAverage S U A = relativeAverage S U B)

/-- Realness of the remainder and the two chart conclusions share a
uniform cutoff on the actual torus reference field. -/
theorem retained_critical_charts (hG : G.LieInput) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ ε t : ℝ, 0 < ε ∧ 0 < t ∧
    ∀ (S : SeqDom), S.L = L → 2 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (U : Cfg[S]) (α : ℝ), 0 ≤ α → (S.L : ℝ)^2 * α ≤ ε →
      RegularField S hG U α →
      (∀ A : Forms[S], (∀ i x, A i x ∈ G.lie) →
        ∀ c, Qseq S (fun _ => True) (fun W : Matˣ => LogM (W : Mat)) U A c ∈ G.lie) →
      RetainedCriticalChartsAt S G U t := by
  let h := (L - 1) / 2
  have hh : 1 ≤ h := by dsimp only [h]; omega
  obtain ⟨cR, hcR, hRows⟩ := retained_layerConstraintChart_of_plaquettes_active G hGc h hh
  obtain ⟨c₀, hc₀, hReal⟩ := relativeAverage_real_on_row_chart G hGc h hh
  obtain ⟨cA, hcA, hAnalytic⟩ := retained_constraintChart_representative G hGc h hh
  obtain ⟨cF, hcF, hFibre⟩ := retained_constraintChart_data_fibre G hGc h hh
  let ε := min (min cR c₀) (min cA cF)
  let t := ε / (2 * (L : ℝ))
  have hε : 0 < ε := lt_min (lt_min hcR hc₀) (lt_min hcA hcF)
  have hL₀ : 0 < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht : 0 < t := div_pos hε (by positivity)
  refine ⟨ε, t, hε, ht, ?_⟩
  intro S hSL hRM U α hα hαsmall hReg hQ
  have hS' : hS S = h := by simp only [hS, hSL, h]
  have hεR : ε ≤ cR := (min_le_left _ _).trans (min_le_left _ _)
  have hε₀ : ε ≤ c₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hεA : ε ≤ cA := (min_le_right _ _).trans (min_le_left _ _)
  have hεF : ε ≤ cF := (min_le_right _ _).trans (min_le_right _ _)
  have hLt : (S.L : ℝ) * t ≤ ε := by
    have h : (L : ℝ) * t = ε / 2 := by unfold t; field_simp
    rw [hSL, h]
    exact half_le_self hε.le
  have htε : t ≤ ε / 2 := by
    have h : 1 ≤ (L : ℝ) := Nat.one_le_cast.mpr (by omega)
    exact div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith)
  have hP := fun j hj => (hReg.2 j hj).1
  have hn (l : ℕ) (hl : l < S.k) : 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l :=
    RetainedInteriorAveragesStep.level_size S hl
  have hSample (A : Forms[S]) (hA : 𝑣[S, A] < t) (i : Fin 4) (x : Site (SequenceAverages.N0 S)) :
      vectorBlockSpacing S x * ‖A i x‖ < t := by
    have h := (landauValue_sample_le (S := S) (fun _ => 1) (-1) A i x).trans_lt hA
    simpa only [landauSiteWeight, neg_neg, Real.rpow_one, one_mul] using h
  refine ⟨?_, ?_, ?_⟩
  · intro A hA hAt c
    obtain ⟨base, hbase, hChart⟩ := hRows S hS' hn hRM U α t hα (hαsmall.trans hεR) hReg.1 hP
      ht.le (hLt.trans hεR) A (hSample A hAt) c.val
    have hRel := hReal S hS' U hReg.1 A hA ((S.L : ℝ)^2 * α) ((S.L : ℝ) * t)
      (mul_nonneg (sq_nonneg _) hα) (hαsmall.trans hε₀) (mul_nonneg (by positivity) ht.le)
      (hLt.trans hε₀) c.val base hbase hChart
    have hc : retainedConstraintRemainder Ω[S] U A c = relativeAverage S U A c.val -
        Qseq S (fun _ => True) (fun W : Matˣ => LogM (W : Mat)) U A c.val := by
      unfold relativeAverage retainedConstraintRemainder
      abel
    rw [hc, sub_eq_add_neg]
    exact hG.add_mem _ hRel _ (G.neg_mem_lie (hQ A hA c.val))
  · intro A hA hAt
    obtain ⟨hW, _, hHol⟩ := hAnalytic S hS'
      (by exact_mod_cast hRM) U α hα (hαsmall.trans hεA) hReg.1 hP A
      (fun i x => (hSample A hAt i x).trans_le (htε.trans (div_le_div_of_nonneg_right hεA (by norm_num)))) hA
    exact ⟨hW, hHol⟩
  · intro A B hA hB
    have hl : t ≤ cF := (htε.trans (half_le_self hε.le)).trans hεF
    exact (hFibre S hS' hRM U α hα (hαsmall.trans hεF) hReg.1 hP).1 A B
      (fun i x => (hSample A hA i x).trans_le hl) (fun i x => (hSample B hB i x).trans_le hl)

end

end CoreLean.WalkLocal