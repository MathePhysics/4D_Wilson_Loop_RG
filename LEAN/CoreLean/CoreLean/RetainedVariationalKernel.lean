module

public import CoreLean.RetainedVariationalRepresentative
public import CoreLean.RetainedVariationalRows
public import CoreLean.RetainedVariationalTangent
public import CoreLean.RetainedCriticalCurrentTorus

@[expose] public section

/-! The real constraint tangent space for small plaquettes on the torus. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages PairConcrete
  RetainedGauge LatticeKappa RelativeAverage BlockFormDirichlet LayerBump BlockHolonomies
  SFBounds WalkLocal Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Q[" S "," U "]" => Qseq S (fun _ => True) (fun W : Matˣ => LogM (W : Mat)) U

/-- With small plaquettes, the physical `Qseq` maps real Lie forms onto
real layer data and its kernel is realised by analytic zero-constraint curves. -/
theorem retained_constraintChart_kernel_curves {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (L : ℕ) (hL : 3 ≤ L) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ blockFormPlaquetteThresholdFor hG hGc L hL ∧
      ∀ (S : SeqDom), S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (U : Cfg[S]), IsGField G U → ∀ α : ℝ, 0 ≤ α → α ≤ ε →
      (∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j) (α * (a0 S / sp S.L S.k j)^2)) →
      (∀ A : realTorusForms S hG, ∀ c, Q[S,U] A.val c ∈ G.lie) ∧
      (∀ ν : LBond S → Mat, (∀ c, ν c ∈ G.lie) → ∃ A : realTorusForms S hG, Q[S,U] A.val = ν) ∧
      ∀ δ : realTorusForms S hG, Q[S,U] δ.val = 0 →
        ∃ γ : ℝ → realTorusForms S hG, γ 0 = 0 ∧ AnalyticAt ℝ γ 0 ∧ HasDerivAt γ δ 0 ∧
          ∀ᶠ t : ℝ in 𝓝 0, relativeAverage S U (γ t).val = 0 := by
  let h := (L - 1) / 2
  have hh : 1 ≤ h := by dsimp [h]; omega
  have hLpos : 0 < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨eRows, heRows, hRows⟩ := retained_relativeAverage_rows_at_zero G hGc h hh
  obtain ⟨eChart, heChart, hCharts⟩ := retained_layerConstraintChart_of_plaquettes_active G hGc h hh
  obtain ⟨eReal, heReal, hReal⟩ := relativeAverage_real_on_row_chart G hGc h hh
  obtain ⟨eQ, heQ, hQ⟩ := Qseq_mem_lie_of_plaquettes_uniform_active G hGc hG L hL
  obtain ⟨eSurj, heSurj, heBound, hSurj⟩ := retained_Qseq_surjective_torus hG hGc L hL
  let r := min eRows (min eChart eReal)
  have hr : 0 < r := lt_min heRows (lt_min heChart heReal)
  let ε := min eSurj (min eQ (r / (L : ℝ)^2))
  refine ⟨ε, lt_min heSurj (lt_min heQ (div_pos hr (pow_pos hLpos 2))),
    (min_le_left _ _).trans heBound, ?_⟩
  intro S hSL hRM U hU α hα hαε hP
  have hsmall : (S.L : ℝ)^2 * α ≤ r := by
    rw [hSL, mul_comm]
    exact (le_div_iff₀ (pow_pos hLpos 2)).mp
      (hαε.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hS' : hS S = h := by simp only [hS, hSL, h]
  have hRM₂ : 2 * S.L ≤ S.R * S.L ^ S.mM :=
    (Nat.mul_le_mul_right S.L (by decide : 2 ≤ 4)).trans hRM
  have hn (l : ℕ) (hl : l < S.k) : 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l :=
    RetainedInteriorAveragesStep.level_size S hl
  have hP' (j : ℕ) (hj : j ≤ S.k) (μ ν : Fin 4) (x : Site (SequenceAverages.N0 S))
      (_ : μ ≠ ν) (hx : LatticePaths.PlaqIn (S.ef ⁻¹' S.Ω j) μ ν x) :
      hs ((plaq U μ ν x : Mat) - 1) ≤ α * (a0 S / sp S.L S.k j)^2 := hP j hj μ ν x hx
  have hOnReal := hQ S hSL hRM hn U hU hα
    (hαε.trans ((min_le_right _ _).trans (min_le_left _ _))) hP
  have hOnto := hSurj S hSL hRM U hU hα (hαε.trans (min_le_left _ _)) hP
  refine ⟨fun A => hOnReal A.val A.property, ?_, ?_⟩
  · intro ν hν
    obtain ⟨A, hA, hνA⟩ := hOnto ν hν
    exact ⟨⟨A, hA⟩, hνA⟩
  · intro δ hδ
    have hRow := hRows S hS' hRM₂ U α hα (hsmall.trans (min_le_left _ _)) hU hP'
    have hSmallLevel : 0 < (S.L : ℝ) := by rwa [hSL]
    let t := r / (2 * (S.L : ℝ))
    have ht : 0 < t := div_pos hr (mul_pos (by norm_num) hSmallLevel)
    have htSmall : (S.L : ℝ) * t ≤ r := by
      dsimp only [t]
      rw [← mul_div_assoc, div_le_iff₀ (mul_pos (by norm_num) hSmallLevel)]
      exact (le_mul_of_one_le_left (mul_nonneg hSmallLevel.le hr.le) (by norm_num : (1 : ℝ) ≤ 2)).trans_eq
        (by ring)
    have hWithin : ∀ᶠ A : realTorusForms S hG in 𝓝 (0 : realTorusForms S hG),
        ∀ μ x, vectorBlockSpacing S x * ‖A.val μ x‖ < t := by
      refine eventually_all.2 fun μ => eventually_all.2 fun x => ?_
      have hA : ContinuousAt (fun A : realTorusForms S hG => A.val μ x) 0 := by
        have hSub : ContinuousAt (fun A : realTorusForms S hG => A.val) 0 := continuousAt_subtype_val
        have hCoord : ContinuousAt (fun B : Forms[S] => B μ x)
            (0 : realTorusForms S hG).val := (analyticAt_coord μ x (0 : Forms[S])).continuousAt
        exact hCoord.comp hSub
      have hBound := hA.norm.const_mul (vectorBlockSpacing S x)
      exact hBound.eventually_lt continuousAt_const (by
        simp only [Submodule.coe_zero, Pi.zero_apply, norm_zero, mul_zero]
        exact ht)
    have hNear : ∀ᶠ A : realTorusForms S hG in 𝓝 (0 : realTorusForms S hG),
        ∀ c, relativeAverage S U A.val c ∈ G.lie := by
      filter_upwards [hWithin] with A hA c
      have hαChart := hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
      have htChart := htSmall.trans ((min_le_right _ _).trans (min_le_left _ _))
      obtain ⟨b, hb, hChart⟩ := hCharts S hS' hn hRM₂ U α t hα hαChart hU hP' ht.le htChart A.val hA c
      have hrReal : r ≤ eReal := (min_le_right _ _).trans (min_le_right _ _)
      exact hReal S hS' U hU A.val A.property ((S.L : ℝ)^2 * α) ((S.L : ℝ) * t)
        (mul_nonneg (sq_nonneg _) hα) (hsmall.trans hrReal)
        (mul_nonneg hSmallLevel.le ht.le) (htSmall.trans hrReal) c b hb hChart
    exact relativeAverage_kernel_curve S hG U (fun c => (hRow c).1) (fun c => (hRow c).2)
      hNear hOnto δ hδ

end

end CoreLean.RetainedVariational
