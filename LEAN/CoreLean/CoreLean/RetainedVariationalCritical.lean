module

public import CoreLean.RetainedVariationalFibre
public import CoreLean.RetainedVariationalKernel

@[expose] public section

/-! First variations along the actual real fibres of the retained lattice. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete RetainedGauge
  LatticeKappa BlockFormDirichlet BlockHolonomies WalkLocal ConcretePairing Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Q[" S "," U "]" => Qseq S (fun _ => True) (fun W : GLN => LogM (W : Mat)) U

/-- Every real tangent vector of the physical constraint is realised by a
curve of gauge fields with the prescribed layer data and the stated action derivative. -/
theorem retained_kernel_variation_curve {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (S : SeqDom), S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (U : Cfg[S]), IsGField G U → ∀ α : ℝ, 0 ≤ α → α ≤ ε →
      (∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j) (α * (a0 S / sp S.L S.k j)^2)) →
      ∀ A : Forms[S], (∀ μ x, A μ x ∈ G.lie) → Q[S,U] A = 0 →
        ∃ Γ : ℝ → Cfg[S], Γ 0 = U ∧
          (∀ μ x, AnalyticAt ℝ (fun t => (Γ t μ x : Mat)) 0) ∧
          (∀ᶠ t : ℝ in 𝓝 0, Γ t ∈ DataFibre S G (layerData S U)) ∧
          HasDerivAt (fun t : ℝ => action (Γ t)) (pairForm1 (aC S) A (current (aC S) hG U)) 0 := by
  let h := (L - 1) / 2
  have hh : 1 ≤ h := by dsimp [h]; omega
  have hLpos : 0 < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨eK, heK, _, hKernel⟩ := retained_constraintChart_kernel_curves hG hGc L hL
  obtain ⟨eF, heF, hFibre⟩ := retained_constraintChart_data_fibre G hGc h hh
  obtain ⟨eR, heR, hRep⟩ := retained_constraintChart_representative G hGc h hh
  let e := min eF eR
  have he : 0 < e := lt_min heF heR
  let ε := min eK (e / (L : ℝ)^2)
  refine ⟨ε, lt_min heK (div_pos he (pow_pos hLpos 2)), ?_⟩
  intro S hSL hRM U hU α hα hαε hP A hA hQ
  have hsmall : (S.L : ℝ)^2 * α ≤ e := by
    rw [hSL, mul_comm]
    exact (le_div_iff₀ (pow_pos hLpos 2)).mp (hαε.trans (min_le_right _ _))
  have hS' : hS S = h := by simp only [hS, hSL, h]
  have hRM₂ : 2 * S.L ≤ S.R * S.L ^ S.mM := (Nat.mul_le_mul_right S.L (by decide : 2 ≤ 4)).trans hRM
  have hRMreal : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hRM₂
  have hP' (j : ℕ) (hj : j ≤ S.k) (μ ν : Fin 4) (x : Fine[S]) (_ : μ ≠ ν)
      (hx : LatticePaths.PlaqIn (S.ef ⁻¹' S.Ω j) μ ν x) :
      hs ((plaq U μ ν x : Mat) - 1) ≤ α * (a0 S / sp S.L S.k j)^2 := hP j hj μ ν x hx
  let δ : realTorusForms S hG := ⟨A, hA⟩
  obtain ⟨γ, hγ₀, hγA, hγD, hγX⟩ := (hKernel S hSL hRM U hU α hα
    (hαε.trans (min_le_left _ _)) hP).2.2 δ hQ
  let incl := (realTorusForms S hG).subtypeL
  have hγVal₀ : (γ 0).val = (0 : Forms[S]) := congrArg Subtype.val hγ₀
  have hγDA : HasDerivAt (fun t => (γ t).val) A 0 :=
    incl.hasFDerivAt.comp_hasDerivAt 0 hγD
  have hγAA : AnalyticAt ℝ (fun t => (γ t).val) 0 := (incl.analyticAt _).comp hγA
  let Γ (t : ℝ) := constraintChartMove S U (γ t).val
  have hΓ₀ : Γ 0 = U := by
    change constraintChartMove S U (γ 0).val = U
    rw [hγVal₀, constraintChartMove_zero]
  have hNear : ∀ᶠ t : ℝ in 𝓝 0, ∀ μ x, vectorBlockSpacing S x * ‖(γ t).val μ x‖ < eF := by
    refine eventually_all.2 fun μ => eventually_all.2 fun x => ?_
    have hCont : ContinuousAt (fun B : Forms[S] => B μ x) ((γ 0).val) :=
      (analyticAt_coord μ x ((γ 0).val)).continuousAt
    have hValCont : ContinuousAt (fun t : ℝ => (γ t).val) 0 := hγAA.continuousAt
    have hContγ : ContinuousAt (fun t : ℝ => (γ t).val μ x) 0 := hCont.comp_of_eq hValCont rfl
    exact (hContγ.norm.const_mul (vectorBlockSpacing S x)).eventually_lt continuousAt_const (by
      simpa only [hγVal₀, Pi.zero_apply, norm_zero, mul_zero] using heF)
  have hΓFibre : ∀ᶠ t : ℝ in 𝓝 0, Γ t ∈ DataFibre S G (layerData S U) := by
    filter_upwards [hNear, hγX] with t hNorm hX
    exact ((hFibre S hS' hRM₂ U α hα (hsmall.trans (min_le_left _ _)) hU hP').2
      (γ t).val hNorm (γ t).property).2 hX
  have hRepAnalytic := (hRep S hS' hRMreal U α hα (hsmall.trans (min_le_right _ _)) hU hP' 0
    (fun μ x => by simpa only [Pi.zero_apply, norm_zero, mul_zero] using (half_pos heR))
    (fun _ _ => G.zero_mem_lie)).2.2
  have hΓA (μ : Fin 4) (x : Fine[S]) : AnalyticAt ℝ (fun t => (Γ t μ x : Mat)) 0 := by
    have hψ : AnalyticAt ℝ (fun B : Forms[S] => (constraintChartMove S U B μ x : Mat)) 0 :=
      (hRepAnalytic μ x).restrictScalars
    exact hψ.comp_of_eq hγAA hγVal₀
  have hUcomplex : ∀ μ x, U μ x ∈ G.complexified :=
    fun μ x => AverageHolo.carrier_le_complexified G hGc hconn (hU μ x)
  have hAction := constraintChartMove_action_curve S hG U hUcomplex A
    (fun μ x => G.lie_subset_lieC (hA μ x)) (fun t => (γ t).val) hγVal₀ hγDA
  exact ⟨Γ, hΓ₀, hΓA, hΓFibre, hAction⟩

end

end CoreLean.RetainedVariational
