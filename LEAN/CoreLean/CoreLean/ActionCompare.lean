module

public import CoreLean.ActionGaugeAverages
public import CoreLean.ActionLowerRem
public import CoreLean.NearDerivIIIOrbit
public import CoreLean.SS6c
public import CoreLean.OpNorm

@[expose] public section

/-! # The comparison configuration of the upper bound

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:action-coefficient`(i), the upper bound: "the configuration
`e^{ia₀tX}` has the data `V_t`, and its plaquettes and its current tend to zero with `t`".

For a form `X` on `T^{(0)}` and `s ∈ ℂ` let `B₀(s) = a₀sX` and `U(s) = (e^{iB₀(s)})^u` with the gauge transformation
`u = wfix` of `Mpow_gauge_fix`. Where the relative averages lie in the ball of the logarithm, `U(s)` has the data
`e^{iB^{(j)}(sX)}` (`compU_data`). The relative averages of every level tend to `0` with `s` (`comp_bseq_small`);
for `X` with values in `𝔤`, real `s`, and small relative averages, `U(s)` takes values in `G` and the relative
averages lie in the ball of the logarithm (`compU_real`); and `e^{iB₀(s)}` satisfies the bounds of the regular fields
for small `s` (`comp_bounds`).
* `compB0`, `compU`, `comp_bseq_small`, `compU_data`, `compU_real`, `comp_bounds`. -/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RelativeAverage RetainedGauge PairConcrete
  SequenceOperators LatticePaths RetainedVariational WalkLocal ActionAxial

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom) {hG : G.LieInput} (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k)

/-- `B₀(s) = a₀sX`. -/
def compB0 (X : Form1 N (SequenceAverages.N0 (zoneT S Q univ j hj))) (s : ℂ) :
    Form1 N (SequenceAverages.N0 (zoneT S Q univ j hj)) :=
  aC (zoneT S Q univ j hj) • (s • X)

/-- `U(s) = (e^{iB₀(s)})^u`. -/
def compU (X : Form1 N (SequenceAverages.N0 (zoneT S Q univ j hj))) (s : ℂ) :
    Config N (SequenceAverages.N0 (zoneT S Q univ j hj)) :=
  (AverageHolo.moveC oneC (compB0 S Q hj X s)).gauge
    (wfix (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k (compB0 S Q hj X s) j)

lemma compB0_zero (X : Form1 N (SequenceAverages.N0 (zoneT S Q univ j hj))) : compB0 S Q hj X 0 = 0 := by
  simp [compB0]

/-- **The relative averages of every level tend to `0` with `s`.** -/
theorem comp_bseq_small (X : Form1 N (SequenceAverages.N0 (zoneT S Q univ j hj))) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ s in 𝓝 (0 : ℂ), ∀ l ≤ j, ‖Bseq (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k
      (fun _ => True) (fun W => LogM (W : Mat)) oneC (compB0 S Q hj X s) l‖ < c := by
  have hcont : Continuous (compB0 S Q hj X) := by unfold compB0; fun_prop
  have hl : ∀ l : Fin (j + 1), ∀ᶠ s in 𝓝 (0 : ℂ), ‖Bseq (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT
      (zoneT S Q univ j hj).k (fun _ => True) (fun W => LogM (W : Mat)) oneC (compB0 S Q hj X s) l‖ < c := fun l => by
    have hd := RemainderLink.Bseq_hasFDerivAt (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT
      (zoneT S Q univ j hj).k (fun _ => True) (fun W => LogM (W : Mat)) (oneC : Config N (SequenceAverages.N0 (zoneT S Q univ j hj))) j
      (fun i _ => by
        rw [LevelsBridge.mpow_oneC]
        exact RemainderLink.diffLevel_of_good (fun y => goodAt_oneC _ _) (fun y μ => loopsGood_oneC _ _ _)) l (by omega)
    have hd' : Tendsto (fun B0 : Form1 N (SequenceAverages.N0 (zoneT S Q univ j hj)) =>
        Bseq (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k (fun _ => True)
          (fun W => LogM (W : Mat)) oneC B0 l) (𝓝 0) (𝓝 0) := by
      have h0 := hd.continuousAt.tendsto
      rwa [RemainderLink.Bseq_zero] at h0
    have hca := hd'.comp (hcont.tendsto' 0 0 (compB0_zero S Q hj X))
    have := Metric.tendsto_nhds.1 hca c hc
    simpa only [dist_zero_right, Function.comp_apply] using this
  filter_upwards [Filter.eventually_all.2 hl] with s hs l hlj
  exact hs ⟨l, by omega⟩

/-- **The data of `U(s)`.** -/
theorem compU_data (X : Form1 N (SequenceAverages.N0 (zoneT S Q univ j hj))) (s : ℂ)
    (hsm : ∀ l < j, ∀ (κ : Fin 4)
      (z : Site (nn (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k (l + 1))),
      ‖((relAvg (oneC (N := N)) (Bseq (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k
        (fun _ => True) (fun W => LogM (W : Mat)) oneC (compB0 S Q hj X s) l)
        (up (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k l z) κ
        (hS (zoneT S Q univ j hj)) : Matˣ) : Mat) - 1‖ < 1)
    (cb : LBond (zoneT S Q univ j hj)) :
    layerData (zoneT S Q univ j hj) (compU S Q hj X s) cb =
      expU (Complex.I • remMap (zoneT S Q univ j hj) (fun _ => True) (fun W => LogM (W : Mat)) oneC cb (s • X)) := by
  have hfix := Mpow_gauge_fix (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k
    (compB0 S Q hj X s) j hj hsm
  have key : ∀ i (hi : i = j) (μ : Fin 4) (y : Tor (ellT S.L S.mT)),
      Mpow (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k (fun _ => True)
        (fun W => LogM (W : Mat)) (compU S Q hj X s) i μ (crd (zoneT S Q univ j hj) i y) =
      expU (Complex.I • Bseq (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k
        (fun _ => True) (fun W => LogM (W : Mat)) oneC (compB0 S Q hj X s) i μ (crd (zoneT S Q univ j hj) i y)) := by
    intro i hi μ y
    subst hi
    unfold compU
    rw [hfix]
    simp only [AverageHolo.moveC, oneC, mul_one]
  have h2 : layerData (zoneT S Q univ j hj) (compU S Q hj X s) cb =
      Mpow (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k (fun _ => True)
        (fun W => LogM (W : Mat)) (compU S Q hj X s) cb.val.1 cb.val.2.2
        (crd (zoneT S Q univ j hj) cb.val.1 cb.val.2.1) := rfl
  rw [h2]
  exact key cb.val.1 (zone_bond_scale S Q hj cb) cb.val.2.2 cb.val.2.1

/-- **The real case**: `u` and `U(t)` take values in `G`, the relative averages are real and lie in the ball of the
logarithm. -/
theorem compU_real (hGc : IsClosed G.mats) :
    ∃ c : ℝ, 0 < c ∧ ∀ (X : Form1 N (SequenceAverages.N0 (zoneT S Q univ j hj))), (∀ μ x, X μ x ∈ G.lie) →
      ∀ t : ℝ, (∀ l ≤ j, ‖Bseq (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k
        (fun _ => True) (fun W => LogM (W : Mat)) oneC (compB0 S Q hj X t) l‖ < c) →
      (∀ y, wfix (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k
        (compB0 S Q hj X t) j y ∈ G.carrier) ∧ (∀ μ x, compU S Q hj X t μ x ∈ G.carrier) ∧
      (∀ l ≤ j, ∀ μ x, Bseq (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k
        (fun _ => True) (fun W => LogM (W : Mat)) oneC (compB0 S Q hj X t) l μ x ∈ G.lie) ∧
      (∀ l < j, ∀ (κ : Fin 4)
        (z : Site (nn (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k (l + 1))),
        ‖((relAvg (oneC (N := N)) (Bseq (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT
          (zoneT S Q univ j hj).k (fun _ => True) (fun W => LogM (W : Mat)) oneC (compB0 S Q hj X t) l)
          (up (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k l z) κ
          (hS (zoneT S Q univ j hj)) : Matˣ) : Mat) - 1‖ < 1) := by
  obtain ⟨c, hc, H⟩ := gauge_data_real (N := N) (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT
    (zoneT S Q univ j hj).k G hGc
  refine ⟨c, hc, fun X hX t hsmall => ?_⟩
  have hB0 : ∀ μ x, compB0 S Q hj X t μ x ∈ G.lie := fun μ x => by
    show aC (zoneT S Q univ j hj) • ((t : ℂ) • X μ x) ∈ G.lie
    exact G.smul_mem_lie (G.smul_mem_lie (hX μ x) t) _
  obtain ⟨hre, hw, hsm⟩ := H (compB0 S Q hj X t) j hj hB0 hsmall
  have hfix : ∀ y, wfix (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k
      (compB0 S Q hj X t) j y ∈ G.carrier := fun y => by
    unfold wfix
    split_ifs with hy
    · exact G.carrier.inv_mem (hw j le_rfl _)
    · exact G.carrier.one_mem
  refine ⟨hfix, fun μ x => ?_, hre, hsm⟩
  show _ * (expU (Complex.I • compB0 S Q hj X t μ x) * oneC μ x) * _ ∈ G.carrier
  simp only [oneC, mul_one]
  exact G.carrier.mul_mem (G.carrier.mul_mem (hfix x) (RelativeAverage.exp_mem_of_lie G (hB0 μ x)))
    (G.carrier.inv_mem (hfix _))

/-- The configurations `e^{iB₀(s)}` form a holomorphic family. -/
lemma comp_family_analyticAt (X : Form1 N (SequenceAverages.N0 (zoneT S Q univ j hj))) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 (zoneT S Q univ j hj))) :
    AnalyticAt ℂ (fun s : ℂ => ((AverageHolo.moveC oneC (compB0 S Q hj X s) μ x : Matˣ) : Mat)) 0 := by
  have e : (fun s : ℂ => ((AverageHolo.moveC oneC (compB0 S Q hj X s) μ x : Matˣ) : Mat)) =
      fun s : ℂ => NormedSpace.exp (s • ((Complex.I * aC (zoneT S Q univ j hj)) • X μ x)) := by
    funext s
    simp only [AverageHolo.moveC, compB0, oneC, mul_one, expU_val, Pi.smul_apply, smul_smul]
    congr 1
    ring_nf
  rw [e]
  have hlin : AnalyticAt ℂ (fun s : ℂ => s • ((Complex.I * aC (zoneT S Q univ j hj)) • X μ x)) 0 :=
    (analyticAt_id.smul analyticAt_const)
  exact (NormedSpace.exp_analytic _).comp_of_eq hlin rfl

/-- **`e^{iB₀(s)}` satisfies the bounds of the regular fields for small `s`.** -/
theorem comp_bounds (X : Form1 N (SequenceAverages.N0 (zoneT S Q univ j hj))) {α : ℝ} (hα : 0 < α) :
    ∀ᶠ s in 𝓝 (0 : ℂ), RetainedBaseFieldBounds hG ((zoneT S Q univ j hj).ef ⁻¹' univ)
      (AverageHolo.moveC oneC (compB0 S Q hj X s)) α := by
  have hW0 : AverageHolo.moveC oneC (compB0 S Q hj X 0) = oneC := by
    rw [compB0_zero]; exact AverageHolo.moveC_zero _
  -- one threshold for all the levels
  obtain ⟨δ, hδpos, hδle⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ i ≤ (zoneT S Q univ j hj).k,
      δ ≤ α * (a0 (zoneT S Q univ j hj) / sp (zoneT S Q univ j hj).L (zoneT S Q univ j hj).k i) ^ 2 ∧
      δ ≤ α / (sp (zoneT S Q univ j hj).L (zoneT S Q univ j hj).k i) ^ 3 := by
    have hsp : ∀ i, 0 < sp (zoneT S Q univ j hj).L (zoneT S Q univ j hj).k i := fun i =>
      Lattices.sp_pos (zoneT S Q univ j hj).Lpos i
    refine ⟨(Finset.range ((zoneT S Q univ j hj).k + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
      (fun i => min (α * (a0 (zoneT S Q univ j hj) / sp (zoneT S Q univ j hj).L (zoneT S Q univ j hj).k i) ^ 2)
        (α / (sp (zoneT S Q univ j hj).L (zoneT S Q univ j hj).k i) ^ 3)), ?_, fun i hi => ?_⟩
    · exact (Finset.lt_inf'_iff _).2 fun i _ =>
        lt_min (mul_pos hα (pow_pos (div_pos (a0_pos _) (hsp i)) 2)) (div_pos hα (pow_pos (hsp i) 3))
    · have := Finset.inf'_le (fun i => min (α * (a0 (zoneT S Q univ j hj) /
        sp (zoneT S Q univ j hj).L (zoneT S Q univ j hj).k i) ^ 2)
        (α / (sp (zoneT S Q univ j hj).L (zoneT S Q univ j hj).k i) ^ 3)) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
      exact ⟨this.trans (min_le_left _ _), this.trans (min_le_right _ _)⟩
  have hfam : ∀ μ x, AnalyticAt ℂ (fun s => (AverageHolo.moveC oneC (compB0 S Q hj X s) μ x : Mat)) 0 :=
    fun μ x => comp_family_analyticAt S Q hj X μ x
  -- the plaquettes
  have hP : ∀ μ ν x, ∀ᶠ s in 𝓝 (0 : ℂ),
      ‖((plaq (AverageHolo.moveC oneC (compB0 S Q hj X s)) μ ν x : Matˣ) : Mat) - 1‖ < δ := fun μ ν x => by
    have h := (plaq_family_analyticAt (fun s => AverageHolo.moveC oneC (compB0 S Q hj X s)) hfam μ ν x).continuousAt.tendsto
    simp only [hW0, plaq_oneC, Units.val_one] at h
    have := Metric.tendsto_nhds.1 h δ hδpos
    simpa only [dist_eq_norm] using this
  -- the current
  have hJ : ∀ μ x, ∀ᶠ s in 𝓝 (0 : ℂ),
      ‖current (a0 (zoneT S Q univ j hj) : ℂ) hG (AverageHolo.moveC oneC (compB0 S Q hj X s)) μ x‖ < δ := fun μ x => by
    have h := (current_family_analyticAt (a0 (zoneT S Q univ j hj) : ℂ) hG
      (fun s => AverageHolo.moveC oneC (compB0 S Q hj X s)) hfam μ x).continuousAt.tendsto
    simp only [hW0, current_oneC, Pi.zero_apply] at h
    have := Metric.tendsto_nhds.1 h δ hδpos
    simpa only [dist_zero_right] using this
  have hP' := Filter.eventually_all.2 fun μ => Filter.eventually_all.2 fun ν => Filter.eventually_all.2 fun x =>
    hP μ ν x
  have hJ' := Filter.eventually_all.2 fun μ => Filter.eventually_all.2 fun x => hJ μ x
  filter_upwards [hP', hJ'] with s hps hjs
  intro i hi
  refine ⟨fun μ ν x _ => ?_, fun μ x _ _ _ => ?_⟩
  · exact (hs_le_opNorm (Nat.pos_of_ne_zero (NeZero.ne N)) _).trans ((hps μ ν x).le.trans (hδle i hi).1)
  · exact (hjs μ x).le.trans (hδle i hi).2

end RetainedSmallField
end CoreLean

end
