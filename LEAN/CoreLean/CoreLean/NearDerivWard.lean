module

public import CoreLean.NearDerivIIIComplex
public import CoreLean.WardIdentities

@[expose] public section

/-! # `prop:near-derivatives`(iii): Lemma `lem:ward` applies to `E^{(m)}`

Proof of `prop:near-derivatives`(iii): "Hence `𝐄̃` is a holomorphic function on a neighbourhood of the trivial configuration
of the graph whose edges are the bonds of the layers and whose vertices are their ends, invariant under the gauge
transformations of the vertices, and `E^{(m)}` is the derivative of the order `m` of `B ↦ 𝐄̃(e^{iB})` at `0`. The proof of
Lemma `lem:ward` uses nothing else: it is the computation, bond by bond, of the derivative of the invariance with respect
to `λ`, and it applies to this graph with `(dλ)(c) ≔ λ(c₊) − λ(c₋)`."

A function `Ẽ` of the `𝔤^c`-valued data, holomorphic near `0` and invariant under the complex gauge transformations
(`Ẽ(T_λB) = Ẽ(B)`), is read as the function `E(U) = Ẽ(P i⁻¹log U)` of the configurations `U` of the graph near `id`
(`P` the projection onto `𝔤^c`, `projL`): it is holomorphic on a ball about `id`, and at the configurations `e^{iB}` with
`𝔤^c`-valued `B` its gauge transforms are `e^{iT_λB}` (`TvB_mem`), so that `E` has the invariance of `Ward.WardData` (on
the `𝔤^c`-valued fields). Near `0`, `E(e^{iB}) = Ẽ(PB)` (`LogM_exp`), so that the forms `D_n` of `lem:ward` are those of
`Ẽ` on the `𝔤^c`-valued fields (`ward_of_invariance`); every identity of `lem:ward` (`Ward.WardData.ward_i`,
`D1_eq_zero`, `ward_ii`, `ward_three`, `ward_four`) therefore holds for `E^{(m)}`.
* `logChart`, `ward_of_invariance`. -/

open Set Filter Metric
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `U ↦ P i⁻¹log U` on the configurations of the bonds of the layers. -/
def logChart (hG : G.LieInput) (T : SeqDom) (U : LBond T → Mat) : LBond T → G.lieCSubmodule hG :=
  projL hG (fun cb => (Complex.I)⁻¹ • LogM (U cb))

omit [NeZero N] in
theorem dataL_eq_liftL (hG : G.LieInput) (T : SeqDom) (B : LBond T → G.lieCSubmodule hG) :
    dataL hG T B = liftL hG B := rfl

omit [NeZero N] in
open Classical in
/-- **Lemma `lem:ward` applies** (see the module documentation): a function of the `𝔤^c`-valued data holomorphic on a
ball about `0` and invariant under the complex gauge transformations near `id` gives the data of `lem:ward` on the
graph of the bonds of the layers, whose forms `D_n` are its derivatives at `0` on the `𝔤^c`-valued fields. -/
theorem ward_of_invariance (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (T : SeqDom)
    (Et : (LBond T → G.lieCSubmodule hG) → ℂ) {ρ₀ s : ℝ} (hρ₀ : 0 < ρ₀) (hs : 0 < s)
    (hAn : ∀ B, ‖B‖ < ρ₀ → AnalyticAt ℂ Et B)
    (hinv : ∀ (lam : Site (SequenceAverages.N0 T) → G.lieCSubmodule hG) (B : LBond T → G.lieCSubmodule hG),
      ‖lam‖ ≤ s → ‖B‖ ≤ s → ∀ W : LBond T → G.lieCSubmodule hG,
        (∀ cb, (W cb : Mat) = TvB T (liftL hG lam) (dataL hG T B) cb) → Et W = Et B) :
    ∃ W : Ward.WardData Mat (LBond T) (Site (SequenceAverages.N0 T)),
      W.mn = bondMinus T ∧ W.pl = bondPlus T ∧ W.gc = G.lieCSubmodule hG ∧
      ∀ (n : ℕ) (v : Fin n → LBond T → G.lieCSubmodule hG),
        W.D n (fun i => dataL hG T (v i)) = iteratedFDeriv ℂ n Et 0 v := by
  classical
  have hLog := (Logarithm.logarithm G hGc).1.1
  -- the chart is holomorphic near `id`
  have hΦa : ∀ U : LBond T → Mat, ‖U - 1‖ < 1 → AnalyticAt ℂ (logChart hG T) U := fun U hU => by
    refine ((projL (ι := LBond T) hG).analyticAt _).comp (analyticAt_pi_iff.2 fun cb => ?_)
    have hev : AnalyticAt ℂ (fun U' : LBond T → Mat => U' cb) U :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond T => Mat) cb).analyticAt U
    have hUc : ‖U cb - 1‖ < 1 := (norm_le_pi_norm (U - 1) cb).trans_lt hU
    exact (AnalyticAt.comp (g := LogM) (f := fun U' : LBond T → Mat => U' cb) (hLog _ hUc) hev).const_smul
      (c := (Complex.I)⁻¹)
  have hΦ1 : logChart hG T 1 = 0 := by
    unfold logChart
    have : (fun cb : LBond T => (Complex.I)⁻¹ • LogM ((1 : LBond T → Mat) cb)) = 0 := by
      funext cb; simp [LogM_one]
    rw [this, map_zero]
  obtain ⟨δ, hδ, hδΦ⟩ := Metric.continuousAt_iff.mp (hΦa 1 (by rw [sub_self, norm_zero]; exact one_pos)).continuousAt
    ρ₀ hρ₀
  set ρ := min δ 1 with hρd
  have hρ : 0 < ρ := lt_min hδ one_pos
  have hE : AnalyticOnNhd ℂ (fun U => Et (logChart hG T U)) (Metric.ball 1 ρ) := fun U hU => by
    rw [mem_ball, dist_eq_norm] at hU
    have h1 : ‖U - 1‖ < 1 := hU.trans_le (min_le_right _ _)
    have h2 : ‖logChart hG T U‖ < ρ₀ := by
      have := hδΦ (show dist U 1 < δ by rw [dist_eq_norm]; exact hU.trans_le (min_le_left _ _))
      rwa [hΦ1, dist_zero_right] at this
    exact (hAn _ h2).comp (hΦa U h1)
  -- the invariance
  set ε := min s (1 / 1536) with hεd
  have hε : 0 < ε := lt_min hs (by norm_num)
  have hlog2 : (1 / 1536 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
  have hexp : ∀ B : LBond T → Mat, ‖B‖ < Real.log 2 → logChart hG T (Ward.expI B) = projL hG B := fun B hB => by
    unfold logChart
    congr 1
    funext cb
    have hb : ‖Complex.I • B cb‖ < Real.log 2 := by
      rw [norm_smul, Complex.norm_I, one_mul]; exact (norm_le_pi_norm B cb).trans_lt hB
    show (Complex.I)⁻¹ • LogM (NormedSpace.exp (Complex.I • B cb)) = B cb
    rw [LogM_exp hb, smul_smul, inv_mul_cancel₀ Complex.I_ne_zero, one_smul]
  have hinvW : ∀ (B : LBond T → Mat) (l : Site (SequenceAverages.N0 T) → Mat),
      (∀ b, B b ∈ G.lieCSubmodule hG) → (∀ x, l x ∈ G.lieCSubmodule hG) → ‖B‖ < ε → ‖l‖ < ε →
        Et (logChart hG T (Ward.gauge (bondMinus T) (bondPlus T) l (Ward.expI B))) =
          Et (logChart hG T (Ward.expI B)) := fun B l hB hl hBε hlε => by
    have hεs : ε ≤ s := min_le_left _ _
    have hε1 : ε ≤ 1 / 1536 := min_le_right _ _
    have hTm := TvB_mem hG T hl hB hε.le hlε.le hBε.le (by linarith only [hε1])
    have hg : logChart hG T (Ward.gauge (bondMinus T) (bondPlus T) l (Ward.expI B)) = projL hG (TvB T l B) := rfl
    rw [hg, hexp B (hBε.trans (hε1.trans_lt hlog2))]
    have hlL : liftL hG (projL hG l) = l := liftL_projL hG hl
    have hBL : dataL hG T (projL hG B) = B := liftL_projL hG hB
    refine hinv (projL hG l) (projL hG B) ?_ ?_ _ fun cb => ?_
    · rw [← norm_liftL hG, hlL]; exact hlε.le.trans hεs
    · rw [← norm_liftL hG, ← dataL_eq_liftL, hBL]; exact hBε.le.trans hεs
    · rw [hlL, hBL]
      exact lieCProj_coe hG (hTm cb).1
  refine ⟨⟨bondMinus T, bondPlus T, G.lieCSubmodule hG, fun a ha c hc => GaugeGroup.commutator_mem_lieC hG ha hc,
    fun U => Et (logChart hG T U), ρ, ε, hρ, hε, hE, fun B l hB hl hBε hlε => hinvW B l hB hl hBε hlε⟩,
    rfl, rfl, rfl, fun n v => ?_⟩
  -- the forms: `E(e^{iB}) = Ẽ(PB)` near `0`
  have hU : IsOpen (projL (ι := LBond T) hG ⁻¹' Metric.ball 0 ρ₀) := isOpen_ball.preimage (projL hG).continuous
  have hev : (fun B => Et (logChart hG T (Ward.expI B))) =ᶠ[𝓝 0] fun B => Et (projL hG B) := by
    filter_upwards [Metric.ball_mem_nhds (0 : LBond T → Mat) (show (0 : ℝ) < Real.log 2 from Real.log_pos one_lt_two)]
      with B hB
    rw [mem_ball_zero_iff] at hB
    rw [hexp B hB]
  show iteratedFDeriv ℂ n ((fun U => Et (logChart hG T U)) ∘ Ward.expI) 0 (fun i => dataL hG T (v i)) = _
  rw [show ((fun U => Et (logChart hG T U)) ∘ Ward.expI) = fun B => Et (logChart hG T (Ward.expI B)) from rfl,
    (hev.iteratedFDeriv ℂ n).eq_of_nhds]
  have h0 : (0 : LBond T → Mat) ∈ projL (ι := LBond T) hG ⁻¹' Metric.ball 0 ρ₀ := by
    rw [Set.mem_preimage, map_zero]; exact mem_ball_self hρ₀
  have hEt : ContDiffOn ℂ n Et (Metric.ball 0 ρ₀) := fun B hB =>
    (hAn B (mem_ball_zero_iff.1 hB)).contDiffAt.contDiffWithinAt
  have hcomp := (projL (ι := LBond T) hG).iteratedFDerivWithin_comp_right hEt (isOpen_ball.uniqueDiffOn)
    hU.uniqueDiffOn h0 (le_refl (n : WithTop ℕ∞))
  rw [iteratedFDerivWithin_of_isOpen n hU h0, iteratedFDerivWithin_of_isOpen n isOpen_ball
    (by rw [map_zero]; exact mem_ball_self hρ₀)] at hcomp
  rw [show (fun B => Et (projL hG B)) = Et ∘ projL (ι := LBond T) hG from rfl, hcomp, map_zero]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  exact projL_liftL hG (v i)

end RetainedSmallField
end CoreLean

end
