module

public import CoreLean.RealPoints
public import CoreLean.WilsonLoop.GaugeGroup.ComplexifiedLogarithm
public import CoreLean.LAStepRep

@[expose] public section

/-! # Complex gauge transformations along paths

BALABAN_CORE.tex, proof of `thm:fluctuation-integral`, "Complex gauge transformations" (used there for the activities and for
the functions `𝖤(X)`): a function of the pairs which is holomorphic on a set `𝔇` and invariant under the gauge transformations
with values in `G` satisfies `f(q^u) = f(q)` for a complex gauge transformation `u` which a continuous path `u_t` joins to one
with values in `G` such that every `q^{u_t}` belongs to `𝔇`.

Near `t₀` the transformations are `u_t = e^{iλ_t}u_{t₀}` with small `λ_t` in `𝔤^c` (`lem:logarithm`), and `λ ↦ f((q^{u_{t₀}})^{e^{iλ}})`
is holomorphic near `0` and constant at the `λ` in `𝔤`, hence constant near `0` (`lem:real-points`(i)). So `t ↦ f(q^{u_t})` is
locally constant.
* `gauge_eq_near`, `gauge_path`. -/

open Set Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages RetainedSmallField RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **`f` is constant at the small complex gauge transformations** of a pair of the set. -/
theorem gauge_eq_near (hGc : IsClosed G.mats) (hG : G.LieInput) {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))}
    {f : PairOn (N := N) S X → ℂ} {𝔇 : Set (PairOn (N := N) S X)} (hf : HolomorphicOnPairs S G f 𝔇)
    (h𝔇 : 𝔇 ⊆ PairManifold S G X)
    (hinv : ∀ q ∈ 𝔇, ∀ w : Site (SequenceAverages.N0 S) → GLN, (∀ x, w x ∈ G.carrier) → f (gaugePair S w q) = f q)
    {q : PairOn (N := N) S X} (hq : q ∈ 𝔇) :
    ∃ δ > 0, ∀ lam : Site (SequenceAverages.N0 S) → Mat, (∀ x, lam x ∈ G.lieC) → ‖lam‖ < δ →
      f (gaugePair S (fun x => expU (Complex.I • lam x)) q) = f q := by
  obtain ⟨O, -, hO, hloc⟩ := hf
  obtain ⟨F, hF, hev⟩ := hloc q (h𝔇 hq) (hO q hq)
  let Ψ : (Site (SequenceAverages.N0 S) → Mat) → PairCoords (N := N) S X := fun lam =>
    pairCoords S (gaugePair S (fun x => expU (Complex.I • lam x)) q)
  have hval : ∀ (x) (lam : Site (SequenceAverages.N0 S) → Mat),
      AnalyticAt ℂ (fun lam : Site (SequenceAverages.N0 S) → Mat => ((expU (Complex.I • lam x) : GLN) : Mat)) lam ∧
        AnalyticAt ℂ (fun lam : Site (SequenceAverages.N0 S) → Mat => (((expU (Complex.I • lam x))⁻¹ : GLN) : Mat)) lam := by
    intro x lam
    have h1 : AnalyticAt ℂ (fun lam : Site (SequenceAverages.N0 S) → Mat => Complex.I • lam x) lam :=
      AnalyticAt.const_smul (c := Complex.I) (f := fun lam : Site (SequenceAverages.N0 S) → Mat => lam x)
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site (SequenceAverages.N0 S) => Mat) x).analyticAt lam)
    refine ⟨(NormedSpace.exp_analytic _).comp h1, ?_⟩
    simp only [BlockHolonomies.expU_inv', expU_val]
    exact (NormedSpace.exp_analytic _).comp h1.neg
  have hΨ : AnalyticAt ℂ Ψ 0 := by
    refine AnalyticAt.prod (AnalyticAt.pi fun b => ?_) (AnalyticAt.pi fun b => ?_)
    · exact ((hval b.val.2 0).1.mul analyticAt_const).mul (hval _ 0).2
    · exact ((hval b.val.2 0).1.mul analyticAt_const).mul (hval b.val.2 0).2
  have hΨ0 : Ψ 0 = pairCoords S q := by
    have e : (fun x : Site (SequenceAverages.N0 S) => expU (Complex.I • (0 : Site (SequenceAverages.N0 S) → Mat) x)) =
        fun _ => (1 : GLN) := funext fun x => Units.ext (by
      rw [expU_val, Pi.zero_apply, smul_zero, NormedSpace.exp_zero, Units.val_one])
    show pairCoords S (gaugePair S _ q) = _
    rw [e, gaugePair_one]
  have hmem : ∀ lam : Site (SequenceAverages.N0 S) → Mat, (∀ x, lam x ∈ G.lieC) →
      gaugePair S (fun x => expU (Complex.I • lam x)) q ∈ PairManifold S G X := by
    intro lam hl b
    have hu : ∀ x, expU (Complex.I • lam x) ∈ G.complexified := fun x => Subgroup.subset_closure ⟨_, hl x, rfl⟩
    refine ⟨G.complexified.mul_mem (G.complexified.mul_mem (hu _) (pairConfig_mem S (fun c => (h𝔇 hq c).1) _ _))
      (G.complexified.inv_mem (hu _)), GaugeGroup.Ad_mem_lieC hG (hu _) ?_⟩
    rw [formValue_on S q.2 b.2]
    exact (h𝔇 hq b).2
  have hFΨ : AnalyticAt ℂ (fun lam => F (Ψ lam) - f q) 0 := (hF.comp_of_eq hΨ hΨ0).sub analyticAt_const
  obtain ⟨r₁, hr₁, h1⟩ := Metric.eventually_nhds_iff_ball.1 hFΨ.eventually_analyticAt
  obtain ⟨r₂, hr₂, h2⟩ := Metric.eventually_nhds_iff_ball.1
    (hΨ.continuousAt.eventually (by rw [hΨ0]; exact hev) : ∀ᶠ lam in 𝓝 (0 : Site (SequenceAverages.N0 S) → Mat),
      ∀ q' ∈ PairManifold S G X, pairCoords S q' = Ψ lam → f q' = F (Ψ lam))
  obtain ⟨δ, hδ, h3⟩ := RealPoints.real_points_near G hGc (Metric.isOpen_ball (x := (0 : Site (SequenceAverages.N0 S) → Mat)) (ε := r₁))
    (F := fun lam => F (Ψ lam) - f q) (fun lam hl => (h1 lam hl).differentiableAt.differentiableWithinAt)
    (Metric.mem_ball_self hr₁) (fun _ => G.zero_mem_lie) hr₂ fun lam hl hn => by
      have h4 := h2 lam (by rwa [Metric.mem_ball, dist_eq_norm]) _ (hmem lam fun x => G.lie_subset_lieC (hl x)) rfl
      rw [← h4, hinv q hq _ fun x => expU_mem_of_lie (hl x), sub_self]
  refine ⟨min δ r₂, lt_min hδ hr₂, fun lam hl hn => ?_⟩
  have h4 := h2 lam (by rw [Metric.mem_ball, dist_zero_right]; exact hn.trans_le (min_le_right _ _)) _ (hmem lam hl) rfl
  have h5 := h3 lam hl (by rw [sub_zero]; exact hn.trans_le (min_le_left _ _))
  rw [h4]
  exact sub_eq_zero.1 h5

/-- **Complex gauge transformations along paths** (see the module documentation). -/
theorem gauge_path (hGc : IsClosed G.mats) (hG : G.LieInput) {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))}
    {f : PairOn (N := N) S X → ℂ} {𝔇 : Set (PairOn (N := N) S X)} (hf : HolomorphicOnPairs S G f 𝔇)
    (h𝔇 : 𝔇 ⊆ PairManifold S G X)
    (hinv : ∀ q ∈ 𝔇, ∀ w : Site (SequenceAverages.N0 S) → GLN, (∀ x, w x ∈ G.carrier) → f (gaugePair S w q) = f q)
    {q : PairOn (N := N) S X} (hq : q ∈ 𝔇) {u : ℝ → Site (SequenceAverages.N0 S) → GLN} (hu0 : ∀ x, u 0 x ∈ G.carrier)
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, u t x ∈ G.complexified)
    (huc : ∀ x, ContinuousOn (fun t => (u t x : Mat)) (Icc 0 1))
    (hup : ∀ t ∈ Icc (0 : ℝ) 1, gaugePair S (u t) q ∈ 𝔇) : f (gaugePair S (u 1) q) = f q := by
  haveI := RetainedUnit.compactSpace_carrier G hGc
  have key : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ s in 𝓝[Icc 0 1] t, f (gaugePair S (u s) q) = f (gaugePair S (u t) q) := by
    intro t ht
    obtain ⟨δ, hδ, h⟩ := gauge_eq_near hGc hG hf h𝔇 hinv (hup t ht)
    have hlog := GaugeGroup.eventually_logM_mem_lieC_nhds_exp G (X₀ := 0) (GaugeGroup.lie_subset_lieC G.zero_mem_lie)
      (by rw [norm_zero]; norm_num)
    rw [smul_zero, NormedSpace.exp_zero] at hlog
    have hW : ∀ x, Tendsto (fun s => (u s x : Mat) * (((u t x)⁻¹ : GLN) : Mat)) (𝓝[Icc 0 1] t) (𝓝 1) := fun x => by
      have h1 : Tendsto (fun s => (u s x : Mat) * (((u t x)⁻¹ : GLN) : Mat)) (𝓝[Icc 0 1] t)
          (𝓝 ((u t x : Mat) * (((u t x)⁻¹ : GLN) : Mat))) := Tendsto.mul (huc x t ht) tendsto_const_nhds
      rwa [Units.mul_inv] at h1
    have hall : ∀ᶠ s in 𝓝[Icc 0 1] t, ∀ x, (∀ V ∈ G.complexified ⊔ G.carrier, (V : Mat) = (u s x : Mat) * (((u t x)⁻¹ : GLN) : Mat) →
        LogM ((u s x : Mat) * (((u t x)⁻¹ : GLN) : Mat)) ∈ G.lieC) ∧
        ‖(u s x : Mat) * (((u t x)⁻¹ : GLN) : Mat) - 1‖ < min (1 / 2) (δ / 4) := by
      refine Filter.eventually_all.2 fun x => ((hW x).eventually hlog).and ?_
      have h1 : Tendsto (fun s => ‖(u s x : Mat) * (((u t x)⁻¹ : GLN) : Mat) - 1‖) (𝓝[Icc 0 1] t) (𝓝 0) := by
        have h2 := ((hW x).sub_const 1).norm
        rwa [sub_self, norm_zero] at h2
      exact h1.eventually_lt_const (by positivity)
    filter_upwards [hall, self_mem_nhdsWithin] with s hs hsI
    have hn : ∀ x, ‖(u s x : Mat) * (((u t x)⁻¹ : GLN) : Mat) - 1‖ ≤ 1 / 2 := fun x => ((hs x).2.trans_le (min_le_left _ _)).le
    let lam : Site (SequenceAverages.N0 S) → Mat := fun x => (-Complex.I) • LogM ((u s x : Mat) * (((u t x)⁻¹ : GLN) : Mat))
    have hlam : ∀ x, lam x ∈ G.lieC := fun x => (G.lieCSubmodule hG).smul_mem _ ((hs x).1 (u s x * (u t x)⁻¹)
      (Subgroup.mem_sup_left (G.complexified.mul_mem (hu s hsI x) (G.complexified.inv_mem (hu t ht x)))) rfl)
    have hlamn : ‖lam‖ < δ := by
      refine (pi_norm_lt_iff hδ).2 fun x => ?_
      show ‖(-Complex.I) • LogM ((u s x : Mat) * (((u t x)⁻¹ : GLN) : Mat))‖ < δ
      rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
      have h1 := RegularAverages.norm_LogM_le (hn x)
      have h2 := (hs x).2.trans_le (min_le_right _ _)
      linarith only [h1, h2, hδ]
    have hexp : ∀ x, expU (Complex.I • lam x) = u s x * (u t x)⁻¹ := fun x => Units.ext (by
      show NormedSpace.exp (Complex.I • (-Complex.I) • LogM ((u s x : Mat) * (((u t x)⁻¹ : GLN) : Mat))) = _
      rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
      exact exp_LogM ((hn x).trans_lt (by norm_num)))
    have h1 := h lam hlam hlamn
    rw [gaugePair_gaugePair] at h1
    rw [← h1]
    refine congrArg (fun w => f (gaugePair S w q)) (funext fun x => ?_)
    rw [hexp, inv_mul_cancel_right]
  have hc : ∀ t ∈ Icc (0 : ℝ) 1, f (gaugePair S (u t) q) = f (gaugePair S (u 0) q) := by
    refine constant_of_has_deriv_right_zero (f := fun t => f (gaugePair S (u t) q)) (fun t ht => ?_) fun t ht => ?_
    · exact (continuousWithinAt_const (b := f (gaugePair S (u t) q))).congr_of_eventuallyEq (key t ht) rfl
    · have h1 : 𝓝[Ici t] t ≤ 𝓝[Icc 0 1] t :=
        nhdsWithin_le_iff.2 (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))
      exact (hasDerivWithinAt_const t (Ici t) (f (gaugePair S (u t) q))).congr_of_eventuallyEq
        ((key t ⟨ht.1, ht.2.le⟩).filter_mono h1) rfl
  rw [hc 1 ⟨zero_le_one, le_rfl⟩]
  exact hinv q hq _ hu0

end RetainedUnit
end CoreLean
