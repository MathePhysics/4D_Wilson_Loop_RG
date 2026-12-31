module

public import CoreLean.WilsonLoop.Core.CellGaugeBall
public import CoreLean.WilsonLoop.Core.EffectiveTerms
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.RealPoints
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.HolomorphicAnalytic

/-!
# Continuing the linear gauge from real coefficients

Core `lem:cell-smooth`, "The third order". For a prescribed complex coefficient
`C = X + iY`, continue from the real points on the two-dimensional slice
`w₁ X + w₂ Y` of the coefficient ball.

## Main statements

`RegularFamily.IsRegular.linGauge_eq` continues the gauge identity on a complex slice.
`exists_cellGauge_eq` applies it uniformly to the domains of the cell.
-/

@[expose] public section

open Metric Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N n : ℕ} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

private theorem differentiable_linGauge_ambient {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NeZero n] {Q : Finset (Site n)} (q : PairOn N Q)
    (a : ℝ) (o : Site n) {C : E → Fin 4 → Mat} (hC : Differentiable ℂ C) :
    Differentiable ℂ (fun w ↦ (q.gauge (linGauge a (C w) (crdAt o))).toAmbient) := by
  have hl (x : Site n) : Differentiable ℂ (fun w ↦ linExp a (C w) (crdAt o) x) := by
    unfold linExp
    fun_prop
  have he (x : Site n) : Differentiable ℂ
      (fun w ↦ (linGauge a (C w) (crdAt o) x : Mat)) := by
    simp only [linGauge, expU_val]
    exact fun w ↦ (NormedSpace.exp_analytic (𝕂 := ℂ) _).differentiableAt.comp w
      ((hl x w).fun_const_smul Complex.I)
  have hi (x : Site n) : Differentiable ℂ
      (fun w ↦ (((linGauge a (C w) (crdAt o) x)⁻¹ : Matˣ) : Mat)) := by
    simp only [linGauge, expU_inv, expU_val]
    exact fun w ↦ (NormedSpace.exp_analytic (𝕂 := ℂ) _).differentiableAt.comp w
      ((hl x w).fun_const_smul Complex.I).neg
  unfold PairOn.toAmbient
  refine Differentiable.prodMk (differentiable_pi.mpr fun b ↦ ?_)
    (differentiable_pi.mpr fun b ↦ ?_)
  · simp only [PairOn.gauge_U, Units.val_mul]
    exact ((he _).mul_const _).mul (hi _)
  · simp only [PairOn.gauge_J, Ad]
    exact ((he _).mul_const _).mul (hi _)

variable [NeZero n] {π c : CubeGrid n} {E : RegularFamily N π c} {D : PairSets N π}
    {E₀ κ : ℝ} {X : Finset π.Idx} {z : c.Idx}

/-- Core `lem:cell-smooth`, "The third order". A regular term is unchanged by a
linear gauge with complex coefficients whenever the coefficient ball maps into
the domain. The second entry is free. -/
theorem RegularFamily.IsRegular.linGauge_eq (hE : E.IsRegular G D E₀ κ)
    (hG : G.LieInput) (hX : X ∈ Cubes.domains π.num) (hz : z ∈ c.pointsIn (π.unionSites X))
    {q : PairOn N (π.unionSites X)} (hq : q ∈ D X) (a : ℝ) (o : Site n)
    {r : ℝ} (hr : 0 < r)
    (hball : ∀ C : Fin 4 → Mat, (∀ i, C i ∈ G.lieC) → ‖C‖ < r →
      q.gauge (linGauge a C (crdAt o)) ∈ D X ∧
      (q.gauge (linGauge a C (crdAt o))).MemComplexified G)
    {C : Fin 4 → Mat} (hc : ∀ i, C i ∈ G.lieC) (hn : ‖C‖ < r) :
    E X (q.gauge (linGauge a C (crdAt o))) z = E X q z := by
  choose A hA B hB hAB using (show ∀ i, ∃ A ∈ G.lie, ∃ B ∈ G.lie,
    C i = A + Complex.I • B from hc)
  let T : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 4 → Mat) :=
    (LinearMap.proj 0).smulRight A + (LinearMap.proj 1).smulRight B
  have hT : Differentiable ℂ T := T.toContinuousLinearMap.differentiable
  have ht (w : Fin 2 → ℂ) (i : Fin 4) : T w i = w 0 • A i + w 1 • B i := rfl
  let U := T ⁻¹' ball 0 r
  have hop : IsOpen U := isOpen_ball.preimage hT.continuous
  have hconv : Convex ℝ U := (convex_ball _ _).linear_preimage (T.restrictScalars ℝ)
  have h₀ : 0 ∈ U := by simp [U, hr]
  let φ := fun w ↦ q.gauge (linGauge a (T w) (crdAt o))
  have hφ := differentiable_linGauge_ambient q a o hT
  have hd : DifferentiableOn ℂ (fun w ↦ E X (φ w) z) U := by
    refine (hE.holomorphicNear _ hX _ hz).holomorphicOn.differentiableOn_comp
      (φ := φ) hφ.differentiableOn (fun w hw ↦ hball _ ?_ (mem_ball_zero_iff.mp hw))
    intro i
    exact (G.lieCSubmodule hG).add_mem
      ((G.lieCSubmodule hG).smul_mem _ (GaugeGroup.lie_subset_lieC (hA i)))
      ((G.lieCSubmodule hG).smul_mem _ (GaugeGroup.lie_subset_lieC (hB i)))
  have hreal (w : Fin 2 → ℂ) (_ : w ∈ U) (hw : star w = w) :
      E X (φ w) z = E X q z := by
    have hwr (i : Fin 2) : ((w i).re : ℂ) = w i := by
      obtain ⟨s, hs⟩ := Complex.conj_eq_iff_real.mp (congrFun hw i)
      rw [hs, Complex.ofReal_re]
    have hm (i : Fin 4) : T w i ∈ G.lie := by
      rw [ht, ← hwr 0, ← hwr 1]
      exact hG.add_mem _ (G.smul_mem_lie (hA i) _) _ (G.smul_mem_lie (hB i) _)
    refine hE.gauge_invariant _ hX _ hz _ hq _ (fun x ↦ GaugeGroup.expU_I_smul_mem ?_)
    exact (G.lieSubmodule hG).sum_mem fun i _ ↦ G.smul_mem_lie (hm i) _
  have he := (hd.analyticOnNhd_of_finiteDimensional hop).eqOn_of_preconnected_of_real
    (g := fun _ ↦ E X q z) (fun _ _ ↦ analyticAt_const) hop hconv.isPreconnected
    h₀ (star_zero _) hreal
  let w : Fin 2 → ℂ := ![1, Complex.I]
  have hw : T w = C := by
    funext i
    rw [ht, hAB]
    simp [w]
  have hw' : w ∈ U := mem_ball_zero_iff.mpr (hw.symm ▸ hn)
  simpa only [φ, hw] using he hw'

open RetainedSmallField

variable [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- Core `lem:cell-smooth`, "The third order". On *every* domain in the box the
value of the regular term agrees with its value after removal of the constant
part. The gauge coefficient used here is complex and the original second entry
need not be the current. -/
theorem exists_cellGauge_eq {L : ℕ} (hL : 28 ≤ L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good)
    {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {D : CubeSystem} (P : PairSpaceParams N D G), D.L = L →
      P.setting.consts.SameNumbers P₀ → ∀ {j : ℕ} (hj : j ≤ D.k),
      ∀ {R : ℕ}, 2 ≤ R → 2 * (4 * R + 1) < D.size →
      ∀ {h t β' : ℝ}, h ∈ Set.Ioc (0 : ℝ) 1 → t ∈ Set.Ioc (0 : ℝ) 1 → 0 ≤ β' →
        β' ≤ P.βd → t ≤ δ → (4 * R : ℝ) / D.L ^ j * (h * t) ≤ δ →
      ∀ {o : Site D.size} {q : PairOn N (siteBox o R)} {u : Site D.size → G.carrier}
        {A : Form1 N D.size} {F : SecondEntryForms N D.size},
        IsSmoothPairRep j P.βd h t β' q u A F →
      ∀ {E : RegularFamily N (D.pi j hj) (D.cells j hj)} {E₀ κ : ℝ},
        E.IsRegular G (fun X ↦ pairSpace P j ((D.pi j hj).unionSites X) α₀ α₁ α₀) E₀ κ →
      ∀ X ∈ Cubes.domains (D.pi j hj).num,
      ∀ hX : (D.pi j hj).unionSites X ⊆ siteBox o R,
      ∀ z ∈ (D.cells j hj).pointsIn ((D.pi j hj).unionSites X),
        E X (((q.gauge fun x ↦ u x).interiorPart.restrict hX).gauge
          (linGauge (D.spacing 0) (fun i ↦ A i o) (crdAt o))) z =
          E X ((q.gauge fun x ↦ u x).interiorPart.restrict hX) z := by
  obtain ⟨d, hd, hmem⟩ := exists_mem_pairSpace_linGauge hL hP₀ hα₀ hα₁
  refine ⟨d, hd, ?_⟩
  intro D P e hP j hj R hr hR h t β' hh ht hb hβ htd hδ o q u A F H E E₀ κ hE X hX hQ z hz
  have ht₀ := ht.1
  have hh₀ := hh.1
  have hj₀ := D.spacing_pos j
  have hc (i : Fin 4) : (i, o) ∈ bondsIn (siteBox o R) := mem_bondsIn.mpr
    ⟨self_mem_siteBox _ _, mem_siteBox.mpr ((dinf_add_unit _ i).trans (by omega))⟩
  have hball (C : Fin 4 → Mat) (hm : ∀ i, C i ∈ G.lieC)
      (hn : ‖C‖ < 2 * (h * t) / D.spacing j) :=
    PairOn.restrict_mem_pairSpace (hmem P e hP hj hr hR hh ht hb hβ htd hδ H C hm
      (fun i ↦ (le_div_iff₀' hj₀).mp ((norm_le_pi_norm C i).trans hn.le))) hQ hj
  have hq := hball 0 (fun i ↦ GaugeGroup.lie_subset_lieC G.zero_mem_lie)
    (by rw [norm_zero]; positivity)
  have h₀ : linGauge (D.spacing 0) (0 : Fin 4 → Mat) (crdAt o) = 1 := by
    funext x
    simp [linGauge, linExp]
  rw [h₀, PairOn.gauge_one] at hq
  refine hE.linGauge_eq P.setting.hG hX hz hq _ _ (r := 2 * (h * t) / D.spacing j)
    (by positivity) ?_ (fun i ↦ H.A_mem _ (hc i)) ?_
  · intro C hm hn
    have hC := hball C hm hn
    rw [PairOn.restrict_gauge] at hC
    refine ⟨hC, ?_⟩
    obtain ⟨_, _, hrep, -⟩ := hC
    exact fun b ↦ ⟨hrep.U_mem_complexified P.setting.hG b, hrep.J_mem b⟩
  · refine (pi_norm_lt_iff (by positivity)).mpr fun i ↦ ?_
    rw [lt_div_iff₀' hj₀]
    exact (H.norm_A_le _ (hc i)).trans_lt (by linarith [mul_pos hh₀ ht₀])

end CoreLean.WilsonLoop
