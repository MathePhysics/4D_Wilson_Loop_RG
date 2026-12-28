module

public import CoreLean.WilsonLoop.Core.TorusUnitDataLatticeSymm
public import CoreLean.WilsonLoop.Core.TermResample
public import CoreLean.WilsonLoop.Core.TrivialLabelMeasure

@[expose] public section

/-!
# The isometries of the torus which preserve the grid of a scale

Core (`BALABAN_CORE.tex`), the proofs of `lem:collected-terms`(iii) and of `thm:r-operation` ("Isometries"). The symmetries of `T^{(n)}` whose lifts to the fine
lattice map the cubes of `𝗋_n` onto cubes of `𝗋_n` (`CubeSystem.gridIsometries`): the reflections and permutations of the coordinates, and the translations by
the points of the grid. The measure of a term is invariant under them (`CoreTerm.IsSymmetric`), if it is the image under the average `M` of the measure of a
term of the preceding order with this property, times an invariant function (`CoreTerm.isSymmetric_of_image`).
-/

open Finset MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open CubeGrid

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ}

/-- **The symmetry of `T^{(j)}` induced by a symmetry of `T^{(n)}`**, `j ≤ n`: the two have the same lift to the fine lattice. -/
def CubeSystem.symmAt (C : CubeSystem) {j n : ℕ} (hjn : j ≤ n) (hn : n ≤ C.k) (g : LatticeSymm (C.cellNum n)) : LatticeSymm (C.cellNum j) :=
  refineSymm (C.cells j (hjn.trans hn)) (C.cells n hn) g

theorem CubeSystem.liftSymm_symmAt {j : ℕ} (hjn : j ≤ n) (hn : n ≤ C.k) (g : LatticeSymm (C.cellNum n)) :
    (C.cells j (hjn.trans hn)).liftSymm (C.symmAt hjn hn g) = (C.cells n hn).liftSymm g :=
  liftSymm_refineSymm (g := C.cells j (hjn.trans hn)) (G := C.cells n hn) g (pow_dvd_pow C.L hjn)

/-- **The isometries of the torus which map `T^{(n)}` onto itself and preserve the grid `𝗋_n`**, as symmetries of `T^{(n)}`: their lift to the fine lattice is
that of a symmetry of the lattice of the cubes of `𝗋_n`. -/
def CubeSystem.gridIsometries (C : CubeSystem) {n : ℕ} (hn : n ≤ C.k) : Set (LatticeSymm (C.cellNum n)) :=
  {g | ∃ k : LatticeSymm (C.r n hn).num, (C.r n hn).liftSymm k = (C.cells n hn).liftSymm g}

/-- An isometry which preserves the grid of a scale preserves the grids of the earlier scales. -/
theorem CubeSystem.symmAt_mem_gridIsometries {j : ℕ} (hjn : j ≤ n) (hn : n ≤ C.k) {g : LatticeSymm (C.cellNum n)} (hg : g ∈ C.gridIsometries hn) :
    C.symmAt hjn hn g ∈ C.gridIsometries (hjn.trans hn) := by
  obtain ⟨k, hk⟩ := hg
  exact ⟨refineSymm (C.r j (hjn.trans hn)) (C.r n hn) k,
    (liftSymm_refineSymm k (C.r_side_dvd_r_of_le hjn hn)).trans (hk.trans (C.liftSymm_symmAt hjn hn g).symm)⟩

variable [CompactSpace G.carrier]

/-- **The average `M` from `T^{(n)}` to `T^{(n+1)}` commutes with the symmetries of `T^{(n+1)}`** (Core, `lem:average`(iv)). -/
theorem stepAverage_pullback {r : ℝ} (hr : G.IsLogRadius r) (hk : n + 1 ≤ C.k) (h : LatticeSymm (C.cellNum (n + 1))) (V : GField G (C.cellNum n)) :
    stepAverage C.toScales hr n hk ((C.symmAt (Nat.le_succ n) hk h).pullback V) =
      h.pullback (stepAverage C.toScales hr n hk V) := by
  unfold stepAverage
  rw [LatticeSymm.cast_pullback, show (C.symmAt (Nat.le_succ n) hk h).cast (C.L_mul_cellNum_succ (by omega)).symm = h.scale C.L from
    Scales.cast_refineSymm_cells (S := C.toScales) hk h, blockAverage_pullback]

/-- **The measure of the term is invariant under the isometries which preserve the grid `𝗋_n`.** -/
def CoreTerm.IsSymmetric (t : CoreTerm C G n) : Prop :=
  ∀ g ∈ C.gridIsometries t.label.ord_le, t.toMeasure.map g.pullback = t.toMeasure

/-- **The image of an invariant measure, times an invariant function, under the average `M` is invariant** (Core, the proof of `thm:r-operation`,
"Isometries"). -/
theorem CoreTerm.isSymmetric_of_image {t : CoreTerm C G n} (hts : t.IsSymmetric) (htp : t.IsPositive)
    {u : CoreTerm C G (n + 1)} (hup : u.IsPositive) (huint : Integrable u.integrand u.measure) {hk : n < C.k} {r : ℝ} (hr : G.IsLogRadius r)
    {W : GField G (C.cellNum n) → ℝ} (hW : Measurable W)
    (hWs : ∀ h ∈ C.gridIsometries (n := n + 1) hk, ∀ V, W ((C.symmAt (Nat.le_succ n) hk h).pullback V) = W V)
    (hu : ∀ F : GField G (C.cellNum (n + 1)) → ℝ, Measurable F → (∃ b, ∀ V, |F V| ≤ b) →
      (u.complexIntegral fun V ↦ (F V : ℂ)) = t.complexIntegral fun V => ((F (stepAverage C.toScales hr n hk V) * W V : ℝ) : ℂ)) : u.IsSymmetric := by
  intro g hg
  have hgm : Measurable (g.pullback : GField G (C.cellNum (n + 1)) → GField G (C.cellNum (n + 1))) := g.continuous_pullback.measurable
  have hM := measurable_stepAverage (G := G) C.toScales hr n hk
  have := u.isFiniteMeasure_toMeasure (hup.integrable_iff.1 huint)
  have := Measure.isFiniteMeasure_map u.toMeasure g.pullback
  -- the integrals against the two measures
  have key : ∀ F : GField G (C.cellNum (n + 1)) → ℝ, Measurable F → (∃ b, ∀ V, |F V| ≤ b) →
      ((∫ V, F V ∂u.toMeasure : ℝ) : ℂ) = ((∫ V, F (stepAverage C.toScales hr n hk V) * W V ∂t.toMeasure : ℝ) : ℂ) := fun F hF hFb => by
    rw [← integral_complex_ofReal, ← integral_complex_ofReal]
    exact (hup.complexIntegral_eq_integral (Complex.measurable_ofReal.comp hF).aestronglyMeasurable).symm.trans ((hu F hF hFb).trans
      (htp.complexIntegral_eq_integral (Complex.measurable_ofReal.comp ((hF.comp hM).mul hW)).aestronglyMeasurable))
  set h := C.symmAt (Nat.le_succ n) hk g with hh
  have hhm : Measurable (h.pullback : GField G (C.cellNum n) → GField G (C.cellNum n)) := h.continuous_pullback.measurable
  refine Measure.ext fun A hA => ?_
  rw [← measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _), map_measureReal_apply hgm hA, ← integral_indicator_one (hgm hA),
    ← integral_indicator_one hA]
  have hbd : ∀ s : Set (GField G (C.cellNum (n + 1))), ∃ b : ℝ, ∀ V, |s.indicator (1 : GField G (C.cellNum (n + 1)) → ℝ) V| ≤ b := fun s =>
    ⟨1, fun V => by
      by_cases hV : V ∈ s
      · rw [Set.indicator_of_mem hV, Pi.one_apply, abs_one]
      · rw [Set.indicator_of_notMem hV, abs_zero]
        exact zero_le_one⟩
  have h1 := Complex.ofReal_injective (key _ (measurable_one.indicator (hgm hA)) (hbd _))
  have h2 := Complex.ofReal_injective (key _ (measurable_one.indicator hA) (hbd _))
  rw [h1, h2]
  have h3 : ∀ V, (g.pullback ⁻¹' A).indicator (1 : GField G (C.cellNum (n + 1)) → ℝ) (stepAverage C.toScales hr n hk V) * W V =
      A.indicator (1 : GField G (C.cellNum (n + 1)) → ℝ) (stepAverage C.toScales hr n hk (h.pullback V)) * W (h.pullback V) := fun V => by
    rw [hWs g hg V, stepAverage_pullback hr hk g V]
    rfl
  simp only [h3]
  have h4 := integral_map (μ := t.toMeasure) hhm.aemeasurable
    (f := fun V => A.indicator (1 : GField G (C.cellNum (n + 1)) → ℝ) (stepAverage C.toScales hr n hk V) * W V)
    (((measurable_one.indicator hA).comp hM).mul hW).aestronglyMeasurable
  rw [← h4, hts h (C.symmAt_mem_gridIsometries (Nat.le_succ n) hk hg)]

end CoreLean.WilsonLoop
