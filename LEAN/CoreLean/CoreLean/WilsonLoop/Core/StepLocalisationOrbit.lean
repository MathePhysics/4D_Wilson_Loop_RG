module

public import CoreLean.WilsonLoop.Lattice.ConfigCastMove
public import CoreLean.WilsonLoop.Core.CriticalOrbitGauge
public import CoreLean.WilsonLoop.Core.FullSeqConstraints
public import CoreLean.WilsonLoop.Core.StepBlockData
public import CoreLean.WilsonLoop.Core.StepLocalisationSolution

/-!
# The real identification of the localisation field

## Main statements

* `realisesBlockField_of_criticalBall` identifies the field at parameters one
  with the chosen minimal configuration up to a real gauge.

## References

* Core `prop:action-fluctuation`, `thm:background-field`(iii), `eq:moved-minimiser`.
* [WL] `sec:localisation-expansion` (a′).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedGauge
  RetainedUnit RetainedVariational SupportField

variable {N L : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
  {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {ℓ : Label C n}
  {hk : n < C.k} {σ : ℓ.StepChoice hk} {r : ℝ} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {K : MinimiserConstants G r L} {eMc : ℕ}
  {S : H.BoundaryChangeStep K.eM₁ K.R₂ σ}
  {κ c ε₁ a₈ : ℝ} {P : RetainedSmallField.BlockSizeData}
  {B : Form1 N (C.cellNum n)}

local notation "E" => C.stepBonds hk σ.region
local notation "T" => ℓ.toDomainSeq.toSeqDom

open WalkLocal PairConcrete

/-- Upstream's constraint of the real block data is the input of the
localisation field (Core `prop:action-fluctuation`). -/
theorem HistoryTests.BoundaryChangeStep.IsLocalisationSetting.blockData_constraints
    (h : S.IsLocalisationSetting K hr hG eMc P c κ ε₁) (hn : 1 ≤ n)
    (hf : (T).IsFull n) (hl : nn (hS T) (T).mT (T).k n = C.cellNum n)
    (hB : ∀ μ x, B μ x ∈ G.lie) (hb : ‖B‖ < Real.log 2) :
    let U := S.background.toConfig.cast ℓ.toDomainSeq.size_eq_N0
    let V := (S.blockData B hB).toLayer ℓ.toDomainSeq
    RetainedNearbyConstraintDefined T V (layerData T U) ∧
      principalConstraintField T V (layerData T U) = (T).localisationRows hG hl E B := by
  apply hf.constraints_of_move hG hl E hB hb
  intro c
  rw [(h.old_averages hn).1]
  obtain ⟨⟨j, y, μ⟩, hc⟩ := c
  have hj : j = n := hf.scale_eq ⟨(j, y, μ), hc⟩
  subst j
  simp only [Data.toLayer, LBond.scale, S.blockData_self, Data.ofLayer_same]
  exact congrFun (congrFun (h.blockField_eq_move hB) μ) _

/-- Compare at the given pair. Reblocking changes the separation and block
size, leaving the constraints and criticality equations on the old torus unchanged. -/
private theorem move_eq_gauge_of_solution
    (h : S.IsLocalisationSetting K hr hG eMc P c κ ε₁)
    (hn : 1 ≤ n) (hB : ∀ μ x, B μ x ∈ G.lie) (hb : ‖B‖ < Real.log 2)
    (hv : IsRegularData hr ℓ.toDomainSeq Finset.univ (S.blockData B hB) K.a₁v)
    {w : ℕ} {hw : w ≤ C.eM} {Q : SeqDom} (ht : Q = (ℓ.toDomainSeq.reblock w hw).toSeqDom)
    (hs : C.size = SequenceAverages.N0 Q) (hl : nn (hS Q) Q.mT Q.k n = C.cellNum n)
    (hf : Q.IsFull n) {U : Config N (SequenceAverages.N0 Q)}
    (hu : U = S.background.toConfig.cast hs) {a : ℝ} (A : CriticalBall Q hG U K.a₀v a)
    (ha : nearbyCriticalLayerNorm Q (Q.localisationRows hG hl E B) ≤ a)
    {Y : Form1 N C.size}
    (hy : Y = Form1.cast hs.symm ((sp Q.L Q.k n : ℂ) • retainedCriticalSolution A.d
      (fun b ↦ Q.localisationRows hG hl E B b.val))) :
    ∃ (hm : ∀ μ x, (((C.L : ℂ) ^ n)⁻¹ • Y) μ x ∈ G.lie) (u : GaugeTransform G.carrier C.size),
      S.background.move (((C.L : ℂ) ^ n)⁻¹ • Y) hm = u • S.blockBackground B hB := by
  subst Q U
  let R := (ℓ.toDomainSeq.reblock w hw).toSeqDom
  let V := (S.blockData B hB).toLayer ℓ.toDomainSeq
  obtain ⟨hdef, he⟩ := h.blockData_constraints hn hf hl hB hb
  have hnear := A.nearby V ((S.blockData B hB).toLayer_mem _) hdef
  dsimp only at hnear
  rw [show principalConstraintField R V (layerData R (S.background.toConfig.cast hs)) =
    R.localisationRows hG hl E B from he] at hnear
  obtain ⟨hm, u, hu, hcrit⟩ := hnear ha
  let X := retainedCriticalSolution A.d (fun b ↦ R.localisationRows hG hl E B b.val)
  have hscale : Form1.cast hs (((C.L : ℂ) ^ n)⁻¹ • Y) = aC R • X := by
    have hη : ((C.L : ℂ) ^ n)⁻¹ * (sp R.L R.k n : ℂ) = aC R := by
      have hp : (C.L : ℂ) ≠ 0 := by exact_mod_cast C.L_pos.ne'
      rw [sp, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast, ← mul_assoc,
        show R.L = C.L from rfl, inv_mul_cancel₀ (pow_ne_zero _ hp), one_mul]
      rfl
    rw [hy, ← Form1.castₗ_apply, map_smul, Form1.castₗ_apply, Form1.cast_cast,
      Form1.cast_rfl, smul_smul, hη]
  have hmem : ∀ μ x, (((C.L : ℂ) ^ n)⁻¹ • Y) μ x ∈ G.lie := by
    intro μ x
    rw [← Form1.cast_apply_cast hs (((C.L : ℂ) ^ n)⁻¹ • Y) μ x, hscale]
    exact G.smul_mem_lie (hm _ _) _
  have fit := h.minimiserSetting.fits h.minimiserSetting.eMc_le_eM (by decide) ℓ.toDomainSeq
  have Hmin := h.minimiserSetting.isMinimalOrbit.minimalOrbit_univ fit
  refine ⟨hmem, Hmin.exists_gauge_of_criticalField fit.two_mul_L_le K.a₀v_pos.le
    fit.a₀v_le_regAvgSmallConst K.a₁v_pos.le hv (h.isMinimal_blockBackground hn hv) hu ?_⟩
  rw [GField.toConfig_move, AverageHolo.moveC_cast]
  rw [← hscale] at hcrit
  exact hcrit

/-- **The real identification at a given critical solution** (Core
`prop:action-fluctuation`, `thm:background-field`(iii), `eq:moved-minimiser`).

The block data are the old averages multiplied by `exp(iB')` on the step bonds.
Each plaquette changes by at most `8 ‖B'‖`, so the bounds on `ε₁` and `a₈`
give regular data. The principal constraint field consists of the rows of the
chart. Apply the nearby-critical theorem at those rows and use the critical
orbit for `K` to identify the gauged field with the selected minimiser. -/
theorem realisesBlockField_of_criticalBall {r : ℝ}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {W : LocalisationWalkConstants L}
    {K : MinimiserConstants G r L} {eMc n : ℕ} {C : CubeSystem} {H : HistoryTests C G}
    {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
    {S : H.BoundaryChangeStep K.eM₁ K.R₂ σ} {κ ε₁ c ε a a₈ : ℝ}
    {P : RetainedSmallField.BlockSizeData} (h : S.IsLocalisationSetting K hr hG eMc P c κ ε₁)
    (hn : 1 ≤ n) (hε : 4 * (K.B₃ * ε₁) ≤ K.a₁v)
    (ha : 16 * a₈ ≤ K.a₁v) (hl : a₈ ≤ Real.log 2) (ha' : a₈ ≤ a)
    {D : StepLocalisationChart S hG κ} (hd : D.AtBackground W h.noLargeFields)
    (A : CriticalBall D.T hG (WalkFamilies.Quad.move (S := D.T) D.U D.v).U K.a₀v a)
    (heq : ∀ B : Form1 N (C.cellNum n), (∀ μ x, B μ x ∈ G.lie) → ‖B‖ < min ε a₈ →
      D.field 1 B = Form1.cast D.size_eq.symm ((Lattices.sp D.T.L D.T.k n : ℂ) •
        WalkLocal.retainedCriticalSolution A.d (fun b ↦
          D.T.localisationRows hG D.layer_eq (C.stepBonds hk σ.region) B b.val))) :
    D.RealisesBlockField (min ε a₈) := by
  intro B hB hb
  have hb' := (lt_min_iff.mp hb).2
  have hv := h.isRegularData_blockData hn hε ha hl hB hb'
  obtain ⟨_, ht⟩ := hd.seq_eq
  exact move_eq_gauge_of_solution h hn hB (hb'.trans_le hl) hv ht D.size_eq D.layer_eq
    D.full D.config A ((D.layerNorm_rows_le (fun μ x ↦ G.lie_subset_lieC (hB μ x))).trans
      (hb'.le.trans ha')) (heq B hB hb)

end CoreLean.WilsonLoop
