module

public import CoreLean.WilsonLoop.Core.DensityAxialBackground
public import CoreLean.WilsonLoop.Core.GridIsometries
public import CoreLean.WilsonLoop.Core.HistoryFactor
public import CoreLean.WilsonLoop.Core.MinimiserLatticeSymm
public import CoreLean.WilsonLoop.Core.TrivialLabelAction
public import CoreLean.WilsonLoop.Core.TrivialLabelBackground

@[expose] public section

/-!
# The factor of the coupling on the term without large-field regions

Core (`BALABAN_CORE.tex`), proofs of `thm:step-density` and of `lem:collected-terms`(iii). On the term without large-field regions the factor
`exp(a A(φ_n, U_n))` is a function of the field `V_n` which is invariant under the symmetries of `T^{(n)}`: the action of the minimal configurations for `V_n`.
So the measure of the term with this factor is invariant under the isometries which preserve the grid `𝗋_n`, if that of the term is
(`CoreTerm.IsSymmetric.mulFactor`).
-/

open Finset MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}

/-- **The action of the minimal configurations of the torus is invariant under the symmetries of `T^{(p)}`**, and reads the data at the order `p` only
(`DomainSeq.torus_stepBackgroundField_pullback`). -/
theorem DomainSeq.weightedAction_stepBackgroundField_pullback {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {p : ℕ} {hp : p ≤ S.k} {r : ℝ} {hr : G.IsLogRadius r}
    {D : DomainSeq S e he R} (hD : D = torus S e he R p hp) {W : Finset (Site S.size)} (hW : W = univ) {hG : G.LieInput} {𝔱 : TransportRule G S} {a₀v a₁v B₃ : ℝ}
    (hRM : 2 * S.L ≤ R * S.L ^ e) (H : MinimalOrbit hr D W hG a₀v a₁v B₃) (ha₁ : 0 ≤ a₁v) (g : LatticeSymm (S.cellNum p)) {V V' : Data G S}
    (hV : V' p = g.pullback (V p)) :
    weightedAction (fun _ => 1) (stepBackgroundField hr D W hG 𝔱 a₀v a₁v V').toConfig =
      weightedAction (fun _ => 1) (stepBackgroundField hr D W hG 𝔱 a₀v a₁v V).toConfig := by
  subst hD hW
  obtain ⟨u, -, hu⟩ := torus_stepBackgroundField_pullback (𝔱 := 𝔱) hr hRM H ha₁ g hV
  refine (congrArg (fun U : GField G S.size => weightedAction (fun _ => 1) U.toConfig) hu).trans ?_
  exact ((congrArg _ (GField.toConfig_gauge _ _)).trans (weightedAction_gauge _ _ _)).trans
    ((weightedAction_one _).trans ((LatticeSymm.action_pullback _ _).trans (weightedAction_one _).symm))

/-- The sequence of domains of a label without large-field regions is that of the torus. -/
theorem Label.NoLargeFields.toDomainSeq_eq {ℓ : Label C n} (h : ℓ.NoLargeFields) :
    ℓ.toDomainSeq = DomainSeq.torus C.toScales C.eM C.eM_le_mT 27 n ℓ.ord_le := by
  refine DomainSeq.ext (funext fun j => ?_)
  change ℓ.Ω j = if j ≤ n then univ else ∅
  split_ifs with hj
  · exact h.Ω_eq_univ hj
  · exact ℓ.Ω_of_lt j (not_le.1 hj)

/-- **The factor `exp(a A(φ_n, U_n))` keeps the invariance of the measure of the term without large-field regions.** -/
theorem CoreTerm.IsSymmetric.mulFactor {t : CoreTerm C G n} (hts : t.IsSymmetric) (h0 : t.label.NoLargeFields) (hn : n ≠ 0) {c : DensityConstants C G}
    {𝔱 : TransportRule G C.toScales} (hcut : t.label.IsCutoff n t.label.ord_le (t.action.cutoff n))
    (hdata : ∀ x, ∀ b ∈ t.innerBonds, t.data x n b.1 b.2 = t.toBlock x b.1 b.2) (hax : t.HasAxialBackground c 𝔱)
    (hWL : t.label.toDomainSeq.ContainsLayerBlocks t.label.supportPlus) {B₃ : ℝ}
    (H : MinimalOrbit c.cubeTest.hr t.label.toDomainSeq t.label.supportPlus c.cubeTest.hG c.cubeTest.a₀v c.cubeTest.a₁v B₃) (ha₁ : 0 ≤ c.cubeTest.a₁v)
    (ha₀ : 0 ≤ c.cubeTest.a₀v) (hc : c.cubeTest.a₀v ≤ regAvgSmallConst G c.cubeTest.r C.L) (a : ℝ) : (t.mulFactor a).IsSymmetric := by
  -- the factor as a function of the field `V_n`
  let d : GField G (C.cellNum n) → Data G C.toScales := fun V => Function.update 1 n V
  let φ : GField G (C.cellNum n) → ℝ := fun V => Real.exp (a * (weightedAction (fun _ => 1) (t.label.backgroundField c.cubeTest 𝔱 (d V)).toConfig).re)
  have hdm : Measurable d := measurable_update (1 : Data G C.toScales)
  have hφm : Measurable φ := Real.measurable_exp.comp (measurable_const.mul (Complex.measurable_re.comp
    ((continuous_weightedAction _).measurable.comp (GField.continuous_toConfig.measurable.comp ((t.label.measurable_backgroundField c.cubeTest 𝔱).comp hdm)))))
  have hbg : ∀ V : Data G C.toScales, t.label.backgroundField c.cubeTest 𝔱 V =
      stepBackgroundField c.cubeTest.hr t.label.toDomainSeq t.label.supportPlus c.cubeTest.hG 𝔱 c.cubeTest.a₀v c.cubeTest.a₁v V := fun V => by
    rw [Label.backgroundField_eq, Label.background_eq_axialMinimiser hn hWL H ha₁ ha₀ hc]
    rfl
  have hact : ∀ (g : LatticeSymm (C.cellNum n)) (V V' : Data G C.toScales), V' n = g.pullback (V n) →
      weightedAction (fun _ => 1) (t.label.backgroundField c.cubeTest 𝔱 V').toConfig = weightedAction (fun _ => 1) (t.label.backgroundField c.cubeTest 𝔱 V).toConfig :=
    fun g V V' hV => by
      rw [hbg, hbg]
      exact DomainSeq.weightedAction_stepBackgroundField_pullback h0.toDomainSeq_eq h0.supportPlus_eq_univ C.two_mul_L_le_mul_pow_eM H ha₁ g hV
  have hd : ∀ V, d V n = V := fun V => Function.update_self _ _ _
  -- the value of the factor
  have hval : ∀ x, t.historyFactor a x = (φ (t.toBlock x) : ℂ) := fun x => by
    have h1 : t.action.cutoff n = fun _ => 1 := funext fun y => hcut.eq_one y (by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [h0.innerΛ_eq_univ le_rfl]
      exact mem_univ y)
    have h2 : t.data x n = t.toBlock x := funext fun μ => funext fun y => hdata x (μ, y) (by
      have h3 := t.haarBonds_subset_innerBonds
      rw [DensityTerm.haarBonds_of_noLargeFields h0] at h3
      exact h3 (mem_univ _))
    have h4 : t.backgroundField x = t.label.backgroundField c.cubeTest 𝔱 (t.data x) := by
      rw [CoreTerm.backgroundField_eq, hax (Nat.one_le_iff_ne_zero.2 hn) x, Label.backgroundField_eq]
    rw [CoreTerm.historyFactor_eq_ofReal, h1, CoreTerm.backgroundConfig_eq, h4,
      hact 1 (d (t.toBlock x)) (t.data x) (by rw [hd, LatticeSymm.pullback_one, h2])]
  have hmeas : (t.mulFactor a).toMeasure = t.toMeasure.withDensity fun V => ENNReal.ofReal (φ V) := by
    rw [← t.toMeasure_mulBlock hφm fun V => (Real.exp_pos _).le]
    have h1 : (t.mulFactor a).posPart = (t.mulBlock hφm).posPart := funext fun x => by
      exact congrArg (fun z : ℂ => (t.integrand x * z).re.toNNReal) (hval x)
    change (t.measure.withDensity fun x => ((t.mulFactor a).posPart x : ENNReal)).map t.toBlock = (t.measure.withDensity fun x => ((t.mulBlock hφm).posPart x : ENNReal)).map t.toBlock
    rw [h1]
  intro g hg
  have hgm : Measurable (g.pullback : GField G (C.cellNum n) → GField G (C.cellNum n)) := g.continuous_pullback.measurable
  have hφg : ∀ V, φ (g.pullback V) = φ V := fun V => by
    change Real.exp _ = Real.exp _
    rw [hact g (d V) (d (g.pullback V)) (by rw [hd, hd])]
  rw [hmeas]
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply hgm hA, withDensity_apply _ (hgm hA), withDensity_apply _ hA]
  have h1 := setLIntegral_map (μ := t.toMeasure) hA hφm.ennreal_ofReal hgm
  rw [hts g hg] at h1
  simpa only [hφg] using h1.symm

end CoreLean.WilsonLoop
