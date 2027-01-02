module

public import CoreLean.WilsonLoop.Core.CreditRunOperation
public import CoreLean.WilsonLoop.Core.StepSymmetric
public import CoreLean.WilsonLoop.Proof.CoreRun
public import CoreLean.WilsonLoop.Proof.FlatSumValue
import CoreLean.WilsonLoop.Core.TrivialTermRepresentative

/-!
# The flat sum of a run of the Core near the trivial field — [WL] `eq:flat-value-ratio`

The denominator of [WL] `eq:flat-value-ratio` is the value at `V_n = 1` of the density of the part
with the label of `ℓ₀`. This file shows that for a run of the Core this density has a
representative continuous at `V_n = 1`.

For a block field `V` near `1` the minimal configuration over `V` is a gauge transform of `W(B(V))`,
where `B(V)` is the logarithm of `V` and `W` is holomorphic. The action `𝒜` of a term without large
fields is gauge invariant, so its integrand at `V` is `e^{Re 𝒜(W(B(V))) + K}` (Core, the proof of
`lem:collected-terms`(iii)), which is continuous in `V`.

## Main statements

* `StepWorld.exists_integrand_eq_exp_of_noLargeFields`: near `1` the integrand of a term without
  large fields is almost everywhere the exponential of a continuous function of the block field.
* `StepWorld.exists_continuousAt_ae_eq_integrand`: read on the block fields, the integrand of such
  a term has a representative continuous at `1`.
* `ParameterConstants.TubeSetting.HistoryRun.exists_continuousAt_ae_eq_flatSum`: so has the sum of
  the flat terms of a run of the Core.

## Implementation notes

* Each step of a run comes with a `StepWorld` for the frame over the domains of its own reference
  sequence. The densities of the run are in the class of the frame of the run. The hypothesis
  `StepFrame.SeqAgree` says that the spaces of pairs are the same for both, so that the class is.

## References

* [WL] `eq:flat-value-ratio`, `lem:flat-values`; Supplement `prop:flat-values`.
* Core `lem:collected-terms`(iii), `thm:step-density`, `def:pair-space`.
-/

public section

open MeasureTheory Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

section StepWorld

variable {C : CubeSystem} {Φ : StepFrame C G} {n : ℕ}
  {Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)} {ϱ : Density C G (n + 1)}

/-- **The integrand of a term without large fields near the trivial field** (Core, the proof of
`lem:collected-terms`(iii)): where the block field is near `1` it is almost everywhere `e^{p(V)}`,
with `p` real and continuous. Here `p(V) = Re 𝒜(W(B(V))) + K`
(`CoreTerm.exists_integrand_re_eq`). -/
theorem StepWorld.exists_integrand_eq_exp_of_noLargeFields (𝒲 : StepWorld Φ)
    (hε : 0 < Φ.c.ε (n + 1)) (h : Φ.IsStepDensity Rf ϱ) (ℓ : ϱ.Index)
    (hℓ : (ϱ.term ℓ).label.NoLargeFields) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ p : GField G (C.cellNum (n + 1)) → ℝ,
      ContinuousOn p (GField.nearOne G (C.cellNum (n + 1)) δ) ∧
        ∀ᵐ y ∂(ϱ.term ℓ).measure,
          (ϱ.term ℓ).toBlock y ∈ GField.nearOne G (C.cellNum (n + 1)) δ →
            (ϱ.term ℓ).integrand y = (Real.exp (p ((ϱ.term ℓ).toBlock y)) : ℂ) := by
  have ht := h.isDensity.term ℓ
  have hk := (ϱ.term ℓ).label.ord_le
  have hP := 𝒲.numbers.P_eq
  obtain ⟨ch⟩ := zone_chart_univ Φ.c.hG G.isClosed_mats 𝒲.R₀ 𝒲.P₀ 𝒲.good C.seqDom
    Φ.Pd.setting.pair 𝒲.L_eq hP 𝒲.ϱ_le_layer 𝒲.blockSize_le (Nat.le_add_left 1 n) hk
  obtain ⟨ρ, hρ, hread⟩ := 𝒲.exists_readsFamily h ℓ ch
  have hsec : ϱ.SecondOn Φ.c fun j hj ↦ torusOver Φ.D₀ hj (Φ.openOver Rf j) :=
    { regular := h.second
      sum := fun j hj hj1 hjn ↦ by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj1
        exact h.second_sum j hj hjn }
  obtain ⟨δ, K, hδ, hδ1, hball, hp⟩ := CoreTerm.exists_integrand_re_eq (c := Φ.c) hℓ h.isDensity
    hsec ht (h.weight_one ℓ) 𝒲.setting.isMinimalOrbit 𝒲.setting.eMc_le_eM₂
    (𝒲.split n hk).hyp.numbers.κs_pos hε G.isClosed_mats 𝒲.connected 𝒲.good
    (Q := Φ.Pd.setting.pair) 𝒲.L_eq hP 𝒲.ϱ_le_layer 𝒲.blockSize_le 𝒲.βd_le_βb (Nat.succ_pos n)
    ch hρ hread
  have hc := (hread.continuousOn_trivialAction Metric.isOpen_ball h.isDensity hsec ht).comp
    (continuousOn_blockLog hδ hδ1) hball
  refine ⟨δ, hδ, fun V ↦ ((ϱ.term ℓ).trivialAction Φ.c ϱ.couplings
    (torusMinimiser ch (blockLog Φ.Pd.setting.pair hk V))).re + K,
    (Complex.continuous_re.comp_continuousOn hc).add continuousOn_const, ?_⟩
  filter_upwards [hp] with y hy hV
  exact (Complex.eq_re_of_ofReal_le (ht.isPositive h.isDensity.real y)).trans
    (congrArg _ (hy hV))

/-- **The integrand of a term without large fields has a representative continuous at the trivial
field**, read on the block fields ([WL] `eq:flat-value-ratio`; Core `lem:collected-terms`(iii)).
The representative is the exponential of `exists_integrand_eq_exp_of_noLargeFields` near `1` and
the integrand elsewhere. -/
theorem StepWorld.exists_continuousAt_ae_eq_integrand (𝒲 : StepWorld Φ)
    (hε : 0 < Φ.c.ε (n + 1)) (h : Φ.IsStepDensity Rf ϱ) (ℓ : ϱ.Index)
    (hℓ : (ϱ.term ℓ).label.Z (n + 1) = ∅) (f : Nonempty (ϱ.term ℓ).ComponentForm) :
    ∃ g : GField G (C.cellNum (n + 1)) → ℂ,
      (fun V ↦ (ϱ.term ℓ).integrand (((ϱ.term ℓ).blockEquiv hℓ f).symm V)) =ᵐ[haarField G _] g ∧
        ContinuousAt g 1 := by
  classical
  obtain ⟨δ, hδ, p, hc, hp⟩ := 𝒲.exists_integrand_eq_exp_of_noLargeFields hε h ℓ
    (Label.noLargeFields_iff_Z_eq_empty.2 hℓ)
  have hnhds : GField.nearOne G (C.cellNum (n + 1)) δ ∈ 𝓝 1 :=
    (GField.isOpen_nearOne G _ δ).mem_nhds fun μ y ↦ by simpa using hδ
  refine ⟨(GField.nearOne G (C.cellNum (n + 1)) δ).piecewise (fun V ↦ (Real.exp (p V) : ℂ))
    fun V ↦ (ϱ.term ℓ).integrand (((ϱ.term ℓ).blockEquiv hℓ f).symm V), ?_, ?_⟩
  · have hμ := (ϱ.term ℓ).measurePreserving_blockEquiv hℓ f
    filter_upwards [hμ.symm.quasiMeasurePreserving.ae hp] with V hV
    rw [DensityTerm.toBlock_blockEquiv_symm] at hV
    by_cases hmem : V ∈ GField.nearOne G (C.cellNum (n + 1)) δ
    · rw [Set.piecewise_eq_of_mem _ _ _ hmem, hV hmem]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hmem]
  · have hexp : ContinuousAt (fun V ↦ (Real.exp (p V) : ℂ)) 1 :=
      Complex.continuous_ofReal.continuousAt.comp (hc.continuousAt hnhds).rexp
    exact hexp.congr ((Set.piecewise_eqOn _ _ _).symm.eventuallyEq_of_mem hnhds)

end StepWorld

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} {S : PC.TubeSetting}

/-- **The flat sum of a run of the Core has a representative continuous at the trivial field**
([WL] `eq:flat-value-ratio`; Supplement `prop:flat-values`, which evaluates this density at
`V_n = 1`).

At the order `0` the density is `e^{-A/g₀²}`. At a positive order every term comes from a term of a
step, whose data contain the `StepWorld` of that step. The hypothesis `hD` says that the spaces of
pairs (Core `def:pair-space`) do not depend on the reference sequence of the step; the source uses
this tacitly. -/
theorem HistoryRun.exists_continuousAt_ae_eq_flatSum (R : S.HistoryRun G)
    (hD : ∀ j (hj : j < S.k), R.Φ.SeqAgree (R.Φ.atStep hj).D₀)
    (hε : ∀ j, 1 ≤ j → j ≤ S.k → 0 < R.Φ.c.ε j) {n : ℕ} (hn : n ≤ S.k)
    (f : ∀ i, ((R.density n hn).density.term i).ComponentForm) :
    ∃ g : GField G (S.cubeSystem.cellNum n) → ℂ,
      (R.density n hn).density.flatSum hn f =ᵐ[haarField G _] g ∧ ContinuousAt g 1 := by
  have := (R.density n hn).finite_index
  refine Density.exists_continuousAt_ae_eq_flatSum _ hn f fun i ↦ ?_
  have hZ := Label.Z_eq_empty_of_eq_top i.2
  cases n with
  | zero =>
    have hinit (ϱ : Density S.cubeSystem G 0) (hϱ : ϱ = Density.initial R.Φ.s.g) (i : ϱ.Index) :
        (ϱ.term i).HasContinuousRepresentativeOn Set.univ := by
      subst hϱ
      exact Density.hasContinuousRepresentativeOn_term_initial _ i _
    obtain ⟨g, -, hg, hc⟩ := (DensityTerm.hasContinuousRepresentativeOn_iff _ hZ ⟨f i.1⟩ _).1
      (hinit _ (R.density_zero hn) i.1)
    exact ⟨g, hg, hc 1 (Set.mem_univ _)⟩
  | succ j =>
    obtain ⟨d, -⟩ := (R.run.isStepOf j hn).isStepTermOf ((R.run.isOperationOf j hn).part i.1).1
    exact d.𝒲.exists_continuousAt_ae_eq_integrand (hε _ (Nat.succ_pos j) hn)
      ((R.isConstructed (j + 1) hn).isStepDensity.withSeq (hD j hn)) i.1 hZ ⟨f i.1⟩

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
