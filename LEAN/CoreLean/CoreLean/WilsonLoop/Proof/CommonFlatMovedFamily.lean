module

public import CoreLean.WilsonLoop.Proof.InductiveStepData
public import CoreLean.WilsonLoop.Proof.MovedFamilyDomains
import CoreLean.WilsonLoop.Proof.CommonFlatTerm

/-!
# Moved insertions on a common flat term — [WL] `lem:word-expansion`

## Main statements

* `ChainRunSetting.eventually_commonFlat_movedPairsMemDomains` chooses one flat term at order
  `k ≥ 1` before the data of the inductive step and the field of order `k + 1`. At the
  new background it gives domain membership and pointwise bounds for the insertions of
  the old form on that term, including a bound on the product of their norms.
* `IsFullyDressed.movedPairsMemDomains_and_prod_le_zero` treats the step from order zero,
  when the word consists entirely of transports.

## Implementation notes

The old forms of `InductiveStepData` live on the history density of the run. This is
`ChainRunSetting.density`, so the index from `lem:background-averages` applies directly
to the old forms.

## References

* [WL] `thm:inductive-step`, `lem:background-averages`, `def:dressed-loop`(iii),
  `eq:production-space`, `lem:word-expansion`, `eq:parameter-expansion`, `eq:group-product`.
-/

public section

open Filter

open scoped Topology Matrix.Norms.L2Operator TensorProduct

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

namespace FullDressedLoopForm.IsFullyDressed

/-- At order zero every family of insertions is empty, since a group would have a
production index in `Fin 0` ([WL] remark after `def:dressed-loop`, `lem:word-expansion`).
The domain and size conclusions therefore hold for every move at every centre. -/
theorem movedPairsMemDomains_and_prod_le_zero
    {C : CubeSystem} {t : CoreTerm C G 0} {κ : Type*} [DecidableEq κ] [Fintype κ]
    {γ : κ → List (Bond C.size)} {d : κ → ℕ} {π : ∀ i, UnitaryRep G (d i)}
    {Λ : ℝ} {c : DressedLoopConstants Λ} {bs : ℕ → DressedLoopBounds} {a : ℂ}
    {hG : G.LieInput} {F : FullDressedLoopForm t γ (d := d)}
    (hF : F.IsFullyDressed π c bs a hG) {𝔅 : Finset (TermGroup C γ t.label.ord_le)}
    (h𝔅 : ∀ W ∈ 𝔅, W ∈ F.groups) {m : ℕ} [NeZero m] {ι : Type*} [Fintype ι]
    (H : LocalisationField G C.size m ι) (η : ℂ) (U : GField G C.size) (B : Form1 N m) (R : ℝ) :
    (hF.isDressed.insertionFamily h𝔅).MovedPairsMemDomains H a hG η U B R ∧
    (∀ s ∈ Metric.ball 0 R, ∀ W ∈ 𝔅,
      ‖F.insertion W (H.movedPair a hG η U B (W.2.dependenceSet (8 * C.M)) s) 0‖ₑ ≤ F.madeSize W) ∧
    ∀ s ∈ Metric.ball 0 R,
      (∏ W ∈ 𝔅, ‖F.insertion W (H.movedPair a hG η U B
        (W.2.dependenceSet (8 * C.M)) s) 0‖ₑ) ≤ ∏ W ∈ 𝔅, F.madeSize W :=
  hF.movedPairsMemDomains_and_prod_le h𝔅 (fun W ↦ Fin.elim0 W.1) (fun W ↦ Fin.elim0 W.1)

end FullDressedLoopForm.IsFullyDressed

namespace ParameterConstants.ChainRunSetting

variable {L : ℕ} [NeZero L] [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- **The insertions of the old form at the new background** ([WL] `lem:word-expansion`,
`eq:parameter-expansion`). For small coupling and `1 ≤ k < Z.k`, one flat term of order `k`
serves every choice of step data and every supported flat field of order `k + 1`.
The index `i` selects this common flat term by its backgrounds, with no claim that
`D.newTerm` was formed from it.
For `‖s‖ < R` the moved pairs over the successor background lie in the domains of
the covariant insertion family at outer variables zero. Each insertion norm is at
most its recorded size, and the product of the norms is at most the product of the sizes.

Membership in the production neighbourhoods is assumed here (expected from
`eq:expansion-condition` and `eq:localised-h-size`). The real configuration needed for
`eq:production-space` follows from `lem:background-averages` on this common flat term. -/
theorem eventually_commonFlat_movedPairsMemDomains.{u}
    (C : PreCouplingConstants L) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ (hg : C.IsSmallCoupling g)
      (Z : (C.toParameterConstants g hg).ChainRunSetting G P eMc O Hc)
      (k : ℕ) (hk : k + 1 ≤ Z.k), 1 ≤ k →
      ∃ i : (Z.density k (Nat.le_of_succ_le hk)).Index,
        ((Z.density k (Nat.le_of_succ_le hk)).term i).label.NoLargeFields ∧
        ∀ {Λstar : ℝ} {γs : StoppingCouplingBound} {c : DressedRunConstants Λstar C.A₁ C.p₀}
          {q : ℕ} {E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G}
          (D : Z.InductiveStepData Λstar γs c q E k hk) (z : Z.TermField),
          z.n = k + 1 → z.term.label.NoLargeFields →
          ∀ {m : ℕ} [NeZero m] {ι : Type u} [Fintype ι]
            (𝔅 : Finset (TermGroup Z.setting.cubeSystem (Z.setting.loopPath D.isLevel.le E)
              (Nat.le_of_succ_le hk))) (h𝔅 : ∀ W ∈ 𝔅, W ∈ (D.oldForm i).groups)
            (H : LocalisationField G Z.scales.size m ι) (η : ℂ) (B : Form1 N m) (R : ℝ),
            H.MapsToProductionNbhds 𝔅 c.toDressedLoopConstants (Z.setting.runBounds c Z.run.x E)
              (Z.scales.spacing 0) D.lieInput η (z.term.backgroundField z.y) B R →
            ((D.isEnsembleFullyDressedAt_oldForm i).isFullyDressed.isDressed.insertionFamily
              h𝔅).MovedPairsMemDomains H (Z.scales.spacing 0) D.lieInput η
                (z.term.backgroundField z.y) B R ∧
            (∀ s ∈ Metric.ball 0 R, ∀ W ∈ 𝔅,
              ‖(D.oldForm i).insertion W (H.movedPair (Z.scales.spacing 0) D.lieInput η
                (z.term.backgroundField z.y) B (W.2.dependenceSet (8 * Z.setting.cubeSystem.M)) s)
                0‖ₑ ≤ (D.oldForm i).madeSize W) ∧
            ∀ s ∈ Metric.ball 0 R,
              (∏ W ∈ 𝔅, ‖(D.oldForm i).insertion W (H.movedPair (Z.scales.spacing 0)
                D.lieInput η (z.term.backgroundField z.y) B
                (W.2.dependenceSet (8 * Z.setting.cubeSystem.M)) s) 0‖ₑ) ≤
                ∏ W ∈ 𝔅, (D.oldForm i).madeSize W := by
  filter_upwards [C.eventually_exists_common_flat_term.{0} P eMc O Hc] with g h hg Z k hk h1
  obtain ⟨i, hi, hreal⟩ := h hg Z k hk h1
  refine ⟨i, hi, ?_⟩
  intro Λstar γs c q E D z hn hz m _ ι _ 𝔅 h𝔅 H η B R hmove
  have hF := (D.isEnsembleFullyDressedAt_oldForm i).isFullyDressed
  have hU := (hreal z hn hz).2 _ _ _ _ D.lieInput _ (D.oldForm i) hF
  exact hF.movedPairsMemDomains_and_prod_le_of_noLargeFields hi h𝔅 hU hmove

end ParameterConstants.ChainRunSetting

end CoreLean.WilsonLoop
