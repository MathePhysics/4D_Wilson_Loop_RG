import CoreLean.WilsonLoop.Core.BlockMeanTransports
import CoreLean.WilsonLoop.Core.StepCoordinateSetting

/-!
# The transports read by the form of a step are means: `lem:group-mean` at the background

In the setting of a step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:step-setting`), the form of the unit lattice `Δ^{(n)}` (`def:unit-form`) is read at the
background pair `(U_{n+1}, J(U_{n+1}))`, "a pair at which the operators exist and the transports
`V^{(n)}(y, x)`, `y ∈ Γ_{n+1}`, are defined".  This file proves the second half of that
condition: the transports of the blocks of the sites of `Γ_{n+1}` of the average
`V^{(n)} = M^n(U_{n+1})` are the means of `lem:group-mean` (`Config.HasBlockMeanTransports`).  It
states the first half, the transports of the averages `M^j(U_{n+1})` read by the operators of the
old sequence (`PairConcrete.Data.HasMeanTransports`), as a named theorem whose proof is open, and
the two together as `UnitFormData.HasMeanTransports`.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.hasBlockMeanTransports_stepBackground_of_le`: the general form:
  under `0 ≤ B_3`, data regular with a constant `ε₁ ≤ a^v_1` and `2 B_3 ε₁ ≤ α`, the transports
  of `V^{(n)}` at the blocks of every set of sites which are first ends of bonds of `𝖼(𝒪)` are
  means.
* `CoreLean.WilsonLoop.DomainSeq.stepBackgroundData_hasBlockMeanTransports`: the Core's form,
  under `1 ≤ B_3` and `2 B_3 a^v_1 ≤ α`, at the blocks of `Γ_{n+1}`.
* `CoreLean.WilsonLoop.DomainSeq.stepBackgroundData_pair_hasMeanTransports` (open): the
  transports read by the operators of the old sequence at the background are means.
* `CoreLean.WilsonLoop.DomainSeq.stepBackgroundData_hasMeanTransports`: `lem:group-mean` at the
  background of a step, the condition `UnitFormData.HasMeanTransports` of `def:unit-form`.

## Implementation notes

* **The proof** is that of `lem:moved-transports`(iii) on the plaquettes of the Core's proof of
  `prop:unit-linearising`(iv): `U_{n+1} ∈ 𝔘(B_3 ε₁)` (`thm:minimiser`(i),
  `axialMinimiser_mem_regularFields`), the plaquettes of `V^{(n)}` with corners in the two blocks
  of a bond `c ∈ 𝖼(𝒪)` are at most `2 B_3 ε₁` (`prop:regular-averages`(ii),
  `DomainSeq.plaqBoundHS_fieldAverage_blockPair`), and the transports of a gauge field with small
  plaquettes on a block are means (`Config.hasBlockMeanTransports_of_plaqBoundHS`).  A site
  `y ∈ Γ_{n+1}` lies in `𝒪 = Ω_{n+1}`, so that every bond from `y` lies in `𝖼(𝒪)`.
* **The hypotheses** are those of `DomainSeq.exists_isNearTrivialWith_stepBackground_of_le` and
  `DomainSeq.exists_isNearTrivialWith_stepBackground` (`Core/StepCoordinateSetting.lean`), for the
  same reasons: `L ≤ M_c` and `B_3 ≥ 1` are facts of the Core's setting which `IsStepSetting` does
  not record, and the statements hold for every transport rule.  The number `α` depends on `L`,
  `G` and `r` only.

## References

* Core, `def:unit-form`, `def:group-mean`, `lem:group-mean`, `lem:moved-transports`(iii),
  `lem:block-holonomies`, `prop:unit-linearising`(iv) (proof), `thm:minimiser`(i),
  `prop:regular-averages`(ii), `def:step-setting`.
-/

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

namespace DomainSeq

open BlockHolonomies

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The transports of the blocks of `V^{(n)}` at the bonds of `𝖼(𝒪)` are means, the general
form** (Core, `lem:moved-transports`(iii) and `lem:group-mean` in the setting of a step, with the
bound on the plaquettes of the proof of `prop:unit-linearising`(iv)): for a connected `G` there is
a number `α > 0`, depending on `L`, `G` and `r` only, such that in the setting of a step with
`L ≤ M_c`, `0 ≤ B_3`, data regular with a constant `ε₁ ≤ a^v_1` and `2 B_3 ε₁ ≤ α`, for every
transport rule and every set `ys` of sites of `T^{(n+1)}` each of which is the first end of a bond
of `𝖼(𝒪)`, the transports of the average `V^{(n)}` of the background at the blocks of `ys` are
the means of `lem:group-mean`. -/
theorem hasBlockMeanTransports_stepBackground_of_le
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ α > (0 : ℝ), ∀ (S : Scales), S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      (D : DomainSeq S e he R) [NeZero R] (𝔱 : TransportRule G S) (n : ℕ) (hn : n + 1 ≤ S.k)
      (V : Data G S) (a₀v a₁v B₃ ε₁ : ℝ) (Mc : ℕ),
      D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁ → S.L ≤ Mc → 0 ≤ B₃ → ε₁ ≤ a₁v →
      2 * B₃ * ε₁ ≤ α →
      ∀ ys : Finset (Site (S.cellNum (n + 1))),
        (∀ y ∈ ys, ∃ μ, (μ, y) ∈ (D.stepCoordinateSets n hn).coarse) →
        (D.stepBackgroundData hr hG 𝔱 a₀v a₁v n hn V).config.HasBlockMeanTransports S.L ys := by
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  by_cases hL : 0 < L
  swap
  · exact ⟨1, one_pos, fun S hS ↦ absurd (hS ▸ S.L_pos) hL⟩
  have hc₂ := regAvgSmallConst_pos G hr.pos hL
  refine ⟨min (2 * regAvgSmallConst G r L) (4096 * Real.sqrt N * (L : ℝ) ^ 2)⁻¹,
    lt_min (by positivity) (by positivity),
    fun S hS e he R D _ 𝔱 n hn V a₀v a₁v B₃ ε₁ Mc hset hLMc hB₃ hε₁ hα ys hys ↦ ?_⟩
  subst hS
  have hα₀ : 0 ≤ B₃ * ε₁ := mul_nonneg hB₃ hset.nonneg
  have hα₀c : B₃ * ε₁ ≤ regAvgSmallConst G r S.L := by
    linarith [min_le_left (2 * regAvgSmallConst G r S.L) (4096 * Real.sqrt N * (S.L : ℝ) ^ 2)⁻¹]
  have hRM : 2 * S.L ≤ R * S.L ^ e := by
    have := hLMc.trans hset.blockSize_le
    nlinarith [hset.twentySeven_le_R]
  -- the background is regular: `U_{n+1} ∈ 𝔘(B₃ ε₁)` (`thm:minimiser`(i))
  have hU := axialMinimiser_mem_regularFields (𝔱 := 𝔱) G.isClosed_mats hconn hRM
    D.containsLayerBlocks_univ D.containsΩOneBonds_univ hset.minimalOrbit hset.nonneg hε₁
    hset.isRegularData
  rw [stepBackgroundData, config_stepData_stepBackground]
  refine Config.hasBlockMeanTransports_of_plaqBoundHS (GField.isGField_toConfig _).gauge S.odd_L
    (α := 2 * (B₃ * ε₁)) (fun y hy ↦ ?_) ?_
  · -- the plaquettes of `V^{(n)}` in the two blocks of a bond from `y` are at most `2 B₃ ε₁`
    obtain ⟨μ, hc⟩ := hys y hy
    exact (D.plaqBoundHS_fieldAverage_blockPair hr hRM hn hα₀ hα₀c
      (fun x ν ρ hx ↦ plaqDev_extend_le_of_mem_regularFields S D hG hα₀ hU V.background
        (by omega) (Finset.subset_inter (Finset.subset_univ _) hx)) hc).mono
      (fun z hz ↦ blockPair_of_mem_regB S.odd_L (S.two_mul_L_add_two_le hn) (Or.inl hz)) le_rfl
  · have hpos : 0 < 4096 * Real.sqrt N * (S.L : ℝ) ^ 2 := by
      have : (0 : ℝ) < S.L := by exact_mod_cast hL
      positivity
    have h2 : 2 * (B₃ * ε₁) ≤ (4096 * Real.sqrt N * (S.L : ℝ) ^ 2)⁻¹ := by
      linarith [min_le_right (2 * regAvgSmallConst G r S.L) (4096 * Real.sqrt N * (S.L : ℝ) ^ 2)⁻¹]
    calc 4096 * Real.sqrt N * (S.L : ℝ) ^ 2 * (2 * (B₃ * ε₁))
        ≤ 4096 * Real.sqrt N * (S.L : ℝ) ^ 2 * (4096 * Real.sqrt N * (S.L : ℝ) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left h2 hpos.le
      _ = 1 := mul_inv_cancel₀ hpos.ne'

/-- **The transports of the blocks of `Γ_{n+1}` at the background of a step are means** (Core,
`def:unit-form`: "the transports `V^{(n)}(y, x)`, `y ∈ Γ_{n+1}`, [...] are defined";
`lem:moved-transports`(iii), `lem:group-mean`): for a connected `G` there is a number `α > 0`,
depending on `L`, `G` and `r` only, such that in the setting of a step with `L ≤ M_c`, `1 ≤ B_3`
and `2 B_3 a^v_1 ≤ α`, for every transport rule, the transports of the average `V^{(n)}` of the
background at the blocks of the sites of `𝐆^{(2)}`, the layer `Γ_{n+1}`, are the means of
`lem:group-mean`: the second half of `UnitFormData.HasMeanTransports`.

This is the case `ε₁ ≤ a^v_1` (from `4 B_3 ε₁ ≤ a^v_1`, `IsStepSetting.four_mul_le`, and
`1 ≤ B_3`) of `hasBlockMeanTransports_stepBackground_of_le`, for `ys = Γ_{n+1}`: a site of
`Γ_{n+1}` lies in `𝒪 = Ω_{n+1}`, so that its bonds lie in `𝖼(𝒪)`. -/
theorem stepBackgroundData_hasBlockMeanTransports
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ α > (0 : ℝ), ∀ (S : Scales), S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      (D : DomainSeq S e he R) [NeZero R] (𝔱 : TransportRule G S) (n : ℕ) (hn : n + 1 ≤ S.k)
      (V : Data G S) (a₀v a₁v B₃ ε₁ : ℝ) (Mc : ℕ),
      D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁ → S.L ≤ Mc → 1 ≤ B₃ → 2 * B₃ * a₁v ≤ α →
      (D.stepBackgroundData hr hG 𝔱 a₀v a₁v n hn V).config.HasBlockMeanTransports S.L
        (D.stepBackgroundData hr hG 𝔱 a₀v a₁v n hn V).gaugeSites := by
  obtain ⟨α, hα, h⟩ := hasBlockMeanTransports_stepBackground_of_le hconn hr hG L
  refine ⟨α, hα, fun S hS e he R D _ 𝔱 n hn V a₀v a₁v B₃ ε₁ Mc hset hLMc hB₃ hαB ↦ ?_⟩
  have hε₁ : ε₁ ≤ a₁v := by nlinarith [hset.four_mul_le, hset.nonneg]
  refine h S hS D 𝔱 n hn V a₀v a₁v B₃ ε₁ Mc hset hLMc (by linarith) hε₁ (by nlinarith) _
    fun y hy ↦ ⟨0, ?_⟩
  rw [coarse_stepCoordinateSets, Scales.mem_bondsMeeting]
  exact Or.inl (Finset.mem_sdiff.1 (D.mem_layer.1 hy)).1

/-- **The transports read by the operators of the old sequence at the background of a step are
means** (Core, `def:unit-form`: "a pair at which the operators `G_1` and `H_1` [...] of the old
sequence exist"; `lem:moved-transports`(iii), `lem:group-mean`, with `prop:regular-averages`(ii)
at every scale `j ≤ n`): for a connected `G` there is a number `α > 0`, depending on `L`, `G` and
`r` only, such that in the setting of a step with `L ≤ M_c`, `1 ≤ B_3` and `2 B_3 a^v_1 ≤ α`, for
every transport rule, the transports of the averages `M^j(U_{n+1})` which the operators `Q`, `Q^*`,
`𝖢^{(2)}`, `Q'`, `Q'^*` of the pair read are the means of `lem:group-mean`
(`PairConcrete.Data.HasMeanTransports`): the first half of `UnitFormData.HasMeanTransports`.

The proof is open.  Its route, and the infrastructure it needs:

* **Scales.**  The old sequence `D.oldSeqDom n` is upstream's truncation after the order `n`, so
  that its domains `Ω_j`, `j > n`, are empty and only the layers `Γ_j`, `j ≤ n`, carry bonds and
  points; its domains `Ω_j`, `j ≤ n`, are `D.Ω j` (a bridge between `Lattices.SeqDom.truncate`,
  `SequenceIndex.LBond`/`BPt`/`crd` and the cells of `Scales` is needed).
* **Plaquettes.**  `U_{n+1} ∈ 𝔘(B_3 ε₁)` (`axialMinimiser_mem_regularFields`) bounds the fine
  plaquettes with corners in `Ω_j` by `B_3 ε₁ (a₀/a_j)²`; read in upstream's form this is
  `PlaqBoundHS V (Ω_j) (ε (a₀/a_j)²)` on `SequenceAverages.N0`.
* **The cones.**  The cone of a bond `c` of `Γ_j`, `j ≥ 1`, lies in upstream's `rowBox c`, which
  lies in `Ω_{j-1}` (`rowBox_mem_prev`, `4L ≤ RM`), equivalently in the cells
  `S.bondCells` of `c` (`DomainSeq.bondCells_subset_Ω_pred_of_mem_bondsMeeting`).
* **Two equivalent ways to conclude.**  (a) Our averages: `M^l(U) = Mpow (InBall r) logU U l`
  (`toConfig_fieldAverage_cast`), whose plaquettes on the cone are at most `2 B_3 ε₁`
  (`plaqDev_fieldAverage_le_of_le_pow`); then `GoodAt` by `RelativeAverage.goodAt_of_plaqBoundHS`,
  `LoopsGood` by `lem:block-holonomies`(ii), (i), and the site condition from `GoodAt`, by
  induction along the recursion of `MeanTransportsConeBond`/`MeanTransportsConeSite`; this needs
  the cone recursion (`up`, `BoxBond`) placed in the cells of `Scales`.  (b) Upstream's chain for
  the averages `(True, LogM)`: gauge logarithms on `rowBox c` from the plaquettes
  (`rowBox_gauge_logs_on_box`), `SFCov.QGood1` from them
  (`Qseq_analyticAt_and_good_of_box_logs_uniform`), `SFCov.QGood` (`QGood_of_boxes`), then
  `meanTransportsConeBond_logM_iff`, `meanTransportsConeSite_logM_iff` and the agreement of
  `Mpow (InBall r) logU` with `Mpow True LogM` on the cones (`Mpow_local` with the loops in the
  ball there, `lem:average-domain`(i)). -/
theorem stepBackgroundData_pair_hasMeanTransports
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ α > (0 : ℝ), ∀ (S : Scales), S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      (D : DomainSeq S e he R) [NeZero R] (𝔱 : TransportRule G S) (n : ℕ) (hn : n + 1 ≤ S.k)
      (V : Data G S) (a₀v a₁v B₃ ε₁ : ℝ) (Mc : ℕ),
      D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁ → S.L ≤ Mc → 1 ≤ B₃ → 2 * B₃ * a₁v ≤ α →
      (D.stepBackgroundData hr hG 𝔱 a₀v a₁v n hn V).pair.HasMeanTransports := by
  sorry

/-- **`lem:group-mean` at the background of a step** (Core, `def:unit-form`: the background
`(U_{n+1}, J(U_{n+1}))` is "a pair at which the operators exist and the transports are defined";
`lem:moved-transports`(iii), `lem:group-mean`): for a connected `G` there is a number `α > 0`,
depending on `L`, `G` and `r` only, such that in the setting of a step with `L ≤ M_c`, `1 ≤ B_3`
and `2 B_3 a^v_1 ≤ α`, for every transport rule, all the transports which the form of the unit
lattice reads at the background are the means of `lem:group-mean`
(`UnitFormData.HasMeanTransports`): those read by the operators of the old sequence
(`stepBackgroundData_pair_hasMeanTransports`, open) and those of `V^{(n)}` at the blocks of
`Γ_{n+1}` (`stepBackgroundData_hasBlockMeanTransports`). -/
theorem stepBackgroundData_hasMeanTransports
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ α > (0 : ℝ), ∀ (S : Scales), S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      (D : DomainSeq S e he R) [NeZero R] (𝔱 : TransportRule G S) (n : ℕ) (hn : n + 1 ≤ S.k)
      (V : Data G S) (a₀v a₁v B₃ ε₁ : ℝ) (Mc : ℕ),
      D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁ → S.L ≤ Mc → 1 ≤ B₃ → 2 * B₃ * a₁v ≤ α →
      (D.stepBackgroundData hr hG 𝔱 a₀v a₁v n hn V).HasMeanTransports := by
  obtain ⟨α₁, hα₁, h₁⟩ := stepBackgroundData_pair_hasMeanTransports hconn hr hG L
  obtain ⟨α₂, hα₂, h₂⟩ := stepBackgroundData_hasBlockMeanTransports hconn hr hG L
  refine ⟨min α₁ α₂, lt_min hα₁ hα₂,
    fun S hS e he R D _ 𝔱 n hn V a₀v a₁v B₃ ε₁ Mc hset hLMc hB₃ hα ↦ ⟨?_, ?_⟩⟩
  · exact h₁ S hS D 𝔱 n hn V a₀v a₁v B₃ ε₁ Mc hset hLMc hB₃ (hα.trans (min_le_left _ _))
  · exact h₂ S hS D 𝔱 n hn V a₀v a₁v B₃ ε₁ Mc hset hLMc hB₃ (hα.trans (min_le_right _ _))

end DomainSeq

end WilsonLoop

end CoreLean
