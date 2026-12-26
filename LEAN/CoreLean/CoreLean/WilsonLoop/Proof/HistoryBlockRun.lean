module

public import CoreLean.WilsonLoop.Core.ChainMembers
public import CoreLean.WilsonLoop.Core.HistoryBlockLayers
public import CoreLean.WilsonLoop.Core.TwoMinimisersComparison
public import CoreLean.WilsonLoop.Proof.HistoryRegularRun

/-!
# The plaquettes of the background after an operation, along the runs — `prop:history-regular`(ii)

The Core's proof of `prop:history-regular`(ii), "an operation of an order `n`: the background",
bounds the background after an operation in the layers `h(n) ≤ l ≤ n` by `thm:minimiser`(i) and in
the layers `l < h(n)` by `lem:join-plaquettes`.  This file states the two bounds along the runs of
the tubes (`HistoryNumbers.OperationLayerBound`, `HistoryNumbers.BlockLayerIncrement`), with the
numbers of the Core, and the monotonicity of `ε̄` (`lem:cascade-factor`(i)) which the bound at the
start of a block of operations reads.

## Main statements

* `AdmissibleConstants.cascadeBackgroundThreshold_le_cascadeBackgroundThreshold`: `ε̄` increases
  with the reference coupling (`lem:cascade-factor`(i)).
* `ParameterConstants.TubeSetting.IsHistoryRegularNumbers.cascadeBackgroundThreshold_le`:
  `ε̄_j ≤ ε̄_n` for `j ≤ n` along a run.
* `MinimiserConstants.eventually_operationLayerBound`: `A_l(U) ≤ B₃ δ̄_n` after an operation of the
  order `n` (`thm:minimiser`(i); `sorry`: statement only).
* `MinimiserConstants.eventually_exists_blockLayerIncrement`: the increment of the layers
  `l < h(n)` (`lem:join-plaquettes`; `sorry`: statement only).

## References

* Core, `prop:history-regular`(ii) and its proof, `lem:join-plaquettes`, `eq:join-smallness`,
  `eq:join-room`, `thm:minimiser`(i), `lem:cascade-factor`, `lem:two-minimisers`.
-/

@[expose] public section

open scoped ENNReal Topology

namespace CoreLean

namespace WilsonLoop

/-! ### The monotonicity of `ε̄` -/

namespace AdmissibleConstants

variable (a : AdmissibleConstants) {L : ℕ} {ĝ : ℕ → ℝ} {i l : ℕ}

/-- **`ε̄` increases with the reference coupling** (Core `lem:cascade-factor`(i), `e_i ≤ e_l` for
the family `ε̄`): for `0 < ĝ_i ≤ ĝ_l < 1` with `ĝ_l ≤ e^{-(p₀ + r_F + 1)}`, `ε̄_i ≤ ε̄_l`, as
`ε̄ = c ĝ (log ĝ⁻²)^{p₀ + r_F + 1}` (`cascadeBackgroundThreshold_eq_couplingThreshold`); the
family `δ̄` has `cascadeThreshold_le_cascadeThreshold`. -/
theorem cascadeBackgroundThreshold_le_cascadeBackgroundThreshold (hL : 1 ≤ L) (hg : 0 < ĝ i)
    (hil : ĝ i ≤ ĝ l) (hg1 : ĝ l < 1)
    (hγ : ĝ l ≤ Real.exp (-(a.p₀ + a.cascadeExponent L + 1))) :
    a.cascadeBackgroundThreshold L ĝ i ≤ a.cascadeBackgroundThreshold L ĝ l := by
  rw [cascadeBackgroundThreshold_eq_couplingThreshold hg (hil.trans_lt hg1),
    cascadeBackgroundThreshold_eq_couplingThreshold (hg.trans_le hil) hg1]
  exact couplingThreshold_le_couplingThreshold
    (mul_nonneg (zero_le_one.trans (a.one_le_cascadeCoeff hL)) a.A₀_pos.le) hg hil hg1 hγ

end AdmissibleConstants

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} {S : PC.TubeSetting} {𝔇 : RunData S.cubeSystem G}
  {Hc : HistoryRegularConstants}

/-- **`ε̄_j ≤ ε̄_n` for `j ≤ n` along the run** (Core `lem:cascade-factor`(i), for the family
`ε̄`): the reference couplings increase (`ref_le_ref`) and are at most
`γ ≤ e^{-(p₀ + r_F + 1)}`. -/
theorem IsHistoryRegularNumbers.cascadeBackgroundThreshold_le (h : S.IsHistoryRegularNumbers 𝔇 Hc)
    {j n : ℕ} (hjn : j ≤ n) :
    PC.admissibleConstants.cascadeBackgroundThreshold L S.ref j ≤
      PC.admissibleConstants.cascadeBackgroundThreshold L S.ref n := by
  refine AdmissibleConstants.cascadeBackgroundThreshold_le_cascadeBackgroundThreshold _
    PC.odd_L.pos (S.ref_pos j) (ref_le_ref hjn) (S.ref_lt_one n)
    ((S.tube.ref_le_gamma _).trans (h.γ_le.trans ?_))
  have hp : PC.admissibleConstants.p₀ = PC.p₀ := rfl
  rw [hp]

end ParameterConstants.TubeSetting

/-! ### The two bounds along the runs -/

/-- **The background after an operation, along the runs** (Core, the proof of
`prop:history-regular`(ii), "an operation of an order `n`: the background", with
`thm:minimiser`(i) and the part (i)): for a compact group, the numbers `K` of `thm:minimiser`
beyond some thresholds, every block size `M_c = L^{eMc}` and every numbers `O` of `lem:old-tests`,
for all small `c_h > 0`, every `C₃₄`, `C₃₅` and every numbers of the part (i) of the proposition
(`IsHistoryRegularConstants`), along the runs which satisfy the hypotheses of the proposition the
background after an operation of the order `n` has `A_l(U) ≤ B₃ δ̄_n` in every layer
(`HistoryNumbers.OperationLayerBound`).

`sorry`: statement only.  The Core's proof: the new data have a history, and are regular in the
layers with the constants `δ̄_l ≤ δ̄_n` (the part (i), `lem:cascade-factor`(i)), with
`δ̄_n ≤ ε̄_n ≤ c_h` (`eq:join-room`); for `c_h` small `thm:minimiser`(i) applies on the support `W⁺`
of the new label, and the background, its minimal configuration in the axial gauge, lies in
`𝔘_{W⁺}(B₃ δ̄_n)`: `|U(∂p) - 1| ≤ B₃ δ̄_n (a₀/a_i)²` at the plaquettes in `Ω_i`. -/
theorem MinimiserConstants.eventually_operationLayerBound {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) {L : ℕ} :
    ∀ᶠ K in orbitRegime L hr hG, ∀ eMc O, K.IsOldTestsConstants hr hG eMc O →
      ∀ᶠ ch in 𝓝[>] 0, ∀ (hch : 0 < ch) (C₃₄ C₃₅ : ℝ) (Hr : HistoryRegularConstants),
        K.IsHistoryRegularConstants eMc O Hr →
          K.ForallRuns eMc O fun S 𝔇 ↦ S.IsHistoryPlaquetteNumbers 𝔇
            { Hr with ch := ch, C₃₄ := C₃₄, C₃₅ := C₃₅, ch_pos := hch } →
              𝔇.c.historyNumbers.OperationLayerBound fun n ↦ K.B₃ * 𝔇.δ n := by
  -- the sequence of the new label of an operation is a sequence of domains: it is the new
  -- sequence of the chain (lem:chain-sequences(i))
  have _ := @Label.AreSmallOld.rLabel_toDomainSeq_eq_chainNewSeq
  -- the new background of a treated term is the member `U_n` of the chain
  -- (def:chain-members(iii)), whose regularity prop:chain-regular gives
  have _ := @Label.RChoice.chainNewMember
  sorry

/-- **The increment of the lower layers at an operation, along the runs** (Core, the proof of
`prop:history-regular`(ii), "an operation of an order `n`: the background", with
`lem:join-plaquettes`): for a compact connected group and `L ≥ 28`, the numbers `K` of
`thm:minimiser` beyond some thresholds have a rate `δ₂ > 0` (that of `thm:background-field`) such
that for every block size `M_c = L^{eMc}` which is large in terms of `K` and every numbers `O` of
`lem:old-tests` there is `C₃₅ ≥ 0` such that for every `C₃₄ ≥ 0`, all small `c_h > 0` and every
numbers of the part (i) of the proposition (`IsHistoryRegularConstants`), along the runs which
satisfy the hypotheses of the proposition an operation of the order `n` adds to the plaquettes of
the layers `j < h(n)`, over a bound `a_n = K_b ε̄_n` at the start of its block of operations, at
most

`θ_n(j) = C₃₅ (K_b + B₃) e^{-¼ δ₂ M R_n} L^{-16 max {n-j-2, 0}} ε̄_n`

(`HistoryNumbers.BlockLayerIncrement`), with `K_b = 3 B₃ + 5 C₃₄ + 5`.

`sorry`: statement only.  The Core's proof: `C₃₅ = 2 C_p C_c C_s`, with the numbers `Q` of
`lem:two-minimisers` (`eventually_exists_twoMinimisersComparison`, whose rate `δ₂` is fixed before
`M_c`), and `c_h` so small that `eq:join-smallness` holds with `α = K_b ε̄_n`,
`σ = (K_b + B₃) ε̄_n` and `ε' = δ̄_n ≤ ε̄_n ≤ c_h`, and `K_b c_h ≤ c_p`.  `lem:join-plaquettes`
applies, in its particular case, to the sequence of the label at the start of the block of
operations and to that of the new label, with `i₀ = n`, `D = M R_n ≥ L² M_c` (`M ≥ L² M_c`,
`DensityConstants.eMc_add_two_le`), the union `𝒵` of the regions of the operations of the block
and `𝖸` the closure of the complement of `𝒵^{∼-1}`: the plaquettes of the layers `j < h(n) ≤ n - 1`
have their corners off `𝒵`, which lies in the layer `n` of the new label.  On the union of the
regions of a block see the note in `MinimiserConstants.eventually_exists_isHistoryBlockIncrement`
(ledger #3442, tentative). -/
theorem MinimiserConstants.eventually_exists_blockLayerIncrement [ConnectedSpace G.carrier]
    {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL : 28 ≤ L) :
    ∀ᶠ K in orbitRegime L hr hG, ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∀ᶠ eMc in Filter.atTop,
      ∀ O, K.IsOldTestsConstants hr hG eMc O → ∃ C₃₅ : ℝ, 0 ≤ C₃₅ ∧ ∀ C₃₄ : ℝ, 0 ≤ C₃₄ →
        ∀ᶠ ch in 𝓝[>] 0, ∀ (hch : 0 < ch) (Hr : HistoryRegularConstants),
          K.IsHistoryRegularConstants eMc O Hr →
            K.ForallRuns eMc O fun {PC} S 𝔇 ↦ S.IsHistoryPlaquetteNumbers 𝔇
              { Hr with ch := ch, C₃₄ := C₃₄, C₃₅ := C₃₅, ch_pos := hch } →
                𝔇.c.historyNumbers.BlockLayerIncrement
                  (fun n ↦ (3 * K.B₃ + 5 * C₃₄ + 5) *
                    PC.admissibleConstants.cascadeBackgroundThreshold L S.ref n)
                  (fun n j ↦ C₃₅ * (3 * K.B₃ + 5 * C₃₄ + 5 + K.B₃) *
                    Real.exp (-(δ₂ * S.cubeSystem.M * S.cubeSystem.R n) / 4) *
                    oldLayerDecay L n j *
                    PC.admissibleConstants.cascadeBackgroundThreshold L S.ref n) := by
  -- the sequence of the new label of an operation is a sequence of domains (lem:chain-sequences(i))
  have _ := @Label.AreSmallOld.rLabel_toDomainSeq_eq_chainNewSeq
  -- lem:join-plaquettes rests on lem:two-minimisers(ii) (the maintainers' area)
  have _ := @MinimiserConstants.eventually_exists_twoMinimisersComparison
  sorry

end WilsonLoop

end CoreLean
