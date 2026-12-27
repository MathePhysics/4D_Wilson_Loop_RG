module

public import CoreLean.WilsonLoop.Core.ChainMembers
public import CoreLean.WilsonLoop.Core.HistoryBackgroundLayers
public import CoreLean.WilsonLoop.Core.JoinPlaquettes
public import CoreLean.WilsonLoop.Core.JoinSequenceData
public import CoreLean.WilsonLoop.Core.JoinSequenceSupport
public import CoreLean.WilsonLoop.Core.OperationPlaquetteLayers
public import CoreLean.WilsonLoop.Core.TwoMinimisersComparison
public import CoreLean.WilsonLoop.Proof.HistoryRegularRun

/-!
# The plaquettes of the background after an operation, along the runs — `prop:history-regular`(ii)

The Core's proof of `prop:history-regular`(ii), "an operation of an order `n`: the background",
bounds the background after an operation in the layers `h(n) ≤ l ≤ n` by `thm:minimiser`(i) and in
the layers `l < h(n)` by `lem:join-plaquettes`.  This file states the two bounds along the runs of
the tubes (`HistoryNumbers.OperationLayerBound`, `HistoryNumbers.BlockLayerIncrement`), with the
numbers of the Core, and the bound `ε̄_j ≤ ε̄_n` along a run (`lem:cascade-factor`(i),
`AdmissibleConstants.cascadeBackgroundThreshold_le_cascadeBackgroundThreshold`) which the bound at
the start of a block of operations reads.

## Main statements

* `ParameterConstants.TubeSetting.IsHistoryRegularNumbers.cascadeBackgroundThreshold_le`:
  `ε̄_j ≤ ε̄_n` for `j ≤ n` along a run; `IsHistoryPlaquetteNumbers.δ_le_ch`: `δ̄_n ≤ ε̄_n ≤ c_h`;
  `IsRunData.δ_pos`: `δ̄_n > 0`.
* `MinimiserConstants.eventually_operationLayerBound`: `A_l(U) ≤ B₃ δ̄_n` after an operation of the
  order `n` (`thm:minimiser`(i)).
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
  refine AdmissibleConstants.cascadeBackgroundThreshold_le_cascadeBackgroundThreshold
    PC.odd_L.pos (S.ref_pos j) (ref_le_ref hjn) (S.ref_lt_one n)
    ((S.tube.ref_le_gamma _).trans (h.γ_le.trans ?_))
  rw [ParameterConstants.admissibleConstants_p₀]

/-- **`δ̄_n ≤ ε̄_n ≤ c_h` along a tube** (Core, the proof of `prop:history-regular`:
`lem:cascade-factor`(i) and the first condition of `eq:join-room`). -/
theorem IsHistoryPlaquetteNumbers.δ_le_ch {Hc : HistoryPlaquetteConstants} (hR : S.IsRunData 𝔇)
    (hn : S.IsHistoryPlaquetteNumbers 𝔇 Hc) {n : ℕ} (hk : n ≤ S.k) : 𝔇.δ n ≤ Hc.ch := by
  rw [hR.δ_eq]
  exact (AdmissibleConstants.cascadeThreshold_le_cascadeBackgroundThreshold PC.odd_L.pos
    (S.ref_pos n) (one_le_two.trans (S.two_le_log_ref n))).trans (hn.join_room_one n hk)

/-- `δ̄_n > 0` along a tube. -/
theorem IsRunData.δ_pos (hR : S.IsRunData 𝔇) (n : ℕ) : 0 < 𝔇.δ n := by
  rw [hR.δ_eq]
  exact AdmissibleConstants.cascadeThreshold_pos PC.odd_L.pos (S.ref_pos n) (S.ref_lt_one n)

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

The Core's proof, as here: the new data have a history, and are regular in the layers with the
constants `δ̄_l ≤ δ̄_n` (the part (i), `lem:cascade-factor`(i)), with `δ̄_n ≤ ε̄_n ≤ c_h`
(`eq:join-room`); for `c_h ≤ a^v_1` `thm:minimiser`(i) applies on the support `W⁺` of the new
label, and the background, its minimal configuration in the axial gauge, lies in
`𝔘_{W⁺}(B₃ δ̄_n)`: `|U(∂p) - 1| ≤ B₃ δ̄_n (a₀/a_i)²` at the plaquettes in `Ω_i`
(`HistoryNumbers.HistoryRegular.operationLayerBound`).  The Core first notes that the sequence of
the new label is a sequence of domains with the separation `27` (`lem:chain-sequences`(i)); here
every label carries its sequence (`Label.toDomainSeq`), the operation forming a label
(`Label.rLabel`). -/
theorem MinimiserConstants.eventually_operationLayerBound {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) {L : ℕ} :
    ∀ᶠ K in orbitRegime L hr hG, ∀ eMc O, K.IsOldTestsConstants hr hG eMc O →
      ∀ᶠ ch in 𝓝[>] 0, ∀ (hch : 0 < ch) (C₃₄ C₃₅ : ℝ) (Hr : HistoryRegularConstants),
        K.IsHistoryRegularConstants eMc O Hr →
          K.ForallRuns eMc O fun S 𝔇 ↦ S.IsHistoryPlaquetteNumbers 𝔇
            { Hr with ch := ch, C₃₄ := C₃₄, C₃₅ := C₃₅, ch_pos := hch } →
              𝔇.c.historyNumbers.OperationLayerBound fun n ↦ K.B₃ * 𝔇.δ n := by
  filter_upwards [eventually_isMinimalOrbit] with K hK eMc O _
  -- `c_h ≤ a^v_1`, so that `δ̄_n ≤ ε̄_n ≤ c_h` is in the range of `thm:minimiser`(i)
  filter_upwards [nhdsWithin_le_nhds (eventually_le_nhds K.a₁v_pos)] with ch hcha hch C₃₄ C₃₅ Hr
    hHr
  intro PC S 𝔇 hK' he hO hR hn
  subst he hO
  -- with no order `n ≥ 1`, there is no operation to bound
  rcases Nat.eq_zero_or_pos S.k with hk | hk
  · intro n ℓ _ _ _ hm
    have h0 : S.cubeSystem.k = 0 := hk
    have := ℓ.ord_le
    omega
  -- the numbers of the run are `K`
  have hr' : 𝔇.c.r = r := congrArg Sigma.fst hK'
  have hK𝔇 : 𝔇.c.minimiser.IsMinimalOrbit 𝔇.c.hr 𝔇.c.hG :=
    of_sigma_eq (p := fun _ hr K ↦ K.IsMinimalOrbit hr hG) hK' hK _
  have hB : 𝔇.c.minimiser.B₃ = K.B₃ :=
    of_sigma_eq (p := fun _ _ K' ↦ K'.B₃ = K.B₃) hK' (hr' := hr) rfl 𝔇.c.hr
  have ha : 𝔇.c.minimiser.a₁v = K.a₁v :=
    of_sigma_eq (p := fun _ _ K' ↦ K'.a₁v = K.a₁v) hK' (hr' := hr) rfl 𝔇.c.hr
  have hS := 𝔇.c.minimiserSetting hK𝔇 (hn.oldTestsNumbers 0 hk).eMc_le_eM₂
  -- `thm:minimiser`(i) for the new data, regular with the constant `δ̄_n` by the part (i)
  have h := (hHr S 𝔇 hK' rfl rfl hR hn.toIsHistoryRegularNumbers).operationLayerBound hS
    (fun _ _ _ hj ↦ hn.δ_le hR hj) (fun n _ ↦ (hR.δ_pos n).le)
    fun n hn' ↦ (hn.δ_le_ch hR hn').trans (hcha.trans_eq (hS.a₁v_eq.trans ha).symm)
  rwa [hB] at h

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
have their corners off `𝒵`, which lies in the layer `n` of the new label; such a plaquette of
the new `W⁺` is a plaquette of the old `W⁺` with the same layers, where the bound `β` of the start
of the block holds (`Label.RChoice.TreatsSmallOld.plaqCorners_rLabel`, a step the Core leaves
implicit; for a block, once per operation).  On the union of the regions of a block see the note in
`MinimiserConstants.eventually_exists_isHistoryBlockIncrement` (ledger #3442, tentative).  The
comparison of the lemma for a lower bound of the weighted distance is
`TwoMinimisersComparison.joinPlaquettes_of_le_siteDist`, and that bound, through the layers and
across the collar of `𝖸`, is `wdist_ge_layers_add_collar` on the torus and
`DomainSeq.layers_add_collar_le_siteDist` between fine sites.  The two backgrounds are compared
on the sequence `Ω^𝖸_i = Ω_i ∩ Ω_{min{i, n}}(𝖸)` of the proof of the lemma, `DomainSeq.joinSeq`;
the bonds `S₂` of its layers on which the data differ from those of the given sequences lie near
the complement of `𝖸`, `DomainSeq.mem_bondsWithin_siteNbhd_of_notMem_layerBonds_joinSeq`, where the
averages of the two configurations are within `C_s σ`,
`DomainSeq.exists_bondDeviation_averages_joinSeq_le`; elsewhere they agree,
`DomainSeq.averages_eq_of_mem_layerBonds`. -/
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
  -- the plaquettes of the new `W⁺` with a corner in a layer `j < n - N(n)` (`N(n) ≥ 1`) are
  -- those of the old `W⁺`, with the same layers, where the old bound holds
  have _ := @Label.RChoice.TreatsSmallOld.plaqCorners_rLabel
  -- lem:join-plaquettes rests on lem:two-minimisers(ii) (the maintainers' area)
  have _ := @MinimiserConstants.eventually_exists_twoMinimisersComparison
  -- the comparison of lem:join-plaquettes for a lower bound of the weighted distance, and that
  -- bound through the layers and across the collar of `𝖸`
  have _ := @MinimiserConstants.TwoMinimisersComparison.joinPlaquettes_of_le_siteDist
  have _ := @wdist_ge_layers_add_collar
  have _ := @DomainSeq.layers_add_collar_le_siteDist
  -- the sequence `Ω^𝖸_i = Ω_i ∩ Ω_{min{i, n}}(𝖸)` on which the two backgrounds are compared
  have _ := @DomainSeq.joinSeq
  have _ := @DomainSeq.joinCollar_of_collarIn
  have _ := @DomainSeq.cutSeq_empty_eq_joinSeq
  -- its domains lie in those of both given sequences, and `𝖸 ∩ W` is a support of it
  have _ := @DomainSeq.joinSeq_Ω_subset_of_inter_eq
  have _ := @DomainSeq.Support.joinInter
  -- the data of its layers are those of the given sequence, except on the bonds `S₂`, which lie
  -- near the complement of `𝖸`
  have _ := @DomainSeq.mem_joinSeq_layerBonds_iff
  have _ := @DomainSeq.mem_bondsWithin_siteNbhd_of_notMem_layerBonds_joinSeq
  -- the averages of the two configurations agree off `S₂`, and are within `C_s σ` on `S₂`
  -- (cor:axial-straight on the collar of `𝖸`)
  have _ := @DomainSeq.averages_eq_of_mem_layerBonds
  have _ := @DomainSeq.exists_bondDeviation_averages_joinSeq_le
  sorry

end WilsonLoop

end CoreLean
