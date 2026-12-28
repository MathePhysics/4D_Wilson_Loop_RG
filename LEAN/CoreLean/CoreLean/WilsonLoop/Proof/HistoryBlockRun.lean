module

public import CoreLean.WilsonLoop.Core.JoinPlaquettesBlock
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
  `l < h(n)` (`lem:join-plaquettes`).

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

The rate of `eventually_exists_twoMinimisersComparison` is fixed before `M_c`. Apply
`lem:join-plaquettes` once to the union of the regions of the block, with `i₀ = n`, `D = M R_n`.
`Label.Formation.exists_join_region` now proves the block argument in points (a)–(d) of the
note in `eventually_exists_isHistoryBlockIncrement` (ledger #3442). It gives the old data,
the collar in the old top layer and agreement on the common region. A corner in a layer
`j < h(n)` puts all corners below `n`, hence in the old support with the same layers.

Both data are regular by part (i), so `TwoMinimisersComparison.exists_joinPlaquettes` can use
`σ = 2 B₃ δ̄_n ≤ (K_b + B₃) ε̄_n`. The old layer bound supplies the sharper value `β_j` for the
plaquette itself, at most `K_b c_h ≤ c_p`. -/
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
  filter_upwards [eventually_isMinimalOrbit, eventually_exists_twoMinimisersComparison hr hG]
    with K hK ⟨Kd, δ₂, h₂⟩
  have hδ₂ : 0 < δ₂ := by
    obtain ⟨-, Q, hQ, -⟩ := h₂.exists
    exact hQ ▸ Q.δ₂_pos
  refine ⟨δ₂, hδ₂, ?_⟩
  have hrate : ∀ᶠ eMc : ℕ in Filter.atTop, 32 * Real.log L ≤ 27 * δ₂ * (L : ℝ) ^ eMc :=
    ((tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (by omega : 1 < L))).const_mul_atTop
      (by positivity)).eventually_ge_atTop _
  filter_upwards [h₂, hrate] with eMc hQ hrate O _
  obtain ⟨Q, hQδ, hrQ, -, hQ⟩ := hQ
  rw [← hQδ] at hrate
  obtain ⟨C₃₅, hC₃₅, hjoin⟩ := hQ.exists_joinPlaquettes hL hrQ hrate
  refine ⟨C₃₅, hC₃₅, fun C₃₄ hC₃₄ ↦ ?_⟩
  let Kb := 3 * K.B₃ + 5 * C₃₄ + 5
  have hB := K.B₃_pos
  have hKb : K.B₃ ≤ Kb := by unfold Kb; linarith
  filter_upwards [hjoin, eventually_const_mul_le_nhdsGT_zero Kb (twoMinimisersThreshold_pos
    (N := N))] with ch hjoin hcp hch Hr hHr
  intro PC S 𝔇 hK' he hO hR hn n ℓ f ρ hLR β hβ hstart V hV hχ j hj x μ ν hμν hx hjz hjmin
  subst he hO
  have hjn : j + 1 < n := by
    have := (𝔇.c.historyNumbers.op n).one_le_depth
    omega
  have hn₀ : 1 ≤ n := by omega
  have hk : 0 < S.k := hn₀.trans ℓ.ord_le
  have hK𝔇 : 𝔇.c.minimiser.IsMinimalOrbit 𝔇.c.hr 𝔇.c.hG :=
    of_sigma_eq (p := fun _ hr K ↦ K.IsMinimalOrbit hr hG) hK' hK _
  have hS : 𝔇.c.historyTests.MinimiserSetting K hr hG 𝔇.c.eMc :=
    of_sigma_eq (p := fun _ hr K ↦ 𝔇.c.historyTests.MinimiserSetting K hr hG 𝔇.c.eMc)
      hK'.symm (𝔇.c.minimiserSetting hK𝔇 (hn.oldTestsNumbers 0 hk).eMc_le_eM₂) hr
  -- Recover the datum at the start, and use part (i) at both ends of the block.
  let ℓ₀ := f.blockStart.1
  let ℓ' := ℓ.rLabel ρ hLR
  obtain ⟨W, hW, hχW, hY, hcol, hΩ, hs, hWV, hlow⟩ :=
    (f.operation ρ hLR).exists_join_region hV hχ
  have hreg := hHr S 𝔇 hK' rfl rfl hR hn.toIsHistoryRegularNumbers
  have hδn (i) (hi : i ≤ n) := hn.δ_le hR hi
  have hregW := hreg.isRegularData hn₀ hδn f.blockStart.2 hW hχW
  have hregV := hreg.isRegularData hn₀ hδn (f.operation ρ hLR) hV hχ
  -- The corners have the same two possible layers at the start of the block.
  obtain ⟨y, hy, hyj⟩ := hjmin
  have hupper (z) (hz : z ∈ plaqCorners x μ ν) : ℓ'.toDomainSeq.toDomSeq.sc z ≤ j + 1 := by
    rw [← hyj]
    exact ℓ'.toDomainSeq.toDomSeq.sc_le_succ_of_mem_plaqCorners ℓ'.one_le_toDomSeq_RM hμν hy hz
  have hx₀ : plaqCorners x μ ν ⊆ (f.operation ρ hLR).blockJoinRegion ∩ ℓ₀.supportPlus :=
    fun z hz ↦ hlow z (hx hz) ((hupper z hz).trans_lt hjn)
  have heq (z) (hz : z ∈ plaqCorners x μ ν) :
      ℓ₀.toDomainSeq.toDomSeq.sc z = ℓ'.toDomainSeq.toDomSeq.sc z := by
    refine ℓ₀.sc_eq_of_forall_mem_Ω_iff (ℓ'.sc_le z) fun i _ ↦ ?_
    have hzY := (Finset.mem_inter.1 (hx₀ hz)).1
    simpa only [Finset.mem_inter, hzY, and_true, Label.Formation.blockStart_operation, ℓ', ℓ₀]
      using (congrArg (z ∈ ·) (hΩ i)).to_iff
  have hj₀ (z) (hz : z ∈ plaqCorners x μ ν) : j ≤ ℓ₀.toDomainSeq.toDomSeq.sc z :=
    (hjz z hz).trans_eq (heq z hz).symm
  have hold := hstart hn₀ W hW hχW j (by omega) x μ ν hμν
    (hx₀.trans Finset.inter_subset_right) hj₀ ⟨y, hy, (heq y hy).trans hyj⟩
  have hp := hold.trans ((hβ j (by omega)).trans
    ((mul_le_mul_of_nonneg_left (hn.join_room_one n ℓ.ord_le) (hB.le.trans hKb)).trans hcp))
  have hcmp := hjoin hS hn.usesMeanTransports.usesAxialOrMeanTransports ℓ₀ ℓ' hn₀
    hY hcol hΩ hs (hR.δ_pos n).le (hn.δ_le_ch hR ℓ.ord_le) hregW hregV hWV hx₀
    (fun z hz ↦ ⟨hj₀ z hz, (heq z hz).trans_le (hupper z hz),
      (heq z hz).trans_lt ((hupper z hz).trans_lt hjn)⟩) hp
  -- σ = 2 B₃ δ̄_n ≤ (K_b + B₃) ε̄_n.
  have hδ : 𝔇.δ n ≤ PC.admissibleConstants.cascadeBackgroundThreshold L S.ref n := by
    rw [hR.δ_eq]
    exact AdmissibleConstants.cascadeThreshold_le_cascadeBackgroundThreshold PC.odd_L.pos
      (S.ref_pos n) (one_le_two.trans (S.two_le_log_ref n))
  have hσ := add_le_add (mul_le_mul hKb hδ (hR.δ_pos n).le (hB.le.trans hKb))
    (mul_le_mul_of_nonneg_left hδ hB.le)
  rw [← add_mul Kb] at hσ
  refine hcmp.trans (add_le_add hold ?_)
  rw [hQδ, S.cubeSystem_L]
  refine (mul_le_mul_of_nonneg_left hσ
    (mul_nonneg (mul_nonneg hC₃₅ (Real.exp_pos _).le) (oldLayerDecay_nonneg _ _ _))).trans_eq ?_
  unfold Kb
  ring

end WilsonLoop

end CoreLean
