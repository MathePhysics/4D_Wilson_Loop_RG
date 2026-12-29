module

public import CoreLean.WilsonLoop.Core.BoxDensityThreshold
public import CoreLean.WilsonLoop.Core.StageChangeOfVariables
public import CoreLean.WilsonLoop.Proof.HistoryRegularRun

/-!
# The numbers of the operation along the run of a tube — the hypotheses of `thm:r-operation`

The operation `𝐑` on a density of the construction is formed (Core
`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:r-operation`) for the constants of the construction,
an admissible system, the number `M₀` of the cut-off functions of the boxes, `L ≥ 49` and a torus
with `20 M a_k < ℓ_𝕋` and `516 M R_i a_i ≤ ℓ_𝕋`.  This file states these hypotheses for the run of a
tube, and proves that the run data of the construction of [WL] have them on the tori which admit the
step `k` (`ParameterConstants.TubeSetting.Admits`), for all small `γ`.

## Main definitions

* `ParameterConstants.TubeSetting.IsOperationNumbers`: the hypotheses.

## Main statements

* `ParameterConstants.TubeSetting.IsOperationNumbers.hasBoxDensityBounds`: with them the densities
  of the boxes are bounded along every history (`prop:box-denominator`).
* `PreCouplingConstants.eventually_isStageNumbers`: the numbers of the stages along a run, for every
  number `c` chosen before `γ`.
* `PreCouplingConstants.exists_eventually_isOperationNumbers`: the run data of the construction have
  the hypotheses.
* `ZeroCouplingSetting.exists_eventually_runConstants`: the numbers of the box and of
  `prop:history-regular` and the thresholds of the densities of the boxes exist at the settings of
  [WL], for the block sizes `M_c` beyond one function.

## Implementation notes

* The hypotheses hold on the tori which admit the step `k` only, and the tori of `TubeSetting` need
  not (`TubeSetting.fits` is weaker).  So they are a clause of `RunFamily.IsWLRun` for the tori
  which admit the step, and not for every tube setting.
* `prop:box-denominator` is not a clause: the clause is that `γ` is below a number which the
  proposition gives (`MinimiserConstants.IsBoxDensityThreshold`).

## References

* Core, `thm:r-operation`, `eq:a-star`, `lem:stage-coordinates`, `prop:box-denominator`,
  `lem:box-cutoffs`, `def:admissible`.
* [WL] `sec:flow-coefficients`, `lem:infinite-volume`, `app:constants`.
-/

@[expose] public section

open Filter

open scoped Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)

/-- **The hypotheses of Core `thm:r-operation` on the numbers of the run of a tube**: "let the
constants of the construction be chosen, let the system of parameters be admissible, with the
thresholds `δ'_j` and the depth of `def:admissible`, let
`M₀ = max {4 C₁₄ M⁷, 4.4 · 10⁸ √𝗇 B₈ M⁹}`, and let `ϱ` be the fresh density of order `n` of the
construction with `L ≥ 49` and `20 M a_k < ℓ_𝕋` and `516 M R_i a_i ≤ ℓ_𝕋` for `i ≤ k`".  The system
of a tube is admissible, with these thresholds and this depth
(`TubeSetting.isAdmissible_parameterSystem`, `TubeSetting.IsRunData`), so that what remains are the
sizes and the choices of the constants.  The lengths are in the units of the fine lattice, `a_i` is
`L^i` and `ℓ_𝕋` is `CubeSystem.size`.

The choices of the constants which the construction of the operation reads are the numbers of the
box (`RunData.HasCoreNumbers`), the bounds of `a_⋆` and of the thresholds `δ'_j` in the coordinates
of the stages, and the bound of the couplings by the numbers of `prop:box-denominator`.  The run
data of the construction have all of them at small `γ`, on the tori which admit the step `k`
(`PreCouplingConstants.exists_eventually_isOperationNumbers`). -/
structure IsOperationNumbers : Prop where
  /-- `L ≥ 49` (Core `thm:r-operation`). -/
  fortyNine_le_L : 49 ≤ L
  /-- `20 M a_k < ℓ_𝕋` (Core `thm:r-operation`). -/
  twenty_mul_lt_size : 20 * (S.cubeSystem.M * L ^ S.k) < S.cubeSystem.size
  /-- `516 M R_i a_i ≤ ℓ_𝕋` for `i ≤ k` (Core `thm:r-operation`). -/
  fiveHundredSixteen_mul_le_size : ∀ i ≤ S.k,
    516 * (S.cubeSystem.M * S.cubeSystem.R i * L ^ i) ≤ S.cubeSystem.size
  /-- `M₀ = max {4 C₁₄ M⁷, 4.4 · 10⁸ √𝗇 B₈ M⁹}` (Core `thm:r-operation`, `lem:box-cutoffs`), the
  smallness `s = c₉ M^{-10}` of the box measures (`def:box-weight`) and `β = 3/80`
  (`def:cascade`). -/
  hasCoreNumbers : 𝔇.HasCoreNumbers
  /-- `a_⋆` and the thresholds `δ'_j` are below the number `c_sc` of `lem:stage-coordinates`, for
  every history: the choice `a_⋆ ≤ a_∘` of Core `eq:a-star`, "the last five entries are used in
  `prop:preparatory-tests` and `lem:stage-coordinates`", and that of the thresholds of the
  operation after it (`def:admissible`; the paragraph after `eq:a-star`: "the numbers which are
  taken small against `a_⋆` are thresholds of the couplings, chosen after it"). -/
  exists_isStageConstant : ∃ c, 𝔇.c.minimiser.IsStageConstant 𝔇.c.hr 𝔇.c.hG c ∧
    ∀ x, S.tube.IsHistory S.K S.k x → ∀ n ≤ S.k,
      𝔇.c.minimiser.IsStageNumbers 𝔇.c.hr 𝔇.c.hG 𝔇.c.eMc c
        (𝔇.c.stageNumbers (S.parameterSystem x).coupling) (𝔇.op n) n
  /-- `2a_⋆ ≤ a^v_1`: the data of the stages lie where the minimiser in the axial gauge is known to
  be continuous (`thm:background-field`(iii)), which the openness of the domain of the stages reads
  (`lem:stage-coordinates`, `MinimiserConstants.IsStageNumbers.mem_interior_stageChainDomain`).
  It is a consequence of the Core, not a new assumption: the entry `C_s a^v_1` of the minimum in
  `eq:a-star` gives `a_⋆ ≤ a_∘ ≤ C_s a^v_1 / (8 C_s B₃) = a^v_1 / (8B₃)`, so `2a_⋆ ≤ a^v_1` as soon
  as `B₃ ≥ 1/4`.  The structure does not carry `a_⋆ ≤ a_∘` with that entry, so the bound is
  carried as a field (ledger: to be derived once `a_∘` is formed with all its entries). -/
  two_mul_aStar_le_a₁v : ∀ n ≤ S.k, 2 * (𝔇.op n).aStar ≤ 𝔇.c.minimiser.a₁v
  /-- The bound `γ` of the couplings is below a number `γ₀` of `prop:box-denominator` ([WL]
  `app:constants`, stage 6: `γ` is chosen after the other constants of the construction).  The
  proposition itself is not a clause (`IsOperationNumbers.hasBoxDensityBounds` derives its
  bounds): the clause is about a number which it gives
  (`MinimiserConstants.HasBoxDensityThresholds`). -/
  gamma_le_boxDensityThreshold : ∀ n ≤ S.k, ∃ γ₀, PC.γ ≤ γ₀ ∧
    𝔇.c.minimiser.IsBoxDensityThreshold 𝔇.c.hr 𝔇.c.hG 𝔇.c.eMc PC.admissibleConstants
      S.cubeSystem.M (𝔇.op n).M₀ 𝔇.s γ₀

variable {S 𝔇}

/-- **The numbers of the stages of the operation of the order `n` are in the setting of
`prop:box-denominator`** along every history (`Label.DenominatorNumbers`), at a number `γ₀` beyond
the bound `γ` of the couplings, for run data of the tube with the numbers of the operation. -/
theorem IsOperationNumbers.denominatorNumbers (h : S.IsOperationNumbers 𝔇) (hR : S.IsRunData 𝔇)
    {x : ℕ → ℝ} (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n ≤ S.k) {γ₀ : ℝ}
    (hγ : PC.γ ≤ γ₀) :
    Label.DenominatorNumbers 𝔇.c.minimiser 𝔇.c.hr 𝔇.c.hG 𝔇.c.eMc PC.admissibleConstants γ₀
      (S.parameterSystem x) S.ref (𝔇.c.stageNumbers (S.parameterSystem x).coupling) n :=
  have hS := h.exists_isStageConstant.choose_spec.2 x hx n hn
  { isAdmissible := S.isAdmissible_parameterSystem hx
    ref_le := (S.tube.ref_le_gamma _).trans hγ
    κs_le := hR.κs_eq.symm.trans_le hS.κs_le
    minimiserSetting := hS.minimiserSetting
    κs_eq := hR.κs_eq
    g_eq := rfl
    ε_eq := hR.ε_eq n }

/-- **The densities of the boxes of an operation are bounded along every history** (Core
`prop:box-denominator`, `eq:box-density`), for run data of the tube with the numbers of the
operation: for every label of the order `n`, every isometry of every box and every set of small and
old components (`RunData.HasBoxDensityBounds`). -/
theorem IsOperationNumbers.hasBoxDensityBounds (h : S.IsOperationNumbers 𝔇) (hR : S.IsRunData 𝔇)
    {x : ℕ → ℝ} (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n ≤ S.k) :
    𝔇.HasBoxDensityBounds (S.parameterSystem x).coupling n := by
  intro ℓ R 𝒳 h𝒳
  obtain ⟨γ₀, hγ, hγ₀⟩ := h.gamma_le_boxDensityThreshold n hn
  exact (hγ₀ (S.parameterSystem x) S.ref _ n ℓ (𝔇.op n) R 𝒳 rfl rfl
    (h.denominatorNumbers hR hx hn hγ) h𝒳).1

/-- **The normalisations of the boxes of an operation do not vanish along every history** (Core
`prop:box-denominator`: "`𝒩^r_X > 0`", the hypothesis of `lem:r-integrals`), for run data of the
tube with the numbers of the operation: for every label of the order `n`, every small and old
component `X`, every field at which the tests of the proposition do not vanish
(`Label.IsBoxTested`) and every isometry `r`. -/
theorem IsOperationNumbers.boxNormaliser_ne_zero (h : S.IsOperationNumbers 𝔇) (hR : S.IsRunData 𝔇)
    {x : ℕ → ℝ} (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n ≤ S.k)
    {ℓ : Label S.cubeSystem n} {X : Finset (S.cubeSystem.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld (𝔇.op n).toOperationParams X) {V : GField G (S.cubeSystem.cellNum n)}
    (hV : ℓ.IsBoxTested (𝔇.op n) X (𝔇.c.stageNumbers (S.parameterSystem x).coupling) V)
    (R : SignedPerm (Fin 4)) :
    ℓ.boxNormaliser (𝔇.op n) X (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R 𝔇.s V ≠ 0 := by
  obtain ⟨γ₀, hγ, hγ₀⟩ := h.gamma_le_boxDensityThreshold n hn
  exact (hγ₀ (S.parameterSystem x) S.ref _ n ℓ (𝔇.op n) (fun _ ↦ R) {X} rfl rfl
    (h.denominatorNumbers hR hx hn hγ) fun _ hY ↦ Finset.mem_singleton.1 hY ▸ hX).2 X
      (Finset.mem_singleton_self X) V hV

end ParameterConstants.TubeSetting

namespace PreCouplingConstants

variable {L : ℕ} {rG : ℝ} {K : MinimiserConstants G rG L}
  {hrG : G.IsLogRadius rG} {hG : G.LieInput} {eMc : ℕ}

open ParameterConstants.TubeSetting in
/-- **The numbers of the stages along a run** (Core, `lem:stage-coordinates`, `eq:a-star`,
`def:admissible`): let `thm:minimiser` hold at `K`, let `c > 0`, and let `2a_⋆ ≤ c`.  Then for all
small `γ` the run data of the tubes with these numbers have the hypotheses of
`lem:stage-coordinates` on the numbers (`MinimiserConstants.IsStageNumbers`) at `c`, at every step
of every history: `δ'_j ≤ c`, as the thresholds are small with `γ`.  The number `c` is any one
which is chosen before `γ`, for instance that of the chain at the new background
(`MinimiserConstants.IsChainNumbers`). -/
theorem eventually_isStageNumbers (hK : K.IsMinimalOrbit hrG hG) {Q : StepConstants}
    {C : PreCouplingConstants L} (hC : C.FitsStepConstants eMc Q) {c aStar : ℝ} (hc : 0 < c)
    (ha : 2 * aStar ≤ c) (M₀ : ℝ) :
    C.EventuallyForallTubeSettings fun _ S ↦ ∀ 𝔇 : RunData S.cubeSystem G,
      S.IsRunData 𝔇 → 𝔇.HasPreCouplingNumbers K eMc Q.O → 𝔇.c.HasOperationNumbers M₀ aStar →
        ∀ x, S.tube.IsHistory S.K S.k x → ∀ n ≤ S.k,
          𝔇.c.minimiser.IsStageNumbers 𝔇.c.hr 𝔇.c.hG 𝔇.c.eMc c
            (𝔇.c.stageNumbers (S.parameterSystem x).coupling) (𝔇.op n) n := by
  have hr₈ : 0 < fluctCoordRadius rG L / (5 * Real.pi) :=
    div_pos (fluctCoordRadius_pos hrG.pos C.odd_L.pos) (by positivity)
  filter_upwards [(eventually_couplingThreshold_ref C.A₁ C.p₁
      (eventually_le_nhds (lt_min hc hr₈))).atConstants C] with γ hδ hγ S 𝔇 h𝔇 hnum hop x hx n hn
  exact
    { minimiserSetting := 𝔇.c.minimiserSetting
        (hnum.transport (p := fun _ hr K _ _ ↦ K.IsMinimalOrbit hr hG) hK)
        (hnum.eMc_eq.trans_le hC.eMc_le)
      usesMeanTransports := hnum.usesMeanTransports
      κs_pos := C.κs_pos.trans_eq h𝔇.κs_eq.symm
      κs_le := h𝔇.κs_eq.trans_le hC.κs_le
      two_mul_aStar_le := (hop n).2.symm ▸ ha
      δ'_le := fun {m} _ ↦ by
        rw [h𝔇.δ'_eq]
        exact (hδ hγ S _).trans (min_le_left _ _)
      δ'_le_radius := fun {m} _ ↦ by
        rw [h𝔇.δ'_eq]
        refine (hδ hγ S _).trans ((min_le_right _ _).trans_eq ?_)
        exact congrArg (fluctCoordRadius · L / (5 * Real.pi)) hnum.r_eq.symm
      g_pos := fun {m} hm ↦ inv_pos.2 (Real.sqrt_pos.2 (hx.pos (hm.le.trans hn))) }

open ParameterConstants.TubeSetting MinimiserConstants in
/-- **The run data of the construction have the hypotheses of `thm:r-operation` on the numbers, on
the tori which admit the step `k`, for all small `γ`** (Core `thm:r-operation`, `eq:a-star`,
`lem:stage-coordinates`, `prop:box-denominator`; [WL] `app:constants`, `sec:flow-coefficients`): for
`L ≥ 49`, numbers `K` of `thm:minimiser` and a block size `M_c` with which the densities of the
boxes have thresholds of the couplings (`MinimiserConstants.HasBoxDensityThresholds`, which holds
for `K` beyond some thresholds and every large `M_c`), and numbers `b` of the box there is a block
size `Mmin` such that this holds for all constants `C` chosen before `γ` which fit the numbers `Q`
of the Core on a step, with `M ≥ Mmin` and `p₀ > 0`, and every `a_⋆` with `2 a_⋆ ≤ c` for a number
`c` of `lem:stage-coordinates` and `2 a_⋆ ≤ a^v_1` (`eq:a-star`).

* The sizes follow from `ℓ_𝕋 ≥ 2 L⁴ M R_i a_i` (`TubeSetting.Admits`), as `2 · 49⁴ ≥ 516`.
* `Mmin` and `p₀ > 0` are the hypotheses of `prop:box-denominator` on the constants.
* `γ` is small so that `δ'_j ≤ c` and `γ ≤ γ₀`. -/
theorem exists_eventually_isOperationNumbers (hL : 49 ≤ L) (hK : K.IsMinimalOrbit hrG hG)
    (hbox : K.HasBoxDensityThresholds hrG hG eMc) (b : K.BoxConstants hrG hG eMc) :
    ∃ Mmin : ℕ, ∀ (Q : StepConstants) (C : PreCouplingConstants L), K.IsStepConstants hrG hG eMc Q →
      C.FitsStepConstants eMc Q → Mmin ≤ L ^ C.m → 0 < C.p₀ →
      ∀ {c aStar : ℝ}, 0 < c → K.IsStageConstant hrG hG c → 2 * aStar ≤ c → 2 * aStar ≤ K.a₁v →
        C.EventuallyForallTubeSettings fun _ S ↦ ∀ 𝔇 : RunData S.cubeSystem G,
          S.IsRunData 𝔇 → 𝔇.HasPreCouplingNumbers K eMc Q.O →
            𝔇.c.HasOperationNumbers (b.cutoffScale N ((L ^ C.m : ℕ) : ℝ)) aStar →
              𝔇.HasCoreNumbers → 𝔇.s = b.smallness ((L ^ C.m : ℕ) : ℝ) → S.Admits →
                S.IsOperationNumbers 𝔇 := by
  obtain ⟨Mmin, ρmin, h⟩ := hbox _ _ b.isFreeDataConstants b.isCriticalClosedConstants
  refine ⟨Mmin, fun Q C hQ hC hM hp c aStar hc₀ hc ha ha₁ ↦ ?_⟩
  by_cases hex : ∃ γ₁, C.IsSmallCoupling γ₁
  swap
  · exact .of_forall fun γ hγ ↦ (hex ⟨γ, hγ⟩).elim
  obtain ⟨γ₁, hγ₁⟩ := hex
  have hM₀ : 0 < b.cutoffScale N ((L ^ C.m : ℕ) : ℝ) :=
    b.cutoffScale_pos (Nat.pos_of_neZero N) (by exact_mod_cast pow_pos C.odd_L.pos _)
  obtain ⟨γ₀, hγ₀, hγ₀box⟩ := h (L ^ C.m) hM _ hM₀
    (C.toParameterConstants γ₁ hγ₁).admissibleConstants (.inl hp)
  filter_upwards [eventually_isStageNumbers hK hC hc₀ ha (b.cutoffScale N ((L ^ C.m : ℕ) : ℝ)),
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (lt_min hγ₀
      (C.toParameterConstants γ₁ hγ₁).isSmallCoupling.γ_pos))]
    with γ hstage hγle hγ S 𝔇 h𝔇 hnum hop hcore hs hadm
  have hsize := fun i (hi : i ≤ S.k) ↦ hadm.mul_pow_le_size hi
  have hL₄ : 516 ≤ 2 * L ^ 4 :=
    (by norm_num : 516 ≤ 2 * 49 ^ 4).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL 4))
  exact
    { fortyNine_le_L := hL
      twenty_mul_lt_size := by
        refine lt_of_lt_of_le ?_ (hsize S.k le_rfl)
        have h₁ : 0 < S.cubeSystem.M * L ^ S.k :=
          Nat.mul_pos (pow_pos S.cubeSystem.L_pos _) (pow_pos S.cubeSystem.L_pos _)
        have h₂ : 1 ≤ S.cubeSystem.R S.k := Nat.one_le_pow _ _ S.cubeSystem.L_pos
        have h₃ : S.cubeSystem.M * L ^ S.k ≤ S.cubeSystem.M * S.cubeSystem.R S.k * L ^ S.k :=
          Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ h₂)
        nlinarith
      fiveHundredSixteen_mul_le_size := fun i hi ↦ (Nat.mul_le_mul_right _ hL₄).trans (hsize i hi)
      hasCoreNumbers := hcore
      exists_isStageConstant :=
        ⟨c, hnum.transport (p := fun _ hr K _ _ ↦ K.IsStageConstant hr hG c) hc,
          hstage hγ S 𝔇 h𝔇 hnum hop⟩
      two_mul_aStar_le_a₁v := fun n _ ↦ (hop n).2.symm ▸
        hnum.transport (hr := hrG) (p := fun _ _ K _ _ ↦ 2 * aStar ≤ K.a₁v) ha₁
      gamma_le_boxDensityThreshold := fun n _ ↦ by
        refine ⟨γ₀, hγle.trans (min_le_left _ _), ?_⟩
        rw [hs, (hop n).1]
        exact hnum.transport (p := fun _ hr K eMc _ ↦ K.IsBoxDensityThreshold hr hG eMc
          (C.toParameterConstants γ hγ).admissibleConstants (L ^ C.m) _ _ γ₀)
          (hγ₀box.withGamma hγ.γ_pos (hγle.trans (min_le_right _ _))) }

end PreCouplingConstants

/-- **The constants of a run exist at the settings of the construction** ([WL] `app:constants`,
stage 2) for every block size `M_c` beyond one function `f` of the log radius and the numbers of
`thm:minimiser`: the numbers of the box (Core `prop:box-background`), those of
`prop:history-regular` and the thresholds of the densities of the boxes (`prop:box-denominator`).
The block size of the results of the Core on a step can be chosen beyond `f`
(`ZeroCouplingSetting.eventually_exists_fitsStepConstants`). -/
theorem ZeroCouplingSetting.exists_eventually_runConstants (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (L : ℕ) :
    ∃ f : (Σ r, MinimiserConstants G r L) → ℕ, ∀ᶠ P in wlRegime G L, ∀ eMc ≥ f ⟨P.r, P.K⟩,
      Nonempty (P.K.BoxConstants P.isLogRadius G.lieInput_of_compactSpace eMc) ∧
        P.K.HasHistoryRegularConstants P.isLogRadius G.lieInput_of_compactSpace eMc ∧
          P.K.HasBoxDensityThresholds P.isLogRadius G.lieInput_of_compactSpace eMc := by
  obtain ⟨f₁, h₁⟩ := exists_eventually_nonempty_boxConstants G L
  obtain ⟨f₂, h₂⟩ := exists_eventually_hasHistoryRegularConstants G L
  obtain ⟨f₃, h₃⟩ := exists_eventually_hasBoxDensityThresholds G L
  refine ⟨f₁ ⊔ (f₂ ⊔ f₃), ?_⟩
  filter_upwards [h₁, h₂, h₃] with P h₁ h₂ h₃ eMc he
  have he' := le_sup_right.trans he
  exact ⟨h₁ eMc (le_sup_left.trans he), h₂ eMc (le_sup_left.trans he'),
    h₃ eMc (le_sup_right.trans he')⟩

end WilsonLoop

end CoreLean
