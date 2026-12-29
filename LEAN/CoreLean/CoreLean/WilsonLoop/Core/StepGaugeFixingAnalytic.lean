module

public import CoreLean.WilsonLoop.Core.StepWalkWidths
public import CoreLean.WilsonLoop.Core.GaugeYAdmissible
public import CoreLean.WilsonLoop.Core.LocalisationFamilies
public import CoreLean.WilsonLoop.Core.StepGaugeFixingSetting
public import CoreLean.WilsonLoop.Core.StepSettingWalks

/-!
# The functions of the points of the gauge fixing of a step are holomorphic and bounded

The proof of `lem:remainder-local` (Balaban Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, "The
gauge fixing and the Jacobian") takes the function `G_y` of a point `y` of `T^{(n+1)}` holomorphic
on a polydisc `‖A‖_∞ < r_*`, with `r_*` independent of the block size `M`, and bounded there.  This
file proves it for the functions `G_y = stepGaugeFixingPointTerm σ 1 y` at a setting `σ` of the
step at the background `U_{n+1}`, from upstream's `WalkFamilies.gaugeY_Y` in the form
`WalkFamilies.exists_analyticAt_gaugeYW_of_admissible`.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.exists_analyticOnNhd_and_norm_le_stepGaugeFixingPointTerm`: the
  functions of the points at a setting of the step are holomorphic and bounded by `3 L⁴` on a
  polydisc of a radius depending on `G`, `L` and `r_G` only.

## Implementation notes

* **The walks.**  The admissibility which `gaugeY_Y` asks is that of the background of the step
  for the walks of the sequence regarded with the block size `M/L`
  (`IsStepSetting.walkConfig_admissible_stepBackground_reblock`, Core
  `lem:background-admissible`), on the whole torus; upstream's functions `gaugeYW` of that sequence
  are those of `D.toSeqDom` (they read the scale factor, `m_𝕋`, `k` and the domains only).
* **The order of the constants.**  The threshold `c` of `gaugeY_Y` depends on `r_M = r_G/(16L)`,
  while the constants `W` of the walks enter the block size `M_c` and are chosen before `r_G`.  So
  `W` is fixed before `r_G`, with the walk exponent `w ≥ 3` above the cutoff of
  `exists_admitsBackground`, and after `r_G` its constant `c_E` is shrunk to `min(c_E, c)`
  (`LocalisationWalkConstants.walkBlock` does not read `c_E`); the cutoff of
  `exists_admitsBackground` for the shrunk constants goes into the bound `ε₀` on `ε₁`.
* **The sign of `B₃`.**  The background lies in `𝔘(max(B₃, 0) ε₁)`
  (`IsStepSetting.mem_regularFields_max_stepBackgroundField`), so no sign of `B₃` and no
  `ε₁ ≤ a^v_1` is asked.

## References

* Core, the proof of `lem:remainder-local`, `lem:background-admissible`, `def:step-setting`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

namespace DomainSeq

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

open RetainedUnit RetainedGauge SequenceAverages Lattices WalkFamilies WalkLocal WalkBridge in
/-- **The functions of the points are holomorphic and bounded on a polydisc** (Balaban Core, the
proof of `lem:remainder-local`, "The gauge fixing and the Jacobian": `G_y` is holomorphic in `A` on
`‖A‖_∞ < r_*` with `|G_y| ≤ C L⁴ ‖B'‖²_∞`): for a connected `G` and `L ≥ 28` there is a block size
`M_c` such that for the logarithm radius `r_G` there is a radius `ρ > 0`, depending on `G`, `L` and
`r_G` only, with the following property, for all numbers `a^v_0, a^v_1, B₃` of `thm:minimiser` and
every block size `M = L^e ≥ M_c`, with a bound `ε₀ > 0` on `ε₁`.  In the setting of a step of the
order `n` with `ε₁ ≤ ε₀`, at every setting `σ` of upstream's coordinates of the radius
`r_0(r_G/(16L))` which is the setting of the step at the background `U_{n+1}` of the mean rule, the
function `G_y = stepGaugeFixingPointTerm σ 1 y` of every point `y` is holomorphic on the polydisc
`‖A‖_∞ < ρ` and bounded there by `3 L⁴`.

The order of the binders records that `ρ` does not depend on `a^v_0, a^v_1, B₃` nor on the block
size.  The Core's bound `C L⁴ ‖B'‖²_∞` is not stated: `3 L⁴ = 3 (2h + 1)⁴` is upstream's.

The proof: `G_y` is upstream's `gaugeYW` at `σ.Vref = V^{(n)} = Mⁿ(U_{n+1})` (`gaugeY_eq_W`,
`averaged_eq_Vq`), with the coarse bonds `𝖼(𝒪)`, of the sequence regarded with the block size
`M/L`, at the form `A` extended by zero (`lieCForm`, of the same norm); the background is
admissible for the walks of that sequence on the torus
(`IsStepSetting.walkConfig_admissible_stepBackground_reblock`), and
`WalkFamilies.exists_analyticAt_gaugeYW_of_admissible` applies.  See the module docstring for the
order of the constants. -/
theorem exists_analyticOnNhd_and_norm_le_stepGaugeFixingPointTerm [ConnectedSpace G.carrier]
    (hG : G.LieInput) {L : ℕ} (hL : 28 ≤ L) :
    ∃ Mc : ℕ, ∀ {r : ℝ} (hr : G.IsLogRadius r), ∃ ρ > (0 : ℝ), ∀ (a₀v a₁v B₃ : ℝ),
      ∀ e : ℕ, Mc ≤ L ^ e → ∃ ε₀ > (0 : ℝ),
      ∀ {S : Scales}, S.L = L → ∀ {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
        {n : ℕ} (hn : n + 1 ≤ S.k) {V : Data G S} {ε₁ : ℝ},
        D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁ → ε₁ ≤ ε₀ →
        ∀ σ : CoordSetting G (r0 (hS D.toSeqDom) (avgHoloRadius r D.toSeqDom.L)) (hS D.toSeqDom)
          D.toSeqDom.mT D.toSeqDom.k n,
        σ.IsStepAt D.toSeqDom
          ((D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v V).cast D.size_eq_N0) →
        ∀ y, AnalyticOnNhd ℂ (D.stepGaugeFixingPointTerm hG hn σ 1 y) (Metric.ball 0 ρ) ∧
          ∀ A ∈ Metric.ball 0 ρ, ‖D.stepGaugeFixingPointTerm hG hn σ 1 y A‖ ≤ 3 * (L : ℝ) ^ 4 := by
  -- an even `L` is the scale factor of no sequence
  by_cases hodd : Odd L
  swap
  · exact ⟨0, fun _ ↦ ⟨1, one_pos, fun _ _ _ _ _ ↦ ⟨1, one_pos,
      fun {S} hSL ↦ absurd (hSL ▸ S.odd_L) hodd⟩⟩⟩
  obtain ⟨l, hl⟩ := hodd
  -- the constants of the walks, with the walk exponent `w ≥ 3` above the cutoffs
  let R₀ := Lattices.SeqDom.torus L ⟨l, hl⟩ (by omega)
  obtain ⟨w₁, hadm⟩ := exists_admitsBackground hG R₀ hL
  obtain ⟨m, hm⟩ := exists_localisationWalkConstants_supplies hG R₀ hL
  obtain ⟨W, hWw, -⟩ := hm (max (max m w₁) 3) ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨W.walkBlock * L, fun {r} hr ↦ ?_⟩
  -- the threshold and the radius of `gaugeY_Y` at `h = (L - 1)/2` and `r_M = r_G/(16L)`
  have hrM : 0 < avgHoloRadius r L := div_pos hr.pos (by positivity)
  obtain ⟨c, hc, ρ, hρ, H⟩ :=
    exists_analyticAt_gaugeYW_of_admissible G G.isClosed_mats ((L - 1) / 2) (by omega) hrM
  refine ⟨ρ, hρ, fun a₀v a₁v B₃ e he ↦ ?_⟩
  -- the constants of the walks with `c_E` shrunk below `c`
  let W' : LocalisationWalkConstants L :=
    { W with
      cE := min W.cE c
      cE_pos := lt_min W.cE_pos hc
      cE_le := (min_le_left _ _).trans W.cE_le }
  obtain ⟨ca, hca, hW'⟩ := hadm W' (by
    change w₁ ≤ W.w
    omega)
  have hB : 0 < max B₃ 0 + 1 := by positivity
  refine ⟨ca / (max B₃ 0 + 1), div_pos hca hB,
    fun {S} hSL {he'} {R} _ {D} {n} hn {V} {ε₁} hset hε σ hσ y ↦ ?_⟩
  subst hSL
  have hε₁ := hset.nonneg
  have hα : max B₃ 0 * ε₁ ≤ ca := by
    have := (le_div_iff₀ hB).1 hε
    nlinarith
  -- the walk step of the sequence regarded with the block size `M/L`
  have hn' : n < S.k := by omega
  have hb : W'.walkBlock * S.L ≤ S.L ^ e := he
  have hLMc : S.L ≤ W.walkBlock * S.L := Nat.le_mul_of_pos_left _ W.walkBlock_pos
  have hs := hset.isWalkStep_reblock rfl hn' hb
  set A := (D.reblock (e - 1) (Nat.sub_le e 1)).toSeqDom
  have hw : W'.w ≤ e - 1 := hs.mw_le_mM
  have hw3 : 3 ≤ W'.w := by
    change 3 ≤ W.w
    omega
  have hM := W'.twelve_le_walkSeq hs hw
  have hR := W'.twelve_mul_le_walkSeq_R hs hw
  have hD : GridDirichlet _ hM hR Set.univ := Or.inl rfl
  have hadmU := (hset.walkConfig_admissible_stepBackground_reblock rfl hn' hLMc
    (TransportRule.mean S hr hG) hW' hb hα (γ := (S.L : ℝ) ^ 3 * (max B₃ 0 * ε₁) + 1)
    (lt_add_one _) hw hM hR hD).2
  -- upstream's size conditions of the walks
  have hR2 := hs.two_mul_L_le_walkR hw (retained_base_cells hw)
  have hRM : 2 * (A.L : ℝ) ≤
      (((walkSeq A n W'.w hw (retained_base_cells hw)).R * A.L ^ W'.w : ℕ) : ℝ) := by
    exact_mod_cast hR2.trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ A.Lpos))
  have hML : A.L ^ 3 ≤ A.L ^ W'.w := Nat.pow_le_pow_right A.Lpos hw3
  have hR8 : 8 ≤ A.R := by have := hs.le_R; omega
  -- the family `𝔔_X` of the shrunk constants is small with the threshold `c`
  have h𝔔 : ∀ q, QXT (hM := hM) (hR := hR) (N := N) G W'.ccube W'.cE (50 * S.L)
      ((S.L : ℝ) ^ 3 * (max B₃ 0 * ε₁) + 1) (1 / 2) q 0 ⊆ QSmall G c 9 q :=
    fun q ↦ (qXT_zero_subset_qSmall G _ _ _ _ _ q).trans fun _ hΦ ↦
      qSmall_mono_c (min_le_right _ _) hΦ
  have hcO : ∀ c ∈ σ.cset, c ∈ cO A n := fun c hc ↦ (hσ.mem_cset_iff c).1 hc
  have hhS : hS A = (S.L - 1) / 2 := by rw [hS, hs.L_eq]
  have Hy := H A hhS hn' W'.w hw (retained_base_cells hw) hD (WalkLocal.nn_ge_of A A.three_le_L hs.two_le_mT)
    hR2 hRM hML hR8 hs.twentyTwo_mul_pow_lt _ h𝔔 _ _ hadmU σ.cset σ.bset hcO
    (Site.cast (D.cellNum_eq_nn hn) y) 1
  -- `G_y` is `gaugeYW` at `V^{(n)}`, along the extension by zero, of the same norm
  set F := (Form1.castL (D.nn_toSeqDom_eq_L_mul_cellNum hn).symm).toContinuousLinearMap.comp
    (lieCForm hG (D.stepCoordinateSets n hn).starBonds) with hF
  have hFn : ∀ A', ‖F A'‖ = ‖A'‖ := fun A' ↦ by
    rw [hF, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Form1.castL_apply,
      Form1.norm_cast, norm_lieCForm]
  have hfun : D.stepGaugeFixingPointTerm hG hn σ 1 y =
      gaugeYW A n σ.cset σ.bset (avgHoloRadius r S.L)
        (Vq (hS A) A.mT A.k ((D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v V).cast
          (D.reblock (e - 1) (Nat.sub_le e 1)).size_eq_N0) n) 1
        (Site.cast (D.cellNum_eq_nn hn) y) ∘ F := by
    funext A'
    rw [stepGaugeFixingPointTerm, gaugeY_eq_W, hσ.Vref_eq, averaged_eq_Vq]
    rfl
  have hL4 : 3 * (2 * (hS A : ℝ) + 1) ^ 4 = 3 * (S.L : ℝ) ^ 4 := by
    have : 2 * hS A + 1 = S.L := by rw [hhS]; omega
    rw [← this]
    push_cast
    ring
  have hy : ∀ A' ∈ Metric.ball 0 ρ, ‖((1 : ℝ) : ℂ) • F A'‖ < ρ := fun A' hA' ↦ by
    rwa [Complex.ofReal_one, one_smul, hFn, ← mem_ball_zero_iff]
  rw [hfun]
  exact ⟨fun A' hA' ↦ (Hy (F A') (hy A' hA')).1.comp (F.analyticAt A'),
    fun A' hA' ↦ (Hy (F A') (hy A' hA')).2.trans_eq hL4⟩

end DomainSeq

end CoreLean.WilsonLoop
