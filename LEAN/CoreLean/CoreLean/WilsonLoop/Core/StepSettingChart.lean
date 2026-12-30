module

public import CoreLean.WilsonLoop.Core.CriticalBall
public import CoreLean.WilsonLoop.Core.LayerDecay
public import CoreLean.WilsonLoop.Core.LocalisationGrid
public import CoreLean.WilsonLoop.Core.LocalisationFamilies
public import CoreLean.WilsonLoop.Core.StepSettingWalks

/-!
# The chart of the field with parameters in the setting of a step

In the setting of a step of a sequence of domains (`DomainSeq.IsStepSetting`, Core
`def:step-setting`), the families of Core `prop:parameter-field` supplied by constants of the walks
(`LocalisationWalkConstants.Supplies`) give a chart of the field with parameters
(`LocalisationChart`) on the grid `π_n` of side `M a_n`, over the old sequence of the step regarded
with the block size `M_w` of the walks (`StepLocalisationGrid.ofDomainSeq`), at the quadruple
`(U_{n+1}, 0, 0, J(U_{n+1}))` of the background of the step (Core `lem:background-admissible`).
It holds for a general sequence of domains, without the hypothesis that the label before the step
has no large fields; the chart of a step of the tests
(`LocalisationWalkConstants.Supplies.exists_chart`) is its case.

## Main definitions

* `LocalisationChart.AtBackground`: the rate, the constants, the quadruple and the expansions of a
  chart at a background, for given constants of the walks.

## Main statements

* `LocalisationWalkConstants.Supplies.exists_localisationChart`: the chart exists, for every
  selection `E` of bonds of `T^{(n)}`.
* `StepLocalisationGrid.exp_neg_separation_le`: on the grid of a step the decay of the field from
  layer to layer is at most `ω_M`.

## Implementation notes

The numerical conditions of the step are explicit hypotheses: the block size `M = L^e` is a block
size of Core `def:block-size` for the data of the walks (`IsBlockSize`), the background is regular
with a constant below the threshold `c` of `lem:background-admissible`, and the radius `γ` of the
second entry is chosen as in `eq:background-admissible`.  The setting of a step gives only
`M_c ≤ M`; the choice of `M_*(κ₁)` and of the bound `ε₀` which yield these conditions belongs to
`DomainSeq.exists_stepParamField`.

## References

* Core `def:step-setting`, `def:parameter-operators`, `def:block-size`,
  `lem:background-admissible`, `eq:background-admissible`, `prop:parameter-field`(i).
* [WL] `sec:localisation-expansion`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices WalkBridge WalkLocal WalkFamilies RetainedUnit SequenceAverages

variable {N L : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

/-- **A chart at a background** (Core `prop:parameter-field`(i), `lem:background-admissible`, with
the constants of `LocalisationWalkConstants`): the rate `θ = δ/4`, so `δ₅ = θ/2`, the constants
`c₁₂` and `C₁₉` of the walks, the moved quadruple `(U, 0, 0, J(U))` of a configuration `U` of the
fine lattice, and the expansions of `H`, `H₀` and `G̃` at it. -/
structure LocalisationChart.AtBackground {S : Scales} {e n : ℕ} {hn : n ≤ S.k}
    {g : CubeGrid S.size} {κ : ℝ} {E : Finset (Fin 4 × Site (S.cellNum n))}
    (X : LocalisationChart S e hn g hG κ E) (W : LocalisationWalkConstants L)
    (U : Config N S.size) : Prop where
  /-- The chart rate `θ = δ/4`, so `δ₅ = θ/2`. -/
  rate : X.θ = W.δ / 4
  /-- The radius coefficient `c₁₂` of Core `prop:parameter-field`. -/
  radius : X.c₁₂ = W.c₁₂
  /-- The field bound `C₁₉` of Core `eq:parameter-field`. -/
  bound : X.C₁₉ = W.C₁₉
  /-- The moved quadruple is `(U, 0, 0, J(U))`. -/
  quad : Quad.move (S := X.T) X.U X.v =
    Quad.ofPair (U.cast X.size_eq) (current (PairConcrete.aC X.T) hG (U.cast X.size_eq))
  /-- The expansions of `H`, `H₀` and `G̃` at this quadruple. -/
  expands : X.toParameterFieldData.Expands
  /-- The torus of the old sequence has `m_𝕋 ≥ 2`, as at a step of the walks
  (`IsWalkStep.two_le_mT`): the lattices of all the levels have at least `4h + 4` sites. -/
  two_le_mT : 2 ≤ X.T.mT
  /-- The Dirichlet domain is the torus. -/
  domain : X.ΩD = Set.univ

/-- **On the grid of a step the decay of the field is at most `ω_M`** (Core
`eq:parameter-step-field`, `def:parameter-operators`(i), `def:step-setting`): on the grid of the
walks of the old sequence of a sequence of domains with the separation `R ≥ 27`, at the block size
`M = L^e`, the separation product of the walk sequence is `R M ≥ 27 M`
(`StepLocalisationGrid.ofDomainSeq_separation`), so the factor `exp(-½ δ R_w M_w)` of
`LocalisationChart.yNorm_increment_le` is at most `ω_M = e^{-(27/2) δ M}`. -/
theorem StepLocalisationGrid.exp_neg_separation_le {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    [NeZero R] {D : DomainSeq S e he R} {n p w : ℕ} {hn : n ≤ S.k} {hp : p + n ≤ S.mT + S.k}
    {hw : w ≤ e} {g : StepLocalisationGrid S p hn (S.grid (p + n) hp)}
    (hg : g = StepLocalisationGrid.ofDomainSeq D hn hw hp) (hR : 27 ≤ R) {δ : ℝ} (hδ : 0 ≤ δ) :
    Real.exp (-(1 / 2 * δ * ((g.T.R * g.T.L ^ g.T.mM : ℕ) : ℝ))) ≤
      Real.exp (-(27 / 2 * δ * ((S.L ^ e : ℕ) : ℝ))) := by
  subst hg
  change Real.exp (-(1 / 2 * δ *
    (((StepLocalisationGrid.ofDomainSeq D hn hw hp).T.R * S.L ^ w : ℕ) : ℝ))) ≤ _
  rw [StepLocalisationGrid.ofDomainSeq_separation]
  exact exp_neg_half_mul_cast_mul_le hδ hR _

section StepSetting

variable [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {a₀v a₁v B₃ ε₁ c : ℝ}
  {Mc n eMc : ℕ} {V : Data G S}

/-- **The chart of the field with parameters in the setting of a step** (Core `def:step-setting`,
`def:parameter-operators`, `lem:background-admissible`, `prop:parameter-field`; [WL]
`sec:localisation-expansion`): for constants of the walks which supply the families
(`LocalisationWalkConstants.Supplies`) and admit the background with the threshold `c`
(`LocalisationWalkConstants.AdmitsBackground`), in the setting of a step of the order `n < k` with
`L ≤ M_c`, at a block size `M = L^e` of `def:block-size` for `κ ≥ 1`, with the regularity constant
`max(B₃, 0) ε₁ ≤ c` of the background and a radius `γ` of the second entry as in
`eq:background-admissible`, there is, for every selection `E` of bonds of `T^{(n)}`, a chart of the
field with parameters on the grid `π_n` of side `M a_n`, whose grid is that of the old sequence at
the block size `M_w` of the walks (`StepLocalisationGrid.ofDomainSeq`), at the background
`U_{n+1}` of the step for the transport rule `𝔱` (`LocalisationChart.AtBackground`). -/
theorem LocalisationWalkConstants.Supplies.exists_localisationChart [ConnectedSpace G.carrier]
    {W : LocalisationWalkConstants L} (hf : W.Supplies hG) (ha : W.AdmitsBackground hG c)
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hL : S.L = L) (hn : n < S.k)
    (hLMc : S.L ≤ Mc) (𝔱 : TransportRule G S) {κ : ℝ} (hκ : 1 ≤ κ)
    (hblock : (W.data eMc).IsBlockSize κ (L ^ e)) (hc : max B₃ 0 * ε₁ ≤ c) {γ : ℝ}
    (hγ : 0 < γ) (hγ₀ : γ ≤ W.γ₀) (hγc : γ * Real.exp (112 * κ) ≤ W.c₁₂)
    (hγb : (L : ℝ) ^ 3 * (max B₃ 0 * ε₁) < γ) (E : Finset (Fin 4 × Site (S.cellNum n))) :
    ∃ (hw : W.w ≤ e) (X : LocalisationChart S e hn.le (S.grid (e + n) (by omega)) hG κ E),
      X.toStepLocalisationGrid = StepLocalisationGrid.ofDomainSeq D hn.le hw (by omega) ∧
      X.AtBackground W (D.stepBackground hr hG 𝔱 a₀v a₁v V) := by
  let A := D.reblock (e - 1) (Nat.sub_le e 1)
  have hb := W.walkBlock_mul_le hblock
  have hs := hset.isWalkStep_reblock hL hn hb
  have hw : W.w ≤ e - 1 := hs.mw_le_mM
  let g := StepLocalisationGrid.ofDomainSeq A hn.le hw (p := e) (by omega)
  have hg : g = StepLocalisationGrid.ofDomainSeq D hn.le (hw.trans (Nat.sub_le e 1)) (by omega) :=
    StepLocalisationGrid.ofDomainSeq_reblock D hn.le _ (Nat.sub_le e 1) hw
  have hprod : 27 * L ^ e ≤ g.T.R * g.T.L ^ g.T.mM := by
    have h := StepLocalisationGrid.ofDomainSeq_separation D hn.le (hw.trans (Nat.sub_le e 1))
      (p := e) (by omega)
    rw [← hg] at h
    change _ ≤ g.T.R * S.L ^ W.w
    rw [h, ← hL]
    exact Nat.mul_le_mul_right _ hset.twentySeven_le_R
  have hRsf : W.P.size.R_sf ≤ g.T.R := hs.le_walkR hw (retained_base_cells hw)
  have hest := W.estimates (T := g.T) hL rfl hRsf hprod hκ hblock
  have hM : 12 ≤ g.T.L ^ g.T.mM := W.twelve_le_walkSeq hs hw
  have hR : 12 * g.T.L ≤ g.T.R := W.twelve_mul_le_walkSeq_R hs hw
  have hD : GridDirichlet g.T hM hR Set.univ := Or.inl rfl
  obtain ⟨hu, hadm⟩ := hset.walkConfig_admissible_stepBackground_reblock hL hn hLMc 𝔱 ha hb hc
    hγb hw hM hR hD
  have hreg := hset.regularField_stepBackground_reblock hLMc 𝔱 (Nat.sub_le e 1)
  have hJ := current_lieC_of_G (hG := hG) g.T G.isClosed_mats G.isConnected_carrier hreg.1
  obtain ⟨X, hθ, hc₁₂, hC, hΦ, hexp, hΩD⟩ := hf hs hw hest g.hmn (zero_le_one.trans hκ) hγ hγ₀ hγc
    hM hR hD _ _ hJ hu hadm
  exact ⟨hw.trans (Nat.sub_le e 1), { toStepLocalisationGrid := g, toParameterFieldData := X },
    hg, hθ, hc₁₂, hC, hΦ, hexp, hs.two_le_mT, hΩD⟩

end StepSetting

variable [CompactSpace G.carrier] in
/-- **The chart of the field with parameters in the setting of a step, with its numbers** (Core
`def:block-size`, `lem:background-admissible`, `eq:background-admissible`,
`prop:parameter-field`(i), `thm:critical`(iii)): for a connected `G` and an odd `L ≥ 28` there are
constants `W` of the walks which supply the families and whose block exponent carries a uniform
family of critical balls (`HasCriticalBalls`, `exists_criticalBall`), and for each `κ₁` a block
size `M_*(κ₁) ≥ L` (the larger of `L` and the `M_*(κ₁)` of `def:block-size` for the data of `W`
with `M_c = 1`, so `M ≥ L²` in place of `M ≥ L²M_c`), with the following property.  For every
`B₃`, every `κ₁ ≥ 1` and every block size `M = L^e ≥ M_*(κ₁)` there is `ε₀ > 0` such that in the
setting of a step of the order `n < k`, for any logarithm radius `r_G` and numbers `a^v_0, a^v_1`,
with `M_c = M_*(κ₁)` and `ε₁ ≤ ε₀`, for every
transport rule `𝔱` and every selection `E` of bonds of `T^{(n)}`, the chart of
`Supplies.exists_localisationChart` exists at the background `U_{n+1}` of the step.  The radius of
the second entry is `γ = min(γ₀, c₁₂ e^{-112κ₁})`, and `ε₀` makes `max(B₃, 0) ε₁` at most the
threshold `c` of `lem:background-admissible` and `L³ max(B₃, 0) ε₁ < γ`
(`eq:background-admissible`). -/
theorem LocalisationWalkConstants.exists_supplies_and_localisationChart [ConnectedSpace G.carrier]
    (hG : G.LieInput) (hL : 28 ≤ L) (hodd : Odd L) :
    ∃ W : LocalisationWalkConstants L, W.Supplies hG ∧ (∃ ρ, HasCriticalBalls hG L W.w ρ) ∧
      ∃ Mstar : ℝ → ℕ, (∀ κ₁, L ≤ Mstar κ₁) ∧
      ∀ (B₃ κ₁ : ℝ), 1 ≤ κ₁ → ∀ e : ℕ, Mstar κ₁ ≤ L ^ e → ∃ ε₀ > (0 : ℝ),
      ∀ {r : ℝ} (hr : G.IsLogRadius r) {S : Scales}, S.L = L → ∀ {he : e ≤ S.mT} {R : ℕ}
        [NeZero R] {D : DomainSeq S e he R} {a₀v a₁v : ℝ} {n : ℕ} (hn : n < S.k) {V : Data G S}
        {ε₁ : ℝ}, D.IsStepSetting hr hG a₀v a₁v B₃ (Mstar κ₁) n V ε₁ → ε₁ ≤ ε₀ →
        ∀ (𝔱 : TransportRule G S) (E : Finset (Fin 4 × Site (S.cellNum n))),
        ∃ (hw : W.w ≤ e) (X : LocalisationChart S e hn.le (S.grid (e + n) (by omega)) hG κ₁ E),
          X.toStepLocalisationGrid = StepLocalisationGrid.ofDomainSeq D hn.le hw (by omega) ∧
          X.AtBackground W (D.stepBackground hr hG 𝔱 a₀v a₁v V) := by
  -- the constants of the walks, with the walk exponent above the two cutoffs and carrying a
  -- uniform family of critical balls (`thm:critical`(iii))
  obtain ⟨l, hl⟩ := hodd
  let R₀ := Lattices.SeqDom.torus L ⟨l, hl⟩ (by omega)
  obtain ⟨w₁, ha⟩ := exists_admitsBackground hG R₀ hL
  obtain ⟨m, hm⟩ := exists_localisationWalkConstants_supplies hG R₀ hL
  obtain ⟨w, ρ, hw, hballs⟩ := exists_criticalBall hG L (max m w₁)
  obtain ⟨W, hWw, hf⟩ := hm w ((le_max_left _ _).trans hw)
  obtain ⟨c, hc, hadm⟩ := ha W (hWw ▸ (le_max_right _ _).trans hw)
  -- the block size above `L` and the `M_*(κ₁)` of `def:block-size` for the data of `W`
  refine ⟨W, hf, ⟨ρ, hWw ▸ hballs⟩, fun κ ↦ max L ((W.data 0).Mstar κ), fun κ ↦ le_max_left _ _,
    ?_⟩
  intro B₃ κ₁ hκ₁ e he
  -- the radius `γ` of the second entry and the bound `ε₀`
  set γ := min W.γ₀ (W.c₁₂ * Real.exp (-(112 * κ₁))) with hγ
  have hγ0 : 0 < γ := lt_min W.γ₀_pos (mul_pos W.c₁₂_pos (Real.exp_pos _))
  have hL3 : (0 : ℝ) < (L : ℝ) ^ 3 := by positivity
  have hB : 0 < max B₃ 0 + 1 := by positivity
  refine ⟨min c (γ / (2 * (L : ℝ) ^ 3)) / (max B₃ 0 + 1), by positivity, ?_⟩
  intro r hr S hSL he' R _ D a₀v a₁v n hn V ε₁ hset hε 𝔱 E
  have hα : max B₃ 0 * ε₁ ≤ min c (γ / (2 * (L : ℝ) ^ 3)) := by
    have h1 := (le_div_iff₀ hB).1 hε
    have h2 := hset.nonneg
    nlinarith [le_max_right B₃ 0]
  have hblock : (W.data 0).IsBlockSize κ₁ (L ^ e) := ⟨⟨e, rfl⟩, (le_max_right _ _).trans he⟩
  refine hf.exists_localisationChart hadm hset hSL hn (hSL ▸ le_max_left _ _) 𝔱 hκ₁ hblock
    (hα.trans (min_le_left _ _)) hγ0 (min_le_left _ _) ?_ ?_ E
  · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  · calc (L : ℝ) ^ 3 * (max B₃ 0 * ε₁) ≤ (L : ℝ) ^ 3 * (γ / (2 * (L : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_left (hα.trans (min_le_right _ _)) hL3.le
      _ = γ / 2 := by field_simp
      _ < γ := half_lt_self hγ0

end CoreLean.WilsonLoop

end
