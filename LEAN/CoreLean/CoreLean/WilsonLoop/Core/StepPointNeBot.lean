import CoreLean.WilsonLoop.Core.AxialTransport
import CoreLean.WilsonLoop.Core.Minimiser
import CoreLean.WilsonLoop.Core.SequenceTruncate
import CoreLean.WilsonLoop.Core.StepPoint
import CoreLean.WilsonLoop.Lattice.TrivialPlaquettes

/-!
# Steps exist — the filters of the steps with small data are nontrivial

The statements about the steps of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:step-setting`) are stated as `∀ᶠ p in F, P p` for the filters `StepPoint.smallSteps`,
`StepPoint.smallRegularSteps` and `StepPoint.blockSmallSteps` (`Core/StepPoint.lean`), often with
the premise `p.𝔱 = TransportRule.mean p.S hr hG` that the step uses the mean transports.  Such a
statement says nothing if the filter, restricted to the points with that rule, is `⊥`.  This file
shows that the three filters, restricted to the points with any given transport rule, are
nontrivial for the Core's standing assumptions (an odd `L ≥ 3` and a compact connected `G`): for
every rule, every number `α > 0` and every bound `M_c` of the block size there is a step with that
rule in the setting of `def:step-setting` with small data.  The witness is the torus sequence
`𝕋 = Ω_1` of one step (`DomainSeq.torus`) with the trivial data `V_j = 1`, at the numbers of
`thm:minimiser` (`exists_isMinimalOrbit`, whose minimal orbit the setting of a step asks).

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.isRegularData_torus_one`: the trivial data are regular with the
  constant `0` on the torus sequence.
* `CoreLean.WilsonLoop.StepPoint.exists_isStepSetting`: for every rule `𝔱`, every `M_c` and
  `α > 0` there is a point of a step with the rule `𝔱` in the setting of a step for `M_c` with
  `1 ≤ B₃`, `2 B₃ a^v_1 ≤ α` and `ε₁ = 0`.
* `CoreLean.WilsonLoop.StepPoint.smallSteps_inf_rule_neBot`,
  `CoreLean.WilsonLoop.StepPoint.smallRegularSteps_inf_rule_neBot`,
  `CoreLean.WilsonLoop.StepPoint.blockSmallSteps_inf_rule_neBot`: the three filters restricted to
  the points with a given rule are nontrivial; `StepPoint.smallSteps_neBot`,
  `StepPoint.smallRegularSteps_neBot`, `StepPoint.blockSmallSteps_neBot`: so are the filters.

## Implementation notes

* **The dependence on `thm:minimiser`.**  The setting of a step contains the minimal orbit of
  `thm:minimiser` (`DomainSeq.IsStepSetting.minimalOrbit`), so the nontriviality rests on
  `exists_isMinimalOrbit` (`thm:minimiser`) and on what that theorem rests on.

## References

* Core, `def:step-setting`, `def:sequence`, `def:regular-data`, `thm:minimiser`,
  `thm:small-field-step` (the torus setting).
-/

open Finset Filter

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

namespace DomainSeq

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}

/-- **The trivial data are regular on the torus sequence** (Core, `def:regular-data`): on the
torus sequence `𝕋 = Ω_1 = ⋯ = Ω_p` (`DomainSeq.torus`) the data `V_j = 1` are regular on every
set `W` with the constant `0`.  On the layers up to the order `p` the data of the plaquettes are
the data themselves, whose plaquettes are trivial; beyond `p` there are no layer plaquettes. -/
theorem isRegularData_torus_one (p : ℕ) (hp : p ≤ S.k) (W : Finset (Site S.size)) :
    IsRegularData hr (torus S e he R p hp) W (1 : Data G S) 0 := by
  intro j hj q hq _
  have hjp : j ≤ p := by
    by_contra h
    obtain ⟨x, -, hx⟩ := ((mem_layerPlaquettes _).1 hq).2.1
    rw [torus_Ω_of_lt (Nat.lt_of_not_ge h)] at hx
    exact absurd hx (notMem_empty x)
  have h1 : dataPlaqField hr (torus S e he R p hp) (1 : Data G S) j hj = 1 := by
    cases j with
    | zero => rfl
    | succ j =>
      funext μ y
      exact dataPlaqField_apply_of_mem hr _ (1 : Data G S) hj (b := (μ, y))
        (Or.inl (by rw [torus_Ω_of_le hjp]; exact mem_univ _))
  have h1' : GField.toConfig (1 : GField G (S.cellNum j)) = 1 := by
    funext μ y
    simp [GField.toConfig]
  rw [h1, coe_plaqDev, h1', plaq_one, Units.val_one, sub_self, SupportCont.hs_zero]

end DomainSeq

namespace StepPoint

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
  (hG : G.LieInput)

/-- **Steps with small data exist, for every transport rule** (Core, `def:step-setting`,
`thm:minimiser`): for a connected `G`, an odd `L ≥ 3`, a transport rule `𝔱 S` for each scales
`S`, every bound `M_c` of the block size and every `α > 0`, there is a point `p` of a step with
the scale factor `L` and the rule `p.𝔱 = 𝔱 p.S`, in the setting of a step for `M_c`
(`StepPoint.IsStepSetting`), with `1 ≤ B₃`, `2 B₃ a^v_1 ≤ α` and data regular with the constant
`ε₁ = 0`: the torus sequence of one step (`DomainSeq.torus`) with a block size
`M = L^e ≥ max {M₁, M_c}`, the trivial data, and the numbers of `exists_isMinimalOrbit` with
`a^v_1` reduced to `α/(2B₃)`.  The setting of a step does not involve the rule, which the Core
fixes to the mean rule (`TransportRule.mean`) in the step. -/
theorem exists_isStepSetting (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    {L : ℕ} (hL : 3 ≤ L) (hodd : Odd L) (𝔱 : ∀ S : Scales, TransportRule G S) (Mc : ℕ) {α : ℝ}
    (hα : 0 < α) :
    ∃ p : StepPoint G, p.S.L = L ∧ p.𝔱 = 𝔱 p.S ∧ p.IsStepSetting hr hG Mc ∧ 1 ≤ p.B₃ ∧
      2 * p.B₃ * p.a₁v ≤ α ∧ p.ε₁ = 0 := by
  obtain ⟨K, -, -, -, hK⟩ :=
    exists_isMinimalOrbit hr hG hconn hL 0 0 (fun _ _ ↦ 1) fun _ _ ↦ one_pos
  set e := K.eM₁ + Mc
  let S : Scales :=
    { L := L, odd_L := hodd, three_le_L := hL, k := 1, mT := e + 3, one_le_mT := by omega }
  have he : e ≤ S.mT := Nat.le_add_right _ _
  set R := max K.R₂ 27
  have : NeZero R := ⟨by omega⟩
  let D := DomainSeq.torus S e he R 1 le_rfl
  have hL0 : 0 < L := by omega
  have hpow : L ^ K.eM₁ ≤ L ^ e := Nat.pow_le_pow_right hL0 (Nat.le_add_right _ _)
  have hfit : D.FitsBlock L K.eM₁ K.R₂ := by
    refine ⟨rfl, Nat.le_add_right _ _, Nat.mul_le_mul (le_max_left _ _) hpow, ?_⟩
    have h27 : 27 ≤ L ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left hL 3)
    have hp : 0 < L ^ K.eM₁ := pow_pos hL0 _
    calc 10 * L ^ K.eM₁ < L ^ K.eM₁ * L ^ 3 := by nlinarith
      _ = L ^ (K.eM₁ + 3) := (pow_add _ _ _).symm
      _ ≤ L ^ (e + 3) := Nat.pow_le_pow_right hL0 (by omega)
  have hmo := hK D hfit (by change K.eM₁ ≤ e + 3 + 1; omega) (DomainSeq.Support.univ D _ _ _)
  have hB₀ : 0 < K.B₃ := zero_lt_one.trans_le K.one_le_B₃
  set a₁ := min K.a₁v (α / (2 * K.B₃))
  have ha₁ : 0 < a₁ := lt_min K.a₁v_pos (by positivity)
  let p : StepPoint G :=
    { S := S, e := e, e_le_mT := he, R := R, D := D, 𝔱 := 𝔱 S, n := 0, succ_le_k := le_rfl,
      V := 1, a₀v := K.a₀v, a₁v := a₁, B₃ := K.B₃, ε₁ := 0 }
  have hset : p.IsStepSetting hr hG Mc :=
    { twentySeven_le_R := le_max_right _ _
      blockSize_le := (Nat.lt_pow_self (by omega : 1 < L)).le.trans
        (Nat.pow_le_pow_right hL0 (Nat.le_add_left _ _))
      Ω_eq_empty := DomainSeq.torus_Ω_of_lt (hp := le_rfl) (by norm_num)
      minimalOrbit := hmo.mono (min_le_left _ _) le_rfl
      nonneg := le_rfl
      four_mul_le := by simpa [p] using ha₁.le
      isRegularData := DomainSeq.isRegularData_torus_one hr 1 le_rfl _ }
  refine ⟨p, rfl, rfl, hset, K.one_le_B₃, ?_, rfl⟩
  have h := min_le_right K.a₁v (α / (2 * K.B₃))
  rw [le_div_iff₀ (by positivity)] at h
  dsimp only [p]
  linarith

variable {hr hG}

/-- **The steps with small data and a given transport rule exist** (Core, `def:step-setting`):
for a connected `G`, an odd `L ≥ 3` and a transport rule `𝔱 S` for each scales `S`, the points of
`StepPoint.smallSteps hr hG L` whose rule is `𝔱` form a nontrivial filter.  So the statements
`∀ᶠ p in smallSteps hr hG L, p.𝔱 = 𝔱 p.S → P p`, as those of the mean rule
`𝔱 S = TransportRule.mean S hr hG` of the step, are not vacuous.  It rests on
`exists_isMinimalOrbit` (`thm:minimiser`), whose minimal orbit the setting of a step asks. -/
theorem smallSteps_inf_rule_neBot
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) {L : ℕ} (hL : 3 ≤ L)
    (hodd : Odd L) (𝔱 : ∀ S : Scales, TransportRule G S) :
    (smallSteps hr hG L ⊓ 𝓟 {p | p.𝔱 = 𝔱 p.S}).NeBot :=
  ((hasBasis_smallSteps hr hG L).inf_principal _).neBot_iff.2 fun hα ↦
    let ⟨p, hS, h𝔱, hset, hB, hα', _⟩ := exists_isStepSetting hr hG hconn hL hodd 𝔱 L hα
    ⟨p, ⟨hS, L, hset, hS.le, hB, hα'⟩, h𝔱⟩

/-- **The steps with small data exist** (Core, `def:step-setting`): for a connected `G` and an
odd `L ≥ 3` the filter `StepPoint.smallSteps hr hG L` is nontrivial
(`smallSteps_inf_rule_neBot`). -/
theorem smallSteps_neBot (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    {L : ℕ} (hL : 3 ≤ L) (hodd : Odd L) : (smallSteps hr hG L).NeBot :=
  haveI := smallSteps_inf_rule_neBot (hr := hr) (hG := hG) hconn hL hodd (TransportRule.ax G)
  NeBot.mono this inf_le_left

/-- **The steps with small regular data and a given transport rule exist**: for a connected `G`,
an odd `L ≥ 3` and a transport rule `𝔱 S` for each scales `S`, the points of
`StepPoint.smallRegularSteps hr hG L` whose rule is `𝔱` form a nontrivial filter
(`smallSteps_inf_rule_neBot`, `smallSteps_le_smallRegularSteps`). -/
theorem smallRegularSteps_inf_rule_neBot
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) {L : ℕ} (hL : 3 ≤ L)
    (hodd : Odd L) (𝔱 : ∀ S : Scales, TransportRule G S) :
    (smallRegularSteps hr hG L ⊓ 𝓟 {p | p.𝔱 = 𝔱 p.S}).NeBot :=
  haveI := smallSteps_inf_rule_neBot (hr := hr) (hG := hG) hconn hL hodd 𝔱
  NeBot.mono this (inf_le_inf_right _ smallSteps_le_smallRegularSteps)

/-- **The steps with small regular data exist**: for a connected `G` and an odd `L ≥ 3` the
filter `StepPoint.smallRegularSteps hr hG L` is nontrivial. -/
theorem smallRegularSteps_neBot
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) {L : ℕ} (hL : 3 ≤ L)
    (hodd : Odd L) : (smallRegularSteps hr hG L).NeBot :=
  haveI := smallSteps_neBot (hr := hr) (hG := hG) hconn hL hodd
  NeBot.mono this smallSteps_le_smallRegularSteps

/-- **The steps with data small on the scale of the blocks and a given transport rule exist**:
for a connected `G`, an odd `L ≥ 3` and a transport rule `𝔱 S` for each scales `S`, the points of
`StepPoint.blockSmallSteps hr hG L` whose rule is `𝔱` form a nontrivial filter: for every
`a₉ > 0` and `M_c ≥ L` there is a step in the setting of a step for `M_c` with the rule `𝔱` and
`ε₁ = 0` (`exists_isStepSetting`). -/
theorem blockSmallSteps_inf_rule_neBot
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) {L : ℕ} (hL : 3 ≤ L)
    (hodd : Odd L) (𝔱 : ∀ S : Scales, TransportRule G S) :
    (blockSmallSteps hr hG L ⊓ 𝓟 {p | p.𝔱 = 𝔱 p.S}).NeBot :=
  ((hasBasis_blockSmallSteps hr hG L).inf_principal _).neBot_iff.2 fun {i} hi ↦
    let ⟨p, hS, h𝔱, hset, _, _, hε⟩ := exists_isStepSetting hr hG hconn hL hodd 𝔱 i.2 one_pos
    ⟨p, ⟨hS, hset, by rw [hε, mul_zero]; exact hi.1.le⟩, h𝔱⟩

/-- **The steps with data small on the scale of the blocks exist**: for a connected `G` and an
odd `L ≥ 3` the filter `StepPoint.blockSmallSteps hr hG L` is nontrivial
(`blockSmallSteps_inf_rule_neBot`). -/
theorem blockSmallSteps_neBot
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) {L : ℕ} (hL : 3 ≤ L)
    (hodd : Odd L) : (blockSmallSteps hr hG L).NeBot :=
  haveI := blockSmallSteps_inf_rule_neBot (hr := hr) (hG := hG) hconn hL hodd (TransportRule.ax G)
  NeBot.mono this inf_le_left

end StepPoint

end WilsonLoop

end CoreLean
