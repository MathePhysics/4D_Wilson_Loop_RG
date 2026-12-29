module

public import CoreLean.WilsonLoop.Core.RegularDataClosed
public import CoreLean.WilsonLoop.Core.LevelMinimiserData
public import CoreLean.WilsonLoop.Core.LocalAverages
public import CoreLean.WilsonLoop.Core.MinimalOrbitRegular
public import CoreLean.WilsonLoop.Core.StepOldData

/-!
# The old minimal configuration as a competitor of the new problem — `prop:action-fluctuation`

In the setting of a step of the order `n` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:step-setting`) the minimal configuration `U_{n+1}` of the new sequence `Ω_1 ⊃ ⋯ ⊃ Ω_{n+1}`
for the data `V` is compared with the minimal configurations `U_n(V_o')` of the old sequence
`Ω_1 ⊃ ⋯ ⊃ Ω_n` (`DomainSeq.truncate`) for the data `V_o'` which are `V` on the layers `j ≠ n` and a
field `F` on the layer `n`.  The proof of the last statement of `prop:action-fluctuation` reads:
if `F` has the data of the new sequence (it is `V_n` on the bonds of the layer `Γ_n` of the new
sequence, and its averages are `V_{n+1}` on the bonds meeting `Ω_{n+1}`), then `U_n(V_o')` has the
data `V` of the new sequence and lies in `𝔘(L³ε')` of the new sequence, so that it competes in the
problem of which `U_{n+1}` is the minimum, and `A(U_{n+1}) ≤ A(U_n(V_o'))`.

This file states the three facts for any sequence with `Ω_{n+2} = ∅`, and draws the comparison at
a step.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.eventually_isRegularData_truncate_update`: the data of the
  truncation after the order `n` with a field of the layer `n` continuous at `x₀`, regular at `x₀`
  with `ε₀ < ε`, are regular with `ε` near `x₀` (`IsRegularData.eventually_of_continuousAt`).
* `CoreLean.WilsonLoop.DomainSeq.regularFields_truncate_subset`: `𝔘(α)` of the truncation after the
  order `n` lies in `𝔘(L³α)` of a sequence with `Ω_{n+2} = ∅`.
* `CoreLean.WilsonLoop.DomainSeq.mem_fieldsWithData_of_mem_truncate_update`: a field with the data
  `V_o'` of the truncation has the data `V` of the sequence, if `F` has the data of the sequence.
* `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.action_le_action_orderBackground_update`:
  `A(U_{n+1}) ≤ A(U_n(V_o'))` at a step.

## References

* Core, `prop:action-fluctuation` (the proof of its last statement), `def:step-setting` and the
  remark after it, `def:regular-fields`, `def:regular-data`, `thm:minimiser`(i), `lem:average`(ii).
-/

@[expose] public section

open Finset

open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

/-! ### Regular data along a family -/

section Regular

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {S : Scales}
  {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {W : Finset (Site S.size)}
  {X : Type*} [TopologicalSpace X]

namespace DomainSeq

variable (D) in
/-- **The data of the truncation with a field of the layer `n` along a family are regular near
regular data** (Core, `def:regular-data`, the data `V_o'` of `prop:action-fluctuation`): for a
family `F` of fields of the layer `n` continuous at `x₀`, if the data `Function.update V n (F x₀)`
of the truncation of `D` after the order `n` are regular on `W` with the constant `ε₀ < ε`, then
so are the data `Function.update V n (F x)` with the constant `ε` for `x` near `x₀`.  The
truncation has no plaquettes of the data above the layer `n`; those of the layers `j < n` do not
read `F`, and those of the layer `n` read `F` and the fixed average `M(V_{n-1})`. -/
theorem eventually_isRegularData_truncate_update {n : ℕ} {V : Data G S}
    {F : X → GField G (S.cellNum n)} {x₀ : X} (hF : ContinuousAt F x₀) {ε₀ ε : ℝ}
    (h₀ : IsRegularData hr (D.truncate n) W (Function.update V n (F x₀)) ε₀) (hε : ε₀ < ε) :
    ∀ᶠ x in 𝓝 x₀, IsRegularData hr (D.truncate n) W (Function.update V n (F x)) ε := by
  refine IsRegularData.eventually_of_continuousAt (V := fun x ↦ Function.update V n (F x)) h₀ hε
    fun j hj ⟨p, hp⟩ ↦ ?_
  have hjn : j ≤ n := by
    obtain ⟨-, ⟨z, -, hz⟩, -⟩ := (D.truncate n).mem_layerPlaquettes.1 hp
    by_contra h
    simp [truncate_Ω_of_lt (Nat.lt_of_not_le h)] at hz
  rcases hjn.lt_or_eq with hjn | rfl
  · -- the layers `j < n` do not read the layer `n`
    have hconst : (fun x ↦ dataPlaqField hr (D.truncate n) (Function.update V n (F x)) j hj) =
        fun _ ↦ dataPlaqField hr (D.truncate n) V j hj := by
      funext x μ y
      exact dataPlaqField_apply_congr (b := (μ, y)) hj
        (fun i hi ↦ Function.update_of_ne (show i ≠ n by omega) _ _)
        (by rw [Function.update_of_ne hjn.ne])
    rw [hconst]
    exact continuousAt_const
  · -- the layer `n` reads `F` and the fixed average of the layer below
    refine continuousAt_pi.2 fun μ ↦ continuousAt_pi.2 fun y ↦ ?_
    have hFμy : ContinuousAt (fun x ↦ F x μ y) x₀ :=
      (continuous_apply y).continuousAt.comp ((continuous_apply μ).continuousAt.comp hF)
    cases j with
    | zero => simpa only [dataPlaqField, Function.update_self] using hFμy
    | succ i =>
      simp only [dataPlaqField, Function.update_self,
        Function.update_of_ne (show i ≠ i + 1 by omega)]
      split_ifs
      · exact hFμy
      · exact continuousAt_const

end DomainSeq

end Regular

/-! ### The regular fields of the truncation -/

namespace DomainSeq

section RegularFields

variable {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}

/-- **`𝔘(α)` of the old sequence lies in `𝔘(L³α)` of the new one** (Core, the proof of the last
statement of `prop:action-fluctuation`: "It lies in the set `𝔘(L³ε'_0) ⊂ 𝔘(a^v_0)` of the new
sequence, because the bounds of the index `n` on `Ω_{n+1}` are `L²` and `L³` times those of the
index `n + 1`"): for a sequence `D` with `Ω_{n+2} = ∅` and `α ≥ 0`, a field of `𝔘_W(α)` of the
truncation of `D` after the order `n` lies in `𝔘_W(L³α)` of `D`.  On the layers `j ≤ n` the
domains agree; the plaquettes and bonds in `Ω_{n+1} ⊆ Ω_n` carry the bounds of the index `n`,
`α (a₀/a_n)² = L² α (a₀/a_{n+1})²` and `α a_n⁻³ = L³ α a_{n+1}⁻³`; the domains `Ω_j`, `j ≥ n + 2`,
are empty. -/
theorem regularFields_truncate_subset (D : DomainSeq S e he R) {n : ℕ} (hΩ : D.Ω (n + 2) = ∅)
    (W : Finset (Site S.size)) (hG : G.LieInput) {α : ℝ} (hα : 0 ≤ α) :
    regularFields (D.truncate n) W hG α ⊆ regularFields D W hG (S.L ^ 3 * α) := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hL3 : α ≤ S.L ^ 3 * α := le_mul_of_one_le_left hα (one_le_pow₀ hL)
  have hempty : ∀ j, n + 2 ≤ j → D.Ω j = ∅ := fun j hj ↦
    Finset.subset_empty.1 (hΩ ▸ D.Ω_anti hj)
  have hsub : D.Ω (n + 1) ⊆ (D.truncate n).Ω n := by
    rw [truncate_Ω_of_le le_rfl]
    exact D.Ω_anti n.le_succ
  rintro U ⟨hp, hb⟩
  refine ⟨fun j hj p hpW ↦ ?_, fun j hj b hbW hbΩ ↦ ?_⟩
  · rcases lt_trichotomy j (n + 1) with hjn | rfl | hjn
    · have h := hp j hj p (by rwa [truncate_Ω_of_le (by omega)])
      exact h.trans (mul_le_mul_of_nonneg_right hL3 (sq_nonneg _))
    · have h := hp n (by omega) p (plaquettesIn_mono (Finset.inter_subset_inter_left hsub) hpW)
      rw [← S.spacing_zero_div_succ_sq_mul n] at h
      refine h.trans ?_
      have hL23 : (S.L : ℝ) ^ 2 ≤ S.L ^ 3 := pow_le_pow_right₀ hL (by norm_num)
      have hx := mul_nonneg hα (sq_nonneg (S.spacing 0 / S.spacing (n + 1)))
      nlinarith [mul_le_mul_of_nonneg_left hL23 hx]
    · rw [hempty j (by omega), Finset.inter_empty] at hpW
      exact absurd ((mem_plaquettesIn.1 hpW).2 (mem_plaqCorners_self _ _ _)) (Finset.notMem_empty _)
  · rcases lt_trichotomy j (n + 1) with hjn | rfl | hjn
    · have h := hb j hj b hbW (by rwa [truncate_Ω_of_le (by omega)])
      exact h.trans (div_le_div_of_nonneg_right hL3 (pow_nonneg (S.spacing_pos j).le 3))
    · have h := hb n (by omega) b hbW (bondsIn_mono hsub hbΩ)
      refine h.trans_eq ?_
      rw [S.spacing_succ, mul_pow]
      field_simp [(S.spacing_pos n).ne']
    · rw [hempty j (by omega)] at hbΩ
      exact absurd (mem_bondsIn.1 hbΩ).1 (Finset.notMem_empty _)

end RegularFields

/-! ### The data of the truncation -/

section Data

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {S : Scales}
  {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R}

/-- **A field with the data of the old sequence for a field of the layer `n` with the data of the
new sequence has the data of the new sequence** (Core, the proof of the last statement of
`prop:action-fluctuation`: "its averages on the layers `j < n` are `V`, on the bonds of the layer
`Γ_n` of the new sequence, which are not in `𝖻(𝒪)`, they are `V_n = V^{(n)} = V`, and on
`Γ_{n+1}` they are `M(V_n) = V`"): let `D` be a sequence with `2L ≤ RM` and `Ω_{n+2} = ∅`, and `F`
a field of `T^{(n)}` which is `V_n` on the bonds of the layer `Γ_n` of `D` and whose averages are
`V_{n+1}` on the bonds meeting `Ω_{n+1}`.  A field with the data `Function.update V n F` of the
truncation of `D` after the order `n` has the data `V` of `D`.  On `Γ_{n+1}` its average
`M^{n+1}(U) = M(M^n(U))` reads `M^n(U)` in the blocks of the bond only (`stepAverage_apply_congr`),
which lie in `Ω_n` (`bondCells_subset_Ω_pred_of_mem_bondsMeeting`), where `M^n(U) = F`. -/
theorem mem_fieldsWithData_of_mem_truncate_update (hRM : 2 * S.L ≤ R * S.L ^ e) {n : ℕ}
    (hn : n + 1 ≤ S.k) (hΩ : D.Ω (n + 2) = ∅) {V : Data G S} {F : GField G (S.cellNum n)}
    (hF : ∀ b ∈ D.layerBonds n (Nat.le_of_succ_le hn), F b.1 b.2 = V n b.1 b.2)
    (hM : ∀ b ∈ S.bondsMeeting (n + 1) hn (D.Ω (n + 1)),
      stepAverage S hr n hn F b.1 b.2 = V (n + 1) b.1 b.2)
    {U : SupportField G univ}
    (hU : U ∈ fieldsWithData hr (D.truncate n) univ (Function.update V n F)) :
    U ∈ fieldsWithData hr D univ V := by
  obtain ⟨U, rfl⟩ : ∃ U' : GField G S.size, U = SupportField.restrict univ U' :=
    ⟨U.extend 1, (SupportField.restrict_extend _ _).symm⟩
  -- the averages of the order `n` are `F` on the bonds meeting `Ω_n`
  have hUn : ∀ b ∈ S.bondsMeeting n (by omega) (D.Ω n),
      fieldAverage S hr n (by omega) U b.1 b.2 = F b.1 b.2 := fun b hb ↦ by
    have h := hU n (by omega) b ((D.truncate n).mem_layerBonds.2
      ⟨by rw [truncate_Ω_of_le le_rfl]; exact Scales.mem_bondsMeeting.1 hb,
        by simp⟩) (mem_univ _) (mem_univ _)
    rwa [SupportField.extend_restrict_univ, Function.update_self] at h
  intro j hj b hb _ _
  rw [SupportField.extend_restrict_univ]
  rcases lt_trichotomy j n with hjn | rfl | hjn
  · have h := hU j hj b (by rwa [D.truncate_layerBonds_of_lt hjn]) (mem_univ _) (mem_univ _)
    rwa [SupportField.extend_restrict_univ, Function.update_of_ne hjn.ne] at h
  · rw [hUn b (Scales.mem_bondsMeeting.2 (D.mem_layerBonds.1 hb).1), hF b hb]
  · obtain rfl : j = n + 1 := by
      by_contra hj'
      obtain ⟨hbΩ, -⟩ := D.mem_layerBonds.1 hb
      have hj : D.Ω j = ∅ := Finset.subset_empty.1 (hΩ ▸ D.Ω_anti (show n + 2 ≤ j by omega))
      simp [hj] at hbΩ
    have hbM : b ∈ S.bondsMeeting (n + 1) hn (D.Ω (n + 1)) :=
      Scales.mem_bondsMeeting.2 (D.mem_layerBonds.1 hb).1
    rw [fieldAverage_succ_eq_stepAverage, ← hM b hbM]
    refine stepAverage_apply_congr hr hn (S.isUnion_bondCells hn b) le_rfl
      (S.centre_mem_bondCells_left hn b) (S.centre_mem_bondCells_right hn b) fun c hc ↦ ?_
    have hΩn := D.bondCells_subset_Ω_pred_of_mem_bondsMeeting hRM hn hbM
    rw [mem_bondsIn, CubeGrid.mem_pointsIn] at hc
    have hcΩ : (S.cells n (by omega)).centre c.2 ∈ D.Ω n := by simpa using hΩn hc.1
    exact congrArg Subtype.val (hUn c (Scales.mem_bondsMeeting.2 (.inl hcΩ)))

end Data

/-! ### The comparison at a step -/

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
  {hG : G.LieInput} {a₀v a₁v B₃ : ℝ} {Mc n : ℕ} {V : Data G S} {ε₁ : ℝ}

/-- **The old minimal configuration for a field with the data of the new sequence competes in the
new problem** (Core, the proof of the last statement of `prop:action-fluctuation`: "Since
`U_{n+1}` is minimal in `𝔘(a^v_0) ∩ 𝔙(V)` for the new sequence (`thm:minimiser`(i)), the function
`f(B) = A(U_n(V_n)) - A(U_{n+1})` … has a minimum at `B = 0`"): in the setting of a step with
`L ≤ M_c` and `ε₁ ≤ a^v_1`, where `thm:minimiser` holds for the old sequence, let `F` be a field of
`T^{(n)}` with the data of the new sequence (`V_n` on the bonds of `Γ_n`, the averages `V_{n+1}`
on the bonds meeting `Ω_{n+1}`), such that the data `Function.update V n F` of the old sequence
are regular with a constant `0 ≤ ε ≤ a^v_1`, `L³ max(B₃, 0) ε ≤ a^v_0`.  Then
`A(U_{n+1}) ≤ A(U_n(Function.update V n F))`, for the axial gauges of any two rules.

A minimal configuration of the old sequence for these data lies in `𝔘(B₃ε)` of the old sequence
(`thm:minimiser`(i)), hence in `𝔘(L³ max(B₃, 0) ε) ⊆ 𝔘(a^v_0)` of the new one
(`regularFields_truncate_subset`), and has the data `V` of the new sequence
(`mem_fieldsWithData_of_mem_truncate_update`); it has the action of `U_n`
(`action_orderBackground_eq_of_isMinimal`), and `U_{n+1}` is minimal in the new problem
(`IsStepSetting.isMinimal_stepBackgroundField`). -/
theorem IsStepSetting.action_le_action_orderBackground_update
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hε₁ : ε₁ ≤ a₁v)
    (hold : MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃) (hn : n + 1 ≤ S.k)
    {F : GField G (S.cellNum n)}
    (hF : ∀ b ∈ D.layerBonds n (Nat.le_of_succ_le hn), F b.1 b.2 = V n b.1 b.2)
    (hM : ∀ b ∈ S.bondsMeeting (n + 1) hn (D.Ω (n + 1)),
      stepAverage S hr n hn F b.1 b.2 = V (n + 1) b.1 b.2)
    {ε : ℝ} (hε : 0 ≤ ε) (hεa : ε ≤ a₁v)
    (hreg : IsRegularData hr (D.truncate n) univ (Function.update V n F) ε)
    (hεb : S.L ^ 3 * (max B₃ 0 * ε) ≤ a₀v) (𝔱 𝔱' : TransportRule G S) :
    (CoreLean.action (stepBackgroundField hr D univ hG 𝔱 a₀v a₁v V).toConfig).re ≤
      (CoreLean.action (D.orderBackground hr hG 𝔱' a₀v a₁v n
        (Function.update V n F)).toConfig).re := by
  have hRM := hset.two_mul_L_le hLMc
  obtain ⟨U, hUreg, hUmin, -⟩ := hold.criticalOrbit _ ε hε hεa hreg
  obtain ⟨U, rfl⟩ : ∃ U' : GField G S.size, U = SupportField.restrict univ U' :=
    ⟨U.extend 1, (SupportField.restrict_extend _ _).symm⟩
  rw [action_orderBackground_eq_of_isMinimal hRM hold (hreg.mono hεa) hUmin 𝔱',
    ← SupportField.action_univ, ← SupportField.action_univ]
  refine isMinOn_iff.1 (hset.isMinimal_stepBackgroundField hLMc hε₁ 𝔱).2 _ ⟨?_, ?_⟩
  · refine regularFields_mono hεb (D.regularFields_truncate_subset hset.Ω_eq_empty univ hG
      (mul_nonneg (le_max_right _ _) hε) (regularFields_mono ?_ hUreg))
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hε
  · exact mem_fieldsWithData_of_mem_truncate_update hRM hn hset.Ω_eq_empty hF hM hUmin.1.2

end DomainSeq

end CoreLean.WilsonLoop
