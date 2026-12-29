module

public import CoreLean.WilsonLoop.Core.AxialMinimiserCovariance
public import CoreLean.WilsonLoop.Core.LevelMinimiserData
public import CoreLean.WilsonLoop.Core.StepMovedFieldLog
public import CoreLean.WilsonLoop.Core.StepUnitFormBridge

/-!
# The minimal configuration of the old sequence at the moved field — `eq:fluctuation-weight`

In the setting of a step (`def:step-setting`) the expansion `eq:fluctuation-weight` compares the
action of the minimal configuration `U_n(e^{iB'}V^{(n)})` of the old sequence `Ω_1 ⊃ ⋯ ⊃ Ω_n`, for
the data `V` with the moved field `e^{iB'}V^{(n)}` on the layer `n` (`DomainSeq.stepOldBackground`),
with the action of a configuration `U`.  The Core uses two facts (the remark after
`def:step-setting`, and the proof of `lem:deviation-test-action`, "The action and the gauge
fixing"):

* the minimal configuration of the old sequence reads the datum of the layer `n` only on the bonds
  with an end in `Ω_n`; there the moved field is `V_n` if it is `V_n` on the bonds meeting
  `Ω_{n+1}`, being `V^{(n)} = M^n(U_{n+1})` on the others, which `U_{n+1}` gives the data `V_n`;
* a configuration critical for the old sequence and the data `V` is, by `thm:minimiser`(ii), in the
  orbit under `𝒢_𝐁` of the minimal one, and has its action.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.action_eq_of_mem_orbit_detGauges`: the action is constant on the
  orbits of `𝒢_𝐁` (`lem:action`(ii)).
* `CoreLean.WilsonLoop.IsCritical.action_stepBackgroundField_eq`: under `thm:minimiser`, a
  critical configuration of the torus has the action of the minimal configuration in the axial
  gauge, being in its `𝒢_𝐁`-orbit (`IsCritical.restrict_stepBackgroundField_mem_orbit`,
  `Core/TorusComparison.lean`).
* `CoreLean.WilsonLoop.DomainSeq.stepMovedField_apply_of_notMem`: off the bonds meeting
  `Ω_{n+1}` the moved field is `V^{(n)}`.
* `CoreLean.WilsonLoop.DomainSeq.orderBackground_update_eq`: `U_p(V)` reads the datum of the
  order `p` on the bonds with an end in `Ω_p` only.
* `CoreLean.WilsonLoop.DomainSeq.orderBackground_zero_eq_of_mem_fieldsWithData`: at the order `0`
  a field with the data is `U_0(V) = V_0`.
* `CoreLean.WilsonLoop.DomainSeq.action_orderBackground_eq_of_isCritical`,
  `CoreLean.WilsonLoop.DomainSeq.action_orderBackground_eq_of_isMinimal`: every critical (minimal)
  configuration of `Ω_1 ⊃ ⋯ ⊃ Ω_p` has the action of `U_p(V)`.
* `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.action_stepOldBackground_eq`: if the moved field
  is `V_n` on the bonds meeting `Ω_{n+1}`, then `A(U_n(e^{iB'}V^{(n)})) = A(U)` for every
  configuration `U` critical for the old sequence and the data `V`.

## References

* Core, `def:step-setting` and the remark after it, `eq:fluctuation-weight`, `thm:minimiser`(ii),
  `lem:action`(ii); the proof of `lem:deviation-test-action`, "The action and the gauge fixing".
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

/-! ### The action on the orbits of `𝒢_𝐁` -/

section Orbit

variable {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
  {D : DomainSeq S e he R} {W : Finset (Site S.size)}

/-- **The action is constant on the orbits of `𝒢_𝐁`** (Core, `lem:action`(ii)): the elements of
`𝒢_𝐁` are gauge transformations. -/
theorem DomainSeq.action_eq_of_mem_orbit_detGauges {U U' : SupportField G W}
    (h : U' ∈ MulAction.orbit (D.detGauges G) U) : U'.action = U.action := by
  obtain ⟨u, -, rfl⟩ := DomainSeq.mem_orbit_detGauges_iff.1 h
  exact SupportField.action_gauge U u

variable [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)

/-- **A field has its averages as data, on the torus** (Core, `def:regular-fields`; the data
`V'_0 = M^j(U)` of `prop:comparison`(i)): the restriction of `U` to the torus lies in `𝔙(M(U))` for
every sequence, the data `Data.averages` being `M^j(U)` on every layer. -/
theorem DomainSeq.restrict_univ_mem_fieldsWithData_averages (D : DomainSeq S e he R)
    (U : GField G S.size) :
    SupportField.restrict univ U ∈ fieldsWithData hr D univ (Data.averages hr U) := by
  intro j hj b _ _ _
  rw [SupportField.extend_restrict_univ, Data.averages_apply_of_le hr U hj]

variable {hr} [NeZero R] {hG : G.LieInput} {a₀v a₁v B₃ : ℝ}

/-- **A critical configuration has the action of the minimiser** (Core, `thm:minimiser`(ii) with
`lem:action`(ii)): `restrict_stepBackgroundField_mem_orbit`, the action being constant on the
orbits of `𝒢_𝐁`. -/
theorem IsCritical.action_stepBackgroundField_eq (hRM : 2 * S.L ≤ R * S.L ^ e)
    (H : MinimalOrbit hr D univ hG a₀v a₁v B₃) {V : Data G S} {ε₁ : ℝ} (hε₁₀ : 0 ≤ ε₁)
    (hε₁ : ε₁ ≤ a₁v) (hV : IsRegularData hr D univ V ε₁) {U : GField G S.size}
    (hU : IsCritical hr D univ hG a₀v V (SupportField.restrict univ U)) (𝔱 : TransportRule G S) :
    (CoreLean.action (stepBackgroundField hr D univ hG 𝔱 a₀v a₁v V).toConfig).re =
      (CoreLean.action U.toConfig).re := by
  rw [← SupportField.action_univ, ← SupportField.action_univ]
  exact DomainSeq.action_eq_of_mem_orbit_detGauges
    (hU.restrict_stepBackgroundField_mem_orbit hRM H hε₁₀ hε₁ hV 𝔱)

end Orbit

/-! ### The data of the old sequence at the moved field -/

namespace DomainSeq

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
  {hG : G.LieInput} {𝔱 : TransportRule G S} {a₀v a₁v : ℝ} {n : ℕ} {hn : n + 1 ≤ S.k}
  {V : Data G S}

/-- **Off the bonds meeting `Ω_{n+1}` the moved field is `V^{(n)}`** (Core, `eq:fluctuation-weight`,
`thm:fluctuation-coordinates`): the coordinates move the bonds `𝖻'` of the step only, which are the
bonds of `T^{(n)}` meeting `Ω_{n+1}` (`fine_stepCoordinateSets`). -/
theorem stepMovedField_apply_of_notMem (g : ℝ) (A : D.StepFluct hG n hn)
    {b : Fin 4 × Site (S.cellNum n)} (hb : b ∉ S.bondsMeeting n (by omega) (D.Ω (n + 1))) :
    D.stepMovedField hr hG 𝔱 a₀v a₁v n hn V g A b.1 b.2 =
      evaluationField hr D univ hG 𝔱 a₀v a₁v n hn V b.1 b.2 := by
  rw [← D.unitBond_mem_fine_stepCoordinateSets_iff hn] at hb
  rw [stepMovedField, GField.cast_apply_eq, GField.glue_of_notMem hb, stepReference,
    GField.cast_apply_eq, Site.cast_cast, Site.cast_rfl]

variable {a₀v a₁v B₃ : ℝ} {Mc : ℕ} {ε₁ : ℝ}

/-- **On the bonds of the layer `n` the moved field is the datum `V_n`** (Core, `def:step-setting`,
"`U_{n+1}` reproduces its data"): in the setting of a step with `L ≤ M_c` and `ε₁ ≤ a^v_1`, the
bonds of `Γ_n` do not meet `Ω_{n+1}`, where the moved field is `V^{(n)} = M^n(U_{n+1})`
(`stepMovedField_apply_of_notMem`), and `M^n(U_{n+1}) = V_n` on them. -/
theorem IsStepSetting.stepMovedField_apply_of_mem_layerBonds
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hε₁ : ε₁ ≤ a₁v)
    (𝔱 : TransportRule G S) (g : ℝ) (A : D.StepFluct hG n hn) {b : Fin 4 × Site (S.cellNum n)}
    (hb : b ∈ D.layerBonds n (by omega)) :
    D.stepMovedField hr hG 𝔱 a₀v a₁v n hn V g A b.1 b.2 = V n b.1 b.2 := by
  have hb' : b ∉ S.bondsMeeting n (by omega) (D.Ω (n + 1)) := by
    rw [Scales.mem_bondsMeeting, not_or]
    exact (D.mem_layerBonds.1 hb).2
  rw [stepMovedField_apply_of_notMem g A hb', evaluationField_eq_fieldAverage,
    hset.fieldAverage_stepBackgroundField hLMc hε₁ 𝔱 _ hb]

omit [NeZero R] in
/-- **`U_p(V)` reads the datum of the order `p` on the bonds with an end in `Ω_p` only** (Core,
`def:regular-data`, `def:regular-fields`(ii), `def:minimal`): the bonds of the layer `p` of the
sequence `Ω_1 ⊃ ⋯ ⊃ Ω_p` are those with an end in `Ω_p`, and the regularity of the data reads `V_p`
on them only; at the order `0`, `Ω_0` is the torus. -/
theorem orderBackground_update_eq {p : ℕ} (hp : p ≤ S.k) {F : GField G (S.cellNum p)}
    (h : ∀ b : Fin 4 × Site (S.cellNum p), (S.cells p hp).centre b.2 ∈ D.Ω p ∨
      (S.cells p hp).centre (b.2 + unit _ b.1) ∈ D.Ω p → F b.1 b.2 = V p b.1 b.2) :
    D.orderBackground hr hG 𝔱 a₀v a₁v p (Function.update V p F) =
      D.orderBackground hr hG 𝔱 a₀v a₁v p V := by
  rcases p with _ | p
  · have hF : F = V 0 := by
      funext μ x
      exact h (μ, x) (.inl (by rw [D.Ω_zero]; exact mem_univ _))
    rw [hF, Function.update_eq_self]
  have hlt : ∀ i < p + 1, Function.update V (p + 1) F i = V i := fun i hi ↦
    Function.update_of_ne (by omega) _ _
  have hΩ : (D.truncate (p + 1)).Ω (p + 1) = D.Ω (p + 1) := by simp [truncate]
  -- the data agree on the bonds of the layers of `Ω_1 ⊃ ⋯ ⊃ Ω_{p+1}`
  have hlayer : ∀ j (hj : j ≤ S.k), ∀ b ∈ (D.truncate (p + 1)).layerBonds j hj,
      Function.update V (p + 1) F j b.1 b.2 = V j b.1 b.2 := by
    intro j hj b hb
    rcases eq_or_ne j (p + 1) with rfl | hj'
    · rw [Function.update_self]
      exact h b (by rw [← hΩ]; exact ((truncate D (p + 1)).mem_layerBonds.1 hb).1)
    · rw [Function.update_of_ne hj']
  -- and on the plaquettes of the layers
  have hreg : ∀ ε, IsRegularData hr (D.truncate (p + 1)) univ (Function.update V (p + 1) F) ε ↔
      IsRegularData hr (D.truncate (p + 1)) univ V ε := fun ε ↦ by
    refine isRegularData_congr fun j hj q hq ↦ ?_
    have hjp : j ≤ p + 1 := by
      obtain ⟨-, ⟨x, -, hx⟩, -⟩ := (D.truncate (p + 1)).mem_layerPlaquettes.1 hq
      by_contra hjp
      simp [truncate, show ¬ j ≤ p + 1 from hjp] at hx
    intro b _
    rcases hjp.lt_or_eq with hjp | rfl
    · exact dataPlaqField_apply_congr hj (fun i hi ↦ hlt i (by omega))
        (by rw [Function.update_of_ne (by omega)])
    · simp only [dataPlaqField, hlt p (by omega)]
      split_ifs with hc
      · rw [Function.update_self]
        exact h b (by rwa [← hΩ])
      · rfl
  have hback : Data.background (Function.update V (p + 1) F) = V.background := by
    rw [Data.background, Data.background, hlt 0 (by omega)]
  simp only [orderBackground, Nat.add_one_ne_zero, ↓reduceIte]
  rw [stepBackgroundField, stepBackgroundField, hback,
    axialMinimiser_congr (hreg a₁v)
      ⟨⟨fun j hj b hb _ _ ↦ hlayer j hj b hb⟩, fun b _ ↦ by rw [hback]⟩]

omit [NeZero R] in
/-- **At the order `0` the minimal configuration is the datum**: a field on the torus with the data
`V` of the sequence `Ω_0 = 𝕋` of the order `0` is `V_0`, which `U_0(V) = V_0`
(`orderBackground`) is. -/
theorem orderBackground_zero_eq_of_mem_fieldsWithData {V' : Data G S} {U : GField G S.size}
    (hU : SupportField.restrict univ U ∈ fieldsWithData hr (D.truncate 0) univ V') :
    D.orderBackground hr hG 𝔱 a₀v a₁v 0 V' = U := by
  have hU0 : V'.background = U := by
    funext μ x
    have h := hU 0 (Nat.zero_le _) (μ, x.cast S.cellNum_zero.symm)
      ((D.truncate 0).mem_layerBonds.2 ⟨.inl (by simp [truncate, D.Ω_zero]),
        by simp [truncate], by simp [truncate]⟩) (mem_univ _) (mem_univ _)
    rw [SupportField.extend_restrict_univ] at h
    rw [Data.background, GField.cast_apply_eq, ← h]
    exact (GField.cast_apply_eq (S.fineSize_cellNum (j := 0) (Nat.zero_le _)) U μ _).trans
      (by simp)
  simp only [orderBackground, ↓reduceIte, hU0]

/-- **`A(U_p(V')) = A(U)` for every critical configuration `U`** (Core, `thm:minimiser`(ii) with
`lem:action`(ii)): if `thm:minimiser` holds for the sequence `Ω_1 ⊃ ⋯ ⊃ Ω_p` (`D.truncate p`) and
the data `V'` are regular for it with a constant `ε ≤ a^v_1`, then every configuration `U` critical
in `𝔘(a^v_0) ∩ 𝔙(V')` has the action of `U_p(V')`: they lie in one orbit of `𝒢_𝐁`
(`IsCritical.action_stepBackgroundField_eq`), on which the action is constant; at the order `0`,
`U` is the datum `V'_0` (`orderBackground_zero_eq_of_mem_fieldsWithData`). -/
theorem action_orderBackground_eq_of_isCritical {p : ℕ} (hRM : 2 * S.L ≤ R * S.L ^ e)
    (H : MinimalOrbit hr (D.truncate p) univ hG a₀v a₁v B₃) {V' : Data G S} {ε : ℝ}
    (hεa : ε ≤ a₁v) (hV : IsRegularData hr (D.truncate p) univ V' ε) {U : GField G S.size}
    (hU : IsCritical hr (D.truncate p) univ hG a₀v V' (SupportField.restrict univ U))
    (𝔱 : TransportRule G S) :
    (CoreLean.action (D.orderBackground hr hG 𝔱 a₀v a₁v p V').toConfig).re =
      (CoreLean.action U.toConfig).re := by
  rcases p with _ | p
  · rw [orderBackground_zero_eq_of_mem_fieldsWithData hU.1.2]
  · simp only [orderBackground, Nat.add_one_ne_zero, ↓reduceIte]
    exact hU.action_stepBackgroundField_eq hRM H hV.nonneg hεa hV 𝔱

/-- **`A(U_p(V')) = A(U)` for every minimal configuration `U`** (Core, `thm:minimiser`(i′) with
`lem:action`(ii)): if `thm:minimiser` holds for the sequence `Ω_1 ⊃ ⋯ ⊃ Ω_p` (`D.truncate p`) and
the data `V'` are regular for it with the constant `a^v_1`, then every minimal configuration `U` of
`V'` has the action of `U_p(V')`: `U` is critical (`MinimalOrbit.isCritical_of_isMinimal`), and
`action_orderBackground_eq_of_isCritical` applies. -/
theorem action_orderBackground_eq_of_isMinimal {p : ℕ} (hRM : 2 * S.L ≤ R * S.L ^ e)
    (H : MinimalOrbit hr (D.truncate p) univ hG a₀v a₁v B₃) {V' : Data G S}
    (hV : IsRegularData hr (D.truncate p) univ V' a₁v) {U : GField G S.size}
    (hU : IsMinimal hr (D.truncate p) univ hG a₀v V' (SupportField.restrict univ U))
    (𝔱 : TransportRule G S) :
    (CoreLean.action (D.orderBackground hr hG 𝔱 a₀v a₁v p V').toConfig).re =
      (CoreLean.action U.toConfig).re :=
  action_orderBackground_eq_of_isCritical hRM H le_rfl hV
    (H.isCritical_of_isMinimal hV.nonneg le_rfl hV hU) 𝔱

/-- **`A(U_n(e^{iB'}V^{(n)})) = A(U)`** (Core, the remark after `def:step-setting` and the proof of
`lem:deviation-test-action`, "The action and the gauge fixing": "`U` is a minimal configuration of
the sequence `Σ_1 ⊃ ⋯ ⊃ Σ_n` for the data with the field `e^{iB'}V^{(n)}` on `𝖻(𝒪)` and `V^{(n)}`
on the other bonds of the layer `n`, and all the minimal configurations for given data have the
same action"): in the setting of a step with `L ≤ M_c` and `ε₁ ≤ a^v_1`, where `thm:minimiser`
holds for the old sequence `Ω_1 ⊃ ⋯ ⊃ Ω_n` (`D.truncate n`) and the data `V` are regular for it
with a constant `ε₀ ≤ a^v_1`, if the moved field at `(g, A)` is `V_n` on the bonds meeting
`Ω_{n+1}`, then the minimal configuration `U_n(e^{iB'}V^{(n)})` of the old sequence
(`stepOldBackground`) has the action of every configuration `U` critical for the old sequence and
the data `V`.

The moved field is `V_n` on every bond with an end in `Ω_n`: on those meeting `Ω_{n+1}` by
hypothesis, on the others, bonds of `Γ_n`, by `stepMovedField_apply_of_mem_layerBonds`; so
`U_n(e^{iB'}V^{(n)}) = U_n(V)` (`orderBackground_update_eq`), which has the action of `U`
(`action_orderBackground_eq_of_isCritical`). -/
theorem IsStepSetting.action_stepOldBackground_eq
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hε₁ : ε₁ ≤ a₁v)
    (hold : MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃) {ε₀ : ℝ} (hε₀a : ε₀ ≤ a₁v)
    (hreg : IsRegularData hr (D.truncate n) univ V ε₀) {U : GField G S.size}
    (hU : IsCritical hr (D.truncate n) univ hG a₀v V (SupportField.restrict univ U))
    (𝔱 : TransportRule G S) {g : ℝ} {A : D.StepFluct hG n hn}
    (hA : ∀ b ∈ S.bondsMeeting n (by omega) (D.Ω (n + 1)),
      D.stepMovedField hr hG 𝔱 a₀v a₁v n hn V g A b.1 b.2 = V n b.1 b.2) :
    (CoreLean.action (D.stepOldBackground hr hG 𝔱 a₀v a₁v n hn V g A).toConfig).re =
      (CoreLean.action U.toConfig).re := by
  rw [stepOldBackground, orderBackground_update_eq (by omega) fun b hb ↦ ?_]
  · exact action_orderBackground_eq_of_isCritical (hset.two_mul_L_le hLMc) hold hε₀a hreg hU 𝔱
  · by_cases hbm : b ∈ S.bondsMeeting n (by omega) (D.Ω (n + 1))
    · exact hA b hbm
    · rw [Scales.mem_bondsMeeting, not_or] at hbm
      exact hset.stepMovedField_apply_of_mem_layerBonds hLMc hε₁ 𝔱 g A
        (D.mem_layerBonds.2 ⟨hb, hbm⟩)

end DomainSeq

end CoreLean.WilsonLoop
