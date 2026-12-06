import CoreLean.WilsonLoop.Core.UnitLattice

/-!
# The coordinates of a step: `prop:unit-linearising`(iv), the case of a step

In the setting of a step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:step-setting`), the sets `𝖻(𝒪)`, `𝖼(𝒪)`, the data on the bonds of the layer `Γ_n` and the
average `V^{(n)}` of the background form a real setting of the coordinates
(`def:coordinate-setting`): at every bond `c` of `𝖼(𝒪)` the hypothesis of
`lem:unit-average-bond` holds, with a form `A` with values in `𝔤` (`prop:unit-linearising`(iv),
the case of a step).  This file states that hypothesis at the background
(`DomainSeq.exists_isNearTrivialWith_stepBackground`).

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.exists_isNearTrivialWith_stepBackground`, sorried:
  `prop:unit-linearising`(iv) at the background of a step.

## Implementation notes

* **Core §11.**  The proposition belongs to the section `sec:small-field` of the Core, which the
  upstream collaborators formalise; it is stated here and left to them.
* **The hypotheses are the Core's.**  The Core's `G` is compact and connected (the opening of the
  Core, before `def:group`); `IsConnected` is a hypothesis, the closedness of `G` following from
  its compactness (`GaugeGroup.isClosed_mats`).  The Core's `M_c` satisfies `M_c ≥ L R_2 M_1 ≥ L`
  (`def:minimal-sequence`, `eq:layer-condition`), which `IsStepSetting` does not record (it has
  `M ≥ M_c` for a free `M_c`): `L ≤ M_c` is a hypothesis.  The numbers of `thm:minimiser`, which
  `def:step-setting` uses, have `B_3 ≥ 1`: a hypothesis.  The Core reduces `a^v_1` so that
  `2 B_3 a^v_1 ≤ α_ul`, with the number `α_ul` of `prop:unit-linearising`, which depends on `L`
  and `G` only: the hypothesis `2 B_3 a^v_1 ≤ α`.  The data is regular with a constant
  `ε₁ ≤ a^v_1`, which follows from `4 B_3 ε₁ ≤ a^v_1` (`IsStepSetting.four_mul_le`) and
  `B_3 ≥ 1`.  These are the hypotheses of upstream's counterpart (below), for a direct bridge.
* **The transport rule.**  The Core uses the mean transports `𝔱 = m` in its section on the step.
  The rule `m` is not yet a `TransportRule` here (see `Core/AxialGauge.lean`), so the statement is
  made for every rule `𝔱`.  The proof depends on the rule only through `U_{n+1} ∈ 𝔘(B_3 ε₁)`
  (`thm:minimiser`(i)), which holds for the minimiser in the axial gauge of every rule
  (`axialMinimiser_mem_regularFields`); upstream's `step_bond_data`, from which its counterpart is
  assembled, likewise takes any regular configuration.  When `m` is supplied, the statement can
  be restricted to it if the bridge requires.
* **The general form.**  The proof uses the numbers only through `U_{n+1} ∈ 𝔘(B_3 ε₁)` and
  `2 B_3 ε₁ ≤ α_ul`.  The statement with the condition `2 B_3 ε₁ ≤ α` and `ε₁ ≤ a^v_1` in place of
  `2 B_3 a^v_1 ≤ α` and `1 ≤ B_3` is expected to hold, and is a candidate for after the bridge.
* **What is stated.**  The existence of the gauge transformation `u_c` and of the form `A` with
  values in `𝔤` at every `c ∈ 𝖼(𝒪)`, which is what the objects of `def:unit-average` need
  (`IsRealUnitAverage.of_isNearTrivialWith`).  The value `u_c(z_c) = V^{(n)}(γ_c)` and the
  agreement of `V^{(n)}` with the data on the layer `Γ_n` are not stated: the path `γ_c` is not
  formalised, and the second is `config_stepData_stepBackground` with the data of the step.
* **The upstream counterpart.**  Upstream states and proves the proposition in its own terms as
  `CoreLean.RetainedUnit.retained_unit_linearising_step`
  (`CoreLean/RetainedUnitLinearisingStep.lean`): a `CoordSetting` on `cO S n`, `bO S n` with
  `Vref = D.Vn n`, the layer data as the fixed field and `u_c(z_c) = V^{(n)}(γ_c)`, under the
  Core's condition `2 B_3 a^v_1 ≤ α_ul` and `1 ≤ B_3`, `L ≤ M_c`, with `α_ul` depending also on
  the radius `r_M`, for the mean transports and a full `StepData`.  Its `CoordSetting` has `A` in
  `𝔤^c`; the values in `𝔤` come from `AxialGaugeAt`.  The bridge to the statement here goes
  through `CoreLean.RetainedUnit.step_bond_data`, for any regular configuration, with
  `r_M := r/(16 L)`; it is owed, and this file does not import upstream's modules.

## References

* Core, `prop:unit-linearising`(iv) and its proof (the case of a step); alternatively
  `lem:jacobian-factor`(i), (iv); `def:coordinate-setting`, `lem:unit-average-bond`,
  `def:step-setting`, `thm:minimiser`(i), `prop:regular-averages`(ii).
-/

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open _root_.CoreLean.GaugeGroup

namespace DomainSeq

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The background of a step is a real setting of the coordinates** (Core,
`prop:unit-linearising`(iv) and its proof, the case of a step; alternatively
`lem:jacobian-factor`(i), (iv)): for a connected `G` there is a number `α > 0`, depending on `L`
and `G` only, such that in the setting of a step with `L ≤ M_c`, `1 ≤ B_3` and
`2 B_3 a^v_1 ≤ α`, for every transport rule, at every bond `c` of `𝖼(𝒪)` the average `V^{(n)}` of
the background satisfies the hypothesis of `lem:unit-average-bond` (`IsNearTrivialWith`, with the
radius `r_0²/(32 L³)`) with a form `A` with values in `𝔤` on the bonds of the two blocks of `c`.

Two conclusions of the Core are not stated: `u_c(z_c) = V^{(n)}(γ_c)` (the path `γ_c` is not
formalised), and the agreement of `V^{(n)}` with the data on the bonds of the layer `Γ_n`, the
fixed field on `𝖿'` (it is `config_stepData_stepBackground` with the data of the step).

Core §11 (`sec:small-field`): to be proved by the upstream collaborators.  The proof: the data is
regular with `ε₁ ≤ a^v_1`, so `U_{n+1} ∈ 𝔘(B_3 ε₁)` (`thm:minimiser`(i)); the plaquettes of
`V^{(n)}` near `c` are at most `2 B_3 ε₁ ≤ α` (`prop:regular-averages`(ii)), and the axial gauge
in the box `B^1(c)` (`lem:axial-box`) gives `u_c` and `A`.

Upstream counterpart: `CoreLean.RetainedUnit.retained_unit_linearising_step`
(`RetainedUnitLinearisingStep.lean`), for the mean transports, under the same `1 ≤ B_3`,
`L ≤ M_c` and `2 B_3 a^v_1 ≤ α_ul`.  It needs a full `StepData` (with `AxialOnBlock`), and its
setting `CoordSetting` gives `A` only in `𝔤^c` (`A_lieC`); the clause `A ∈ 𝔤` lives in
`AxialGaugeAt`.  So the bridge goes through `CoreLean.RetainedUnit.step_bond_data`, which takes
any configuration `U` with `RegularField S hG U (B_3 ε₁)` (here the axial minimiser of any rule,
`axialMinimiser_mem_regularFields`), with `r_M := r/(16 L)` (`avgHoloRadius`).  The rule is
arbitrary here, and the form with the condition `2 B_3 ε₁ ≤ α` on `ε₁` is expected to hold too:
see the module docstring. -/
theorem exists_isNearTrivialWith_stepBackground
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ α > (0 : ℝ), ∀ (S : Scales), S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      (D : DomainSeq S e he R) [NeZero R] (𝔱 : TransportRule G S) (n : ℕ) (hn : n + 1 ≤ S.k)
      (V : Data G S) (a₀v a₁v B₃ ε₁ : ℝ) (Mc : ℕ),
      D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁ → S.L ≤ Mc → 1 ≤ B₃ → 2 * B₃ * a₁v ≤ α →
      ∀ c ∈ (D.stepCoordinateSets n hn).coarse,
        ∃ (u : Site (S.L * S.cellNum (n + 1)) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
          (A : Form1 N (S.L * S.cellNum (n + 1))),
          IsNearTrivialWith S.L G (D.stepBackgroundData hr hG 𝔱 a₀v a₁v n hn V).config c
              (unitNearRadius r S.L) u A ∧
            ∀ σ w, blockPair S.L c.1 c.2 w → blockPair S.L c.1 c.2 (w + unit _ σ) →
              A σ w ∈ G.lie := by
  sorry

end DomainSeq

end WilsonLoop

end CoreLean
