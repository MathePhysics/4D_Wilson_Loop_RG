module

public import CoreLean.PhiBox
public import CoreLean.WilsonLoop.Core.LieFormComplex
public import CoreLean.WilsonLoop.Core.LocalisationNumbers
public import CoreLean.WilsonLoop.Core.LocalisedFamily
public import CoreLean.WilsonLoop.Core.StepActionChangeTaylor
public import CoreLean.WilsonLoop.Core.StepParamField
public import CoreLean.WilsonLoop.Lattice.WeightedActionActionW

/-!
# The local terms of the action and of the gauge fixing in the setting of a step

The proof of `lem:remainder-local` (Balaban Core, `Continuum Limit Drafts/BALABAN_CORE.tex`)
writes the change of the action at the moved background and the gauge fixing as sums of local
terms:

* **The cubes** ("The action as a sum over the cubes", "The parameters"): for each cube `□` of
  the step, `Φ_□(𝐀) = Σ_p ζ_□(x_p)(a(e^{ia₀𝐀}U(∂p)) - a(U(∂p)))` (`DirectAction.phiBox`, with
  `Σ_□ Φ_□ = A(e^{ia₀𝐀}U) - A(U)` by `eq:cube-partition`, `DirectAction.phiBox_sum`).  Here the
  cubes are those of `π_n` with their indicators as weights, and the function of a cube `Δ` is
  `f_Δ(A; s) = Φ_Δ(H(s', B'(A)))`, with [WL]'s centred field `H` of the fluctuation with parameters
  (`DomainSeq.IsStepParamField`), the move `B'(A)` of the fluctuation (`DomainSeq.stepMoveC`), and
  `s'` equal to `1` on the centre `Y_c(Δ)`, the union of the `3⁴` cubes of `π_n` which touch `Δ`,
  and to `s` off it; it is local about `Y_c(Δ)` by `prop:parameter-field`(iv):
  `exists_stepCubeTerms`.
* **The blocks** ("The gauge fixing and the Jacobian"): the gauge fixing is the sum of the
  functions `G_y(A)` of the points `y ∈ Γ_{n+1}`, each local in the union `Y_y` of at most `2⁴`
  cubes; collected by domains: `DomainSeq.IsStepGaugeFixingTerms`, and
  `exists_stepGaugeFixing_eq_sum` (`Core/StepGaugeFixingLocal.lean`).

The local functions `F_Y` of `exists_sum_eq_neg_action_expMul` (`Core/StepRemainderLocal.lean`) are
assembled from these by `eq:parameter-localisation` (`ParamExp.IsLocalisedFamily`).

## Main definitions

* `DomainSeq.IsStepCubeTerms`: the terms of the cubes of a step, localised about their centres.
* `DomainSeq.IsStepGaugeFixingTerms`: the gauge fixing of a step as a sum of local functions of
  the domains.

## Main statements

* `DomainSeq.IsStepParamField.isStepCubeTerms`: the actions of the cubes at the field with
  parameters of a step are terms of the cubes, with the cube indicators as weights and the
  touching cubes as centres.
* `DomainSeq.exists_stepCubeTerms`: the cube terms as a family localised about their centres,
  from `DomainSeq.exists_stepParamField` (stated, not proved).

## References

* Balaban Core, `lem:remainder-local` and its proof, `prop:parameter-field`,
  `eq:parameter-localisation`, `eq:cube-partition`, `eq:action-difference`, `def:step-cubes`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

namespace DomainSeq

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

section Terms

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]

/-- **The terms of the cubes of a step, localised about their centres** (Balaban Core, the proof
of `lem:remainder-local`, "The action as a sum over the cubes" and "The parameters", with
`prop:parameter-field` and `eq:parameter-localisation`), for the fields `A` of the polydisc
`‖A‖_∞ < r_*`, the parameters of the polydisc `|s(Δ)| < e^{κ₁}` and a field `𝓗` of the moves on
the polydisc `‖B'‖_∞ < a₈`: a finite family of cubes `□` of the step with weights `ζ_□`, centres
`Y_c(□)` and functions `f_□(A; s)` of the `𝔤^c`-valued functions `A` on `𝖻^*(𝒪)` and of the
parameters `s` of the cubes of `π_n`, bounded by `C`. -/
structure IsStepCubeTerms {r : ℝ} (hr : G.IsLogRadius r) (D : DomainSeq S e he R)
    (hG : G.LieInput) (a₀v a₁v : ℝ) (n : ℕ) (hn : n + 1 ≤ S.k) (V : Data G S) (a₈ : ℝ)
    (𝓗 : (Fin 4 × Site (S.cellNum n) → G.lieCSubmodule hG) → Form1 N S.size) (rstar κ₁ C : ℝ)
    {K : Type*} [Fintype K] (ζ : K → Site S.size → ℝ)
    (Yc : K → Finset (S.grid (e + n) (by omega)).Idx)
    (f : K → ((D.stepCoordinateSets n hn).starBonds → G.lieCSubmodule hG) →
      ((S.grid (e + n) (by omega)).Idx → ℂ) → ℂ) : Prop where
  /-- The weights sum to `1` at every site (`eq:cube-partition`). -/
  sum_weight : ∀ x, ∑ k, ζ k x = 1
  /-- The centres are connected. -/
  isConn : ∀ k, Cubes.IsConn (Yc k)
  /-- A centre has at most `4⁴` cubes. -/
  card_le : ∀ k, #(Yc k) ≤ 4 ^ 4
  /-- At most `2⁴ #(Y)` centres lie in a union `Y` of cubes. -/
  card_subset_le : ∀ Y : Finset (S.grid (e + n) (by omega)).Idx, #{k | Yc k ⊆ Y} ≤ 2 ^ 4 * #Y
  /-- The family is localised about the centres (`prop:parameter-field`(iv)). -/
  isLocalisedFamily : ParamExp.IsLocalisedFamily (wallGraph (ZMod (S.grid (e + n) (by omega)).num))
    Yc f (Metric.ball 0 rstar) (Real.exp κ₁)
  /-- The bound `|f_□| ≤ C` on the polydiscs. -/
  norm_le : ∀ k, ∀ A ∈ Metric.ball 0 rstar,
    ∀ s : (S.grid (e + n) (by omega)).Idx → ℂ, s ∈ Metric.ball 0 (Real.exp κ₁) → ‖f k A s‖ ≤ C
  /-- At the points `s` of the unit box of the cubes of `Y \ Y_c(□)`, `f_□(A; s)` depends on the
  values of `A` at the bonds in `Y` only (`prop:parameter-field`(iv)). -/
  apply_congr : ∀ k, ∀ Y : Finset (S.grid (e + n) (by omega)).Idx, Yc k ⊆ Y →
    ∀ A ∈ Metric.ball 0 rstar, ∀ A' ∈ Metric.ball 0 rstar,
    (∀ b ∈ (D.stepFluctGeometry n hn).bondsIn Y, A b = A' b) →
    ∀ s ∈ ParamExp.unitBox (Y \ Yc k) 0, f k A s = f k A' s
  /-- For real `A` of the polydisc the move `B'(A)` lies in the polydisc of `𝓗`. -/
  move_mem_ball : ∀ A : D.StepFluct hG n hn, ‖lieForm hG _ A‖ < rstar →
    (fun c ↦ LieSpace.toLieC hG
      (D.stepMove hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V 1 A c)) ∈ Metric.ball 0 a₈
  /-- For real `A` of the polydisc, `f_□(A; 1) = Φ_□(𝓗(B'(A)))` (`DirectAction.phiBox`). -/
  apply_one : ∀ A : D.StepFluct hG n hn, ‖lieForm hG _ A‖ < rstar →
    ∀ k, f k (fun b ↦ LieSpace.toLieC hG (A b)) 1 =
      DirectAction.phiBox (ζ k)
        (D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v V) (S.spacing 0)
        (𝓗 fun c ↦ LieSpace.toLieC hG
          (D.stepMove hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V 1 A c))

/-- **The gauge fixing of a step as a sum of local functions of the domains** (Balaban Core, the
proof of `lem:remainder-local`, "The gauge fixing and the Jacobian"), on the polydisc
`‖A‖_∞ < ρ`: functions `G_Y` of the `𝔤^c`-valued functions `A` on `𝖻^*(𝒪)`, for the domains
`Y ∈ 𝐃_n`, bounded by `C`, which sum to the gauge fixing `𝐆(Γ_{n+1}, e^{iB'(A)}V^{(n)})`
(`stepGaugeFixing`) at real `A`. -/
structure IsStepGaugeFixingTerms {r : ℝ} (hr : G.IsLogRadius r) (D : DomainSeq S e he R)
    (hG : G.LieInput) (a₀v a₁v : ℝ) (n : ℕ) (hn : n + 1 ≤ S.k) (V : Data G S) (ρ C : ℝ)
    (GY : Cubes.domains (S.grid (e + n) (by omega)).num →
      ((D.stepCoordinateSets n hn).starBonds → G.lieCSubmodule hG) → ℂ) : Prop where
  /-- `G_Y` depends on the values of `A` at the bonds in `Y` only. -/
  dependsOn : ∀ Y, DependsOn (GY Y) ((D.stepFluctGeometry n hn).bondsIn Y : Set _)
  /-- `G_Y` is holomorphic on the polydisc. -/
  analyticOnNhd : ∀ Y, AnalyticOnNhd ℂ (GY Y) (Metric.ball 0 ρ)
  /-- The bound `|G_Y| ≤ C` on the polydisc. -/
  norm_le : ∀ Y, ∀ A ∈ Metric.ball 0 ρ, ‖GY Y A‖ ≤ C
  /-- `G_Y` vanishes unless `#(Y) ≤ 2⁴`. -/
  eq_zero_of_card_lt : ∀ Y : Cubes.domains (S.grid (e + n) (by omega)).num,
    2 ^ 4 < #(Y : Finset (S.grid (e + n) (by omega)).Idx) → GY Y = 0
  /-- At real `A` of the polydisc the functions sum to the gauge fixing. -/
  sum_eq : ∀ A : D.StepFluct hG n hn, ‖lieForm hG _ A‖ < ρ →
    ∑ Y : Cubes.domains (S.grid (e + n) (by omega)).num,
        GY Y (fun b ↦ LieSpace.toLieC hG (A b)) =
      (D.stepGaugeFixing hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V 1 A : ℂ)

omit [NeZero N] in
/-- **The terms of the cubes from the field of the fluctuation with parameters** (Balaban Core, the
proof of `lem:remainder-local`, "The action as a sum over the cubes" and "The parameters"): for a
field `H` with the properties of `IsStepParamField` on the ball `‖B'‖_∞ < ε`, at a step whose field
`V^{(n)}` is a setting of the coordinates for the mean rule, a radius `r_*` of the fluctuations at
most the radius of the move (`coordMoveRadius`) with `2(1 + 2L³C_ul) r_* ≤ ε, a₈`, and a field `𝓗`
of the moves at `U_{n+1}`, under `thm:minimiser`(i′) for the old sequence, the actions of the cubes
`Δ` of `π_n` (`DirectAction.phiBox` with the weights `CubeGrid.cubeWeight`) at the field
`H(s', B'(A))` of the move `B'(A)` of the fluctuation (`stepMoveC`), with the parameters `s'` of the
centre set to `1` (`LocalisationField.cubeTerm`), and with the centres `Y_c(Δ)` the cubes which
touch `Δ`, are terms of the cubes of the step.  The family is localised by
`LocalisationField.isLocalisedFamily_cubeTerm`, the move being holomorphic and mapping the polydisc
into the ball of the field (`IsStepCoordinateSetting.analyticOnNhd_stepMoveC`,
`IsStepCoordinateSetting.norm_stepMoveC_lt`); the actions of the cubes read the field on the
touching cubes (`CubeGrid.readsCubes_phiBox_cubeWeight`), the field at the move reads the
fluctuation on the bonds of `Y` (`IsStepParamField.toFun_stepMoveC_congr`); and at `s = 1` and real
`A`, where the move is `stepMove` (`IsStepCoordinateSetting.stepMoveC_toLieC`), the field `H(1, ·)`
and `𝓗` give the same action of each cube (`IsStepMoveField.phiBox_eq`). -/
theorem IsStepParamField.isStepCubeTerms {r : ℝ} {hr : G.IsLogRadius r} {D : DomainSeq S e he R}
    {hG : G.LieInput} {a₀v a₁v B₃ a₈ ε rstar κ₁ C B₆ δ : ℝ} {n : ℕ} {hn : n + 1 ≤ S.k}
    {V : Data G S} {H : LocalisationField G S.size (S.cellNum n) (S.grid (e + n) (by omega)).Idx}
    {𝓗 : (Fin 4 × Site (S.cellNum n) → G.lieCSubmodule hG) → Form1 N S.size}
    (hH : D.IsStepParamField hr hG a₀v a₁v hn V ε κ₁ C H)
    (hcs : D.IsStepCoordinateSetting hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V)
    (hρ : rstar ≤ coordMoveRadius r S.L) (hε : coordMoveConst r S.L * rstar ≤ ε)
    (ha₈ : coordMoveConst r S.L * rstar ≤ a₈)
    (h𝓗 : D.IsStepMoveField hr hG a₀v a₁v n (by omega) V
      (stepBackgroundField hr D univ hG (TransportRule.mean S hr hG) a₀v a₁v V) a₈ B₆ δ 𝓗)
    (hold : MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃) (ha₁ : 0 ≤ a₁v) :
    D.IsStepCubeTerms hr hG a₀v a₁v n hn V a₈ 𝓗 rstar κ₁ C
      (S.grid (e + n) (by omega)).cubeWeight (fun c ↦ Cubes.enlarge {c})
      (H.cubeTerm (fun c ↦ Cubes.enlarge {c})
        (fun c ↦ DirectAction.phiBox ((S.grid (e + n) (by omega)).cubeWeight c)
          (D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v V) (S.spacing 0))
        (D.stepMoveC hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V)) where
  sum_weight := CubeGrid.sum_cubeWeight
  isConn := CubeGrid.isConn_enlarge_singleton
  card_le c := (CubeGrid.card_enlarge_singleton_le c).trans (by norm_num)
  card_subset_le Y :=
    (CubeGrid.card_filter_enlarge_subset_le Y).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  isLocalisedFamily := LocalisationField.isLocalisedFamily_cubeTerm hH.isLocal
    (fun c ↦ CubeGrid.readsCubes_phiBox_cubeWeight c _ _) (lt_add_one _)
    (fun _ ↦ (DirectAction.differentiable_phiBox _ _ _).differentiableOn)
    (hcs.analyticOnNhd_stepMoveC.mono (Metric.ball_subset_ball hρ))
    (fun _ hA ↦ (hcs.norm_stepMoveC_lt hρ hε hA).trans_le hH.le_fieldRadius)
    hH.paramRadius_eq.ge
  norm_le k A hA s hs := by
    rw [← hH.paramRadius_eq] at hs
    have hs' := mem_ball_zero_iff.1 (ParamExp.piecewise_mem_ball (N := Cubes.enlarge {k})
      (ParamExp.one_mem_ball H.one_lt_paramRadius) hs)
    rw [LocalisationField.cubeTerm_apply]
    simpa using hH.norm_phiBox_stepMoveC_le hcs hρ hε {k}
      (fun x ↦ ⟨CubeGrid.cubeWeight_nonneg _ _, CubeGrid.cubeWeight_le_one _ _⟩)
      (fun _ hx ↦ CubeGrid.cubeWeight_eq_zero_of_notMem_unionSites hx) hs' hA
  apply_congr k Y hY A hA A' hA' hAA' s hs :=
    LocalisationField.cubeTerm_congr (D := fun c ↦ Cubes.enlarge {c}) hY hs fun _ hs' hvan ↦
      hH.toFun_stepMoveC_congr hcs hρ hε Y hs' hvan hA hA' hAA'
  move_mem_ball _ hA := hcs.toLieC_stepMove_mem_ball hρ ha₈ hA
  apply_one A hA k := by
    obtain ⟨B₆', δ', hH1⟩ := hH.exists_isStepMoveField
    rw [LocalisationField.cubeTerm_one, hcs.stepMoveC_toLieC (hA.le.trans hρ)]
    exact h𝓗.phiBox_eq hH1 hold ha₁ (hcs.toLieC_stepMove_mem_ball hρ ha₈ hA)
      (hcs.toLieC_stepMove_mem_ball hρ hε hA) (D.isLevelMove_stepMove hr hG _ a₀v a₁v n hn V 1 A) _

end Terms

/-- **The terms of the cubes of the step** (Balaban Core, the proof of `lem:remainder-local`, "The
action as a sum over the cubes" and "The parameters", with `prop:parameter-field` and
`eq:parameter-localisation`): for a connected `G` and `L ≥ 28` there is a block size `M_*(κ₁)` for
each `κ₁ ≥ 1` such that for the logarithm radius `r_G`, the numbers `a^v_0, a^v_1, B₃` of
`thm:minimiser` and every radius `a₈ > 0` of the moves there are numbers `ρ > 0` and `C' ≥ 0` with
the following property, for every `κ₁ ≥ 1` and every block size `M = L^e ≥ M_*(κ₁)`, with a bound
`ε₀ > 0` on `ε₁`.  In the setting of a step of the order `n` with `ε₁ ≤ ε₀`, in which
`thm:minimiser` holds for the old sequence, and for the mean rule, let `𝓗` be a field of the moves
at `U_{n+1}` on the polydisc `‖B'‖_∞ < a₈` (`IsStepMoveField`).  Then, with `r_* = ρ e^{-128κ₁}`,
there are a finite family of cubes `□` of the step with weights `ζ_□` summing to `1` at every
site (`eq:cube-partition`), centres `Y_c(□)`, connected unions of at most `4⁴` cubes of `π_n`, at
most `2⁴ #(Y)` of which lie in a union `Y` of cubes, and functions `f_□(A; s)` with the properties
of `DomainSeq.IsStepCubeTerms` and the bound `C' M⁴`:
* the family is localised about the centres (`ParamExp.IsLocalisedFamily`) for `‖A‖_∞ < r_*` and
  the parameters of the polydisc `|s(Δ)| < e^{κ₁}`, where `|f_□| ≤ C' M⁴`;
* `f_□(A; s)` depends, at the points `s` of the unit box of the cubes of `Y \ Y_c(□)`, on the
  values of `A` at the bonds in `Y` only (`prop:parameter-field`(iv));
* for real `A` with `‖A‖_∞ < r_*`, the move `B'(A)` lies in the polydisc of `𝓗` and
  `f_□(A; 1) = Φ_□(𝓗(B'(A)))` (`DirectAction.phiBox`).

**The witness.**  The terms are those of `DomainSeq.IsStepParamField.isStepCubeTerms`, for the
field with parameters `H` of `DomainSeq.exists_stepParamField` and the move `B'(A)` of the
fluctuation (`DomainSeq.stepMoveC`), which is defined, not a datum:
`f_Δ(A; s) = Φ_Δ(H(s', B'(A)))`, with `s'` equal to `1` on the centre `Y_c(Δ)` and to `s` off it
(`LocalisationField.cubeTerm`), the cubes `Δ` of `π_n` with their indicators as weights
(`CubeGrid.cubeWeight`), and the centres `Y_c(Δ)` the cubes which touch `Δ` (`Cubes.enlarge`).
The Core centres its terms, `Φ_□(𝓗_n(s; 𝔟(A))|_□) - Φ_□(𝓗_n(s; 0)|_□)`, for the uniform bound
`C' M⁴`; here the field is centred instead (`H(s, 0) = 0` by `LocalisationField.norm_le`), and
the term is `Φ_□` at the centred field.  The two terms differ for `s ≠ 1`, `Φ_□` being nonlinear,
and agree at `s = 1`, where `𝓗_n(1; 0) = 0`; both families are terms of the cubes, and only their
values at `s = 1` enter the identity `apply_one`.

**The identity at `s = 1` is per cube.**  It is stated for the given field `𝓗` of the moves, and
it holds for each cube and not only for the sum: at real moves the configurations
`e^{ia₀𝓗(B')}U_{n+1}` of two such fields are gauge equivalent (`MinimalOrbit.isMinimal_orbit`,
through `IsStepMoveField.isMinimal`), and the weighted action of each cube is gauge invariant
(`CoreLean.actionW_gauge`): `DomainSeq.IsStepMoveField.phiBox_eq`.

Upstream's `CoreLean.WalkFamilies.remainder_local` (`RemLocalWrap.lean`) does not give this
statement: it concludes the post-`T₂` functions of the walk sequences, it is conditional on the
walk set-up, and it assumes the reality of the fluctuation remainder (`hreal`), which is what is
proved here. -/
theorem exists_stepCubeTerms [ConnectedSpace G.carrier] (hG : G.LieInput) {L : ℕ}
    (hL : 28 ≤ L) :
    ∃ Mstar : ℝ → ℕ, ∀ {r : ℝ} (hr : G.IsLogRadius r) (a₀v a₁v B₃ : ℝ), 0 < a₀v → 0 < a₁v →
      ∀ a₈ > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ C' ≥ (0 : ℝ), ∀ κ₁ : ℝ, 1 ≤ κ₁ → ∀ e : ℕ,
      Mstar κ₁ ≤ L ^ e → ∃ ε₀ > (0 : ℝ),
      ∀ {S : Scales}, S.L = L → ∀ {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
        {n : ℕ} (hn : n + 1 ≤ S.k) {V : Data G S} {ε₁ : ℝ},
        D.IsStepSetting hr hG a₀v a₁v B₃ (Mstar κ₁) n V ε₁ →
        MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃ → ε₁ ≤ ε₀ →
        ∀ {B₆ δ : ℝ} {𝓗}, D.IsStepMoveField hr hG a₀v a₁v n (by omega) V
          (stepBackgroundField hr D univ hG (TransportRule.mean S hr hG) a₀v a₁v V) a₈ B₆ δ 𝓗 →
        ∃ (K : Type) (_ : Fintype K) (ζ : K → Site S.size → ℝ)
          (Yc : K → Finset (S.grid (e + n) (by omega)).Idx)
          (f : K → ((D.stepCoordinateSets n hn).starBonds → G.lieCSubmodule hG) →
            ((S.grid (e + n) (by omega)).Idx → ℂ) → ℂ),
          D.IsStepCubeTerms hr hG a₀v a₁v n hn V a₈ 𝓗 (ρ * Real.exp (-(128 * κ₁))) κ₁
            (C' * ((L ^ e : ℕ) : ℝ) ^ 4) ζ Yc f := by
  obtain ⟨Mstar, hP⟩ := exists_stepParamField hG hL
  refine ⟨fun κ ↦ max (Mstar κ) L, fun {r} hr a₀v a₁v B₃ ha₀ ha₁ a₈ ha₈ ↦ ?_⟩
  obtain ⟨c, hc, C', hC', hP⟩ := hP hr a₀v a₁v B₃ ha₀ ha₁
  obtain ⟨β, hβ, hcs⟩ := exists_isStepCoordinateSetting G r L
  have hK := coordMoveConst_pos hr.pos (show 0 < L by omega)
  set ρ := min (coordMoveRadius r L) (min (c / coordMoveConst r L) (a₈ / coordMoveConst r L))
  have hρ : 0 < ρ :=
    lt_min (coordMoveRadius_pos hr.pos (by omega)) (lt_min (div_pos hc hK) (div_pos ha₈ hK))
  refine ⟨ρ, hρ, C', hC', fun κ₁ hκ e he ↦ ?_⟩
  obtain ⟨ε₀, hε₀, hP⟩ := hP κ₁ hκ e ((le_max_left _ _).trans he)
  have hB : 0 < max B₃ 0 + 1 := by positivity
  refine ⟨min ε₀ (min a₁v (β / (max B₃ 0 + 1))), lt_min hε₀ (lt_min ha₁ (div_pos hβ hB)),
    fun {S} hSL {he'} {R} _ {D} {n} hn {V} {ε₁} hset hold hε {B₆} {δ} {𝓗} h𝓗 ↦ ?_⟩
  subst hSL
  obtain ⟨H, hH⟩ := hP rfl hn (hset.mono_blockSize (le_max_left _ _)) hold
    (hε.trans (min_le_left _ _))
  have hεβ : ε₁ * (max B₃ 0 + 1) ≤ β :=
    (le_div_iff₀ hB).1 (hε.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hcs := hcs hr hG rfl hn hset (le_max_right _ _)
    (hε.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (by nlinarith [hset.nonneg]) (TransportRule.mean S hr hG)
  have hexp : Real.exp (-(128 * κ₁)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hρK (a : ℝ) (ha : ρ ≤ a / coordMoveConst r S.L) :
      coordMoveConst r S.L * (ρ * Real.exp (-(128 * κ₁))) ≤ a := by
    rw [le_div_iff₀' hK] at ha
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hρ.le hexp) hK.le).trans ha
  refine ⟨_, inferInstance, _, _, _, hH.isStepCubeTerms hcs
    ((mul_le_of_le_one_right hρ.le hexp).trans (min_le_left _ _)) ?_
    (hρK a₈ ((min_le_right _ _).trans (min_le_right _ _))) h𝓗 hold ha₁.le⟩
  -- `2(1 + 2L³C_ul) ρ e^{-128κ₁} ≤ c e^{-128κ₁} ≤ c e^{-112κ₁}`
  have hρc : coordMoveConst r S.L * ρ ≤ c := by
    have h : ρ ≤ c / coordMoveConst r S.L := (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀' hK] at h
  calc coordMoveConst r S.L * (ρ * Real.exp (-(128 * κ₁)))
      = coordMoveConst r S.L * ρ * Real.exp (-(128 * κ₁)) := by ring
    _ ≤ c * Real.exp (-(112 * κ₁)) :=
      mul_le_mul hρc (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le hc.le

end DomainSeq

end CoreLean.WilsonLoop
