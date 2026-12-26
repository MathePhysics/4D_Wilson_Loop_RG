module

public import CoreLean.PhiBox
public import CoreLean.WilsonLoop.Core.LieFormComplex
public import CoreLean.WilsonLoop.Core.LocalisedFamily
public import CoreLean.WilsonLoop.Core.StepActionChangeTaylor

/-!
# The local terms of the action and of the gauge fixing in the setting of a step

The proof of `lem:remainder-local` (Balaban Core, `Continuum Limit Drafts/BALABAN_CORE.tex`)
writes the change of the action at the moved background and the gauge fixing as sums of local
terms:

* **The cubes** ("The action as a sum over the cubes", "The parameters"): for each cube `□` of
  the step, `Φ_□(𝐀) = Σ_p ζ_□(x_p)(a(e^{ia₀𝐀}U(∂p)) - a(U(∂p)))` (`DirectAction.phiBox`, with
  `Σ_□ Φ_□ = A(e^{ia₀𝐀}U) - A(U)` by `eq:cube-partition`, `DirectAction.phiBox_sum`), and the
  function `f_□(s; A) = Φ_□(𝓗_n(s; 𝔟(A))|_□)` of the field with the parameters of
  `prop:parameter-field`, centred at the union `Y_c(□)` of the `4⁴` cubes of `π_n` near `□`, which
  is local about `Y_c(□)` by `prop:parameter-field`(iv): `exists_stepCubeTerms`.
* **The blocks** ("The gauge fixing and the Jacobian"): the gauge fixing is the sum of the
  functions `G_y(A)` of the points `y ∈ Γ_{n+1}`, each local in the union `Y_y` of at most `2⁴`
  cubes; collected by domains: `exists_stepGaugeFixing_eq_sum`.

The local functions `F_Y` of `exists_sum_eq_neg_action_expMul` (`Core/StepRemainderLocal.lean`) are
assembled from these by `eq:parameter-localisation` (`ParamExp.IsLocalisedFamily`).

## Main statements

* `DomainSeq.exists_stepCubeTerms`: the cube terms as a family localised about their centres
  (stated, not proved).
* `DomainSeq.exists_stepGaugeFixing_eq_sum`: the gauge fixing as a sum of local functions of the
  domains of at most `2⁴` cubes (stated, not proved).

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
most `2⁴ #(Y)` of which lie in a union `Y` of cubes, and functions `f_□(A; s)` of the
`𝔤^c`-valued functions `A` on `𝖻^*(𝒪)` and of the parameters `s` of the cubes of `π_n`, such that
* the family is localised about the centres (`ParamExp.IsLocalisedFamily`) for `‖A‖_∞ < r_*` and
  the parameters of the polydisc `|s(Δ)| < e^{κ₁}`, where `|f_□| ≤ C' M⁴`;
* `f_□(A; s)` depends, at the points `s` of the unit box of the cubes of `Y \ Y_c(□)`, on the
  values of `A` at the bonds in `Y` only (`prop:parameter-field`(iv));
* for real `A` with `‖A‖_∞ < r_*`, the move `B'(A)` lies in the polydisc of `𝓗` and
  `f_□(A; 1) = Φ_□(𝓗(B'(A)))` (`DirectAction.phiBox`).

In the Core `f_□(s; A) = Φ_□(𝓗_n(s; 𝔟)|_□) - Φ_□(𝓗_n(s; 0)|_□)`; the subtracted term, which
vanishes at `s = 1` (`𝓗_n(0) = 0`), is not needed here.  The identity at `s = 1` is stated for the
given field `𝓗` of the moves: at real moves the configurations `e^{ia₀𝓗(B')}U_{n+1}` of two such
fields are gauge equivalent (`IsStepMoveField.isMinimal`, `thm:minimiser`(ii)), and the weighted
actions of the cubes are gauge invariant (`CoreLean.actionW_gauge`). -/
theorem exists_stepCubeTerms [ConnectedSpace G.carrier] (hG : G.LieInput) {L : ℕ}
    (hL : 28 ≤ L) :
    ∃ Mstar : ℝ → ℕ, ∀ {r : ℝ} (hr : G.IsLogRadius r) (a₀v a₁v B₃ : ℝ), 0 < a₁v →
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
          (∀ x, ∑ k, ζ k x = 1) ∧
          (∀ k, Cubes.IsConn (Yc k)) ∧ (∀ k, #(Yc k) ≤ 4 ^ 4) ∧
          (∀ Y : Finset (S.grid (e + n) (by omega)).Idx, #{k | Yc k ⊆ Y} ≤ 2 ^ 4 * #Y) ∧
          ParamExp.IsLocalisedFamily (wallGraph (ZMod (S.grid (e + n) (by omega)).num)) Yc f
            (Metric.ball 0 (ρ * Real.exp (-(128 * κ₁)))) (Real.exp κ₁) ∧
          (∀ k, ∀ A ∈ Metric.ball 0 (ρ * Real.exp (-(128 * κ₁))),
            ∀ s : (S.grid (e + n) (by omega)).Idx → ℂ, s ∈ Metric.ball 0 (Real.exp κ₁) →
              ‖f k A s‖ ≤ C' * ((L ^ e : ℕ) : ℝ) ^ 4) ∧
          (∀ k, ∀ Y : Finset (S.grid (e + n) (by omega)).Idx, Yc k ⊆ Y →
            ∀ A ∈ Metric.ball 0 (ρ * Real.exp (-(128 * κ₁))),
            ∀ A' ∈ Metric.ball 0 (ρ * Real.exp (-(128 * κ₁))),
            (∀ b ∈ (D.stepFluctGeometry n hn).bondsIn Y, A b = A' b) →
            ∀ s ∈ ParamExp.unitBox (Y \ Yc k) 0, f k A s = f k A' s) ∧
          (∀ A : D.StepFluct hG n hn, ‖lieForm hG _ A‖ < ρ * Real.exp (-(128 * κ₁)) →
            (fun c ↦ LieSpace.toLieC hG
                (D.stepMove hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V 1 A c)) ∈
              Metric.ball 0 a₈ ∧
            ∀ k, f k (fun b ↦ LieSpace.toLieC hG (A b)) 1 =
              DirectAction.phiBox (ζ k)
                (D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v V) (S.spacing 0)
                (𝓗 fun c ↦ LieSpace.toLieC hG
                  (D.stepMove hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V 1 A c))) := by
  sorry

/-- **The gauge fixing as a sum of local functions** (Balaban Core, the proof of
`lem:remainder-local`, "The gauge fixing and the Jacobian"): for a connected `G` and `L ≥ 28` there
is a block size `M_c` such that for the logarithm radius `r_G` and the numbers `a^v_0, a^v_1, B₃`
of `thm:minimiser` there are numbers `ρ > 0` and `C ≥ 0` with the following property, for every
block size `M = L^e ≥ M_c`, with a bound `ε₀ > 0` on `ε₁`.  In the setting of a step of the order
`n` with `ε₁ ≤ ε₀`, and for the mean rule, there are functions `G_Y` of the `𝔤^c`-valued functions
`A` on `𝖻^*(𝒪)`, for the domains `Y ∈ 𝐃_n`, which depend on the values of `A` at the bonds in `Y`
only, are holomorphic and bounded by `C M⁴` on the polydisc `‖A‖_∞ < ρ`, vanish unless
`#(Y) ≤ 2⁴`, and for real `A` with `‖A‖_∞ < ρ` sum to the gauge fixing
`𝐆(Γ_{n+1}, e^{iB'(A)}V^{(n)})` (`stepGaugeFixing`).

In the Core, `G_Y = Σ_{y : Y_y = Y} G_y` with
`G_y(A) = Σ_{x ∈ B¹(y) \ {y}} a((e^{iB'}V^{(n)})(y, x) V^{(n)}(y, x)^{-1})`, `Y_y` the union of the
at most `2⁴` cubes of `π_n` which meet the open ball of radius `M a_n / 2` about `y`,
`|G_y| ≤ C L⁴ ‖B'‖_∞²`, and at most `C M⁴` points `y` with `Y_y = Y`.  The bound `C M⁴` is the
Core's `C L⁴ r_*² · C M⁴` with `r_* ≤ ρ`. -/
theorem exists_stepGaugeFixing_eq_sum [ConnectedSpace G.carrier] (hG : G.LieInput) {L : ℕ}
    (hL : 28 ≤ L) :
    ∃ Mc : ℕ, ∀ {r : ℝ} (hr : G.IsLogRadius r) (a₀v a₁v B₃ : ℝ), 0 < a₁v →
      ∃ ρ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ e : ℕ, Mc ≤ L ^ e → ∃ ε₀ > (0 : ℝ),
      ∀ {S : Scales}, S.L = L → ∀ {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
        {n : ℕ} (hn : n + 1 ≤ S.k) {V : Data G S} {ε₁ : ℝ},
        D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁ → ε₁ ≤ ε₀ →
        ∃ GY : Cubes.domains (S.grid (e + n) (by omega)).num →
            ((D.stepCoordinateSets n hn).starBonds → G.lieCSubmodule hG) → ℂ,
          (∀ Y, DependsOn (GY Y) ((D.stepFluctGeometry n hn).bondsIn Y : Set _)) ∧
          (∀ Y, AnalyticOnNhd ℂ (GY Y) (Metric.ball 0 ρ)) ∧
          (∀ Y, ∀ A ∈ Metric.ball 0 ρ, ‖GY Y A‖ ≤ C * ((L ^ e : ℕ) : ℝ) ^ 4) ∧
          (∀ Y : Cubes.domains (S.grid (e + n) (by omega)).num,
            2 ^ 4 < #(Y : Finset (S.grid (e + n) (by omega)).Idx) → GY Y = 0) ∧
          (∀ A : D.StepFluct hG n hn, ‖lieForm hG _ A‖ < ρ →
            ∑ Y : Cubes.domains (S.grid (e + n) (by omega)).num,
                GY Y (fun b ↦ LieSpace.toLieC hG (A b)) =
              (D.stepGaugeFixing hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V 1 A : ℂ)) := by
  sorry

end DomainSeq

end CoreLean.WilsonLoop
