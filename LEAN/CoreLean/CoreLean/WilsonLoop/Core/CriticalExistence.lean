import CoreLean.WilsonLoop.Core.FittingSequences
import CoreLean.WilsonLoop.Core.CriticalFields

/-!
# A critical configuration for regular data — the induction in the proof of `thm:minimiser`

The proof of `thm:minimiser`(i) in the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, l.6887,
the paragraphs "The data of the truncated sequences", "The induction" and "The bound at the last
step") constructs, for data `V` regular with a constant `ε₁ ≤ a^v_1`, a critical configuration
`U ∈ 𝔘(B_lc ε₁) ∩ 𝔙(V)`, by induction over the truncated sequences `S_0, …, S_k`: the data of
`S_{m-1}` come from those of `S_m` by `lem:data-extension`; the critical configuration of `S_m` is
the move of that of `S_{m-1}` given by `lem:nearby-critical` (`thm:critical`(i) at the pair
`(U_{m-1}, J(U_{m-1}))`, through `lem:plaquette-fields`(ii)), followed by the admissible
transformation; and `lem:critical-regular` restores the constant at each step.  `thm:support`
(l.7026, the paragraph "Theorem minimiser (i) and (ii) on `W`") runs the same induction on a
support, with the operators of the Dirichlet domain `W°`.

This file states the outcome of the induction, the existence of the critical configuration, as
the node of the proof of `thm:minimiser` on which the minimality and the uniqueness are built
(`Core/Minimiser.lean`).

## Main definitions

* `CoreLean.WilsonLoop.HasCriticalFields`: for data regular on `W` with a constant `ε₁ ≤ a₁` there
  is a field critical in `𝔘_W(B ε₁) ∩ 𝔙_W(V)`.

## Main statements

* `CoreLean.WilsonLoop.exists_hasCriticalFields`: the induction of the proof of `thm:minimiser`,
  with `thm:support` (`sorry`).

## Implementation notes

* **The numbers** are chosen by the theorem, as in `Core/CriticalRegular.lean`; the statement is
  monotone in `M₁` and `R` (`CoreLean.WilsonLoop.HoldsOnSupportsAt.mono`) and in `a₁`
  (`CoreLean.WilsonLoop.HasCriticalFields.mono`).
* **Negative constants.**  The Core's constants `ε₁` are nonnegative.  `HasCriticalFields`
  quantifies over every `ε₁ ≤ a₁`, as `CoreLean.WilsonLoop.CriticalOrbit` does, because the
  conclusion `U ∈ 𝔘_W(B ε₁)` does not follow from the case `ε₁ = 0`.  For `ε₁ < 0` the hypothesis
  says that `W` carries no plaquette of the data; on a support this should force `W` to carry no
  plaquette at all (a support with a plaquette has a plaquette of the data: a plaquette of `W`
  with no corner in `Ω₁` is one of `Γ₀`, and otherwise the top nonempty layer has one near `Ω₁`),
  so that `𝔘_W(B ε₁)` is everything.  This case is part of the open statement.

## References

* Core, the proof of `thm:minimiser`(i)-(iii), `lem:data-extension`, `lem:nearby-critical`,
  `lem:critical-regular`, `lem:plaquette-fields`, `lem:landau-constraint`(ii),
  `lem:current-plaquettes`, `thm:support`.
-/

namespace CoreLean

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

section Exists

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} [NeZero R] (hr : G.IsLogRadius r) (D : DomainSeq S e he R)
  (W : Finset (Site S.size)) (hG : G.LieInput)

/-- **Critical fields for regular data** on `W`, for given numbers `a₁` and `B` (the outcome of
the induction in the proof of `thm:minimiser`(i), Core, l.6887, on a support by `thm:support`):
for data `V` regular on `W` with a constant `ε₁ ≤ a₁` there is a field critical in
`𝔘_W(B ε₁) ∩ 𝔙_W(V)`. -/
def HasCriticalFields (a₁ B : ℝ) : Prop :=
  ∀ (V : Data G S) (ε₁ : ℝ), ε₁ ≤ a₁ → IsRegularData hr D W V ε₁ →
    ∃ U : SupportField G W, IsCritical hr D W hG (B * ε₁) V U

variable {hr D W hG}

/-- `HasCriticalFields` for a smaller bound `a₁' ≤ a₁` of the regularity of the data. -/
theorem HasCriticalFields.mono {a₁ B : ℝ} (h : HasCriticalFields hr D W hG a₁ B) {a₁' : ℝ}
    (ha : a₁' ≤ a₁) : HasCriticalFields hr D W hG a₁' B :=
  fun V ε₁ hε₁ hV ↦ h V ε₁ (hε₁.trans ha) hV

end Exists

/-- **A critical configuration for regular data, on every support** (Core, the proof of
`thm:minimiser`(i), l.6887: "The data of the truncated sequences", "The induction", "The bound at
the last step"; on a support by `thm:support`, l.7026).  For a compact connected gauge group with a
logarithm radius `r_G` and a Lie input, and for `L ≥ 3`, there are numbers `M₁ = L^{eM₁}`, `R`,
`a₁ > 0` and `B ≥ 1` such that for every sequence of domains which fits `M₁` and `R`
(`DomainSeq.FitsBlock`) and every support `W` for `M₁` and `R`, data regular on `W` with a constant
`ε₁ ≤ a₁` have a field critical in `𝔘_W(B ε₁) ∩ 𝔙_W(V)`.  In the Core `B = B_lc`, the number of
`lem:critical-regular`, and the conditions on `a₁` are those on `a^v_1` in the proof of
`thm:minimiser`.

The proof is the induction over the truncated sequences `S_m`, `m = 0, …, k` (the Core, l.6890):
* the data `V^{(m-1)}` of `S_{m-1}` from `V^{(m)}` by `lem:data-extension` (with a gauge
  transformation `u_m`), regular with `C'_b ε₁`;
* `m = 0`: `𝔙(V^{(0)}) = {V^{(0)}}`, the kernel of `Q` is trivial, and `lem:current-plaquettes`
  and `lem:critical-regular` place `V^{(0)}` in `𝔘(B_lc C'_b ε₁)`;
* the step: `U_{m-1} ∈ 𝔘(L³ B_lc C'_b ε₁)` for `S_m`; `lem:landau-constraint`(ii) bounds the
  constraint field `𝔟 = 𝖻(V^♭, V₀)` by `K_rep C₁ ε₁` (`lem:data-extension`(iii));
  `lem:nearby-critical` (`thm:critical`(i) through `lem:plaquette-fields`(ii), and the admissible
  transformation of `lem:admissible-explicit`(iii)) gives a critical `U'` with the data `V^♭`;
  `lem:critical-regular` and `lem:problem-covariance` give `U_m`;
* at `m = k`, `lem:critical-regular` for the data `V`, regular with `ε₁`, gives
  `U ∈ 𝔘(B_lc ε₁)`.
Upstream pieces: `retained_landau_gauge` (`thm:landau-gauge`, behind `lem:plaquette-fields`(i)),
`retained_admissible_pair` (`lem:admissible-explicit`), `retained_critical_current`
(`lem:critical-current`), `retained_problem_covariance`, and the abstract
`CoreLean/FixedPointBall.lean` (`prop:fixed-points`).  Missing: truncated sequences in our
setting, `lem:data-extension`, `def:background-field`, `thm:critical`(i), `lem:nearby-critical`.

Departures from the source: the numbers `M₁`, `R` are chosen by the theorem (ledger #94); the
sequences include the condition `20 M₁ a_k < ℓ_𝕋` (#95); `ε₁ < 0` is allowed (see the
implementation notes of the file). -/
theorem exists_hasCriticalFields {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
    {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set GLN))
    {L : ℕ} (hL : 3 ≤ L) :
    ∃ (eM₁ R : ℕ) (a₁ B : ℝ), 0 < a₁ ∧ 1 ≤ B ∧
      HoldsOnSupportsAt L eM₁ R fun D W ↦ HasCriticalFields hr D W hG a₁ B := by
  sorry

end WilsonLoop

end CoreLean
