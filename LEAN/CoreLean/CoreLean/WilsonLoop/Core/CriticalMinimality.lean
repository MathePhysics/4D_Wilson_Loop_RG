import CoreLean.WilsonLoop.Core.FittingSequences
import CoreLean.WilsonLoop.Core.MinimalOrbit

/-!
# A critical configuration with small plaquettes is the strict minimum up to `𝒢_𝐁`

The proof of `thm:minimiser`(i) in the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, l.6887,
the paragraph "Minimality") shows that the critical configuration `U` of the induction has the
least action on `𝔘(a^v_0) ∩ 𝔙(V)`: a field `W` of this set is brought into the axial gauge of a
critical field `U₀` (`lem:axial-representative`) and then into the Landau gauge
(`lem:plaquette-fields`(i), that is `thm:landau-gauge`), as `e^{i a₀ A_W} U₀` with `A_W = T(B_W)`
(`prop:linearising`), and `A(W) = F(B_W) ≥ F(B_*) = A(U)` by `lem:slice-convexity`, whose minimum
is strict.  The proof of (ii) (l.6911) identifies a second critical field with `U` by
`thm:critical`(ii), (iii) and `lem:admissible-explicit`(iii).

This file states the outcome of these arguments in a form which serves (i), (ii) and the orbit of
the minimisers (i′) at once: **a field critical in `𝔘_W(c) ∩ 𝔙_W(V)` has the least action on
`𝔘_W(a₀) ∩ 𝔙_W(V)`, and every field of this set with the same action lies in its orbit under
`𝒢_𝐁`**.  The equality case is the strictness of `lem:slice-convexity` together with the
uniqueness of the admissible transformation (`lem:admissible-explicit`(iii)).

## Main definitions

* `CoreLean.WilsonLoop.CriticalIsStrictMin`: the statement above on a set `W`, for given numbers
  `a₀` and `c`.

## Main statements

* `CoreLean.WilsonLoop.CriticalIsStrictMin.isMinimal`: a critical field in `𝔘_W(c) ∩ 𝔘_W(a₀)` is
  minimal in `𝔘_W(a₀) ∩ 𝔙_W(V)`.
* `CoreLean.WilsonLoop.CriticalIsStrictMin.mem_orbit_of_isMinimal`: every minimal field is in its
  orbit under `𝒢_𝐁`.
* `CoreLean.WilsonLoop.CriticalIsStrictMin.mem_orbit_of_isCritical`: two critical fields in
  `𝔘_W(c) ∩ 𝔘_W(a₀)` lie in one orbit.
* `CoreLean.WilsonLoop.exists_criticalIsStrictMin`: the statement holds at suitable numbers on
  every support (`sorry`).

## Implementation notes

* **The base point.**  The Core runs the minimality argument at the field `U_♭` of the step
  `k - 1` of the induction, with the constraint field `𝔟 = 𝖻(V^♭, V₀)`, and the uniqueness
  argument at `U` with `𝔟 = 0`.  Here both are run at the critical field `U` itself, with `𝔟 = 0`:
  `lem:slice-convexity` at the pair `(U, J(U))` has the minimum `B_* = 𝒜₁(0)`, and
  `T(B_*) = 𝓗₁(0) = 𝓗(0) = 0` by `thm:critical`(i), (iii), `U` being critical; so
  `F(B_*) = A(U)`, and the hypotheses of `thm:landau-gauge` for `W` hold with `α₁ = 0`.  The data
  `V` enter only through `𝔙_W(V)`, and no regularity of `V` is needed.  The uniqueness (ii) then
  follows from the strictness (`mem_orbit_of_isCritical`), and `thm:critical`(ii) is not used
  separately.
* **The numbers** `a₀` (the Core's conditions on `a^v_0`: `(20L + 3R₁) M₁ L³ a₀ ≤ c'₅`,
  `2(M₁ + 1) C_pf a₀ ≤ min {c₅, a₅}`, `8 B₂ C_pf a₀ ≤ min {a₃, a₄, a₅}`) and `c` (the bound of the
  critical field, `(M₁ + 1) C_pf c ≤ a₅` and `B₂ C_pf c ≤ a₅`) are upper bounds, chosen by the
  theorem; the statement is antitone in both (`CriticalIsStrictMin.mono`).

## References

* Core, the proof of `thm:minimiser`(i)-(iii) (the paragraphs "Minimality" and "(ii)"),
  `lem:slice-convexity`, `thm:critical`, `def:background-field`, `prop:linearising`,
  `lem:plaquette-fields`, `thm:landau-gauge`, `lem:axial-representative`,
  `lem:admissible-explicit`(iii), `thm:support`.
-/

namespace CoreLean

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

section StrictMin

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} [NeZero R] (hr : G.IsLogRadius r) (D : DomainSeq S e he R)
  (W : Finset (Site S.size)) (hG : G.LieInput)

/-- **A critical field with small plaquettes is the strict minimum up to `𝒢_𝐁`**, on `W`, for given
numbers `a₀` and `c` (Core, the proof of `thm:minimiser`(i), (ii), l.6887, with the strictness of
`lem:slice-convexity`; on a support by `thm:support`): for all data `V`, every field `U` critical
in `𝔘_W(c) ∩ 𝔙_W(V)` has `A_W(U) ≤ A_W(U')` for every `U' ∈ 𝔘_W(a₀) ∩ 𝔙_W(V)`, and equality only
for the fields `U'` of the orbit of `U` under `𝒢_𝐁`. -/
def CriticalIsStrictMin (a₀ c : ℝ) : Prop :=
  ∀ (V : Data G S) (U : SupportField G W), IsCritical hr D W hG c V U →
    ∀ U' ∈ constraintSet hr D W hG a₀ V, U.action ≤ U'.action ∧
      (U'.action = U.action → U' ∈ MulAction.orbit (D.detGauges G) U)

variable {hr D W hG} {a₀ c : ℝ}

/-- `CriticalIsStrictMin` for smaller numbers `a₀' ≤ a₀` and `c' ≤ c`. -/
theorem CriticalIsStrictMin.mono (h : CriticalIsStrictMin hr D W hG a₀ c) {a₀' c' : ℝ}
    (ha : a₀' ≤ a₀) (hc : c' ≤ c) : CriticalIsStrictMin hr D W hG a₀' c' :=
  fun V U hU U' hU' ↦ h V U (hU.mono hc) U' ⟨regularFields_mono ha hU'.1, hU'.2⟩

variable {V : Data G S} {U U' : SupportField G W}

/-- **Minimality** (`thm:minimiser`(i)): under `CriticalIsStrictMin`, a field critical in
`𝔘_W(c) ∩ 𝔙_W(V)` which lies in `𝔘_W(a₀)` is minimal in `𝔘_W(a₀) ∩ 𝔙_W(V)`. -/
theorem CriticalIsStrictMin.isMinimal (h : CriticalIsStrictMin hr D W hG a₀ c)
    (hU : IsCritical hr D W hG c V U) (hU₀ : U ∈ regularFields D W hG a₀) :
    IsMinimal hr D W hG a₀ V U :=
  ⟨⟨hU₀, hU.1.2⟩, fun U' hU' ↦ (h V U hU U' hU').1⟩

/-- **The orbit of the minimisers** (the statement (i′)): under `CriticalIsStrictMin`, if `U` is
critical in `𝔘_W(c) ∩ 𝔙_W(V)` and lies in `𝔘_W(a₀)`, every field minimal in
`𝔘_W(a₀) ∩ 𝔙_W(V)` lies in the orbit of `U` under `𝒢_𝐁`. -/
theorem CriticalIsStrictMin.mem_orbit_of_isMinimal (h : CriticalIsStrictMin hr D W hG a₀ c)
    (hU : IsCritical hr D W hG c V U) (hU₀ : U ∈ regularFields D W hG a₀)
    (hU' : IsMinimal hr D W hG a₀ V U') : U' ∈ MulAction.orbit (D.detGauges G) U := by
  obtain ⟨hle, heq⟩ := h V U hU U' hU'.1
  exact heq (le_antisymm (hU'.2 ⟨hU₀, hU.1.2⟩) hle)

/-- **Uniqueness** (`thm:minimiser`(ii)): under `CriticalIsStrictMin`, two fields critical in
`𝔘_W(c) ∩ 𝔙_W(V)` which lie in `𝔘_W(a₀)` lie in one orbit of `𝒢_𝐁`: each has the least action. -/
theorem CriticalIsStrictMin.mem_orbit_of_isCritical (h : CriticalIsStrictMin hr D W hG a₀ c)
    (hU : IsCritical hr D W hG c V U) (hU₀ : U ∈ regularFields D W hG a₀)
    (hU' : IsCritical hr D W hG c V U') (hU'₀ : U' ∈ regularFields D W hG a₀) :
    U' ∈ MulAction.orbit (D.detGauges G) U :=
  h.mem_orbit_of_isMinimal hU hU₀ (h.isMinimal hU' hU'₀)

end StrictMin

/-- **A critical configuration with small plaquettes is the strict minimum up to `𝒢_𝐁`, on every
support** (Core, the proof of `thm:minimiser`(i), (ii), l.6887, "Minimality" and "(ii)", with the
strictness of `lem:slice-convexity`, l.6605; on a support by `thm:support`, l.7026).  For a compact
connected gauge group with a logarithm radius `r_G` and a Lie input, and for `L ≥ 3`, there are
numbers `M₁ = L^{eM₁}`, `R`, `a₀ > 0` and `c > 0` such that for every sequence of domains which
fits `M₁` and `R` (`DomainSeq.FitsBlock`), every support `W` for `M₁` and `R`, and all data `V`,
every field critical in `𝔘_W(c) ∩ 𝔙_W(V)` has the least action `A_W` on `𝔘_W(a₀) ∩ 𝔙_W(V)`, and
the fields of this set with the same action lie in its orbit under `𝒢_𝐁`.

The proof (the Core's argument at the base point `U` with `𝔟 = 0`, see the implementation notes of
the file): for `U'` in the set,
* `lem:axial-representative` gives `g ∈ 𝒢_𝐁` with `U'^g` in the axial gauge of `U`
  (upstream: `CoreLean.RetainedAxialRepresentative.retained_axial_representative_top`);
* `lem:plaquette-fields`(i), that is `thm:landau-gauge` at `U` with `α₁ = 0` (upstream:
  `CoreLean.RetainedGauge.retained_landau_gauge`), gives an admissible `u` and a form `A` in the
  Landau gauge with `(U'^g)^{u⁻¹} = e^{i a₀ A} U`, `‖A‖_{∞,*} ≤ B₂ C_pf a₀` and `𝖷(A) = 0`;
* `prop:linearising`(ii) gives `B` with `T(B) = A` in the set `𝒦₀` of `lem:slice-convexity` at the
  pair `(U, J(U))` (upstream: `CoreLean.WalkLocal.retained_linearising_pair`);
* `lem:slice-convexity` gives `F(B) ≥ F(B_*)`, with equality only for `B = B_*`, and
  `T(B_*) = 𝓗₁(0) = 𝓗(0) = 0` by `thm:critical`(i), (iii) (upstream's abstract
  `CoreLean/SliceConvexity.lean`: `strict_min`, `posDef_of_path`, `eq_zero_of_fixed`; the fixed
  points: `CoreLean/FixedPointBall.lean`);
* so `A_W(U') = F(B) ≥ F(B_*) = A_W(U)`, and in the case of equality `A = 0`, `u = 1` by the
  uniqueness in `lem:admissible-explicit`(iii) (upstream:
  `CoreLean.RetainedAdmissiblePair.retained_admissible_pair`), and `U' = U^{g⁻¹}`.
The numbers: choose `c ≤ a₀`; the proof needs `(M₁ + 1) C_pf c ≤ a₅` for `thm:critical` at the
pair `(U, J(U))`, and `8 B₂ C_pf a₀ ≤ a₄` so that `B_W ∈ 𝒦₀`.
Missing in Lean: `def:background-field`, `prop:fixed-points` and `thm:critical` at the pair
`(U, J(U))`, `lem:slice-convexity` on the lattice, and the bridges of upstream's Landau-gauge,
axial and admissible pieces to our fields on a support (the Dirichlet domain `W°`).

Departures from the source: the numbers are chosen by the theorem (ledger #94); the Core's
relations of `a^v_0` with the numbers of unformalised results are part of the choice of `a₀`
(#93); the sequences include `20 M₁ a_k < ℓ_𝕋` (#95). -/
theorem exists_criticalIsStrictMin {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
    {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set GLN))
    {L : ℕ} (hL : 3 ≤ L) :
    ∃ (eM₁ R : ℕ) (a₀ c : ℝ), 0 < a₀ ∧ 0 < c ∧
      HoldsOnSupportsAt L eM₁ R fun D W ↦ CriticalIsStrictMin hr D W hG a₀ c := by
  sorry

end WilsonLoop

end CoreLean
