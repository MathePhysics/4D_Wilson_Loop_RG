import CoreLean.WilsonLoop.Core.DeterminingSetBridge
import CoreLean.WilsonLoop.Core.SupportedTheorems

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
* `CoreLean.WilsonLoop.criticalIsStrictMin_of_supportedOrbitComparison`: upstream's comparison
  of the action on a support (`CoreLean.RetainedVariational.RetainedSupportedOrbitComparisonAt`)
  gives `CriticalIsStrictMin`.
* `CoreLean.WilsonLoop.exists_criticalIsStrictMin`: the statement holds at suitable numbers on
  every support, from upstream's
  `CoreLean.RetainedVariational.retained_supported_orbit_comparison_provider`.

## Implementation notes

* **The base point.**  The Core runs the minimality argument at the field `U_♭` of the step
  `k - 1` of the induction, with the constraint field `𝔟 = 𝖻(V^♭, V₀)`, and the uniqueness
  argument at `U` with `𝔟 = 0`.  Here both are run at the critical field `U` itself, with `𝔟 = 0`:
  `lem:slice-convexity` at the pair `(U, J(U))` has the minimum `B_* = 𝒜₁(0)`, and
  `T(B_*) = 𝓗₁(0) = 𝓗(0) = 0` by `thm:critical`(i), (iii), `U` being critical; so
  `F(B_*) = A(U)`, and the hypotheses of `thm:landau-gauge` for `W` hold with `α₁ = 0`.  The data
  `V` enter only through `𝔙_W(V)`, and no regularity of `V` is needed.  The uniqueness (ii) then
  follows from the strictness (`mem_orbit_of_isCritical`), and `thm:critical`(ii) is not used
  separately.  Upstream formalises the argument in this form, for all data, on a support
  (`CoreLean.RetainedVariational.retained_supported_orbit_comparison_provider`); the proof of
  `exists_criticalIsStrictMin` reads it on our fields.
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

/-- **Upstream's comparison of the action is `CriticalIsStrictMin`** (the bridge to
`CoreLean.RetainedVariational.RetainedSupportedOrbitComparisonAt`): on a set `W` with upstream's
collar, for a sequence with `2L ≤ RM` and `0 < a ≤ c₂`, if upstream's comparison holds on the
transported support at `a` for the data `V.toLayer` of all data `V`, then `CriticalIsStrictMin`
holds at `a₀ = c = a`.  The action, the constraint sets, the critical fields and the orbits of
`𝒢_𝐁` are upstream's through `SupportField.supportAction_toSupported`,
`toSupported_mem_supported_iff` and `DomainSeq.mem_orbit_detGauges_iff_toSupported`. -/
theorem criticalIsStrictMin_of_supportedOrbitComparison [NeZero N] (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hW : RetainedVariational.SupportCollar D.toSeqDom
      (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))))
    {a : ℝ} (ha : 0 < a) (hc : a ≤ regAvgSmallConst G r S.L)
    (h : ∀ V : Data G S, RetainedVariational.RetainedSupportedOrbitComparisonAt hG D.toSeqDom
      (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) (V.toLayer D) a) :
    CriticalIsStrictMin hr D W hG a a := by
  intro V U hU U' hU'
  obtain ⟨hUF, hUR⟩ := (toSupported_mem_supported_iff hr hRM hW hG ha.le hc U).2 hU.1
  obtain ⟨hU'F, hU'R⟩ := (toSupported_mem_supported_iff hr hRM hW hG ha.le hc U').2 hU'
  obtain ⟨hle, heq⟩ := h V _ hUF hUR hU.2 _ hU'F hU'R
  simp only [SupportField.supportAction_toSupported] at hle heq
  exact ⟨hle, fun h ↦ D.mem_orbit_detGauges_iff_toSupported.2 (heq h.symm)⟩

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

**The proof here** takes upstream's formalisation of this argument on a support,
`CoreLean.RetainedVariational.retained_supported_orbit_comparison_provider`, in the form
`exists_supportedOrbitComparison` (`Core/SupportedTheorems.lean`: for all data, on a support for
the block size exactly `M₁ = L^{m₁}` and a separation `R ≥ R₂` with upstream's wide collar, of a
sequence with `10 M₁ < L^{m_𝕋}`, and every `0 < a ≤ c_cmp`), and reads it on our objects through
`criticalIsStrictMin_of_supportedOrbitComparison`: the sequence reblocked to `M₁`
(`DomainSeq.reblock`) and a support for `R₂ + 1` satisfy upstream's hypotheses for `R₂`
(`DomainSeq.Support.upstreamSupportAt`), the constraint sets and the action are upstream's
(`toSupported_mem_supported_iff`, `SupportField.supportAction_toSupported`), and the orbits are
those of `𝒢_𝐁` (`DomainSeq.mem_orbit_detGauges_iff_toSupported`).  The numbers: `M₁ = L^{m₁}`,
`R = R₂ + 1` with `R₂ ≥ 2L`, and `a₀ = c = min {c_cmp, c₂}`.

Departures from the source: the numbers are chosen by the theorem (ledger #94); the Core's
relations of `a^v_0` with the numbers of unformalised results are part of the choice of `a₀`
(#93); the sequences include `20 M₁ a_k < ℓ_𝕋` (#95). -/
theorem exists_criticalIsStrictMin {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
    {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set GLN))
    {L : ℕ} (hL : 3 ≤ L) :
    ∃ (eM₁ R : ℕ) (a₀ c : ℝ), 0 < a₀ ∧ 0 < c ∧
      HoldsOnSupportsAt L eM₁ R fun D W ↦ CriticalIsStrictMin hr D W hG a₀ c := by
  by_cases hodd : Odd L
  swap
  · exact ⟨0, 0, 1, 1, one_pos, one_pos, .of_not_odd hodd⟩
  obtain ⟨m₁, R₂, c, -, -, hR₂, hc, hup⟩ :=
    exists_supportedOrbitComparison hG G.isClosed_mats hconn hodd hL 0 (2 * L)
  have hc₂ := regAvgSmallConst_pos G hr.pos (by omega : 0 < L)
  refine ⟨m₁, R₂ + 1, min c (regAvgSmallConst G r L), min c (regAvgSmallConst G r L),
    lt_min hc hc₂, lt_min hc hc₂, ?_⟩
  intro S e he R _ D hD heM₁ W
  -- reblock to the block size `M₁`: our support satisfies upstream's hypotheses there
  have hX := W.upstreamSupportAt hD (Nat.lt_succ_self R₂)
  have hcomp := hup hX hD.ten_mul_lt_toSeqDom_reblock
  exact criticalIsStrictMin_of_supportedOrbitComparison (D := D.reblock m₁ hD.eM₁_le)
    (hX.two_mul_L_le hR₂) (hX.supportCollar (by omega)) (lt_min hc hc₂)
    (hD.L_eq ▸ min_le_right _ _) fun V ↦ hcomp _ _ (lt_min hc hc₂) (min_le_left _ _)

end WilsonLoop

end CoreLean
