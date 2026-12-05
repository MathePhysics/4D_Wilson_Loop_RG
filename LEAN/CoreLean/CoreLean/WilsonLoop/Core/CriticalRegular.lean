import CoreLean.CriticalRegularArith
import CoreLean.WilsonLoop.Core.SupportedTheorems

/-!
# The bound of a critical configuration — `lem:critical-regular` of the Core

`lem:critical-regular` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, l.6724, proof
l.6729) says that a critical configuration is as regular as its data, up to one half of the bound
with which one starts: there are numbers `R₃ ≥ R₁`, `c_lc > 0` and `B_lc ≥ 1`, depending on `L` and
`G` only, such that for every sequence of domains with the block size `M₁` and a separation
`R ≥ R₃`, data `V` regular with a constant `ε₁ ≥ 0`, and every critical
`U ∈ 𝔘(ε₀) ∩ 𝔙(V)` with `ε₀ ≤ c_lc` and `B_lc ε₁ ≤ c_lc`,
`U ∈ 𝔘(max {B_lc ε₁, ε₀/2})`; consequently `U ∈ 𝔘(ε)` for every `ε > 0` with `ε ≥ B_lc ε₁`.
`thm:support` (l.7026, the paragraph "Lemma critical-regular on `W`") states it on every support.

In the proof of `thm:minimiser` it restores the constant at each step of the induction, gives the
bound `U ∈ 𝔘(B_lc ε₁)` at the last step, and, in the proof of (ii), places every critical field of
`𝔘(a^v_0) ∩ 𝔙(V)` in `𝔘(B_lc ε₁)`.

## Main definitions

* `CoreLean.WilsonLoop.CriticalRegularBound`: the conclusion of `lem:critical-regular` on a set
  `W`, for given numbers `c_lc` and `B_lc`.

## Main statements

* `CoreLean.WilsonLoop.CriticalRegularBound.mem_regularFields`: the "consequently" of the lemma,
  proved by iterating the halving, with upstream's arithmetic
  (`CoreLean/CriticalRegularArith.lean`).
* `CoreLean.WilsonLoop.exists_criticalRegularBound`: `lem:critical-regular` with `thm:support`,
  from upstream's `CoreLean.RetainedVariational.retained_supported_critical_regular_at_least`
  through the support bridges (`Core/SupportBridge.lean`).

## Implementation notes

* **The numbers.**  The block exponent `eM₁`, `R₃`, `c_lc` and `B_lc` are chosen by the theorem
  (`∃`), for `L` and the group; the statement then holds for every sequence which fits `M₁` and
  `R₃` (`CoreLean.WilsonLoop.DomainSeq.FitsBlock`: block size `L^e ≥ M₁`, `R L^e ≥ R₃ M₁`,
  `20 M₁ a_k < ℓ_𝕋`) and every support for `M₁` and `R₃`
  (`CoreLean.WilsonLoop.HoldsOnSupportsAt`), hence for every support for larger numbers.  The
  Core takes `M₁` from `thm:minimiser` (that is, from `thm:propagators`), which is not formalised;
  the statement is monotone in `M₁` and `R₃` (`HoldsOnSupportsAt.mono`), so a proof combining it
  with other lemmas takes the largest `M₁` (ledger #94).  The Core's `R₃ ≥ R₁` (`thm:propagators`)
  is a lower bound which the monotonicity restores (ledger #93).
* **`ε₀`.**  The Core's `ε₀` is positive (`def:minimal`); for `ε₀ ≤ 0` the statement holds
  trivially, since then `𝔘_W(ε₀) ⊆ 𝔘_W(ε₀/2)`.

## References

* Core, `lem:critical-regular` and its proof, `thm:support` (the paragraph on
  `lem:critical-regular`), `def:minimal`, `def:regular-data`.
-/

namespace CoreLean

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

section Bound

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} [NeZero R] (hr : G.IsLogRadius r) (D : DomainSeq S e he R)
  (W : Finset (Site S.size)) (hG : G.LieInput)

/-- **The conclusion of `lem:critical-regular` on `W`** (Core, l.6724, on a support by
`thm:support`), for given numbers `c_lc` and `B_lc`: for data `V` regular on `W` with a constant
`ε₁ ≥ 0`, and `ε₀ ≤ c_lc`, `B_lc ε₁ ≤ c_lc`, every field critical in `𝔘_W(ε₀) ∩ 𝔙_W(V)` lies in
`𝔘_W(max {B_lc ε₁, ε₀/2})`. -/
def CriticalRegularBound (c B : ℝ) : Prop :=
  ∀ (V : Data G S) (ε₁ ε₀ : ℝ), 0 ≤ ε₁ → IsRegularData hr D W V ε₁ → ε₀ ≤ c → B * ε₁ ≤ c →
    ∀ U : SupportField G W, IsCritical hr D W hG ε₀ V U →
      U ∈ regularFields D W hG (max (B * ε₁) (ε₀ / 2))

variable {hr D W hG} {c B : ℝ}

/-- `CriticalRegularBound` for a smaller `c_lc`. -/
theorem CriticalRegularBound.mono (h : CriticalRegularBound hr D W hG c B) {c' : ℝ}
    (hc : c' ≤ c) : CriticalRegularBound hr D W hG c' B :=
  fun V ε₁ ε₀ hε₁ hV hε₀ hBε₁ ↦ h V ε₁ ε₀ hε₁ hV (hε₀.trans hc) (hBε₁.trans hc)

/-- **The consequence of `lem:critical-regular`** (Core, its last sentence): under
`CriticalRegularBound`, a field critical in `𝔘_W(ε₀) ∩ 𝔙_W(V)`, `ε₀ ≤ c_lc`, for data regular
with a constant `ε₁ ≥ 0`, `B_lc ε₁ ≤ c_lc`, lies in `𝔘_W(ε)` for every `ε > 0` with
`ε ≥ B_lc ε₁`.

The field is critical in `𝔘_W(ε^{(l)}) ∩ 𝔙_W(V)` for the sequence `ε^{(0)} = ε₀`,
`ε^{(l+1)} = max {B_lc ε₁, ε^{(l)}/2}` of upstream's `CoreLean/CriticalRegularArith.lean`
(`CriticalRegularArith.iter`), by induction, since every `ε^{(l)}` is at most
`max {B_lc ε₁, ε₀} ≤ c_lc` (`CriticalRegularArith.iterate_small`); and some `ε^{(l)}` is at most
`ε` (`CriticalRegularArith.iterate_reaches`).  The Core's proof says that "each of them is at most
`ε₀`", which fails when `B_lc ε₁ > ε₀` (`CriticalRegularArith.iterate_counterexample`); the
bound by `max {B_lc ε₁, ε₀}` is what the iteration needs. -/
theorem CriticalRegularBound.mem_regularFields (h : CriticalRegularBound hr D W hG c B)
    {V : Data G S} {ε₁ ε₀ : ℝ} (hε₁ : 0 ≤ ε₁) (hV : IsRegularData hr D W V ε₁) (hε₀ : ε₀ ≤ c)
    (hBε₁ : B * ε₁ ≤ c) {U : SupportField G W} (hU : IsCritical hr D W hG ε₀ V U) {ε : ℝ}
    (hε : 0 < ε) (hBε : B * ε₁ ≤ ε) : U ∈ regularFields D W hG ε := by
  rcases le_or_gt ε₀ ε with hle | hlt
  · exact regularFields_mono hle hU.1.1
  have hε₀pos : 0 ≤ ε₀ := (hε.trans hlt).le
  have key : ∀ l, IsCritical hr D W hG (CriticalRegularArith.iter B ε₁ ε₀ l) V U := by
    intro l
    induction l with
    | zero => exact hU
    | succ l ih =>
      exact ih.of_mem_regularFields (h V ε₁ _ hε₁ hV
        (CriticalRegularArith.iterate_small hε₀pos hε₀ hBε₁ l) hBε₁ U ih)
  obtain ⟨l, hl⟩ := CriticalRegularArith.iterate_reaches hε₀pos hε hBε
  exact regularFields_mono hl (key l).1.1

end Bound

/-- **`lem:critical-regular` on every support** (Core, l.6724, proof l.6729, on a support by
`thm:support`, l.7026).  For a compact connected gauge group with a logarithm radius `r_G` and a
Lie input, and for `L ≥ 3`, there are numbers `M₁ = L^{eM₁}`, `R₃`, `c_lc > 0` and `B_lc ≥ 1` such
that for every sequence of domains which fits `M₁` and `R₃` (a block size `M ≥ M₁`,
`RM ≥ R₃ M₁`, `20 M₁ a_k < ℓ_𝕋`; `DomainSeq.FitsBlock`), every support `W` for `M₁` and `R₃`,
data `V` regular on `W` with a constant `ε₁ ≥ 0`, and `ε₀ ≤ c_lc`, `B_lc ε₁ ≤ c_lc`, every field
critical in `𝔘_W(ε₀) ∩ 𝔙_W(V)` lies in `𝔘_W(max {B_lc ε₁, ε₀/2})`.

The Core's proof (l.6729, after `BalabanVAR`, pp. 300-304, Proposition 8) bounds the plaquette
of `U` at a plaquette `p`, in the unit of the largest index `m` with `p` in `Ω_m`, through a
sequence of concentric cubes of the top index `t ∈ {m, m + 1}` which reproduces the layers at `p`;
in an axial gauge continued by the trivial field outside a box the field is critical for this
sequence, hence, by `thm:critical`(ii) at the trivial field, the second solution `𝓗(𝔟)` of its
own constraint field, which is of the size of `ε₁` near `p` and of `ε₀` farther away, where the
decay of `H₀` damps it.  The current then follows from `lem:critical-current`.

**The proof here** takes upstream's formalisation of this argument on a support,
`CoreLean.RetainedVariational.retained_supported_critical_regular_at_least`, in the form
`exists_supportedCriticalRegular` (`Core/SupportedTheorems.lean`: for the block size exactly
`M₁ = L^{m₁}`, `m₁ ≥ m_min`, a separation `R ≥ R₃` and upstream's wide collar `R₃ M₁ a₁`), at
`m₁ = max {m_min, 1}` and `R₁ = 4L`, and reads it on our objects:
* the sequence reblocked to the block size `M₁` (`DomainSeq.reblock`), which changes none of our
  notions, and a support for `R₃ + 1` satisfy upstream's hypotheses for `R₃`
  (`DomainSeq.Support.upstreamSupportAt`);
* regular data are `SupportedRegularData` (`DomainSeq.Support.isRegularData_iff`, for
  `ε₁ ≤ α_M`), `𝔙_W(V)` is `SupportedDataFibre` (`toSupported_mem_supportedDataFibre_iff`, for
  `ε₀ ≤ c₂`), `𝔘_W(α)` is `SupportedRegularField` (`supportedRegularField_toSupported_iff`), and
  the critical fields carry upstream's `SupportedCriticalField` (`IsCritical`).
The number `c_lc` is upstream's, decreased to `c₂` and `α_M` so that the bridges apply.

Departures from the source: the numbers `M₁`, `R₃` are chosen by the theorem (ledger #94), with
`R₃ ≥ R₁` omitted (#93), which loses nothing in this `∃` form: the statement for `R₃` gives the
one for every larger `R₃` (`HoldsOnSupportsAt.mono`); the sequences are those which fit `M₁` and
`R₃`, which includes the condition `20 M₁ a_k < ℓ_𝕋` of the remark before `thm:walks` (#95). -/
theorem exists_criticalRegularBound {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
    {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set GLN))
    {L : ℕ} (hL : 3 ≤ L) :
    ∃ (eM₁ R₃ : ℕ) (c B : ℝ), 0 < c ∧ 1 ≤ B ∧
      HoldsOnSupportsAt L eM₁ R₃ fun D W ↦ CriticalRegularBound hr D W hG c B := by
  by_cases hodd : Odd L
  swap
  · exact ⟨0, 0, 1, 1, one_pos, le_rfl, .of_not_odd hodd⟩
  obtain ⟨mMin, hmMin⟩ := exists_supportedCriticalRegular hG G.isClosed_mats hconn hodd hL
  obtain ⟨R₃, cLC, BLC, hR₃, hcLC, hBLC, hup⟩ := hmMin (max mMin 1) (4 * L) (le_max_left _ _)
  have hL₀ : 0 < L := by omega
  refine ⟨max mMin 1, R₃ + 1, min cLC (min (regAvgSmallConst G r L) (avgDomainConst N r L)), BLC,
    lt_min hcLC (lt_min (regAvgSmallConst_pos G hr.pos hL₀) (avgDomainConst_pos hr.pos hL₀)), hBLC,
    ?_⟩
  intro S e he R _ D hD heM₁ W V ε₁ ε₀ hε₁ hV hε₀ hBε₁ U hU
  simp only [le_min_iff] at hε₀ hBε₁
  obtain ⟨hε₀c, hε₀₂, -⟩ := hε₀
  obtain ⟨hBε₁c, -, hBε₁M⟩ := hBε₁
  rcases lt_or_ge ε₀ 0 with hneg | hε₀0
  · exact regularFields_mono (le_max_of_le_right (by linarith)) hU.1.1
  -- reblock to the block size `M₁`: our support satisfies upstream's hypotheses there
  set D' := D.reblock (max mMin 1) hD.eM₁_le
  have hX := W.upstreamSupportAt hD (Nat.lt_succ_self R₃)
  have hRM := hX.two_mul_L_le (by omega)
  have hε₁M : ε₁ ≤ avgDomainConst N r S.L :=
    hD.L_eq ▸ (le_mul_of_one_le_left hε₁ hBLC).trans hBε₁M
  have hData := ((W.reblock hD.eM₁_le).isRegularData_iff hr (le_max_right _ _) hRM hε₁M).1 hV
  have hfib := (toSupported_mem_supportedDataFibre_iff (D := D') hr hRM
    (hX.supportCollar (by omega)) hG hε₀0 (hD.L_eq ▸ hε₀₂) (V := V) hU.1.1).2 hU.1.2
  have hreg := (supportedRegularField_toSupported_iff (D := D') hG ε₀ U hε₀0).2 hU.1.1
  exact mem_regularFields_of_supportedRegularField (D := D') hG _ U
    (hup hX _ _ ε₀ ε₁ hε₀0 hε₀c hε₁ hBε₁c hData hfib hU.2 hreg)

end WilsonLoop

end CoreLean
