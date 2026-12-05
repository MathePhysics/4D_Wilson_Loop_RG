import CoreLean.WilsonLoop.Core.FittingSequences
import CoreLean.WilsonLoop.Core.CriticalFields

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
  proved by iterating the halving.
* `CoreLean.WilsonLoop.exists_criticalRegularBound`: `lem:critical-regular` with `thm:support`
  (`sorry`).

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
`ε ≥ B_lc ε₁`.  The bound `max {B_lc ε₁, ε₀ 2⁻ⁿ}` holds for every `n` by induction, the field
being critical in each of these sets. -/
theorem CriticalRegularBound.mem_regularFields (h : CriticalRegularBound hr D W hG c B)
    {V : Data G S} {ε₁ ε₀ : ℝ} (hε₁ : 0 ≤ ε₁) (hV : IsRegularData hr D W V ε₁) (hε₀ : ε₀ ≤ c)
    (hBε₁ : B * ε₁ ≤ c) {U : SupportField G W} (hU : IsCritical hr D W hG ε₀ V U) {ε : ℝ}
    (hε : 0 < ε) (hBε : B * ε₁ ≤ ε) : U ∈ regularFields D W hG ε := by
  rcases le_or_gt ε₀ ε with hle | hlt
  · exact regularFields_mono hle hU.1.1
  have hε₀pos : 0 < ε₀ := hε.trans hlt
  -- the bound after `n` halvings
  have key : ∀ n : ℕ, U ∈ regularFields D W hG (max (B * ε₁) (ε₀ * (1 / 2) ^ n)) := by
    intro n
    induction n with
    | zero => exact regularFields_mono (by simp) hU.1.1
    | succ n ih =>
      have hx : (0 : ℝ) < ε₀ * (1 / 2) ^ n := by positivity
      have hmc : max (B * ε₁) (ε₀ * (1 / 2) ^ n) ≤ c :=
        max_le hBε₁ ((mul_le_of_le_one_right hε₀pos.le (pow_le_one₀ (by norm_num)
          (by norm_num))).trans hε₀)
      refine regularFields_mono ?_ (h V ε₁ _ hε₁ hV hmc hBε₁ U (hU.of_mem_regularFields ih))
      refine max_le (le_max_left _ _) ?_
      rw [pow_succ, ← mul_assoc]
      rcases le_total (B * ε₁) (ε₀ * (1 / 2) ^ n) with hab | hab
      · rw [max_eq_right hab]
        exact le_max_of_le_right (by linarith)
      · rw [max_eq_left hab]
        exact le_max_of_le_left (by linarith)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε hε₀pos) (by norm_num : (1 / 2 : ℝ) < 1)
  refine regularFields_mono (max_le hBε ?_) (key n)
  rw [lt_div_iff₀ hε₀pos] at hn
  linarith

end Bound

/-- **`lem:critical-regular` on every support** (Core, l.6724, proof l.6729, on a support by
`thm:support`, l.7026).  For a compact connected gauge group with a logarithm radius `r_G` and a
Lie input, and for `L ≥ 3`, there are numbers `M₁ = L^{eM₁}`, `R₃`, `c_lc > 0` and `B_lc ≥ 1` such
that for every sequence of domains which fits `M₁` and `R₃` (a block size `M ≥ M₁`,
`RM ≥ R₃ M₁`, `20 M₁ a_k < ℓ_𝕋`; `DomainSeq.FitsBlock`), every support `W` for `M₁` and `R₃`,
data `V` regular on `W` with a constant `ε₁ ≥ 0`, and `ε₀ ≤ c_lc`, `B_lc ε₁ ≤ c_lc`, every field
critical in `𝔘_W(ε₀) ∩ 𝔙_W(V)` lies in `𝔘_W(max {B_lc ε₁, ε₀/2})`.

The proof (Core, l.6729, after `BalabanVAR`, pp. 300-304, Proposition 8) bounds the plaquette of
`U` at a plaquette `p`, in the unit of the largest index `m` with `p` in `Ω_m`, through a sequence
of concentric cubes of the top index `t ∈ {m, m + 1}` which reproduces the layers at `p`; in an
axial gauge continued by the trivial field outside a box the field is critical for this sequence,
hence, by `thm:critical`(ii) at the trivial field, the second solution `𝓗(𝔟)` of its own
constraint field, which is of the size of `ε₁` near `p` and of `ε₀` farther away, where the decay
of `H₀` damps it.  The current then follows from `lem:critical-current` (upstream:
`CoreLean.RetainedVariational.retained_critical_current`, on a set `W`).  Missing in Lean: the
cube sequences of the proof, `thm:critical`(ii) and the decay of `H₀` (`prop:second-operators`,
upstream's `CoreLean.WalkLocal.retained_second_operators` on its Dirichlet pair) in our setting.

Departures from the source: the numbers `M₁`, `R₃` are chosen by the theorem (ledger #94), with
`R₃ ≥ R₁` omitted (#93); the sequences are those which fit `M₁` and `R₃`, which includes the
condition `20 M₁ a_k < ℓ_𝕋` of the remark before `thm:walks` (#95). -/
theorem exists_criticalRegularBound {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
    {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set GLN))
    {L : ℕ} (hL : 3 ≤ L) :
    ∃ (eM₁ R₃ : ℕ) (c B : ℝ), 0 < c ∧ 1 ≤ B ∧
      HoldsOnSupportsAt L eM₁ R₃ fun D W ↦ CriticalRegularBound hr D W hG c B := by
  sorry

end WilsonLoop

end CoreLean
