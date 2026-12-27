module

public import CoreLean.WilsonLoop.Core.MinimalOrbit

/-!
# The minimal configurations of regular data are regular

At numbers at which `thm:minimiser` holds on a support (`MinimalOrbit`, Core
`Continuum Limit Drafts/BALABAN_CORE.tex`), the minimal configurations of data `V` regular with a
constant `ε ≤ a^v_1` form one orbit of the gauge group `𝒢_𝐁`, and that orbit contains a field of
`𝔘_W(B₃ε)`.  So every minimal configuration lies in `𝔘_W(B₃ε)`, not only the one which
`thm:minimiser`(i) produces.  Their gauge covariance is in `Core/MinimalOrbitGauge.lean`.

## Main statements

* `CoreLean.WilsonLoop.IsRegularData.min`: data regular with two constants are regular with their
  minimum.
* `CoreLean.WilsonLoop.MinimalOrbit.mem_regularFields_of_isMinimal`: a minimal configuration of
  regular data with the constant `ε ≤ a^v_1` lies in `𝔘_W(B₃ε)` (`thm:minimiser`(i), with (i′)).
* `CoreLean.WilsonLoop.MinimalOrbit.mem_regularFields_of_isMinimal_of_isRegularData`: the same for
  every constant `ε` of the regularity of the data, when the data are also regular with some
  constant `≤ a^v_1`: the constant `B₃ε` is the linear bound of `thm:minimiser`(i) wherever the
  theorem applies.

## References

* Core `thm:minimiser`(i), `def:regular-data`, `def:minimal`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open SupportField _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
  [NeZero R] {D : DomainSeq S e he R} {W : Finset (Site S.size)} {a₀v a₁v B₃ : ℝ}

omit [NeZero R] in
/-- Data regular on `W` with the constants `ε` and `ε'` are regular with their minimum (Core,
`def:regular-data`). -/
theorem IsRegularData.min {V : Data G S} {ε ε' : ℝ} (h : IsRegularData hr D W V ε)
    (h' : IsRegularData hr D W V ε') : IsRegularData hr D W V (min ε ε') :=
  fun j hj p hp hpW ↦ le_min (h j hj p hp hpW) (h' j hj p hp hpW)

/-- **A minimal configuration of regular data lies in `𝔘(B₃ε)`** (Core, `thm:minimiser`(i), with
the orbit (i′) of the minimal configurations): the minimiser of `CriticalOrbit` lies in
`𝔘(B₃ε)`, every minimal configuration is a gauge transform of it, and `𝔘(B₃ε)` is gauge
invariant (`gauge_mem_regularFields`). -/
theorem MinimalOrbit.mem_regularFields_of_isMinimal (H : MinimalOrbit hr D W hG a₀v a₁v B₃)
    {V : Data G S} {ε : ℝ} (hε : 0 ≤ ε) (hεa : ε ≤ a₁v) (hV : IsRegularData hr D W V ε)
    {U : SupportField G W} (hU : IsMinimal hr D W hG a₀v V U) :
    U ∈ regularFields D W hG (B₃ * ε) := by
  obtain ⟨U₀, hU₀, hmin₀, -⟩ := H.criticalOrbit V ε hε hεa hV
  obtain ⟨g, rfl⟩ := H.isMinimal_orbit V ε hε hεa hV U₀ U hmin₀ hU
  exact gauge_mem_regularFields hU₀ _

/-- **A minimal configuration of data regular with a constant `ε` lies in `𝔘(B₃ε)`, wherever
`thm:minimiser` applies** (Core, `thm:minimiser`(i), with (i′)): if the data are regular with some
constant `0 ≤ ε' ≤ a^v_1`, so that the theorem applies, then for every constant `ε ≥ 0` of their
regularity a minimal configuration lies in `𝔘(B₃ε)`.  The data are regular with `min ε ε'`
(`IsRegularData.min`), and `𝔘(α)` increases with `α`. -/
theorem MinimalOrbit.mem_regularFields_of_isMinimal_of_isRegularData
    (H : MinimalOrbit hr D W hG a₀v a₁v B₃) (hB : 0 ≤ B₃) {V : Data G S} {ε ε' : ℝ} (hε : 0 ≤ ε)
    (hV : IsRegularData hr D W V ε) (hε' : 0 ≤ ε') (hεa : ε' ≤ a₁v)
    (hV' : IsRegularData hr D W V ε') {U : SupportField G W}
    (hU : IsMinimal hr D W hG a₀v V U) : U ∈ regularFields D W hG (B₃ * ε) :=
  regularFields_mono (mul_le_mul_of_nonneg_left (min_le_left ε ε') hB)
    (H.mem_regularFields_of_isMinimal (le_min hε hε') ((min_le_right ε ε').trans hεa)
      (hV.min hV') hU)

end CoreLean.WilsonLoop
