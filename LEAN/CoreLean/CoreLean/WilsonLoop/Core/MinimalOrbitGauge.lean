module

public import CoreLean.WilsonLoop.Core.MinimalOrbit
public import CoreLean.WilsonLoop.Core.VariationalCovariance

/-!
# The minimal configurations of gauge transformed data

At numbers at which `thm:minimiser` holds on a support (`MinimalOrbit`, Core
`Continuum Limit Drafts/BALABAN_CORE.tex`), the minimal configurations of data `V` regular with a
constant `ε ≤ a^v_1` form one orbit of the gauge group `𝒢_𝐁`.  With `lem:problem-covariance`
this makes the minimal configurations of gauge transformed data gauge transforms of those of the
data.  Their regularity is in `Core/MinimalOrbitRegular.lean`.

## Main statements

* `CoreLean.WilsonLoop.MinimalOrbit.exists_eq_gauge_of_isMinimal_gauge`: a minimal configuration of
  the data `V^u` is a gauge transform of every minimal configuration of the regular data `V`
  (`lem:problem-covariance`, with (i′)).

## References

* Core `thm:minimiser`(i), (ii), `lem:problem-covariance`, `def:minimal`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open SupportField _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
  [NeZero R] {D : DomainSeq S e he R} {W : Finset (Site S.size)} {a₀v a₁v B₃ : ℝ}

/-- **The minimal configurations of gauge transformed data are gauge transforms of those of the
data** (Core, `lem:problem-covariance` with the orbit (i′) of `thm:minimiser`): for data `V`
regular with a constant `0 ≤ ε ≤ a^v_1`, a configuration `U'` minimal for `V^u` is `U^w` for every
configuration `U` minimal for `V`, with a gauge transformation `w`.  Indeed `U'^{u⁻¹}` is minimal
for `V` (`isMinimal_gauge_iff`), hence in the orbit of `U` under `𝒢_𝐁`. -/
theorem MinimalOrbit.exists_eq_gauge_of_isMinimal_gauge (H : MinimalOrbit hr D W hG a₀v a₁v B₃)
    {V : Data G S} {ε : ℝ} (hε : 0 ≤ ε) (hεa : ε ≤ a₁v) (hV : IsRegularData hr D W V ε)
    {U U' : SupportField G W} (u : Site S.size → G.carrier) (hU : IsMinimal hr D W hG a₀v V U)
    (hU' : IsMinimal hr D W hG a₀v (V.gauge u) U') :
    ∃ w : Site S.size → G.carrier, U' = U.gauge w := by
  have e : U' = (U'.gauge u⁻¹).gauge u := ((SupportField.gaugeEquiv W u).right_inv U').symm
  rw [e, isMinimal_gauge_iff] at hU'
  obtain ⟨g, hg⟩ := H.isMinimal_orbit V ε hε hεa hV U _ hU hU'
  refine ⟨u * ⇑(g : GaugeTransform G.carrier S.size), ?_⟩
  rw [e, ← hg]
  exact SupportField.gauge_gauge U _ u

end CoreLean.WilsonLoop
