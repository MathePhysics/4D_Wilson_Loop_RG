import CoreLean.WilsonLoop.Core.LabelBoundaryField

/-!
# The gauge covariance of the boundary field of a step — `lem:boundary-covariance`(i)

For a label formed by a step to the order `n + 1` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:boundary-field`), the boundary field `𝐇^{(n)}` is covariant:
`𝐇^{(n)}(𝐔^w)(b) = Ad_{w(b₋)} 𝐇^{(n)}(𝐔)(b)` (`lem:boundary-covariance`(i)).  The objects are in
`Core/LabelBoundaryField.lean`.

## Main statements

* `CoreLean.WilsonLoop.Label.isRegularData_boundaryData_gauge`: the data of `𝐔^w` are regular when
  those of `𝐔` are (`lem:boundary-covariance`(i), first statement; sorried).
* `CoreLean.WilsonLoop.Label.stepBoundaryField_gauge`: `lem:boundary-covariance`(i) (sorried).

## References

* Core, `def:boundary-field`, `eq:covariant-boundary-field`, `lem:boundary-covariance`(i).
-/

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace Label

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] {P : BoundaryParams C G}
  {n : ℕ}

/-- **The data of `𝐔^w` are regular with the constant of the data of `𝐔`** (Core, the proof of
`lem:boundary-covariance`(i), "it is regular with the same constant"): for a label formed by a
step and every gauge transformation `w` of `T^{(0)}` with values in `G`, the mixed data of `𝐔^w`
are regular on `𝖸` with every constant with which those of `𝐔` are; with the minimal orbit, which
does not depend on the data, this is the first statement of `lem:boundary-covariance`(i), that
`𝐇^{(n)}(𝐔^w)` is defined.

The Core's argument: on the plaquettes of the layers of the localised sequence, the data of `𝐔^w`
are those of `𝐔` transformed by `ŵ = w ∘ c` (`DomainSeq.stepCentre`; `lem:chain-transport`(iii),
`fieldAverage_gauge`), and the deviation of a plaquette is invariant under gauge transformations.
On the layers `0, …, n` no bond of a plaquette joins `Ω_{n+1}` to its complement
(`distGE_step_Ω_sdiff_boundarySeq`), so that each datum is an average of `V_{n+1}` or of `V_n`
alone.  On the layer `n + 1` the bonds with an end in `Ω_{n+1}` carry `V_{n+1} = M^{n+1}(𝐔)`, and
they may cross the boundary of `Ω_{n+1}`; they are covariant all the same, since `V_{n+1}`
transforms by `w` at the points of `T^{(n+1)}`, where `ŵ = w`.  The other bonds of the layer carry
the averages `M(V_n)`, which read blocks of the side `L^{n+1}`; by the margin `L^{n+1}` of
`distGE_step_Ω_sdiff_boundarySeq` these blocks lie off `Ω_{n+1}`, where `V_n` transforms by
`ŵ`.  Not yet proved. -/
theorem isRegularData_boundaryData_gauge {ℓ₀ : Label C n} {hk : n < C.k}
    {σ : ℓ₀.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)} {F : GField G C.size} {ε : ℝ}
    (hV : IsRegularData P.hr ((ℓ₀.step σ hLR).boundarySeq P n hk)
      ((ℓ₀.step σ hLR).boundaryRegion n) ((ℓ₀.step σ hLR).boundaryData P n hk F) ε)
    (w : Site C.size → G.carrier) :
    IsRegularData P.hr ((ℓ₀.step σ hLR).boundarySeq P n hk)
      ((ℓ₀.step σ hLR).boundaryRegion n) ((ℓ₀.step σ hLR).boundaryData P n hk (F.gauge w)) ε := by
  sorry

/-- **`lem:boundary-covariance`(i)** (Core): for a configuration `𝐔` at which the boundary field
of the step to the order `n + 1` is defined, and every gauge transformation `w` of `T^{(0)}` with
values in `G`, `𝐇^{(n)}(𝐔^w)(b) = Ad_{w(b₋)} 𝐇^{(n)}(𝐔)(b)` at the bonds `b` of `𝖲` (whose records
`(μ, x)` have the first end `x = b₋`, a point of `T^{(n)}`).  That `𝐇^{(n)}(𝐔^w)` is then defined
is `isRegularData_boundaryData_gauge`.

"Defined" is read as the hypotheses of `thm:minimiser` on the support `𝖸` of the localised
sequence under which the axial minimiser `U_𝖸(𝐔)` is the Core's configuration
(`eq_axialMinimiser`: a closed connected group, `2L ≤ 27 M_c`, the blocks of the layer bonds and
the bonds about `Ω₁` in `𝖸`, `MinimalOrbit`), and the regularity of the data of `𝐔` with the
constant `a^v_1`.  The label is one formed by a step from a label of the order `n` (the setting of
`def:boundary-field`), and the numbers `P` carry the Core's conditions `M ≥ L² M_c` and
`M₁ ≤ M_c` (`BoundaryParams.eMc_add_two_le`, `BoundaryParams.M₁_le`), under which the localised
sequence reaches the boundary of `Ω_{n+1}` (`distGE_step_Ω_sdiff_boundarySeq`); without them the
statement fails (for `M₁` larger than the torus the localised sequence is trivial, and the datum
of a bond of its layer `0` which crosses the boundary of `Ω₁` is not covariant under `ŵ`).

Not yet proved.  The proof of the Core: by `distGE_step_Ω_sdiff_boundarySeq` the data of `𝐔^w`
on the bonds of the layers are those of `𝐔` transformed by `ŵ = w ∘ c` (`DomainSeq.stepCentre`;
`lem:chain-transport`(iii), `fieldAverage_gauge`), and they are regular
(`isRegularData_boundaryData_gauge`), so that `U_𝖸(𝐔^w) = U_𝖸(𝐔)^ŵ` (`lem:problem-covariance`, the
uniqueness in the axial gauge `eq_axialMinimiser`, `ŵ` constant on the blocks of the determining
set); with `DomainSeq.stepTransport_gauge` and the algebra `boundaryValue_gauge` this gives the
statement. -/
theorem stepBoundaryField_gauge [NeZero N] {ℓ₀ : Label C n} {hk : n < C.k}
    {σ : ℓ₀.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)}
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN))
    (hRM : 2 * C.L ≤ 27 * C.L ^ P.eMc)
    (hWL : ((ℓ₀.step σ hLR).boundarySeq P n hk).ContainsLayerBlocks
      ((ℓ₀.step σ hLR).boundaryRegion n))
    (hW : ((ℓ₀.step σ hLR).boundarySeq P n hk).ContainsΩOneBonds
      ((ℓ₀.step σ hLR).boundaryRegion n))
    {B₃ : ℝ} (hM : MinimalOrbit P.hr ((ℓ₀.step σ hLR).boundarySeq P n hk)
      ((ℓ₀.step σ hLR).boundaryRegion n) P.hG P.a₀v P.a₁v B₃)
    (ha₁ : 0 ≤ P.a₁v) {F : GField G C.size}
    (hV : IsRegularData P.hr ((ℓ₀.step σ hLR).boundarySeq P n hk)
      ((ℓ₀.step σ hLR).boundaryRegion n) ((ℓ₀.step σ hLR).boundaryData P n hk F)
      P.a₁v)
    (w : Site C.size → G.carrier) {μ : Fin 4} {x : Site C.size}
    (hx : (μ, x) ∈ (ℓ₀.step σ hLR).boundaryBonds (n + 1)) :
    (ℓ₀.step σ hLR).stepBoundaryField P n hk (F.gauge w) μ x =
      Ad (w x : GLN) ((ℓ₀.step σ hLR).stepBoundaryField P n hk F μ x) := by
  sorry

end Label

end WilsonLoop

end CoreLean

end
