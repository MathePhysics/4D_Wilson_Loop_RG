import CoreLean.WilsonLoop.Core.MinimalOrbit

/-!
# The collar of the minimal sequences — critical fields of the problem of a cube

The problem on a support `W` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:support`,
l.6995) reads the field near `Ω₁` only; upstream's formalisation of it
(`CoreLean/RetainedSupportRestriction.lean`) asks that `W` contain the collar of `Ω₁` of the
width `2 a₁` (`CoreLean.RetainedVariational.SupportCollar`), and on such sets our critical fields
(`CoreLean.WilsonLoop.IsCritical`) are the Core's (`isCritical_iff_supported`).  This file shows
that the support `X` of a minimal sequence (`def:minimal-sequence`, l.7333) has this collar, so
that on the problem of a cube (`def:cube-minimiser`(ii), `W = □^{∼4}` with its minimal sequence of
the order `j`) `IsCritical` and the hypothesis `CoreLean.WilsonLoop.MinimalOrbit` say what the
Core says.

## Main statements

* `CoreLean.WilsonLoop.minimalSeq_supportCollar`: the support `X` of a minimal sequence of `X`
  has upstream's collar, for `M₁ ≥ 2L`.
* `CoreLean.WilsonLoop.cubeSeq_supportCollar`: so does `□^{∼4}` for its minimal sequence.
* `CoreLean.WilsonLoop.isCritical_cubeSeq_iff_supported`: on the problem of a cube, `IsCritical`
  is upstream's supported critical notion (the Core's `def:support`(iii)).
* `CoreLean.WilsonLoop.IsMinimal.isCritical_cubeSeq`: `lem:critical`(ii) on the problem of a cube.
* `CoreLean.WilsonLoop.MinimalOrbit.supported_iff_exists_detGauges`,
  `CoreLean.WilsonLoop.MinimalOrbit.supported_iff_exists_detGauges_cubeSeq`: `thm:minimiser`(ii)
  of `MinimalOrbit` with the critical fields of upstream's supported problem
  (`CoreLean.WilsonLoop.IsSupportedCritical`), on a set with the collar and on the problem of a
  cube.

The general criterion, a set whose complement has the distance `d ≥ 2L` from `Ω₁` has the
collar, is `CoreLean.WilsonLoop.DomainSeq.supportCollar_of_distGE`
(`Core/SupportedFibreBridge.lean`).

## Implementation notes

* **The width of the collar.**  `def:minimal-sequence` puts `Ω₁(X)` at the `ℓ^∞`-distance
  `M₁ a₀` from `Xᶜ` (`CoreLean.WilsonLoop.distGE_minimalSeq_Ω_one`), and the Core's `M₁ ≥ L²`
  (`def:support`, `thm:minimiser`) gives `M₁ a₀ ≥ 2L a₀ = 2 a₁`
  (`CoreLean.WilsonLoop.Scales.two_mul_L_le_sq`).  In the formalisation `M₁` is a parameter of
  `minimalSeq`, so the statements assume `2L ≤ M₁`, which the Core's parameters imply.
* **The support of the minimal sequence.**  The remark after `def:minimal-sequence` gives more:
  for `X` a union of cubes of `π^{M_c}_1`, `Ω₁(X)` lies at the distance `M_c a₁ ≥ L R₂ M₁ a₁`
  from `Xᶜ`, so that `X` is a support (`CoreLean.WilsonLoop.DomainSeq.Support`).  That argument
  (the cubes of a grid touching a deep cube lie in `X`) is not formalised here (ledger #71); the
  collar of the width `2 a₁` needs only the distance `M₁ a₀`.
* **`2L ≤ RM`.**  For the minimal sequences `R = 27` and `M = M_c = L^{e_c}`; the Core's
  `M_c ≥ L R₂ M₁` (`eq:layer-condition`) gives `e_c ≥ 1`, hence `2L ≤ 4L ≤ 27 M_c`
  (`CoreLean.WilsonLoop.Scales.mul_L_le_mul_pow`).

## References

* Core, `def:support`, `def:minimal-sequence` and the remark after it, `def:cube-minimiser`(ii),
  `def:minimal`(i), `lem:critical`(ii), `thm:minimiser`(ii).
-/

open Finset

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open RetainedVariational

/-! ### The collar of a minimal sequence -/

section MinimalSequence

variable {S : Scales} {eMc M₁ : ℕ} {X : Finset (Site S.size)} {heMc : eMc ≤ S.mT} {n : ℕ}
  {hn : n ≤ S.k}

/-- **The support of a minimal sequence has upstream's collar** (Core, `def:minimal-sequence`):
`Ω₁(X)` lies at the distance `M₁ a₀ ≥ 2 a₁` from `Xᶜ`, so `X` has upstream's collar, for
`M₁ ≥ 2L` (the Core has `M₁ ≥ L²`, `CoreLean.WilsonLoop.Scales.two_mul_L_le_sq`).  The remark
after `def:minimal-sequence` (that `X` is a `DomainSeq.Support` of its minimal sequences) is
stronger and not formalised here (ledger #71). -/
theorem minimalSeq_supportCollar (hM₁ : 2 * S.L ≤ M₁) :
    SupportCollar (minimalSeq S eMc M₁ X heMc n hn).toSeqDom
      (Site.cast (minimalSeq S eMc M₁ X heMc n hn).size_eq_N0 '' (X : Set (Site S.size))) :=
  DomainSeq.supportCollar_of_distGE hM₁ distGE_minimalSeq_Ω_one

end MinimalSequence

/-! ### The problem of a cube -/

section Cube

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  (C : CubeSystem) {eMc M₁ : ℕ} {heMc : eMc ≤ C.mT} {j : ℕ} {hj : j ≤ C.k} {c : (C.s j hj).Idx}

/-- **`□^{∼4}` has upstream's collar for its minimal sequence** (Core, `def:cube-minimiser`(ii),
`def:minimal-sequence`), for `M₁ ≥ 2L`. -/
theorem cubeSeq_supportCollar (hM₁ : 2 * C.L ≤ M₁) :
    SupportCollar (cubeSeq C eMc M₁ heMc j hj c).toSeqDom
      (Site.cast (cubeSeq C eMc M₁ heMc j hj c).size_eq_N0 ''
        (cubeSupport C j hj c 4 : Set (Site C.size))) :=
  minimalSeq_supportCollar hM₁

variable {C} {hG : G.LieInput} {ε₀ : ℝ} {V : Data G C.toScales}
  {U : SupportField G (cubeSupport C j hj c 4)}

/-- **The critical fields of the problem of a cube are the Core's** (`def:cube-minimiser`(ii),
`def:minimal`(i), `def:support`(iii)): for `M₁ ≥ 2L`, `2L ≤ 27 M_c` and `0 ≤ ε₀ ≤ c₂`, `U` is
critical in `𝔘_W(ε₀) ∩ 𝔙_W(V)`, `W = □^{∼4}`, if and only if its supported configuration is a
critical configuration of upstream's supported problem (`IsSupportedCritical`). -/
theorem isCritical_cubeSeq_iff_supported [NeZero N] (hM₁ : 2 * C.L ≤ M₁)
    (hM : 2 * C.L ≤ 27 * C.L ^ eMc) (hε : 0 ≤ ε₀) (hc : ε₀ ≤ regAvgSmallConst G r C.L) :
    IsCritical hr (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4) hG ε₀ V U ↔
      IsSupportedCritical (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4) hG ε₀ V U :=
  isCritical_iff_supported hM (cubeSeq_supportCollar C hM₁) hε hc

/-- **`lem:critical`(ii) on the problem of a cube**: for `M₁ ≥ 2L`, `4L ≤ 27 M_c`,
`0 < ε₀ ≤ c₂` and `ε'₀ < ε₀` with `ε'₀ ≤ criticalMarginConst G L`, a field `U ∈ 𝔘_W(ε'₀)`,
`W = □^{∼4}`, which is minimal in `𝔘_W(ε₀) ∩ 𝔙_W(V)` is critical there
(`CoreLean.WilsonLoop.IsMinimal.isCritical`). -/
theorem IsMinimal.isCritical_cubeSeq [NeZero N] {ε'₀ : ℝ}
    (hmin : IsMinimal hr (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4) hG ε₀ V U)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hM₁ : 2 * C.L ≤ M₁) (hM : 4 * C.L ≤ 27 * C.L ^ eMc) (hε₀ : 0 < ε₀)
    (hc : ε₀ ≤ regAvgSmallConst G r C.L) (hlt : ε'₀ < ε₀)
    (hε'₀ : ε'₀ ≤ criticalMarginConst G C.L)
    (hU : U ∈ regularFields (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4) hG ε'₀) :
    IsCritical hr (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4) hG ε₀ V U :=
  hmin.isCritical hconn hM (cubeSeq_supportCollar C hM₁) hε₀ hc hlt hε'₀ hU

end Cube

/-! ### The minimal orbit with upstream's critical fields -/

section MinimalOrbit

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {hr : G.IsLogRadius r}

/-- **`thm:minimiser`(ii) with the Core's critical fields**: under `MinimalOrbit`, on a set `W`
with upstream's collar, for a sequence with `2L ≤ RM`, `0 ≤ a^v_0 ≤ c₂` and data regular with a
constant `ε₁ ≤ a^v_1`, the fields `U'` on `W` whose supported configuration is a critical
configuration of upstream's supported problem with the constant `a^v_0` (`IsSupportedCritical`,
the critical configurations of `def:support`(iii)) are exactly the transforms of any minimal
field by `𝒢_𝐁`. -/
theorem MinimalOrbit.supported_iff_exists_detGauges {S : Scales} {e : ℕ} {he : e ≤ S.mT}
    {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {W : Finset (Site S.size)} {hG : G.LieInput}
    {a₀v a₁v B₃ : ℝ} (H : MinimalOrbit hr D W hG a₀v a₁v B₃) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hW : SupportCollar D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))))
    (ha : 0 ≤ a₀v) (hc : a₀v ≤ regAvgSmallConst G r S.L) {V : Data G S} {ε₁ : ℝ}
    (hε₁ : ε₁ ≤ a₁v) (hV : IsRegularData hr D W V ε₁) {U : SupportField G W}
    (hU : IsMinimal hr D W hG a₀v V U) (U' : SupportField G W) :
    IsSupportedCritical D W hG a₀v V U' ↔ ∃ u ∈ D.detGauges G, U' = U.gauge u := by
  rw [← isCritical_iff_supported hRM hW ha hc]
  exact H.isCritical_iff_exists_detGauges hε₁ hV hU U'

variable {C : CubeSystem} {eMc M₁ : ℕ} {heMc : eMc ≤ C.mT} {j : ℕ} {hj : j ≤ C.k}
  {c : (C.s j hj).Idx} {hG : G.LieInput} {a₀v a₁v B₃ : ℝ}

/-- **`thm:minimiser`(ii) on the problem of a cube with the Core's critical fields**: under
`MinimalOrbit` for the problem of the cube (`def:cube-minimiser`(ii), `W = □^{∼4}`), for
`M₁ ≥ 2L`, `2L ≤ 27 M_c`, `0 ≤ a^v_0 ≤ c₂` and regular data, the critical configurations of
upstream's supported problem on `W` (`IsSupportedCritical`) are exactly the transforms of any
minimal field by `𝒢_𝐁`. -/
theorem MinimalOrbit.supported_iff_exists_detGauges_cubeSeq
    (H : MinimalOrbit hr (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4) hG a₀v a₁v B₃)
    (hM₁ : 2 * C.L ≤ M₁) (hM : 2 * C.L ≤ 27 * C.L ^ eMc) (ha : 0 ≤ a₀v)
    (hc : a₀v ≤ regAvgSmallConst G r C.L) {V : Data G C.toScales} {ε₁ : ℝ} (hε₁ : ε₁ ≤ a₁v)
    (hV : IsRegularData hr (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4) V ε₁)
    {U : SupportField G (cubeSupport C j hj c 4)}
    (hU : IsMinimal hr (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4) hG a₀v V U)
    (U' : SupportField G (cubeSupport C j hj c 4)) :
    IsSupportedCritical (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4) hG a₀v V U' ↔
      ∃ u ∈ (cubeSeq C eMc M₁ heMc j hj c).detGauges G, U' = U.gauge u :=
  H.supported_iff_exists_detGauges hM (cubeSeq_supportCollar C hM₁) ha hc hε₁ hV hU U'

end MinimalOrbit

end WilsonLoop

end CoreLean
