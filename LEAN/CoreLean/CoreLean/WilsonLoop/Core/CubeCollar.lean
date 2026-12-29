module

public import CoreLean.WilsonLoop.Core.MinimalOrbit

/-!
# The collar of the minimal sequences — critical fields of the problem of a cube

The problem on a support `W` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:support`)
reads the field near `Ω₁` only; upstream's formalisation of it
(`CoreLean/RetainedSupportRestriction.lean`) asks that `W` contain the collar of `Ω₁` of the
width `2 a₁` (`CoreLean.RetainedVariational.SupportCollar`), and on such sets our critical fields
(`CoreLean.WilsonLoop.IsCritical`) are the Core's (`isCritical_iff_supported`).  This file shows
that the support `X` of a minimal sequence (`def:minimal-sequence`) has this collar, so
that on the problem of a cube (`def:cube-minimiser`(ii), `W = □^{∼4}` with its minimal sequence of
the order `j`) `IsCritical` and `CoreLean.WilsonLoop.MinimalOrbit` say what the Core says.  It
also shows that `□^{∼4}` is a support of this sequence (`def:support`), so that `thm:support`
applies to it (`Core/Minimiser.lean`).

## Main statements

* `CoreLean.WilsonLoop.minimalSeq_supportCollar`: the support `X` of a minimal sequence of `X`
  has upstream's collar, for `M₁ ≥ 2L`.
* `CoreLean.WilsonLoop.cubeSeq_supportCollar`: so does `□^{∼4}` for its minimal sequence.
* `CoreLean.WilsonLoop.cubeSeqSupport`: `□^{∼4}` is a support of its minimal sequence, a case of
  `CoreLean.WilsonLoop.cubeSupportSeqSupport` for `□^{∼l}` (`def:support`), for `R₂ M₁ ≤ M_c ≤ M₂`
  (the remark after `def:minimal-sequence`).
* `CoreLean.WilsonLoop.isCritical_cubeSeq_iff_supported`: on the problem of a cube, `IsCritical`
  is upstream's supported critical notion (the Core's `def:support`(iii)).
* `CoreLean.WilsonLoop.IsMinimal.isCritical_cubeSeq`: `lem:critical`(ii) on the problem of a cube.
* `CoreLean.WilsonLoop.MinimalOrbit.supported_iff_mem_orbit`,
  `CoreLean.WilsonLoop.MinimalOrbit.supported_iff_mem_orbit_cubeSeq`: `thm:minimiser`(ii)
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
  from `Xᶜ`, so that `X` is a support (`CoreLean.WilsonLoop.minimalSeqSupport`,
  `Core/MinimalSequence.lean`; for the cube, `CoreLean.WilsonLoop.cubeSeqSupport`).  The collar of
  the width `2 a₁` needs only the distance `M₁ a₀`.
* **`2L ≤ RM`.**  For the minimal sequences `R = 27` and `M = M_c = L^{e_c}`; the Core's
  `M_c ≥ L R₂ M₁` (`eq:layer-condition`) gives `e_c ≥ 1`, hence `2L ≤ 4L ≤ 27 M_c`
  (`CoreLean.WilsonLoop.Scales.mul_L_le_mul_pow`).

## References

* Core, `def:support`, `def:minimal-sequence` and the remark after it, `def:cube-minimiser`(ii),
  `def:minimal`(i), `lem:critical`(ii), `thm:minimiser`(ii).
-/

@[expose] public section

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
after `def:minimal-sequence`, that `X` is a `DomainSeq.Support` of its minimal sequences, is
`CoreLean.WilsonLoop.minimalSeqSupport`. -/
theorem minimalSeq_supportCollar (hM₁ : 2 * S.L ≤ M₁) :
    SupportCollar (minimalSeq S eMc M₁ X heMc n hn).toSeqDom
      (Site.cast (minimalSeq S eMc M₁ X heMc n hn).size_eq_N0 '' (X : Set (Site S.size))) :=
  DomainSeq.supportCollar_of_distGE hM₁ distGE_minimalSeq_Ω_one

end MinimalSequence

/-- If `R L^a ≤ L^b` for `R ≥ 1` and `L > 1`, then `a ≤ b`: the comparison of the exponents of
block sizes `M₁ = L^{eM₁}` and `M_c = L^{e_c}` from `R₂ M₁ ≤ M_c`. -/
theorem le_of_mul_pow_le_pow {L R a b : ℕ} (hL : 1 < L) (hR : 0 < R) (h : R * L ^ a ≤ L ^ b) :
    a ≤ b :=
  (Nat.pow_le_pow_iff_right hL).1 ((Nat.le_mul_of_pos_left _ hR).trans h)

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

/-- **`□^{∼l}` is a support of its minimal sequence** (Core, the remark after
`def:minimal-sequence`): for the distance `M₁ = L^{eM₁}` of the minimal sequence, `R₂ ≥ 1`,
`R₂ M₁ ≤ M_c` and `M_c ≤ M₂`, `□^{∼l}` is a support (`def:support`) of its minimal sequence of the
order `j` for the numbers `M₁` and `R₂`.  For `l = 4` this is `cubeSeqSupport`. -/
def cubeSupportSeqSupport {l eM₁ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k} {R₂ : ℕ} (hR₂ : 0 < R₂)
    (hMc : R₂ * C.L ^ eM₁ ≤ C.L ^ eMc) (hM₂ : eMc ≤ C.eM₂) :
    (minimalSeq C.toScales eMc (C.L ^ eM₁) (cubeSupport C j hj c l) heMc j hj).Support eM₁ heM₁
      R₂ :=
  have he : eM₁ ≤ eMc := le_of_mul_pow_le_pow (by have := C.three_le_L; omega) hR₂ hMc
  have := C.eM₂_add_two_le
  have := C.eM_le_mT
  have hg : eMc + 1 ≤ C.mT + C.k := by omega
  minimalSeqSupport ((CubeGrid.isUnion_unionSites _).of_dvd (Scales.grid_side_dvd _ _ (by omega)))
    (hg := hg)
    (fun _ ↦ (CubeGrid.isUnion_unionSites _).of_dvd (Scales.grid_side_dvd _ _ (by omega)))
    (pow_pos C.L_pos _) hMc

@[simp]
theorem cubeSupportSeqSupport_sites {l eM₁ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k} {R₂ : ℕ}
    (hR₂ : 0 < R₂)
    (hMc : R₂ * C.L ^ eM₁ ≤ C.L ^ eMc) (hM₂ : eMc ≤ C.eM₂) :
    (cubeSupportSeqSupport C (heMc := heMc) (hj := hj) (c := c) (l := l) (heM₁ := heM₁) hR₂ hMc
      hM₂).sites = cubeSupport C j hj c l :=
  rfl

/-- **`□^{∼4}` is a support of its minimal sequence** (Core, the remark after
`def:minimal-sequence`, used in `def:cube-minimiser`(ii)): for the distance `M₁ = L^{eM₁}` of the
minimal sequence, `R₂ ≥ 1`, `R₂ M₁ ≤ M_c` (the Core has `M_c ≥ L R₂ M₁`, `eq:layer-condition`) and
`M_c ≤ M₂` (`def:parameters`), `□^{∼4}` is a support (`def:support`) of its minimal sequence of
the order `j` for the numbers `M₁` and `R₂`. -/
def cubeSeqSupport {eM₁ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k} {R₂ : ℕ} (hR₂ : 0 < R₂)
    (hMc : R₂ * C.L ^ eM₁ ≤ C.L ^ eMc) (hM₂ : eMc ≤ C.eM₂) :
    (cubeSeq C eMc (C.L ^ eM₁) heMc j hj c).Support eM₁ heM₁ R₂ :=
  cubeSupportSeqSupport C hR₂ hMc hM₂

@[simp]
theorem cubeSeqSupport_sites {eM₁ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k} {R₂ : ℕ} (hR₂ : 0 < R₂)
    (hMc : R₂ * C.L ^ eM₁ ≤ C.L ^ eMc) (hM₂ : eMc ≤ C.eM₂) :
    (cubeSeqSupport C (heMc := heMc) (hj := hj) (c := c) (heM₁ := heM₁) hR₂ hMc hM₂).sites =
      cubeSupport C j hj c 4 :=
  rfl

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
    [ConnectedSpace G.carrier]
    (hM₁ : 2 * C.L ≤ M₁) (hM : 4 * C.L ≤ 27 * C.L ^ eMc) (hε₀ : 0 < ε₀)
    (hc : ε₀ ≤ regAvgSmallConst G r C.L) (hlt : ε'₀ < ε₀)
    (hε'₀ : ε'₀ ≤ criticalMarginConst G C.L)
    (hU : U ∈ regularFields (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4) hG ε'₀) :
    IsCritical hr (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4) hG ε₀ V U :=
  hmin.isCritical hM (cubeSeq_supportCollar C hM₁) hε₀ hc hlt hε'₀ hU

end Cube

/-! ### The minimal orbit with upstream's critical fields -/

section MinimalOrbit

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {hr : G.IsLogRadius r}

/-- **`thm:minimiser`(ii) with the Core's critical fields**: under `MinimalOrbit`, on a set `W`
with upstream's collar, for a sequence with `2L ≤ RM`, `0 ≤ a^v_0 ≤ c₂` and data regular with a
constant `0 ≤ ε₁ ≤ a^v_1`, the fields `U'` on `W` whose supported configuration is a critical
configuration of upstream's supported problem with the constant `a^v_0` (`IsSupportedCritical`,
the critical configurations of `def:support`(iii)) form the orbit of any minimal field under
`𝒢_𝐁`. -/
theorem MinimalOrbit.supported_iff_mem_orbit {S : Scales} {e : ℕ} {he : e ≤ S.mT}
    {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {W : Finset (Site S.size)} {hG : G.LieInput}
    {a₀v a₁v B₃ : ℝ} (H : MinimalOrbit hr D W hG a₀v a₁v B₃) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hW : SupportCollar D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))))
    (ha : 0 ≤ a₀v) (hc : a₀v ≤ regAvgSmallConst G r S.L) {V : Data G S} {ε₁ : ℝ}
    (hε₁₀ : 0 ≤ ε₁) (hε₁ : ε₁ ≤ a₁v) (hV : IsRegularData hr D W V ε₁) {U : SupportField G W}
    (hU : IsMinimal hr D W hG a₀v V U) (U' : SupportField G W) :
    IsSupportedCritical D W hG a₀v V U' ↔ U' ∈ MulAction.orbit (D.detGauges G) U := by
  rw [← isCritical_iff_supported hRM hW ha hc]
  exact H.isCritical_iff_mem_orbit hε₁₀ hε₁ hV hU U'

variable {C : CubeSystem} {eMc M₁ : ℕ} {heMc : eMc ≤ C.mT} {j : ℕ} {hj : j ≤ C.k}
  {c : (C.s j hj).Idx} {hG : G.LieInput} {a₀v a₁v B₃ : ℝ}

/-- **`thm:minimiser`(ii) on the problem of a cube with the Core's critical fields**: under
`MinimalOrbit` for the problem of the cube (`def:cube-minimiser`(ii), `W = □^{∼4}`), for
`M₁ ≥ 2L`, `2L ≤ 27 M_c`, `0 ≤ a^v_0 ≤ c₂` and regular data, the critical configurations of
upstream's supported problem on `W` (`IsSupportedCritical`) form the orbit of any minimal field
under `𝒢_𝐁`. -/
theorem MinimalOrbit.supported_iff_mem_orbit_cubeSeq
    (H : MinimalOrbit hr (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4) hG a₀v a₁v B₃)
    (hM₁ : 2 * C.L ≤ M₁) (hM : 2 * C.L ≤ 27 * C.L ^ eMc) (ha : 0 ≤ a₀v)
    (hc : a₀v ≤ regAvgSmallConst G r C.L) {V : Data G C.toScales} {ε₁ : ℝ} (hε₁₀ : 0 ≤ ε₁)
    (hε₁ : ε₁ ≤ a₁v)
    (hV : IsRegularData hr (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4) V ε₁)
    {U : SupportField G (cubeSupport C j hj c 4)}
    (hU : IsMinimal hr (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4) hG a₀v V U)
    (U' : SupportField G (cubeSupport C j hj c 4)) :
    IsSupportedCritical (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4) hG a₀v V U' ↔
      U' ∈ MulAction.orbit ((cubeSeq C eMc M₁ heMc j hj c).detGauges G) U :=
  H.supported_iff_mem_orbit hM (cubeSeq_supportCollar C hM₁) ha hc hε₁₀ hε₁ hV hU U'

end MinimalOrbit

end WilsonLoop

end CoreLean
