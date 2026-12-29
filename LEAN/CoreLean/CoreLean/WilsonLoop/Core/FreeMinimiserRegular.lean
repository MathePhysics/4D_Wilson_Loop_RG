module

public import CoreLean.WilsonLoop.Core.MinimalOrbitGauge
public import CoreLean.WilsonLoop.Core.MinimalOrbitRegular
public import CoreLean.WilsonLoop.Core.PairSpaceGauge
public import CoreLean.WilsonLoop.Core.SequenceSupport
public import CoreLean.WilsonLoop.Core.StraightPlaquettes

/-!
# The minimiser with free data at a field with small plaquettes

The minimiser with free data `U_{n,Z}(V)` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`sec:free-data`; `CubeTestParams.freeMinimiser`) is the minimal configuration, in the axial gauge,
of the minimal sequence of `Z` of the order `n` for the data `M^i(Q^{s*}_n V)`.  This file proves
the two properties of it which the proof of `prop:box-general`(i) reads from `thm:minimiser` and
`lem:problem-covariance`, at numbers at which `thm:minimiser` holds on `Z` (`MinimalOrbit`):

* its data are averages of the straight extension, so they are regular with the constant `ε` of the
  plaquettes of `V` in `Z`, and `U_{n,Z}(V) ∈ 𝔘_Z(B₃ ε)`;
* `U_{n,Z}(V^u)` is a gauge transform of `U_{n,Z}(V)`.

## Main definitions

* `CoreLean.WilsonLoop.CubeTestParams.freeSeqSupport`: a union `Z` of cubes of `π_n` as a support
  of its minimal sequence of the order `n`.

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.fits_freeSeq`,
  `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.minimalOrbit_freeSeq`: the minimal
  sequence with free data fits the numbers of `thm:minimiser`, which holds on it with the support
  `Z`.
* `CoreLean.WilsonLoop.CubeTestParams.isRegularData_cubeData_freeSeq`: the data of `U_{n,Z}(V)`
  are regular on `Z` with the constant of the plaquettes of `V` in `Z`.
* `CoreLean.WilsonLoop.CubeTestParams.freeMinimiser_mem_regularFields`:
  `U_{n,Z}(V) ∈ 𝔘_Z(B₃ ε)` where it is defined, for `V` with plaquettes in `Z` at most `ε`.
* `CoreLean.WilsonLoop.CubeTestParams.exists_freeMinimiser_gauge_eq`,
  `CubeTestParams.exists_freeMinimiser_smul_eq`: `U_{n,Z}(V^u) = U_{n,Z}(V)^w` for a gauge
  transformation `w`, where both are defined.
* `CoreLean.WilsonLoop.CubeTestParams.isFreeDefined_smul_iff`,
  `CubeTestParams.plaqDev_freeMinimiser_smul`: under the hypotheses of `thm:minimiser`
  (`DomainSeq.MinimiserUniquenessHyp`), `U_{n,Z}` is defined at `V^u` iff it is at `V`, and its
  plaquettes in `Z` are gauge invariant.

## Implementation notes

* **No smallness of `ε`.**  `U_{n,Z}(V)` is defined only where the data are regular with the
  constant `a^v_1` (`CubeTestParams.IsFreeDefined`), so `thm:minimiser` applies there, and its
  linear bound holds with the constant `ε` of the plaquettes of `V` whatever its size
  (`MinimalOrbit.mem_regularFields_of_isMinimal_of_isRegularData`).

## References

* Core `prop:box-general`(i) and its proof, `sec:free-data`, `thm:minimiser`(i),
  `lem:problem-covariance`, `def:minimal-sequence`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-! ### `thm:minimiser` on the minimal sequence of a union of cubes of `π_n` -/

namespace CubeTestParams

variable {G : GaugeGroup N} {C : CubeSystem} (P : CubeTestParams C G) {n : ℕ} {hn : n ≤ C.k}
  {Z : Finset (Site C.size)}

/-- **A union of cubes of `π_n` is a support of its minimal sequence of the order `n`** (Core, the
remark after `def:minimal-sequence`, used in `sec:free-data`): for the numbers `M₁' = L^{eM₁}` and
`R₂ ≥ 1` of the support with `R₂ M₁' ≤ M_c`, a distance `M₁ ≥ 1` of the minimal sequence, and
`M_c ≤ M₂` (`def:parameters`), a union `Z` of cubes of `π_n` is a support (`def:support`) of its
minimal sequence of the order `n`: `π_n` is `π^{M_c}_j` with `j ≥ 2`, since `M ≥ L² M₂`
(`CubeGrid.IsUnion.minimalSeqSupport`). -/
def freeSeqSupport {eM₁ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k} {R₂ : ℕ} (hR₂ : 0 < R₂) (hM₁ : 0 < P.M₁)
    (hMc : R₂ * C.L ^ eM₁ ≤ C.L ^ P.eMc) (hM₂ : P.eMc ≤ C.eM₂) (hZ : (C.pi n hn).IsUnion Z) :
    (P.freeSeq n hn Z).Support eM₁ heM₁ R₂ :=
  have he : eM₁ ≤ P.eMc := le_of_mul_pow_le_pow (by have := C.three_le_L; omega) hR₂ hMc
  have := C.eM₂_add_two_le
  have := C.eM_le_mT
  have hjk : P.eMc + (C.eM - P.eMc + n) ≤ C.mT + C.k := by omega
  have hgn : C.eM + n ≤ C.mT + C.k := by omega
  CubeGrid.IsUnion.minimalSeqSupport (hjk := hjk)
    (hZ.of_dvd (Scales.grid_side_dvd hjk hgn (by omega))) (by omega) (by omega) hM₁ hMc

@[simp]
theorem freeSeqSupport_sites {eM₁ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k} {R₂ : ℕ} (hR₂ : 0 < R₂)
    (hM₁ : 0 < P.M₁) (hMc : R₂ * C.L ^ eM₁ ≤ C.L ^ P.eMc) (hM₂ : P.eMc ≤ C.eM₂)
    (hZ : (C.pi n hn).IsUnion Z) :
    (P.freeSeqSupport (heM₁ := heM₁) hR₂ hM₁ hMc hM₂ hZ).sites = Z :=
  rfl

end CubeTestParams

namespace MinimiserConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {C : CubeSystem}
  {eMc : ℕ} {heMc : eMc ≤ C.mT} {n : ℕ} {hn : n ≤ C.k} {Z : Finset (Site C.size)}

/-- **The minimal sequence with free data fits the numbers of the theorem** (Core,
`sec:free-data`): for `R₂ M₁ ≤ M_c`, the minimal sequence of `Z` of the order `n`, with the block
size `M_c` and the separation `27`, fits `K`. -/
theorem fits_freeSeq (hL : C.L = L) (hMc : K.R₂ * K.M₁ ≤ C.L ^ eMc) :
    K.Fits ((K.cubeTestParams hr hG C eMc heMc).freeSeq n hn Z) :=
  fits_of_le hL heMc hMc (by norm_num) le_rfl _

/-- **`MinimalOrbit` for the minimal sequence with free data** (Core, the proof of
`prop:box-general`(i): "by `thm:minimiser`(i) on the support `X`"): at the numbers of the theorem,
for the minimal sequence of a union `Z` of cubes of `π_n` of the order `n` with the distance `M₁`
and a block size `M_c` with `R₂ M₁ ≤ M_c ≤ M₂`; `Z` is a support of it
(`CubeTestParams.freeSeqSupport`). -/
theorem IsMinimalOrbit.minimalOrbit_freeSeq (h : K.IsMinimalOrbit hr hG) (hL : C.L = L)
    (hMc : K.R₂ * K.M₁ ≤ C.L ^ eMc) (hM₂ : eMc ≤ C.eM₂) (hZ : (C.pi n hn).IsUnion Z) :
    MinimalOrbit hr ((K.cubeTestParams hr hG C eMc heMc).freeSeq n hn Z) Z hG K.a₀v K.a₁v
      K.B₃ := by
  have hK := fits_freeSeq (hr := hr) (hG := hG) (heMc := heMc) (hn := hn) (Z := Z) hL hMc
  subst hL
  exact h.minimalOrbit hK (heM₁ := DomainSeq.FitsBlock.eM₁_le_add hK)
    ((K.cubeTestParams hr hG C eMc heMc).freeSeqSupport K.R₂_pos (pow_pos C.L_pos _) hMc hM₂ hZ)

end MinimiserConstants

/-! ### The regularity and the gauge covariance of `U_{n,Z}` -/

namespace CubeTestParams

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {P : CubeTestParams C G}
  {𝔱 : TransportRule G C.toScales} {n : ℕ} {hn : n ≤ C.k} {Z : Finset (Site C.size)}
  {V : GField G (C.cellNum n)} {B₃ : ℝ}

variable (P) in
/-- **The data of `U_{n,Z}(V)` are regular with the constant of the plaquettes of `V`** (Core, the
proof of `prop:box-general`(i): "the data of `U^r_0` are averages of the straight extension of
`V^r_Λ`, so they are regular with the constant `B₈ M⁶ ε`"), for `Z` a union of cells of the order
`n`. -/
theorem isRegularData_cubeData_freeSeq {ε : ℝ} (hV : C.PlaqSmallOn n hn Z ε V) (hε : 0 ≤ ε)
    (hZ : (C.cells n hn).IsUnion Z) :
    IsRegularData P.hr (P.freeSeq n hn Z) Z (cubeData C P.hr n hn V) ε :=
  hV.isRegularData_cubeData P.hr (P.freeSeq n hn Z) hε hZ (P.freeSeq_Ω_succ n hn Z)

/-- **`U_{n,Z}(V) ∈ 𝔘_Z(B₃ ε)`** (Core, the proof of `prop:box-general`(i), by `thm:minimiser`(i))
for a field `V` whose plaquettes in `Z` are at most `ε`, where `U_{n,Z}(V)` is defined, at numbers
at which `thm:minimiser` holds on `Z` (`MinimalOrbit`). -/
theorem freeMinimiser_mem_regularFields
    (H : MinimalOrbit P.hr (P.freeSeq n hn Z) Z P.hG P.a₀v P.a₁v B₃) (hB : 0 ≤ B₃)
    (ha : 0 ≤ P.a₁v) (hd : P.IsFreeDefined 𝔱 n hn Z V) {ε : ℝ}
    (hV : C.PlaqSmallOn n hn Z ε V) (hε : 0 ≤ ε) (hZ : (C.cells n hn).IsUnion Z) :
    P.freeMinimiser 𝔱 n hn Z V ∈ regularFields (P.freeSeq n hn Z) Z P.hG (B₃ * ε) :=
  H.mem_regularFields_of_isMinimal_of_isRegularData hB hε
    (P.isRegularData_cubeData_freeSeq hV hε hZ) ha le_rfl hd.1 (freeMinimiser_spec hd).1

/-- **`U_{n,Z}(V^u)` is a gauge transform of `U_{n,Z}(V)`** (Core, the proof of
`prop:box-general`(i), by `lem:problem-covariance` and the uniqueness in `thm:minimiser`), where
both are defined: the data of `V^u` are the gauge transforms of the data of `V` by the
transformation equal to `u(y)` on the block of `y` (`cubeData_gauge`). -/
theorem exists_freeMinimiser_gauge_eq
    (H : MinimalOrbit P.hr (P.freeSeq n hn Z) Z P.hG P.a₀v P.a₁v B₃) (ha : 0 ≤ P.a₁v)
    (u : Site (C.cellNum n) → G.carrier) (hd : P.IsFreeDefined 𝔱 n hn Z V)
    (hd' : P.IsFreeDefined 𝔱 n hn Z (V.gauge u)) :
    ∃ w : Site C.size → G.carrier,
      P.freeMinimiser 𝔱 n hn Z (V.gauge u) = (P.freeMinimiser 𝔱 n hn Z V).gauge w := by
  have h' := (freeMinimiser_spec hd').1
  rw [cubeData_gauge] at h'
  exact H.exists_eq_gauge_of_isMinimal_gauge ha le_rfl hd.1 _ (freeMinimiser_spec hd).1 h'

/-- **`U_{n,Z}(u • V)` is a gauge transform of `U_{n,Z}(V)`**: `exists_freeMinimiser_gauge_eq`
for the gauge action. -/
theorem exists_freeMinimiser_smul_eq
    (H : MinimalOrbit P.hr (P.freeSeq n hn Z) Z P.hG P.a₀v P.a₁v B₃) (ha : 0 ≤ P.a₁v)
    (u : GaugeTransform G.carrier (C.cellNum n)) (hd : P.IsFreeDefined 𝔱 n hn Z V)
    (hd' : P.IsFreeDefined 𝔱 n hn Z (u • V)) :
    ∃ w : Site C.size → G.carrier,
      P.freeMinimiser 𝔱 n hn Z (u • V) = (P.freeMinimiser 𝔱 n hn Z V).gauge w :=
  exists_freeMinimiser_gauge_eq H ha u hd hd'

/-! ### The gauge invariance of `U_{n,Z}` -/

variable [NeZero N]

/-- **`U_{n,Z}(V)` is defined iff the data of `V` are regular** with the constant `a^v_1`, under the
uniqueness hypotheses of `thm:minimiser` (`DomainSeq.MinimiserUniquenessHyp`). -/
theorem isFreeDefined_iff_isRegularData
    (H : (P.freeSeq n hn Z).MinimiserUniquenessHyp P.hr Z P.hG P.a₀v P.a₁v B₃)
    {V : GField G (C.cellNum n)} :
    P.IsFreeDefined 𝔱 n hn Z V ↔
      IsRegularData P.hr (P.freeSeq n hn Z) Z (cubeData C P.hr n hn V) P.a₁v :=
  isAxialMinimiserDefined_iff_isRegularData H

/-- **`U_{n,Z}` is defined at `V^u` iff it is defined at `V`**, under the hypotheses of
`thm:minimiser`: the regularity of the data is gauge invariant (Core, `lem:problem-covariance`). -/
theorem isFreeDefined_smul_iff
    (H : (P.freeSeq n hn Z).MinimiserUniquenessHyp P.hr Z P.hG P.a₀v P.a₁v B₃)
    (u : GaugeTransform G.carrier (C.cellNum n)) {V : GField G (C.cellNum n)} :
    P.IsFreeDefined 𝔱 n hn Z (u • V) ↔ P.IsFreeDefined 𝔱 n hn Z V := by
  rw [isFreeDefined_iff_isRegularData H, isFreeDefined_iff_isRegularData H]
  have h : cubeData C P.hr n hn (u • V) = _ := cubeData_gauge _ _ _ _ V u
  rw [h, isRegularData_gauge_iff]

/-- **The plaquettes of `U_{n,Z}` in `Z` are gauge invariant**: `|U_{n,Z}(V^u)(∂p) - 1|` is
`|U_{n,Z}(V)(∂p) - 1|`, under the hypotheses of `thm:minimiser`, the two configurations being
gauge transforms of each other (`exists_freeMinimiser_smul_eq`). -/
theorem plaqDev_freeMinimiser_smul
    (H : (P.freeSeq n hn Z).MinimiserUniquenessHyp P.hr Z P.hG P.a₀v P.a₁v B₃)
    (u : GaugeTransform G.carrier (C.cellNum n)) (V : GField G (C.cellNum n))
    {p : Site C.size × Fin 4 × Fin 4} (hp : plaqCorners p.1 p.2.1 p.2.2 ⊆ Z) :
    plaqDev ((P.freeMinimiser 𝔱 n hn Z (u • V)).extend 1) p =
      plaqDev ((P.freeMinimiser 𝔱 n hn Z V).extend 1) p := by
  by_cases h : P.IsFreeDefined 𝔱 n hn Z V
  · obtain ⟨w, hw⟩ := exists_freeMinimiser_smul_eq H.minimalOrbit H.a₁v_nonneg u h
      ((isFreeDefined_smul_iff H u).2 h)
    rw [hw, plaqDev_extend_gauge_of_subset _ hp]
  · rw [freeMinimiser_of_not_isFreeDefined h,
      freeMinimiser_of_not_isFreeDefined ((isFreeDefined_smul_iff H u).not.2 h)]

end CubeTestParams

end WilsonLoop

end CoreLean
