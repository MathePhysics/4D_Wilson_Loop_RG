module

public import CoreLean.CubeCovW
public import CoreLean.RetainedVariationalAveraging
public import CoreLean.WilsonLoop.Core.LandauFamilyMap
public import CoreLean.WilsonLoop.Core.LandauGaugeComponents

/-!
# The Landau-gauge background field commutes with the constant gauge transformations

The Landau-gauge background field `𝓗(𝔟_Y)` at the trivial base (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:background-field`(ii); `trivialLandauField`,
`Core/LandauTrivialField.lean`) and its configuration `U(Y) = e^{ia₀𝓗(𝔟_Y)}` commute with the
constant gauge transformations `c ∈ G`: `𝓗(𝔟_{Ad_c Y}) = Ad_c 𝓗(𝔟_Y)` and `U(Ad_c Y) = U(Y)^c` for
the real rows `Y` near `0` (Core, proof of `prop:cube-gauge`, "The covariance (iii)": "At the
trivial pair the functions of Theorem `thm:background-field` satisfy
`𝓗(𝔟_{Ad_cB}) = Ad_c𝓗(𝔟_B)`"; `lem:problem-covariance`).  The source's argument: at the trivial
pair the operators of the Landau gauge, the averages and the constraint are covariant under the
constant transformations, so `Ad_c` carries a Landau critical field of the data `e^{iY}` to one of
the data `e^{i Ad_c Y}`; by the uniqueness of the Landau critical field near `0` the chosen family
commutes with `Ad_c`.

The covariance of the operators at the trivial pair is upstream's (the proof of `prop:cube-gauge`,
`CubeCovOne.lean`, `CubeCovOne2.lean`, `CubeCovNu.lean`): the gauge-fixing operator `R D^*`, the
average `Q` and the remainder `𝖢` of the relative average, and the constraint `𝔟`, the last two
near `0`; the criticality is covariant where the cone conditions hold (`CubeCovQ.lean`), which they
do near `0`.

## Main definitions

* `CoreLean.RetainedSmallField.AdRowsCLE c`: `Ad_c` on the rows, a continuous linear equivalence
  with inverse `Ad_{c⁻¹}` (`RelativeAverage.adEquiv` at every value).

## Main statements

* `CoreLean.RetainedVariational.inLandauGauge_AdF1`: `Ad_c` preserves the Landau gauge relative to
  the trivial configuration.
* `CoreLean.RetainedVariational.eventually_criticalField_AdF1`,
  `eventually_relativeAverage_AdF1`: near `0`, `Ad_c` preserves the criticality of `e^{ia₀A}`, and
  the relative average of `Ad_c A` is `Ad_c` of that of `A`.
* `CoreLean.RetainedVariational.eventually_landauCriticalField_AdF1`: near `(0, 0)`, `Ad_c A` is a
  Landau critical field of the data `e^{i Ad_c Y}` if `A` is one of the data `e^{iY}`.
* `CoreLean.RetainedVariational.IsTrivialLandauFamily.map_AdF1`: `Y ↦ Ad_c φ(Ad_{c⁻¹} Y)` is a
  trivial Landau family if `φ` is one (`IsLandauFamily.map_of_eventually`).
* `CoreLean.RetainedVariational.exists_trivialLandauField_AdF1`: **the chosen family commutes with
  the constant gauge transformations** near `0` on the real rows, and so does its configuration.

## Implementation notes

* **The block size.**  The covariance of the remainder and of the criticality near `0` is
  upstream's under `4h + 4 ≤ nn_l` at every level `l` (`h = (L - 1)/2`), which holds as soon as
  `m_𝕋 ≥ 2` (upstream's `WalkLocal.nn_ge_of`), in particular for a block size
  `L^{m_M} > L`; `exists_trivialLandauField_AdF1` asks for a block size `M ≥ M_c`, and takes
  `M_c > L`.

## References

* Core, `thm:background-field`(ii), `thm:critical`(ii), `prop:cube-gauge` (the proof of (iii)),
  `lem:problem-covariance`, `lem:average`(iii).
* Supplement, `S-prop:current-total` ("The lift").
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SequenceIndex SequenceAverages SequenceOperators MultiscaleAverages RelativeAverage
  RetainedSmallField PairConcrete AverageHolo

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### `Ad_c` on the rows -/

namespace RetainedSmallField

/-- **`Ad_c` on the functions of a finite set, as a continuous linear equivalence**: `Ad_c` at
every value (`RelativeAverage.adEquiv`), with the inverse `Ad_{c⁻¹}`; as a linear map it is
upstream's `AdRowsCL c`. -/
def AdRowsCLE {ι : Type*} [Fintype ι] (c : GLN) : (ι → Mat) ≃L[ℂ] (ι → Mat) :=
  ContinuousLinearEquiv.piCongrRight fun _ ↦ RelativeAverage.adEquiv c

@[simp]
theorem AdRowsCLE_apply {ι : Type*} [Fintype ι] (c : GLN) (y : ι → Mat) :
    AdRowsCLE c y = fun d ↦ Ad c (y d) :=
  rfl

@[simp]
theorem AdRowsCLE_symm_apply {ι : Type*} [Fintype ι] (c : GLN) (y : ι → Mat) :
    (AdRowsCLE c).symm y = fun d ↦ Ad c⁻¹ (y d) :=
  rfl

end RetainedSmallField

namespace RetainedVariational

open RetainedGauge

-- The type of `c` is written out: in a `variable` command, `GLN` would not bind `N`.
variable [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom}
  {c : (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-! ### The operators of the Landau gauge at the trivial pair under `Ad_c` -/

/-- **`Ad_c` preserves the Landau gauge relative to the trivial configuration** (Core, proof of
`prop:cube-gauge`(iii): "the operators at the trivial pair … being covariant under constant
transformations"), for `c ∈ G`: the operators at `1` act on the components alike, and `Ad_c`
commutes with the projection onto `𝔤^c` (`InLandauGauge.oneC_comp`, `proj_Ad_of_mem`). -/
theorem inLandauGauge_AdF1 (hc : c ∈ G.carrier) {ΩD : Set (Tor (ellT S.L S.mT))}
    {A : Form1 N (SequenceAverages.N0 S)} (h : InLandauGauge S hG ΩD oneC A) :
    InLandauGauge S hG ΩD oneC (AdF1 (fun _ ↦ c) A) :=
  h.oneC_comp (Φ := (adEquiv c).toLinearMap) fun X ↦ (proj_Ad_of_mem hG hc X).symm

omit [NeZero N] in
/-- **The configuration `e^{ia Ad_c A}` is the transform of `e^{iaA}` by the constant `c`**
(`moveC_gauge` at the trivial configuration, which the constant transformations fix). -/
theorem moveC_oneC_smul_AdF1 (a : ℂ) (c : GLN) (A : Form1 N (SequenceAverages.N0 S)) :
    moveC oneC (a • AdF1 (fun _ ↦ c) A) = (moveC oneC (a • A)).gauge fun _ ↦ c := by
  rw [← moveC_gauge, oneC_gauge_const]
  congr 1
  funext μ x
  simp only [AdF, AdF1, Pi.smul_apply]
  rw [Ad_smul]

/-- **The critical condition is covariant under the gauge transformations with values in `G`**
(Core, `lem:problem-covariance`, the critical clause), at a configuration with the cone conditions
of the averages.  Upstream's `CriticalField.gauge_of_qGood1` has the hypothesis `G ⊆ G^c`, which
holds for a connected group and is not needed: the current is covariant for every `G`
(`current_gauge_of_mem_carrier`). -/
theorem CriticalField.gauge_of_qGood1_of_mem_carrier {U : Config N (SequenceAverages.N0 S)}
    (h : CriticalField S hG U)
    (hg : ∀ b : LBond S, SFCov.QGood1 (hS S) S.mT S.k U b.scale b.val.2.2
      (crd S b.scale b.val.2.1))
    {u : Site (SequenceAverages.N0 S) → GLN} (hu : ∀ x, u x ∈ G.carrier) :
    CriticalField S hG (U.gauge u) := by
  intro A hA hQ
  have hAu : AdF1 u (AdF1 (fun x ↦ (u x)⁻¹) A) = A := by
    funext μ x
    have h := Ad_inv_Ad (u x)⁻¹ (A μ x)
    rwa [inv_inv] at h
  rw [current_gauge_of_mem_carrier _ hG U hu, ← hAu, pairForm1_gauge S]
  refine h _ (fun μ x ↦ GaugeGroup.Ad_mem_lie (G.carrier.inv_mem (hu x)) (hA μ x))
    (funext fun b ↦ ?_)
  have hb := SFCov.Qseq_gauge_loc_active S U u (fun x ↦ Ad_le_two_of_mem (hu x))
    (fun l hl ↦ RetainedInteriorAveragesStep.level_size S hl) hg (AdF1 (fun x ↦ (u x)⁻¹) A) b
  rw [hAu] at hb
  rw [← Ad_inv_Ad (SFCov.uC S u b) (Qseq S _ _ U _ b)]
  exact (congrArg _ (hb.symm.trans (congrFun hQ b))).trans (map_zero (adEquiv _))

/-- **Near `0` the averages of `e^{ia₀A}` are in their charts**: the cone conditions hold for the
forms `A` with values in `𝔤` near `0` (`qGood1_moveC_small`). -/
theorem eventually_qGood1_moveC_smul (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) :
    ∀ᶠ A in 𝓝 (0 : Form1 N (SequenceAverages.N0 S)), (∀ μ x, A μ x ∈ G.lie) → ∀ b : LBond S,
      SFCov.QGood1 (hS S) S.mT S.k (moveC oneC (aC S • A)) b.scale b.val.2.2
        (crd S b.scale b.val.2.1) := by
  obtain ⟨t, ht, hQG⟩ := qGood1_moveC_small hG hGc S (SFBounds.one_le_hS S S.three_le_L) hn
  have htL : 0 < t * ((S.L : ℝ) ^ S.k)⁻¹ :=
    mul_pos ht (inv_pos.2 (pow_pos (by exact_mod_cast S.Lpos) _))
  have hsc : Tendsto (fun A : Form1 N (SequenceAverages.N0 S) ↦ aC S • A) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const_smul (aC S)).tendsto (0 : Form1 N (SequenceAverages.N0 S))
  filter_upwards [hsc.eventually (Metric.ball_mem_nhds 0 htL)] with A hA hlie
  rw [dist_zero_right] at hA
  exact hQG _ (fun μ x ↦ (GaugeGroup.mem_lieCSubmodule hG).1 (Submodule.smul_mem _ _
    ((GaugeGroup.mem_lieCSubmodule hG).2 (GaugeGroup.lie_subset_lieC (hlie μ x))))) hA

/-- **Near `0`, `Ad_c` preserves the criticality of `e^{ia₀A}`** (Core `lem:problem-covariance`,
the critical clause, at a constant `c ∈ G`): for the forms `A` with values in `𝔤` near `0`, the
cone conditions hold at `e^{ia₀A}` (`eventually_qGood1_moveC_smul`), where the criticality is gauge
covariant (`CriticalField.gauge_of_qGood1_of_mem_carrier`), and `e^{ia₀ Ad_c A} = (e^{ia₀A})^c`. -/
theorem eventually_criticalField_AdF1 (hGc : IsClosed G.mats)
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (hc : c ∈ G.carrier) :
    ∀ᶠ A in 𝓝 (0 : Form1 N (SequenceAverages.N0 S)), (∀ μ x, A μ x ∈ G.lie) →
      CriticalField S hG (moveC oneC (aC S • A)) →
        CriticalField S hG (moveC oneC (aC S • AdF1 (fun _ ↦ c) A)) := by
  filter_upwards [eventually_qGood1_moveC_smul hG hGc hn] with A hA hlie hcrit
  rw [moveC_oneC_smul_AdF1]
  exact hcrit.gauge_of_qGood1_of_mem_carrier (hA hlie) fun _ ↦ hc

/-- **Near `0`, the relative average of `Ad_c A` at the trivial configuration is `Ad_c` of that
of `A`** (Core, proof of `prop:cube-gauge`(iii); `lem:average`(iii),
`prop:relative-average-order`), for `c ∈ G`: `X(A) = QA + 𝖢(A)`, the average `Q` commutes with
`Ad_c` at `1` (`Qseq_oneC_AdF1`) and the nonlinear part near `0` (`remMap_oneC_AdF1_germ`). -/
theorem eventually_relativeAverage_AdF1 (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (hc : c ∈ G.carrier) :
    ∀ᶠ A in 𝓝 (0 : Form1 N (SequenceAverages.N0 S)),
      relativeAverage S oneC (AdF1 (fun _ ↦ c) A) = AdRowsCLE c (relativeAverage S oneC A) := by
  filter_upwards [eventually_all.2 fun b ↦ remMap_oneC_AdF1_germ S hn c b] with A hA
  funext b
  have hQ := Qseq_oneC_AdF1 S (Ad_le_two_of_mem hc) A b
  simp only [relativeAverage, RemainderLink.Cseq, RemainderLink.Lseq_apply, AdRowsCLE_apply,
    hQ, hA b]
  rw [Ad_add, Ad_smul, Ad_sub, Ad_smul]

/-- **Near `(0, 0)`, `Ad_c` carries the Landau critical fields of the data `e^{iY}` to those of the
data `e^{i Ad_c Y}`** at the trivial base (Core, proof of `prop:cube-gauge`(iii)), for `c ∈ G`:
the values in `𝔤` (`GaugeGroup.Ad_mem_lie`), the Landau gauge (`inLandauGauge_AdF1`), the
criticality (`eventually_criticalField_AdF1`), the relative average
(`eventually_relativeAverage_AdF1`) and the constraint (`backgroundConstraint_Ad_germ`) are
covariant. -/
theorem eventually_landauCriticalField_AdF1 (hGc : IsClosed G.mats)
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (hc : c ∈ G.carrier) :
    ∀ᶠ p in 𝓝 (0 : LBond S → Mat) ×ˢ 𝓝 (0 : Form1 N (SequenceAverages.N0 S)),
      LandauCriticalField S hG 1 oneC p.1 p.2 →
        LandauCriticalField S hG 1 oneC (AdRowsCLE c p.1) (AdF1 (fun _ ↦ c) p.2) := by
  filter_upwards [(backgroundConstraint_Ad_germ S (fun _ ↦ rfl) (G.unitary c hc)).prod_mk
    ((eventually_criticalField_AdF1 (hG := hG) hGc hn hc).and
      (eventually_relativeAverage_AdF1 hn hc))] with p ⟨hB, hcrit, hX⟩ h
  refine ⟨fun μ x ↦ GaugeGroup.Ad_mem_lie hc (h.mem_lie μ x),
    inLandauGauge_AdF1 hc h.inLandauGauge, hcrit h.mem_lie h.criticalField, ?_⟩
  rw [hX, h.relativeAverage_eq, AdRowsCLE_apply, AdRowsCLE_apply]
  exact hB.symm

/-! ### The chosen family under `Ad_c` -/

omit [NeZero N] in
/-- **`Ad_c` preserves the rows with values in `𝔤`**, for `c ∈ G`. -/
theorem forall_AdRowsCLE_mem_lie_iff (hc : c ∈ G.carrier) (Y : LBond S → Mat) :
    (∀ d, AdRowsCLE c Y d ∈ G.lie) ↔ ∀ d, Y d ∈ G.lie := by
  simp only [AdRowsCLE_apply]
  refine ⟨fun h d ↦ ?_, fun h d ↦ GaugeGroup.Ad_mem_lie hc (h d)⟩
  simpa only [Ad_inv_Ad] using GaugeGroup.Ad_mem_lie (G.carrier.inv_mem hc) (h d)

/-- **The image of a trivial Landau family under `Ad_c` is one** (Core `thm:background-field`(ii),
proof of `prop:cube-gauge`(iii)): for `c ∈ G` and a trivial Landau family `φ`, the family
`Y ↦ Ad_c φ(Ad_{c⁻¹} Y)` is one (`eventually_landauCriticalField_AdF1`,
`IsLandauFamily.map_of_eventually`). -/
theorem IsTrivialLandauFamily.map_AdF1 (hGc : IsClosed G.mats)
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (hc : c ∈ G.carrier)
    {φ : (LBond S → Mat) → Form1 N (SequenceAverages.N0 S)}
    (hφ : IsTrivialLandauFamily S hG φ) :
    IsTrivialLandauFamily S hG fun Y ↦ AdFormsCL c (φ ((AdRowsCLE c).symm Y)) :=
  hφ.map_of_eventually (V₀' := 1) (U₀' := oneC) (AdRowsCLE c) (forall_AdRowsCLE_mem_lie_iff hc)
    (AdFormsCL c) (by simpa only [AdFormsCL_apply] using
      eventually_landauCriticalField_AdF1 (hG := hG) hGc hn hc)

/-- **The Landau-gauge background field at the trivial base commutes with the constant gauge
transformations** (Core, proof of `prop:cube-gauge`(iii): "At the trivial pair the functions of
Theorem `thm:background-field` satisfy `𝓗(𝔟_{Ad_cB}) = Ad_c𝓗(𝔟_B)`", at the real rows near `0`;
Supplement `S-prop:current-total`, "The lift"): for a closed connected group and every `L` there is
a block size `M_c` such that on every sequence with `L`, block size `M ≥ M_c` and `R ≥ 27`, for
every `c ∈ G`, the chosen family satisfies `𝓗(𝔟_{Ad_c Y}) = Ad_c 𝓗(𝔟_Y)` and
`U(Ad_c Y) = U(Y)^c` for the real rows `Y` near `0`: `Ad_c` preserves the trivial Landau families
(`IsTrivialLandauFamily.map_AdF1`, `exists_trivialLandauField_map`).  The neighbourhood of `0`
depends on `c` (`∀ c, ∀ᶠ Y`).  The source goes on to `c ∈ G^c` and to the complex rows of the
polydisc, by the holomorphy of both sides (upstream's `cov_complexified`, Core
`lem:real-points`); that extension is not formalised here. -/
theorem exists_trivialLandauField_AdF1 (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (L : ℕ) :
    ∃ Mc : ℕ, ∀ S : SeqDom, S.L = L → Mc ≤ S.L ^ S.mM → 27 ≤ S.R → ∀ c ∈ G.carrier,
      ∀ᶠ Y in 𝓝 0, (∀ d, Y d ∈ G.lie) →
        trivialLandauField S hG (fun d ↦ Ad c (Y d)) =
            AdF1 (fun _ ↦ c) (trivialLandauField S hG Y) ∧
          trivialLandauConfig S hG (fun d ↦ Ad c (Y d)) =
            (trivialLandauConfig S hG Y).gauge fun _ ↦ c := by
  obtain ⟨Mc, hmap⟩ := exists_trivialLandauField_map hG hGc hconn L
  refine ⟨max Mc (L + 1), fun S hL hMc hR c hc ↦ ?_⟩
  -- a block size `L^{m_M} > L` has `m_M ≥ 2`, so `m_𝕋 ≥ 2`
  have hm : 2 ≤ S.mT := by
    have hLM : S.L ^ 1 < S.L ^ S.mM := by
      have := le_of_max_le_right hMc
      rw [← hL] at this
      rw [pow_one]
      omega
    have h1 : 1 < S.mM := (Nat.pow_lt_pow_iff_right (by have := S.three_le_L; omega)).1 hLM
    have := S.mM_le
    omega
  filter_upwards [hmap S S hL (le_of_max_le_left hMc) hR hL (le_of_max_le_left hMc) hR
    (AdRowsCLE c) (forall_AdRowsCLE_mem_lie_iff hc) (AdFormsCL c)
    fun _ hφ ↦ hφ.map_AdF1 hGc (WalkLocal.nn_ge_of S S.three_le_L hm) hc] with Y hY hYl
  have hφ := hY hYl
  rw [AdRowsCLE_apply, AdFormsCL_apply] at hφ
  refine ⟨hφ, ?_⟩
  rw [trivialLandauConfig, trivialLandauConfig, hφ]
  exact moveC_oneC_smul_AdF1 _ c _

end RetainedVariational

end CoreLean
