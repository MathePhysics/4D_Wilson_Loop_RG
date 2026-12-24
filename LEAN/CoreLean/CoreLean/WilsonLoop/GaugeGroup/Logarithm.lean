module

public import CoreLean.ChartLocal
public import CoreLean.RegularAverages
public import CoreLean.WilsonLoop.GaugeGroup
public import CoreLean.WilsonLoop.ForMathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected

@[expose] public section

/-!
# The logarithm of the gauge group near the identity

`lem:logarithm`(ii) of `Continuum Limit Drafts/BALABAN_CORE.tex` ("the Core") gives a number
`r_G ∈ (0, 1)` such that every `W ∈ G` with `‖W - 1‖ ≤ r_G` is `W = e^{iA}` for a unique
`A ∈ 𝔤` with `‖A‖ < π`, and `log W = iA` for the logarithm series `CoreLean.LogM`.  [WL] uses
this number in `lem:flat-holonomy` (the holonomy of a nearly flat loop is `e^{iY}` up to
conjugation, with `Y ∈ 𝔤` small) and the Core uses it to define the average (`def:average`).

## Main definitions

* `CoreLean.GaugeGroup.IsLogRadius`: `r` is a number `r_G` as in `lem:logarithm`(ii).
* `CoreLean.GaugeGroup.logRadius`: such a number for a compact group, chosen once (the Core's
  `r_G`, "a number which depends on `G` only").

## Main results

* `CoreLean.GaugeGroup.compactSpace_iff_isClosed`: a gauge group is compact if and only if its
  set of matrices is closed.
* `CoreLean.GaugeGroup.exists_isLogRadius`: such a number exists for a compact group.
* `CoreLean.GaugeGroup.lieInput_of_compactSpace`: the set `𝔤` of a compact group is a Lie
  algebra (`CoreLean.GaugeGroup.LieInput`).
* `CoreLean.GaugeGroup.IsLogRadius.argSelfAdjoint_eq`,
  `CoreLean.GaugeGroup.IsLogRadius.logM_eq`: on the ball `‖W - 1‖ ≤ r_G` the element `A` of
  the chart is Mathlib's `Unitary.argSelfAdjoint W`, the argument of `W` by the continuous
  functional calculus, so that `log W = i arg W`.
* `CoreLean.norm_logM_le_neg_log`, `CoreLean.norm_logM_le_div`: `‖log W‖ ≤ -log(1 - ‖W - 1‖)
  ≤ ‖W - 1‖/(1 - ‖W - 1‖)` (`lem:logarithm`(i)).
* `CoreLean.measurable_LogM`: the logarithm series is a Borel function on all the matrices.
* `CoreLean.GaugeGroup.IsLogRadius.norm_smul_logM_le`: `‖(1/i) log W‖ ≤ (π/2) ‖W - 1‖` for `W ∈ G`
  with `‖W - 1‖ ≤ r_G` (`lem:logarithm`(ii), (iii));
  `CoreLean.GaugeGroup.IsLogRadius.smul_logM_mem_lie_of_norm_le`: `(1/i) log W ∈ 𝔤` for `W ∈ G`
  with `e^{‖log W‖} - 1 ≤ r_G`.

## Implementation notes

The chart is upstream's `CoreLean.RegularAverages.ChartR`, and its existence is upstream's
`CoreLean.chart_ii`.  The bridge to `Unitary.argSelfAdjoint` connects it with Mathlib's
C⋆-algebraic logarithm of unitaries (`Mathlib/Analysis/CStarAlgebra/Unitary/Connected.lean`).
-/

namespace CoreLean

variable {N : ℕ}

open scoped Matrix.Norms.L2Operator

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Bounds of the logarithm series -/

/-- **The bound of the logarithm series** (Core, `lem:logarithm`(i)):
`‖log W‖ ≤ -log(1 - ‖W - 1‖)` for `‖W - 1‖ < 1`. -/
theorem norm_logM_le_neg_log {W : Mat} (hW : ‖W - 1‖ < 1) :
    ‖LogM W‖ ≤ -Real.log (1 - ‖W - 1‖) :=
  BakerCampbellHausdorff.norm_log1p_le hW

/-- `‖log W‖ ≤ ‖W - 1‖/(1 - ‖W - 1‖)` for `‖W - 1‖ < 1` (Core, `lem:logarithm`(i)). -/
theorem norm_logM_le_div {W : Mat} (hW : ‖W - 1‖ < 1) :
    ‖LogM W‖ ≤ ‖W - 1‖ / (1 - ‖W - 1‖) :=
  BakerCampbellHausdorff.norm_log1p_le_div hW

/-- `‖(1/i) log W‖ = ‖log W‖`. -/
theorem norm_smul_logM (W : Mat) : ‖(1 / Complex.I : ℂ) • LogM W‖ = ‖LogM W‖ := by
  rw [norm_smul, one_div, norm_inv, Complex.norm_I, inv_one, one_mul]

/-- **The logarithm series is a Borel function** on all the matrices (Core `def:logarithm`): it is
the sum of the series
`Σ_{m ≥ 1} (-1)^{m+1} m⁻¹ (W - 1)^m` of continuous functions, with its junk value `0` where the
series does not converge (`Measurable.tsum`). -/
@[fun_prop]
theorem measurable_LogM : Measurable (LogM (N := N)) := by
  unfold LogM BakerCampbellHausdorff.log1p FormalMultilinearSeries.sum
  exact Measurable.tsum fun m ↦ ((BakerCampbellHausdorff.logSeries ℂ Mat m).cont.comp
    (continuous_pi fun _ ↦ continuous_id.sub continuous_const)).measurable

namespace GaugeGroup

/-- The set of the matrices of a compact group is closed. -/
theorem isClosed_mats (G : GaugeGroup N) [CompactSpace G.carrier] : IsClosed G.mats := by
  have : G.mats = Set.range fun g : G.carrier ↦ ((g : GLN) : Mat) := by
    ext M
    simp [mats]
  rw [this]
  exact (isCompact_range (by fun_prop)).isClosed

/-- **A gauge group is compact if and only if its set of matrices is closed.**  The matrices are
unitary, so they lie in the compact group `U(N)`, and `Units.val` is an open embedding.  The
direction `⇐` is also upstream's `CoreLean.RetainedUnit.compactSpace_carrier`
(`CoreLean/RetainedGaugeFixing.lean`, by boundedness); it is not used here because its module
would add about a thousand upstream modules to the imports of this basic file. -/
theorem compactSpace_iff_isClosed (G : GaugeGroup N) :
    CompactSpace G.carrier ↔ IsClosed G.mats := by
  refine ⟨fun _ ↦ G.isClosed_mats, fun hGc ↦ ?_⟩
  have hc : IsCompact G.mats := Matrix.isCompact_unitaryGroup.of_isClosed_subset hGc <| by
    rintro _ ⟨U, hU, rfl⟩
    exact G.unitary U hU
  have himg : Units.val '' (G.carrier : Set GLN) = G.mats := by
    ext M
    simp [mats]
  refine isCompact_iff_compactSpace.1 ?_
  rwa [Units.isOpenEmbedding_val.isInducing.isCompact_iff, himg]

/-- The first sentence of the Core's `lem:lie-algebra` (`CoreLean.GaugeGroup.LieInput`) holds for
a compact group, whose set of matrices is closed. -/
theorem lieInput_of_compactSpace (G : GaugeGroup N) [CompactSpace G.carrier] : G.LieInput :=
  lieInput_of_isClosed G.isClosed_mats

/-- `r` is a number `r_G` as in `lem:logarithm`(ii) of the Core: `r ∈ (0, 1)`, and every
`W ∈ G` with `‖W - 1‖ ≤ r` is `W = e^{iA}` with `A ∈ 𝔤`, `‖A‖ < π`, and `log W = iA`
(`CoreLean.RegularAverages.ChartR`). -/
structure IsLogRadius (G : GaugeGroup N) (r : ℝ) : Prop where
  /-- The number is positive. -/
  pos : 0 < r
  /-- The number is smaller than one, so that the series of the logarithm converges. -/
  lt_one : r < 1
  /-- The property of `lem:logarithm`(ii). -/
  chart : RegularAverages.ChartR G r

/-- There is a number `r_G` as in `lem:logarithm`(ii) of the Core, for a closed group. -/
theorem exists_isLogRadius_of_isClosed {G : GaugeGroup N} (hG : IsClosed G.mats) :
    ∃ r, G.IsLogRadius r := by
  obtain ⟨r, h0, h1, h⟩ := chart_ii hG
  exact ⟨r, h0, h1, h⟩

/-- There is a number `r_G` as in `lem:logarithm`(ii) of the Core. -/
theorem exists_isLogRadius (G : GaugeGroup N) [CompactSpace G.carrier] : ∃ r, G.IsLogRadius r :=
  exists_isLogRadius_of_isClosed G.isClosed_mats

namespace IsLogRadius

variable {G : GaugeGroup N} {r : ℝ}

/-- The element of the chart at `W ∈ G`, `‖W - 1‖ ≤ r_G`, is Mathlib's
`Unitary.argSelfAdjoint W`: if `A ∈ 𝔤`, `‖A‖ < π` and `e^{iA} = W`, then `A = arg W`. -/
theorem argSelfAdjoint_eq {W : G.carrier} {A : Mat} (hA : A ∈ G.lie)
    (hπ : ‖A‖ < Real.pi) (hW : NormedSpace.exp (Complex.I • A) = ((W : GLN) : Mat)) :
    (Unitary.argSelfAdjoint ⟨((W : GLN) : Mat), G.unitary _ W.2⟩ : Mat) = A := by
  have hsa : IsSelfAdjoint A := hA.1
  have e : (⟨((W : GLN) : Mat), G.unitary _ W.2⟩ : _root_.unitary Mat) =
      selfAdjoint.expUnitary ⟨A, hsa⟩ :=
    Subtype.ext (by rw [selfAdjoint.expUnitary_coe]; exact hW.symm)
  rw [e, argSelfAdjoint_expUnitary (x := ⟨A, hsa⟩) hπ]

/-- On the ball `‖W - 1‖ ≤ r_G` of `G`, the logarithm series is `log W = i arg W`, with
Mathlib's `Unitary.argSelfAdjoint`. -/
theorem logM_eq (hr : G.IsLogRadius r) {W : G.carrier} (hW : ‖((W : GLN) : Mat) - 1‖ ≤ r) :
    LogM ((W : GLN) : Mat) =
      Complex.I • (Unitary.argSelfAdjoint ⟨((W : GLN) : Mat), G.unitary _ W.2⟩ : Mat) := by
  obtain ⟨A, hA, hπ, hexp, hlog, -⟩ := hr.chart W W.2 hW
  rw [argSelfAdjoint_eq hA hπ hexp, hlog]

/-- On the ball `‖W - 1‖ ≤ r_G` of `G`, the argument `arg W` lies in `𝔤`. -/
theorem argSelfAdjoint_mem_lie (hr : G.IsLogRadius r) {W : G.carrier}
    (hW : ‖((W : GLN) : Mat) - 1‖ ≤ r) :
    (Unitary.argSelfAdjoint ⟨((W : GLN) : Mat), G.unitary _ W.2⟩ : Mat) ∈ G.lie := by
  obtain ⟨A, hA, hπ, hexp, -, -⟩ := hr.chart W W.2 hW
  rwa [argSelfAdjoint_eq hA hπ hexp]

/-- **`log W ∈ i𝔤` near `1`** (`lem:logarithm`(ii)): for `W ∈ G` with `‖W - 1‖ ≤ r_G`,
`(1/i) log W ∈ 𝔤`, the element `A` of the chart with `log W = iA`. -/
theorem smul_logM_mem_lie (hr : G.IsLogRadius r) {W : GLN} (hW : W ∈ G.carrier)
    (hW₁ : ‖(W : Mat) - 1‖ ≤ r) : (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie := by
  obtain ⟨A, hA, -, -, hlog, -⟩ := hr.chart W hW hW₁
  rwa [hlog, smul_smul, one_div, inv_mul_cancel₀ Complex.I_ne_zero, one_smul]

/-- A smaller positive number is a number `r_G` of `lem:logarithm`(ii). -/
theorem mono (hr : G.IsLogRadius r) {r' : ℝ} (h₀ : 0 < r') (h : r' ≤ r) : G.IsLogRadius r' :=
  ⟨h₀, h.trans_lt hr.lt_one, fun U hU hU₁ ↦ hr.chart U hU (hU₁.trans h)⟩

/-- **The exponent of an element of `G` near `1`** (Core, `lem:logarithm`(ii), (iii)): for `W ∈ G`
with `‖W - 1‖ ≤ r_G`, `‖(1/i) log W‖ ≤ (π/2) ‖W - 1‖`. -/
theorem norm_smul_logM_le (hr : G.IsLogRadius r) {W : GLN} (hW : W ∈ G.carrier)
    (hW₁ : ‖(W : Mat) - 1‖ ≤ r) :
    ‖(1 / Complex.I : ℂ) • LogM (W : Mat)‖ ≤ Real.pi / 2 * ‖(W : Mat) - 1‖ := by
  obtain ⟨A, hA, hπ, hexp, hlog, -⟩ := hr.chart W hW hW₁
  rw [hlog, smul_smul, one_div, inv_mul_cancel₀ Complex.I_ne_zero, one_smul, ← hexp]
  exact (ChartBounds.chart_iii hA.1 hπ.le).2.1

/-- **`(1/i) log W ∈ 𝔤` from a bound on the exponent**: for `W ∈ G` with `‖W - 1‖ < 1` and
`e^{‖log W‖} - 1 ≤ r_G`, the matrix `W = e^{log W}` lies within `r_G` of `1`, so that
`(1/i) log W ∈ 𝔤` (`lem:logarithm`(ii); the proof of `lem:group-mean`, "the condition holds with
`Y_i ∈ 𝔤`"). -/
theorem smul_logM_mem_lie_of_norm_le (hr : G.IsLogRadius r) {W : GLN} (hW : W ∈ G.carrier)
    (hW₁ : ‖(W : Mat) - 1‖ < 1)
    (h : Real.exp ‖(1 / Complex.I : ℂ) • LogM (W : Mat)‖ - 1 ≤ r) :
    (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie := by
  refine hr.smul_logM_mem_lie hW ?_
  rw [norm_smul_logM] at h
  calc ‖(W : Mat) - 1‖ = ‖NormedSpace.exp (LogM (W : Mat)) - 1‖ := by rw [exp_LogM hW₁]
    _ ≤ Real.exp ‖LogM (W : Mat)‖ - 1 := BakerCampbellHausdorff.norm_exp_sub_one_le ℂ _
    _ ≤ r := h

end IsLogRadius

/-! ### A chosen number `r_G` -/

/-- **A number `r_G` of `lem:logarithm`(ii)** for a compact group, chosen once: the Core's `r_G`,
"a number which depends on `G` only".  Statements which hold for every such number take it as a
parameter `r` with `G.IsLogRadius r`. -/
noncomputable def logRadius (G : GaugeGroup N) [CompactSpace G.carrier] : ℝ :=
  G.exists_isLogRadius.choose

/-- `GaugeGroup.logRadius G` is a number `r_G` of `lem:logarithm`(ii). -/
theorem isLogRadius_logRadius (G : GaugeGroup N) [CompactSpace G.carrier] :
    G.IsLogRadius G.logRadius :=
  G.exists_isLogRadius.choose_spec

end GaugeGroup

end CoreLean
