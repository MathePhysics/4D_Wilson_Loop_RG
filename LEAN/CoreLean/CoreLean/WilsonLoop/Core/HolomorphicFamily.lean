module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import CoreLean.Algebra
public import CoreLean.WilsonLoop.Core.LandauMoveFamily

/-!
# Holomorphic families of the rows on a polydisc — `thm:background-field`, `thm:critical`(ii)

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) builds its fields as holomorphic functions of
rows `B` on the bonds of the layers, on a polydisc `‖B‖_∞ ≤ r` with values in `𝔤^c`, whose values
at the real rows (values in `𝔤`) are characterised pointwise: the fluctuation `B ↦ 𝓗(𝔟_B)` of
`def:background-field` is holomorphic, and at real `B` is the small Landau critical field with
relative average `𝔟_B` (`thm:background-field`(ii), `thm:critical`(ii)).  This file gives the
common layer of these families, parameterised by the pointwise properties, so that each field (on
the torus, on a support with a Dirichlet domain) is one specialisation.

A family is a definite object where it is read: if the pointwise properties determine the value at
each real row of the polydisc (the uniqueness of `thm:critical`(ii)), two families agree on the
real polydisc, hence, being holomorphic, on the complex one (`IsHoloFamilyOn.eqOn`).  The chosen
family `holoFamily` is therefore pinned on the whole polydisc.

## Main definitions

* `CoreLean.RetainedVariational.IsHoloFamilyOn G Pc P r φ`: `φ` is holomorphic on the complex
  polydisc, `Pc B (φ B)` on the complex polydisc and `P B (φ B)` on the real one.
* `CoreLean.RetainedVariational.HoloUniqueOn G Pc P r`: at each real row of the polydisc at most one
  value has both properties.
* `CoreLean.RetainedVariational.holoFamily G Pc P r`: such a family, chosen; `0` if there is none or
  the polydisc is empty.

## Main statements

* `CoreLean.RetainedVariational.eqOn_rowPolydiscC_of_eqOn_rowPolydisc`: two functions holomorphic on
  the complex polydisc which agree on the real one agree on the complex one (the real rows are a
  totally real form of the complex rows).
* `CoreLean.RetainedVariational.forall_mem_rowPolydiscC_of_forall_mem_rowPolydisc`: a holomorphic
  function with values in a complex subspace at the real rows has them at the complex rows.
* `CoreLean.RetainedVariational.IsHoloFamilyOn.eqOn`, `IsHoloFamilyOn.holoFamily_eqOn`: under the
  pointwise uniqueness, two families agree on the complex polydisc, and the chosen family is any of
  them there.

## Implementation notes

* **The polydiscs** `rowPolydiscC`, `rowPolydisc` are defined in `Core/LandauMoveFamily.lean`,
  which the families of moves of `thm:background-field` and `prop:comparison` share.
  TODO(move): they belong to this lighter file, which `Core/LandauMoveFamily.lean` would then
  import; that file is imported by upstream's modules, so the move waits for its next edit.

* **The value at `0`** is no clause of a family: at a base which is not critical the field `𝓗` does
  not vanish at the rows `0` (the remark after `lem:critical-expansion`).  At a critical base it
  does (`thm:critical`(iii)); there it follows from the bound among the properties `Pc`
  (`IsLandauFamilyOn.map_zero`, `Core/SupportBackgroundField.lean`).
* **The empty polydisc.**  For `r < 0` every function is a family, and the chosen one is `0`, so
  that the lemmas on the value at `0` need no hypothesis on the radius.

## References

* Core, `def:background-field`, `thm:background-field`(ii), `thm:critical`(ii), `thm:support`.
-/

@[expose] public section

open Filter Set
open scoped Topology Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The real and imaginary parts of the rows -/

section Polydisc

variable {ι : Type*} [Fintype ι]

/-- **The real and imaginary parts of a complex row**: a row with values in `𝔤^c` is `x + iy` with
rows `x`, `y` with values in `𝔤` and supremum norms at most its own (`𝔤` consists of hermitian
matrices, and `x = (B + B^*)/2`, `y = (B - B^*)/(2i)` at each bond). -/
theorem exists_add_I_smul_of_forall_mem_lieC {B : ι → Mat} (hB : ∀ c, B c ∈ G.lieC) :
    ∃ x y : ι → Mat, (∀ c, x c ∈ G.lie) ∧ (∀ c, y c ∈ G.lie) ∧ ‖x‖ ≤ ‖B‖ ∧ ‖y‖ ≤ ‖B‖ ∧
      B = x + Complex.I • y := by
  choose x hx y hy hxy using hB
  have hstar (c : ι) : (B c)ᴴ = x c - Complex.I • y c := by
    rw [hxy c, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, (hx c).1, (hy c).1]
    simp [sub_eq_add_neg]
  have hx' (c : ι) : x c = (1 / 2 : ℂ) • (B c + (B c)ᴴ) := by
    rw [hstar, hxy c]; module
  have hy' (c : ι) : y c = (-Complex.I / 2) • (B c - (B c)ᴴ) := by
    rw [hstar, hxy c, show x c + Complex.I • y c - (x c - Complex.I • y c) =
      (2 * Complex.I) • y c by module, smul_smul,
      show -Complex.I / 2 * (2 * Complex.I) = 1 by linear_combination (-1 : ℂ) * Complex.I_mul_I,
      one_smul]
  have hnorm (c : ι) (u : ℂ) (hu : ‖u‖ = 1 / 2) (s : Mat) (hs : s = B c + (B c)ᴴ ∨
      s = B c - (B c)ᴴ) : ‖u • s‖ ≤ ‖B‖ := by
    have hs' : ‖s‖ ≤ ‖B c‖ + ‖B c‖ := by
      rcases hs with rfl | rfl
      · exact (norm_add_le _ _).trans_eq (by rw [Matrix.l2_opNorm_conjTranspose])
      · exact (norm_sub_le _ _).trans_eq (by rw [Matrix.l2_opNorm_conjTranspose])
    rw [norm_smul, hu]
    linarith [norm_le_pi_norm B c]
  refine ⟨x, y, hx, hy, ?_, ?_, funext hxy⟩
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg B)).2 fun c ↦ ?_
    rw [hx' c]
    exact hnorm c _ (by norm_num) _ (Or.inl rfl)
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg B)).2 fun c ↦ ?_
    rw [hy' c]
    exact hnorm c _ (by simp) _ (Or.inr rfl)

end Polydisc

/-! ### The identity theorem on the polydisc -/

section Identity

variable {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A function holomorphic on the complex polydisc of radius `r` and `0` on the real one is `0` on
the complex polydisc of radius `r/3`: at `B = x + iy`, the holomorphic function `s ↦ f(x + sy)` of
one variable vanishes at the real `s` near `0`, hence at `s = i`. -/
private theorem eqOn_zero_rowPolydiscC_third (hG : G.LieInput) {f : (ι → Mat) → F} {r : ℝ}
    (hf : AnalyticOnNhd ℂ f (rowPolydiscC G ι r)) (h : EqOn f 0 (rowPolydisc G ι r)) :
    EqOn f 0 (rowPolydiscC G ι (r / 3)) := by
  intro B hB
  obtain ⟨x, y, hx, hy, hxB, hyB, rfl⟩ := exists_add_I_smul_of_forall_mem_lieC hB.1
  have hr : 0 ≤ r := by linarith [norm_nonneg (x + Complex.I • y), hB.2]
  have hxr : ‖x‖ ≤ r / 3 := hxB.trans hB.2
  have hyr : ‖y‖ ≤ r / 3 := hyB.trans hB.2
  -- the line `s ↦ x + sy` stays in the polydisc for `‖s‖ < 2`
  have hline (s : ℂ) (hs : ‖s‖ ≤ 2) : ‖x + s • y‖ ≤ r := by
    calc ‖x + s • y‖ ≤ ‖x‖ + ‖s‖ * ‖y‖ := (norm_add_le _ _).trans_eq (by rw [norm_smul])
      _ ≤ r / 3 + 2 * (r / 3) := by gcongr
      _ = r := by ring
  set g : ℂ → F := fun s ↦ f (x + s • y)
  have hg : AnalyticOnNhd ℂ g (Metric.ball 0 2) := fun s hs ↦ by
    refine (hf _ ⟨fun c ↦ (GaugeGroup.lieCSubmodule hG).add_mem (G.lie_subset_lieC (hx c))
      ((GaugeGroup.lieCSubmodule hG).smul_mem s (G.lie_subset_lieC (hy c))),
      hline s (mem_ball_zero_iff.1 hs).le⟩).comp ?_
    exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hreal : ∀ t : ℝ, |t| ≤ 2 → g t = 0 := fun t ht ↦ h ⟨fun c ↦ hG.add_mem _ (hx c) _
    (by simpa using G.smul_mem_lie (hy c) t),
    hline t (by rwa [Complex.norm_real, Real.norm_eq_abs])⟩
  have hfreq : ∃ᶠ s in 𝓝[≠] (0 : ℂ), g s = 0 := by
    have ht : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left
          nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun t ht ↦ by simpa using ht)
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℝ) two_pos)] with t ht
    exact hreal t (by simpa using ht)
  have hzero := hg.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball 0 2).isPreconnected (Metric.mem_ball_self two_pos) hfreq
  exact hzero (show Complex.I ∈ Metric.ball (0 : ℂ) 2 by simp)

/-- **A function holomorphic on the complex polydisc and `0` on the real one is `0`** (the real
rows are a totally real form of the complex rows): it is `0` near `0` in the complex polydisc, and
along each complex line `s ↦ sB` by the identity theorem in one variable. -/
theorem eqOn_zero_rowPolydiscC (hG : G.LieInput) {f : (ι → Mat) → F} {r : ℝ}
    (hf : AnalyticOnNhd ℂ f (rowPolydiscC G ι r)) (h : EqOn f 0 (rowPolydisc G ι r)) :
    EqOn f 0 (rowPolydiscC G ι r) := by
  intro B hB
  have h3 := eqOn_zero_rowPolydiscC_third hG hf h
  rcases eq_or_ne B 0 with rfl | hB0
  · exact h3 (zero_mem_rowPolydiscC (by linarith [norm_nonneg (0 : ι → Mat), hB.2]))
  have hBn : 0 < ‖B‖ := norm_pos_iff.2 hB0
  have hr : 0 < r := hBn.trans_le hB.2
  have hmem (s : ℂ) (ρ : ℝ) (hs : ‖s‖ ≤ ρ / ‖B‖) : s • B ∈ rowPolydiscC G ι ρ :=
    ⟨fun c ↦ (GaugeGroup.lieCSubmodule hG).smul_mem s (hB.1 c), by
      rw [norm_smul]; rwa [le_div_iff₀ hBn] at hs⟩
  set g : ℂ → F := fun s ↦ f (s • B)
  have hg : AnalyticOnNhd ℂ g (Metric.closedBall 0 (r / ‖B‖)) := fun s hs ↦
    AnalyticAt.comp (g := f) (f := fun s : ℂ ↦ s • B)
      (hf _ (hmem s r (mem_closedBall_zero_iff.1 hs))) (analyticAt_id.smul analyticAt_const)
  have hg0 : g =ᶠ[𝓝 0] 0 := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) (by positivity : 0 < r / 3 / ‖B‖)]
      with s hs
    exact h3 (hmem s _ (mem_closedBall_zero_iff.1 hs))
  have hzero := hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_closedBall 0 _).isPreconnected (Metric.mem_closedBall_self (by positivity)) hg0
  simpa [g] using hzero (show (1 : ℂ) ∈ Metric.closedBall 0 (r / ‖B‖) by
    rw [mem_closedBall_zero_iff, norm_one, le_div_iff₀ hBn, one_mul]; exact hB.2)

/-- **A holomorphic function of the rows with values in a complex subspace at the real rows of the
polydisc has them at the complex ones.** -/
theorem forall_mem_rowPolydiscC_of_forall_mem_rowPolydisc [FiniteDimensional ℂ F]
    (hG : G.LieInput) {f : (ι → Mat) → F} {r : ℝ} (hf : AnalyticOnNhd ℂ f (rowPolydiscC G ι r))
    (K : Submodule ℂ F) (h : ∀ B ∈ rowPolydisc G ι r, f B ∈ K) :
    ∀ B ∈ rowPolydiscC G ι r, f B ∈ K := by
  intro B hB
  by_contra hK
  obtain ⟨L, hL, hKL⟩ := K.exists_le_ker_of_notMem hK
  exact hL (eqOn_zero_rowPolydiscC hG
    (fun B hB ↦ (L.toContinuousLinearMap.analyticAt _).comp_of_eq (hf B hB) rfl)
    (fun B hB ↦ hKL (h B hB)) hB)

/-- **Two functions holomorphic on the complex polydisc which agree on the real one agree on the
complex one.** -/
theorem eqOn_rowPolydiscC_of_eqOn_rowPolydisc (hG : G.LieInput) {f g : (ι → Mat) → F} {r : ℝ}
    (hf : AnalyticOnNhd ℂ f (rowPolydiscC G ι r)) (hg : AnalyticOnNhd ℂ g (rowPolydiscC G ι r))
    (h : EqOn f g (rowPolydisc G ι r)) : EqOn f g (rowPolydiscC G ι r) := fun _ hB ↦
  sub_eq_zero.1 (eqOn_zero_rowPolydiscC hG (hf.sub hg) (fun _ hB ↦ sub_eq_zero.2 (h hB)) hB)

end Identity

/-! ### Holomorphic families with pointwise properties -/

section Family

variable (G) {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **A holomorphic family of the rows on the polydisc `‖B‖_∞ ≤ r`** with the pointwise properties
`Pc` on the complex polydisc and `P` on the real one (Core, `thm:background-field`(ii): the shape
of `B ↦ 𝓗(𝔟_B)`): `φ` is holomorphic on the complex polydisc, `Pc B (φ B)` for the complex rows
`B` of the polydisc and `P B (φ B)` for the real ones. -/
structure IsHoloFamilyOn (Pc P : (ι → Mat) → F → Prop) (r : ℝ) (φ : (ι → Mat) → F) : Prop where
  /-- `φ` is holomorphic on the complex polydisc. -/
  analyticOnNhd : AnalyticOnNhd ℂ φ (rowPolydiscC G ι r)
  /-- The properties at the complex rows. -/
  complex : ∀ B ∈ rowPolydiscC G ι r, Pc B (φ B)
  /-- The properties at the real rows. -/
  real : ∀ B ∈ rowPolydisc G ι r, P B (φ B)

/-- **The pointwise uniqueness on the polydisc**: at each real row of the polydisc at most one value
has the properties `Pc` and `P` (Core, `thm:critical`(ii) for the Landau critical fields). -/
def HoloUniqueOn (Pc P : (ι → Mat) → F → Prop) (r : ℝ) : Prop :=
  ∀ B ∈ rowPolydisc G ι r, {A | Pc B A ∧ P B A}.Subsingleton

open scoped Classical in
/-- **The holomorphic family with the properties `Pc`, `P` on the polydisc `‖B‖_∞ ≤ r`**, chosen;
`0` if there is none, and also for `r < 0`, where the polydisc is empty and every function is a
family.  Under the pointwise uniqueness it is every such family on the complex polydisc
(`IsHoloFamilyOn.holoFamily_eqOn`). -/
def holoFamily (Pc P : (ι → Mat) → F → Prop) (r : ℝ) : (ι → Mat) → F :=
  if h : 0 ≤ r ∧ ∃ φ, IsHoloFamilyOn G Pc P r φ then h.2.choose else 0

variable {G} {Pc P Pc' P' : (ι → Matrix (Fin N) (Fin N) ℂ) → F → Prop} {r r' : ℝ}
  {φ ψ : (ι → Matrix (Fin N) (Fin N) ℂ) → F}

/-- A family on a polydisc is one on every smaller polydisc, with weaker properties. -/
theorem IsHoloFamilyOn.mono (h : IsHoloFamilyOn G Pc P r φ) (hr : r' ≤ r)
    (hPc : ∀ B ∈ rowPolydiscC G ι r', ∀ A, Pc B A → Pc' B A)
    (hP : ∀ B ∈ rowPolydisc G ι r', ∀ A, P B A → P' B A) : IsHoloFamilyOn G Pc' P' r' φ where
  analyticOnNhd := h.analyticOnNhd.mono (rowPolydiscC_mono hr)
  complex B hB := hPc B hB _ (h.complex B (rowPolydiscC_mono hr hB))
  real B hB := hP B hB _ (h.real B (rowPolydisc_mono hr hB))

omit [NormedAddCommGroup F] [NormedSpace ℂ F] in
/-- The pointwise uniqueness on a polydisc holds on every smaller one. -/
theorem HoloUniqueOn.mono (h : HoloUniqueOn G Pc P r) (hr : r' ≤ r) : HoloUniqueOn G Pc P r' :=
  fun B hB ↦ h B (rowPolydisc_mono hr hB)

/-- **The chosen family is a family** wherever there is one. -/
theorem isHoloFamilyOn_holoFamily (h : ∃ φ, IsHoloFamilyOn G Pc P r φ) :
    IsHoloFamilyOn G Pc P r (holoFamily G Pc P r) := by
  rcases lt_or_ge r 0 with hr | hr
  · have hB {B : ι → Mat} (hB : ‖B‖ ≤ r) : False := (hr.trans_le (norm_nonneg B)).not_ge hB
    exact ⟨fun _ h ↦ (hB h.2).elim, fun _ h ↦ (hB h.2).elim, fun _ h ↦ (hB h.2).elim⟩
  · rw [holoFamily, dite_eq_left_of_eq_true (eq_true ⟨hr, h⟩)]
    exact Exists.choose_spec _

/-- On the empty polydisc the chosen family is `0`. -/
theorem holoFamily_of_neg (hr : r < 0) : holoFamily G Pc P r = 0 :=
  dite_eq_right_of_eq_false (eq_false fun h ↦ h.1.not_gt hr)

/-- **Two families agree on the real polydisc** under the pointwise uniqueness. -/
theorem IsHoloFamilyOn.eqOn_rowPolydisc (hφ : IsHoloFamilyOn G Pc P r φ)
    (hψ : IsHoloFamilyOn G Pc P r ψ) (hu : HoloUniqueOn G Pc P r) :
    EqOn φ ψ (rowPolydisc G ι r) := fun B hB ↦
  hu B hB ⟨hφ.complex B (rowPolydisc_subset_rowPolydiscC hB), hφ.real B hB⟩
    ⟨hψ.complex B (rowPolydisc_subset_rowPolydiscC hB), hψ.real B hB⟩

/-- **Two families agree on the complex polydisc** under the pointwise uniqueness: they agree on
the real polydisc, and are holomorphic. -/
theorem IsHoloFamilyOn.eqOn (hG : G.LieInput) (hφ : IsHoloFamilyOn G Pc P r φ)
    (hψ : IsHoloFamilyOn G Pc P r ψ) (hu : HoloUniqueOn G Pc P r) :
    EqOn φ ψ (rowPolydiscC G ι r) :=
  eqOn_rowPolydiscC_of_eqOn_rowPolydisc hG hφ.analyticOnNhd hψ.analyticOnNhd
    (hφ.eqOn_rowPolydisc hψ hu)

/-- **The chosen family is every family on the complex polydisc** under the pointwise
uniqueness. -/
theorem IsHoloFamilyOn.holoFamily_eqOn (hG : G.LieInput) (hφ : IsHoloFamilyOn G Pc P r φ)
    (hu : HoloUniqueOn G Pc P r) : EqOn (holoFamily G Pc P r) φ (rowPolydiscC G ι r) :=
  (isHoloFamilyOn_holoFamily ⟨φ, hφ⟩).eqOn hG hφ hu

end Family

end CoreLean.RetainedVariational
