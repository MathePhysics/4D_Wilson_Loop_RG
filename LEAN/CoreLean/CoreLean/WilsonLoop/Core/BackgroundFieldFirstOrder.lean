module

public import CoreLean.RetainedDivergenceFixedFieldNorm
public import CoreLean.WilsonLoop.Core.ComplexMinimiserNear
public import CoreLean.WilsonLoop.Core.LabelDataOrdersAction
public import CoreLean.WilsonLoop.Core.LandauLinePairDomain
public import CoreLean.WilsonLoop.Core.PlaquetteActionExpansion
public import CoreLean.WilsonLoop.Core.TorusMovedBackground
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.Deriv.Slope
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.SchwarzLinear

/-!
# The part of the first order of the background field

Step (3) of the proof of `prop:wilson-terms` of the Core (`Continuum Limit
Drafts/BALABAN_CORE.tex`): the function `t ↦ 𝓗(𝔟_{tB})` of `thm:background-field` is holomorphic
for `|t| ‖B‖_∞ ≤ r`, `r` the radius of the polydisc, with `‖𝓗(𝔟_{tB})‖_{∞,*} ≤ B₆ |t| ‖B‖_∞`.
Hence `𝓗(𝔟_B) = K + 𝓗₂` with the derivative `K` at `t = 0`,

`‖K‖_{∞,*} ≤ B₆ ‖B‖_∞` and `‖𝓗₂‖_{∞,*} ≤ 2 B₆ ‖B‖_∞² / r`.

With `r = 2 C_d a_⋆` and `‖B‖_∞ ≤ δ'_n` the last number is that of the Core,
`B₆ δ'_n² / (C_d a_⋆)`.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.supportBackgroundDeriv`: the form `K`, on the fine lattice of the
  scales.

## Main statements

* `CoreLean.RetainedVariational.IsLandauFamilyOn.landauFieldNorm_fderiv_zero_le`,
  `CoreLean.RetainedVariational.IsLandauFamilyOn.landauFieldNorm_sub_fderiv_zero_le`: the two
  bounds, for any Landau family.
* `CoreLean.RetainedVariational.IsLandauFamilyOn.fderiv_zero_mem_lie`: `K` takes its values in `𝔤`
  for `B` with values in `𝔤`.
* `CoreLean.WilsonLoop.DomainSeq.isPlaquetteFormBound_of_landauFieldNorm_le`: the norm
  `‖·‖_{∞,*}` bounds a form at every plaquette in the units of its layer.
* `CoreLean.WilsonLoop.DomainSeq.IsSupportBackgroundBase.isPlaquetteFormBound_complexAxialForm`,
  `.isPlaquetteFormBound_supportBackgroundDeriv`, `.isPlaquetteFormBound_sub`: the bounds of `𝓗`,
  `K` and `𝓗₂` at a plaquette.

## Implementation notes

* **The remainder.**  The Core sums Cauchy's bounds of the Taylor coefficients to
  `2 B₆ C_d a_⋆ / (T(T - 1))`, `T = 2 C_d a_⋆ / δ'_n`, and uses `T ≥ 2`.  Here the lemma of Schwarz
  for `t⁻¹ 𝓗(𝔟_{tB})` gives the final bound for every `T > 1`.
* **The derivative** is `fderiv ℂ φ 0 B`, which is linear in `B`; it is the derivative at `t = 0` of
  `t ↦ φ(tB)`.

## References

* Core, `prop:wilson-terms` (step (3) of the proof), `thm:background-field`(ii),
  `eq:background-bounds`, `def:norms`.
-/

@[expose] public section

open Metric Set
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

open Lattices SequenceAverages SequenceIndex PairConcrete WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace RetainedVariational

variable {S : SeqDom} {hG : G.LieInput} {ΩD : Set (Tor (ellT S.L S.mT))}
  {V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ} {U₀ : Config N (SequenceAverages.N0 S)}
  {B : LBond S → Matrix (Fin N) (Fin N) ℂ} {r B₆ : ℝ}
  {φ : (LBond S → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 S)}

/-- The value `A_μ(x)` of a form as a continuous linear function of the form. -/
private def formValue (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    Form1 N (SequenceAverages.N0 S) →L[ℂ] Mat :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site (SequenceAverages.N0 S) ↦ Mat) x).comp
    (ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : Fin 4 ↦ Site (SequenceAverages.N0 S) → Mat) μ)

omit [NeZero N] in
private theorem formValue_apply (A : Form1 N (SequenceAverages.N0 S)) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) : formValue μ x A = A μ x := rfl

/-- **The norm `‖·‖_{∞,*}` is a supremum of linear functions** (Core, `def:norms`): a form `A` with
`‖Λ A‖ ≤ M` for every linear `Λ` with values in the matrices and `‖Λ ·‖ ≤ ‖·‖_{∞,*}` has
`‖A‖_{∞,*} ≤ M`. -/
theorem landauFieldNorm_le_of_forall_clm {A : Form1 N (SequenceAverages.N0 S)} {M : ℝ}
    (h : ∀ Λ : Form1 N (SequenceAverages.N0 S) →L[ℂ] Mat,
      (∀ A', ‖Λ A'‖ ≤ landauFieldNorm U₀ (fun _ ↦ 1) A') → ‖Λ A‖ ≤ M) :
    landauFieldNorm U₀ (fun _ ↦ 1) A ≤ M := by
  have hv (x : Site (SequenceAverages.N0 S)) :
      ‖((vectorBlockSpacing S x : ℝ) : ℂ)‖ = vectorBlockSpacing S x := by
    rw [Complex.norm_real, Real.norm_of_nonneg (vectorBlockSpacing_pos S x).le]
  refine max_le ?_ ?_
  · have h1 := landauValueNorm_le_of_pow_mul_le (S := S) 1 A (M := M) fun μ x ↦ by
      let Λ : Form1 N (SequenceAverages.N0 S) →L[ℂ] Mat :=
        ((vectorBlockSpacing S x : ℝ) : ℂ) • formValue μ x
      have hΛ (A' : Form1 N (SequenceAverages.N0 S)) :
          ‖Λ A'‖ = vectorBlockSpacing S x * ‖A' μ x‖ := by
        rw [smul_apply, norm_smul, hv, formValue_apply]
      rw [pow_one, ← hΛ]
      exact h Λ fun A' ↦ (hΛ A').trans_le (vectorBlockSpacing_mul_norm_le_landauFieldNorm U₀ A' μ x)
    simpa using h1
  · have h1 := landauValueNorm_le_of_pow_mul_le (S := S) 2
      (fun p : Fin 4 × Fin 4 ↦ Dfw (aC S) U₀ p.1 (A p.2)) (M := M) fun p x ↦ by
      let Λ : Form1 N (SequenceAverages.N0 S) →L[ℂ] Mat :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site (SequenceAverages.N0 S) ↦ Mat)
          x).comp (ContinuousLinearMap.proj (R := ℂ)
            (φ := fun _ : Fin 4 × Fin 4 ↦ Site (SequenceAverages.N0 S) → Mat) p)).comp
          (retainedDivergenceFixedGradientScale U₀).toContinuousLinearMap
      have hΛ (A' : Form1 N (SequenceAverages.N0 S)) :
          ‖Λ A'‖ = vectorBlockSpacing S x ^ 2 * ‖Dfw (aC S) U₀ p.1 (A' p.2) x‖ :=
        (norm_smul (((vectorBlockSpacing S x : ℝ) : ℂ) ^ 2) _).trans (by rw [norm_pow, hv]; rfl)
      rw [← hΛ]
      exact h Λ fun A' ↦ (hΛ A').trans_le
        (vectorBlockSpacing_sq_mul_norm_Dfw_le_landauFieldNorm U₀ A' p.1 p.2 x)
    simpa using h1

namespace IsLandauFamilyOn

/-- The family along a complex ray, read by a linear function which is bounded by the norm: it is
holomorphic with linear growth, and its derivative at `0` is that of the family. -/
private theorem ray (h : IsLandauFamilyOn S hG ΩD V₀ U₀ r B₆ φ) (hB : ∀ c, B c ∈ G.lieC)
    (hB₀ : 0 < ‖B‖) (hr : 0 < r) {Λ : Form1 N (SequenceAverages.N0 S) →L[ℂ] Mat}
    (hΛ : ∀ A, ‖Λ A‖ ≤ landauFieldNorm U₀ (fun _ ↦ 1) A) :
    DifferentiableOn ℂ (fun z : ℂ ↦ Λ (φ (z • B))) (ball 0 (r / ‖B‖)) ∧
      (∀ z ∈ ball (0 : ℂ) (r / ‖B‖), ‖Λ (φ (z • B))‖ ≤ B₆ * ‖B‖ * ‖z‖) ∧
      deriv (fun z : ℂ ↦ Λ (φ (z • B))) 0 = Λ (fderiv ℂ φ 0 B) := by
  have hmem (z : ℂ) (hz : z ∈ ball (0 : ℂ) (r / ‖B‖)) : z • B ∈ rowPolydiscC G (LBond S) r := by
    refine ⟨fun c ↦ (G.lieCSubmodule hG).smul_mem z (hB c), ?_⟩
    rw [norm_smul]
    exact ((lt_div_iff₀ hB₀).1 (mem_ball_zero_iff.1 hz)).le
  have hl (z : ℂ) : HasDerivAt (fun z : ℂ ↦ z • B) B z := by
    simpa using (hasDerivAt_id z).smul_const B
  have hd (z : ℂ) (hz : z ∈ ball (0 : ℂ) (r / ‖B‖)) :
      HasDerivAt (fun z : ℂ ↦ Λ (φ (z • B))) (Λ (fderiv ℂ φ (z • B) B)) z :=
    Λ.hasFDerivAt.comp_hasDerivAt z
      ((h.analyticOnNhd _ (hmem z hz)).differentiableAt.hasFDerivAt.comp_hasDerivAt z (hl z))
  refine ⟨fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt, fun z hz ↦ ?_, ?_⟩
  · refine (hΛ _).trans <| (landauFieldNorm_le_backgroundFieldNorm U₀ _).trans <|
      (h.complex _ (hmem z hz)).backgroundFieldNorm_le.trans_eq ?_
    rw [norm_smul]
    ring
  · simpa using (hd 0 (mem_ball_self (by positivity))).deriv

/-- **`‖K‖_{∞,*} ≤ B₆ ‖B‖_∞`** (Core, `prop:wilson-terms`, step (3)), for the derivative `K` at `0`
of a Landau family in the direction of rows `B` with values in `𝔤^c`. -/
theorem landauFieldNorm_fderiv_zero_le (h : IsLandauFamilyOn S hG ΩD V₀ U₀ r B₆ φ) (hr : 0 < r)
    (hB : ∀ c, B c ∈ G.lieC) :
    landauFieldNorm U₀ (fun _ ↦ 1) (fderiv ℂ φ 0 B) ≤ B₆ * ‖B‖ := by
  refine landauFieldNorm_le_of_forall_clm fun Λ hΛ ↦ ?_
  rcases (norm_nonneg B).eq_or_lt with hB₀ | hB₀
  · rw [norm_eq_zero.1 hB₀.symm]
    simp
  · obtain ⟨-, hb, he⟩ := h.ray hB hB₀ hr hΛ
    exact he ▸ Complex.norm_deriv_zero_le_of_norm_le_mul (by positivity) hb

/-- **`‖𝓗(𝔟_B) - K‖_{∞,*} ≤ 2 B₆ ‖B‖_∞² / r`** (Core, `prop:wilson-terms`, step (3)), for a Landau
family on the polydisc of the radius `r`, its derivative `K` at `0` in the direction `B` and rows
`B` with values in `𝔤^c` and `‖B‖_∞ < r`. -/
theorem landauFieldNorm_sub_fderiv_zero_le (h : IsLandauFamilyOn S hG ΩD V₀ U₀ r B₆ φ)
    (hB : ∀ c, B c ∈ G.lieC) (hBr : ‖B‖ < r) :
    landauFieldNorm U₀ (fun _ ↦ 1) (φ B - fderiv ℂ φ 0 B) ≤ 2 * B₆ * ‖B‖ ^ 2 / r := by
  have hr : 0 < r := (norm_nonneg B).trans_lt hBr
  refine landauFieldNorm_le_of_forall_clm fun Λ hΛ ↦ ?_
  rcases (norm_nonneg B).eq_or_lt with hB₀ | hB₀
  · rw [norm_eq_zero.1 hB₀.symm, h.map_zero hr.le]
    simp
  · obtain ⟨hd, hb, he⟩ := h.ray hB hB₀ hr hΛ
    have key := Complex.norm_sub_smul_deriv_zero_le hd hb (z := 1)
      (by rwa [mem_ball_zero_iff, norm_one, one_lt_div hB₀])
    rw [he, one_smul, one_smul, norm_one, one_pow, mul_one] at key
    rw [map_sub]
    refine key.trans_eq ?_
    field_simp

/-- **`K` is real for real rows** (Core, `prop:wilson-terms`, step (6), which uses that `K` is
Hermitian): the derivative at `0` of a Landau family in the direction of rows with values in `𝔤`
takes its values in `𝔤`. -/
theorem fderiv_zero_mem_lie (h : IsLandauFamilyOn S hG ΩD V₀ U₀ r B₆ φ) (hr : 0 < r)
    (hB : ∀ c, B c ∈ G.lie) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    fderiv ℂ φ 0 B μ x ∈ G.lie := by
  let Λ : Form1 N (SequenceAverages.N0 S) →L[ℂ] Mat := formValue μ x
  have hd := (h.analyticOnNhd 0 (zero_mem_rowPolydiscC hr.le)).differentiableAt
  have he : fderiv ℂ (fun B ↦ Λ (φ B)) 0 B = fderiv ℂ φ 0 B μ x :=
    congrArg (· B) (Λ.hasFDerivAt.comp 0 hd.hasFDerivAt).fderiv
  rw [← he]
  refine fderiv_apply_mem_of_eventually_ofReal_smul_mem (S := G.lieSubmodule hG)
    hG.isClosed_lie B ?_
  have ht : Filter.Tendsto (fun t : ℝ ↦ (t : ℂ) • B) (𝓝 0) (𝓝 0) :=
    (Complex.continuous_ofReal.smul continuous_const).tendsto' _ _ (by simp)
  filter_upwards [ht.eventually (eventually_mem_rowPolydisc (G := G) hr)] with t ht
  rw [zero_add]
  refine (h.real _ (ht fun c ↦ ?_)).mem_lie μ x
  rw [Pi.smul_apply, Complex.coe_smul]
  exact (G.lieSubmodule hG).smul_mem t (hB c)

end IsLandauFamilyOn

end RetainedVariational

omit [NeZero N] in
/-- The transport of a difference of `1`-forms is the difference of the transports. -/
theorem Form1.cast_sub {n n' : ℕ} (h : n = n') (A A' : Form1 N n) :
    Form1.cast h (A - A') = Form1.cast h A - Form1.cast h A' :=
  map_sub (Form1.castₗ h) A A'

namespace WilsonLoop

open RetainedVariational

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}

/-- **The norm `‖·‖_{∞,*}` bounds a form at every plaquette in the units of its layer** (Core,
`prop:wilson-terms`, step (0): "a bound `a_{j'}‖A‖ ≤ ρ` at its corners then gives `a_j‖A‖ ≤ ρ`
there"): the layer `j` of a plaquette is the least index of the layers of its corners. -/
theorem isPlaquetteFormBound_of_landauFieldNorm_le {U : Config N S.size} {A : Form1 N S.size}
    {t : ℝ} (h : landauFieldNorm (U.cast D.size_eq_N0) (fun _ ↦ 1) (Form1.cast D.size_eq_N0 A) ≤ t)
    (p : Site S.size × Fin 4 × Fin 4) :
    IsPlaquetteFormBound U A (S.spacing 0) (S.spacing (D.plaqMinLayer p)) t p.2.1 p.2.2 p.1 := by
  have ha₀ := (S.spacing_pos (D.plaqMinLayer p)).le
  have hsp {y : Site S.size} (hy : y ∈ plaqCorners p.1 p.2.1 p.2.2) :
      S.spacing (D.plaqMinLayer p) ≤
        vectorBlockSpacing D.toSeqDom (y.cast D.size_eq_N0) :=
    D.spacing_le_vectorBlockSpacing ((D.plaqMinLayer_le_sc hy).trans (D.toDomSeq.sc_le y))
      (by simpa using (D.toDomSeq.mem_iff _ _).2 (D.plaqMinLayer_le_sc hy))
  have hv {y : Site S.size} (hy : y ∈ plaqCorners p.1 p.2.1 p.2.2) (i : Fin 4) :
      S.spacing (D.plaqMinLayer p) * ‖A i y‖ ≤ t := by
    rw [← Form1.cast_apply_cast D.size_eq_N0 A]
    exact ((mul_le_mul_of_nonneg_right (hsp hy) (norm_nonneg _)).trans
      (vectorBlockSpacing_mul_norm_le_landauFieldNorm (U.cast D.size_eq_N0) _ i _)).trans h
  have hD (k i : Fin 4) : S.spacing (D.plaqMinLayer p) ^ 2 *
      ‖Dfw ((S.spacing 0 : ℝ) : ℂ) U k (A i) p.1‖ ≤ t := by
    have ha : aC D.toSeqDom = ((S.spacing 0 : ℝ) : ℂ) := by rw [aC, D.a0_toSeqDom]
    rw [← Dfw_cast D.size_eq_N0, ← ha]
    exact ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha₀ (hsp (mem_plaqCorners_self ..)) 2)
      (norm_nonneg _)).trans
        (vectorBlockSpacing_sq_mul_norm_Dfw_le_landauFieldNorm (U.cast D.size_eq_N0) _ k i _)).trans
      h
  exact {
    fst := hv (by simp [plaqCorners]) _
    snd := hv (by simp [plaqCorners]) _
    trd := hv (by simp [plaqCorners]) _
    fth := hv (by simp [plaqCorners]) _
    dfst := hD _ _
    dsnd := hD _ _ }

variable (D) in
/-- **The part `K` of the first order of the background field** (Core, `prop:wilson-terms`): the
derivative at `t = 0` of `t ↦ 𝓗(𝔟_{tB})`, for the background field of `thm:background-field` on the
support `W` at the base `(V₀, U₀)`, as a form on the fine lattice of the scales. -/
def supportBackgroundDeriv (hG : G.LieInput) (W : Finset (Site S.size)) (V₀ : Data G S)
    (U₀ : GField G S.size) (r B₆ : ℝ) (B : LBond D.toSeqDom → Mat) : Form1 N S.size :=
  Form1.cast D.size_eq_N0.symm (fderiv ℂ (D.supportBackgroundField hG W V₀ U₀ r B₆) 0 B)

namespace IsSupportBackgroundBase

variable {hG : G.LieInput} {W : Finset (Site S.size)} {a₀v r B₆ : ℝ} {V₀ : Data G S}
  {U₀ : GField G S.size}

/-- **`K` takes its values in `𝔤`** at a base, for rows with values in `𝔤`. -/
theorem supportBackgroundDeriv_mem_lie (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ r B₆)
    (hr : 0 < r) {B : LBond D.toSeqDom → Mat} (hB : ∀ c, B c ∈ G.lie) (μ : Fin 4)
    (x : Site S.size) : D.supportBackgroundDeriv hG W V₀ U₀ r B₆ B μ x ∈ G.lie := by
  have e := Form1.cast_apply_cast D.size_eq_N0 (D.supportBackgroundDeriv hG W V₀ U₀ r B₆ B) μ x
  rw [supportBackgroundDeriv, Form1.cast_cast, Form1.cast_rfl] at e
  rw [supportBackgroundDeriv, ← e]
  exact h.isLandauFamilyOn_supportBackgroundField.fderiv_zero_mem_lie hr hB μ _

/-- **`K` at a plaquette** (Core, `prop:wilson-terms`, step (3)): `a_j‖K‖, a_j²‖∇_{U₀}K‖ ≤ B₆‖B‖_∞`
at the corners of a plaquette of the layer `j`. -/
theorem isPlaquetteFormBound_supportBackgroundDeriv
    (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ r B₆) (hr : 0 < r)
    {B : LBond D.toSeqDom → Mat} (hB : ∀ c, B c ∈ G.lieC) (p : Site S.size × Fin 4 × Fin 4) :
    IsPlaquetteFormBound U₀.toConfig (D.supportBackgroundDeriv hG W V₀ U₀ r B₆ B) (S.spacing 0)
      (S.spacing (D.plaqMinLayer p)) (B₆ * ‖B‖) p.2.1 p.2.2 p.1 :=
  isPlaquetteFormBound_of_landauFieldNorm_le (by
    rw [supportBackgroundDeriv, Form1.cast_cast, Form1.cast_rfl]
    exact h.isLandauFamilyOn_supportBackgroundField.landauFieldNorm_fderiv_zero_le hr hB) p

variable {V : LBond D.toSeqDom → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {B : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}

/-- **`𝓗` at a plaquette** (Core, `prop:wilson-terms`, step (3), `eq:background-bounds`):
`a_j‖𝓗‖, a_j²‖∇_{U₀}𝓗‖ ≤ B₆‖B‖_∞` at the corners of a plaquette of the layer `j`, for the data `V`
with the rows `B` against those of the base. -/
theorem isPlaquetteFormBound_complexAxialForm (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ r B₆)
    (hV : WilsonLoop.layerRows V (V₀.toLayer D) = B) (hB : B ∈ rowPolydiscC G (LBond D.toSeqDom) r)
    (p : Site S.size × Fin 4 × Fin 4) :
    IsPlaquetteFormBound U₀.toConfig (D.complexAxialForm hG W V₀ U₀ r B₆ V) (S.spacing 0)
      (S.spacing (D.plaqMinLayer p)) (B₆ * ‖B‖) p.2.1 p.2.2 p.1 := by
  subst hV
  exact isPlaquetteFormBound_of_landauFieldNorm_le
    ((landauFieldNorm_le_backgroundFieldNorm _ _).trans
      (h.backgroundFieldNorm_complexAxialForm_le hB)) p

/-- **`𝓗₂ = 𝓗 - K` at a plaquette** (Core, `prop:wilson-terms`, step (3)):
`a_j‖𝓗₂‖, a_j²‖∇_{U₀}𝓗₂‖ ≤ 2B₆‖B‖_∞²/r` at the corners of a plaquette of the layer `j`, for the
data `V` with the rows `B` against those of the base. -/
theorem isPlaquetteFormBound_sub (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ r B₆)
    (hV : WilsonLoop.layerRows V (V₀.toLayer D) = B) (hB : ∀ c, B c ∈ G.lieC) (hBr : ‖B‖ < r)
    (p : Site S.size × Fin 4 × Fin 4) :
    IsPlaquetteFormBound U₀.toConfig
      (D.complexAxialForm hG W V₀ U₀ r B₆ V - D.supportBackgroundDeriv hG W V₀ U₀ r B₆ B)
      (S.spacing 0) (S.spacing (D.plaqMinLayer p)) (2 * B₆ * ‖B‖ ^ 2 / r) p.2.1 p.2.2 p.1 :=
  isPlaquetteFormBound_of_landauFieldNorm_le (by
    rw [Form1.cast_sub, cast_complexAxialForm, supportBackgroundDeriv, Form1.cast_cast,
      Form1.cast_rfl, hV]
    exact h.isLandauFamilyOn_supportBackgroundField.landauFieldNorm_sub_fderiv_zero_le hB hBr) p

end IsSupportBackgroundBase

end DomainSeq

end WilsonLoop

end CoreLean
