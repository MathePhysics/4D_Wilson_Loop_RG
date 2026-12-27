module

public import CoreLean.MultiscaleAverages
public import CoreLean.RelativeAverageStraight
public import CoreLean.SFCovariance
public import CoreLean.WilsonLoop.GaugeGroup.LieL2
public import CoreLean.WilsonLoop.ForMathlib.Data.Fintype.BigOperators
public import CoreLean.WilsonLoop.ForMathlib.Data.ZMod.Blocks

/-!
# The straight averages are onto: the face spread

At the trivial configuration the linear part of the relative average is the straight average
(Core `prop:relative-average`(v), `prop:momentum-space`(i)): `L Q(1) A` at the bond `(y, μ)` of
`T^{(j+1)}` is the mean over the points `x` of the block `B(Ly)` of the sum of `A_μ` along the
straight path of `L` bonds from `x` to `x + L e_μ` (upstream's `RelativeAverage.Qlin_oneC`).
These steps are onto, which Core `prop:momentum-space`(iv) uses implicitly when it minimises over
the forms `A` with `Q_k A = B` for every `B`.

A right inverse (our construction, not in the sources) is the *face spread* `faceSpread`: a
`1`-form `C` of `T^{(j+1)}` is put on the middle faces of the blocks,
`A_μ(Ly + x_⊥ + h e_μ) = C_μ(y) / L` for the transverse offsets `x_⊥ ∈ [-h, h]³`, and `A = 0`
elsewhere.  Each straight path from a point of `B(Ly)` in the direction `μ` crosses exactly one
of these face bonds, that of its transverse offset, and no path from another block meets them:
the blocks tile the torus, since `nn j = L · nn (j + 1)`
(`MultiscaleAverages.ofs_up_eq_ofs_up_iff`).  Hence `L² Q(1) A = C`
(`MultiscaleAverages.Qstep_one_faceSpread`).  The face spread maps the `𝔤`-valued forms to
`𝔤`-valued forms, so the compression of `L² Q(1)` to the `𝔤`-valued forms is onto
(`WilsonLoop.surjective_compressForm1L2_Qstep_one`).

The spread steps `spreadStep j = L² faceSpread` compose to the *composite face spread*
`spreadComp j` from `T^{(j)}` to `T^{(0)}`, a right inverse of the composite average `Q_j(1)`
(`SequenceBondAverageOnto.lean`).  A face site and the next site in the direction `μ` lie in the
blocks of `y` and `y + e_μ` (`faceSite_add_unit`), and the face spread is carried by the face
sites of the bonds of `C` (`exists_faceSite_of_faceSpread_ne_zero`), so that the spread of a form
stays on the bonds between the blocks of its bonds.

## Main definitions

* `CoreLean.MultiscaleAverages.faceSite`: the site `Ly + p_⊥ + h e_μ` on the middle face of the
  block `B(Ly)` transverse to `μ`.
* `CoreLean.MultiscaleAverages.faceSpread`: the right inverse of `L² Q(1)`.
* `CoreLean.MultiscaleAverages.spreadStep`, `CoreLean.MultiscaleAverages.spreadComp`: the right
  inverse `L² faceSpread` of `Q(1)`, and the composite of these from `T^{(j)}` to `T^{(0)}`.

## Main statements

* `CoreLean.RelativeAverage.TsumL_eq_of_forall_eq_zero`: each line of a block crosses its last face
  once, so that the line sum of a form which lives there is a mean over the face.
* `CoreLean.MultiscaleAverages.ofs_up_eq_ofs_up_iff`: the blocks `Ly + [-h, h]⁴` tile the torus.
* `CoreLean.MultiscaleAverages.faceSpread_apply_faceSite`,
  `CoreLean.MultiscaleAverages.faceSpread_apply_eq_zero`: the face spread is `L⁻¹ C_μ(y)` on the
  face sites of the block of `y`, and `0` elsewhere.
* `CoreLean.MultiscaleAverages.exists_faceSite_of_faceSpread_ne_zero`: the face spread is carried
  by the face sites of the bonds of `C`.
* `CoreLean.MultiscaleAverages.faceSite_add_unit`: the bond of a face site joins the block of `y`
  to that of `y + e_μ`.
* `CoreLean.MultiscaleAverages.sq_smul_Qstep_one_apply`: `L² Q(1)` is the straight average.
* `CoreLean.MultiscaleAverages.Qstep_one_faceSpread`, `Qstep_one_spreadStep`:
  `L² Q(1) ∘ faceSpread = Q(1) ∘ spreadStep = 1`.
* `CoreLean.GaugeGroup.LieSpace.surjective_compressForm1L2_of_rightInverse`: a compression is onto
  if the map has a right inverse preserving the `𝔤`-valued forms.
* `CoreLean.WilsonLoop.surjective_compressForm1L2_Qstep_one`: **the compression of `L² Q(1)` to the
  `𝔤`-valued forms is onto.**

## References

* Core `prop:relative-average`(v), `prop:momentum-space`(i), (iv), `def:block-paths`.
-/

@[expose] public section

open Matrix

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace GaugeGroup.LieSpace

variable {G : GaugeGroup N} (hG : G.LieInput) {n n' : ℕ}

/-- **A compression is onto if the map has a right inverse preserving the `𝔤`-valued forms**: if
`R` maps the `𝔤`-valued `1`-forms to `𝔤`-valued forms and `T (R B) = B` for them, then
`proj ∘ T ∘ val` is onto, with the right inverse `proj ∘ R ∘ val`. -/
theorem surjective_compressForm1L2_of_rightInverse {T : Form1 N n →ₗ[ℝ] Form1 N n'}
    {R : Form1 N n' → Form1 N n} (hR : ∀ B : Form1 N n', (∀ μ x, B μ x ∈ G.lie) →
      ∀ μ x, R B μ x ∈ G.lie)
    (hTR : ∀ B : Form1 N n', (∀ μ x, B μ x ∈ G.lie) → T (R B) = B) :
    Function.Surjective (compressForm1L2 hG T) := fun f ↦
  ⟨projForm1L2 hG n (R (valForm1L2 hG n' f)), by
    rw [compressForm1L2, LinearMap.comp_apply, LinearMap.comp_apply,
      valForm1L2_projForm1L2_of_mem (hR _ (valForm1L2_apply_mem f)),
      hTR _ (valForm1L2_apply_mem f), projForm1L2_valForm1L2]⟩

end GaugeGroup.LieSpace

namespace RelativeAverage

open LatticePaths BlockPaths RegularAverages

/-- **The lines of a block cross its last face once** (Core, `prop:relative-average`(v), for the
straight average `eq:straight-average` at `𝐔 = 1`): if `B` vanishes on the bonds of the lines
`[x, x + L e_μ]`, `x` in the block `y + [-h, h]⁴`, except where they leave the block, then the line
sum `TsumL B` is the mean over the `L⁴` points `x` of the values of `B` at the bond of the last face
on the line through `x`. -/
theorem TsumL_eq_of_forall_eq_zero {n : ℕ} [NeZero n] {y : Site n} {μ : Fin 4} {h : ℕ}
    {B : Form1 N n} (hB : ∀ (x : Pts h) (i : ℕ), i < 2 * h + 1 → (x μ : ℕ) + i ≠ 2 * h →
      B μ (ofs y (offP h x) + i • unit n μ) = 0) :
    TsumL y μ h B = (((2 * h + 1 : ℕ) : ℂ) ^ 4)⁻¹ •
      ∑ x : Pts h, B μ (ofs y (Function.update (offP h x) μ h)) := by
  simp only [TsumL, _root_.smul_apply, FunLike.coe_sum, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hx := (x μ).isLt
  rw [segZ_nat, BsumL_seg_true, _root_.sum_apply,
    Finset.sum_eq_single_of_mem (2 * h - (x μ : ℕ)) (Finset.mem_range.2 (by omega))
      fun i hi hne ↦
      (evalL_apply _ _ _).trans (hB x i (Finset.mem_range.1 hi) (by omega)),
    evalL_apply, ← natCast_zsmul, ← ofs_add_single]
  congr 2
  funext σ
  by_cases hσ : σ = μ
  · subst hσ
    simp only [offP, Function.update_self, Pi.add_apply, Pi.single_eq_same]
    omega
  · simp [Pi.single_eq_of_ne hσ, Function.update_of_ne hσ]

end RelativeAverage

namespace MultiscaleAverages

open LatticePaths BlockPaths RelativeAverage RegularAverages

variable {h m k j : ℕ}

/-- **The blocks tile the torus** (`def:block-paths`): for `j < k`, the sites `Ly + a` and
`Ly' + b` of `T^{(j)}` with integer offsets at distance less than `L` in every direction agree
only if `y = y'` and `a = b`, since `nn j = L · nn (j + 1)`.  For `a = b = 0` this is
`up_injective`. -/
theorem ofs_up_eq_ofs_up_iff (hj : j < k) {y y' : Site (nn h m k (j + 1))} {a b : Fin 4 → ℤ}
    (hab : ∀ σ, |a σ - b σ| < ((2 * h + 1 : ℕ) : ℤ)) :
    ofs (up h m k j y) a = ofs (up h m k j y') b ↔ y = y' ∧ a = b := by
  refine ⟨fun e ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have H σ := (ZMod.natCast_mul_val_add_intCast_eq_iff (nn_succ h m k j hj) (hab σ)).1
    (congrFun e σ)
  exact ⟨funext fun σ ↦ (H σ).1, funext fun σ ↦ (H σ).2⟩

variable (h m k j) in
/-- **The sites of the middle face of a block**: for a site `y` of `T^{(j+1)}` and a point `p` of
the block `[-h, h]⁴`, the site `Ly + p_⊥ + h e_μ` of `T^{(j)}`, whose bond in the direction `μ`
joins the block `B(Ly)` to the next one.  It does not depend on `p_μ`. -/
def faceSite (μ : Fin 4) (y : Site (nn h m k (j + 1))) (p : Pts h) : Site (nn h m k j) :=
  ofs (up h m k j y) (Function.update (offP h p) μ h)

/-- **The straight paths of a block cross the middle face once**: for `j < k` and `i < L`, the
`i`-th bond of the straight path from the point `Ly' + x` in the direction `μ` is the face bond
`Ly + p_⊥ + h e_μ` exactly when `y = y'`, `x` and `p` have the same transverse offsets, and
`x_μ + i = 2h`. -/
theorem ofs_up_offP_add_nsmul_eq_faceSite_iff (hj : j < k) (μ : Fin 4)
    (y' y : Site (nn h m k (j + 1))) (x p : Pts h) {i : ℕ} (hi : i < 2 * h + 1) :
    ofs (up h m k j y') (offP h x) + i • unit _ μ = faceSite h m k j μ y p ↔
      y' = y ∧ (∀ σ ≠ μ, x σ = p σ) ∧ (x μ : ℕ) + i = 2 * h := by
  rw [← natCast_zsmul, ← ofs_add_single, faceSite, ofs_up_eq_ofs_up_iff hj fun σ ↦ ?_]
  · refine and_congr_right fun _ ↦ ?_
    rw [funext_iff]
    constructor
    · intro e
      refine ⟨fun σ hσ ↦ Fin.ext ?_, ?_⟩
      · have := e σ
        simp only [Pi.add_apply, offP, Pi.single_eq_of_ne hσ, Function.update_of_ne hσ,
          add_zero] at this
        omega
      · have := e μ
        simp only [Pi.add_apply, offP, Pi.single_eq_same, Function.update_self] at this
        omega
    · rintro ⟨h1, h2⟩ σ
      by_cases hσ : σ = μ
      · subst hσ
        simp only [Pi.add_apply, offP, Pi.single_eq_same, Function.update_self]
        omega
      · simp [offP, Pi.single_eq_of_ne hσ, Function.update_of_ne hσ, h1 σ hσ]
  · have hx := (x σ).isLt
    have hp := (p σ).isLt
    by_cases hσ : σ = μ
    · subst hσ
      simp only [Pi.add_apply, offP, Pi.single_eq_same, Function.update_self, abs_lt]
      push_cast
      constructor <;> omega
    · simp only [Pi.add_apply, offP, Pi.single_eq_of_ne hσ, Function.update_of_ne hσ, add_zero,
        abs_lt]
      push_cast
      constructor <;> omega

/-- **The face sites of two blocks agree only on the same block, at the same transverse
offsets**: for `j < k`, `Ly + p_⊥ + h e_μ = Ly' + p'_⊥ + h e_μ` iff `y = y'` and `p σ = p' σ` for
`σ ≠ μ`. -/
theorem faceSite_eq_faceSite_iff (hj : j < k) (μ : Fin 4) {y y' : Site (nn h m k (j + 1))}
    {p p' : Pts h} :
    faceSite h m k j μ y p = faceSite h m k j μ y' p' ↔ y = y' ∧ ∀ σ ≠ μ, p σ = p' σ := by
  rw [faceSite, faceSite, ofs_up_eq_ofs_up_iff hj fun σ ↦ ?_]
  · refine and_congr_right fun _ ↦ ?_
    rw [funext_iff]
    refine ⟨fun e σ hσ ↦ Fin.ext ?_, fun e σ ↦ ?_⟩
    · have := e σ
      simp only [offP, Function.update_of_ne hσ] at this
      omega
    · by_cases hσ : σ = μ
      · subst hσ; simp only [Function.update_self]
      · simp [offP, Function.update_of_ne hσ, e σ hσ]
  · have hp := (p σ).isLt
    have hp' := (p' σ).isLt
    by_cases hσ : σ = μ
    · subst hσ
      simp only [Function.update_self, sub_self, abs_zero]
      positivity
    · simp only [offP, Function.update_of_ne hσ, abs_lt]
      push_cast
      constructor <;> omega

/-- **The bond of a face site leaves the block**: for `j < k`, the next site
`Ly + p_⊥ + h e_μ + e_μ` after the face site of `B(Ly)` is the site `L(y + e_μ) + p_⊥ - h e_μ` of
the next block. -/
theorem faceSite_add_unit (hj : j < k) (μ : Fin 4) (y : Site (nn h m k (j + 1))) (p : Pts h) :
    faceSite h m k j μ y p + unit _ μ =
      ofs (up h m k j (y + unit _ μ)) (Function.update (offP h p) μ (-h)) := by
  rw [faceSite, ← RegularAverages.ofs1, ← SFCov.ofs_up_single h m k j hj, ofs_ofs]
  congr 1
  funext σ
  by_cases hσ : σ = μ
  · subst hσ
    simp only [Pi.add_apply, Function.update_self, Pi.single_eq_same]
    push_cast
    ring
  · simp [Function.update_of_ne hσ, Pi.single_eq_of_ne hσ]

variable (h m k j) in
/-- **The face spread**, a right inverse of the straight average (our construction, not in the
sources; it witnesses the ontoness implicit in Core `prop:momentum-space`(iv)): the `1`-form `C`
of `T^{(j+1)}` spread over the middle faces of the blocks, `A_μ(Ly + p_⊥ + h e_μ) = C_μ(y) / L`
and `A = 0` off the faces (`faceSpread_apply_faceSite`, `faceSpread_apply_eq_zero`).  It is
written as the sum over the points `p` of the block of `L⁻² C_μ(y)` at `faceSite μ y p`, which
does not depend on `p_μ`: each face site is counted `L` times. -/
def faceSpread : Form1 N (nn h m k (j + 1)) →ₗ[ℂ] Form1 N (nn h m k j) :=
  (((2 * h + 1 : ℕ) : ℂ) ^ 2)⁻¹ • ∑ y, ∑ p : Pts h,
    LinearMap.pi fun μ ↦ LinearMap.single ℂ (fun _ ↦ Mat) (faceSite h m k j μ y p) ∘ₗ
      LinearMap.proj y ∘ₗ LinearMap.proj μ

/-- The face spread at a site: `L⁻²` times the sum of the values `C_μ(y)` over the pairs `(y, p)`
whose face site is that site. -/
theorem faceSpread_apply (C : Form1 N (nn h m k (j + 1))) (μ : Fin 4) (s : Site (nn h m k j)) :
    faceSpread h m k j C μ s = (((2 * h + 1 : ℕ) : ℂ) ^ 2)⁻¹ •
      ∑ y, ∑ p : Pts h, if s = faceSite h m k j μ y p then C μ y else 0 := by
  simp [faceSpread, Pi.single_apply]

/-- **The face spread on a face site** is `L⁻¹` times the value of `C` at the bond of the coarse
lattice: `faceSpread C μ (Ly + p_⊥ + h e_μ) = L⁻¹ C_μ(y)`, for `j < k`. -/
theorem faceSpread_apply_faceSite (hj : j < k) (C : Form1 N (nn h m k (j + 1))) (μ : Fin 4)
    (y : Site (nn h m k (j + 1))) (p : Pts h) :
    faceSpread h m k j C μ (faceSite h m k j μ y p) = ((2 * h + 1 : ℕ) : ℂ)⁻¹ • C μ y := by
  have hL : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [faceSpread_apply, faceSite_eq_faceSite_iff hj, ite_and, eq_comm (a := p _)]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Fintype.sum_ite_forall_ne_eq, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  field_simp

/-- **The face spread vanishes off the face sites.** -/
theorem faceSpread_apply_eq_zero (C : Form1 N (nn h m k (j + 1))) {μ : Fin 4}
    {s : Site (nn h m k j)} (hs : ∀ y p, s ≠ faceSite h m k j μ y p) :
    faceSpread h m k j C μ s = 0 := by
  simp [faceSpread_apply, hs]

/-- **The face spread is carried by the face sites of the bonds of `C`**: `faceSpread C` is
nonzero only at the face sites `Ly + p_⊥ + h e_μ` of the blocks of the bonds `(y, μ)` at which
`C` is nonzero. -/
theorem exists_faceSite_of_faceSpread_ne_zero {C : Form1 N (nn h m k (j + 1))} {μ : Fin 4}
    {s : Site (nn h m k j)} (hs : faceSpread h m k j C μ s ≠ 0) :
    ∃ y p, s = faceSite h m k j μ y p ∧ C μ y ≠ 0 := by
  by_contra H
  push Not at H
  refine hs ?_
  rw [faceSpread_apply]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun p _ ↦ ?_)
  split_ifs with e
  exacts [H y p e, rfl]

/-- **The face spread of a `𝔤`-valued form is `𝔤`-valued.** -/
theorem faceSpread_mem_lie {G : GaugeGroup N} (hG : G.LieInput) {C : Form1 N (nn h m k (j + 1))}
    (hC : ∀ μ y, C μ y ∈ G.lie) (μ : Fin 4) (s : Site (nn h m k j)) :
    faceSpread h m k j C μ s ∈ G.lie := by
  rw [faceSpread_apply, show (((2 * h + 1 : ℕ) : ℂ) ^ 2)⁻¹ =
    (((((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
  refine G.smul_mem_lie ((GaugeGroup.lieSubmodule hG).sum_mem fun y _ ↦
    (GaugeGroup.lieSubmodule hG).sum_mem fun p _ ↦ ?_) _
  split_ifs
  exacts [hC μ y, G.zero_mem_lie]

/-- **At the trivial configuration the step is the straight average** (Core
`prop:relative-average`(v), `prop:momentum-space`(i); upstream's `RelativeAverage.Qlin_oneC`):
`L² Q(1) A` at the bond `(y, μ)` of `T^{(j+1)}` is
`L⁻³ Σ_{x ∈ [-h, h]⁴} Σ_{i < L} A_μ(Ly + x + i e_μ)`, `L` times the mean over the block `B(Ly)`
of the sums of `A_μ` along the straight paths of `L` bonds from its points in the direction
`μ`. -/
theorem sq_smul_Qstep_one_apply (A : Form1 N (nn h m k j)) (μ : Fin 4)
    (y : Site (nn h m k (j + 1))) :
    ((((2 * h + 1 : ℕ) : ℂ) ^ 2) • Qstep h m k j 1 A) μ y =
      (((2 * h + 1 : ℕ) : ℂ) ^ 3)⁻¹ • ∑ x : Pts h, ∑ i ∈ Finset.range (2 * h + 1),
        A μ (ofs (up h m k j y) (offP h x) + i • unit _ μ) := by
  have hL : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hQ := congrArg (fun T ↦ T A) (Qlin_oneC (N := N) (up h m k j y) μ h)
  simp only [smul_apply] at hQ
  rw [Pi.smul_apply, Pi.smul_apply, Qstep_apply, pow_two, mul_smul]
  change ((2 * h + 1 : ℕ) : ℂ) • ((2 * h + 1 : ℕ) : ℂ) • Qlin oneC (up h m k j y) μ h A = _
  rw [hQ, TsumL, smul_apply, sum_apply, smul_smul]
  simp only [segZ_nat, BsumL_seg_true, sum_apply, evalL_apply]
  congr 1
  field_simp

/-- **`L² Q(1)` after the face spread is the identity** (Core `prop:relative-average`(v),
`prop:momentum-space`(i)): for `j < k`, `L² Q(1)(faceSpread C) = C`.  At the bond `(y', μ)`,
`L Q(1)` is the line sum; the straight path from `Ly' + x` meets one face site, that of the block
`B(Ly')` at the transverse offset of `x` (`ofs_up_offP_add_nsmul_eq_faceSite_iff`,
`RelativeAverage.TsumL_eq_of_forall_eq_zero`), where `A_μ = L⁻¹ C_μ(y')`
(`faceSpread_apply_faceSite`, `faceSpread_apply_eq_zero`). -/
theorem Qstep_one_faceSpread (hj : j < k) (C : Form1 N (nn h m k (j + 1))) :
    (((2 * h + 1 : ℕ) : ℂ) ^ 2) • Qstep h m k j 1 (faceSpread h m k j C) = C := by
  funext μ y'
  have hL : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hQ := congrArg (fun T ↦ T (faceSpread h m k j C)) (Qlin_oneC (N := N) (up h m k j y') μ h)
  simp only [smul_apply] at hQ
  rw [Pi.smul_apply, Pi.smul_apply, Qstep_apply, pow_two, mul_smul]
  change ((2 * h + 1 : ℕ) : ℂ) • ((2 * h + 1 : ℕ) : ℂ) • Qlin oneC (up h m k j y') μ h _ = _
  rw [hQ, TsumL_eq_of_forall_eq_zero fun x i hi hne ↦ faceSpread_apply_eq_zero C fun y p e ↦
    hne ((ofs_up_offP_add_nsmul_eq_faceSite_iff hj μ y' y x p hi).1 e).2.2]
  change _ • _ • ∑ x, faceSpread h m k j C μ (faceSite h m k j μ y' x) = _
  simp only [faceSpread_apply_faceSite hj, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
    Fintype.card_fin, Finset.prod_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  convert one_smul ℂ (C μ y')
  push_cast at hL ⊢
  field_simp

variable (h m k j) in
/-- **The spread step** `L² faceSpread`, a right inverse of one step of the average at the trivial
configuration (`Qstep_one_spreadStep`). -/
def spreadStep : Form1 N (nn h m k (j + 1)) →ₗ[ℂ] Form1 N (nn h m k j) :=
  (((2 * h + 1 : ℕ) : ℂ) ^ 2) • faceSpread h m k j

theorem spreadStep_apply (C : Form1 N (nn h m k (j + 1))) :
    spreadStep h m k j C = (((2 * h + 1 : ℕ) : ℂ) ^ 2) • faceSpread h m k j C :=
  rfl

/-- **The spread step is a right inverse of the step at the trivial configuration**: for `j < k`,
`Q(1)(spreadStep C) = C` (`Qstep_one_faceSpread`). -/
theorem Qstep_one_spreadStep (hj : j < k) (C : Form1 N (nn h m k (j + 1))) :
    Qstep h m k j 1 (spreadStep h m k j C) = C := by
  rw [spreadStep_apply, map_smul, Qstep_one_faceSpread hj]

variable (h m k) in
/-- **The composite face spread** from `T^{(j)}` to `T^{(0)}`: `spreadComp 0 = 1` and
`spreadComp (j + 1) = spreadComp j ∘ spreadStep j`, a right inverse of the composite average
`Q_j(1)` (`MultiscaleAverages.Qcomp_one_spreadComp`; our construction, not in the sources). -/
def spreadComp : ∀ j, Form1 N (nn h m k j) →ₗ[ℂ] Form1 N (nn h m k 0)
  | 0 => LinearMap.id
  | j + 1 => spreadComp j ∘ₗ spreadStep h m k j

@[simp]
theorem spreadComp_zero : spreadComp (N := N) h m k 0 = LinearMap.id := rfl

theorem spreadComp_succ (j : ℕ) :
    spreadComp (N := N) h m k (j + 1) = spreadComp h m k j ∘ₗ spreadStep h m k j :=
  rfl

end MultiscaleAverages

namespace WilsonLoop

open GaugeGroup MultiscaleAverages

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- **The step at the trivial configuration is onto** (implicit in Core
`prop:momentum-space`(iv), which minimises over the forms `A` with `Q_k A = B` for every `B`; by
`prop:momentum-space`(i) and `prop:relative-average`(v), at `V = 1` the linear part `Q(1)` of the
relative average is the straight average): for `j < k`, the compression of `L² Q(1)` to the
`𝔤`-valued `1`-forms of `T^{(j)}` and `T^{(j+1)}` is onto.  The face spread is a right inverse
which preserves the `𝔤`-valued forms (`MultiscaleAverages.Qstep_one_faceSpread`,
`MultiscaleAverages.faceSpread_mem_lie`). -/
theorem surjective_compressForm1L2_Qstep_one {h m k j : ℕ} (hj : j < k) :
    Function.Surjective (LieSpace.compressForm1L2 hG
      (((((2 * h + 1 : ℕ) : ℂ) ^ 2) • Qstep h m k j (1 : Config N (nn h m k j))).restrictScalars
        ℝ)) :=
  LieSpace.surjective_compressForm1L2_of_rightInverse hG (R := faceSpread h m k j)
    (fun _ hC ↦ faceSpread_mem_lie hG hC) fun C _ ↦ Qstep_one_faceSpread hj C

end WilsonLoop

end CoreLean
