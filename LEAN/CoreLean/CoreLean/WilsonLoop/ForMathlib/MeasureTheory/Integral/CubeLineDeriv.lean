module

public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.CubicLattice

/-!
# The integral of a partial derivative of a periodic function off a small cube

Let `Φ` be a function on `ℝ^{n+1}`, periodic of period `2a` in the direction `e_μ`, with a partial
derivative `g = ∂_μ Φ` at every point of the cube `[-a, a]^{n+1}` outside the open cube
`(-r, r)^{n+1}`.  Then the integral of `g` over `[-a, a]^{n+1} ∖ [-r, r]^{n+1}` is a boundary term
on the two faces `ℓ_μ = ±r` of the small cube: the faces `ℓ_μ = ±a` of the large cube cancel by
periodicity.  Hence it is bounded by `2 B (2r)^n` when `‖Φ‖ ≤ B` on these two faces
(`EuclideanSpace.norm_setIntegral_cube_diff_cube_le_of_hasLineDerivAt`).

This is the estimate of the total derivative in the proof of Supplement
`S-prop:bare-polarisation`, Step 3: for `Φ` smooth off `0` with `|Φ(ℓ)| ≤ C |ℓ|^{-3}` in `ℝ⁴`,
the integral of `∂_μ Φ` over the Brillouin zone outside the small region around `0` of size
`r ~ |ξ|` is bounded uniformly in `r`, while the integral of `|∂_μ Φ| ~ |ℓ|^{-4}` grows like
`log (1/r)`.  The source integrates over the complement of a ball and uses the divergence
theorem; outside a cube the boundary term is obtained by Fubini and the fundamental theorem of
calculus on the lines parallel to `e_μ`.

## Main statements

* `EuclideanSpace.norm_setIntegral_cube_diff_cube_le_of_hasLineDerivAt`: the bound of the integral
  of `∂_μ Φ` over `[-a, a]^{n+1} ∖ [-r, r]^{n+1}` by the values of `Φ` on the faces `ℓ_μ = ±r`.

## References

* Supplement `S-prop:bare-polarisation`, Step 3 (the boundary term on the sphere `a = 2|ξ|`).
-/

@[expose] public section

open MeasureTheory Set

namespace EuclideanSpace

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The point of `ℝ^{n+1}` with the coordinate `t` in the direction `μ` and the coordinates `y`
in the others. -/
private noncomputable abbrev lineEmb (μ : Fin (n + 1)) (t : ℝ) (y : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (μ.insertNth t y)

private theorem lineEmb_mem_cube {μ : Fin (n + 1)} {t : ℝ} {y : Fin n → ℝ} {a : ℝ} :
    lineEmb μ t y ∈ cube (Fin (n + 1)) a ↔ |t| ≤ a ∧ y ∈ univ.pi fun _ ↦ Icc (-a) a := by
  simp only [mem_cube, Fin.forall_iff_succAbove μ, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove, mem_univ_pi, mem_Icc, abs_le]

/-- The points of a line parallel to `e_μ`. -/
private theorem lineEmb_eq_add (μ : Fin (n + 1)) (t t₀ : ℝ) (y : Fin n → ℝ) :
    lineEmb μ t y = lineEmb μ t₀ y + (t - t₀) • EuclideanSpace.single μ 1 := by
  ext j
  rcases Fin.eq_self_or_eq_succAbove μ j with rfl | ⟨k, rfl⟩
  · simp
  · simp [(Fin.succAbove_ne μ k)]

/-- The fundamental theorem of calculus on a segment of a line parallel to `e_μ`, from the
partial derivatives of `Φ` along it. -/
private theorem integral_lineEmb_eq_sub [CompleteSpace V] {Φ g : EuclideanSpace ℝ (Fin (n + 1)) → V}
    {μ : Fin (n + 1)} {y : Fin n → ℝ} {c d : ℝ} (hcd : c ≤ d)
    (hΦ : ∀ t ∈ Icc c d, HasLineDerivAt ℝ Φ (g (lineEmb μ t y)) (lineEmb μ t y)
      (EuclideanSpace.single μ 1))
    (hg : IntegrableOn (fun t ↦ g (lineEmb μ t y)) (Ioc c d)) :
    ∫ t in Ioc c d, g (lineEmb μ t y) = Φ (lineEmb μ d y) - Φ (lineEmb μ c y) := by
  rw [← intervalIntegral.integral_of_le hcd]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ Φ (lineEmb μ t y))
    (fun t ht ↦ ?_)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hcd).2 hg)
  rw [uIcc_of_le hcd] at ht
  have h₀ : HasDerivAt (fun s : ℝ ↦ Φ (lineEmb μ t y + s • EuclideanSpace.single μ (1 : ℝ)))
      (g (lineEmb μ t y)) 0 := hΦ t ht
  have h := HasDerivAt.comp_sub_const t t (by rwa [sub_self])
  refine h.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
  simp only [← lineEmb_eq_add]

/-- **The integral of a partial derivative of a periodic function off a small cube is a
boundary term** (Supplement `S-prop:bare-polarisation`, Step 3, the total derivative): if `Φ`
takes the same values on the opposite faces `ℓ_μ = ±a` of `[-a, a]^{n+1}` (as a function periodic
of period `2a` in the direction `e_μ` does) and has the partial derivative `g` along `e_μ` at
the points of `[-a, a]^{n+1}` outside the open cube `(-r, r)^{n+1}`, `0 ≤ r ≤ a`, and if
`‖Φ‖ ≤ B` on the faces `ℓ_μ = ±r` of `[-r, r]^{n+1}`, then
`‖∫_{[-a, a]^{n+1} ∖ [-r, r]^{n+1}} g‖ ≤ 2 B (2r)^n`.

On each line parallel to `e_μ` the faces `ℓ_μ = ±a` cancel by periodicity, so that only the lines
through the small cube contribute, each by the difference of the values of `Φ` at its two points
on the faces `ℓ_μ = ±r`. -/
theorem norm_setIntegral_cube_diff_cube_le_of_hasLineDerivAt [CompleteSpace V]
    {Φ g : EuclideanSpace ℝ (Fin (n + 1)) → V} (μ : Fin (n + 1)) {a r B : ℝ} (hr : 0 ≤ r)
    (hra : r ≤ a)
    (hper : ∀ ℓ ∈ cube (Fin (n + 1)) a, ℓ μ = -a →
      Φ (ℓ + (2 * a) • EuclideanSpace.single μ 1) = Φ ℓ)
    (hΦ : ∀ ℓ ∈ cube (Fin (n + 1)) a, (∃ j, r ≤ |ℓ j|) →
      HasLineDerivAt ℝ Φ (g ℓ) ℓ (EuclideanSpace.single μ 1))
    (hg : IntegrableOn g (cube (Fin (n + 1)) a \ cube (Fin (n + 1)) r))
    (hB : ∀ ℓ ∈ cube (Fin (n + 1)) r, |ℓ μ| = r → ‖Φ ℓ‖ ≤ B) :
    ‖∫ ℓ in cube (Fin (n + 1)) a \ cube (Fin (n + 1)) r, g ℓ‖ ≤ 2 * B * (2 * r) ^ n := by
  set S := cube (Fin (n + 1)) a \ cube (Fin (n + 1)) r
  set Q : ℝ → Set (Fin n → ℝ) := fun c ↦ univ.pi fun _ ↦ Icc (-c) c
  have hS : MeasurableSet S := measurableSet_cube.diff measurableSet_cube
  have hQ (c : ℝ) : MeasurableSet (Q c) := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hB₀ : 0 ≤ B := by
    have h := hB (WithLp.toLp 2 (Pi.single μ r)) (fun j ↦ ?_) (by simp [abs_of_nonneg hr])
    · exact (norm_nonneg _).trans h
    · by_cases hj : j = μ
      · subst hj
        simp [abs_of_nonneg hr]
      · simp [hj, hr]
  -- Fubini along the direction `e_μ`
  let E := (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) μ)
  have hE : MeasurePreserving E volume (volume.prod volume) :=
    (measurePreserving_piFinSuccAbove (fun _ ↦ volume) μ).comp (PiLp.volume_preserving_ofLp _)
  have hEsymm : ∀ z, E.symm z = lineEmb μ z.1 z.2 := fun _ ↦ rfl
  set F : ℝ × (Fin n → ℝ) → V := fun z ↦ S.indicator g (lineEmb μ z.1 z.2)
  have hF : Integrable F (volume.prod volume) := by
    have := (hE.symm.integrable_comp_emb E.symm.measurableEmbedding).2
      (hg.integrable_indicator hS)
    exact this
  have hint : ∫ ℓ in S, g ℓ = ∫ y, ∫ t, F (t, y) := by
    rw [← integral_indicator hS, ← integral_prod_symm F hF]
    simpa only [F, ← hEsymm] using (hE.symm.integral_comp E.symm.measurableEmbedding _).symm
  -- the sections: on the line through `y`, `F` is `g` on a set of `t`
  have hmem : ∀ t y, lineEmb μ t y ∈ S ↔ (|t| ≤ a ∧ y ∈ Q a) ∧ ¬(|t| ≤ r ∧ y ∈ Q r) :=
    fun t y ↦ by simp only [S, mem_sdiff, lineEmb_mem_cube, Q]
  have hFsec : ∀ y, (fun t ↦ F (t, y)) =
      ((lineEmb μ · y) ⁻¹' S).indicator fun t ↦ g (lineEmb μ t y) :=
    fun y ↦ funext fun t ↦ (indicator_comp_right (lineEmb μ · y) (g := g) (s := S) (x := t)).symm
  have hsec : ∀ᵐ y, ‖∫ t, F (t, y)‖ ≤ (Q r).indicator (fun _ ↦ 2 * B) y := by
    filter_upwards [hF.prod_left_ae] with y hy
    rw [hFsec y] at hy ⊢
    set f' : ℝ → V := fun t ↦ g (lineEmb μ t y)
    -- the faces `ℓ_μ = ±a` of the large cube are identified by the periodicity
    have hopp (hya : y ∈ Q a) : Φ (lineEmb μ a y) = Φ (lineEmb μ (-a) y) := by
      rw [lineEmb_eq_add μ a (-a), sub_neg_eq_add, ← two_mul,
        hper _ (lineEmb_mem_cube.2 ⟨by rw [abs_neg, abs_of_nonneg (hr.trans hra)], hya⟩)
          (by simp)]
    by_cases hya : y ∈ Q a
    · by_cases hyr : y ∈ Q r
      · -- the line crosses the small cube: a boundary term on its faces `ℓ_μ = ±r`
        have hpre : (lineEmb μ · y) ⁻¹' S = Ico (-a) (-r) ∪ Ioc r a := by
          ext t
          simp only [mem_preimage, hmem, hya, hyr, and_true, mem_union, mem_Ico, mem_Ioc,
            abs_le, not_and_or, not_le]
          constructor
          · rintro ⟨⟨h₁, h₂⟩, h₃ | h₃⟩
            · exact .inl ⟨h₁, h₃⟩
            · exact .inr ⟨h₃, h₂⟩
          · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
            · exact ⟨⟨h₁, by linarith⟩, .inl h₂⟩
            · exact ⟨⟨by linarith, h₂⟩, .inr h₁⟩
        rw [hpre] at hy ⊢
        have hy' := (integrable_indicator_iff (measurableSet_Ico.union measurableSet_Ioc)).1 hy
        have hderiv : ∀ t ∈ Icc (-a) (-r) ∪ Icc r a, HasLineDerivAt ℝ Φ (g (lineEmb μ t y))
            (lineEmb μ t y) (EuclideanSpace.single μ 1) := by
          intro t ht
          have ht' : |t| ≤ a ∧ r ≤ |t| := by
            rcases ht with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
            · exact ⟨abs_le.2 ⟨h₁, by linarith⟩, by rw [abs_of_nonpos (by linarith)]; linarith⟩
            · exact ⟨abs_le.2 ⟨by linarith, h₂⟩, by rw [abs_of_nonneg (by linarith)]; linarith⟩
          exact hΦ _ (lineEmb_mem_cube.2 ⟨ht'.1, hya⟩) ⟨μ, by simpa using ht'.2⟩
        have h₁ : ∫ t in Ico (-a) (-r), f' t =
            Φ (lineEmb μ (-r) y) - Φ (lineEmb μ (-a) y) := by
          rw [integral_Ico_eq_integral_Ioc]
          exact integral_lineEmb_eq_sub (by linarith) (fun t ht ↦ hderiv t (.inl ht))
            ((integrableOn_Icc_iff_integrableOn_Ioc).1
              ((integrableOn_Icc_iff_integrableOn_Ico).2 (hy'.mono_set subset_union_left)))
        have h₂ : ∫ t in Ioc r a, f' t = Φ (lineEmb μ a y) - Φ (lineEmb μ r y) :=
          integral_lineEmb_eq_sub hra (fun t ht ↦ hderiv t (.inr ht))
            (hy'.mono_set subset_union_right)
        have hdisj : Disjoint (Ico (-a) (-r)) (Ioc r a) :=
          Set.disjoint_left.2 fun t h₁ h₂ ↦ by linarith [h₁.2, h₂.1]
        rw [integral_indicator (measurableSet_Ico.union measurableSet_Ioc),
          setIntegral_union hdisj measurableSet_Ioc (hy'.mono_set subset_union_left)
            (hy'.mono_set subset_union_right), h₁, h₂, indicator_of_mem hyr]
        have hface : ∀ c, |c| = r → ‖Φ (lineEmb μ c y)‖ ≤ B := fun c hc ↦
          hB _ (lineEmb_mem_cube.2 ⟨hc.le, hyr⟩) (by simpa using hc)
        calc ‖Φ (lineEmb μ (-r) y) - Φ (lineEmb μ (-a) y) +
              (Φ (lineEmb μ a y) - Φ (lineEmb μ r y))‖
            = ‖Φ (lineEmb μ (-r) y) - Φ (lineEmb μ r y)‖ := by rw [hopp hya]; abel_nf
          _ ≤ ‖Φ (lineEmb μ (-r) y)‖ + ‖Φ (lineEmb μ r y)‖ := norm_sub_le _ _
          _ ≤ B + B := add_le_add (hface _ (by rw [abs_neg, abs_of_nonneg hr]))
                (hface _ (abs_of_nonneg hr))
          _ = 2 * B := by ring
      · -- the line misses the small cube: the faces `ℓ_μ = ±a` cancel by periodicity
        have hpre : (lineEmb μ · y) ⁻¹' S = Icc (-a) a := by
          ext t
          simp only [mem_preimage, hmem, hya, hyr, and_true, and_false, not_false_eq_true,
            mem_Icc, abs_le]
        rw [hpre] at hy ⊢
        have hy' := (integrable_indicator_iff measurableSet_Icc).1 hy
        obtain ⟨k, hk⟩ : ∃ k, r < |y k| := by
          by_contra h
          exact hyr fun k _ ↦ abs_le.1 (not_lt.1 fun hk ↦ h ⟨k, hk⟩)
        have hderiv : ∀ t ∈ Icc (-a) a, HasLineDerivAt ℝ Φ (g (lineEmb μ t y))
            (lineEmb μ t y) (EuclideanSpace.single μ 1) := fun t ht ↦
          hΦ _ (lineEmb_mem_cube.2 ⟨abs_le.2 ht, hya⟩) ⟨μ.succAbove k, by simpa using hk.le⟩
        rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
          integral_lineEmb_eq_sub (by linarith) hderiv
            ((integrableOn_Icc_iff_integrableOn_Ioc).1 hy'),
          hopp hya, sub_self,
          indicator_of_notMem hyr, norm_zero]
    · -- the line misses the large cube
      have hpre : (lineEmb μ · y) ⁻¹' S = ∅ := by
        ext t
        simp only [mem_preimage, hmem, hya, and_false, false_and, mem_empty_iff_false]
      have hyr : y ∉ Q r := fun h ↦ hya fun k _ ↦
        ⟨by linarith [(h k trivial).1], by linarith [(h k trivial).2]⟩
      simp [hpre, hyr]
  have hvol : volume.real (Q r) = (2 * r) ^ n := by
    simp only [Q, measureReal_def, volume_pi_pi, Real.volume_Icc, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith)]
    ring_nf
  rw [hint]
  refine (norm_integral_le_of_norm_le ((integrableOn_const ?_).integrable_indicator (hQ r))
    hsec).trans_eq ?_
  · exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top.ne
  · rw [integral_indicator_const _ (hQ r), hvol, smul_eq_mul]
    ring

end EuclideanSpace
