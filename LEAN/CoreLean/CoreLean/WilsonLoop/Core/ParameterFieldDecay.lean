module

public import CoreLean.ParametrixEntries
public import CoreLean.WilsonLoop.Core.LandauLinePairDomain
public import CoreLean.WilsonLoop.Core.ParameterFieldOnCubes
public import CoreLean.WilsonLoop.Core.StepFieldPairs
public import CoreLean.WilsonLoop.Core.SummationNumbers

/-!
# The decay of the functions with parameters

The functions with parameters of a sequence decay in the weighted distance from the bonds at which
the data do not vanish (Core `prop:parameter-field`(v), (vii)).  This file proves it for the
functions of `Core/ParameterFamilyFields.lean`, and sums the bound over the bonds: data of size `r`
in the units at the bonds which begin in the cubes of the function, and which vanish except at such
bonds at a distance of at least `d` from `y`, give a function whose norm at `y` is at most
`8 C₁₉ c₁(½, δ₅) e^{112κ} e^{-δ₅d/2} r`, with `δ₅ = θ/2`.  The bounds of the fields of the chain
near the boundary of their domains (`lem:boundary-field-first`, `-second`, `-third`) rest on it.

## Main definitions

* `DomainSeq.cubeForce`: the source term `G̃(s)𝔧` of a field on the cubes, in the frame of its pair.

## Main statements

* `ParameterFamilies.IsSmallData.of_le`, `ParameterFamilies.IsSmallSource.of_le`: data, and a
  source term, which are small in the units are small.
* `ParameterFamilies.yNorm_solution_sub_le`: `eq:parameter-decay`, for two sets of data.
* `ParameterFamilies.yNorm_field_le`: the decay of `𝓗°(s; 𝔟)`, summed.
* `ParameterFamilies.yNorm_sourceSolution_le`: `eq:parameter-source-decay`, summed, for a source
  term which decays from a set.
* `DomainSeq.IsSmallCubeData.of_le`, `DomainSeq.IsSmallCubeSource.of_le`,
  `DomainSeq.yNorm_paramCubeField_le`, `DomainSeq.yNorm_paramCubeSourceField_le`: the same
  for the fields on the cubes of `π_n`, in the frame of their pair.

## References

* Core `prop:parameter-field`(iii), (v), (vii), `eq:parameter-decay`, `eq:parameter-source-decay`,
  `lem:summation`, `lem:boundary-field-first`, `lem:boundary-field-second`,
  `lem:boundary-field-third`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies

/-- **The sum of `eq:parameter-decay` over the bonds of all layers, for data at a distance** (Core,
the proof of `lem:boundary-field-first`, "The bound"): a point of the determining set is the first
end of at most eight bonds. -/
theorem sum_exp_neg_dB_mul_le {N : ℕ} {T : SeqDom} {𝔟 : LBond T → Matrix (Fin N) (Fin N) ℂ}
    {δ d r : ℝ} {y : Bp T} {F : Finset (LBond T)} (hRM : T.L ≤ T.R * T.L ^ T.mM) (hδ : 0 < δ)
    (hr : T.toContSeq.r1 (1 / 2) δ ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ)) (hr₀ : 0 ≤ r)
    (h𝔟 : ∀ c ∈ F, c.ac * ‖𝔟 c‖ ≤ r) (hd : ∀ c ∈ F, d ≤ dB T (layerInitialCenter c) y) :
    ∑ c ∈ F, Real.exp (-(δ * dB T (layerInitialCenter c) y)) * c.ac * ‖𝔟 c‖ ≤
      8 * summationC1 T.L (1 / 2) δ * r * Real.exp (-(δ / 2 * d)) := by
  classical
  exact mod_cast sum_exp_neg_dB_mul_le_of_card_le hδ hr id F (fun c ↦ ‖𝔟 c‖) (nb := 8) y
    (fun y' ↦ (card_le_card (filter_subset_filter _ (subset_univ _))).trans (fiber_card_le hRM y'))
    hr₀ h𝔟 hd

/-! ### The functions of a sequence -/

namespace ParameterFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {T : SeqDom} {m n : ℕ} {κ : ℝ}
  {E : ParameterFamilies T hG m n κ} {Yc : Set (Tor (ellT T.L T.mT))}
  {σ : Finset (Tor (ellT T.L T.mT))} {s : Tor (ellT T.L T.mT) → ℂ} {Φ : Quad T N}
  {k : Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {𝔧 : Form1 N (SequenceAverages.N0 T)} {𝔟 𝔟' : LBond T → Matrix (Fin N) (Fin N) ℂ}
  {a d r ρ : ℝ} {y : Bp T} {D : Bp T → ℝ}

/-- The norm of the data on a set of rows is bounded by their size in the units. -/
theorem layerNorm_rowsOf_le (Z : Set (Tor (ellT T.L T.mT))) (hr : 0 ≤ r)
    (h𝔟 : ∀ c, c.1.2.1 ∈ Z → c.ac * ‖𝔟 c‖ ≤ r) :
    retainedTripleSetLayerNorm Z (fun _ ↦ 1) (rowsOf Z 𝔟) ≤ r := by
  refine (retainedTripleSetLayerNorm_le _ _ _ hr).2 fun c ↦ ?_
  simpa [retainedAverageLayerWeight, rowsOf] using h𝔟 c c.prop

/-- **Data which are small in the units are small** (Core `prop:parameter-field`(iii)). -/
theorem IsSmallData.of_le (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hmem : ∀ c, c.1.2.1 ∈ region T m n Yc σ → 𝔟 c ∈ G.lieC)
    (h𝔟 : ∀ c, c.1.2.1 ∈ region T m n Yc σ → c.ac * ‖𝔟 c‖ ≤ r)
    (h : a * Real.exp (112 * κ) * r ≤ E.c₁₂) :
    E.IsSmallData Yc σ a 𝔟 where
  mem c hc := hmem c (zSigma_subset_region hc)
  le := (mul_le_mul_of_nonneg_left (layerNorm_rowsOf_le _ hr fun c hc ↦
    h𝔟 c (zSigma_subset_region hc)) (by positivity)).trans h

/-- The norm `‖·‖_{∞,*}` of a form is bounded by its norms at the points of the determining set
(Core `def:scaled-norms`). -/
theorem landauFieldNorm_le_of_yNorm_le {U : Config N (SequenceAverages.N0 T)}
    {A : Form1 N (SequenceAverages.N0 T)} {β : ℝ} (h : ∀ y, yNorm U β A y ≤ r) :
    landauFieldNorm U (fun _ ↦ 1) A ≤ r := by
  refine max_le ?_ ?_
  · have h₁ := landauValueNorm_le_of_pow_mul_le (S := T) 1 A fun μ x ↦ by
      rw [pow_one]
      exact ((mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i ↦ A i x) μ)
        (vectorBlockSpacing_pos T x).le).trans (site_le_yNorm U β A x).1).trans (h _)
    simpa using h₁
  · have h₂ := landauValueNorm_le_of_pow_mul_le (S := T) 2
      (fun i : Fin 4 × Fin 4 ↦ Dfw (PairConcrete.aC T) U i.1 (A i.2)) fun i x ↦
        ((mul_le_mul_of_nonneg_left (norm_le_pi_norm
          (fun i : Fin 4 × Fin 4 ↦ Dfw (PairConcrete.aC T) U i.1 (A i.2) x) i)
          (sq_nonneg _)).trans (site_le_yNorm U β A x).2).trans (h _)
    simpa using h₂

/-- **Data and a source term which are small in the units are small** (Core
`prop:parameter-field`(vii)). -/
theorem IsSmallSource.of_le (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hmem : ∀ c, c.1.2.1 ∈ region T m n Yc σ → 𝔟 c ∈ G.lieC)
    (h𝔟 : ∀ c, c.1.2.1 ∈ region T m n Yc σ → c.ac * ‖𝔟 c‖ ≤ r)
    (h𝔧 : ∀ y, yNorm Φ.U E.β (E.force Yc σ s Φ 𝔧).val y ≤ ρ)
    (h : a * Real.exp (112 * κ) * (r + ρ) ≤ E.c₁₂) : E.IsSmallSource Yc σ s Φ a 𝔧 𝔟 where
  mem c hc := hmem c (zSigma_subset_region hc)
  le := (mul_le_mul_of_nonneg_left (add_le_add (layerNorm_rowsOf_le _ hr
    fun c hc ↦ h𝔟 c (zSigma_subset_region hc)) (landauFieldNorm_le_of_yNorm_le h𝔧))
    (by positivity)).trans h

/-- The sum over the rows of a set `Z` is at most that over the bonds which begin in a larger
set. -/
private theorem sum_rows_le {Z Z' : Set (Tor (ellT T.L T.mT))} (hZ : Z ⊆ Z') (f : LBond T → ℝ)
    (hf : ∀ c, 0 ≤ f c) (P : LBond T → Prop) [DecidablePred fun c ↦ c.1.2.1 ∈ Z' ∧ P c]
    [DecidablePred fun c : retainedTripleSetRows Z ↦ P c] :
    ∑ c : retainedTripleSetRows Z with P c.val, f c.val ≤
      ∑ c with c.1.2.1 ∈ Z' ∧ P c, f c := by
  classical
  rw [← sum_image (g := fun c : retainedTripleSetRows Z ↦ c.val) (f := f)
    fun _ _ _ _ h ↦ Subtype.ext h]
  refine sum_le_sum_of_subset_of_nonneg (fun c hc ↦ ?_) fun c _ _ ↦ hf c
  obtain ⟨c', hc', rfl⟩ := mem_image.1 hc
  exact mem_filter.2 ⟨mem_univ _, hZ c'.prop, (mem_filter.1 hc').2⟩

open Classical in
/-- **The decay of the function with parameters** (Core `prop:parameter-field`(v),
`eq:parameter-decay`): two sets of data give functions whose difference at `y` is bounded by the sum
over the bonds `c` which begin in the cubes of the function and at which they differ, with the
weight `e^{-δ₅d(c₋, y)}`, `δ₅ = θ/2`. -/
theorem yNorm_solution_sub_le (h : E.IsDefinedAt Yc σ s Φ) (h𝔟 : E.IsSmallData Yc σ 1 𝔟)
    (h𝔟' : E.IsSmallData Yc σ 1 𝔟') (y : Bp T) :
    yNorm Φ.U E.β ((E.solution Yc σ s Φ 𝔟).val - (E.solution Yc σ s Φ 𝔟').val) y ≤
      E.C₁₉ * Real.exp (112 * κ) * ∑ c with c.1.2.1 ∈ region T m n Yc σ ∧ 𝔟 c ≠ 𝔟' c,
        Real.exp (-(E.θ / 2 * dB T (layerInitialCenter c) y)) * c.ac * ‖𝔟 c - 𝔟' c‖ := by
  have hc := E.pf Yc σ h.cells Φ.U (fun c ↦ s c) _ h.lie h.skew
  rw [Quad.move_zero_eq] at hc
  have h₅ := (hc h.adm fun c ↦ h.norm_lt c c.prop).2.2.2.2.1 (rowsOf _ 𝔟) (rowsOf _ 𝔟')
    (fun c ↦ h𝔟.mem _ c.prop) (fun c ↦ h𝔟'.mem _ c.prop) (by simpa using h𝔟.le)
    (by simpa using h𝔟'.le) y
  refine h₅.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg E.hC (Real.exp_pos _).le))
  exact sum_rows_le zSigma_subset_region
    (fun c ↦ Real.exp (-(E.θ / 2 * dB T (layerInitialCenter c) y)) * c.ac * ‖𝔟 c - 𝔟' c‖)
    (fun c ↦ mul_nonneg (mul_nonneg (Real.exp_pos _).le c.ac_pos.le) (norm_nonneg _))
    fun c ↦ 𝔟 c ≠ 𝔟' c

/-- The separation of a sequence with families is at least `L`. -/
private theorem L_le_sep (E : ParameterFamilies T hG m n κ) : T.L ≤ T.R * T.L ^ T.mM :=
  L_le_RM E.hR

/-- **The function `𝓗°(s; 𝔟)` far from its data** (Core `prop:parameter-field`(v) with
`eq:summation`): data of size `r` in the units, which vanish except at the bonds at a distance of at
least `d` from `y`, give a function whose norm at `y` is at most
`8 C₁₉ c₁(½, δ₅) e^{112κ} e^{-δ₅d/2} r`, `δ₅ = θ/2`. -/
theorem yNorm_field_le (h : E.IsDefinedAt Yc σ s Φ) (h𝔟 : E.IsSmallData Yc σ 1 𝔟) (hr : 0 ≤ r)
    (h𝔟r : ∀ c, c.1.2.1 ∈ region T m n Yc σ → c.ac * ‖𝔟 c‖ ≤ r)
    (hd : ∀ c, c.1.2.1 ∈ region T m n Yc σ → 𝔟 c ≠ 0 → d ≤ dB T (layerInitialCenter c) y) :
    yNorm Φ.U E.β (E.field Yc σ s Φ 𝔟) y ≤ E.C₁₉ * Real.exp (112 * κ) *
      (8 * summationC1 T.L (1 / 2) (E.θ / 2) * r * Real.exp (-(E.θ / 4 * d))) := by
  classical
  refine (yNorm_solution_sub_le h h𝔟 (h𝔟.zero zero_le_one) y).trans
    (mul_le_mul_of_nonneg_left ?_ (mul_nonneg E.hC (Real.exp_pos _).le))
  have := sum_exp_neg_dB_mul_le E.L_le_sep (half_pos E.hθ) E.hr hr
    (F := univ.filter fun c ↦ c.1.2.1 ∈ region T m n Yc σ ∧ 𝔟 c ≠ 0)
    (fun c hc ↦ h𝔟r c (mem_filter.1 hc).2.1) fun c hc ↦
      hd c (mem_filter.1 hc).2.1 (mem_filter.1 hc).2.2
  rw [div_div, show (2 * 2 : ℝ) = 4 by norm_num] at this
  simpa only [Pi.zero_apply, sub_zero] using this

/-- **The function `𝓗_𝔧(s; 𝔟)` far from its data and its source** (Core `prop:parameter-field`(vii),
`eq:parameter-source-decay`, with `eq:summation`): the data are as in `yNorm_field_le`, and the
source term `G̃(s)𝔧` is bounded by `ρ e^{-δ₅D(y')}` at every point `y'`, with a function `D` which
grows by at most the distance, such as the distance to a set (`eq:cut-source-supposition`). -/
theorem yNorm_sourceSolution_le (h : E.IsDefinedAt Yc σ s Φ)
    (h𝔟 : E.IsSmallSource Yc σ s Φ 1 𝔧 𝔟) (hr : 0 ≤ r)
    (h𝔟r : ∀ c, c.1.2.1 ∈ region T m n Yc σ → c.ac * ‖𝔟 c‖ ≤ r)
    (hd : ∀ c, c.1.2.1 ∈ region T m n Yc σ → 𝔟 c ≠ 0 → d ≤ dB T (layerInitialCenter c) y)
    (hρ : 0 ≤ ρ)
    (hD : ∀ y', D y ≤ dB T y' y + D y')
    (h𝔧 : ∀ y', yNorm Φ.U E.β (E.force Yc σ s Φ 𝔧).val y' ≤
      ρ * Real.exp (-(E.θ / 2 * D y'))) :
    yNorm Φ.U E.β (E.sourceSolution Yc σ s Φ 𝔧 𝔟).val y ≤ E.C₁₉ * Real.exp (112 * κ) *
      (8 * summationC1 T.L (1 / 2) (E.θ / 2) * r * Real.exp (-(E.θ / 4 * d)) +
        ρ * Real.exp (-(E.θ / 2 * D y))) := by
  classical
  have hθ := E.hθ
  have hc := E.pf Yc σ h.cells Φ.U (fun c ↦ s c) _ h.lie h.skew
  rw [Quad.move_zero_eq] at hc
  have h₇ := (hc h.adm fun c ↦ h.norm_lt c c.prop).2.2.2.2.2.2.1.2.1 (rowsOf _ 𝔟)
    (E.force Yc σ s Φ 𝔧) (fun c ↦ h𝔟.mem _ c.prop) (by simpa using h𝔟.le) y
    (ρ * Real.exp (-(E.θ / 2 * D y))) fun y' ↦ by
      calc _ ≤ Real.exp (-(E.θ / 2 * dB T y' y)) * (ρ * Real.exp (-(E.θ / 2 * D y'))) :=
            mul_le_mul_of_nonneg_left (h𝔧 y') (Real.exp_pos _).le
        _ = ρ * Real.exp (-(E.θ / 2 * (dB T y' y + D y'))) := by
            rw [mul_left_comm, ← Real.exp_add]
            ring_nf
        _ ≤ _ := by
            have := hD y'
            gcongr
  refine h₇.trans (mul_le_mul_of_nonneg_left (add_le_add_left ?_ _)
    (mul_nonneg E.hC (Real.exp_pos _).le))
  refine (sum_rows_le (zSigma_subset_region (Yc := Yc) (σ := σ))
    (fun c ↦ Real.exp (-(E.θ / 2 * dB T (layerInitialCenter c) y)) * c.ac * ‖𝔟 c‖)
    (fun c ↦ mul_nonneg (mul_nonneg (Real.exp_pos _).le c.ac_pos.le) (norm_nonneg _))
    fun c ↦ 𝔟 c ≠ 0).trans ?_
  have := sum_exp_neg_dB_mul_le E.L_le_sep (half_pos hθ) E.hr hr
    (F := univ.filter fun c ↦ c.1.2.1 ∈ region T m n Yc σ ∧ 𝔟 c ≠ 0)
    (fun c hc ↦ h𝔟r c (mem_filter.1 hc).2.1) fun c hc ↦
      hd c (mem_filter.1 hc).2.1 (mem_filter.1 hc).2.2
  rwa [div_div, show (2 * 2 : ℝ) = 4 by norm_num] at this

omit [NeZero N] in
/-- The transforms by `k` and `k⁻¹` of a form cancel. -/
theorem AdF1_inv_AdF1 (A : Form1 N (SequenceAverages.N0 T)) : AdF1 k⁻¹ (AdF1 k A) = A :=
  funext fun _ ↦ funext fun _ ↦ Ad_inv_Ad _ _

omit [NeZero N] in
/-- The transformed data do not vanish at the bonds of the data only. -/
theorem ne_zero_of_gaugeRow_ne_zero {c : LBond T} (h : gaugeRow k 𝔟 c ≠ 0) : 𝔟 c ≠ 0 := by
  contrapose h
  rw [gaugeRow, h, Ad, mul_zero, zero_mul]

end ParameterFamilies

/-! ### The fields on the cubes of `π_n` -/

namespace DomainSeq

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {C : CubeSystem} {e R n : ℕ}
  {he : e ≤ C.mT} [NeZero R] {D : DomainSeq C.toScales e he R} {hn : n ≤ C.k} {κ : ℝ}
  {E : ParameterFamilies D.toSeqDom hG C.eM n κ} {A₀ B : Finset (C.pi n hn).Idx}
  {s : (C.pi n hn).Idx → ℂ} {F : PairFrame N C.size} {𝔧 : Form1 N C.size}
  {𝔟 : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ} {a d r ρ : ℝ} {y : Bp D.toSeqDom}
  {δ : Bp D.toSeqDom → ℝ}

variable (D E A₀ s F 𝔧) in
/-- **The source term of a field on the cubes in the frame of its pair** (Core
`lem:boundary-field-third`, the form `𝔣' = Ad_k⁻¹ G̃(s)𝔧`), on upstream's fine lattice of the
sequence: `G̃(s)` at the quadruple of the frame, applied to the transformed source. -/
def cubeForce : Form1 N (SequenceAverages.N0 D.toSeqDom) :=
  (E.force (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s))
    (D.torusParameters s) (F.toQuad D)
    (AdF1 (F.toGauge D)⁻¹ (Form1.cast D.size_eq_N0 𝔧))).val

/-- **Data which are small in the units, in the frame, are small** (Core
`prop:parameter-field`(iii)). -/
theorem IsSmallCubeData.of_le (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hmem : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈
      (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s) →
        ParameterFamilies.gaugeRow (F.toGauge D)⁻¹ 𝔟 c ∈ G.lieC)
    (h𝔟r : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈
      (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s) →
        c.ac * ‖ParameterFamilies.gaugeRow (F.toGauge D)⁻¹ 𝔟 c‖ ≤ r)
    (h : a * Real.exp (112 * κ) * r ≤ E.c₁₂) : D.IsSmallCubeData E A₀ s F a 𝔟 :=
  ParameterFamilies.IsSmallData.of_le ha hr
    (fun c hc ↦ hmem c (centre_mem_of_mem_region hc))
    (fun c hc ↦ h𝔟r c (centre_mem_of_mem_region hc)) h

/-- **Data and a source term which are small in the units, in the frame, are small** (Core
`prop:parameter-field`(vii)). -/
theorem IsSmallCubeSource.of_le (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hmem : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈
      (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s) →
        ParameterFamilies.gaugeRow (F.toGauge D)⁻¹ 𝔟 c ∈ G.lieC)
    (h𝔟r : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈
      (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s) →
        c.ac * ‖ParameterFamilies.gaugeRow (F.toGauge D)⁻¹ 𝔟 c‖ ≤ r)
    (h𝔧 : ∀ y, yNorm (F.config.cast D.size_eq_N0) E.β (D.cubeForce E A₀ s F 𝔧) y ≤ ρ)
    (h : a * Real.exp (112 * κ) * (r + ρ) ≤ E.c₁₂) : D.IsSmallCubeSource E A₀ s F a 𝔧 𝔟 :=
  ParameterFamilies.IsSmallSource.of_le ha hr
    (fun c hc ↦ hmem c (centre_mem_of_mem_region hc))
    (fun c hc ↦ h𝔟r c (centre_mem_of_mem_region hc)) h𝔧 h

/-- **The field `𝓗°(s; 𝔟)` on the cubes, far from its data** (Core `prop:parameter-field`(v), (vi)
with `eq:summation`; the proofs of `lem:boundary-field-first`, `lem:boundary-field-second`, "The
bound"): the field, transformed into the frame of its pair and in the norm of the configuration of
the frame, is at most `8 C₁₉ c₁(½, δ₅) e^{112κ} e^{-δ₅d/2} r` at `y`, if the data in the frame have
the size `r` in the units and vanish except at the bonds at a distance of at least `d` from `y`. -/
theorem yNorm_paramCubeField_le (h : D.IsCubeFieldDefined E A₀ s F B)
    (h𝔟 : D.IsSmallCubeData E A₀ s F 1 𝔟) (hr : 0 ≤ r)
    (h𝔟r : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈
      (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s) →
        c.ac * ‖ParameterFamilies.gaugeRow (F.toGauge D)⁻¹ 𝔟 c‖ ≤ r)
    (hd : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈
      (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s) → 𝔟 c ≠ 0 →
        d ≤ dB D.toSeqDom (layerInitialCenter c) y) :
    yNorm (F.config.cast D.size_eq_N0) E.β
      (AdF1 (F.toGauge D)⁻¹ (Form1.cast D.size_eq_N0 (D.paramCubeField E A₀ s F 𝔟))) y ≤
      E.C₁₉ * Real.exp (112 * κ) * (8 * summationC1 C.L (1 / 2) (E.θ / 2) *
        r * Real.exp (-(E.θ / 4 * d))) := by
  rw [paramCubeField, Form1.cast_cast, Form1.cast_rfl, ParameterFamilies.framedField,
    ParameterFamilies.AdF1_inv_AdF1]
  exact ParameterFamilies.yNorm_field_le h.isDefinedAt h𝔟 hr
    (fun c hc ↦ h𝔟r c (centre_mem_of_mem_region hc)) fun c hc h₀ ↦
      hd c (centre_mem_of_mem_region hc) (ParameterFamilies.ne_zero_of_gaugeRow_ne_zero h₀)

/-- **The function `𝓗_𝔧(s; 𝔟)` on the cubes, far from its data and its source** (Core
`prop:parameter-field`(vii) with `eq:summation`; the proof of `lem:boundary-field-third`, "The
bound"): as `yNorm_paramCubeField_le`, with a source term which is at most `ρ e^{-δ₅δ(y')}` at every
point `y'` in the frame (`eq:cut-source-supposition`), for a function `δ` which grows by at most the
distance, such as the distance to a set. -/
theorem yNorm_paramCubeSourceField_le (h : D.IsCubeFieldDefined E A₀ s F B)
    (h𝔟 : D.IsSmallCubeSource E A₀ s F 1 𝔧 𝔟) (hr : 0 ≤ r)
    (h𝔟r : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈
      (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s) →
        c.ac * ‖ParameterFamilies.gaugeRow (F.toGauge D)⁻¹ 𝔟 c‖ ≤ r)
    (hd : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈
      (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s) → 𝔟 c ≠ 0 →
        d ≤ dB D.toSeqDom (layerInitialCenter c) y) (hρ : 0 ≤ ρ)
    (hδ : ∀ y', δ y ≤ dB D.toSeqDom y' y + δ y')
    (h𝔧 : ∀ y', yNorm (F.config.cast D.size_eq_N0) E.β (D.cubeForce E A₀ s F 𝔧) y' ≤
      ρ * Real.exp (-(E.θ / 2 * δ y'))) :
    yNorm (F.config.cast D.size_eq_N0) E.β
      (AdF1 (F.toGauge D)⁻¹ (Form1.cast D.size_eq_N0 (D.paramCubeSourceField E A₀ s F 𝔧 𝔟))) y ≤
      E.C₁₉ * Real.exp (112 * κ) * (8 * summationC1 C.L (1 / 2) (E.θ / 2) *
        r * Real.exp (-(E.θ / 4 * d)) + ρ * Real.exp (-(E.θ / 2 * δ y))) := by
  rw [paramCubeSourceField, Form1.cast_cast, Form1.cast_rfl, ParameterFamilies.framedSourceSolution,
    ParameterFamilies.AdF1_inv_AdF1]
  exact ParameterFamilies.yNorm_sourceSolution_le h.isDefinedAt h𝔟 hr
    (fun c hc ↦ h𝔟r c (centre_mem_of_mem_region hc)) (fun c hc h₀ ↦
      hd c (centre_mem_of_mem_region hc) (ParameterFamilies.ne_zero_of_gaugeRow_ne_zero h₀))
    hρ hδ h𝔧

end DomainSeq

end CoreLean.WilsonLoop
