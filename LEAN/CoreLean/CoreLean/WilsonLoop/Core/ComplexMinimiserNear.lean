module

public import CoreLean.WilsonLoop.Core.AverageOrderMoved
public import CoreLean.WilsonLoop.Core.LabelDataAtRealPair
public import CoreLean.WilsonLoop.Core.ComplexAverageGauge
public import CoreLean.WilsonLoop.Core.ComplexData
public import CoreLean.WilsonLoop.Core.ComplexMove
public import CoreLean.WilsonLoop.Core.MoveGaugeBound
public import CoreLean.WilsonLoop.Core.TorusMovedBackground
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.UnitsConj

/-!
# The minimiser at complex data is near the base — `lem:gauged-bound`, `eq:background-bounds`

Let `(V₀, U₀)` be a base of the background field on a support `W`, and `V = e^{iB}V₀` data with `B`
small and complex.  The minimiser at the data `V` is the gauged move `(e^{ia₀𝓗(𝔟_B)}U₀)^g` of the
base (`DomainSeq.complexAxialMinimiser`).  This file has the bounds of `𝓗`, of `g` and of the
averages of the minimiser, all by a constant times `‖B‖_∞`: the step of the proof of
`prop:box-pair`(ii) of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) which does not depend on
the box.

## Main statements

* `CoreLean.WilsonLoop.ComplexData.layerRows_toLayer_mem_rowPolydiscC`: the rows of data `e^{iB}V'`
  against `V'` are `B`.
* `CoreLean.WilsonLoop.DomainSeq.IsSupportBackgroundBase.backgroundFieldNorm_complexAxialForm_le`:
  `eq:background-bounds`.
* `CoreLean.WilsonLoop.IsAverageExponent.norm_complexAverage_gauge_sub_le`: the averages of a gauge
  transform of a move.
* `CoreLean.WilsonLoop.DomainSeq.exists_gaugedMove_near`: the bounds of the gauge transformation and
  of the averages of a gauged move, for any small form; `exists_gaugedMove_near_of_plaqDev_le`: at a
  field with small plaquettes.
* `CoreLean.WilsonLoop.DomainSeq.exists_complexAxialMinimiser_near`: those of the minimiser.

## References

* Core, `thm:background-field`(ii), `eq:background-bounds`, `lem:gauged-bound`,
  `prop:relative-average-order`(vi), `prop:box-pair`(ii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo RetainedVariational SequenceIndex PairConcrete WalkLocal

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The averages of a gauge transform of a move** (Core, the proof of `prop:box-pair`(ii)): if
`M^n(e^{iX}U)(b) = e^{iB}M^n(U)(b)` with `‖B‖ ≤ s`, the gauge transformation `g` is within `δ` of
`1` at the ends of the bond `b`, `2s ≤ δ ≤ 1/4`, and `‖M^n(U)(b)‖ ≤ 1`, then `M^n((e^{iX}U)^g)(b)`
is within `6δ` of `M^n(U)(b)`. -/
theorem IsAverageExponent.norm_complexAverage_gauge_sub_le {G : GaugeGroup N} {S : Scales} {n : ℕ}
    {hn : n ≤ S.k} {U : Config N S.size} {X : Form1 N S.size} {b : Fin 4 × Site (S.cellNum n)}
    {s δ : ℝ} (h : IsAverageExponent G S n hn U X b s)
    (hU : ‖((S.complexAverage n hn U b.1 b.2 : GLN) : Mat)‖ ≤ 1) {g : Site S.size → GLN}
    (hg₁ : ‖((g ((S.cells n hn).centre b.2) : GLN) : Mat) - 1‖ ≤ δ)
    (hg₂ : ‖((g ((S.cells n hn).centre (b.2 + unit _ b.1)) : GLN) : Mat) - 1‖ ≤ δ)
    (hs : 2 * s ≤ δ) (hδ : δ ≤ 1 / 4) :
    ‖((S.complexAverage n hn ((moveC U X).gauge g) b.1 b.2 : GLN) : Mat) -
      ((S.complexAverage n hn U b.1 b.2 : GLN) : Mat)‖ ≤ 6 * δ := by
  have hs₀ : 0 ≤ s := (norm_nonneg _).trans h.norm_le
  have hδ₀ : 0 ≤ δ := by linarith
  set M := S.complexAverage n hn U b.1 b.2
  set E := expU (Complex.I • S.averageExponent n hn U X b) with hE
  set g₁ := g ((S.cells n hn).centre b.2)
  set g₂ := g ((S.cells n hn).centre (b.2 + unit _ b.1))
  have hEn : ‖((E : GLN) : Mat) - 1‖ ≤ δ := by
    exact (norm_expU_I_smul_sub_one_le_two_mul (h.norm_le.trans (by linarith))).trans
      (by linarith [h.norm_le])
  have hg₂' : ‖((g₂⁻¹ : GLN) : Mat) - 1‖ ≤ 2 * δ :=
    g₂.norm_inv_sub_one_le_two_mul hg₂ (by linarith)
  have hEn' := norm_le_one_add_of_norm_sub_one_le norm_one_mat_le hEn
  have hg₂n := norm_le_one_add_of_norm_sub_one_le norm_one_mat_le hg₂'
  have e : S.complexAverage n hn ((moveC U X).gauge g) b.1 b.2 = g₁ * (E * M) * g₂⁻¹ := by
    rw [Scales.complexAverage_gauge, Config.gauge, h.complexAverage_eq]
    rfl
  rw [e]
  have hsplit : ((g₁ * (E * M) * g₂⁻¹ : GLN) : Mat) - (M : Mat) =
      ((g₁ : Mat) - 1) * ((E : Mat) * (M : Mat) * ((g₂⁻¹ : GLN) : Mat)) +
        (((E : Mat) - 1) * ((M : Mat) * ((g₂⁻¹ : GLN) : Mat)) +
          (M : Mat) * (((g₂⁻¹ : GLN) : Mat) - 1)) := by
    simp only [Units.val_mul]
    noncomm_ring
  have hMg : ‖(M : Mat) * ((g₂⁻¹ : GLN) : Mat)‖ ≤ 1 + 2 * δ :=
    (norm_mul_le _ _).trans ((mul_le_mul hU hg₂n (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hEMg : ‖(E : Mat) * (M : Mat) * ((g₂⁻¹ : GLN) : Mat)‖ ≤ (1 + δ) * (1 + 2 * δ) := by
    rw [mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul hEn' hMg (norm_nonneg _) (by linarith))
  rw [hsplit]
  calc _ ≤ δ * ((1 + δ) * (1 + 2 * δ)) + (δ * (1 + 2 * δ) + 1 * (2 * δ)) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans (add_le_add ?_ ?_)))
        · exact (norm_mul_le _ _).trans (mul_le_mul hg₁ hEMg (norm_nonneg _) hδ₀)
        · exact (norm_mul_le _ _).trans (mul_le_mul hEn hMg (norm_nonneg _) hδ₀)
        · exact (norm_mul_le _ _).trans (mul_le_mul hU hg₂' (norm_nonneg _) zero_le_one)
    _ ≤ 6 * δ := by nlinarith [mul_nonneg hδ₀ hδ₀, mul_nonneg hδ₀ (sub_nonneg.2 hδ)]

/-- **The rows of complex data against data from which they differ by factors `e^{iB}`** (Core,
`thm:background-field`): if on the bonds of every layer `V = e^{iB}V'` with `B` in `𝔤^c` and
`‖B‖ ≤ η < log 2`, the rows of `V` against `V'` lie in the complex polydisc of the radius `η`. -/
theorem ComplexData.layerRows_toLayer_mem_rowPolydiscC {G : GaugeGroup N} {S : Scales} {e : ℕ}
    {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {V V' : ComplexData N S} {η : ℝ}
    (hη₀ : 0 ≤ η) (hη : η < Real.log 2)
    (h : ∀ (j : ℕ) (hj : j ≤ S.k), G.IsMoveOn (D.layerBonds j hj) (V' j) η (V j)) :
    layerRows (V.toLayer D) (V'.toLayer D) ∈ rowPolydiscC G (LBond D.toSeqDom) η := by
  have key (c) : layerRows (V.toLayer D) (V'.toLayer D) c ∈ G.lieC ∧
      ‖layerRows (V.toLayer D) (V'.toLayer D) c‖ ≤ η := by
    obtain ⟨B, hB, hBn, hBV⟩ := h _ c.2.1 _ (D.mem_layerBonds_lbondSite c)
    have e : layerRows (V.toLayer D) (V'.toLayer D) c = B :=
      layerRows_eq_of_eq_expU_mul (hBn.trans_lt hη) hBV
    exact ⟨e ▸ hB, e ▸ hBn⟩
  exact ⟨fun c ↦ (key c).1, (pi_norm_le_iff_of_nonneg hη₀).2 fun c ↦ (key c).2⟩

namespace DomainSeq

variable [NeZero N] {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
  {D : DomainSeq S e he R} {hG : G.LieInput} {W : Finset (Site S.size)} {a₀v ρ B₆ : ℝ}
  {V₀ : Data G S} {U₀ : GField G S.size}
  {V : LBond D.toSeqDom → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- **`eq:background-bounds`** (Core) for the background field at complex data: its norm at the base
is at most `B₆ ‖B‖_∞`, `B` the rows of the data. -/
theorem IsSupportBackgroundBase.backgroundFieldNorm_complexAxialForm_le
    (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆)
    (hB : WilsonLoop.layerRows V (V₀.toLayer D) ∈ rowPolydiscC G (LBond D.toSeqDom) ρ) :
    backgroundFieldNorm (U₀.toConfig.cast D.size_eq_N0)
      (Form1.cast D.size_eq_N0 (D.complexAxialForm hG W V₀ U₀ ρ B₆ V)) ≤
        B₆ * ‖WilsonLoop.layerRows V (V₀.toLayer D)‖ := by
  rw [cast_complexAxialForm]
  exact (h.isLandauFamilyOn_supportBackgroundField.complex _ hB).backgroundFieldNorm_le

/-- `eq:background-bounds` for the values of the background field at complex data, with a bound `t`
of `B₆ ‖B‖_∞` and `a` at most the spacing at the site. -/
theorem IsSupportBackgroundBase.mul_norm_complexAxialForm_le
    (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆)
    (hB : WilsonLoop.layerRows V (V₀.toLayer D) ∈ rowPolydiscC G (LBond D.toSeqDom) ρ) {t : ℝ}
    (ht : B₆ * ‖WilsonLoop.layerRows V (V₀.toLayer D)‖ ≤ t) {a : ℝ} {x : Site S.size}
    (ha : a ≤ vectorBlockSpacing D.toSeqDom (x.cast D.size_eq_N0)) (μ : Fin 4) :
    a * ‖D.complexAxialForm hG W V₀ U₀ ρ B₆ V μ x‖ ≤ t := by
  rw [← Form1.cast_apply_cast D.size_eq_N0 (D.complexAxialForm hG W V₀ U₀ ρ B₆ V)]
  exact (mul_norm_le_backgroundFieldNorm ha μ).trans
    ((h.backgroundFieldNorm_complexAxialForm_le hB).trans ht)

/-- `eq:background-bounds` for the covariant derivative of the background field at complex data,
with a bound `t` of `B₆ ‖B‖_∞` and `a` at most the spacing at the site. -/
theorem IsSupportBackgroundBase.sq_mul_norm_Dfw_complexAxialForm_le
    (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆)
    (hB : WilsonLoop.layerRows V (V₀.toLayer D) ∈ rowPolydiscC G (LBond D.toSeqDom) ρ) {t : ℝ}
    (ht : B₆ * ‖WilsonLoop.layerRows V (V₀.toLayer D)‖ ≤ t) {a : ℝ} (ha₀ : 0 ≤ a) {x : Site S.size}
    (ha : a ≤ vectorBlockSpacing D.toSeqDom (x.cast D.size_eq_N0)) (ν μ : Fin 4) :
    a ^ 2 * ‖Dfw ((S.spacing 0 : ℝ) : ℂ) U₀.toConfig ν (D.complexAxialForm hG W V₀ U₀ ρ B₆ V μ) x‖ ≤
      t := by
  have e : aC D.toSeqDom = ((S.spacing 0 : ℝ) : ℂ) := by rw [aC, D.a0_toSeqDom]
  rw [← Dfw_cast D.size_eq_N0, ← e]
  exact (sq_mul_norm_Dfw_le_backgroundFieldNorm ha₀ ha ν μ).trans
    ((h.backgroundFieldNorm_complexAxialForm_le hB).trans ht)

/-- The form `a₀𝓗` of the minimiser at complex data is at most `t` in the units of `T^{(n)}` on the
blocks of a bond of `T^{(n)}` in `Ω_n`. -/
theorem IsSupportBackgroundBase.normLeOnBlocks_complexAxialForm
    (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆)
    (hB : WilsonLoop.layerRows V (V₀.toLayer D) ∈ rowPolydiscC G (LBond D.toSeqDom) ρ) {t : ℝ}
    (ht : B₆ * ‖WilsonLoop.layerRows V (V₀.toLayer D)‖ ≤ t) {n : ℕ} (hn : n ≤ S.k)
    {b : Fin 4 × Site (S.cellNum n)} (hb : S.bondCells hn b ⊆ D.Ω n) :
    S.NormLeOnBlocks hn b
      (((S.spacing 0 : ℝ) : ℂ) • D.complexAxialForm hG W V₀ U₀ ρ B₆ V) t := fun ν x hx _ ↦ by
  have hsp : S.spacing n ≤ vectorBlockSpacing D.toSeqDom (x.cast D.size_eq_N0) :=
    D.spacing_le_vectorBlockSpacing hn (by simpa using hb hx)
  have := h.mul_norm_complexAxialForm_le hB ht hsp ν
  rwa [Pi.smul_apply, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg
    (S.spacing_pos 0).le, ← mul_assoc, ← S.spacing_eq_pow_mul]

/-- The background field at complex data has its values in `𝔤^c`. -/
theorem IsSupportBackgroundBase.complexAxialForm_mem_lieC
    (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆)
    (hB : WilsonLoop.layerRows V (V₀.toLayer D) ∈ rowPolydiscC G (LBond D.toSeqDom) ρ) (μ : Fin 4)
    (x : Site S.size) : D.complexAxialForm hG W V₀ U₀ ρ B₆ V μ x ∈ G.lieC := by
  have hpi := (h.isLandauFamilyOn_supportBackgroundField.complex _ hB).piF1_eq
  rw [← Form1.cast_apply_cast D.size_eq_N0 (D.complexAxialForm hG W V₀ U₀ ρ B₆ V),
    cast_complexAxialForm, ← hpi]
  exact QLieC.piF1_mem hG _ _ _ _

/-- **The minimiser at complex data is a gauge transform of the moved base** (Core,
`eq:gauged-move`): `𝒢(𝓗; U₀) = (e^{ia₀𝓗}U₀)^g`. -/
theorem complexAxialMinimiser_eq_gauge :
    D.complexAxialMinimiser hG W V₀ U₀ ρ B₆ V =
      (moveC U₀.toConfig (((S.spacing 0 : ℝ) : ℂ) • D.complexAxialForm hG W V₀ U₀ ρ B₆ V)).gauge
        (D.moveGauge (D.complexAxialForm hG W V₀ U₀ ρ B₆ V) U₀.toConfig) :=
  gaugedMove_eq_gauge _ _

/-- **A gauged move near its base** (Core, `lem:gauged-bound` and
`prop:relative-average-order`(vi)): there are numbers `c > 0` and `C ≥ 1`, depending on `G` and `L`
only, with the following property. Let the plaquettes of `U₀` in `W ∩ Ω_j` be at most
`α (a₀/a_j)²`, `α ≤ c`, for a set `W` with a collar, and let `A` be a form with values in `𝔤^c`
which is at most `t ≤ c` in the units of the layers. Then the gauge transformation `g` of the
gauged move `𝒢(A; U₀) = (e^{ia₀A}U₀)^g` has its values in the complexified group and within `C t` of
`1`, and at a bond of `T^{(n)}` whose blocks lie in `Ω_n` and in `W`, and where the average
`M^n(U₀)` has a norm of at most `1`, the average `M^n` of the gauged move is within `C t` of
`M^n(U₀)`. -/
theorem exists_gaugedMove_near_of_plaqDev_le [CompactSpace G.carrier] (hG : G.LieInput) (L : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT}
      {R : ℕ} [NeZero R] (D : DomainSeq S e he R), 2 * S.L ≤ R * S.L ^ e →
      ∀ (W : Finset (Site S.size)), D.HasCollar W → ∀ (U₀ : GField G S.size) (α : ℝ), 0 ≤ α →
      α ≤ c → (∀ j ≤ S.k, ∀ q ∈ plaquettesIn (W ∩ D.Ω j),
        (plaqDev U₀ q : ℝ) ≤ α * (S.spacing 0 / S.spacing j) ^ 2) →
      ∀ (A : Form1 N S.size) (t : ℝ), 0 ≤ t → t ≤ c → (∀ μ x, A μ x ∈ G.lieC) →
      (∀ μ x, vectorBlockSpacing D.toSeqDom (x.cast D.size_eq_N0) * ‖A μ x‖ ≤ t) →
      (∀ x, D.moveGauge A U₀.toConfig x ∈ G.complexified ∧
        ‖((D.moveGauge A U₀.toConfig x : GLN) : Mat) - 1‖ ≤ C * t) ∧
      ∀ (n : ℕ) (hn : n ≤ S.k) (b : Fin 4 × Site (S.cellNum n)), S.bondCells hn b ⊆ W →
        S.bondCells hn b ⊆ D.Ω n →
        ‖((S.complexAverage n hn U₀.toConfig b.1 b.2 : GLN) : Mat)‖ ≤ 1 →
        ‖((S.complexAverage n hn (D.gaugedMove A U₀.toConfig) b.1 b.2 : GLN) : Mat) -
          ((S.complexAverage n hn U₀.toConfig b.1 b.2 : GLN) : Mat)‖ ≤ C * t := by
  rcases Nat.eq_zero_or_pos (L / 2) with hL0 | hL0
  · refine ⟨1, 1, one_pos, le_rfl, fun {S} hS ↦ absurd S.three_le_L ?_⟩
    omega
  obtain ⟨c₁, C₁, hc₁, hC₁, hgauge⟩ := exists_norm_moveGauge_sub_one_le G L
  obtain ⟨c₀, hc₀, hchart⟩ := exists_moveGauge_chart_of_plaqDev_le G L
  obtain ⟨c₂, hc₂, K, hK, hexp⟩ := exists_isAverageExponent (N := N) G.isClosed_mats hL0
  have hL : (0 : ℝ) < (L : ℝ) ^ 2 := by
    have : 0 < L := by omega
    positivity
  set C := C₁ + 2 * K + 1 with hC
  have hC0 : 0 < C := by positivity
  refine ⟨min (min c₁ (min c₂ (min c₀ (c₂ / (L : ℝ) ^ 2)))) (1 / (4 * C)), 6 * C, by positivity,
    by linarith, ?_⟩
  intro S hS hmT e he R _ D hRM W hW U₀ α hα hαc hU A t ht htc hAC hAn
  subst hS
  simp only [le_min_iff] at hαc htc
  obtain ⟨⟨hα₁, -, hα₀, hα₂⟩, -⟩ := hαc
  obtain ⟨⟨ht₁, ht₂, ht₀, -⟩, ht₄⟩ := htc
  rw [le_div_iff₀ hL] at hα₂
  rw [le_div_iff₀ (by positivity)] at ht₄
  -- the bound in the units of a layer `j`, at the sites of `Ω_j`
  have hAj {j : ℕ} (hj : j ≤ S.k) {x : Site S.size} (hx : x ∈ D.Ω j) (μ : Fin 4) :
      S.spacing j * ‖A μ x‖ ≤ t :=
    (mul_le_mul_of_nonneg_right (D.spacing_le_vectorBlockSpacing hj (by simpa using hx))
      (norm_nonneg _)).trans (hAn μ x)
  have hg (x) := hgauge rfl D U₀ A α t hα hα₁ ht ht₁ (D.toDomSeq.sc x) (D.toDomSeq.sc_le x) _ x
    (CubeGrid.mem_sites.2 rfl) rfl
    (hW.plaqDev_le _ (hU _ (D.toDomSeq.sc_le x)) (CubeGrid.mem_sites.2 rfl) rfl) fun b hb ↦
      ⟨hAC _ _, hAj (D.toDomSeq.sc_le x) (D.isUnion_cells (D.toDomSeq.sc_le x) x
        (D.toDomSeq.mem_sc x) (mem_bondsIn.1 hb).1) _⟩
  have hgC := (hchart rfl D hRM W hW U₀ α hα hα₀ hU A fun μ x ↦ (hAn μ x).trans ht₀).2 hAC
  have hCt : C₁ * t ≤ C * t := by gcongr; linarith
  refine ⟨fun x ↦ ⟨hgC x, (hg x).trans (hCt.trans (by nlinarith))⟩, fun n hn b hbW hbΩ hav ↦ ?_⟩
  have hb : b ∈ S.bondsMeeting n hn (D.Ω n) :=
    Scales.mem_bondsMeeting.2 (.inl (hbΩ (S.centre_mem_bondCells_left hn b)))
  have hplaq := D.plaqLeOnBlocks_of_plaqDev_le hRM hα hU hn hb hbW
  have hE := hexp (S := S) (by have := S.L_eq_two_mul_blockRadius_add_one; omega) hmT (hn := hn)
    (U := U₀) (X := ((S.spacing 0 : ℝ) : ℂ) • A) (b := b) (t := t) (by positivity)
    (by linarith) ht₂ hplaq (fun c _ ↦ (G.lieCSubmodule hG).smul_mem _ (hAC _ _))
    fun ν x hx _ ↦ by
      rw [Pi.smul_apply, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg
        (S.spacing_pos 0).le, ← mul_assoc, ← S.spacing_eq_pow_mul]
      exact hAj hn (hbΩ hx) ν
  rw [gaugedMove_eq_gauge]
  refine (hE.norm_complexAverage_gauge_sub_le (δ := C * t) hav
    ((hg _).trans hCt)
    ((hg _).trans hCt) ?_ (by linarith)).trans_eq
      (mul_assoc _ _ _).symm
  nlinarith

/-- **A gauged move near its base** (Core, `lem:gauged-bound` and
`prop:relative-average-order`(vi)): there are numbers `c > 0` and `C ≥ 1`, depending on `G` and `L`
only, with the following property. Let `U₀ ∈ 𝔘_W(α)`, `α ≤ c`, and let `A` be a form with values in
`𝔤^c` which is at most `t ≤ c` in the units of the layers. Then the gauge transformation `g` of the
gauged move `𝒢(A; U₀) = (e^{ia₀A}U₀)^g` has its values in the complexified group and within `C t` of
`1`, and at a bond of `T^{(n)}` whose blocks lie in `Ω_n` and in `W`, and where the average
`M^n(U₀)` has a norm of at most `1`, the average `M^n` of the gauged move is within `C t` of
`M^n(U₀)`. -/
theorem exists_gaugedMove_near [CompactSpace G.carrier] (hG : G.LieInput) (L : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT}
      {R : ℕ} [NeZero R] (D : DomainSeq S e he R), 2 * S.L ≤ R * S.L ^ e →
      ∀ (W : Finset (Site S.size)), D.HasCollar W → ∀ (U₀ : GField G S.size) (α : ℝ), 0 ≤ α →
      α ≤ c → SupportField.restrict W U₀ ∈ regularFields D W hG α →
      ∀ (A : Form1 N S.size) (t : ℝ), 0 ≤ t → t ≤ c → (∀ μ x, A μ x ∈ G.lieC) →
      (∀ μ x, vectorBlockSpacing D.toSeqDom (x.cast D.size_eq_N0) * ‖A μ x‖ ≤ t) →
      (∀ x, D.moveGauge A U₀.toConfig x ∈ G.complexified ∧
        ‖((D.moveGauge A U₀.toConfig x : GLN) : Mat) - 1‖ ≤ C * t) ∧
      ∀ (n : ℕ) (hn : n ≤ S.k) (b : Fin 4 × Site (S.cellNum n)), S.bondCells hn b ⊆ W →
        S.bondCells hn b ⊆ D.Ω n →
        ‖((S.complexAverage n hn U₀.toConfig b.1 b.2 : GLN) : Mat)‖ ≤ 1 →
        ‖((S.complexAverage n hn (D.gaugedMove A U₀.toConfig) b.1 b.2 : GLN) : Mat) -
          ((S.complexAverage n hn U₀.toConfig b.1 b.2 : GLN) : Mat)‖ ≤ C * t := by
  obtain ⟨c, C, hc, hC, H⟩ := exists_gaugedMove_near_of_plaqDev_le hG L
  exact ⟨c, C, hc, hC, fun hS hmT _ _ _ _ D hRM W hW U₀ α hα hαc hU ↦
    H hS hmT D hRM W hW U₀ α hα hαc (restrict_mem_regularFields_iff U₀ |>.1 hU).1⟩

/-- **The minimiser at complex data near a base** (Core, the proof of `prop:box-pair`(ii); by
`eq:background-bounds`, `lem:gauged-bound` and `prop:relative-average-order`(vi)): there are numbers
`c > 0` and `C ≥ 1`, depending on `G` and `L` only, with the following property. Let `(V₀, U₀)` be a
base of the background field on `W` with the constant `B₆`, `U₀ ∈ 𝔘_W(α)`, `α ≤ c`, and let `V` be
data whose rows against `V₀` lie in the complex polydisc of the background field, and `t ≤ c` at
least `B₆` times their norm. Then the gauge transformation `g` of the minimiser `(e^{ia₀𝓗}U₀)^g` at
`V` has its values in the complexified group and within `C t` of `1`, and at a bond of `T^{(n)}`
whose blocks lie in `Ω_n` and in `W`, and where the average `M^n(U₀)` has a norm of at most `1`, the
average `M^n` of the minimiser is within `C t` of `M^n(U₀)`. -/
theorem exists_complexAxialMinimiser_near [CompactSpace G.carrier] (hG : G.LieInput) (L : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT}
      {R : ℕ} [NeZero R] (D : DomainSeq S e he R), 2 * S.L ≤ R * S.L ^ e →
      ∀ (W : Finset (Site S.size)), D.HasCollar W → ∀ (a₀v ρ B₆ : ℝ) (V₀ : Data G S)
      (U₀ : GField G S.size), D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆ → ∀ α : ℝ, 0 ≤ α →
      α ≤ c → SupportField.restrict W U₀ ∈ regularFields D W hG α →
      ∀ V : LBond D.toSeqDom → GLN,
      WilsonLoop.layerRows V (V₀.toLayer D) ∈ rowPolydiscC G (LBond D.toSeqDom) ρ →
      ∀ t : ℝ, B₆ * ‖WilsonLoop.layerRows V (V₀.toLayer D)‖ ≤ t → t ≤ c →
      (∀ x, D.moveGauge (D.complexAxialForm hG W V₀ U₀ ρ B₆ V) U₀.toConfig x ∈ G.complexified ∧
        ‖((D.moveGauge (D.complexAxialForm hG W V₀ U₀ ρ B₆ V) U₀.toConfig x : GLN) : Mat) - 1‖ ≤
          C * t) ∧
      ∀ (n : ℕ) (hn : n ≤ S.k) (b : Fin 4 × Site (S.cellNum n)), S.bondCells hn b ⊆ W →
        S.bondCells hn b ⊆ D.Ω n →
        ‖((S.complexAverage n hn U₀.toConfig b.1 b.2 : GLN) : Mat)‖ ≤ 1 →
        ‖((S.complexAverage n hn (D.complexAxialMinimiser hG W V₀ U₀ ρ B₆ V) b.1 b.2 : GLN) : Mat) -
          ((S.complexAverage n hn U₀.toConfig b.1 b.2 : GLN) : Mat)‖ ≤ C * t := by
  obtain ⟨c, C, hc, hC, hnear⟩ := exists_gaugedMove_near hG L
  refine ⟨c, C, hc, hC, ?_⟩
  intro S hS hmT e he R _ D hRM W hW a₀v ρ B₆ V₀ U₀ h α hα hαc hU V hV t htB htc
  exact hnear hS hmT D hRM W hW U₀ α hα hαc hU (D.complexAxialForm hG W V₀ U₀ ρ B₆ V) t
    ((backgroundFieldNorm_nonneg _ _).trans
      ((h.backgroundFieldNorm_complexAxialForm_le hV).trans htB)) htc
    (h.complexAxialForm_mem_lieC hV) fun μ x ↦ h.mul_norm_complexAxialForm_le hV htB le_rfl μ

end DomainSeq

end CoreLean.WilsonLoop
