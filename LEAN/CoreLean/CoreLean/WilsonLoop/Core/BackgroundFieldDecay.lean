module

public import CoreLean.WilsonLoop.Core.BackgroundField
public import CoreLean.WilsonLoop.Core.BackgroundFieldAnalytic
public import CoreLean.WilsonLoop.Core.BlockPoint
public import CoreLean.WilsonLoop.Core.LinearAverageOne
public import CoreLean.WilsonLoop.Core.PairSpaceUpstreamBridge
public import CoreLean.WilsonLoop.Core.SequenceSiteDistance
public import CoreLean.WilsonLoop.GaugeGroup.LieComplexification
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.MeanValueSum

/-!
# The decay of the background field away from the moved bonds — `thm:background-field`(iv)

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:background-field`(iv),
`eq:background-derivative`) bounds the derivative of the background field `𝓗(𝔟_B)` in a
direction `ΔB` carried by one bond `c'`: at a site `x` of the block of `y ∈ Γ_j`,
`a_j ‖∂𝓗(x)‖ + a_j² ‖∇_{U₀}∂𝓗(x)‖ ≤ B₆ e^{-δ₂ d(y, c'_-)} ‖ΔB‖`.  Its users read the field itself:
integrated along the segment from `0` to `B`, one bond at a time, the bound gives
`a_j ‖𝓗(x)‖ + a_j² ‖∇_{U₀}𝓗(x)‖ ≤ 2 B₆ Σ_{c'} e^{-δ₂ d(y, c'_-)} ‖B(c')‖`, the form of
`eq:comparison` (`prop:comparison`(ii)) and of `prop:action-fluctuation`.  This file proves it for
the background fields of upstream's sequences (`RetainedVariational.IsBackgroundFieldOn`), with the
sum written as upstream's moment `RetainedVariational.retainedComparisonMoment`, as in the
comparison (`RetainedVariational.IsSupportedComparisonOn.size_le`).

## Main statements

* `CoreLean.RetainedVariational.convex_rowPolydiscC`: the complex polydisc of the rows is convex.
* `CoreLean.RetainedVariational.norm_sub_le_moment_of_hasFDerivAt`: a map on the polydisc whose
  derivative in a direction carried by one bond `c'` is at most `C e^{-δ d(y, c'_-)} ‖ΔB‖` moves by
  at most `C` times the moment of `B` seen from `y`.
* `CoreLean.RetainedVariational.IsBackgroundFieldOn.size_le`: **the integrated bound of
  `thm:background-field`(iv)**, `a_j ‖𝓗(B)(x)‖ + a_j² ‖∇_{U₀}𝓗(B)(x)‖` is at most `2 B₆` times the
  moment of `B` seen from the centre of the block of `x`.

## Implementation notes

The two terms are integrated separately, each with the constant `B₆`, so that the constant of the
sum is `2 B₆`; the comparison has the same constant.  The third-order terms of
`eq:background-derivative` integrate in the same way; they are not stated, having no user yet.

## References

* Core, `thm:background-field`(iv), `eq:background-derivative`, `prop:comparison`(ii),
  `eq:comparison`, `prop:action-fluctuation`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SequenceIndex PairConcrete WalkLocal WalkFamilies Finset
open BlockFormDirichlet.LayerBump (initialFine)

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The complex polydisc of the rows is convex**: the rows with values in the complex subspace
`𝔤^c` form a subspace, and the ball of the supremum norm is convex. -/
theorem convex_rowPolydiscC (hG : G.LieInput) (ι : Type*) [Fintype ι] (r : ℝ) :
    Convex ℝ (rowPolydiscC G ι r) := by
  intro B hB B' hB' a b ha hb hab
  refine ⟨fun c ↦ ?_, ?_⟩
  · exact (G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).smul_of_tower_mem a (hB.1 c))
      ((G.lieCSubmodule hG).smul_of_tower_mem b (hB'.1 c))
  · have h := convex_closedBall (0 : ι → Mat) r (by simpa using hB.2) (by simpa using hB'.2) ha hb
      hab
    simpa using h

variable {S : SeqDom}

/-- **A map whose derivative decays away from the bond of the direction moves by the moment**
(Core, `thm:background-field`(iv) integrated): if `f` has the derivative `f' B` at the rows `B` of
the complex polydisc of the radius `r`, and in a direction `ΔB` with values in `𝔤^c` carried by
one bond `c'` it is at most `C e^{-δ d(y, c'_-)} ‖ΔB‖`, then for `B` in the polydisc
`‖f B - f 0‖ ≤ C Σ_{c'} e^{-δ d(y, c'_-)} ‖B(c')‖` (`retainedComparisonMoment`).  The mean value
inequality along the segment from `0` to `B`, one bond at a time
(`Convex.norm_image_sub_zero_le_sum_of_single`). -/
theorem norm_sub_le_moment_of_hasFDerivAt (hG : G.LieInput) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] {r : ℝ} {f : (LBond S → Mat) → F}
    {f' : (LBond S → Mat) → (LBond S → Mat) →L[ℂ] F}
    (hf : ∀ B ∈ rowPolydiscC G (LBond S) r, HasFDerivAt f (f' B) B) (y : Bp S) {C δ : ℝ}
    (hd : ∀ B ∈ rowPolydiscC G (LBond S) r, ∀ (c' : LBond S) (ΔB : LBond S → Mat),
      (∀ c, ΔB c ∈ G.lieC) → (∀ c, c ≠ c' → ΔB c = 0) →
        ‖f' B ΔB‖ ≤ C * Real.exp (-δ * S.dF y.val (initialFine S c')) * ‖ΔB‖)
    {B : LBond S → Mat} (hB : B ∈ rowPolydiscC G (LBond S) r) :
    ‖f B - f 0‖ ≤ C * retainedComparisonMoment S δ univ B y := by
  classical
  have h0 : (0 : LBond S → Mat) ∈ rowPolydiscC G (LBond S) r :=
    zero_mem_rowPolydiscC ((norm_nonneg B).trans hB.2)
  refine ((convex_rowPolydiscC hG _ r).norm_image_sub_zero_le_sum_of_single
    (C := fun c ↦ C * Real.exp (-δ * S.dF y.val (initialFine S c)) * ‖B c‖)
    (fun z hz ↦ (hf z hz).hasFDerivWithinAt) h0 hB fun z hz c ↦ ?_).trans_eq ?_
  · have hΔ : ∀ c', (Pi.single c (B c) : LBond S → Mat) c' ∈ G.lieC := fun c' ↦ by
      rcases eq_or_ne c' c with rfl | hc'
      · rw [Pi.single_eq_same]; exact hB.1 c'
      · rw [Pi.single_eq_of_ne hc']; exact (G.lieCSubmodule hG).zero_mem
    have h := hd z hz c (Pi.single c (B c)) hΔ fun c' hc' ↦ Pi.single_eq_of_ne hc' _
    rwa [Pi.norm_single] at h
  · rw [retainedComparisonMoment, mul_sum]
    exact sum_congr rfl fun c _ ↦ by ring

variable [NeZero N]

/-- The value at a site `x` of the `1`-forms, as a continuous linear map. -/
def formEval (x : Site (SequenceAverages.N0 S)) :
    Form1 N (SequenceAverages.N0 S) →L[ℂ] (Fin 4 → Mat) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun K i ↦ K i x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- The covariant gradient `∇_U K` at a site `x` of the `1`-forms
(`retainedBackgroundGradient`), as a continuous linear map. -/
def gradientEval (U : Config N (SequenceAverages.N0 S)) (x : Site (SequenceAverages.N0 S)) :
    Form1 N (SequenceAverages.N0 S) →L[ℂ] (Fin 4 × Fin 4 → Mat) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun K i ↦ retainedBackgroundGradient U K i x
      map_add' := fun K K' ↦ by
        funext i
        simp only [retainedBackgroundGradient, Pi.add_apply, CoreLean.Dfw, CoreLean.Ad_add,
          smul_sub, smul_add]
        abel
      map_smul' := fun c K ↦ by
        funext i
        simp only [retainedBackgroundGradient, Pi.smul_apply, CoreLean.Dfw, CoreLean.Ad_smul,
          RingHom.id_apply, smul_sub, smul_comm c] }

/-- **`thm:background-field`(iv), integrated** (Core, `eq:background-derivative` along the segment
from `0` to `B`, one bond at a time): for a background field `(φ, w)` on the complex polydisc of
the radius `r`, a row `B` in it and a fine site `x`,
`a_j ‖φ(B)(x)‖ + a_j² ‖∇_{U₀}φ(B)(x)‖ ≤ 2 B₆ Σ_{c'} e^{-δ₂ d(y, c'_-)} ‖B(c')‖`, `y` the centre
of the block of `x`, `j` its scale (`retainedComparisonMoment`, `blockPoint`). -/
theorem IsBackgroundFieldOn.size_le {hG : G.LieInput} {aV0 r ε' B₃ B₆ B₆' δ₂ βb : ℝ}
    {V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ} {U₀ : Config N (SequenceAverages.N0 S)}
    {φ : (LBond S → Mat) → Form1 N (SequenceAverages.N0 S)}
    {w : (LBond S → Mat) → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h : IsBackgroundFieldOn S hG aV0 V₀ U₀ r ε' B₃ B₆ B₆' δ₂ βb φ w) {B : LBond S → Mat}
    (hB : B ∈ rowPolydiscC G (LBond S) r) (x : Site (SequenceAverages.N0 S)) :
    sp S.L S.k (S.toDomSeq.sc x) * ‖fun i ↦ φ B i x‖ +
        sp S.L S.k (S.toDomSeq.sc x) ^ 2 * ‖fun i ↦ retainedBackgroundGradient U₀ (φ B) i x‖ ≤
      2 * B₆ * retainedComparisonMoment S δ₂ univ B (blockPoint x) := by
  set a := sp S.L S.k (S.toDomSeq.sc x)
  have ha : 0 ≤ a := (sp_pos S.Lpos _).le
  have hφ : ∀ B ∈ rowPolydiscC G (LBond S) r, HasFDerivAt φ (fderiv ℂ φ B) B := fun B hB ↦
    (h.analyticOnNhd B hB).differentiableAt.hasFDerivAt
  -- the derivative bounds of the two terms at the site `x`
  have hd := fun B hB c' ΔB hΔ hc' ↦
    ((h.derivativeBounds B hB c' ΔB hΔ hc' (blockPoint x)).1 x rfl).1
  simp only [blockPoint_coe, SmallFieldBlocks.sc_bc] at hd
  have hφ0 : φ 0 = 0 := h.map_zero
  have h₁ := norm_sub_le_moment_of_hasFDerivAt hG (f := fun B ↦ (a : ℂ) • formEval x (φ B))
    (fun B hB ↦ ((((a : ℂ) • formEval x).hasFDerivAt).comp B (hφ B hB)))
    (blockPoint x) (C := B₆) (δ := δ₂) (fun B hB c' ΔB hΔ hc' ↦ ?_) hB
  · have h₂ := norm_sub_le_moment_of_hasFDerivAt hG
      (f := fun B ↦ ((a : ℂ) ^ 2) • gradientEval U₀ x (φ B))
      (fun B hB ↦ ((((a : ℂ) ^ 2) • gradientEval U₀ x).hasFDerivAt).comp B (hφ B hB))
      (blockPoint x) (C := B₆) (δ := δ₂) (fun B hB c' ΔB hΔ hc' ↦ ?_) hB
    · simp only [hφ0, map_zero, smul_zero, sub_zero, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg ha, norm_pow] at h₁ h₂
      exact (add_le_add h₁ h₂).trans_eq (by ring)
    · have := hd B hB c' ΔB hΔ hc'
      simp only [ContinuousLinearMap.comp_apply, smul_apply, norm_smul,
        norm_pow, Complex.norm_real, Real.norm_of_nonneg ha]
      refine le_trans ?_ ((le_add_of_nonneg_left (by positivity)).trans this)
      rfl
  · have := hd B hB c' ΔB hΔ hc'
    simp only [ContinuousLinearMap.comp_apply, smul_apply, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg ha]
    refine le_trans ?_ ((le_add_of_nonneg_right (by positivity)).trans this)
    rfl

end CoreLean.RetainedVariational

/-! ### The bound on our sequences, for the moves of one layer -/

namespace CoreLean.WilsonLoop

open RetainedVariational Lattices SequenceIndex WalkLocal WalkFamilies Finset
  _root_.CoreLean.GaugeGroup
open BlockFormDirichlet.LayerBump (initialFine)

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace DomainSeq

variable (D : DomainSeq S e he R) (hG : G.LieInput)

/-- **Fields of `𝔤^c` on the lattices `T^{(j)}` as upstream's complex rows** on the bonds of the
layers of `D.toSeqDom` (the variables `B` of `thm:background-field` with values in `𝔤^c`): the row
at the bond `(μ, y)` of the layer `Γ_j` is `B_j(μ, y)`, as for the real rows (`lieRows`); a
complex linear map. -/
def lieRowsC :
    ((j : ℕ) → Fin 4 × Site (S.cellNum j) → G.lieCSubmodule hG) →ₗ[ℂ]
      (LBond D.toSeqDom → Mat) where
  toFun B c := (B c.scale (c.1.2.2, D.lbondSite c) : Mat)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **A field of `𝔤^c` on the layer `j` as upstream's complex rows**: the rows (`lieRowsC`) of the
field which is `B` on `T^{(j)}` and `0` on the other lattices; a continuous complex linear map. -/
def layerRowsC (j : ℕ) :
    (Fin 4 × Site (S.cellNum j) → G.lieCSubmodule hG) →L[ℂ] (LBond D.toSeqDom → Mat) :=
  LinearMap.toContinuousLinearMap
    (D.lieRowsC hG ∘ₗ LinearMap.single ℂ (fun i ↦ Fin 4 × Site (S.cellNum i) → G.lieCSubmodule hG)
      j)

variable {D hG}

@[simp]
theorem lieRowsC_apply (B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → G.lieCSubmodule hG)
    (c : LBond D.toSeqDom) :
    D.lieRowsC hG B c = (B c.scale (c.1.2.2, D.lbondSite c) : Mat) :=
  rfl

theorem layerRowsC_apply (j : ℕ) (B : Fin 4 × Site (S.cellNum j) → G.lieCSubmodule hG) :
    D.layerRowsC hG j B =
      D.lieRowsC hG (Pi.single (M := fun i ↦ Fin 4 × Site (S.cellNum i) → G.lieCSubmodule hG) j
        B) :=
  rfl

/-- The row of `B` at the bond `(μ, y)` of the layer `Γ_j` is `B_j(μ, y)`. -/
theorem lieRowsC_toLBond (B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → G.lieCSubmodule hG)
    {j : ℕ} (hj : j ≤ S.k) (b : Fin 4 × Site (S.cellNum j)) (hb : b ∈ D.layerBonds j hj) :
    D.lieRowsC hG B (D.toLBond hj b hb) = (B j b : Mat) := by
  rw [lieRowsC_apply, D.lbondSite_toLBond]
  rfl

/-- The rows of a move of the layer `j` at the bond `(μ, y)` of the layer `Γ_j` are `B(μ, y)`. -/
theorem layerRowsC_toLBond_self {j : ℕ} (hj : j ≤ S.k)
    (B : Fin 4 × Site (S.cellNum j) → G.lieCSubmodule hG) (b : Fin 4 × Site (S.cellNum j))
    (hb : b ∈ D.layerBonds j hj) : D.layerRowsC hG j B (D.toLBond hj b hb) = (B b : Mat) := by
  rw [layerRowsC_apply, lieRowsC_toLBond, Pi.single_eq_same]

/-- The rows of a move of the layer `j` vanish on the bonds of the other layers. -/
theorem layerRowsC_toLBond_of_ne {j i : ℕ} (hi : i ≤ S.k) (hij : i ≠ j)
    (B : Fin 4 × Site (S.cellNum j) → G.lieCSubmodule hG) (b : Fin 4 × Site (S.cellNum i))
    (hb : b ∈ D.layerBonds i hi) : D.layerRowsC hG j B (D.toLBond hi b hb) = 0 := by
  rw [layerRowsC_apply, lieRowsC_toLBond, Pi.single_eq_of_ne hij]
  rfl

/-- The rows of a field of `𝔤^c` lie in `𝔤^c`. -/
theorem lieRowsC_mem_lieC (B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → G.lieCSubmodule hG)
    (c : LBond D.toSeqDom) : D.lieRowsC hG B c ∈ G.lieC :=
  (B _ _).2

/-- **The rows of a move of one layer are bounded by the move**, in the supremum norms. -/
theorem norm_layerRowsC_le (j : ℕ) (B : Fin 4 × Site (S.cellNum j) → G.lieCSubmodule hG) :
    ‖D.layerRowsC hG j B‖ ≤ ‖B‖ := by
  have key : ∀ i (z : Fin 4 × Site (S.cellNum i)),
      ‖((Pi.single (M := fun i ↦ Fin 4 × Site (S.cellNum i) → G.lieCSubmodule hG) j B i z :
        G.lieCSubmodule hG) : Mat)‖ ≤ ‖B‖ := fun i z ↦ by
    rcases eq_or_ne i j with rfl | h
    · rw [Pi.single_eq_same]
      exact norm_le_pi_norm B z
    · rw [Pi.single_eq_of_ne h]
      simp
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg B)).2 fun c ↦ key _ _

/-- The rows of a move of one layer in the polydisc of the radius of the move. -/
theorem layerRowsC_mem_rowPolydiscC (j : ℕ) {B : Fin 4 × Site (S.cellNum j) → G.lieCSubmodule hG}
    {ρ : ℝ} (hB : ‖B‖ ≤ ρ) : D.layerRowsC hG j B ∈ rowPolydiscC G (LBond D.toSeqDom) ρ :=
  ⟨fun c ↦ D.lieRowsC_mem_lieC _ c, (D.norm_layerRowsC_le j B).trans hB⟩

/-- **The complex rows of a real move are its real rows** (`layerRows`, `𝔤 ⊆ 𝔤^c`). -/
theorem layerRowsC_toLieC (j : ℕ) (B : Fin 4 × Site (S.cellNum j) → LieSpace hG) :
    D.layerRowsC hG j (fun b ↦ LieSpace.toLieC hG (B b)) = D.layerRows hG j B := by
  have key : ∀ i (z : Fin 4 × Site (S.cellNum i)),
      ((Pi.single (M := fun i ↦ Fin 4 × Site (S.cellNum i) → G.lieCSubmodule hG) j
        (fun b ↦ LieSpace.toLieC hG (B b)) i z : G.lieCSubmodule hG) : Mat) =
        LieSpace.val (Pi.single (M := fun i ↦ Fin 4 × Site (S.cellNum i) → LieSpace hG) j B i z) :=
    fun i z ↦ by
      rcases eq_or_ne i j with rfl | h
      · rw [Pi.single_eq_same, Pi.single_eq_same, LieSpace.coe_toLieC]
      · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h]
        rfl
  funext c
  exact key _ _

/-- **The moment of the rows of a move of the layer `n`, seen from a fine site** (Core,
`eq:background-derivative`, `prop:action-fluctuation`): the moment
`Σ_{c'} e^{-δ d(y, c'_-)} ‖B(c')‖` of upstream's rows of `B` seen from the centre `y` of the block
of `x` is at most `Σ_b ‖B(b)‖ e^{-δ d(y, b_-)}` over the bonds `b = (μ, z)` of `T^{(n)}`, `b_-` the
centre of the cell of `z` and `d` the weighted distance of `D` (`DomainSeq.siteDist`).  The bonds of
`T^{(n)}` off the layer `Γ_n` are not rows, so the inequality is strict in general. -/
theorem retainedComparisonMoment_layerRowsC_le {n : ℕ} (hn : n ≤ S.k)
    (B : Fin 4 × Site (S.cellNum n) → G.lieCSubmodule hG) (δ : ℝ) (x : Site S.size) :
    retainedComparisonMoment D.toSeqDom δ univ (D.layerRowsC hG n B)
        (blockPoint (x.cast D.size_eq_N0)) ≤
      ∑ b : Fin 4 × Site (S.cellNum n), ‖B b‖ * Real.exp (-(δ *
        D.siteDist (SmallFieldBlocks.bc D.toDomSeq x) ((S.cells n hn).centre b.2))) := by
  classical
  set f : Fin 4 × Site (S.cellNum n) → ℝ := fun b ↦ ‖B b‖ *
    Real.exp (-(δ * D.siteDist (SmallFieldBlocks.bc D.toDomSeq x) ((S.cells n hn).centre b.2)))
  have hf : ∀ b, 0 ≤ f b := fun b ↦ by positivity
  -- the moment as a sum over the bonds of the layers of `D`
  rw [retainedComparisonMoment, ← (D.layerBondEquiv).sum_comp, Fintype.sum_sigma,
    Fintype.sum_eq_single (⟨n, Nat.lt_succ_of_le hn⟩ : Fin (S.k + 1)) fun j hj ↦ ?_]
  · -- the bonds of the layer `Γ_n`
    calc _ = ∑ b : D.layerBonds n hn, f b := sum_congr rfl fun b _ ↦ by
          obtain ⟨b, hb⟩ := b
          simp only [layerBondEquiv_apply, f]
          rw [layerRowsC_toLBond_self hn B b hb, mul_comm, neg_mul]
          congr 3
          rw [blockPoint_coe, D.bc_toSeqDom_cast, D.initialFine_eq_cast_levelEmbedding,
            lbondSite_toLBond]
          rfl
      _ = ∑ b ∈ D.layerBonds n hn, f b := sum_coe_sort _ f
      _ ≤ ∑ b, f b := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ ↦ hf b
  · -- the bonds of the other layers carry no row
    refine sum_eq_zero fun b _ ↦ ?_
    obtain ⟨b, hb⟩ := b
    have hjn : (j : ℕ) ≠ n := fun h ↦ hj (Fin.ext h)
    simp only [layerBondEquiv_apply]
    rw [layerRowsC_toLBond_of_ne _ hjn B b hb, norm_zero, mul_zero]

end DomainSeq

variable [NeZero N]

/-- **`thm:background-field`(iv), integrated, at the fine sites of our sequence** (Core,
`eq:background-derivative`): for a background field `(φ, w)` of upstream's sequence `D.toSeqDom` at
the base `U₀`, a row `B` in its complex polydisc, a form `H` of our fine lattice which is `φ(B)`,
and a fine site `x`, `a_j ‖H_μ(x)‖ + a_j² ‖(D_{U₀,ν}H_μ)(x)‖` is at most `2 B₆` times the moment of
`B` seen from the centre of the block of `x` (`IsBackgroundFieldOn.size_le`), `j` the scale of
`x` in `D` and `a_j` its spacing. -/
theorem IsBackgroundFieldOn.spacing_mul_norm_add_le (D : DomainSeq S e he R) {hG : G.LieInput}
    {aV0 r ε' B₃ B₆ B₆' δ₂ βb : ℝ} {V₀ : LBond D.toSeqDom → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {U₀ : Config N S.size}
    {φ : (LBond D.toSeqDom → Mat) → Form1 N (SequenceAverages.N0 D.toSeqDom)}
    {w : (LBond D.toSeqDom → Mat) → Site (SequenceAverages.N0 D.toSeqDom) →
      (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h : IsBackgroundFieldOn D.toSeqDom hG aV0 V₀ (U₀.cast D.size_eq_N0) r ε' B₃ B₆ B₆' δ₂ βb φ w)
    {B : LBond D.toSeqDom → Mat} (hB : B ∈ rowPolydiscC G (LBond D.toSeqDom) r)
    {H : Form1 N S.size} (hH : Form1.cast D.size_eq_N0 H = φ B) (μ ν : Fin 4) (x : Site S.size) :
    S.spacing (D.toDomSeq.sc x) * ‖H μ x‖ +
        S.spacing (D.toDomSeq.sc x) ^ 2 * ‖Dfw (S.spacing 0 : ℂ) U₀ ν (H μ) x‖ ≤
      2 * B₆ *
        retainedComparisonMoment D.toSeqDom δ₂ univ B (blockPoint (x.cast D.size_eq_N0)) := by
  have hsize := h.size_le hB (x.cast D.size_eq_N0)
  rw [D.sc_toSeqDom_cast, D.sp_toSeqDom] at hsize
  refine le_trans ?_ hsize
  have ha := S.spacing_pos (D.toDomSeq.sc x)
  have h₁ : ‖H μ x‖ ≤ ‖fun i ↦ φ B i (x.cast D.size_eq_N0)‖ := by
    rw [← hH]
    refine (le_of_eq ?_).trans (norm_le_pi_norm (fun i ↦ Form1.cast D.size_eq_N0 H i
      (x.cast D.size_eq_N0)) μ)
    rw [Form1.cast_apply_eq, Site.cast_cast_symm]
  have h₂ : ‖Dfw (S.spacing 0 : ℂ) U₀ ν (H μ) x‖ ≤
      ‖fun i ↦ retainedBackgroundGradient (U₀.cast D.size_eq_N0) (φ B) i
        (x.cast D.size_eq_N0)‖ := by
    rw [← hH]
    refine (le_of_eq ?_).trans (norm_le_pi_norm (fun i ↦ retainedBackgroundGradient
      (U₀.cast D.size_eq_N0) (Form1.cast D.size_eq_N0 H) i (x.cast D.size_eq_N0)) (ν, μ))
    rw [retainedBackgroundGradient, PairConcrete.aC, D.a0_toSeqDom, Dfw_cast]
  gcongr

end CoreLean.WilsonLoop
