module

public import CoreLean.WilsonLoop.Core.GaugeFixingThirdOrder
public import CoreLean.WilsonLoop.Core.RegularDataPerturbation
public import CoreLean.WilsonLoop.Core.StageAction
public import CoreLean.WilsonLoop.Core.SupportComparisonCritical
public import CoreLean.WilsonLoop.Core.SupportUnitForm
public import CoreLean.WilsonLoop.GaugeGroup.LieSpaceOpNorm

/-!
# The lower bound of a step on a support

Core (`BALABAN_CORE.tex`), the proof of `lem:stage-coercive`, (4)–(6): a sequence of domains with `𝒪 = Ω_{n+1}` as its last domain, a minimal configuration `F` of it on a support `W`, and a minimal
configuration `U'` of the old sequence (cut off above `n`) for the data `e^{iB'}M^n(F)`, `B' = CB − hD̃(CB)`, at the scale `n`.  Then `A(U') − A(F) + 𝐆 ≥ γ ∑_b |B(b)|²`, with `γ` which depends on `L` and `G` only.

* `norm_bilin_add_sub_le`: a bilinear form which is bounded by a multiple of the sum of squares, at a small change of its argument.
* `DomainSeq.exists_dataActionBracket_eq_bilin`: the bracket of `eq:data-expansion` is a quadratic form in the field on the layer.
-/

@[expose] public section

open Finset Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices GaugeGroup SequenceIndex SequenceAverages RetainedVariational WalkLocal PairConcrete ConcretePairing RetainedUnit RetainedGauge MultiscaleAverages WalkFamilies

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput}

/-! ### Quadratic forms bounded by the sum of squares -/

section Quadratic

variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem sum_norm_sq_add_le (x y : ι → F) : ∑ b, ‖(x + y) b‖ ^ 2 ≤ 2 * ∑ b, ‖x b‖ ^ 2 + 2 * ∑ b, ‖y b‖ ^ 2 := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun b _ ↦ ?_
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (x b) (y b)) 2
  rw [Pi.add_apply]
  linarith only [h, sq_nonneg (‖x b‖ - ‖y b‖)]

theorem sum_norm_sq_smul (c : ℝ) (x : ι → F) : ∑ b, ‖(c • x) b‖ ^ 2 = c ^ 2 * ∑ b, ‖x b‖ ^ 2 := by
  rw [mul_sum]
  exact sum_congr rfl fun b _ ↦ by rw [Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- **A bounded quadratic form at a small change of its argument**: for `∑|u|² ≤ Kt²∑|x|²`, `0 < t ≤ 1`, the change of the form is at most a multiple of `t ∑|x|²`. -/
theorem norm_bilin_add_sub_le (P : (ι → F) →ₗ[ℝ] (ι → F) →ₗ[ℝ] ℂ) (M : Submodule ℝ (ι → F)) {C K t : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (ht : 0 < t) (ht1 : t ≤ 1)
    (hP : ∀ x ∈ M, ‖P x x‖ ≤ C * ∑ b, ‖x b‖ ^ 2) {x u : ι → F} (hx : x ∈ M) (hu : u ∈ M) (hxu : ∑ b, ‖u b‖ ^ 2 ≤ K * t ^ 2 * ∑ b, ‖x b‖ ^ 2) :
    ‖P (x + u) (x + u) - P x x‖ ≤ C * (3 + 4 * K) * (t * ∑ b, ‖x b‖ ^ 2) := by
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt t := ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ Real.sqrt_pos.2 ht
  have hs2 : s ^ 2 = t := hs ▸ Real.sq_sqrt ht.le
  obtain ⟨p, hp⟩ : ∃ p, p = ∑ b, ‖x b‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = ∑ b, ‖u b‖ ^ 2 := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := hp ▸ sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1 : P (x + u) (x + u) - P x x = P (s • x + s⁻¹ • u) (s • x + s⁻¹ • u) - (s ^ 2 : ℝ) • P x x - (s⁻¹ ^ 2 : ℝ) • P u u + P u u := by
    have h : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Complex.real_smul]
    push_cast
    field_simp
    ring
  have h2 := hP _ (M.add_mem (M.smul_mem s hx) (M.smul_mem s⁻¹ hu))
  have h3 := sum_norm_sq_add_le (s • x) (s⁻¹ • u)
  rw [sum_norm_sq_smul, sum_norm_sq_smul, ← hp, ← hq, hs2, inv_pow, hs2] at h3
  rw [← hp, ← hq] at hxu
  have h4 := hP x hx
  have h5 := hP u hu
  rw [← hp] at h4 ⊢
  rw [← hq] at h5
  have h6 : t⁻¹ * q ≤ K * t * p := by
    rw [inv_mul_le_iff₀ ht]
    exact hxu.trans_eq (by ring)
  have h7 : q ≤ K * t * p := hxu.trans (by
    have : t ^ 2 ≤ t := by rw [sq]; exact mul_le_of_le_one_left ht.le ht1
    gcongr)
  rw [h1, hs2, inv_pow, hs2]
  have h8 := norm_add_le (P (s • x + s⁻¹ • u) (s • x + s⁻¹ • u) - (t : ℝ) • P x x - (t⁻¹ : ℝ) • P u u) (P u u)
  have h9 := norm_sub_le (P (s • x + s⁻¹ • u) (s • x + s⁻¹ • u) - (t : ℝ) • P x x) ((t⁻¹ : ℝ) • P u u)
  have h10 := norm_sub_le (P (s • x + s⁻¹ • u) (s • x + s⁻¹ • u)) ((t : ℝ) • P x x)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le)] at h9
  rw [norm_smul, Real.norm_of_nonneg ht.le] at h10
  have a1 : ‖P (s • x + s⁻¹ • u) (s • x + s⁻¹ • u)‖ ≤ C * (2 * (t * p) + 2 * (K * t * p)) := h2.trans (mul_le_mul_of_nonneg_left (h3.trans (by linarith only [h6])) hC)
  have a2 : t * ‖P x x‖ ≤ t * (C * p) := mul_le_mul_of_nonneg_left h4 ht.le
  have a3 : t⁻¹ * ‖P u u‖ ≤ C * (K * t * p) :=
    (mul_le_mul_of_nonneg_left h5 (inv_nonneg.2 ht.le)).trans ((by ring : t⁻¹ * (C * q) = C * (t⁻¹ * q)).le.trans (mul_le_mul_of_nonneg_left h6 hC))
  have a4 : ‖P u u‖ ≤ C * (K * t * p) := h5.trans (mul_le_mul_of_nonneg_left h7 hC)
  calc _ ≤ C * (2 * (t * p) + 2 * (K * t * p)) + t * (C * p) + C * (K * t * p) + C * (K * t * p) := by linarith only [h8, h9, h10, a1, a2, a3, a4]
    _ = _ := by ring

end Quadratic

/-- The bracket of `eq:data-expansion` as a bilinear form of the rows. -/
theorem exists_dataActionForm_eq_bilin [NeZero N] (T : SeqDom) (ΩD : Set (Tor (ellT T.L T.mT))) (U : Config N (SequenceAverages.N0 T)) (J : Form1 N (SequenceAverages.N0 T)) :
    ∃ P : (LBond T → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] (LBond T → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] ℂ, ∀ μ, dataActionForm hG ΩD U J μ = P μ μ :=
  ⟨(pairLB T N).compl₂ (retainedLayerInverseL hG ΩD U (dirichletG1 hG ΩD U J) - constraintMul T (retainedFunctionalData ΩD U J)), fun μ ↦ by
    rw [LinearMap.compl₂_apply, LinearMap.sub_apply, map_sub, dataActionForm]⟩

namespace DomainSeq

variable [NeZero N] {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R)

/-- **The bracket of `eq:data-expansion` is a quadratic form in the field on the layer.** -/
theorem exists_dataActionBracket_eq_bilin (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 D.toSeqDom)) (J : Form1 N (SequenceAverages.N0 D.toSeqDom)) (j : ℕ) :
    ∃ P : (Fin 4 × Site (S.cellNum j) → LieSpace hG) →ₗ[ℝ] (Fin 4 × Site (S.cellNum j) → LieSpace hG) →ₗ[ℝ] ℂ, ∀ δ, D.dataActionBracket hG ΩD U J j δ = P δ δ := by
  obtain ⟨P, hP⟩ := exists_dataActionForm_eq_bilin (hG := hG) D.toSeqDom ΩD U J
  exact ⟨(P.restrictScalars₁₂ ℝ ℝ).compl₁₂ (D.layerConstraint hG j).toLinearMap (D.layerConstraint hG j).toLinearMap, fun δ ↦ hP _⟩

end DomainSeq

/-! ### A form of the unit lattice as a field on the layer -/

/-- The values of a form of the unit lattice, read on a lattice with the same number of sites. -/
def latticeLayerField (hG : G.LieInput) {n' n : ℕ} (h : n' = n) : Form1 N n →ₗ[ℝ] (Fin 4 × Site n' → LieSpace hG) where
  toFun X b := LieSpace.proj hG (X b.1 (b.2.cast h))
  map_add' X Y := funext fun b ↦ map_add _ _ _
  map_smul' c X := funext fun b ↦ (LieSpace.proj hG).map_smul c (X b.1 (b.2.cast h))

theorem val_latticeLayerField {n' n : ℕ} (h : n' = n) {X : Form1 N n} (hX : ∀ σ w, X σ w ∈ G.lie) (b : Fin 4 × Site n') : LieSpace.val (latticeLayerField hG h X b) = X b.1 (b.2.cast h) :=
  congrArg LieSpace.val (LieSpace.proj_eq_mk (hX _ _))

theorem sum_latticeLayerField {n' n : ℕ} [NeZero n] [NeZero n'] (h : n' = n) {X : Form1 N n} (hX : ∀ σ w, X σ w ∈ G.lie) (f : Matrix (Fin N) (Fin N) ℂ → ℝ) :
    ∑ b, f (LieSpace.val (latticeLayerField hG h X b)) = ∑ b : Fin 4 × Site n, f (X b.1 b.2) := by
  subst h
  exact sum_congr rfl fun b _ ↦ by rw [val_latticeLayerField rfl hX]; rfl

/-! ### The lower bound from the expansion -/

section Step

variable [CompactSpace G.carrier] [NeZero N] {L m : ℕ} [NeZero (L * m)] [NeZero m] {r : ℝ} {Sc : CoordinateSets L m} {F V : Config N (L * m)}

omit [CompactSpace G.carrier] [NeZero N] in
/-- The sum of the squares of `hD̃(X)`. -/
theorem IsCoordinateSetting.sum_norm_unitH_unitD_sq_le (hS : IsCoordinateSetting G r Sc F V) (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) {X : Form1 N (L * m)} {t : ℝ} (hX : ‖X‖ ≤ t) (ht : t ≤ unitFixedRadius r L) :
    ∑ b : Fin 4 × Site (L * m), ‖unitH r L V Sc.coarse (unitD r L V X) b.1 b.2‖ ^ 2 ≤ (2 * (L : ℝ) ^ 3) ^ 2 * (unitConst r L ^ 2 * 8) * t ^ 2 * ∑ b : Fin 4 × Site (L * m), ‖X b.1 b.2‖ ^ 2 := by
  have hC := (unitConst_pos hr.pos hL.pos).le
  calc _ ≤ (2 * (L : ℝ) ^ 3) ^ 2 * ∑ c ∈ Sc.coarse, ‖unitD r L V X c.1 c.2‖ ^ 2 := hS.sum_norm_unitH_pow_le hr hL hm two_ne_zero _
    _ ≤ (2 * (L : ℝ) ^ 3) ^ 2 * ∑ c ∈ Sc.coarse, unitConst r L ^ 2 * t ^ 2 * blockNorm L c X ^ 2 := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun c hc ↦ ?_) (by positivity)
        obtain ⟨_, _, h⟩ := hS.near c hc
        have hb := (blockNorm_le_norm c X).trans hX
        have h0 : 0 ≤ blockNorm L c X := apply_nonneg _ _
        have h1 := WilsonLoop.norm_unitD_apply_le hr hL hm h (hb.trans ht)
        calc ‖unitD r L V X c.1 c.2‖ ^ 2 ≤ (unitConst r L * (t * blockNorm L c X)) ^ 2 := by
              refine pow_le_pow_left₀ (norm_nonneg _) (h1.trans (mul_le_mul_of_nonneg_left ?_ hC)) 2
              rw [sq]
              exact mul_le_mul_of_nonneg_right hb h0
          _ = _ := by ring
    _ ≤ (2 * (L : ℝ) ^ 3) ^ 2 * (unitConst r L ^ 2 * t ^ 2 * (8 * ∑ b : Fin 4 × Site (L * m), ‖X b.1 b.2‖ ^ 2)) := by
        rw [← mul_sum]
        gcongr
        exact sum_blockNorm_sq_le hL _ X
    _ = _ := by ring

/-- The factor of `∑|CB|²` in terms of `∑|B|²`. -/
def stepProjConst (r : ℝ) (L : ℕ) : ℝ := 2 + 2 * ((2 * (L : ℝ) ^ 3) ^ 2 * (8 / unitRadius r L ^ 2))

/-- The factor of `t²∑|CB|²` in the sum of the squares of `hD̃(CB)`. -/
def stepSquareConst (r : ℝ) (L : ℕ) : ℝ := (2 * (L : ℝ) ^ 3) ^ 2 * (unitConst r L ^ 2 * 8)

/-- The constant of the errors in the lower bound of a step. -/
def stepErrorConst (N : ℕ) (r : ℝ) (L : ℕ) (C : ℝ) : ℝ :=
  stepProjConst r L * N * (C * (2 * (L : ℝ) ^ 3 * (unitConst r L * 8) + 2 * (L : ℝ) ^ 3 * (8 / unitRadius r L ^ 2 * 8)) + C * N * (3 + 4 * (stepSquareConst r L * N)) + C * (2 + 2 * stepSquareConst r L) +
    gaugeThirdConst L (stepSquareConst r L))

/-- **`B' = CB − hD̃(CB)` as `CB` with a term of the second order**, with values in `𝔤`, carried by `𝖻'`, and the sums of its parts. -/
theorem IsRealCoordinateSetting.exists_linearisedForm_eq_add (hS : IsRealCoordinateSetting G r Sc F V) (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) {t : ℝ} (ht3 : t ≤ unitFixedRadius r L)
    (B : Sc.starBonds → LieSpace hG) (hB : ‖unitProj r L V Sc.coarse (lieForm hG Sc.starBonds B)‖ ≤ t) :
    ∃ X Y : Form1 N (L * m), X = unitProj r L V Sc.coarse (lieForm hG Sc.starBonds B) ∧ linearisedForm hG r L Sc V B = X + Y ∧ (∀ σ w, X σ w ∈ G.lie) ∧ (∀ σ w, Y σ w ∈ G.lie) ∧
      (∀ σ w, (σ, w) ∉ Sc.fine → X σ w = 0) ∧ (∀ σ w, (σ, w) ∉ Sc.fine → Y σ w = 0) ∧ ‖Y‖ ≤ t ∧
      ∑ b : Fin 4 × Site (L * m), ‖Y b.1 b.2‖ ^ 2 ≤ stepSquareConst r L * t ^ 2 * ∑ b : Fin 4 × Site (L * m), ‖X b.1 b.2‖ ^ 2 ∧
      ∑ b : Fin 4 × Site (L * m), ‖Y b.1 b.2‖ ≤ 2 * (L : ℝ) ^ 3 * (unitConst r L * 8) * ∑ b : Fin 4 × Site (L * m), ‖X b.1 b.2‖ ^ 2 := by
  have hS' := hS.toIsCoordinateSetting
  have hreal := hS.isRealUnitAverage hG hr hL hm
  obtain ⟨X, hX⟩ : ∃ X, X = unitProj r L V Sc.coarse (lieForm hG Sc.starBonds B) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = -unitH r L V Sc.coarse (unitD r L V X) := ⟨_, rfl⟩
  have hXY : linearisedForm hG r L Sc V B = X + Y := by rw [linearisedForm, unitLinearising_apply, ← hX, hY, sub_eq_add_neg]
  have hXl : ∀ σ w, X σ w ∈ G.lie := by
    rw [hX]
    exact hreal.unitProj_apply_mem_lie hG (lieForm_apply_mem B)
  have hXYl : ∀ σ w, (X + Y) σ w ∈ G.lie := by
    rw [← hXY]
    exact hS.linearisedForm_apply_mem_lie hr hL hm (hB.trans ht3)
  have hYl : ∀ σ w, Y σ w ∈ G.lie := fun σ w ↦ by
    have h : Y σ w = (X + Y) σ w - X σ w := by simp
    rw [h]
    exact (GaugeGroup.lieSubmodule hG).sub_mem (hXYl σ w) (hXl σ w)
  have hX0 : ∀ σ w, (σ, w) ∉ Sc.fine → X σ w = 0 := fun σ w h ↦ by
    rw [hX]
    exact unitProj_lieForm_apply_of_notMem_fine subset_rfl B h
  have hY0 : ∀ σ w, (σ, w) ∉ Sc.fine → Y σ w = 0 := fun σ w h ↦ by
    have h2 : (X + Y) σ w = 0 := by
      rw [← hXY]
      exact linearisedForm_apply_of_notMem_fine V B h
    rwa [Pi.add_apply, Pi.add_apply, hX0 σ w h, zero_add] at h2
  rw [← hX] at hB
  have hYs : ∑ b : Fin 4 × Site (L * m), ‖Y b.1 b.2‖ ^ 2 ≤ stepSquareConst r L * t ^ 2 * ∑ b : Fin 4 × Site (L * m), ‖X b.1 b.2‖ ^ 2 := by
    rw [hY]
    simpa only [Pi.neg_apply, norm_neg, stepSquareConst] using hS'.sum_norm_unitH_unitD_sq_le hr hL hm hB ht3
  have hY1 : ∑ b : Fin 4 × Site (L * m), ‖Y b.1 b.2‖ ≤ 2 * (L : ℝ) ^ 3 * (unitConst r L * 8) * ∑ b : Fin 4 × Site (L * m), ‖X b.1 b.2‖ ^ 2 := by
    rw [hY]
    simpa only [Pi.neg_apply, norm_neg] using hS'.sum_norm_unitH_unitD_le hr hL hm (hB.trans ht3)
  have hYn : ‖Y‖ ≤ t := by
    have h := hS'.norm_unitLinearising_sub_le_div_six hr hL hm (hB.trans ht3)
    rw [unitLinearising_apply, sub_sub_cancel_left, ← hY] at h
    linarith only [h, hB, norm_nonneg X]
  exact ⟨X, Y, hX, hXY, hXl, hYl, hX0, hY0, hYn, hYs, hY1⟩

omit [CompactSpace G.carrier] [NeZero N] in
/-- `∑|CB|²` in terms of the norm of `𝔤`. -/
theorem IsCoordinateSetting.sum_norm_unitProj_lieForm_sq_le (hS : IsCoordinateSetting G r Sc F V) (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) (B : Sc.starBonds → LieSpace hG) :
    ∑ b : Fin 4 × Site (L * m), ‖unitProj r L V Sc.coarse (lieForm hG Sc.starBonds B) b.1 b.2‖ ^ 2 ≤ stepProjConst r L * N * ∑ b, ‖B b‖ ^ 2 := by
  have h2 : ∑ b : Fin 4 × Site (L * m), ‖lieForm hG Sc.starBonds B b.1 b.2‖ ^ 2 ≤ N * ∑ b, ‖B b‖ ^ 2 := by
    calc _ = ∑ b ∈ Sc.starBonds, ‖lieForm hG Sc.starBonds B b.1 b.2‖ ^ 2 := by
          refine (sum_subset (subset_univ _) fun b _ hb ↦ ?_).symm
          rw [lieForm_apply_of_notMem B hb, norm_zero, zero_pow two_ne_zero]
      _ = ∑ b : Sc.starBonds, ‖LieSpace.val (B b)‖ ^ 2 := by
          rw [← sum_coe_sort]
          exact sum_congr rfl fun b _ ↦ by rw [lieForm_apply_of_mem B b.2]
      _ ≤ ∑ b, N * ‖B b‖ ^ 2 := sum_le_sum fun b _ ↦ by
          calc ‖LieSpace.val (B b)‖ ^ 2 ≤ (Real.sqrt N * ‖B b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (LieSpace.norm_val_le _) 2
            _ = N * ‖B b‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      _ = _ := (mul_sum _ _ _).symm
  calc _ ≤ stepProjConst r L * ∑ b : Fin 4 × Site (L * m), ‖lieForm hG Sc.starBonds B b.1 b.2‖ ^ 2 := hS.sum_norm_unitProj_sq_le hr hL hm _
    _ ≤ stepProjConst r L * (N * ∑ b, ‖B b‖ ^ 2) := mul_le_mul_of_nonneg_left h2 (by unfold stepProjConst; positivity)
    _ = _ := by ring

/-- **The lower bound of a step from the expansion of the action** (Core, the proof of `lem:stage-coercive`, (4)–(6)): let `ℓ` and `P` be the linear part and the second derivative of the least action in the field on the
layer, `X = CB`, and `B' = X − hD̃(X)`.  If `ℓ` vanishes at `X` and the form of the unit lattice is at least `γ₀∑|B|²`, then the expansion at `B'` with the gauge fixing at `e^{iB'}V` is at least
`(γ₀/2 − C(t + ε)) ∑|B|²`. -/
theorem IsRealCoordinateSetting.step_lower_bound (hS : IsRealCoordinateSetting G r Sc F V) (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) {ys : Finset (Site m)} (hV : ∀ y ∈ ys, IsNearOneOnBlock L V y)
    (h1 : ∀ y ∈ ys, ∀ x ∈ blockPtsNonCentre L, unitTransport L V y x = 1) {n' : ℕ} [NeZero n'] (hn : n' = L * m) {ℓ : (Fin 4 × Site n' → LieSpace hG) →ₗ[ℝ] ℝ}
    {P : (Fin 4 × Site n' → LieSpace hG) →ₗ[ℝ] (Fin 4 × Site n' → LieSpace hG) →ₗ[ℝ] ℂ} {M : Submodule ℝ (Fin 4 × Site n' → LieSpace hG)} {C ε γ₀ t : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε) (ht : 0 < t) (ht1 : t ≤ 1)
    (ht2 : t ≤ blockTransportRadius L / 1024) (ht3 : t ≤ unitFixedRadius r L) (hℓ : ∀ δ, |ℓ δ| ≤ C * ε * ∑ b, ‖LieSpace.val (δ b)‖) (hP : ∀ δ ∈ M, ‖P δ δ‖ ≤ C * ∑ b, ‖LieSpace.val (δ b)‖ ^ 2)
    (hM : ∀ X : Form1 N (L * m), (∀ σ w, X σ w ∈ G.lie) → (∀ σ w, (σ, w) ∉ Sc.fine → X σ w = 0) → latticeLayerField hG hn X ∈ M) {B : Sc.starBonds → LieSpace hG}
    (hB : ‖unitProj r L V Sc.coarse (lieForm hG Sc.starBonds B)‖ ≤ t) (h0 : ℓ (latticeLayerField hG hn (unitProj r L V Sc.coarse (lieForm hG Sc.starBonds B))) = 0)
    (hlow : γ₀ * ∑ b, ‖B b‖ ^ 2 ≤ (P (latticeLayerField hG hn (unitProj r L V Sc.coarse (lieForm hG Sc.starBonds B))) (latticeLayerField hG hn (unitProj r L V Sc.coarse (lieForm hG Sc.starBonds B)))).re -
      2 * ℓ (latticeLayerField hG hn (unitH r L V Sc.coarse (unitC2 r L V (unitProj r L V Sc.coarse (lieForm hG Sc.starBonds B))))) +
      (unitGaugeForm L V ys (unitProj r L V Sc.coarse (lieForm hG Sc.starBonds B)) (unitProj r L V Sc.coarse (lieForm hG Sc.starBonds B))).re) :
    (γ₀ / 2 - stepErrorConst N r L C * (t + ε)) * ∑ b, ‖B b‖ ^ 2 ≤ ℓ (latticeLayerField hG hn (linearisedForm hG r L Sc V B)) +
      1 / 2 * (P (latticeLayerField hG hn (linearisedForm hG r L Sc V B)) (latticeLayerField hG hn (linearisedForm hG r L Sc V B))).re -
      C * t * ∑ b, ‖LieSpace.val (latticeLayerField hG hn (linearisedForm hG r L Sc V B) b)‖ ^ 2 + (unitGaugeFixing L V ys (linearisedForm hG r L Sc V B)).re := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le (n := N)
  have hS' := hS.toIsCoordinateSetting
  have hC0 := (unitConst_pos hr.pos hL.pos).le
  have hr0 := unitRadius_pos hr.pos hL.pos
  -- `B' = X + Y` with `X = CB` and `Y = −hD̃(X)`
  obtain ⟨X, Y, hX, hXY, hXl, hYl, hX0, hY0, hYn, hYs, hY1⟩ := hS.exists_linearisedForm_eq_add hr hL hm ht3 B hB
  have hpB := hX ▸ hS'.sum_norm_unitProj_lieForm_sq_le hr hL hm B
  have hXYl : ∀ σ w, (X + Y) σ w ∈ G.lie := fun σ w ↦ (GaugeGroup.lieSubmodule hG).add_mem (hXl σ w) (hYl σ w)
  rw [← hX] at hB h0 hlow
  -- the sums
  obtain ⟨p, hp⟩ : ∃ p, p = ∑ b : Fin 4 × Site (L * m), ‖X b.1 b.2‖ ^ 2 := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := hp ▸ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hK0 : 0 ≤ stepSquareConst r L := by unfold stepSquareConst; positivity
  rw [← hp] at hYs hY1 hpB
  -- the linear part
  have e1 : |ℓ (latticeLayerField hG hn Y)| ≤ C * ε * (2 * (L : ℝ) ^ 3 * (unitConst r L * 8) * p) :=
    (hℓ _).trans (mul_le_mul_of_nonneg_left ((sum_latticeLayerField hn hYl fun X ↦ ‖X‖).le.trans hY1) (by positivity))
  have e2 : |ℓ (latticeLayerField hG hn (unitH r L V Sc.coarse (unitC2 r L V X)))| ≤ C * ε * (2 * (L : ℝ) ^ 3 * (8 / unitRadius r L ^ 2 * 8) * p) :=
    (hℓ _).trans (mul_le_mul_of_nonneg_left ((sum_latticeLayerField hn (hS.unitH_unitC2_mem_lie hG hr hL hm hXl) fun X ↦ ‖X‖).le.trans (hp ▸ hS'.sum_norm_unitH_unitC2_le hr hL hm X)) (by positivity))
  -- the second derivative
  have hsqX := sum_latticeLayerField (hG := hG) hn hXl fun X ↦ ‖X‖ ^ 2
  have hsqY := sum_latticeLayerField (hG := hG) hn hYl fun X ↦ ‖X‖ ^ 2
  have hle : ∀ x : Fin 4 × Site n' → LieSpace hG, ∑ b, ‖LieSpace.val (x b)‖ ^ 2 ≤ N * ∑ b, ‖x b‖ ^ 2 := fun x ↦ by
    rw [mul_sum]
    refine sum_le_sum fun b _ ↦ ?_
    calc ‖LieSpace.val (x b)‖ ^ 2 ≤ (Real.sqrt N * ‖x b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (LieSpace.norm_val_le _) 2
      _ = N * ‖x b‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  have hge : ∀ x : Fin 4 × Site n' → LieSpace hG, ∑ b, ‖x b‖ ^ 2 ≤ ∑ b, ‖LieSpace.val (x b)‖ ^ 2 := fun x ↦
    sum_le_sum fun b _ ↦ pow_le_pow_left₀ (norm_nonneg _) (LieSpace.norm_le_norm_val _) 2
  have e3 := norm_bilin_add_sub_le P M (C := C * N) (K := stepSquareConst r L * N) (by positivity) (by positivity) ht ht1
    (fun x hx ↦ (hP x hx).trans ((mul_le_mul_of_nonneg_left (hle x) hC).trans_eq (by ring))) (hM X hXl hX0) (hM Y hYl hY0)
    ((hge _).trans (hsqY.le.trans (hYs.trans (by
      rw [hp, ← hsqX]
      calc _ ≤ stepSquareConst r L * t ^ 2 * (N * ∑ b, ‖latticeLayerField hG hn X b‖ ^ 2) := mul_le_mul_of_nonneg_left (hle _) (by positivity)
        _ = _ := by ring))))
  have e4 : ‖P (latticeLayerField hG hn (X + Y)) (latticeLayerField hG hn (X + Y)) - P (latticeLayerField hG hn X) (latticeLayerField hG hn X)‖ ≤ C * N * (3 + 4 * (stepSquareConst r L * N)) * (t * p) := by
    rw [map_add]
    exact e3.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((hge _).trans (hsqX.trans hp.symm).le) ht.le) (by positivity))
  -- the third order of the action
  have e5 : ∑ b, ‖LieSpace.val (latticeLayerField hG hn (X + Y) b)‖ ^ 2 ≤ (2 + 2 * stepSquareConst r L) * p := by
    rw [sum_latticeLayerField hn hXYl fun X ↦ ‖X‖ ^ 2]
    have h2 : ∑ b : Fin 4 × Site (L * m), ‖(X + Y) b.1 b.2‖ ^ 2 ≤ 2 * p + 2 * ∑ b : Fin 4 × Site (L * m), ‖Y b.1 b.2‖ ^ 2 :=
      hp ▸ sum_norm_sq_add_le (fun b : Fin 4 × Site (L * m) ↦ X b.1 b.2) fun b ↦ Y b.1 b.2
    have h3 : stepSquareConst r L * t ^ 2 * p ≤ stepSquareConst r L * 1 * p := by gcongr; exact pow_le_one₀ ht.le ht1
    linarith only [h2, h3, hYs]
  -- the gauge fixing
  have e6 := norm_unitGaugeFixing_add_sub_le hL hm hV h1 hK0 ht2 hB hYn (hp ▸ hYs)
  rw [← hp] at e6
  have e7 : 1 / 2 * (unitGaugeForm L V ys X X).re - gaugeThirdConst L (stepSquareConst r L) * (t * p) ≤ (unitGaugeFixing L V ys (X + Y)).re := by
    have h2 := (Complex.abs_re_le_norm _).trans e6
    have h3 : (unitGaugeFixing L V ys (X + Y) - 1 / 2 * unitGaugeForm L V ys X X).re = (unitGaugeFixing L V ys (X + Y)).re - 1 / 2 * (unitGaugeForm L V ys X X).re := by
      rw [Complex.sub_re, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
    rw [h3] at h2
    linarith only [(abs_le.1 h2).1]
  have e8 : (P (latticeLayerField hG hn X) (latticeLayerField hG hn X)).re - C * N * (3 + 4 * (stepSquareConst r L * N)) * (t * p) ≤ (P (latticeLayerField hG hn (X + Y)) (latticeLayerField hG hn (X + Y))).re := by
    have h2 := (Complex.abs_re_le_norm _).trans e4
    rw [Complex.sub_re] at h2
    linarith only [(abs_le.1 h2).1]
  rw [hXY]
  have e9 : ℓ (latticeLayerField hG hn (X + Y)) = ℓ (latticeLayerField hG hn Y) := by rw [map_add, map_add, h0, zero_add]
  rw [e9]
  have hg := gaugeThirdConst_nonneg L hK0
  obtain ⟨c₁, hc₁⟩ : ∃ c, c = 2 * (L : ℝ) ^ 3 * (unitConst r L * 8) := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c, c = 2 * (L : ℝ) ^ 3 * (8 / unitRadius r L ^ 2 * 8) := ⟨_, rfl⟩
  have hc₁0 : 0 ≤ c₁ := hc₁ ▸ by positivity
  have hc₂0 : 0 ≤ c₂ := hc₂ ▸ by positivity
  rw [← hc₁] at e1
  rw [← hc₂] at e2
  obtain ⟨c₃, hc₃⟩ : ∃ c, c = C * N * (3 + 4 * (stepSquareConst r L * N)) := ⟨_, rfl⟩
  have hc₃0 : 0 ≤ c₃ := hc₃ ▸ by positivity
  rw [← hc₃] at e8
  have e10 : C * t * ∑ b, ‖LieSpace.val (latticeLayerField hG hn (X + Y) b)‖ ^ 2 ≤ C * t * ((2 + 2 * stepSquareConst r L) * p) := mul_le_mul_of_nonneg_left e5 (by positivity)
  have e11 : (C * (c₁ + c₂) + c₃ + C * (2 + 2 * stepSquareConst r L) + gaugeThirdConst L (stepSquareConst r L)) * (t + ε) * p ≤ stepErrorConst N r L C * (t + ε) * ∑ b, ‖B b‖ ^ 2 := by
    calc _ ≤ (C * (c₁ + c₂) + c₃ + C * (2 + 2 * stepSquareConst r L) + gaugeThirdConst L (stepSquareConst r L)) * (t + ε) * (stepProjConst r L * N * ∑ b, ‖B b‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hpB (by positivity)
      _ = _ := by rw [stepErrorConst, ← hc₁, ← hc₂, ← hc₃]; ring
  have e12 : C * ε * (c₁ * p) + C * ε * (c₂ * p) + c₃ * (t * p) + C * t * ((2 + 2 * stepSquareConst r L) * p) + gaugeThirdConst L (stepSquareConst r L) * (t * p) ≤
      (C * (c₁ + c₂) + c₃ + C * (2 + 2 * stepSquareConst r L) + gaugeThirdConst L (stepSquareConst r L)) * (t + ε) * p := by
    have h2 : 0 ≤ C * (c₁ + c₂) * t * p + (c₃ + C * (2 + 2 * stepSquareConst r L) + gaugeThirdConst L (stepSquareConst r L)) * ε * p := by positivity
    linarith only [h2]
  have e13 : 0 ≤ c₃ * (t * p) := by positivity
  linarith only [hlow, (abs_le.1 e1).1, (abs_le.1 e2).1, e7, e8, e10, e11, e12, e13]

/-- A linear term which is at least a quadratic one near `0` vanishes. -/
theorem eq_zero_of_forall_mul_add_nonneg {a c : ℝ} (h : ∀ τ : ℝ, |τ| ≤ 1 → 0 ≤ τ * a + c * τ ^ 2) : a = 0 := by
  by_contra ha
  obtain ⟨M, hM⟩ : ∃ M, M = |a| + |c| + 1 := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  have ha0 : 0 < a ^ 2 := by positivity
  have h1 := h (-a / M) (by
    rw [abs_div, abs_neg, abs_of_pos hM0, div_le_one hM0, hM]
    linarith only [abs_nonneg c])
  have h2 : -a / M * a + c * (-a / M) ^ 2 = a ^ 2 / M ^ 2 * (c - M) := by
    field_simp
    ring
  have h3 : c - M < 0 := by rw [hM]; linarith only [le_abs_self c, abs_nonneg a]
  rw [h2] at h1
  exact absurd h1 (not_le.2 (mul_neg_of_pos_of_neg (by positivity) h3))

/-- **The linear part vanishes at `CB`** (Core, the proof of `lem:stage-coercive`, (4)(i)): the action has a minimum at `τ = 0` along `τ ↦ Ψ(τB)`, whose linear part is `CB`. -/
theorem IsRealCoordinateSetting.linear_part_eq_zero (hS : IsRealCoordinateSetting G r Sc F V) (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) {n' : ℕ} [NeZero n'] (hn : n' = L * m)
    {ℓ : (Fin 4 × Site n' → LieSpace hG) →ₗ[ℝ] ℝ} {C c t : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c) (ht0 : 0 ≤ t) (ht3 : t ≤ unitFixedRadius r L) (hℓ : ∀ δ, |ℓ δ| ≤ C * ∑ b, ‖LieSpace.val (δ b)‖) {B : Sc.starBonds → LieSpace hG}
    (hB : ‖unitProj r L V Sc.coarse (lieForm hG Sc.starBonds B)‖ ≤ t)
    (h : ∀ τ : ℝ, |τ| ≤ 1 → 0 ≤ ℓ (latticeLayerField hG hn (linearisedForm hG r L Sc V (τ • B))) + c * ∑ b, ‖LieSpace.val (latticeLayerField hG hn (linearisedForm hG r L Sc V (τ • B)) b)‖ ^ 2) :
    ℓ (latticeLayerField hG hn (unitProj r L V Sc.coarse (lieForm hG Sc.starBonds B))) = 0 := by
  have hC0 := (unitConst_pos hr.pos hL.pos).le
  obtain ⟨X₀, hX₀⟩ : ∃ X, X = unitProj r L V Sc.coarse (lieForm hG Sc.starBonds B) := ⟨_, rfl⟩
  rw [← hX₀] at hB ⊢
  obtain ⟨p, hp⟩ : ∃ p, p = ∑ b : Fin 4 × Site (L * m), ‖X₀ b.1 b.2‖ ^ 2 := ⟨_, rfl⟩
  have hK0 : 0 ≤ stepSquareConst r L := by unfold stepSquareConst; positivity
  have hp0 : 0 ≤ p := hp ▸ sum_nonneg fun _ _ ↦ sq_nonneg _
  refine eq_zero_of_forall_mul_add_nonneg (c := C * (2 * (L : ℝ) ^ 3 * (unitConst r L * 8) * p) + c * (2 * p + 2 * (stepSquareConst r L * t ^ 2 * p))) fun τ hτ ↦ ?_
  have hXτ : unitProj r L V Sc.coarse (lieForm hG Sc.starBonds (τ • B)) = (τ : ℂ) • X₀ := by
    rw [map_smul, ← Complex.coe_smul, map_smul, hX₀]
  have hτn : ‖(τ : ℂ) • X₀‖ ≤ t := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hτ).trans hB
  obtain ⟨X, Y, hX, hXY, hXl, hYl, -, -, -, hYs, hY1⟩ := hS.exists_linearisedForm_eq_add hr hL hm ht3 (τ • B) (by rw [hXτ]; exact hτn)
  have hXs : ∑ b : Fin 4 × Site (L * m), ‖X b.1 b.2‖ ^ 2 = τ ^ 2 * p := by
    rw [hX, hXτ, hp, mul_sum]
    exact sum_congr rfl fun b _ ↦ by rw [Pi.smul_apply, Pi.smul_apply, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hXs] at hYs hY1
  have h1 := h τ hτ
  have hXYl : ∀ σ w, (X + Y) σ w ∈ G.lie := fun σ w ↦ (GaugeGroup.lieSubmodule hG).add_mem (hXl σ w) (hYl σ w)
  rw [hXY, sum_latticeLayerField hn hXYl fun X ↦ ‖X‖ ^ 2, map_add, map_add] at h1
  have h2 : ∑ b : Fin 4 × Site (L * m), ‖(X + Y) b.1 b.2‖ ^ 2 ≤ 2 * (τ ^ 2 * p) + 2 * ∑ b : Fin 4 × Site (L * m), ‖Y b.1 b.2‖ ^ 2 :=
    hXs ▸ sum_norm_sq_add_le (fun b : Fin 4 × Site (L * m) ↦ X b.1 b.2) fun b ↦ Y b.1 b.2
  have h3 : ℓ (latticeLayerField hG hn X) = τ * ℓ (latticeLayerField hG hn X₀) := by
    rw [hX, hXτ, Complex.coe_smul, map_smul, map_smul, smul_eq_mul]
  have h4 : ℓ (latticeLayerField hG hn Y) ≤ C * (2 * (L : ℝ) ^ 3 * (unitConst r L * 8) * (τ ^ 2 * p)) :=
    (le_abs_self _).trans ((hℓ _).trans (mul_le_mul_of_nonneg_left ((sum_latticeLayerField hn hYl fun X ↦ ‖X‖).le.trans hY1) hC))
  have h5 := mul_le_mul_of_nonneg_left (h2.trans (add_le_add_right (mul_le_mul_of_nonneg_left hYs zero_le_two) _)) hc
  rw [h3] at h1
  linarith only [h1, h4, h5]

end Step

end CoreLean.WilsonLoop

end
