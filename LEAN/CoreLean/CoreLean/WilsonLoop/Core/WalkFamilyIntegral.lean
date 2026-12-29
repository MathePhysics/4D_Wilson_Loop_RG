module

public import CoreLean.WilsonLoop.Core.WalkParametersHolomorphy
public import CoreLean.WilsonLoop.Core.WalkPairFunction
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.ParametricIntegral
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Integral.Bochner.Bounds
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Multiples and integrals of families of walk terms — `lem:square-root-walks`

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proof of `lem:square-root-walks`: the walk
terms of `Γ^{-1/2} = π^{-1}∫_0^∞ x^{-1/2}(x + Γ)^{-1} dx` are the integrals
`𝒦_λ = π^{-1}∫ x^{-1/2}ℛ_λ(x) dx` of the terms of families `(ℛ_λ(x))_λ` of the resolvents, whose
index sets do not depend on `x` and whose terms are continuous in `x`, with the walk of `λ` and the
numbers `b_λ = π^{-1}∫ x^{-1/2}b̄_λ(x) dx`.  "Integrating (W1) over `x` gives (W1) for `𝒦_λ`"; the
terms are holomorphic and covariant "because the integrands are, with bounds which are uniform in
`x` on compact sets of pairs and integrable"; "by monotone convergence, for a given first cube and
radius the sum of the numbers `b_λ` is at most" the integral of the constants, which is (W3); and
"summation and integration may be exchanged", which is (W4).  The logarithm of the form
(`lem:logarithm-walks`) is formed in the same way from the resolvents.

This file does this for any family of walk terms depending on a parameter `x` of a second
countable space, integrated over a measurable set `s` against any measure: a weight `w(x)` is a
multiple of the family (`ParamWalkTermFamily.smul`).

## Main definitions

* `WalkTermFamily.smul c F`: the terms `c K_ι` with the numbers `|c| b_ι`.
* `ParamWalkTermFamily.smul w F`: the terms `w(x) K_ι(x)` with the numbers `|w(x)| b_ι(x)`.
* `ParamWalkTermFamily.integral F μ`: the terms `∫ K_ι(x) dμ(x)` with the walks of `F` and the
  numbers `∫⁻ b_ι(x) dμ(x)`, the lower integrals, which need no measurability of `b_ι(x)` in `x`
  (the Core's `b̄_λ(x)`, the least numbers for which (W1) holds, are lower semicontinuous).

## Main statements

* `WalkTermFamily.IsFamily.smul`, `WalkTermFamily.IsExpansion.smul`: a multiple of a family with
  the constants `(B, p, δ)` has the constants `(|c|B, p, δ)` and is an expansion of the multiple.
* `WalkTermFamily.IsFamily.norm_term_le`: the operator norm of a term at a quadruple admissible on
  the set of its walk, by its number and the constants of the block norms there.
* `ParamWalkTermFamily.isFamily_integral`: if the family at `x ∈ s` has the constants
  `(B(x), p, δ)`, `δ ≥ 0`, `B` is integrable on `s` and the terms are continuous on `s`, the
  integral over `s` is a family with the constants `(∫_s B, p, δ)`; the local domains are open
  and the block norms have locally uniform constants (`ObjKind.IsLocallyUniform`), as for the
  holomorphy of operators with parameters (`IsFamily.analyticAt_opParamCLM`).
* `ParamWalkTermFamily.isExpansion_integral`: if moreover the family at `x ∈ s` is an expansion of
  `K(x)` at a quadruple admissible on the torus, `K` is integrable on `s` and the integral of the
  family is an expansion of `∫_s K`.
* `ParamWalkTermFamily.isCompressedBy_integral`, `ParamWalkTermFamily.mapsToOn_integral`,
  `ParamWalkTermFamily.isPairFunction_integral`: the outputs vanish off a set and the inputs are
  read on it, the terms map into a closed subspace, and the terms depend on the second entry only,
  if this holds for `x ∈ s`.

## References

* Core, `def:walk-expansion`, `lem:square-root-walks`, `lem:logarithm-walks`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal WalkFamilies

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}
  {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℂ E₂] {G : GaugeGroup N}
  {κ₁ : ObjKind (N := N) (S := S) E₁} {κ₂ : ObjKind (N := N) (S := S) E₂}
  {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {p : ℤ} {δ : ℝ}

/-- The entries `(A', K, ψ, p)` of the quadruples. -/
local notation "Entries" => Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
  Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)

/-! ### Multiples of a family -/

/-- **A multiple of a family is a family** (Core, proof of `lem:square-root-walks`: the
multiples `x^{-1/2}ℛ_λ(x)` and `-x^{-1}Γ_ι`): the terms `c K_ι` with the numbers `|c| b_ι` have
the constants `(|c|B, p, δ)`, for block norms which are homogeneous and a linear action of the
gauge transformations on the outputs. -/
theorem _root_.CoreLean.WalkFamilies.IsWalkFamily.smul {B : ℝ} {I : Type*} {ω : I → RWalk hD RW}
    {b : I → ℝ} {K : I → Quad S N → E₁ →L[ℂ] E₂} (hF : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K)
    (hκ₂ : κ₂.IsBlockNorm) (hκ₂l : κ₂.IsLinearAction) (c : ℂ) :
    IsWalkFamily G κ₁ κ₂ 𝔔 (‖c‖ * B) p δ ω (fun ι ↦ ‖c‖ * b ι) (fun ι Φ ↦ c • K ι Φ) where
  b_nonneg ι := mul_nonneg (norm_nonneg c) (hF.b_nonneg ι)
  reads_last ι Φ h f := by
    simp only [smul_apply, ← hF.reads_last ι Φ h f]
  vanishes_first ι Φ h f y hy := by
    simp only [smul_apply, hκ₂.smul,
      hF.vanishes_first ι Φ h f y hy, mul_zero]
  bound ι Φ h f y hy := by
    simp only [smul_apply, hκ₂.smul]
    exact (mul_le_mul_of_nonneg_left (hF.bound ι Φ h f y hy) (norm_nonneg c)).trans_eq
      (by simp only [mul_assoc])
  local_quad ι Φ Φ' h := by simp only [hF.local_quad ι Φ Φ' h]
  holo ι U v W _ _ φ hφ h := (hF.holo ι U v φ hφ h).const_smul (c := c)
  covariant ι Φ u hu h h' f := by
    simp only [smul_apply, hF.covariant ι Φ u hu h h' f,
      ObjKind.IsLinearAction.map_smul hκ₂l]
  majorant q r s hs := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hF.majorant q r s hs) (norm_nonneg c)

namespace WalkTermFamily

variable {F : WalkTermFamily hD RW N E₁ E₂} {B : ℝ}

variable (c : ℂ) (F) in
/-- **The multiple `c K_ι` of a family**, with the walks of `F` and the numbers `|c| b_ι`. -/
@[simps]
def smul : WalkTermFamily hD RW N E₁ E₂ where
  Idx := F.Idx
  walk := F.walk
  bound ι := ‖c‖ * F.bound ι
  term ι Φ := c • F.term ι Φ

/-- **A multiple of a family is a family**: with the constants `(|c|B, p, δ)`
(`WalkFamilies.IsWalkFamily.smul`). -/
theorem IsFamily.smul (hF : F.IsFamily G κ₁ κ₂ 𝔔 B p δ) (hκ₂ : κ₂.IsBlockNorm)
    (hκ₂l : κ₂.IsLinearAction) (c : ℂ) : (F.smul c).IsFamily G κ₁ κ₂ 𝔔 (‖c‖ * B) p δ :=
  IsWalkFamily.smul hF hκ₂ hκ₂l c

/-- **A multiple of an expansion of `K` is an expansion of `c K`.** -/
theorem IsExpansion.smul {Φ : Quad S N} {K : E₁ →L[ℂ] E₂} (h : F.IsExpansion Φ K) (c : ℂ) :
    (F.smul c).IsExpansion Φ (c • K) := fun f ↦ (h f).const_smul c

/-- A multiple of a compressed family is compressed. -/
theorem IsCompressedBy.smul {R : E₁ →L[ℂ] E₁} {R' : E₂ →L[ℂ] E₂} (h : F.IsCompressedBy R R')
    (c : ℂ) : (F.smul c).IsCompressedBy R R' := fun ι Φ ↦ by
  change R'.comp (c • F.term ι Φ) = c • F.term ι Φ ∧ (c • F.term ι Φ).comp R = c • F.term ι Φ
  rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, (h ι Φ).1, (h ι Φ).2]
  exact ⟨rfl, rfl⟩

/-- A multiple of a family mapping `V₁` to a subspace `V₂` maps `V₁` to `V₂`. -/
theorem MapsToOn.smul {V₁ : Set E₁} {V₂ : Submodule ℂ E₂} (h : F.MapsToOn 𝔔 V₁ V₂) (c : ℂ) :
    (F.smul c).MapsToOn 𝔔 V₁ V₂ := fun ι Φ hΦ _ hf ↦ V₂.smul_mem c (h ι Φ hΦ hf)

/-- A multiple of a family whose terms depend on the second entry only depends on it only. -/
theorem IsPairFunction.smul (h : F.IsPairFunction G 𝔔) (c : ℂ) : (F.smul c).IsPairFunction G 𝔔 :=
  fun ι Φ Φ' ho ho' hΦ hΦ' hJ ↦ congrArg (c • ·) (h ι Φ Φ' ho ho' hΦ hΦ' hJ)

/-! ### The operator norm of a term -/

/-- (W3) for one index: `b_ι ≤ B`. -/
theorem IsFamily.bound_le (hF : F.IsFamily G κ₁ κ₂ 𝔔 B p δ) (ι : F.Idx) : F.bound ι ≤ B := by
  simpa using hF.majorant (F.walk ι).first.1 (F.walk ι).first.2 {ι} (by simp)

/-- `0 ≤ B`, (W3) at the empty set. -/
theorem IsFamily.majorant_nonneg (hF : F.IsFamily G κ₁ κ₂ 𝔔 B p δ) : 0 ≤ B :=
  IsWalkFamily.majorant_nonneg hF

open Classical in
/-- **The operator norm of a term at a quadruple admissible on the set of its walk** (Core,
`def:walk-expansion` (W1), with `δ ≥ 0`): if `[f]_y ≤ C₁‖f‖` and `‖g‖ ≤ C₂Σ_y[g]_y` at the
configuration of `Φ`, then
`‖K_ι(Φ)‖ ≤ C₂C₁Σ_y b_ι[y ∈ □̃_0^{r_0+4}] a_{j(y)}^p |𝐁|`, the number of points `|𝐁|` bounding the
sum over the last enlarged cube of `e^{-δd_ω} ≤ 1`.  This is `IsFamily.norm_smul_term_le_of_weight`
for the parameters `1` on the walk `ω(ι)` and `0` on the others. -/
theorem IsFamily.norm_term_le (hF : F.IsFamily G κ₁ κ₂ 𝔔 B p δ) (hκ₁ : κ₁.IsBlockNorm)
    (hκ₂ : κ₂.IsBlockNorm) (hδ : 0 ≤ δ) {ι : F.Idx} {Φ : Quad S N}
    (hadm : WalkFamilies.Admissible hD RW 𝔔 (F.walk ι).X Φ) {C₁ C₂ : ℝ}
    (hC₁ : ∀ f y, κ₁.blk Φ.U f y ≤ C₁ * ‖f‖) (hC₁0 : 0 ≤ C₁)
    (hC₂ : ∀ g, ‖g‖ ≤ C₂ * ∑ y, κ₂.blk Φ.U g y) (hC₂0 : 0 ≤ C₂) :
    ‖F.term ι Φ‖ ≤ C₂ * C₁ * ∑ y : Bp S,
      (if y.1 ∈ enl (F.walk ι).first.1 ((F.walk ι).first.2 + 4) then F.bound ι else 0) *
        (vectorBlockSpacing S y.1 ^ p * Fintype.card (Bp S)) := by
  set par : RWalk hD RW → ℂ := fun ω ↦ if ω = F.walk ι then 1 else 0
  have hdef : ParamDefinedWith 𝔔 F.walk par (F.walk ι).X Φ :=
    ⟨hadm, fun ι' h ↦ by
      by_cases h' : F.walk ι' = F.walk ι
      · rw [h']
      · simp [par, h'] at h⟩
  have h := hF.norm_smul_term_le_of_weight hκ₁ hκ₂ hdef hC₁ hC₁0 hC₂ hC₂0 ι (w := fun _ _ ↦ 1)
    (fun y y' ↦ by
      simp only [par, ↓reduceIte, norm_one, one_mul]
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hδ ((F.walk ι).dist_nonneg _ _))))
    fun _ _ ↦ zero_le_one
  simp only [par, ↓reduceIte, one_smul] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ ?_)
    (mul_nonneg hC₂0 hC₁0))
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
    (zpow_pos (vectorBlockSpacing_pos S y.1) _).le) (by split_ifs; exacts [hF.b_nonneg ι, le_rfl])
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq Finset.card_univ

/-- **The operator norm of a term, by the majorant**: `‖K_ι(Φ)‖ ≤ C₂C₁(Σ_y a_{j(y)}^p |𝐁|) B` at a
quadruple admissible on the set of its walk, if `[f]_y ≤ C₁‖f‖` and `‖g‖ ≤ C₂Σ_y[g]_y` at its
configuration (`IsFamily.norm_term_le`, with `b_ι ≤ B`); the constants are replaced by their
positive parts. -/
theorem IsFamily.norm_term_le_mul (hF : F.IsFamily G κ₁ κ₂ 𝔔 B p δ)
    (hκ₁ : κ₁.IsBlockNorm) (hκ₂ : κ₂.IsBlockNorm) (hδ : 0 ≤ δ) {ι : F.Idx} {Φ : Quad S N}
    (hadm : WalkFamilies.Admissible hD RW 𝔔 (F.walk ι).X Φ) {C₁ C₂ : ℝ}
    (hC₁ : ∀ f y, κ₁.blk Φ.U f y ≤ C₁ * ‖f‖) (hC₂ : ∀ g, ‖g‖ ≤ C₂ * ∑ y, κ₂.blk Φ.U g y) :
    ‖F.term ι Φ‖ ≤
      max C₂ 0 * max C₁ 0 * (∑ y : Bp S, vectorBlockSpacing S y.1 ^ p * Fintype.card (Bp S)) *
        B := by
  classical
  have hC₂0 := le_max_right C₂ 0
  have hC₁0 := le_max_right C₁ 0
  refine (hF.norm_term_le hκ₁ hκ₂ hδ hadm
    (fun f y ↦ (hC₁ f y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg f)))
    hC₁0 (fun g ↦ (hC₂ g).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Finset.sum_nonneg fun y _ ↦ hκ₂.nonneg _ _ _))) hC₂0).trans ?_
  rw [mul_assoc (max C₂ 0 * max C₁ 0), Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ ?_) (mul_nonneg hC₂0 hC₁0)
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg
    (zpow_pos (vectorBlockSpacing_pos S y.1) _).le (Nat.cast_nonneg _))
  split_ifs
  exacts [hF.bound_le ι, hF.majorant_nonneg]

open Classical in
/-- **The series of the operator norms of the terms converges** at a quadruple at which every
term is admissible on the set of its walk, with `δ ≥ 0`:
`Σ_ι ‖K_ι(Φ)‖ ≤ C₂C₁N_𝒟(Σ_y a_{j(y)}^p|𝐁|)B`
under the separation of `def:parameter-operators`(i), every term being bounded by
`C₂C₁Σ_y b_ι[y ∈ □̃_0^{r_0+4}] a_{j(y)}^p|𝐁|` (`IsFamily.norm_term_le`) and (W3) bounding the sums
over the indices whose first enlarged cube contains a site (`IsWalkFamily.tsum_bound_le`). -/
theorem IsFamily.summable_norm_term (hF : F.IsFamily G κ₁ κ₂ 𝔔 B p δ)
    (hκ₁ : κ₁.IsBlockNorm) (hκ₂ : κ₂.IsBlockNorm) (hδ : 0 ≤ δ)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {Φ : Quad S N}
    (hadm : ∀ ι, WalkFamilies.Admissible hD RW 𝔔 (F.walk ι).X Φ) {C₁ C₂ : ℝ}
    (hC₁ : ∀ f y, κ₁.blk Φ.U f y ≤ C₁ * ‖f‖) (hC₂ : ∀ g, ‖g‖ ≤ C₂ * ∑ y, κ₂.blk Φ.U g y) :
    Summable (fun ι ↦ ‖F.term ι Φ‖) ∧
      ∑' ι, ‖F.term ι Φ‖ ≤ max C₂ 0 * max C₁ 0 *
        (∑ y : Bp S, countND RW * (vectorBlockSpacing S y.1 ^ p * Fintype.card (Bp S))) * B := by
  have hC₂0 := le_max_right C₂ 0
  have hC₁0 := le_max_right C₁ 0
  set D : Bp S → ℝ := fun y ↦ vectorBlockSpacing S y.1 ^ p * Fintype.card (Bp S)
  have hD0 (y : Bp S) : 0 ≤ D y :=
    mul_nonneg (zpow_pos (vectorBlockSpacing_pos S y.1) _).le (Nat.cast_nonneg _)
  set b : Bp S → F.Idx → ℝ := fun y ι ↦
    if y.1 ∈ enl (F.walk ι).first.1 ((F.walk ι).first.2 + 4) then F.bound ι else 0
  have hb (y : Bp S) := IsWalkFamily.tsum_bound_le hF hsep y.1
  have hM : Summable fun ι ↦ max C₂ 0 * max C₁ 0 * ∑ y, b y ι * D y :=
    (summable_sum fun y _ ↦ (hb y).1.mul_right _).mul_left _
  have hle (ι : F.Idx) : ‖F.term ι Φ‖ ≤ max C₂ 0 * max C₁ 0 * ∑ y, b y ι * D y :=
    hF.norm_term_le hκ₁ hκ₂ hδ (hadm ι)
      (fun f y ↦ (hC₁ f y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg f)))
      hC₁0 (fun g ↦ (hC₂ g).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Finset.sum_nonneg fun y _ ↦ hκ₂.nonneg _ _ _))) hC₂0
  refine ⟨hM.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle,
    (hM.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle |>.tsum_le_tsum hle hM).trans ?_⟩
  rw [tsum_mul_left, Summable.tsum_finsetSum fun y _ ↦ (hb y).1.mul_right _, Finset.mul_sum,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  rw [tsum_mul_right]
  calc max C₂ 0 * max C₁ 0 * ((∑' ι, b y ι) * D y)
      ≤ max C₂ 0 * max C₁ 0 * ((countND RW * B) * D y) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb y).2 (hD0 y))
          (mul_nonneg hC₂0 hC₁0)
    _ = max C₂ 0 * max C₁ 0 * (countND RW * D y) * B := by ring

/-- **An expansion is the sum of the series of operators** if the series of the operator norms of
the terms converges, in a complete space: (W4) states the convergence for every input. -/
theorem IsExpansion.hasSum [CompleteSpace E₂] {Φ : Quad S N} {K : E₁ →L[ℂ] E₂}
    (h : F.IsExpansion Φ K) (hs : Summable fun ι ↦ ‖F.term ι Φ‖) :
    HasSum (fun ι ↦ F.term ι Φ) K := by
  obtain ⟨L, hL⟩ := hs.of_norm
  convert hL
  ext f
  exact (h f).unique (hL.mapL (ContinuousLinearMap.apply ℂ E₂ f))

end WalkTermFamily

/-! ### Block norms of integrals -/

/-- **The block norm of an integral is at most the integral of the block norms** (Core, proof of
`lem:square-root-walks`: "integrating (W1) over `x`"), for continuous block seminorms on a
complete space (`Seminorm.apply_integral_le`). -/
theorem _root_.CoreLean.WalkFamilies.ObjKind.IsContinuousBlockSeminorm.blk_integral_le
    [CompleteSpace E₂] (hκ₂ : κ₂.IsContinuousBlockSeminorm) (U : Config N (SequenceAverages.N0 S))
    (y : Bp S) {X : Type*} [MeasurableSpace X] (μ : Measure X) (g : X → E₂) :
    κ₂.blk U (∫ x, g x ∂μ) y ≤ ∫ x, κ₂.blk U (g x) y ∂μ :=
  ((hκ₂.toIsBlockSeminorm.seminorm U y).restrictScalars ℝ).apply_integral_le
    (hκ₂.continuous_blk U y) g

/-- **The configuration of a moved quadruple is continuous in the entries.** -/
theorem _root_.CoreLean.WalkFamilies.Quad.continuous_move_U (U : Config N (SequenceAverages.N0 S)) :
    Continuous fun v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
      Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) ↦ (Quad.move U v).U := by
  change Continuous fun v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
    Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) ↦
      AverageHolo.moveC U (((SequenceAverages.a0 S : ℝ) : ℂ) • v.1)
  exact (RetainedUnit.continuous_moveC.comp (continuous_const.prodMk continuous_id)).comp
    (continuous_fst.const_smul (((SequenceAverages.a0 S : ℝ) : ℂ)) :
      Continuous fun v : Form1 N (SequenceAverages.N0 S) × _ ↦ _ • v.1)

/-! ### Multiples and integrals of a family depending on a parameter -/

namespace ParamWalkTermFamily

variable {X : Type*} {F : ParamWalkTermFamily X hD RW N E₁ E₂}

variable (w : X → ℂ) (F) in
/-- **The multiple `w(x) K_ι(x)` of a family depending on a parameter** by a weight `w`, with the
walks of `F` and the numbers `|w(x)| b_ι(x)` (Core, proof of `lem:square-root-walks`: the
integrands `π^{-1}x^{-1/2}ℛ_λ(x)`). -/
@[simps]
def smul : ParamWalkTermFamily X hD RW N E₁ E₂ where
  Idx := F.Idx
  walk := F.walk
  bound x ι := ‖w x‖ * F.bound x ι
  term x ι Φ := w x • F.term x ι Φ

/-- The multiple at `x` is the multiple of the family at `x` by `w(x)`. -/
theorem eval_smul (w : X → ℂ) (x : X) : (F.smul w).eval x = (F.eval x).smul (w x) :=
  rfl

/-- The terms of a multiple by a weight continuous on `s` are continuous on `s` if those of the
family are. -/
theorem continuousOn_smul_term [TopologicalSpace X] {w : X → ℂ} {s : Set X}
    (hw : ContinuousOn w s) (hF : ∀ ι Φ, ContinuousOn (fun x ↦ F.term x ι Φ) s) (ι : F.Idx)
    (Φ : Quad S N) : ContinuousOn (fun x ↦ (F.smul w).term x ι Φ) s :=
  hw.smul (hF ι Φ)

section Integral

variable [MeasurableSpace X]

variable (F) in
/-- **The integral of a family depending on a parameter** against a measure `μ` (Core, proof of
`lem:square-root-walks`: `𝒦_λ = π^{-1}∫ x^{-1/2}ℛ_λ(x) dx`): the terms `∫ K_ι(x) dμ(x)`, the
walks of `F`, and the numbers `∫⁻ b_ι(x) dμ(x)`, the lower integrals, which need no measurability
of the numbers in `x`.  The numbers are `(∫⁻ b_ι).toReal`, which would be `0` for an
infinite lower integral; this is harmless, as the lower integrals are finite when the constant `B`
of the families is integrable (`lintegral_bound_ne_top`), the hypothesis of `isFamily_integral`. -/
@[simps]
def integral (μ : Measure X) : WalkTermFamily hD RW N E₁ E₂ where
  Idx := F.Idx
  walk := F.walk
  bound ι := (∫⁻ x, ENNReal.ofReal (F.bound x ι) ∂μ).toReal
  term ι Φ := ∫ x, F.term x ι Φ ∂μ

variable {μ : Measure X} {s : Set X} {B : X → ℝ}

/-- The lower integral of a number of a family is finite, being bounded by the integral of the
majorants. -/
theorem lintegral_bound_ne_top
    (hF : ∀ x ∈ s, (F.eval x).IsFamily G κ₁ κ₂ 𝔔 (B x) p δ) (hB : IntegrableOn B s μ)
    (hs : MeasurableSet s) (ι : F.Idx) :
    ∫⁻ x in s, ENNReal.ofReal (F.bound x ι) ∂μ ≠ ∞ :=
  (lt_of_le_of_lt (setLIntegral_mono_ae' hs (Eventually.of_forall fun x hx ↦
    ENNReal.ofReal_le_ofReal ((hF x hx).bound_le ι))) hB.lintegral_lt_top).ne

/-- **The integral of compressed families is compressed**: the outputs vanish off a set and the
inputs are read on it if this holds at every `x ∈ s`. -/
theorem isCompressedBy_integral [CompleteSpace E₂] (hs : MeasurableSet s)
    {R : E₁ →L[ℂ] E₁} {R' : E₂ →L[ℂ] E₂} (h : ∀ x ∈ s, (F.eval x).IsCompressedBy R R') :
    (F.integral (μ.restrict s)).IsCompressedBy R R' := fun ι Φ ↦
  ⟨ContinuousLinearMap.map_setIntegral_eq_of_eqOn (ContinuousLinearMap.compL ℂ E₁ E₂ E₂ R') hs
      fun x hx ↦ (h x hx ι Φ).1,
    ContinuousLinearMap.map_setIntegral_eq_of_eqOn
      ((ContinuousLinearMap.compL ℂ E₁ E₁ E₂).flip R) hs
      fun x hx ↦ (h x hx ι Φ).2⟩

/-- **The integral of families mapping `V₁` into a closed subspace `V₂` maps `V₁` into `V₂`** at
the quadruples admissible on the sets of the walks, at which the terms are integrable. -/
theorem mapsToOn_integral [CompleteSpace E₂] (hs : MeasurableSet s)
    {V₁ : Set E₁} {V₂ : Submodule ℂ E₂} (hV₂ : IsClosed (V₂ : Set E₂))
    (h : ∀ x ∈ s, (F.eval x).MapsToOn 𝔔 V₁ V₂)
    (hint : ∀ ι Φ, WalkFamilies.Admissible hD RW 𝔔 (F.walk ι).X Φ →
      IntegrableOn (fun x ↦ F.term x ι Φ) s μ) :
    (F.integral (μ.restrict s)).MapsToOn 𝔔 V₁ V₂ := fun ι Φ hadm f hf ↦ by
  change (∫ x in s, F.term x ι Φ ∂μ) f ∈ V₂
  rw [ContinuousLinearMap.integral_apply (hint ι Φ hadm)]
  exact V₂.integral_mem hV₂ ((ae_restrict_iff' hs).2 (Eventually.of_forall fun x hx ↦
    h x hx ι Φ hadm hf))

/-- **The integral of families whose terms depend on the second entry only** depends on it only
(`lem:second-entry`(i)). -/
theorem isPairFunction_integral (hs : MeasurableSet s)
    (h : ∀ x ∈ s, (F.eval x).IsPairFunction G 𝔔) :
    (F.integral (μ.restrict s)).IsPairFunction G 𝔔 := fun ι Φ Φ' ho ho' hΦ hΦ' hJ ↦
  setIntegral_congr_fun hs fun x hx ↦ h x hx ι Φ Φ' ho ho' hΦ hΦ' hJ

variable [TopologicalSpace X] [SecondCountableTopology X] [OpensMeasurableSpace X]

/-- **The terms are integrable** on `s` at a quadruple admissible on the set of their walk, at
which the block norms of the inputs are bounded by a multiple of the norm: they are continuous on
`s` and bounded there by a multiple of the majorant `B` (`IsFamily.norm_term_le_mul`). -/
theorem integrableOn_term (hs : MeasurableSet s)
    (hF : ∀ x ∈ s, (F.eval x).IsFamily G κ₁ κ₂ 𝔔 (B x) p δ) (hB : IntegrableOn B s μ)
    (hcont : ∀ ι Φ, ContinuousOn (fun x ↦ F.term x ι Φ) s) (hδ : 0 ≤ δ)
    (hκ₁ : κ₁.IsBlockNorm) (hκ₂ : κ₂.IsBlockNorm) {ι : F.Idx} {Φ : Quad S N}
    (hadm : WalkFamilies.Admissible hD RW 𝔔 (F.walk ι).X Φ)
    (hC₁ : ∃ C : ℝ, ∀ f y, κ₁.blk Φ.U f y ≤ C * ‖f‖) :
    IntegrableOn (fun x ↦ F.term x ι Φ) s μ := by
  obtain ⟨C₁, hC₁⟩ := hC₁
  obtain ⟨C₂, hC₂⟩ := hκ₂.dominates Φ.U
  exact Integrable.mono' (hB.const_mul _) ((hcont ι Φ).aestronglyMeasurable hs)
    ((ae_restrict_iff' hs).2 (Eventually.of_forall fun x hx ↦
      (hF x hx).norm_term_le_mul hκ₁ hκ₂ hδ hadm hC₁ hC₂))

/-- **(W2), the holomorphy of the integrated terms** (Core, proof of `lem:square-root-walks`: "the
terms are holomorphic at the admissible pairs on their sets because the integrands are, with
bounds which are uniform in `x` on compact sets of pairs and integrable"): along a complex-linear
family `w ↦ v + φw` of entries with values in `𝔤^c` at which `move U v` is admissible on the set
of the walk.  The entries `v + q`, `q` in the range of `φ`, a space of finite dimension, near `0`
are admissible (`IsLocalDomains.eventually_admissible_move`), the block norms have constants
uniform there (`ObjKind.IsLocallyUniform`), so that the terms are bounded by a multiple of `B`
(`IsFamily.norm_term_le_mul`), and the integral of a dominated holomorphic family is holomorphic
(`analyticOnNhd_integral_of_dominated`). -/
theorem analyticAt_integral_term [CompleteSpace E₂] (hs : MeasurableSet s)
    (hF : ∀ x ∈ s, (F.eval x).IsFamily G κ₁ κ₂ 𝔔 (B x) p δ) (hB : IntegrableOn B s μ)
    (hcont : ∀ ι Φ, ContinuousOn (fun x ↦ F.term x ι Φ) s) (hδ : 0 ≤ δ)
    (h𝔔 : IsLocalDomains G 𝔔) (hκ₁ : κ₁.IsBlockNorm) (hκ₁u : κ₁.IsLocallyUniform)
    (hκ₂ : κ₂.IsBlockNorm) (hκ₂u : κ₂.IsLocallyUniform) (ι : F.Idx)
    (U : Config N (SequenceAverages.N0 S))
    (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
      Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
      Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)))
    (hφ : ∀ w, LieCQuad G (v + φ w))
    (hadm : WalkFamilies.Admissible hD RW 𝔔 (F.walk ι).X (Quad.move U v)) :
    AnalyticAt ℂ (fun w ↦ ∫ x in s, F.term x ι (Quad.move U (v + φ w)) ∂μ) 0 := by
  -- the entries `v + q` for `q` in the range `P` of `φ`, a space of finite dimension
  let P := LinearMap.range φ.toLinearMap
  have hP (q : P) : LieCQuad G (v + (q : Entries)) := by
    obtain ⟨w, hw⟩ := q.2
    rw [← hw]
    exact hφ w
  have hv : LieCQuad G v := by
    have := hφ 0
    rwa [map_zero, add_zero] at this
  suffices h : AnalyticAt ℂ
      (fun q : P ↦ ∫ x in s, F.term x ι (Quad.move U (v + (q : Entries))) ∂μ) 0 from
    (h.comp_of_eq (φ.rangeRestrict.analyticAt 0) (map_zero _)).congr
      (Eventually.of_forall fun w ↦ rfl)
  -- near `0`, the quadruples are admissible and the constants of the block norms are uniform
  obtain ⟨C₁, hC₁⟩ := hκ₁u.le_norm (Quad.move U v).U
  obtain ⟨C₂, hC₂⟩ := hκ₂u.dominates (Quad.move U v).U
  have hlim : Tendsto (fun q : P ↦ v + (q : Entries)) (𝓝 0) (𝓝 v) := by
    exact (continuous_const.add continuous_subtype_val :
      Continuous fun q : P ↦ v + (q : Entries)).tendsto' 0 v (by simp)
  have hU : Tendsto (fun q : P ↦ (Quad.move U (v + (q : Entries))).U) (𝓝 0) (𝓝 (Quad.move U v).U) :=
    ((Quad.continuous_move_U U).tendsto v).comp hlim
  have hev : ∀ᶠ q : P in 𝓝 0,
      WalkFamilies.Admissible hD RW 𝔔 (F.walk ι).X (Quad.move U (v + (q : Entries))) ∧
      (∀ f y, κ₁.blk (Quad.move U (v + (q : Entries))).U f y ≤ C₁ * ‖f‖) ∧
      ∀ g, ‖g‖ ≤ C₂ * ∑ y, κ₂.blk (Quad.move U (v + (q : Entries))).U g y := by
    filter_upwards [hlim.eventually (h𝔔.eventually_admissible_move hv hadm), hU.eventually hC₁,
      hU.eventually hC₂] with q h1 h2 h3
    exact ⟨h1 (hP q), h2, h3⟩
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine analyticOnNhd_integral_of_dominated Metric.isOpen_ball
    (fun q _ ↦ (hcont ι _).aestronglyMeasurable hs)
    (fun q hq ↦ ⟨Metric.ball 0 R, Metric.isOpen_ball.mem_nhds hq, _, hB.const_mul _,
      (ae_restrict_iff' hs).2 (Eventually.of_forall fun x hx q' hq' ↦
        (hF x hx).norm_term_le_mul hκ₁ hκ₂ hδ (hball q' hq').1 (hball q' hq').2.1
          (hball q' hq').2.2)⟩)
    ((ae_restrict_iff' hs).2 (Eventually.of_forall fun x hx q₀ hq₀ ↦ ?_)) 0
    (Metric.mem_ball_self hR)
  -- each term is holomorphic near `q₀`, by (W2) at the entries `v + q₀`
  have hK : AnalyticAt ℂ
      (fun q : P ↦ F.term x ι (Quad.move U (v + (q₀ : Entries) + P.subtypeL q))) 0 :=
    (hF x hx).holo ι U (v + (q₀ : Entries)) P.subtypeL
      (fun q ↦ by
        rw [Submodule.subtypeL_apply, add_assoc, ← Submodule.coe_add]
        exact hP (q₀ + q))
      (hball q₀ hq₀).1
  have hK' : AnalyticAt ℂ (fun q : P ↦ F.term x ι (Quad.move U (v + (q : Entries)))) q₀ := by
    convert hK.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self q₀) using 2 with q
    simp [add_assoc]
  exact hK'.differentiableAt.differentiableWithinAt

/-- **The integral of a family is a family** (Core, proof of `lem:square-root-walks`): if the
family at `x ∈ s` has the constants `(B(x), p, δ)` with `δ ≥ 0`, `B` is integrable on `s` and the
terms are continuous on `s`, the integral over `s` has the constants `(∫_s B, p, δ)`.  (W1) is
integrated in `x` (`IsContinuousBlockSeminorm.blk_integral_le`); (W2) holds because the
integrands are holomorphic and covariant with integrable bounds (`analyticAt_integral_term`); and
(W3) is the integral of (W3) at each `x`, the lower integral of a finite sum being at least the sum
of the lower integrals.  The local domains are open, the block norms have locally uniform
constants, those of the outputs are seminorms, the gauge transformations act linearly on the
outputs, and the outputs are complete. -/
theorem isFamily_integral [CompleteSpace E₂] (hs : MeasurableSet s)
    (hF : ∀ x ∈ s, (F.eval x).IsFamily G κ₁ κ₂ 𝔔 (B x) p δ) (hB : IntegrableOn B s μ)
    (hcont : ∀ ι Φ, ContinuousOn (fun x ↦ F.term x ι Φ) s) (hδ : 0 ≤ δ)
    (h𝔔 : IsLocalDomains G 𝔔) (hκ₁ : κ₁.IsBlockNorm) (hκ₁u : κ₁.IsLocallyUniform)
    (hκ₂ : κ₂.IsBlockSeminorm) (hκ₂u : κ₂.IsLocallyUniform) (hκ₂l : κ₂.IsLinearAction) :
    (F.integral (μ.restrict s)).IsFamily G κ₁ κ₂ 𝔔 (∫ x in s, B x ∂μ) p δ := by
  have hκ₂c : κ₂.IsContinuousBlockSeminorm := hκ₂u.isContinuousBlockSeminorm hκ₂
  have hint {ι : F.Idx} {Φ : Quad S N} (h : WalkFamilies.Admissible hD RW 𝔔 (F.walk ι).X Φ) :
      IntegrableOn (fun x ↦ F.term x ι Φ) s μ :=
    integrableOn_term hs hF hB hcont hδ hκ₁ hκ₂.toIsBlockNorm h (hκ₁u.exists_le_mul_norm Φ.U)
  have hfin := lintegral_bound_ne_top hF hB hs
  have hBfin := hB.lintegral_lt_top
  replace hF : ∀ x ∈ s, IsWalkFamily G κ₁ κ₂ 𝔔 (B x) p δ F.walk (F.bound x) (F.term x) := hF
  change IsWalkFamily G κ₁ κ₂ 𝔔 _ p δ F.walk
    (fun ι ↦ (∫⁻ x in s, ENNReal.ofReal (F.bound x ι) ∂μ).toReal)
    (fun ι Φ ↦ ∫ x in s, F.term x ι Φ ∂μ)
  exact
  { b_nonneg := fun ι ↦ ENNReal.toReal_nonneg
    reads_last := fun ι Φ h f ↦ by
      rw [ContinuousLinearMap.integral_apply (hint h), ContinuousLinearMap.integral_apply (hint h)]
      exact setIntegral_congr_fun hs fun x hx ↦ (hF x hx).reads_last ι Φ h f
    vanishes_first := fun ι Φ h f y hy ↦ by
      refine le_antisymm ?_ (hκ₂.nonneg _ _ _)
      rw [ContinuousLinearMap.integral_apply (hint h)]
      refine (hκ₂c.blk_integral_le Φ.U y _ _).trans_eq ?_
      exact (setIntegral_congr_fun (g := fun _ ↦ (0 : ℝ)) hs fun x hx ↦
        (hF x hx).vanishes_first ι Φ h f y hy).trans (integral_zero _ _)
    bound := fun ι Φ h f y hy ↦ by
      rw [ContinuousLinearMap.integral_apply (hint h), mul_assoc]
      refine (hκ₂c.blk_integral_le Φ.U y _ _).trans (integral_le_toReal_lintegral_ofReal_mul
        (mul_nonneg (zpow_pos (vectorBlockSpacing_pos S y.1) _).le
          (Finset.sum_nonneg fun y' _ ↦ mul_nonneg (Real.exp_pos _).le (hκ₁.nonneg _ _ _)))
        (hfin ι) ((ae_restrict_iff' hs).2 (Eventually.of_forall fun x hx ↦
          ((hF x hx).bound ι Φ h f y hy).trans_eq (mul_assoc _ _ _))))
    local_quad := fun ι Φ Φ' h ↦ setIntegral_congr_fun hs fun x hx ↦
      (hF x hx).local_quad ι Φ Φ' h
    holo := fun ι U v W _ _ φ hφ h ↦
      analyticAt_integral_term hs hF hB hcont hδ h𝔔 hκ₁ hκ₁u hκ₂.toIsBlockNorm hκ₂u ι U v φ hφ h
    covariant := fun ι Φ u hu h h' f ↦ by
      rw [ContinuousLinearMap.integral_apply (hint h'), ContinuousLinearMap.integral_apply (hint h),
        ← hκ₂l.actCLM_apply u,
        ← (hκ₂l.actCLM u).integral_comp_comm ((hint h).apply_continuousLinearMap f)]
      exact setIntegral_congr_fun hs fun x hx ↦ (hF x hx).covariant ι Φ u hu h h' f
    majorant := fun q r t ht ↦ by
      have h1 : ∫⁻ x in s, ∑ ι ∈ t, ENNReal.ofReal (F.bound x ι) ∂μ ≤
          ∫⁻ x in s, ENNReal.ofReal (B x) ∂μ :=
        setLIntegral_mono_ae' hs (Eventually.of_forall fun x hx ↦ by
          rw [← ENNReal.ofReal_sum_of_nonneg fun ι _ ↦ (hF x hx).b_nonneg ι]
          exact ENNReal.ofReal_le_ofReal ((hF x hx).majorant q r t ht))
      calc ∑ ι ∈ t, (∫⁻ x in s, ENNReal.ofReal (F.bound x ι) ∂μ).toReal
          = (∑ ι ∈ t, ∫⁻ x in s, ENNReal.ofReal (F.bound x ι) ∂μ).toReal :=
            (ENNReal.toReal_sum fun ι _ ↦ hfin ι).symm
        _ ≤ (∫⁻ x in s, ∑ ι ∈ t, ENNReal.ofReal (F.bound x ι) ∂μ).toReal :=
            ENNReal.toReal_mono (h1.trans_lt hBfin).ne (le_lintegral_finsetSum _ _)
        _ ≤ (∫⁻ x in s, ENNReal.ofReal (B x) ∂μ).toReal := ENNReal.toReal_mono hBfin.ne h1
        _ = ∫ x in s, B x ∂μ := (integral_eq_lintegral_of_nonneg_ae ((ae_restrict_iff' hs).2
            (Eventually.of_forall fun x hx ↦ (hF x hx).majorant_nonneg)) hB.1).symm }

/-- **The integral of expansions is an expansion of the integral** (Core, proof of
`lem:square-root-walks`, (W4): "the series converge in the block norms with bounds which are
integrable, so that summation and integration may be exchanged"): if moreover the family at
`x ∈ s` is an expansion of `K(x)` at a quadruple at which every term is admissible on the set of
its walk, then `K` is integrable on `s` and the integral of the family is an expansion of
`∫_s K`.  The series of the operator norms of the terms is bounded by a multiple of `B(x)`
(`IsFamily.summable_norm_term`), and the series is integrated term by term
(`MeasureTheory.hasSum_setIntegral_of_continuousOn`). -/
theorem isExpansion_integral [CompleteSpace E₂] (hs : MeasurableSet s)
    (hF : ∀ x ∈ s, (F.eval x).IsFamily G κ₁ κ₂ 𝔔 (B x) p δ) (hB : IntegrableOn B s μ)
    (hcont : ∀ ι Φ, ContinuousOn (fun x ↦ F.term x ι Φ) s) (hδ : 0 ≤ δ)
    (hκ₁ : κ₁.IsBlockNorm) (hκ₂ : κ₂.IsBlockNorm) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    {Φ : Quad S N} (hadm : ∀ ι, WalkFamilies.Admissible hD RW 𝔔 (F.walk ι).X Φ)
    (hC₁ : ∃ C : ℝ, ∀ f y, κ₁.blk Φ.U f y ≤ C * ‖f‖) {K : X → E₁ →L[ℂ] E₂}
    (hK : ∀ x ∈ s, (F.eval x).IsExpansion Φ (K x)) :
    IntegrableOn K s μ ∧ (F.integral (μ.restrict s)).IsExpansion Φ (∫ x in s, K x ∂μ) := by
  obtain ⟨C₁, hC₁⟩ := hC₁
  obtain ⟨C₂, hC₂⟩ := hκ₂.dominates Φ.U
  set K₁ := max C₂ 0 * max C₁ 0 * ∑ y : Bp S,
    countND RW * (vectorBlockSpacing S y.1 ^ p * Fintype.card (Bp S))
  have hsum (x : X) (hx : x ∈ s) :
      Summable (fun ι ↦ ‖F.term x ι Φ‖) ∧ ∑' ι, ‖F.term x ι Φ‖ ≤ K₁ * B x :=
    (hF x hx).summable_norm_term hκ₁ hκ₂ hδ hsep hadm hC₁ hC₂
  have hfin : ∫⁻ x in s, ∑' ι, ‖F.term x ι Φ‖ₑ ∂μ ≠ ∞ := by
    refine (lt_of_le_of_lt (setLIntegral_mono_ae' hs (Eventually.of_forall fun x hx ↦ ?_))
      (hB.const_mul K₁).lintegral_lt_top).ne
    simp_rw [← ofReal_norm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) (hsum x hx).1]
    exact ENNReal.ofReal_le_ofReal (hsum x hx).2
  obtain ⟨hKint, hHas⟩ := hasSum_setIntegral_of_continuousOn hs (fun ι ↦ hcont ι Φ)
    (fun x hx ↦ (hK x hx).hasSum (hsum x hx).1) hfin
  exact ⟨hKint, fun f ↦ hHas.mapL (ContinuousLinearMap.apply ℂ E₂ f)⟩

end Integral

end ParamWalkTermFamily

end CoreLean.WilsonLoop
