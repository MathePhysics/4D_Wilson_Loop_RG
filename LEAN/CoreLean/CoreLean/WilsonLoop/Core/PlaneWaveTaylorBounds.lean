module

public import CoreLean.WilsonLoop.Core.TorusSymbolBounds
public import CoreLean.WilsonLoop.Core.VertexChainRule
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.SymmBilinear
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.ExtendSingle
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.NormingFamily

/-!
# From real plane waves on tori to the Taylor symbols on a cell

## Main definitions

* `realPlaneWaveField` forms the real part of a wave with complex amplitudes.
* `HasPlaneWaveTaylorBounds` bounds the first and diagonal second derivatives on real waves.

## Main statements

* `HasPlaneWaveTaylorBounds.norm_complexFieldDeriv₂_le` polarises the real estimate.
* `IsTorusSymbolAlong.norm_le_of_eventually_norm_le` transfers a uniform bound to a
  symbol given by duality.

## References

Supplement `S-lem:top-taylor` (i), `S-sec:symbols`.
-/

@[expose] public section

open Filter Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

variable {K : ℕ} [NeZero K] {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

local notation "Fields" K:max => Fin 4 × Site K → E

/-- The real part of the wave with amplitudes `c μ • X`, linear over the reals in `c`.
The factor two for the sum with its conjugate is absorbed in the amplitude. -/
def realPlaneWaveField (q : Site K) (X : E) : (Fin 4 → ℂ) →L[ℝ] (Fields K) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun c b ↦ (planeWaveField q c b).re • X
    map_add' := by
      intro c d
      funext b
      simp [planeWaveField, add_mul, add_smul]
    map_smul' := by
      intro a c
      funext b
      simp [planeWaveField, ← mul_smul, mul_sub, mul_assoc] }

/-- The bound on the real waves `c ⊗ X` of one direction `X`, with the supremum norm on the four
amplitudes: the case of `S-lem:top-taylor` (i) which the symbols of the vertices read
(`HasTaylorCellSymbolsAlong`). The data of the source have any amplitudes `b ∈ (𝔤^c)^4`; for them
bound the operator norms, which imply this estimate (`HasPlaneWaveTaylorBounds.of_fderiv_le`).
The second derivative is twice the Taylor coefficient. -/
structure HasPlaneWaveTaylorBounds (Φ : (Fields K) → Z) (q : Site K) (C : ℝ) : Prop where
  /-- The linear coefficient. -/
  first (X : E) (c : Fin 4 → ℂ) (hc : ‖c‖ ≤ 1) :
    ‖fderiv ℝ Φ 0 (realPlaneWaveField q X c)‖ ≤ C * ‖X‖
  /-- The diagonal second derivative. -/
  second (X : E) (c : Fin 4 → ℂ) (hc : ‖c‖ ≤ 1) :
    ‖fderiv ℝ (fderiv ℝ Φ) 0 (realPlaneWaveField q X c) (realPlaneWaveField q X c)‖ ≤
      C * ‖X‖ ^ 2

variable {Φ : (Fin 4 × Site K → E) → Z} {q : Site K} {C : ℝ}

/-- The real wave of a unit amplitude is bounded at every bond, including at zero
momentum. -/
theorem norm_realPlaneWaveField_le (q : Site K) (X : E) {c : Fin 4 → ℂ} (hc : ‖c‖ ≤ 1) :
    ‖realPlaneWaveField q X c‖ ≤ ‖X‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b ↦ ?_
  change ‖(planeWaveField q c b).re • X‖ ≤ ‖X‖
  rw [norm_smul, Real.norm_eq_abs]
  refine mul_le_of_le_one_left (norm_nonneg _) ((Complex.abs_re_le_norm _).trans ?_)
  rw [planeWaveField, norm_mul, AddChar.norm_apply, mul_one]
  exact (norm_le_pi_norm c _).trans hc

/-- Operator estimates on all directions imply the finite-volume estimates of
`S-lem:top-taylor` (i). -/
theorem HasPlaneWaveTaylorBounds.of_fderiv_le (h₁ : ‖fderiv ℝ Φ 0‖ ≤ C)
    (h₂ : ‖fderiv ℝ (fderiv ℝ Φ) 0‖ ≤ C) : HasPlaneWaveTaylorBounds Φ q C where
  first X c hc := (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul h₁ (norm_realPlaneWaveField_le q X hc) (norm_nonneg _) ((norm_nonneg _).trans h₁))
  second X c hc := by
    have hC := (norm_nonneg _).trans h₁
    have hv := norm_realPlaneWaveField_le q X hc
    rw [sq, ← mul_assoc]
    refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
    gcongr

/-- A real or imaginary component of either wave is a real wave of unit amplitude. -/
private theorem exists_realPlaneWaveField (X : E) {ν : Fin 4} {w : Fin 4 × Site K → ℂ}
    (hw : w = planeWaveField q (Pi.single ν 1) ∨ w = star (planeWaveField q (Pi.single ν 1)))
    {r : ℂ → ℝ} (hr : r ∈ ({Complex.re, Complex.im} : Set (ℂ → ℝ))) :
    ∃ c : Fin 4 → ℂ, ‖c‖ ≤ 1 ∧ (fun b ↦ r (w b) • X) = realPlaneWaveField q X c := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hw with rfl | rfl <;> rcases hr with rfl | rfl
  · exact ⟨Pi.single ν 1, by simp [Pi.norm_single], rfl⟩
  · refine ⟨Pi.single ν (-Complex.I), by simp [Pi.norm_single], ?_⟩
    funext b
    by_cases h : b.1 = ν <;> simp [realPlaneWaveField, planeWaveField, h]
  · refine ⟨Pi.single ν 1, by simp [Pi.norm_single], ?_⟩
    funext b
    simp [realPlaneWaveField]
  · refine ⟨Pi.single ν Complex.I, by simp [Pi.norm_single], ?_⟩
    funext b
    by_cases h : b.1 = ν <;> simp [realPlaneWaveField, planeWaveField, h]

namespace HasPlaneWaveTaylorBounds

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {e : RealForm Z V} {D : ℝ}

/-- The bound for either first complex vertex of `S-lem:top-taylor` (i). -/
theorem norm_complexFieldDeriv_le (h : HasPlaneWaveTaylorBounds Φ q C)
    (he : ∀ z, ‖e.incl z‖ ≤ D * ‖z‖) (hD : 0 ≤ D)
    {ν : Fin 4} {w : Fin 4 × Site K → ℂ}
    (hw : w = planeWaveField q (Pi.single ν 1) ∨ w = star (planeWaveField q (Pi.single ν 1)))
    (X : E) : ‖complexFieldDeriv e Φ X w‖ ≤ 2 * (D * (C * ‖X‖)) := by
  unfold complexFieldDeriv
  apply _root_.LinearMap.norm_extendSingle_le
  intro r hr
  obtain ⟨c, hc, e'⟩ := exists_realPlaneWaveField X hw hr
  rw [e']
  exact (he _).trans (mul_le_mul_of_nonneg_left (h.first X c hc) hD)

/-- Polarise in the amplitudes before passing to the complex directions of opposite signs. -/
theorem norm_complexFieldDeriv₂_le (h : HasPlaneWaveTaylorBounds Φ q C)
    (ha : ContDiffAt ℝ 2 Φ 0) (he : ∀ z, ‖e.incl z‖ ≤ D * ‖z‖) (hD : 0 ≤ D)
    (μ ν : Fin 4) (X : E) :
    ‖complexFieldDeriv₂ e Φ X (star (planeWaveField q (Pi.single μ 1)))
      (planeWaveField q (Pi.single ν 1))‖ ≤ 4 * (D * (2 * (C * ‖X‖ ^ 2))) := by
  let R := realPlaneWaveField q X
  let T := (fderiv ℝ (fderiv ℝ Φ) 0).bilinearComp R R
  have ht : ‖T‖ ≤ 2 * (C * ‖X‖ ^ 2) :=
    ContinuousLinearMap.opNorm_le_two_mul_of_isSymm
      (fun c d ↦ ha.isSymmSndFDerivAt (by simp) (R c) (R d)) (h.second X)
  unfold complexFieldDeriv₂
  apply _root_.LinearMap.norm_extendSingle₂_le
  intro r hr s hs
  obtain ⟨c, hc, ec⟩ := exists_realPlaneWaveField X (q := q) (ν := μ) (Or.inr rfl) hr
  obtain ⟨d, hd, ed⟩ := exists_realPlaneWaveField X (q := q) (ν := ν) (Or.inl rfl) hs
  rw [ec, ed]
  refine (he _).trans (mul_le_mul_of_nonneg_left ?_ hD)
  exact (T.le_opNorm₂ c d).trans ((mul_le_of_le_one_right (by positivity) hd).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hc).trans ht))

end HasPlaneWaveTaylorBounds

/-- A bound on a field on the tori passes to the cell symbols of `S-lem:top-taylor` (i).
Only dual tests are required in the definition of the symbols. -/
theorem IsTorusSymbolAlong.norm_le_of_eventually_norm_le {α D V : Type*} [Fintype D]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    {l : Filter α} [l.NeBot] {k : α → ℕ} [∀ a, NeZero (k a)]
    {W : α → Type*} [∀ a, Fintype (W a)] [∀ a, AddAction (Site (k a)) (W a)]
    {c : ∀ a, FundamentalChart (Site (k a)) D (W a)}
    {F : ∀ a, Site (k a) → W a → V} {f : EuclideanSpace ℝ (Fin 4) → D → V}
    (hs : ∀ ℓ : Module.Dual ℂ (D → V), IsTorusSymbolAlong l k ∅
      (fun a _ q ↦ ℓ (blochRestrict ℂ (c a) (F a q))) fun _ p ↦ ℓ (f p))
    (hk : Tendsto k l atTop) (hC : 0 ≤ C)
    (h : ∀ᶠ a in l, ∀ q, q ≠ 0 → ‖F a q‖ ≤ C)
    {p : EuclideanSpace ℝ (Fin 4)} (hp : 0 < momentumDist p) : ‖f p‖ ≤ C := by
  refine (isNormingFamily_closedBall_strongDual ℂ _).norm_le fun ℓ ↦ ?_
  refine (hs ℓ.val.toLinearMap).norm_le_of_eventually_zsmul_ne_zero
    (IsTorusSymbolAlong.const _ C) hk (one_ne_zero : (1 : ℤ) ≠ 0) ?_
    (q := 0) (p := p) ⟨hp, by simp⟩
  filter_upwards [h] with a ha q hq _ _
  have hf := ha q (by simpa using hq)
  refine (ℓ.val.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (mem_closedBall_zero_iff.mp ℓ.property)).trans ?_)
  refine (pi_norm_le_iff_of_nonneg hC).2 fun d ↦ ?_
  rw [blochRestrict_apply]
  exact (norm_le_pi_norm _ _).trans hf

end CoreLean.WilsonLoop
