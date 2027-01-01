module

public import CoreLean.FT1
public import CoreLean.WilsonLoop.Core.CovariantLinearMaps
public import CoreLean.WilsonLoop.Core.FirstRemainderLocal
public import CoreLean.WilsonLoop.Core.RegularAverageSource
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.SchwarzInterpolation

/-!
# The averages of a regular gauge field: differences of the remainders

The remainder `r₁` of `eq:moved-average-field` is quadratically small: the three numbers of
`r₁(A₁ + A₂) - r₁(A₁)` are at most `C (a₀/a_j)^{1-β}(2ϱ₁ + ϱ₂)ϱ₂`.

At a site of `X` the remainder and its covariant differences read the gauge field and the form in
the collar of `X` only, so that the local estimate of `lem:moved-average`(iii) holds with the
numbers of the form on `X⁺`. The remainder is holomorphic in the form, and the lemma of Schwarz on
the line `A₁ + w A₂` turns the quadratic bound into the bound of the difference.

## Main statements

* `Complex.norm_sub_le_of_norm_le_sq`: the lemma of Schwarz for a function with a quadratic bound.
* `HolderBoundOn.of_norm_le_on_cells`: a supremum bound on the cells in `X` is a Hölder bound, for a
  configuration which is unitary on the bonds of `X`.
* `MultiscaleAverages.firstRemainder_congr_of_collar`: `r₁` at a site reads the gauge field in the
  collar of the site.
* `fieldNumber_add_smul_le`: the number `a_j‖A‖_∞ + a_j²‖∇_U A‖_∞` on the line `A₁ + w A₂`.
* `IsRegularAverageSetting.differentiableAt_firstRemainder`,
  `exists_norm_firstRemainder_le_of_setting`: at a site of `X` the remainder is holomorphic in the
  form, and it and its covariant differences are quadratically small.
* `fieldBounds_of_norm_le`: the three numbers of a form from its values and its differences on `X`.
* `exists_regularAverageRemainderBounds`: numbers `C ≥ 1`, `c ∈ (0, 1]` with
  `RegularAverageRemainderBounds`.

## References

Supplement `lem:regular-averages`(iii), `lem:moved-average`(iii), `def:regular-families`. Core
`prop:relative-average`.
-/

@[expose] public section

noncomputable section

open Set
open scoped Matrix.Norms.L2Operator Pointwise

/-! ### The lemma of Schwarz for a quadratic bound -/

/-- **The lemma of Schwarz for a quadratic bound** (Supplement, the proof of
`lem:regular-averages`(iii)): let `f` be complex differentiable with `‖f w‖ ≤ M (2ϱ₁ + ϱ₂)²` at the
points `w` with `ϱ₁ + |w| ϱ₂ ≤ 2ϱ₁ + ϱ₂`. Then `‖f 1 - f 0‖ ≤ 4 M (2ϱ₁ + ϱ₂) ϱ₂`. This is
`Complex.norm_sub_le_two_mul_mul_of_differentiableOn` with `η = ϱ₂/(ϱ₁ + ϱ₂)`. -/
theorem Complex.norm_sub_le_of_norm_le_sq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : ℂ → F} {ϱ₁ ϱ₂ M : ℝ} (h₁ : 0 ≤ ϱ₁) (h₂ : 0 ≤ ϱ₂) (hM : 0 ≤ M)
    (hd : ∀ w : ℂ, ϱ₁ + ‖w‖ * ϱ₂ ≤ 2 * ϱ₁ + ϱ₂ → DifferentiableAt ℂ f w)
    (hf : ∀ w : ℂ, ϱ₁ + ‖w‖ * ϱ₂ ≤ 2 * ϱ₁ + ϱ₂ → ‖f w‖ ≤ M * (2 * ϱ₁ + ϱ₂) ^ 2) :
    ‖f 1 - f 0‖ ≤ 4 * M * (2 * ϱ₁ + ϱ₂) * ϱ₂ := by
  have hw (w : ℂ) (h : ϱ₂ / (ϱ₁ + ϱ₂) * ‖w‖ < 1) : ϱ₁ + ‖w‖ * ϱ₂ ≤ 2 * ϱ₁ + ϱ₂ := by
    obtain hs | hs := (add_nonneg h₁ h₂).eq_or_lt
    · obtain rfl : ϱ₂ = 0 := by linarith
      linarith
    · rw [div_mul_eq_mul_div, div_lt_one hs] at h
      linarith
  refine (norm_sub_le_two_mul_mul_of_differentiableOn (η := ϱ₂ / (ϱ₁ + ϱ₂)) (by positivity)
    (div_le_one_of_le₀ (by linarith) (by positivity))
    (fun w h ↦ (hd w (hw w h)).differentiableWithinAt) (fun w h ↦ hf w (hw w h))
    (hf 1 (by rw [norm_one]; linarith))).trans ?_
  obtain hs | hs := (add_nonneg h₁ h₂).eq_or_lt
  · rw [← hs, div_zero, mul_zero, zero_mul]
    positivity
  · rw [mul_assoc, mul_assoc, div_mul_eq_mul_div, mul_div_assoc', div_le_iff₀ hs]
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hM h₂) (by positivity : 0 ≤ 2 * ϱ₁ + ϱ₂)) h₂]

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceOperators MultiscaleAverages RetainedSmallField
  RetainedVariational PairConcrete LatticePaths BlockHolonomies PairTerms RegularAverages
  RelativeAverage Transports

variable {N : ℕ} {G : GaugeGroup N}

/-! ### Locality -/

/-- **The covariant difference of a `1`-form at a bond** (Core `def:differences`) reads the
configuration at the bond and the component of the form at its two ends. -/
theorem Transports.gradU_congr {n : ℕ} [NeZero n] {V V' : Config N n} {B B' : Form1 N n}
    {μ ν : Fin 4} {x : Site n} (hV : V ν x = V' ν x) (h₀ : B μ x = B' μ x)
    (h₁ : B μ (x + unit n ν) = B' μ (x + unit n ν)) (a : ℂ) :
    gradU a V B (ν, μ) x = gradU a V' B' (ν, μ) x := by
  simp only [gradU, Dfw, hV, h₀, h₁]

/-- **The remainder `r₁` at a site** (Supplement `eq:moved-average-field`) reads the gauge field in
the collar of the site. -/
theorem MultiscaleAverages.firstRemainder_congr_of_collar {h m k : ℕ}
    (hn : 4 * h + 2 ≤ nn h m (k + 1) 0) {U U' : Config N (nn h m (k + 1) 0)}
    {Y : Finset (Site (nn h m (k + 1) 0))} (hU : WilsonLoop.EqOnBondsIn Y U U')
    {y : Site (nn h m (k + 1) 1)}
    (hY : ∀ x, Blocks.dinf x (up h m (k + 1) 0 y) ≤ 6 * (2 * h + 1) → x ∈ Y) (a : ℂ)
    (Z : Form1 N (nn h m (k + 1) 0)) (μ : Fin 4) :
    firstRemainder U a Z μ (y.cast (nn_succ_succ h m k 0)) =
      firstRemainder U' a Z μ (y.cast (nn_succ_succ h m k 0)) := by
  have hmem {z} (hz : InBoxB (up h m (k + 1) 0 y) h μ z) : z ∈ Y := hY z <|
    (WilsonLoop.mem_siteBox.1 (mem_siteBox_of_mem_boxR_union_cPlus (ν := μ) (Or.inl (mem_of_inBox
      (regB_subset_boxR _ _) (regB_cPlus_subset_boxR _ _) hz)))).trans (by omega)
  rw [firstRemainder_apply, firstRemainder_apply, Crem_congr hn
    (fun i z hz ↦ hU (i, z) (WilsonLoop.mem_bondsIn.2 ⟨hmem hz.1, hmem hz.2⟩)) fun _ _ _ ↦ rfl]

/-- **The first average at a bond** (Core `def:average`) reads the gauge field in the collar of its
first site. -/
theorem MultiscaleAverages.firstAverage_congr_of_collar {h m k : ℕ}
    (hn : 4 * h + 2 ≤ nn h m (k + 1) 0) {U U' : Config N (nn h m (k + 1) 0)}
    {Y : Finset (Site (nn h m (k + 1) 0))} (hU : WilsonLoop.EqOnBondsIn Y U U')
    {y : Site (nn h m (k + 1) 1)}
    (hY : ∀ x, Blocks.dinf x (up h m (k + 1) 0 y) ≤ 6 * (2 * h + 1) → x ∈ Y) (ν : Fin 4) :
    firstAverage (fun _ ↦ True) (fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) U ν
        (y.cast (nn_succ_succ h m k 0)) =
      firstAverage (fun _ ↦ True) (fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) U' ν
        (y.cast (nn_succ_succ h m k 0)) := by
  have e (V : Config N (nn h m (k + 1) 0)) :
      firstAverage (fun _ ↦ True) (fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) V ν
        (y.cast (nn_succ_succ h m k 0)) = avgM V (up h m (k + 1) 0 y) ν h := by
    rw [firstAverage, Config.cast_apply_cast, Mcfg_LogM]
  rw [e, e, avgM_congr_of_collar hn hU hY]

namespace WilsonLoop

/-- **A supremum bound on the cells in `X` is a Hölder bound** (Core `eq:holder`), for a
configuration which is unitary on the bonds of `X`: the shortest paths of the pairs run in `X`. -/
theorem HolderBoundOn.of_norm_le_on_cells {n : ℕ} [NeZero n] {U : Config N n} {X : Finset (Site n)}
    (hU : ∀ b ∈ bondsIn X, IsU (U b.1 b.2)) {s : ℕ} (hn : 4 * s < n) {ι : Type*}
    {cell : ι → Set (Fin 4 → ℤ)} (hcell : ∀ i, (0 : Fin 4 → ℤ) ∈ cell i) {f : ι → Form0 N n}
    {b β : ℝ} (hb : 0 ≤ b) (hβ : 0 ≤ β)
    (hf : ∀ i x, (∀ z ∈ cell i, ofs x z ∈ X) → ‖f i x‖ ≤ b) :
    HolderBoundOn U X X s cell f (2 * b * (s : ℝ) ^ β) β := by
  classical
  set V : Config N n := fun μ x ↦ if (μ, x) ∈ bondsIn X then U μ x else 1
  have hV : V.IsGaugeField := fun μ x ↦ by
    by_cases hx : (μ, x) ∈ bondsIn X
    · simpa [V, hx, IsU] using hU _ hx
    · simp [V, hx]
  set g : ι → Form0 N n := fun i x ↦ if ∀ z ∈ cell i, ofs x z ∈ X then f i x else 0
  have hg (i x) : ‖g i x‖ ≤ b := by
    by_cases hx : ∀ z ∈ cell i, ofs x z ∈ X
    · simpa only [g, ite_eq_left hx] using hf i x hx
    · simpa only [g, ite_eq_right hx, norm_zero] using hb
  exact ((HolderBoundOn.of_norm_le hV hβ (fun i x _ ↦ hg i x) fun i x _ ↦ hg i x).congr_fun
    fun i x hx ↦ (ite_eq_left hx).symm).congr (fun b hb ↦ ite_eq_left hb) hn hcell

/-! ### The number of a form on a line -/

/-- **The number `t‖A‖_∞ + t²‖∇_U A‖_∞` on the line `A₁ + w A₂`** (Supplement, the proof of
`lem:regular-averages`(iii)). -/
theorem fieldNumber_add_smul_le {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))}
    {U : Config N (SequenceAverages.N0 S)} {Z₁ Z₂ : Form1 N (SequenceAverages.N0 S)}
    {t ϱ₁ ϱ₂ : ℝ} (ht : 0 ≤ t) (h₁ : t * sup1On S X Z₁ + t ^ 2 * supGradOn S X U Z₁ ≤ ϱ₁)
    (h₂ : t * sup1On S X Z₂ + t ^ 2 * supGradOn S X U Z₂ ≤ ϱ₂) (w : ℂ) :
    t * sup1On S X (Z₁ + w • Z₂) + t ^ 2 * supGradOn S X U (Z₁ + w • Z₂) ≤ ϱ₁ + ‖w‖ * ϱ₂ := by
  have hs : sup1On S X (Z₁ + w • Z₂) ≤ sup1On S X Z₁ + ‖w‖ * sup1On S X Z₂ :=
    (supOn_add_le (fun q : Fin 4 × Site (SequenceAverages.N0 S) ↦ Z₁ q.1 q.2)
      fun q ↦ w • Z₂ q.1 q.2).trans (add_le_add_right (supOn_smul_le w _) _)
  have hg : supGradOn S X U (Z₁ + w • Z₂) ≤ supGradOn S X U Z₁ + ‖w‖ * supGradOn S X U Z₂ := by
    simp only [supGradOn, gradU_add_smul]
    exact (supOn_add_le _ _).trans (add_le_add_right (supOn_smul_le w _) _)
  have hw := mul_le_mul_of_nonneg_left h₂ (norm_nonneg w)
  have hs' := mul_le_mul_of_nonneg_left hs ht
  have hg' := mul_le_mul_of_nonneg_left hg (sq_nonneg t)
  linarith


/-! ### The remainder at the sites of a domain -/

namespace IsRegularAverageSetting

variable {A : SeqDom} {s : A.IsLocalShift} {j : ℕ} {X : Set (Tor (ellT A.L A.mT))}
  {U U' : Config N (SequenceAverages.N0 s.fine)} {αr : ℝ}

/-- The plaquettes of the setting in the units of `T^{(0)}`: `α_r (a_{-1}/a_j)² ≤ α_r a₀/a_j`. -/
private theorem plaqBound_le (hα : 0 ≤ αr) :
    αr / ((A.L : ℝ) ^ (j + 1)) ^ 2 ≤ αr * (a0 A / sp A.L A.k j) := by
  have hL : (1 : ℝ) ≤ A.L := by exact_mod_cast A.Lpos
  rw [A.a0_div_sp, div_eq_mul_inv, ← pow_mul]
  exact mul_le_mul_of_nonneg_left
    (inv_anti₀ (by positivity) (pow_le_pow_right₀ hL (by omega))) hα

/-- `a₀ ≤ a_j`. -/
private theorem a0_le_sp : a0 A ≤ sp A.L A.k j :=
  le_mul_of_one_le_left (a0_pos A).le (one_le_pow₀ (by exact_mod_cast A.Lpos))

/-- The two boxes of a bond from a site of `X` and of its translate, which the remainder reads
(Supplement `lem:moved-average`(iii)), lie in the collar of `X`. -/
private theorem mem_plusCollar_of_mem_boxes {y : Site (nn (hS A) A.mT (A.k + 1) 1)}
    (hy : y ∈ coarseSites A X) {μ ν : Fin 4} {z : Site (SequenceAverages.N0 s.fine)}
    (hz : z ∈ Set.union (boxR (up (hS A) A.mT (A.k + 1) 0 y) (loD (hS A)) (hiD (hS A) μ μ))
      (boxR (cPlus (up (hS A) A.mT (A.k + 1) 0 y) ν (hS A)) (loD (hS A)) (hiD (hS A) μ μ))) :
    z ∈ plusCollar s X :=
  mem_plusCollar_of_dinf_up_le hy
    ((mem_siteBox.1 (mem_siteBox_of_mem_boxR_union_cPlus hz)).trans (by omega))

/-- The average `M(U)` at a bond from a site of `X` reads `U` on the bonds of the collar. -/
theorem twoRunAverage_congr (hU : EqOnBondsIn (plusCollar s X) U U')
    {y : Site (SequenceAverages.N0 A)} (hy : y ∈ fineSet A X) (ν : Fin 4) :
    s.twoRunAverage U ν y = s.twoRunAverage U' ν y := by
  obtain ⟨y, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS A) A.mT A.k 0) y
  exact firstAverage_congr_of_collar (four_mul_hS_add_two_le_nn s.fine A.k.succ_pos) hU
    (fun _ hx ↦ mem_plusCollar_of_dinf_up_le (mem_coarseSites.2 hy) hx) ν

/-- The remainder `r₁` at a site of `X` reads `U` on the bonds of the collar. -/
theorem firstRemainder_congr (hU : EqOnBondsIn (plusCollar s X) U U')
    {y : Site (SequenceAverages.N0 A)} (hy : y ∈ fineSet A X) (a : ℂ)
    (Z : Form1 N (SequenceAverages.N0 s.fine)) (μ : Fin 4) :
    firstRemainder U a Z μ y = firstRemainder U' a Z μ y := by
  obtain ⟨y, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS A) A.mT A.k 0) y
  exact firstRemainder_congr_of_collar (four_mul_hS_add_two_le_nn s.fine A.k.succ_pos) hU
    (fun _ hx ↦ mem_plusCollar_of_dinf_up_le (mem_coarseSites.2 hy) hx) a Z μ

section Sizes

variable {Z : Form1 N (SequenceAverages.N0 s.fine)} {t ϱ : ℝ}

/-- The number of a form on `X⁺` bounds its values at the bonds of the collar. -/
private theorem mul_norm_le (ht : 0 ≤ t) (hZ : t * sup1On s.fine (plusDomain A X) Z +
      t ^ 2 * supGradOn s.fine (plusDomain A X) U Z ≤ ϱ) {i : Fin 4}
    {z : Site (SequenceAverages.N0 s.fine)} (hz : z ∈ plusCollar s X)
    (hz' : z + unit _ i ∈ plusCollar s X) : t * ‖Z i z‖ ≤ ϱ := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ ht) ((le_add_of_nonneg_right
    (mul_nonneg (sq_nonneg t) (supOn_nonneg fun _ ↦ norm_nonneg _))).trans hZ)
  exact le_supOn (a := (i, z)) (f := fun q : Fin 4 × Site (SequenceAverages.N0 s.fine) ↦
    ‖Z q.1 q.2‖) ⟨plusCollar_subset hz, plusCollar_subset hz'⟩

/-- The number of a form on `X⁺` bounds its covariant differences at the plaquettes of the collar,
for a gauge field which agrees with `U` there. -/
private theorem sq_mul_norm_gradU_le (hU : EqOnBondsIn (plusCollar s X) U U') (ht : 0 ≤ t)
    (hZ : t * sup1On s.fine (plusDomain A X) Z +
      t ^ 2 * supGradOn s.fine (plusDomain A X) U Z ≤ ϱ) {κ i : Fin 4}
    {z : Site (SequenceAverages.N0 s.fine)}
    (hz : PlaqIn (plusCollar s X : Set (Site (SequenceAverages.N0 s.fine))) κ i z) :
    t ^ 2 * ‖gradU (aC s.fine) U' Z (κ, i) z‖ ≤ ϱ := by
  rw [← gradU_congr (hU (κ, z) (mem_bondsIn.2 ⟨hz.1, hz.2.1⟩)) rfl rfl]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)) ((le_add_of_nonneg_left
    (mul_nonneg ht (supOn_nonneg fun _ ↦ norm_nonneg _))).trans hZ)
  exact le_supOn (a := (κ, i, z))
    (f := fun q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 s.fine) ↦
      ‖gradU (aC s.fine) U Z (q.1, q.2.1) q.2.2‖) (plaqIn_mono s.fine plusCollar_subset hz)

end Sizes

/-- The number of a form on `X⁺` is nonnegative. -/
private theorem fieldNumber_nonneg {S : SeqDom} {Y : Set (Tor (ellT S.L S.mT))}
    {V : Config N (SequenceAverages.N0 S)} {Z : Form1 N (SequenceAverages.N0 S)} {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ t * sup1On S Y Z + t ^ 2 * supGradOn S Y V Z :=
  add_nonneg (mul_nonneg ht (supOn_nonneg fun _ ↦ norm_nonneg _))
    (mul_nonneg (sq_nonneg t) (supOn_nonneg fun _ ↦ norm_nonneg _))

variable [NeZero N]

/-- **The remainder `r₁` at a site of `X` is holomorphic** (Supplement `lem:regular-averages`(iii),
Core `prop:relative-average`(i)) at the forms `A` with `a_j‖A‖_∞ + a_j²‖∇_U A‖_∞` on `X⁺` below the
radius `movedAverageRadius`. -/
theorem differentiableAt_firstRemainder (hset : IsRegularAverageSetting G s j X U αr)
    (hG : IsClosed G.mats) (hα : αr ≤ movedAverageRadius G hG (hS A))
    {Z : Form1 N (SequenceAverages.N0 s.fine)} {ϱ : ℝ}
    (hZ : sp A.L A.k j * sup1On s.fine (plusDomain A X) Z +
      sp A.L A.k j ^ 2 * supGradOn s.fine (plusDomain A X) U Z ≤ ϱ)
    (hϱ : ϱ < movedAverageRadius G hG (hS A)) {y : Site (SequenceAverages.N0 A)}
    (hy : y ∈ fineSet A X) (μ : Fin 4) :
    DifferentiableAt ℂ (fun W ↦ firstRemainder U (aC s.fine) W μ y) Z := by
  classical
  obtain ⟨_, _, -, -, H⟩ := exists_movedAverageAt_of_restrictF G hG (hS A)
    (SFBounds.one_le_hS A A.three_le_L) le_rfl
  obtain ⟨U', hU, R⟩ := hset.exists_isRegularAverage
  obtain ⟨y, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS A) A.mT A.k 0) y
  have hy' : y ∈ coarseSites A X := mem_coarseSites.2 hy
  have ht : 0 < sp A.L A.k j := Lattices.sp_pos A.Lpos j
  have hmem {z} (hz : InBoxB (up (hS A) A.mT (A.k + 1) 0 y) (hS A) μ z) : z ∈ plusCollar s X :=
    mem_plusCollar_of_mem_boxes (ν := μ) hy'
      (Or.inl (mem_of_inBox (regB_subset_boxR _ _) (regB_cPlus_subset_boxR _ _) hz))
  have hsmall : ‖restrictF ((a0 s.fine : ℂ) • Z)
      (InBoxB (up (hS A) A.mT (A.k + 1) 0 y) (hS A) μ)‖ ≤ ϱ := by
    refine norm_restrictF_box_le ((fieldNumber_nonneg ht.le).trans hZ) fun i z hz ↦ ?_
    rw [Pi.smul_apply, Pi.smul_apply, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (a0_pos s.fine).le]
    exact (mul_le_mul_of_nonneg_right (s.a0_fine_le_sp j) (norm_nonneg _)).trans
      (mul_norm_le ht.le hZ (hmem hz.1) (hmem hz.2))
  have hω := (plaqBound_le hset.nonneg (A := A) (j := j)).trans
    ((mul_le_of_le_one_right hset.nonneg ((div_le_one ht).2 a0_le_sp)).trans hα)
  have hd := (H (m := A.mT) (k := A.k) (A.one_le_mT.trans (Nat.le_add_right _ _)) U' R.isGField
    _ _ R.plaq_le hω (a0 s.fine) _ (a0_pos s.fine) ht Z μ y (hsmall.trans_lt hϱ)
    fun z hz ↦ mem_plusCollar_of_mem_boxes (ν := μ) hy' (Or.inl hz)).diff
  exact hd.congr_of_eventuallyEq (.of_forall fun W ↦ firstRemainder_congr hU hy _ W μ)

end IsRegularAverageSetting

/-- **The remainder `r₁(A)` at the sites of `X`** (Supplement `lem:regular-averages`(iii), from
`lem:moved-average`(iii)): there are `c > 0` and `C ≥ 0`, which depend on `G` and `h` only, such
that in the setting of `lem:regular-averages` with `α_r ≤ c` and `L = 2h + 1`, for a form `A` with
`a_j‖A‖_∞ + a_j²‖∇_U A‖_∞ ≤ ϱ ≤ c` on `X⁺`, at every site `y` of `X` the average `M(U)` is unitary
at the bonds from `y`, `a_j ‖r₁(A)‖ ≤ C (a₀/a_j) ϱ²`, and `a_j² ‖∇_ν r₁(A)‖ ≤ C (a₀/a_j) ϱ²` if
`y + a₀e_ν` is a site of `X`. -/
theorem exists_norm_firstRemainder_le_of_setting [NeZero N] (G : GaugeGroup N)
    (hG : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {A : SeqDom} {s : A.IsLocalShift}, hS A = h →
      ∀ {j : ℕ} {X : Set (Tor (ellT A.L A.mT))} {U : Config N (SequenceAverages.N0 s.fine)}
        {αr : ℝ}, IsRegularAverageSetting G s j X U αr → αr ≤ c →
      ∀ {Z : Form1 N (SequenceAverages.N0 s.fine)} {ϱ : ℝ},
        sp A.L A.k j * sup1On s.fine (plusDomain A X) Z +
          sp A.L A.k j ^ 2 * supGradOn s.fine (plusDomain A X) U Z ≤ ϱ → ϱ ≤ c →
      ∀ y ∈ fineSet A X, ∀ μ ν : Fin 4,
        IsU (s.twoRunAverage U ν y) ∧
        sp A.L A.k j * ‖firstRemainder U (aC s.fine) Z μ y‖ ≤
          C * (a0 A / sp A.L A.k j) * ϱ ^ 2 ∧
        (y + unit _ ν ∈ fineSet A X →
          sp A.L A.k j ^ 2 *
            ‖gradU (aC A) (s.twoRunAverage U) (firstRemainder U (aC s.fine) Z) (ν, μ) y‖ ≤
          C * (a0 A / sp A.L A.k j) * ϱ ^ 2) := by
  obtain ⟨c, C, hc, hC, H⟩ := exists_norm_grad_firstRemainder_le G hG h hh
  refine ⟨c, C, hc, hC, ?_⟩
  rintro A s rfl j X U αr hset hαc Z ϱ hZ hϱc y hy μ ν
  obtain ⟨U', hU, R⟩ := hset.exists_isRegularAverage
  obtain ⟨y, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS A) A.mT A.k 0) y
  have hy' : y ∈ coarseSites A X := mem_coarseSites.2 hy
  have ht : 0 < sp A.L A.k j := Lattices.sp_pos A.Lpos j
  have ha := a0_pos s.fine
  have hϱ : 0 ≤ ϱ := (IsRegularAverageSetting.fieldNumber_nonneg ht.le).trans hZ
  have hq : 0 < a0 A / sp A.L A.k j := div_pos (a0_pos A) ht
  have hLa : ((2 * hS A + 1 : ℕ) : ℝ) * a0 s.fine = a0 A := by
    rw [← L_eq A]
    exact s.L_mul_a0_fine
  have hbox {z} (hz : z ∈ Set.union
      (boxR (up (hS A) A.mT (A.k + 1) 0 y) (loD (hS A)) (hiD (hS A) μ μ))
      (boxR (cPlus (up (hS A) A.mT (A.k + 1) 0 y) ν (hS A)) (loD (hS A)) (hiD (hS A) μ μ))) :
      z ∈ plusCollar s X := IsRegularAverageSetting.mem_plusCollar_of_mem_boxes hy' hz
  obtain ⟨b₀, b₁, b₂⟩ := H (m := A.mT) (k := A.k) (A.one_le_mT.trans (Nat.le_add_right _ _))
    U' R.isGField (a0 s.fine) (sp A.L A.k j) ϱ _ ha
    (hLa.trans_le IsRegularAverageSetting.a0_le_sp) hϱ
    ((mul_le_of_le_one_left hϱ ((div_le_one ht).2 (s.a0_fine_le_sp j))).trans hϱc)
    ((IsRegularAverageSetting.plaqBound_le hset.nonneg).trans
      (by rw [hLa]; exact mul_le_mul_of_nonneg_right hαc hq.le)) Z μ ν y
    (R.plaq_le.mono (fun z hz ↦ hbox hz) le_rfl)
    (fun i z hz hz' ↦ IsRegularAverageSetting.mul_norm_le ht.le hZ (hbox hz) (hbox hz'))
    fun i z hz ↦ IsRegularAverageSetting.sq_mul_norm_gradU_le hU ht.le hZ
      (PlaqIn.swap ⟨hbox hz.1, hbox hz.2.1, hbox hz.2.2.1, hbox hz.2.2.2⟩)
  -- The factor `L⁻²` of `lem:moved-average`(iii) is at most `1`.
  have hfac : C * ((2 * hS A + 1 : ℕ) : ℝ)⁻¹ ^ 2 *
      (((2 * hS A + 1 : ℕ) : ℝ) * a0 s.fine / sp A.L A.k j) * ϱ ^ 2 ≤
      C * (a0 A / sp A.L A.k j) * ϱ ^ 2 := by
    rw [hLa]
    gcongr
    exact mul_le_of_le_one_right hC (pow_le_one₀ (by positivity)
      (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos _)))
  have hM := IsRegularAverageSetting.twoRunAverage_congr hU hy ν
  have hr := IsRegularAverageSetting.firstRemainder_congr hU hy (aC s.fine) Z μ
  refine ⟨by rw [hM]; exact b₀, (congrArg (sp A.L A.k j * ‖·‖) hr).trans_le (b₁.trans hfac),
    fun hν ↦ ?_⟩
  have hr' := IsRegularAverageSetting.firstRemainder_congr hU hν (aC s.fine) Z μ
  have e := gradU_congr hM hr hr' (aC A)
  rw [s.aC_eq_mul_aC_fine] at e ⊢
  exact (congrArg (sp A.L A.k j ^ 2 * ‖·‖) e).trans_le (b₂.trans hfac)

/-! ### The difference of the remainders -/

/-- **The three numbers of a form from its values and its covariant differences on `X`**
(Supplement, the proof of `lem:regular-averages`(iii)): if `a_j‖A‖` and `a_j²‖∇_V A‖` are at most
`B` at the bonds and the cells of `X`, and `V` is unitary at the bonds of `X`, then the three
numbers of `A` are at most `2 L^{jβ} B`, since the distance of two sites is at least `a₀`. -/
theorem fieldBounds_of_norm_le {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))} {j : ℕ} (hj : j ≤ S.k)
    {V : Config N (SequenceAverages.N0 S)} {A : Form1 N (SequenceAverages.N0 S)} {β B : ℝ}
    (hβ : 0 ≤ β) (hB : 0 ≤ B) (hV : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, IsU (V μ x))
    (hA : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, ‖A μ x‖ ≤ B / sp S.L S.k j)
    (hD : ∀ μ ν x, PlaqIn (fineSet S X) μ ν x →
      ‖gradU (aC S) V A (μ, ν) x‖ ≤ B / sp S.L S.k j ^ 2) :
    FieldBounds S X j V β (2 * ((S.L : ℝ) ^ j) ^ β * B) A := by
  have ht : 0 < sp S.L S.k j := Lattices.sp_pos S.Lpos j
  have hL : (1 : ℝ) ≤ (S.L : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hB' : B ≤ 2 * ((S.L : ℝ) ^ j) ^ β * B :=
    le_mul_of_one_le_left hB (by linarith [Real.one_le_rpow hL hβ])
  have hX : fineSet S X = Site.cast rfl '' (finFine S X : Set (Site (SequenceAverages.N0 S))) := by
    ext x
    simp
  refine ⟨le_trans ?_ hB', le_trans ?_ hB', ?_⟩
  · rw [← le_div_iff₀' ht]
    exact (supOn_le_iff (by positivity)).2 fun q hq ↦ hA q.1 q.2 hq
  · rw [← le_div_iff₀' (by positivity)]
    exact (supOn_le_iff (by positivity)).2 fun q hq ↦ hD q.1 q.2.1 q.2.2 hq
  · rw [← le_div_iff₀' (by positivity)]
    have h := HolderBoundOn.of_norm_le_on_cells (X := finFine S X) (s := S.L ^ j) (β := β)
      (b := B / sp S.L S.k j ^ 2) (f := gradU (aC S) V A)
      (cell := fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2)
      (fun b hb ↦ hV b.1 b.2 (by simpa [bondsOf] using mem_bondsIn.1 hb))
      (by
        rw [SequenceAverages.N0_eq]
        exact Scales.four_mul_pow_lt_size ⟨S.L, S.L_odd, S.three_le_L, S.k, S.mT, S.one_le_mT⟩ hj)
      (fun i ↦ zero_mem_plaqCell i.1 i.2) (by positivity) hβ
      fun i x hx ↦ hD i.1 i.2 x (by
        have := plaqIn_coe_iff.2 (plaqCorners_subset_of_forall_plaqCell hx)
        simpa [PlaqIn] using this)
    refine holderGradOn_cast_le (h := rfl) hX (by positivity) (h.mono_const (le_of_eq ?_))
    rw [Nat.cast_pow]
    ring

/-- **Supplement `lem:regular-averages`(iii)**: the numbers `C ≥ 1`, `c ∈ (0, 1]` exist, depending
on `L` and `G` only. -/
theorem exists_regularAverageRemainderBounds [NeZero N] [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (L : ℕ) :
    ∃ C c : ℝ, 1 ≤ C ∧ c ∈ Ioc (0 : ℝ) 1 ∧ RegularAverageRemainderBounds G L C c := by
  have hG := G.isClosed_mats
  by_cases hL : 3 ≤ L
  swap
  · exact ⟨1, 1, le_rfl, ⟨one_pos, le_rfl⟩, fun {A} _ hA ↦ absurd (hA ▸ A.three_le_L) hL⟩
  obtain ⟨c, C, hc, hC, H⟩ :=
    exists_norm_firstRemainder_le_of_setting G hG ((L - 1) / 2) (by omega)
  have hr := movedAverageRadius_pos G hG ((L - 1) / 2)
  refine ⟨1 + 8 * C, min 1 (min c (movedAverageRadius G hG ((L - 1) / 2) / 2)), by linarith,
    ⟨by positivity, min_le_left _ _⟩, ?_⟩
  rintro A s rfl j X U αr hset hαc β hβ Z₁ Z₂ ϱ₁ ϱ₂ hZ₁ hZ₂ hϱc
  simp only [le_min_iff] at hαc hϱc
  have ht : 0 < sp A.L A.k j := Lattices.sp_pos A.Lpos j
  have h₁ : 0 ≤ ϱ₁ := (IsRegularAverageSetting.fieldNumber_nonneg ht.le).trans hZ₁
  have h₂ : 0 ≤ ϱ₂ := (IsRegularAverageSetting.fieldNumber_nonneg ht.le).trans hZ₂
  have hq : 0 < a0 A / sp A.L A.k j := div_pos (a0_pos A) ht
  have hline (w : ℂ) (hw : ϱ₁ + ‖w‖ * ϱ₂ ≤ 2 * ϱ₁ + ϱ₂) :=
    (fieldNumber_add_smul_le ht.le hZ₁ hZ₂ w).trans hw
  -- The bound of a number of the difference, by the lemma of Schwarz on the line `Z₁ + w Z₂`.
  have key {τ : ℝ} (hτ : 0 < τ)
      {f : Form1 N (SequenceAverages.N0 s.fine) → Matrix (Fin N) (Fin N) ℂ}
      (hf : ∀ {Z ϱ}, sp A.L A.k j * sup1On s.fine (plusDomain A X) Z +
          sp A.L A.k j ^ 2 * supGradOn s.fine (plusDomain A X) U Z ≤ ϱ → ϱ = 2 * ϱ₁ + ϱ₂ →
        DifferentiableAt ℂ f Z ∧ τ * ‖f Z‖ ≤ C * (a0 A / sp A.L A.k j) * ϱ ^ 2) :
      ‖f (Z₁ + Z₂) - f Z₁‖ ≤ 4 * (C * (a0 A / sp A.L A.k j)) * (2 * ϱ₁ + ϱ₂) * ϱ₂ / τ := by
    have h := Complex.norm_sub_le_of_norm_le_sq (f := fun w : ℂ ↦ f (Z₁ + w • Z₂))
      (M := C * (a0 A / sp A.L A.k j) / τ) h₁ h₂ (by positivity)
      (fun w hw ↦ (hf (hline w hw) rfl).1.comp w
        (by fun_prop : DifferentiableAt ℂ (fun w : ℂ ↦ Z₁ + w • Z₂) w))
      fun w hw ↦ by
        rw [div_mul_eq_mul_div, le_div_iff₀' hτ]
        exact (hf (hline w hw) rfl).2
    simp only [one_smul, zero_smul, add_zero] at h
    exact h.trans_eq (by ring)
  have hd {Z ϱ} (hZ : sp A.L A.k j * sup1On s.fine (plusDomain A X) Z +
      sp A.L A.k j ^ 2 * supGradOn s.fine (plusDomain A X) U Z ≤ ϱ) (hϱ : ϱ = 2 * ϱ₁ + ϱ₂) {y}
      (hy : y ∈ fineSet A X) (μ : Fin 4) :
      DifferentiableAt ℂ (fun W ↦ firstRemainder U (aC s.fine) W μ y) Z :=
    hset.differentiableAt_firstRemainder hG (hαc.2.2.trans (half_le_self hr.le)) hZ
      (hϱ.trans_lt (hϱc.2.2.trans_lt (half_lt_self hr))) hy μ
  have hb {Z ϱ} (hZ : sp A.L A.k j * sup1On s.fine (plusDomain A X) Z +
      sp A.L A.k j ^ 2 * supGradOn s.fine (plusDomain A X) U Z ≤ ϱ) (hϱ : ϱ = 2 * ϱ₁ + ϱ₂) :=
    H rfl hset hαc.2.1 hZ (hϱ.trans_le hϱc.2.1)
  have hB : 0 ≤ 4 * (C * (a0 A / sp A.L A.k j)) * (2 * ϱ₁ + ϱ₂) * ϱ₂ := by positivity
  refine (fieldBounds_of_norm_le hset.le_k hβ.1.le hB ?_ ?_ ?_).of_le ?_
  · exact fun μ x hx ↦ (hb (hline 0 (by simpa using by linarith)) rfl x hx.1 μ μ).1
  · exact fun μ x hx ↦ key ht (f := fun W ↦ firstRemainder U (aC s.fine) W μ x)
      fun hZ hϱ ↦ ⟨hd hZ hϱ hx.1 μ, (hb hZ hϱ x hx.1 μ μ).2.1⟩
  · intro ν μ x hx
    have e := congrFun (congrFun (map_sub (gradULinearMap (aC A) (s.twoRunAverage U))
      (firstRemainder U (aC s.fine) (Z₁ + Z₂)) (firstRemainder U (aC s.fine) Z₁)) (ν, μ)) x
    refine (congrArg norm e).trans_le (key (pow_pos ht 2) (f := fun W ↦
      gradU (aC A) (s.twoRunAverage U) (firstRemainder U (aC s.fine) W) (ν, μ) x)
      fun hZ hϱ ↦ ⟨?_, (hb hZ hϱ x hx.1 μ ν).2.2 hx.2.1⟩)
    exact (((SFBounds.AdCLM _).differentiableAt.comp _ (hd hZ hϱ hx.2.1 μ)).sub
      (hd hZ hϱ hx.1 μ)).const_smul (aC A)⁻¹
  · rw [← A.a0_div_sp_mul_rpow]
    have h₃ : 0 ≤ a0 A / sp A.L A.k j * ((A.L : ℝ) ^ j) ^ β * (2 * ϱ₁ + ϱ₂) * ϱ₂ := by positivity
    linarith

end WilsonLoop

end CoreLean
