module

public import CoreLean.WilsonLoop.Core.BondLiftCovariance
public import CoreLean.WilsonLoop.Core.LiftLevels
public import CoreLean.WilsonLoop.Core.LiftVariation

/-!
# The covariant variation of the composite lift

Core, the proof of `lem:cut-source-size` ("`‖𝓛*‖`"): for a configuration `U = e^{iX}` whose exponents have the size `rL^{-j}` and differences of the size `rL^{-2j}`, the composite lift from the lattice `T^{(j)}` to the fine lattice increases the sum of the norms by at most a factor `CL^{4j}`, and its covariant variation along the faces is at most `CL^{3j}` times the sum of the norms.

* `MultiscaleAverages.exists_stepLift_gauge_variation_le`: one step at the gauge transform of a slowly varying configuration.
* `MultiscaleAverages.exists_compLift_variation_le`: the composite lift.
-/

@[expose] public section

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

theorem norm_Ad_le_one_add [NeZero N] {u : GLN} {e : ℝ} (hu : ‖(u : Mat) - 1‖ ≤ e) (he : e ≤ 1 / 2) (Z : Mat) : ‖Ad u Z‖ ≤ (1 + 4 * e) * ‖Z‖ := by
  have h₁ := WilsonLoop.norm_Ad_sub_le_of_near he hu Z
  have h₂ := norm_le_norm_add_norm_sub' (Ad u Z) Z
  linarith only [h₁, h₂]

/-- The sum of the norms changes by a factor near `1` under a gauge transformation near `1`. -/
theorem formSum_AdF1_le [NeZero N] {n : ℕ} [NeZero n] {u : Site n → GLN} {e : ℝ} (hu : ∀ z, ‖(u z : Mat) - 1‖ ≤ e) (he : e ≤ 1 / 2) (B : Form1 N n) : formSum (AdF1 u B) ≤ (1 + 4 * e) * formSum B := by
  unfold formSum
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun μ _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun z _ ↦ norm_Ad_le_one_add (hu z) he (B μ z)

/-- The covariant difference of a gauge transform is the gauge transform of the covariant difference. -/
theorem Ad_gauge_sub {n : ℕ} [NeZero n] (V : Config N n) (u : Site n → GLN) (B : Form1 N n) (μ ν : Fin 4) (z : Site n) :
    Ad (V.gauge u ν z) (AdF1 u B μ (z + unit n ν)) - AdF1 u B μ z = Ad (u z) (Ad (V ν z) (B μ (z + unit n ν)) - B μ z) := by
  rw [Ad_sub, ← Ad_mul, AdF1, AdF1, ← Ad_mul, Config.gauge]
  congr 2
  group

/-- **The covariant variation under a gauge transformation near `1`**, in both directions. -/
theorem covVariation_gauge_le [NeZero N] {n : ℕ} [NeZero n] (V : Config N n) {u : Site n → GLN} {e : ℝ} (hu : ∀ z, ‖(u z : Mat) - 1‖ ≤ e ∧ ‖(((u z)⁻¹ : GLN) : Mat) - 1‖ ≤ e) (he : e ≤ 1 / 2) (B : Form1 N n) :
    covVariation (V.gauge u) (AdF1 u B) ≤ (1 + 4 * e) * covVariation V B ∧ covVariation V B ≤ (1 + 4 * e) * covVariation (V.gauge u) (AdF1 u B) := by
  unfold covVariation
  refine ⟨?_, ?_⟩
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun μ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ν _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    rw [Ad_gauge_sub]
    exact norm_Ad_le_one_add (hu z).1 he _
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun μ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ν _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    rw [Ad_gauge_sub]
    have h₁ := norm_Ad_le_one_add (hu z).2 he (Ad (u z) (Ad (V ν z) (B μ (z + unit n ν)) - B μ z))
    rwa [Ad_inv_Ad] at h₁

namespace MultiscaleAverages

open LatticePaths BlockPaths AxialReference RelativeAverage RetainedUnit AverageHolo

/-- **One step of the lift at the gauge transform of a slowly varying configuration** (Core, `lem:cut-source-size`): the bounds of `exists_stepLift_variation_le`, with a gauge transformation within `e` of `1`. -/
theorem exists_stepLift_gauge_variation_le [NeZero N] (h : ℕ) : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ}, j < k → 4 * h + 4 ≤ nn h m k j → ∀ (B : Form1 N (nn h m k j)) (g : Site (nn h m k j) → GLN) {e δ : ℝ}, ‖B‖ ≤ e → (∀ ν κ z, ‖B ν (z + unit _ κ) - B ν z‖ ≤ δ) →
    (∀ z, ‖(g z : Mat) - 1‖ ≤ e ∧ ‖(((g z)⁻¹ : GLN) : Mat) - 1‖ ≤ e) → e ≤ c → δ ≤ c → ∀ Λ : Form1 N (nn h m k (j + 1)),
      formSum (stepLift h m k j ((UX B).gauge g) Λ) ≤ (1 + C * e) * ((2 * h + 1 : ℕ) : ℝ) ^ 4 * formSum Λ ∧
      covVariation ((UX B).gauge g) (stepLift h m k j ((UX B).gauge g) Λ) ≤ (1 + C * e) * ((2 * h + 1 : ℕ) : ℝ) ^ 3 * covVariation (Mcfg h m k (fun _ ↦ True) logM j ((UX B).gauge g)) Λ + C * (δ + e ^ 2) * formSum Λ := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hstep⟩ := exists_stepLift_variation_le (N := N) h
  refine ⟨min (min c₁ (1 / 4)) (1 / (65536 * (h + 1))), 24 + 25 * C₁, by positivity, by positivity, fun {m k j} hj hn B g e δ hB hδ hg hec hδc Λ ↦ ?_⟩
  have he₀ : 0 ≤ e := (norm_nonneg B).trans hB
  have hδ₀ : 0 ≤ δ := (norm_nonneg _).trans (hδ 0 0 0)
  have hec₁ : e ≤ c₁ := hec.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδc₁ : δ ≤ c₁ := hδc.trans ((min_le_left _ _).trans (min_le_left _ _))
  have he₄ : e ≤ 1 / 4 := hec.trans ((min_le_left _ _).trans (min_le_right _ _))
  have he₂ : e ≤ 1 / 2 := by linarith only [he₄]
  have hB₁ : 4 * h * ‖B‖ ≤ 1 / 16384 := by
    have h₁ := (le_div_iff₀ (by positivity)).1 (hec.trans (min_le_right _ _))
    have h₂ := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ 4 * h)
    linarith only [h₁, h₂, he₀]
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = ((2 * h + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hL₀ : 0 ≤ L := by rw [hL]; exact Nat.cast_nonneg _
  obtain ⟨u, hu⟩ : ∃ u : Site (nn h m k (j + 1)) → GLN, u = g ∘ up h m k j := ⟨_, rfl⟩
  have hun (y : Site (nn h m k (j + 1))) : ‖(u y : Mat) - 1‖ ≤ e ∧ ‖(((u y)⁻¹ : GLN) : Mat) - 1‖ ≤ e := by rw [hu]; exact hg (up h m k j y)
  obtain ⟨Λ₀, hΛ₀⟩ : ∃ Λ₀ : Form1 N (nn h m k (j + 1)), Λ₀ = AdF1 (fun y ↦ (u y)⁻¹) Λ := ⟨_, rfl⟩
  have hΛ : AdF1 u Λ₀ = Λ := by
    funext μ y
    rw [hΛ₀]
    exact Ad_Ad_inv' (u y) (Λ μ y)
  have hlift : stepLift h m k j ((UX B).gauge g) Λ = AdF1 g (stepLift h m k j (UX B) Λ₀) := by
    rw [← hΛ, hu]
    exact stepLift_gauge hj fun κ y _ ↦ isTransCovariantAt_UX hB₁ ((hg (up h m k j y)).1.trans he₄)
  have hM : Mcfg h m k (fun _ ↦ True) logM j ((UX B).gauge g) = (Mcfg h m k (fun _ ↦ True) logM j (UX B)).gauge u := by rw [hu]; exact SFCov.Mcfg_gauge h m k j hj (UX B) g
  obtain ⟨h₁, h₂⟩ := hstep hj (by omega) B hB hδ hec₁ hδc₁ Λ₀
  have h₃ : formSum Λ₀ ≤ (1 + 4 * e) * formSum Λ := by rw [hΛ₀]; exact formSum_AdF1_le (fun y ↦ (hun y).2) he₂ Λ
  have h₄ := (covVariation_gauge_le (Mcfg h m k (fun _ ↦ True) logM j (UX B)) hun he₂ Λ₀).2
  rw [← hM, hΛ] at h₄
  rw [hlift]
  rw [← hL] at h₁ h₂ ⊢
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = formSum Λ := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = covVariation (Mcfg h m k (fun _ ↦ True) logM j ((UX B).gauge g)) Λ := ⟨_, rfl⟩
  have hs₀ : 0 ≤ s := by rw [hs]; exact formSum_nonneg Λ
  have hw₀ : 0 ≤ w := by rw [hw]; exact covVariation_nonneg _ Λ
  rw [← hs] at h₃ ⊢
  rw [← hw] at h₄ ⊢
  have hee : e * e ≤ e := mul_le_of_le_one_left he₀ (by linarith only [he₄])
  have hsq : (1 + 4 * e) * (1 + 4 * e) ≤ 1 + 24 * e := by linarith only [hee]
  have hsq₂ : (1 + 4 * e) * (1 + 4 * e) ≤ 25 := by linarith only [hsq, he₄]
  have hfac : (1 + 4 * e) * (1 + C₁ * e) * (1 + 4 * e) ≤ 1 + (24 + 25 * C₁) * e := by
    have h₅ := mul_le_mul_of_nonneg_right hsq₂ (by positivity : 0 ≤ C₁ * e)
    linarith only [h₅, hsq]
  have hp : 0 ≤ 1 + 4 * e := by positivity
  refine ⟨?_, ?_⟩
  · refine (formSum_AdF1_le (fun z ↦ (hg z).1) he₂ _).trans ?_
    have h₅ := mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left h₃ (by positivity))) hp
    have h₆ := mul_le_mul_of_nonneg_right hfac (by positivity : 0 ≤ L ^ 4 * s)
    linarith only [h₅, h₆]
  · refine (covVariation_gauge_le (UX B) hg he₂ _).1.trans ?_
    have h₅ := mul_le_mul_of_nonneg_left (h₂.trans (add_le_add (mul_le_mul_of_nonneg_left h₄ (by positivity)) (mul_le_mul_of_nonneg_left h₃ (by positivity)))) hp
    have h₆ := mul_le_mul_of_nonneg_right hfac (by positivity : 0 ≤ L ^ 3 * w)
    have h₇ := mul_le_mul_of_nonneg_right hsq₂ (by positivity : 0 ≤ C₁ * (δ + e ^ 2) * s)
    have h₈ : 0 ≤ 24 * (δ + e ^ 2) * s := by positivity
    linarith only [h₅, h₆, h₇, h₈]

/-- The covariant variation of a form at a configuration near `1` is at most `12` times the sum of its norms. -/
theorem covVariation_le_formSum [NeZero N] {n : ℕ} [NeZero n] {V : Config N n} (hV : ∀ ν z, ‖(V ν z : Mat) - 1‖ ≤ 1 / 4) (B : Form1 N n) : covVariation V B ≤ 12 * formSum B := by
  unfold covVariation formSum
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun μ _ ↦ ?_
  have h₁ (ν : Fin 4) : ∑ z, ‖Ad (V ν z) (B μ (z + unit n ν)) - B μ z‖ ≤ 3 * ∑ z, ‖B μ z‖ := by
    have h₂ : ∑ z, ‖B μ (z + unit n ν)‖ = ∑ z, ‖B μ z‖ := Equiv.sum_comp (Equiv.addRight (unit n ν)) fun z ↦ ‖B μ z‖
    have h₃ : ∑ z, ‖Ad (V ν z) (B μ (z + unit n ν)) - B μ z‖ ≤ ∑ z, (2 * ‖B μ (z + unit n ν)‖ + ‖B μ z‖) := Finset.sum_le_sum fun z _ ↦ by
      have h₄ := norm_Ad_le_one_add (hV ν z) (by norm_num) (B μ (z + unit n ν))
      have h₅ := norm_sub_le (Ad (V ν z) (B μ (z + unit n ν))) (B μ z)
      linarith only [h₄, h₅]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, h₂] at h₃
    linarith only [h₃]
  refine (Finset.sum_le_sum fun ν _ ↦ h₁ ν).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have h₂ : ((Finset.univ.filter fun ν : Fin 4 ↦ ν ≠ μ).card : ℝ) ≤ 4 := by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin 4)
  have h₃ : 0 ≤ 3 * ∑ z, ‖B μ z‖ := by positivity
  linarith only [mul_le_mul_of_nonneg_right h₂ h₃]

/-- **The composite lift: its size and its covariant variation** (Core, the proof of `lem:cut-source-size`), at `U = e^{iX}` with `‖X‖ ≤ rL^{-j}` and differences at most `rL^{-2j}`. -/
theorem exists_compLift_variation_le [NeZero N] {h : ℕ} (hh : 1 ≤ h) : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ}, j ≤ k → (∀ l < j, 4 * h + 4 ≤ nn h m k l) → ∀ (X : Form1 N (nn h m k 0)) {r : ℝ}, 0 ≤ r → r ≤ c → ‖X‖ ≤ r * (1 / ((2 * h + 1 : ℕ) : ℝ) ^ j) →
    (∀ ν κ z, ‖X ν (z + unit _ κ) - X ν z‖ ≤ r * (1 / ((2 * h + 1 : ℕ) : ℝ) ^ j) ^ 2) → ∀ Λ : Form1 N (nn h m k j),
      formSum (compLift h m k (UX X) j Λ) ≤ C * (((2 * h + 1 : ℕ) : ℝ) ^ j) ^ 4 * formSum Λ ∧ covVariation (UX X) (compLift h m k (UX X) j Λ) ≤ C * (((2 * h + 1 : ℕ) : ℝ) ^ j) ^ 3 * formSum Λ := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hlev⟩ := exists_Mpow_eq_gauge (N := N) hh
  obtain ⟨c₂, C₂, hc₂, hC₂, hstep⟩ := exists_stepLift_gauge_variation_le (N := N) h
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = ((2 * h + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hL₃ : 3 ≤ L := by rw [hL]; exact_mod_cast (by omega : 3 ≤ 2 * h + 1)
  have hL₀ : 0 < L := by linarith only [hL₃]
  rw [← hL] at hlev hstep ⊢
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 + C₁ := ⟨_, rfl⟩
  have hK₀ : 2 ≤ K := by linarith only [hK, hC₁]
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = C₂ * K := ⟨_, rfl⟩
  have hA₀ : 0 ≤ A := by rw [hA]; positivity
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 2 * C₂ * (2 + K ^ 2) := ⟨_, rfl⟩
  have hG₀ : 0 ≤ G := by rw [hG]; positivity
  refine ⟨min (min c₁ (c₂ / K)) (min (1 / (A + 1)) (1 / (64 * K))), 24 + G, by positivity, by positivity, fun {m k j} hjk hn X r hr hrc hX hδ Λ ↦ ?_⟩
  have hrc₁ : r ≤ c₁ := hrc.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrc₂ : K * r ≤ c₂ := by
    have h₁ := (le_div_iff₀ (by positivity)).1 (hrc.trans ((min_le_left _ _).trans (min_le_right _ _)))
    linarith only [h₁]
  have hrA : A * r ≤ 1 := by
    have h₁ := (le_div_iff₀ (by positivity)).1 (hrc.trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith only [h₁, hr]
  have hrK : 64 * (K * r) ≤ 1 := by
    have h₁ := (le_div_iff₀ (by positivity)).1 (hrc.trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith only [h₁]
  have hr₁ : r ≤ 1 := by linarith only [hrK, mul_le_mul_of_nonneg_right hK₀ hr, hr]
  have hLj : 0 < L ^ j := pow_pos hL₀ j
  have hq₁ (l : ℕ) (hl : l ≤ j) : L ^ l / L ^ j ≤ 1 := (div_le_one hLj).2 (pow_le_pow_right₀ (by linarith only [hL₃]) hl)
  have hlev' := hlev hjk hn X hr hrc₁ hX hδ
  -- the induction over the levels
  have key (i : ℕ) : i ≤ j → ∀ q a : ℝ, q = L ^ i / L ^ j → a = r * q → ∀ Λ : Form1 N (nn h m k i), formSum (compLift h m k (UX X) i Λ) ≤ (1 + A * a) * (L ^ i) ^ 4 * formSum Λ ∧
      covVariation (UX X) (compLift h m k (UX X) i Λ) ≤ (1 + A * a) * (L ^ i) ^ 3 * covVariation (Mpow h m k (fun _ ↦ True) logM (UX X) i) Λ + G * (r * q ^ 2) * (L ^ i) ^ 3 * formSum Λ := by
    induction i with
    | zero =>
      intro _ q a hq ha Λ
      have hq₀ : 0 ≤ q := by rw [hq]; positivity
      have hAa : 0 ≤ A * a := by rw [ha]; positivity
      simp only [pow_zero, one_pow, mul_one]
      change formSum Λ ≤ _ ∧ covVariation (UX X) Λ ≤ _ * covVariation (UX X) Λ + _
      have h₁ : 0 ≤ G * (r * q ^ 2) * formSum Λ := mul_nonneg (by positivity) (formSum_nonneg Λ)
      have h₂ := mul_nonneg hAa (formSum_nonneg Λ)
      have h₃ := mul_nonneg hAa (covVariation_nonneg (UX X) Λ)
      exact ⟨by linarith only [h₂], by linarith only [h₁, h₃]⟩
    | succ i ih =>
      intro hi q' a' hq' ha' Λ
      obtain ⟨q, hq⟩ : ∃ q : ℝ, q = L ^ i / L ^ j := ⟨_, rfl⟩
      obtain ⟨a, ha⟩ : ∃ a : ℝ, a = r * q := ⟨_, rfl⟩
      have hqq : q' = L * q := by rw [hq', hq, pow_succ]; ring
      have haa : a' = L * a := by rw [ha', ha, hqq]; ring
      have hq₀ : 0 ≤ q := by rw [hq]; positivity
      have hq₂ : q ≤ 1 := by rw [hq]; exact hq₁ i (by omega)
      have ha₀ : 0 ≤ a := by rw [ha]; positivity
      have har : a ≤ r := by rw [ha]; exact mul_le_of_le_one_right hr hq₂
      obtain ⟨B, g, hMB, hB, hBδ, hg⟩ := hlev' i (by omega)
      rw [← hq, ← ha] at hB hg
      rw [← hq] at hBδ
      have hCa₀ : 0 ≤ C₁ * a := by positivity
      have hKa : K * a ≤ K * r := mul_le_mul_of_nonneg_left har (by linarith only [hK₀])
      have hKa' : K * a = 2 * a + C₁ * a := by rw [hK]; ring
      have hqr : r * q ^ 2 ≤ r := mul_le_of_le_one_right hr (pow_le_one₀ hq₀ hq₂)
      have hs := hstep (by omega : i < k) (hn i (by omega)) B g (e := K * a) (δ := 2 * (r * q ^ 2)) (hB.trans (by linarith only [hKa', hCa₀])) hBδ
        (fun z ↦ ⟨(hg z).1.trans (by linarith only [hKa', ha₀]), (hg z).2.trans (by linarith only [hKa', ha₀])⟩) (hKa.trans hrc₂) (by linarith only [hqr, hrc₂, mul_le_mul_of_nonneg_right hK₀ hr]) Λ
      rw [← hMB] at hs
      obtain ⟨hs₁, hs₂⟩ := hs
      obtain ⟨Λ', hΛ'⟩ : ∃ Λ' : Form1 N (nn h m k i), Λ' = stepLift h m k i (Mpow h m k (fun _ ↦ True) logM (UX X) i) Λ := ⟨_, rfl⟩
      rw [← hΛ'] at hs₁ hs₂
      obtain ⟨hi₁, hi₂⟩ := ih (by omega) q a hq ha Λ'
      have hcomp : compLift h m k (UX X) (i + 1) Λ = compLift h m k (UX X) i Λ' := by rw [hΛ']; rfl
      rw [hcomp, haa, hqq, pow_succ L i]
      obtain ⟨s, hs₀⟩ : ∃ s : ℝ, s = formSum Λ := ⟨_, rfl⟩
      obtain ⟨w, hw₀⟩ : ∃ w : ℝ, w = covVariation (Mcfg h m k (fun _ ↦ True) logM i (Mpow h m k (fun _ ↦ True) logM (UX X) i)) Λ := ⟨_, rfl⟩
      have hsn : 0 ≤ s := by rw [hs₀]; exact formSum_nonneg Λ
      have hwn : 0 ≤ w := by rw [hw₀]; exact covVariation_nonneg _ Λ
      change _ ∧ _ ≤ _ * covVariation (Mcfg h m k (fun _ ↦ True) logM i (Mpow h m k (fun _ ↦ True) logM (UX X) i)) Λ + _
      rw [← hs₀] at hs₁ hs₂ ⊢
      rw [← hw₀] at hs₂ ⊢
      obtain ⟨P, hP⟩ : ∃ P : ℝ, P = L ^ i := ⟨_, rfl⟩
      have hP₀ : 0 < P := by rw [hP]; positivity
      rw [← hP] at hi₁ hi₂ ⊢
      have hAa₀ : 0 ≤ A * a := by positivity
      have hAa₁ : A * a ≤ 1 := (mul_le_mul_of_nonneg_left har hA₀).trans hrA
      have hCK : C₂ * (K * a) = A * a := by rw [hA]; ring
      rw [hCK] at hs₁ hs₂
      have hfac : (1 + A * a) * (1 + A * a) ≤ 1 + A * (L * a) := by
        have h₁ : A * a * (A * a) ≤ A * a := mul_le_of_le_one_left hAa₀ hAa₁
        have h₂ : 3 * (A * a) ≤ L * (A * a) := mul_le_mul_of_nonneg_right hL₃ hAa₀
        linarith only [h₁, h₂]
      refine ⟨?_, ?_⟩
      · have h₁ := hi₁.trans (mul_le_mul_of_nonneg_left hs₁ (by positivity))
        have h₂ := mul_le_mul_of_nonneg_right hfac (by positivity : 0 ≤ P ^ 4 * L ^ 4 * s)
        linarith only [h₁, h₂]
      · have h₁ := hi₂.trans (add_le_add (mul_le_mul_of_nonneg_left hs₂ (by positivity)) (mul_le_mul_of_nonneg_left hs₁ (by positivity)))
        have h₂ := mul_le_mul_of_nonneg_right hfac (by positivity : 0 ≤ P ^ 3 * L ^ 3 * w)
        obtain ⟨t, ht⟩ : ∃ t : ℝ, t = r * q ^ 2 * P ^ 3 * s := ⟨_, rfl⟩
        have ht₀ : 0 ≤ t := by rw [ht]; positivity
        have h₃ : C₂ * (2 * (r * q ^ 2) + (K * a) ^ 2) ≤ C₂ * (2 + K ^ 2) * (r * q ^ 2) := by
          have h₄ : (K * a) ^ 2 ≤ K ^ 2 * (r * q ^ 2) := by
            have h₅ : (K * a) ^ 2 = K ^ 2 * (r * (r * q ^ 2)) := by rw [ha]; ring
            rw [h₅]
            exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) hr₁) (by positivity)
          have h₅ := mul_le_mul_of_nonneg_left h₄ hC₂
          linarith only [h₅]
        have h₄ : (1 + A * a) * P ^ 3 * (C₂ * (2 * (r * q ^ 2) + (K * a) ^ 2) * s) ≤ G * t := by
          have h₅ := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (1 + A * a) * (P ^ 3 * s))
          have h₆ := mul_le_mul_of_nonneg_right (by linarith only [hAa₁] : 1 + A * a ≤ 2) (by positivity : 0 ≤ C₂ * (2 + K ^ 2) * t)
          rw [hG]
          rw [ht] at h₆ ⊢
          linarith only [h₅, h₆]
        have h₅ : (1 + A * a) * (L ^ 4 * (G * t)) ≤ 2 * (L ^ 4 * (G * t)) := mul_le_mul_of_nonneg_right (by linarith only [hAa₁]) (by positivity)
        have h₆ : 1 * (G * t) ≤ L ^ 4 * (G * t) := mul_le_mul_of_nonneg_right (one_le_pow₀ (by linarith only [hL₃])) (by positivity)
        have h₇ : 3 * (L ^ 4 * (G * t)) ≤ L * (L ^ 4 * (G * t)) := mul_le_mul_of_nonneg_right hL₃ (by positivity)
        rw [ht] at h₄ h₅ h₆ h₇
        linarith only [h₁, h₂, h₄, h₅, h₆, h₇]
  obtain ⟨h₁, h₂⟩ := key j le_rfl 1 r (div_self hLj.ne').symm (mul_one r).symm Λ
  obtain ⟨B, g, hMB, hB, -, hg⟩ := hlev' j le_rfl
  rw [div_self hLj.ne', mul_one] at hB hg
  have hC₁r : 0 ≤ C₁ * r := by positivity
  have hKr : K * r = 2 * r + C₁ * r := by rw [hK]; ring
  -- the average at the level `j` is near `1`
  have hM (ν : Fin 4) (z : Site (nn h m k j)) : ‖(Mpow h m k (fun _ ↦ True) logM (UX X) j ν z : Mat) - 1‖ ≤ 1 / 4 := by
    have hmul {S T : Mat} {s t : ℝ} (hS : ‖S - 1‖ ≤ s) (hT : ‖T - 1‖ ≤ t) (ht : t ≤ 1) : ‖S * T - 1‖ ≤ 2 * s + t := by
      have h₃ : S * T - 1 = (S - 1) * (T - 1) + (S - 1) + (T - 1) := by noncomm_ring
      have h₄ := mul_le_mul hS (hT.trans ht) (norm_nonneg _) ((norm_nonneg _).trans hS)
      rw [h₃]
      exact norm_add₃_le.trans (by linarith only [norm_mul_le (S - 1) (T - 1), h₄, hS, hT])
    have h₃ : ‖(UX B ν z : Mat) - 1‖ ≤ 4 * r := by
      have h₄ : UX B ν z = expU (Complex.I • B ν z) := by rw [UX, moveC, oneC, mul_one]
      have h₅ : ‖Complex.I • B ν z‖ ≤ 2 * r := by
        rw [norm_smul, Complex.norm_I, one_mul]
        exact ((norm_le_pi_norm (B ν) z).trans (norm_le_pi_norm B ν)).trans hB
      have h₆ : ‖Complex.I • B ν z‖ ≤ 1 := by linarith only [h₅, hrK, hKr, hC₁r, hr]
      have h₇ := exp_small_bound (norm_nonneg (Complex.I • B ν z)) h₆
      have h₈ : ‖Complex.I • B ν z‖ ^ 2 ≤ ‖Complex.I • B ν z‖ := by rw [sq]; exact mul_le_of_le_one_left (norm_nonneg _) h₆
      rw [h₄, expU_val]
      exact (BakerCampbellHausdorff.norm_exp_sub_one_le ℂ (Complex.I • B ν z)).trans (by linarith only [h₅, h₇, h₈])
    rw [hMB, Config.gauge, Units.val_mul, Units.val_mul]
    have h₄ := hmul (hmul (hg z).1 h₃ (by linarith only [hrK, hKr, hC₁r, hr])) (hg (z + unit _ ν)).2 (by linarith only [hrK, hKr, hC₁r, hr])
    exact h₄.trans (by linarith only [hrK, hKr, hC₁r, hr])
  have h₃ := covVariation_le_formSum hM Λ
  have hsn := formSum_nonneg Λ
  refine ⟨h₁.trans ?_, h₂.trans ?_⟩
  · have h₄ := mul_le_mul_of_nonneg_right (by linarith only [hrA, hG₀] : 1 + A * r ≤ 24 + G) (by positivity : 0 ≤ (L ^ j) ^ 4 * formSum Λ)
    linarith only [h₄]
  · have h₄ := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (1 + A * r) * (L ^ j) ^ 3)
    have h₅ := mul_le_mul_of_nonneg_right (by linarith only [hrA] : 1 + A * r ≤ 2) (by positivity : 0 ≤ (L ^ j) ^ 3 * (12 * formSum Λ))
    have h₆ := mul_le_mul_of_nonneg_left hr₁ (by positivity : 0 ≤ G * ((L ^ j) ^ 3 * formSum Λ))
    linarith only [h₄, h₅, h₆]

end MultiscaleAverages

end CoreLean

end

end
