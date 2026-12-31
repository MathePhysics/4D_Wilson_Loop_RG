module

public import CoreLean.WilsonLoop.Core.CutAffine
public import CoreLean.WilsonLoop.Core.ReferenceField

/-!
# The affine field of a function at a site

In the proof of Core, `lem:collar-response` a function `f` is replaced near a site `x` by a function `g` with the
same values at `x` and at its neighbours, which vanishes beyond half the unit `a` and whose second covariant
differences are bounded by `a⁻³`. In the gauge of the cube of `x` (`eq:unit-gauge`) it is the affine function with
the values of `f`, cut off in the unit; this file takes it back to the original gauge.

## Main statements

* `CoreLean.WilsonLoop.HasUnitGaugeOn.exists_affine`: the function `g` with its bounds.

## References

* Core, `lem:collar-response`, `eq:gauge-maps`, `eq:unit-gauge`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports

variable {N n : ℕ} [NeZero n] {G : GaugeGroup N}

/-- The first difference of a function with the transport `e^{iX}`. -/
private theorem norm_Ad_expU_mul_sub_le {X : Matrix (Fin N) (Fin N) ℂ} (hX : IsSelfAdjoint X)
    (f₁ f : Matrix (Fin N) (Fin N) ℂ) :
    ‖Ad (expU (Complex.I • X)) f₁ - f‖ ≤ ‖f₁ - f‖ + 2 * ‖X‖ * ‖f₁‖ := by
  have h : Ad (expU (Complex.I • X)) f₁ - f = (f₁ - f) + (Ad (expU (Complex.I • X)) f₁ - f₁) := by abel
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_Ad_expU_sub_le hX f₁))

/-- **The second covariant difference with transports `e^{iX}`** (Core, `eq:gauge-maps`): `ξ₀` bounds the forms `X`
on the three bonds and `ξ₁` their difference, and `d₀`, `d₁`, `d₂` bound the values of `l` and its plain first and
second differences. -/
theorem norm_Dfw_Dfw_expU_le {a₀ : ℝ} (ha₀ : 0 < a₀) {W : Config N n} {X : Form1 N n} {l : Form0 N n} {ν κ : Fin 4}
    {z : Site n} {ξ₀ ξ₁ d₀ d₁ d₂ : ℝ} (hW : W ν z = expU (Complex.I • X ν z))
    (hW₁ : W κ z = expU (Complex.I • X κ z))
    (hW₂ : W κ (z + unit n ν) = expU (Complex.I • X κ (z + unit n ν))) (hX : IsSelfAdjoint (X ν z))
    (hX₁ : IsSelfAdjoint (X κ z)) (hX₂ : IsSelfAdjoint (X κ (z + unit n ν))) (nX : ‖X ν z‖ ≤ ξ₀)
    (nX₁ : ‖X κ z‖ ≤ ξ₀) (nX₂ : ‖X κ (z + unit n ν)‖ ≤ ξ₀) (hdX : ‖X κ (z + unit n ν) - X κ z‖ ≤ ξ₁)
    (h₀ : ‖l (z + unit n ν + unit n κ)‖ ≤ d₀)
    (h₁ : ‖l (z + unit n ν + unit n κ) - l (z + unit n ν)‖ ≤ d₁)
    (h₁' : ‖l (z + unit n ν + unit n κ) - l (z + unit n κ)‖ ≤ d₁)
    (h₂ : ‖l (z + unit n ν + unit n κ) - l (z + unit n ν) - (l (z + unit n κ) - l z)‖ ≤ d₂) :
    ‖Dfw (a₀ : ℂ) W ν (Dfw (a₀ : ℂ) W κ l) z‖ ≤
      (a₀ ^ 2)⁻¹ * (d₂ + 4 * ξ₀ * d₁ + (4 * ξ₀ ^ 2 + 2 * ξ₁) * d₀) := by
  have hξ : 0 ≤ ξ₀ := (norm_nonneg _).trans nX
  have hξ₁ : 0 ≤ ξ₁ := (norm_nonneg _).trans hdX
  have hd₁ : 0 ≤ d₁ := (norm_nonneg _).trans h₁
  have hDW : ∀ (i : Fin 4) (l : Form0 N n) (z : Site n),
      Dfw (a₀ : ℂ) W i l z = (a₀ : ℂ)⁻¹ • (Ad (W i z) (l (z + unit n i)) - l z) := fun _ _ _ ↦ rfl
  have hform : Dfw (a₀ : ℂ) W ν (Dfw (a₀ : ℂ) W κ l) z = ((a₀ : ℂ)⁻¹) ^ 2 •
      (Ad (expU (Complex.I • X ν z)) (Ad (expU (Complex.I • X κ (z + unit n ν)))
          (l (z + unit n ν + unit n κ)) - l (z + unit n ν)) -
        (Ad (expU (Complex.I • X κ z)) (l (z + unit n κ)) - l z)) := by
    rw [hDW ν, hDW κ, hDW κ, hW, hW₁, hW₂, Ad_smul, ← smul_sub, smul_smul, sq]
  have hcomb := norm_transported_second_diff_le hX hX₁ hX₂ (l z) (l (z + unit n κ)) (l (z + unit n ν))
    (l (z + unit n ν + unit n κ))
  rw [hform, norm_smul, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha₀.le, inv_pow]
  refine mul_le_mul_of_nonneg_left (hcomb.trans ?_) (inv_nonneg.2 (sq_nonneg a₀))
  have k₁ : 2 * ‖X ν z‖ * ‖l (z + unit n ν + unit n κ) - l (z + unit n ν)‖ ≤ 2 * ξ₀ * d₁ := by gcongr
  have k₂ : 2 * ‖X κ z‖ * ‖l (z + unit n ν + unit n κ) - l (z + unit n κ)‖ ≤ 2 * ξ₀ * d₁ := by gcongr
  have k₃ : (4 * (‖X ν z‖ * ‖X κ (z + unit n ν)‖) + 2 * ‖X κ (z + unit n ν) - X κ z‖) *
      ‖l (z + unit n ν + unit n κ)‖ ≤ (4 * (ξ₀ * ξ₀) + 2 * ξ₁) * d₀ := by gcongr
  have e₁ : 4 * ξ₀ ^ 2 = 4 * (ξ₀ * ξ₀) := by ring
  rw [e₁]
  linarith only [h₂, k₁, k₂, k₃]

/-- **The affine function of `f` at the site `x`** (Core, the proof of `lem:collar-response`): let `U` have the unit
gauge on a set which contains the sites within `ℓ + 2` of `x`, with a constant of at most `¼`, in the unit
`a = ℓa₀`. If `a‖f(x)‖` and `a²‖D_{U,ν}f(x)‖` are at most `T`, there is a function `g` which agrees with `f` at `x` and
at the sites `x + e_ν` and vanishes at the sites with `|z - x|_∞ ≥ ℓ/2`, with
`a‖g‖ ≤ 10T`, `a²‖D_{U,ν}g‖ ≤ 60T`, and `a³‖D_{U,ν}D_{U,κ}g‖ ≤ 620T`. -/
theorem HasUnitGaugeOn.exists_affine {a₀ a t T : ℝ} {U : Config N n} {Q : Finset (Site n)} {ℓ : ℕ} {x : Site n}
    (hG : G.LieInput) (hU : LatticeKappa.IsGField G U) (h : HasUnitGaugeOn G a₀ a U Q t) (ht : t ≤ 1 / 4) (ha₀ : 0 < a₀) (ha : a = ℓ * a₀)
    (hℓ : 6 ≤ ℓ) (hn : 4 * ℓ ≤ n) (hQ : ∀ z, dinf z x ≤ ℓ + 2 → z ∈ Q) {f : Form0 N n}
    (hf : a * ‖f x‖ ≤ T) (hdf : ∀ ν, a ^ 2 * ‖Dfw (a₀ : ℂ) U ν f x‖ ≤ T) :
    ∃ g : Form0 N n, g x = f x ∧ (∀ ν, g (x + unit n ν) = f (x + unit n ν)) ∧
      (∀ z, ℓ ≤ 2 * dinf z x → g z = 0) ∧ (∀ z, a * ‖g z‖ ≤ 10 * T) ∧
      (∀ ν z, a ^ 2 * ‖Dfw (a₀ : ℂ) U ν g z‖ ≤ 60 * T) ∧
      (∀ ν κ z, a ^ 3 * ‖Dfw (a₀ : ℂ) U ν (Dfw (a₀ : ℂ) U κ g) z‖ ≤ 620 * T) ∧
      (f x ∈ G.lieC → (∀ ν, f (x + unit n ν) ∈ G.lieC) → ∀ z, g z ∈ G.lieC) := by
  obtain ⟨u, A, r₀, r₁, r₂, hr, hA, hdA, -⟩ := h
  have p₀ : (0 : ℝ) ≤ r₀ := NNReal.coe_nonneg r₀
  have p₁ : (0 : ℝ) ≤ r₁ := NNReal.coe_nonneg r₁
  have p₂ : (0 : ℝ) ≤ r₂ := NNReal.coe_nonneg r₂
  have hr₀ : (r₀ : ℝ) ≤ t := by linarith only [hr, p₁, p₂]
  have hr₁ : (r₁ : ℝ) ≤ t := by linarith only [hr, p₀, p₂]
  have ht₀ : 0 ≤ t := p₀.trans hr₀
  have hℓ₀ : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
  have hℓ₁ : (1 : ℝ) ≤ ℓ := by exact_mod_cast (by omega : 1 ≤ ℓ)
  have hap : 0 < a := by rw [ha]; positivity
  have hT : 0 ≤ T := (mul_nonneg hap.le (norm_nonneg _)).trans hf
  have ha₀' : ‖((a₀ : ℂ))⁻¹‖ = a₀⁻¹ := by rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg ha₀.le]
  -- the gauge field in the gauge of the cube
  obtain ⟨W, hW⟩ : ∃ W : Config N n, W = U.gauge (fun z ↦ (u z : (Matrix (Fin N) (Fin N) ℂ)ˣ)) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : Form1 N n, ∀ κ z, X κ z = (a₀ : ℂ) • A κ z := ⟨fun κ z ↦ _, fun _ _ ↦ rfl⟩
  have hWX : ∀ b ∈ bondsIn Q, W b.1 b.2 = expU (Complex.I • X b.1 b.2) := fun b hb ↦ by
    rw [hW, (hA b hb).2.1, hX, smul_smul]
  have hXs : ∀ b ∈ bondsIn Q, IsSelfAdjoint (X b.1 b.2) := fun b hb ↦ by
    rw [hX, Complex.coe_smul]
    exact (IsSelfAdjoint.all a₀).smul (show IsSelfAdjoint (A b.1 b.2) from (hA b hb).1.1)
  have hXn : ∀ b ∈ bondsIn Q, ‖X b.1 b.2‖ ≤ a₀ * (t / a) := fun b hb ↦ by
    rw [hX, norm_smul, Complex.norm_real, Real.norm_of_nonneg ha₀.le]
    refine mul_le_mul_of_nonneg_left ?_ ha₀.le
    rw [le_div_iff₀' hap]
    exact (hA b hb).2.2.trans hr₀
  have hgauge : ∀ (ν : Fin 4) (g : Form0 N n) (z : Site n),
      ‖Dfw (a₀ : ℂ) W ν (AdF0 (fun z ↦ (u z : (Matrix (Fin N) (Fin N) ℂ)ˣ)) g) z‖ = ‖Dfw (a₀ : ℂ) U ν g z‖ :=
    fun ν g z ↦ by
      rw [hW, Dfw_gauge]
      exact G.opNorm_Ad (u z).2 _
  have hstep : ∀ (z : Site n) (κ : Fin 4), dinf (z + unit n κ) x ≤ dinf z x + 1 ∧
      dinf z x ≤ dinf (z + unit n κ) x + 1 := fun z κ ↦ by
    have h₁ := dinf_triangle (z + unit n κ) z x
    have h₂ := dinf_triangle z (z + unit n κ) x
    have h₃ := dinf_add_unit z κ
    have h₄ := h₃
    rw [dinf_comm] at h₄
    omega
  have hxx : dinf x x = 0 := dinf_self x
  -- the values of `f` in the gauge
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = 2 * T / a := ⟨_, rfl⟩
  have hF₀ : 0 ≤ F := by rw [hF]; positivity
  obtain ⟨B, hB⟩ : ∃ B, B = Ad (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) (f x) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Fin 4 → Matrix (Fin N) (Fin N) ℂ,
      ∀ ν, D ν = Ad (u (x + unit n ν) : (Matrix (Fin N) (Fin N) ℂ)ˣ) (f (x + unit n ν)) - B :=
    ⟨fun ν ↦ _, fun _ ↦ rfl⟩
  have hBn : ‖B‖ = ‖f x‖ := by rw [hB]; exact G.opNorm_Ad (u x).2 _
  have hfx : ‖f x‖ ≤ T / a := by rw [le_div_iff₀' hap]; exact hf
  have hBF : ‖B‖ ≤ F := by
    rw [hBn, hF]
    exact hfx.trans (div_le_div_of_nonneg_right (by linarith only [hT]) hap.le)
  have hDF : ∀ ν, ℓ * ‖D ν‖ ≤ F := fun ν ↦ by
    have hb : (ν, x) ∈ bondsIn Q := mem_bondsIn.2 ⟨hQ x (by omega), hQ (x + unit n ν) (by have := (hstep x ν).1; omega)⟩
    have h₁ : ‖Dfw (a₀ : ℂ) U ν f x‖ ≤ T / a ^ 2 := by rw [le_div_iff₀' (pow_pos hap 2)]; exact hdf ν
    obtain ⟨f₁, hf₁⟩ : ∃ f₁, f₁ = Ad (u (x + unit n ν) : (Matrix (Fin N) (Fin N) ℂ)ˣ) (f (x + unit n ν)) :=
      ⟨_, rfl⟩
    have h₂ : ‖Ad (expU (Complex.I • X ν x)) f₁ - B‖ = a₀ * ‖Dfw (a₀ : ℂ) U ν f x‖ := by
      rw [← hgauge ν f x]
      unfold Dfw AdF0
      rw [norm_smul, ha₀', hWX (ν, x) hb, ← hf₁, ← hB, ← mul_assoc, mul_inv_cancel₀ ha₀.ne', one_mul]
    have h₃ : a₀ * ‖Dfw (a₀ : ℂ) U ν f x‖ ≤ a₀ * (T / a ^ 2) := mul_le_mul_of_nonneg_left h₁ ha₀.le
    have hℓa : (ℓ : ℝ) * (a₀ * (T / a ^ 2)) = T / a := by
      rw [← mul_assoc, ← ha, sq, ← div_div]; field_simp
    have h₄ : a₀ * (T / a ^ 2) ≤ T / a := by
      rw [← hℓa]; exact le_mul_of_one_le_left (by positivity) hℓ₁
    have h₅ : ‖f₁‖ ≤ 2 * (T / a) := by
      have h₆ : ‖f₁‖ = ‖Ad (expU (Complex.I • X ν x)) f₁‖ := by
        have h₇ : W ν x ∈ G.carrier := by
          rw [hW]
          exact G.carrier.mul_mem (G.carrier.mul_mem (u x).2 (hU ν x)) (G.carrier.inv_mem (u _).2)
        rw [← hWX (ν, x) hb]; exact (G.opNorm_Ad h₇ f₁).symm
      rw [h₆]
      have h₇ := norm_add_le (Ad (expU (Complex.I • X ν x)) f₁ - B) B
      rw [sub_add_cancel, h₂, hBn] at h₇
      linarith only [h₇, h₃, h₄, hfx]
    have h₆ : D ν = (Ad (expU (Complex.I • X ν x)) f₁ - B) - (Ad (expU (Complex.I • X ν x)) f₁ - f₁) := by
      rw [hD, ← hf₁]; abel
    have h₇ := norm_Ad_expU_sub_le (hXs (ν, x) hb) f₁
    have h₈ : 2 * ‖X ν x‖ * ‖f₁‖ ≤ 2 * (a₀ * (t / a)) * (2 * (T / a)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hXn (ν, x) hb) (by norm_num)) h₅ (norm_nonneg _) (by positivity)
    have h₉ : (ℓ : ℝ) * (2 * (a₀ * (t / a)) * (2 * (T / a))) = 4 * t * (T / a) := by
      have h₁₀ : (ℓ : ℝ) * a₀ * (t / a) = t := by rw [← ha]; exact mul_div_cancel₀ t hap.ne'
      calc _ = 4 * ((ℓ : ℝ) * a₀ * (t / a)) * (T / a) := by ring
        _ = _ := by rw [h₁₀]
    have h₁₀ : 4 * t * (T / a) ≤ 1 * (T / a) :=
      mul_le_mul_of_nonneg_right (by linarith only [ht]) (by positivity)
    calc ℓ * ‖D ν‖ ≤ ℓ * (a₀ * (T / a ^ 2) + 2 * (a₀ * (t / a)) * (2 * (T / a))) := by
          refine mul_le_mul_of_nonneg_left ?_ hℓ₀.le
          rw [h₆]
          exact (norm_sub_le _ _).trans (add_le_add (h₂.le.trans h₃) (h₇.trans h₈))
      _ = T / a + 4 * t * (T / a) := by rw [mul_add, hℓa, h₉]
      _ ≤ F := by rw [hF, mul_div_assoc]; linarith only [h₁₀]
  -- the affine function
  obtain ⟨g', hg'⟩ : ∃ g' : Form0 N n, g' = cutAffine ℓ x B D := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Form0 N n, ∀ z, g z = Ad ((u z : (Matrix (Fin N) (Fin N) ℂ)ˣ)⁻¹) (g' z) :=
    ⟨fun z ↦ _, fun _ ↦ rfl⟩
  have hAdg : AdF0 (fun z ↦ (u z : (Matrix (Fin N) (Fin N) ℂ)ˣ)) g = g' := by
    funext z
    unfold AdF0
    rw [hg, ← Ad_mul, mul_inv_cancel, Ad_one]
  have hgn : ∀ z, ‖g z‖ = ‖g' z‖ := fun z ↦ by rw [hg]; exact G.opNorm_Ad (G.carrier.inv_mem (u z).2) _
  have hback : ∀ (z : Site n) (Z : Matrix (Fin N) (Fin N) ℂ),
      Ad ((u z : (Matrix (Fin N) (Fin N) ℂ)ˣ)⁻¹) (Ad (u z : (Matrix (Fin N) (Fin N) ℂ)ˣ) Z) = Z := fun z Z ↦ by
    rw [← Ad_mul, inv_mul_cancel, Ad_one]
  have hzero : ∀ z, ℓ ≤ 2 * dinf z x → g' z = 0 := fun z hz ↦ by
    rw [hg']; exact cutAffine_eq_zero (by omega) hz
  have hval : ∀ z, ‖g' z‖ ≤ 5 * F := fun z ↦ by rw [hg']; exact norm_cutAffine_le (by omega) hBF hDF z
  have hfirst : ∀ (z : Site n) (ν : Fin 4), ‖g' (z + unit n ν) - g' z‖ ≤ 24 * F * (ℓ : ℝ)⁻¹ := fun z ν ↦ by
    rw [hg']; exact norm_cutAffine_add_unit_sub_le (by omega) hn hBF hDF z ν
  have hℓinv : (ℓ : ℝ)⁻¹ = a₀ / a := by rw [ha]; field_simp
  have hDW : ∀ (ν : Fin 4) (l : Form0 N n) (z : Site n),
      Dfw (a₀ : ℂ) W ν l z = (a₀ : ℂ)⁻¹ • (Ad (W ν z) (l (z + unit n ν)) - l z) := fun _ _ _ ↦ rfl
  refine ⟨g, ?_, fun ν ↦ ?_, fun z hz ↦ ?_, fun z ↦ ?_, fun ν z ↦ ?_, fun ν κ z ↦ ?_, fun h₁ h₂ z ↦ ?_⟩
  · rw [hg, hg', cutAffine_self (by omega), hB, hback]
  · rw [hg, hg', cutAffine_add_unit hℓ hn ν, hD, add_sub_cancel, hback]
  · rw [hg, hzero z hz]; simp [Ad]
  · rw [hgn]
    refine (mul_le_mul_of_nonneg_left (hval z) hap.le).trans_eq ?_
    rw [hF]; field_simp; ring
  · rw [← hgauge ν g z, hAdg]
    have hF' : a ^ 2 * (30 * F / a) = 60 * T := by rw [hF]; field_simp; ring
    rw [← hF']
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg a)
    by_cases hz : dinf z x ≤ ℓ
    · have hb : (ν, z) ∈ bondsIn Q :=
        mem_bondsIn.2 ⟨hQ z (by omega), hQ (z + unit n ν) (by have := (hstep z ν).1; omega)⟩
      rw [hDW, norm_smul, ha₀', hWX (ν, z) hb, inv_mul_le_iff₀ ha₀]
      refine (norm_Ad_expU_mul_sub_le (hXs (ν, z) hb) _ _).trans ?_
      have h₁ : 2 * ‖X ν z‖ * ‖g' (z + unit n ν)‖ ≤ 2 * (a₀ * (t / a)) * (5 * F) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hXn (ν, z) hb) (by norm_num)) (hval _) (norm_nonneg _)
          (by positivity)
      have h₂ := hfirst z ν
      rw [hℓinv] at h₂
      have h₃ : t * (a₀ * (F / a)) ≤ 1 / 4 * (a₀ * (F / a)) := mul_le_mul_of_nonneg_right ht (by positivity)
      have h₄ : 0 ≤ a₀ * (F / a) := by positivity
      have e₁ : 24 * F * (a₀ / a) = 24 * (a₀ * (F / a)) := by ring
      have e₂ : 2 * (a₀ * (t / a)) * (5 * F) = 10 * (t * (a₀ * (F / a))) := by ring
      have e₃ : a₀ * (30 * F / a) = 30 * (a₀ * (F / a)) := by ring
      rw [e₁] at h₂
      rw [e₂] at h₁
      rw [e₃]
      linarith only [h₁, h₂, h₃, h₄]
    · have h₁ := (hstep z ν).2
      rw [hDW, hzero z (by omega), hzero _ (by omega)]
      simp only [Ad, mul_zero, zero_mul, sub_zero, smul_zero, norm_zero]
      positivity
  · have h₀ : ‖Dfw (a₀ : ℂ) U ν (Dfw (a₀ : ℂ) U κ g) z‖ = ‖Dfw (a₀ : ℂ) W ν (Dfw (a₀ : ℂ) W κ g') z‖ := by
      rw [← hAdg, hW, Dfw_gauge, Dfw_gauge]
      exact (G.opNorm_Ad (u z).2 _).symm
    rw [h₀]
    have hF' : a ^ 3 * (310 * F / a ^ 2) = 620 * T := by rw [hF]; field_simp; ring
    rw [← hF']
    refine mul_le_mul_of_nonneg_left ?_ (pow_pos hap 3).le
    have h₁ := hstep z ν
    have h₂ := hstep z κ
    have h₃ := hstep (z + unit n ν) κ
    have hcom : z + unit n κ + unit n ν = z + unit n ν + unit n κ := add_right_comm _ _ _
    by_cases hz : dinf z x ≤ ℓ
    · have m₁ : z ∈ Q := hQ z (by omega)
      have m₂ : z + unit n ν ∈ Q := hQ _ (by omega)
      have m₃ : z + unit n κ ∈ Q := hQ _ (by omega)
      have m₄ : z + unit n ν + unit n κ ∈ Q := hQ _ (by omega)
      have b₁ : (ν, z) ∈ bondsIn Q := mem_bondsIn.2 ⟨m₁, m₂⟩
      have b₂ : (κ, z) ∈ bondsIn Q := mem_bondsIn.2 ⟨m₁, m₃⟩
      have b₃ : (κ, z + unit n ν) ∈ bondsIn Q := mem_bondsIn.2 ⟨m₂, m₄⟩
      have hsecond := norm_cutAffine_second_diff_le (ℓ := ℓ) (o := x) (by omega) hn hBF hDF z ν κ
      rw [← hg', hℓinv] at hsecond
      have f₁ := hfirst (z + unit n ν) κ
      have f₂ := hfirst (z + unit n κ) ν
      rw [hℓinv] at f₁ f₂
      rw [hcom] at f₂
      have hdiff : ‖X κ (z + unit n ν) - X κ z‖ ≤ a₀ ^ 2 * (t / a ^ 2) := by
        have h₄ : X κ (z + unit n ν) - X κ z = (a₀ : ℂ) ^ 2 • gradU (a₀ : ℂ) 1 A (ν, κ) z := by
          have h₅ : gradU (a₀ : ℂ) 1 A (ν, κ) z = (a₀ : ℂ)⁻¹ • (Ad 1 (A κ (z + unit n ν)) - A κ z) := rfl
          rw [h₅, Ad_one, hX, hX, smul_smul, sq, mul_assoc,
            mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 ha₀.ne'), mul_one, smul_sub]
        have h₅ := hdA z ν κ (plaqCorners_subset_iff.2 ⟨m₁, m₂, m₃, m₄⟩)
        rw [h₄, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha₀.le]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        rw [le_div_iff₀' (pow_pos hap 2)]
        exact h₅.trans hr₁
      have nX₁ : ‖X ν z‖ ≤ a₀ * (t / a) := hXn (ν, z) b₁
      have nX₂ : ‖X κ z‖ ≤ a₀ * (t / a) := hXn (κ, z) b₂
      have nX₃ : ‖X κ (z + unit n ν)‖ ≤ a₀ * (t / a) := hXn (κ, z + unit n ν) b₃
      have key := norm_Dfw_Dfw_expU_le (l := g') ha₀ (hWX (ν, z) b₁) (hWX (κ, z) b₂)
        (hWX (κ, z + unit n ν) b₃) (hXs (ν, z) b₁) (hXs (κ, z) b₂) (hXs (κ, z + unit n ν) b₃) nX₁ nX₂ nX₃
        hdiff (hval (z + unit n ν + unit n κ)) f₁ f₂ hsecond
      refine key.trans ?_
      obtain ⟨P, hP⟩ : ∃ P : ℝ, P = F / a ^ 2 := ⟨_, rfl⟩
      have hP₀ : 0 ≤ P := by rw [hP]; positivity
      have p₁ : t * P ≤ 1 / 4 * P := mul_le_mul_of_nonneg_right ht hP₀
      have p₂ : t * t * P ≤ 1 / 4 * (1 / 4) * P :=
        mul_le_mul_of_nonneg_right (mul_le_mul ht ht ht₀ (by norm_num)) hP₀
      have e₁ : (a₀ ^ 2)⁻¹ * (280 * F * (a₀ / a) ^ 2 + 4 * (a₀ * (t / a)) * (24 * F * (a₀ / a)) +
          (4 * (a₀ * (t / a)) ^ 2 + 2 * (a₀ ^ 2 * (t / a ^ 2))) * (5 * F)) =
          280 * P + 106 * (t * P) + 20 * (t * t * P) := by rw [hP]; field_simp; ring
      have e₂ : 310 * F / a ^ 2 = 310 * P := by rw [hP, mul_div_assoc]
      rw [e₁, e₂]
      linarith only [p₁, p₂, hP₀]
    · rw [hDW ν, hDW κ, hDW κ, hzero z (by omega), hzero (z + unit n ν) (by omega),
        hzero (z + unit n κ) (by omega), hzero (z + unit n ν + unit n κ) (by omega)]
      simp only [Ad, mul_zero, zero_mul, sub_zero, smul_zero, norm_zero]
      positivity
  · have hB' : B ∈ G.lieC := by rw [hB]; exact GaugeGroup.Ad_mem_lieC_of_mem (u x).2 h₁
    have hD' : ∀ ν, D ν ∈ G.lieC := fun ν ↦ by
      rw [hD]
      exact (G.lieCSubmodule hG).sub_mem (GaugeGroup.Ad_mem_lieC_of_mem (u _).2 (h₂ ν)) hB'
    rw [hg, hg']
    refine GaugeGroup.Ad_mem_lieC_of_mem (G.carrier.inv_mem (u z).2) ?_
    unfold cutAffine
    exact (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).add_mem hB'
      ((G.lieCSubmodule hG).sum_mem fun ν _ ↦ (G.lieCSubmodule hG).smul_mem _ (hD' ν)))

end CoreLean.WilsonLoop
