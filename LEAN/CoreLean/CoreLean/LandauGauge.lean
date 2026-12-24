/-
`thm:landau-operators`(iv) of BALABAN_CORE.tex, the steps of its proof in abstract form:

* `gauge_direction` ("the gauge directions"): with `Δ'_𝖺 = D^*D + Q'^*𝖺Q'`, `G'Δ'_𝖺 = I`, and
  `R = I - G'Q'^*(Q'G'^2Q'^*)^{-1}Q'G'`, a `0`-form `μ` with `Q'μ = 0` has `λ_{Dμ} = G'RD^*Dμ = μ`; and `Q'G'R = 0`;
* `landau_identity` (`eq:landau-identity`): from `(Δ_𝖺 - Δ'_π)DG'R = DR` and `QDG'R = 0`, with `G_π` a left inverse of
  `Δ_𝖺 - Δ'_π`: `G_πDR = DG'R` and `QG_πDR = 0`; and, `G_π`, `R` symmetric, `RD^*G_πQ^* = 0` and `RD^*H = 0`;
* `minimiser_split` (the minimiser): for a symmetric `S = G_π^{-1}`, `SHB = Q^*Y`, and `Q(A - HB) = 0`,
  `⟨A, SA⟩ = ⟨HB, SHB⟩ + ⟨A - HB, S(A - HB)⟩`;
* `second_order_coeff` ("the second variation"): if `φ(s) = s a + s²b + O(s³)` and `φ(s) = s a' + s²b' + O(s³)` near
  `0`, then `a = a'` and `b = b'` (the comparison of the expansions of the two sides of the gauge invariance of the action);
* `posdef_path` ("a gauge field"): a continuous path `t ↦ T(t)` of invertible symmetric operators on a finite-dimensional
  real inner product space with `T(0)` positive definite is positive definite at every `t` (the set of the positive
  definite parameters is open, by the compactness of the unit sphere, and closed, since a limit is nonnegative and
  invertible, `posdef_of_nonneg`).
-/
module

public import CoreLean.PropagatorsCor
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Connected.Basic

@[expose] public section

open scoped InnerProductSpace

noncomputable section

namespace CoreLean
namespace LandauGauge

section Algebra

variable {V₀ V₁ W : Type*} [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup W]
  [Module ℂ W]

/-- **The gauge directions**: `G'RD^*Dμ = μ` for `Q'μ = 0`, and `Q'G'R = 0`. -/
theorem gauge_direction (D : V₀ →ₗ[ℂ] V₁) (Ds : V₁ →ₗ[ℂ] V₀) (Q : V₀ →ₗ[ℂ] W) (Qs : W →ₗ[ℂ] V₀)
    (Gp Δp : V₀ →ₗ[ℂ] V₀) (C : W →ₗ[ℂ] W) (aQ : W →ₗ[ℂ] W)
    (hΔ : Δp = Ds ∘ₗ D + Qs ∘ₗ aQ ∘ₗ Q) (hG : Gp ∘ₗ Δp = LinearMap.id)
    (hC : (Q ∘ₗ Gp ∘ₗ Gp ∘ₗ Qs) ∘ₗ C = LinearMap.id) :
    (∀ μ, Q μ = 0 → Gp ((LinearMap.id - Gp ∘ₗ Qs ∘ₗ C ∘ₗ Q ∘ₗ Gp : V₀ →ₗ[ℂ] V₀) (Ds (D μ))) = μ) ∧
      Q ∘ₗ Gp ∘ₗ (LinearMap.id - Gp ∘ₗ Qs ∘ₗ C ∘ₗ Q ∘ₗ Gp) = 0 := by
  have hGΔ : ∀ μ, Gp (Δp μ) = μ := fun μ => LinearMap.congr_fun hG μ
  refine ⟨fun μ hμ => ?_, ?_⟩
  · have e1 : Ds (D μ) = Δp μ := by
      rw [hΔ]; simp [hμ]
    rw [e1]
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, hGΔ, hμ, map_zero, sub_zero]
  · refine LinearMap.ext fun x => ?_
    have hCx : ∀ w, Q (Gp (Gp (Qs (C w)))) = w := fun w => LinearMap.congr_fun hC w
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub, hCx, sub_self,
      LinearMap.zero_apply]

/-- **`eq:landau-identity`**: `G_πDR = DG'R`, `QG_πDR = 0`. -/
theorem landau_identity (D : V₀ →ₗ[ℂ] V₁) (Q₁ : V₁ →ₗ[ℂ] W) (Gp R : V₀ →ₗ[ℂ] V₀) (Δπ Gπ : V₁ →ₗ[ℂ] V₁)
    (hinv : Gπ ∘ₗ Δπ = LinearMap.id) (hdir : Δπ ∘ₗ D ∘ₗ Gp ∘ₗ R = D ∘ₗ R) (hQD : Q₁ ∘ₗ D ∘ₗ Gp ∘ₗ R = 0) :
    Gπ ∘ₗ D ∘ₗ R = D ∘ₗ Gp ∘ₗ R ∧ Q₁ ∘ₗ Gπ ∘ₗ D ∘ₗ R = 0 := by
  have h1 : Gπ ∘ₗ D ∘ₗ R = D ∘ₗ Gp ∘ₗ R := by
    rw [← hdir, ← LinearMap.comp_assoc, hinv, LinearMap.id_comp]
  refine ⟨h1, ?_⟩
  rw [h1]
  exact hQD

/-- **The transposed identities**: `RD^*G_πQ^* = 0` from `QG_πDR = 0` by the symmetry of `G_π` and `R`, and hence
`RD^*H = 0` for `H = G_πQ^*Y`. -/
theorem landau_identity_T (B₀ : LinearMap.BilinForm ℂ V₀) (B₁ : LinearMap.BilinForm ℂ V₁)
    (BW : LinearMap.BilinForm ℂ W) (hnd : ∀ f g : V₀, (∀ h, B₀ h f = B₀ h g) → f = g)
    (D : V₀ →ₗ[ℂ] V₁) (Ds : V₁ →ₗ[ℂ] V₀) (hD : ∀ f A, B₁ (D f) A = B₀ f (Ds A))
    (Q₁ : V₁ →ₗ[ℂ] W) (Q₁s : W →ₗ[ℂ] V₁) (hQ : ∀ A w, BW (Q₁ A) w = B₁ A (Q₁s w))
    (R : V₀ →ₗ[ℂ] V₀) (hR : ∀ f g, B₀ (R f) g = B₀ f (R g)) (Gπ : V₁ →ₗ[ℂ] V₁)
    (hGπ : ∀ A A', B₁ (Gπ A) A' = B₁ A (Gπ A')) (hzero : Q₁ ∘ₗ Gπ ∘ₗ D ∘ₗ R = 0) (Y : W →ₗ[ℂ] W) :
    R ∘ₗ Ds ∘ₗ Gπ ∘ₗ Q₁s = 0 ∧ R ∘ₗ Ds ∘ₗ (Gπ ∘ₗ Q₁s ∘ₗ Y) = 0 := by
  have h1 : R ∘ₗ Ds ∘ₗ Gπ ∘ₗ Q₁s = 0 := by
    refine LinearMap.ext fun w => hnd _ _ fun h => ?_
    have := LinearMap.congr_fun hzero h
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at this ⊢
    rw [← hR, ← hD, ← hGπ, ← hQ, this, map_zero, LinearMap.zero_apply, map_zero]
  refine ⟨h1, ?_⟩
  rw [← LinearMap.comp_assoc Y Q₁s Gπ, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc]
  have : R ∘ₗ Ds ∘ₗ Gπ ∘ₗ Q₁s = ((R ∘ₗ Ds) ∘ₗ Gπ) ∘ₗ Q₁s := by simp only [LinearMap.comp_assoc]
  rw [← this, h1, LinearMap.zero_comp]

/-- **The minimiser**: `⟨A, SA⟩ = ⟨HB, SHB⟩ + ⟨A - HB, S(A - HB)⟩`. -/
theorem minimiser_split (B₁ : LinearMap.BilinForm ℂ V₁) (hB₁ : ∀ A A', B₁ A A' = B₁ A' A)
    (BW : LinearMap.BilinForm ℂ W) (S : V₁ →ₗ[ℂ] V₁)
    (hS : ∀ A A', B₁ (S A) A' = B₁ A (S A')) (Q₁ : V₁ →ₗ[ℂ] W) (Q₁s : W →ₗ[ℂ] V₁)
    (hQ : ∀ A w, BW (Q₁ A) w = B₁ A (Q₁s w)) (A h : V₁) (Y : W) (hSh : S h = Q₁s Y) (hQA : Q₁ (A - h) = 0) :
    B₁ A (S A) = B₁ h (S h) + B₁ (A - h) (S (A - h)) := by
  have hcross : B₁ (A - h) (S h) = 0 := by rw [hSh, ← hQ, hQA, map_zero, LinearMap.zero_apply]
  have hcross' : B₁ h (S (A - h)) = 0 := by rw [← hS, hB₁, hcross]
  have e : A = h + (A - h) := by abel
  conv_lhs => rw [e]
  rw [map_add S, map_add B₁, LinearMap.add_apply, LinearMap.map_add (B₁ h), LinearMap.map_add (B₁ (A - h)), hcross,
    hcross']
  ring

end Algebra

/-- A number `c` with `|c + sd| ≤ Ks` for `0 < s ≤ ε` vanishes. -/
lemma lim_zero {c d K ε : ℝ} (hε : 0 < ε) (hK : 0 ≤ K) (h : ∀ s, 0 < s → s ≤ ε → |c + s * d| ≤ K * s) : c = 0 := by
  by_contra hc
  have hpos : 0 < |c| := abs_pos.2 hc
  set s := min ε (|c| / (2 * (K + |d| + 1))) with hsd
  have hden : 0 < 2 * (K + |d| + 1) := by positivity
  have hs0 : 0 < s := lt_min hε (div_pos hpos hden)
  have hsε : s ≤ ε := min_le_left _ _
  have hs1 : s * (K + |d| + 1) ≤ |c| / 2 := by
    have : s ≤ |c| / (2 * (K + |d| + 1)) := min_le_right _ _
    rw [le_div_iff₀ hden] at this
    linarith
  have h1 := h s hs0 hsε
  have h2 : |c| ≤ |c + s * d| + |s * d| := by
    have := abs_sub (c + s * d) (s * d)
    rwa [add_sub_cancel_right] at this
  have h3 : |s * d| = s * |d| := by rw [abs_mul, abs_of_pos hs0]
  nlinarith

/-- **The comparison of two expansions to the second order.** -/
theorem second_order_coeff {φ : ℝ → ℝ} {a b a' b' C ε : ℝ} (hε : 0 < ε)
    (h1 : ∀ s, |s| ≤ ε → |φ s - (s * a + s ^ 2 * b)| ≤ C * |s| ^ 3)
    (h2 : ∀ s, |s| ≤ ε → |φ s - (s * a' + s ^ 2 * b')| ≤ C * |s| ^ 3) : a = a' ∧ b = b' := by
  have hd : ∀ s, |s| ≤ ε → |s * (a - a') + s ^ 2 * (b - b')| ≤ 2 * C * |s| ^ 3 := fun s hs => by
    have := abs_sub (φ s - (s * a' + s ^ 2 * b')) (φ s - (s * a + s ^ 2 * b))
    have e : (φ s - (s * a' + s ^ 2 * b')) - (φ s - (s * a + s ^ 2 * b)) = s * (a - a') + s ^ 2 * (b - b') := by ring
    rw [e] at this
    linarith [h1 s hs, h2 s hs]
  have hC : 0 ≤ C := by
    have h := h1 ε (by rw [abs_of_pos hε])
    rw [abs_of_pos hε] at h
    have : 0 < ε ^ 3 := by positivity
    nlinarith [abs_nonneg (φ ε - (ε * a + ε ^ 2 * b))]
  have ha : a - a' = 0 := by
    refine lim_zero (d := b - b') hε (by positivity : 0 ≤ 2 * C * ε) fun s hs0 hsε => ?_
    have h := hd s (by rw [abs_of_pos hs0]; exact hsε)
    rw [abs_of_pos hs0] at h
    have e : s * (a - a') + s ^ 2 * (b - b') = s * ((a - a') + s * (b - b')) := by ring
    rw [e, abs_mul, abs_of_pos hs0] at h
    have h' : |(a - a') + s * (b - b')| ≤ 2 * C * s ^ 2 := by
      have : s * |(a - a') + s * (b - b')| ≤ s * (2 * C * s ^ 2) := by nlinarith
      exact le_of_mul_le_mul_left this hs0
    have h'' : 2 * C * s ^ 2 ≤ 2 * C * ε * s := by
      have := mul_le_mul_of_nonneg_left hsε (by positivity : (0 : ℝ) ≤ 2 * C * s)
      nlinarith
    linarith
  have hb : b - b' = 0 := by
    refine lim_zero (d := 0) hε (by positivity : 0 ≤ 2 * C) fun s hs0 hsε => ?_
    have h := hd s (by rw [abs_of_pos hs0]; exact hsε)
    rw [abs_of_pos hs0, ha, mul_zero, zero_add, abs_mul, abs_of_nonneg (sq_nonneg s)] at h
    rw [mul_zero, add_zero]
    have : s ^ 2 * |b - b'| ≤ s ^ 2 * (2 * C * s) := by nlinarith
    exact le_of_mul_le_mul_left this (by positivity)
  exact ⟨by linarith, by linarith⟩

section Path

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Positivity along a path of invertible symmetric operators.** -/
theorem posdef_path (T : unitInterval → E →L[ℝ] E) (hT : Continuous T)
    (hsym : ∀ t, (T t : E →ₗ[ℝ] E).IsSymmetric) (hinv : ∀ t, ∃ Ti : E →L[ℝ] E, T t * Ti = 1 ∧ Ti * T t = 1)
    (h0 : ∀ x, x ≠ 0 → 0 < ⟪x, T 0 x⟫_ℝ) : ∀ t x, x ≠ 0 → 0 < ⟪x, T t x⟫_ℝ := by
  set S : Set unitInterval := {t | ∀ x, x ≠ 0 → 0 < ⟪x, T t x⟫_ℝ} with hSd
  -- `S` is the set of the parameters with a nonnegative form
  have hS' : S = {t | ∀ x, 0 ≤ ⟪x, T t x⟫_ℝ} := by
    ext t
    constructor
    · intro h x
      by_cases hx : x = 0
      · simp [hx]
      · exact (h x hx).le
    · intro h
      obtain ⟨Ti, h1, h2⟩ := hinv t
      exact (PropagatorsCor.posdef_of_nonneg (T t) Ti (hsym t) h h1 h2).1
  have hclosed : IsClosed S := by
    rw [hS']
    have : {t : unitInterval | ∀ x, 0 ≤ ⟪x, T t x⟫_ℝ} = ⋂ x : E, {t | 0 ≤ ⟪x, T t x⟫_ℝ} := by ext t; simp
    rw [this]
    refine isClosed_iInter fun x => isClosed_le continuous_const ?_
    exact continuous_const.inner ((ContinuousLinearMap.apply ℝ E x).continuous.comp hT)
  have hopen : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro t₀ ht₀
    by_cases hE : ∃ x : E, x ≠ 0
    · obtain ⟨x₀, hx₀⟩ := hE
      have hne : (Metric.sphere (0 : E) 1).Nonempty := ⟨‖x₀‖⁻¹ • x₀, by simp [norm_smul, hx₀]⟩
      have hc : Continuous fun x : E => ⟪x, T t₀ x⟫_ℝ := continuous_id.inner (T t₀).continuous
      obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hne hc.continuousOn
      set m := ⟪u₀, T t₀ u₀⟫_ℝ
      have hu₀0 : u₀ ≠ 0 := by
        intro h; rw [h] at hu₀; simp at hu₀
      have hm : 0 < m := ht₀ u₀ hu₀0
      obtain ⟨r, hr, hball⟩ := Metric.continuous_iff.1 hT t₀ m hm
      refine ⟨r, hr, fun t ht x hx => ?_⟩
      have hTt : ‖T t - T t₀‖ < m := by
        have := hball t ht
        rwa [dist_eq_norm] at this
      set u := ‖x‖⁻¹ • x
      have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
      have hu : u ∈ Metric.sphere (0 : E) 1 := by simp [u, norm_smul, hxpos.ne']
      have hu1 : ‖u‖ = 1 := by simpa using hu
      have h1 : m ≤ ⟪u, T t₀ u⟫_ℝ := hmin hu
      have h2 : |⟪u, (T t - T t₀) u⟫_ℝ| ≤ ‖T t - T t₀‖ := by
        calc |⟪u, (T t - T t₀) u⟫_ℝ| ≤ ‖u‖ * ‖(T t - T t₀) u‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖u‖ * (‖T t - T t₀‖ * ‖u‖) := mul_le_mul_of_nonneg_left ((T t - T t₀).le_opNorm u) (norm_nonneg _)
          _ = ‖T t - T t₀‖ := by rw [hu1]; ring
      have h3 : 0 < ⟪u, T t u⟫_ℝ := by
        have e : ⟪u, T t u⟫_ℝ = ⟪u, T t₀ u⟫_ℝ + ⟪u, (T t - T t₀) u⟫_ℝ := by
          rw [ContinuousLinearMap.sub_apply, inner_sub_right]; ring
        rw [e]
        linarith [neg_abs_le ⟪u, (T t - T t₀) u⟫_ℝ]
      have e2 : ⟪x, T t x⟫_ℝ = ‖x‖ ^ 2 * ⟪u, T t u⟫_ℝ := by
        simp only [u, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
        field_simp
      rw [e2]
      positivity
    · push Not at hE
      exact ⟨1, one_pos, fun t _ x hx => absurd (hE x) hx⟩
  have hclopen : IsClopen S := ⟨hclosed, hopen⟩
  have h0S : (0 : unitInterval) ∈ S := h0
  rcases isClopen_iff.1 hclopen with h | h
  · rw [h] at h0S; exact absurd h0S (Set.notMem_empty _)
  · intro t
    have : t ∈ S := by rw [h]; trivial
    exact this

end Path

end LandauGauge
end CoreLean

end
