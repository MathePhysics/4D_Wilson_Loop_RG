module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.TaylorRemainder
import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.ContDiff.JetBoundsDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

/-!
# The part of weighted degree three of a holomorphic map

## Main definitions and results

For variables of weights one and two, `Complex.weightedCubic` is the third Taylor coefficient
along the curve `s ↦ (s • g, s ^ 2 • G)`. The two contributions are the diagonal of a symmetric
trilinear map (see `ContDiffAt.iteratedFDeriv_comp_perm`) and a mixed bilinear map.
We bound them separately on the domain
`‖g‖ + 2 * ‖G‖ < c`, then estimate the difference between two values and the Taylor remainder
after division by the cube of the scale.

## Implementation notes

The third-order chain rule identifies the coefficient. Applying Cauchy's estimate in the
first variable on three successive balls of radius `c / 3` gives the polarisation constant
`3 ^ 3 / 3!` directly. The mixed term uses the two radii `c / 2` and `c / 4`.

## References

Supplement `S-lem:two-lattice-current` (iii), affine fields on one lattice.
-/

@[expose] public section

open Metric Topology Asymptotics

namespace Complex

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The Taylor tail after division by the cube of the argument, for a function whose first
three coefficients vanish (Supplement `S-lem:two-lattice-current` (iii)). -/
theorem norm_inv_pow_three_smul_sub_le [CompleteSpace F] {φ : ℂ → F} {R S t : ℝ} (hR : 2 ≤ R)
    (hφ : DifferentiableOn ℂ φ (ball 0 R)) (hS : ∀ z ∈ ball (0 : ℂ) R, ‖φ z‖ ≤ S)
    (h0 : φ 0 = 0) (h1 : deriv φ 0 = 0) (h2 : iteratedDeriv 2 φ 0 = 0) (ht : 0 < t)
    (ht1 : t ≤ 1) :
    ‖((t : ℂ) ^ 3)⁻¹ • φ t - (6 : ℂ)⁻¹ • iteratedDeriv 3 φ 0‖ ≤ 2 * S * t / R ^ 4 := by
  have hR₀ : 0 < R := by linarith
  have htn : ‖(t : ℂ)‖ = t := by rw [norm_real, Real.norm_of_nonneg ht.le]
  have h := (hφ.analyticOnNhd isOpen_ball).norm_sub_taylor_le_of_half_radius hR₀ hS
    (v := (t : ℂ)) (by rw [htn]; linarith) 4
  norm_num [Finset.sum_range_succ, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
    h0, h1, h2, Nat.factorial, abs_of_pos ht] at h
  have hne : (t : ℂ) ^ 3 ≠ 0 := by exact_mod_cast (pow_pos ht 3).ne'
  rw [one_div, smul_comm (6 : ℂ)⁻¹] at h
  have hmul := mul_le_mul_of_nonneg_left h (norm_nonneg (((t : ℂ) ^ 3)⁻¹))
  rw [← norm_smul, smul_sub, inv_smul_smul₀ hne, norm_inv, norm_pow, htn] at hmul
  exact hmul.trans_eq (by field_simp)

/-- The part of degree three for weights one and two, denoted by `𝐅_ν` for the affine
current in Supplement `S-lem:two-lattice-current` (iii). -/
noncomputable def weightedCubic (Φ : E × E' → F) (g : E) (G : E') : F :=
  (6 : ℂ)⁻¹ • iteratedFDeriv ℂ 3 Φ 0 (fun _ ↦ (g, 0)) +
    iteratedFDeriv ℂ 2 Φ 0 ![(g, 0), (0, G)]

variable {Φ : E × E' → F}

/-- The weighted cubic is the third Taylor coefficient on a quadratic curve
(Supplement `S-lem:two-lattice-current` (iii)). -/
theorem weightedCubic_eq_iteratedDeriv [CompleteSpace F] (hΦ : AnalyticAt ℂ Φ 0) (g : E)
    (G : E') :
    weightedCubic Φ g G = (6 : ℂ)⁻¹ • iteratedDeriv 3 (fun s : ℂ ↦ Φ (s • g, s ^ 2 • G)) 0 := by
  let p : ℂ → E × E' := fun s ↦ (s • g, s ^ 2 • G)
  have hp : p 0 = 0 := by simp [p]
  have h₁ : deriv p = fun s ↦ (g, (2 * s) • G) := by
    funext s
    simpa [p] using (((hasDerivAt_id s).smul_const g).prodMk
      ((hasDerivAt_pow 2 s).smul_const G)).deriv
  have h₂ : iteratedDeriv 2 p = fun _ ↦ (0, (2 : ℂ) • G) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, h₁]
    funext s
    simpa using ((hasDerivAt_const s g).prodMk
      (((hasDerivAt_id s).const_mul 2).smul_const G)).deriv
  have h₃ : iteratedDeriv 3 p 0 = 0 := by rw [iteratedDeriv_succ, h₂, deriv_const']
  have hsymm := (hΦ.contDiffAt (n := 2)).isSymmSndFDerivAt (by simp)
  change weightedCubic Φ g G = (6 : ℂ)⁻¹ • iteratedDeriv 3 (Φ ∘ p) 0
  rw [iteratedDeriv_vcomp_three (by rw [hp]; exact hΦ.contDiffAt) (by unfold p; fun_prop),
    h₁, h₂, h₃, hp]
  simp only [weightedCubic, mul_zero, zero_smul, map_zero, add_zero, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hsymm (0, (2 : ℂ) • G) (g, 0), show ((0 : E), (2 : ℂ) • G) = (2 : ℂ) • (0, G) by simp,
    map_smul]
  module

/-- Scaling the two arguments with weights one and two scales the coefficient by the cube
(Supplement `S-lem:two-lattice-current` (iii)). -/
theorem weightedCubic_smul (Φ : E × E' → F) (a : ℂ) (g : E) (G : E') :
    weightedCubic Φ (a • g) (a ^ 2 • G) = a ^ 3 • weightedCubic Φ g G := by
  have h := (iteratedFDeriv ℂ 3 Φ 0).map_smul_univ (fun _ ↦ a) (fun _ ↦ (g, 0))
  simp only [Finset.prod_const, Finset.card_fin] at h
  simp only [weightedCubic, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show (a • g, (0 : E')) = a • (g, 0) by simp, h,
    show ((0 : E), a ^ 2 • G) = a ^ 2 • (0, G) by simp, map_smul,
    map_smul, smul_apply]
  module

/-- Both summands of the weighted cubic in Supplement `S-lem:two-lattice-current` (iii)
contain the first variable. -/
@[simp] theorem weightedCubic_zero_left (Φ : E × E' → F) (G : E') :
    weightedCubic Φ 0 G = 0 := by
  simp [weightedCubic, iteratedFDeriv_succ_apply_right (n := 2), iteratedFDeriv_two_apply,
    show ((0 : E), (0 : E')) = (0 : E × E') from rfl]

variable [CompleteSpace F]

/-- An order-`n` bound on a holomorphic germ kills all coefficients below `n`. Use `n = 3`
on each quadratic curve in Supplement `S-lem:two-lattice-current` (iii). -/
theorem iteratedDeriv_eq_zero_of_isBigO_pow {φ : ℂ → F} (hφ : AnalyticAt ℂ φ 0) {n k : ℕ}
    (h : φ =O[𝓝 0] fun s ↦ ‖s‖ ^ n) (hk : k < n) : iteratedDeriv k φ 0 = 0 := by
  obtain ⟨C, hC, hO⟩ := h.exists_pos
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff_ball.1
    (hφ.eventually_analyticAt.and (hO.bound.and (ball_mem_nhds (0 : ℂ) zero_lt_one)))
  have ha : AnalyticOnNhd ℂ φ (ball 0 δ) := fun z hz ↦ (hd z hz).1
  rw [iteratedDeriv_eq_iteratedFDeriv]
  apply ha.iteratedFDeriv_apply_eq_zero_of_line (K := C) hδ
  · intro s hs
    simpa using hs
  intro s hs
  obtain ⟨hb, hlt⟩ := (hd s (mem_ball_zero_iff.2 hs)).2
  rw [norm_pow, norm_norm] at hb
  simp only [smul_eq_mul, mul_one, zero_add]
  exact hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _)
    (mem_ball_zero_iff.1 hlt).le hk) hC.le)

/-- The coefficients of weights zero, one and two vanish under the growth bound of
Supplement `S-lem:two-lattice-current` (iii), taken along just one quadratic curve. -/
theorem iteratedDeriv_comp_quadratic_eq_zero_of_isBigO (hΦ : AnalyticAt ℂ Φ 0) {g : E} {G : E'}
    (h : (fun s : ℂ ↦ Φ (s • g, s ^ 2 • G)) =O[𝓝 0] fun s ↦ ‖s‖ ^ 3) :
    ∀ k ≤ 2, iteratedDeriv k (fun s : ℂ ↦ Φ (s • g, s ^ 2 • G)) 0 = 0 := by
  intro k hk
  let p : ℂ → E × E' := fun s ↦ (s • g, s ^ 2 • G)
  have hp : p 0 = 0 := by simp [p]
  have ha : AnalyticAt ℂ Φ (p 0) := hp.symm ▸ hΦ
  exact iteratedDeriv_eq_zero_of_isBigO_pow (ha.comp (by unfold p; fun_prop)) h (by omega)

variable {c S : ℝ} (hc : 0 < c)
  (hΦ : AnalyticOnNhd ℂ Φ {p | ‖p.1‖ + 2 * ‖p.2‖ < c})
  (hS : ∀ p : E × E', ‖p.1‖ + 2 * ‖p.2‖ < c → ‖Φ p‖ ≤ S)

include hc hΦ hS

/-- Cauchy's estimate for the trilinear term of Supplement `S-lem:two-lattice-current` (iii),
with the factor `3 ^ 3 / 3!`. -/
theorem norm_iteratedFDeriv_three_inl_le (g₁ g₂ g₃ : E) :
    ‖iteratedFDeriv ℂ 3 Φ 0 ![(g₁, 0), (g₂, 0), (g₃, 0)]‖ / 6 ≤
      9 / 2 * S / c ^ 3 * ‖g₁‖ * ‖g₂‖ * ‖g₃‖ := by
  let L := ContinuousLinearMap.inl ℂ E E'
  have hmem (x : E) (hx : x ∈ ball 0 c) : ‖(L x).1‖ + 2 * ‖(L x).2‖ < c := by
    simpa [L] using hx
  have ha : AnalyticOnNhd ℂ (Φ ∘ L) (ball 0 c) := fun x hx ↦
    (hΦ _ (hmem x hx)).comp (L.analyticAt x)
  have h := ha.norm_iteratedFDeriv_le_of_ball (fun x hx ↦ hS _ (hmem x hx))
    (by positivity : 0 < c / 3) 3 (mem_ball_self hc) (ball_subset_ball (by push_cast; linarith))
  have he := (iteratedFDeriv ℂ 3 (Φ ∘ L) 0).le_opNorm ![g₁, g₂, g₃]
  have hd := (hΦ _ (hmem 0 (mem_ball_self hc))).contDiffAt (n := 3)
  have heq : (fun i ↦ L (![g₁, g₂, g₃] i)) = ![(g₁, 0), (g₂, 0), (g₃, 0)] := by
    funext i
    fin_cases i <;> rfl
  have he' := he.trans (mul_le_mul_of_nonneg_right h
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
  rw [L.iteratedFDeriv_comp_right_of_contDiffAt hd (by norm_num), map_zero,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, heq] at he'
  refine (div_le_div_of_nonneg_right he' (by norm_num : (0 : ℝ) ≤ 6)).trans_eq ?_
  rw [Fin.prod_univ_three]
  change S / (c / 3) ^ 3 * (‖g₁‖ * ‖g₂‖ * ‖g₃‖) / 6 = _
  ring

/-- Cauchy's estimate for the mixed bilinear term of Supplement
`S-lem:two-lattice-current` (iii). -/
theorem norm_iteratedFDeriv_two_inl_inr_le (g : E) (G : E') :
    ‖iteratedFDeriv ℂ 2 Φ 0 ![(g, 0), (0, G)]‖ ≤ 8 * S / c ^ 2 * ‖g‖ * ‖G‖ := by
  have hline (s : ℂ) (hs : ‖s‖ * ‖g‖ < c / 2) :
      0 + s • (g, (0 : E')) ∈ {p : E × E' | ‖p.1‖ + 2 * ‖p.2‖ < c} := by
    simpa [norm_smul] using hs.trans (half_lt_self hc)
  have hd (s : ℂ) (hs : ‖s‖ * ‖g‖ < c / 2) :
      ‖fderiv ℂ Φ (0 + s • (g, 0)) (0, G)‖ ≤ S * ‖G‖ / (c / 4) := by
    have hmem (t : ℂ) (ht : ‖t‖ * ‖G‖ < c / 4) :
        0 + s • (g, 0) + t • (0, G) ∈ {p : E × E' | ‖p.1‖ + 2 * ‖p.2‖ < c} := by
      simp only [Set.mem_ofPred_eq, zero_add, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_zero, add_zero, norm_smul]
      linarith
    simpa only [iteratedFDeriv_one_apply, Nat.factorial_one, Nat.cast_one, one_mul, pow_one]
      using hΦ.norm_iteratedFDeriv_apply_le_of_line (norm_nonneg G)
        (by positivity : 0 < c / 4) hmem (fun t ht ↦ hS _ (hmem t ht)) 1
  let A := ContinuousLinearMap.apply ℂ F ((0 : E), G)
  have ha : AnalyticOnNhd ℂ (A ∘ fderiv ℂ Φ)
      {p | ‖p.1‖ + 2 * ‖p.2‖ < c} :=
    fun p hp ↦ (A.analyticAt _).comp (hΦ p hp).fderiv
  have h := ha.norm_iteratedFDeriv_apply_le_of_line (norm_nonneg g)
    (half_pos hc) hline hd 1
  have h₀ : AnalyticAt ℂ Φ 0 := hΦ _ (by simpa using hc)
  rw [iteratedFDeriv_one_apply, A.fderiv_comp_left h₀.fderiv.differentiableAt] at h
  rw [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine h.trans_eq ?_
  norm_num
  ring

/-- The difference estimate for the weighted cubic of Supplement
`S-lem:two-lattice-current` (iii), with an explicit constant. -/
theorem norm_weightedCubic_sub_le (g g' : E) (G G' : E') :
    ‖weightedCubic Φ g G - weightedCubic Φ g' G'‖ ≤
      max (9 / 2 * S / c ^ 3) (8 * S / c ^ 2) *
        ((‖g‖ + ‖g'‖) ^ 2 * ‖g - g'‖ + ‖G‖ * ‖g - g'‖ + ‖g'‖ * ‖G - G'‖) := by
  let C := max (9 / 2 * S / c ^ 3) (8 * S / c ^ 2)
  let T (x y z : E) := (6 : ℂ)⁻¹ •
    fderiv ℂ (fderiv ℂ (fderiv ℂ Φ)) 0 (x, 0) (y, 0) (z, 0)
  let B (x : E) (Y : E') := fderiv ℂ (fderiv ℂ Φ) 0 (x, 0) (0, Y)
  have hT (x y z : E) : ‖T x y z‖ ≤ C * ‖x‖ * ‖y‖ * ‖z‖ := by
    have h := norm_iteratedFDeriv_three_inl_le hc hΦ hS x y z
    rw [iteratedFDeriv_succ_apply_right (n := 2), iteratedFDeriv_two_apply] at h
    dsimp only [T]
    rw [norm_smul, norm_inv, show ‖(6 : ℂ)‖ = 6 by norm_num, inv_mul_eq_div]
    refine h.trans ?_
    gcongr
    exact le_max_left _ _
  have hB (x : E) (Y : E') : ‖B x Y‖ ≤ C * ‖x‖ * ‖Y‖ := by
    have h := norm_iteratedFDeriv_two_inl_inr_le hc hΦ hS x Y
    rw [iteratedFDeriv_two_apply] at h
    refine h.trans ?_
    gcongr
    exact le_max_right _ _
  have he (x : E) (Y : E') : weightedCubic Φ x Y = T x x x + B x Y := by
    rw [weightedCubic, iteratedFDeriv_succ_apply_right (n := 2), iteratedFDeriv_two_apply,
      iteratedFDeriv_two_apply]
    rfl
  have hdiff : weightedCubic Φ g G - weightedCubic Φ g' G' =
      T (g - g') g g + T g' (g - g') g + T g' g' (g - g') +
        B (g - g') G + B g' (G - G') := by
    rw [he, he]
    dsimp only [T, B]
    rw [show (g - g', (0 : E')) = (g, 0) - (g', 0) by simp,
      show ((0 : E), G - G') = (0, G) - (0, G') by simp]
    simp only [map_sub, sub_apply, smul_sub]
    abel
  rw [hdiff]
  have h := norm_add_le_of_le (hT (g - g') g g) (hT g' (g - g') g)
  have h' := norm_add_le_of_le h (hT g' g' (g - g'))
  refine (norm_add_le_of_le (norm_add_le_of_le h' (hB (g - g') G)) (hB g' (G - G'))).trans ?_
  have hS₀ : 0 ≤ S := (norm_nonneg _).trans (hS 0 (by simpa using hc))
  have hC : 0 ≤ C := by unfold C; positivity
  change _ ≤ C * _
  linarith only [show 0 ≤ C * ‖g‖ * ‖g'‖ * ‖g - g'‖ by positivity]

/-- The scaled remainder of Supplement `S-lem:two-lattice-current` (iii) for data of size
`σ ≤ c / 12`. Only the coefficients at this pair of arguments need to vanish. -/
theorem norm_inv_pow_three_smul_sub_weightedCubic_le {σ t : ℝ} {g : E} {G : E'}
    (hg : ‖g‖ ≤ σ) (hG : ‖G‖ ≤ σ) (hσ : σ ≤ c / 12)
    (hvan : ∀ k ≤ 2, iteratedDeriv k (fun s : ℂ ↦ Φ (s • g, s ^ 2 • G)) 0 = 0)
    (ht : 0 < t) (ht1 : t ≤ 1) :
    ‖((t : ℂ) ^ 3)⁻¹ • Φ ((t : ℂ) • g, (t : ℂ) ^ 2 • G) - weightedCubic Φ g G‖ ≤
      18 * S / c ^ 2 * t * σ ^ 2 := by
  have h₀ : AnalyticAt ℂ Φ 0 := hΦ _ (by simpa using hc)
  rcases ((norm_nonneg _).trans hg).eq_or_lt with h | hσ₀
  · subst σ
    obtain rfl := norm_le_zero_iff.1 hg
    obtain rfl := norm_le_zero_iff.1 hG
    have hz : Φ (0, 0) = 0 := by simpa using hvan 0 (by norm_num)
    simp [hz]
  rw [weightedCubic_eq_iteratedDeriv h₀]
  let R := Real.sqrt (c / (3 * σ))
  have hR : 2 ≤ R := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).2
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hR₂ : R ^ 2 = c / (3 * σ) := Real.sq_sqrt (by positivity)
  have hmem (s : ℂ) (hs : s ∈ ball (0 : ℂ) R) :
      ‖s • g‖ + 2 * ‖s ^ 2 • G‖ < c := by
    rw [mem_ball_zero_iff] at hs
    rw [norm_smul, norm_smul, norm_pow]
    calc
      _ ≤ R ^ 2 * σ + 2 * (‖s‖ ^ 2 * σ) := by
        gcongr
        nlinarith
      _ < R ^ 2 * σ + 2 * (R ^ 2 * σ) := by gcongr
      _ = c := by rw [hR₂]; field_simp; ring
  have hp : Differentiable ℂ (fun z : ℂ ↦ (z • g, z ^ 2 • G)) := by fun_prop
  have hd : DifferentiableOn ℂ (fun s : ℂ ↦ Φ (s • g, s ^ 2 • G)) (ball 0 R) :=
    fun s hs ↦ ((hΦ _ (hmem s hs)).differentiableAt.comp s (hp s)).differentiableWithinAt
  have h := norm_inv_pow_three_smul_sub_le hR hd (fun s hs ↦ hS _ (hmem s hs))
    (by simpa only [iteratedDeriv_zero] using hvan 0 (by norm_num))
    (by simpa only [iteratedDeriv_one] using hvan 1 (by norm_num)) (hvan 2 le_rfl) ht ht1
  refine h.trans_eq ?_
  rw [show R ^ 4 = (R ^ 2) ^ 2 by ring, hR₂]
  field_simp
  ring

end Complex
