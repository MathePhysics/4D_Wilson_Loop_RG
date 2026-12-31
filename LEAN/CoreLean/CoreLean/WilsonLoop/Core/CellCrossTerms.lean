module

public import CoreLean.WilsonLoop.Core.CellWard
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.TaylorRemainder

/-!
# Comparison with the quadratic term of an affine field

Core `lem:cell-smooth`, "The third order" and "The quadratic part". Use a linear
chart on a polydisc for the transformed pair, the affine part and the remainder.
Only the transformed pair has to belong to the half polydisc. The chart need
not be injective and the gradient need not be small.

## Main statements

`norm_sub_affine_quadratic_le` separates the affine term from the Taylor expansion.
`cell_cross_terms_le` combines the cubic error and the quadratic cross terms.
-/

@[expose] public section

open Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

section Estimate

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] {M : ℝ}

private theorem norm_half_diagonal_sub_le (D : V →L[ℂ] V →L[ℂ] ℂ)
    (hd : ‖D‖ ≤ 4 * M) (a r : V) :
    ‖(2 : ℂ)⁻¹ • (D (a + r) (a + r) - D a a)‖ ≤
      2 * M * (2 * ‖a‖ * ‖r‖ + ‖r‖ ^ 2) := by
  have he : D (a + r) (a + r) - D a a = D a r + D r a + D r r := by
    simp
    abel
  have h (x y : V) : ‖D x y‖ ≤ 4 * M * ‖x‖ * ‖y‖ :=
    (D.le_opNorm₂ x y).trans (by gcongr)
  rw [he, norm_smul, norm_inv, show ‖(2 : ℂ)‖ = 2 by norm_num]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (h a r) (h r a))) (h r r))) (by norm_num :
      0 ≤ (2 : ℝ)⁻¹)).trans_eq ?_
  ring

/-- Core `lem:cell-smooth`. Cauchy's estimates for the cubic, mixed and
remainder-squared terms with a null direction of the Hessian removed. -/
theorem norm_sub_affine_quadratic_le {f : W → ℂ} (hf : ContDiffAt ℂ 2 f 0)
    (h₀ : fderiv ℂ f 0 = 0) (T : V →L[ℂ] W)
    (ha : AnalyticOnNhd ℂ (f ∘ T) (ball 0 1)) (hb : ∀ x ∈ ball 0 1, ‖f (T x)‖ ≤ M)
    {p : V} (hp : ‖p‖ ≤ 1 / 2) (a r : V) {u : W} (he : T p = u + T (a + r))
    (hu : ∀ y, fderiv ℂ (fderiv ℂ f) 0 u y = 0) :
    ‖f (T p) - f 0 - (2 : ℂ)⁻¹ • fderiv ℂ (fderiv ℂ f) 0 (T a) (T a)‖ ≤
      2 * M * ‖p‖ ^ 3 + 2 * M * (2 * ‖a‖ * ‖r‖ + ‖r‖ ^ 2) := by
  let D := fderiv ℂ (fderiv ℂ (f ∘ T)) 0
  have hf' : ContDiffAt ℂ 2 f (T 0) := by rwa [map_zero]
  have h₁ : fderiv ℂ (f ∘ T) 0 = 0 := by
    rw [fderiv_comp _ (hf'.differentiableAt (by decide)) (T.differentiableAt), map_zero, h₀]
    rfl
  have hD (x y : V) : D x y = fderiv ℂ (fderiv ℂ f) 0 (T x) (T y) := by
    simpa only [D, Function.comp_def, map_zero] using T.fderiv_fderiv_comp_right_apply hf' x y
  have heq : D p p = D (a + r) (a + r) := by
    rw [hD, he, map_add (fderiv ℂ (fderiv ℂ f) 0), add_apply, hu, zero_add, map_add,
      hf.isSymmSndFDerivAt (by simp) (T (a + r)) u, hu, zero_add, hD]
  have hd : ‖D‖ ≤ 4 * M := by
    have he' : (1 : ℝ) = 2 * (1 / 2) := by norm_num
    have ha' : AnalyticOnNhd ℂ (f ∘ T) (ball 0 (2 * (1 / 2))) := by rwa [← he']
    exact (ha'.norm_fderiv_fderiv_le_of_ball (by norm_num) (by rwa [← he'])).trans_eq (by ring)
  have htail : ‖f (T p) - f 0 - (2 : ℂ)⁻¹ • D p p‖ ≤ 2 * M * ‖p‖ ^ 3 := by
    simpa only [h₁, Function.comp_apply, zero_add, map_zero, zero_apply, sub_zero, div_one]
      using ha.norm_taylor_remainder_two_le_of_ball one_pos hb hp
  rw [← hD, ← sub_add_sub_cancel _ ((2 : ℂ)⁻¹ • D p p), ← smul_sub]
  refine (norm_add_le _ _).trans (add_le_add htail ?_)
  rw [heq]
  exact norm_half_diagonal_sub_le D hd a r

end Estimate

open RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] {C : CubeSystem} {P : PairSpaceParams N C G}
    {P₀ : DerivedConstants P.setting.hG C.L} {j : ℕ} {hj : j ≤ C.k}
    {E : RegularFamily N (C.pi j hj) (C.cells j hj)} {α₀ α₁ E₀ κ : ℝ}

/-- Holomorphy of a term on a linear chart of the free pair coordinates. -/
theorem RegularFamily.IsRegular.analyticOnNhd_pairTerm_chart
    (hE : E.IsRegular G (fun X ↦ pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀) E₀ κ)
    {X : Finset (C.pi j hj).Idx} (hX : X ∈ Cubes.domains (C.pi j hj).num)
    {z : (C.cells j hj).Idx} (hz : z ∈ (C.cells j hj).pointsIn ((C.pi j hj).unionSites X))
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (T : V →L[ℂ] (CellPairIdx C.size → G.lieCSubmodule P.setting.hG))
    (hm : ∀ v ∈ ball 0 1, pairExp P.setting.hG ((C.pi j hj).unionSites X) (T v) ∈
      pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀) :
    AnalyticOnNhd ℂ (E.pairTerm P.setting.hG X z ∘ T) (ball 0 1) := by
  refine ((hE.holomorphicNear _ hX _ hz).holomorphicOn.differentiableOn_comp
    (φ := pairExp P.setting.hG ((C.pi j hj).unionSites X) ∘ T)
    ((differentiable_pairExp _).comp T.differentiable).differentiableOn
    (fun v hv ↦ ⟨hm v hv, ?_⟩)).analyticOnNhd_of_finiteDimensional isOpen_ball
  obtain ⟨_, _, hrep, -⟩ := hm v hv
  exact fun b ↦ ⟨hrep.U_mem_complexified P.setting.hG b, hrep.J_mem b⟩

/-- Core `lem:cell-smooth`, "The quadratic part". For a linear chart of free pairs
in the space of the term, estimate its difference from the affine Hessian. The
coordinates `p,a,r` represent the transformed pair, the affine field and the
remainder with the entire second entry, respectively. -/
theorem RegularFamily.IsRegular.norm_pairTerm_sub_affine_le
    (hE : E.IsRegular G (fun X ↦ pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀) E₀ κ)
    (hsimple : G.IsSimple) (hL : 28 ≤ C.L) (hP₀ : P₀.Good)
    (hP : P.setting.consts.SameNumbers P₀) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    {X : Finset (C.pi j hj).Idx} (hX : X ∈ Cubes.domains (C.pi j hj).num)
    {z : (C.cells j hj).Idx} (hz : z ∈ (C.cells j hj).pointsIn ((C.pi j hj).unionSites X))
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (T : V →L[ℂ] (CellPairIdx C.size → G.lieCSubmodule P.setting.hG))
    (hm : ∀ v ∈ ball 0 1, pairExp P.setting.hG ((C.pi j hj).unionSites X) (T v) ∈
      pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀)
    {p : V} (hp : ‖p‖ ≤ 1 / 2) (a r : V) {l : Site C.size → G.lieCSubmodule P.setting.hG}
    (he : T p = pairGradient l + T (a + r)) :
    ‖E.pairTerm P.setting.hG X z (T p) - E.pairTerm P.setting.hG X z 0 -
      (2 : ℂ)⁻¹ • fderiv ℂ (fderiv ℂ (E.pairTerm P.setting.hG X z)) 0 (T a) (T a)‖ ≤
      2 * (E₀ * Real.exp (-κ * (C.pi j hj).linSize X)) * ‖p‖ ^ 3 +
      2 * (E₀ * Real.exp (-κ * (C.pi j hj).linSize X)) * (2 * ‖a‖ * ‖r‖ + ‖r‖ ^ 2) := by
  obtain ⟨hf, h₀, hward⟩ := hE.pairTerm_ward hsimple hL hP₀ rfl hP hα₀ hα₁ hX hz
  refine norm_sub_affine_quadratic_le hf.contDiffAt h₀ T ?_
    (fun v hv ↦ hE.norm_le _ hX _ hz _ (hm v hv)) hp a r he (hward l)
  exact hE.analyticOnNhd_pairTerm_chart hX hz T hm

/-! ### Powers of the scale ratio and of the diameter -/

/-- Core `lem:cell-smooth`. With `D = (d+2) M` and `B = E₀ exp(-κ d)`, absorb
the cubic, mixed and double remainder. In the last term keep the fourth power
of `D`, without requiring `D h^β ≤ 1`. -/
theorem cell_cross_terms_le {D K B h t β p a r : ℝ}
    (hD : 1 ≤ D) (hK : 0 ≤ K) (hB : 0 ≤ B) (hh : h ∈ Set.Ioc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hr₀ : 0 ≤ r) (hp : p ≤ K * D * h ^ 2 * t)
    (ha : a ≤ K * D * h ^ 2 * t) (hr : r ≤ K * D ^ 2 * h ^ (2 + β) * t) :
    2 * B * p ^ 3 + 2 * B * (2 * a * r + r ^ 2) ≤
      (2 * K ^ 3 + 6 * K ^ 2) * B * D ^ 4 * h ^ (4 + β) := by
  have hh₀ := hh.1
  have hd : 0 ≤ D := by linarith
  have hp' := hp.trans (mul_le_of_le_one_right (by positivity) ht.2)
  have ha' := ha.trans (mul_le_of_le_one_right (by positivity) ht.2)
  have hr' := hr.trans (mul_le_of_le_one_right (by positivity) ht.2)
  have h₃ : h ^ 6 ≤ h ^ (4 + β) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2 (by norm_num; linarith [hβ.2])
  have h₂ : h ^ (2 + β) ≤ h ^ 2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2 (by norm_num; linarith [hβ.1])
  have hh' : h ^ (4 + β) = h ^ 2 * h ^ (2 + β) := by
    rw [show 4 + β = 2 + (2 + β) by ring, Real.rpow_add hh.1, Real.rpow_two]
  have hD' : D ^ 3 ≤ D ^ 4 := pow_le_pow_right₀ hD (by decide)
  have hc : p ^ 3 ≤ K ^ 3 * D ^ 4 * h ^ (4 + β) := by
    calc
      _ ≤ (K * D * h ^ 2) ^ 3 := (Odd.strictMono_pow (by decide : Odd 3)).monotone hp'
      _ = K ^ 3 * D ^ 3 * h ^ 6 := by ring
      _ ≤ _ := by gcongr
  have hm : a * r ≤ K ^ 2 * D ^ 4 * h ^ (4 + β) := by
    calc
      _ ≤ K * D * h ^ 2 * (K * D ^ 2 * h ^ (2 + β)) := by gcongr
      _ = K ^ 2 * D ^ 3 * h ^ (4 + β) := by rw [hh']; ring
      _ ≤ _ := by gcongr
  have hs : r ^ 2 ≤ K ^ 2 * D ^ 4 * h ^ (4 + β) := by
    rw [sq r]
    calc
      _ ≤ K * D ^ 2 * h ^ 2 * (K * D ^ 2 * h ^ (2 + β)) :=
        mul_le_mul (hr'.trans (by gcongr)) hr' hr₀ (by positivity)
      _ = _ := by rw [hh']; ring
  rw [mul_assoc 2 a r]
  refine (add_le_add (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2 * B))
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hm
      (by norm_num : (0 : ℝ) ≤ 2)) hs) (by positivity : 0 ≤ 2 * B))).trans_eq ?_
  ring

/-- Core `lem:cell-smooth`, "The quadratic part". Beyond the cutoff the two
spare powers of the diameter absorb `h^(-β)` even before summation. This leaves
the full exponential weight of each omitted domain available for the sum. -/
theorem cell_omitted_factor_le {L m : ℕ} (hL : 1 ≤ L) (hm : 1 ≤ m)
    {d M β : ℝ} (hd : ((L ^ (m - 1) / 8 : ℕ) : ℝ) < d) (hM : 1 ≤ M) (hβ : β ≤ 1) :
    ((d + 2) * M) ^ 2 * ((L : ℝ) ^ m)⁻¹ ^ 4 ≤
      8 * L * ((d + 2) * M) ^ 4 * ((L : ℝ) ^ m)⁻¹ ^ (4 + β) := by
  have hl : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  have hl₀ : 0 < (L : ℝ) := by linarith
  have hh : 0 < ((L : ℝ) ^ m)⁻¹ := by positivity
  have h₁ : ((L : ℝ) ^ m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hl)
  have h₂ : ((L : ℝ) ^ m)⁻¹ ≤ ((L : ℝ) ^ m)⁻¹ ^ β := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hh h₁ hβ
  have hd₀ : 0 ≤ d := le_trans (by positivity) hd.le
  have hD : 1 ≤ (d + 2) * M := one_le_mul_of_one_le_of_one_le (by linarith) hM
  have hc : (L : ℝ) ^ (m - 1) ≤ 8 * (d + 2) := by
    have h : L ^ (m - 1) ≤ 8 * (L ^ (m - 1) / 8 + 1) := by omega
    refine (show (L : ℝ) ^ (m - 1) ≤ 8 * (↑(L ^ (m - 1) / 8 : ℕ) + 1 : ℝ)
      by exact_mod_cast h).trans (by linarith)
  have hx : (L : ℝ) ^ m ≤ 8 * L * ((d + 2) * M) ^ 2 := by
    calc
      _ = (L : ℝ) * (L : ℝ) ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel hm]
      _ ≤ (L : ℝ) * (8 * (d + 2)) := by gcongr
      _ = 8 * L * (d + 2 : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((le_mul_of_one_le_right (by positivity) hM).trans (le_self_pow₀ hD (by decide)))
        (by positivity)
  have hy : 1 ≤ 8 * L * ((d + 2) * M) ^ 2 * ((L : ℝ) ^ m)⁻¹ ^ β :=
    (show (1 : ℝ) = (L : ℝ) ^ m * ((L : ℝ) ^ m)⁻¹ from
      (mul_inv_cancel₀ (by positivity)).symm).trans_le (by gcongr)
  rw [Real.rpow_add hh, Real.rpow_ofNat]
  exact (le_mul_of_one_le_right (by positivity) hy).trans_eq (by ring)

end CoreLean.WilsonLoop
