module

public import CoreLean.HessianBound
public import CoreLean.WilsonLoop.Core.BaseAffineForm
public import CoreLean.WilsonLoop.Core.BasePlaquettes

/-!
# The sources of the affine form at a base

The response to the affine form `g` of a field at a site `x` is `𝒞` of five sources (Core, `eq:affine-terms`). This
file bounds the first three at the configuration `V` of a base, on the bonds whose neighbourhood lies in `Y`: the
curl `D^*Dg`, the gradient of the divergence `DD^*g`, and the plaquette term `Δ'(V)g`. Each is at most a multiple of
`T/a³`, in the unit `a = a(x)`.

## Main statements

* `CoreLean.WilsonLoop.norm_Dfw_Dbw_le_of_norm_Ad_le`: the mixed second difference at a complex configuration.
* `CoreLean.WilsonLoop.IsBaseRep.hs_plaq_cutConfig_sub_one_le`: the plaquettes of `V`.
* `CoreLean.WilsonLoop.LocalisedSetting.IsAffineFormAt.norm_curl_le`,
  `CoreLean.WilsonLoop.LocalisedSetting.IsAffineFormAt.norm_gradient_divergence_le`,
  `CoreLean.WilsonLoop.LocalisedSetting.IsAffineFormAt.norm_hessOp_le`: the three sources.

## References

* Core, `lem:collar-response`, "The curl", "The divergence", "The plaquettes"; `cor:moved-plaquette`,
  `eq:hessian`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports

section General

variable {N n : ℕ} [NeZero n] {V : Config N n} {a₀ : ℝ}

omit [NeZero n] in
/-- A matrix near `1` acts almost trivially: `‖Ad_P Z - Z‖ ≤ 4p‖Z‖` for `‖P - 1‖ ≤ p ≤ ½`. -/
theorem norm_Ad_sub_le_of_norm_sub_one_le {P : (Matrix (Fin N) (Fin N) ℂ)ˣ} {p : ℝ}
    (hp : ‖(P : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ p) (hp₁ : p ≤ 1 / 2) (Z : Matrix (Fin N) (Fin N) ℂ) :
    ‖Ad P Z - Z‖ ≤ 4 * p * ‖Z‖ := by
  obtain ⟨I', hI⟩ : ∃ I' : Matrix (Fin N) (Fin N) ℂ, I' = ((P⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    Matrix (Fin N) (Fin N) ℂ) := ⟨_, rfl⟩
  have hPI : (P : Matrix (Fin N) (Fin N) ℂ) * I' = 1 := by rw [hI]; exact P.mul_inv
  have hIP : I' * (P : Matrix (Fin N) (Fin N) ℂ) = 1 := by rw [hI]; exact P.inv_mul
  have hp₀ : 0 ≤ p := (norm_nonneg _).trans hp
  have h₁ : I' - 1 = -(I' * ((P : Matrix (Fin N) (Fin N) ℂ) - 1)) := by rw [mul_sub, hIP, mul_one]; abel
  have h₂ : ‖I' - 1‖ ≤ ‖I'‖ * p := by
    rw [h₁, norm_neg]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hp (norm_nonneg _))
  have h₃ : ‖I'‖ ≤ 2 := by
    have h₄ := norm_le_norm_add_norm_sub' I' 1
    have h₅ : ‖(1 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 1 := norm_one_mat_le
    have h₆ : ‖I'‖ * p ≤ ‖I'‖ * (1 / 2) := mul_le_mul_of_nonneg_left hp₁ (norm_nonneg _)
    linarith only [h₂, h₄, h₅, h₆]
  have h₄ : ‖I' - 1‖ ≤ 2 * p := h₂.trans (mul_le_mul_of_nonneg_right h₃ hp₀)
  have h₅ : Ad P Z - Z = ((P : Matrix (Fin N) (Fin N) ℂ) - 1) * Z * I' + Z * (I' - 1) := by
    unfold Ad
    rw [← hI]
    noncomm_ring
  rw [h₅]
  refine (norm_add_le _ _).trans ?_
  have h₆ : ‖((P : Matrix (Fin N) (Fin N) ℂ) - 1) * Z * I'‖ ≤ p * ‖Z‖ * 2 :=
    (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right hp (norm_nonneg _))) h₃ (norm_nonneg _) (by positivity))
  have h₇ : ‖Z * (I' - 1)‖ ≤ ‖Z‖ * (2 * p) :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left h₄ (norm_nonneg _))
  linarith only [h₆, h₇]

/-- **The mixed second difference `D_{V,ν}D^*_{V,μ}f`** at a configuration whose transports change the norm by a
factor of at most `2`: the two orders of the transports differ by the plaquette at `z - e_μ`. -/
theorem norm_Dfw_Dbw_le_of_norm_Ad_le (ha₀ : 0 < a₀) {ν μ : Fin 4} (f : Form0 N n) (z : Site n) {p : ℝ}
    (hinv : ∀ w Z, ‖Ad ((V μ w)⁻¹) Z‖ ≤ 2 * ‖Z‖) (hfw : ∀ w Z, ‖Ad (V ν w) Z‖ ≤ 2 * ‖Z‖)
    (hp : ‖(plaq V μ ν (z - unit n μ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ p) (hp₁ : p ≤ 1 / 2) :
    ‖Dfw (a₀ : ℂ) V ν (Dbw (a₀ : ℂ) V μ f) z‖ ≤
      2 * ‖Dfw (a₀ : ℂ) V ν (Dfw (a₀ : ℂ) V μ f) (z - unit n μ)‖ +
        a₀⁻¹ * (16 * p * ‖Dfw (a₀ : ℂ) V μ f (z - unit n μ + unit n ν)‖) := by
  have hp₀ : 0 ≤ p := (norm_nonneg _).trans hp
  have hsite : z + unit n ν - unit n μ = z - unit n μ + unit n ν := by abel
  obtain ⟨w, hw⟩ : ∃ w, w = z - unit n μ := ⟨_, rfl⟩
  have hz : z = w + unit n μ := by rw [hw, sub_add_cancel]
  obtain ⟨h, hh⟩ : ∃ h : Form0 N n, h = Dfw (a₀ : ℂ) V μ f := ⟨_, rfl⟩
  have hval : ∀ y, V.val ⟨y, μ, false⟩ = (V μ (y - unit n μ))⁻¹ := fun y ↦ by simp [Config.val]
  have hDb : ∀ y, Dbw (a₀ : ℂ) V μ f y = -Ad ((V μ (y - unit n μ))⁻¹) (h (y - unit n μ)) := fun y ↦ by
    rw [Dbw_eq_neg_Ad_Dfw, hval, hh]
  have hP : V ν z * (V μ (w + unit n ν))⁻¹ = (V μ w)⁻¹ * plaq V μ ν w * V ν w := by
    rw [plaq_eq, hz]; group
  have hsplit : Dfw (a₀ : ℂ) V ν (Dbw (a₀ : ℂ) V μ f) z =
      -Ad ((V μ w)⁻¹) (Dfw (a₀ : ℂ) V ν h w) -
        (a₀ : ℂ)⁻¹ • Ad ((V μ w)⁻¹) (Ad (plaq V μ ν w) (Ad (V ν w) (h (w + unit n ν))) -
          Ad (V ν w) (h (w + unit n ν))) := by
    have h₁ : Dfw (a₀ : ℂ) V ν (Dbw (a₀ : ℂ) V μ f) z =
        (a₀ : ℂ)⁻¹ • (Ad (V ν z) (Dbw (a₀ : ℂ) V μ f (z + unit n ν)) - Dbw (a₀ : ℂ) V μ f z) := rfl
    have h₂ : Dfw (a₀ : ℂ) V ν h w = (a₀ : ℂ)⁻¹ • (Ad (V ν w) (h (w + unit n ν)) - h w) := rfl
    rw [h₁, h₂, hDb, hDb, hsite, ← hw, Ad_neg, ← Ad_mul, hP, Ad_mul, Ad_mul, Ad_smul, Ad_sub, Ad_sub]
    simp only [smul_sub, smul_neg]
    abel
  rw [hsplit, ← hw, ← hh]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_neg]; exact hinv w _
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha₀.le]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 ha₀.le)
    rw [← hw] at hp
    have h₁ := norm_Ad_sub_le_of_norm_sub_one_le hp hp₁ (Ad (V ν w) (h (w + unit n ν)))
    have h₂ := mul_le_mul_of_nonneg_left (hfw w (h (w + unit n ν))) (by positivity : 0 ≤ 4 * p)
    refine (hinv w _).trans ?_
    linarith only [h₁, h₂]

omit [NeZero n] in
/-- A covariant difference of a difference of functions. -/
theorem Dfw_fun_sub_apply (a : ℂ) (V : Config N n) (ν : Fin 4) (f g : Form0 N n) (z : Site n) :
    Dfw a V ν (fun y ↦ f y - g y) z = Dfw a V ν f z - Dfw a V ν g z := by
  change a⁻¹ • (Ad (V ν z) (f (z + unit n ν) - g (z + unit n ν)) - (f z - g z)) =
    a⁻¹ • (Ad (V ν z) (f (z + unit n ν)) - f z) - a⁻¹ • (Ad (V ν z) (g (z + unit n ν)) - g z)
  rw [Ad_sub, ← smul_sub, sub_sub_sub_comm]

omit [NeZero n] in
/-- The gradient of the divergence, term by term. -/
theorem D0_Ds1_apply (a : ℂ) (V : Config N n) (g : Form1 N n) (ν : Fin 4) (z : Site n) :
    D0 a V (Ds1 a V g) ν z = ∑ μ, Dfw a V ν (Dbw a V μ (g μ)) z := by
  have h : ∀ y, Ds1 a V g y = ∑ μ, Dbw a V μ (g μ) y := fun _ ↦ rfl
  change Dfw a V ν (Ds1 a V g) z = _
  have h₁ : ∀ l : Form0 N n, Dfw a V ν l z = a⁻¹ • (Ad (V ν z) (l (z + unit n ν)) - l z) := fun _ ↦ rfl
  simp only [h₁, h, Fin.sum_univ_four, Ad_add, ← smul_add]
  congr 1
  abel

end General

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  {R R' : ℕ} {𝔖 : LocalisedSetting he R he' R'} {hG : G.LieInput} {βd t τ T : ℝ}

/-- The transports of the cut-off configuration change the norm by a factor of at most `2`. -/
theorem IsBaseRep.norm_Ad_cutConfig_le {U W : Config N S.size} (hU : LatticeKappa.IsGField G U)
    {A : Form1 N S.size} (hW : IsBaseRep 𝔖 hG βd τ U A W) (hτ : τ ≤ 1 / 32) (ν : Fin 4) (w : Site S.size)
    (Z : Matrix (Fin N) (Fin N) ℂ) :
    ‖Ad (𝔖.cutConfig U A ν w) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad ((𝔖.cutConfig U A ν w)⁻¹) Z‖ ≤ 2 * ‖Z‖ := by
  have hX : ‖𝔖.cutForm A ν w‖ ≤ 1 / 32 := by
    unfold LocalisedSetting.cutForm
    split_ifs with hY
    · have ha := 𝔖.D.spacingAt_pos w
      have h₁ := hW.unitNorm_le w hY.1
      unfold unitNorm at h₁
      have h₂ : 0 ≤ 𝔖.D.spacingAt w ^ 2 * ‖fun i ↦ gradU (S.spacing 0 : ℂ) U A i w‖ := by positivity
      have h₃ := mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun κ ↦ A κ w) ν) ha.le
      have h₄ : S.spacing 0 * ‖A ν w‖ ≤ 𝔖.D.spacingAt w * ‖A ν w‖ :=
        mul_le_mul_of_nonneg_right (S.spacing_monotone (Nat.zero_le _)) (norm_nonneg _)
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (S.spacing_pos 0).le]
      linarith only [h₁, h₂, h₃, h₄, hτ]
    · rw [norm_zero]; norm_num
  have key : ∀ (X Z : Matrix (Fin N) (Fin N) ℂ), ‖X‖ ≤ 1 / 32 → ‖Ad (expU (Complex.I • X)) Z‖ ≤ 2 * ‖Z‖ :=
    fun X Z hX ↦ by
      have h₁ := norm_Ad_exp_sub_le hX Z
      have h₂ := norm_le_norm_add_norm_sub' (Ad (expU (Complex.I • X)) Z) Z
      have h₃ : 6 * ‖X‖ * ‖Z‖ ≤ 6 * (1 / 32) * ‖Z‖ := by gcongr
      linarith only [h₁, h₂, h₃, norm_nonneg Z]
  unfold LocalisedSetting.cutConfig
  constructor
  · rw [Ad_mul]
    exact (key _ _ hX).trans_eq (by rw [G.opNorm_Ad (hU ν w)])
  · rw [mul_inv_rev, Ad_mul, G.opNorm_Ad (G.carrier.inv_mem (hU ν w)), BlockHolonomies.expU_inv', ← smul_neg]
    exact key _ _ (by rw [norm_neg]; exact hX)

/-- **The plaquettes of the cut-off configuration** (Core, `cor:moved-plaquette`): at a plaquette in `Y`, in the
unit at its first corner. -/
theorem IsBaseRep.hs_plaq_cutConfig_sub_one_le (hRM : S.L ≤ R * S.L ^ e) (ht : 0 ≤ t)
    (htN : √N * ((S.L : ℝ) ^ 2 * t) ≤ 1 / 512) (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1 / 512) {U : SupportField G 𝔖.X}
    (hU : IsReferenceField 𝔖 hG t U) {A : Form1 N S.size} {W : Config N S.size}
    (hW : IsBaseRep 𝔖 hG βd τ (U.extend 1).toConfig A W) {y : Site S.size} {μ ν : Fin 4}
    (hy : plaqCorners y μ ν ⊆ 𝔖.Y) :
    hs ((plaq (𝔖.cutConfig (U.extend 1).toConfig A) μ ν y : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
      ((S.L : ℝ) ^ 2 * t + 10 * τ) * (S.spacing 0 / 𝔖.D.spacingAt y) ^ 2 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := plaqCorners_subset_iff.1 hy
  have h₄' : y + unit S.size ν + unit S.size μ ∈ 𝔖.Y := by rw [add_right_comm]; exact h₄
  by_cases hμν : μ = ν
  · subst hμν
    have h₅ : plaq (𝔖.cutConfig (U.extend 1).toConfig A) μ μ y = 1 := by rw [plaq_eq]; group
    have h₆ : hs (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by simp [hs, hs2, ntr]
    rw [h₅, Units.val_one, sub_self, h₆]
    positivity
  have hplaq : plaq (𝔖.cutConfig (U.extend 1).toConfig A) μ ν y =
      plaq (expMul (S.spacing 0 : ℂ) A (U.extend 1).toConfig) μ ν y := by
    rw [plaq_eq, plaq_eq, LocalisedSetting.IsAffineFormAt.cutConfig_eq h₁ h₂,
      LocalisedSetting.IsAffineFormAt.cutConfig_eq h₂ h₄, LocalisedSetting.IsAffineFormAt.cutConfig_eq h₃ h₄',
      LocalisedSetting.IsAffineFormAt.cutConfig_eq h₁ h₃]
    rfl
  have hUp := 𝔖.D.plaqDev_extend_le_of_mem_plaqCorners hG ht hU.mem_regularFields 1
    (S.L_pos.trans_le hRM) hμν (hy.trans 𝔖.Y_subset_X) (mem_plaqCorners_self y μ ν)
  rw [hplaq]
  exact WilsonLoop.hs_plaq_expMul_sub_one_le (U.extend 1).isGField_toConfig
    (S.spacing_monotone (Nat.zero_le _)) (by positivity) htN hτ₁ hUp (hW.unitNorm_le y h₁)

namespace LocalisedSetting.IsAffineFormAt

variable {U : SupportField G 𝔖.X} {W : Config N S.size} {A c g : Form1 N S.size} {x z : Site S.size}

/-- The sites near `z` lie in `Y`. -/
private theorem mem_near (hY : ∀ w, dinf w z ≤ 3 → w ∈ 𝔖.Y) :
    (∀ μ ν : Fin 4, z - unit S.size μ ∈ 𝔖.Y ∧ z - unit S.size μ + unit S.size ν ∈ 𝔖.Y) ∧
      ∀ μ ν κ : Fin 4, z - unit S.size μ + unit S.size ν + unit S.size κ ∈ 𝔖.Y := by
  have h₁ : ∀ μ : Fin 4, dinf (z - unit S.size μ) z ≤ 1 := fun μ ↦ by
    rw [dinf_comm]; exact (dinf_le_d1 _ _).trans (WalkLocal.d1_sub_unit_le z μ)
  have h₂ : ∀ (w : Site S.size) (ν : Fin 4), dinf (w + unit S.size ν) z ≤ dinf w z + 1 := fun w ν ↦ by
    have h₃ := dinf_triangle (w + unit S.size ν) w z
    have h₄ := dinf_add_unit w ν
    omega
  refine ⟨fun μ ν ↦ ⟨hY _ ((h₁ μ).trans (by omega)), hY _ ((h₂ _ ν).trans (by have := h₁ μ; omega))⟩,
    fun μ ν κ ↦ hY _ ((h₂ _ κ).trans (by have := h₁ μ; have := h₂ (z - unit S.size μ) ν; omega))⟩

/-- **The curl**: `a³‖D^*_V D_V g(z)‖ ≤ 9600T`. -/
theorem norm_curl_le (hg : 𝔖.IsAffineFormAt G (U.extend 1).toConfig c x T g) (hRM : S.L ≤ R * S.L ^ e)
    (h6 : 6 ≤ S.L ^ 𝔖.D.toDomSeq.sc x) (hT : 0 ≤ T) (hτ : 0 ≤ τ) (hτL : (S.L : ℝ) ^ 2 * τ ≤ 1 / 32)
    (hW : IsBaseRep 𝔖 hG βd τ (U.extend 1).toConfig A W) (hY : ∀ w, dinf w z ≤ 3 → w ∈ 𝔖.Y) (μ : Fin 4) :
    𝔖.D.spacingAt x ^ 3 * ‖Ds2 (S.spacing 0 : ℂ) (𝔖.cutConfig (U.extend 1).toConfig A)
      (D1 (S.spacing 0 : ℂ) (𝔖.cutConfig (U.extend 1).toConfig A) g) μ z‖ ≤ 9600 * T := by
  have ha := 𝔖.D.spacingAt_pos x
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hτ₁ : τ ≤ 1 / 32 := (le_mul_of_one_le_left hτ (one_le_pow₀ hL)).trans hτL
  obtain ⟨V, hV⟩ : ∃ V, V = 𝔖.cutConfig (U.extend 1).toConfig A := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 800 * T / 𝔖.D.spacingAt x ^ 3 := ⟨_, rfl⟩
  obtain ⟨n₁, n₂⟩ := mem_near hY
  have hDD : ∀ κ ν i : Fin 4, ‖Dfw (S.spacing 0 : ℂ) V ν (Dfw (S.spacing 0 : ℂ) V i (g κ))
      (z - unit S.size ν)‖ ≤ M := fun κ ν i ↦ by
    rw [hM, le_div_iff₀' (pow_pos ha 3), hV]
    exact hg.norm_Dfw_Dfw_cutConfig_le hRM h6 hT hτ hτL (U.extend 1).isGField_toConfig hW κ ν i
      (n₁ ν ν).1 (n₁ ν ν).2 (n₁ ν i).2 (n₂ ν ν i)
  have hterm : ∀ ν, ν ≠ μ → ‖Dbw (S.spacing 0 : ℂ) V ν (D1 (S.spacing 0 : ℂ) V g ν μ) z‖ ≤ 4 * M :=
    fun ν _ ↦ by
      have h₁ : D1 (S.spacing 0 : ℂ) V g ν μ = fun y ↦ Dfw (S.spacing 0 : ℂ) V ν (g μ) y -
        Dfw (S.spacing 0 : ℂ) V μ (g ν) y := rfl
      have hval : V.val ⟨z, ν, false⟩ = (V ν (z - unit S.size ν))⁻¹ := by simp [Config.val]
      rw [Dbw_eq_neg_Ad_Dfw, norm_neg, hval, h₁, Dfw_fun_sub_apply]
      have h₂ := (hW.norm_Ad_cutConfig_le (U.extend 1).isGField_toConfig hτ₁ ν (z - unit S.size ν)
        (Dfw (S.spacing 0 : ℂ) V ν (Dfw (S.spacing 0 : ℂ) V ν (g μ)) (z - unit S.size ν) -
          Dfw (S.spacing 0 : ℂ) V ν (Dfw (S.spacing 0 : ℂ) V μ (g ν)) (z - unit S.size ν))).2
      rw [← hV] at h₂
      have h₃ := (norm_sub_le _ _).trans (add_le_add (hDD μ ν ν) (hDD ν ν μ))
      refine h₂.trans ?_
      linarith only [h₃]
  rw [← hV]
  have h₁ : ‖Ds2 (S.spacing 0 : ℂ) V (D1 (S.spacing 0 : ℂ) V g) μ z‖ ≤ 3 * (4 * M) :=
    norm_sum_ne_le hterm
  refine (mul_le_mul_of_nonneg_left h₁ (pow_pos ha 3).le).trans_eq ?_
  rw [hM]; field_simp; ring

/-- The plaquettes of `V` near `x`, in the unit at `x`. -/
private theorem norm_plaq_near_le (hRM : S.L ≤ R * S.L ^ e) (ht : 0 ≤ t) (hτ : 0 ≤ τ)
    (hsm : √N * ((S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ 2 * t + 10 * τ)) ≤ 1 / 512) (hU : IsReferenceField 𝔖 hG t U)
    (hW : IsBaseRep 𝔖 hG βd τ (U.extend 1).toConfig A W) {y : Site S.size} {μ ν : Fin 4}
    (hy : plaqCorners y μ ν ⊆ 𝔖.Y) :
    √N * hs ((plaq (𝔖.cutConfig (U.extend 1).toConfig A) μ ν y : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ 1 / 512 ∧
      (dinf y x ≤ S.L ^ 𝔖.D.toDomSeq.sc x →
        √N * hs ((plaq (𝔖.cutConfig (U.extend 1).toConfig A) μ ν y : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
          1 / 512 * (S.spacing 0 / 𝔖.D.spacingAt x) ^ 2) := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hL₂ : (1 : ℝ) ≤ (S.L : ℝ) ^ 2 := one_le_pow₀ hL
  have hN₁ : (1 : ℝ) ≤ √N := by
    rw [Real.one_le_sqrt]; exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  obtain ⟨s, hs'⟩ : ∃ s : ℝ, s = (S.L : ℝ) ^ 2 * t + 10 * τ := ⟨_, rfl⟩
  have hs₀ : 0 ≤ s := by rw [hs']; positivity
  rw [← hs'] at hsm
  have hs₁ : √N * s ≤ 1 / 512 :=
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hs₀ hL₂) (Real.sqrt_nonneg _)).trans hsm
  have hs₂ : s ≤ 1 / 512 := (le_mul_of_one_le_left hs₀ hN₁).trans hs₁
  have htN : √N * ((S.L : ℝ) ^ 2 * t) ≤ 1 / 512 :=
    (mul_le_mul_of_nonneg_left (by rw [hs']; linarith only [hτ]) (Real.sqrt_nonneg _)).trans hs₁
  have hτ₁ : τ ≤ 1 / 512 := by
    have h₁ : 0 ≤ (S.L : ℝ) ^ 2 * t := by positivity
    linarith only [hs', hs₂, h₁, hτ]
  have key := hW.hs_plaq_cutConfig_sub_one_le hRM ht htN hτ hτ₁ hU hy
  rw [← hs'] at key
  have h₀ := S.spacing_pos 0
  have ha := 𝔖.D.spacingAt_pos x
  have hay := 𝔖.D.spacingAt_pos y
  constructor
  · have h₁ : (S.spacing 0 / 𝔖.D.spacingAt y) ^ 2 ≤ 1 :=
      pow_le_one₀ (by positivity) ((div_le_one hay).2 (S.spacing_monotone (Nat.zero_le _)))
    exact (mul_le_mul_of_nonneg_left (key.trans (mul_le_of_le_one_right hs₀ h₁)) (Real.sqrt_nonneg _)).trans hs₁
  · intro hd
    have h₁ : S.spacing 0 / 𝔖.D.spacingAt y ≤ S.L * (S.spacing 0 / 𝔖.D.spacingAt x) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hay ha]
      have h₂ := mul_le_mul_of_nonneg_left (unit_le (𝔖 := 𝔖) hRM hd) h₀.le
      linarith only [h₂]
    have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
    calc _ ≤ √N * (s * (S.L * (S.spacing 0 / 𝔖.D.spacingAt x)) ^ 2) :=
          mul_le_mul_of_nonneg_left (key.trans (mul_le_mul_of_nonneg_left h₂ hs₀)) (Real.sqrt_nonneg _)
      _ = √N * ((S.L : ℝ) ^ 2 * s) * (S.spacing 0 / 𝔖.D.spacingAt x) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsm (sq_nonneg _)

/-- **The gradient of the divergence**: `a³‖D_V D^*_V g(z)‖ ≤ 6450T`. -/
theorem norm_gradient_divergence_le (hg : 𝔖.IsAffineFormAt G (U.extend 1).toConfig c x T g)
    (hRM : S.L ≤ R * S.L ^ e) (h6 : 6 ≤ S.L ^ 𝔖.D.toDomSeq.sc x) (hT : 0 ≤ T) (ht : 0 ≤ t) (hτ : 0 ≤ τ)
    (hτL : (S.L : ℝ) ^ 2 * τ ≤ 1 / 32)
    (hsm : √N * ((S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ 2 * t + 10 * τ)) ≤ 1 / 512) (hU : IsReferenceField 𝔖 hG t U)
    (hW : IsBaseRep 𝔖 hG βd τ (U.extend 1).toConfig A W) (hY : ∀ w, dinf w z ≤ 3 → w ∈ 𝔖.Y) (ν : Fin 4) :
    𝔖.D.spacingAt x ^ 3 * ‖D0 (S.spacing 0 : ℂ) (𝔖.cutConfig (U.extend 1).toConfig A)
      (Ds1 (S.spacing 0 : ℂ) (𝔖.cutConfig (U.extend 1).toConfig A) g) ν z‖ ≤ 6450 * T := by
  have ha := 𝔖.D.spacingAt_pos x
  have h₀ := S.spacing_pos 0
  have h₀a : S.spacing 0 ≤ 𝔖.D.spacingAt x := S.spacing_monotone (Nat.zero_le _)
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hτ₁ : τ ≤ 1 / 32 := (le_mul_of_one_le_left hτ (one_le_pow₀ hL)).trans hτL
  obtain ⟨n₁, n₂⟩ := mem_near hY
  have hAd := fun ν w Z ↦ hW.norm_Ad_cutConfig_le (U.extend 1).isGField_toConfig hτ₁ ν w Z
  have hterm : ∀ μ : Fin 4, 𝔖.D.spacingAt x ^ 3 * ‖Dfw (S.spacing 0 : ℂ)
      (𝔖.cutConfig (U.extend 1).toConfig A) ν (Dbw (S.spacing 0 : ℂ) (𝔖.cutConfig (U.extend 1).toConfig A) μ
        (g μ)) z‖ ≤ 1612 * T := fun μ ↦ by
    have hzμ : z - unit S.size μ + unit S.size μ ∈ 𝔖.Y := (n₁ μ μ).2
    have hp := norm_plaq_near_le (x := x) hRM ht hτ hsm hU hW (y := z - unit S.size μ) (μ := μ) (ν := ν)
      (plaqCorners_subset_iff.2 ⟨(n₁ μ μ).1, hzμ, (n₁ μ ν).2, n₂ μ μ ν⟩)
    have hDD := hg.norm_Dfw_Dfw_cutConfig_le hRM h6 hT hτ hτL (U.extend 1).isGField_toConfig hW μ ν μ
      (n₁ μ μ).1 (n₁ μ ν).2 hzμ (n₂ μ ν μ)
    have hDg := hg.norm_Dfw_cutConfig_le hRM h6 hT hτ hτL (U.extend 1).isGField_toConfig hW μ μ
      (z - unit S.size μ + unit S.size ν)
    obtain ⟨V, hV⟩ : ∃ V, V = 𝔖.cutConfig (U.extend 1).toConfig A := ⟨_, rfl⟩
    rw [← hV] at hp hDD hDg hAd ⊢
    have hop := opNorm_le_sqrt_mul_hs
      ((plaq V μ ν (z - unit S.size μ) : Matrix (Fin N) (Fin N) ℂ) - 1)
    -- the plaquette term
    have hlast : ∃ p : ℝ, ‖(plaq V μ ν (z - unit S.size μ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ p ∧ p ≤ 1 / 2 ∧
        𝔖.D.spacingAt x ^ 3 * ((S.spacing 0)⁻¹ * (16 * p *
          ‖Dfw (S.spacing 0 : ℂ) V μ (g μ) (z - unit S.size μ + unit S.size ν)‖)) ≤ 3 * T := by
      by_cases hd : dinf (z - unit S.size μ) x ≤ S.L ^ 𝔖.D.toDomSeq.sc x
      · refine ⟨_, hop.trans (hp.2 hd), ?_, ?_⟩
        · have h₁ : (S.spacing 0 / 𝔖.D.spacingAt x) ^ 2 ≤ 1 :=
            pow_le_one₀ (by positivity) ((div_le_one ha).2 h₀a)
          linarith only [h₁]
        · have h₁ : 𝔖.D.spacingAt x ^ 3 * ((S.spacing 0)⁻¹ *
              (16 * (1 / 512 * (S.spacing 0 / 𝔖.D.spacingAt x) ^ 2) *
                ‖Dfw (S.spacing 0 : ℂ) V μ (g μ) (z - unit S.size μ + unit S.size ν)‖)) =
              1 / 32 * (S.spacing 0 / 𝔖.D.spacingAt x) * (𝔖.D.spacingAt x ^ 2 *
                ‖Dfw (S.spacing 0 : ℂ) V μ (g μ) (z - unit S.size μ + unit S.size ν)‖) := by
            field_simp; ring
          rw [h₁]
          have h₂ : 1 / 32 * (S.spacing 0 / 𝔖.D.spacingAt x) ≤ 1 / 32 :=
            mul_le_of_le_one_right (by norm_num) ((div_le_one ha).2 h₀a)
          have h₃ := mul_le_mul h₂ hDg (by positivity) (by norm_num)
          linarith only [h₃, hT]
      · refine ⟨1 / 512, hop.trans hp.1, by norm_num, ?_⟩
        have h₁ : ∀ (w : Site S.size) (κ : Fin 4), dinf w x ≤ dinf (w + unit S.size κ) x + 1 := fun w κ ↦ by
          have h₂ := dinf_triangle w (w + unit S.size κ) x
          have h₃ := dinf_add_unit w κ
          rw [dinf_comm] at h₃
          omega
        have h₂ := h₁ (z - unit S.size μ) ν
        have h₃ := h₁ (z - unit S.size μ + unit S.size ν) μ
        have h₄ : Dfw (S.spacing 0 : ℂ) V μ (g μ) (z - unit S.size μ + unit S.size ν) = 0 := by
          unfold Dfw
          rw [hg.eq_zero μ (z - unit S.size μ + unit S.size ν) (by omega),
            hg.eq_zero μ (z - unit S.size μ + unit S.size ν + unit S.size μ) (by omega)]
          simp [Ad]
        rw [h₄, norm_zero, mul_zero, mul_zero, mul_zero]
        positivity
    obtain ⟨p, hp₁, hp₂, hp₃⟩ := hlast
    have h₁ := norm_Dfw_Dbw_le_of_norm_Ad_le (V := V) h₀ (ν := ν) (μ := μ) (g μ) z
      (fun w Z ↦ (hAd μ w Z).2) (fun w Z ↦ (hAd ν w Z).1) hp₁ hp₂
    have h₂ := mul_le_mul_of_nonneg_left h₁ (pow_pos ha 3).le
    rw [mul_add] at h₂
    linarith only [h₂, hp₃, hDD, hT]
  rw [D0_Ds1_apply]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_pos ha 3).le).trans ?_
  rw [Fin.sum_univ_four]
  linarith only [hterm 0, hterm 1, hterm 2, hterm 3, hT]

/-- **The plaquettes**: `a³‖Δ'(V)g(z)‖ ≤ 10NT`. -/
theorem norm_hessOp_le (hg : 𝔖.IsAffineFormAt G (U.extend 1).toConfig c x T g) (hRM : S.L ≤ R * S.L ^ e)
    (h6 : 6 ≤ S.L ^ 𝔖.D.toDomSeq.sc x) (hsize : 1 < S.size) (hT : 0 ≤ T) (ht : 0 ≤ t) (hτ : 0 ≤ τ)
    (hτL : (S.L : ℝ) ^ 2 * τ ≤ 1 / 32)
    (hsm : √N * ((S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ 2 * t + 10 * τ)) ≤ 1 / 512) (hU : IsReferenceField 𝔖 hG t U)
    (hW : IsBaseRep 𝔖 hG βd τ (U.extend 1).toConfig A W) (hY : ∀ w, dinf w z ≤ 3 → w ∈ 𝔖.Y) (μ : Fin 4) :
    𝔖.D.spacingAt x ^ 3 * ‖hessOp' (S.spacing 0 : ℂ) hG (𝔖.cutConfig (U.extend 1).toConfig A) g μ z‖ ≤
      10 * N * T := by
  have ha := 𝔖.D.spacingAt_pos x
  have h₀ := S.spacing_pos 0
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hτ₁ : τ ≤ 1 / 32 := (le_mul_of_one_le_left hτ (one_le_pow₀ hL)).trans hτL
  have hN₁ : (1 : ℝ) ≤ √N := by
    rw [Real.one_le_sqrt]; exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hN₀ : 0 < √N := one_pos.trans_le hN₁
  have hAd := fun ν w Z ↦ hW.norm_Ad_cutConfig_le (U.extend 1).isGField_toConfig hτ₁ ν w Z
  have hstep : ∀ (w v : Site S.size) (κ : Fin 4), dinf (w + unit S.size κ) v ≤ dinf w v + 1 ∧
      dinf w v ≤ dinf (w + unit S.size κ) v + 1 := fun w v κ ↦ by
    have h₁ := dinf_triangle (w + unit S.size κ) w v
    have h₂ := dinf_triangle w (w + unit S.size κ) v
    have h₃ := dinf_add_unit w κ
    have h₄ := h₃
    rw [dinf_comm] at h₄
    omega
  have hzz : dinf z z = 0 := dinf_self z
  -- a plaquette which contains the bond begins within the distance `1` of `z`
  have hnear : ∀ μ' ν' y, Contains μ' ν' y μ z → dinf y z ≤ 1 ∧ dinf y x ≤ dinf z x + 1 ∧
      dinf z x ≤ dinf y x + 1 := fun μ' ν' y hc ↦ by
    have key : y = z ∨ (∃ κ, y + unit S.size κ = z) := by
      rcases hc with ⟨-, h | h⟩ | ⟨-, h | h⟩
      · exact Or.inl h
      · exact Or.inr ⟨ν', h⟩
      · exact Or.inr ⟨μ', h⟩
      · exact Or.inl h
    rcases key with h | ⟨κ, h⟩
    · rw [h]; omega
    · have h₁ := hstep y z κ
      have h₂ := hstep y x κ
      rw [h] at h₁ h₂
      omega
  have hplaq : ∀ μ' ν' y, Contains μ' ν' y μ z → plaqCorners y μ' ν' ⊆ 𝔖.Y := fun μ' ν' y hc ↦ by
    have h₁ := (hnear μ' ν' y hc).1
    have h₂ := hstep y z μ'
    have h₃ := hstep y z ν'
    have h₄ := hstep (y + unit S.size μ') z ν'
    exact plaqCorners_subset_iff.2 ⟨hY y (by omega), hY (y + unit S.size μ') (by omega),
      hY (y + unit S.size ν') (by omega), hY (y + unit S.size μ' + unit S.size ν') (by omega)⟩
  have hhalf : ∀ μ' ν' y, Contains μ' ν' y μ z →
      ‖(plaq (𝔖.cutConfig (U.extend 1).toConfig A) μ' ν' y : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 1 / 2 :=
    fun μ' ν' y hc ↦ by
      have h₁ := (norm_plaq_near_le (x := x) hRM ht hτ hsm hU hW (hplaq μ' ν' y hc)).1
      have h₂ := opNorm_le_sqrt_mul_hs
        ((plaq (𝔖.cutConfig (U.extend 1).toConfig A) μ' ν' y : Matrix (Fin N) (Fin N) ℂ) - 1)
      linarith only [h₁, h₂]
  have h₀n : ‖(S.spacing 0 : ℂ)‖ = S.spacing 0 := by rw [Complex.norm_real, Real.norm_of_nonneg h₀.le]
  by_cases hz : dinf z x + 1 ≤ S.L ^ 𝔖.D.toDomSeq.sc x
  · have key := norm_hessOp'_le (a := (S.spacing 0 : ℂ)) hG (Complex.ofReal_ne_zero.2 h₀.ne') hsize
      (𝔖.cutConfig (U.extend 1).toConfig A) g μ z (m₀ := 10 * T / 𝔖.D.spacingAt x)
      (ω := 1 / 512 * (S.spacing 0 / 𝔖.D.spacingAt x) ^ 2 / √N)
      (fun μ' ν' y _ hc ↦ ⟨hhalf μ' ν' y hc, by
        have h₁ := (hnear μ' ν' y hc).2.1
        rw [le_div_iff₀' hN₀]
        exact (norm_plaq_near_le (x := x) hRM ht hτ hsm hU hW (hplaq μ' ν' y hc)).2 (by omega)⟩)
      (fun μ' ν' y _ _ Z ↦ ⟨(hAd μ' y Z).1, (hAd ν' y Z).1⟩)
      (fun μ' ν' y _ _ ↦ by
        have h₁ : ∀ κ w, ‖g κ w‖ ≤ 10 * T / 𝔖.D.spacingAt x := fun κ w ↦ by
          rw [le_div_iff₀' ha]; exact hg.norm_le κ w
        exact ⟨h₁ _ _, h₁ _ _, h₁ _ _, h₁ _ _⟩)
    refine (mul_le_mul_of_nonneg_left key (pow_pos ha 3).le).trans ?_
    rw [h₀n]
    have h₁ : 𝔖.D.spacingAt x ^ 3 * (252 * ((N : ℝ) * √N) * (S.spacing 0 ^ 2)⁻¹ *
        (1 / 512 * (S.spacing 0 / 𝔖.D.spacingAt x) ^ 2 / √N) * (10 * T / 𝔖.D.spacingAt x)) =
        2520 / 512 * (N * T) := by field_simp; ring
    have h₂ : 0 ≤ N * T := mul_nonneg (Nat.cast_nonneg N) hT
    rw [h₁]
    linarith only [h₂]
  · have key := norm_hessOp'_le (a := (S.spacing 0 : ℂ)) hG (Complex.ofReal_ne_zero.2 h₀.ne') hsize
      (𝔖.cutConfig (U.extend 1).toConfig A) g μ z (m₀ := 0) (ω := 1 / 512 / √N)
      (fun μ' ν' y _ hc ↦ ⟨hhalf μ' ν' y hc, by
        rw [le_div_iff₀' hN₀]
        exact (norm_plaq_near_le (x := x) hRM ht hτ hsm hU hW (hplaq μ' ν' y hc)).1⟩)
      (fun μ' ν' y _ _ Z ↦ ⟨(hAd μ' y Z).1, (hAd ν' y Z).1⟩)
      (fun μ' ν' y _ hc ↦ by
        have h₁ := (hnear μ' ν' y hc).2.2
        have h₂ := hstep y x μ'
        have h₃ := hstep y x ν'
        rw [hg.eq_zero μ' y (by omega), hg.eq_zero ν' (y + unit S.size μ') (by omega),
          hg.eq_zero μ' (y + unit S.size ν') (by omega), hg.eq_zero ν' y (by omega), norm_zero]
        exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩)
    rw [mul_zero] at key
    rw [le_antisymm key (norm_nonneg _), mul_zero]
    positivity

end LocalisedSetting.IsAffineFormAt

end CoreLean.WilsonLoop
