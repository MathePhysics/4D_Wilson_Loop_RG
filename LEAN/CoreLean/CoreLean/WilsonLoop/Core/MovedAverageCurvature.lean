module

public import CoreLean.RetainedGaugeFixing
public import CoreLean.WilsonLoop.Core.ArtefactIncrementBound
public import CoreLean.WilsonLoop.Core.ChangeOfBaseForms
public import CoreLean.WilsonLoop.Core.CurvatureAtPlaquette

/-!
# The curvature of the moved average — two runs

Run B has the background `V` on `T^{(-1)}` and the field `ξ`, run A the background `M(V)` on
`T^{(0)}` and the field `Y(ξ)` of `eq:moved-average-field`. This file compares the curvature of the
moved configuration `e^{ia₀Y(ξ)} M(V)` of run A with the average `Q^{(2)}(V) F(e^{iaξ}V)` of the
curvature of the moved configuration of run B (Supplement, the step on the first entry in the proof
of `prop:two-run-gradients`). The difference is of the second order, with the factor `a₀/t`.

## Main statements

* `curv_firstAverage_expMul`: the curvature of `M(e^{iaξ}V)` at a plaquette is the transform by the
  site factor of that of `e^{ia₀Y(ξ)}M(V)`.
* `exists_sq_mul_norm_curv_firstMovedField_sub_Q2step_le`: the comparison. At `ξ = 0` it is the
  bound of `F(M(V)) - Q^{(2)}(V)F(V)`.
* `exists_firstMovedField_values`: in the same setting `M(V)` has its values in `G` and `Y(ξ)` in
  `𝔤`, and `t ‖Y(ξ)‖ ≤ C ϱ`.

## Implementation notes

Write `W = e^{iaξ}V`. The proof has three steps.
* `F(M(W))` is within `C ϱ² (a₀/t) t⁻²` of `Q^{(2)}(W)F(W)` (`lem:average-curvature`).
* `F(M(W))` is the transform of the curvature of run A by a site factor (`lem:moved-average`(i)),
  which is within `C ϱ a/t` of `1`.
* `Q2step` uses the axial path from the block centre to the first corner of each plaquette,
  as in `eq:mean-curvature`. Thus the transports at `W` and `V` use the same paths, along which
  `W` is within `ϱ a/t` of `V`. The source uses paths through `x` in `eq:two-form-average` and
  compares them with the axial paths by `lem:block-holonomies`.

The plaquettes of `V`, the field and its differences are read at the sites within `3h + 1` of the
corner of the plaquette, `L = 2h + 1`.

## References

Supplement `prop:two-run-gradients`, `lem:average-curvature`, `eq:mean-curvature`,
`lem:moved-average`(i), `eq:moved-average-field`, `eq:two-form-average`,
`eq:moved-image-coefficients`. Core `eq:current-covariance`, `prop:relative-average-order`(iv),
`prop:relative-average`(vi).
-/

public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.MultiscaleAverages

open WilsonLoop LatticePaths LatticeKappa BlockPaths BlockHolonomies Blocks AverageHolo
  RegularAverages RelativeAverage RetainedUnit SpaceStability AxialReference
  Transports

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {h m k : ℕ}

local notation "L" => (2 * h + 1 : ℕ)
local notation "toRunA" => Site.cast (nn_succ_succ h m k 0)
local notation "M₁" => firstAverage (fun _ ↦ True) (fun W ↦ LogM (W : Mat))

/-- **The curvature of the average of a moved field** (Supplement, the proof of
`prop:two-run-gradients`; `lem:moved-average`(i), Core `eq:current-covariance`):
`F(M(e^{iaξ}V))(p') = Ad_v F(e^{ia₀Y(ξ)}M(V))(p')` with the site factor `v` at the first corner of
`p'`, if the moved-average identity holds on the four bonds of `p'`. -/
theorem curv_firstAverage_expMul (hG : G.LieInput) {V : Config N (nn h m (k + 1) 0)}
    {ξ : Form1 N (nn h m (k + 1) 0)} {a t C₂ C₃ : ℝ} {μ ν : Fin 4}
    {y : Site (nn h m (k + 1) 1)}
    (H : ∀ κ z, PlaqBond μ ν y κ z → MovedAverageAt G V a t ξ κ z C₂ C₃)
    (hv : siteFactor V ((a : ℂ) • ξ) (up h m (k + 1) 0 y) h ∈ G.carrier) (b : ℂ) :
    curv b hG (M₁ (expMul (a : ℂ) ξ V)) μ ν (toRunA y) =
      Ad (siteFactor V ((a : ℂ) • ξ) (up h m (k + 1) 0 y) h)
        (curv b hG (expMul (((L : ℝ) * a : ℝ) : ℂ) (firstMovedField V a ξ) (M₁ V)) μ ν
          (toRunA y)) := by
  set u : Site (nn h m k 0) → GLN := fun x ↦
    siteFactor V ((a : ℂ) • ξ) (up h m (k + 1) 0 (x.cast (nn_succ_succ h m k 0).symm)) h
  have hu z : u (toRunA z) = siteFactor V ((a : ℂ) • ξ) (up h m (k + 1) 0 z) h := by simp [u]
  rw [← hu] at hv ⊢
  rw [← curv_gauge_apply b hG _ u μ ν hv, curv, curv]
  congr 3
  refine plaq_congr fun κ x hx ↦ ?_
  obtain ⟨z, rfl⟩ := Site.cast_surjective (nn_succ_succ h m k 0) x
  have hz : PlaqBond μ ν y κ z := by
    simpa only [PlaqBond, ← Site.cast_add_unit, (Site.cast_injective _).eq_iff] using hx
  have e : expMul (a : ℂ) ξ V = moveC V ((a : ℂ) • ξ) := by
    funext i x
    simp only [expMul, moveC, Pi.smul_apply, mul_smul]
  rw [e, (H κ z hz).move, Config.gauge, hu, ← Site.cast_add_unit, hu, cPlus_up (Nat.succ_pos k)]
  simp only [expMul, mul_assoc]
  push_cast
  simp only [mul_smul]

/-- **The plaquettes of the moved field** `e^{iaξ}V` near a coarse plaquette (Supplement
`lem:change-of-base`(iv), `lem:moved-curvature`): at most `5ϱ (a/t)²`, if those of `V` are at most
`ϱ (a/t)²` and `t ‖ξ‖ + t² ‖∇_V ξ‖ ≤ ϱ ≤ 1` at the sites of a set. -/
theorem plaqBoundHS_expMul [NeZero N] {n : ℕ} [NeZero n] {V : Config N n} (hV : IsGField G V)
    {ξ : Form1 N n} (hξ : ∀ κ z, ξ κ z ∈ G.lie) {a t ρ : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hρ : ρ ≤ 1) {R : Set (Site n)}
    (hP : ∀ κ κ' z, z ∈ R → hs (((plaq V κ κ' z : GLN) : Mat) - 1) ≤ ρ * (a / t) ^ 2)
    (hR : ∀ κ κ' z, z ∈ R → t * ‖ξ κ z‖ + t ^ 2 * ‖Dfw (a : ℂ) V κ' (ξ κ) z‖ ≤ ρ) :
    PlaqBoundHS (expMul (a : ℂ) ξ V) R (5 * ρ * (a / t) ^ 2) := fun i j z hz ↦ by
  have hD (κ κ') : t ^ 2 * ‖gradU (a : ℂ) V ξ (κ', κ) z‖ ≤ ρ :=
    le_of_add_le_of_nonneg_right (hR κ κ' z hz.1) (by positivity)
  refine (hs_plaq_expMul_sub_one_le_add_four_mul_of_plaqIn ha ht hρ (fun i z _ _ ↦ hV i z)
    (fun i z _ _ ↦ hξ i z) (fun i z hz _ ↦ le_of_add_le_of_nonneg_left (hR i 0 z hz)
      (by positivity)) hz (hD j i) (hD i j) (hP i j z hz.1)).trans_eq ?_
  ring

/-- **The transform by a matrix near `1`**, in the unit `t`: if `t² ‖Ad_v X - Q‖ ≤ b` and
`t² ‖Q‖ ≤ M`, `‖v - 1‖ ≤ ε`, then `t² ‖X - Ad_v X‖ ≤ 2 ε (b + M)`. -/
private theorem sq_mul_norm_sub_Ad_le {v : GLN} (hv : v ∈ G.carrier) {X Q : Mat} {t ε b M : ℝ}
    (hε : ‖(v : Mat) - 1‖ ≤ ε) (hb : t ^ 2 * ‖Ad v X - Q‖ ≤ b) (hQ : t ^ 2 * ‖Q‖ ≤ M) :
    t ^ 2 * ‖X - Ad v X‖ ≤ 2 * ε * (b + M) := by
  have hε₀ := (norm_nonneg _).trans hε
  have hX : t ^ 2 * ‖X‖ ≤ b + M := by
    rw [← G.opNorm_Ad hv X]
    refine (mul_le_mul_of_nonneg_left (norm_le_norm_add_norm_sub' _ Q) (sq_nonneg t)).trans ?_
    rw [mul_add]
    linarith
  rw [norm_sub_rev]
  calc _ ≤ t ^ 2 * (2 * ε * ‖X‖) := by
          gcongr
          exact (norm_Ad_sub_le_of_isU (G.unitary v hv) X).trans (by gcongr)
    _ = 2 * ε * (t ^ 2 * ‖X‖) := by ring
    _ ≤ _ := by gcongr

/-- **The transports of a moved field** (Supplement `eq:two-form-average`, the proof of
`prop:two-run-gradients`): `t² ‖Q^{(2)}(e^{iaξ}V)K - Q^{(2)}(V)K‖ ≤ 8 (a₀/t) ϱ M` at `p'`, if
`a ‖ξ‖ ≤ ϱ a/t` on the box of `p'` and `t² ‖K‖ ≤ M` at its plaquettes. -/
theorem sq_mul_norm_Q2step_expMul_sub_le [NeZero N] {V : Config N (nn h m (k + 1) 0)}
    (hV : IsGField G V) {ξ : Form1 N (nn h m (k + 1) 0)} (hξ : ∀ κ z, ξ κ z ∈ G.lie)
    {a t ρ M : ℝ} (ha : 0 < a) (ht : 0 < t) (hρ : 0 ≤ ρ) {y : Site (nn h m (k + 1) 1)}
    {μ ν : Fin 4} (hμν : μ ≠ ν)
    (hξa : ∀ κ z, z ∈ boxR (up h m (k + 1) 0 y) (loD h) (hiD h μ ν) →
      ‖((a : ℂ) • ξ) κ z‖ ≤ ρ * (a / t)) {K : Form2 N (nn h m (k + 1) 0)}
    (hK : ∀ z, PlaqIn (boxR (up h m (k + 1) 0 y) (loD h) (hiD h μ ν)) μ ν z →
      ‖K μ ν z‖ ≤ M / t ^ 2) :
    t ^ 2 * ‖Q2step h m (k + 1) 0 (expMul (a : ℂ) ξ V) K μ ν y -
        Q2step h m (k + 1) 0 V K μ ν y‖ ≤ 8 * ρ * M * ((L : ℝ) * a / t) := by
  have hW : IsGField G (expMul (a : ℂ) ξ V) := fun κ z ↦
    G.carrier.mul_mem ((hξ κ z).2 a) (hV κ z)
  have h₁ := norm_Q2step_sub_Q2step_le_of_boxR (K := K) (ε := ρ * (a / t)) (Nat.succ_pos k)
    hW.gauge hV.gauge (by positivity) (fun κ z hz _ ↦ ?_) hμν
    fun x i hi j hj ↦ hK _ (plaqIn_translate hμν (offP_inM h x) hi hj)
  · calc _ ≤ t ^ 2 * (8 * (2 * h + 1 : ℕ) * (ρ * (a / t)) * (M / t ^ 2)) := by gcongr
      _ = _ := by field_simp
  · have e : ((expMul (a : ℂ) ξ V κ z : GLN) : Mat) - V κ z =
        (((expU (Complex.I • a • ξ κ z) : GLN) : Mat) - 1) * V κ z := by
      simp [expMul, mul_smul, sub_mul]
    rw [e, CStarRing.norm_mul_mem_unitary _ (hV.gauge κ z)]
    exact (norm_expU_I_smul_sub_one_le (G.smul_mem_lie (hξ κ z) a).1).trans (hξa κ z hz)

/-- **The curvature of the two runs, moved or not** (Supplement, the step on the first entry in the
proof of `prop:two-run-gradients`). There are numbers `c > 0` and `C`, which depend on `G` and
`L = 2h + 1` only, with the following property. Let `V` be a gauge field with values in `G` on
`T^{(-1)}`, of the spacing `a`, and let `ξ` be a `𝔤`-valued form, `a₀ = L a ≤ t` and `ϱ ≤ c`. At the
sites within `3h + 1` of the corner of the plaquette `p' = p_{μν}(y)` of `T^{(0)}`, suppose that the
plaquettes of `V` are at most `ϱ (a/t)²` and that `t ‖ξ‖ + t² ‖∇_V ξ‖ ≤ ϱ`. Then
`t² ‖F(e^{ia₀Y(ξ)}M(V))(p') - (Q^{(2)}(V) F(e^{iaξ}V))(p')‖ ≤ C ϱ² a₀/t`.
At `ξ = 0` this compares `F(M(V))` with `Q^{(2)}(V)F(V)`. -/
theorem exists_sq_mul_norm_curv_firstMovedField_sub_Q2step_le [NeZero N] (hG : G.LieInput)
    (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k : ℕ}, 1 ≤ m + k →
      ∀ (V : Config N (nn h m (k + 1) 0)), IsGField G V →
      ∀ (ξ : Form1 N (nn h m (k + 1) 0)), (∀ κ z, ξ κ z ∈ G.lie) →
      ∀ {a t ρ : ℝ}, 0 < a → ((2 * h + 1 : ℕ) : ℝ) * a ≤ t → 0 ≤ ρ → ρ ≤ c →
      ∀ (y : Site (nn h m (k + 1) 1)) (μ ν : Fin 4),
      (∀ κ κ' z, dinf z (up h m (k + 1) 0 y) ≤ 3 * h + 1 →
        hs (((plaq V κ κ' z : GLN) : Mat) - 1) ≤ ρ * (a / t) ^ 2) →
      (∀ κ κ' z, dinf z (up h m (k + 1) 0 y) ≤ 3 * h + 1 →
        t * ‖ξ κ z‖ + t ^ 2 * ‖Dfw (a : ℂ) V κ' (ξ κ) z‖ ≤ ρ) →
      t ^ 2 * ‖curv ((((2 * h + 1 : ℕ) : ℝ) * a : ℝ) : ℂ) hG
            (expMul ((((2 * h + 1 : ℕ) : ℝ) * a : ℝ) : ℂ) (firstMovedField V a ξ)
              (firstAverage (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) V)) μ ν
            (Site.cast (nn_succ_succ _ _ _ 0) y) -
          Q2step h m (k + 1) 0 V (curv (a : ℂ) hG (expMul (a : ℂ) ξ V)) μ ν y‖ ≤
        C * ρ ^ 2 * (((2 * h + 1 : ℕ) : ℝ) * a / t) := by
  have := compactSpace_carrier G hGc
  obtain ⟨c₁, C₁, C₂, C₃, hc₁, hC₁, H⟩ := exists_firstAverage_coarse_bounds (h := h) hG hh
  obtain ⟨d, D, hd, hD, Hv⟩ := exists_norm_siteFactor_sub_one_le N h
  set s := Real.sqrt N
  refine ⟨min (min (c₁ / 5) (d / 2)) (1 / 5),
    2 * D * (5 * C₁ + 5 * s) + 25 * C₁ + 40 * s, by positivity, by positivity, ?_⟩
  intro m k hmk V hV ξ hξ a t ρ ha hat hρ hρc y μ ν hP hR
  obtain ⟨⟨hρ₁, hρ₂⟩, hρ₃⟩ := by simpa only [le_min_iff] using hρc
  rcases eq_or_ne μ ν with rfl | hμν
  · rw [curv_self, Q2step_apply, show curv (a : ℂ) hG (expMul (a : ℂ) ξ V) μ μ = fun _ ↦ 0 from
      funext (curv_self _ hG _ μ), meanTransport_zero, smul_zero, sub_zero, norm_zero, mul_zero]
    have : 0 ≤ t := (by positivity : 0 ≤ ((2 * h + 1 : ℕ) : ℝ) * a).trans hat
    positivity
  have hn : 4 * h + 4 ≤ nn h m (k + 1) 0 := by
    simpa only [nn, Nat.sub_zero, Nat.add_assoc] using
      four_mul_add_four_le_nn hh hmk (Nat.succ_pos 0)
  have hL : (1 : ℝ) ≤ (2 * h + 1 : ℕ) := by exact_mod_cast Nat.le_add_left 1 (2 * h)
  have hat' := (le_mul_of_one_le_left ha.le hL).trans hat
  have ht := ha.trans_le hat'
  have hq₁ : a / t ≤ 1 := (div_le_one ht).2 hat'
  have hq₂ : ((2 * h + 1 : ℕ) : ℝ) * a / t ≤ 1 := (div_le_one ht).2 hat
  have hqq : a / t ≤ ((2 * h + 1 : ℕ) : ℝ) * a / t := by
    gcongr
    exact le_mul_of_one_le_left ha.le hL
  set q := ((2 * h + 1 : ℕ) : ℝ) * a / t with hq
  have hq₀ : 0 ≤ q := by positivity
  set y₀ := up h m (k + 1) 0 y
  set R : Set (Site (nn h m (k + 1) 0)) := {z | dinf z y₀ ≤ 3 * h + 1}
  have hbox : boxR y₀ (loD h) (hiD h μ ν) ⊆ R := fun z hz ↦
    dinf_le_of_rep_le (by omega) (rep_le_of_mem_boxR_hiD (by omega) hz)
  have hξR (κ z) (hz : z ∈ R) : t * ‖ξ κ z‖ ≤ ρ :=
    le_of_add_le_of_nonneg_left (hR κ 0 z hz) (by positivity)
  have hξa (κ z) (hz : z ∈ R) : ‖((a : ℂ) • ξ) κ z‖ ≤ ρ * (a / t) := by
    rw [Pi.smul_apply, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le,
      mul_div_assoc', le_div_iff₀ ht]
    linarith [mul_le_mul_of_nonneg_left (hξR κ z hz) ha.le]
  have hω : ρ * (a / t) ^ 2 ≤ ρ := mul_le_of_le_one_right hρ (pow_le_one₀ (by positivity) hq₁)
  have hPV : PlaqBoundHS V R (ρ * (a / t) ^ 2) := fun i j z hz ↦ hP i j z hz.1
  -- the moved field of run B
  set W := expMul (a : ℂ) ξ V
  have hW : IsGField G W := fun κ z ↦ G.carrier.mul_mem ((hξ κ z).2 a) (hV κ z)
  have hPW : PlaqBoundHS W R (5 * ρ * (a / t) ^ 2) :=
    plaqBoundHS_expMul hV hξ ha ht (by linarith) hP hR
  set F := curv (a : ℂ) hG W
  have hF (z) (hz : PlaqIn (boxR y₀ (loD h) (hiD h μ ν)) μ ν z) :
      ‖F μ ν z‖ ≤ 5 * s * ρ / t ^ 2 := by
    refine (norm_curv_le_hs _ hG hW.gauge μ ν z).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg ha.le]
    calc _ ≤ a⁻¹ ^ 2 * (s * (5 * ρ * (a / t) ^ 2)) := by
          gcongr
          exact (hPW.mono hbox le_rfl) μ ν z hz
      _ = _ := by field_simp
  -- the curvature of the average of `W`
  obtain ⟨-, -, hM⟩ := H hmk W hW 0 ha hat (by positivity : 0 ≤ 5 * ρ) (by linarith) y μ ν hμν hPW
    fun κ z _ ↦ by rw [Pi.zero_apply, Pi.zero_apply, norm_zero, mul_zero]; positivity
  have hQ : t ^ 2 * ‖Q2step h m (k + 1) 0 W F μ ν y‖ ≤ 5 * s * ρ := by
    rw [← le_div_iff₀' (by positivity)]
    exact norm_Q2step_apply_le hW.gauge hμν (by positivity) hF
  -- the site factor at the corner
  obtain ⟨hmove, -⟩ := H hmk V hV ξ ha hat hρ (by linarith) y μ ν hμν hPV hξR
  obtain ⟨-, hv, -⟩ := (hmove μ y (plaqBond_1 μ ν y)).1.real hξ
  have hv₁ := Hv hn V hV.gauge y₀ μ
    (hPV.mono (fun z hz ↦ dinf_le_three_mul_add_one_of_plaqBond_boxR (Nat.succ_pos k) hμν
      (plaqBond_1 μ ν y) hz) (by linarith)) ((a : ℂ) • ξ) (b := ρ * (a / t)) (by positivity)
    (by linarith [mul_le_of_le_one_right hρ hq₁]) fun κ z hz _ ↦ hξa κ z
      (hbox ((regB_corners_subset_boxR (Nat.succ_pos k) hμν y).1
        (mem_regB_of_bm hz)))
  have hcov := curv_firstAverage_expMul hG (fun κ z hz ↦ (hmove κ z hz).1) hv
    ((((2 * h + 1 : ℕ) : ℝ) * a : ℝ) : ℂ)
  set v := siteFactor V ((a : ℂ) • ξ) y₀ h
  set X := curv ((((2 * h + 1 : ℕ) : ℝ) * a : ℝ) : ℂ) hG (expMul _ (firstMovedField V a ξ) _) μ ν _
  rw [hcov] at hM
  have hb : C₁ * (5 * ρ) ^ 2 * q ≤ 5 * C₁ * ρ := by
    calc _ = 5 * C₁ * ρ * (5 * ρ * q) := by ring
      _ ≤ 5 * C₁ * ρ * 1 := by
        gcongr
        exact (mul_le_of_le_one_right (by positivity) hq₂).trans (by linarith)
      _ = _ := mul_one _
  have hvX : t ^ 2 * ‖X - Ad v X‖ ≤ 2 * D * (5 * C₁ + 5 * s) * ρ ^ 2 * q := by
    calc _ ≤ 2 * (D * (ρ * (a / t))) * (5 * C₁ * ρ + 5 * s * ρ) :=
          sq_mul_norm_sub_Ad_le hv hv₁ (hM.trans hb) hQ
      _ ≤ 2 * (D * (ρ * q)) * (5 * C₁ * ρ + 5 * s * ρ) := by gcongr
      _ = _ := by ring
  -- the transports of `W` and of `V`
  have hWV : t ^ 2 * ‖Q2step h m (k + 1) 0 W F μ ν y - Q2step h m (k + 1) 0 V F μ ν y‖ ≤
      8 * ρ * (5 * s * ρ) * q :=
    sq_mul_norm_Q2step_expMul_sub_le hV hξ ha ht hρ hμν (fun κ z hz ↦ hξa κ z (hbox hz)) hF
  calc _ ≤ t ^ 2 * (‖X - Ad v X‖ + ‖Ad v X - Q2step h m (k + 1) 0 W F μ ν y‖ +
        ‖Q2step h m (k + 1) 0 W F μ ν y - Q2step h m (k + 1) 0 V F μ ν y‖) := by
        gcongr
        exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
          (add_le_add_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) _)
    _ ≤ 2 * D * (5 * C₁ + 5 * s) * ρ ^ 2 * q + C₁ * (5 * ρ) ^ 2 * q +
        8 * ρ * (5 * s * ρ) * q := by
        rw [mul_add, mul_add]
        gcongr
    _ = _ := by ring

/-- **The average and the moved field at the bonds of a plaquette**, in the setting of
`exists_sq_mul_norm_curv_firstMovedField_sub_Q2step_le`: at the four bonds of `p_{μν}(y)` of
`T^{(0)}`, `M(V)` has its values in `G` and `Y_V(ξ)` in `𝔤`, and `t ‖Y_V(ξ)‖ ≤ C ϱ` at the bond
`(μ, y)`. It is the third bound of Supplement `eq:moved-image-coefficients`. -/
theorem exists_firstMovedField_values [NeZero N] (hG : G.LieInput)
    (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k : ℕ}, 1 ≤ m + k →
      ∀ (V : Config N (nn h m (k + 1) 0)), IsGField G V →
      ∀ (ξ : Form1 N (nn h m (k + 1) 0)), (∀ κ z, ξ κ z ∈ G.lie) →
      ∀ {a t ρ : ℝ}, 0 < a → ((2 * h + 1 : ℕ) : ℝ) * a ≤ t → 0 ≤ ρ → ρ ≤ c →
      ∀ (y : Site (nn h m (k + 1) 1)) (μ ν : Fin 4), μ ≠ ν →
      (∀ κ κ' z, dinf z (up h m (k + 1) 0 y) ≤ 3 * h + 1 →
        hs (((plaq V κ κ' z : GLN) : Mat) - 1) ≤ ρ * (a / t) ^ 2) →
      (∀ κ κ' z, dinf z (up h m (k + 1) 0 y) ≤ 3 * h + 1 →
        t * ‖ξ κ z‖ + t ^ 2 * ‖Dfw (a : ℂ) V κ' (ξ κ) z‖ ≤ ρ) →
      (∀ κ z, PlaqBond μ ν y κ z →
        firstAverage (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) V κ
            (Site.cast (nn_succ_succ _ _ _ 0) z) ∈ G.carrier ∧
          firstMovedField V a ξ κ (Site.cast (nn_succ_succ _ _ _ 0) z) ∈ G.lie) ∧
      t * ‖firstMovedField V a ξ μ (Site.cast (nn_succ_succ _ _ _ 0) y)‖ ≤ C * ρ := by
  have := compactSpace_carrier G hGc
  obtain ⟨c, _, _, _, hc, -, H⟩ := exists_firstAverage_coarse_bounds (h := h) hG hh
  obtain ⟨d, D, hd, hD, HY⟩ := exists_mul_norm_firstMovedField_sub_Ad_uG_le (N := N) h hh
  refine ⟨min c d, D + 1, by positivity, by positivity, ?_⟩
  intro m k hmk V hV ξ hξ a t ρ ha hat hρ hr y μ ν hμν hP hξt
  obtain ⟨hr₁, hr₂⟩ := le_min_iff.1 hr
  have ht : 0 < t := lt_of_lt_of_le (by positivity) hat
  have hsup (κ z) (hz : dinf z (up h m (k + 1) 0 y) ≤ 3 * h + 1) : t * ‖ξ κ z‖ ≤ ρ :=
    (le_add_of_nonneg_right (by positivity)).trans (hξt κ 0 z hz)
  refine ⟨fun κ z hz ↦ ?_, ?_⟩
  · obtain ⟨h₁, h₂⟩ := (H hmk V hV ξ ha hat hρ hr₁ y μ ν hμν
      (fun i l z hz ↦ hP i l z hz.1) hsup).1 κ z hz
    exact ⟨h₂, (h₁.real hξ).1⟩
  · have hy₀ : up h m (k + 1) 0 y ∈ boxR (up h m (k + 1) 0 y) (loD h) (hiD h μ ν) :=
      ⟨0, fun σ ↦ by simp only [loD, hiD, Pi.zero_apply]; split <;> omega, (ofs_zero _).symm⟩
    have hb := HY hmk V hV.gauge ξ ha hat hρ hr₂ y hμν hP hξt μ (.inl rfl) _ hy₀
    have hq : ((2 * h + 1 : ℕ) : ℝ) * a / t ≤ 1 := (div_le_one ht).2 hat
    have hAd : ‖Ad (uG V (up h m (k + 1) 0 y) h (up h m (k + 1) 0 y)) (ξ μ (up h m (k + 1) 0 y))‖ =
        ‖ξ μ (up h m (k + 1) 0 y)‖ := SmallPlaquettes.norm_Ad_unitary G (hV.hol_mem _) _
    have hs := mul_le_mul_of_nonneg_left (norm_le_norm_sub_add
      (firstMovedField V a ξ μ (Site.cast (nn_succ_succ _ _ _ 0) y))
      (Ad (uG V (up h m (k + 1) 0 y) h (up h m (k + 1) 0 y)) (ξ μ (up h m (k + 1) 0 y)))) ht.le
    rw [mul_add, hAd] at hs
    have hb' := hb.trans (mul_le_of_le_one_right (by positivity) hq)
    linarith [hsup μ (up h m (k + 1) 0 y) (by simp)]

end CoreLean.MultiscaleAverages
