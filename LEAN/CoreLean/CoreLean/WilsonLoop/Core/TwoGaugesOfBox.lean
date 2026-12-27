module

public import CoreLean.WilsonLoop.Core.FreeDataRegion
public import CoreLean.WilsonLoop.Core.SecondConstraintBound
public import CoreLean.WilsonLoop.Core.ShellForest

/-!
# The two gauges of a box

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of `prop:second-configuration`, "The
two gauges of a box") compares on a box `Λ_X` the transformation `u₀[𝐔]k₃` of the outer data with
the transformation `v` in which the configuration of the first link is `e^{ia₀𝔞}`: for
`Q(y) = u₀(y)k₃(y)v(y)⁻¹` at the points `y` of `T^{(n)}` in the box, `‖Q(y) - 1‖ ≤ K₅Mς`
(`eq:box-gauges-close`).  The averages of both sides of the comparison are near `1`, so that `Q`
changes by a small factor along a bond; the box is a product of intervals with at most `100M` points
in a direction, so that a point is reached from the centre of the box in at most `400M` steps.

## Main statements

* `CoreLean.WilsonLoop.norm_sub_le_of_mem_box`: a function on a box of a torus which changes along
  each bond of the box by at most `κ` times its size differs from its value at a point by at most
  `(1 + κ)^ℓ - 1` times the size of this value, with the sum `ℓ` of the sides.
* `CoreLean.WilsonLoop.norm_sub_le_of_mul_mul_inv`: the change of `Q` along one bond.
* `CoreLean.WilsonLoop.CubeSystem.IsFreeDataRegion.exists_boxGauges_close`: the bound
  `eq:box-gauges-close`.

## References

* Core, `prop:second-configuration`, `eq:box-gauges-close`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

namespace CoreLean

namespace WilsonLoop

open AverageHolo

/-! ### Small steps in a box of the torus -/

section Steps

variable {m : ℕ} [NeZero m] {E : Type*} [SeminormedAddCommGroup E]

/-- **A function on a box of the torus which changes along each bond by a small factor** (Core, the
proof of `eq:box-gauges-close`, "`y` is joined to `y_X` by a path of at most `400M` such bonds"): if
the values at the two ends of every bond of a box shorter than the torus differ by at most `κ`
times the norm of either of them, then the values at two points differ by at most `(1 + κ)^ℓ - 1`
times the norm of either of them, where `ℓ` is the sum of the sides of the box. -/
theorem norm_sub_le_of_mem_box {x₀ : Site m} {ℓv : Fin 4 → ℕ} (hℓ : ∀ μ, ℓv μ < m) {Q : Site m → E}
    {κ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ μ, ∀ x ∈ Cubes.box x₀ ℓv, x + unit m μ ∈ Cubes.box x₀ ℓv →
      ‖Q x - Q (x + unit m μ)‖ ≤ κ * ‖Q x‖ ∧ ‖Q x - Q (x + unit m μ)‖ ≤ κ * ‖Q (x + unit m μ)‖)
    {y y₀ : Site m} (hy : y ∈ Cubes.box x₀ ℓv) (hy₀ : y₀ ∈ Cubes.box x₀ ℓv) :
    ‖Q y - Q y₀‖ ≤ ((1 + κ) ^ ∑ μ, ℓv μ - 1) * ‖Q y₀‖ := by
  -- the bound with the distance in the coordinates of the box
  have key : ∀ (d : ℕ) (y : Site m), y ∈ Cubes.box x₀ ℓv →
      ∑ μ, Nat.dist (y μ - x₀ μ).val (y₀ μ - x₀ μ).val ≤ d →
      ‖Q y - Q y₀‖ ≤ ((1 + κ) ^ d - 1) * ‖Q y₀‖ := by
    intro d
    induction d with
    | zero =>
      intro y _ hd
      have : y = y₀ := funext fun μ ↦ sub_left_injective (b := x₀ μ) (ZMod.val_injective m
        (Nat.eq_of_dist_eq_zero ((sum_eq_zero_iff.1 (Nat.le_zero.1 hd)) μ (mem_univ μ))))
      simp [this]
    | succ d ih =>
      intro y hy hd
      have h1 : (1 : ℝ) ≤ (1 + κ) ^ d := one_le_pow₀ (by linarith)
      by_cases hyy : y = y₀
      · subst hyy
        rw [sub_self, norm_zero]
        exact mul_nonneg (by nlinarith [pow_succ (1 + κ) d]) (norm_nonneg _)
      obtain ⟨ν, hν⟩ : ∃ ν, (y ν - x₀ ν).val ≠ (y₀ ν - x₀ ν).val := by
        by_contra! hall
        exact hyy (funext fun μ ↦ sub_left_injective (b := x₀ μ) (ZMod.val_injective m (hall μ)))
      -- a neighbour of `y` in the box nearer to `y₀`
      obtain ⟨y', hy', hstep, hlt⟩ : ∃ y' ∈ Cubes.box x₀ ℓv, ‖Q y - Q y'‖ ≤ κ * ‖Q y'‖ ∧
          ∑ μ, Nat.dist (y' μ - x₀ μ).val (y₀ μ - x₀ μ).val <
            ∑ μ, Nat.dist (y μ - x₀ μ).val (y₀ μ - x₀ μ).val := by
        rcases lt_or_gt_of_ne hν with hlt | hlt
        · have hb := mem_box_iff_val.1 hy₀ ν
          have hy' := (add_unit_mem_box_iff_val hℓ hy ν).2 (by omega)
          refine ⟨y + unit m ν, hy', (h ν y hy hy').2,
            sum_lt_sum (fun μ _ ↦ ?_) ⟨ν, mem_univ _, ?_⟩⟩
          all_goals rw [val_add_unit_sub (by have := hℓ ν; omega)]
          · split_ifs with hμ
            · subst hμ; simp only [Nat.dist]; omega
            · simp
          · simp only [Nat.dist, ite_true]; omega
        · have hy' := (sub_unit_mem_box_iff_val hℓ hy ν).2 (by omega)
          have hs := h ν (y - unit m ν) hy' (by rwa [sub_add_cancel])
          rw [sub_add_cancel, norm_sub_rev] at hs
          refine ⟨y - unit m ν, hy', hs.1, sum_lt_sum (fun μ _ ↦ ?_) ⟨ν, mem_univ _, ?_⟩⟩
          all_goals rw [val_sub_unit_sub (by omega)]
          · split_ifs with hμ
            · subst hμ; simp only [Nat.dist]; omega
            · simp
          · simp only [Nat.dist, ite_true]; omega
      have h2 := ih y' hy' (by omega)
      have h3 : ‖Q y'‖ ≤ (1 + κ) ^ d * ‖Q y₀‖ := by
        have := norm_le_norm_add_norm_sub' (Q y') (Q y₀)
        linarith
      calc ‖Q y - Q y₀‖ ≤ ‖Q y - Q y'‖ + ‖Q y' - Q y₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ κ * ((1 + κ) ^ d * ‖Q y₀‖) + ((1 + κ) ^ d - 1) * ‖Q y₀‖ :=
          add_le_add (hstep.trans (by gcongr)) h2
        _ = _ := by ring
  refine key _ y hy (sum_le_sum fun μ _ ↦ ?_)
  have h1 := mem_box_iff_val.1 hy μ
  have h2 := mem_box_iff_val.1 hy₀ μ
  simp only [Nat.dist]
  omega

end Steps

/-! ### The change of the comparison along a bond -/

section Bond

variable {N : ℕ}

/-- **The change of `Q` along a bond** (Core, the proof of `eq:box-gauges-close`): if `Q₋MQ₊⁻¹` is
within `p ≤ 1/2` and `M` within `q ≤ 1/2` of `1`, then `Q₋` and `Q₊` differ by at most `2p + 4q`
times the norm of either of them. -/
theorem norm_sub_le_of_mul_mul_inv {Q₁ Q₂ M : (Matrix (Fin N) (Fin N) ℂ)ˣ} {p q : ℝ}
    (hV : ‖((Q₁ * M * Q₂⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ p)
    (hp : p ≤ 1 / 2) (hM : ‖(M : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ q) (hq : q ≤ 1 / 2) :
    ‖(Q₁ : Matrix (Fin N) (Fin N) ℂ) - Q₂‖ ≤ (2 * p + 4 * q) * ‖(Q₁ : Matrix (Fin N) (Fin N) ℂ)‖ ∧
      ‖(Q₁ : Matrix (Fin N) (Fin N) ℂ) - Q₂‖ ≤
        (2 * p + 4 * q) * ‖(Q₂ : Matrix (Fin N) (Fin N) ℂ)‖ := by
  have hp₀ := (norm_nonneg _).trans hV
  have hq₀ := (norm_nonneg _).trans hM
  -- `A X B - X` for `A`, `B` near `1`
  have key (A B X : Matrix (Fin N) (Fin N) ℂ) {s t : ℝ} (hA : ‖A - 1‖ ≤ s) (hB : ‖B - 1‖ ≤ t) :
      ‖A * X * B - X‖ ≤ (s + t + s * t) * ‖X‖ := by
    have hs := (norm_nonneg _).trans hA
    have ht := (norm_nonneg _).trans hB
    have e : A * X * B - X = (A - 1) * X + X * (B - 1) + (A - 1) * X * (B - 1) := by noncomm_ring
    rw [e]
    calc _ ≤ ‖(A - 1) * X‖ + ‖X * (B - 1)‖ + ‖(A - 1) * X * (B - 1)‖ := norm_add₃_le
      _ ≤ ‖A - 1‖ * ‖X‖ + ‖X‖ * ‖B - 1‖ + ‖A - 1‖ * ‖X‖ * ‖B - 1‖ := by
        gcongr
        · exact norm_mul_le _ _
        · exact norm_mul_le _ _
        · exact (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      _ ≤ s * ‖X‖ + ‖X‖ * t + s * ‖X‖ * t := by gcongr
      _ = _ := by ring
  set V := Q₁ * M * Q₂⁻¹ with hVdef
  have hV' := Units.norm_inv_sub_one_le_two_mul _ hV hp
  have hM' := Units.norm_inv_sub_one_le_two_mul _ hM hq
  have e₁ : (Q₁ : Matrix (Fin N) (Fin N) ℂ) = V * Q₂ * (M⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
    rw [← Units.val_mul, ← Units.val_mul]
    congr 1
    rw [hVdef]; group
  have e₂ : (Q₂ : Matrix (Fin N) (Fin N) ℂ) = (V⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) * Q₁ * M := by
    rw [← Units.val_mul, ← Units.val_mul]
    congr 1
    rw [hVdef]; group
  constructor
  · have h := key _ _ (Q₁ : Matrix (Fin N) (Fin N) ℂ) hV' hM
    rw [← e₂, norm_sub_rev] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _))
  · have h := key _ _ (Q₂ : Matrix (Fin N) (Fin N) ℂ) hV hM'
    rw [← e₁] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _))

end Bond

/-! ### The bound -/

section Box

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The two gauges of a box are close** (Core, `eq:box-gauges-close`, the proof of
`prop:second-configuration`): there are numbers `c > 0` and `K ≥ 1`, which depend on `G` and `L`
only, with the following property.  On the bonds of the box `Λ` of a region of `prop:free-data` let

* `W^v = e^{ia₀𝔞}` with `𝔞` in `𝔤^c` and `a_n‖𝔞‖ ≤ t` (`W = W₃`, `eq:box-frame-field`);
* `c₃ = W^k`, and `u(c₋)M^n(c₃)(c)u(c₊)⁻¹` within `ϑ` of `1` on the bonds `c` of `T^{(n)}` in the
  box (`u = u₀[𝐔]`; the product is `V₀[𝐔]`, by `eq:first-averages` and `def:box-pair`(iv), and is
  near `1` by `prop:box-pair`(i), (iii)).

If `M(ϑ + t) ≤ c` and `Q(y) = u(y)k(y)v(y)⁻¹` is within `δ ≤ 1` of `1` at one point `y₀` of
`T^{(n)}` in the box (the centre of the component, `eq:second-frame-factor`), then it is within
`δ + KM(ϑ + t)` of `1` at every point of `T^{(n)}` in the box. -/
theorem CubeSystem.IsFreeDataRegion.exists_boxGauges_close [NeZero N] (G : GaugeGroup N)
    [CompactSpace G.carrier] (L : ℕ) :
    ∃ c > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∀ {C : CubeSystem}, C.L = L → 2 ≤ C.mT → ∀ {n : ℕ} {hn : n ≤ C.k}
      {Z Λ : Finset (Site C.size)}, C.IsFreeDataRegion n hn Z Λ → ∀ {W c₃ : Config N C.size}
      {v k : Site C.size → GLN} {u : Site (C.cellNum n) → GLN} {𝔞 : Form1 N C.size} {t ϑ δ : ℝ},
      0 ≤ t → 0 ≤ ϑ → C.M * (ϑ + t) ≤ c → δ ≤ 1 →
      (∀ b ∈ bondsIn Λ, 𝔞 b.1 b.2 ∈ G.lieC ∧ C.spacing n * ‖𝔞 b.1 b.2‖ ≤ t) →
      EqOnBondsIn Λ (W.gauge v) (moveC 1 (((C.spacing 0 : ℝ) : ℂ) • 𝔞)) →
      EqOnBondsIn Λ c₃ (W.gauge k) →
      (∀ b ∈ C.bondsWithin n hn Λ, ‖((u b.2 * C.complexAverages c₃ n b.1 b.2 *
        (u (b.2 + unit _ b.1))⁻¹ : GLN) : Mat) - 1‖ ≤ ϑ) →
      ∀ y₀ ∈ (C.cells n hn).pointsIn Λ,
        ‖((u y₀ * k ((C.cells n hn).centre y₀) * (v ((C.cells n hn).centre y₀))⁻¹ : GLN) : Mat) - 1‖
          ≤ δ →
      ∀ y ∈ (C.cells n hn).pointsIn Λ,
        ‖((u y * k ((C.cells n hn).centre y) * (v ((C.cells n hn).centre y))⁻¹ : GLN) : Mat) - 1‖
          ≤ δ + K * (C.M * (ϑ + t)) := by
  obtain ⟨c₁, hc₁, K₁, hK₁, hav⟩ := Scales.exists_complexAverages_near_one G L
  refine ⟨min c₁ (1 / (1600 * K₁)), by positivity, 6400 * K₁, by linarith, ?_⟩
  intro C hCL hmT n hn Z Λ hR W c₃ v k u 𝔞 t ϑ δ ht hϑ hsmall hδ h𝔞 hW hc₃ hu y₀ hy₀ hQ₀ y hy
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne')
  obtain ⟨hs₁, hs₂⟩ := le_min_iff.1 hsmall
  rw [le_div_iff₀ (by positivity)] at hs₂
  have hst : ϑ + t ≤ C.M * (ϑ + t) := le_mul_of_one_le_left (by positivity) hM
  have hΛ : (C.cells n hn).IsUnion Λ := hR.isUnion_box.of_dvd (C.cells_side_dvd_pi hn)
  set Q : Site (C.cellNum n) → GLN := fun y ↦
    u y * k ((C.cells n hn).centre y) * (v ((C.cells n hn).centre y))⁻¹ with hQ
  set F : Config N C.size := moveC 1 (((C.spacing 0 : ℝ) : ℂ) • 𝔞) with hF
  have hK₁t : K₁ * (ϑ + t) * 1600 ≤ 1 := by nlinarith
  -- the averages of `e^{ia₀𝔞}` and the product
  have hstep (b) (hb : b ∈ C.bondsWithin n hn Λ) :
      ‖(Q b.2 : Mat) - Q (b.2 + unit _ b.1)‖ ≤ 4 * K₁ * (ϑ + t) * ‖(Q b.2 : Mat)‖ ∧
        ‖(Q b.2 : Mat) - Q (b.2 + unit _ b.1)‖ ≤
          4 * K₁ * (ϑ + t) * ‖(Q (b.2 + unit _ b.1) : Mat)‖ := by
    have h1 := (hav (S := C.toScales) hCL hmT (hn := hn) hΛ (U := F) (P := 1) (𝔞 := 𝔞) (p := 0)
      (t := t) hc₁.le ht (by linarith)
      (fun x _ ↦ ⟨G.complexified.one_mem, by simp⟩) h𝔞 (fun d _ ↦ by simp [Config.gauge, hF])
      le_rfl hb).2
    rw [zero_add] at h1
    have h2 : C.complexAverages c₃ n b.1 b.2 =
        (k ((C.cells n hn).centre b.2) * (v ((C.cells n hn).centre b.2))⁻¹) *
          C.complexAverages F n b.1 b.2 *
          (k ((C.cells n hn).centre (b.2 + unit _ b.1)) *
            (v ((C.cells n hn).centre (b.2 + unit _ b.1)))⁻¹)⁻¹ := by
      have he : EqOnBondsIn Λ c₃ (F.gauge fun x ↦ k x * (v x)⁻¹) := fun d hd ↦ by
        have := hW d hd
        rw [hc₃ d hd]
        simp only [Config.gauge] at this ⊢
        rw [← this]
        group
      rw [Scales.complexAverages_congr hΛ he le_rfl hb, Scales.complexAverages_of_le _ hn,
        Scales.complexAverage_gauge, Scales.complexAverages_of_le _ hn]
      rfl
    have h3 := hu b hb
    have h4 : u b.2 * C.complexAverages c₃ n b.1 b.2 * (u (b.2 + unit _ b.1))⁻¹ =
        Q b.2 * C.complexAverages F n b.1 b.2 * (Q (b.2 + unit _ b.1))⁻¹ := by
      simp only [h2, hQ, mul_inv_rev, inv_inv, mul_assoc]
      rfl
    rw [h4] at h3
    obtain ⟨h5, h6⟩ := norm_sub_le_of_mul_mul_inv h3 (by nlinarith) h1 (by nlinarith)
    exact ⟨h5.trans (by gcongr; nlinarith), h6.trans (by gcongr; nlinarith)⟩
  -- the steps in the box
  obtain ⟨x₀, ℓv, hℓ, hℓM, hbox⟩ := hR.exists_pointsIn_eq_box_le
  rw [hbox] at hy₀ hy
  have hmem {y} (h : y ∈ Cubes.box x₀ ℓv) : (C.cells n hn).centre y ∈ Λ :=
    CubeGrid.mem_pointsIn.1 (hbox ▸ h)
  have hκ : 0 ≤ 4 * K₁ * (ϑ + t) := by positivity
  have h1 := norm_sub_le_of_mem_box hℓ (Q := fun y ↦ (Q y : Mat)) hκ
    (fun μ x hx hx' ↦ hstep (μ, x) (Scales.mem_bondsWithin.2 ⟨hmem hx, hmem hx'⟩)) hy hy₀
  have h2 : ‖(Q y₀ : Mat)‖ ≤ 2 := by
    have := norm_le_norm_add_norm_sub' (Q y₀ : Mat) 1
    rw [norm_one] at this
    linarith
  have hsum : ((∑ μ, ℓv μ : ℕ) : ℝ) ≤ 400 * C.M := by
    have : ∑ μ, ℓv μ ≤ ∑ _μ : Fin 4, 100 * C.M := sum_le_sum fun μ _ ↦ hℓM μ
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
    exact_mod_cast this.trans_eq (by ring)
  have hx₀ : (0 : ℝ) ≤ (∑ μ, ℓv μ : ℕ) * (4 * K₁ * (ϑ + t)) := by positivity
  have hx : ((∑ μ, ℓv μ : ℕ) : ℝ) * (4 * K₁ * (ϑ + t)) ≤ 1600 * K₁ * (C.M * (ϑ + t)) := by
    calc _ ≤ 400 * C.M * (4 * K₁ * (ϑ + t)) := by gcongr
      _ = _ := by ring
  have h3 : (1 + 4 * K₁ * (ϑ + t)) ^ ∑ μ, ℓv μ - 1 ≤ 3200 * K₁ * (C.M * (ϑ + t)) := by
    have h4 : (1 + 4 * K₁ * (ϑ + t)) ^ ∑ μ, ℓv μ ≤
        Real.exp ((∑ μ, ℓv μ : ℕ) * (4 * K₁ * (ϑ + t))) := by
      rw [Real.exp_nat_mul]
      gcongr
      linarith [Real.add_one_le_exp (4 * K₁ * (ϑ + t))]
    have h5 := Real.abs_exp_sub_one_le (x := (∑ μ, ℓv μ : ℕ) * (4 * K₁ * (ϑ + t)))
      (by rw [abs_of_nonneg hx₀]; linarith)
    rw [abs_of_nonneg hx₀] at h5
    have h6 := le_abs_self (Real.exp ((∑ μ, ℓv μ : ℕ) * (4 * K₁ * (ϑ + t))) - 1)
    linarith
  have h4 : 0 ≤ (1 + 4 * K₁ * (ϑ + t)) ^ ∑ μ, ℓv μ - 1 := by
    linarith [one_le_pow₀ (a := 1 + 4 * K₁ * (ϑ + t)) (by linarith) (n := ∑ μ, ℓv μ)]
  calc ‖(Q y : Mat) - 1‖ ≤ ‖(Q y : Mat) - Q y₀‖ + ‖(Q y₀ : Mat) - 1‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 3200 * K₁ * (C.M * (ϑ + t)) * 2 + δ :=
        add_le_add (h1.trans (mul_le_mul h3 h2 (norm_nonneg _) (h4.trans h3))) hQ₀
    _ = _ := by ring

end Box

end WilsonLoop

end CoreLean
