module

public import CoreLean.WilsonLoop.Core.LinearGauge
public import CoreLean.WilsonLoop.Core.SmoothPairSpace

/-!
# A second entry under a slowly varying gauge transformation

Core (`BALABAN_CORE.tex`), the proof of `lem:cell-smooth`, "The linear gauge": for a second entry `𝐉 = ∂^*K + ∂ψ + p` at the trivial configuration and a transformation `g = e^{iy}` with values in `G^c` whose exponent `y` is small and varies slowly, the transform `Ad_g 𝐉` is `∂^*K' + ∂ψ' + p'` with `K' = Ad_g K - c_K` and `ψ' = Ad_g ψ - c_ψ` for any constants `c_K` and `c_ψ`; the form `p'` contains, next to `Ad_g p`, the products of the differences of `Ad_g` with `K` and `ψ`.

* `Ds2_trivial_apply`, `D0_trivial_apply`: the differences at the trivial configuration.
* `SecondEntryForms.slowGauge`: the forms of the transform, with `slowGauge_p_apply`.
* `hasDivergenceSize_slowGauge`: the size of the transform.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedSmallField Blocks LatticePaths _root_.CoreLean.GaugeGroup

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Lattice

variable {n : ℕ} [NeZero n]

theorem Ds2_trivial_apply (a : ℂ) (K : Form2 N n) (μ : Fin 4) (x : Site n) : Ds2 a 1 K μ x = ∑ ν, if ν ≠ μ then a⁻¹ • (K ν μ (x - unit n ν) - K ν μ x) else 0 := by
  unfold Ds2 Dbw
  refine sum_congr rfl fun ν _ ↦ ?_
  split_ifs with h
  · rw [Config.val_one]
    simp [Ad]
  · rfl

theorem D0_trivial_apply (a : ℂ) (ψ : Form0 N n) (μ : Fin 4) (x : Site n) : D0 a 1 ψ μ x = a⁻¹ • (ψ (x + unit n μ) - ψ x) := by
  unfold D0 Dfw
  simp [Ad]

/-- **The forms of a second entry in a slowly varying gauge**, less two constants. -/
def SecondEntryForms.slowGauge (F : SecondEntryForms N n) (a : ℂ) (y : Site n → Mat) (cK : Fin 4 → Fin 4 → Mat) (cψ : Mat) : SecondEntryForms N n where
  K μ ν x := AdE (y x) (F.K μ ν x) - cK μ ν
  ψ x := AdE (y x) (F.ψ x) - cψ
  p μ x := AdE (y x) (Ds2 a 1 F.K μ x + D0 a 1 F.ψ μ x + F.p μ x) - Ds2 a 1 (fun μ ν x ↦ AdE (y x) (F.K μ ν x) - cK μ ν) μ x - D0 a 1 (fun x ↦ AdE (y x) (F.ψ x) - cψ) μ x

/-- The last form contains the differences of the transformation only. -/
theorem SecondEntryForms.slowGauge_p_apply (F : SecondEntryForms N n) (a : ℂ) (y : Site n → Mat) (cK : Fin 4 → Fin 4 → Mat) (cψ : Mat) (μ : Fin 4) (x : Site n) :
    (F.slowGauge a y cK cψ).p μ x = AdE (y x) (F.p μ x) + (∑ ν, if ν ≠ μ then a⁻¹ • (AdE (y x) - AdE (y (x - unit n ν))) (F.K ν μ (x - unit n ν)) else 0) + a⁻¹ • (AdE (y x) - AdE (y (x + unit n μ))) (F.ψ (x + unit n μ)) := by
  have h1 : AdE (y x) (Ds2 a 1 F.K μ x) - Ds2 a 1 (fun μ ν x ↦ AdE (y x) (F.K μ ν x) - cK μ ν) μ x = ∑ ν, if ν ≠ μ then a⁻¹ • (AdE (y x) - AdE (y (x - unit n ν))) (F.K ν μ (x - unit n ν)) else 0 := by
    rw [Ds2_trivial_apply, Ds2_trivial_apply, map_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun ν _ ↦ ?_
    split_ifs with h
    · rw [map_smul, ← smul_sub, map_sub, _root_.sub_apply]
      congr 1
      abel
    · rw [map_zero, sub_zero]
  have h2 : AdE (y x) (D0 a 1 F.ψ μ x) - D0 a 1 (fun x ↦ AdE (y x) (F.ψ x) - cψ) μ x = a⁻¹ • (AdE (y x) - AdE (y (x + unit n μ))) (F.ψ (x + unit n μ)) := by
    rw [D0_trivial_apply, D0_trivial_apply, map_smul, ← smul_sub, map_sub, _root_.sub_apply]
    congr 1
    abel
  rw [← h1, ← h2]
  change AdE (y x) (Ds2 a 1 F.K μ x + D0 a 1 F.ψ μ x + F.p μ x) - Ds2 a 1 (fun μ ν x ↦ AdE (y x) (F.K μ ν x) - cK μ ν) μ x - D0 a 1 (fun x ↦ AdE (y x) (F.ψ x) - cψ) μ x = _
  rw [map_add, map_add]
  abel

end Lattice

variable [NeZero N] {G : GaugeGroup N} {S : Scales} {X : Finset (Site S.size)} {j : ℕ} {β m k k₁ p γ : ℝ}

/-- **The size of a second entry in a slowly varying gauge** (Core, the proof of `lem:cell-smooth`, "The linear gauge"). The exponent `y` has the bound `1/32` and changes by at most `m|x - x'|₁/L^j` between two sites; the forms have the bounds `k` and the Hölder numbers `k₁`, the last form the bound `p`, and the first two transformed forms are within `γ` of the constants `c_K` and `c_ψ`. -/
theorem hasDivergenceSize_slowGauge (hG : G.LieInput) {F : SecondEntryForms N S.size} {J : bondsIn X → Mat} (hF : F.IsFormOf G (S.spacing 0 : ℂ) 1 X J) {y : Site S.size → Mat} (hyC : ∀ x, y x ∈ G.lieC) (hy : ∀ x ∈ X, ‖y x‖ ≤ 1 / 32) (hm : 0 ≤ m)
    (hslow : ∀ x ∈ X, ∀ x' ∈ X, ‖y x' - y x‖ ≤ m * ((d1 x x' : ℝ) / S.L ^ j)) {cK : Fin 4 → Fin 4 → Mat} {cψ : Mat} (hcK : ∀ μ ν, cK μ ν ∈ G.lieC) (hcK' : ∀ μ ν, cK ν μ = -cK μ ν) (hcψ : cψ ∈ G.lieC) (hβ : β ≤ 1) (hk : 0 ≤ k) (hk₁ : 0 ≤ k₁)
    (hK : ∀ x μ ν, plaqCorners x μ ν ⊆ X → S.spacing j ^ 2 * ‖F.K μ ν x‖ ≤ k) (hψ : ∀ x ∈ X, S.spacing j ^ 2 * ‖F.ψ x‖ ≤ k)
    (hK₁ : ∀ x x' μ ν, plaqCorners x μ ν ⊆ X → plaqCorners x' μ ν ⊆ X → S.spacing j ^ 2 * ‖F.K μ ν x' - F.K μ ν x‖ ≤ k₁ * ((d1 x x' : ℝ) / S.L ^ j) ^ β)
    (hψ₁ : ∀ x ∈ X, ∀ x' ∈ X, S.spacing j ^ 2 * ‖F.ψ x' - F.ψ x‖ ≤ k₁ * ((d1 x x' : ℝ) / S.L ^ j) ^ β)
    (hKc : ∀ x μ ν, plaqCorners x μ ν ⊆ X → S.spacing j ^ 2 * ‖AdE (y x) (F.K μ ν x) - cK μ ν‖ ≤ γ) (hψc : ∀ x ∈ X, S.spacing j ^ 2 * ‖AdE (y x) (F.ψ x) - cψ‖ ≤ γ)
    (hp : ∀ b ∈ innerBondsIn X, S.spacing j ^ 3 * ‖F.p b.1 b.2‖ ≤ p) (h₁ : 2 * k₁ + 8 * m * k ≤ γ) (h₂ : 2 * p + 40 * m * k ≤ γ) :
    HasDivergenceSize G S 1 X j β γ fun b ↦ Ad (expU (Complex.I • y b.1.2)) (J b) := by
  have hj := S.spacing_pos j
  have h0 := S.spacing_pos 0
  have hL : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (Nat.cast_pos.2 S.L_pos) _
  have hLj : S.spacing j = (S.L : ℝ) ^ j * S.spacing 0 := S.spacing_eq_pow_mul j
  have hgC : ∀ x {Z : Mat}, Z ∈ G.lieC → AdE (y x) Z ∈ G.lieC := fun x Z hZ ↦ Ad_mem_lieC hG (expU_mem_complexified hG (hyC x)) hZ
  have hT2 : ∀ x ∈ X, ∀ Z : Mat, ‖AdE (y x) Z‖ ≤ 2 * ‖Z‖ := fun x hx Z ↦ norm_AdE_apply_le ((hy x hx).trans (by norm_num)) Z
  have hTd : ∀ x ∈ X, ∀ x' ∈ X, ∀ Z : Mat, ‖(AdE (y x') - AdE (y x)) Z‖ ≤ 8 * (m * ((d1 x x' : ℝ) / S.L ^ j)) * ‖Z‖ := fun x hx x' hx' Z ↦
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ((norm_AdE_sub_le (hy x hx) (hy x' hx')).trans (mul_le_mul_of_nonneg_left (hslow x hx x' hx') (by norm_num))) (norm_nonneg _))
  -- the Hölder bound of a function with a slowly varying multiplier
  have hH : ∀ {f : Site S.size → Mat} {x x' : Site S.size} {c : Mat}, x ∈ X → x' ∈ X → S.spacing j ^ 2 * ‖f x‖ ≤ k → S.spacing j ^ 2 * ‖f x' - f x‖ ≤ k₁ * ((d1 x x' : ℝ) / S.L ^ j) ^ β → 0 < d1 x x' → d1 x x' ≤ S.L ^ j →
      S.spacing j ^ 2 * ‖(AdE (y x') (f x') - c) - (AdE (y x) (f x) - c)‖ ≤ γ * ((d1 x x' : ℝ) / S.L ^ j) ^ β := fun {f x x' c} hx hx' hf hf' hd0 hd ↦ by
    have r0 : 0 < (d1 x x' : ℝ) / S.L ^ j := div_pos (Nat.cast_pos.2 hd0) hL
    have r1 : (d1 x x' : ℝ) / S.L ^ j ≤ 1 := (div_le_one hL).2 (by exact_mod_cast hd)
    obtain ⟨r, hr⟩ : ∃ r, r = (d1 x x' : ℝ) / S.L ^ j := ⟨_, rfl⟩
    have h3 := hTd x hx x' hx' (f x)
    rw [← hr] at r0 r1 hf' h3 ⊢
    have r2 : r ≤ r ^ β := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge r0 r1 hβ
    have e : (AdE (y x') (f x') - c) - (AdE (y x) (f x) - c) = AdE (y x') (f x' - f x) + (AdE (y x') - AdE (y x)) (f x) := by
      rw [map_sub, _root_.sub_apply]
      abel
    have s0 : 0 ≤ S.spacing j ^ 2 := by positivity
    calc S.spacing j ^ 2 * ‖(AdE (y x') (f x') - c) - (AdE (y x) (f x) - c)‖ ≤ S.spacing j ^ 2 * (2 * ‖f x' - f x‖ + 8 * (m * r) * ‖f x‖) := by
          rw [e]
          exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (hT2 x' hx' _) h3)) s0
      _ = 2 * (S.spacing j ^ 2 * ‖f x' - f x‖) + 8 * m * (S.spacing j ^ 2 * ‖f x‖) * r := by ring
      _ ≤ 2 * (k₁ * r ^ β) + 8 * m * k * r ^ β := add_le_add (mul_le_mul_of_nonneg_left hf' (by norm_num)) (mul_le_mul (mul_le_mul_of_nonneg_left hf (by positivity)) r2 r0.le (by positivity))
      _ = (2 * k₁ + 8 * m * k) * r ^ β := by ring
      _ ≤ γ * r ^ β := mul_le_mul_of_nonneg_right h₁ (Real.rpow_nonneg r0.le _)
  -- the commutators with the differences
  have hc : ∀ {x x' : Site S.size} {Z : Mat}, x ∈ X → x' ∈ X → d1 x x' ≤ 1 → S.spacing j ^ 2 * ‖Z‖ ≤ k → S.spacing j ^ 3 * ‖(S.spacing 0 : ℂ)⁻¹ • (AdE (y x') - AdE (y x)) Z‖ ≤ 8 * m * k := fun {x x' Z} hx hx' hd hZ ↦ by
    have h3 : ‖(AdE (y x') - AdE (y x)) Z‖ ≤ 8 * (m * (1 / S.L ^ j)) * ‖Z‖ := (hTd x hx x' hx' Z).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by exact_mod_cast hd) hL.le) hm) (by norm_num)) (norm_nonneg _))
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h0.le]
    calc _ ≤ S.spacing j ^ 3 * ((S.spacing 0)⁻¹ * (8 * (m * (1 / S.L ^ j)) * ‖Z‖)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 h0.le)) (by positivity)
      _ = 8 * m * (S.spacing j ^ 2 * ‖Z‖) * (S.spacing j / ((S.L : ℝ) ^ j * S.spacing 0)) := by field_simp
      _ = 8 * m * (S.spacing j ^ 2 * ‖Z‖) := by rw [← hLj, div_self hj.ne', mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hZ (by positivity)
  have hin : ∀ b ∈ innerBondsIn X, ∀ ν, ν ≠ b.1 → b.2 - unit S.size ν ∈ X ∧ plaqCorners (b.2 - unit S.size ν) ν b.1 ⊆ X := fun b hb ν hν ↦
    have h := (mem_innerBondsIn.1 hb ν hν).2
    ⟨(plaqCorners_subset_iff.1 h).1, h⟩
  refine ⟨F.slowGauge (S.spacing 0 : ℂ) y cK cψ, ⟨fun x μ ν hx ↦ ?_, fun x μ ν hx ↦ ?_, fun x hx ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_⟩, ⟨fun x _ μ ν hx ↦ hKc x μ ν hx, ?_, fun x hx _ ↦ hψc x hx, ?_, fun b hb _ ↦ ?_⟩⟩
  · exact (G.lieCSubmodule hG).sub_mem (hgC x (hF.K_mem x μ ν hx)) (hcK μ ν)
  · change AdE (y x) (F.K ν μ x) - cK ν μ = -(AdE (y x) (F.K μ ν x) - cK μ ν)
    rw [hF.K_antisymm x μ ν hx, hcK', map_neg]
    abel
  · exact (G.lieCSubmodule hG).sub_mem (hgC x (hF.ψ_mem x hx)) hcψ
  · obtain ⟨b1, b2⟩ := mem_bondsIn.1 (innerBondsIn_subset_bondsIn X hb)
    rw [F.slowGauge_p_apply]
    have hd : ∀ x x' {Z : Mat}, Z ∈ G.lieC → (S.spacing 0 : ℂ)⁻¹ • (AdE (y x) - AdE (y x')) Z ∈ G.lieC := fun x x' Z hZ ↦ (G.lieCSubmodule hG).smul_mem _ (by rw [_root_.sub_apply]; exact (G.lieCSubmodule hG).sub_mem (hgC x hZ) (hgC x' hZ))
    refine (G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).add_mem (hgC _ (hF.p_mem b hb)) ((G.lieCSubmodule hG).sum_mem fun ν _ ↦ ?_)) (hd _ _ (hF.ψ_mem _ b2))
    split_ifs with hν
    · exact hd _ _ (hF.K_mem _ _ _ (hin b hb ν hν).2)
    · exact (G.lieCSubmodule hG).zero_mem
  · change AdE (y b.2) (J ⟨b, _⟩) = _
    rw [hF.eq b hb]
    unfold SecondEntryForms.slowGauge
    dsimp only
    abel
  · intro i x x' γ' _ _ _ hd0 hd hX
    have hx : plaqCorners x i.1 i.2 ⊆ X := plaqCorners_subset_of_forall_plaqCell fun z hz ↦ hX z (subset_boxHull _ (Or.inl hz))
    have hx' : plaqCorners x' i.1 i.2 ⊆ X := by
      refine plaqCorners_subset_of_forall_plaqCell fun z hz ↦ ?_
      have := hX _ (subset_boxHull _ (Or.inr (Set.vadd_mem_vadd_set hz)))
      rwa [vadd_eq_add, ← ofs_ofs, ofs_displacement] at this
    rw [div_mul_eq_mul_div, le_div_iff₀' (sq_pos_of_pos hj), Config.hol_one]
    have := hH (f := F.K i.1 i.2) (c := cK i.1 i.2) (plaqCorners_subset_iff.1 hx).1 (plaqCorners_subset_iff.1 hx').1 (hK x _ _ hx) (hK₁ x x' _ _ hx hx') hd0 hd
    simpa [Ad, SecondEntryForms.slowGauge] using this
  · intro _ x x' γ' hx hx' _ hd0 hd _
    rw [div_mul_eq_mul_div, le_div_iff₀' (sq_pos_of_pos hj), Config.hol_one]
    have := hH (f := F.ψ) (c := cψ) hx hx' (hψ x hx) (hψ₁ x hx x' hx') hd0 hd
    simpa [Ad, SecondEntryForms.slowGauge] using this
  · obtain ⟨b1, b2⟩ := mem_bondsIn.1 (innerBondsIn_subset_bondsIn X hb)
    have s0 : 0 ≤ S.spacing j ^ 3 := by positivity
    have hmk : 0 ≤ 8 * m * k := by positivity
    have t1 : S.spacing j ^ 3 * ‖AdE (y b.2) (F.p b.1 b.2)‖ ≤ 2 * p := (mul_le_mul_of_nonneg_left (hT2 _ b1 _) s0).trans (by linarith only [hp b hb])
    have t2 : S.spacing j ^ 3 * ‖∑ ν, if ν ≠ b.1 then (S.spacing 0 : ℂ)⁻¹ • (AdE (y b.2) - AdE (y (b.2 - unit S.size ν))) (F.K ν b.1 (b.2 - unit S.size ν)) else 0‖ ≤ 4 * (8 * m * k) := by
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) s0).trans ?_
      rw [mul_sum]
      refine (sum_le_sum (g := fun _ ↦ 8 * m * k) fun ν _ ↦ ?_).trans (by simp)
      split_ifs with hν
      · obtain ⟨h3, h4⟩ := hin b hb ν hν
        refine hc h3 b1 ?_ (hK _ _ _ h4)
        simpa only [sub_add_cancel] using WalkLocal.d1_add_unit_le (b.2 - unit S.size ν) ν
      · rw [norm_zero, mul_zero]
        exact hmk
    have t3 := hc b2 b1 (by rw [Transports.d1_comm]; exact WalkLocal.d1_add_unit_le b.2 b.1) (hψ _ b2)
    rw [F.slowGauge_p_apply]
    refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) s0).trans ?_
    linarith only [t1, t2, t3, h₂]

end CoreLean.WilsonLoop

end
