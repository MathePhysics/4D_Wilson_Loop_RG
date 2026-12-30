module

public import CoreLean.WilsonLoop.Core.CellEnergyForm

/-!
# A regular term at a smooth pair, for every domain through a cell

Core (`BALABAN_CORE.tex`), the proof of `lem:cell-smooth`: the pair is smooth at the length `h⁻¹ = L^m` on a cube of the radius `(D_* + 2)` cells about the centre of a cell, `D_* = ⌊L^{m-1}/8⌋`. For a domain `X` through the cell, the term at the pair less half its second derivative at the affine field is `O(M⁴ (d(X) + 2)⁵ h^{4+β'})`. If `d(X)` is small against `D_*`, this is the expansion of the term; otherwise `L h (d(X) + 2)` is bounded below and the two parts are bounded one by one.

* `RegularFamily.IsRegular.norm_affineForm_le`: the second derivative at the affine field.
* `RegularFamily.IsRegular.norm_near_sub_affineForm_le`: the small domains.
* `RegularFamily.IsRegular.norm_residual_le`: all domains.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedSmallField Blocks LatticePaths Transports _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {j : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The three errors of the expansion of a term against `r⁴ h^{4+β'}`, `w = h^{β'}`. -/
private theorem near_errors_le {r h t w v : ℝ} (hr : 1 ≤ r) (hh : 0 < h) (ht : 0 < t) (ht1 : t ≤ 1) (hw : 0 < w) (hw1 : w ≤ 1) (hhw : h ^ 2 ≤ w) (hv : 1 ≤ v) :
    2 * (2 ^ 15 * (r * (h ^ 2 * t)) * v) ^ 3 + 16 * (2 ^ 15 * (r * (h ^ 2 * t)) * (2 ^ 22 * (r ^ 2 * (h ^ 2 * w) * t)) * v ^ 2) + 4 * (2 ^ 22 * (r ^ 2 * (h ^ 2 * w) * t) * v) ^ 2 ≤ 2 ^ 48 * (r ^ 4 * (h ^ 4 * w) * v ^ 3) := by
  have r0 : 0 < r := one_pos.trans_le hr
  have v0 : 0 < v := one_pos.trans_le hv
  have h1 : r ^ 3 * (h ^ 4 * h ^ 2) * t ^ 3 * v ^ 3 ≤ r ^ 4 * (h ^ 4 * w) * 1 * v ^ 3 := by
    have e1 : r ^ 3 ≤ r ^ 4 := pow_le_pow_right₀ hr (by norm_num)
    have e2 : t ^ 3 ≤ 1 := pow_le_one₀ ht.le ht1
    gcongr
  have h2 : r ^ 3 * (h ^ 4 * w) * t ^ 2 * v ^ 2 ≤ r ^ 4 * (h ^ 4 * w) * 1 * v ^ 3 := by
    have e1 : r ^ 3 ≤ r ^ 4 := pow_le_pow_right₀ hr (by norm_num)
    have e2 : t ^ 2 ≤ 1 := pow_le_one₀ ht.le ht1
    have e3 : v ^ 2 ≤ v ^ 3 := pow_le_pow_right₀ hv (by norm_num)
    gcongr
  have h3 : r ^ 4 * (h ^ 4 * w) * (w * t ^ 2) * v ^ 2 ≤ r ^ 4 * (h ^ 4 * w) * 1 * v ^ 3 := by
    have e2 : w * t ^ 2 ≤ 1 := mul_le_one₀ hw1 (by positivity) (pow_le_one₀ ht.le ht1)
    have e3 : v ^ 2 ≤ v ^ 3 := pow_le_pow_right₀ hv (by norm_num)
    gcongr
  have p0 : 0 < r ^ 4 * (h ^ 4 * w) * v ^ 3 := by positivity
  calc _ = 2 ^ 46 * (r ^ 3 * (h ^ 4 * h ^ 2) * t ^ 3 * v ^ 3) + 2 ^ 41 * (r ^ 3 * (h ^ 4 * w) * t ^ 2 * v ^ 2) + 2 ^ 46 * (r ^ 4 * (h ^ 4 * w) * (w * t ^ 2) * v ^ 2) := by ring
    _ ≤ 2 ^ 46 * (r ^ 4 * (h ^ 4 * w) * 1 * v ^ 3) + 2 ^ 41 * (r ^ 4 * (h ^ 4 * w) * 1 * v ^ 3) + 2 ^ 46 * (r ^ 4 * (h ^ 4 * w) * 1 * v ^ 3) := by gcongr
    _ ≤ _ := by linarith only [p0]

/-- The two parts of a term at a large domain against `h^{4+β'}`. -/
private theorem far_errors_le {a x h t w v l : ℝ} (ha : 1 ≤ a) (hx : 1 ≤ x) (hh : 0 < h) (ht : 0 < t) (ht1 : t ≤ 1) (hw : 0 < w) (hhw : h ≤ w) (hv : 1 ≤ v) (hl : 1 ≤ l) (hfar : 1 ≤ l * h * x) :
    2 + 2⁻¹ * (8 * (2 * (2 * x * a) * (2 ^ 16 * (h ^ 2 * t)) * v) ^ 2) ≤ 2 ^ 41 * l ^ 5 * (a ^ 4 * x ^ 5 * (h ^ 4 * w) * v ^ 3) := by
  have a0 : 0 < a := one_pos.trans_le ha
  have x0 : 0 < x := one_pos.trans_le hx
  have v0 : 0 < v := one_pos.trans_le hv
  have l0 : 0 < l := one_pos.trans_le hl
  have p0 : 0 < l ^ 5 * (a ^ 4 * x ^ 5 * (h ^ 4 * w) * v ^ 3) := by positivity
  have h1 : 1 ≤ l ^ 5 * (a ^ 4 * x ^ 5 * (h ^ 4 * w) * v ^ 3) := by
    have e1 : 1 ≤ (l * h * x) ^ 5 := one_le_pow₀ hfar
    have e2 : 1 ≤ a ^ 4 := one_le_pow₀ ha
    have e3 : 1 ≤ v ^ 3 := one_le_pow₀ hv
    calc 1 ≤ (l * h * x) ^ 5 := e1
      _ = l ^ 5 * (1 * x ^ 5 * (h ^ 4 * h) * 1) := by ring
      _ ≤ _ := by gcongr
  have h2 : a ^ 2 * x ^ 2 * (h ^ 4 * 1) * t ^ 2 * v ^ 2 ≤ l ^ 5 * (a ^ 4 * x ^ 5 * (h ^ 4 * w) * v ^ 3) := by
    have e1 : a ^ 2 ≤ a ^ 4 := pow_le_pow_right₀ ha (by norm_num)
    have e2 : v ^ 2 ≤ v ^ 3 := pow_le_pow_right₀ hv (by norm_num)
    have e3 : t ^ 2 ≤ 1 := pow_le_one₀ ht.le ht1
    have e4 : x ^ 3 ≤ x ^ 5 := pow_le_pow_right₀ hx (by norm_num)
    have e5 : l ≤ l ^ 5 := le_self_pow₀ hl (by norm_num)
    calc a ^ 2 * x ^ 2 * (h ^ 4 * 1) * t ^ 2 * v ^ 2 ≤ a ^ 4 * x ^ 2 * (h ^ 4 * (l * h * x)) * 1 * v ^ 3 := by gcongr
      _ = l * (a ^ 4 * x ^ 3 * (h ^ 4 * h) * v ^ 3) := by ring
      _ ≤ _ := by gcongr
  calc _ = 2 * 1 + 2 ^ 38 * (a ^ 2 * x ^ 2 * (h ^ 4 * 1) * t ^ 2 * v ^ 2) := by ring
    _ ≤ 2 * (l ^ 5 * (a ^ 4 * x ^ 5 * (h ^ 4 * w) * v ^ 3)) + 2 ^ 38 * (l ^ 5 * (a ^ 4 * x ^ 5 * (h ^ 4 * w) * v ^ 3)) := by gcongr
    _ ≤ _ := by linarith only [p0]

/-- The step to a neighbour. -/
private theorem dinf_corner_le {n : ℕ} [NeZero n] {x y : Site n} {μ ν : Fin 4} (hy : y ∈ plaqCorners x μ ν) : dinf y x ≤ 2 := by
  have hb1 : ∀ x (μ : Fin 4), dinf (x + unit n μ) x ≤ 1 := fun x μ ↦ by
    obtain ⟨ν, hν⟩ : ∃ ν : Fin 4, μ ≠ ν := ⟨μ + 1, by simp⟩
    exact dinf_le_one_of_mem_plaqCorners (x := x) hν (by simp [plaqCorners]) (mem_plaqCorners_self x μ ν)
  have f1 := hb1 x μ
  have f2 := hb1 x ν
  have f3 := hb1 (x + unit n μ) ν
  have f4 := dinf_triangle (x + unit n μ + unit n ν) (x + unit n μ) x
  have f5 : dinf x x = 0 := by simp [dinf, cd]
  simp only [plaqCorners, mem_insert, mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl <;> omega

/-- **The curvature of a smooth pair at the centre of its cube**: it lies in `𝔤^c`, and its size is that of the slope of the field. -/
theorem IsSmoothPairRep.smoothCurvature_centre [NeZero N] (hG : G.LieInput) {x₀ : Site S.size} {ρ : ℕ} {βd h t β' : ℝ} {q : PairOn N (siteBox x₀ ρ)} {u : Site S.size → G.carrier} {A : Form1 N S.size} {F : SecondEntryForms N S.size} (H : IsSmoothPairRep j βd h t β' q u A F)
    (hh : 0 < h) (hh1 : h ≤ 1) (ht : 0 < t) (ht1 : t ≤ 1) (hβ : 0 < β') (hβ1 : β' ≤ 1) (hsm : 2 ^ 12 * t ≤ 1) (hsz : 8 < S.size) (hρ : 3 ≤ ρ) (κ ν : Fin 4) :
    smoothCurvature S x₀ A κ ν ∈ G.lieC ∧ S.spacing j ^ 2 * ‖smoothCurvature S x₀ A κ ν‖ ≤ 2 ^ 16 * (h ^ 2 * t) := by
  have hht : h * t ≤ t := mul_le_of_le_one_left ht.le hh1
  have hn : AreSmoothNumbers 1 h t β' := ⟨hh, hh1, ht, ht1, hβ, hβ1, le_rfl, by linarith only [hht, hsm]⟩
  have hj : ((1 : ℕ) : ℝ) ≤ 1 * (S.L : ℝ) ^ j := by
    rw [Nat.cast_one, one_mul]
    exact one_le_pow₀ (by exact_mod_cast S.L_pos)
  have hA := H.isSmoothOnBall (x₀ := x₀) (D := 1) hh.le ht.le hβ.le hβ1 le_rfl hj fun x μ ν hx y hy ↦ by
    have e1 : dinf x x₀ ≤ 1 := (dinf_le_d1 _ _).trans ((d1_comm _ _).trans_le hx)
    have e2 := dinf_corner_le hy
    have e3 := dinf_triangle y x x₀
    rw [mem_siteBox]
    omega
  exact ⟨hA.smoothCurvature_mem hn le_rfl (by omega) hj hG κ ν, hA.norm_smoothCurvature_le hn le_rfl (by omega) hj κ ν⟩

namespace RegularFamily.IsRegular

variable [NeZero N] {π c : CubeGrid S.size} {E : RegularFamily N π c} {𝔘 : PairSets N π} {E₀ κ ρ₀ βd : ℝ} (hE : E.IsRegular G 𝔘 E₀ κ) (hG : G.LieInput) (hρ₀ : 0 < ρ₀)
  (hmem : ∀ X, ∀ {P : Form1 N S.size × Form1 N S.size}, IsNearSize G S (π.unionSites X) j βd ρ₀ P → nearPair (S.spacing 0 : ℂ) (π.unionSites X) P.1 P.2 ∈ 𝔘 X)
  {M : ℕ} (hM : 1 ≤ M) (hside : π.side = M * S.L ^ j) (h8 : 8 ≤ S.size) {b : π.Idx} {X : Finset π.Idx} (hX : X ∈ Cubes.domains π.num) (hb : b ∈ X) {z : c.Idx} (hz : z ∈ c.pointsIn (π.unionSites X))

omit [NeZero N] in
include hG hρ₀ hmem in
theorem trivial_mem_of_isNearSize (X : Finset π.Idx) : (PairOn.trivial : PairOn N (π.unionSites X)) ∈ 𝔘 X := by
  have h := (eventually_nearChart_mem (hG := hG) hρ₀ (hmem X)).self_of_nhds
  rwa [nearChart_zero] at h

omit [NeZero N] in
include hE hG hρ₀ hmem hX hz in
theorem nonneg_of_isNearSize : 0 ≤ E₀ :=
  (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 ((norm_nonneg _).trans (hE.norm_le _ hX _ hz _ (trivial_mem_of_isNearSize hG hρ₀ hmem X)))

include hE hρ₀ hmem hM hside h8 hX hb hz

omit [NeZero N] in
/-- **The second derivative of a term at the affine field about the centre of a cell**, for a domain in the cube of a quarter of the torus. -/
theorem norm_affineForm_le {K : Fin 4 → Fin 4 → Mat} (hK : ∀ κ' ν, K κ' ν ∈ G.lieC) {k : ℝ} (hk : 0 < k) (hKk : ∀ κ' ν, S.spacing j ^ 2 * ‖K κ' ν‖ ≤ k) (hbox : π.unionSites X ⊆ siteBox (π.centre b) (S.size / 4)) :
    ‖E.affineForm hG (S.spacing 0) (π.centre b) K X z‖ ≤ 8 * (E₀ * Real.exp (-κ * π.linSize X)) * (2 * (2 * (π.linSize X + 2) * M) * k / ρ₀) ^ 2 := by
  have d0 := π.linSize_nonneg X
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hp : (⌈π.linSize X⌉₊ : ℝ) < π.linSize X + 1 := Nat.ceil_lt_add_one d0
  have hr : 1 ≤ 2 * (π.linSize X + 2) * M := one_le_mul_of_one_le_of_one_le (by linarith only [d0]) hM'
  refine hE.norm_secondForm_le_of_isNearSize hX hz hρ₀ (hmem X) (mul_pos (mul_pos two_pos (one_pos.trans_le hr)) hk) (isNearSize_constCurvatureForm_of_box (R := S.size / 4) (R' := (⌈π.linSize X⌉₊ + 2) * π.side) hG hK hKk (fun x hx ↦ mem_siteBox.1 (hbox hx)) (by omega)
    (fun x hx ↦ mem_siteBox.1 (π.unionSites_subset_siteBox_centre (Cubes.mem_domains.1 hX) (Nat.le_ceil _) hb hx)) hr ?_ βd)
  rw [hside]
  push_cast
  calc ((⌈π.linSize X⌉₊ : ℝ) + 2) * (M * (S.L : ℝ) ^ j) ≤ (2 * (π.linSize X + 2)) * (M * (S.L : ℝ) ^ j) := mul_le_mul_of_nonneg_right (by linarith only [hp, d0]) (by positivity)
    _ = _ := by ring

variable [CompactSpace G.carrier] (hsimple : G.IsSimple) (hρ1 : ρ₀ ≤ 1) {m : ℕ} (hm : 2 ≤ m) (hsize : 32 * π.side * S.L ^ m ≤ S.size) {t β' : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hβ : 0 < β') (hββ : β' ≤ βd) (hβd : βd ≤ 1) (hsm : 2 ^ 16 * (M * t) ≤ ρ₀)
  {q : PairOn N (siteBox (π.centre b) ((S.L ^ (m - 1) / 8 + 2) * π.side))} {u : Site S.size → G.carrier} {A : Form1 N S.size} {F : SecondEntryForms N S.size} (H : IsSmoothPairRep j βd ((S.L : ℝ) ^ m)⁻¹ t β' q u A F)

include hsimple hρ1 hm hsize ht ht1 hβ hββ hβd hsm H

omit h8 in
/-- **The small domains**: the expansion of the term about the affine field. -/
theorem norm_near_sub_affineForm_le (hp : 4 * ⌈π.linSize X⌉₊ + 12 ≤ S.L ^ (m - 1) / 8) (hXQ : π.unionSites X ⊆ siteBox (π.centre b) ((S.L ^ (m - 1) / 8 + 2) * π.side)) (hq : (q.gauge fun x ↦ u x).interiorPart.restrict hXQ ∈ 𝔘 X) :
    ‖E X ((q.gauge fun x ↦ u x).interiorPart.restrict hXQ) z - E X .trivial z - 2⁻¹ * E.affineForm hG (S.spacing 0) (π.centre b) (smoothCurvature S (π.centre b) A) X z‖ ≤
      E₀ * Real.exp (-κ * π.linSize X) * (2 ^ 60 * ((M : ℝ) ^ 4 * (π.linSize X + 2) ^ 4 * ((S.L : ℝ) ^ m)⁻¹ ^ (4 + β')) / ρ₀ ^ 3) := by
  have d0 := π.linSize_nonneg X
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hL0 : 0 < S.L ^ m := pow_pos S.L_pos m
  have hL1 : (1 : ℝ) ≤ (S.L : ℝ) ^ m := by exact_mod_cast hL0
  have hs := π.side_pos
  have hLm : S.L ^ (m - 1) ≤ S.L ^ m := Nat.pow_le_pow_right S.L_pos (by omega)
  obtain ⟨p, hpe⟩ : ∃ p, p = ⌈π.linSize X⌉₊ := ⟨_, rfl⟩
  rw [← hpe] at hp
  have hpd : (p : ℝ) < π.linSize X + 1 := hpe ▸ Nat.ceil_lt_add_one d0
  obtain ⟨D₀, hD₀⟩ : ∃ D₀, D₀ = S.L ^ (m - 1) / 8 := ⟨_, rfl⟩
  have h8D : 8 * D₀ ≤ S.L ^ m := by omega
  rw [← hD₀] at hp
  have hk1 : 4 * ((p + 3) * π.side) ≤ D₀ * π.side := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have hk2 : 8 * (D₀ * π.side) ≤ S.L ^ m * π.side := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ h8D
  have hk3 : 32 * (S.L ^ m * π.side) ≤ S.size := (by ring : 32 * (S.L ^ m * π.side) = 32 * π.side * S.L ^ m).trans_le hsize
  have hk4 : (p + 3) * π.side = p * π.side + 3 * π.side := by ring
  have hk5 : (D₀ + 2) * π.side = D₀ * π.side + 2 * π.side := by ring
  have hk6 : (p + 2) * π.side ≤ (p + 3) * π.side := Nat.mul_le_mul_right _ (by omega)
  have hdiam : ∀ x ∈ π.unionSites X, dinf x (π.centre b) ≤ (p + 2) * π.side := fun x hx ↦ mem_siteBox.1 (π.unionSites_subset_siteBox_centre (Cubes.mem_domains.1 hX) (hpe ▸ Nat.le_ceil _) hb hx)
  have hh : 0 < ((S.L : ℝ) ^ m)⁻¹ := inv_pos.2 (one_pos.trans_le hL1)
  have hh1 : ((S.L : ℝ) ^ m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 4 * (p + 3) * M := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := hr ▸ one_le_mul_of_one_le_of_one_le (by linarith only [Nat.cast_nonneg (α := ℝ) p]) hM'
  have hrh : r * ((S.L : ℝ) ^ m)⁻¹ * t ≤ M * t := by
    have e1 : 4 * ((p : ℝ) + 3) ≤ (S.L : ℝ) ^ m := by exact_mod_cast (by omega : 4 * (p + 3) ≤ S.L ^ m)
    have e2 : 4 * ((p : ℝ) + 3) * ((S.L : ℝ) ^ m)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact div_le_one_of_le₀ e1 (zero_le_one.trans hL1)
    calc r * ((S.L : ℝ) ^ m)⁻¹ * t = 4 * ((p : ℝ) + 3) * ((S.L : ℝ) ^ m)⁻¹ * (M * t) := by rw [hr]; ring
      _ ≤ 1 * (M * t) := mul_le_mul_of_nonneg_right e2 (by positivity)
      _ = _ := one_mul _
  have hMt : 0 < (M : ℝ) * t := mul_pos (one_pos.trans_le hM') ht
  have hn : AreSmoothNumbers r ((S.L : ℝ) ^ m)⁻¹ t β' := ⟨hh, hh1, ht, ht1, hβ, hββ.trans hβd, hr1, by linarith only [hrh, hsm, hρ1, hMt]⟩
  have h1 := hE.norm_term_sub_affine_le hsimple hG hX hz hρ₀ (hmem X) (x₀ := π.centre b) (D := 4 * ((p + 3) * π.side)) H hn hββ hβd (by omega) (by omega)
    (by rw [hr, hside]; push_cast; exact le_of_eq (by ring))
    (fun x μ ν hx y hy ↦ by
      have e1 : dinf x (π.centre b) ≤ 4 * ((p + 3) * π.side) := (dinf_le_d1 _ _).trans ((d1_comm _ _).trans_le hx)
      have e2 := dinf_corner_le hy
      have e3 := dinf_triangle y x (π.centre b)
      rw [mem_siteBox, ← hD₀]
      have e4 : (4 * p + 14) * π.side ≤ (D₀ + 2) * π.side := Nat.mul_le_mul_right _ (by omega)
      have e5 : (4 * p + 14) * π.side = 4 * (p * π.side) + 14 * π.side := by ring
      omega)
    hXQ (fun x hx ↦ by
      have e1 := d1_le_four_dinf (π.centre b) x
      rw [dinf_comm] at e1
      have e2 := hdiam x hx
      omega) (by linarith only [hrh, hsm]) hq
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hE.nonneg_of_isNearSize hG hρ₀ hmem hX hz) (Real.exp_pos _).le))
  obtain ⟨h, hhe⟩ : ∃ h, h = ((S.L : ℝ) ^ m)⁻¹ := ⟨_, rfl⟩
  rw [← hhe] at hh hh1 ⊢
  have w0 : 0 < h ^ β' := Real.rpow_pos_of_pos hh _
  have hw : h ≤ h ^ β' := Real.self_le_rpow_of_le_one hh.le hh1 (hββ.trans hβd)
  have h2 := near_errors_le hr1 hh ht ht1 w0 (Real.rpow_le_one hh.le hh1 hβ.le) ((pow_le_of_le_one hh.le hh1 two_ne_zero).trans hw) ((one_le_inv₀ hρ₀).2 hρ1)
  have e1 : h ^ (2 + β') = h ^ 2 * h ^ β' := by rw [Real.rpow_add hh, Real.rpow_ofNat]
  have e2 : h ^ (4 + β') = h ^ 4 * h ^ β' := by rw [Real.rpow_add hh, Real.rpow_ofNat]
  have hr2 : r ≤ 8 * (M * (π.linSize X + 2)) := by
    rw [hr]
    calc 4 * ((p : ℝ) + 3) * M ≤ 8 * (π.linSize X + 2) * M := mul_le_mul_of_nonneg_right (by linarith only [hpd, d0]) (by positivity)
      _ = _ := by ring
  rw [e1, e2]
  calc _ = _ := by simp only [div_eq_mul_inv, inv_pow]
    _ ≤ _ := h2
    _ ≤ 2 ^ 48 * ((8 * (M * (π.linSize X + 2))) ^ 4 * (h ^ 4 * h ^ β') * ρ₀⁻¹ ^ 3) := by gcongr
    _ = _ := by rw [div_eq_mul_inv, inv_pow]; ring

/-- **The error of the term of a domain through the cell**: `T₁` is the difference of the term at the pair and at the trivial pair if `d(X) ≤ D_*`, `T₂` is the second derivative at the affine field if `X` lies in the cube of a quarter of the torus, and both are zero otherwise. -/
theorem norm_residual_le (hs2 : 2 ≤ π.side) {T₁ T₂ : ℂ}
    (h₁ : π.linSize X ≤ (S.L ^ (m - 1) / 8 : ℕ) → ∃ hXQ : π.unionSites X ⊆ siteBox (π.centre b) ((S.L ^ (m - 1) / 8 + 2) * π.side), (q.gauge fun x ↦ u x).interiorPart.restrict hXQ ∈ 𝔘 X ∧ T₁ = E X ((q.gauge fun x ↦ u x).interiorPart.restrict hXQ) z - E X .trivial z)
    (h₁' : ¬ π.linSize X ≤ (S.L ^ (m - 1) / 8 : ℕ) → T₁ = 0)
    (h₂ : π.unionSites X ⊆ siteBox (π.centre b) (S.size / 4) → T₂ = E.affineForm hG (S.spacing 0) (π.centre b) (smoothCurvature S (π.centre b) A) X z) (h₂' : ¬ π.unionSites X ⊆ siteBox (π.centre b) (S.size / 4) → T₂ = 0) :
    ‖T₁ - 2⁻¹ * T₂‖ ≤ E₀ * Real.exp (-κ * π.linSize X) * (2 ^ 60 * (64 * S.L) ^ 5 / ρ₀ ^ 3 * ((M : ℝ) ^ 4 * (π.linSize X + 2) ^ 5 * ((S.L : ℝ) ^ m)⁻¹ ^ (4 + β'))) := by
  have d0 := π.linSize_nonneg X
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hLr : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hL0 : 0 < S.L ^ m := pow_pos S.L_pos m
  have hL1 : (1 : ℝ) ≤ (S.L : ℝ) ^ m := by exact_mod_cast hL0
  have hs := π.side_pos
  have hh : 0 < ((S.L : ℝ) ^ m)⁻¹ := inv_pos.2 (one_pos.trans_le hL1)
  have hh1 : ((S.L : ℝ) ^ m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1
  have w0 : 0 < ((S.L : ℝ) ^ m)⁻¹ ^ β' := Real.rpow_pos_of_pos hh _
  have hw : ((S.L : ℝ) ^ m)⁻¹ ≤ ((S.L : ℝ) ^ m)⁻¹ ^ β' := Real.self_le_rpow_of_le_one hh.le hh1 (hββ.trans hβd)
  have hv : 1 ≤ ρ₀⁻¹ := (one_le_inv₀ hρ₀).2 hρ1
  have htriv := trivial_mem_of_isNearSize hG hρ₀ hmem
  have hE₀ : 0 ≤ E₀ := hE.nonneg_of_isNearSize hG hρ₀ hmem hX hz
  have he0 : 0 ≤ E₀ * Real.exp (-κ * π.linSize X) := mul_nonneg hE₀ (Real.exp_pos _).le
  have hLm : S.L ^ m = S.L * S.L ^ (m - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hLm' : S.L ^ (m - 1) ≤ S.L ^ m := Nat.pow_le_pow_right S.L_pos (by omega)
  have e4 : ((S.L : ℝ) ^ m)⁻¹ ^ (4 + β') = ((S.L : ℝ) ^ m)⁻¹ ^ 4 * ((S.L : ℝ) ^ m)⁻¹ ^ β' := by rw [Real.rpow_add hh, Real.rpow_ofNat]
  by_cases hp : 4 * ⌈π.linSize X⌉₊ + 12 ≤ S.L ^ (m - 1) / 8
  · -- a small domain
    have hle : π.linSize X ≤ (S.L ^ (m - 1) / 8 : ℕ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈π.linSize X⌉₊ ≤ S.L ^ (m - 1) / 8))
    obtain ⟨hXQ, hq, hT₁⟩ := h₁ hle
    have hbox : π.unionSites X ⊆ siteBox (π.centre b) (S.size / 4) := hXQ.trans fun x hx ↦ by
      rw [mem_siteBox] at hx ⊢
      have f1 : (S.L ^ (m - 1) / 8 + 2) * π.side ≤ S.L ^ m * π.side := Nat.mul_le_mul_right _ (by omega)
      have f2 : 32 * (S.L ^ m * π.side) ≤ S.size := (by ring : 32 * (S.L ^ m * π.side) = 32 * π.side * S.L ^ m).trans_le hsize
      omega
    rw [hT₁, h₂ hbox]
    refine (hE.norm_near_sub_affineForm_le hG hρ₀ hmem hM hside hX hb hz hsimple hρ1 hm hsize ht ht1 hβ hββ hβd hsm H hp hXQ hq).trans (mul_le_mul_of_nonneg_left ?_ he0)
    have f1 : (1 : ℝ) ≤ (64 * S.L) ^ 5 := one_le_pow₀ (by linarith only [hLr])
    have f2 : (π.linSize X + 2) ^ 4 ≤ (π.linSize X + 2) ^ 5 := pow_le_pow_right₀ (by linarith only [d0]) (by norm_num)
    have f3 : 0 < ((S.L : ℝ) ^ m)⁻¹ ^ (4 + β') := Real.rpow_pos_of_pos hh _
    calc _ = 2 ^ 60 * 1 / ρ₀ ^ 3 * ((M : ℝ) ^ 4 * (π.linSize X + 2) ^ 4 * ((S.L : ℝ) ^ m)⁻¹ ^ (4 + β')) := by ring
      _ ≤ _ := by gcongr
  · -- a large domain
    have hfar : 1 ≤ 64 * S.L * ((S.L : ℝ) ^ m)⁻¹ * (π.linSize X + 2) := by
      have f1 : (⌈π.linSize X⌉₊ : ℝ) < π.linSize X + 1 := Nat.ceil_lt_add_one d0
      have f2 : (S.L : ℝ) ^ (m - 1) ≤ 32 * (⌈π.linSize X⌉₊ + 3) := by exact_mod_cast (by omega : S.L ^ (m - 1) ≤ 32 * (⌈π.linSize X⌉₊ + 3))
      have f3 : (S.L : ℝ) ^ m = S.L * (S.L : ℝ) ^ (m - 1) := by exact_mod_cast hLm
      rw [show 64 * (S.L : ℝ) * ((S.L : ℝ) ^ m)⁻¹ * (π.linSize X + 2) = 64 * S.L * (π.linSize X + 2) / (S.L : ℝ) ^ m by rw [div_eq_mul_inv]; ring, le_div_iff₀ (one_pos.trans_le hL1), one_mul, f3]
      calc (S.L : ℝ) * (S.L : ℝ) ^ (m - 1) ≤ S.L * (64 * (π.linSize X + 2)) := mul_le_mul_of_nonneg_left (by linarith only [f1, f2, d0]) (by linarith only [hLr])
        _ = _ := by ring
    have hT₁ : ‖T₁‖ ≤ 2 * (E₀ * Real.exp (-κ * π.linSize X)) := by
      by_cases hd : π.linSize X ≤ (S.L ^ (m - 1) / 8 : ℕ)
      · obtain ⟨hXQ, hq, hT⟩ := h₁ hd
        rw [hT]
        exact (norm_sub_le _ _).trans ((add_le_add (hE.norm_le _ hX _ hz _ hq) (hE.norm_le _ hX _ hz _ (htriv X))).trans_eq (two_mul _).symm)
      · rw [h₁' hd, norm_zero]
        positivity
    have hT₂ : ‖T₂‖ ≤ 8 * (E₀ * Real.exp (-κ * π.linSize X)) * (2 * (2 * (π.linSize X + 2) * M) * (2 ^ 16 * (((S.L : ℝ) ^ m)⁻¹ ^ 2 * t)) / ρ₀) ^ 2 := by
      by_cases hd : π.unionSites X ⊆ siteBox (π.centre b) (S.size / 4)
      · rw [h₂ hd]
        have hMt : t ≤ M * t := le_mul_of_one_le_left ht.le hM'
        have hsz : 32 ≤ S.size := by
          have f1 : 1 ≤ π.side * S.L ^ m := Nat.mul_pos hs hL0
          rw [mul_assoc] at hsize
          omega
        have hK := H.smoothCurvature_centre hG hh hh1 ht ht1 hβ (hββ.trans hβd) (by linarith only [hMt, hsm, hρ1, ht]) (by omega) (le_trans (by omega) (Nat.mul_le_mul (Nat.le_add_left 2 _) hs2))
        exact hE.norm_affineForm_le hG hρ₀ hmem hM hside h8 hX hb hz (fun κ' ν ↦ (hK κ' ν).1) (by positivity) (fun κ' ν ↦ (hK κ' ν).2) hd
      · rw [h₂' hd, norm_zero]
        positivity
    have h3 := far_errors_le hM' (by linarith only [d0] : 1 ≤ π.linSize X + 2) hh ht ht1 w0 hw hv (by linarith only [hLr] : 1 ≤ 64 * (S.L : ℝ)) hfar
    have hc : 0 ≤ (64 * (S.L : ℝ)) ^ 5 * ((M : ℝ) ^ 4 * (π.linSize X + 2) ^ 5 * (((S.L : ℝ) ^ m)⁻¹ ^ 4 * ((S.L : ℝ) ^ m)⁻¹ ^ β') * ρ₀⁻¹ ^ 3) := by positivity
    calc ‖T₁ - 2⁻¹ * T₂‖ ≤ ‖T₁‖ + 2⁻¹ * ‖T₂‖ := (norm_sub_le _ _).trans_eq (by rw [norm_mul, norm_inv, Complex.norm_ofNat])
      _ ≤ 2 * (E₀ * Real.exp (-κ * π.linSize X)) + 2⁻¹ * (8 * (E₀ * Real.exp (-κ * π.linSize X)) * (2 * (2 * (π.linSize X + 2) * M) * (2 ^ 16 * (((S.L : ℝ) ^ m)⁻¹ ^ 2 * t)) / ρ₀) ^ 2) := add_le_add hT₁ (mul_le_mul_of_nonneg_left hT₂ (by norm_num))
      _ = E₀ * Real.exp (-κ * π.linSize X) * (2 + 2⁻¹ * (8 * (2 * (2 * (π.linSize X + 2) * M) * (2 ^ 16 * (((S.L : ℝ) ^ m)⁻¹ ^ 2 * t)) * ρ₀⁻¹) ^ 2)) := by rw [div_eq_mul_inv]; ring
      _ ≤ E₀ * Real.exp (-κ * π.linSize X) * (2 ^ 60 * ((64 * (S.L : ℝ)) ^ 5 * ((M : ℝ) ^ 4 * (π.linSize X + 2) ^ 5 * (((S.L : ℝ) ^ m)⁻¹ ^ 4 * ((S.L : ℝ) ^ m)⁻¹ ^ β') * ρ₀⁻¹ ^ 3))) := mul_le_mul_of_nonneg_left (h3.trans (by linarith only [hc])) he0
      _ = _ := by rw [e4, inv_pow ρ₀, div_eq_mul_inv]; ring

end RegularFamily.IsRegular

end CoreLean.WilsonLoop

end
