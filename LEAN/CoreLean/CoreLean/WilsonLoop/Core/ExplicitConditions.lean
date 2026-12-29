module

public import CoreLean.WilsonLoop.Core.MoveExcess
public import CoreLean.WilsonLoop.Core.LayerPairSpace
public import CoreLean.NearDataGeom

/-!
# The explicit conditions for a pair on several layers

`def:evaluation-pairs` (Core, `BALABAN_CORE.tex`), the explicit conditions (E1), (E3), (E4), and the arithmetic of the layer factors in the
proof of `prop:membership-step`. The condition (E2) concerns the gauge field alone and is not part of the structure.

* `layerFactorPlus` (`eq:layer-factor-plus`): `c⁺_{j,i} = θc_{j,i} + ϰ2^{-(j-i)}`, `ϰ = min{½βθ, (1-θ)(1-β)}`.
* `InLayer`: `x` lies in the layer `i` of a sequence read up to the index `j`.
* `ExplicitConditions`: (E1), (E3), (E4) with the factors `d_i`, the forms of the second entry being data.
* `RadiusGrowth`: `ρ_g ≤ ¾·2^{g-i}ρ_i` for `i < g`, which follows from `ρ_g ≤ (1 + β₀)(g - i)^{1/2}ρ_i`, `(1 + β₀)² ≤ 2`.
* `layer_sum_le`: `c⁺_{n+1,i} + ¼θβ2^{-(n-i)} ≤ θc_{j,i}` and `1/16 + ¼θβ2^{-(n-i)} ≤ θc_{j,i}` for `i ≤ j ≤ n`.
* `not_pairBox_ball`: a ball of the radius `3a_i` contains no box of cubes of `π_i`.
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette RetainedSmallField

/-! ### The factors -/

/-- `c⁺_{j,i}` (`eq:layer-factor-plus`). -/
def layerFactorPlus (θ β : ℝ) (j i : ℕ) : ℝ := θ * layerFactor β j i + min (β * θ / 2) ((1 - θ) * (1 - β)) * 2⁻¹ ^ (j - i)

theorem layerFactorPlus_le_one {θ β : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (j i : ℕ) :
    layerFactorPlus θ β j i ≤ 1 := by
  have h1 := mul_le_mul_of_nonneg_left (layerFactor_le_one hβ0 j i) hθ0
  have hp : (2⁻¹ : ℝ) ^ (j - i) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : min (β * θ / 2) ((1 - θ) * (1 - β)) * 2⁻¹ ^ (j - i) ≤ (1 - θ) * (1 - β) :=
    (mul_le_of_le_one_right (le_min (by positivity) (mul_nonneg (by linarith only [hθ1]) (by linarith only [hβ1]))) hp).trans
      (min_le_right _ _)
  have h3 := mul_nonneg (sub_nonneg.2 hθ1) hβ0
  unfold layerFactorPlus
  linarith only [h1, h2, h3]

theorem layerFactorPlus_nonneg {θ β : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (j i : ℕ) :
    0 ≤ layerFactorPlus θ β j i :=
  add_nonneg (mul_nonneg hθ0 (layerFactor_nonneg hβ1 j i)) (mul_nonneg (le_min (by positivity)
    (mul_nonneg (by linarith only [hθ1]) (by linarith only [hβ1]))) (by positivity))

/-- **The sum in the proof of `prop:membership-step`.** -/
theorem layer_sum_le {θ β : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ ≤ 1) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 4) {i j n : ℕ} (hij : i ≤ j) (hjn : j ≤ n) :
    layerFactorPlus θ β (n + 1) i + θ * β / 4 * 2⁻¹ ^ (n - i) ≤ θ * layerFactor β j i ∧
      1 / 16 + θ * β / 4 * 2⁻¹ ^ (n - i) ≤ θ * layerFactor β j i := by
  have hθβ : 0 ≤ θ * β := mul_nonneg (by linarith only [hθ]) hβ0
  have e : (2⁻¹ : ℝ) ^ (n + 1 - i) = 2⁻¹ ^ (n - i) / 2 := by
    rw [show n + 1 - i = (n - i) + 1 by omega, pow_succ]; ring
  have hp0 : (0 : ℝ) ≤ 2⁻¹ ^ (n - i) := by positivity
  have hp1 : (2⁻¹ : ℝ) ^ (n - i) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hq0 : (0 : ℝ) ≤ 2⁻¹ ^ (j - i) := by positivity
  have hpq : (2⁻¹ : ℝ) ^ (n - i) ≤ 2⁻¹ ^ (j - i) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h1 := mul_le_mul_of_nonneg_left hpq hθβ
  constructor
  · have h2 : min (β * θ / 2) ((1 - θ) * (1 - β)) * (2⁻¹ ^ (n - i) / 2) ≤ β * θ / 2 * (2⁻¹ ^ (n - i) / 2) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    unfold layerFactorPlus layerFactor
    rw [e]
    linarith only [h1, h2, mul_nonneg hθβ hp0]
  · have h2 := mul_le_mul_of_nonneg_left hp1 hθβ
    have h3 := mul_le_mul_of_nonneg_left hβ (by linarith only [hθ] : 0 ≤ θ)
    unfold layerFactor
    linarith only [h2, h3, hθ, mul_nonneg hθβ hq0]

/-- The growth of the radii (`lem:factor-field`(i)), in the form in which it is used. -/
def RadiusGrowth (ρ : ℕ → ℝ) : Prop := ∀ i g : ℕ, i < g → ρ g ≤ 3 / 4 * 2 ^ (g - i) * ρ i

/-- The square-root bound of Core `lem:factor-field`(i) implies the geometric bound
between these two scales, independently of the radii at any other scales. -/
theorem radius_le_of_sqrt {ρ : ℕ → ℝ} {i g : ℕ} (hρ : 0 ≤ ρ i) {β₀ : ℝ}
    (hβ₀ : (1 + β₀) ^ 2 ≤ 2) (hig : i < g)
    (h : ρ g ≤ (1 + β₀) * Real.sqrt ((g - i : ℕ) : ℝ) * ρ i) :
    ρ g ≤ 3 / 4 * 2 ^ (g - i) * ρ i := by
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hρ)
  obtain ⟨s, hs⟩ : ∃ s, g - i = s + 1 := ⟨g - i - 1, by omega⟩
  rw [hs]
  have h1 : (((s + 1 : ℕ)) : ℝ) ≤ 2 ^ s := by exact_mod_cast Nat.lt_two_pow_self (n := s)
  have h2 : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
  have h3 : Real.sqrt ((s + 1 : ℕ) : ℝ) ≤ 2 ^ s := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, h1.trans ?_⟩
    rw [sq]; exact le_mul_of_one_le_right (by positivity) h2
  have h4 : 1 + β₀ ≤ 3 / 2 :=
    (abs_le_of_sq_le_sq' (by linarith only [hβ₀] : (1 + β₀) ^ 2 ≤ (3 / 2) ^ 2) (by norm_num)).2
  calc (1 + β₀) * Real.sqrt ((s + 1 : ℕ) : ℝ) ≤ 3 / 2 * Real.sqrt ((s + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg _)
    _ ≤ 3 / 2 * 2 ^ s := mul_le_mul_of_nonneg_left h3 (by norm_num)
    _ = 3 / 4 * 2 ^ (s + 1) := by rw [pow_succ]; ring

/-- The growth bound of Core `lem:factor-field`(i) implies `RadiusGrowth`. -/
theorem radiusGrowth_of_sqrt {ρ : ℕ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) {β₀ : ℝ} (hβ₀ : (1 + β₀) ^ 2 ≤ 2)
    (h : ∀ i g : ℕ, i < g → ρ g ≤ (1 + β₀) * Real.sqrt ((g - i : ℕ) : ℝ) * ρ i) :
    RadiusGrowth ρ :=
  fun i g hig ↦ radius_le_of_sqrt (hρ i) hβ₀ hig (h i g hig)

/-! ### The conditions -/

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section Defs

variable (S : SeqDom)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)

/-- The site `x` lies in the layer `i` of the sequence `Ω`, read up to the index `j`. -/
structure InLayer (Ω : ℕ → Set Torus) (j i : ℕ) (x : Fine) : Prop where
  le : i ≤ j
  mem : S.ef x ∈ Ω i
  notMem : i < j → S.ef x ∉ Ω (i + 1)

variable {S} in
/-- Every site lies in a layer; its index is at least that of every domain which contains the site. -/
theorem exists_inLayer {Ω : ℕ → Set Torus} (h0 : Ω 0 = Set.univ) (j : ℕ) (x : Fine) :
    ∃ m, InLayer S Ω j m x ∧ ∀ i ≤ j, S.ef x ∈ Ω i → i ≤ m := by
  classical
  refine ⟨Nat.findGreatest (fun i => S.ef x ∈ Ω i) j, ⟨Nat.findGreatest_le _, ?_, fun h h1 => ?_⟩, fun i hi h =>
    Nat.le_findGreatest hi h⟩
  · exact Nat.findGreatest_spec (P := fun i => S.ef x ∈ Ω i) (Nat.zero_le j) (by rw [h0]; trivial)
  · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) h h1

variable [NeZero N]

/-- **The explicit conditions (E1), (E3), (E4)** for scale `j` on the set `X` with the factors `d_i`, for the pair `(𝐔, 𝐉)` with the gauge
field `U`, the form `A'`, and the forms `K`, `ψ`, `p` of the second entry (Core, `def:evaluation-pairs`). -/
structure ExplicitConditions (G : GaugeGroup N) (βd : ℝ) (Ω : ℕ → Set Torus) (j : ℕ) (X : Set Torus) (d ρ₀ ρ₁ : ℕ → ℝ) (CJ : ℝ)
    (Ub : Cfg) (J : Forms) (U : Cfg) (A' : Forms) (K : Form2 N (SequenceAverages.N0 S)) (ψ : Form0 N (SequenceAverages.N0 S))
    (p : Forms) : Prop where
  rep : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → Ub μ x = expU ((Complex.I * aC S) • A' μ x) * U μ x
  real_mem : ∀ μ x, U μ x ∈ G.carrier
  pair_mem : ∀ μ x, Ub μ x ∈ G.complexified
  form_mem : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → A' μ x ∈ G.lieC
  plaq_real : ∀ i x, InLayer S Ω j i x → ∀ μ ν, μ ≠ ν → PlaqIn (fineSet S X) μ ν x →
    hs ((plaq U μ ν x : Mat) - 1) ≤ d i * ρ₀ i * (a0 S / sp S.L S.k i) ^ 2
  plaq_pair : ∀ i x, InLayer S Ω j i x → ∀ μ ν, μ ≠ ν → PlaqIn (fineSet S X) μ ν x →
    hs ((plaq Ub μ ν x : Mat) - 1) ≤ d i * ρ₀ i * (a0 S / sp S.L S.k i) ^ 2
  form_sup : ∀ i x, InLayer S Ω j i x → ∀ μ, x ∈ bondsOf (fineSet S X) μ → sp S.L S.k i * ‖A' μ x‖ ≤ d i * ρ₁ i
  form_grad : ∀ i x, InLayer S Ω j i x → ∀ μ ν, PlaqIn (fineSet S X) μ ν x →
    sp S.L S.k i ^ 2 * ‖Transports.gradU (aC S) U A' (μ, ν) x‖ ≤ d i * ρ₁ i
  K_mem : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x → K μ ν x ∈ G.lieC
  ψ_mem : ∀ x ∈ fineSet S X, ψ x ∈ G.lieC
  p_mem : ∀ μ x, IsInteriorBond S (fineSet S X) μ x → p μ x ∈ G.lieC
  K_skew : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x → K ν μ x = -K μ ν x
  second : ∀ μ x, IsInteriorBond S (fineSet S X) μ x → J μ x = Ds2 (aC S) U K μ x + D0 (aC S) U ψ μ x + p μ x
  K_sup : ∀ i x, InLayer S Ω j i x → ∀ μ ν, μ ≠ ν → PlaqIn (fineSet S X) μ ν x →
    sp S.L S.k i ^ 2 * ‖K μ ν x‖ ≤ d i * (ρ₀ i / CJ)
  K_holder : ∀ i x, InLayer S Ω j i x → ∀ μ ν x' γ, μ ≠ ν →
    pairBox S (squareOffsets μ ν) (squareOffsets_nonempty μ ν) x x' ⊆ X → x ≠ x' → Blocks.d1 x x' ≤ S.L ^ i →
      Transports.IsShortest x x' γ → sp S.L S.k i ^ 2 *
        (((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ i) ^ (-βd) * ‖Ad (U.hol γ) (K μ ν x') - K μ ν x‖) ≤ d i * (ρ₀ i / CJ)
  ψ_sup : ∀ i x, InLayer S Ω j i x → x ∈ fineSet S X → sp S.L S.k i ^ 2 * ‖ψ x‖ ≤ d i * (ρ₀ i / CJ)
  ψ_holder : ∀ i x, InLayer S Ω j i x → ∀ x' γ, pairBox S siteOffsets siteOffsets_nonempty x x' ⊆ X → x ≠ x' →
    Blocks.d1 x x' ≤ S.L ^ i → Transports.IsShortest x x' γ → sp S.L S.k i ^ 2 *
      (((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ i) ^ (-βd) * ‖Ad (U.hol γ) (ψ x') - ψ x‖) ≤ d i * (ρ₀ i / CJ)
  p_sup : ∀ i x, InLayer S Ω j i x → ∀ μ, IsInteriorBond S (fineSet S X) μ x → sp S.L S.k i ^ 3 * ‖p μ x‖ ≤ d i * (ρ₀ i / CJ)

end Defs

/-! ### The geometry of a ball -/

/-- **A ball of the radius `3a_i` contains no box of cubes of `π_i`**, whose sides are at least `Ma_i`. -/
theorem not_pairBox_ball (S : SeqDom) (hL : 28 ≤ S.L) (hM : 1 ≤ S.mM) {i : ℕ} (hik : i ≤ S.k) {X : Set (Tor (ellT S.L S.mT))}
    {c : Tor (ellT S.L S.mT)} (hX : ∀ z ∈ X, dist z c ≤ 3 * sp S.L S.k i) (B : CoverGridBox) : ¬ PairBox S X i B := fun hB => by
  have hL' : (28 : ℝ) ≤ S.L := by exact_mod_cast hL
  have hsi := Lattices.sp_pos (k := S.k) S.Lpos i
  have ha := a0_pos S
  have hsp1 : sp S.L S.k i ≤ 1 := by
    have h1 : (S.L : ℝ) ^ i ≤ (S.L : ℝ) ^ S.k := pow_le_pow_right₀ (by linarith only [hL']) hik
    have h2 : (0 : ℝ) < (S.L : ℝ) ^ S.k := by positivity
    simp only [sp, eta]
    rw [← div_eq_mul_inv, div_le_one h2]
    exact h1
  have hwid : ((boxWidth S i : ℕ) : ℝ) * a0 S = (S.L : ℝ) ^ S.mM * sp S.L S.k i := by
    simp only [boxWidth, sp, a0]; push_cast; ring
  have hwid7 : 7 * sp S.L S.k i ≤ a0 S * (boxWidth S i : ℕ) := by
    have h1 : (28 : ℝ) ≤ (S.L : ℝ) ^ S.mM := hL'.trans (le_self_pow₀ (by linarith only [hL']) (by omega))
    rw [mul_comm (a0 S), hwid]
    exact mul_le_mul_of_nonneg_right (by linarith only [h1]) hsi.le
  -- two points of the box at the distance `7a_i`
  let lo : Fin 4 → ℝ := fun μ => a0 S * ((boxWidth S i : ℕ) * (B.firstCell μ : ℝ) - (boxWidth S i : ℕ) / 2 - (0 : ℕ))
  let z : Fin 4 → ℝ := fun μ => lo μ + 7 * sp S.L S.k i
  have hcells : ∀ μ, (1 : ℝ) ≤ B.cells μ := fun μ => by exact_mod_cast B.cells_pos μ
  have hhi : ∀ μ, z μ ≤ a0 S * ((boxWidth S i : ℕ) * ((B.firstCell μ : ℝ) + B.cells μ - 1) + (boxWidth S i : ℕ) / 2 + (0 : ℕ)) :=
    fun μ => by
    have h1 := mul_le_mul_of_nonneg_left (hcells μ) (by positivity : 0 ≤ a0 S * (boxWidth S i : ℕ))
    simp only [z, lo]
    push_cast
    have e : a0 S * ((boxWidth S i : ℕ) * ((B.firstCell μ : ℝ) + B.cells μ - 1) + (boxWidth S i : ℕ) / 2 + 0) =
        a0 S * ((boxWidth S i : ℕ) * (B.firstCell μ : ℝ) - (boxWidth S i : ℕ) / 2 - 0) +
          a0 S * (boxWidth S i : ℕ) * B.cells μ := by ring
    rw [e]
    linarith only [h1, hwid7]
  have hlz : ∀ μ, lo μ ≤ z μ := fun μ => le_add_of_nonneg_right (mul_nonneg (by norm_num) hsi.le)
  have h1 := hB.2 lo fun μ => ⟨le_rfl, (hlz μ).trans (hhi μ)⟩
  have h2 := hB.2 z fun μ => ⟨hlz μ, hhi μ⟩
  have h3 : dist (minimalOrbitCoverProjection S z) (minimalOrbitCoverProjection S lo) ≤ 6 * sp S.L S.k i := by
    have := dist_triangle_right (minimalOrbitCoverProjection S z) (minimalOrbitCoverProjection S lo) c
    linarith only [this, hX _ h1, hX _ h2]
  have h4 := (dist_le_pi_dist (minimalOrbitCoverProjection S z) (minimalOrbitCoverProjection S lo) 0).trans h3
  have h5 : dist (minimalOrbitCoverProjection S z 0) (minimalOrbitCoverProjection S lo 0) = 7 * sp S.L S.k i := by
    show dist ((z 0 : ℝ) : AddCircle (ellT S.L S.mT)) ((lo 0 : ℝ) : AddCircle (ellT S.L S.mT)) = _
    rw [dist_eq_norm, ← AddCircle.coe_sub, show z 0 - lo 0 = 7 * sp S.L S.k i by simp only [z]; ring]
    have hell : (28 : ℝ) ≤ ellT S.L S.mT := by
      have : (S.L : ℝ) ≤ (S.L : ℝ) ^ S.mT := le_self_pow₀ (by linarith only [hL']) (by have := S.one_le_mT; omega)
      unfold ellT; linarith only [hL', this]
    rw [(AddCircle.norm_coe_eq_abs_iff (ellT S.L S.mT) (by linarith only [hell])).2, abs_of_nonneg (by positivity)]
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by linarith only [hell])]
    linarith only [hell, hsp1]
  rw [h5] at h4
  linarith only [h4, hsi]

end CoreLean.WilsonLoop

end
