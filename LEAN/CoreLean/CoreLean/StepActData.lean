module

public import CoreLean.DomainSum
public import CoreLean.ClusterGrid
public import CoreLean.LAIII12
public import CoreLean.StepActForm

@[expose] public section

/-! # The data of a fluctuation integral at a step (`def:fluctuation-data`) and the terms of the activities

BALABAN_CORE.tex, `def:fluctuation-data` and `def:fluctuation-activities`(i), (ii), for the bonds `Sb` of a region `Λ`, a union
of cubes of `π_{n+1}`. A union of cubes of `π_n` is the finite set of the indices of its cubes.
* `Fd`, `Bd`: the functions on the bonds of `T^{(n)}`, the bonds; `cut R A`: `A` on the bonds `R`, zero elsewhere;
  `SmallFd R t`: the real functions on `R` with `‖A(b)‖ < t`;
* `FluctData`: the cut-offs, the potentials with `eq:data-potential-bounds`, the marked factors. The marked factors have their
  values in a commutative normed algebra `𝔸`; for factors with values in spaces `E_G` this is the algebra
  `⊗_G(ℂ ⊕ E_G)` with `E_G² = 0` and the projective norm, in which the product of factors is their tensor product;
* `mayer`: `𝖬_𝐃`, `mayer_eq` is `eq:mayer-term`; `Y0`, `Z0`: the sets of `def:fluctuation-activities`(i), (ii);
* `actTerm`: the term of `(𝐃, P)` in `eq:mayer-resummed` with a factor `𝔠` in the place of the cut-offs;
* `actTerm_le`: the step D of the proof of `lem:activity-term`. -/

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss
  ConjAlgebra

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The positive bonds of `T^{(n)}`. -/
abbrev Bd (S : SeqDom) (n : ℕ) : Type := Fin 4 × Site (nn (hS S) S.mT S.k n)

/-- The functions on the positive bonds of `T^{(n)}`. -/
abbrev Fd (N : ℕ) (S : SeqDom) (n : ℕ) : Type := Form1 N (nn (hS S) S.mT S.k n)

/-- The function `A` on the bonds of `R`, zero elsewhere. -/
def cut {S : SeqDom} {n : ℕ} (R : Set (Bd S n)) (A : Fd N S n) : Fd N S n := fun μ y => if (μ, y) ∈ R then A μ y else 0

/-- The real functions on the bonds of `R` with `‖A(b)‖ < t`, extended by zero. -/
def SmallFd (G : GaugeGroup N) {S : SeqDom} {n : ℕ} (R : Set (Bd S n)) (t : ℝ) : Set (Fd N S n) :=
  {A | (∀ μ y, A μ y ∈ G.lie) ∧ (∀ μ y, (μ, y) ∉ R → A μ y = 0) ∧ ∀ μ y, ‖A μ y‖ < t}

/-- The union of cubes `Y` of `π_n` is a domain of `𝐃_n` which meets `Λ`. -/
def Meets {S : SeqDom} {n : ℕ} (Λ : Finset (scaleGrid S (n + 1)).Idx) (Y : Finset (scaleGrid S n).Idx) : Prop :=
  (scaleGrid S n).Conn Y ∧ (gset S n Y ∩ gset S (n + 1) Λ).Nonempty

/-- `d_n(Y)`. -/
abbrev dn {S : SeqDom} {n : ℕ} (Y : Finset (scaleGrid S n).Idx) : ℝ := (scaleGrid S n).d Y ∅

/-- `|A|² = Σ_btr A(b)^*A(b)`. -/
def nrm2 {S : SeqDom} {n : ℕ} (A : Fd N S n) : ℝ := ∑ b : Bd S n, hs2 (A b.1 b.2)

/-- **The data of a fluctuation integral** (`def:fluctuation-data`) on the bonds `Sb` of `Λ`, with the constants
`(κ, E₀, ε_V)`, the threshold `t`, and the parameters in `𝓛`; `Gm` is the set of the marked factors. -/
structure FluctData (G : GaugeGroup N) (S : SeqDom) (n : ℕ) (Λ : Finset (scaleGrid S (n + 1)).Idx) (Sb : Set (Bd S n))
    {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] (𝓛 : Set Pr) (𝔸 : Type*) [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸]
    (Gm : Type*) (κ E₀ εV t : ℝ) where
  /-- (i) The cut-offs. -/
  χ : Bd S n → Mat → ℝ
  χ_meas : ∀ b, Measurable (χ b)
  χ_nonneg : ∀ b X, 0 ≤ χ b X
  χ_le : ∀ b X, χ b X ≤ 1
  χ_one : ∀ b, ∀ X ∈ G.lie, ‖X‖ < 1 / 2 * t → χ b X = 1
  χ_zero : ∀ b, ∀ X ∈ G.lie, t ≤ ‖X‖ → χ b X = 0
  /-- (ii) The potentials. -/
  V : Finset (scaleGrid S n).Idx → Pr → Fd N S n → ℂ
  V_meas : ∀ Y, Meets Λ Y → ∀ l ∈ 𝓛, Measurable ((SmallFd G (S₀ S n Sb Y) t).indicator (V Y l))
  V_holo : ∀ Y, Meets Λ Y → ∀ A ∈ SmallFd G (S₀ S n Sb Y) t, AnalyticOnNhd ℂ (fun l => V Y l A) 𝓛
  V_bd : ∀ Y, Meets Λ Y → ∀ l ∈ 𝓛, ∀ A ∈ SmallFd G (S₀ S n Sb Y) t,
    ∃ (Qf : Bd S n → Bd S n → Mat →L[ℂ] Mat →L[ℂ] ℂ) (V'' : ℂ),
      V Y l A = 1 / 2 * ∑ b, ∑ b', Qf b b' (A b.1 b.2) (A b'.1 b'.2) + V'' ∧
      (∀ b b', ‖Qf b b'‖ ≤ εV * Real.exp (-2 * κ * (dn Y + Y.card))) ∧
      ‖V''‖ ≤ E₀ * εV * Real.exp (-(4 / 5) * κ * dn Y)
  /-- (iii) The marked factors. -/
  D : Gm → Finset (scaleGrid S n).Idx
  D_ne : ∀ g, (D g).Nonempty
  D_sub : ∀ g, gset S n (D g) ⊆ gset S (n + 1) Λ
  X : Gm → Pr → Fd N S n → 𝔸
  X_meas : ∀ g, ∀ l ∈ 𝓛, StronglyMeasurable ((SmallFd G (S₀ S n Sb (D g)) t).indicator (X g l))
  X_holo : ∀ g, ∀ A ∈ SmallFd G (S₀ S n Sb (D g)) t, AnalyticOnNhd ℂ (fun l => X g l A) 𝓛
  /-- a bound of `‖𝒳_G‖` -/
  Xs : Gm → ℝ
  X_bd : ∀ g, ∀ l ∈ 𝓛, ∀ A ∈ SmallFd G (S₀ S n Sb (D g)) t, ‖X g l A‖ ≤ Xs g

/-! ### Counting -/

/-- **The bonds in a union of cubes of `π_n`**: at most `8M⁴` for each cube. -/
theorem card_S₀_le (S : SeqDom) {n : ℕ} (hn : n ≤ S.k) (hM : 6 ≤ (S.L : ℝ) ^ S.mM) (Sb : Set (Bd S n)) (Z : Finset (scaleGrid S n).Idx) :
    ((Finset.univ.filter fun b : Bd S n => b ∈ S₀ S n Sb Z).card : ℝ) ≤ 8 * ((S.L : ℝ) ^ S.mM) ^ (4 : ℕ) * Z.card := by
  have : NeZero (2 * S.L ^ (S.mT + S.k - (0 + n))) := ⟨by have := S.Lpos; positivity⟩
  have ha : 0 < sp S.L S.k n := Lattices.sp_pos (k := S.k) S.Lpos n
  have hside : gridSide S (S.L ^ S.mM) n = ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n := rfl
  have hp := sp_period S (j := n) hn
  rw [gridSide_zero] at hp
  -- the first ends
  have h1 := card_lat_points_le (N := 2 * S.L ^ (S.mT + S.k - (0 + n))) ha hp
    ((Finset.univ.filter fun y : Site (nn (hS S) S.mT S.k n) => levelPoint S n y ∈ gset S n Z).image (levelPoint S n))
    (Z.image (gctr S n)) (S.L ^ S.mM) fun z hz => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 (Finset.mem_filter.1 hy).2
      exact ⟨levelPoint_mem_lattice S hn y, _, Finset.mem_image_of_mem _ hc, hyc⟩
  rw [Finset.card_image_of_injective _ (levelPoint_injective S hn)] at h1
  have h2 : (Finset.univ.filter fun b : Bd S n => b ∈ S₀ S n Sb Z).card ≤
      4 * (Finset.univ.filter fun y : Site (nn (hS S) S.mT S.k n) => levelPoint S n y ∈ gset S n Z).card := by
    refine (Finset.card_le_card (t := (Finset.univ : Finset (Fin 4)) ×ˢ
      (Finset.univ.filter fun y : Site (nn (hS S) S.mT S.k n) => levelPoint S n y ∈ gset S n Z)) fun b hb => ?_).trans
      (le_of_eq (by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]))
    exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hb).2.2.1⟩⟩
  have h3 := h2.trans (Nat.mul_le_mul_left 4 (h1.trans (Nat.mul_le_mul_right _ Finset.card_image_le)))
  have h4 : ((Finset.univ.filter fun b : Bd S n => b ∈ S₀ S n Sb Z).card : ℝ) ≤
      4 * (Z.card * ((S.L : ℝ) ^ S.mM + 1) ^ (4 : ℕ)) := by exact_mod_cast h3
  have h5 : ((S.L : ℝ) ^ S.mM + 1) ^ (4 : ℕ) ≤ 2 * ((S.L : ℝ) ^ S.mM) ^ (4 : ℕ) := by
    refine (pow_le_pow_left₀ (by positivity) (show (S.L : ℝ) ^ S.mM + 1 ≤ 7 / 6 * (S.L : ℝ) ^ S.mM by
      linarith only [hM]) 4).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have h6 := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) Z.card)
  linarith only [h4, h6]

/-- A point lies in at most `2⁸` cubes of a grid. -/
lemma card_cells_at {s : ℝ} {K : ℕ} [NeZero K] (hs : 0 < s) {p : ℝ} (h : s * K = p) (y : Tor p) :
    (Finset.univ.filter fun c : Fin 4 → ZMod K =>
      y ∈ cell s (fun ν => ((s * ((c ν).val : ℝ) : ℝ) : AddCircle p))).card ≤ 2 ^ 8 := by
  subst h
  refine (Finset.card_le_card fun c hc => ?_).trans (card_near_le hs y)
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  have h1 := Metric.mem_closedBall.1 (Finset.mem_filter.1 hc).2
  rw [dist_comm]
  exact h1.trans (by linarith only [hs])

/-- The number `c_dom = 2⁸(2^{6·2^{10}} + 1)`. -/
def cdom : ℝ := 2 ^ 8 * PolymerGrid.D7

lemma cdom_pos : 0 < cdom := mul_pos (by norm_num) PolymerGrid.D7_pos

/-- **`eq:domain-sum` for the domains which contain a point of the torus.** -/
theorem dom_sum_le (S : SeqDom) {n : ℕ} (hn : n ≤ S.k) {κ : ℝ} (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) ≤ κ)
    (D : Finset (Finset (scaleGrid S n).Idx)) (hD : ∀ Y ∈ D, (scaleGrid S n).Conn Y) (x : Tor (ellT S.L S.mT)) :
    ∑ Y ∈ D, (if x ∈ gset S n Y then Real.exp (-κ * dn Y) else 0) ≤ cdom := by
  have hs : 0 < gridSide S (S.L ^ S.mM) n := gridSide_pos S S.mM n
  obtain ⟨Cx, hCx⟩ : ∃ Cx : Finset (scaleGrid S n).Idx, Cx = Finset.univ.filter fun c =>
    x ∈ cell (gridSide S (S.L ^ S.mM) n) (gctr S n c) := ⟨_, rfl⟩
  have hcard : Cx.card ≤ 2 ^ 8 := by rw [hCx]; exact card_cells_at hs (scale_period S hn) x
  have h1 : ∀ Y ∈ D, (if x ∈ gset S n Y then Real.exp (-κ * dn Y) else 0) ≤
      ∑ c ∈ Cx, if c ∈ Y then Real.exp (-κ * dn Y) else 0 := fun Y _ => by
    have h0 : ∀ c ∈ Cx, 0 ≤ if c ∈ Y then Real.exp (-κ * dn Y) else 0 := fun c _ => by
      split_ifs
      · exact (Real.exp_pos _).le
      · exact le_rfl
    split_ifs with hx
    · obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hx
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum h0 (show c ∈ Cx by
        rw [hCx]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hxc⟩))
      exact (ite_eq_left hc).symm
    · exact Finset.sum_nonneg h0
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_comm]
  have h2 : ∀ c ∈ Cx, (∑ Y ∈ D, if c ∈ Y then Real.exp (-κ * dn Y) else 0) ≤ PolymerGrid.D7 := fun c _ => by
    have h3 : ∀ 𝓕 : Finset (Finset (scaleGrid S n).Idx), (∀ Y ∈ 𝓕, c ∈ Y ∧ (scaleGrid S n).Conn Y) →
        ∑ Y ∈ 𝓕, Real.exp (-κ * dn Y) ≤ PolymerGrid.D7 := fun 𝓕 h𝓕 => by
      rw [PolymerGrid.D7_eq]
      have h4 := finset_domain_sum (N := scaleCells S n) hs hκ c 𝓕 h𝓕
      have h5 : ∀ Y : Finset (scaleGrid S n).Idx, dn Y = size (gridSide S (S.L ^ S.mM) n) (scaleCells S n) Y :=
        fun Y => Contracted.Grid.d_empty_eq_size _ _ hs Y
      simp only [h5]
      exact h4
    rw [← Finset.sum_filter]
    exact h3 _ fun Y hY => ⟨(Finset.mem_filter.1 hY).2, hD Y (Finset.mem_filter.1 hY).1⟩
  refine (Finset.sum_le_sum h2).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) PolymerGrid.D7_pos.le

/-! ### The terms -/

section Term

variable {G : GaugeGroup N} {S : SeqDom} {n : ℕ} {Λ : Finset (scaleGrid S (n + 1)).Idx} {Sb : Set (Bd S n)}
  {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Set Pr} {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸]
  {Gm : Type*} {κ E₀ εV t : ℝ} (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV t)

/-- **`𝖬_𝐃(A)`** (`def:fluctuation-activities`(i)), in the form of `mayer_eq`. -/
def FluctData.mayer (l : Pr) (D : Finset (Finset (scaleGrid S n).Idx)) (A : Fd N S n) : ℂ :=
  ∏ Y ∈ D, (Complex.exp (d.V Y l (cut (S₀ S n Sb Y) A)) - 1)

/-- `∫_0^1e^{τv}dτ·v = e^v - 1`. -/
lemma int_exp_mul (v : ℂ) : (∫ τ in Icc (0 : ℝ) 1, Complex.exp (τ * v)) * v = Complex.exp v - 1 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  by_cases hv : v = 0
  · rw [hv, mul_zero, Complex.exp_zero, sub_self]
  · have h := integral_exp_mul_complex (a := 0) (b := 1) hv
    simp only [mul_comm v] at h
    rw [h]
    simp [hv]

/-- **`eq:mayer-term`**: `𝖬_𝐃(A) = ∫_{[0,1]^𝐃}exp(Σ_Yτ(Y)𝐕(Y; A)) dτ·∏_Y𝐕(Y; A)`. -/
theorem FluctData.mayer_eq (l : Pr) (D : Finset (Finset (scaleGrid S n).Idx)) (A : Fd N S n) :
    d.mayer l D A = (∫ τ in Set.univ.pi fun _ : D => Icc (0 : ℝ) 1,
      Complex.exp (∑ Y : D, τ Y * d.V Y.1 l (cut (S₀ S n Sb Y.1) A))) * ∏ Y ∈ D, d.V Y l (cut (S₀ S n Sb Y) A) := by
  simp only [Complex.exp_sum]
  rw [volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod
    (f := fun (Y : D) (τ : ℝ) => Complex.exp (τ * d.V Y.1 l (cut (S₀ S n Sb Y.1) A))),
    ← Finset.prod_coe_sort D (fun Y => d.V Y l (cut (S₀ S n Sb Y) A)), ← Finset.prod_mul_distrib, FluctData.mayer,
    ← Finset.prod_coe_sort]
  exact Finset.prod_congr rfl fun Y _ => (int_exp_mul _).symm

/-- `Y_0(𝐃)`, with the marked factors of `𝔊'`. -/
def FluctData.Y0 (𝔊' : Finset Gm) (D : Finset (Finset (scaleGrid S n).Idx)) : Finset (scaleGrid S n).Idx :=
  D.biUnion id ∪ 𝔊'.biUnion d.D

/-- `Z_0(𝐃, P)`. -/
def FluctData.Z0 (𝔊' : Finset Gm) (D : Finset (Finset (scaleGrid S n).Idx)) (P : Finset (Bd S n)) :
    Finset (scaleGrid S n).Idx :=
  d.Y0 𝔊' D ∪ Finset.univ.filter fun c => ∃ b ∈ P, levelPoint S n b.2 ∈ cell (gridSide S (S.L ^ S.mM) n) (gctr S n c) ∨
    levelPoint S n (b.2 + unit _ b.1) ∈ cell (gridSide S (S.L ^ S.mM) n) (gctr S n c)

/-- The factor `∏_{b ⊂ Y_0}χ_b∏_{b ∈ P}(1 - χ_b)` of the term of `(𝐃, P)`. -/
def FluctData.cutF (𝔊' : Finset Gm) (D : Finset (Finset (scaleGrid S n).Idx)) (P : Finset (Bd S n)) (A : Fd N S n) : ℂ :=
  ((∏ b ∈ Finset.univ.filter (· ∈ S₀ S n Sb (d.Y0 𝔊' D)), d.χ b (A b.1 b.2)) * ∏ b ∈ P, (1 - d.χ b (A b.1 b.2)) : ℝ)

/-- **The term of `𝐃` in `eq:mayer-resummed`** with the factor `𝔠` and the marked factors of `𝔊'`. -/
def FluctData.actTerm (𝔊' : Finset Gm) (l : Pr) (D : Finset (Finset (scaleGrid S n).Idx)) (𝔠 : Fd N S n → ℂ) (A : Fd N S n) :
    𝔸 :=
  𝔠 A • (d.mayer l D A • ∏ g ∈ 𝔊', d.X g l (cut (S₀ S n Sb (d.D g)) A))

/-! ### Step D: the bound of the integrand -/

/-- `γ₂ = c_AM^{-4}`. -/
def gam2 (cA M : ℝ) : ℝ := cA * (M ^ (4 : ℕ))⁻¹

/-- `α₄ = c_AE₀M^{-8}`. -/
def alp4 (cA E₀ M : ℝ) : ℝ := cA * E₀ * (M ^ (8 : ℕ))⁻¹

/-- `R_Y = α₄/(E₀ε_V)·e^{(4/5)κd_n(Y)}`. -/
def RY (cA εV κ M x : ℝ) : ℝ := cA * (M ^ (8 : ℕ))⁻¹ / εV * Real.exp (4 / 5 * κ * x)

/-- The coefficient `α' = α + Nγ₂` of the Gaussian growth. -/
def alpG (N : ℕ) (cA M : ℝ) : ℝ := N * (8 * cdom + 1) * gam2 cA M

lemma alpG_nonneg {N : ℕ} {cA : ℝ} (hcA : 0 ≤ cA) (M : ℝ) : 0 ≤ alpG N cA M := by
  have := cdom_pos
  have hM : 0 ≤ M ^ (4 : ℕ) := (by decide : Even 4).pow_nonneg M
  unfold alpG gam2; positivity

lemma one_le_RY {cA εV κ M x : ℝ} (hεV : 0 < εV) (hM : 0 < M) (hκ : 0 ≤ κ) (hx : 0 ≤ x) (h : 2 * εV * M ^ (8 : ℕ) ≤ cA) :
    2 ≤ RY cA εV κ M x := by
  have h1 : 2 ≤ cA * (M ^ (8 : ℕ))⁻¹ / εV := by
    rw [← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]
    linarith only [h]
  have h2 : 1 ≤ Real.exp (4 / 5 * κ * x) := Real.one_le_exp (by positivity)
  unfold RY
  calc (2 : ℝ) = 2 * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul h1 h2 zero_le_one (by linarith only [h1])

/-- `|e^v - 1| ≤ R^{-1}e^{R|v|}` for `R ≥ 1`. -/
lemma exp_sub_one_le {R : ℝ} (hR : 1 ≤ R) (v : ℂ) : ‖Complex.exp v - 1‖ ≤ R⁻¹ * Real.exp (R * ‖v‖) := by
  have h1 : ‖Complex.exp v - 1‖ ≤ Real.exp ‖v‖ - 1 := by
    have h := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum v 1
    simpa using h
  have h2 : 1 + R * (Real.exp ‖v‖ - 1) ≤ Real.exp (R * ‖v‖) := by
    have h := one_add_mul_self_le_rpow_one_add (s := Real.exp ‖v‖ - 1) (by linarith only [Real.exp_pos ‖v‖]) hR
    rwa [add_sub_cancel, ← Real.exp_mul, mul_comm ‖v‖] at h
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
  rw [← div_eq_inv_mul, le_div_iff₀ hR0]
  have h3 := mul_le_mul_of_nonneg_right h1 hR0.le
  linarith only [h2, h3]

lemma nrm2_cut (R : Set (Bd S n)) (A : Fd N S n) : nrm2 (cut R A) = ∑ b : Bd S n, if b ∈ R then hs2 (A b.1 b.2) else 0 :=
  Finset.sum_congr rfl fun b _ => by
    show hs2 (if b ∈ R then A b.1 b.2 else 0) = _
    split_ifs
    · rfl
    · exact hs2_zero0

lemma nrm2_nonneg (A : Fd N S n) : 0 ≤ nrm2 A := Finset.sum_nonneg fun _ _ => hs2_nonneg _

/-- The potential of a domain, multiplied by `R_Y`. -/
theorem FluctData.pot_le (hn : n ≤ S.k) (hM : 6 ≤ (S.L : ℝ) ^ S.mM) (hκ : 1 ≤ κ) (hεV : 0 < εV) {cA : ℝ} (hcA : 0 < cA)
    {l : Pr} (hl : l ∈ 𝓛) {Y : Finset (scaleGrid S n).Idx} (hY : Meets Λ Y) {A : Fd N S n}
    (hA : A ∈ SmallFd G (S₀ S n Sb Y) t) :
    RY cA εV κ ((S.L : ℝ) ^ S.mM) (dn Y) * ‖d.V Y l A‖ ≤ alp4 cA E₀ ((S.L : ℝ) ^ S.mM) +
      1 / 2 * (8 * N * gam2 cA ((S.L : ℝ) ^ S.mM)) * (Real.exp (-κ * dn Y) * nrm2 A) := by
  obtain ⟨Qf, V'', hV, hQ, hV''⟩ := d.V_bd Y hY l hl A hA
  obtain ⟨M, hMe⟩ : ∃ M : ℝ, M = (S.L : ℝ) ^ S.mM := ⟨_, rfl⟩
  have hcard := card_S₀_le S hn hM Sb Y
  rw [← hMe] at hM hcard ⊢
  have hM0 : 0 < M := by linarith only [hM]
  have hdn : 0 ≤ dn Y := Contracted.Grid.d_nonneg _ _
  obtain ⟨q, hq⟩ : ∃ q, q = εV * Real.exp (-2 * κ * (dn Y + Y.card)) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  -- the sum of the norms
  have h1 : (∑ b : Bd S n, ‖A b.1 b.2‖) ^ 2 ≤ 8 * M ^ (4 : ℕ) * Y.card * (N * nrm2 A) := by
    have e : ∑ b : Bd S n, ‖A b.1 b.2‖ = ∑ b ∈ Finset.univ.filter (· ∈ S₀ S n Sb Y), ‖A b.1 b.2‖ := by
      refine (Finset.sum_filter_of_ne fun b _ hb => ?_).symm
      by_contra hc
      exact hb (by rw [hA.2.1 b.1 b.2 hc, norm_zero])
    rw [e]
    refine (sq_sum_le_card_mul_sum_sq).trans (mul_le_mul hcard ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (by positivity))
    unfold nrm2
    rw [Finset.mul_sum]
    exact (Finset.sum_le_univ_sum_of_nonneg fun b => sq_nonneg _).trans (Finset.sum_le_sum fun b _ => norm_sq_le_hs2 _)
  have h2 : ‖(1 / 2 : ℂ) * ∑ b, ∑ b', Qf b b' (A b.1 b.2) (A b'.1 b'.2)‖ ≤
      1 / 2 * (q * (8 * M ^ (4 : ℕ) * Y.card * (N * nrm2 A))) := by
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 hq0)
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b' _ => ?_)
    refine ((Qf b b').le_opNorm₂ _ _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (hq ▸ hQ b b') (by positivity)
  have hR0 : 0 ≤ RY cA εV κ M (dn Y) := by unfold RY; positivity
  have h3 : ‖d.V Y l A‖ ≤ 1 / 2 * (q * (8 * M ^ (4 : ℕ) * Y.card * (N * nrm2 A))) +
      E₀ * εV * Real.exp (-(4 / 5) * κ * dn Y) := by
    rw [hV]; exact (norm_add_le _ _).trans (add_le_add h2 hV'')
  refine (mul_le_mul_of_nonneg_left h3 hR0).trans ?_
  -- the two products
  have e1 : RY cA εV κ M (dn Y) * (E₀ * εV * Real.exp (-(4 / 5) * κ * dn Y)) = alp4 cA E₀ M := by
    have : Real.exp (4 / 5 * κ * dn Y) * Real.exp (-(4 / 5) * κ * dn Y) = 1 := by
      rw [← Real.exp_add, ← Real.exp_zero]; congr 1; ring
    unfold RY alp4
    calc cA * (M ^ (8 : ℕ))⁻¹ / εV * Real.exp (4 / 5 * κ * dn Y) * (E₀ * εV * Real.exp (-(4 / 5) * κ * dn Y)) =
        cA * (M ^ (8 : ℕ))⁻¹ * E₀ * (εV / εV) * (Real.exp (4 / 5 * κ * dn Y) * Real.exp (-(4 / 5) * κ * dn Y)) := by ring
      _ = _ := by rw [this, div_self hεV.ne']; ring
  have hc : (Y.card : ℝ) * Real.exp (-2 * κ * Y.card) ≤ 1 := by
    have h4 := Real.add_one_le_exp (2 * κ * Y.card)
    have h5 : (Y.card : ℝ) ≤ 2 * κ * Y.card := by
      have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 * κ by linarith only [hκ]) (Nat.cast_nonneg (α := ℝ) Y.card)
      linarith only [this]
    rw [show -2 * κ * (Y.card : ℝ) = -(2 * κ * Y.card) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_one (Real.exp_pos _)]
    linarith only [h4, h5]
  have he : Real.exp (4 / 5 * κ * dn Y) * Real.exp (-2 * κ * dn Y) ≤ Real.exp (-κ * dn Y) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_nonneg (zero_le_one.trans hκ) hdn
    linarith only [this]
  have e2 : RY cA εV κ M (dn Y) * (1 / 2 * (q * (8 * M ^ (4 : ℕ) * Y.card * (N * nrm2 A)))) =
      1 / 2 * (8 * N * gam2 cA M) * nrm2 A * ((Real.exp (4 / 5 * κ * dn Y) * Real.exp (-2 * κ * dn Y)) *
        ((Y.card : ℝ) * Real.exp (-2 * κ * Y.card))) := by
    rw [hq, show -2 * κ * (dn Y + Y.card) = -2 * κ * dn Y + -2 * κ * Y.card by ring, Real.exp_add]
    unfold RY gam2
    have hM4 : (M ^ (8 : ℕ))⁻¹ * M ^ (4 : ℕ) = (M ^ (4 : ℕ))⁻¹ := by field_simp
    calc _ = 1 / 2 * 8 * N * cA * ((M ^ (8 : ℕ))⁻¹ * M ^ (4 : ℕ)) * (εV / εV) * nrm2 A *
        ((Real.exp (4 / 5 * κ * dn Y) * Real.exp (-2 * κ * dn Y)) * ((Y.card : ℝ) * Real.exp (-2 * κ * Y.card))) := by ring
      _ = _ := by rw [hM4, div_self hεV.ne']; ring
  rw [mul_add, e1, e2, add_comm]
  refine add_le_add le_rfl ?_
  have h6 : (Real.exp (4 / 5 * κ * dn Y) * Real.exp (-2 * κ * dn Y)) * ((Y.card : ℝ) * Real.exp (-2 * κ * Y.card)) ≤
      Real.exp (-κ * dn Y) :=
    (mul_le_mul he hc (by positivity) (Real.exp_pos _).le).trans (le_of_eq (mul_one _))
  have h7 : 0 ≤ 1 / 2 * (8 * N * gam2 cA M) * nrm2 A := by
    have := nrm2_nonneg A
    unfold gam2; positivity
  exact (mul_le_mul_of_nonneg_left h6 h7).trans (le_of_eq (by ring))

lemma gset_mono {X X' : Finset (scaleGrid S n).Idx} (h : X ⊆ X') : gset S n X ⊆ gset S n X' :=
  Set.biUnion_subset_biUnion_left fun _ hc => h hc

lemma S₀_mono {X X' : Finset (scaleGrid S n).Idx} (h : X ⊆ X') : S₀ S n Sb X ⊆ S₀ S n Sb X' :=
  fun _ hb => ⟨hb.1, gset_mono h hb.2.1, gset_mono h hb.2.2⟩

/-- A real field which is small on the bonds of `X'` is small, cut to the bonds of `X ⊆ X'`. -/
lemma cut_small (ht : 0 < t) {X X' : Finset (scaleGrid S n).Idx} (h : X ⊆ X') {A : Fd N S n} (hA : ∀ μ y, A μ y ∈ G.lie)
    (hs : ∀ b ∈ S₀ S n Sb X', ‖A b.1 b.2‖ < t) : cut (S₀ S n Sb X) A ∈ SmallFd G (S₀ S n Sb X) t := by
  have hS : S₀ S n Sb X ⊆ S₀ S n Sb X' := S₀_mono h
  generalize S₀ S n Sb X = R at hS ⊢
  have h1 : ∀ μ y, (μ, y) ∈ R → cut R A μ y = A μ y := fun μ y hb => ite_eq_left hb
  have h2 : ∀ μ y, (μ, y) ∉ R → cut R A μ y = 0 := fun μ y hb => ite_eq_right hb
  refine ⟨fun μ y => ?_, h2, fun μ y => ?_⟩
  · by_cases hb : (μ, y) ∈ R
    · rw [h1 μ y hb]; exact hA μ y
    · rw [h2 μ y hb]; exact G.zero_mem_lie
  · by_cases hb : (μ, y) ∈ R
    · rw [h1 μ y hb]; exact hs (μ, y) (hS hb)
    · rw [h2 μ y hb, norm_zero]; exact ht

/-- **Step D of the proof of `lem:activity-term`**: the bound of a term of the integrand. -/
theorem FluctData.actTerm_le [NormOneClass 𝔸] (hn : n ≤ S.k) (hM : 6 ≤ (S.L : ℝ) ^ S.mM)
    (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) ≤ κ) (hκ1 : 1 ≤ κ)
    (hεV : 0 < εV) (ht : 0 < t) {cA : ℝ} (hcA : 0 < cA) (hεA : 2 * εV * ((S.L : ℝ) ^ S.mM) ^ (8 : ℕ) ≤ cA)
    (𝔊' : Finset Gm) {l : Pr} (hl : l ∈ 𝓛) (D : Finset (Finset (scaleGrid S n).Idx)) (hD : ∀ Y ∈ D, Meets Λ Y)
    {𝔠 : Fd N S n → ℂ} {K : ℝ} (hK0 : 0 ≤ K) {A : Fd N S n} (hA : ∀ μ y, A μ y ∈ G.lie)
    (h0 : (∃ b ∈ S₀ S n Sb (d.Y0 𝔊' D), t ≤ ‖A b.1 b.2‖) → 𝔠 A = 0)
    (hK : ‖𝔠 A‖ ≤ K * Real.exp (1 / 2 * (N * gam2 cA ((S.L : ℝ) ^ S.mM)) * nrm2 A)) :
    ‖d.actTerm 𝔊' l D 𝔠 A‖ ≤ ((∏ g ∈ 𝔊', d.Xs g) * K *
      ∏ Y ∈ D, (4 * Real.exp (alp4 cA E₀ ((S.L : ℝ) ^ S.mM)) / RY cA εV κ ((S.L : ℝ) ^ S.mM) (dn Y))) *
        Real.exp (1 / 2 * alpG N cA ((S.L : ℝ) ^ S.mM) * nrm2 A) := by
  obtain ⟨M, hMe⟩ : ∃ M : ℝ, M = (S.L : ℝ) ^ S.mM := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hMe]; linarith only [hM]
  have hXs : ∀ g ∈ 𝔊', 0 ≤ d.Xs g := fun g _ => (norm_nonneg _).trans (d.X_bd g l hl 0
    ⟨fun _ _ => G.zero_mem_lie, fun _ _ _ => rfl, fun _ _ => by rw [Pi.zero_apply, Pi.zero_apply, norm_zero]; exact ht⟩)
  have hRY : ∀ Y ∈ D, 2 ≤ RY cA εV κ M (dn Y) := fun Y _ =>
    one_le_RY hεV hM0 (zero_le_one.trans hκ1) (Contracted.Grid.d_nonneg _ _) (hMe ▸ hεA)
  by_cases hs : ∃ b ∈ S₀ S n Sb (d.Y0 𝔊' D), t ≤ ‖A b.1 b.2‖
  · unfold FluctData.actTerm
    rw [h0 hs, zero_smul, norm_zero, ← hMe]
    refine mul_nonneg (mul_nonneg (mul_nonneg (Finset.prod_nonneg hXs) hK0) (Finset.prod_nonneg fun Y hY => ?_))
      (Real.exp_pos _).le
    exact div_nonneg (by positivity) (by linarith only [hRY Y hY])
  push Not at hs
  have hsub : ∀ Y ∈ D, Y ⊆ d.Y0 𝔊' D := fun Y hY c hc => Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨Y, hY, hc⟩)
  have hsub' : ∀ g ∈ 𝔊', d.D g ⊆ d.Y0 𝔊' D := fun g hg c hc =>
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨g, hg, hc⟩)
  have hsG : ∀ g ∈ 𝔊', cut (S₀ S n Sb (d.D g)) A ∈ SmallFd G (S₀ S n Sb (d.D g)) t := fun g hg =>
    cut_small ht (hsub' g hg) hA hs
  have hsD : ∀ Y ∈ D, cut (S₀ S n Sb Y) A ∈ SmallFd G (S₀ S n Sb Y) t := fun Y hY =>
    cut_small ht (hsub Y hY) hA hs
  -- the marked factors
  have h1 : ‖∏ g ∈ 𝔊', d.X g l (cut (S₀ S n Sb (d.D g)) A)‖ ≤ ∏ g ∈ 𝔊', d.Xs g :=
    (Finset.norm_prod_le _ _).trans (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun g hg =>
      d.X_bd g l hl _ (hsG g hg))
  -- the potentials
  have h2 : ‖d.mayer l D A‖ ≤ (∏ Y ∈ D, (4 * Real.exp (alp4 cA E₀ M) / RY cA εV κ M (dn Y))) *
      Real.exp (1 / 2 * (8 * N * gam2 cA M) * (cdom * nrm2 A)) := by
    unfold FluctData.mayer
    rw [norm_prod]
    have h3 : ∀ Y ∈ D, ‖Complex.exp (d.V Y l (cut (S₀ S n Sb Y) A)) - 1‖ ≤
        4 * Real.exp (alp4 cA E₀ M) / RY cA εV κ M (dn Y) *
          Real.exp (1 / 2 * (8 * N * gam2 cA M) * (Real.exp (-κ * dn Y) * nrm2 (cut (S₀ S n Sb Y) A))) := fun Y hY => by
      have hR := hRY Y hY
      have hR0 : 0 < RY cA εV κ M (dn Y) := by linarith only [hR]
      have h4 := d.pot_le hn hM hκ1 hεV hcA hl (hD Y hY) (hsD Y hY)
      rw [← hMe] at h4
      refine (exp_sub_one_le (by linarith only [hR]) _).trans ?_
      refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h4) (inv_nonneg.2 hR0.le)).trans ?_
      rw [Real.exp_add, div_eq_inv_mul (4 * Real.exp _), ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hR0.le)
      linarith only [Real.exp_pos (alp4 cA E₀ M)]
    refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) h3).trans ?_
    rw [Finset.prod_mul_distrib, ← Real.exp_sum]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Finset.prod_nonneg fun Y hY =>
      div_nonneg (by positivity) (by linarith only [hRY Y hY]))
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by unfold gam2; positivity)
    -- the sum over the domains
    have h5 : ∀ Y ∈ D, Real.exp (-κ * dn Y) * nrm2 (cut (S₀ S n Sb Y) A) ≤
        ∑ b : Bd S n, (if levelPoint S n b.2 ∈ gset S n Y then Real.exp (-κ * dn Y) else 0) * hs2 (A b.1 b.2) :=
      fun Y _ => by
        rw [nrm2_cut, Finset.mul_sum]
        refine Finset.sum_le_sum fun b _ => ?_
        have hh := hs2_nonneg (A b.1 b.2)
        by_cases hb : b ∈ S₀ S n Sb Y
        · rw [ite_eq_left hb, ite_eq_left hb.2.1]
        · rw [ite_eq_right hb, mul_zero]
          exact mul_nonneg (by split_ifs; exacts [(Real.exp_pos _).le, le_rfl]) hh
    refine (Finset.sum_le_sum h5).trans ?_
    rw [Finset.sum_comm]
    unfold nrm2
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (dom_sum_le S hn hκ D (fun Y hY => (hD Y hY).1) _) (hs2_nonneg _)
  -- together
  rw [← hMe] at hK ⊢
  unfold FluctData.actTerm
  refine (norm_smul_le _ _).trans ((mul_le_mul_of_nonneg_left (norm_smul_le _ _) (norm_nonneg _)).trans ?_)
  have hP : 0 ≤ ∏ Y ∈ D, (4 * Real.exp (alp4 cA E₀ M) / RY cA εV κ M (dn Y)) := Finset.prod_nonneg fun Y hY =>
    div_nonneg (by positivity) (by linarith only [hRY Y hY])
  refine (mul_le_mul hK (mul_le_mul h2 h1 (norm_nonneg _) (mul_nonneg hP (Real.exp_pos _).le)) (by positivity)
    (mul_nonneg hK0 (Real.exp_pos _).le)).trans (le_of_eq ?_)
  have e : Real.exp (1 / 2 * alpG N cA M * nrm2 A) = Real.exp (1 / 2 * (N * gam2 cA M) * nrm2 A) *
      Real.exp (1 / 2 * (8 * N * gam2 cA M) * (cdom * nrm2 A)) := by
    rw [← Real.exp_add]; congr 1; unfold alpG; ring
  rw [e]; ring

end Term

end WalkFamilies
end CoreLean

end
