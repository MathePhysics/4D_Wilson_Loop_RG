module

public import CoreLean.UnitLocalFieldProof
public import CoreLean.UnitMapsProof
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # The proof of `thm:unit-lattice`(iii)

BALABAN_CORE.tex (`2c432bb53cdf`), l. 7925–7955. The statement is `RetainedUnit.UnitLatticeIIIStatement`; the plan
(S1–S6) is in SECTION10_PLAN, "P1.3 plan".

This module begins with the inputs of the coordinate settings at the pairs `(A', 𝐉)`:
* the blocks of the ends of the bonds of `B¹(c)`, `c ∈ 𝖼(𝒪)`, lie in `Ω_n` (`blockN_inBc_omega`);
* at a regular field and a pair of `PairDomain`, `U` and `a₀A'` satisfy `PlaqWith` on `Ω_n` (`plaqWith_of_regular`),
  so that the decomposition of `lem:unit-local-field` applies at these bonds. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages MultiscaleAverages LatticePaths RelativeAverage RegularAverages
  AxialStraightLattice RetainedGauge AxialReference

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The offsets from `c₋` of a site of `B¹(c)` lie in `[-h, 3h + 1]`. -/
lemma rep_bounds_of_inBc {n : ℕ} [NeZero n] {h : ℕ} {y z : Site n} {μ : Fin 4} (hz : InBc y h μ z) (σ : Fin 4) :
    -(h : ℤ) ≤ rep y h z σ ∧ rep y h z σ ≤ 3 * h + 1 := by
  rcases hz with hz | hz
  · obtain ⟨h1, h2⟩ := hz σ; constructor <;> omega
  · by_cases hσ : σ = μ
    · obtain ⟨h1, h2⟩ := (hz σ).2 hσ; constructor <;> omega
    · obtain ⟨h1, h2⟩ := (hz σ).1 hσ; constructor <;> omega

/-- **The blocks near a bond of `𝖼(𝒪)` lie in `Ω_n`**: for `c ∈ 𝖼(𝒪)` and a site `z` of `B¹(c)`, the block `Bⁿ(z)`
lies in `Ω_n`. Its fine sites are within `a_n/2 + (3h + 1)a_n + a_{n+1} ≤ 3a_{n+1}` of the end of `c` in
`𝒪 = Ω_{n+1}` (`layer_bonds_i_four`). -/
lemma blockN_inBc_omega (S : SeqDom) {n : ℕ} (hn : n < S.k) (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    {c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1))} (hc : c ∈ cO S n) {z : Site (nn (hS S) S.mT S.k n)}
    (hz : InBc (cm (hS S) S.mT S.k n c) (hS S) c.1 z) : blockN S n z ⊆ S.ef ⁻¹' S.Ω n := by
  intro x hx
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  have hsp1 : sp S.L S.k (n + 1) = (2 * (hS S : ℝ) + 1) * sp S.L S.k n := by
    have : (S.L : ℝ) = 2 * (hS S : ℝ) + 1 := by exact_mod_cast L_eq S
    simp only [sp]; rw [pow_succ, ← this]; ring
  -- the offsets of `z` from `c₋` are at most `3h + 1`
  have hrep : ∀ σ, |((rep (cm (hS S) S.mT S.k n c) (hS S) z σ : ℤ) : ℝ)| ≤ 3 * (hS S : ℝ) + 1 := fun σ => by
    obtain ⟨h1, h2⟩ := rep_bounds_of_inBc hz σ
    rw [abs_le]
    constructor
    · have : -(3 * (hS S : ℤ) + 1) ≤ rep (cm (hS S) S.mT S.k n c) (hS S) z σ := by omega
      exact_mod_cast this
    · exact_mod_cast h2
  have hzw : dist (levelPoint S n z) (levelPoint S n (cm (hS S) S.mT S.k n c)) ≤
      (3 * (hS S : ℝ) + 1) * sp S.L S.k n := by
    have e : levelPoint S n z = levelPoint S n (cm (hS S) S.mT S.k n c) +
        fun ν => ((((rep (cm (hS S) S.mT S.k n c) (hS S) z ν : ℤ) : ℝ) * sp S.L S.k n : ℝ) :
          AddCircle (ellT S.L S.mT)) := by
      conv_lhs => rw [← StraightExtension.ofs_rep (cm (hS S) S.mT S.k n c) (hS S) z]
      exact levelPoint_ofs S hn.le _ _
    rw [dist_eq_norm, e, add_sub_cancel_left]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν => (norm_coe_le _).trans ?_
    rw [abs_mul, abs_of_pos hspn]
    exact mul_le_mul_of_nonneg_right (hrep ν) hspn.le
  have hwc : levelPoint S n (cm (hS S) S.mT S.k n c) = levelPoint S (n + 1) c.2 := levelPoint_up S hn c.2
  have hx' : dist (S.ef x) (levelPoint S n z) ≤ sp S.L S.k n / 2 := hx
  have hxc : dist (S.ef x) (levelPoint S (n + 1) c.2) ≤ (3 * (hS S : ℝ) + 3 / 2) * sp S.L S.k n := by
    have := dist_triangle (S.ef x) (levelPoint S n z) (levelPoint S n (cm (hS S) S.mT S.k n c))
    rw [hwc] at this hzw
    linarith
  have hh0 : (0 : ℝ) ≤ hS S := by positivity
  show S.ef x ∈ S.Ω n
  rcases hc with hc | hc
  · have := S.layer_bonds_i_four hRM (Nat.succ_le_of_lt hn) hc
      (show dist (S.ef x) (levelPoint S (n + 1) c.2) ≤ 3 * sp S.L S.k (n + 1) by
        rw [hsp1]; nlinarith)
    simpa using this
  · have hc2 : dist (levelPoint S (n + 1) c.2) (levelPoint S (n + 1) (c.2 + unit _ c.1)) ≤ sp S.L S.k (n + 1) := by
      have e : c.2 + unit _ c.1 = ofs c.2 (Pi.single c.1 1) := by
        have := ofs_add_single c.2 0 c.1 1
        rw [zero_add, ofs_zero, one_smul] at this
        exact this.symm
      rw [e, levelPoint_ofs S (Nat.succ_le_of_lt hn), dist_eq_norm, sub_add_cancel_left, norm_neg]
      refine (pi_norm_le_iff_of_nonneg (Lattices.sp_pos S.Lpos _).le).2 fun ν => (norm_coe_le _).trans ?_
      rw [abs_mul, abs_of_pos (Lattices.sp_pos S.Lpos _)]
      by_cases hν : ν = c.1
      · subst hν; simp
      · simp [Pi.single_eq_of_ne hν, (Lattices.sp_pos S.Lpos _).le]
    have := S.layer_bonds_i_four hRM (Nat.succ_le_of_lt hn) hc
      (show dist (S.ef x) (levelPoint S (n + 1) (c.2 + unit _ c.1)) ≤ 3 * sp S.L S.k (n + 1) by
        have := dist_triangle (S.ef x) (levelPoint S (n + 1) c.2) (levelPoint S (n + 1) (c.2 + unit _ c.1))
        rw [hsp1] at hc2 ⊢; nlinarith)
    simpa using this

/-- **The blocks near `𝒪` lie in `Ω_n`**: for a site `z` of `T^{(n)}` within `(5h + 2)a_n` of a point of
`𝒪 = Ω_{n+1}`, the block `Bⁿ(z)` lies in `Ω_n`: its fine sites are within `(5h + 5/2)a_n ≤ 3a_{n+1}` of that point
(`layer_bonds_i_four`). -/
lemma blockN_near_omega (S : SeqDom) {n : ℕ} (hn : n < S.k) (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    {z : Site (nn (hS S) S.mT S.k n)} {Y : Tor (ellT S.L S.mT)} (hY : Y ∈ S.Ω (n + 1))
    (hz : dist (levelPoint S n z) Y ≤ (5 * (hS S : ℝ) + 2) * sp S.L S.k n) : blockN S n z ⊆ S.ef ⁻¹' S.Ω n := by
  intro x hx
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  have hsp1 : sp S.L S.k (n + 1) = (2 * (hS S : ℝ) + 1) * sp S.L S.k n := by
    have : (S.L : ℝ) = 2 * (hS S : ℝ) + 1 := by exact_mod_cast L_eq S
    simp only [sp]; rw [pow_succ, ← this]; ring
  have hx' : dist (S.ef x) (levelPoint S n z) ≤ sp S.L S.k n / 2 := hx
  have hh0 : (0 : ℝ) ≤ hS S := by positivity
  have hxY : dist (S.ef x) Y ≤ 3 * sp S.L S.k (n + 1) := by
    have := dist_triangle (S.ef x) (levelPoint S n z) Y
    rw [hsp1]; nlinarith
  have := S.layer_bonds_i_four hRM (Nat.succ_le_of_lt hn) hY hxY
  simpa using this

/-- **The full unitary group `U(N)`** as a gauge group. The bond hypothesis for it (`BondHyp (unitaryGauge N)`) asks
nothing of the values of the exponent beyond its size, since its `𝔤^c` is `M_N(ℂ)` (`lieC_unitaryGauge`); the
bounds and the holomorphy of `lem:unit-average-bond` hold for every gauge group, so they apply at the pairs whose
fluctuation does not take values in the `𝔤^c` of `G`. -/
def unitaryGauge : GaugeGroup N where
  carrier :=
    { carrier := {U | ((U : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ}
      mul_mem' := fun {a b} ha hb => by
        show ((a * b : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ
        rw [Units.val_mul]; exact Submonoid.mul_mem _ ha hb
      one_mem' := by
        show ((1 : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ
        rw [Units.val_one]; exact one_mem _
      inv_mem' := fun {g} hg => by
        show ((g⁻¹ : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ
        rw [LatticePaths.inv_val_eq_star hg]
        exact Unitary.star_mem hg }
  unitary := fun _ hU => hU

/-- `U(N)` is closed in `M_N(ℂ)`. -/
lemma unitaryGauge_isClosed : IsClosed (unitaryGauge (N := N)).mats := by
  have e : (unitaryGauge (N := N)).mats = (unitary Mat : Set Mat) := by
    ext M
    constructor
    · rintro ⟨U, hU, rfl⟩; exact hU
    · intro hM
      exact ⟨Unitary.toUnits ⟨M, hM⟩, by show (M ∈ Matrix.unitaryGroup (Fin N) ℂ); exact hM, rfl⟩
  rw [e]
  exact isClosed_unitary

open scoped Matrix in
/-- A Hermitian matrix lies in the Lie algebra of `U(N)`. -/
lemma herm_mem_lie_unitaryGauge {A : Mat} (hA : Aᴴ = A) : A ∈ (unitaryGauge (N := N)).lie := by
  refine ⟨hA, fun t => ?_⟩
  show (((expU ((Complex.I * t) • A)) : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ
  rw [expU_val]
  let _ : NormedAlgebra ℚ Mat := NormedAlgebra.restrictScalars ℚ ℂ Mat
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff, star_smul, Matrix.star_eq_conjTranspose, hA, Complex.star_def, map_mul,
    Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_smul]

open scoped Matrix in
/-- **The `𝔤^c` of `U(N)` is `M_N(ℂ)`**: `X = (X + X^*)/2 + i(X - X^*)/(2i)`. -/
lemma lieC_unitaryGauge (X : Mat) : X ∈ (unitaryGauge (N := N)).lieC := by
  refine ⟨(1 / 2 : ℂ) • (X + Xᴴ), herm_mem_lie_unitaryGauge ?_, (1 / (2 * Complex.I) : ℂ) • (X - Xᴴ),
    herm_mem_lie_unitaryGauge ?_, ?_⟩
  · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
    congr 1; simp
  · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
    have : star (1 / (2 * Complex.I) : ℂ) = -(1 / (2 * Complex.I)) := by
      rw [star_div₀, star_one, star_mul', Complex.star_def, Complex.conj_I]
      simp [Complex.conj_ofNat]
    rw [this, neg_smul, ← smul_neg, neg_sub]
  · rw [smul_smul]
    have hI : Complex.I * (1 / (2 * Complex.I)) = 1 / 2 := by field_simp
    rw [hI, ← smul_add]
    module

/-- On `Ω_n` the spacing of the layers of the old sequence is at least `a_n`. -/
lemma pow_le_vbs (S : SeqDom) {n : ℕ} {x : Site (SequenceAverages.N0 S)} (hx : S.ef x ∈ S.Ω n) :
    SequenceAverages.a0 S * (S.L : ℝ) ^ n ≤ WalkLocal.vectorBlockSpacing (oldSeq S n) x := by
  have hsc : n ≤ (oldSeq S n).toDomSeq.sc x := by
    refine ((oldSeq S n).toDomSeq.mem_iff x n).mp ?_
    show (oldSeq S n).ef x ∈ (oldSeq S n).Ω n
    simp only [oldSeq, le_refl, ite_true]
    exact hx
  unfold WalkLocal.vectorBlockSpacing
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast S.Lpos) hsc) (SequenceAverages.a0_pos S).le

/-- **The bounds of `PairDomain`** without the condition on the values: `a_x‖A'‖, a_x³‖𝐉 − J(U)‖, a_x²‖∇_UA'‖ < a`
(`PairDomain` is `𝔤^c`-values and `PairBnd`; the bounds alone are an open condition on the pair). -/
def PairBnd [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) (U : Config N (SequenceAverages.N0 S))
    (a : ℝ) (p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) : Prop :=
  ∀ μ x, WalkLocal.vectorBlockSpacing S x * ‖p.1 μ x‖ < a ∧
    WalkLocal.vectorBlockSpacing S x ^ 3 * ‖p.2 μ x - current (PairConcrete.aC S) hG U μ x‖ < a ∧
    ∀ ν, WalkLocal.vectorBlockSpacing S x ^ 2 *
      ‖(((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ • (Ad (U ν x) (p.1 μ (x + unit _ ν)) - p.1 μ x)‖ < a

/-- **The hypotheses of the decomposition at a regular field**: for `U` regular with the constant `α₀` and a pair
`(A', 𝐉)` of `PairDomain` with the number `a`, the configuration `U` and the exponent `a₀A'` satisfy `PlaqWith` on
`Ω_n` for `U(N)` with the numbers `(α₀/10, 2a)`: the plaquettes of `U` on `Ω_n` are at most `α₀(a₀/a_n)²`
(`RegularField`), and `a_n‖a₀A'‖ = a_n a₀‖A'‖ < a`, `a_n²‖∇_U(a₀A')‖ < a` since the spacing on `Ω_n` is at least
`a_n` (`pow_le_vbs`). -/
lemma plaqWith_of_regular [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) {n : ℕ} (hn : n < S.k)
    {U : Config N (SequenceAverages.N0 S)} {α₀ : ℝ} (hU : RetainedGauge.RegularField S hG U α₀) (hα₀ : 0 ≤ α₀)
    {a : ℝ} {p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)}
    (hp : PairBnd hG (oldSeq S n) U a p) :
    PlaqWith (unitaryGauge (N := N)) S n (S.ef ⁻¹' S.Ω n) U
      (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1) (α₀ / 10) (2 * a) := by
  have ha0 := SequenceAverages.a0_pos S
  have hLn : (0 : ℝ) < (S.L : ℝ) ^ n := pow_pos (by exact_mod_cast S.Lpos) n
  have hratio : (SequenceAverages.a0 S / sp S.L S.k n) ^ 2 = (((S.L : ℝ) ^ 2)⁻¹) ^ n := by
    have hsp : sp S.L S.k n = (S.L : ℝ) ^ n * SequenceAverages.a0 S := rfl
    rw [hsp, div_mul_cancel_right₀ ha0.ne', inv_pow, ← pow_mul, inv_pow, ← pow_mul, mul_comm n 2]
  have ha : ∀ x, 0 ≤ a := fun x => (mul_nonneg (WalkLocal.vectorBlockSpacing_pos _ x).le (norm_nonneg _)).trans
    (hp 0 x).1.le
  have hnorm : ∀ μ x, ‖(((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1) μ x‖ =
      SequenceAverages.a0 S * ‖p.1 μ x‖ := fun μ x => by
    simp only [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (SequenceAverages.a0_pos (oldSeq S n))]
    rfl
  have hval : ∀ μ x, S.ef x ∈ S.Ω n →
      (S.L : ℝ) ^ n * ‖(((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1) μ x‖ < a := fun μ x hx => by
    rw [hnorm]
    have h1 := pow_le_vbs S hx
    have h2 := (hp μ x).1
    nlinarith [norm_nonneg (p.1 μ x)]
  refine ⟨fun μ ν x h0 h1 h2 h3 => ?_, fun μ x => lieC_unitaryGauge _, fun μ x h0 _ => (hval μ x h0).le.trans
    (by linarith [ha x]), fun μ μ' ν x h0 _ _ _ _ => ?_⟩
  · by_cases hμν : μ = ν
    · subst hμν
      have e : plaq U μ μ x = 1 := by rw [plaq_eq]; group
      rw [e, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
      have : 0 ≤ (((S.L : ℝ) ^ 2)⁻¹) ^ n := by positivity
      nlinarith
    · have := (hU.2 n hn.le).1 μ ν x hμν ⟨h0, h1, h2, h3⟩
      rw [hratio] at this
      linarith
  · have hv := hval μ x h0
    have hd : WalkLocal.vectorBlockSpacing (oldSeq S n) x ^ 2 *
        ‖(((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ))⁻¹ •
          (Ad (U μ' x) (p.1 ν (x + unit (SequenceAverages.N0 S) μ')) - p.1 ν x)‖ < a := (hp ν x).2.2 μ'
    have hdiff : ‖Ad (U μ' x) ((((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1) ν (x + unit _ μ')) -
        (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1) ν x‖ =
        SequenceAverages.a0 S ^ 2 * ‖(((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ))⁻¹ •
          (Ad (U μ' x) (p.1 ν (x + unit _ μ')) - p.1 ν x)‖ := by
      simp only [Pi.smul_apply, Ad_smul, ← smul_sub, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (SequenceAverages.a0_pos (oldSeq S n))]
      show SequenceAverages.a0 S * _ = SequenceAverages.a0 S ^ 2 * ((SequenceAverages.a0 S)⁻¹ * _)
      field_simp
    rw [hdiff]
    have h1 := pow_le_vbs S h0
    have hsq : ((S.L : ℝ) ^ n) ^ 2 * SequenceAverages.a0 S ^ 2 ≤
        WalkLocal.vectorBlockSpacing (oldSeq S n) x ^ 2 := by
      rw [← mul_pow, mul_comm]; exact pow_le_pow_left₀ (by positivity) h1 2
    have hD := norm_nonneg ((((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ))⁻¹ •
      (Ad (U μ' x) (p.1 ν (x + unit _ μ')) - p.1 ν x))
    nlinarith [mul_le_mul_of_nonneg_right hsq hD]

/-- On `Ω_i` the spacing of the layer of a site is at least `a₀Lⁱ`. -/
lemma pow_le_vbs' (S' : SeqDom) {i : ℕ} {x : Site (SequenceAverages.N0 S')} (hx : S'.ef x ∈ S'.Ω i) :
    SequenceAverages.a0 S' * (S'.L : ℝ) ^ i ≤ WalkLocal.vectorBlockSpacing S' x := by
  have hsc : i ≤ S'.toDomSeq.sc x := (S'.toDomSeq.mem_iff x i).mp hx
  unfold WalkLocal.vectorBlockSpacing
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast S'.Lpos) hsc)
    (SequenceAverages.a0_pos S').le

/-- **The fluctuation of a pair of `PairDomain` is regular with `α₁ = a`** (`eq:regular-complex`): on `Ω_i` of the old
sequence the spacing is at least `a₀Lⁱ` (`pow_le_vbs'`), so that `Lⁱ‖a₀A'‖ ≤ a_x‖A'‖ < a` and
`(Lⁱ)²‖Ad_U(a₀A') − a₀A'‖ ≤ a_x²‖a₀⁻¹(Ad_UA' − A')‖ < a`. -/
lemma regCov_of_pairDomain [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) (n : ℕ)
    {U : Config N (SequenceAverages.N0 S)} {a : ℝ}
    {p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)}
    (hp : p ∈ PairDomain hG (oldSeq S n) U a) :
    WalkLocal.RegCovFieldOn (oldSeq S n) Set.univ U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1) a := by
  have ha0 := SequenceAverages.a0_pos S
  have hnorm : ∀ μ (x : Site (SequenceAverages.N0 S)),
      ‖(((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1) μ x‖ = SequenceAverages.a0 S * ‖p.1 μ x‖ := fun μ x => by
    simp only [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (SequenceAverages.a0_pos (oldSeq S n))]
    rfl
  have hval : ∀ i μ (x : Site (SequenceAverages.N0 S)), (oldSeq S n).ef x ∈ (oldSeq S n).Ω i →
      ((oldSeq S n).L : ℝ) ^ i * ‖(((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1) μ x‖ ≤ a := by
    intro i μ x hx
    rw [hnorm]
    have h1 := pow_le_vbs' (oldSeq S n) hx
    have h2 := (hp.2 μ x).1
    have hL : (0 : ℝ) ≤ (S.L : ℝ) ^ i := by positivity
    change SequenceAverages.a0 S * (S.L : ℝ) ^ i ≤ WalkLocal.vectorBlockSpacing (oldSeq S n) x at h1
    change (S.L : ℝ) ^ i * (SequenceAverages.a0 S * ‖p.1 μ x‖) ≤ a
    nlinarith [norm_nonneg (p.1 μ x)]
  have hdif : ∀ i μ ν (x : Site (SequenceAverages.N0 S)), (oldSeq S n).ef x ∈ (oldSeq S n).Ω i →
      (((oldSeq S n).L : ℝ) ^ i) ^ 2 * ‖Ad (U μ x) ((((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1) ν
          (x + unit _ μ)) - (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1) ν x‖ ≤ a := by
    intro i μ ν x hx
    have hd : WalkLocal.vectorBlockSpacing (oldSeq S n) x ^ 2 * ‖(((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ))⁻¹ •
        (Ad (U μ x) (p.1 ν (x + unit (SequenceAverages.N0 S) μ)) - p.1 ν x)‖ < a := (hp.2 ν x).2.2 μ
    have hdiff : ‖Ad (U μ x) ((((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1) ν (x + unit _ μ)) -
        (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1) ν x‖ =
        SequenceAverages.a0 S ^ 2 * ‖(((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ))⁻¹ •
          (Ad (U μ x) (p.1 ν (x + unit _ μ)) - p.1 ν x)‖ := by
      simp only [Pi.smul_apply, Ad_smul, ← smul_sub, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (SequenceAverages.a0_pos (oldSeq S n))]
      show SequenceAverages.a0 S * _ = SequenceAverages.a0 S ^ 2 * ((SequenceAverages.a0 S)⁻¹ * _)
      field_simp
    rw [hdiff]
    have h1 := pow_le_vbs' (oldSeq S n) hx
    change SequenceAverages.a0 S * (S.L : ℝ) ^ i ≤ WalkLocal.vectorBlockSpacing (oldSeq S n) x at h1
    have hsq : ((S.L : ℝ) ^ i) ^ 2 * SequenceAverages.a0 S ^ 2 ≤
        WalkLocal.vectorBlockSpacing (oldSeq S n) x ^ 2 := by
      rw [← mul_pow, mul_comm]; exact pow_le_pow_left₀ (by positivity) h1 2
    have hD := norm_nonneg ((((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ))⁻¹ •
      (Ad (U μ x) (p.1 ν (x + unit _ μ)) - p.1 ν x))
    change ((S.L : ℝ) ^ i) ^ 2 * (SequenceAverages.a0 S ^ 2 * _) ≤ a
    nlinarith [mul_le_mul_of_nonneg_right hsq hD]
  exact ⟨fun i μ x _ hx _ => hval i μ x hx, fun i μ ν x _ _ hx _ _ _ => hdif i μ ν x hx⟩

/-- `PlaqWith` depends on the gauge group only through the values of `A''` in its `𝔤^c`. -/
lemma plaqWith_change {G G' : GaugeGroup N} {S : SeqDom} {n : ℕ} {Q : Set (Site (SequenceAverages.N0 S))}
    {U0 : Config N (SequenceAverages.N0 S)} {A'' : Form1 N (SequenceAverages.N0 S)} {α α₁ : ℝ}
    (hP : PlaqWith G S n Q U0 A'' α α₁) (hl : ∀ μ x, A'' μ x ∈ G'.lieC) : PlaqWith G' S n Q U0 A'' α α₁ :=
  ⟨hP.1, hl, hP.2.2.1, hP.2.2.2⟩

/-- **The averages at the pairs of (iii) on the bonds whose blocks lie in `Ω_n`**: for `U` regular with `α₀` and a pair
of `PairDomain` with `a`, `α₀/10 + 2a` small, at every bond of `T^{(n)}` whose ends have their blocks in `Ω_n` (the
bonds of `B¹(c)`, `c ∈ 𝖼(𝒪)`, by `blockN_inBc_omega`, and those near `𝒪`, by `blockN_near_omega`),
`Mⁿ(e^{ia₀A'}U)(b) = e^{iX(b)}Mⁿ(U)(b)` with `‖X(b)‖ ≤ 2Ca` and `X(b) ∈ 𝔤^c` (`ulf_decomp`, `ulf_lieC` on `Ω_n`, whose
hypotheses are `plaqWith_of_regular` with the values of `A'` in `𝔤^c`). -/
theorem step_decomp [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ)
    (hh : 1 ≤ h) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ}, n < S.k →
      ∀ {U : Config N (SequenceAverages.N0 S)} {α₀ : ℝ}, RetainedGauge.RegularField S hG U α₀ → 0 ≤ α₀ →
      ∀ {a : ℝ} {p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)},
      p ∈ PairDomain hG (oldSeq S n) U a → α₀ / 10 + 2 * a < c →
      ∀ ν z, blockN S n z ⊆ S.ef ⁻¹' S.Ω n → blockN S n (z + unit _ ν) ⊆ S.ef ⁻¹' S.Ω n →
        Vq (hS S) S.mT S.k (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)) n ν z =
          expU (Complex.I • ulfX S n U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1) ν z) *
            Vq (hS S) S.mT S.k U n ν z ∧
        ‖ulfX S n U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1) ν z‖ ≤ C * (2 * a) ∧
        ulfX S n U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1) ν z ∈ G.lieC := by
  obtain ⟨c₁, C, hc₁, hC, hDec⟩ := ulf_decomp G hGc hN h hh
  obtain ⟨c₂, hc₂, hLie⟩ := ulf_lieC G hGc hN h hh
  refine ⟨min c₁ c₂, C, lt_min hc₁ hc₂, hC, ?_⟩
  intro S hSh n hn U α₀ hU hα₀ a p hp hsmall ν z hb1 hb2
  have ha : 0 ≤ a := (mul_nonneg (WalkLocal.vectorBlockSpacing_pos _ 0).le (norm_nonneg _)).trans
    (hp.2 0 0).1.le
  have hPW : PlaqWith G S n (S.ef ⁻¹' S.Ω n) U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)
      (α₀ / 10) (2 * a) :=
    plaqWith_change (plaqWith_of_regular hG S hn hU hα₀ hp.2) fun μ x =>
      (GaugeGroup.lieCSubmodule hG).smul_mem _ (hp.1 μ x).1
  obtain ⟨hdec, hXn, -⟩ := hDec S hSh n hn.le (S.ef ⁻¹' S.Ω n) U hU.1
    (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1) (α₀ / 10) (2 * a) (by positivity) (by positivity)
    (hsmall.trans_le (min_le_left _ _)) hPW ν z hb1 hb2
  exact ⟨hdec, hXn, hLie S hSh n hn.le _ U hU.1 _ (α₀ / 10) (2 * a) (by positivity) (by positivity)
    (hsmall.trans_le (min_le_right _ _)) hPW ν z hb1 hb2⟩

/-- **The axial gauge of the background at a bond of `𝖼(𝒪)`** (the construction of `step_bond_data`, with the bound
at every bond kept): `V^{(n)} = Mⁿ(U)` satisfies `(V^{(n)})^{u_c} = e^{iA}` on the bonds of `B¹(c)` with
`‖A(b)‖ ≤ (π/2)√N·3L·2α₀`, `u_c = axialU (gExt V^{(n)}) c₋` with values in `G` on `B¹(c)` and `u_c(c₋) = id`. -/
theorem step_bond_axial [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) (U : Config N (SequenceAverages.N0 S))
    {ε α₀ rA : ℝ} (hRegional : RetainedRegionalRegularAverages.RegionalAveragesAt G (hS S) ε)
    (hax : AxialGaugeAt G rA) (hU : RetainedGauge.RegularField S hG U α₀) (hα₀ : 0 ≤ α₀)
    (hαε : (S.L : ℝ) ^ 2 * α₀ ≤ ε) (hαA : Real.sqrt N * (3 * Lr (hS S)) * (2 * α₀) ≤ rA)
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM) {n : ℕ} (hn : n < S.k) (c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)))
    (hc : c ∈ cO S n) :
    ∃ A : Form1 N (nn (hS S) S.mT S.k n),
      (∀ ν z, BondBc (cm (hS S) S.mT S.k n c) (hS S) c.1 ν z →
        A ν z ∈ G.lie ∧ ‖A ν z‖ ≤ Real.pi / 2 * (Real.sqrt N * (3 * Lr (hS S)) * (2 * α₀)) ∧
        ((RetainedGauge.averaged S U n).gauge
          (axialU (gExt G (RetainedGauge.averaged S U n)) (cm (hS S) S.mT S.k n c) (hS S))) ν z =
            expU (Complex.I • A ν z)) ∧
      (∀ z, InBc (cm (hS S) S.mT S.k n c) (hS S) c.1 z →
        axialU (gExt G (RetainedGauge.averaged S U n)) (cm (hS S) S.mT S.k n c) (hS S) z ∈ G.carrier) ∧
      axialU (gExt G (RetainedGauge.averaged S U n)) (cm (hS S) S.mT S.k n c) (hS S)
        (cm (hS S) S.mT S.k n c) = 1 := by
  obtain ⟨hL, hP⟩ := step_box_regular S hG U hRegional hU hα₀ hαε hRM hn c.2 c.1 hc
  have hP' := gExt_plaquettes (G := G) hL hP
  obtain ⟨A, hA, hu, hu0, -⟩ := hax (gExt G (RetainedGauge.averaged S U n)) (gExt_isG G _)
    (cm (hS S) S.mT S.k n c) c.1 (2 * α₀) (four_h_le_nn S hn) (by linarith) hP' hαA
  refine ⟨A, fun ν z hz => ⟨(hA ν z hz).1, (hA ν z hz).2.1, ?_⟩, hu, hu0⟩
  have e : ((RetainedGauge.averaged S U n).gauge
      (axialU (gExt G (RetainedGauge.averaged S U n)) (cm (hS S) S.mT S.k n c) (hS S))) ν z =
      ((gExt G (RetainedGauge.averaged S U n)).gauge
        (axialU (gExt G (RetainedGauge.averaged S U n)) (cm (hS S) S.mT S.k n c) (hS S))) ν z := by
    simp only [Config.gauge, gExt_eq (localGauge_pos hL (mem_twoBlocks hz.1) (mem_twoBlocks hz.2))]
  rw [e]
  exact (hA ν z hz).2.2

/-- **The hypothesis of `lem:unit-average-bond` at the pairs of (iii)**: for `U` regular with `α₀`, a pair of
`PairDomain` with `a`, and `α₀`, `a` small, at every `c ∈ 𝖼(𝒪)` the configuration `V^{(n)} = Mⁿ(e^{ia₀A'}U)` satisfies
the bond hypothesis for `G` with the background gauge `u_c` (`step_bond_axial`) and the exponent
`Ψ(Ad_{u_c}X, A_c)`, `X` the exponent of `step_decomp`: on the bonds of `B¹(c)`, `V^{(n)} = e^{iX}Mⁿ(U)`
(`step_decomp`), `(e^{iX}Mⁿ(U))^{u_c} = e^{iΨ(Ad_{u_c}X, A_c)}` (`gauge_perturb`), and `Ψ(Ad_{u_c}X, A_c) ∈ 𝔤^c`
since `X ∈ 𝔤^c`, `u_c ∈ G`, `A_c ∈ 𝔤` (`psi_mem`). -/
theorem step_moved_bondHyp [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats) (hN : 1 ≤ N)
    (h : ℕ) (hh : 1 ≤ h) {rM : ℝ} (hrM : 0 < rM) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ}, n < S.k → 4 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ {U : Config N (SequenceAverages.N0 S)} {α₀ : ℝ}, RetainedGauge.RegularField S hG U α₀ → 0 ≤ α₀ → α₀ ≤ c →
      ∀ {a : ℝ} {p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)},
      p ∈ PairDomain hG (oldSeq S n) U a → a ≤ c →
      ∀ c' ∈ cO S n, ∃ A : Form1 N (nn (hS S) S.mT S.k n),
        (∀ ν z, BondBc (cm (hS S) S.mT S.k n c') (hS S) c'.1 ν z →
          (RetainedGauge.averaged S U n).gauge
              (axialU (gExt G (RetainedGauge.averaged S U n)) (cm (hS S) S.mT S.k n c') (hS S)) ν z =
            expU (Complex.I • A ν z) ∧
          ‖ulfX S n U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1) ν z‖ + ‖A ν z‖ ≤ 1 / 10) ∧
        BondHyp G (hS S) rM (cm (hS S) S.mT S.k n c') c'.1
          (Vq (hS S) S.mT S.k (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)) n)
          (axialU (gExt G (RetainedGauge.averaged S U n)) (cm (hS S) S.mT S.k n c') (hS S))
          (psiForm (cm (hS S) S.mT S.k n c') (hS S) c'.1
            (axialU (gExt G (RetainedGauge.averaged S U n)) (cm (hS S) S.mT S.k n c') (hS S)) A
            (ulfX S n U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1))) := by
  obtain ⟨rA, hrA, hax⟩ := exists_axialGaugeAt G hGc
  obtain ⟨ε, hε, hReg⟩ := RetainedRegionalRegularAverages.retained_regional_regular_averages G hGc h hh
  obtain ⟨cd, C, hcd, hC, hDec⟩ := step_decomp hG hGc hN h hh
  have hL := Lr_pos h
  have hsN : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  set s : ℝ := r0 h rM ^ 2 / (64 * Lr h ^ 3) with hsd
  have hs0 : 0 < s := by have := r0_pos (h := h) hrM; positivity
  have hs1 : s ≤ 1 / 2 ^ 14 := s_small hrM
  set K : ℝ := Real.sqrt N * (3 * Lr h) * 2 with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨min (min (ε / Lr h ^ 2) (rA / (K + 1))) (min (s / (2 * (K + 1))) (min (cd / 3) (s / (4 * (C + 1))))),
    lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (lt_min (by positivity) (by positivity))),
    ?_⟩
  intro S hSh n hn hRM U α₀ hU hα₀ hα₀c a p hp hac c' hc'
  subst hSh
  have hLS : (S.L : ℝ) = Lr (hS S) := by simp only [Lr]; exact_mod_cast L_eq S
  have c1 : α₀ ≤ ε / Lr (hS S) ^ 2 := hα₀c.trans ((min_le_left _ _).trans (min_le_left _ _))
  have c2 : α₀ ≤ rA / (K + 1) := hα₀c.trans ((min_le_left _ _).trans (min_le_right _ _))
  have c3 : α₀ ≤ s / (2 * (K + 1)) := hα₀c.trans ((min_le_right _ _).trans (min_le_left _ _))
  have c4 : α₀ ≤ cd / 3 := hα₀c.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have c4' : a ≤ cd / 3 := hac.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have c5 : a ≤ s / (4 * (C + 1)) :=
    hac.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have ha : 0 ≤ a := (mul_nonneg (WalkLocal.vectorBlockSpacing_pos _ 0).le (norm_nonneg _)).trans (hp.2 0 0).1.le
  have hαε : (S.L : ℝ) ^ 2 * α₀ ≤ ε := by
    rw [hLS]; have := (le_div_iff₀ (by positivity)).1 c1; linarith
  have hαA : Real.sqrt N * (3 * Lr (hS S)) * (2 * α₀) ≤ rA := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < K + 1)).1 c2
    nlinarith
  have hαs : Real.pi / 2 * (Real.sqrt N * (3 * Lr (hS S)) * (2 * α₀)) ≤ s := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (K + 1))).1 c3
    have hπ := Real.pi_lt_four
    nlinarith [mul_nonneg hK0 hα₀]
  have hXs : C * (2 * a) ≤ s / 2 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (C + 1))).1 c5
    nlinarith [mul_nonneg hC ha]
  obtain ⟨A, hA, hu, hu0⟩ := step_bond_axial hG S U hReg hax hU hα₀ hαε hαA hRM hn c' hc'
  have hsm : α₀ / 10 + 2 * a < cd := by linarith
  have hDec' := fun ν z (hz : BondBc (cm (hS S) S.mT S.k n c') (hS S) c'.1 ν z) =>
    hDec S rfl hn hU hα₀ hp hsm ν z (blockN_inBc_omega S hn hRM hc' hz.1) (blockN_inBc_omega S hn hRM hc' hz.2)
  refine ⟨A, fun ν z hz => ⟨(hA ν z hz).2.2, ?_⟩, (four_h_le_nn S hn).trans' (by omega), fun z hz => hu z hz,
    hu0, fun ν z hz => ?_, ?_, fun ν z hz => ?_⟩
  · have h1 := (hDec' ν z hz).2.1.trans hXs
    have h2 := (hA ν z hz).2.1.trans hαs
    have hs1' : s ≤ 1 / 16384 := by norm_num at hs1; exact hs1
    linarith
  · obtain ⟨-, hXn, hXl⟩ := hDec' ν z hz
    rw [psiForm_of_bond hz]
    refine psi_mem hG (CoreLean.GaugeGroup.Ad_mem_lieC_of_mem (hu z hz.1) hXl) (CoreLean.GaugeGroup.lie_subset_lieC (hA ν z hz).1) ?_
    rw [GaugeGroup.opNorm_Ad (hu z hz.1)]
    have := (hA ν z hz).2.1.trans hαs
    have hs1' : s ≤ 1 / 16384 := by norm_num at hs1; exact hs1
    linarith [hXn.trans hXs]
  · have htwo : 2 * s = r0 (hS S) rM ^ 2 / (32 * Lr (hS S) ^ 3) := by rw [hsd]; field_simp; ring
    rw [← htwo]
    refine normC_le_of_bonds (by positivity) fun ν z hz => ?_
    rw [psiForm_of_bond hz]
    refine psi_small_bound hs0.le hs1 ?_ ((hA ν z hz).2.1.trans hαs)
    rw [GaugeGroup.opNorm_Ad (hu z hz.1)]
    exact (hDec' ν z hz).2.1.trans hXs
  · obtain ⟨hdec, hXn, -⟩ := hDec' ν z hz
    rw [psiForm_of_bond hz]
    refine gauge_perturb hdec (hA ν z hz).2.2 ?_
    rw [GaugeGroup.opNorm_Ad (hu z hz.1)]
    have := (hA ν z hz).2.1.trans hαs
    linarith [Real.log_two_gt_d9]

/-! ### The coordinate setting at a pair, and the form at the pair as the form of the setting -/

section PairSetting

variable [NeZero N] {G : GaugeGroup N}

/-- **`C B̃ ∈ 𝔤^c` for `B̃ ∈ 𝔤^c` at every coordinate setting**: `C B̃ = B̃|_{𝖻'^*} − hLQ̃(B̃|_{𝖻'^*})`, and `LQ̃` and
`(Lq_c)⁻¹` preserve `𝔤^c` under the bond hypothesis at every `c ∈ 𝖼'` (`LQt_mem_lieC`, `sigma_hmap_mem_lieC`); no
reality of `V^{ref}` enters. -/
lemma Cmap_mem_lieC {h m k j : ℕ} {rM : ℝ} (σ : CoordSetting G (r0 h rM) h m k j) (hh : 1 ≤ h) (hm : 1 ≤ m)
    (hj : j < k) (hG : G.LieInput) (hGc : IsClosed G.mats) {r : ℝ} (hr : 0 < r)
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrM : 0 < rM) {B : Form1 N (nn h m k j)} (hB : ∀ ν z, B ν z ∈ G.lieC) :
    ∀ ν z, σ.Cmap B ν z ∈ G.lieC := by
  classical
  have hRs : ∀ ν z, σ.restrictStar B ν z ∈ G.lieC := fun ν z => by
    unfold CoordSetting.restrictStar; split_ifs
    · exact hB ν z
    · exact (GaugeGroup.lieCSubmodule hG).zero_mem
  have h1 := sigma_hmap_mem_lieC σ hh hm hj hG hGc hr hLog hrM (D := fun c =>
    ((2 * h + 1 : ℕ) : ℂ) • σ.Qt (σ.restrictStar B) c) fun c hc =>
      LQt_mem_lieC (coordBondHyp σ hh hm hj hc) hG hGc hr hLog hrM hRs
  intro ν z
  simp only [CoordSetting.Cmap, Pi.sub_apply]
  exact (GaugeGroup.lieCSubmodule hG).sub_mem (hRs ν z) (h1 ν z)

open Classical in
/-- **The coordinate setting of a configuration `V` of `T^{(n)}` with bond hypotheses at the bonds of `𝖼(𝒪)`**:
`c' = 𝖼(𝒪)`, `b' = bOext` (`𝖻(𝒪)` and the bonds of the blocks `B¹(c)`, so that `f' = ∅` and the fixed field is not
constrained), `V^{ref} = V`, and `u_c`, `A_c` the data of the bond hypotheses. -/
def stepSetting (S : SeqDom) (n : ℕ) (hn : n < S.k) {rM : ℝ} (V : Config N (nn (hS S) S.mT S.k n))
    (u : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) → Site (nn (hS S) S.mT S.k n) → GLN)
    (A : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) → Form1 N (nn (hS S) S.mT S.k n))
    (H : ∀ c ∈ cO S n, BondHyp G (hS S) rM (cm (hS S) S.mT S.k n c) c.1 V (u c) (A c)) :
    CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n where
  cset := Finset.univ.filter (· ∈ cO S n)
  bset := Finset.univ.filter (· ∈ bOext S n)
  central_mem c hc := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact Or.inl (central_mem_bO S hn c hc)
  fixed := V
  fixed_G b hb := by
    exfalso
    obtain ⟨hb1, c, hc, hbc⟩ := hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb1 hc
    exact hb1 (Or.inr ⟨c, hc, hbc⟩)
  Vref := V
  Vref_fixed _ _ := rfl
  u := u
  A := A
  u_G c hc := (H c (by simpa using hc)).u_G
  u_cm c hc := (H c (by simpa using hc)).u0
  A_lieC c hc := (H c (by simpa using hc)).A_lieC
  A_small c hc := by
    have := (H c (by simpa using hc)).A_small
    rw [Lr_eq_real] at this
    exact this
  gauge_eq c hc := (H c (by simpa using hc)).gauge

lemma stepSetting_cset {S : SeqDom} {n : ℕ} {hn : n < S.k} {rM : ℝ} {V : Config N (nn (hS S) S.mT S.k n)}
    {u : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) → Site (nn (hS S) S.mT S.k n) → GLN}
    {A : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) → Form1 N (nn (hS S) S.mT S.k n)}
    {H : ∀ c ∈ cO S n, BondHyp G (hS S) rM (cm (hS S) S.mT S.k n c) c.1 V (u c) (A c)}
    (c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1))) :
    c ∈ (stepSetting S n hn V u A H).cset ↔ c ∈ cO S n := by
  classical
  unfold stepSetting
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma stepSetting_bset {S : SeqDom} {n : ℕ} {hn : n < S.k} {rM : ℝ} {V : Config N (nn (hS S) S.mT S.k n)}
    {u : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) → Site (nn (hS S) S.mT S.k n) → GLN}
    {A : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) → Form1 N (nn (hS S) S.mT S.k n)}
    {H : ∀ c ∈ cO S n, BondHyp G (hS S) rM (cm (hS S) S.mT S.k n c) c.1 V (u c) (A c)}
    (b : Fin 4 × Site (nn (hS S) S.mT S.k n)) :
    b ∈ (stepSetting S n hn V u A H).bset ↔ b ∈ bOext S n := by
  classical
  unfold stepSetting
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- `𝖻^*(𝒪) ⊆ b'^*` for the setting of the step. -/
lemma bStarO_sub_stepSetting {S : SeqDom} {n : ℕ} {hn : n < S.k} {rM : ℝ} {V : Config N (nn (hS S) S.mT S.k n)}
    {u : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) → Site (nn (hS S) S.mT S.k n) → GLN}
    {A : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) → Form1 N (nn (hS S) S.mT S.k n)}
    {H : ∀ c ∈ cO S n, BondHyp G (hS S) rM (cm (hS S) S.mT S.k n c) c.1 V (u c) (A c)}
    {b : Fin 4 × Site (nn (hS S) S.mT S.k n)} (hb : b ∈ bStarO S n) :
    b ∈ (stepSetting S n hn V u A H).bStar := by
  obtain ⟨hb1, hb2⟩ := hb
  show b ∈ (stepSetting S n hn V u A H).bset ∧ b ∉ (stepSetting S n hn V u A H).central
  refine ⟨(stepSetting_bset b).2 (Or.inl hb1), ?_⟩
  rintro ⟨c, hc, rfl⟩
  exact hb2 ⟨c, (stepSetting_cset c).1 hc, rfl⟩

omit [NeZero N] in
/-- The restriction to `b'^*` does not change a form concentrated on a bond of `b'^*`. -/
lemma restrictStar_deltaB_of_mem {h m k j : ℕ} {rM : ℝ} (σ : CoordSetting G (r0 h rM) h m k j)
    {b : Fin 4 × Site (nn h m k j)} (hb : b ∈ σ.bStar) (Z : Mat) : σ.restrictStar (deltaB b Z) = deltaB b Z := by
  classical
  funext ν z
  unfold CoordSetting.restrictStar
  split_ifs with h'
  · rfl
  · simp only [deltaB_apply]
    split_ifs with h2
    · obtain ⟨rfl, rfl⟩ := h2
      exact absurd hb h'
    · rfl

omit [NeZero N] in
/-- The restriction to `𝖻^*(𝒪)` does not change a form concentrated on a bond of `𝖻^*(𝒪)`. -/
lemma restrictStarV_deltaB {S : SeqDom} {n : ℕ} {b : Fin 4 × Site (nn (hS S) S.mT S.k n)} (hb : b ∈ bStarO S n)
    (Z : Mat) : restrictStarV S n (deltaB b Z) = deltaB b Z := by
  classical
  funext ν z
  unfold restrictStarV
  split_ifs with h'
  · rfl
  · simp only [deltaB_apply]
    split_ifs with h2
    · obtain ⟨rfl, rfl⟩ := h2
      exact absurd hb h'
    · rfl

/-- **`C` of the setting of the step is `C` at `V`** on the forms concentrated on a bond of `𝖻^*(𝒪)`. -/
lemma stepSetting_Cmap_deltaB {S : SeqDom} {n : ℕ} {hn : n < S.k} {rM : ℝ} {V : Config N (nn (hS S) S.mT S.k n)}
    {u : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) → Site (nn (hS S) S.mT S.k n) → GLN}
    {A : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) → Form1 N (nn (hS S) S.mT S.k n)}
    {H : ∀ c ∈ cO S n, BondHyp G (hS S) rM (cm (hS S) S.mT S.k n c) c.1 V (u c) (A c)}
    {b : Fin 4 × Site (nn (hS S) S.mT S.k n)} (hb : b ∈ bStarO S n) (Z : Mat) :
    (stepSetting S n hn V u A H).Cmap (deltaB b Z) = CmapV S n V (deltaB b Z) := by
  simp only [CoordSetting.Cmap, CmapV, restrictStar_deltaB_of_mem _ (bStarO_sub_stepSetting hb),
    restrictStarV_deltaB hb]
  rfl

/-- **The fields of the setting of the step vanish off `𝖻(𝒪)`**: `CB̃ = B̃ − hLQ̃B̃` for `B̃` concentrated on a bond of
`𝖻^*(𝒪)`, and `h` takes values on the central bonds `b₀(c)`, `c ∈ 𝖼(𝒪)`, which lie in `𝖻(𝒪)` (`central_mem_bO`). -/
lemma stepSetting_Cmap_zero_off {S : SeqDom} {n : ℕ} {hn : n < S.k} {rM : ℝ}
    {V : Config N (nn (hS S) S.mT S.k n)}
    {u : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) → Site (nn (hS S) S.mT S.k n) → GLN}
    {A : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) → Form1 N (nn (hS S) S.mT S.k n)}
    {H : ∀ c ∈ cO S n, BondHyp G (hS S) rM (cm (hS S) S.mT S.k n c) c.1 V (u c) (A c)}
    {b : Fin 4 × Site (nn (hS S) S.mT S.k n)} (hb : b ∈ bStarO S n) (Z : Mat) {ν : Fin 4}
    {z : Site (nn (hS S) S.mT S.k n)} (hνz : (ν, z) ∉ bO S n) :
    (stepSetting S n hn V u A H).Cmap (deltaB b Z) ν z = 0 := by
  classical
  rw [stepSetting_Cmap_deltaB hb Z]
  simp only [CmapV, restrictStarV_deltaB hb, Pi.sub_apply, hmapV, Finset.sum_apply, deltaB_apply]
  rw [if_neg, Finset.sum_eq_zero, sub_zero]
  · intro c hc
    rw [if_neg]
    rintro ⟨rfl, rfl⟩
    exact hνz (central_mem_bO S hn c (by simpa using hc))
  · rintro ⟨rfl, rfl⟩
    exact hνz hb.1

variable (hG : G.LieInput)

/-- **The coordinates of `𝖻^*(Λ)` read from the step as coordinates of a setting** with `𝖻^*(𝒪) ⊆ b'^*`. -/
def idxOEmb {S : SeqDom} {n : ℕ} {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (hσ : ∀ b ∈ bStarO S n, b ∈ σ.bStar) (Λ : Set (Tor (ellT S.L S.mT))) (i : IdxO hG S n Λ) :
    Idx hG S n σ Λ :=
  (⟨i.1.1, by
    classical
    have hi := i.1.2
    simp only [bStarOL, bStarL, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨hσ _ hi.1, hi.2⟩⟩, i.2)

omit [NeZero N] in
lemma mem_bStarO_of_idxO {S : SeqDom} {n : ℕ} {Λ : Set (Tor (ellT S.L S.mT))} (i : IdxO hG S n Λ) :
    i.1.1 ∈ bStarO S n := by
  classical
  have hi := i.1.2
  simp only [bStarOL, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact hi.1

/-- **The entries of `GamV` are those of `GamC` of the setting of the step**: the fields of the coordinates are the
same, `C` agrees on them (`stepSetting_Cmap_deltaB`), and `h`, `C̃^{(2)}`, `𝐆^{(2)}` are read from `V^{ref} = V`. -/
theorem GamV_eq_GamC_stepSetting {S : SeqDom} {n : ℕ} (hn : n < S.k) {rM : ℝ} (V : Config N (nn (hS S) S.mT S.k n))
    (u : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) → Site (nn (hS S) S.mT S.k n) → GLN)
    (A : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) → Form1 N (nn (hS S) S.mT S.k n))
    (H : ∀ c ∈ cO S n, BondHyp G (hS S) rM (cm (hS S) S.mT S.k n c) c.1 V (u c) (A c))
    (ΩD : Set (Tor (ellT S.L S.mT))) (U' : Config N (SequenceAverages.N0 (oldSeq S n)))
    (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) (Λ : Set (Tor (ellT S.L S.mT))) (i j : IdxO hG S n Λ) :
    GamV hG S n ΩD U' J V Λ i j =
      GamC hG S n ΩD U' J (stepSetting S n hn V u A H) Λ
        (idxOEmb hG (stepSetting S n hn V u A H) (fun _ hb => bStarO_sub_stepSetting hb) Λ i)
        (idxOEmb hG (stepSetting S n hn V u A H) (fun _ hb => bStarO_sub_stepSetting hb) Λ j) := by
  have hi : (stepSetting S n hn V u A H).Cmap (fld hG S n (stepSetting S n hn V u A H) Λ
      (idxOEmb hG (stepSetting S n hn V u A H) (fun _ hb => bStarO_sub_stepSetting hb) Λ i)) =
      CmapV S n V (fldO hG S n Λ i) := stepSetting_Cmap_deltaB (mem_bStarO_of_idxO hG i) _
  have hj : (stepSetting S n hn V u A H).Cmap (fld hG S n (stepSetting S n hn V u A H) Λ
      (idxOEmb hG (stepSetting S n hn V u A H) (fun _ hb => bStarO_sub_stepSetting hb) Λ j)) =
      CmapV S n V (fldO hG S n Λ j) := stepSetting_Cmap_deltaB (mem_bStarO_of_idxO hG j) _
  simp only [GamV, GamC, hi, hj]
  rfl

/-- **The form at a configuration of the old sequence is that at its truncation to the collar of `Ω_D`**: the
operators `G₁`, `H₁` of the Dirichlet domain `Ω_D` and the layer inverse read the configuration on the bonds whose
first end lies within the distance `1` of `Ω_D` only (`retained_pair_operator_locality`, `Qseq_local'`), where
`e^{iX}U` and `e^{i truncD X}U` agree (`truncD_of_mem`). -/
theorem GamV_truncD (S : SeqDom) (n : ℕ) (ΩD : Set (Tor (ellT S.L S.mT))) (hW : (oldSeq S n).IsWide ΩD)
    (hm : 2 ≤ S.mM) (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) (X J : Form1 N (SequenceAverages.N0 (oldSeq S n)))
    (V : Config N (nn (hS S) S.mT S.k n)) (Λ : Set (Tor (ellT S.L S.mT))) :
    GamV hG S n ΩD (AverageHolo.moveC U X) J V Λ =
      GamV hG S n ΩD (AverageHolo.moveC U (SFBounds.truncD (oldSeq S n) ((oldSeq S n).ef ⁻¹' ΩD) X)) J V Λ := by
  classical
  set D := (oldSeq S n).ef ⁻¹' ΩD with hDdef
  set U₁ := AverageHolo.moveC U X with hU₁
  set U₂ := AverageHolo.moveC U (SFBounds.truncD (oldSeq S n) D X) with hU₂
  have hWide := (WalkLocal.retained_landau_wide_domain_conditions (S := oldSeq S n) ΩD hW).1
  have hV : ∀ i x, x ∈ SFBounds.nearD (oldSeq S n) D → U₁ i x = U₂ i x := fun i x hx => by
    simp only [hU₁, hU₂, AverageHolo.moveC, SFBounds.truncD_of_mem hx]
  obtain ⟨-, -, -, -, -, -, -, -, hG1, hH1, -⟩ :=
    WalkLocal.retained_pair_operator_locality (S := oldSeq S n) hG ΩD U₁ U₂ J J hWide hm hRM hV
      (fun _ _ _ => rfl)
  have hn := SFBounds.hn_of_mM (oldSeq S n) hm
  have hD : ∀ x, (oldSeq S n).ef x ∈ (oldSeq S n).Ω 1 → x ∈ D := fun x hx =>
    hWide x x hx (by rw [SFBounds.dinf_self'']; omega)
  have hQ := SFBounds.Qseq_local' (S := oldSeq S n) hRM hn hD hWide (U := U₁) (U' := U₂) fun i x hx _ =>
    hV i x (SFBounds.mem_nearD_of_mem hx)
  have hStar := SFBounds.QseqStar_local hQ
  have hInv : ∀ F, WalkLocal.retainedLayerInverseL (S := oldSeq S n) hG ΩD U₁ F =
      WalkLocal.retainedLayerInverseL (S := oldSeq S n) hG ΩD U₂ F := by
    intro F
    have hK : WalkLocal.retainedLayerGreenKernel (S := oldSeq S n) hG (ΩD := ΩD) U₁ F =
        WalkLocal.retainedLayerGreenKernel (S := oldSeq S n) hG (ΩD := ΩD) U₂ F := by
      funext c p
      unfold WalkLocal.retainedLayerGreenKernel
      rw [hQ, hStar]
    unfold WalkLocal.retainedLayerInverseL WalkLocal.retainedLayerGreenSolve
    rw [hK]
  have hF : firstOp hG S n ΩD U₁ J = firstOp hG S n ΩD U₂ J := by
    unfold firstOp
    rw [hG1, hInv]
  funext i j
  simp only [GamV, unitBilV, hF, hH1]

end PairSetting

/-- **`B̃` at a moved background**: if on the bonds of the block `B(y)` a configuration `W` is `e^{iX}V` and a unitary
gauge `u` brings `V` to `e^{iA}`, with `‖X‖ ≤ (2¹⁹h)⁻¹` and `‖A‖ ≤ (2¹⁸h)⁻¹` there, then `W^u = e^{iΨ(Ad_uX, A)}` on
these bonds with `‖Ψ(Ad_uX, A)‖ ≤ (2¹⁷h)⁻¹` (`gauge_perturb`, `psi_small_bound`), and
`‖B̃_W(y, x)B‖ ≤ (4h + 2¹⁶h)‖1_{B(y)}B‖` (`norm_Btil_gauged_le`). -/
lemma norm_Btil_moved_le [NeZero N] {n : ℕ} [NeZero n] {h : ℕ} (hh : 1 ≤ h) (hn : 4 * h + 2 ≤ n) (V W : Config N n)
    (u : Site n → GLN) (hu : ∀ z, ((u z : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (y : Site n) (A X : Form1 N n)
    (hgauge : ∀ μ z, Bm y h z → Bm y h (z + unit n μ) → V.gauge u μ z = expU (Complex.I • A μ z))
    (hdec : ∀ μ z, Bm y h z → Bm y h (z + unit n μ) → W μ z = expU (Complex.I • X μ z) * V μ z)
    (hX : ∀ μ z, Bm y h z → Bm y h (z + unit n μ) → ‖X μ z‖ ≤ 1 / (2 ^ 19 * h))
    (hA : ∀ μ z, Bm y h z → Bm y h (z + unit n μ) → ‖A μ z‖ ≤ 1 / (2 ^ 18 * h)) (x : BlockPaths.Pts h)
    (B : Form1 N n) :
    ‖Btil W y h x B‖ ≤ (4 * h + 2 ^ 16 * h) * ‖restP (Bm y h) B‖ := by
  classical
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  obtain ⟨A', hA'd⟩ : ∃ A' : Form1 N n, A' = fun ν z =>
      if Bm y h z ∧ Bm y h (z + unit n ν) then psi (Ad (u z) (X ν z)) (A ν z) else 0 := ⟨_, rfl⟩
  have hs0 : (0 : ℝ) ≤ 1 / (2 ^ 18 * h) := by positivity
  have hs1 : 1 / (2 ^ 18 * (h : ℝ)) ≤ 1 / 2 ^ 14 :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hhalf : 1 / (2 ^ 18 * (h : ℝ)) / 2 = 1 / (2 ^ 19 * h) := by field_simp
  have hbond : ∀ ν z, Bm y h z → Bm y h (z + unit n ν) → ‖Ad (u z) (X ν z)‖ ≤ 1 / (2 ^ 18 * h) / 2 := by
    intro ν z h1 h2
    rw [SupportCont.opNorm_Ad_unitary (hu z), hhalf]
    exact hX ν z h1 h2
  have hpsi : ∀ ν z, Bm y h z → Bm y h (z + unit n ν) →
      ‖psi (Ad (u z) (X ν z)) (A ν z)‖ ≤ 1 / (2 ^ 17 * h) := by
    intro ν z h1 h2
    have := psi_small_bound hs0 hs1 (hbond ν z h1 h2) (hA ν z h1 h2)
    have e : 2 * (1 / (2 ^ 18 * (h : ℝ))) = 1 / (2 ^ 17 * h) := by field_simp
    linarith
  have hA'norm : ‖A'‖ ≤ 1 / (2 ^ 17 * h) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν =>
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun z => ?_
    rw [hA'd]
    dsimp only
    split_ifs with hb
    · exact hpsi ν z hb.1 hb.2
    · rw [norm_zero]; positivity
  refine norm_Btil_gauged_le hh hn W u hu y x A' (fun μ z h1 h2 => ?_) hA'norm B
  have hpos : ‖Ad (u z) (X μ z)‖ + ‖A μ z‖ < Real.log 2 := by
    have e1 := hbond μ z h1 h2
    have e2 := hA μ z h1 h2
    have e4 : 1 / (2 ^ 18 * (h : ℝ)) / 2 ≤ 1 / 2 ^ 14 := by linarith
    have : (1 : ℝ) / 2 ^ 14 < 1 / 4 := by norm_num
    linarith [Real.log_two_gt_d9]
  have hA'v : A' μ z = psi (Ad (u z) (X μ z)) (A μ z) := by
    rw [hA'd]
    exact if_pos ⟨h1, h2⟩
  rw [show AverageHolo.moveC (RelativeAverage.oneC (N := N)) A' μ z = expU (Complex.I • A' μ z) by
    simp [AverageHolo.moveC, RelativeAverage.oneC], hA'v]
  exact gauge_perturb (hdec μ z h1 h2) (hgauge μ z h1 h2) hpos

/-- **The bound of `B̃` at `V^{(n)} = Mⁿ(e^{ia₀A'}U)`** (`lem:unit-maps`(ii) at the pairs of (iii)): for `U` regular with
`α₀`, a pair of `PairDomain` with `a`, `α₀`, `a` small, and a form `B` vanishing off `𝖻(𝒪)`,
`‖B̃(y, x)B‖ ≤ (4h + 2¹⁶h)‖1_{B(y)}B‖` for every block. If the block of `y` contains a bond of `𝖻(𝒪)`, then
`V^{(n)}` is a background gauge field near `y` (`near_gauge_step`: `(Mⁿ U)^u = e^{iA}` with `u` unitary and `A` small)
moved by the exponent `X` of `step_decomp` (the blocks of the sites of `B(y)` lie in `Ω_n`, `blockN_near_omega`), so
that `(V^{(n)})^u = e^{iΨ(Ad_uX, A)}` on the bonds of `B(y)` (`gauge_perturb`) with `‖Ψ‖ ≤ (2¹⁷h)⁻¹`, and
`norm_Btil_gauged_le` applies; otherwise `B̃(y, x)B = 0` (`Btil_zero_of_block`). -/
theorem Btil_bound_pair [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats) (hN : 1 ≤ N)
    (h : ℕ) (hh1 : 1 ≤ h) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (S : SeqDom), hS S = h → ∀ {U : Config N (SequenceAverages.N0 S)} {α₀ ε ε₂ : ℝ},
      RetainedRegionalRegularAverages.RegionalPlaqAveragesAt G (hS S) ε →
      RetainedRegionalRegularAverages.RegionalAveragesAt G (hS S) ε₂ →
      RetainedGauge.RegularField S hG U α₀ → 0 ≤ α₀ → α₀ ≤ ε → (S.L : ℝ) ^ 2 * α₀ ≤ ε₂ →
      4 * S.L ≤ S.R * S.L ^ S.mM → (5 : ℝ) * S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      ∀ {n : ℕ}, n < S.k → 4 * hS S + 8 ≤ nn (hS S) S.mT S.k n → α₀ ≤ c₀ →
      ∀ {a : ℝ} {p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)},
      p ∈ PairDomain hG (oldSeq S n) U a → a ≤ c₀ →
      ∀ B : Form1 N (nn (hS S) S.mT S.k n), (∀ σ z, (σ, z) ∉ bO S n → B σ z = 0) →
      ∀ w x, ‖Btil (Vq (hS S) S.mT S.k (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)) n)
          (up (hS S) S.mT S.k n w) (hS S) x B‖ ≤
        (4 * hS S + 2 ^ 16 * hS S) * ‖restP (Bm (up (hS S) S.mT S.k n w) (hS S)) B‖ := by
  classical
  obtain ⟨rA, hrA, hng⟩ := near_gauge_step hG hGc
  obtain ⟨cd, C, hcd, hC, hDec⟩ := step_decomp hG hGc hN h hh1
  set K₀ : ℝ := Real.sqrt N * (6 * h + 5) with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh1
  have hm₁ : (0 : ℝ) < 1 / (2 ^ 18 * h) := by positivity
  have hm₂ : (0 : ℝ) < 1 / (2 ^ 19 * h) := by positivity
  refine ⟨min (min (rA / (2 * K₀ + 1)) (1 / (2 ^ 18 * h) / (Real.pi * K₀ + 1)))
    (min (cd / 3) (1 / (2 ^ 19 * h) / (2 * (C + 1)))), by positivity, ?_⟩
  intro S hSh U α₀ ε ε₂ hReg hReg2 hU hα₀ hαε hαε₂ hRM4 hRM5 n hn hn8 hαc a p hp hac B hB0 w x
  subst hSh
  set W := Vq (hS S) S.mT S.k (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)) n with hW
  have hn2 : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := by omega
  have hR0 : 0 ≤ (4 * (hS S : ℝ) + 2 ^ 16 * hS S) * ‖restP (Bm (up (hS S) S.mT S.k n w) (hS S)) B‖ := by
    positivity
  by_cases hblk : ∃ ρ z, Bm (up (hS S) S.mT S.k n w) (hS S) z ∧
      Bm (up (hS S) S.mT S.k n w) (hS S) (z + unit _ ρ) ∧ (ρ, z) ∈ bO S n
  · obtain ⟨ρ, z, hz1, hz2, hzb⟩ := hblk
    set y := up (hS S) S.mT S.k n w with hy
    have hsp := Lattices.sp_pos (k := S.k) S.Lpos n
    have hBmb : ∀ z', Bm y (hS S) z' → ∀ σ, |((rep y (hS S) z' σ : ℤ) : ℝ)| ≤ (hS S : ℝ) := by
      intro z' hz' σ
      have h1 := hz' σ
      rw [abs_le]
      exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
    have hd : ∀ z', Bm y (hS S) z' →
        dist (RetainedGauge.levelPoint S n y) (RetainedGauge.levelPoint S n z') ≤
          (2 * (hS S : ℝ) + 1) * sp S.L S.k n := fun z' hz' => by
      have h1 := dist_ofs_le S hn.le y (rep y (hS S) z') (Nat.cast_nonneg _) (hBmb z' hz')
      rw [StraightExtension.ofs_rep, dist_comm] at h1
      nlinarith
    have hpt : ∃ Y ∈ S.Ω (n + 1), dist (RetainedGauge.levelPoint S n y) Y ≤ (2 * (hS S : ℝ) + 1) * sp S.L S.k n := by
      have hzb' : RetainedGauge.levelPoint S n z ∈ S.Ω (n + 1) ∨
          RetainedGauge.levelPoint S n (z + unit _ ρ) ∈ S.Ω (n + 1) := hzb
      rcases hzb' with h1 | h1
      · exact ⟨_, h1, hd z hz1⟩
      · exact ⟨_, h1, hd _ hz2⟩
    obtain ⟨Y, hY, hdY⟩ := hpt
    have hc1 : α₀ ≤ rA / (2 * K₀ + 1) := hαc.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hc2 : α₀ ≤ 1 / (2 ^ 18 * hS S) / (Real.pi * K₀ + 1) :=
      hαc.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hc3 : α₀ ≤ cd / 3 := hαc.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hc3' : a ≤ cd / 3 := hac.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hc4 : a ≤ 1 / (2 ^ 19 * hS S) / (2 * (C + 1)) := hac.trans ((min_le_right _ _).trans (min_le_right _ _))
    have ha : 0 ≤ a := (mul_nonneg (WalkLocal.vectorBlockSpacing_pos _ 0).le (norm_nonneg _)).trans
      (hp.2 0 0).1.le
    have hr : Real.sqrt N * (6 * hS S + 5) * (2 * α₀) ≤ rA := by
      have e := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * K₀ + 1)).1 hc1
      rw [← hK₀]
      nlinarith
    obtain ⟨u, A, hu, hgauge, hA⟩ := hng S hReg hReg2 hU hα₀ hαε hαε₂ hRM4 hRM5 hn hn8 hr y Y 0 hY hdY
    have hAm : ‖A‖ ≤ 1 / (2 ^ 18 * hS S) := by
      have e := (le_div_iff₀ (by positivity : (0 : ℝ) < Real.pi * K₀ + 1)).1 hc2
      have : Real.pi / 2 * (Real.sqrt N * (6 * hS S + 5) * (2 * α₀)) ≤ 1 / (2 ^ 18 * hS S) := by
        rw [← hK₀]
        nlinarith [Real.pi_pos, mul_nonneg hK₀0 hα₀]
      exact hA.trans this
    have hsm : α₀ / 10 + 2 * a < cd := by linarith
    have hXm : C * (2 * a) ≤ 1 / (2 ^ 19 * hS S) := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (C + 1))).1 hc4
      nlinarith [mul_nonneg hC ha]
    have hblkN : ∀ z', Bm y (hS S) z' → blockN S n z' ⊆ S.ef ⁻¹' S.Ω n := fun z' hz' => by
      refine blockN_near_omega S hn hRM4 hY ?_
      have h1 := hd z' hz'
      have h2 := dist_triangle (RetainedGauge.levelPoint S n z') (RetainedGauge.levelPoint S n y) Y
      rw [dist_comm] at h1
      have hh0' : (0 : ℝ) ≤ hS S := by positivity
      nlinarith
    -- on the bonds of the block, `W = e^{iX}Mⁿ(U)` and `(Mⁿ(U))^u = e^{iA}`
    refine norm_Btil_moved_le hh1 hn2 (RetainedGauge.averaged S U n) W u hu y A
      (ulfX S n U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)) (fun μ z' h1 h2 => ?_)
      (fun μ z' h1 h2 => (hDec S rfl hn hU hα₀ hp hsm μ z' (hblkN z' h1) (hblkN _ h2)).1)
      (fun μ z' h1 h2 => (hDec S rfl hn hU hα₀ hp hsm μ z' (hblkN z' h1) (hblkN _ h2)).2.1.trans hXm)
      (fun μ z' _ _ => (norm_le_pi_norm (A μ) z').trans ((norm_le_pi_norm A μ).trans hAm)) x B
    rw [hgauge μ z' (inE_of_bm hn8 0 h1) (inE_of_bm hn8 0 h2)]
    simp [AverageHolo.moveC, RelativeAverage.oneC]
  · rw [Btil_zero_of_block hn2 W (up (hS S) S.mT S.k n w) x B
      (fun ρ z h1 h2 => hB0 ρ z (fun hb => hblk ⟨ρ, z, h1, h2, hb⟩)), norm_zero]
    exact hR0

/-- `PairDomain` grows with its number. -/
lemma pairDomain_mono [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom}
    {U : Config N (SequenceAverages.N0 S)} {a a' : ℝ} (haa : a ≤ a') :
    PairDomain hG S U a ⊆ PairDomain hG S U a' := fun _ hp =>
  ⟨hp.1, fun μ x => ⟨(hp.2 μ x).1.trans_le haa, (hp.2 μ x).2.1.trans_le haa,
    fun ν => ((hp.2 μ x).2.2 ν).trans_le haa⟩⟩

/-- **The kernel bounds of the Landau theorem at the pairs of (iii)**: with the constants of the setting of (ii) (the
Landau theorem through the reblock to the block size `L^{m₁}` of `lem:plaquette-fields`), at a regular `U` with
`Mα₀ ≤ a'` and a pair of `PairDomain` with `a' ≤ a`, the pair `(e^{ia₀A'}U, 𝐉)` is regular on the wide class of the
block size `L^{m₁}` with the constants `(C_{pf}α₀, a', a' + L³α₀)` (`regCov_of_pairDomain`, the current of `U` by
`retained_critical_reference_current_norm`), and the layer kernel bound of `G₁` and the minimiser kernel bound of `H₁`
hold at `e^{i truncD(a₀A')}U` with the current `𝐉` (`landau_kernels_reblock_at`). -/
theorem pair_landau_kernels [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) :
    ∃ (M₁ R₁ : ℕ) (ϱ a δ BK : ℝ) (Bβ : ℝ → ℝ), 0 < a ∧ 0 < δ ∧ 0 ≤ BK ∧
    ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → M₁ ≤ S.L ^ S.mM →
      6 * S.L * R₁ * M₁ ≤ S.R * S.L ^ S.mM → ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)), (oldSeq S n).IsWide ΩD →
      (ΩD = Set.univ ∨ ∃ C : Set (Tor (ellT S.L S.mT)),
        C ⊆ Lattices.Lat (ellT S.L S.mT) (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k 0) ∧
        ΩD = ⋃ c ∈ C, Lattices.cell (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k 0) c) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 < α₀ → RetainedGauge.RegularField S hG U α₀ →
    ∀ {a' : ℝ}, ((S.L ^ S.mM : ℕ) : ℝ) * α₀ ≤ a' → a' ≤ a →
    ∀ p ∈ PairDomain hG (oldSeq S n) U a',
      WalkLocal.RetainedLandauLayerKernelBounds (S := oldSeq S n) hG ΩD
        (AverageHolo.moveC U (SFBounds.truncD (oldSeq S n) ((oldSeq S n).ef ⁻¹' ΩD)
          (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)))
        (WalkLocal.dirichletG1 (S := oldSeq S n) hG ΩD
          (AverageHolo.moveC U (SFBounds.truncD (oldSeq S n) ((oldSeq S n).ef ⁻¹' ΩD)
            (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1))) p.2) δ BK ∧
      WalkLocal.RetainedLandauMinimiserKernelBounds (S := oldSeq S n) (G := G) ΩD U
        (AverageHolo.moveC U (SFBounds.truncD (oldSeq S n) ((oldSeq S n).ef ⁻¹' ΩD)
          (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)))
        (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD
          (AverageHolo.moveC U (SFBounds.truncD (oldSeq S n) ((oldSeq S n).ef ⁻¹' ΩD)
            (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1))) p.2) δ BK Bβ ∧
      (∀ i x, WalkLocal.vectorBlockSpacing (oldSeq S n) x ^ 3 * ‖p.2 i x‖ ≤ a' + (S.L : ℝ) ^ 3 * α₀) ∧
      (∀ μ : SequenceIndex.LBond (oldSeq S n) → Mat, AnalyticAt ℂ
        (fun q : Form1 N (SequenceAverages.N0 (oldSeq S n)) × Form1 N (SequenceAverages.N0 (oldSeq S n)) =>
          firstOp hG S n ΩD
            (AverageHolo.moveC U (SFBounds.truncD (oldSeq S n) ((oldSeq S n).ef ⁻¹' ΩD) q.1)) q.2 μ)
        ((((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1), p.2)) ∧
      ∀ ν : SequenceIndex.LBond (oldSeq S n) → Mat, AnalyticAt ℂ
        (fun q : Form1 N (SequenceAverages.N0 (oldSeq S n)) × Form1 N (SequenceAverages.N0 (oldSeq S n)) =>
          WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD
            (AverageHolo.moveC U (SFBounds.truncD (oldSeq S n) ((oldSeq S n).ef ⁻¹' ΩD) q.1)) q.2 ν)
        ((((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1), p.2) := by
  have hL3 : 3 ≤ R₀.L := R₀.three_le_L
  set h := hS R₀ with hhdef
  have hLh : R₀.L = 2 * h + 1 := SequenceAverages.L_eq R₀
  have hh1 : 1 ≤ h := by omega
  obtain ⟨M₁L, R₁L, -, h21L, ϱL, hT⟩ := WalkLocal.retained_landau_operators R₀ G hGc hG hconn
    (ā₀ := 1) (cPair := 1) (c₄ := 1) (cRS := 1) (cDiv := 1) one_pos one_pos one_pos one_pos one_pos
  obtain ⟨a₂, δ, BK, ha₂, hδ, hBK, Bβ, hker⟩ := landau_kernels_reblock_at hG hT
  have hexL : ∃ m, M₁L ≤ R₀.L ^ m := ⟨M₁L, (Nat.lt_pow_self (by omega : 1 < R₀.L)).le⟩
  obtain ⟨m₁, R₁P, ρP, cBox, BBox, hmMin, hm₁2, h21P, hρP, hcBox, hBBox, -, hFields⟩ :=
    RetainedVariational.retained_plaquette_fields R₀ hG hGc hconn (Nat.find hexL)
  obtain ⟨c₅, B₂, a₇, B_H, C₆, a₈, B₅, -, -, -, -, -, -, -, hF⟩ := hFields
  obtain ⟨aQ, haQ, hQan⟩ := BlockFormDirichlet.LayerBump.Qseq_analyticAt_of_wide_regular G hGc R₀.L hL3
  set Lr' : ℝ := (R₀.L : ℝ) with hLr'
  have hLr0 : (0 : ℝ) < Lr' := by rw [hLr']; exact_mod_cast R₀.Lpos
  set Cpf : ℝ := RetainedVariational.retainedPlaquetteCoefficient R₀.L R₁P BBox with hCpf
  have hCpf1 : 1 ≤ Cpf := le_max_left _ _
  set bP : ℝ := (20 * Lr' + 3 * R₁P) * Lr' ^ m₁ * Lr' ^ 3 with hbP
  have hbP0 : 0 < bP := by rw [hbP]; positivity
  have hCL0 : 0 < Cpf + 2 + Lr' ^ 3 := by positivity
  have hCQ0 : 0 < Cpf + 1 := by positivity
  refine ⟨R₀.L ^ (m₁ + 3), max R₁L R₁P, max ϱL ρP,
    min (cBox / bP) (min (a₂ / (Cpf + 2 + Lr' ^ 3)) (min (aQ / (Cpf + 1)) 1)), δ, BK, Bβ,
    lt_min (div_pos hcBox hbP0) (lt_min (div_pos ha₂ hCL0) (lt_min (div_pos haQ hCQ0) one_pos)), hδ, hBK, ?_⟩
  intro S n hSL hn hMM hRM6 hϱ ΩD hW hcells U α₀ hα₀ hU a' hMα ha'a p hp
  have hLS : (S.L : ℝ) = Lr' := by rw [hLr']; exact_mod_cast hSL
  have hLpos : 0 < S.L := S.Lpos
  have hMM' : S.L ^ (m₁ + 3) ≤ S.L ^ S.mM := by rwa [← hSL] at hMM
  have hm₁M : m₁ ≤ S.mM := by have := S.le_mM_of_pow_le hMM'; omega
  have hM1S : M₁L ≤ S.L ^ m₁ := by
    rw [hSL]; exact (Nat.find_spec hexL).trans (Nat.pow_le_pow_right R₀.Lpos hmMin)
  have hRMm : 6 * S.L * max R₁L R₁P * S.L ^ m₁ ≤ S.R * S.L ^ S.mM :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hLpos (Nat.le_add_right m₁ 3))).trans
      (by rw [hSL] at hRM6 ⊢; exact hRM6)
  have hR1pos : 4 ≤ max R₁L R₁P := le_trans (by omega) (le_max_left _ _)
  have hRm : R₁L * S.L ^ m₁ ≤ S.R * S.L ^ S.mM := by
    calc R₁L * S.L ^ m₁ ≤ max R₁L R₁P * S.L ^ m₁ := Nat.mul_le_mul_right _ (le_max_left _ _)
      _ ≤ 6 * S.L * max R₁L R₁P * S.L ^ m₁ :=
          Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))
      _ ≤ _ := hRMm
  have hLm1 : 1 ≤ S.L ^ m₁ := Nat.one_le_pow _ _ hLpos
  have hRM4 : 4 * S.L ≤ S.R * S.L ^ S.mM := by
    have hbig : 6 * S.L * 4 * 1 ≤ 6 * S.L * max R₁L R₁P * S.L ^ m₁ :=
      Nat.mul_le_mul (Nat.mul_le_mul_left (6 * S.L) hR1pos) hLm1
    omega
  have hϱL : ϱL ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := (le_max_left _ _).trans hϱ
  have h10' : 10 * S.L ^ m₁ < S.L ^ S.mT := S.ten_mul_pow_lt_pow_mT hMM'
  have hWR := (isWide_reblock (oldSeq S n) m₁ hm₁M (WalkLocal.retained_base_cells (S := oldSeq S n) hm₁M) ΩD).2 hW
  have hDR := fun (hM' : 12 ≤ S.L ^ m₁) (hR' : 12 * S.L ≤ (WalkLocal.retainedBaseReblock (oldSeq S n) m₁ hm₁M
      (WalkLocal.retained_base_cells (S := oldSeq S n) hm₁M)).R) =>
    gridDirichlet_reblock (oldSeq S n) m₁ hm₁M hm₁M le_rfl (WalkLocal.retained_base_cells (S := oldSeq S n) hm₁M) hcells hM' hR'
  have hUold := regularField_oldSeq hG S n hU
  -- the numerics of the smallness
  have hM1 : (1 : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ hLpos
  have hα₀a : α₀ ≤ a' := le_trans (le_mul_of_one_le_left hα₀.le hM1) hMα
  have hLmα : (S.L : ℝ) ^ m₁ * α₀ ≤ a' := by
    have : (S.L : ℝ) ^ m₁ ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by
      push_cast; exact pow_le_pow_right₀ (by exact_mod_cast hLpos) hm₁M
    exact le_trans (mul_le_mul_of_nonneg_right this hα₀.le) hMα
  have ha'0 : 0 ≤ a' := hα₀.le.trans hα₀a
  have hab : a' ≤ cBox / bP := ha'a.trans (min_le_left _ _)
  have ha2 : a' ≤ a₂ / (Cpf + 2 + Lr' ^ 3) := ha'a.trans ((min_le_right _ _).trans (min_le_left _ _))
  set α' : ℝ := Cpf * α₀ with hα'
  set γ : ℝ := a' + (S.L : ℝ) ^ 3 * α₀ with hγd
  have hα'0 : 0 ≤ α' := by positivity
  have hγ0 : 0 ≤ γ := by positivity
  have hsm : (S.L : ℝ) ^ m₁ * α' + a' + γ ≤ a₂ := by
    have e1 : (S.L : ℝ) ^ m₁ * α' = Cpf * ((S.L : ℝ) ^ m₁ * α₀) := by rw [hα']; ring
    have e2 : (S.L : ℝ) ^ 3 * α₀ ≤ Lr' ^ 3 * a' := by rw [hLS]; exact mul_le_mul_of_nonneg_left hα₀a (by positivity)
    have e3 : Cpf * ((S.L : ℝ) ^ m₁ * α₀) ≤ Cpf * a' := mul_le_mul_of_nonneg_left hLmα (by positivity)
    have e4 := (le_div_iff₀ hCL0).1 ha2
    rw [e1, hγd]; nlinarith only [e2, e3, e4]
  have hbox : bP * α₀ ≤ cBox := by
    have := (le_div_iff₀ hbP0).1 (hα₀a.trans hab); linarith
  -- the reblock regularity (`lem:plaquette-fields`)
  have hFapp := hF (oldSeq S n) hSL hm₁M (by
      refine max_le ((le_max_right _ _).trans hϱ) ?_
      have : 6 * S.L * R₁P * S.L ^ m₁ ≤ S.R * S.L ^ S.mM :=
        le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_max_right _ _))) hRMm
      have hc : ((6 * S.L * R₁P * S.L ^ m₁ : ℕ) : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hc
      rw [hLS] at hc
      have e : (((oldSeq S n).R * (oldSeq S n).L ^ (oldSeq S n).mM : ℕ) : ℝ) = (S.R : ℝ) * Lr' ^ S.mM := by
        push_cast; rw [← hLS]; rfl
      rw [e]; linarith) h10'
  obtain ⟨-, hFU, -⟩ := hFapp
  have hRW0 := (hFU U α₀ hα₀ hUold hbox).1 _ le_rfl
  have transport : ∀ {R R' : SeqDom} (e : R = R') (V : Config N (SequenceAverages.N0 R)),
      R.toDomSeq.RegWide G m₁ V (Cpf * α₀) Set.univ true →
      R'.toDomSeq.RegWide G m₁ (cast (congrArg (fun F => Config N (SequenceAverages.N0 F)) e) V) (Cpf * α₀)
        Set.univ true := by
    intro R R' e V hV; cases e; exact hV
  have hRW := transport (Lattices.SeqDom.truncate_full (WalkLocal.retainedBaseReblock (oldSeq S n) m₁ hm₁M
    (WalkLocal.retained_base_cells (S := oldSeq S n) hm₁M))) U hRW0
  have hcU : cast (congrArg (fun F => Config N (SequenceAverages.N0 F))
      (Lattices.SeqDom.truncate_full (WalkLocal.retainedBaseReblock (oldSeq S n) m₁ hm₁M
        (WalkLocal.retained_base_cells (S := oldSeq S n) hm₁M)))) U = U := cast_eq _ _
  rw [hcU] at hRW
  have hReg : (WalkLocal.retainedBaseReblock (oldSeq S n) m₁ hm₁M
      (WalkLocal.retained_base_cells (S := oldSeq S n) hm₁M)).toDomSeq.RegWide G m₁ U α' Set.univ :=
    fun j hj c s hc hZ => by
      obtain ⟨u, A, h1, h2, h3, -⟩ := hRW j hj c s hc hZ
      exact ⟨u, A, h1, h2, h3, fun h' => by cases h'⟩
  -- the current of the pair
  have hJU := WalkLocal.retained_critical_reference_current_norm (S := oldSeq S n) hG U hUold hRM4
  have hJγ : ∀ i x, WalkLocal.vectorBlockSpacing (oldSeq S n) x ^ 3 * ‖p.2 i x‖ ≤ γ := by
    intro i x
    have h1 : WalkLocal.vectorBlockSpacing (oldSeq S n) x ^ 3 *
        ‖p.2 i x - current (PairConcrete.aC (oldSeq S n)) hG U i x‖ < a' := (hp.2 i x).2.1
    have h2 : WalkLocal.vectorBlockSpacing (oldSeq S n) x ^ 3 *
        ‖current (PairConcrete.aC (oldSeq S n)) hG U i x‖ ≤ (S.L : ℝ) ^ 3 * α₀ := hJU i x
    have hv : 0 ≤ WalkLocal.vectorBlockSpacing (oldSeq S n) x ^ 3 := by
      have := WalkLocal.vectorBlockSpacing_pos (oldSeq S n) x; positivity
    calc WalkLocal.vectorBlockSpacing (oldSeq S n) x ^ 3 * ‖p.2 i x‖
        ≤ WalkLocal.vectorBlockSpacing (oldSeq S n) x ^ 3 *
            (‖current (PairConcrete.aC (oldSeq S n)) hG U i x‖ +
              ‖p.2 i x - current (PairConcrete.aC (oldSeq S n)) hG U i x‖) :=
          mul_le_mul_of_nonneg_left (norm_le_norm_add_norm_sub' _ _) hv
      _ = WalkLocal.vectorBlockSpacing (oldSeq S n) x ^ 3 * ‖current (PairConcrete.aC (oldSeq S n)) hG U i x‖ +
            WalkLocal.vectorBlockSpacing (oldSeq S n) x ^ 3 *
              ‖p.2 i x - current (PairConcrete.aC (oldSeq S n)) hG U i x‖ := by ring
      _ ≤ (S.L : ℝ) ^ 3 * α₀ + a' := add_le_add h2 h1.le
      _ = γ := by rw [hγd]; ring
  obtain ⟨hL1, hMin, hanG, hanH, hK1⟩ := hker (oldSeq S n) m₁ hm₁M hSL hM1S hRm hϱL h10' ΩD hWR hDR U α' hα'0
    hU.1 hReg (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1) p.2 a' γ ha'0 hγ0
    (regCov_of_pairDomain hG S n hp) (fun i x => (GaugeGroup.lieCSubmodule hG).smul_mem _ (hp.1 i x).1)
    (fun i x => (hp.1 i x).2) hJγ hsm
  -- the averages at the moving background, through the reblock (`Qseq_analyticAt_of_wide_regular`)
  have hcov := regCov_of_pairDomain hG S n hp
  have hR21 : 21 * (WalkLocal.retainedBaseReblock (oldSeq S n) m₁ hm₁M
      (WalkLocal.retained_base_cells (S := oldSeq S n) hm₁M)).L ≤ (WalkLocal.retainedBaseReblock (oldSeq S n) m₁
        hm₁M (WalkLocal.retained_base_cells (S := oldSeq S n) hm₁M)).R := by
    show 21 * S.L ≤ S.R * S.L ^ (S.mM - m₁)
    have hLpos' : 0 < S.L ^ m₁ := pow_pos S.Lpos _
    have e : S.R * S.L ^ S.mM = S.R * S.L ^ (S.mM - m₁) * S.L ^ m₁ := by
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hm₁M]
    have h1 : R₁L ≤ S.R * S.L ^ (S.mM - m₁) := by
      rw [e] at hRm; exact le_of_mul_le_mul_right hRm hLpos'
    have h2 : 21 * S.L ≤ R₁L := by rw [hSL]; exact h21L
    omega
  have hQsm : (S.L : ℝ) ^ m₁ * α' + a' ≤ aQ := by
    have e1 : (S.L : ℝ) ^ m₁ * α' = Cpf * ((S.L : ℝ) ^ m₁ * α₀) := by rw [hα']; ring
    have e3 : Cpf * ((S.L : ℝ) ^ m₁ * α₀) ≤ Cpf * a' := mul_le_mul_of_nonneg_left hLmα (by positivity)
    have haQ' : a' ≤ aQ / (Cpf + 1) := ha'a.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))
    have e4 := (le_div_iff₀ hCQ0).1 haQ'
    rw [e1]; nlinarith only [e3, e4]
  have hQ := hQan (WalkLocal.retainedBaseReblock (oldSeq S n) m₁ hm₁M
      (WalkLocal.retained_base_cells (S := oldSeq S n) hm₁M)) hSL hR21 (SFBounds.hn_of_mM _ hm₁2)
    (WalkLocal.retained_landau_wide_domain_conditions (S := WalkLocal.retainedBaseReblock (oldSeq S n) m₁ hm₁M
      (WalkLocal.retained_base_cells (S := oldSeq S n) hm₁M)) ΩD hWR).1 U α' hα'0 hU.1
    (fun j hj c s hc _ => hReg j hj c s hc (fun _ _ => trivial))
    (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1) a' ha'0
    ⟨fun i μ x _ h1 h2 => hcov.value i μ x trivial h1 h2,
      fun i μ ν x _ _ h1 h2 h3 h4 => hcov.difference i μ ν x trivial trivial h1 h2 h3 h4⟩ hQsm
  -- the layer inverse at the moving background (`retainedLayerInverseL_background_analyticAt`)
  have hQ2 : ∀ F : Form1 N (SequenceAverages.N0 (oldSeq S n)), AnalyticAt ℂ
      (fun q : Form1 N (SequenceAverages.N0 (oldSeq S n)) × Form1 N (SequenceAverages.N0 (oldSeq S n)) =>
        SequenceAverages.Qseq (oldSeq S n) (fun _ => True) (fun W => LogM (W : Mat))
          (AverageHolo.moveC U (SFBounds.truncD (oldSeq S n) ((oldSeq S n).ef ⁻¹' ΩD) q.1)) F)
      ((((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1), p.2) := fun F =>
    AnalyticAt.comp (g := fun X' : Form1 N (SequenceAverages.N0 (oldSeq S n)) =>
        SequenceAverages.Qseq (oldSeq S n) (fun _ => True) (fun W => LogM (W : Mat))
          (AverageHolo.moveC U (SFBounds.truncD (oldSeq S n) ((oldSeq S n).ef ⁻¹' ΩD) X')) F)
      (f := fun q : Form1 N (SequenceAverages.N0 (oldSeq S n)) × Form1 N (SequenceAverages.N0 (oldSeq S n)) => q.1)
      (x := ((((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1), p.2)) (hQ F) analyticAt_fst
  refine ⟨hL1, hMin, hJγ, fun μ => ?_, hanH⟩
  have h1 := WalkLocal.retainedLayerInverseL_background_analyticAt (S := oldSeq S n) hG ΩD
    (U := fun q : Form1 N (SequenceAverages.N0 (oldSeq S n)) × Form1 N (SequenceAverages.N0 (oldSeq S n)) =>
      AverageHolo.moveC U (SFBounds.truncD (oldSeq S n) ((oldSeq S n).ef ⁻¹' ΩD) q.1))
    (F := fun q : Form1 N (SequenceAverages.N0 (oldSeq S n)) × Form1 N (SequenceAverages.N0 (oldSeq S n)) =>
      WalkLocal.dirichletG1 (S := oldSeq S n) hG ΩD
        (AverageHolo.moveC U (SFBounds.truncD (oldSeq S n) ((oldSeq S n).ef ⁻¹' ΩD) q.1)) q.2)
    hQ2 hanG hK1 μ
  exact (h1.sub analyticAt_const).congr (Filter.Eventually.of_forall fun q => (LinearMap.sub_apply _ _ _).symm)

/-- **The coordinate setting at a pair of (iii)**: for `U` regular with `α₀` and a pair of `PairDomain` with `a`, both
small, there is a coordinate setting (`stepSetting` with the bond hypotheses of `step_moved_bondHyp`, `r_M = 1`) whose
reference configuration is `V^{(n)} = Mⁿ(e^{ia₀A'}U)`, whose `b'^*` contains `𝖻^*(𝒪)`, in which the entries of `GamV`
are those of `GamC` (`GamV_eq_GamC_stepSetting`), and whose fields `Cδ_be`, `b ∈ 𝖻^*(𝒪)`, vanish off `𝖻(𝒪)`. -/
theorem pair_setting [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats) (hN : 1 ≤ N)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k), 4 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ {U : Config N (SequenceAverages.N0 S)} {α₀ : ℝ}, RetainedGauge.RegularField S hG U α₀ → 0 ≤ α₀ → α₀ ≤ c →
      ∀ {a : ℝ} {p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)},
      p ∈ PairDomain hG (oldSeq S n) U a → a ≤ c →
      ∃ σ : CoordSetting G (r0 (hS S) 1) (hS S) S.mT S.k n,
        σ.Vref = Vq (hS S) S.mT S.k (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)) n ∧
        ∃ hσ : ∀ b ∈ bStarO S n, b ∈ σ.bStar,
        (∀ (ΩD : Set (Tor (ellT S.L S.mT))) (U' : Config N (SequenceAverages.N0 (oldSeq S n)))
            (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) (Λ : Set (Tor (ellT S.L S.mT))) (i j : IdxO hG S n Λ),
          GamV hG S n ΩD U' J
              (Vq (hS S) S.mT S.k (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)) n)
              Λ i j =
            GamC hG S n ΩD U' J σ Λ (idxOEmb hG σ hσ Λ i) (idxOEmb hG σ hσ Λ j)) ∧
        (∀ (Λ : Set (Tor (ellT S.L S.mT))) (i : IdxO hG S n Λ) ν z, (ν, z) ∉ bO S n →
          σ.Cmap (fld hG S n σ Λ (idxOEmb hG σ hσ Λ i)) ν z = 0) := by
  obtain ⟨c, hc, hmb⟩ := step_moved_bondHyp hG hGc hN h hh (rM := 1) one_pos
  refine ⟨c, hc, ?_⟩
  intro S hSh n hn hRM U α₀ hU hα₀ hα₀c a p hp hac
  classical
  have hb := hmb S hSh hn hRM hU hα₀ hα₀c hp hac
  let u : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) → Site (nn (hS S) S.mT S.k n) → GLN := fun c' =>
    axialU (gExt G (RetainedGauge.averaged S U n)) (cm (hS S) S.mT S.k n c') (hS S)
  let A : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) → Form1 N (nn (hS S) S.mT S.k n) := fun c' =>
    if hc' : c' ∈ cO S n then psiForm (cm (hS S) S.mT S.k n c') (hS S) c'.1 (u c') (Classical.choose (hb c' hc'))
      (ulfX S n U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)) else 0
  have H : ∀ c' ∈ cO S n, BondHyp G (hS S) 1 (cm (hS S) S.mT S.k n c') c'.1
      (Vq (hS S) S.mT S.k (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)) n)
      (u c') (A c') := by
    intro c' hc'
    have hspec := (Classical.choose_spec (hb c' hc')).2
    have hA : A c' = psiForm (cm (hS S) S.mT S.k n c') (hS S) c'.1 (u c') (Classical.choose (hb c' hc'))
        (ulfX S n U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)) := dif_pos hc'
    rw [hA]
    exact hspec
  exact ⟨stepSetting S n hn _ u A H, rfl, fun _ hb' => bStarO_sub_stepSetting hb',
    fun ΩD U' J Λ i j => GamV_eq_GamC_stepSetting hG hn _ u A H ΩD U' J Λ i j,
    fun Λ i ν z hνz => stepSetting_Cmap_zero_off (mem_bStarO_of_idxO hG i) _ hνz⟩

/-- **(S1) The entries of the form at the pairs of (iii)**: there are `M₁, R₁, ϱ` and `a, κ_C, θ > 0`, depending on
`L` and `G` only, such that in the setting of a step, at a regular `U` with `Mα₀ ≤ a' ≤ a` and a pair `(A', 𝐉)` of
`PairDomain` with `a'`, the kernel of the form at `(e^{ia₀A'}U, 𝐉)` with `V^{(n)} = Mⁿ(e^{ia₀A'}U)` satisfies
`‖Γ(i, j)‖ ≤ κ_Ce^{−θ|b_i − b_j|_∞}`: the form is that at `e^{i truncD(a₀A')}U` (`GamV_truncD`), which is `GamC` of the
setting at the pair (`pair_setting`), and `GamC_entry_le_gen` applies with the kernel bounds of `pair_landau_kernels`,
the bound of `B̃` of `Btil_bound_pair`, the fields in `𝔤^c` (`Cmap_mem_lieC`) vanishing off `𝖻(𝒪)`. -/
theorem pair_entry_bound [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) :
    ∃ (M₁ R₁ : ℕ) (ϱ a κC θ : ℝ), 0 < a ∧ 0 < κC ∧ 0 < θ ∧
    ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → M₁ ≤ S.L ^ S.mM →
      6 * S.L * R₁ * M₁ ≤ S.R * S.L ^ S.mM → ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)), (oldSeq S n).IsWide ΩD →
      (ΩD = Set.univ ∨ ∃ C : Set (Tor (ellT S.L S.mT)),
        C ⊆ Lattices.Lat (ellT S.L S.mT) (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k 0) ∧
        ΩD = ⋃ c ∈ C, Lattices.cell (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k 0) c) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 < α₀ → RetainedGauge.RegularField S hG U α₀ →
    ∀ {a' : ℝ}, ((S.L ^ S.mM : ℕ) : ℝ) * α₀ ≤ a' → a' ≤ a →
    ∀ p ∈ PairDomain hG (oldSeq S n) U a', ∀ (Λ : Set (Tor (ellT S.L S.mT))) (i j : IdxO hG S n Λ),
      ‖GamV hG S n ΩD (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)) p.2
          (Vq (hS S) S.mT S.k (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)) n) Λ i j‖ ≤
        κC * Real.exp (-(θ * Blocks.dinf i.1.1.2 j.1.1.2)) := by
  have hL3 : 3 ≤ R₀.L := R₀.three_le_L
  set h := hS R₀ with hhdef
  have hLh : R₀.L = 2 * h + 1 := SequenceAverages.L_eq R₀
  have hh1 : 1 ≤ h := by omega
  obtain ⟨M₁L, R₁L, ϱL, aL, δ, BK, Bβ, haL, hδ, hBK, hPL⟩ := pair_landau_kernels hG hGc hconn R₀
  obtain ⟨c₀, hc₀, hBtP⟩ := Btil_bound_pair hG hGc hN h hh1
  obtain ⟨cS, hcS, hSet⟩ := pair_setting hG hGc hN h hh1
  obtain ⟨εP, hεP, hRegP⟩ := RetainedRegionalRegularAverages.retained_regional_plaq_averages G hGc h hh1
  obtain ⟨εR, hεR, hRegR⟩ := RetainedRegionalRegularAverages.retained_regional_regular_averages G hGc h hh1
  obtain ⟨r, hr, -, hWl⟩ := log_mem_lie G hGc
  have hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie :=
    fun W hWG hWr => (hWl W hWG r hWr le_rfl).1
  set Lr' : ℝ := (R₀.L : ℝ) with hLr'
  have hLr0 : (0 : ℝ) < Lr' := by rw [hLr']; exact_mod_cast R₀.Lpos
  set cW : ℝ := Lr' * (R₀.toContSeq).c1 1 (δ / 4) with hcW
  have hcW0 : 0 ≤ cW := by rw [hcW]; unfold Summation.ContSeq.c1; positivity
  set CB : ℝ := 4 * h + 2 ^ 16 * h with hCB
  have hCB0 : 0 ≤ CB := by rw [hCB]; positivity
  set ε : ℝ := 1 + Lr' ^ 3 with hεd
  have hε0 : 0 ≤ ε := by positivity
  have hκC0 : 0 < entryKC N BK cW ε 1 δ CB h := by
    unfold entryKC
    have hr01 := r0_pos (h := h) (one_pos : (0 : ℝ) < 1)
    have hK₁1 : 1 ≤ 1 + 16 * Lr h ^ 3 / r0 h 1 := by
      have : 0 ≤ 16 * Lr h ^ 3 / r0 h 1 := div_nonneg (by unfold Lr; positivity) hr01.le
      linarith
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (NeZero.pos N)
    have h1 : 0 ≤ 64 * BK * ε * cW * (16 * Lr h ^ 3 / r0 h 1 ^ 2) := by unfold Lr; positivity
    have : 0 < Real.exp (δ * (4 * (3 * h + 1) : ℕ)) := Real.exp_pos _
    positivity
  set a : ℝ := min aL (min c₀ (min cS (min εP (min (εR / Lr' ^ 2) 1)))) with ha
  have ha0 : 0 < a :=
    lt_min haL (lt_min hc₀ (lt_min hcS (lt_min hεP (lt_min (div_pos hεR (by positivity)) one_pos))))
  refine ⟨max M₁L (R₀.L ^ 2), max R₁L 1, max ϱL (max ((R₀.toContSeq).r1 1 (δ / 4)) (4 * Real.log R₀.L / δ)),
    a, entryKC N BK cW ε 1 δ CB h, δ, ha0, hκC0, hδ, ?_⟩
  intro S n hSL hn hMM hRM6 hϱ ΩD hW hcells U α₀ hα₀ hU a' hMα ha'a p hp Λ i j
  -- the step
  have hhS : hS S = h := hS_eq_of_L hSL
  have hL3S : 3 ≤ S.L := S.three_le_L
  have hLS : (S.L : ℝ) = Lr' := by rw [hLr']; exact_mod_cast hSL
  have hLpos : 0 < S.L := S.Lpos
  have hm2 : 2 ≤ S.mM := by
    have h1 : R₀.L ^ 2 ≤ S.L ^ S.mM := (le_max_right _ _).trans hMM
    rw [hSL] at h1
    exact (Nat.pow_le_pow_iff_right (by omega)).1 h1
  have hM1pos : 1 ≤ max M₁L (R₀.L ^ 2) := le_trans (Nat.one_le_pow _ _ (by omega)) (le_max_right _ _)
  have hRM6L : 6 * S.L ≤ S.R * S.L ^ S.mM := by
    have : 6 * S.L * 1 * 1 ≤ 6 * S.L * max R₁L 1 * max M₁L (R₀.L ^ 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_max_right _ _)) hM1pos
    omega
  have hRM4 : 4 * S.L ≤ S.R * S.L ^ S.mM := le_trans (by omega) hRM6L
  have hRM5 : (5 : ℝ) * S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have : 5 * S.L ≤ S.R * S.L ^ S.mM := le_trans (by omega) hRM6L
    exact_mod_cast this
  have hRM2 : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have : 2 * S.L ≤ S.R * S.L ^ S.mM := le_trans (by omega) hRM6L
    exact_mod_cast this
  have hn8 : 4 * hS S + 8 ≤ nn (hS S) S.mT S.k n := by
    unfold nn
    rw [← SequenceAverages.L_eq]
    have hmT1 := S.one_le_mT
    have h2 : S.L ^ 2 ≤ S.L ^ (S.mT + (S.k - n)) := Nat.pow_le_pow_right (by omega) (by omega)
    have hLe := SequenceAverages.L_eq S
    nlinarith only [h2, hLe, hL3S]
  have hh1S : 1 ≤ hS S := by rw [hhS]; exact hh1
  have hmT1 : 1 ≤ S.mT := S.one_le_mT
  -- the smallness
  have hM1 : (1 : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ hLpos
  have hα₀a : α₀ ≤ a' := le_trans (le_mul_of_one_le_left hα₀.le hM1) hMα
  have hmin : ∀ {x y z : ℝ}, x ≤ min y z → x ≤ y ∧ x ≤ z := fun h' => ⟨h'.trans (min_le_left _ _),
    h'.trans (min_le_right _ _)⟩
  obtain ⟨haL', hA2⟩ := hmin ha'a
  obtain ⟨hac₀, hA3⟩ := hmin hA2
  obtain ⟨hacS, hA4⟩ := hmin hA3
  obtain ⟨haεP, hA5⟩ := hmin hA4
  obtain ⟨haεR, ha1⟩ := hmin hA5
  have hαR : (S.L : ℝ) ^ 2 * α₀ ≤ εR := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < Lr' ^ 2)).1 (hα₀a.trans haεR)
    rw [hLS]; linarith
  -- the kernel bounds at the pair
  obtain ⟨hL1, hMin, hJ, -, -⟩ := hPL S n hSL hn ((le_max_left _ _).trans hMM)
    (le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_max_left _ _)) (le_max_left _ _)) hRM6)
    ((le_max_left _ _).trans hϱ) ΩD hW hcells U α₀ hα₀ hU hMα haL' p hp
  have hJ' : ∀ i x, WalkLocal.vectorBlockSpacing (oldSeq S n) x ^ 3 * ‖p.2 i x‖ ≤ ε := by
    intro i' x
    have h1 := hJ i' x
    have h2 : (S.L : ℝ) ^ 3 * α₀ ≤ Lr' ^ 3 := by
      rw [hLS]; exact mul_le_of_le_one_right (by positivity) (hα₀a.trans ha1)
    rw [hεd]; linarith
  -- the summation bound of the current term
  have hRMpos : (0 : ℝ) < ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have : 0 < S.R * S.L ^ S.mM := by omega
    exact_mod_cast this
  have hlogRM : Real.log (oldSeq S n).L / (((oldSeq S n).R * (oldSeq S n).L ^ (oldSeq S n).mM : ℕ) : ℝ) ≤ δ / 4 := by
    have h4 : 4 * Real.log R₀.L / δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hϱ)
    show Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ δ / 4
    have hlog : Real.log (S.L : ℝ) = Real.log (R₀.L : ℝ) := by rw [hSL]
    rw [div_le_iff₀ hRMpos, hlog]
    rw [div_le_iff₀ hδ] at h4
    linarith only [h4]
  have hsumW : ∀ q : WalkLocal.Bp (oldSeq S n), ∑ y : WalkLocal.Bp (oldSeq S n),
      Real.exp (-(δ / 2 * WalkLocal.dB (oldSeq S n) y q)) * WalkLocal.aB (oldSeq S n) y ≤
        cW * WalkLocal.aB (oldSeq S n) q := by
    intro q
    have hr1 : ((oldSeq S n).toContSeq).r1 1 (δ / 4) ≤
        (((oldSeq S n).R * (oldSeq S n).L ^ (oldSeq S n).mM : ℕ) : ℝ) := by
      rw [CoreLean.SFBounds.r1_congr (S := oldSeq S n) hSL]
      exact (le_max_left _ _).trans ((le_max_right _ _).trans hϱ)
    have := sum_dB_weighted_le (oldSeq S n) hδ hlogRM hr1 q
    rw [CoreLean.SFBounds.c1_congr (S := oldSeq S n) hSL] at this
    have e : ((oldSeq S n).L : ℝ) = Lr' := hLS
    rw [e] at this
    exact this
  -- the setting at the pair and the bound of `B̃` at its reference configuration
  obtain ⟨σ, hσV, hσ, hGamσ, hsupp⟩ := hSet S hhS hn hRM4 hU hα₀.le (hα₀a.trans hacS) hp hacS
  have hRegP' : RetainedRegionalRegularAverages.RegionalPlaqAveragesAt G (hS S) εP := by rw [hhS]; exact hRegP
  have hRegR' : RetainedRegionalRegularAverages.RegionalAveragesAt G (hS S) εR := by rw [hhS]; exact hRegR
  have hBt : ∀ B : Form1 N (nn (hS S) S.mT S.k n), (∀ σ' z, (σ', z) ∉ bO S n → B σ' z = 0) →
      ∀ w x, ‖Btil σ.Vref (up (hS S) S.mT S.k n w) (hS S) x B‖ ≤
        CB * ‖restP (AxialReference.Bm (up (hS S) S.mT S.k n w) (hS S)) B‖ := by
    intro B hB0 w x
    rw [hσV]
    have := hBtP S hhS hRegP' hRegR' hU hα₀.le (hα₀a.trans haεP) hαR hRM4 hRM5 hn hn8 (hα₀a.trans hac₀) hp hac₀
      B hB0 w x
    have e : (4 * ((hS S : ℕ) : ℝ) + 2 ^ 16 * ((hS S : ℕ) : ℝ)) = CB := by rw [hCB, hhS]
    rw [e] at this
    exact this
  -- the fields of the coordinates
  have hli : ∀ k : IdxO hG S n Λ, ∀ μ z, σ.Cmap (fld hG S n σ Λ (idxOEmb hG σ hσ Λ k)) μ z ∈ G.lieC :=
    fun k => Cmap_mem_lieC σ hh1S hmT1 hn hG hGc hr hLog one_pos fun ν z =>
      GaugeGroup.lie_subset_lieC (deltaB_mem_lie_any k.1.1 (hsBasis hG k.2).2 ν z)
  -- the entry
  have hE := GamC_entry_le_gen hG S n hn ΩD U _ p.2 σ hh1S hmT1 hGc hr hLog one_pos hBK hL1 hBK hε0 hcW0 hMin
    hJ' hsumW hCB0 hBt Λ hδ.le le_rfl (idxOEmb hG σ hσ Λ i) (idxOEmb hG σ hσ Λ j) (hli i) (hli j)
    (hsupp Λ i) (hsupp Λ j)
  have e2 := congrFun (congrFun (GamV_truncD hG S n ΩD hW hm2 hRM2 U
    (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1) p.2
    (Vq (hS S) S.mT S.k (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)) n) Λ) i) j
  have e3 := hGamσ ΩD (AverageHolo.moveC U (SFBounds.truncD (oldSeq S n) ((oldSeq S n).ef ⁻¹' ΩD)
    (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1))) p.2 Λ i j
  have hEq : GamV hG S n ΩD (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)) p.2
      (Vq (hS S) S.mT S.k (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)) n) Λ i j =
      GamC hG S n ΩD (AverageHolo.moveC U (SFBounds.truncD (oldSeq S n) ((oldSeq S n).ef ⁻¹' ΩD)
        (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1))) p.2 σ Λ (idxOEmb hG σ hσ Λ i)
        (idxOEmb hG σ hσ Λ j) :=
    e2.trans e3
  have e1 : entryKC N BK cW ε 1 δ CB (hS S) = entryKC N BK cW ε 1 δ CB h := by rw [hhS]
  have hfin : ‖GamC hG S n ΩD (AverageHolo.moveC U (SFBounds.truncD (oldSeq S n) ((oldSeq S n).ef ⁻¹' ΩD)
      (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1))) p.2 σ Λ (idxOEmb hG σ hσ Λ i)
      (idxOEmb hG σ hσ Λ j)‖ ≤ entryKC N BK cW ε 1 δ CB h * Real.exp (-(δ * Blocks.dinf i.1.1.2 j.1.1.2)) := by
    refine hE.trans (le_of_eq ?_)
    rw [← e1, entryKC]
    rfl
  exact (le_of_eq (congrArg norm hEq)).trans hfin

end RetainedUnit
end CoreLean
