module

public import CoreLean.RetainedUnitPairBox
public import CoreLean.RetainedUnitCurrent

@[expose] public section

/-! # `thm:unit-lattice`(i), step 5: the inequality of a pair and its sum

(5e) The inequality of `lem:unit-form-trivial`(ii) for one pair of blocks, as in `conclusion_generic`, but keeping
the term `‖(𝔩B)(c)‖²` (at the background `𝔩` is not zero, only small). -/

open Matrix NormedSpace Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open LatticePaths LatticeKappa RegularAverages BlockPaths AverageHolo AxialReference RelativeAverage
  StraightExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The inequality of one pair**: `Σ_x‖B(κ, c₋ + x)‖² ≤ 2¹⁷L¹⁶(9G(c₋) + 6G(c₊) + S(c₋) + S(c₊) + ‖𝔩B‖²)`. -/
theorem pair_ineq {n : ℕ} [NeZero n] (y : Site n) (h : ℕ) (κ : Fin 4) (B : Fin 4 → Site n → E)
    (hn4 : 4 * h + 2 ≤ n) :
    ∑ x : Pts h, ‖B κ (ofs y (offP h x))‖ ^ 2 ≤
      2 ^ 17 * ((2 * h + 1 : ℕ) : ℝ) ^ 16 *
        (9 * Gblk B y h + 6 * Gblk B (y + (2 * h + 1) • unit n κ) h + SBb B y h +
          SBb B (y + (2 * h + 1) • unit n κ) h + ‖ellG B y h κ‖ ^ 2) := by
  set K := 2 ^ 17 * ((2 * h + 1 : ℕ) : ℝ) ^ 16 with hK
  have hK0 : 0 ≤ K := by positivity
  have h1 := sum_dir_le_box y h κ B
  have h2 := pair_bound y h κ B hn4
  have h3 := Ptot_le_Gblk y h κ B
  have h4 : Cochain.Ptot (Cochain.shG (2 * h + 1) (boxF y h κ B)) (Cochain.cub (2 * h + 1)) ≤
      6 * Gblk B (y + (2 * h + 1) • unit n κ) h := by
    rw [shG_boxF]; exact Ptot_le_Gblk _ h κ B
  have h5 := XP_le_Gblk y h κ B
  rw [← hK] at h2
  have hBs : 0 ≤ Cochain.Bsum (Cochain.shG (2 * h + 1) (boxF y h κ B)) (Cochain.cub (2 * h + 1)) := by
    unfold Cochain.Bsum; positivity
  have hG0 : 0 ≤ Gblk B (y + (2 * h + 1) • unit n κ) h := Finset.sum_nonneg fun _ _ => gpl_nonneg _ _
  have hstep : ∑ x : Pts h, ‖B κ (ofs y (offP h x))‖ ^ 2 ≤
      K * (Cochain.Ptot (boxF y h κ B) (Cochain.cub (2 * h + 1)) +
        Cochain.Ptot (Cochain.shG (2 * h + 1) (boxF y h κ B)) (Cochain.cub (2 * h + 1)) +
        Cochain.XP (2 * h + 1) (boxF y h κ B) + ∑ x : Pts h, ‖Bbar B y h x‖ ^ 2 +
        ∑ x : Pts h, ‖Bbar B (y + (2 * h + 1) • unit n κ) h x‖ ^ 2 + ‖ellG B y h κ‖ ^ 2) := by
    linarith
  refine hstep.trans (mul_le_mul_of_nonneg_left ?_ hK0)
  simp only [SBb]
  linarith

/-! ### The inequality of a pair at the background -/

section Background

variable {N : ℕ} [NeZero N] {n : ℕ} [NeZero n]

lemma norm_flat_le (X : Matrix (Fin N) (Fin N) ℂ) : ‖flat X‖ ≤ Real.sqrt N * ‖X‖ := by
  rw [norm_flat]
  exact mul_le_mul_of_nonneg_left (hs_le_opNorm (NeZero.pos N) X) (Real.sqrt_nonneg _)

lemma norm_restP_mono {P Q : Site n → Prop} (hPQ : ∀ z, P z → Q z) (X : Form1 N n) :
    ‖restP P X‖ ≤ ‖restP Q X‖ :=
  norm_restP_le P X (norm_nonneg _) fun ρ w hw hw' => by
    rw [← restP_apply_of Q X (hPQ w hw) (hPQ _ hw')]
    exact (norm_le_pi_norm (restP Q X ρ) w).trans (norm_le_pi_norm (restP Q X) ρ)

lemma ofs_add_smul_unit (y : Site n) (k : ℕ) (κ : Fin 4) (m : Fin 4 → ℤ) :
    ofs (y + k • unit n κ) m = ofs y (m + Pi.single κ (k : ℤ)) := by
  rw [ofs_add_single, natCast_zsmul]
  simp only [ofs]
  abel

lemma inE_of_bm_plus {h : ℕ} (hn : 4 * h + 8 ≤ n) {y z : Site n} {κ : Fin 4}
    (hz : Bm (y + (2 * h + 1) • unit n κ) h z) : InE y h κ z := by
  rw [← CoreLean.StraightExtension.ofs_rep (y + (2 * h + 1) • unit n κ) h z, ofs_add_smul_unit]
  refine inE_ofs hn y κ fun σ => ?_
  have := hz σ
  simp only [loE, hiE, Pi.add_apply]
  by_cases hσ : σ = κ
  · subst hσ; simp only [Pi.single_eq_same, if_true]; push_cast; constructor <;> linarith [this.1, this.2]
  · simp only [Pi.single_eq_of_ne hσ, if_neg hσ, add_zero]; constructor <;> linarith [this.1, this.2]

lemma flat_sq_le_of_near {X Y : Matrix (Fin N) (Fin N) ℂ} {e : ℝ} (hXY : ‖X - Y‖ ≤ e) :
    ‖flat X‖ ^ 2 ≤ 2 * (N * hs2 Y) + 2 * (N * e ^ 2) := by
  have h2 : ‖flat X - flat Y‖ ≤ Real.sqrt N * e := by
    rw [← map_sub]
    exact (norm_flat_le _).trans (mul_le_mul_of_nonneg_left hXY (Real.sqrt_nonneg _))
  have h1 : ‖flat X‖ ≤ ‖flat Y‖ + Real.sqrt N * e := by
    have := norm_le_insert' (flat X) (flat Y)
    linarith
  have hN : Real.sqrt N ^ 2 = N := Real.sq_sqrt (Nat.cast_nonneg _)
  have h0 : 0 ≤ ‖flat Y‖ + Real.sqrt N * e := (norm_nonneg _).trans h1
  calc ‖flat X‖ ^ 2 ≤ (‖flat Y‖ + Real.sqrt N * e) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ 2 * ‖flat Y‖ ^ 2 + 2 * (Real.sqrt N * e) ^ 2 := by nlinarith [sq_nonneg (‖flat Y‖ - Real.sqrt N * e)]
    _ = 2 * (N * hs2 Y) + 2 * (N * e ^ 2) := by rw [norm_flat_sq, mul_pow, hN]

/-- The background circulations of the plaquettes based in a block. -/
def Gc (V : Config N n) (B : Form1 N n) (w : Site n) (h : ℕ) : ℝ :=
  ∑ x : Pts h, ∑ μ : Fin 4, ∑ ν : Fin 4, hs2 (circV V μ ν (ofs w (offP h x)) B)

/-- The background transports from the centre of a block. -/
def St (V : Config N n) (B : Form1 N n) (w : Site n) (h : ℕ) : ℝ := ∑ x : Pts h, hs2 (Btil V w h x B)

lemma card_pts (h : ℕ) : (Fintype.card (Pts h) : ℝ) = ((2 * h + 1 : ℕ) : ℝ) ^ 4 := by
  simp [Pts, Fintype.card_fun]

/-- The corners of a plaquette based in the block of `y` (`t = 0`) or of `y + Le_κ` (`t = 1`) lie in the
enlarged box. -/
lemma corners_inE {h : ℕ} (hn : 4 * h + 8 ≤ n) (y : Site n) (κ : Fin 4) (t : ℕ) (ht : t ≤ 1) (x : Pts h)
    (μ ν : Fin 4) (hμν : μ ≠ ν) :
    let z := ofs (y + (t * (2 * h + 1)) • unit n κ) (offP h x)
    InE y h κ z ∧ InE y h κ (z + unit n μ) ∧ InE y h κ (z + unit n ν) ∧ InE y h κ (z + unit n μ + unit n ν) := by
  intro z
  have hz : z = ofs y (offP h x + Pi.single κ ((t * (2 * h + 1) : ℕ) : ℤ)) := ofs_add_smul_unit y _ κ _
  have c := inE_corner hn y κ x t ht μ ν
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := c 0 0 (by norm_num) (by norm_num) hμν; simpa [hz] using this
  · have := c 1 0 (by norm_num) (by norm_num) hμν; simpa [hz] using this
  · have := c 0 1 (by norm_num) (by norm_num) hμν; simpa [hz] using this
  · have := c 1 1 (by norm_num) (by norm_num) hμν; simpa [hz] using this

/-- The plaquettes based in a block, at the background: `Gblk(flat ∘ Ad_uB) ≤ 2N G_c + 32NL⁴e²`. -/
lemma Gblk_background {h : ℕ} (hn : 4 * h + 8 ≤ n) (V : Config N n) (u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hu : ∀ z, ((u z : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ)
    (y : Site n) (κ : Fin 4) (A : Form1 N n)
    (hgauge : ∀ ρ w, InE y h κ w → InE y h κ (w + unit n ρ) → V.gauge u ρ w = moveC (oneC (N := N)) A ρ w)
    (hA : ‖A‖ ≤ 1 / 512) (B : Form1 N n) (t : ℕ) (ht : t ≤ 1) :
    Gblk (fun σ z => flat (AdF u B σ z)) (y + (t * (2 * h + 1)) • unit n κ) h ≤
      2 * N * Gc V B (y + (t * (2 * h + 1)) • unit n κ) h +
        2 * N * (16 * ((2 * h + 1 : ℕ) : ℝ) ^ 4) * (8 * 128 ^ 2 * ‖A‖ * ‖restP (InE y h κ) (AdF u B)‖) ^ 2 := by
  set e := 8 * 128 ^ 2 * ‖A‖ * ‖restP (InE y h κ) (AdF u B)‖ with he
  set w := y + (t * (2 * h + 1)) • unit n κ with hw
  have hterm (x : Pts h) (μ ν : Fin 4) :
      ‖circG (fun σ z => flat (AdF u B σ z)) μ ν (ofs w (offP h x))‖ ^ 2 ≤
        2 * (N * hs2 (circV V μ ν (ofs w (offP h x)) B)) + 2 * (N * e ^ 2) := by
    rw [circG_flat]
    by_cases hμν : μ = ν
    · subst hμν
      have : circ (AdF u B) μ μ (ofs w (offP h x)) = 0 := by simp only [circ]; abel
      rw [this, map_zero, norm_zero]
      have := hs2_nonneg (circV V μ μ (ofs w (offP h x)) B)
      have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      nlinarith [sq_nonneg e, mul_nonneg hN this, mul_nonneg hN (sq_nonneg e)]
    · obtain ⟨c0, c1, c2, c3⟩ := corners_inE hn y κ t ht x μ ν hμν
      have hc := circ_compare V u A (P := InE y h κ) hgauge hA μ ν _ c0 c1 c2 c3 B
      have := flat_sq_le_of_near hc
      rwa [SFBounds.hs2_Ad_unitary (hu _)] at this
  unfold Gblk gpl Gc
  calc ∑ x : Pts h, ∑ μ : Fin 4, ∑ ν : Fin 4,
        ‖circG (fun σ z => flat (AdF u B σ z)) μ ν (ofs w (offP h x))‖ ^ 2
      ≤ ∑ x : Pts h, ∑ μ : Fin 4, ∑ ν : Fin 4,
          (2 * (N * hs2 (circV V μ ν (ofs w (offP h x)) B)) + 2 * (N * e ^ 2)) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => hterm x μ ν
    _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]
        rw [card_pts]
        push_cast
        ring

/-- The means of a block at the background: `S(flat ∘ Ad_uB) ≤ 2N S_t + 2NL⁴e²`. -/
lemma SBb_background {h : ℕ} (hh : 1 ≤ h) (hn : 4 * h + 2 ≤ n) (V : Config N n)
    (u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hu : ∀ z, ((u z : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ)
    (w : Site n) (A : Form1 N n)
    (hgauge : ∀ μ z, Bm w h z → Bm w h (z + unit n μ) → V.gauge u μ z = moveC (oneC (N := N)) A μ z)
    (hA : ‖A‖ ≤ 1 / (2 ^ 17 * h)) (B : Form1 N n) {M : ℝ} (hM : ‖restP (Bm w h) (AdF u B)‖ ≤ M) :
    SBb (fun σ z => flat (AdF u B σ z)) w h ≤
      2 * N * St V B w h + 2 * N * ((2 * h + 1 : ℕ) : ℝ) ^ 4 * (8 * (2 ^ 15 * h) ^ 2 * ‖A‖ * M) ^ 2 := by
  have hterm (x : Pts h) : ‖Bbar (fun σ z => flat (AdF u B σ z)) w h x‖ ^ 2 ≤
      2 * (N * hs2 (Btil V w h x B)) + 2 * (N * (8 * (2 ^ 15 * h) ^ 2 * ‖A‖ * M) ^ 2) := by
    rw [Bbar_flat, ← Btil_oneC]
    have hc := Btil_compare hh hn V u hu w x A hgauge hA B
    have hc' : ‖Btil (oneC (N := N)) w h x (AdF u B) - Ad (u w) (Btil V w h x B)‖ ≤
        8 * (2 ^ 15 * h) ^ 2 * ‖A‖ * M :=
      hc.trans (mul_le_mul_of_nonneg_left hM (by positivity))
    have := flat_sq_le_of_near hc'
    rwa [SFBounds.hs2_Ad_unitary (hu _)] at this
  unfold SBb St
  calc ∑ x : Pts h, ‖Bbar (fun σ z => flat (AdF u B σ z)) w h x‖ ^ 2
      ≤ ∑ x : Pts h, (2 * (N * hs2 (Btil V w h x B)) + 2 * (N * (8 * (2 ^ 15 * h) ^ 2 * ‖A‖ * M) ^ 2)) :=
        Finset.sum_le_sum fun x _ => hterm x
    _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
        rw [card_pts]
        ring

/-- The term `𝔩` at the background, where `Q̃B = 0`: `‖𝔩(flat ∘ Ad_uB)‖² ≤ Ne²`. -/
lemma ellG_background {h : ℕ} (hn : 4 * h + 2 ≤ n) (V : Config N n) (u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (y : Site n) (κ : Fin 4) (A : Form1 N n)
    (hgauge : ∀ ν z, BondBc y h κ ν z → V.gauge u ν z = moveC (oneC (N := N)) A ν z)
    (hA : ‖A‖ ≤ 1 / (1024 * Lr h)) (B : Form1 N n) (hQ : Qt V y κ h B = 0) {M : ℝ}
    (hM : ‖restP (InBc y h κ) (AdF u B)‖ ≤ M) :
    ‖ellG (fun σ z => flat (AdF u B σ z)) y h κ‖ ^ 2 ≤ N * (8 * (256 * Lr h) ^ 2 * ‖A‖ * M) ^ 2 := by
  rw [ellG_flat]
  have hc := LQt_compare hn V u y κ A hgauge hA B
  rw [hQ, smul_zero, Ad, mul_zero, zero_mul, sub_zero] at hc
  have hc' := hc.trans (mul_le_mul_of_nonneg_left hM (by positivity))
  have h1 := (norm_flat_le (((2 * h + 1 : ℕ) : ℂ) • Qt (oneC (N := N)) y κ h (AdF u B))).trans
    (mul_le_mul_of_nonneg_left hc' (Real.sqrt_nonneg _))
  have hN : Real.sqrt N ^ 2 = N := Real.sq_sqrt (Nat.cast_nonneg _)
  calc _ ≤ (Real.sqrt N * (8 * (256 * Lr h) ^ 2 * ‖A‖ * M)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = _ := by rw [mul_pow, hN]

/-- **The inequality of a pair at the background** (`eq:unit-pairs` for one bond `c = (y, κ)`, with `Q̃B(c) = 0`):
the bonds of the direction `κ` from the block of `c₋` are bounded by the background circulations of the
plaquettes based in the two blocks, the background transports from their centres, and errors of the order `‖A‖²`
times the maximum of `B` on the enlarged box. -/
theorem pair_background {h : ℕ} (hh : 1 ≤ h) (hn : 4 * h + 8 ≤ n) (V : Config N n)
    (u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hu : ∀ z, ((u z : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ)
    (y : Site n) (κ : Fin 4) (A : Form1 N n)
    (hgauge : ∀ ρ w, InE y h κ w → InE y h κ (w + unit n ρ) → V.gauge u ρ w = moveC (oneC (N := N)) A ρ w)
    (hA1 : ‖A‖ ≤ 1 / 512) (hA2 : ‖A‖ ≤ 1 / (2 ^ 17 * h)) (hA3 : ‖A‖ ≤ 1 / (1024 * Lr h))
    (B : Form1 N n) (hQ : Qt V y κ h B = 0) :
    let M := ‖restP (InE y h κ) (AdF u B)‖
    let L4 : ℝ := ((2 * h + 1 : ℕ) : ℝ) ^ 4
    let yp := y + (2 * h + 1) • unit n κ
    N * ∑ x : Pts h, hs2 (B κ (ofs y (offP h x))) ≤
      2 ^ 17 * ((2 * h + 1 : ℕ) : ℝ) ^ 16 *
        (9 * (2 * N * Gc V B y h + 2 * N * (16 * L4) * (8 * 128 ^ 2 * ‖A‖ * M) ^ 2) +
          6 * (2 * N * Gc V B yp h + 2 * N * (16 * L4) * (8 * 128 ^ 2 * ‖A‖ * M) ^ 2) +
          (2 * N * St V B y h + 2 * N * L4 * (8 * (2 ^ 15 * h) ^ 2 * ‖A‖ * M) ^ 2) +
          (2 * N * St V B yp h + 2 * N * L4 * (8 * (2 ^ 15 * h) ^ 2 * ‖A‖ * M) ^ 2) +
          N * (8 * (256 * Lr h) ^ 2 * ‖A‖ * M) ^ 2) := by
  intro M L4 yp
  have hn4 : 4 * h + 2 ≤ n := by omega
  have hp := pair_ineq y h κ (fun σ z => flat (AdF u B σ z)) hn4
  have hL : ∑ x : Pts h, ‖flat (AdF u B κ (ofs y (offP h x)))‖ ^ 2 = N * ∑ x : Pts h, hs2 (B κ (ofs y (offP h x))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [norm_flat_sq]
    show (N : ℝ) * hs2 (Ad (u _) (B κ _)) = _
    rw [SFBounds.hs2_Ad_unitary (hu _)]
  rw [hL] at hp
  have hG0 := Gblk_background hn V u hu y κ A hgauge hA1 B 0 (by norm_num)
  simp only [zero_mul, zero_smul, add_zero] at hG0
  have hG1 := Gblk_background hn V u hu y κ A hgauge hA1 B 1 le_rfl
  simp only [one_mul] at hG1
  have hS0 := SBb_background hh hn4 V u hu y A
    (fun μ z h1 h2 => hgauge μ z (inE_of_bm hn κ h1) (inE_of_bm hn κ h2)) hA2 B
    (norm_restP_mono (fun z hz => inE_of_bm hn κ hz) (AdF u B))
  have hS1 := SBb_background hh hn4 V u hu yp A
    (fun μ z h1 h2 => hgauge μ z (inE_of_bm_plus hn h1) (inE_of_bm_plus hn h2)) hA2 B
    (norm_restP_mono (fun z hz => inE_of_bm_plus hn hz) (AdF u B))
  have hE := ellG_background hn4 V u y κ A
    (fun ν z hb => hgauge ν z (inE_of_inBc hn hb.1) (inE_of_inBc hn hb.2)) hA3 B hQ
    (norm_restP_mono (fun z hz => inE_of_inBc hn hz) (AdF u B))
  refine hp.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith

end Background

/-! ### The enlarged boxes cover each bond a bounded number of times -/

section Cover

variable {N : ℕ} [NeZero N]

open MultiscaleAverages

/-- `up` as an additive map. -/
def upHom (h m k j : ℕ) (hj : j < k) : Site (nn h m k (j + 1)) →+ Site (nn h m k j) :=
  AddMonoidHom.mk' (up h m k j) (LevelsBridge.up_add h m k j hj)

/-- The shifts of the coarse sites by `−1, 0, 1, 2` in each direction. -/
def shiftC (h m k j : ℕ) (kk : Fin 4 → Fin 4) : Site (nn h m k (j + 1)) :=
  ∑ σ, (((kk σ : ℕ) : ℤ) - 1) • unit _ σ

lemma ofs_add_sum (n : ℕ) [NeZero n] (y : Site n) (e : Fin 4 → ℤ) (v : Fin 4 → ℤ) :
    ofs (y + ∑ σ, (e σ) • unit n σ) v = ofs y (v + e) := by
  funext τ
  simp only [ofs, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, unit, Pi.single_apply, smul_ite, smul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [zsmul_eq_mul, mul_one]
  push_cast
  ring

lemma up_shiftC {h m k j : ℕ} (hj : j < k) (c2 : Site (nn h m k (j + 1))) (kk : Fin 4 → Fin 4) :
    up h m k j (c2 + shiftC h m k j kk) =
      up h m k j c2 + ∑ σ, ((((kk σ : ℕ) : ℤ) - 1) * (2 * h + 1 : ℕ)) • unit (nn h m k j) σ := by
  have e := map_add (upHom h m k j hj) c2 (shiftC h m k j kk)
  simp only [upHom, AddMonoidHom.mk'_apply] at e
  rw [e]
  congr 1
  have e2 := map_sum (upHom h m k j hj) (fun σ => (((kk σ : ℕ) : ℤ) - 1) • unit (nn h m k (j + 1)) σ)
    Finset.univ
  simp only [upHom, AddMonoidHom.mk'_apply] at e2
  unfold shiftC
  rw [e2]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have e3 := map_zsmul (upHom h m k j hj) (((kk σ : ℕ) : ℤ) - 1) (unit (nn h m k (j + 1)) σ)
  simp only [upHom, AddMonoidHom.mk'_apply] at e3
  rw [e3, up_unit, mul_comm, mul_zsmul, natCast_zsmul]

/-- **The covering**: a site of the enlarged box of `(c₋, κ)` lies in the block of a shift of `c₋`. -/
lemma inE_cover {h m k j : ℕ} (hj : j < k) (c2 : Site (nn h m k (j + 1))) (κ : Fin 4)
    (z : Site (nn h m k j)) (hz : InE (up h m k j c2) h κ z) :
    ∃ (kk : Fin 4 → Fin 4) (x : Pts h), z = ofs (up h m k j (c2 + shiftC h m k j kk)) (offP h x) := by
  set v := rep (up h m k j c2) (h + 1) z with hv
  set dd : Fin 4 → ℤ := fun σ => if v σ < -(h : ℤ) then -1 else if v σ ≤ h then 0
    else if v σ ≤ 3 * h + 1 then 1 else 2 with hdd
  have hbox (σ : Fin 4) : -(h : ℤ) ≤ v σ - (2 * h + 1) * dd σ ∧ v σ - (2 * h + 1) * dd σ ≤ h := by
    have := hz σ
    simp only [loE, hiE] at this
    simp only [hdd]
    split_ifs at this ⊢ <;> constructor <;> linarith [this.1, this.2]
  obtain ⟨x, hx⟩ := exists_offP (h := h) (v := fun σ => v σ - (2 * h + 1) * dd σ) hbox
  have hd1 (σ : Fin 4) : -1 ≤ dd σ ∧ dd σ ≤ 2 := by simp only [hdd]; split_ifs <;> norm_num
  refine ⟨fun σ => ⟨(dd σ + 1).toNat, by have := hd1 σ; omega⟩, x, ?_⟩
  rw [up_shiftC hj, ofs_add_sum, hx]
  conv_lhs => rw [← CoreLean.StraightExtension.ofs_rep (up h m k j c2) (h + 1) z]
  congr 1
  funext σ
  have := hd1 σ
  simp only [Pi.add_apply]
  have e : (((dd σ + 1).toNat : ℕ) : ℤ) = dd σ + 1 := Int.toNat_of_nonneg (by omega)
  simp only [Fin.val_mk, e]
  push_cast
  ring

open Classical in
/-- `Σ_{c ∈ 𝖼'} ‖1_{E(c)}B‖² ≤ 1024 Σ_b ‖B(b)‖²`. -/
theorem sum_restE_sq_le {h m k j : ℕ} (hj : j < k) (cset : Finset (Fin 4 × Site (nn h m k (j + 1))))
    (B : Form1 N (nn h m k j)) :
    ∑ c ∈ cset, ‖restP (InE (up h m k j c.2) h c.1) B‖ ^ 2 ≤
      1024 * ∑ b : Fin 4 × Site (nn h m k j), ‖B b.1 b.2‖ ^ 2 := by
  set Gb : Site (nn h m k (j + 1)) → ℝ := fun w =>
    ∑ ν, ∑ x : Pts h, ‖B ν (ofs (up h m k j w) (offP h x))‖ ^ 2 with hGb
  have hGb0 (w : Site (nn h m k (j + 1))) : 0 ≤ Gb w :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  -- one box
  have hc (c : Fin 4 × Site (nn h m k (j + 1))) :
      ‖restP (InE (up h m k j c.2) h c.1) B‖ ^ 2 ≤ ∑ kk : Fin 4 → Fin 4, Gb (c.2 + shiftC h m k j kk) := by
    set P := InE (up h m k j c.2) h c.1
    set T := ∑ kk : Fin 4 → Fin 4, Gb (c.2 + shiftC h m k j kk) with hT
    have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => hGb0 _
    have hpt : ∀ ρ w, P w → P (w + unit _ ρ) → ‖B ρ w‖ ≤ Real.sqrt T := by
      intro ρ w hw _
      apply Real.le_sqrt_of_sq_le
      obtain ⟨kk, x, hx⟩ := inE_cover hj c.2 c.1 w hw
      have h1 : ‖B ρ w‖ ^ 2 ≤ ∑ x' : Pts h, ‖B ρ (ofs (up h m k j (c.2 + shiftC h m k j kk)) (offP h x'))‖ ^ 2 := by
        rw [hx]
        exact Finset.single_le_sum (f := fun x' => ‖B ρ (ofs (up h m k j (c.2 + shiftC h m k j kk)) (offP h x'))‖ ^ 2)
          (fun _ _ => by positivity) (Finset.mem_univ x)
      have h2 : ∑ x' : Pts h, ‖B ρ (ofs (up h m k j (c.2 + shiftC h m k j kk)) (offP h x'))‖ ^ 2 ≤
          Gb (c.2 + shiftC h m k j kk) :=
        Finset.single_le_sum (f := fun ν => ∑ x' : Pts h,
          ‖B ν (ofs (up h m k j (c.2 + shiftC h m k j kk)) (offP h x'))‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ ρ)
      exact h1.trans (h2.trans (Finset.single_le_sum (f := fun kk' => Gb (c.2 + shiftC h m k j kk'))
        (fun _ _ => hGb0 _) (Finset.mem_univ kk)))
    have hn := norm_restP_le P B (Real.sqrt_nonneg _) hpt
    calc ‖restP P B‖ ^ 2 ≤ Real.sqrt T ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ = T := Real.sq_sqrt hT0
  have hall : ∑ c ∈ cset, ‖restP (InE (up h m k j c.2) h c.1) B‖ ^ 2 ≤
      ∑ c : Fin 4 × Site (nn h m k (j + 1)), ∑ kk : Fin 4 → Fin 4, Gb (c.2 + shiftC h m k j kk) :=
    (Finset.sum_le_sum fun c _ => hc c).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun c _ _ => Finset.sum_nonneg fun _ _ => hGb0 _)
  have hshift (kk : Fin 4 → Fin 4) : ∑ w : Site (nn h m k (j + 1)), Gb (w + shiftC h m k j kk) = ∑ w, Gb w :=
    Fintype.sum_equiv (Equiv.addRight (shiftC h m k j kk)) _ _ fun _ => rfl
  have htot : ∑ w : Site (nn h m k (j + 1)), Gb w = ∑ b : Fin 4 × Site (nn h m k j), ‖B b.1 b.2‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp only [hGb]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [← Fintype.sum_prod_type' (fun w x => ‖B ν (ofs (up h m k j w) (offP h x))‖ ^ 2)]
    exact (blockDec_bijective h m k j hj).sum_comp (fun z => ‖B ν z‖ ^ 2)
  refine hall.trans (le_of_eq ?_)
  rw [Fintype.sum_prod_type]
  simp only []
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 4)))]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [hshift, htot, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end Cover

/-! ### The reality of the background transports -/

section Real

variable {N : ℕ} [NeZero N]

open Filter Topology

lemma units_inv_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E → (Matrix (Fin N) (Fin N) ℂ)ˣ) {p₀ : E}
    (hf : AnalyticAt ℂ (fun p => ((f p : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) p₀) :
    AnalyticAt ℂ (fun p => (((f p)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) p₀ := by
  have e : (fun p => (((f p)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) =
      fun p => Ring.inverse ((f p : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) := by
    funext p; rw [Ring.inverse_unit]
  rw [e]
  exact AnalyticAt.comp (f := fun p => ((f p : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ))
    (analyticAt_inverse _) hf

/-- **The background transports are real**: for a `G`-valued `V` whose loop quotients of the paths to `x` are within
`r` of `id`, and `B` with values in `𝔤`, `B̃_V(w, x)B ∈ 𝔤`. -/
theorem Btil_mem_lie (G : GaugeGroup N) (hGc : IsClosed G.mats) :
    ∃ r : ℝ, 0 < r ∧ ∀ {n : ℕ} [NeZero n] {h : ℕ} (V : Config N n), IsGField G V →
      ∀ (w : Site n) (x : Pts h) (B : Form1 N n), (∀ μ z, B μ z ∈ G.lie) →
      (∀ i, ‖((quotG V w h x i : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < r) →
      Btil V w h x B ∈ G.lie := by
  obtain ⟨rG, hrG, htr, hlog⟩ := G_radius G hGc
  refine ⟨min rG (1 / 2048), lt_min hrG (by norm_num), fun {n} _ {h} V hV w x B hB hq => ?_⟩
  set Vp : ℂ → Config N n := fun p => moveC V (p • B) with hVp
  have hV0 : Vp 0 = V := by simp only [hVp, zero_smul, moveC_zero]
  have hVa : ∀ μ z, AnalyticAt ℂ (fun p => ((Vp p μ z : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) 0 := by
    intro μ z
    simp only [hVp, moveC, Units.val_mul, expU_val, Pi.smul_apply]
    have h1 : AnalyticAt ℂ (fun p : ℂ => Complex.I • p • B μ z) 0 :=
      ((analyticAt_id.smul analyticAt_const).const_smul (c := Complex.I))
    exact ((NormedSpace.exp_analytic _).comp h1).mul analyticAt_const
  have hVG (t : ℝ) : IsGField G (Vp (t : ℂ)) := fun μ z => by
    simp only [hVp, moveC, Pi.smul_apply]
    exact G.carrier.mul_mem (exp_mem_of_lie G (G.smul_mem_lie (hB μ z) t)) (hV μ z)
  -- the quotients near `p = 0`
  have hqa (i : Fin (nG h x)) : ContinuousAt (fun p => ((quotG (Vp p) w h x i : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ)) 0 := by
    simp only [quotG, holG, Units.val_mul]
    exact ((hol_analyticAt Vp hVa _).mul (units_inv_analyticAt (fun p => (Vp p).hol _)
      (hol_analyticAt Vp hVa _))).continuousAt
  have hq0 (i : Fin (nG h x)) : ‖((quotG (Vp 0) w h x i : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ) - 1‖ < min rG (1 / 2048) := by rw [hV0]; exact hq i
  have hqev : ∀ᶠ p in 𝓝 (0 : ℂ), ∀ i, ‖((quotG (Vp p) w h x i : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ) - 1‖ < min rG (1 / 2048) := by
    rw [eventually_all]
    exact fun i => (((hqa i).sub_const 1).norm).eventually_lt_const (hq0 i)
  -- the transports near `p = 0`
  have hexp : ‖expsG (Vp 0) w h x‖ < 1 / 512 := by
    have hb (i : Fin (nG h x)) : ‖expsG (Vp 0) w h x i‖ ≤ 1 / 1024 := by
      have hi := (hq0 i).le.trans (min_le_right _ _)
      have hl := RegularAverages.norm_LogM_le (hi.trans (by norm_num))
      show ‖(1 / Complex.I : ℂ) • LogM (((quotG (Vp 0) w h x i : (Matrix (Fin N) (Fin N) ℂ)ˣ)) :
        Matrix (Fin N) (Fin N) ℂ)‖ ≤ 1 / 1024
      rw [norm_smul, one_div, norm_inv, Complex.norm_I, _root_.inv_one, one_mul]
      linarith
    exact lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by norm_num)).2 hb) (by norm_num)
  have hta : ContinuousAt (fun p => ((RelativeAverage.trans (Vp p) w h x : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ)) 0 :=
    (trans_analyticAt Vp hVa w h x (fun i => ((hq0 i).trans_le (min_le_right _ _)).trans (by norm_num))
      hexp).continuousAt
  set W : ℂ → Matrix (Fin N) (Fin N) ℂ := fun p =>
    ((RelativeAverage.trans (Vp p) w h x * (RelativeAverage.trans (Vp 0) w h x)⁻¹ :
      (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) with hW
  have hWc : ContinuousAt W 0 := by
    simp only [hW, Units.val_mul]
    exact hta.mul continuousAt_const
  have hW0 : W 0 = 1 := by simp only [hW, mul_inv_cancel, Units.val_one]
  have hWev : ∀ᶠ p in 𝓝 (0 : ℂ), ‖W p - 1‖ < rG := by
    have := ((hWc.sub_const 1).norm).eventually_lt_const (show ‖W 0 - 1‖ < rG by rw [hW0, sub_self, norm_zero]; exact hrG)
    exact this
  have htend : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝 0) (𝓝 0) := by
    have := Complex.continuous_ofReal.tendsto 0; simpa using this
  have hev := htend.eventually (hqev.and hWev)
  -- the trans of `V` is in `G`
  have hT0 : RelativeAverage.trans (Vp 0) w h x ∈ G.carrier :=
    htr (by simpa using hVG 0) fun i => (hq0 i).le.trans (min_le_left _ _)
  have hreal : ∀ᶠ t : ℝ in 𝓝 0, bFun V w h x ((t : ℂ) • B) ∈ G.lie := by
    filter_upwards [hev] with t ⟨hqt, hWt⟩
    have hTt : RelativeAverage.trans (Vp (t : ℂ)) w h x ∈ G.carrier :=
      htr (hVG t) fun i => (hqt i).le.trans (min_le_left _ _)
    have hWG : RelativeAverage.trans (Vp (t : ℂ)) w h x * (RelativeAverage.trans (Vp 0) w h x)⁻¹ ∈ G.carrier :=
      G.carrier.mul_mem hTt (G.carrier.inv_mem hT0)
    have h1 := (hlog hWG hWt.le).1
    rw [hV0] at h1
    exact h1
  rw [Btil_eq_fderiv_bFun]
  exact QLie.fderiv_mem_real (bFun V w h x) (GaugeGroup.isClosed_lie hGc) G.zero_mem_lie
    (fun a ha b hb => by rw [sub_eq_add_neg]; exact GaugeGroup.add_mem_lie hGc ha (G.neg_mem_lie hb))
    (fun r a ha => G.smul_mem_lie ha r) B hreal

end Real

/-! ### The transports and `𝐆^{(2)}` at the background -/

section Transports

variable {N : ℕ} [NeZero N]

lemma fderiv_restP' {n : ℕ} [NeZero n] {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (f : Form1 N n → Z) (P : Site n → Prop) (hf : ∀ B, f (restP P B) = f B) (B : Form1 N n) :
    fderiv ℂ f 0 B = fderiv ℂ f 0 (restP P B) := by
  by_cases hd : DifferentiableAt ℂ f 0
  · exact fderiv_comp_restP f P hf hd B
  · simp [fderiv_zero_of_not_differentiableAt hd]

lemma bFun_local {n : ℕ} [NeZero n] {h : ℕ} (hn : 4 * h + 2 ≤ n) (V : Config N n) (w : Site n) (x : Pts h)
    (B : Form1 N n) : bFun V w h x (restP (Bm w h) B) = bFun V w h x B := by
  unfold bFun
  rw [trans_local hn (V := moveC V (restP (Bm w h) B)) (V' := moveC V B) (fun ρ z hz hz' => by
    simp only [moveC, restP_apply_of (Bm w h) B hz hz']) x]

/-- `B̃(w, x)` vanishes on the forms which vanish on the bonds of the block of `w`. -/
lemma Btil_zero_of_block {n : ℕ} [NeZero n] {h : ℕ} (hn : 4 * h + 2 ≤ n) (V : Config N n) (w : Site n)
    (x : Pts h) (B : Form1 N n) (hB : ∀ ρ z, Bm w h z → Bm w h (z + unit n ρ) → B ρ z = 0) :
    Btil V w h x B = 0 := by
  classical
  rw [Btil_eq_fderiv_bFun, fderiv_restP' _ (Bm w h) (bFun_local hn V w x)]
  have hz : restP (Bm w h) B = 0 := by
    funext ρ z
    show (if Bm w h z ∧ Bm w h (z + unit n ρ) then B ρ z else 0) = 0
    split_ifs with h'
    · exact hB ρ z h'.1 h'.2
    · rfl
  rw [hz, map_zero]

lemma trans_center {n : ℕ} [NeZero n] {h : ℕ} (V : Config N n) (w : Site n) (x : Pts h) (hx : offP h x = 0) :
    RelativeAverage.trans V w h x = 1 := by
  have hhol (Γ : Ords (offP h x)) : holG V w h x Γ = 1 := by
    unfold holG
    rw [hx, CoreLean.RetainedGauge.stair_at_zero]
    rfl
  have hexps : expsG V w h x = 0 := by
    funext i
    simp only [expsG, hhol, mul_inv_cancel, Units.val_one, LogM_one, smul_zero, Pi.zero_apply]
  unfold RelativeAverage.trans MeanTransports.mean
  rw [hexps, meanV_zero' (card_ords_pos _), hhol, smul_zero, mul_one]
  ext1
  simp [expU_val]

/-- `B̃(w, x) = 0` at the centre `x = w`. -/
lemma Btil_center {n : ℕ} [NeZero n] {h : ℕ} (V : Config N n) (w : Site n) (x : Pts h) (hx : offP h x = 0) :
    Btil V w h x = 0 := by
  have e : bFun V w h x = fun _ => 0 := by
    funext B
    simp only [bFun, trans_center _ w x hx, mul_inv_cancel, Units.val_one, LogM_one, smul_zero]
  rw [Btil_eq_fderiv_bFun, e]
  exact fderiv_const_apply _

end Transports

section StTotal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

open Lattices SeqDom SequenceAverages MultiscaleAverages RetainedGauge

open Classical in
/-- **The transports at the background against `𝐆^{(2)}`**: `Σ_{w ∈ Wends}S_t(w) ≤ re 𝐆^{(2)}(V, B)` for `B`
vanishing off `𝖻(𝒪)` with real background transports, when `Ω_{n+2} = ∅` (as `SBb_total`). -/
theorem St_total (S : SeqDom) {n : ℕ} (hn : n < S.k) (hΩ2 : S.Ω (n + 2) = ∅)
    (V : Config N (nn (hS S) S.mT S.k n)) (B : Form1 N (nn (hS S) S.mT S.k n))
    (hB0 : ∀ σ z, (σ, z) ∉ bO S n → B σ z = 0)
    (hreal : ∀ w x, Btil V (up (hS S) S.mT S.k n w) (hS S) x B ∈ G.lie) :
    ∑ w ∈ Wends S n, St V B (up (hS S) S.mT S.k n w) (hS S) ≤ (G2 S n V B).re := by
  set Bt : Site (nn (hS S) S.mT S.k (n + 1)) → Pts (hS S) → Matrix (Fin N) (Fin N) ℂ := fun w x =>
    Btil V (up (hS S) S.mT S.k n w) (hS S) x B with hBt
  have hn4 : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := by have := RetainedUnit.four_h_le_nn S hn; omega
  have hoff : ∀ w, levelPoint S (n + 1) w ∉ S.Ω (n + 1) → ∀ x, Bt w x = 0 := fun w hw x => by
    refine Btil_zero_of_block hn4 V _ x B fun ρ z hz hz' => hB0 ρ z ?_
    have hpar : ∀ z', AxialReference.Bm (up (hS S) S.mT S.k n w) (hS S) z' →
        levelPoint S n z' ∉ S.Ω (n + 1) := fun z' hz'' h1 => by
      have := parent_mem_O S hn _ h1
      rw [← StraightExtension.ofs_rep (up (hS S) S.mT S.k n w) (hS S) z',
        RetainedGauge.parent_of_child S hn w _ hz''] at this
      exact hw this
    rintro (h1 | h1)
    · exact hpar z hz h1
    · exact hpar _ hz' h1
  have hctr : ∀ w x, BlockPaths.offP (hS S) x = 0 → Bt w x = 0 := fun w x hx => by
    simp only [hBt, Btil_center V _ x hx, ContinuousLinearMap.zero_apply]
  have hG2 : (G2 S n V B).re =
      ∑ w ∈ Finset.univ.filter (fun w => levelPoint S (n + 1) w ∈ S.Ω (n + 1)), ∑ x, hs2 (Bt w x) := by
    rw [G2, Complex.re_sum]
    have hΓ : ∀ w, levelPoint S (n + 1) w ∈ S.Γ (n + 1) ↔ levelPoint S (n + 1) w ∈ S.Ω (n + 1) := fun w => by
      simp only [SeqDom.Γ, Set.mem_diff, Set.mem_inter_iff, hΩ2, Set.mem_empty_iff_false, not_false_eq_true,
        and_true]
      exact ⟨fun h => h.1, fun h => ⟨h, levelPoint_mem_lattice S (Nat.succ_le_of_lt hn) w⟩⟩
    simp only [hΓ]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Complex.re_sum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Pts (hS S) => BlockPaths.offP (hS S) x ≠ 0)]
    have h0 : ∑ x ∈ Finset.univ.filter (fun x : Pts (hS S) => ¬ BlockPaths.offP (hS S) x ≠ 0), hs2 (Bt w x) = 0 :=
      Finset.sum_eq_zero fun x hx => by
        simp only [Finset.mem_filter, not_not] at hx
        rw [hctr w x hx.2]; simp [hs2, ntr]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun x _ => ?_
    change (ntr (Bt w x * Bt w x)).re = hs2 (Bt w x)
    rw [hs2, (hreal w x).1]
  rw [hG2]
  unfold St
  calc ∑ w ∈ Wends S n, ∑ x, hs2 (Bt w x)
      ≤ ∑ w, ∑ x, hs2 (Bt w x) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
          Finset.sum_nonneg fun _ _ => hs2_nonneg _
    _ = _ := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w => levelPoint S (n + 1) w ∈ S.Ω (n + 1))]
        have h0 : ∑ w ∈ Finset.univ.filter (fun w => ¬ levelPoint S (n + 1) w ∈ S.Ω (n + 1)),
            ∑ x, hs2 (Bt w x) = 0 := Finset.sum_eq_zero fun w hw => by
          simp only [Finset.mem_filter] at hw
          simp [hoff w hw.2, hs2, ntr]
        rw [h0, add_zero]

end StTotal

/-! ### (5f) The sum over the pairs -/

section PairsSum

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

open Lattices SeqDom SequenceAverages MultiscaleAverages RetainedGauge

/-- The constant of the errors of a pair. -/
def Cerr (h : ℕ) : ℝ :=
  480 * ((2 * h + 1 : ℕ) : ℝ) ^ 4 * (8 * 128 ^ 2) ^ 2 + 4 * ((2 * h + 1 : ℕ) : ℝ) ^ 4 * (8 * (2 ^ 15 * h) ^ 2) ^ 2 +
    (8 * (256 * Lr h) ^ 2) ^ 2

lemma Cerr_nonneg (h : ℕ) : 0 ≤ Cerr h := by unfold Cerr; positivity

lemma restP_AdF {n : ℕ} [NeZero n] (P : Site n → Prop) (u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (B : Form1 N n) : restP P (AdF u B) = AdF u (restP P B) := by
  classical
  funext ρ w
  show (if P w ∧ P (w + unit n ρ) then AdF u B ρ w else 0) = Ad (u w) (if P w ∧ P (w + unit n ρ) then B ρ w else 0)
  split_ifs
  · rfl
  · simp [Ad]

/-- **The inequality of a pair at the background, divided by `N`, with `‖A‖ ≤ a`**. -/
theorem pair_background_a {n : ℕ} [NeZero n] {h : ℕ} (hh : 1 ≤ h) (hn : 4 * h + 8 ≤ n) (V : Config N n)
    (u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hu : ∀ z, ((u z : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ)
    (y : Site n) (κ : Fin 4) (A : Form1 N n)
    (hgauge : ∀ ρ w, InE y h κ w → InE y h κ (w + unit n ρ) → V.gauge u ρ w = moveC (oneC (N := N)) A ρ w)
    {a : ℝ} (hAa : ‖A‖ ≤ a) (ha1 : a ≤ 1 / 512) (ha2 : a ≤ 1 / (2 ^ 17 * h)) (ha3 : a ≤ 1 / (1024 * Lr h))
    (B : Form1 N n) (hQ : Qt V y κ h B = 0) :
    ∑ x : Pts h, hs2 (B κ (ofs y (offP h x))) ≤
      2 ^ 17 * ((2 * h + 1 : ℕ) : ℝ) ^ 16 *
        (18 * Gc V B y h + 12 * Gc V B (y + (2 * h + 1) • unit n κ) h + 2 * St V B y h +
          2 * St V B (y + (2 * h + 1) • unit n κ) h + Cerr h * a ^ 2 * ‖restP (InE y h κ) B‖ ^ 2) := by
  have hp := pair_background hh hn V u hu y κ A hgauge (hAa.trans ha1) (hAa.trans ha2) (hAa.trans ha3) B hQ
  simp only at hp
  set M := ‖restP (InE y h κ) (AdF u B)‖ with hM
  have hMe : M = ‖restP (InE y h κ) B‖ := by rw [hM, restP_AdF, norm_AdF_unitary hu]
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hA0 := norm_nonneg A
  have hM0 : 0 ≤ M := norm_nonneg _
  have hsq (k : ℝ) (hk : 0 ≤ k) : (k * ‖A‖ * M) ^ 2 ≤ k ^ 2 * a ^ 2 * M ^ 2 := by
    have : k * ‖A‖ * M ≤ k * a * M := by gcongr
    calc (k * ‖A‖ * M) ^ 2 ≤ (k * a * M) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
      _ = k ^ 2 * a ^ 2 * M ^ 2 := by ring
  have e1 := hsq (8 * 128 ^ 2) (by positivity)
  have e2 := hsq (8 * (2 ^ 15 * h) ^ 2) (by positivity)
  have e3 := hsq (8 * (256 * Lr h) ^ 2) (by positivity)
  rw [← hMe]
  have hK : (0 : ℝ) ≤ 2 ^ 17 * ((2 * h + 1 : ℕ) : ℝ) ^ 16 := by positivity
  have hL4 : (0 : ℝ) ≤ ((2 * h + 1 : ℕ) : ℝ) ^ 4 := by positivity
  rw [← mul_le_mul_iff_of_pos_left hN]
  refine hp.trans (le_of_eq_of_le rfl ?_)
  have hbig : 9 * (2 * N * Gc V B y h + 2 * N * (16 * ((2 * h + 1 : ℕ) : ℝ) ^ 4) * (8 * 128 ^ 2 * ‖A‖ * M) ^ 2) +
      6 * (2 * N * Gc V B (y + (2 * h + 1) • unit n κ) h +
        2 * N * (16 * ((2 * h + 1 : ℕ) : ℝ) ^ 4) * (8 * 128 ^ 2 * ‖A‖ * M) ^ 2) +
      (2 * N * St V B y h + 2 * N * ((2 * h + 1 : ℕ) : ℝ) ^ 4 * (8 * (2 ^ 15 * h) ^ 2 * ‖A‖ * M) ^ 2) +
      (2 * N * St V B (y + (2 * h + 1) • unit n κ) h +
        2 * N * ((2 * h + 1 : ℕ) : ℝ) ^ 4 * (8 * (2 ^ 15 * h) ^ 2 * ‖A‖ * M) ^ 2) +
      N * (8 * (256 * Lr h) ^ 2 * ‖A‖ * M) ^ 2 ≤
      N * (18 * Gc V B y h + 12 * Gc V B (y + (2 * h + 1) • unit n κ) h + 2 * St V B y h +
        2 * St V B (y + (2 * h + 1) • unit n κ) h + Cerr h * a ^ 2 * M ^ 2) := by
    unfold Cerr
    have hN0 := hN.le
    nlinarith [mul_le_mul_of_nonneg_left e1 (mul_nonneg hN0 hL4), mul_le_mul_of_nonneg_left e2 (mul_nonneg hN0 hL4),
      mul_le_mul_of_nonneg_left e3 hN0]
  calc _ ≤ 2 ^ 17 * ((2 * h + 1 : ℕ) : ℝ) ^ 16 * (N * (18 * Gc V B y h +
        12 * Gc V B (y + (2 * h + 1) • unit n κ) h + 2 * St V B y h +
        2 * St V B (y + (2 * h + 1) • unit n κ) h + Cerr h * a ^ 2 * M ^ 2)) := mul_le_mul_of_nonneg_left hbig hK
    _ = _ := by ring

open Classical in
/-- The background circulations of the plaquettes based in the blocks at the ends of `𝖼(𝒪)`. -/
noncomputable def Pcirc (S : SeqDom) (n : ℕ) (V : Config N (nn (hS S) S.mT S.k n)) (B : Form1 N (nn (hS S) S.mT S.k n)) :
    ℝ :=
  ∑ z, if RetainedInteriorParentChain.parent S n z ∈ Wends S n then
    ∑ μ : Fin 4, ∑ ν : Fin 4, hs2 (circV V μ ν z B) else 0

open Classical in
/-- **`eq:unit-pairs` at the background** (step 5 of the proof of `thm:unit-lattice`(i)): for `B` with values in `𝔤`
vanishing off `𝖻(𝒪)`, with `Q̃B = 0` on `𝖼(𝒪)`, given the gauges of the pairs on the enlarged boxes with
`‖A_c‖ ≤ a`,
`Σ_{b ∈ 𝖻(𝒪)} hs2 B(b) ≤ 2¹⁷L¹⁶(120 P_c + 16 re𝐆^{(2)}(V, B) + 1024 N C_err a² Σ_b hs2 B(b))`. -/
theorem pairs_sum (S : SeqDom) {n : ℕ} (hn : n < S.k) (hh : 1 ≤ hS S)
    (hn8 : 4 * hS S + 8 ≤ nn (hS S) S.mT S.k n) (hΩ2 : S.Ω (n + 2) = ∅)
    (V : Config N (nn (hS S) S.mT S.k n)) (B : Form1 N (nn (hS S) S.mT S.k n))
    (hB0 : ∀ σ z, (σ, z) ∉ bO S n → B σ z = 0)
    (hreal : ∀ w x, Btil V (up (hS S) S.mT S.k n w) (hS S) x B ∈ G.lie)
    (u : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) → Site (nn (hS S) S.mT S.k n) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (A : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) → Form1 N (nn (hS S) S.mT S.k n))
    (hu : ∀ c ∈ cO S n, ∀ z, ((u c z : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ)
    (hgauge : ∀ c ∈ cO S n, ∀ ρ w, InE (up (hS S) S.mT S.k n c.2) (hS S) c.1 w →
      InE (up (hS S) S.mT S.k n c.2) (hS S) c.1 (w + unit _ ρ) →
      V.gauge (u c) ρ w = moveC (oneC (N := N)) (A c) ρ w)
    {a : ℝ} (hAa : ∀ c ∈ cO S n, ‖A c‖ ≤ a) (ha1 : a ≤ 1 / 512) (ha2 : a ≤ 1 / (2 ^ 17 * hS S))
    (ha3 : a ≤ 1 / (1024 * Lr (hS S)))
    (hQ : ∀ c ∈ cO S n, Qt V (up (hS S) S.mT S.k n c.2) c.1 (hS S) B = 0) :
    ∑ b ∈ Finset.univ.filter (· ∈ bO S n), hs2 (B b.1 b.2) ≤
      2 ^ 17 * ((2 * hS S + 1 : ℕ) : ℝ) ^ 16 *
        (120 * Pcirc S n V B + 16 * (G2 S n V B).re +
          1024 * N * Cerr (hS S) * a ^ 2 * ∑ b : Fin 4 × Site (nn (hS S) S.mT S.k n), hs2 (B b.1 b.2)) := by
  set K := 2 ^ 17 * ((2 * hS S + 1 : ℕ) : ℝ) ^ 16 with hK
  have hK0 : 0 ≤ K := by positivity
  have hup : ∀ (w : Site (nn (hS S) S.mT S.k (n + 1))) (κ : Fin 4),
      up (hS S) S.mT S.k n w + (2 * hS S + 1) • unit _ κ = up (hS S) S.mT S.k n (w + unit _ κ) := fun w κ => by
    rw [LevelsBridge.up_add (hS S) S.mT S.k n hn, up_unit]
  have hsum := sum_bO_le S hn (fun b => hs2 (B b.1 b.2)) (fun _ => hs2_nonneg _)
  have hc : ∀ c ∈ Finset.univ.filter (· ∈ cO S n),
      ∑ x : Pts (hS S), hs2 (B c.1 (ofs (up (hS S) S.mT S.k n c.2) (offP (hS S) x))) ≤
        K * (18 * Gc V B (up (hS S) S.mT S.k n c.2) (hS S) +
          12 * Gc V B (up (hS S) S.mT S.k n (c.2 + unit _ c.1)) (hS S) +
          2 * St V B (up (hS S) S.mT S.k n c.2) (hS S) + 2 * St V B (up (hS S) S.mT S.k n (c.2 + unit _ c.1)) (hS S) +
          Cerr (hS S) * a ^ 2 * ‖restP (InE (up (hS S) S.mT S.k n c.2) (hS S) c.1) B‖ ^ 2) := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    have := pair_background_a hh hn8 V (u c) (hu c hc) (up (hS S) S.mT S.k n c.2) c.1 (A c) (hgauge c hc)
      (hAa c hc) ha1 ha2 ha3 B (hQ c hc)
    rwa [hup] at this
  have hGc0 : ∀ w, 0 ≤ Gc V B (up (hS S) S.mT S.k n w) (hS S) := fun w =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hs2_nonneg _
  have hSt0 : ∀ w, 0 ≤ St V B (up (hS S) S.mT S.k n w) (hS S) := fun w =>
    Finset.sum_nonneg fun _ _ => hs2_nonneg _
  have c1 := count_minus S n (fun w => Gc V B (up (hS S) S.mT S.k n w) (hS S)) hGc0
  have c2 := count_plus S n (fun w => Gc V B (up (hS S) S.mT S.k n w) (hS S)) hGc0
  have c3 := count_minus S n (fun w => St V B (up (hS S) S.mT S.k n w) (hS S)) hSt0
  have c4 := count_plus S n (fun w => St V B (up (hS S) S.mT S.k n w) (hS S)) hSt0
  have hPc : ∑ w ∈ Wends S n, Gc V B (up (hS S) S.mT S.k n w) (hS S) = Pcirc S n V B := by
    unfold Gc Pcirc
    exact sum_Wends_blocks S hn (fun z => ∑ μ : Fin 4, ∑ ν : Fin 4, hs2 (circV V μ ν z B))
  have hSt := St_total S hn hΩ2 V B hB0 hreal
  have hE := sum_restE_sq_le hn (Finset.univ.filter (· ∈ cO S n)) B
  have hBN : ∑ b : Fin 4 × Site (nn (hS S) S.mT S.k n), ‖B b.1 b.2‖ ^ 2 ≤
      N * ∑ b : Fin 4 × Site (nn (hS S) S.mT S.k n), hs2 (B b.1 b.2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have h1 := opNorm_le_sqrt_mul_hs (B b.1 b.2)
    have hN : Real.sqrt N ^ 2 = N := Real.sq_sqrt (Nat.cast_nonneg _)
    calc ‖B b.1 b.2‖ ^ 2 ≤ (Real.sqrt N * hs (B b.1 b.2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = N * hs2 (B b.1 b.2) := by rw [mul_pow, hN, hs_sq]
  have hCa : 0 ≤ Cerr (hS S) * a ^ 2 := mul_nonneg (Cerr_nonneg (hS S)) (sq_nonneg a)
  have hErr : ∑ c ∈ Finset.univ.filter (· ∈ cO S n), Cerr (hS S) * a ^ 2 *
      ‖restP (InE (up (hS S) S.mT S.k n c.2) (hS S) c.1) B‖ ^ 2 ≤
      1024 * N * Cerr (hS S) * a ^ 2 * ∑ b : Fin 4 × Site (nn (hS S) S.mT S.k n), hs2 (B b.1 b.2) := by
    rw [← Finset.mul_sum]
    calc Cerr (hS S) * a ^ 2 * ∑ c ∈ Finset.univ.filter (· ∈ cO S n),
          ‖restP (InE (up (hS S) S.mT S.k n c.2) (hS S) c.1) B‖ ^ 2
        ≤ Cerr (hS S) * a ^ 2 * (1024 * ∑ b : Fin 4 × Site (nn (hS S) S.mT S.k n), ‖B b.1 b.2‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hE hCa
      _ ≤ Cerr (hS S) * a ^ 2 * (1024 * (N * ∑ b : Fin 4 × Site (nn (hS S) S.mT S.k n), hs2 (B b.1 b.2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBN (by norm_num)) hCa
      _ = _ := by ring
  refine hsum.trans ((Finset.sum_le_sum hc).trans ?_)
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hK0
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← Finset.mul_sum] at hErr
  linarith

end PairsSum

end RetainedUnit
end CoreLean
