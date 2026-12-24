module

public import CoreLean.NearActionBound
public import CoreLean.NearDerivatives
public import CoreLean.RAF14

@[expose] public section

/-! # The action term as a function of the field

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`, "The action terms": "`G_z(𝐀) ≔ A(h^{(j)}_z, e^{ia₀𝐀})` …
If `a_j‖𝐀‖` and `a_j²‖∇_id𝐀‖` are at most `α₂ ⩽ 1` near `X_z`, … `|G_z(𝐀)| ⩽ Cα₂²`", with "the union `X'_z ⊂ □^{∼3}` of the
cubes of side `a₀` which meet `X_z`".

`actF S j z A = A(h_z, e^{ia₀𝐀})` for `𝔤^c`-valued fields `𝐀`; the set near `X_z` is `actSet S j z`, the points within
`(L^j + 1)a₀` of `z` in every coordinate, which contains the four corners of every plaquette `p_{μν}(x)` with `h_z(x) ≠ 0`
(`corner_mem_actSet`). If `‖𝐀‖_{X'_z} ⩽ x ⩽ 1/32` in the norm `xNormF` of `prop:near-derivatives`, then
`|G_z(𝐀)| ⩽ 1600x²` (`actF_bound`).
* `ef_sub_norm`, `actSet`, `actF`, `corner_mem_actSet`, `actF_bound`. -/

open Set Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages RetainedVariational PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom)

/-- `‖(x − z)_μ‖ = a₀cd(x_μ − z_μ)`. -/
lemma ef_sub_norm (w z : Site (SequenceAverages.N0 S)) (μ : Fin 4) :
    ‖(S.ef w - S.ef z) μ‖ = Blocks.cd (w μ - z μ) * a0 S := by
  show ‖(emb S.L S.k S.mT w - emb S.L S.k S.mT z) μ‖ = _
  rw [emb_sub_apply, norm_emb_coord S.Lpos (N0_eq S)]

/-- The points within `(L^j + 2)a₀` of `z` in every coordinate. -/
def actSet (j : ℕ) (z : Site (SequenceAverages.N0 S)) : Set (Tor (ellT S.L S.mT)) :=
  {p | ∀ μ, ‖(p - S.ef z) μ‖ ≤ ((S.L : ℝ) ^ j + 2) * a0 S}

/-- **`G_z(𝐀) = A(h_z, e^{ia₀𝐀})`.** -/
def actF {hG : G.LieInput} (j : ℕ) (z : Site (SequenceAverages.N0 S))
    (A : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG) : ℂ :=
  actionW (hBase S.L j z) (expMul (aC S) (liftForm hG A) (fun _ _ => 1))

lemma cd_unit_le (μ ν : Fin 4) : Blocks.cd ((unit (SequenceAverages.N0 S) μ) ν) ≤ 1 := by
  unfold unit
  by_cases h : ν = μ
  · subst h; rw [Pi.single_eq_same]
    have := Blocks.cd_intCast_le (N := SequenceAverages.N0 S) 1
    simpa using this
  · rw [Pi.single_eq_of_ne h]; simp [Blocks.cd]

/-- **The corners of the plaquettes of the support of `h_z` lie in `X'_z`**: `w + d ∈ X'_z` for `h_z(w) ≠ 0` and
`cd(d_κ) ⩽ 2`. -/
lemma corner_mem_actSet {j : ℕ} {z w : Site (SequenceAverages.N0 S)} (hw : hBase S.L j z w ≠ 0)
    {d : Site (SequenceAverages.N0 S)} (hd : ∀ κ, Blocks.cd (d κ) ≤ 2) : S.ef (w + d) ∈ actSet S j z := by
  intro κ
  rw [ef_sub_norm]
  have ha := (eta_pos (k := S.k) S.Lpos)
  have h0 := hBase_ne_zero S.Lpos hw κ
  have h1 : Blocks.cd ((w + d) κ - z κ) ≤ S.L ^ j + 2 := by
    have t1 := Blocks.cd_add_le (w κ - z κ) (d κ)
    have e : (w + d) κ - z κ = (w κ - z κ) + d κ := by simp only [Pi.add_apply]; ring
    rw [e]
    have := hd κ
    omega
  have h1' : (Blocks.cd ((w + d) κ - z κ) : ℝ) ≤ (S.L : ℝ) ^ j + 2 := by exact_mod_cast h1
  exact mul_le_mul_of_nonneg_right h1' ha.le

lemma cd_unit_add_le (μ ν κ : Fin 4) :
    Blocks.cd ((unit (SequenceAverages.N0 S) μ + unit (SequenceAverages.N0 S) ν) κ) ≤ 2 := by
  have := Blocks.cd_add_le ((unit (SequenceAverages.N0 S) μ) κ) ((unit (SequenceAverages.N0 S) ν) κ)
  have h1 := cd_unit_le S μ κ
  have h2 := cd_unit_le S ν κ
  simp only [Pi.add_apply]
  omega

omit [NeZero N] in
/-- The difference of a field along a bond is `a₀` times the gradient. -/
lemma diff_eq_grad (A : Form1 N (SequenceAverages.N0 S)) (μ ν : Fin 4) (w : Site (SequenceAverages.N0 S)) :
    A ν (w + unit _ μ) - A ν w = aC S • Transports.gradU (aC S) (fun _ _ => 1) A (μ, ν) w := by
  rw [← gradL_apply]
  have ha : aC S ≠ 0 := Complex.ofReal_ne_zero.2 (eta_pos (k := S.k) S.Lpos).ne'
  simp [gradL, evL, smul_smul, mul_inv_cancel₀ ha]

/-- **The bound of the action term** (see the module documentation). -/
theorem actF_bound {hG : G.LieInput} {j : ℕ} (z : Site (SequenceAverages.N0 S)) {β x : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ 1 / 32) (A : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG)
    (hA : xNormF S (actSet S j z) j β (liftForm hG A) ≤ x) : ‖actF S j z A‖ ≤ 1600 * x ^ 2 := by
  classical
  set A' := liftForm hG A with hA'
  set ℓ : ℝ := (S.L : ℝ) ^ j with hℓ
  have hℓ1 : 1 ≤ ℓ := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have ha0 := eta_pos (k := S.k) S.Lpos
  have hsp : sp S.L S.k j = ℓ * a0 S := rfl
  have hnorm_a : ‖aC S‖ = a0 S := by
    rw [aC, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
  -- the two numbers of the norm
  have hsup : sp S.L S.k j * sup1On S (actSet S j z) A' ≤ x :=
    (le_max_left _ _).trans ((le_max_left _ _).trans hA)
  have hgr : sp S.L S.k j ^ 2 * supGradOn S (actSet S j z) (fun _ _ => 1) A' ≤ x :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hA)
  set M := x / sp S.L S.k j with hM
  set Gr := x / sp S.L S.k j ^ 2 with hGr
  have hspp : 0 < sp S.L S.k j := by rw [hsp]; positivity
  have hM1 : sup1On S (actSet S j z) A' ≤ M := by rw [hM, le_div_iff₀ hspp]; linarith
  have hG1 : supGradOn S (actSet S j z) (fun _ _ => 1) A' ≤ Gr := by
    rw [hGr, le_div_iff₀ (by positivity)]; linarith
  -- the corners
  have hc : ∀ w, hBase S.L j z w ≠ 0 → ∀ d : Site (SequenceAverages.N0 S), (∀ κ, Blocks.cd (d κ) ≤ 2) →
      w + d ∈ fineSet S (actSet S j z) := fun w hw d hd => corner_mem_actSet S hw hd
  have hd0 : ∀ κ, Blocks.cd ((0 : Site (SequenceAverages.N0 S)) κ) ≤ 2 := fun κ => by simp [Blocks.cd]
  have hd1 : ∀ μ κ, Blocks.cd ((unit (SequenceAverages.N0 S) μ) κ) ≤ 2 := fun μ κ =>
    (cd_unit_le S μ κ).trans (by norm_num)
  have hbond : ∀ w, hBase S.L j z w ≠ 0 → ∀ μ (d : Site (SequenceAverages.N0 S)), (∀ κ, Blocks.cd (d κ) ≤ 1) →
      ‖A' μ (w + d)‖ ≤ M := fun w hw μ d hd => by
    refine le_trans ?_ hM1
    refine le_supOn (f := fun q : Fin 4 × Site (SequenceAverages.N0 S) => ‖A' q.1 q.2‖) (a := (μ, w + d)) ?_
    refine ⟨hc w hw d fun κ => (hd κ).trans (by norm_num), ?_⟩
    rw [add_assoc]
    exact hc w hw _ fun κ => by
      have := Blocks.cd_add_le (d κ) ((unit (SequenceAverages.N0 S) μ) κ)
      have := cd_unit_le S μ κ
      have := hd κ
      simp only [Pi.add_apply]; omega
  have hgrad : ∀ w, hBase S.L j z w ≠ 0 → ∀ μ ν, ‖A' ν (w + unit _ μ) - A' ν w‖ ≤ ‖aC S‖ * Gr := fun w hw μ ν => by
    rw [diff_eq_grad, norm_smul]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hG1) (norm_nonneg _)
    refine le_supOn (f := fun q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 S) =>
      ‖Transports.gradU (aC S) (fun _ _ => 1) A' (q.1, q.2.1) q.2.2‖) (a := (μ, ν, w)) ?_
    refine ⟨by simpa using hc w hw 0 hd0, hc w hw _ (hd1 μ), hc w hw _ (hd1 ν), ?_⟩
    rw [add_assoc]; exact hc w hw _ (cd_unit_add_le S μ ν)
  have hd0' : ∀ κ, Blocks.cd ((0 : Site (SequenceAverages.N0 S)) κ) ≤ 1 := fun κ => by simp [Blocks.cd]
  have hu1 : ∀ μ κ, Blocks.cd ((unit (SequenceAverages.N0 S) μ) κ) ≤ 1 := fun μ κ => cd_unit_le S μ κ
  have hb : ∀ w, hBase S.L j z w ≠ 0 → ∀ μ ν : Fin 4, ‖A' μ w‖ ≤ M ∧ ‖A' ν (w + unit _ μ)‖ ≤ M ∧
      ‖A' μ (w + unit _ ν)‖ ≤ M ∧ ‖A' ν w‖ ≤ M ∧ ‖A' ν (w + unit _ μ) - A' ν w‖ ≤ ‖aC S‖ * Gr ∧
      ‖A' μ (w + unit _ ν) - A' μ w‖ ≤ ‖aC S‖ * Gr := fun w hw μ ν =>
    ⟨by simpa using hbond w hw μ 0 hd0', hbond w hw ν _ (hu1 μ), hbond w hw μ _ (hu1 ν),
      by simpa using hbond w hw ν 0 hd0', hgrad w hw μ ν, hgrad w hw ν μ⟩
  -- the numbers of the bound
  have hEa : ‖aC S‖ * (4 * M) = 4 * x / ℓ := by
    rw [hnorm_a, hM, hsp]; field_simp
  have hEb : 2 * ‖aC S‖ ^ 2 * Gr + (‖aC S‖ * (4 * M)) ^ 2 = (2 * x + 16 * x ^ 2) / ℓ ^ 2 := by
    rw [hEa, hnorm_a, hGr, hsp]; field_simp; ring
  have hs : ‖aC S‖ * (4 * M) ≤ 1 := by
    rw [hEa, div_le_one (by linarith)]; linarith
  have hsmall : 2 * ‖aC S‖ ^ 2 * Gr + (‖aC S‖ * (4 * M)) ^ 2 ≤ 1 / 2 := by
    rw [hEb, div_le_iff₀ (by positivity)]
    have : 1 ≤ ℓ ^ 2 := one_le_pow₀ hℓ1
    nlinarith
  have hmain := actionW_moveC_le (aC S) (hBase S.L j z) (hBase_nonneg S.L j z) (hBase_le_one S.Lpos j z) A' hb hs
    hsmall
  have hcard := card_hBase_support (n := SequenceAverages.N0 S) S.Lpos j z
  unfold actF
  rw [WalkLocal.expMul_eq_moveC (S := S)]
  refine hmain.trans ?_
  rw [hEb]
  have hcard' : ((Finset.univ.filter fun w : Site (SequenceAverages.N0 S) => hBase S.L j z w ≠ 0).card : ℝ) ≤
      16 * ℓ ^ 4 := by
    have : (((2 * S.L ^ j) ^ 4 : ℕ) : ℝ) = 16 * ℓ ^ 4 := by rw [hℓ]; push_cast; ring
    rw [← this]; exact_mod_cast hcard
  have hq : 0 ≤ ((2 * x + 16 * x ^ 2) / ℓ ^ 2) ^ 2 := sq_nonneg _
  calc 16 * ((Finset.univ.filter fun w : Site (SequenceAverages.N0 S) => hBase S.L j z w ≠ 0).card : ℝ) *
        ((2 * x + 16 * x ^ 2) / ℓ ^ 2) ^ 2 ≤ 16 * (16 * ℓ ^ 4) * ((2 * x + 16 * x ^ 2) / ℓ ^ 2) ^ 2 := by
        gcongr
    _ = 256 * (2 * x + 16 * x ^ 2) ^ 2 := by field_simp; ring
    _ ≤ 1600 * x ^ 2 := by
        have h1 : 2 * x + 16 * x ^ 2 ≤ 5 / 2 * x := by nlinarith
        have h0 : 0 ≤ 2 * x + 16 * x ^ 2 := by positivity
        have := mul_le_mul h1 h1 h0 (by linarith)
        nlinarith

end RetainedSmallField
end CoreLean

end
