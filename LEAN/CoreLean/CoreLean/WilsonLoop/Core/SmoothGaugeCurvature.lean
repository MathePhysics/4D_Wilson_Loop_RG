module

public import CoreLean.CurvatureProduct
public import CoreLean.WilsonLoop.Core.AverageOrderMoved
public import CoreLean.WilsonLoop.Core.BlockCirculation
public import CoreLean.WilsonLoop.Core.BlockDistances
public import CoreLean.WilsonLoop.Core.BoxFrames
public import CoreLean.WilsonLoop.Core.CurvatureAtPlaquette
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.Commutator
public import CoreLean.WilsonLoop.Lattice.ConfigHol
public import CoreLean.WilsonLoop.Lattice.TrivialPlaquettes

/-!
# The curvature of a field with a smooth gauge

Let `X` be a gauge field on the lattice of the spacing `b` which is `e^{ibA}` in a gauge on a set
`Λ`, where `A` and its first differences are small in a unit `s ≥ b`.  Then the curvature `F(X^u)`
is `∂A + i[A, A]` up to the order `b / s`, and the values of `F(X)`, transported to a base point
`y₀` along the axial paths, differ on a box of the side `L` by the oscillation of the first
differences of `A` and a term of the order `L b / s` (Supplement,
`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`, the proof of `lem:artefact-minimiser`).

## Main definitions

* `CoreLean.WilsonLoop.IsSmoothForm`: `V = e^{ibA}` on the bonds of `Λ`, with bounds of `A`, of its
  first differences and of their oscillation in the unit `s`.

## Main statements

* `CoreLean.WilsonLoop.IsSmoothForm.norm_curv_sub_le`: `F(V) = ∂A + i[A_μ, A_ν] + E`.
* `CoreLean.WilsonLoop.IsSmoothForm.norm_Ad_uG_curv_sub_le`: the oscillation of the transported
  curvature.

## References

* Supplement, `lem:artefact-minimiser`; Core, `lem:product-plaquette`, `eq:four-exponentials`,
  `lem:current-expansion`(i), `def:transports`.
-/

@[expose] public section

open Finset Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open Blocks LatticeKappa LatticePaths RegularAverages RelativeAverage Transports

namespace WilsonLoop

variable [NeZero n] {b s t w : ℝ} {Λ : Finset (Site n)} {V : Config N n} {A : Form1 N n}

/-- The remainder of `curvature_product` for `m₀ = t / s`, `m₁ = t / s²` in the unit `s`. -/
private theorem sq_mul_curvature_remainder_le {b s t c : ℝ} (hc : 0 ≤ c) (hs : 0 < s) (hb : 0 < b)
    (hbs : b ≤ s) (ht₀ : 0 ≤ t) (ht : t ≤ 1) :
    s ^ 2 * (c * b * (6 * (t / s) * (t / s ^ 2) + b * (t / s ^ 2) ^ 2 + 44 * (t / s) ^ 3)) ≤
      51 * c * t ^ 2 * (b / s) := by
  have e : s ^ 2 * (c * b * (6 * (t / s) * (t / s ^ 2) + b * (t / s ^ 2) ^ 2 +
      44 * (t / s) ^ 3)) = c * (6 * t ^ 2 + b / s * t ^ 2 + 44 * t ^ 3) * (b / s) := by
    field_simp
  have h₁ : b / s * t ^ 2 ≤ t ^ 2 := mul_le_of_le_one_left (sq_nonneg t) ((div_le_one hs).2 hbs)
  have h₂ : t ^ 3 ≤ t ^ 2 := pow_le_pow_of_le_one ht₀ ht (by norm_num)
  rw [e]
  calc _ ≤ c * (51 * t ^ 2) * (b / s) := by gcongr; linarith
    _ = _ := by ring

/-- **A smooth form of a configuration on a set**: `V = e^{ibA}` on the bonds of `Λ` with a form
`A` with values in `𝔤`, `s‖A‖ ≤ t` and `s²‖∇A‖ ≤ t` in the unit `s`, and the first differences at
two inner sites differ by at most `w / s²`.  A frame `IsBoxFrame` in the unit `a_n` gives one for
the spacing `b = a₀` and the unit `s = a_n` (`IsBoxFrame.isSmoothForm`); here `b` and `s` are
arbitrary, and the Hölder bound is replaced by one number `w`. -/
structure IsSmoothForm (G : GaugeGroup N) (b s : ℝ) (Λ : Finset (Site n)) (V : Config N n)
    (A : Form1 N n) (t w : ℝ) : Prop where
  /-- The form has its values in `𝔤`. -/
  form_mem : ∀ c ∈ bondsIn Λ, A c.1 c.2 ∈ G.lie
  /-- `V = e^{ibA}`. -/
  eq_expU : ∀ c ∈ bondsIn Λ, V c.1 c.2 = expU ((Complex.I * (b : ℂ)) • A c.1 c.2)
  /-- The bound of the form. -/
  norm_le : ∀ c ∈ bondsIn Λ, s * ‖A c.1 c.2‖ ≤ t
  /-- The bound of the first differences. -/
  norm_gradU_le : ∀ x, IsInnerSite Λ x → s ^ 2 * ‖fun i ↦ gradU (b : ℂ) 1 A i x‖ ≤ t
  /-- The bound of the oscillation of the first differences. -/
  norm_gradU_sub_le : ∀ x z, IsInnerSite Λ x → IsInnerSite Λ z →
    s ^ 2 * ‖fun i ↦ gradU (b : ℂ) 1 A i z - gradU (b : ℂ) 1 A i x‖ ≤ w

namespace IsSmoothForm

/-- A smooth form on a set is one on every smaller set. -/
theorem mono (h : IsSmoothForm G b s Λ V A t w) {Λ' : Finset (Site n)} (hΛ : Λ' ⊆ Λ) :
    IsSmoothForm G b s Λ' V A t w where
  form_mem c hc := h.form_mem c (bondsIn_mono hΛ hc)
  eq_expU c hc := h.eq_expU c (bondsIn_mono hΛ hc)
  norm_le c hc := h.norm_le c (bondsIn_mono hΛ hc)
  norm_gradU_le x hx := h.norm_gradU_le x (hx.mono hΛ)
  norm_gradU_sub_le x z hx hz := h.norm_gradU_sub_le x z (hx.mono hΛ) (hz.mono hΛ)

/-- A smooth form with two constants is one with all larger constants. -/
theorem mono_const (h : IsSmoothForm G b s Λ V A t w) {t' w' : ℝ} (ht : t ≤ t') (hw : w ≤ w') :
    IsSmoothForm G b s Λ V A t' w' where
  form_mem := h.form_mem
  eq_expU := h.eq_expU
  norm_le c hc := (h.norm_le c hc).trans ht
  norm_gradU_le x hx := (h.norm_gradU_le x hx).trans ht
  norm_gradU_sub_le x z hx hz := (h.norm_gradU_sub_le x z hx hz).trans hw

/-- A smooth form, continued by `0` to a form on all bonds with values in `𝔤^c`. -/
theorem exists_extension (h : IsSmoothForm G b s Λ V A t w) (hG : G.LieInput) :
    ∃ A' : Form1 N n, (∀ μ x, A' μ x ∈ G.lieC) ∧ ∀ c ∈ bondsIn Λ, A' c.1 c.2 = A c.1 c.2 := by
  classical
  refine ⟨fun μ x ↦ if (μ, x) ∈ bondsIn Λ then A μ x else 0, fun μ x ↦ ?_,
    fun c hc ↦ ite_eq_left hc⟩
  dsimp only
  split_ifs with hc
  · exact G.lie_subset_lieC (h.form_mem _ hc)
  · exact (GaugeGroup.lieCSubmodule hG).zero_mem

/-- At a plaquette with an inner first corner `F(V) = F(e^{ibA'})` for a form `A'` equal to `A` on
the bonds of `Λ`. -/
theorem curv_expMul_one_eq (h : IsSmoothForm G b s Λ V A t w) (hG : G.LieInput) {A' : Form1 N n}
    (hA' : ∀ c ∈ bondsIn Λ, A' c.1 c.2 = A c.1 c.2) {x : Site n} (hx : IsInnerSite Λ x)
    (μ ν : Fin 4) : curv (b : ℂ) hG (expMul (b : ℂ) A' 1) μ ν x = curv (b : ℂ) hG V μ ν x := by
  have hexp {μ x} (hc : (μ, x) ∈ bondsIn Λ) : expMul (b : ℂ) A' 1 μ x = V μ x := by
    rw [expMul, hA' _ hc, h.eq_expU _ hc, Pi.one_apply, Pi.one_apply, mul_one]
  simp only [curv, plaq_eq, hexp (hx μ).1, hexp (hx ν).1, hexp ((hx ν).2 μ), hexp ((hx μ).2 ν)]

variable (h : IsSmoothForm G b s Λ V A t w) (hs : 0 < s) {x z : Site n}
include h hs

/-- `‖A‖ ≤ t / s` at the inner sites. -/
theorem norm_apply_le (hx : IsInnerSite Λ x) (μ : Fin 4) : ‖A μ x‖ ≤ t / s :=
  (le_div_iff₀' hs).2 (h.norm_le (μ, x) (hx μ).1)

/-- `‖∂_μ A_ν‖ ≤ t / s²` at the inner sites. -/
theorem norm_Dfw_le (hx : IsInnerSite Λ x) (μ ν : Fin 4) :
    ‖Dfw (b : ℂ) 1 μ (A ν) x‖ ≤ t / s ^ 2 :=
  (norm_le_pi_norm (fun i ↦ gradU (b : ℂ) 1 A i x) (μ, ν)).trans
    ((le_div_iff₀' (by positivity)).2 (h.norm_gradU_le x hx))

/-- `∂_μ A_ν` at two inner sites differs by at most `w / s²`. -/
theorem norm_Dfw_sub_le (hx : IsInnerSite Λ x) (hz : IsInnerSite Λ z) (μ ν : Fin 4) :
    ‖Dfw (b : ℂ) 1 μ (A ν) z - Dfw (b : ℂ) 1 μ (A ν) x‖ ≤ w / s ^ 2 :=
  (norm_le_pi_norm (fun i ↦ gradU (b : ℂ) 1 A i z - gradU (b : ℂ) 1 A i x) (μ, ν)).trans
    ((le_div_iff₀' (by positivity)).2 (h.norm_gradU_sub_le x z hx hz))

/-- One step changes the form by at most `b t / s²`. -/
theorem norm_add_unit_sub_le (hb : 0 < b) (hx : IsInnerSite Λ x) (μ ν : Fin 4) :
    ‖A ν (x + unit n μ) - A ν x‖ ≤ b * (t / s ^ 2) := by
  have h₁ := h.norm_Dfw_le hs hx μ ν
  have e : Dfw (b : ℂ) (1 : Config N n) μ (A ν) x = (b : ℂ)⁻¹ • (A ν (x + unit n μ) - A ν x) := by
    simp only [Dfw, Pi.one_apply, Ad_one]
  rwa [e, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hb.le,
    inv_mul_le_iff₀ hb] at h₁

/-- **The curvature of `e^{ibA}`** (Supplement, the proof of `lem:artefact-minimiser`; upstream's
`curvature_product` at the trivial field): `F(V) = ∂A + i[A_μ, A_ν] + E` at a plaquette with an
inner first corner, with `s²‖E‖ ≤ 51 √N t² b / s`. -/
theorem norm_curv_sub_le [NeZero N] (hG : G.LieInput) (hb : 0 < b) (hbs : b ≤ s) (ht : t ≤ 1 / 48)
    (hx : IsInnerSite Λ x) (μ ν : Fin 4) :
    s ^ 2 * ‖curv (b : ℂ) hG V μ ν x - D1 (b : ℂ) 1 A μ ν x -
      Complex.I • (A μ x * A ν x - A ν x * A μ x)‖ ≤ 51 * Real.sqrt N * t ^ 2 * (b / s) := by
  have ht₀ : 0 ≤ t := (mul_nonneg hs.le (norm_nonneg _)).trans (h.norm_le (μ, x) (hx μ).1)
  obtain ⟨A', hA'C, hA'⟩ := h.exists_extension hG
  have hA'x {μ x} (hc : (μ, x) ∈ bondsIn Λ) : A' μ x = A μ x := hA' _ hc
  have hD (μ ν : Fin 4) : Dfw (b : ℂ) (1 : Config N n) μ (A' ν) x = Dfw (b : ℂ) 1 μ (A ν) x := by
    simp only [Dfw, hA'x (hx ν).1, hA'x ((hx ν).2 μ)]
  have hval {μ z} (hc : (μ, z) ∈ bondsIn Λ) : ‖A μ z‖ ≤ t / s :=
    (le_div_iff₀' hs).2 (h.norm_le (μ, z) hc)
  have hts : 0 ≤ t / s := by positivity
  have key := curvature_product (b : ℂ) hG (Complex.ofReal_ne_zero.2 hb.ne') 1
    (fun _ _ ↦ one_mem _) A' hA'C μ ν x (m₀ := t / s) (m₁ := t / s ^ 2) (ω := 0)
    (by rw [hA'x (hx μ).1]; exact hval (hx μ).1) (by rw [hA'x (hx ν).1]; exact hval (hx ν).1)
    (by
      rw [Pi.one_apply, Pi.one_apply, Ad_one, hA'x ((hx ν).2 μ)]
      linarith [hval ((hx ν).2 μ)])
    (by
      rw [Pi.one_apply, Pi.one_apply, Ad_one, norm_neg, hA'x ((hx μ).2 ν)]
      linarith [hval ((hx μ).2 ν)])
    (by rw [hD]; exact h.norm_Dfw_le hs hx μ ν) (by rw [hD]; exact h.norm_Dfw_le hs hx ν μ)
    (by simp [plaq_eq]) (by norm_num) (by
      rw [Complex.norm_real, Real.norm_of_nonneg hb.le, ← mul_div_assoc, div_le_iff₀ hs]
      nlinarith)
  rw [h.curv_expMul_one_eq hG hA' hx, curv_one, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply,
    sub_zero, D1, hD, hD, ← D1, hA'x (hx μ).1, hA'x (hx ν).1, Complex.norm_real,
    Real.norm_of_nonneg hb.le, mul_zero, mul_zero, add_zero] at key
  exact (mul_le_mul_of_nonneg_left key (by positivity)).trans
    (sq_mul_curvature_remainder_le (Real.sqrt_nonneg _) hs hb hbs ht₀ (by linarith))

/-- **The form changes along a path of `m` bonds by at most `m b t / s²`**, if the sites of the path
are inner sites. -/
theorem norm_endpt_sub_le [NeZero N] (hb : 0 < b) (ht₀ : 0 ≤ t) {γ : List (Bond n)} (hc : Chain x γ)
    (hγ : ∀ c ∈ γ, IsInnerSite Λ c.site ∧ IsInnerSite Λ c.plus) {m : ℕ} (hm : γ.length ≤ m)
    (σ : Fin 4) : ‖A σ (endpt x γ) - A σ x‖ ≤ m * (b * (t / s ^ 2)) := by
  classical
  have h₁ := norm_BsumL_sub_gradient_le (B := 0) (g := A σ) (W := univ.filter (IsInnerSite Λ))
    (ρ := b * (t / s ^ 2)) (by positivity) (fun c hc ↦ by
      rw [Pi.zero_apply, Pi.zero_apply, zero_sub, norm_neg]
      exact h.norm_add_unit_sub_le hs hb (mem_filter.1 (mem_bondsIn.1 hc).1).2 c.1 σ)
    (γ := γ) (fun c hc ↦ by simpa using hγ c hc) hc
  rw [map_zero, zero_sub, norm_neg] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity))

/-- **The transport along a short path is near `1`**: `‖V(γ) - 1‖ ≤ 2 |γ| b t / s` for a path `γ` of
inner sites with `|γ| b t / s ≤ 1 / 8`. -/
theorem norm_hol_sub_one_le (hb : 0 < b) (ht₀ : 0 ≤ t) {γ : List (Bond n)}
    (hγ : ∀ c ∈ γ, IsInnerSite Λ c.site ∧ IsInnerSite Λ c.plus)
    (hlen : γ.length * (b * (t / s)) ≤ 1 / 8) :
    ‖((V.hol γ : GLN) : Mat) - 1‖ ≤ 2 * (γ.length * (b * (t / s))) := by
  have h₁ := Config.norm_hol_sub_one_le_exp (U := V) (S := IsInnerSite Λ) (a := b * (t / s))
    (fun ρ x hx _ ↦ by
      have e : V ρ x = expU ((Complex.I * (b : ℂ)) • A ρ x) := h.eq_expU (ρ, x) (hx ρ).1
      have h₂ : ‖(Complex.I * (b : ℂ)) • A ρ x‖ ≤ b * (t / s) := by
        rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg hb.le]
        exact mul_le_mul_of_nonneg_left (h.norm_apply_le hs hx ρ) hb.le
      have h₃ := norm_expU_sub_one_le ((Complex.I * (b : ℂ)) • A ρ x)
      have h₄ := Real.exp_le_exp.2 h₂
      rw [e]
      exact ⟨h₃.1.trans (by linarith), h₃.2.trans (by linarith)⟩) hγ
  have h₀ : 0 ≤ γ.length * (b * (t / s)) := by positivity
  linarith [exp_sub_one_le_eighth h₀ hlen]

/-- **The oscillation of the curvature** (Supplement, the proof of `lem:artefact-minimiser`): if `z`
is reached from `y₀` along a path of at most `m` bonds, whose sites are inner sites, then
`s²‖F(V)(z) - F(V)(y₀)‖ ≤ 2 w + 106 √N t² (m b) / s`. -/
theorem norm_curv_sub_curv_le [NeZero N] (hG : G.LieInput) (hb : 0 < b) (hbs : b ≤ s)
    (ht : t ≤ 1 / 48) {γ : List (Bond n)} (hc : Chain x γ)
    (hγ : ∀ c ∈ γ, IsInnerSite Λ c.site ∧ IsInnerSite Λ c.plus) (hx : IsInnerSite Λ x)
    (hz : IsInnerSite Λ (endpt x γ)) {m : ℕ} (hm : γ.length ≤ m) (hm₁ : 1 ≤ m) (μ ν : Fin 4) :
    s ^ 2 * ‖curv (b : ℂ) hG V μ ν (endpt x γ) - curv (b : ℂ) hG V μ ν x‖ ≤
      2 * w + 106 * Real.sqrt N * t ^ 2 * (m * b / s) := by
  have ht₀ : 0 ≤ t := (mul_nonneg hs.le (norm_nonneg _)).trans (h.norm_le (μ, x) (hx μ).1)
  have hA (σ : Fin 4) := h.norm_endpt_sub_le hs hb ht₀ hc hγ hm σ
  set z := endpt x γ
  have hm₁' : (1 : ℝ) ≤ m := by exact_mod_cast hm₁
  have hcomm : ‖Complex.I • (A μ z * A ν z - A ν z * A μ z) -
      Complex.I • (A μ x * A ν x - A ν x * A μ x)‖ ≤ 4 * (t / s * (m * (b * (t / s ^ 2)))) := by
    rw [← smul_sub, norm_smul, Complex.norm_I, one_mul]
    exact norm_commutator_sub_commutator_le (h.norm_apply_le hs hz μ) (h.norm_apply_le hs hz ν)
      (h.norm_apply_le hs hx μ) (h.norm_apply_le hs hx ν) (hA μ) (hA ν)
  have hD : ‖D1 (b : ℂ) 1 A μ ν z - D1 (b : ℂ) 1 A μ ν x‖ ≤ 2 * (w / s ^ 2) := by
    rw [D1, D1, sub_sub_sub_comm]
    refine (norm_sub_le _ _).trans ?_
    linarith [h.norm_Dfw_sub_le hs hx hz μ ν, h.norm_Dfw_sub_le hs hx hz ν μ]
  have hEz := h.norm_curv_sub_le hs hG hb hbs ht hz μ ν
  have hEx := h.norm_curv_sub_le hs hG hb hbs ht hx μ ν
  set Dz := D1 (b : ℂ) 1 A μ ν z
  set Dx := D1 (b : ℂ) 1 A μ ν x
  set Cz := Complex.I • (A μ z * A ν z - A ν z * A μ z)
  set Cx := Complex.I • (A μ x * A ν x - A ν x * A μ x)
  set Fz := curv (b : ℂ) hG V μ ν z
  set Fx := curv (b : ℂ) hG V μ ν x
  have htri : ‖Fz - Fx‖ ≤ ‖Fz - Dz - Cz‖ + ‖Dz - Dx‖ + ‖Cz - Cx‖ + ‖Fx - Dx - Cx‖ := by
    have e : Fz - Fx = (Fz - Dz - Cz) + (Dz - Dx) + (Cz - Cx) - (Fx - Dx - Cx) := by abel
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add_left (norm_add₃_le) _)
  have hD' : s ^ 2 * ‖Dz - Dx‖ ≤ 2 * w := by
    refine (mul_le_mul_of_nonneg_left hD (by positivity)).trans_eq ?_
    field_simp
  have hC' : s ^ 2 * ‖Cz - Cx‖ ≤ 4 * t ^ 2 * (m * b / s) := by
    refine (mul_le_mul_of_nonneg_left hcomm (by positivity)).trans_eq ?_
    field_simp
  have hN : 1 ≤ Real.sqrt N := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le (n := N))
  have hσ : b / s ≤ m * b / s := by
    gcongr
    exact le_mul_of_one_le_left hb.le hm₁'
  have hE' : 51 * Real.sqrt N * t ^ 2 * (b / s) ≤ 51 * Real.sqrt N * t ^ 2 * (m * b / s) := by
    gcongr
  have hC'' : 4 * t ^ 2 * (m * b / s) ≤ 4 * Real.sqrt N * t ^ 2 * (m * b / s) := by
    gcongr
    linarith
  have := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ s ^ 2)
  linarith

/-- The curvature of a smooth field is at most `5 √N t / s²`. -/
theorem norm_curv_le [NeZero N] (hG : G.LieInput) (hb : 0 < b) (hbs : b ≤ s) (ht : t ≤ 1 / 48)
    (hx : IsInnerSite Λ x) (μ ν : Fin 4) :
    s ^ 2 * ‖curv (b : ℂ) hG V μ ν x‖ ≤ 5 * Real.sqrt N * t := by
  have ht₀ : 0 ≤ t := (mul_nonneg hs.le (norm_nonneg _)).trans (h.norm_le (μ, x) (hx μ).1)
  have hN : 1 ≤ Real.sqrt N := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le (n := N))
  have hE := h.norm_curv_sub_le hs hG hb hbs ht hx μ ν
  have hD : s ^ 2 * ‖D1 (b : ℂ) 1 A μ ν x‖ ≤ 2 * t := by
    have : ‖D1 (b : ℂ) 1 A μ ν x‖ ≤ 2 * (t / s ^ 2) := by
      rw [D1]
      refine (norm_sub_le _ _).trans ?_
      linarith [h.norm_Dfw_le hs hx μ ν, h.norm_Dfw_le hs hx ν μ]
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq ?_
    field_simp
  have hC : s ^ 2 * ‖Complex.I • (A μ x * A ν x - A ν x * A μ x)‖ ≤ 2 * t ^ 2 := by
    have hmul (μ ν : Fin 4) : ‖A μ x * A ν x‖ ≤ (t / s) * (t / s) :=
      (norm_mul_le _ _).trans (mul_le_mul (h.norm_apply_le hs hx μ) (h.norm_apply_le hs hx ν)
        (norm_nonneg _) (by positivity))
    have : ‖Complex.I • (A μ x * A ν x - A ν x * A μ x)‖ ≤ 2 * ((t / s) * (t / s)) := by
      rw [norm_smul, Complex.norm_I, one_mul]
      refine (norm_sub_le _ _).trans ?_
      linarith [hmul μ ν, hmul ν μ]
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq ?_
    field_simp
  set D := D1 (b : ℂ) 1 A μ ν x
  set C := Complex.I • (A μ x * A ν x - A ν x * A μ x)
  set F := curv (b : ℂ) hG V μ ν x
  have htri : ‖F‖ ≤ ‖F - D - C‖ + ‖D‖ + ‖C‖ := by
    calc ‖F‖ = ‖(F - D - C) + D + C‖ := by congr 1; abel
      _ ≤ _ := norm_add₃_le
  have h₁ := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ s ^ 2)
  have h₂ : 51 * Real.sqrt N * t ^ 2 * (b / s) ≤ 51 * Real.sqrt N * t ^ 2 :=
    mul_le_of_le_one_right (by positivity) ((div_le_one hs).2 hbs)
  have h₃ : t ^ 2 ≤ 1 / 48 * t := by nlinarith
  have h₄ : 51 * Real.sqrt N * t ^ 2 ≤ 51 * Real.sqrt N * (1 / 48 * t) := by gcongr
  have h₅ : t ≤ Real.sqrt N * t := le_mul_of_one_le_left ht₀ hN
  nlinarith

end IsSmoothForm

/-! ### The oscillation of the transported curvature -/

/-- **The axial path to a point of the box** `-h ≤ (z - y₀)_σ ≤ 3h + 1`: it has at most `6 (2h + 1)`
bonds, and its sites lie within `3h + 1` of `y₀`. -/
theorem length_stair_rep_le {y₀ z : Site n} {h : ℕ}
    (hz : ∀ σ, AxialReference.rep y₀ h z σ ≤ 3 * h + 1) :
    (stair y₀ (AxialReference.rep y₀ h z) [0, 1, 2, 3] 0).length ≤ 6 * (2 * h + 1) ∧
      ∀ c ∈ stair y₀ (AxialReference.rep y₀ h z) [0, 1, 2, 3] 0,
        dinf c.site y₀ ≤ 3 * h + 1 ∧ dinf c.plus y₀ ≤ 3 * h + 1 := by
  have hr (σ) : (AxialReference.rep y₀ h z σ).natAbs ≤ 3 * h + 1 := by
    have := (AxialReference.rep_range y₀ h z σ).1
    have := hz σ
    omega
  have hball {v : Fin 4 → ℤ} (hv : Partial 0 (AxialReference.rep y₀ h z) [0, 1, 2, 3] v) :
      dinf (ofs y₀ v) y₀ ≤ 3 * h + 1 := by
    refine dinf_le_iff.2 fun σ ↦ ?_
    have h₁ := (hv σ).2 (by fin_cases σ <;> simp)
    have h₂ := hr σ
    have e : ofs y₀ v σ - y₀ σ = ((v σ : ℤ) : ZMod n) := by simp [ofs]
    rw [e]
    refine (cd_intCast_le _).trans ?_
    simp only [LatticePaths.Btw, Pi.zero_apply, sub_zero] at h₁
    omega
  refine ⟨?_, fun c hc ↦ ?_⟩
  · rw [length_stair]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have := hr 0; have := hr 1; have := hr 2; have := hr 3
    omega
  · obtain ⟨v, v', hv, hv', e, e'⟩ := mem_stair _ _ _ _ (by decide) c hc
    rw [e, e']
    exact ⟨hball hv, hball hv'⟩

/-- **The curvature transported along a path, read in a gauge** `u` with values in `G` at the two
ends of the path `γ` from `y₀` to `z`: `Ad_{X(γ)} F(X)(z)` differs from `Ad_{u(y₀)}⁻¹ F(X^u)(y₀)` by
at most `2 ‖X^u(γ) - 1‖ ‖F(X^u)(z)‖ + ‖F(X^u)(z) - F(X^u)(y₀)‖`. -/
theorem norm_Ad_hol_curv_sub_le (a : ℂ) (hG : G.LieInput) {X : Config N n} (hX : IsGField G X)
    {u : Site n → GLN} {y₀ : Site n} {γ : List (Bond n)} (hc : Chain y₀ γ)
    (h₀ : u y₀ ∈ G.carrier) (h₁ : u (endpt y₀ γ) ∈ G.carrier) (μ ν : Fin 4) :
    ‖Ad (X.hol γ) (curv a hG X μ ν (endpt y₀ γ)) -
        Ad (u y₀)⁻¹ (curv a hG (X.gauge u) μ ν y₀)‖ ≤
      2 * ‖(((X.gauge u).hol γ : GLN) : Mat) - 1‖ *
          ‖curv a hG (X.gauge u) μ ν (endpt y₀ γ)‖ +
        ‖curv a hG (X.gauge u) μ ν (endpt y₀ γ) - curv a hG (X.gauge u) μ ν y₀‖ := by
  have hhol := RegularAverages.hol_gauge X u γ y₀ hc
  have hgG : (X.gauge u).hol γ ∈ G.carrier := hhol ▸
    mul_mem (mul_mem h₀ (hX.hol_mem _)) (inv_mem h₁)
  have e : Ad (X.hol γ) (curv a hG X μ ν (endpt y₀ γ)) -
      Ad (u y₀)⁻¹ (curv a hG (X.gauge u) μ ν y₀) =
      Ad (u y₀)⁻¹ (Ad ((X.gauge u).hol γ) (curv a hG (X.gauge u) μ ν (endpt y₀ γ)) -
        curv a hG (X.gauge u) μ ν y₀) := by
    rw [curv_gauge_apply _ hG X u μ ν h₁, Ad_sub, ← Ad_mul, ← Ad_mul, hhol]
    congr 2
    group
  rw [e, G.opNorm_Ad (inv_mem h₀),
    ← sub_add_sub_cancel _ (curv a hG (X.gauge u) μ ν (endpt y₀ γ)) (curv a hG (X.gauge u) μ ν y₀)]
  exact (norm_add_le _ _).trans (add_le_add_left (norm_Ad_sub_le_of_isU (G.unitary _ hgG) _) _)

/-- **The oscillation of the curvature transported along the axial paths** (Supplement, the proof of
`lem:artefact-minimiser`, "The bound of `K_X`"): let `X` be a gauge field with a gauge `u` on `Λ` in
which it has a smooth form in the unit `s`.  If `Λ` contains the sites near the box
`-h ≤ (z - y₀)_σ ≤ 3h + 1`, then at the points `z` of the box the values `Ad_{X(τ_z)} F(X)(z)`,
transported to `y₀` along the axial paths, differ from one matrix by at most
`2 w + 2¹⁰ √N t² L b / s` in the unit `s`, with `L = 2h + 1`. -/
theorem IsSmoothForm.norm_Ad_uG_curv_sub_le [NeZero N] (hG : G.LieInput) {X : Config N n}
    (hX : IsGField G X) {u : Site n → GLN} (hu : ∀ x ∈ Λ, u x ∈ G.carrier)
    (H : IsSmoothForm G b s Λ (X.gauge u) A t w) (hb : 0 < b) {h : ℕ}
    (hbs : (2 * h + 1 : ℕ) * b ≤ s) (ht : t ≤ 1 / 48) {y₀ z : Site n}
    (hΛ : ∀ x, dinf x y₀ ≤ 3 * h + 1 → IsInnerSite Λ x)
    (hz : ∀ σ, AxialReference.rep y₀ h z σ ≤ 3 * h + 1) (μ ν : Fin 4) :
    s ^ 2 * ‖Ad (uG X y₀ h z) (curv (b : ℂ) hG X μ ν z) -
        Ad (u y₀)⁻¹ (curv (b : ℂ) hG (X.gauge u) μ ν y₀)‖ ≤
      2 * w + 2 ^ 10 * Real.sqrt N * t ^ 2 * ((2 * h + 1 : ℕ) * b / s) := by
  have hL : (1 : ℝ) ≤ (2 * h + 1 : ℕ) := by exact_mod_cast Nat.le_add_left 1 (2 * h)
  have hbs' : b ≤ s := (le_mul_of_one_le_left hb.le hL).trans hbs
  have hs : 0 < s := hb.trans_le hbs'
  obtain ⟨hlen, hsites⟩ := length_stair_rep_le hz
  obtain ⟨hc, he⟩ := chain_endpt_stair y₀ (AxialReference.rep y₀ h z) [0, 1, 2, 3] 0
  rw [ofs_zero, zero_add, offs_perm _ (List.Perm.refl _), StraightExtension.ofs_rep] at he
  rw [ofs_zero] at hc
  set γ := stair y₀ (AxialReference.rep y₀ h z) [0, 1, 2, 3] 0 with hγ
  have hy₀ : IsInnerSite Λ y₀ := hΛ y₀ (by simp)
  have hzi : IsInnerSite Λ z :=
    hΛ z (dinf_le_of_rep_le (h := h) (d := 3 * h + 1) (by omega) fun σ ↦ by exact_mod_cast hz σ)
  have hmem {x} (hx : IsInnerSite Λ x) : u x ∈ G.carrier := hu x (mem_bondsIn.1 (hx 0).1).1
  have hin : ∀ c ∈ γ, IsInnerSite Λ c.site ∧ IsInnerSite Λ c.plus := fun c hc ↦
    ⟨hΛ _ (hsites c hc).1, hΛ _ (hsites c hc).2⟩
  have ht₀ : 0 ≤ t := (mul_nonneg hs.le (norm_nonneg _)).trans (H.norm_le (μ, y₀) (hy₀ μ).1)
  set σ := (2 * h + 1 : ℕ) * b / s with hσ
  have hσ₀ : 0 ≤ σ := by positivity
  have hσ₁ : σ ≤ 1 := (div_le_one hs).2 hbs
  -- the transport along the path is near `1`
  have hg : ‖(((X.gauge u).hol γ : GLN) : Mat) - 1‖ ≤ 12 * (σ * t) := by
    have h₂ : (γ.length : ℝ) * (b * (t / s)) ≤ 6 * (σ * t) := by
      have : (γ.length : ℝ) ≤ 6 * (2 * h + 1 : ℕ) := by exact_mod_cast hlen
      calc _ ≤ 6 * ((2 * h + 1 : ℕ) : ℝ) * (b * (t / s)) := by gcongr
        _ = _ := by rw [hσ]; field_simp
    linarith [H.norm_hol_sub_one_le hs hb ht₀ hin (h₂.trans (by nlinarith))]
  have hFz := H.norm_curv_le hs hG hb hbs' ht hzi μ ν
  have hosc := H.norm_curv_sub_curv_le hs hG hb hbs' ht hc hin hy₀ (he.symm ▸ hzi) hlen
    (by omega) μ ν
  have h₁ := norm_Ad_hol_curv_sub_le (b : ℂ) hG hX hc (hmem hy₀) (he.symm ▸ hmem hzi) μ ν
  rw [he] at hosc h₁
  have e₂ : ((6 * (2 * h + 1) : ℕ) : ℝ) * b / s = 6 * σ := by
    rw [hσ, Nat.cast_mul]
    push_cast
    ring
  rw [e₂] at hosc
  set Fz := curv (b : ℂ) hG (X.gauge u) μ ν z
  have h₂ : 2 * ‖(((X.gauge u).hol γ : GLN) : Mat) - 1‖ * (s ^ 2 * ‖Fz‖) ≤
      2 * (12 * (σ * t)) * (5 * Real.sqrt N * t) := by gcongr
  have h₃ := mul_le_mul_of_nonneg_left h₁ (by positivity : (0 : ℝ) ≤ s ^ 2)
  have h₄ : 0 ≤ Real.sqrt N * t ^ 2 * σ := by positivity
  refine h₃.trans ?_
  linarith

end WilsonLoop

end CoreLean
