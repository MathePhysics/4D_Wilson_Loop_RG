module

public import CoreLean.CoverInfinite
public import CoreLean.WilsonLoop.Core.KernelSymbol
public import CoreLean.WilsonLoop.Core.PolarisationDictionary

/-!
# Core `prop:polarisation` for the functions given by regular terms

Upstream's `RetainedSmallField.prop_polarisation` (Core `prop:polarisation`) read through the
dictionary of `Core/PolarisationDictionary.lean`: for a real function `f` of the fields of `T^{(j)}`
which is, near `0` and up to a constant, upstream's `Φ` of a family of regular terms
(`RegularTermsPresentation`), our kernel `Π_{μν}(x)` of `f` (`polarisationKernel`) decays
exponentially
(`prop:polarisation`(i)), its moments of the orders `0`, `1`, `2` are `0`, `0` and
`β(f) T_{μνκλ}` up to an error exponentially small in the side of the torus
(`prop:polarisation`(iv), `eq:polarisation-moments`), and its polarisation vanishes on the
gradients (`prop:polarisation`(iii)).  The constants depend on the numbers of the setting
(`R₀`, `P₀`, the block size `L^{m₀}`) and on the constants `α₀`, `α₁`, `E₀`, `κ` of the family only.

## Main definitions

* `polarisationMomentConst`: the constant `e` of the moments in upstream's `prop_polarisation`(iv).

## Main statements

* `isExpDecay_of_forall_le`: a kernel bounded by `C e^{-δ|x̃_i|}` in every coordinate `i` has
  `IsExpDecay C δ` (the sup norm is one of the coordinates).
* `RegularTermsPresentation.abs_polarisationMoment_sub_le`,
  `RegularTermsPresentation.abs_polarisationBeta_sub_le`: the moments of the order `2` of our
  kernel are `N Re β T_{μνκλ}`, and our coefficient `β(f)` is `N Re β`, with upstream's coefficient
  `β = polBeta`, up to `6N e`, at the explicit numbers of `prop:polarisation`.
* `exists_polarisationKernel_bounds`: the decay and the moments, with constants
  uniform over the functions given by regular terms in one setting.
* `RegularTermsPresentation.polarisation_bondGradient_eq_zero`: the vanishing on the gradients.

## Implementation notes

* Our kernel is `N Re Π_{μν}(x)` (`RegularTermsPresentation.polarisationKernel_eq`): the
  constants are upstream's times `N`.
* Our coefficient `β(f)` (`polarisationBeta`) is the moment `Σ_x Π_{12}(x) x₁x₂` in the
  directions `0, 1 : Fin 4`; upstream's is in the directions `1, 2`.  The two differ by at most
  upstream's error (the symmetries, through `prop:polarisation`(iv) at `(0, 1, 0, 1)`:
  `abs_polarisationBeta_sub_le`), so the moments of the order `2` hold with `β(f)` up to three
  times that error.  The statements at explicit numbers take upstream's `PolarisationProperty`
  as a hypothesis, so that its rate `δ` can be shared with `Cover.infinite_volume_coefficient`.

## References

* Core `prop:polarisation`(i), (iii), (iv), `eq:polarisation-moments`, `def:polarisation`.
-/

@[expose] public section

open Set Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedSmallField
  Polarisation

/-- **Decay in every coordinate is decay in the sup norm**: if `|K(x)| ≤ C e^{-δ|x̃_i|}` for every
site `x` and every coordinate `i`, with `δ ≥ 0`, then `|K(x)| ≤ C e^{-δ|x̃|_∞}` (`IsExpDecay`). -/
theorem isExpDecay_of_forall_le {d n : ℕ} [NeZero d] {K : (Fin d → ZMod n) → ℝ} {C δ : ℝ}
    (hδ : 0 ≤ δ) (hK : ∀ x i, |K x| ≤ C * Real.exp (-δ * |((x i).valMinAbs : ℝ)|)) :
    IsExpDecay C δ K := by
  intro x
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ
    (fun i ↦ ‖(x i).valMinAbs‖) Finset.univ_nonempty
  have hnorm : ‖fun i ↦ (x i).valMinAbs‖ ≤ |((x i).valMinAbs : ℝ)| := by
    rw [← Int.norm_eq_abs]
    exact pi_norm_le_iff_of_nonneg (norm_nonneg _) |>.2 fun j ↦ hi j (Finset.mem_univ j)
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hK x i)) (Real.exp_pos _)
  refine (hK x i).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)
  exact mul_le_mul_of_nonpos_left hnorm (neg_nonpos.2 hδ)

/-- Upstream's tensor `invTensor` is our `polarisationTensor` in four dimensions. -/
theorem invTensor_eq_polarisationTensor (μ ν κ l : Fin 4) :
    invTensor μ ν κ l = polarisationTensor μ ν κ l :=
  rfl

/-- **Upstream's constant `C₉E₀` is nonnegative**: `polC9 ⋯ ≥ 0` for `Ct, E₀ ≥ 0`. -/
theorem polC9_nonneg {a₆ C₂₀ δ Ct α₀ α₁ E₀ M : ℝ} (hCt : 0 ≤ Ct) (hE₀ : 0 ≤ E₀) :
    0 ≤ Cover.polC9 a₆ C₂₀ δ Ct α₀ α₁ E₀ M := by
  unfold Cover.polC9
  positivity

/-- **Upstream's constant of the moments in `prop:polarisation`(iv)**
(`Cover.PolarisationProperty`), at the numbers `a₆`, `C₂₀`, `δ`, `Ct` of upstream's
`prop_polarisation`, the constants `α₀`, `α₁`, `E₀` of the family and the block size `M`:
`51 · 5040 · (4/δ₄)^7 e^{5δ₄/2} C₉E₀`, with `δ₄ = ¼ min{δ, M⁻¹}` and upstream's `C₉E₀ = polC9`.  The
moments of the orders `0`, `1`, `2` of upstream's kernel are within `2e`, `2e`, `6e` of `0`, `0`,
`β T_{μνκλ}`, with `e` this constant times `e^{-δ₄ n/4}` on a level with `n` sites per side.

It differs from the Core's `C₉E₀`: Core `prop:polarisation`(i) and (iv) bound the kernel and the
moments with one number `C₉E₀` (which the source does not make explicit), while upstream bounds the
kernel by `C₉E₀ = polC9` and the moments by this larger constant, the factor
`51 · 5040 · (4/δ₄)^7 e^{5δ₄/2}` coming from the weighted sums of the decaying kernel. -/
def polarisationMomentConst (a₆ C₂₀ δ Ct α₀ α₁ E₀ M : ℝ) : ℝ :=
  51 * 5040 * (4 / (min δ M⁻¹ / 4)) ^ 7 * Real.exp (5 * (min δ M⁻¹ / 4) / 2) *
    Cover.polC9 a₆ C₂₀ δ Ct α₀ α₁ E₀ M

/-- Upstream's constant of the moments is nonnegative for `δ, M, Ct, E₀ ≥ 0`. -/
theorem polarisationMomentConst_nonneg {a₆ C₂₀ δ Ct α₀ α₁ E₀ M : ℝ} (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (hCt : 0 ≤ Ct) (hE₀ : 0 ≤ E₀) : 0 ≤ polarisationMomentConst a₆ C₂₀ δ Ct α₀ α₁ E₀ M := by
  have := polC9_nonneg (a₆ := a₆) (C₂₀ := C₂₀) (δ := δ) (α₀ := α₀) (α₁ := α₁) (M := M) hCt hE₀
  unfold polarisationMomentConst
  positivity

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

namespace RegularTermsPresentation

variable {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {m₀ j c : ℕ}
  {α₀ α₁ E₀ κ : ℝ} {f : (Fin 4 × Site c → GaugeGroup.LieSpace hG) → ℝ}
  (r : RegularTermsPresentation hG R₀ P₀ m₀ α₀ α₁ E₀ κ j f)

/-- **The weighted sums of our kernel are `N` times the real parts of upstream's**: for a weight
`g` of the coordinates, `Σ_x Π_{μν}(x) g(x̃) = N Re Σ_y Π^{up}_{μν}(y) g(n(y))`, the coordinates
being the same on the two tori (`Site.valMinAbs_cast_apply`). -/
theorem sum_polarisationKernel_mul_eq [NeZero c] (hsimple : G.IsSimple)
    (hΦ : ContDiffAt ℂ 2 (polPhi r.S r.chart r.terms.E) 0)
    (P : LBond (zoneT r.S r.Q univ j r.le_k) → LBond (zoneT r.S r.Q univ j r.le_k) → ℂ)
    (hP : ∀ B₁ B₂ : LBond (zoneT r.S r.Q univ j r.le_k) → G.lieCSubmodule hG,
      polForm r.S r.chart r.terms.E B₁ B₂ =
        ∑ b, ∑ b', P b b' *
          Matrix.trace ((B₁ b : Matrix (Fin N) (Fin N) ℂ) * (B₂ b' : Matrix (Fin N) (Fin N) ℂ)))
    (μ ν : Fin 4) (g : (Fin 4 → ℤ) → ℝ) :
    ∑ x, polarisationKernel f μ ν x * g (fun i ↦ (x i).valMinAbs) =
      N * (∑ y, polK r.S r.Q r.le_k P μ ν y * (g (nc y) : ℂ)).re := by
  rw [Site.sum_cast r.nn_eq.symm (fun y ↦ polK r.S r.Q r.le_k P μ ν y * (g (nc y) : ℂ))]
  rw [Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hx : nc (Site.cast r.nn_eq.symm x) = fun i ↦ (x i).valMinAbs :=
    funext fun i ↦ Site.valMinAbs_cast_apply _ x i
  rw [r.polarisationKernel_eq hsimple hΦ P hP, hx, Complex.re_mul_ofReal]
  ring

variable {a₆ C₂₀ δ Ct : ℝ}

/-- **The moments of the order `2` of our kernel are `N Re β T_{μνκλ}`**, with upstream's
coefficient `β = polBeta` (Core `prop:polarisation`(iv), `eq:polarisation-moments`), up to `N` times
upstream's error `6 e`, `e = polarisationMomentConst ⋯ · e^{-δ₄ c/4}`: if `prop:polarisation` holds
at the numbers `a₆`, `C₂₀`, `δ`, `Ct` (`PolarisationProperty`) and `P` are the coefficients of the
polarisation of the family, then
`|Σ_x Π_{μν}(x) x̃_κ x̃_λ - N Re β T_{μνκλ}| ≤ 6N e`, with `δ₄ = ¼ min{δ, M⁻¹}`, `M = L^{m₀}`. -/
theorem abs_polarisationMoment_sub_le (hpp : Cover.PolarisationProperty G hG R₀ P₀ a₆ C₂₀ δ Ct)
    [NeZero c] (hsimple : G.IsSimple) (hΦ : ContDiffAt ℂ 2 (polPhi r.S r.chart r.terms.E) 0)
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hE₀ : 0 < E₀) (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ)
    (P : LBond (zoneT r.S r.Q univ j r.le_k) → LBond (zoneT r.S r.Q univ j r.le_k) → ℂ)
    (hP : ∀ B₁ B₂ : LBond (zoneT r.S r.Q univ j r.le_k) → G.lieCSubmodule hG,
      polForm r.S r.chart r.terms.E B₁ B₂ =
        ∑ b, ∑ b', P b b' *
          Matrix.trace ((B₁ b : Matrix (Fin N) (Fin N) ℂ) * (B₂ b' : Matrix (Fin N) (Fin N) ℂ)))
    (μ ν κ' l : Fin 4) :
    |polarisationMoment f μ ν κ' l -
        N * (Cover.polBeta r.S r.Q r.le_k P).re * polarisationTensor μ ν κ' l| ≤
      N * (6 * (polarisationMomentConst a₆ C₂₀ δ Ct α₀ α₁ E₀ ((R₀.L : ℝ) ^ m₀) *
        Real.exp (-(min δ ((R₀.L : ℝ) ^ m₀)⁻¹ / 4) * c / 4))) := by
  obtain ⟨P', hP', huniq, -, -, -, -, -, -, h2⟩ := hpp r.S r.Q r.L_eq r.sameNumbers r.ϱ_le
    r.blockSize_le r.βd_le r.one_le r.le_k r.chart hα₀ hα₁ hE₀ hκ r.terms.toOldFamily
  obtain rfl := huniq P hP
  have hc : ((nn (hS r.S) r.S.mT r.S.k j : ℕ) : ℝ) = c := by exact_mod_cast r.nn_eq
  have h := h2 μ ν κ' l
  simp only [r.L_eq, r.mM_eq, hc] at h
  have hM : polarisationMoment f μ ν κ' l =
      N * (∑ y, polK r.S r.Q r.le_k P μ ν y * ((nc y κ' : ℂ) * (nc y l : ℂ))).re := by
    have := r.sum_polarisationKernel_mul_eq hsimple hΦ P hP μ ν fun v ↦ (v κ' : ℝ) * (v l : ℝ)
    simp only [Complex.ofReal_mul, Complex.ofReal_intCast] at this
    rw [← this, polarisationMoment]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [smul_eq_mul, mul_comm]
  rw [hM, mul_assoc, ← mul_sub, abs_mul, Nat.abs_cast, ← invTensor_eq_polarisationTensor,
    ← Complex.re_mul_ofReal, ← Complex.sub_re]
  refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (h.trans_eq ?_))
    (Nat.cast_nonneg N)
  rw [polarisationMomentConst, Cover.polC9, neg_mul, neg_div]

/-- **Our coefficient `β(f)` is `N Re β`**, with upstream's coefficient `β = polBeta` in the
directions `1, 2` (`abs_polarisationMoment_sub_le` at `(μ, ν, κ, λ) = (0, 1, 0, 1)`, where
`T_{0101} = 1`), up to `6N e`, `e = polarisationMomentConst ⋯ · e^{-δ₄ c/4}`: the moment of the
order `2` in the directions `0, 1` is `β T_{0101}` up to upstream's error (Core
`prop:polarisation`(iv)), the symmetries of the torus being used through it. -/
theorem abs_polarisationBeta_sub_le (hpp : Cover.PolarisationProperty G hG R₀ P₀ a₆ C₂₀ δ Ct)
    [NeZero c] (hsimple : G.IsSimple) (hΦ : ContDiffAt ℂ 2 (polPhi r.S r.chart r.terms.E) 0)
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hE₀ : 0 < E₀) (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ)
    (P : LBond (zoneT r.S r.Q univ j r.le_k) → LBond (zoneT r.S r.Q univ j r.le_k) → ℂ)
    (hP : ∀ B₁ B₂ : LBond (zoneT r.S r.Q univ j r.le_k) → G.lieCSubmodule hG,
      polForm r.S r.chart r.terms.E B₁ B₂ =
        ∑ b, ∑ b', P b b' *
          Matrix.trace ((B₁ b : Matrix (Fin N) (Fin N) ℂ) * (B₂ b' : Matrix (Fin N) (Fin N) ℂ))) :
    |polarisationBeta (d := 2) f - N * (Cover.polBeta r.S r.Q r.le_k P).re| ≤
      N * (6 * (polarisationMomentConst a₆ C₂₀ δ Ct α₀ α₁ E₀ ((R₀.L : ℝ) ^ m₀) *
        Real.exp (-(min δ ((R₀.L : ℝ) ^ m₀)⁻¹ / 4) * c / 4))) := by
  rw [polarisationBeta]
  simpa [← invTensor_eq_polarisationTensor, invTensor] using
    r.abs_polarisationMoment_sub_le hpp hsimple hΦ hα₀ hα₁ hE₀ hκ P hP 0 1 0 1

include r in
/-- **Core `prop:polarisation`(iii) for the functions given by regular terms**: the polarisation
of `f` vanishes on the gradients, `Π_f(dl, B) = 0`. -/
theorem polarisation_bondGradient_eq_zero (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hsimple : G.IsSimple)
    (hP₀ : P₀.Good) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hE₀ : 0 < E₀)
    (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ) [NeZero c] (l : Site c → GaugeGroup.LieSpace hG)
    (B : Fin 4 × Site c → GaugeGroup.LieSpace hG) :
    polarisation f (bondGradient _ l) B = 0 := by
  obtain ⟨_, _, _, _, -, -, -, -, hpol⟩ :=
    prop_polarisation G hG hGc hconn R₀ P₀ hP₀ (hsimple.simpleLie hG)
  obtain ⟨P, hP, -, -, -, -, hward, -⟩ := hpol r.S r.Q r.L_eq r.sameNumbers r.ϱ_le
    r.blockSize_le r.βd_le r.one_le r.le_k r.chart hα₀ hα₁ hE₀ hκ r.terms.toOldFamily
  exact r.polarisation_bondGradient (r.contDiffAt_polPhi hGc hconn hP₀ hα₀ hα₁) P hP hward l B

end RegularTermsPresentation

omit [NeZero N] in
/-- `|N Re z| ≤ N k e` when `‖z‖ ≤ k e`. -/
private theorem abs_natCast_mul_re_le {z : ℂ} {k e : ℝ} (h : ‖z‖ ≤ k * e) :
    |(N : ℝ) * z.re| ≤ N * (k * e) := by
  rw [abs_mul, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm z).trans h) (Nat.cast_nonneg N)

/-- **Core `prop:polarisation`(i), (iv) for the functions given by regular terms**: in a setting
of upstream's `prop_polarisation` with the numbers `P₀` and the block size `L^{m₀}`, and for the
constants `α₀`, `α₁`, `E₀`, `κ ≥ κ₁` of the families, there are numbers `C ≥ 0` and `δ > 0` such
that for every function `f` given by regular terms (`RegularTermsPresentation`) on a level with
`c` sites per side, the kernel `Π_{μν}` of `f` (`polarisationKernel`) has
`|Π_{μν}(x)| ≤ C e^{-δ|x̃|_∞}`, and its moments of the orders `0`, `1`, `2` are `0`, `0` and
`β(f) T_{μνκλ}` (`polarisationBeta`, `polarisationTensor`), each up to `C e^{-δc/4}`.  The
numbers are `N` times upstream's: `δ = δ₄` and `C` a multiple of `C₉E₀`. -/
theorem exists_polarisationKernel_bounds (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hsimple : G.IsSimple)
    (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (m₀ : ℕ) {α₀ α₁ E₀ κ : ℝ}
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hE₀ : 0 < E₀) (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ {j c : ℕ} [NeZero c]
      {f : (Fin 4 × Site c → GaugeGroup.LieSpace hG) → ℝ},
      RegularTermsPresentation hG R₀ P₀ m₀ α₀ α₁ E₀ κ j f → ∀ μ ν : Fin 4,
        IsExpDecay C δ (polarisationKernel f μ ν) ∧
        |∑ x, polarisationKernel f μ ν x| ≤ C * Real.exp (-δ * c / 4) ∧
        (∀ κ', |∑ x, polarisationKernel f μ ν x * ((x κ').valMinAbs : ℝ)| ≤
          C * Real.exp (-δ * c / 4)) ∧
        ∀ κ' l, |polarisationMoment f μ ν κ' l -
            polarisationBeta (d := 2) f * polarisationTensor μ ν κ' l| ≤
          C * Real.exp (-δ * c / 4) := by
  obtain ⟨a₆, C₂₀, δ, Ct, -, -, hδ, -, hpol⟩ :=
    Cover.prop_polarisation_property G hG hGc hconn R₀ P₀ hP₀ (hsimple.simpleLie hG)
  set δ₄ := min δ ((R₀.L : ℝ) ^ m₀)⁻¹ / 4 with hδ₄_def
  have hδ₄ : 0 < δ₄ := by
    have : (0 : ℝ) < (R₀.L : ℝ) ^ m₀ := by exact_mod_cast pow_pos R₀.Lpos _
    exact div_pos (lt_min hδ (inv_pos.2 this)) four_pos
  set A := Ct * ((C₂₀ / min (min α₀ a₆) (min α₁ a₆)) ^ 2 * Real.exp (3 / 2) *
    (2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1)) *
    (2 / (1 - Real.exp (-(min δ ((R₀.L : ℝ) ^ m₀)⁻¹ / 2 / 4)))) ^ 4 * E₀) with hA_def
  set E := 51 * 5040 * (4 / δ₄) ^ 7 * Real.exp (5 * δ₄ / 2) * A with hE_def
  refine ⟨N * (|A| + 18 * |E|), δ₄, by positivity, hδ₄, ?_⟩
  intro j c _ f r μ ν
  obtain ⟨P, hP, -, hdec, -, -, -, h0, h1, -⟩ := hpol r.S r.Q r.L_eq r.sameNumbers r.ϱ_le
    r.blockSize_le r.βd_le r.one_le r.le_k r.chart hα₀ hα₁ hE₀ hκ r.terms.toOldFamily
  have hc : ((nn (hS r.S) r.S.mT r.S.k j : ℕ) : ℝ) = c := by exact_mod_cast r.nn_eq
  have hexp : Real.exp (-(δ₄ * c / 4)) = Real.exp (-δ₄ * c / 4) := by ring_nf
  have hdec' := fun μ ν y i ↦ polK_decay r.S r.Q r.le_k P (by positivity) hdec μ ν y i
  simp only [r.L_eq, r.mM_eq, hc] at hdec' h0 h1
  simp only [← hδ₄_def, ← hA_def, ← hE_def, hexp] at hdec' h0 h1
  have hΦ := r.contDiffAt_polPhi hGc hconn hP₀ hα₀ hα₁
  have hsum := r.sum_polarisationKernel_mul_eq hsimple hΦ P hP
  have hμν := fun κ' l ↦
    r.abs_polarisationMoment_sub_le hpol hsimple hΦ hα₀ hα₁ hE₀ hκ P hP μ ν κ' l
  have h01 := r.abs_polarisationBeta_sub_le hpol hsimple hΦ hα₀ hα₁ hE₀ hκ P hP
  rw [show polarisationMomentConst a₆ C₂₀ δ Ct α₀ α₁ E₀ ((R₀.L : ℝ) ^ m₀) = E from rfl,
    ← hδ₄_def] at hμν h01
  set X := Real.exp (-δ₄ * c / 4)
  have hX : 0 ≤ X := (Real.exp_pos _).le
  clear_value X E A
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hbound {k : ℝ} (hk₀ : 0 ≤ k) (hk : k ≤ 18) :
      N * (k * (E * X)) ≤ N * (|A| + 18 * |E|) * X := by
    rw [mul_assoc (N : ℝ), ← mul_assoc k]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hX) hN
    nlinarith [le_abs_self E, abs_nonneg A, abs_nonneg E]
  refine ⟨?_, ?_, fun κ' ↦ ?_, fun κ' l ↦ ?_⟩
  · -- the decay
    refine (isExpDecay_of_forall_le (C := N * A) hδ₄.le fun x i ↦ ?_).mono
      (mul_le_mul_of_nonneg_left (by linarith [le_abs_self A, abs_nonneg E]) hN) le_rfl
    rw [r.polarisationKernel_eq hsimple hΦ P hP, mul_assoc]
    have h := hdec' μ ν (Site.cast r.nn_eq.symm x) i
    simp only [nc, Site.valMinAbs_cast_apply] at h
    exact abs_natCast_mul_re_le h
  · -- the moments of the order `0`
    have := hsum μ ν fun _ ↦ 1
    simp only [mul_one, Complex.ofReal_one] at this
    rw [this]
    exact (abs_natCast_mul_re_le (h0 μ ν)).trans (hbound zero_le_two (by norm_num))
  · -- the moments of the order `1`
    have := hsum μ ν fun v ↦ (v κ' : ℝ)
    simp only [Complex.ofReal_intCast] at this
    rw [this]
    exact (abs_natCast_mul_re_le (h1 μ ν κ')).trans (hbound zero_le_two (by norm_num))
  · -- the moments of the order `2`, through upstream's coefficient `β` in the directions `1, 2`
    have hT : |polarisationTensor μ ν κ' l| ≤ 2 := abs_invTensor_le μ ν κ' l
    refine le_trans ?_ (hbound (by norm_num) le_rfl)
    set b := (N : ℝ) * (Cover.polBeta r.S r.Q r.le_k P).re
    refine (abs_sub_le _ (b * polarisationTensor μ ν κ' l) _).trans ?_
    rw [← sub_mul, abs_mul, abs_sub_comm b]
    calc _ ≤ N * (6 * (E * X)) + N * (6 * (E * X)) * 2 :=
          add_le_add (hμν κ' l) (mul_le_mul h01 hT (abs_nonneg _) ((abs_nonneg _).trans h01))
      _ = N * (18 * (E * X)) := by ring

end CoreLean.WilsonLoop
