module

public import CoreLean.CoverInfinite
public import CoreLean.WilsonLoop.Core.PairSettingNumbers
public import CoreLean.WilsonLoop.Core.RegularTermsPolarisation
public import CoreLean.WilsonLoop.Core.SeqDomLevelSide
public import CoreLean.WilsonLoop.Core.SmallDomainAgreement

/-!
# Chains of functions given by regular terms — `cor:infinite-volume-coefficient`

Core `cor:infinite-volume-coefficient` read through the dictionary of
`Core/PolarisationDictionary.lean`, from upstream's `Cover.infinite_volume_coefficient`: for
functions `f_i` given by regular terms on a chain of tori, each covering the previous one, with
families which agree on the small domains, our coefficients `β(f_i)` (`polarisationBeta`) converge
at an exponential rate to a real number `b`, and `b/N` is a coefficient of every family with the
reference length `ℓ_i/2` (Core `def:reference-coefficient`, upstream's `Cover.IsRefCoefficient`).

## Main definitions

* `RegularTermsChain`: a sequence of functions given by regular terms on a chain of tori, each
  covering the previous one `L` times per side (`Cover.IsCover … 1`: the exponent `m_T` of the side
  goes up by one), the first of side at least `32 M a_j`, with families agreeing on the small
  domains.

## Main statements

* `RegularTermsPresentation.im_coefficient_eq_zero`,
  `RegularTermsPresentation.im_polBeta_eq_zero`: the coefficients of the polarisation of a family
  which gives a real function are real, and so is its moment.
* `RegularTermsChain.exists_isRefCoefficient`: Core `cor:infinite-volume-coefficient`, with the
  rate for our coefficients and the reference coefficient of the families, at one set of the numbers
  of `prop:polarisation` and `lem:polarisation-covering`.
* `RegularTermsChain.exists_abs_polarisationBeta_sub_le`: its part for our coefficients, at a rate
  `¼ min{δ, M⁻¹}` with `δ` independent of the block size `M`.

## Implementation notes

* Upstream proves that the limit is a coefficient in the sense of the definition, which admits real
  numbers, under the hypothesis that the moments are real.  For a family which gives a real function
  near `0` this holds: at the fields of single bonds with one value `X ∈ 𝔤`, the polarisation of `f`
  is `P(b, b') Tr X²`, and `Tr X²` is real and not zero.
* Upstream's coefficient `polBeta` is the moment in the directions `1, 2 : Fin 4` and is complex;
  ours is the moment in the directions `0, 1` of our kernel, `N` times the real part of upstream's
  (`abs_polarisationBeta_sub_le`), so the limit is `N Re β^∞`.
* The numbers `a₆, C₂₀, δ, C_t, C_*` come before the block size and the constants of the families.
  Upstream's bounds of the old terms (`KCube_bound`) take them as given, with
  `Cover.PolarisationProperty` and with the reference coefficients of the families.

## References

* Core `cor:infinite-volume-coefficient`, `def:reference-coefficient`, `prop:polarisation`,
  `lem:polarisation-covering`, `eq:small-domain-agreement`.
* [WL] `lem:infinite-volume`(ii).
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex RetainedSmallField Cover

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-! ### The polarisation of a real function is real -/

namespace RegularTermsPresentation

variable {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {m₀ : ℕ}
  {α₀ α₁ E₀ κ : ℝ} {j c : ℕ} [NeZero c] {f : (Fin 4 × Site c → GaugeGroup.LieSpace hG) → ℝ}

open Classical in
/-- **The coefficients `Π(b, b')` of the polarisation are real** for a family of regular terms which
gives a real function `f` near `0` (Core `def:polarisation`(ii), `lem:minimal-sums`(iv)): at the
fields of the bonds `b` and `b'` with one value `X ≠ 0` in `𝔤`, the polarisation of `f` is
`Π(b, b') Tr X²`. -/
theorem im_coefficient_eq_zero (r : RegularTermsPresentation hG R₀ P₀ m₀ α₀ α₁ E₀ κ j f)
    (hsimple : G.IsSimple) (hΦ : ContDiffAt ℂ 2 (polPhi r.S r.chart r.terms.E) 0)
    (P : LBond (zoneT r.S r.Q univ j r.le_k) → LBond (zoneT r.S r.Q univ j r.le_k) → ℂ)
    (hP : ∀ B₁ B₂ : LBond (zoneT r.S r.Q univ j r.le_k) → G.lieCSubmodule hG,
      polForm r.S r.chart r.terms.E B₁ B₂ =
        ∑ b, ∑ b', P b b' *
          Matrix.trace ((B₁ b : Matrix (Fin N) (Fin N) ℂ) * (B₂ b' : Matrix (Fin N) (Fin N) ℂ)))
    (b b' : LBond (zoneT r.S r.Q univ j r.le_k)) : (P b b').im = 0 := by
  have := GaugeGroup.IsSimple.nontrivial_lieSpace hsimple hG
  obtain ⟨X, hX⟩ := exists_ne (0 : GaugeGroup.LieSpace hG)
  obtain ⟨b, rfl⟩ := (levelBondEquiv r.S r.Q r.le_k r.nn_eq).surjective b
  obtain ⟨b', rfl⟩ := (levelBondEquiv r.S r.Q r.le_k r.nn_eq).surjective b'
  have h := r.ofReal_polarisation hΦ (Pi.single b X) (Pi.single b' X)
  rw [hP, zoneField_single, zoneField_single, sum_sum_mul_trace_single,
    GaugeGroup.LieSpace.coe_toLieC, GaugeGroup.LieSpace.trace_val_mul_val] at h
  have him := congrArg Complex.im h
  rw [Complex.ofReal_im, Complex.im_mul_ofReal, eq_comm, mul_eq_zero] at him
  exact him.resolve_right
    (mul_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne N)) (inner_self_ne_zero.2 hX))

/-- **The moment `β(𝐄)` is real** for a family of regular terms which gives a real function near `0`
(Core `lem:minimal-sums`(iv); `im_coefficient_eq_zero`). -/
theorem im_polBeta_eq_zero (r : RegularTermsPresentation hG R₀ P₀ m₀ α₀ α₁ E₀ κ j f)
    (hsimple : G.IsSimple) (hΦ : ContDiffAt ℂ 2 (polPhi r.S r.chart r.terms.E) 0)
    (P : LBond (zoneT r.S r.Q univ j r.le_k) → LBond (zoneT r.S r.Q univ j r.le_k) → ℂ)
    (hP : ∀ B₁ B₂ : LBond (zoneT r.S r.Q univ j r.le_k) → G.lieCSubmodule hG,
      polForm r.S r.chart r.terms.E B₁ B₂ =
        ∑ b, ∑ b', P b b' *
          Matrix.trace ((B₁ b : Matrix (Fin N) (Fin N) ℂ) * (B₂ b' : Matrix (Fin N) (Fin N) ℂ))) :
    (polBeta r.S r.Q r.le_k P).im = 0 := by
  rw [polBeta, Complex.im_sum]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [Complex.mul_im, show (polK r.S r.Q r.le_k P 1 2 x).im = 0 from
    r.im_coefficient_eq_zero hsimple hΦ P hP _ _]
  simp

end RegularTermsPresentation

/-! ### Chains of functions given by regular terms -/

variable (hG : G.LieInput) in
open Classical in
/-- **A chain of functions given by regular terms** (the hypotheses of upstream's
`Cover.infinite_volume_coefficient`, Core `cor:infinite-volume-coefficient`): functions `f i` given
by regular terms at the scale `j` (`RegularTermsPresentation`) on tori `𝕋_i`, each covering the
previous one `L` times per side (`IsCover … 1`), with `32 M a_j ≤ ℓ_{𝕋_0}`, and with families which
agree on the domains of `𝕋_{i+1}` small in `𝕋_i` (`AgreeOnSmallDomains`, [WL]
`lem:infinite-volume`(ii)). -/
structure RegularTermsChain (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (m₀ : ℕ)
    (α₀ α₁ E₀ κ : ℝ) (j : ℕ) {c : ℕ → ℕ}
    (f : ∀ i, (Fin 4 × Site (c i) → GaugeGroup.LieSpace hG) → ℝ) where
  /-- The function `f i` is given by regular terms. -/
  rep : ∀ i, RegularTermsPresentation hG R₀ P₀ m₀ α₀ α₁ E₀ κ j (f i)
  /-- Each torus covers the previous one `L` times per side. -/
  isCover : ∀ i, IsCover (rep i).S (rep (i + 1)).S 1
  /-- The first torus has the side at least `32 M a_j`. -/
  thirtyTwo_le : 32 * ((rep 0).S.L : ℝ) ^ (rep 0).S.mM * sp (rep 0).S.L (rep 0).S.k j ≤
    ellT (rep 0).S.L (rep 0).S.mT
  /-- The families agree on the small domains. -/
  agree : ∀ i, AgreeOnSmallDomains (isCover i) (rep i).Q (rep (i + 1)).Q j α₀ α₁ (rep i).terms.E
    (rep (i + 1)).terms.E

/-- **Core `cor:infinite-volume-coefficient` along a chain of functions given by regular terms**:
for the sequence of domains `R₀` and the good derived constants `P₀` there are positive numbers
`a₆`, `C₂₀`, `δ`, `C_t` and `C_* ≥ 1` of `prop:polarisation` (`Cover.PolarisationProperty`) and
`lem:polarisation-covering` such that for every block size `M = L^{m₀}` and all constants
`α₀, α₁, E₀ > 0`, `κ ≥ polarisationKappa` there is a number `C ≥ 0` with the following property.
Every chain of functions `f_i` given by regular terms with these numbers (`RegularTermsChain`) has a
real number `b` with

* **the rate of our coefficients**: `|β(f_i) - b| ≤ C e^{-δ₄ c_i/4}` for `polarisationBeta`, with
  `δ₄ = ¼ min{δ, M⁻¹}` and `c_i` the number of sites per side of the level of the `i`-th torus
  (`ℓ_i / a_j`);
* **the reference coefficient of the families**: `b/N` is a coefficient of the `i`-th family with
  the reference length `ℓ_i/2` (Core `def:reference-coefficient`, `Cover.IsRefCoefficient`).

The number `b` is `N β^∞` for upstream's limit `β^∞` (`Cover.infinite_volume_coefficient`), which is
real as the families give real functions (`RegularTermsPresentation.im_polBeta_eq_zero`).  Upstream
has the rate `2 C_* M⁶ C₉E₀ e^{-δ₄ ℓ_i/(4 a_j)}` for its moments; our coefficient is `N Re β(𝐄_i)`
up to `6N e`, `e = polarisationMomentConst ⋯ · e^{-δ₄ c_i/4}` (`abs_polarisationBeta_sub_le`, the
directions `0, 1` against upstream's `1, 2`). -/
theorem RegularTermsChain.exists_isRefCoefficient (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hsimple : G.IsSimple) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ C₂₀ δ Ct Cs : ℝ, 0 < a₆ ∧ 0 < C₂₀ ∧ 0 < δ ∧ 0 < Ct ∧ 1 ≤ Cs ∧
      PolarisationProperty G hG R₀ P₀ a₆ C₂₀ δ Ct ∧
      ∀ (m₀ : ℕ) {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → 0 < E₀ → polarisationKappa ≤ κ →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ {j : ℕ} {c : ℕ → ℕ} [∀ i, NeZero (c i)]
          {f : ∀ i, (Fin 4 × Site (c i) → GaugeGroup.LieSpace hG) → ℝ}
          (r : RegularTermsChain hG R₀ P₀ m₀ α₀ α₁ E₀ κ j f), ∃ b : ℝ,
          (∀ i, |polarisationBeta (d := 2) (f i) - b| ≤
            C * Real.exp (-(min δ ((R₀.L : ℝ) ^ m₀)⁻¹ / 4) * c i / 4)) ∧
          ∀ i, IsRefCoefficient a₆ C₂₀ δ Ct Cs (r.rep i).S (r.rep i).Q (r.rep i).le_k
            (r.rep i).chart (r.rep i).terms.toOldFamily (b / N)
            (ellT (r.rep i).S.L (r.rep i).S.mT / 2) := by
  obtain ⟨a₆, C₂₀, δ, Ct, Cs, ha₆, hC₂₀, hδ, hCt, hCs, hpol, -, hinf⟩ :=
    infinite_volume_coefficient G hG hGc hconn R₀ P₀ hP₀ (hsimple.simpleLie hG)
  refine ⟨a₆, C₂₀, δ, Ct, Cs, ha₆, hC₂₀, hδ, hCt, hCs, hpol, fun m₀ α₀ α₁ E₀ κ hα₀ hα₁ hE₀ hκ ↦ ?_⟩
  set M : ℝ := (R₀.L : ℝ) ^ m₀ with hM_def
  have hκ' : 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ := le_polarisationKappa.trans hκ
  set K₁ := polarisationMomentConst a₆ C₂₀ δ Ct α₀ α₁ E₀ M
  set K₂ := polC9 a₆ C₂₀ δ Ct α₀ α₁ E₀ M
  have hK₁ : 0 ≤ K₁ := polarisationMomentConst_nonneg hδ.le (by positivity) hCt.le hE₀.le
  have hK₂ : 0 ≤ K₂ := polC9_nonneg hCt.le hE₀.le
  refine ⟨N * (6 * K₁ + 2 * Cs * M ^ 6 * K₂), by positivity, fun {j c} _ {f} r ↦ ?_⟩
  -- the polarisations of the families
  choose Pc hPc using fun i ↦ hpol (r.rep i).S (r.rep i).Q (r.rep i).L_eq (r.rep i).sameNumbers
    (r.rep i).ϱ_le (r.rep i).blockSize_le (r.rep i).βd_le (r.rep i).one_le (r.rep i).le_k
    (r.rep i).chart hα₀ hα₁ hE₀ hκ' (r.rep i).terms.toOldFamily
  -- upstream's limit `β^∞` of the moments, at the rate `2 C_* M⁶ C₉E₀ e^{-δ₄ ℓ_i/(4 a_j)}`
  obtain ⟨βinf, -, hrate, hreal⟩ := hinf (fun i ↦ (r.rep i).S) (fun i ↦ (r.rep i).Q)
    (fun i ↦ (r.rep i).L_eq) (fun i ↦ (r.rep i).sameNumbers) (fun i ↦ (r.rep i).ϱ_le)
    (fun i ↦ (r.rep i).blockSize_le) (fun i ↦ (r.rep i).βd_le) r.isCover (r.rep 0).one_le
    (fun i ↦ (r.rep i).le_k) (fun i ↦ (r.rep i).chart) hα₀ hα₁ hE₀ hκ
    (fun i ↦ (r.rep i).terms.toOldFamily)
    r.thirtyTwo_le r.agree Pc fun i ↦ (hPc i).1
  -- the families are holomorphic at `0`
  have hΦ := fun i ↦ (r.rep i).contDiffAt_polPhi hGc hconn hP₀ hα₀ hα₁
  refine ⟨N * βinf.re, fun i ↦ ?_, (mul_div_cancel_left₀ βinf.re
    (Nat.cast_ne_zero.2 (NeZero.ne N))).symm ▸ (hreal fun i ↦
      (r.rep i).im_polBeta_eq_zero hsimple (hΦ i) (Pc i) (hPc i).1).2⟩
  set X := Real.exp (-(min δ M⁻¹ / 4) * c i / 4)
  -- our coefficient against upstream's moment of the `i`-th torus
  have h₁ := (r.rep i).abs_polarisationBeta_sub_le hpol hsimple (hΦ i) hα₀ hα₁ hE₀ hκ' (Pc i)
    (hPc i).1
  -- upstream's moment against `β^∞`, with `ℓ_i = c_i a_j` (`SeqDom.natCast_nn_mul_sp`)
  have h₂ := hrate i
  have hsp := Lattices.sp_pos (k := (r.rep i).S.k) (r.rep i).S.Lpos j
  rw [← SeqDom.natCast_nn_mul_sp _ (r.rep i).le_k, (r.rep i).nn_eq, mul_div_mul_right _ _ hsp.ne',
    (r.rep i).L_eq, (r.rep i).mM_eq, ← hM_def, ← mul_div_assoc] at h₂
  set b := polBeta (r.rep i).S (r.rep i).Q (r.rep i).le_k (Pc i)
  have h₃ : |(N : ℝ) * b.re - N * βinf.re| ≤ N * ‖βinf - b‖ := by
    rw [← mul_sub, abs_mul, Nat.abs_cast, ← Complex.sub_re, norm_sub_rev]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (Nat.cast_nonneg N)
  calc |polarisationBeta (d := 2) (f i) - N * βinf.re|
      ≤ |polarisationBeta (d := 2) (f i) - N * b.re| + |(N : ℝ) * b.re - N * βinf.re| :=
        abs_sub_le _ _ _
    _ ≤ N * (6 * (K₁ * X)) + N * (2 * Cs * M ^ 6 * K₂ * X) :=
        add_le_add h₁ (h₃.trans (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg N)))
    _ = _ := by ring

/-- **Core `cor:infinite-volume-coefficient` for our coefficient, along a chain of functions given
by regular terms**: the first part of `exists_isRefCoefficient`.  For the sequence of domains `R₀`
and the good derived constants `P₀` there is a number `δ > 0` such that for every block size
`L^{m₀}` and all constants `α₀, α₁, E₀ > 0`, `κ ≥ polarisationKappa` there is a number `C ≥ 0` for
which the coefficients `β(f_i)` (`polarisationBeta`) of every chain of functions `f_i` given by
regular terms with these numbers (`RegularTermsChain`) approach a real number `b` at the rate
`|β(f_i) - b| ≤ C e^{-δ₄ c_i/4}`, `δ₄ = ¼ min{δ, L^{-m₀}}`, with `c_i` the number of sites per side
of the level of the `i`-th torus (`ℓ_i / a_j`).  The rate `δ` depends on `R₀`, `P₀` only, not on the
block size: for `L^{m₀} ≥ δ⁻¹` the rate is `δ₄ = (4L^{m₀})⁻¹`, the Core's. -/
theorem RegularTermsChain.exists_abs_polarisationBeta_sub_le (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hsimple : G.IsSimple) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (m₀ : ℕ) {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → 0 < E₀ →
      polarisationKappa ≤ κ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {j : ℕ} {c : ℕ → ℕ} [∀ i, NeZero (c i)]
        {f : ∀ i, (Fin 4 × Site (c i) → GaugeGroup.LieSpace hG) → ℝ},
        RegularTermsChain hG R₀ P₀ m₀ α₀ α₁ E₀ κ j f → ∃ b : ℝ, ∀ i,
          |polarisationBeta (d := 2) (f i) - b| ≤
            C * Real.exp (-(min δ ((R₀.L : ℝ) ^ m₀)⁻¹ / 4) * c i / 4) := by
  obtain ⟨_, _, δ, _, _, -, -, hδ, -, -, -, h⟩ :=
    RegularTermsChain.exists_isRefCoefficient hG hGc hconn hsimple R₀ P₀ hP₀
  refine ⟨δ, hδ, fun m₀ α₀ α₁ E₀ κ hα₀ hα₁ hE₀ hκ ↦ ?_⟩
  obtain ⟨C, hC, h⟩ := h m₀ hα₀ hα₁ hE₀ hκ
  exact ⟨C, hC, fun r ↦ (h r).imp fun _ hb ↦ hb.1⟩

end CoreLean.WilsonLoop
