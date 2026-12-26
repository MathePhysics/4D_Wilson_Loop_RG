module

public import CoreLean.WilsonLoop.Core.PolarisationReal
public import CoreLean.WilsonLoop.Core.RegularTermsChain
public import CoreLean.WilsonLoop.Proof.ChainCoefficients

/-!
# The coefficients of the covers in infinite volume — `cor:infinite-volume-coefficient`

[WL] `lem:infinite-volume`(iii): along the tori of the chain `𝔗_∞`, the coefficients `β(𝐄_m)` of the
families of a step converge, and the limit is a coefficient of the family of every torus with the
reference length of half its side (Core `cor:infinite-volume-coefficient`).  Its hypotheses are
that the families are families of regular terms and that the families of consecutive tori agree
on the small domains (`lem:infinite-volume`(ii), `eq:small-domain-agreement`).  The corollary is
proved in upstream's language (`RegularTermsChain.exists_isRefCoefficient`, from upstream's
`Cover.infinite_volume_coefficient`), for real functions of the fields of the tori which are, near
`0` and up to constants, the functions `Φ` of upstream's families (`RegularTermsChain`).

This file reads it for the families of the run data (`RegularFamily`, with the constants
`DensityConstants` of the densities) on the covers `L^c 𝕋` of the torus of a tube setting
(`TubeSetting.cover`): if the total of the family of every cover at the minimal configurations
(`DensityConstants.familyTotal`) is a real function up to a constant, and these functions form a
chain of functions given by regular terms, then the coefficients `β(𝐄_c)` (`familyCoeff`) converge
at the rate of the corollary to a real number `b`, which is a coefficient of every `𝐄_c` with the
reference length `ℓ_{L^c 𝕋}/2` in our sense (`DensityConstants.IsRefCoeff`) once the numbers `K₉`
and the bound dominate the constant of the rate and the block size dominates the rate's numbers.
It is then the limit of [WL] `eq:beta-definition` (`TubeSetting.tendsto_familyCoeff_cover`).

## Main definitions

* `DensityConstants.familyTotal`: the total `B ↦ Σ_z 𝐄(U_{j+1}(e^{iB}), z)` of a family of the scale
  `j + 1` at the minimal configurations, whose coefficient is `familyCoeff`.

## Main statements

* `RegularFamily.torusMoment_eq_ofReal_polarisationBeta`,
  `DensityConstants.familyCoeff_eq_ofReal_polarisationBeta`: the coefficient of a family whose
  total is a real function `f` up to a constant is `β(f)`.
* `Density.IsStepFamilies.exists_familyTotal_first_eq`,
  `Density.IsStepFamilies.exists_familyTotal_second_eq`: the totals of both families of a step are
  real functions up to constants (the step functional for the first), as the statement below asks.
* `CubeSystem.mul_exp_le_refBound`: the rate of the corollary is below our error of a coefficient
  once the block size is large.
* `TubeSetting.exists_familyCoeff_isRefCoeff_cover`: **Core `cor:infinite-volume-coefficient` for
  the families of the covers** ([WL] `lem:infinite-volume`(iii)).
* `ZeroCouplingSetting.eventually_exists_familyCoeff_isRefCoeff_cover`: the same in the regime, at
  the rate `C e^{-c/(16 M)}` and without a condition on the block size `M = L^e`.

## Implementation notes

* **What is assumed.**  The chain of presentations (`RegularTermsChain`) carries the two
  hypotheses of the corollary: the presentations of the families by upstream's regular terms, and
  their agreement on the small domains, which for the families of the steps is
  [WL] `lem:infinite-volume`(ii) (`Core/CoverStepTerms.lean` for the new terms of a step).  The
  presentations of the families of the run data are not built here.
* **The rate.**  The corollary has the rate `C e^{-δ₄ c/4}`, `δ₄ = ¼ min{δ, M⁻¹}`, in the number `c`
  of sites per side of the level `j + 1`; our error (`CubeSystem.refBound`) has
  `e^{-ℓ/(32 M a_{j+1})} = e^{-c/(32 M)}` at the reference length `ℓ/2`.  The second is the larger
  once `(2M)⁻¹ ≤ min{δ, M⁻¹}`, that is once `M ≥ 1/(2δ)`: the block size is chosen after `δ`
  (`RegularTermsChain.exists_isRefCoefficient`: the numbers of `prop:polarisation` come first).
  Our block size is `M = L^e` of a setting in the regime (`ZeroCouplingSetting.regime`), which
  makes `M` as large as any number fixed before it; the condition holds there
  (`ZeroCouplingSetting.eventually_exists_familyCoeff_isRefCoeff_cover`).

## References

* Core `cor:infinite-volume-coefficient`, `def:reference-coefficient`, `lem:polarisation-covering`,
  `def:polarisation`.
* [WL] `lem:infinite-volume`(ii), (iii), `eq:beta-definition`.
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The coefficient of a family whose total is real -/

namespace RegularFamily

variable {n p : ℕ} [NeZero n] [NeZero p] {π c : CubeGrid n} {a : ℂ} {hG : G.LieInput}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {U : (Fin 4 × Site p → V) → Config N n}

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The coefficient of a family whose total is a real function up to a constant is that of the
function** (Core `def:polarisation`: the coefficient reads the germ of the total at `0`, not the
constant). -/
theorem torusMoment_eq_ofReal_polarisationBeta {E : RegularFamily N π c}
    {f : (Fin 4 × Site p → V) → ℝ} {a' : ℂ}
    (h : E.torusTotal a hG U =ᶠ[𝓝 0] fun B ↦ (f B : ℂ) + a') :
    E.torusMoment a hG U = ((polarisationBeta (d := 2) f : ℝ) : ℂ) := by
  rw [torusMoment, polarisationBeta_congr h, polarisationBeta_add_const, polarisationBeta_ofReal]

end RegularFamily

namespace DensityConstants

variable {C : CubeSystem} (c : DensityConstants C G) {j : ℕ} (hj : j + 1 ≤ C.k)

/-- **The total of a family of the scale `j + 1` at the minimal configurations** (Core
`def:polarisation`): `B ↦ Σ_z 𝐄(𝕋, U_{j+1}(e^{iB}), z)` at the minimal configurations of the scale
`j + 1` of the torus sequence (`torusMovedMinimiser`), with the numbers of `c`, at the spacing
`a₀`.  Its coefficient is `familyCoeff` (`familyCoeff_eq_polarisationBeta_familyTotal`). -/
def familyTotal (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)) :
    (Fin 4 × Site (C.cellNum (j + 1)) → GaugeGroup.LieSpace c.hG) → ℂ :=
  haveI : NeZero c.minimiser.R₂ := ⟨c.minimiser.R₂_pos.ne'⟩
  E.torusTotal (C.spacing 0 : ℂ) c.hG
    (torusMovedMinimiser c.hr c.hG C.toScales c.eMc c.heMc c.minimiser.R₂ c.a₀v c.a₁v j hj)

/-- The coefficient of a family is that of its total at the minimal configurations. -/
theorem familyCoeff_eq_polarisationBeta_familyTotal
    (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)) :
    c.familyCoeff hj E = polarisationBeta (d := 2) (c.familyTotal hj E) :=
  rfl

variable {c hj}

/-- **The coefficient of a family whose total is a real function `f` up to a constant is `β(f)`**
(`RegularFamily.torusMoment_eq_ofReal_polarisationBeta`). -/
theorem familyCoeff_eq_ofReal_polarisationBeta
    {E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)}
    {f : (Fin 4 × Site (C.cellNum (j + 1)) → GaugeGroup.LieSpace c.hG) → ℝ} {a : ℂ}
    (h : c.familyTotal hj E =ᶠ[𝓝 0] fun B ↦ (f B : ℂ) + a) :
    c.familyCoeff hj E = ((polarisationBeta (d := 2) f : ℝ) : ℂ) :=
  RegularFamily.torusMoment_eq_ofReal_polarisationBeta h

end DensityConstants

/-! ### The totals of the families of a step are real up to constants -/

namespace Density.IsStepFamilies

variable {C : CubeSystem} {c : DensityConstants C G} {n : ℕ} {ϱ : Density C G n}
  {D₀ : DensityCouplings N C} {hk : n < C.k}
  {E Ec : RegularFamily N (C.pi (n + 1) hk) (C.cells (n + 1) hk)}

/-- **The total of the first family of a step is the real step functional up to a constant**
(Core `eq:step-torus-identity`), the form which
`DensityConstants.familyCoeff_eq_ofReal_polarisationBeta` takes. -/
theorem exists_familyTotal_first_eq (h : ϱ.IsStepFamilies c D₀ hk E Ec) :
    ∃ a : ℂ, c.familyTotal hk E =ᶠ[𝓝 0]
      fun B ↦ (c.stepFunctional D₀.coupling D₀.β n hk B : ℂ) + a :=
  h.torusTotal_eq

/-- **The total of the second family of a step is a real function up to a constant** (Core
`thm:collected-step`(iii), the proof of `thm:inductive`, "Real terms"): the real part of the total
less the constant. -/
theorem exists_familyTotal_second_eq (h : ϱ.IsStepFamilies c D₀ hk E Ec) :
    ∃ (f : (Fin 4 × Site (C.cellNum (n + 1)) → GaugeGroup.LieSpace c.hG) → ℝ) (a : ℂ),
      c.familyTotal hk Ec =ᶠ[𝓝 0] fun B ↦ (f B : ℂ) + a :=
  let ⟨a, ha⟩ := h.secondTotal_real
  ⟨fun B ↦ (c.familyTotal hk Ec B - a).re, a, ha.mono fun B hB ↦ by
    rw [Complex.sub_im, sub_eq_zero] at hB
    apply Complex.ext <;> simp [DensityConstants.familyTotal, hB]⟩

end Density.IsStepFamilies

/-! ### The rate and the error of a coefficient -/

/-- **The rate of Core `cor:infinite-volume-coefficient` is below our error of a coefficient** with
the reference length of half the side of the torus, for a number `K₉ E` above the constant `C` of
the rate and a block size `M` with `(2M)⁻¹ ≤ m`, the rate being `C e^{-(m/4) c/4}` in the number `c`
of sites per side of the level `j + 1`: our error is `K₉ E e^{-c/(32 M)}`. -/
theorem CubeSystem.mul_exp_le_refBound (T : CubeSystem) {j : ℕ} (hj : j + 1 ≤ T.mT + T.k)
    {C m K₉ Ebound : ℝ} (hC : 0 ≤ C) (hCK : C ≤ K₉ * Ebound) (hm : (2 * T.M : ℝ)⁻¹ ≤ m) :
    C * Real.exp (-(m / 4) * (T.cellNum (j + 1) : ℝ) / 4) ≤
      T.refBound K₉ Ebound (T.size / 2) j := by
  have hL : (0 : ℝ) < T.L := by exact_mod_cast T.toScales.L_pos
  have hM : (0 : ℝ) < T.M := by exact_mod_cast pow_pos T.toScales.L_pos _
  have hcell : (0 : ℝ) ≤ T.cellNum (j + 1) := Nat.cast_nonneg _
  -- the size is `L^{j+1}` times the number of sites per side of the level `j + 1`
  have hsize : (T.size : ℝ) = (T.L : ℝ) ^ (j + 1) * T.cellNum (j + 1) := by
    exact_mod_cast (T.toScales.L_pow_mul_cellNum hj).symm
  have hexp : -(m / 4) * (T.cellNum (j + 1) : ℝ) / 4 ≤
      -((T.size : ℝ) / 2 / (16 * T.M * T.L ^ (j + 1))) := by
    rw [hsize]
    have hc : (T.cellNum (j + 1) : ℝ) / (32 * T.M) ≤ m * T.cellNum (j + 1) / 16 := by
      rw [div_le_iff₀ (by positivity)]
      have : (2 * T.M : ℝ)⁻¹ * (2 * T.M) = 1 := inv_mul_cancel₀ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right hm (by positivity : (0 : ℝ) ≤ 2 * T.M)]
    have he : (T.L : ℝ) ^ (j + 1) * T.cellNum (j + 1) / 2 / (16 * T.M * T.L ^ (j + 1)) =
        T.cellNum (j + 1) / (32 * T.M) := by
      field_simp
      ring
    rw [he]
    linarith
  unfold CubeSystem.refBound
  exact mul_le_mul hCK (Real.exp_le_exp.2 hexp) (Real.exp_pos _).le (hC.trans hCK)

/-! ### The families of the covers -/

namespace ParameterConstants.TubeSetting

variable [ConnectedSpace G.carrier]

/-- **Core `cor:infinite-volume-coefficient` for the families of the covers** ([WL]
`lem:infinite-volume`(iii), `eq:beta-definition`): for a simple group, a sequence of domains `R₀`
with good derived constants `P₀`, there is a number `δ > 0` of `prop:polarisation` such that for
every block size `M₀ = L^{m₀}` and all constants `α₀, α₁, E₀ > 0`, `κ ≥ polarisationKappa` there
is a number `C ≥ 0` with the following property.  Let `𝐄_c` be families of the scale `j + 1` on the
covers `L^c 𝕋` of the torus of a tube setting, whose totals at the minimal configurations are real
functions `f_c` up to constants, given by regular terms with these numbers along the chain of the
covers, the families of consecutive covers agreeing on the small domains (`RegularTermsChain`).
Then there is a real number `b` with

* `|β(𝐄_c) - b| ≤ C e^{-δ₄ c_c/4}`, `δ₄ = ¼ min{δ, M₀⁻¹}`, `c_c` the number of sites per side of
  the level `j + 1` of `L^c 𝕋`;
* `b` is a coefficient of every `𝐄_c` with the reference length `ℓ_{L^c 𝕋}/2`, with every number
  `K₉` and bound `E` with `C ≤ K₉ E`, if the block size `M` of the cube systems has
  `(2M)⁻¹ ≤ min{δ, M₀⁻¹}`.

So `b` is the limit of the `β(𝐄_c)` (`TubeSetting.tendsto_familyCoeff_cover`), and the only
coefficient of all of them (`TubeSetting.eq_of_isRefCoeff_cover`).

The tube setting, hence the block size `M`, is quantified after `δ` and `C`, as in the source
(`δ₆` depends on `L` and `G` only, and `M` is chosen with `δ₆ M ≥ 1`).  The tori of the
presentations are not tied to the covers: the chain is linked to the families only through the
number of sites per side and the totals, which is all that the coefficients read.  So the statement
is more general than the source's, whose families are those of the covers.  Of the source's
conditions, `32 M a_j ≤ ℓ_{m₀}` is a field of the chain (`RegularTermsChain.thirtyTwo_le`), and
`κ ≥ κ₁ + 2⁷` is the hypothesis `κ ≥ polarisationKappa` (`polarisationKappa = κ₁ + 2⁷`), which
`RegularTermsChain.exists_isRefCoefficient` passes to `prop:polarisation`. -/
theorem exists_familyCoeff_isRefCoeff_cover (hsimple : G.IsSimple) (R₀ : SeqDom)
    (P₀ : DerivedConstants G.lieInput_of_compactSpace R₀.L) (hP₀ : P₀.Good) :
    ∃ δ > (0 : ℝ), ∀ (m₀ : ℕ) {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → 0 < E₀ →
      polarisationKappa ≤ κ → ∃ C ≥ (0 : ℝ), ∀ {L : ℕ} {PC : ParameterConstants L}
        (S : PC.TubeSetting) {j : ℕ} (hj : j < S.k)
        (c : ∀ n, DensityConstants (S.cover n).cubeSystem G)
        (E : ∀ n, RegularFamily N ((S.cover n).cubeSystem.pi (j + 1) hj)
          ((S.cover n).cubeSystem.cells (j + 1) hj))
        (f : ∀ n, (Fin 4 × Site ((S.cover n).cubeSystem.cellNum (j + 1)) →
          GaugeGroup.LieSpace G.lieInput_of_compactSpace) → ℝ),
        (∀ n, ∃ a : ℂ, (c n).familyTotal hj (E n) =ᶠ[𝓝 0] fun B ↦ (f n B : ℂ) + a) →
        RegularTermsChain G.lieInput_of_compactSpace R₀ P₀ m₀ α₀ α₁ E₀ κ (j + 1) f →
        ∃ b : ℝ,
          (∀ n, ‖(b : ℂ) - (c n).familyCoeff hj (E n)‖ ≤
            C * Real.exp (-(min δ ((R₀.L : ℝ) ^ m₀)⁻¹ / 4) *
              ((S.cover n).cubeSystem.cellNum (j + 1) : ℝ) / 4)) ∧
          ∀ {K₉ Ebound : ℝ}, C ≤ K₉ * Ebound →
            (2 * S.cubeSystem.M : ℝ)⁻¹ ≤ min δ ((R₀.L : ℝ) ^ m₀)⁻¹ →
            ∀ n, (c n).IsRefCoeff K₉ ((S.cover n).cubeSystem.size / 2) hj (E n) Ebound b := by
  obtain ⟨_, _, δ, _, _, _, _, hδ, _, _, _, hinf⟩ :=
    RegularTermsChain.exists_isRefCoefficient G.lieInput_of_compactSpace G.isClosed_mats
      G.isConnected_carrier hsimple R₀ P₀ hP₀
  refine ⟨δ, hδ, fun m₀ α₀ α₁ E₀ κ hα₀ hα₁ hE₀ hκ ↦ ?_⟩
  obtain ⟨C, hC, hchain⟩ := hinf m₀ hα₀ hα₁ hE₀ hκ
  refine ⟨C, hC, fun {L PC} S j hj c E f hf r ↦ ?_⟩
  obtain ⟨b, hrate, -⟩ := hchain r
  have hrate' (n : ℕ) : ‖(b : ℂ) - (c n).familyCoeff hj (E n)‖ ≤
      C * Real.exp (-(min δ ((R₀.L : ℝ) ^ m₀)⁻¹ / 4) *
        ((S.cover n).cubeSystem.cellNum (j + 1) : ℝ) / 4) := by
    obtain ⟨a, ha⟩ := hf n
    rw [DensityConstants.familyCoeff_eq_ofReal_polarisationBeta ha, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    exact hrate n
  exact ⟨b, hrate', fun hCK hm n ↦
    (hrate' n).trans ((S.cover n).cubeSystem.mul_exp_le_refBound
      (by change j + 1 ≤ S.mT + n + S.k; omega) hC hCK hm)⟩

end ParameterConstants.TubeSetting

/-! ### In the regime -/

namespace ZeroCouplingSetting

variable {L : ℕ} [ConnectedSpace G.carrier]

/-- **Core `cor:infinite-volume-coefficient` for the families of the covers, in the regime** ([WL]
`lem:infinite-volume`(iii), `eq:infinite-volume-coefficient` with `δ₄ = (4M)⁻¹`): for a simple
group, a sequence of domains `R₀` with blocking factor `L` and good derived constants `P₀`, in the
regime of the settings `P` (`ZeroCouplingSetting.regime`), for all constants `α₀, α₁, E₀ > 0`,
`κ ≥ polarisationKappa` there is a number `C ≥ 0` with the following property.  Let `𝐄_c` be
families of the scale `j + 1` on the covers `L^c 𝕋` of the torus of a tube setting whose block size
is `M = L^e` of `P`, with totals at the minimal configurations which are real functions `f_c` up to
constants, given by regular terms with these numbers along the chain of the covers
(`RegularTermsChain`).  Then there is a real number `b` with

* `|β(𝐄_c) - b| ≤ C e^{-c_c/(16 M)}`, `c_c` the number of sites per side of the level `j + 1` of
  `L^c 𝕋`;
* `b` is a coefficient of every `𝐄_c` with the reference length `ℓ_{L^c 𝕋}/2`, with every number
  `K₉` and bound `E` with `C ≤ K₉ E`.

It is `TubeSetting.exists_familyCoeff_isRefCoeff_cover`, whose condition `(2M)⁻¹ ≤ min{δ, M⁻¹}`
holds in the regime: `δ` depends on `R₀`, `P₀` only, and `M = L^e ≥ δ⁻¹` there, so that
`min{δ, M⁻¹} = M⁻¹` (as in `RegularTermsChain.eventually_exists_abs_polarisationBeta_sub_le`).
As there, the tori of the presentations are not tied to the covers: the chain is linked to the
families only through the number of sites per side and the totals, so that the statement is more
general than the source's. -/
theorem eventually_exists_familyCoeff_isRefCoeff_cover (hsimple : G.IsSimple) {R₀ : SeqDom}
    (hR₀ : R₀.L = L) {P₀ : DerivedConstants G.lieInput_of_compactSpace R₀.L} (hP₀ : P₀.Good) :
    ∀ᶠ P in regime G L, ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → 0 < E₀ → polarisationKappa ≤ κ →
      ∃ C ≥ (0 : ℝ), ∀ {L' : ℕ} {PC : ParameterConstants L'} (S : PC.TubeSetting),
        S.cubeSystem.M = L ^ P.e → ∀ {j : ℕ} (hj : j < S.k)
        (c : ∀ n, DensityConstants (S.cover n).cubeSystem G)
        (E : ∀ n, RegularFamily N ((S.cover n).cubeSystem.pi (j + 1) hj)
          ((S.cover n).cubeSystem.cells (j + 1) hj))
        (f : ∀ n, (Fin 4 × Site ((S.cover n).cubeSystem.cellNum (j + 1)) →
          GaugeGroup.LieSpace G.lieInput_of_compactSpace) → ℝ),
        (∀ n, ∃ a : ℂ, (c n).familyTotal hj (E n) =ᶠ[𝓝 0] fun B ↦ (f n B : ℂ) + a) →
        RegularTermsChain G.lieInput_of_compactSpace R₀ P₀ P.e α₀ α₁ E₀ κ (j + 1) f →
        ∃ b : ℝ,
          (∀ n, ‖(b : ℂ) - (c n).familyCoeff hj (E n)‖ ≤
            C * Real.exp (-((S.cover n).cubeSystem.cellNum (j + 1) : ℝ) /
              (16 * S.cubeSystem.M))) ∧
          ∀ {K₉ Ebound : ℝ}, C ≤ K₉ * Ebound →
            ∀ n, (c n).IsRefCoeff K₉ ((S.cover n).cubeSystem.size / 2) hj (E n) Ebound b := by
  obtain ⟨δ, hδ, hcov⟩ :=
    ParameterConstants.TubeSetting.exists_familyCoeff_isRefCoeff_cover hsimple R₀ P₀ hP₀
  filter_upwards [eventually_min_eq_inv_pow_e G L hδ] with P hmin α₀ α₁ E₀ κ hα₀ hα₁ hE₀ hκ
  obtain ⟨C, hC, hcov⟩ := hcov P.e hα₀ hα₁ hE₀ hκ
  refine ⟨C, hC, fun S hM j hj c E f hf r ↦ ?_⟩
  obtain ⟨b, hrate, href⟩ := hcov S hj c E f hf r
  have hM' : (S.cubeSystem.M : ℝ) = (L : ℝ) ^ P.e := by exact_mod_cast hM
  have hLe : (0 : ℝ) < (L : ℝ) ^ P.e := hM' ▸ by exact_mod_cast pow_pos S.cubeSystem.L_pos _
  -- `δ₄ = ¼ min{δ, M⁻¹} = (4M)⁻¹`, since `M = L^e ≥ δ⁻¹`
  replace hmin : min δ ((R₀.L : ℝ) ^ P.e)⁻¹ = (S.cubeSystem.M : ℝ)⁻¹ := by rw [hR₀, hM', hmin]
  refine ⟨b, fun n ↦ (hrate n).trans_eq ?_, fun hCK ↦ href hCK ?_⟩
  · rw [hmin]
    congr 2
    field_simp
    ring
  · rw [hmin, hM']
    exact inv_anti₀ hLe (by linarith)

end ZeroCouplingSetting

end CoreLean.WilsonLoop
