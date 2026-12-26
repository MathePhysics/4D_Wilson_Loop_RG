module

public import CoreLean.WilsonLoop.Core.ChainRate
public import CoreLean.WilsonLoop.Core.LevelFunctionDilation
public import CoreLean.WilsonLoop.Core.LevelRegularTerms

/-!
# The coefficients at zero coupling in infinite volume

[WL] `lem:infinite-volume`(iii): the coefficient `b_{n+1}` of the step `n + 1` at zero coupling,
the limit of the moments of the family of order zero along the chain `𝔗_∞`
(`zeroCouplingCoeff`), differs from the moment on every torus by at most the
bound `2 C_* M^6 C_9 E_0 e^{-δ_4 ℓ_𝕋/(4 a_{n+1})}` of Core `cor:infinite-volume-coefficient`
(`eq:infinite-volume-coefficient`), with `δ_4 = (4M)^{-1}`.  This file states that rate, carries it
to every level `j + 1 ≤ n + 1` of the tori of the chain for the step `n + 1`, the form in which the
proof of Supplement `S-prop:gaussian-total` uses it, and derives from it that the limit exists.

## Main definitions

* `CoreLean.WilsonLoop.ZeroCouplingSetting.levelMoment P n m j`: the moment
  `β(f_{j+1}) = Σ_x Π_{12}(x) x₁ x₂` of the functional of the level `j + 1` on the torus `𝕋_m` of
  the chain for the step `n + 1`; at the last level it is `β(F_m) = zeroCouplingMoment P n m`
  (`levelMoment_last`).

## Main statements

* `CoreLean.WilsonLoop.exists_abs_zeroCouplingMoment_sub_zeroCouplingCoeff_le`: the rate of [WL]
  `lem:infinite-volume`(iii), `|β(F_m) - b_{n+1}| ≤ C e^{-ℓ_𝕋/(16 M a_{n+1})}` on the tori of the
  chain, from the chain of functions given by regular terms
  (`exists_regularTermsChain_levelFunction`, which rests on the families of order zero,
  `exists_localRegularTerms_normalisationFamily_chain`) and Core `cor:infinite-volume-coefficient`
  for it (`RegularTermsChain.exists_abs_polarisationBeta_sub_le`).
* `CoreLean.WilsonLoop.RegularTermsChain.eventually_exists_abs_polarisationBeta_sub_le`: that rate,
  in the regime, for the coefficients of every chain of functions of the unit fields given by
  regular terms on the tori of the step `n + 1`, with one constant for all the chains;
  `RegularTermsChain.eventually_exists_tendsto_polarisationBeta`: the coefficients of functions
  which form such a chain starting at every torus converge at that rate.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.levelMoment_eq_zeroCouplingMoment`: the moment of the
  level `j + 1` on `𝕋_m` of the step `n + 1` is the moment `β(F_{m+n-j})` of the step `j + 1`, on
  the same torus (the change of units, `Core/LevelFunctionDilation.lean`).
* `CoreLean.WilsonLoop.exists_abs_levelMoment_sub_zeroCouplingCoeff_le`: the rate at every level,
  `|β(f_{j+1}) - b_{j+1}| ≤ C e^{-ℓ_𝕋/(16 M a_{j+1})}`, from the two.
* `CoreLean.WilsonLoop.exists_abs_levelMoment_sub_zeroCouplingCoeff_le_uniform`: the same bound
  uniformly in the step and the level, `C e^{-L^{m+1}/8}`, the side of `𝕋_m` in the units of the
  step being at least `2L^{e+m+1}`.
* `CoreLean.WilsonLoop.tendsto_zeroCouplingMoment`, `exists_tendsto_zeroCouplingMoment`: the moments
  `β(F_m)` converge to `b_{n+1}` along the chain.

## Implementation notes

* **The re-indexing.**  `b_{j+1}` is defined on the chain of the step `j + 1`
  (`Scales.torusChain` with `k = j + 1`), while the functional of the level `j + 1` lives on the
  tori of the chain of every later step `n + 1`, which have `k = n + 1`.  The two
  are the same physical tori (`𝕋_m` of the step `n + 1` is `𝕋_{m+n-j}` of the step `j + 1`,
  `Scales.cellNum_torusChain_add_sub`), but not the same `Scales`.  The source compares the moment
  on the torus `𝕋` of the step `k` with `b_j` directly ("by Paper, Lemma `P-lem:infinite-volume`
  (iii)", the proof of `S-prop:gaussian-total`); here the analytic statement is the source's, at
  the step itself (`exists_abs_zeroCouplingMoment_sub_zeroCouplingCoeff_le`), and the
  identification of the moments of the two chains is the separate statement
  `levelMoment_eq_zeroCouplingMoment`, the dilation covariance of the construction (the two
  readings of the torus are in the units `a_{n+1} = 1` and `a_{j+1} = 1`), which the source uses
  as a change of units.  The statement at every level needs no transport between different
  `Scales`; its proof uses the identification.
* **The quantities of the rate.**  In the units of `a_{n+1}` the side `ℓ_𝕋 / a_{n+1}` of the torus
  is the number `(P.chainScales n m).cellNum (n + 1)` of points per side of `T^{(n+1)}`
  (`Scales.cellNum`, `Scales.AdmitsStep`), and `M = L^e` is the block size of the setting.  With
  `δ_4 = (4M)^{-1}` (the proof of Core `lem:polarisation-covering`) the exponent of
  `eq:infinite-volume-coefficient` is `δ_4 ℓ_𝕋 / (4 a_{n+1}) = cellNum (n + 1) / (16 L^e)`, as
  stated.  The statement asserts only that some constant `C ≥ 0` exists, uniform in the step and
  the torus.  The source's constant is `2 C_* M^6 C_9 E_0`; the proof gives
  `C = N (6 e + 2 C_* M^6 C_9 E_0)`, with upstream's constants `C_*`, `C_9 E_0 = polC9` and
  `e = polarisationMomentConst` (`RegularTermsChain.exists_abs_polarisationBeta_sub_le`).  The
  factor `N` comes from the normalisations: our kernel is that of the scalar product
  `Re tr XY = N⁻¹ Tr XY`, so it is `N Re` of upstream's (`polarisationKernel_eq`).  The term `6 e`
  comes from the change of directions: our `β` is the moment in the directions `0, 1`, upstream's
  in `1, 2`, and the two agree up to upstream's error `6 e e^{-δ_4 ℓ_𝕋/(4 a_{n+1})}` of Core
  `prop:polarisation`(iv) (`abs_polarisationBeta_sub_le`).  All these numbers depend on `L`, `G`,
  `M` and on the constants of the family of order zero, which are those of Core
  `thm:small-field-step` at every step (Supplement `S-lem:zero-order-family`).
* **The rate.**  Upstream's rate is `δ₄ = ¼ min{δ, M⁻¹}`, with a number `δ` which depends on the
  sequence of domains `R₀` and the derived constants `P₀` only; these are fixed before the regime
  (`exists_regularTermsChain_levelFunction`), so that in the regime `M = L^e ≥ δ⁻¹` and
  `δ₄ = (4M)⁻¹`, the Core's (`def:block-size`, `δ₆ M ≥ 1`).
* **The group.**  The statements keep the Core's compact connected group with a simple Lie algebra
  (`G.IsSimple`), which Core `prop:polarisation`, `lem:polarisation-covering`,
  `cor:infinite-volume-coefficient` and `thm:small-field-step` assume.  The polarisation
  coefficient here (`polarisationCoeff`) averages over a basis of `𝔤` and is defined without it,
  so the rate may hold without simplicity; dropping the hypothesis is left to the proof of the
  rate.

## References

* [WL] `lem:infinite-volume`(iii), `eq:beta-definition`, `eq:beta-split`, Section 4.1.
* Core `cor:infinite-volume-coefficient`, `eq:infinite-volume-coefficient`,
  `lem:polarisation-covering`.
* Supplement `S-lem:zero-order-family`, the proof of `S-prop:gaussian-total` ("The symbols").
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-- **The moment of the level `j + 1`** on the torus `𝕋_m` of the chain for the step `n + 1`:
`β(f_{j+1}) = Σ_x Π_{12}(x) x₁ x₂` ([WL] `eq:polarisation-coefficient`, `polarisationBeta`) of the
functional `f_{j+1}(B) = log Z^{(j)}(U_{j+1}(e^{iB}))` of the level (`levelFunction`), in the units
of `a_{j+1}`: by [WL] `lem:zero-coupling-family`, the moment of the family `𝐄^{(j+1)}_0` of order
zero of the step `j + 1` on that torus.  At the last level it is `β(F_m)` (`levelMoment_last`). -/
def levelMoment (n m : ℕ) (j : Fin (n + 1)) : ℝ :=
  polarisationBeta (d := 2) (P.levelFunction n m j)

/-- The moment of the last level is `β(F_m)`. -/
@[simp]
theorem levelMoment_last (n m : ℕ) : P.levelMoment n m (Fin.last n) = zeroCouplingMoment P n m :=
  rfl

/-- **The moment of the level `j + 1` on `𝕋_m` of the step `n + 1` is `β(F_{m+n-j})` of the step
`j + 1`**, on a torus ([WL], the proof of `lem:infinite-volume`: the
change of units).  The two tori have the same lattices `T^{(i)}`
(`Scales.cellNum_torusChain_add_sub`), and the objects of the level `j + 1` (the torus sequence
`𝕋 = Ω_1 = ⋯ = Ω_{j+1}`, the moved minimiser `U_{j+1}(e^{iB})`, the normalisation `Z^{(j)}`) are
read on them in two scales, with `k = n + 1` and `k = j + 1` steps, in the units `a_{n+1} = 1` and
`a_{j+1} = 1`: every length of the second reading is `L^{n-j}` times that of the first.

The proof is the dilation covariance of the construction (`levelFunction_eq_comp`).  The minimiser
is the same field in the two readings (`levelMinimiser_eq_cast`): it is identified by its
uniqueness under the hypotheses of `thm:minimiser`, which hold on the torus of the step `n + 1`
(`fitsBlock_chainScales`).  The normalisation `Z^{(j)}` is the same
number (`Scales.IsDilation.gaussianNormalisation_cast`): the form `Δ^{(j)}` of Core `eq:unit-form`
is of degree `0` under the dilation (`UnitFormData.IsDilation.unitForm_eq`), the pairing
`Σ_c a_c⁴` against `(Q G_1 Q^*)^{-1} - 𝖺 ∼ a^{-2}` on `a_j^{-1} B`, the current term
`a_0⁴ ⟨H_1 ⋯, J⟩` with `H_1 ∼ a⁰` and `J ∼ a_0^{-3}`, and the unscaled gauge fixing `𝐆^{(2)}`.  The
coefficient `β` is invariant under the transport of the unit fields
(`polarisationBeta_comp_bondCastEquiv`).  At the last level the statement is `levelMoment_last`. -/
theorem levelMoment_eq_zeroCouplingMoment {n : ℕ} (m : ℕ)
    (j : Fin (n + 1)) :
    P.levelMoment n m j = zeroCouplingMoment P j (m + (n - j)) := by
  rw [levelMoment, P.levelFunction_eq_comp m j]
  exact polarisationBeta_comp_bondCastEquiv _ _

end ZeroCouplingSetting

open Lattices RetainedSmallField in
/-- **The rate along the chain in the regime** (Core `cor:infinite-volume-coefficient`,
`eq:infinite-volume-coefficient` with `δ_4 = (4M)^{-1}`, `M = L^e`): for good derived constants `P₀`
at a sequence of domains `R₀` with blocking factor `L`, in the regime, for all constants
`α₀, α₁, E₀ > 0`, `κ ≥ polarisationKappa` there is a number `C ≥ 0` such that, for every step
`n + 1` and every torus `𝕋_m` of its chain, the coefficients `β(f_i)` of a chain of functions `f_i`
of the unit fields of the step on `𝕋_{m+i}` given by regular terms with these constants
(`RegularTermsChain`) approach a number `b` at the rate
`|β(f_i) - b| ≤ C e^{-cellNum (n + 1) / (16 M)}`.  It is
`RegularTermsChain.exists_abs_polarisationBeta_sub_le`, whose rate `δ₄ = ¼ min{δ, M⁻¹}` is `(4M)⁻¹`
in the regime, since `δ` depends on `R₀`, `P₀` only. -/
theorem RegularTermsChain.eventually_exists_abs_polarisationBeta_sub_le [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) {R₀ : SeqDom} (hR₀ : R₀.L = L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace R₀.L} (hP₀ : P₀.Good) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → 0 < E₀ →
      polarisationKappa ≤ κ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {n m : ℕ}
        {f : ∀ i : ℕ, (Fin 4 × Site ((P.chainScales n (m + i)).cellNum (n + 1)) →
          GaugeGroup.LieSpace G.lieInput_of_compactSpace) → ℝ},
        RegularTermsChain G.lieInput_of_compactSpace R₀ P₀ P.e α₀ α₁ E₀ κ (n + 1)
          (c := fun i ↦ (P.chainScales n (m + i)).cellNum (n + 1)) f →
        ∃ b : ℝ, ∀ i, |polarisationBeta (d := 2) (f i) - b| ≤
          C * P.chainRate n (m + i) (n + 1) := by
  obtain ⟨δ, hδ, hcoeff⟩ := RegularTermsChain.exists_abs_polarisationBeta_sub_le
    G.lieInput_of_compactSpace (_root_.CoreLean.GaugeGroup.isClosed_mats G) G.isConnected_carrier
    hsimple R₀ P₀ hP₀
  -- `δ₄ = ¼ min{δ, M⁻¹} = (4M)⁻¹`, since `δ` depends on `R₀`, `P₀` only and `M = L^e ≥ δ⁻¹`
  filter_upwards [ZeroCouplingSetting.eventually_min_eq_inv_pow_e G L hδ]
    with P hmin α₀ α₁ E₀ κ hα₀ hα₁ hE₀ hκ
  obtain ⟨C, hC, hcoeff⟩ := hcoeff P.e hα₀ hα₁ hE₀ hκ
  refine ⟨C, hC, fun {n m f} r ↦ ?_⟩
  obtain ⟨b, hb⟩ := hcoeff r
  refine ⟨b, fun i ↦ ?_⟩
  have h : |polarisationBeta (d := 2) (f i) - b| ≤ C * Real.exp
      (-(((L : ℝ) ^ P.e)⁻¹ / 4) * (P.chainScales n (m + i)).cellNum (n + 1) / 4) := by
    have h := hb i
    rwa [hR₀, hmin] at h
  refine h.trans_eq (congrArg (C * Real.exp ·) ?_)
  field_simp
  ring

open Lattices RetainedSmallField in
/-- **The limit along the chain and its rate, in the regime** (Core
`cor:infinite-volume-coefficient`, `eq:infinite-volume-coefficient` with `δ_4 = (4M)^{-1}`,
`M = L^e`): for good derived constants `P₀` at a sequence of domains `R₀` with blocking factor `L`,
in the regime, for all constants `α₀, α₁, E₀ > 0`, `κ ≥ polarisationKappa` there is a number `C ≥ 0`
such that the following holds for every step `n + 1`.  Let `f_m` be functions of the unit fields of
the step on its chain such that, starting at each torus `𝕋_m`,
`f_m, f_{m+1}, …` is a chain of functions given by regular terms with these constants
(`RegularTermsChain`).  Then the coefficients `β(f_m)` converge to a number `b`, and
`|β(f_m) - b| ≤ C e^{-cellNum (n + 1) / (16 M)}` on every torus.

Apply `RegularTermsChain.eventually_exists_abs_polarisationBeta_sub_le` to the chain starting at
`𝕋_0`.  Its error bound tends to zero
(`ZeroCouplingSetting.tendsto_chainRate`). -/
theorem RegularTermsChain.eventually_exists_tendsto_polarisationBeta [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) {R₀ : SeqDom} (hR₀ : R₀.L = L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace R₀.L} (hP₀ : P₀.Good) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → 0 < E₀ →
      polarisationKappa ≤ κ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ}
        {f : ∀ m : ℕ, (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
          GaugeGroup.LieSpace G.lieInput_of_compactSpace) → ℝ},
        (∀ m,
          Nonempty (RegularTermsChain G.lieInput_of_compactSpace R₀ P₀ P.e α₀ α₁ E₀ κ (n + 1)
            (c := fun i ↦ (P.chainScales n (m + i)).cellNum (n + 1)) fun i ↦ f (m + i))) →
        ∃ b : ℝ, Tendsto (fun m ↦ polarisationBeta (d := 2) (f m)) atTop (𝓝 b) ∧
          ∀ m,
            |polarisationBeta (d := 2) (f m) - b| ≤ C * P.chainRate n m (n + 1) := by
  filter_upwards [RegularTermsChain.eventually_exists_abs_polarisationBeta_sub_le hsimple hR₀ hP₀]
    with P hcoeff α₀ α₁ E₀ κ hα₀ hα₁ hE₀ hκ
  obtain ⟨C, hC, hcoeff⟩ := hcoeff hα₀ hα₁ hE₀ hκ
  refine ⟨C, hC, fun {n f} hf ↦ ?_⟩
  obtain ⟨b, hb⟩ := (hf 0).elim hcoeff
  let a (m : ℕ) := polarisationBeta (d := 2) (f m)
  change ∀ i, |a (0 + i) - b| ≤ _ at hb
  simp only [zero_add] at hb
  refine ⟨b, tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm hb ?_), hb⟩
  simpa using (P.tendsto_chainRate n (n + 1)).const_mul C

/-- **The rate of the limit `b_{n+1}`** ([WL] `lem:infinite-volume`(iii) for the family of order
zero, with Supplement `S-lem:zero-order-family`, Core `cor:infinite-volume-coefficient` and
`lem:pair-terms`(iii)): in the regime there is a number `C ≥ 0` such that on every torus `𝕋_m` of
the chain the moment `β(F_m)` differs from
`b_{n+1} = zeroCouplingCoeff P n` by at most

`C e^{-δ_4 ℓ_𝕋 / (4 a_{n+1})} = C e^{-cellNum (n + 1) / (16 M)}`,

Core `eq:infinite-volume-coefficient` with `δ_4 = (4M)^{-1}`, `M = L^e`, and `ℓ_𝕋 / a_{n+1}` the
number of points per side of `T^{(n+1)}`; the source's constant is `C = 2 C_* M^6 C_9 E_0`, with the
bound `E_0` of the family of order zero.  Every torus here satisfies `64 M ≤ ℓ`.  The
shift drops only tori of side at most `2L^e < 64 L^e` in the units of `a_{n+1}`.  The Lie algebra is
simple, as in the Core; the polarisation coefficient of Lean
may make this unnecessary (`Core/ZeroCouplingLimit.lean`, implementation notes).

The proof: the functionals `F_m, F_{m+1}, …` of the tori from `𝕋_m` on form a chain of functions
given by regular terms (`exists_regularTermsChain_levelFunction`), so their coefficients converge at
that rate (`RegularTermsChain.eventually_exists_tendsto_polarisationBeta`, Core
`cor:infinite-volume-coefficient`), and the limit is `b_{n+1}`. -/
theorem exists_abs_zeroCouplingMoment_sub_zeroCouplingCoeff_le [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ C : ℝ, 0 ≤ C ∧ ∀ n m : ℕ,
      |zeroCouplingMoment P n m - zeroCouplingCoeff P n| ≤ C * P.chainRate n m (n + 1) := by
  refine ZeroCouplingSetting.eventually_regime_of_odd fun hL h49 ↦ ?_
  obtain ⟨R₀, P₀, hR₀, hP₀, hchain⟩ :=
    ZeroCouplingSetting.exists_regularTermsChain_levelFunction (G := G) hL h49 hsimple
  filter_upwards [hchain,
    RegularTermsChain.eventually_exists_tendsto_polarisationBeta hsimple hR₀ hP₀]
    with P ⟨α₀, α₁, E₀, κ, hα₀, hα₁, hE₀, hκ, hchain⟩ hcoeff
  obtain ⟨C, hC, hcoeff⟩ := hcoeff hα₀ hα₁ hE₀ hκ
  refine ⟨C, hC, fun n ↦ ?_⟩
  obtain ⟨b, hlim, hb⟩ := hcoeff (f := fun m ↦ P.levelFunction n m (Fin.last n))
    fun m ↦ hchain n m (Fin.last n)
  obtain rfl : zeroCouplingCoeff P n = b := zeroCouplingCoeff_eq_of_tendsto hlim
  exact hb

/-- **The rate of the limit `b_{j+1}` at every level** of the tori of the chain for the step
`n + 1`:
`|β(f_{j+1}) - b_{j+1}| ≤ C e^{-δ_4 ℓ_𝕋 / (4 a_{j+1})} = C e^{-cellNum (j + 1) / (16 M)}`, the form
in which the proof of Supplement `S-prop:gaussian-total` uses [WL] `lem:infinite-volume`(iii) on the
torus of the step `n + 1`.  It is the rate `exists_abs_zeroCouplingMoment_sub_zeroCouplingCoeff_le`
of the step `j + 1` on the torus `𝕋_{m+n-j}` of its chain, which is the same torus
(`Scales.cellNum_torusChain_add_sub`, `levelMoment_eq_zeroCouplingMoment`). -/
theorem exists_abs_levelMoment_sub_zeroCouplingCoeff_le [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ C : ℝ, 0 ≤ C ∧ ∀ n m : ℕ,
      ∀ j : Fin (n + 1),
        |P.levelMoment n m j - zeroCouplingCoeff P j| ≤ C * P.chainRate n m (j + 1) := by
  filter_upwards [exists_abs_zeroCouplingMoment_sub_zeroCouplingCoeff_le hsimple] with P ⟨C, hC, h⟩
  exact ⟨C, hC, fun n m j ↦ P.abs_sub_le_chainRate_of_eq_add_sub j.is_le
    (fun m ↦ P.levelMoment_eq_zeroCouplingMoment m j)
    (h j) m⟩

/-- **The rate of the limit `b_{j+1}`, uniformly in the step and the level**: the bound of
`exists_abs_levelMoment_sub_zeroCouplingCoeff_le` is at most `C e^{-L^{m+1}/8}` on the torus `𝕋_m`
of the chain for any step `n + 1`, since `T^{(j+1)}` has at least the `2L^{e+m+1}` points per side
of `T^{(n+1)}` (`Scales.cellNum_succ_torusChain_le_cellNum`).  This is the form in which the proof
of Supplement `S-prop:gaussian-total` uses [WL] `lem:infinite-volume`(iii), with an error which
depends on the side of the torus in the units of the step only. -/
theorem exists_abs_levelMoment_sub_zeroCouplingCoeff_le_uniform [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ C : ℝ, 0 ≤ C ∧ ∀ n m : ℕ,
      ∀ j : Fin (n + 1),
        |P.levelMoment n m j - zeroCouplingCoeff P j| ≤
          C * Real.exp (-((L : ℝ) ^ (m + 1) / 8)) := by
  filter_upwards [exists_abs_levelMoment_sub_zeroCouplingCoeff_le hsimple] with P ⟨C, hC, h⟩
  refine ⟨C, hC, fun n m j ↦ (h n m j).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
  exact P.chainRate_le_exp (Nat.succ_le_succ j.is_le)

/-- **The moments `β(F_m)` converge to `b_{n+1}`** along the chain, in the regime
([WL] `lem:infinite-volume`(iii)): the bound in
`exists_abs_zeroCouplingMoment_sub_zeroCouplingCoeff_le` holds on every torus and tends to `0`. -/
theorem tendsto_zeroCouplingMoment [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n : ℕ,
      Tendsto (zeroCouplingMoment P n) atTop (𝓝 (zeroCouplingCoeff P n)) := by
  filter_upwards [exists_abs_zeroCouplingMoment_sub_zeroCouplingCoeff_le hsimple] with
    P ⟨C, _, h⟩ n
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (h n) ?_)
  simpa using (P.tendsto_chainRate n (n + 1)).const_mul C

/-- **The limit `b_{n+1}` exists** ([WL] `lem:infinite-volume`(iii)), in the regime: the moments
`β(F_m)` converge along the chain (`tendsto_zeroCouplingMoment`). -/
theorem exists_tendsto_zeroCouplingMoment [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n : ℕ,
      ∃ b : ℝ, Tendsto (zeroCouplingMoment P n) atTop (𝓝 b) :=
  (tendsto_zeroCouplingMoment hsimple).mono fun _ h n ↦ ⟨_, h n⟩

end CoreLean.WilsonLoop
