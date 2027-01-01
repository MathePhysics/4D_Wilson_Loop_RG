module

public import CoreLean.WilsonLoop.Core.PairSettingNumbers
public import CoreLean.WilsonLoop.Core.RegularValues
public import CoreLean.WilsonLoop.Proof.FamilyCoefficientBound
public import CoreLean.WilsonLoop.Proof.HistoryDensityIsDensity

/-!
# The first coefficients of a density are bounded uniformly — Core `lem:cell-energy`

The upper bound of [WL] `prop:large-field-weight` (`eq:term-majorant`) pays the regular parts of a
term by Core `eq:theorem-two` summed over the scales, and the counterterm `β_j 𝒜` of the first
family enters this sum through its coefficient.  The payment needs a bound `|β_j| ≤ b` of the
first coefficients with one number `b` for all tori, histories, orders and fields: `b` depends only
on `L`, the numbers `P₀`, `β_d`, `B_r`, `M_c` of the spaces of pairs, the block size `M = L^{eM}`
and the constants `K` of the construction ([WL] `def:construction`, `thm:densities`,
`eq:balaban-theorem-two`).

The coefficient `β_j` of a density is one of its first family `𝐄^{(j)}` with a reference length
(Core `def:reference-coefficient`), and that family is a family of regular terms with the bound `E₀`
(Core `def:density`); so `|β_j| ≤ B_β E₀` by Core `prop:polarisation`(i)
(`DensityConstants.exists_abs_refCoeff_le`).

## Main statements

* `exists_forall_abs_firstCoeff_le`: `|β_j| ≤ b` for `1 ≤ j ≤ n` and every density of the Core of
  the order `n` whose coefficients have a reference length.
* `exists_forall_abs_historyFirstCoeff_le`: the same for the shared data of the densities of a
  history (`ParameterConstants.TubeSetting.IsHistoryDensities`) and for the first coefficients
  `β₁_j(h)` of the history ([WL] `eq:regular-part`).

## References

* [WL] `eq:regular-part`, `thm:densities`, `eq:balaban-theorem-two`, `def:construction`,
  `prop:large-field-weight`, `eq:term-majorant`.
* Core `lem:cell-energy`, `prop:polarisation`, `def:reference-coefficient`, `def:density`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

open RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- **The first coefficients of a density are bounded uniformly** (Core `lem:cell-energy`,
`prop:polarisation`(i), `def:reference-coefficient`; the number `b` of the payment in [WL]
`prop:large-field-weight`, `eq:term-majorant`).  For `L ≥ 28`, good numbers `P₀`, `β_d ≤ β_b`, the
numbers `B_r`, `M_c = L^{mc}` of the spaces of pairs, the block size `M = L^{eM}` and constants `K`
of the construction with `κ ≥ κ_pol` there is `b ≥ 0` such that, on every torus, for every density
`ϱ` of the Core of an order `n ≤ k` with the constants of the construction and the spaces
`DensitySpaces.core`, whose coefficients have a reference length `ℓ_r ≥ 0`, the first coefficients
satisfy `|β_j| ≤ b` for `1 ≤ j ≤ n`.  The number `b` is chosen before the torus, the density, its
order and its fields. -/
theorem exists_forall_abs_firstCoeff_le {L : ℕ} (hL : 28 ≤ L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good) {βd : ℝ}
    (hβd : βd ≤ P₀.βb) (Br : ℝ) (mc eM : ℕ) (K : DensityConstructionConstants)
    (hκ : polarisationKappa ≤ K.κ) :
    ∃ b ≥ (0 : ℝ), ∀ C : CubeSystem, C.L = L → C.eM = eM →
      ∀ (c : DensityConstants C G) (ĝ : ℕ → ℝ), c.IsConstructionConstants K ĝ →
      c.minimiser.IsMinimalOrbit c.hr c.hG →
      ∀ (Pp : PairSpaceParams N C G) (ref : ℕ → ℝ) (derivedOver relicFamilies),
      Pp.HasNumbers P₀ βd Br mc →
      ∀ {n : ℕ} (ϱ : Density C G n) (ℓr : ℝ), 0 ≤ ℓr → n ≤ C.k →
      ϱ.IsDensity c (DensitySpaces.core Pp ref derivedOver relicFamilies) →
      ϱ.couplings.HasReferenceCoefficients c K.refCoeff ℓr n →
      ∀ j, 1 ≤ j → j ≤ n → |ϱ.couplings.β j| ≤ b := by
  obtain ⟨Bβ, hBβ, H⟩ := DensityConstants.exists_abs_refCoeff_le (N := N) (G := G) hL hP₀ eM
    K.terms.ᾱ₀_pos K.terms.ᾱ₁_pos K.refCoeff
  refine ⟨Bβ * K.terms.E₀, mul_nonneg hBβ K.terms.E₀_pos.le, ?_⟩
  intro C hCL hCM c ĝ hK hc Pp ref d r hPp n ϱ ℓr hℓ hn hϱ href j hj₁ hjn
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj₁
  have hi : i + 1 ≤ C.k := hjn.trans hn
  -- the first family of the scale `i + 1` is a family of regular terms with the bound `E₀`, and
  -- `β_{i+1}` is a coefficient of it with the reference length `ℓ_r`
  have hreg := hϱ.regular (i + 1) hi i.succ_pos hjn
  have hcoef := href.β_le i hi hjn
  unfold DensitySpaces.regularPairs at hreg
  rw [hK.ᾱ₀_eq, hK.ᾱ₁_eq, hK.E₀_eq, hK.κ_eq] at hreg
  rw [hK.E₀_eq] at hcoef
  exact H C hCL hCM c hc Pp hPp.sameNumbers (hPp.βd_eq.trans_le hβd) hi _
    (le_polarisationKappa.trans hκ) hreg hℓ hcoef

/-- **The first coefficients of the densities of a history are bounded uniformly** ([WL]
`eq:regular-part`, `thm:densities`, `prop:large-field-weight`; Core `lem:cell-energy`).  With the
numbers of `exists_forall_abs_firstCoeff_le`, for every `L` (run data ask `L ≥ 28`), there is
`b ≥ 0` such that for every tube setting with the block size `M = L^{eM}`, run data with the
constants of the construction, spaces of pairs with the numbers `P₀`, `β_d`, `B_r`, `M_c`, and
shared data `D` with which the densities `ϱ^h_n` of the history `h` are densities
(`IsHistoryDensities`, with any reference length `ℓ_r ≥ 0`), the coefficients `β_j` of `D`,
`1 ≤ j ≤ k`, and the first coefficients `β₁_j(h)` of the history, `j < k`, are at most `b` in
absolute value.  The bound of the coefficients of every order is read at the density `ϱ^h_k`. -/
theorem exists_forall_abs_historyFirstCoeff_le {L : ℕ}
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good) {βd : ℝ}
    (hβd : βd ≤ P₀.βb) (Br : ℝ) (mc eM : ℕ) (K : DensityConstructionConstants)
    (hκ : polarisationKappa ≤ K.κ) :
    ∃ b ≥ (0 : ℝ), ∀ {PC : ParameterConstants L} (S : PC.TubeSetting), S.cubeSystem.eM = eM →
      ∀ (𝔇 : RunData S.cubeSystem G) (ĝ : ℕ → ℝ), 𝔇.c.IsConstructionConstants K ĝ →
      𝔇.c.minimiser.IsMinimalOrbit 𝔇.c.hr 𝔇.c.hG →
      ∀ (Pp : PairSpaceParams N S.cubeSystem G) (ref : ℕ → ℝ) (derivedOver relicFamilies),
      Pp.HasNumbers P₀ βd Br mc →
      ∀ {ℓr : ℝ} {β₁ βc : ℕ → (ℕ → ℝ) → ℝ} {x : ℕ → ℝ} {D : DensityCouplings N S.cubeSystem},
      0 ≤ ℓr →
      S.IsHistoryDensities 𝔇 (DensitySpaces.core Pp ref derivedOver relicFamilies) K.refCoeff ℓr
        β₁ βc x D →
      (∀ j, 1 ≤ j → j ≤ S.k → |D.β j| ≤ b) ∧ ∀ j < S.k, |β₁ j x| ≤ b := by
  -- run data exist only for `L ≥ 28` (`RunData.hL`)
  by_cases hL : 28 ≤ L
  swap
  · exact ⟨0, le_rfl, fun S _ 𝔇 ↦ absurd (S.cubeSystem_L ▸ 𝔇.hL) hL⟩
  obtain ⟨b, hb, H⟩ := exists_forall_abs_firstCoeff_le hL hP₀ hβd Br mc eM K hκ
  refine ⟨b, hb, fun S hM 𝔇 ĝ hK hc Pp ref d r hPp ℓr β₁ βc x D hℓ hD ↦ ?_⟩
  have hD' : ∀ j, 1 ≤ j → j ≤ S.k → |D.β j| ≤ b := by
    have h := H S.cubeSystem S.cubeSystem_L hM 𝔇.c ĝ hK hc Pp ref d r hPp _ ℓr hℓ le_rfl
      (hD.isDensity S.k le_rfl)
      (by rw [Density.couplings_withCouplings]; exact hD.hasReferenceCoefficients)
    simpa only [Density.couplings_withCouplings, ParameterConstants.TubeSetting.cubeSystem_k]
      using h
  exact ⟨hD', fun j hj ↦ hD.β_eq j hj ▸ hD' (j + 1) j.succ_pos hj⟩

end WilsonLoop

end CoreLean
