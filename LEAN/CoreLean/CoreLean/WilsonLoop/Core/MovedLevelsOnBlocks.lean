module

public import CoreLean.P3B17
public import CoreLean.RetainedUnitCircCompare
public import CoreLean.WilsonLoop.Core.RegionBounds

/-!
# The averages of a moved field on the blocks of a bond

Core `prop:relative-average-order` (`Continuum Limit Drafts/BALABAN_CORE.tex`) writes the averages
of the complex field `𝐔 = e^{ia_iA'}U` as `M^l(𝐔) = e^{iA'_l}U_l`, with a gauge field `U_l` and a
small form `A'_l`.  This file reads this on the two blocks of the level `l` of a bond of
`T^{(l+1)}`, which is where the average over this bond, and the lift of a datum on it
(`def:chain-fields`), read the field.

The hypotheses are on the blocks of the fine lattice below the bond only, and the constants depend
on the group and `L` only.

## Main statements

* `CoreLean.MultiscaleAverages.exists_Mpow_moveC_eq_on_boxBond`: on the two blocks
  `M^l(e^{iX}U) = e^{iA'}U_l` with the chart levels `U_l` of `U` (`chartLevels`), which are
  gauge fields, with small plaquettes, and a small `A'`.

## References

* Core `prop:relative-average-order`, `prop:regular-averages`, `def:average`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

open LatticePaths BlockPaths RelativeAverage RegularAverages LatticeKappa StraightExtension
  BoxGeometry AxialStraightLattice AverageHolo LevelsBridge RetainedRegionalRegularAverages
open scoped Matrix.Norms.L2Operator

namespace MultiscaleAverages

variable {h : ℕ}

/-- **The averages of a moved field on the two blocks of a bond** (Core,
`prop:relative-average-order`, `prop:regular-averages`): for `ε₁ > 0` there is `ε > 0`, depending
on the group, `h` and `ε₁` only, such that for a gauge field `U` with plaquettes at most
`ε L^{-2(l+1)}`, `L = 2h + 1`, and a form `X` of matrices of norm at most `ε L^{-(l+1)}`, both in
the blocks of a bond of `T^{(l+1)}`, the following holds on the two blocks of the level `l` of this
bond.  The chart levels `U_l` of `U`, a gauge field, are the averages `M^l(U)`, their plaquettes are
at most `ε₁`, and `M^l(e^{iX}U) = e^{iA'}U_l` with `‖A'‖ ≤ ε₁`. -/
theorem exists_Mpow_moveC_eq_on_boxBond [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats)
    (hh : 1 ≤ h) {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ∃ ε > 0, ∀ {m k l : ℕ}, l < k → (∀ i ≤ l, 4 * h + 4 ≤ nn h m k i) →
      ∀ (U : Config N (nn h m k 0)), IsGField G U → ∀ (X : Form1 N (nn h m k 0)) (κ : Fin 4)
        (y : Site (nn h m k (l + 1))),
      PlaqLeOnRegion h m k (RetainedUnit.cOf h m k y) (l + 1) κ U
        (ε * (((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹ ^ (l + 1)) →
      NormLeOnRegion h m k (RetainedUnit.cOf h m k y) (l + 1) κ X
        (ε * (((2 * h + 1 : ℕ) : ℝ) ^ (l + 1))⁻¹) →
      (∀ ν z, BoxBond (up h m k l y) h κ ν z →
        Mpow h m k (fun _ ↦ True) logM U l ν z = chartLevels G h m k U l ν z) ∧
      (∀ μ' ν' z, PlaqIn (boxR (up h m k l y) (loD h) (hiD h κ κ)) μ' ν' z →
        hs ((plaq (chartLevels G h m k U l) μ' ν' z : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
          ε₁) ∧
      ∃ A' : Form1 N (nn h m k l), ∀ ν z, BoxBond (up h m k l y) h κ ν z →
        Mpow h m k (fun _ ↦ True) logM (moveC U X) l ν z =
          moveC (chartLevels G h m k U l) A' ν z ∧ ‖A' ν z‖ ≤ ε₁ := by
  obtain ⟨ε₀, hε₀, hchart⟩ :=
    retained_regional_chart_box G hG h hh
  obtain ⟨c, K, hc, hK, hdata⟩ := order_data_active G hG (NeZero.pos N) h hh
  refine ⟨min (min ε₀ c) (min (ε₁ / 2) (ε₁ / (K + 1))), by positivity,
    fun {m k l} hl hn U hU X κ y hP hX ↦ ?_⟩
  set ε : ℝ := min (min ε₀ c) (min (ε₁ / 2) (ε₁ / (K + 1)))
  have hε : 0 ≤ ε := by positivity
  have hε0 : ε ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hεc : ε ≤ c := (min_le_left _ _).trans (min_le_right _ _)
  have hε2 : ε ≤ ε₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hεK : ε ≤ ε₁ / (K + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hL : (1 : ℝ) ≤ ((2 * h + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * h + 1)
  have hn' : ∀ i < l + 1, 4 * h + 4 ≤ nn h m k i := fun i hi ↦ hn i (by omega)
  set base := baseOf h m k (RetainedUnit.cOf h m k y) (l + 1) with hbase
  obtain ⟨hAgree, hRel, hBox⟩ := hchart m k (l + 1) κ κ hl hn' (RetainedUnit.cOf h m k y) U ε hU
    hε hε0 fun ν ρ x _ ↦ hP ν ρ x
  have hup (i : ℕ) (hi : i < l + 1) {x : Fin 4 → ℤ} (hx : Lat (Lz h) (i + 1) x) :
      up h m k i (img h (base (i + 1)) (i + 1) x) = img h (base i) i x :=
    up_img h m k base i (by omega) (base_up h m k _ (l + 1) i hi (by omega)) x hx
  obtain ⟨A', hA', -, -⟩ := hdata (l + 1) κ (nn h m k) hn' base (chartLevels G h m k U)
    (fun i ↦ Mpow h m k (fun _ ↦ True) logM (moveC U X) i)
    (SFBounds.BchainV h m k (chartLevels G h m k U) X)
    (SFBounds.gchainV h m k (chartLevels G h m k U) X) ε ε
    (chartLevels_real hG h m k U hU)
    (fun i hi ρ x hx r₀ r₁ ↦ ⟨hRel i hi ρ x hx r₀ r₁,
      mpow_level h m k _ _ (l + 1) i hi (by omega) ρ x hx,
      congrArg (fun z ↦ relLog _ _ z ρ h) (hup i hi hx)⟩)
    (fun i hi x hx _ ↦ congrArg (fun z ↦ SFBounds.gchainV h m k _ X i z * siteFactor _ _ z h)
      (hup i hi hx))
    (fun _ ↦ rfl)
    (fun ρ x _ r₀ r₁ ↦ ⟨rfl, hX ρ x r₀ (by simpa using r₁)⟩)
    (fun ν ρ x _ ↦ hP ν ρ x) hε hε hεc hεc
  have hy : up h m k l y = img h (base l) l 0 := by
    rw [RetainedUnit.img_zero', hbase, ← base_up h m k _ (l + 1) l (by omega) hl,
      RetainedUnit.baseOf_top]
  have h0 : Lat (Lz h) (l + 1) 0 := fun σ ↦ dvd_zero _
  have hr0 := RetainedUnit.rg_top0 (h := h) (l + 1) κ
  have hr1 := RetainedUnit.rg_top1 (h := h) (l + 1) κ
  have hpow (i : ℕ) : ((((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹) ^ i ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hL))
  have hKε : K * ε ≤ ε₁ :=
    (mul_le_mul_of_nonneg_left hεK hK).trans (by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      linarith)
  have hsite {ν : Fin 4} {z : Site (nn h m k l)} (hz : BoxBond (img h (base l) l 0) h κ ν z) :=
    box_site (hn l le_rfl) _ h0 hr0 hr1 hz
  rw [hy]
  refine ⟨fun ν z hz ↦ ?_, fun μ' ν' z hz ↦ ?_, A' l, fun ν z hz ↦ ?_⟩
  · obtain ⟨x, hx, r0, r1, rfl⟩ := hsite hz
    exact hAgree l l.le_succ ν x hx r0 r1
  · refine (hBox l l.lt_succ_self κ 0 h0 hr0 hr1 μ' ν' z hz).trans ?_
    calc 2 * ε * _ ≤ 2 * (ε₁ / 2) * 1 := by gcongr; exact hpow _
      _ = ε₁ := by ring
  · obtain ⟨x, hx, r0, r1, rfl⟩ := hsite hz
    obtain ⟨h1, h2⟩ := hA' l l.le_succ ν x hx r0 r1
    refine ⟨h1, h2.trans ?_⟩
    exact (mul_le_of_le_one_right (by positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ hL))).trans hKε

end MultiscaleAverages

end CoreLean
