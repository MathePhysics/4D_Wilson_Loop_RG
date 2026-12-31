module

public import CoreLean.WilsonLoop.Core.ActionFamily
public import CoreLean.WilsonLoop.Core.CellChartValue
public import CoreLean.WilsonLoop.Core.FamilyNearBounds
public import CoreLean.WilsonLoop.Core.LinearSizeDiameter
public import CoreLean.WilsonLoop.Proof.CellSmooth

/-!
# The near domains and their scale bounds

Core `lem:cell-smooth`, `eq:cell-smooth`. Both the regular terms and the
action are read on the same box and compared with the same affine field.

## Main definitions

* `CellTaylorAt` bounds the error of the quadratic approximation on each near domain.

## Main statements

* `CubeGrid.plaqCorners_centre_subset_cellBox`: the plaquettes of the centre are read in `Q_*`.
* `exists_cellTaylorAt` gives uniform constants for that approximation.

## Implementation notes

The cube `Q_*` about a cell, the near domains and the near sum (`CubeGrid.cellBox`,
`CubeGrid.cellDomains`, `RegularFamily.nearCellSum`) and the reading of the counterterm in `Q_*`
(`CubeGrid.weightedAction_cellBox_gauge`) are upstream's, in `Proof/CellSmooth.lean`.
-/

@[expose] public section

open Finset Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedSmallField

variable {N n : ℕ} [NeZero n]

namespace CubeGrid

variable {π : CubeGrid n} {b : π.Idx} {D : ℕ}

/-- The plaquettes at the centre of a cell lie in the cube `Q_*` about it. -/
theorem plaqCorners_centre_subset_cellBox {κ ν : Fin 4} (hκν : κ ≠ ν) :
    plaqCorners (π.centre b) κ ν ⊆ π.cellBox b D := fun y hy ↦
  mem_siteBox.2 <| (dinf_le_one_of_mem_plaqCorners hκν hy (mem_plaqCorners_self _ κ ν)).trans
    (by have := π.side_pos; exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity))

end CubeGrid

variable {C : CubeSystem} {j m : ℕ} {hj : j ≤ C.k} {d : ℝ}

/-- The radial bound from `lem:cell-smooth` also applies beyond the cutoff. -/
theorem cell_radius_le (hj : j ≤ C.k) (hd : 0 ≤ d) :
    (4 * (((⌈d⌉₊ + 2) * (C.pi j hj).side : ℕ) : ℝ)) / C.L ^ j ≤
      8 * (d + 2) * C.M := by
  have hl : 0 < (C.L : ℝ) ^ j := pow_pos (by exact_mod_cast C.L_pos) _
  rw [CubeSystem.pi_side]
  push_cast
  rw [show (4 * ((↑⌈d⌉₊ + 2) * (C.M * (C.L : ℝ) ^ j))) / C.L ^ j =
    4 * (↑⌈d⌉₊ + 2) * C.M by field_simp]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith [Nat.ceil_lt_add_one hd]

/-- The product of the near diameter and `h` is uniformly bounded. -/
theorem cell_cutoff_mul_le {L : ℕ} (hL : 49 ≤ L) (hm : 2 ≤ m)
    (hd : d ≤ (↑(L ^ (m - 1) / 8 : ℕ) : ℝ)) :
    (d + 2) * ((L : ℝ) ^ m)⁻¹ ≤ 1 := by
  have hl : 0 < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  rw [← div_eq_mul_inv, div_le_one (by positivity)]
  refine (add_le_add_left hd 2).trans ?_
  have hp : 1 ≤ L ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
  have hq : L ^ (m - 1) * 49 ≤ L ^ m := by
    rw [← Nat.sub_add_cancel (show 1 ≤ m by omega), pow_succ]
    exact Nat.mul_le_mul_left _ hL
  exact_mod_cast (by omega : L ^ (m - 1) / 8 + 2 ≤ L ^ m)

/-- The near box is contained in the quarter-torus box. -/
theorem cellBox_subset_quarter (b : (C.pi j hj).Idx) {r : ℕ}
    (hr : 2 * (4 * ((r + 2) * (C.pi j hj).side) + 1) < C.size) :
    (C.pi j hj).cellBox b r ⊆ siteBox ((C.pi j hj).centre b) (C.size / 4) :=
  siteBox_mono _ (by omega)

/-- In the smallness conditions for `lem:cell-smooth`, the same choice of
`c_D` controls the coefficient ball and the half polydisc on every near domain. -/
theorem cell_chart_small {L M : ℕ} (hL : 49 ≤ L) (hm : 2 ≤ m)
    (hd : d ≤ (↑(L ^ (m - 1) / 8 : ℕ) : ℝ)) (hd₀ : 0 ≤ d)
    {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) (hmt : (M : ℝ) * t ≤ δ / 320000000) :
    8 * (d + 2) * M * (((L : ℝ) ^ m)⁻¹ * t) ≤ δ ∧
    cellFirstSize (8 * (d + 2) * M) ((L : ℝ) ^ m)⁻¹ t / δ ≤ 1 / 2 := by
  have hl : 1 ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  have hx := mul_le_mul_of_nonneg_right (cell_cutoff_mul_le hL hm hd)
    (show 0 ≤ (M : ℝ) * t by positivity)
  have ha : 8 * (d + 2) * M * (((L : ℝ) ^ m)⁻¹ * t) ≤ δ / 40000000 := by
    linarith only [hx, hmt]
  refine ⟨ha.trans (by linarith), ?_⟩
  rw [div_le_iff₀ hδ, cellFirstSize_eq]
  have hb := mul_le_of_le_one_right
    (show 0 ≤ 8 * (d + 2) * M * (((L : ℝ) ^ m)⁻¹ * t) by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ hl (n := m)))
  linarith only [ha, hb]

variable [NeZero N] {G : GaugeGroup N}

/-- Core `lem:cell-smooth`. One bound for regular terms and the action. The
geometric size `d` controls the radius of the chart. The exponential still
uses the actual linear size of the domain. -/
def CellTaylorAt {j : ℕ} (hj : j ≤ C.k) (P : PairSpaceParams N C G) (α₀ α₁ K : ℝ)
    (b : (C.pi j hj).Idx) (cut : ℕ)
    (q : PairOn N ((C.pi j hj).cellBox b cut)) (u : Site C.size → G.carrier)
    (A : Form1 N C.size) (h β : ℝ) : Prop :=
  ∀ {E : RegularFamily N (C.pi j hj) (C.cells j hj)} {E₀ κ : ℝ},
    E.IsRegular G (fun X ↦ pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀) E₀ κ →
    ∀ X ∈ Cubes.domains (C.pi j hj).num,
    ∀ z ∈ (C.cells j hj).pointsIn ((C.pi j hj).unionSites X),
    ∀ d ∈ Set.Icc (0 : ℝ) cut,
      (C.pi j hj).unionSites X ⊆ (C.pi j hj).cellBox b ⌈d⌉₊ →
    ∀ hX : (C.pi j hj).unionSites X ⊆ (C.pi j hj).cellBox b cut,
    ‖E X ((q.gauge fun x ↦ u x).interiorPart.restrict hX) z - E X .trivial z -
      E.cellJet (C.spacing 0) P.setting.hG ((C.pi j hj).centre b)
        (gaugeCurvature (C.spacing 0) ((C.pi j hj).centre b) A) z X‖ ≤
      K * E₀ * (C.M : ℝ) ^ 4 * h ^ (4 + β) * Real.exp (-κ * (C.pi j hj).linSize X) *
        (d + 2) ^ 4

variable [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- Core `lem:cell-smooth`. Continue the gauge on the full box and apply the
simultaneous chart on each smaller box. The smallness threshold is chosen
before the exponent. -/
theorem exists_cellTaylorAt {L : ℕ} (hL : 49 ≤ L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good)
    {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) :
    ∃ c > (0 : ℝ), c ≤ 1 / 4096 ∧ ∃ K ≥ (0 : ℝ),
    ∀ C : CubeSystem, C.L = L →
    ∀ P : PairSpaceParams N C G, P.setting.consts.SameNumbers P₀ →
    ∀ {j : ℕ} (hj : j ≤ C.k) {m : ℕ}, 2 ≤ m →
      32 * (C.M : ℝ) * C.L ^ (j + m) ≤ C.size →
    ∀ t ∈ Set.Ioc (0 : ℝ) 1, (C.M : ℝ) * t ≤ c →
    ∀ β ∈ Set.Ioc 0 P.βd, ∀ (b : (C.pi j hj).Idx)
      (q : PairOn N ((C.pi j hj).cellBox b (C.L ^ (m - 1) / 8)))
      (u : Site C.size → G.carrier) (A : Form1 N C.size) (F : SecondEntryForms N C.size),
      IsSmoothPairRep j P.βd ((C.L : ℝ) ^ m)⁻¹ t β q u A F →
      G.IsSimple → CellTaylorAt hj P α₀ α₁ K b (C.L ^ (m - 1) / 8) q u A ((C.L : ℝ) ^ m)⁻¹ β := by
  have hl : 28 ≤ L := by omega
  obtain ⟨δ, hδ, hmem⟩ := exists_isCellRadius hl hP₀ hα₀ hα₁
  obtain ⟨ε, hε, hcont⟩ := exists_cellGauge_eq hl hP₀ hα₀ hα₁
  refine ⟨min (1 / 4096) (min ε δ / 320000000), by positivity, min_le_left _ _,
    cellTaylorConst δ * 8 ^ 4, mul_nonneg (cellTaylorConst_nonneg hδ.le) (by norm_num), ?_⟩
  rintro C rfl P hP j hj m hm hlen t ht hmt β hβ b q u A F H hsimple E E₀ κ hE X hX z hz
    d hd hbox hsub
  let cut := C.L ^ (m - 1) / 8
  have hh : ((C.L : ℝ) ^ m)⁻¹ ∈ Set.Ioc (0 : ℝ) 1 := by
    have hl' : 1 ≤ (C.L : ℝ) := by exact_mod_cast C.L_pos
    exact ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ hl')⟩
  have hM : 1 ≤ (C.M : ℝ) := by exact_mod_cast Nat.one_le_pow C.eM C.L C.L_pos
  obtain ⟨hmt₁, hmt₂⟩ := le_min_iff.mp hmt
  have hmin := lt_min hε hδ
  have hε' := (min_le_left ε δ)
  have hδ' := (min_le_right ε δ)
  have htε : t ≤ ε := (le_mul_of_one_le_left ht.1.le hM).trans
    (hmt₂.trans (by linarith))
  obtain ⟨hr, hR, hd₀, -, -⟩ := cellGauge_radius hj hL hm hlen le_rfl ht.1.le hmt₁
    (Nat.cast_nonneg cut) le_rfl (R := (cut + 2) * (C.pi j hj).side) (by simp)
  have hs := (cell_chart_small hL hm (le_refl (cut : ℝ)) (Nat.cast_nonneg _)
    hmin ht.1.le hmt₂).1.trans hε'
  have hval : E X (cellReading (C.spacing 0) ((C.pi j hj).centre b) hsub q u A) z =
      E X ((q.gauge fun x ↦ u x).interiorPart.restrict hsub) z :=
    hcont P rfl hP hj hr hR hh ht hβ.1.le hβ.2 htε
      ((mul_le_mul_of_nonneg_right hd₀ (mul_nonneg hh.1.le ht.1.le)).trans hs) H hE X hX hsub z hz
  obtain ⟨hr', hR', hd', he, hs'⟩ := cellGauge_radius hj hL hm hlen le_rfl ht.1.le hmt₁
    hd.1 hd.2 rfl
  have hp := (cell_chart_small hL hm hd.2 hd.1 hmin ht.1.le hmt₂).2
  have hD : 1 ≤ 8 * (d + 2) * C.M := one_le_mul_of_one_le_of_one_le
    (by linarith [hd.1]) hM
  have hsub' : (C.pi j hj).cellBox b ⌈d⌉₊ ⊆ (C.pi j hj).cellBox b cut :=
    siteBox_mono _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.ceil_le.mpr hd.2) _))
  have hp' := (div_le_div_of_nonneg_left
    (cellFirstSize_nonneg (h := ((C.L : ℝ) ^ m)⁻¹) (zero_le_one.trans hD) ht.1.le)
      hmin hδ').trans hp
  have hE₀ : 0 ≤ E₀ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans
    (hE.norm_le X hX z hz _ (PairOn.trivial_mem_pairSpace hα₀.le hα₁.le hα₀.le)))
    (Real.exp_pos _)
  rw [← hval]
  exact (hE.norm_cellReading_sub_jet_le hsimple hl hP₀ hP hα₀ hα₁ hδ (hmem P rfl hP hj)
    hE₀ hX hz H hr' hR' hh ht he hs' hD hd' ⟨hβ.1.le, hβ.2⟩ hp' hsub' hbox).trans_eq (by ring)

end CoreLean.WilsonLoop
