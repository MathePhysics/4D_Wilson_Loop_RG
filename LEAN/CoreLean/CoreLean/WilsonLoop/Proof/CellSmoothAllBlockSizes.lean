module

public import CoreLean.WilsonLoop.Core.CellAction
public import CoreLean.WilsonLoop.Core.CellAffine
public import CoreLean.WilsonLoop.Core.CellAffineBounds
public import CoreLean.WilsonLoop.Core.CellAffineCurrent
public import CoreLean.WilsonLoop.Core.CellAssembly
public import CoreLean.WilsonLoop.Core.CellChart
public import CoreLean.WilsonLoop.Core.CellDirections
public import CoreLean.WilsonLoop.Core.CellChartValue
public import CoreLean.WilsonLoop.Core.CellCrossTerms
public import CoreLean.WilsonLoop.Core.CellEnergyPolarisation
public import CoreLean.WilsonLoop.Core.CellGaugeContinuation
public import CoreLean.WilsonLoop.Core.CellNear
public import CoreLean.WilsonLoop.Core.CellOmitted
public import CoreLean.WilsonLoop.Core.CellWard
public import CoreLean.WilsonLoop.Core.CellSumBounds
public import CoreLean.WilsonLoop.Proof.CellEnergyAllBlockSizes
public import CoreLean.WilsonLoop.Proof.CellSmooth
public import CoreLean.WilsonLoop.Proof.FamilyCoefficientBound

/-!
# The near sum of a cell at a smooth pair for every block size — Core `lem:cell-smooth`

Core `lem:cell-smooth` with no threshold on the block size `M_c` of the spaces of pairs.
Upstream's `exists_norm_nearCellSum_le` (`Proof/CellSmooth.lean`) asks `M_c` beyond the threshold
of its `exists_norm_cellEnergy_le`; the statement here holds for every `M_c`, since its proof
uses `exists_norm_cellEnergy_le_all_mc` (`Proof/CellEnergyAllBlockSizes.lean`), and implies
upstream's with the threshold `0`.

## Main definitions

* `HasNearCellComparison` is the comparison of the near sum with the real affine energies and
  the per-domain errors of "The quadratic part".

## Main statements

* `hasNearCellComparison` proves the comparison, from "The linear gauge" to "The quadratic
  part".
* `RegularFamily.IsRegular.interiorPart_gauge_eq_of_restrict` agrees the readings if the restriction
  of the original pair has values in `G^c` and `𝔤^c`.
* `exists_norm_nearCellSum_le_of_comparison` sums the errors and applies `lem:cell-energy`.
* `exists_norm_nearCellSum_le_all_mc` states Core `lem:cell-smooth` for the families of
  `lem:cell-energy`, for every block size `M_c`.

## Implementation notes

The near sum, its cube and its domains (`RegularFamily.nearCellSum`, `CubeGrid.cellBox`,
`CubeGrid.cellDomains`) and the final sums (`norm_sum_cellDomains_le`,
`norm_cellEnergy_le_of_refLength`) are upstream's, in `Proof/CellSmooth.lean`. Lengths are in
units of the fine spacing.

## References

Core `sec:regular-values`, `def:smooth-pair`, `lem:cell-smooth`, `eq:cell-smooth`,
`lem:cell-energy`, `def:regular-terms`.
-/

@[expose] public section

open Finset Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedSmallField

variable {N n : ℕ} [NeZero n]

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- Agreement of the readings in Core `lem:cell-smooth`, "The near domains", if the restriction of
the original pair to the domain has values in `G^c` and `𝔤^c`. This implies upstream's
`RegularFamily.IsRegular.interiorPart_gauge_eq` (the whole pair in `G^c` and `𝔤^c`) and its earlier
form (the restriction in the space of pairs). -/
theorem RegularFamily.IsRegular.interiorPart_gauge_eq_of_restrict {C : CubeSystem} {j : ℕ}
    {hj : j ≤ C.k} {E : RegularFamily N (C.pi j hj) (C.cells j hj)} {P : PairSpaceParams N C G}
    {α₀ α₁ E₀ κ : ℝ}
    (hE : E.IsRegular G (fun X ↦ pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀) E₀ κ)
    {X : Finset (C.pi j hj).Idx} (hX : X ∈ Cubes.domains (C.pi j hj).num)
    {Q : Finset (Site C.size)} (hQ : (C.pi j hj).unionSites X ⊆ Q)
    {q : PairOn N Q} {u : Site C.size → G.carrier}
    (hu : (q.gauge fun x ↦ u x).interiorPart.restrict hQ ∈
      pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀)
    (hq : (q.restrict hQ).MemComplexified G)
    (z : (C.cells j hj).Idx) (hz : z ∈ (C.cells j hj).pointsIn ((C.pi j hj).unionSites X)) :
    E X ((q.gauge fun x ↦ u x).interiorPart.restrict hQ) z = E X (q.restrict hQ) z := by
  have hmem : ∀ r ∈ pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀,
      PairOn.MemComplexified G r := by
    rintro r ⟨_, _, hr, _⟩ b
    exact ⟨hr.U_mem_complexified P.setting.hG b, hr.J_mem b⟩
  have hloc := hE.interiorLocalOn P.setting.hG
    (fun _ _ ↦ pairSpace_interiorSaturated _ _ _ _ _ _) hX hz
  have hqu : ((q.gauge fun x ↦ u x).restrict hQ).MemComplexified G := by
    rw [PairOn.restrict_gauge]
    exact hq.gauge P.setting.hG fun x ↦ G.carrier_le_complexified (u x).2
  have hagree := (PairOn.eqOnInterior_interiorPart
    (q.gauge fun x ↦ (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ))).restrict hQ
  have hqs := pairSpace_interiorSaturated _ _ _ _ _ _ _ hu _ hqu hagree.symm
  have e : ((q.gauge fun x ↦ (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ)).restrict hQ).gauge
      (fun x ↦ ((u x)⁻¹ : G.carrier)) = q.restrict hQ := by
    rw [PairOn.restrict_gauge, PairOn.gauge_gauge,
      show (fun x ↦ (((u x)⁻¹ : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ)) *
          (fun x ↦ (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) = 1 from
        funext fun x ↦ by simp, PairOn.gauge_one]
  rw [← e, hE.gauge_invariant X hX z hz _ hqs _ fun x ↦ ((u x)⁻¹).2]
  exact (hloc _ hu (hmem _ hu) _ hqu hagree.symm).symm

/-- The comparison in Core `lem:cell-smooth`, from "The linear gauge" to "The quadratic
part". The four real curvatures are used for polarising a complex curvature. The error
at the singleton domain can include the local action error. Lengths are in fine units. -/
def HasNearCellComparison {L : ℕ} (P₀ : DerivedConstants G.lieInput_of_compactSpace L)
    (βd Br : ℝ) (mc eM : ℕ) (α₀ α₁ κ K₉ : ℝ) : Prop :=
    ∃ cD : ℝ, 0 < cD ∧ ∀ β' ∈ Set.Ioc 0 βd, ∃ B : ℝ, 0 ≤ B ∧
      ∀ C : CubeSystem, C.L = L → C.eM = eM →
      ∀ (c : DensityConstants C G), c.minimiser.IsMinimalOrbit c.hr c.hG →
      ∀ Pp : PairSpaceParams N C G, Pp.HasNumbers P₀ βd Br mc →
      ∀ {j : ℕ} (hj : j + 1 ≤ C.k) (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj))
        {E₀ : ℝ},
        E.IsRegular G (fun X ↦ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀)
          E₀ κ → c.IsCovariantFamily hj E →
      ∀ {ℓr β : ℝ}, 32 * (C.M : ℝ) * C.L ^ C.k ≤ ℓr → ℓr ≤ C.size →
        c.IsRefCoeff K₉ ℓr hj E E₀ β →
      ∀ (m : ℕ), 2 ≤ m → 32 * (C.M : ℝ) * C.L ^ (j + 1 + m) ≤ ℓr →
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, (C.M : ℝ) * t ≤ cD →
      ∀ (b : (C.pi (j + 1) hj).Idx)
        (q : PairOn N ((C.pi (j + 1) hj).cellBox b (C.L ^ (m - 1) / 8)))
        (u : Site C.size → G.carrier) (A : Form1 N C.size) (F : SecondEntryForms N C.size),
        IsSmoothPairRep (j + 1) βd ((C.L : ℝ) ^ m)⁻¹ t β' q u A F →
        ∃ x₀ ∈ (C.pi (j + 1) hj).sites b,
        ∃ (W : Fin 4 → Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ) (f : ℝ),
          (∀ i μ ν, W i μ ν ∈ G.lie) ∧ (∀ i μ ν, W i ν μ = -W i μ ν) ∧
          (∀ i μ ν, ‖W i μ ν‖ ≤ f) ∧ C.spacing (j + 1) ^ 2 * f ≤ B * ((C.L : ℝ) ^ m)⁻¹ ^ 2 ∧
        ∃ R : (C.cells (j + 1) hj).Idx → Finset (C.pi (j + 1) hj).Idx → ℂ,
          (∀ z ∈ (C.cells (j + 1) hj).pointsIn ((C.pi (j + 1) hj).sites b),
            ∀ X ∈ Cubes.domains (C.pi (j + 1) hj).num, b ∈ X →
              ‖R z X‖ ≤ B * E₀ * (C.M : ℝ) ^ 4 * ((C.L : ℝ) ^ m)⁻¹ ^ (4 + β') *
                Real.exp (-κ * (C.pi (j + 1) hj).linSize X) *
                  ((C.pi (j + 1) hj).linSize X + 2) ^ 4) ∧
          ‖E.nearCellSum β b (C.L ^ (m - 1) / 8) q u‖ ≤
            ‖∑ z ∈ (C.cells (j + 1) hj).pointsIn ((C.pi (j + 1) hj).sites b),
              ∑ X ∈ Cubes.domains (C.pi (j + 1) hj).num with b ∈ X, R z X‖ +
            ∑ i, ‖E.cellEnergy (C.spacing 0) c.hG β
              (siteBox ((C.pi (j + 1) hj).centre b) (C.size / 4))
              ((C.pi (j + 1) hj).sites b) x₀ (W i)‖

/-- Core `lem:cell-smooth`, "The linear gauge" through "The quadratic part".
Compare the near sum with real affine energies and errors indexed by point and domain. -/
theorem hasNearCellComparison (hsimple : G.IsSimple) {L : ℕ}
    (hL : 49 ≤ L) {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good) {βd : ℝ}
    (hβd : βd ≤ P₀.βb) (Br : ℝ) (mc eM : ℕ) {α₀ α₁ κ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hκ : polarisationKappa ≤ κ) (K₉ : ℝ) :
    HasNearCellComparison P₀ βd Br mc eM α₀ α₁ κ K₉ := by
  have hl : 28 ≤ L := by omega
  obtain ⟨Cβ, hCβ, hcoeff⟩ :=
    DensityConstants.exists_norm_familyCoeff_le hl hP₀ eM hα₀ hα₁
  let D := Cβ + |K₉|
  have hD : 0 ≤ D := by unfold D; positivity
  -- A common space for the family and the action.
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  let α := min α₀ (1 / 2 / Real.sqrt N)
  have hα : 0 < α := lt_min hα₀ (by positivity)
  have hα' : Real.sqrt N * α ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hN.le).trans_eq (mul_div_cancel₀ _ hN.ne')
  obtain ⟨δ, hδ, hmem⟩ := exists_isCellRadius hl hP₀ hα hα₁
  obtain ⟨cD, hcD, hcD', K, hK, hTaylor⟩ := exists_cellTaylorAt hL hP₀ hα hα₁
  let B := K + cellOmittedConst L δ + K * D * 24
  refine ⟨cD, hcD, fun β' hβ' ↦ ⟨max B 65664, by positivity, ?_⟩⟩
  rintro C rfl e c hc P hP j hj E E₀ hE _ ℓr β hr hrT hβ m hm hmR t ht hmt b q u A F H
  have hE₀ := hE.nonneg fun _ ↦ ⟨_, PairOn.trivial_mem_pairSpace hα₀.le hα₁.le hα₀.le⟩
  have hβd' : P.βd ≤ P₀.βb := hP.βd_eq.le.trans hβd
  have hcβ : |β| ≤ D * E₀ := hβ.abs_le (le_trans (by positivity) hr) hE₀
    (hcoeff C rfl e c hc P hP.sameNumbers hβd' hj E (le_polarisationKappa.trans hκ) hE)
  have hE' := hE.mono fun X ↦ pairSpace_mono (min_le_left α₀ (1 / 2 / Real.sqrt N)) le_rfl
    (min_le_left α₀ (1 / 2 / Real.sqrt N))
  rw [← hP.βd_eq] at hβ' H
  have hT : CellTaylorAt hj P α α₁ K b (C.L ^ (m - 1) / 8) q u A ((C.L : ℝ) ^ m)⁻¹ β' :=
    hTaylor C rfl P hP.sameNumbers hj hm (hmR.trans hrT) t ht hmt β' hβ' b q u A F H hsimple
  let π := C.pi (j + 1) hj
  let cut := C.L ^ (m - 1) / 8
  have hh : ((C.L : ℝ) ^ m)⁻¹ ∈ Set.Ioc (0 : ℝ) 1 := by
    have hl' : 1 ≤ (C.L : ℝ) := by exact_mod_cast C.L_pos
    exact ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ hl')⟩
  obtain ⟨hr', hR, -, he, hs⟩ := cellGauge_radius hj hL hm hmR hrT ht.1.le (hmt.trans hcD')
    (Nat.cast_nonneg cut) le_rfl (R := (cut + 2) * π.side) (by simp [π])
  have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have hF := (cellAffine_mem P.setting.hG hr' (fun a ha ↦
    H.cellGaugeForm_mem P.setting.hG hr' hh.1.le ht.1.le he hs ha) (C.spacing 0)).2.2
  obtain ⟨R, -, hR', hsum⟩ := hT.exists_cellResidual hE' hsimple hl hP₀ hP.sameNumbers hα hα₁
    hα' hδ (hmem P rfl hP.sameNumbers hj) hE₀ hK hD hcβ (by omega) (by omega) ht
    (hβ'.2.trans P.βd_lt_one.le) (cellBox_subset_quarter b hR) hF
    (H.norm_cellCurvature_le hr' hR hh ht' he hs)
  obtain ⟨W, f, hw, ha, hf, hscale, hpol⟩ := H.exists_real_cellCurvatures hr' hR hh ht' he hs
    hE hP₀ hP.sameNumbers hl hα₀ hα₁ β (siteBox (π.centre b) (C.size / 4)) (π.sites b)
  refine ⟨π.centre b, CubeGrid.centre_mem_sites b, W, f, hw, ha, hf, ?_, R, ?_, ?_⟩
  · exact hscale.trans ((mul_le_of_le_one_right (by positivity) ht.2).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))
  · intro z hz X hx hb
    refine (hR' z hz X hx hb).trans ?_
    gcongr
    exact le_max_left _ _
  · rw [← hsum]
    refine (norm_le_norm_sub_add _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, norm_inv, show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans hpol

/-- Sum the errors of Core `lem:cell-smooth` over the domains and the points, and apply
`lem:cell-energy` to the four real curvatures. -/
theorem exists_norm_nearCellSum_le_of_comparison (hsimple : G.IsSimple) {L : ℕ}
    (hL : 49 ≤ L) {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good) {βd : ℝ}
    (hβd : βd ≤ P₀.βb) (Br : ℝ) (mc eM : ℕ) {α₀ α₁ κ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hκ : polarisationKappa ≤ κ) (K₉ : ℝ)
    (comparison : HasNearCellComparison P₀ βd Br mc eM α₀ α₁ κ K₉) :
    ∃ cD : ℝ, 0 < cD ∧ ∀ β' ∈ Set.Ioc 0 βd, ∃ CD : ℝ,
      ∀ C : CubeSystem, C.L = L → C.eM = eM →
      ∀ (c : DensityConstants C G), c.minimiser.IsMinimalOrbit c.hr c.hG →
      ∀ Pp : PairSpaceParams N C G, Pp.HasNumbers P₀ βd Br mc →
      ∀ {j : ℕ} (hj : j + 1 ≤ C.k) (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj))
        {E₀ : ℝ},
        E.IsRegular G (fun X ↦ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀)
          E₀ κ → c.IsCovariantFamily hj E →
      ∀ {ℓr β : ℝ}, 32 * (C.M : ℝ) * C.L ^ C.k ≤ ℓr → ℓr ≤ C.size →
        c.IsRefCoeff K₉ ℓr hj E E₀ β →
      ∀ (m : ℕ), 2 ≤ m → 32 * (C.M : ℝ) * C.L ^ (j + 1 + m) ≤ ℓr →
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, (C.M : ℝ) * t ≤ cD →
      ∀ (b : (C.pi (j + 1) hj).Idx)
        (q : PairOn N ((C.pi (j + 1) hj).cellBox b (C.L ^ (m - 1) / 8)))
        (u : Site C.size → G.carrier) (A : Form1 N C.size) (F : SecondEntryForms N C.size),
        IsSmoothPairRep (j + 1) βd ((C.L : ℝ) ^ m)⁻¹ t β' q u A F →
        (∀ X ∈ Cubes.domains (C.pi (j + 1) hj).num,
          ∀ hX : (C.pi (j + 1) hj).unionSites X ⊆
              (C.pi (j + 1) hj).cellBox b (C.L ^ (m - 1) / 8),
            (q.gauge fun x ↦ u x).interiorPart.restrict hX ∈
              pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀ ∧
            (q.restrict hX ∈ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀ →
              ∀ z ∈ (C.cells (j + 1) hj).pointsIn ((C.pi (j + 1) hj).unionSites X),
                E X ((q.gauge fun x ↦ u x).interiorPart.restrict hX) z = E X (q.restrict hX) z)) ∧
        ‖E.nearCellSum β b (C.L ^ (m - 1) / 8) q u‖ ≤
          CD * E₀ * (C.M : ℝ) ^ 8 * ((C.L : ℝ) ^ m)⁻¹ ^ (4 + β') := by
  obtain ⟨d, hd, hmem⟩ := exists_mem_pairSpace_of_isSmoothPairRep
    (le_trans (by norm_num) hL) hP₀ hα₀ hα₁
  obtain ⟨Ce, δ, hδ, henergy⟩ :=
    exists_norm_cellEnergy_le_all_mc hsimple hL hP₀ hβd Br mc eM hα₀ hα₁ hκ K₉
  obtain ⟨d', hd', hcmp⟩ := comparison
  refine ⟨min d d', lt_min hd hd', fun β' hβ' ↦ ?_⟩
  obtain ⟨B, hB, hcmp⟩ := hcmp β' hβ'
  set K := |Ce| * (polyExpSup 17 δ + polyExpSup 11 δ) * B ^ 2
  refine ⟨16 * B * PolymerGrid.D7 + 4 * K, ?_⟩
  intro C e e' c hc P hP j hj E E₀ hE hcov ℓr β hr hrT hβ m hm hmR t ht hmt b q u A F H
  have hM : 1 ≤ (C.M : ℝ) := by exact_mod_cast Nat.one_le_pow C.eM C.L C.L_pos
  have hL₁ : 1 ≤ (C.L : ℝ) := by exact_mod_cast C.L_pos
  have hpos : 0 < ((C.L : ℝ) ^ m)⁻¹ := by positivity
  constructor
  · have hsmall := (le_mul_of_one_le_left ht.1.le hM).trans (le_min_iff.1 hmt).1
    have hq := hmem P e hP.sameNumbers hj
      ⟨hpos.le, inv_le_one_of_one_le₀ (one_le_pow₀ hL₁)⟩ ht.1.le hsmall
      (show IsSmoothPairRep _ P.βd _ _ _ q u A F by rw [hP.βd_eq]; exact H)
    intro X hX hQ
    have hrq := PairOn.restrict_mem_pairSpace hq hQ hj
    refine ⟨hrq, fun hq' ↦ hE.interiorPart_gauge_eq_of_restrict hX hQ hrq ?_⟩
    obtain ⟨_, _, hr, _⟩ := hq'
    exact fun b ↦ ⟨hr.U_mem_complexified P.setting.hG b, hr.J_mem b⟩
  obtain ⟨x₀, hx, W, f, hw, ha, hf, hscale, R, hR, hsum⟩ :=
    hcmp C e e' c hc P hP hj E hE hcov hr hrT hβ m hm hmR t ht (le_min_iff.1 hmt).2 b q u A F H
  have hE₀ : 0 ≤ E₀ := by
    let a := (C.pi (j + 1) hj).cubeOf ((C.cells (j + 1) hj).centre 0)
    have hv := hE.norm_le {a} (Cubes.mem_domains.2 (Cubes.isConn_singleton _)) 0
      (by rw [CubeGrid.mem_pointsIn, CubeGrid.mem_unionSites]; exact mem_singleton_self _)
      _ (PairOn.trivial_mem_pairSpace hα₀.le hα₁.le hα₀.le)
    exact (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 ((norm_nonneg _).trans hv)
  have h₄ : kappaC + 4 ≤ κ := by
    apply le_trans _ hκ
    unfold polarisationKappa kappaC
    linarith
  have herr := norm_sum_cellDomains_le h₄
    (show 0 ≤ B * E₀ * (C.M : ℝ) ^ 4 * ((C.L : ℝ) ^ m)⁻¹ ^ (4 + β') by positivity)
    b (s := (Cubes.domains (C.pi (j + 1) hj).num).filter (b ∈ ·))
    (by simp [Cubes.mem_domains]) R (fun z hz X hX ↦
      hR z hz X (mem_filter.1 hX).1 (mem_filter.1 hX).2)
  have hβ₁ := hβ'.2.trans (hP.βd_eq ▸ P.βd_lt_one.le)
  have hreal (i : Fin 4) := henergy C e e' c hc P hP hj E hE hcov hr hrT hβ b x₀ hx
    (hw i) (ha i) (hf i)
  have hK : 0 ≤ K := by
    have := zero_le_one.trans (one_le_polyExpSup 17 hδ)
    have := zero_le_one.trans (one_le_polyExpSup 11 hδ)
    unfold K
    positivity
  refine hsum.trans ((add_le_add herr (sum_le_sum fun i _ ↦
    norm_cellEnergy_le_of_refLength hj hmR hrT hδ hβ₁ hE₀
      ((norm_nonneg _).trans (hf 0 0 0)) hscale (hreal i))).trans ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  set r := ((C.L : ℝ) ^ m)⁻¹ ^ (4 + β')
  have hkr : 0 ≤ 4 * (K * E₀ * r) := by unfold r; positivity
  exact le_trans (add_le_add le_rfl (le_mul_of_one_le_right hkr (one_le_pow₀ hM (n := 8))))
    (le_of_eq (by unfold K; ring))

/-- **Core `lem:cell-smooth`**, for every block size `M_c` of the spaces of pairs. At scale
`j + 1`, put `h = L⁻ᵐ` and `D_* = ⌊L^(m-1)/8⌋`.
The gauged pair lies in the space on every domain in `Q_*` and gives the original value
whenever the original restriction also lies in the space. With the coefficient of this
family the near sum is at most `C'_D(β') E₀ M⁸ h^(4+β')` in norm. The construction-wide
lower bound on the reference length is the standing assumption of `sec:regular-values`.
The extra bound at scale `j + 1 + m` does not require this scale to be at most `k`.

`hasNearCellComparison` handles the linear gauge, Taylor expansion and comparison
with the affine energies. The proof here applies `exists_norm_nearCellSum_le_of_comparison`
for membership, equality of readings, the two sums and the use of `lem:cell-energy`
(`exists_norm_cellEnergy_le_all_mc`, which has no threshold on `M_c`). -/
theorem exists_norm_nearCellSum_le_all_mc (hsimple : G.IsSimple) {L : ℕ}
    (hL : 49 ≤ L) {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good) {βd : ℝ}
    (hβd : βd ≤ P₀.βb) (Br : ℝ) (mc eM : ℕ) {α₀ α₁ κ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hκ : polarisationKappa ≤ κ) (K₉ : ℝ) :
    ∃ cD : ℝ, 0 < cD ∧ ∀ β' ∈ Set.Ioc 0 βd, ∃ CD : ℝ,
      ∀ C : CubeSystem, C.L = L → C.eM = eM →
      ∀ (c : DensityConstants C G), c.minimiser.IsMinimalOrbit c.hr c.hG →
      ∀ Pp : PairSpaceParams N C G, Pp.HasNumbers P₀ βd Br mc →
      ∀ {j : ℕ} (hj : j + 1 ≤ C.k) (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj))
        {E₀ : ℝ},
        E.IsRegular G (fun X ↦ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀)
          E₀ κ → c.IsCovariantFamily hj E →
      ∀ {ℓr β : ℝ}, 32 * (C.M : ℝ) * C.L ^ C.k ≤ ℓr → ℓr ≤ C.size →
        c.IsRefCoeff K₉ ℓr hj E E₀ β →
      ∀ (m : ℕ), 2 ≤ m → 32 * (C.M : ℝ) * C.L ^ (j + 1 + m) ≤ ℓr →
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, (C.M : ℝ) * t ≤ cD →
      ∀ (b : (C.pi (j + 1) hj).Idx)
        (q : PairOn N ((C.pi (j + 1) hj).cellBox b (C.L ^ (m - 1) / 8)))
        (u : Site C.size → G.carrier) (A : Form1 N C.size) (F : SecondEntryForms N C.size),
        IsSmoothPairRep (j + 1) βd ((C.L : ℝ) ^ m)⁻¹ t β' q u A F →
        (∀ X ∈ Cubes.domains (C.pi (j + 1) hj).num,
          ∀ hX : (C.pi (j + 1) hj).unionSites X ⊆
              (C.pi (j + 1) hj).cellBox b (C.L ^ (m - 1) / 8),
            (q.gauge fun x ↦ u x).interiorPart.restrict hX ∈
              pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀ ∧
            (q.restrict hX ∈ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀ →
              ∀ z ∈ (C.cells (j + 1) hj).pointsIn ((C.pi (j + 1) hj).unionSites X),
                E X ((q.gauge fun x ↦ u x).interiorPart.restrict hX) z = E X (q.restrict hX) z)) ∧
        ‖E.nearCellSum β b (C.L ^ (m - 1) / 8) q u‖ ≤
          CD * E₀ * (C.M : ℝ) ^ 8 * ((C.L : ℝ) ^ m)⁻¹ ^ (4 + β') := by
  have comparison := hasNearCellComparison hsimple hL hP₀ hβd Br mc eM hα₀ hα₁ hκ K₉
  exact exists_norm_nearCellSum_le_of_comparison hsimple hL hP₀ hβd Br mc eM hα₀ hα₁ hκ K₉
    comparison

end CoreLean.WilsonLoop
