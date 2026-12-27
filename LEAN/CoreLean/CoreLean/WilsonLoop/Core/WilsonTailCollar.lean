module

public import CoreLean.WilsonLoop.Core.BoxTests
public import CoreLean.WilsonLoop.Core.LabelDataOrdersAction
public import CoreLean.WilsonLoop.Core.WilsonTailFree

/-!
# The label and box minimisers on the collar — `lem:wilson-tail`(5)

## Main statements

* `MinimiserConstants.exists_norm_wilsonCollar_sub_le` estimates the fifth bracket.

## Implementation notes

Keep the two outer shells of `X` on the grid `𝗋_n`. The label has layer `n` there before
localisation. Both localisations retain the lower layers at the outer edge of `X`. The
only new bonds of the restriction lie near the *inner* edge of the two shells.

## References

Core, `lem:wilson-tail`(5), `def:label-data`(i),(iii), `def:box-pair`, `lem:reduced-regions`(ii).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks SupportField _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

local notation "W" => CubeGrid.unionSites (C.pi n ℓ.ord_le) X
local notation "I" => Label.componentInterior ℓ X 2
local notation "Z" => W \ I
local notation "width" => C.M * C.R n * C.L ^ n

namespace Label

/-- **The inner edge of the two shells** (Core, `lem:wilson-tail`(5)). Discarded cubes
are two shell widths from the exterior, so even the far corner of a collar plaquette
is more than one width from them. -/
private theorem IsSmallOld.wilsonCollar_margin (hX : ℓ.IsSmallOld P X)
    {p : Site C.size × Fin 4 × Fin 4} (hp : p.2.1 < p.2.2) (hw : ℓ.wilsonCollarWeight X p ≠ 0) :
    ℓ.wilsonCollarWeight X p = 1 ∧ p.1 ∉ ℓ.oldNbhd X (P.oldOrder n) 0 ∧
    ∀ z ∈ plaqCorners p.1 p.2.1 p.2.2, z ∈ Z ∧ ∀ y ∈ I, width < dinf y z := by
  obtain ⟨hW, ho, hi⟩ :=
    hX.mem_sdiff_of_indicator_sub_wilsonInnerWeight_ne_zero (p := p) id hp hw
  refine ⟨by simp [wilsonCollarWeight, hW, hi], ho, fun z hz ↦ ?_⟩
  have hd := distGE_componentInterior (ℓ := ℓ) X 2
  unfold wilsonInnerWeight at hi
  split_ifs at hi with hn
  · exact (one_ne_zero hi).elim
  push Not at hn
  obtain ⟨u, hu, v, hv, huv⟩ := hn
  have hzu : dinf z u ≤ 1 := dinf_le_iff.2 (Cubes.near_iff.1
    (touch_of_corners hp.ne (by simpa [plaqCorners] using hz) (by simpa [plaqCorners] using hu)))
  have far (y) (hy : y ∈ I) : width < dinf y z := by
    have := hd y hy v hv
    have := dinf_triangle y z v
    have := dinf_triangle z u v
    omega
  exact ⟨mem_sdiff.2 ⟨hW hz, fun h ↦ by simpa using far z h⟩, far⟩

/-- **Counting at the lower corner scale** (Core, `lem:wilson-tail`(1),(5)). The loss of at
most one layer between corners costs at most a factor `L⁴`, independent of the cut. -/
theorem sum_spacing_pred_le (j : Site C.size → ℕ) {Y Y' : Finset (Site C.size)} (hY : Y ⊆ Y') :
    ∑ x ∈ Y, (C.spacing 0 / C.spacing (j x - 1)) ^ 4 ≤
      (C.L : ℝ) ^ 4 * ∑ x ∈ Y', (C.spacing 0 / C.spacing (j x)) ^ 4 := by
  rw [mul_sum]
  have hl : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  have hs := C.spacing_pos
  refine le_trans (sum_le_sum_of_subset_of_nonneg hY fun _ _ _ ↦ by positivity)
    (sum_le_sum fun x _ ↦ ?_)
  rw [← mul_pow]
  apply pow_le_pow_left₀ (div_nonneg (hs 0).le (hs _).le)
  have h := C.spacing_monotone (show j x ≤ j x - 1 + 1 by omega)
  rw [Scales.spacing_succ] at h
  rw [← mul_div_assoc, div_le_div_iff₀ (hs _) (hs _)]
  nlinarith [mul_le_mul_of_nonneg_left h (hs 0).le]

end Label

namespace MinimiserConstants

open Label


/-- **The restriction preserves corner layers and separates new bonds** (Core,
`lem:wilson-tail`(5), `lem:distance`(i)). Only the cut at the inner edge matters here.
No margin from the exterior of `X` is required. -/
private theorem collar_distance (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L)
    {z : Site C.size} (hd : ∀ y ∈ I, width < dinf y z) :
    (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le W).toDomSeq.sc z ≤
      (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le Z).toDomSeq.sc z ∧
    ∀ i (hi : i ≤ C.k) (y : Site (C.cellNum i)), ∀ u ∈ W \ (Z),
      dinf u ((C.cells i hi).centre y) ≤ 4 * (C.L ^ 𝔟.eMc * C.L ^ n) + C.L ^ n →
      (C.M : ℝ) * C.R n / 4 ≤ (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le Z).siteDist
        (SmallFieldBlocks.bc (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le Z).toDomSeq z)
        ((C.cells i hi).centre y) := by
  let D := 𝔟.toCubeTestParams.freeSeq n ℓ.ord_le W
  let S := 𝔟.toCubeTestParams.freeSeq n ℓ.ord_le Z
  have hm : 32 * (C.L ^ 𝔟.eMc * C.L ^ n) ≤ width := by
    rw [← mul_assoc]
    refine le_trans ?_ (C.two_mul_pow_mul_pow_le_M_mul_R_mul_pow
      (show 𝔟.eMc + 1 < C.eM from 𝔟.eMc_add_two_le) n n)
    rw [pow_succ', ← mul_assoc 2]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have far (u) (hu : u ∈ W \ (Z)) := hd u (by_contra fun h ↦
    (mem_sdiff.1 hu).2 (mem_sdiff.2 ⟨(mem_sdiff.1 hu).1, h⟩))
  constructor
  · have hz : z ∈ D.Ω (D.toDomSeq.sc z) := (D.toDomSeq.mem_iff _ _).2 le_rfl
    have hn := DomainSeq.le_of_mem_Ω minimalSeq_Ω_succ hz
    refine (S.toDomSeq.mem_iff _ _).1 (S.mem_toDomSeq_Ω.2 ?_)
    rw [minimalSeq_Ω_of_le hn] at hz ⊢
    refine subset_minimalDomain_of_distGE_sdiff (singleton_subset_iff.2 hz) ?_
      (mem_singleton_self _)
    intro u hu v hv
    obtain rfl := mem_singleton.1 hv
    have h := (minimalDepth_le_four_mul (S := C.toScales) (by omega) 𝔟.M₁_le _).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos hn))
    rw [mul_assoc 4] at h
    have := far u hu
    omega
  intro i hi y u hu hy
  have ht : S.Ω (n + 1) = ∅ := minimalSeq_Ω_succ
  have hn : S.toDomSeq.sc z ≤ n :=
    DomainSeq.le_of_mem_Ω ht ((S.toDomSeq.mem_iff _ _).2 le_rfl)
  have hbc := (SmallFieldBlocks.dinf_bc_lt S.toDomSeq z).le.trans
    (Nat.pow_le_pow_right C.L_pos hn)
  have h₁ := dinf_triangle u ((C.cells i hi).centre y) z
  have h₂ := dinf_triangle ((C.cells i hi).centre y) (SmallFieldBlocks.bc S.toDomSeq z) z
  rw [dinf_comm (SmallFieldBlocks.bc S.toDomSeq z) z] at h₂
  have := far u hu
  have := Nat.le_mul_of_pos_left (C.L ^ n) (pow_pos C.L_pos 𝔟.eMc)
  refine le_trans ?_ (S.dinf_div_pow_le_siteDist ht _ _)
  rw [le_div_iff₀ (pow_pos (by exact_mod_cast C.L_pos) _), div_mul_eq_mul_div,
    div_le_iff₀ (by norm_num), mul_comm _ (4 : ℝ), dinf_comm]
  exact_mod_cast (show width ≤
    4 * dinf ((C.cells i hi).centre y) (SmallFieldBlocks.bc S.toDomSeq z) by omega)


variable [CompactSpace G.carrier] {r : ℝ}

/-- **The fifth bracket of the Wilson tail** (Core, `lem:wilson-tail`(5)).
The label datum outside the second shrink on `𝗋_n` is the average of `F` at the top
and its straight continuation at lower layers (`def:label-data`(i),(iii)). The top
datum of the box equals that average off the bonds meeting `Λ_X` (`def:box-pair`).
Both minimisers live on `X`, so every tested plaquette has all four corners there.
The count allows the layer of either localisation on `X` or any lower index. -/
theorem exists_norm_wilsonCollar_sub_le [NeZero N] (hr : G.IsLogRadius r) (hG : G.LieInput)
    {L : ℕ} (K : MinimiserConstants G r L) (Q : LocalisedBackgroundConstants) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧
    ∀ {C : CubeSystem} (𝔟 : BoundaryParams C G) {Kd : BackgroundFieldNumbers},
      K.IsMinimalOrbit hr hG → K.TwoMinimisersComparison hr hG 𝔟.eMc Kd Q →
    ∀ {aStar b : ℝ}, K.IsWilsonTailNumbers Q Kd C 𝔟.eMc 𝔟.M₁ Cs cs aStar b →
    ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx},
      ℓ.IsSmallOld P X →
    ∀ {F : GField G C.size} {V : Data G C.toScales} {V' : GField G (C.cellNum n)},
      (∀ i (hi : i ≤ C.k), ∀ c ∈ (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X)).layerBonds i hi,
        c ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X) →
        c ∉ C.bondsMeeting i hi (ℓ.componentInterior X 2) →
        V i c.1 c.2 = cubeData C hr n ℓ.ord_le (Data.averages hr F n) i c.1 c.2) →
      (∀ c ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P X),
        V' c.1 c.2 = Data.averages hr F n c.1 c.2) →
      ℓ.IsWilsonTailData X hr hG aStar b (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X))
        (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X))
        ((C.pi n ℓ.ord_le).unionSites X) ((C.pi n ℓ.ord_le).unionSites X)
        V (cubeData C hr n ℓ.ord_le V') →
    ∀ {U U' : GField G C.size} {t t' : RetainedGauge.TransportRule},
      IsMinimal hr (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X))
        ((C.pi n ℓ.ord_le).unionSites X) hG K.a₀v V (restrict ((C.pi n ℓ.ord_le).unionSites X) U) →
      IsMinimal hr (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X))
        ((C.pi n ℓ.ord_le).unionSites X) hG K.a₀v (cubeData C hr n ℓ.ord_le V')
        (restrict ((C.pi n ℓ.ord_le).unionSites X) U') →
      (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X)).IsAxialGaugeOn
        ((C.pi n ℓ.ord_le).unionSites X) (TransportRule.ofRetained C.toScales hr hG t) hr V
        (restrict ((C.pi n ℓ.ord_le).unionSites X) U) →
      (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).IsAxialGaugeOn
        ((C.pi n ℓ.ord_le).unionSites X) (TransportRule.ofRetained C.toScales hr hG t') hr
        (cubeData C hr n ℓ.ord_le V') (restrict ((C.pi n ℓ.ord_le).unionSites X) U') →
    ∀ (j : Site C.size → ℕ), (∀ x ∈ (C.pi n ℓ.ord_le).unionSites X,
      j x ≤ (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le
        ((C.pi n ℓ.ord_le).unionSites X)).toDomSeq.sc x) →
    ∀ g : ℝ,
      ‖((g ^ 2)⁻¹ : ℝ) * (plaquetteAction (ℓ.wilsonCollarWeight X) U.toConfig -
        plaquetteAction (ℓ.wilsonCollarWeight X) U'.toConfig)‖ ≤
        A * (g ^ 2)⁻¹ * ℓ.wilsonCount P X j * (aStar + b) ^ 2 *
          Real.exp (-(Q.δ₂ * C.M * C.R n / 8)) := by
  classical
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_abs_action_sub_le_of_restrict hr hG
  obtain ⟨A, hA, hbr⟩ := exists_wilsonBracket_le K Q
  refine ⟨A * (L : ℝ) ^ 4, by positivity, Cs, hCs, cs, hcs, ?_⟩
  intro C 𝔟 Kd hK hcomp a b hnum n ℓ P X hX F V V'
    hlabel hout hdata U U' t t' hU hU' hax hax' j hj g
  obtain rfl := hnum.L_eq
  let W₀ := (C.pi n ℓ.ord_le).unionSites X
  let I₀ := ℓ.componentInterior X 2
  let Z₀ := W₀ \ I₀
  let T := 𝔟.toCubeTestParams
  let D := T.freeSeq n ℓ.ord_le W₀
  let B := ℓ.labelSeqOn 𝔟 W₀
  let S := T.freeSeq n ℓ.ord_le Z₀
  let V₀ := cubeData C hr n ℓ.ord_le V'
  have hZ : Z₀ ⊆ W₀ := sdiff_subset
  have hZI : Disjoint Z₀ I₀ := disjoint_left.2 fun _ h ↦ (mem_sdiff.1 h).2
  have hu : (C.pi n ℓ.ord_le).IsUnion Z₀ :=
    (hX.isUnion_r.sdiff ((C.r n ℓ.ord_le).isUnion_shrinkSites _ 2)).of_dvd
      (C.pi_side_dvd_r ℓ.ord_le)
  have hΩ : Z₀ ⊆ ℓ.toDomainSeq.Ω n := by
    have h : W₀ \ ℓ.Ω n ⊆ I₀ := hX.unionSites_sdiff_Ω_eq_componentInterior_two.subset
    exact fun x hx ↦ by_contra fun ho ↦ disjoint_left.1 hZI hx (h (mem_sdiff.2 ⟨hZ hx, ho⟩))
  have hD (i) : S.Ω i ⊆ D.Ω i := minimalSeq_Ω_mono hZ i
  have hB (i) : S.Ω i ⊆ B.Ω i :=
    subset_inter (minimalSeq_Ω_subset_of_subset hΩ i) (hD i)
  have hcut (u) (hu : u ∈ W₀ \ Z₀) (y) (hy : y ∉ W₀) : C.M * C.R n * C.L ^ n < dinf u y := by
    have hd := distGE_componentInterior (ℓ := ℓ) X 2
    have h : u ∈ I₀ := by_contra fun ho ↦
      (mem_sdiff.1 hu).2 (mem_sdiff.2 ⟨(mem_sdiff.1 hu).1, ho⟩)
    have := hd u h y (mem_compl.2 hy)
    have := C.one_le_M_mul_R_mul_pow n
    omega
  have hnew {i : ℕ} {hi : i ≤ C.k} {c : Fin 4 × Site (C.cellNum i)}
      (hc : c ∈ S.layerBonds i hi) (ho : c ∉ D.layerBonds i hi) :=
    top_of_notMem_layerBonds_of_cut (ℓ := ℓ) (X := X) hZ hcut
      hnum.le_L hnum.eMc_le_eM₂ 𝔟.M₁_le hc ho
  -- On the inherited bonds, both data are read without a further continuation.
  have hcB {i : ℕ} {hi : i ≤ C.k} {c : Fin 4 × Site (C.cellNum i)}
      (hc : c ∈ S.layerBonds i hi) (hcD : c ∈ D.layerBonds i hi) : c ∈ B.layerBonds i hi := by
    have hsub : B.Ω (i + 1) ⊆ D.Ω (i + 1) := DomainSeq.localisedSeq_Ω_subset_minimalSeq _
    obtain ⟨-, hl, hr⟩ := D.mem_layerBonds.1 hcD
    exact B.mem_layerBonds.2 ⟨(S.mem_layerBonds.1 hc).1.imp (@hB i _) (@hB i _),
      fun h ↦ hl (hsub h), fun h ↦ hr (hsub h)⟩
  have hbox : ℓ.treatedBox P X ⊆ I₀ := hX.treatedBox_subset_oldNbhd.trans
    ((oldNbhd_mono (by norm_num : 0 ≤ 8)).trans
      (hX.oldNbhd_subset_shrinkSites_of_add_eq (by norm_num)))
  have ho {i : ℕ} {hi : i ≤ C.k} {c : Fin 4 × Site (C.cellNum i)}
      (hc : c ∈ C.bondsWithin i hi Z₀) : c ∉ C.bondsMeeting i hi I₀ := by
    obtain ⟨hl, hr⟩ := Scales.mem_bondsWithin.1 hc
    exact fun h ↦ (Scales.mem_bondsMeeting.1 h).elim (disjoint_left.1 hZI hl)
      (disjoint_left.1 hZI hr)
  have hcells := hu.of_dvd (C.cells_side_dvd_pi ℓ.ord_le)
  have htop : EqOnBondsIn (n := C.cellNum n) ((C.cells n ℓ.ord_le).pointsIn Z₀)
      V' (Data.averages hr F n) := by
    intro c hc
    have h := Scales.mem_bondsWithin_iff_mem_bondsIn.2 hc
    exact hout c (Scales.mem_outerBonds.2 ⟨Scales.bondsWithin_mono hZ h,
      fun hh ↦ ho h (Scales.bondsMeeting_mono hbox hh)⟩)
  have heq {i : ℕ} {hi : i ≤ C.k} {c : Fin 4 × Site (C.cellNum i)}
      (hc : c ∈ B.layerBonds i hi) (hz : c ∈ C.bondsWithin i hi Z₀) :
      V₀ i c.1 c.2 = V i c.1 c.2 := by
    rw [hlabel i hi c hc (Scales.bondsWithin_mono hZ hz) (ho hz)]
    have hin := B.le_of_mem_layerBonds (DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self n)) hc
    exact Data.eqOnBondsUpTo_iff.1 (htop.eqOnBondsUpTo_cubeData hr hcells) i hi hin c
      (Scales.mem_bondsWithin_iff_mem_bondsIn.1 hz)
  have hMc := hnum.R₂_mul_M₁_le
  have fits (E : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27) : K.Fits E :=
    K.fits_of_le rfl 𝔟.heMc hMc (by norm_num) le_rfl E
  have he := (K.eM₁_le_of_mul_le hMc).trans (𝔟.heMc.trans (Nat.le_add_right _ C.k))
  let Y := T.freeSeqSupport (heM₁ := he) K.R₂_pos hnum.M₁_pos hMc hnum.eMc_le_eM₂
    (CubeGrid.isUnion_unionSites X)
  let YB := Y.ofΩOneSubset (D := B) (DomainSeq.localisedSeq_Ω_subset_minimalSeq 1)
  let R := T.freeSeqSupport (heM₁ := he) K.R₂_pos hnum.M₁_pos hMc hnum.eMc_le_eM₂ hu
  let w := ℓ.wilsonCollarWeight X
  let Pl := univ.filter fun p : Site C.size × Fin 4 × Fin 4 ↦ p.2.1 < p.2.2 ∧ w p ≠ 0
  have hp (p) (h : p ∈ Pl) := hX.wilsonCollar_margin (p := p)
    (mem_filter.1 h).2.1 (mem_filter.1 h).2.2
  have hPl : Pl ⊆ plaquettesIn Z₀ := fun p h ↦ mem_plaquettesIn.2
    ⟨(mem_filter.1 h).2.1, fun z hz ↦ ((hp p h).2.2 z hz).1⟩
  have hd (p) (h : p ∈ Pl) (z) (hz : z ∈ plaqCorners p.1 p.2.1 p.2.2) :=
    collar_distance (ℓ := ℓ) (X := X) 𝔟 hnum.le_L ((hp p h).2.2 z hz).2
  have hle := H hK hcomp hnum.Cs_le hnum.aStar_nonneg hnum.two_mul_le_a₁v
    hnum.two_mul_B₃_mul_le hnum.operationClass hdata.nonneg hnum.le_aCirc hnum.le_radius
    R YB Y (fits S) le_rfl le_rfl (fits B) (fits D) hB hD hZ hZ
    hdata.regular_left hdata.regular_right hU hU' hax hax' (fun i hi c hc hz ↦ ?_)
    hPl (w := w) (w₀ := 1) (fun p h ↦ zero_le_one.trans_eq (hp p h).1.symm)
    (fun p h ↦ (hp p h).1.le) (j := fun x ↦ j x - 1) (fun p h z hz ↦ ?_)
    (d := (C.M : ℝ) * C.R n / 4) (fun p h z hz i hi c hc hZc hne y hy ↦ ?_)
  · have cut := plaquetteAction_ite_of_mem (N := N) (Pl := Pl) (w := w)
      (fun _ h hw ↦ mem_filter.2 ⟨mem_univ _, h, hw⟩)
    rw [cut, cut, mul_one] at hle
    have hsub : Pl.image Prod.fst ⊆ ℓ.componentNbhd X 1 \ ℓ.oldNbhd X (P.oldOrder n) 0 := by
      intro x hx
      obtain ⟨p, h, rfl⟩ := mem_image.1 hx
      exact mem_sdiff.2 ⟨ℓ.unionSites_subset_componentNbhd X (hZ
        (((hp p h).2.2 _ (mem_plaqCorners_self ..)).1)), (hp p h).2.1⟩
    refine (norm_inv_sq_mul_plaquetteAction_sub_le g hle).trans ?_
    refine (hbr (m := C.M) (R := C.R n) hnum.aStar_nonneg hdata.nonneg (by positivity)
      (sum_spacing_pred_le (C := C) j hsub) g).trans_eq ?_
    unfold wilsonCount
    ring
  · by_cases hcD : c ∈ D.layerBonds i hi
    · have hb := hcB hc hcD
      refine ⟨_, _, .datum hb, .datum hcD, ?_⟩
      rw [bondDeviation_congr (heq hb hz) rfl, bondDeviation_self]
      exact zero_le
    -- A newly exposed bond reads both straight continuations on the same top cells.
    obtain ⟨hin, ht, -⟩ := hnew hc hcD
    have hct : c ∈ C.bondsWithin i hi (Z₀ ∩ D.Ω n) := by
      rw [minimalSeq_Ω_of_le le_rfl]
      obtain ⟨hl, hr⟩ := Scales.mem_bondsWithin.1 ht
      obtain ⟨hz₁, hz₂⟩ := Scales.mem_bondsWithin.1 hz
      exact Scales.mem_bondsWithin.2 ⟨mem_inter.2 ⟨hz₁, hl⟩, mem_inter.2 ⟨hz₂, hr⟩⟩
    have hsub : Z₀ ∩ D.Ω n ⊆ B.Ω n := inter_subset_inter hΩ Subset.rfl
    have hBt : B.Ω (n + 1) = ∅ := DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self n)
    have heV : EqOnBondsIn (n := C.cellNum n) ((C.cells n ℓ.ord_le).pointsIn (Z₀ ∩ D.Ω n))
        (V₀ n) (V n) := by
      intro c hc
      have h := Scales.mem_bondsWithin_iff_mem_bondsIn.2 hc
      refine heq ?_ (Scales.bondsWithin_mono inter_subset_left h)
      rw [DomainSeq.mem_layerBonds, hBt]
      exact ⟨Or.inl (Scales.mem_bondsWithin.1 (Scales.bondsWithin_mono hsub h)).1, by simp⟩
    have hcU : (C.cells n ℓ.ord_le).IsUnion (Z₀ ∩ D.Ω n) := by
      rw [minimalSeq_Ω_of_le le_rfl]
      have hg := Nat.add_le_add 𝔟.heMc ℓ.ord_le
      exact hcells.inter ((isUnion_minimalDomain hg).of_dvd
        (Scales.grid_side_dvd _ _ (by omega)))
    have hec := Data.eqOnBondsUpTo_iff.1 (heV.eqOnBondsUpTo_cubeData hr hcU) i hi hin.le c
      (Scales.mem_bondsWithin_iff_mem_bondsIn.1 hct)
    refine ⟨_, _, .straight ℓ.ord_le hin.le ?_, .straight ℓ.ord_le hin.le ?_, ?_⟩
    · rw [hBt, sdiff_empty]
      exact Scales.bondsWithin_mono hsub hct
    · rw [minimalSeq_Ω_succ, sdiff_empty]
      exact Scales.bondsWithin_mono inter_subset_right hct
    · change bondDeviation (cubeData C hr n ℓ.ord_le (V₀ n) i)
        (cubeData C hr n ℓ.ord_le (V n) i) c ≤ _
      rw [bondDeviation_congr hec rfl, bondDeviation_self]
      exact zero_le
  · have hx := hZ (((hp p h).2.2 _ (mem_plaqCorners_self ..)).1)
    exact (Nat.sub_le_iff_le_add.2 ((hj _ hx).trans
      (D.sc_le_plaqMinLayer_add_one (p := p) (mem_filter.1 h).2.1.ne))).trans
        ((D.plaqMinLayer_le_sc hz).trans (hd p h z hz).1)
  · by_cases hcD : c ∈ D.layerBonds i hi
    · obtain ⟨hx, hy'⟩ := Scales.mem_bondsWithin.1 (Scales.bondsWithin_mono hZ hZc)
      have hb := hcB hc hcD
      have bD := Y.containsLayerBlocks (fits D).two_mul_L_le (fits D).two_le_R₂_mul
      have bB := YB.containsLayerBlocks (fits B).two_mul_L_le (fits B).two_le_R₂_mul
      have heD := (bD.averages_eqOnLayers_of_restrict_mem hU'.1.2).layer i hi c hcD hx hy'
      have heB := (bB.averages_eqOnLayers_of_restrict_mem hU.1.2).layer i hi c hb hx hy'
      exact (hne (heD.trans ((heq hb hZc).trans heB.symm))).elim
    obtain ⟨u, hu, huy⟩ := (hnew hc hcD).2.2 y hy
    exact (hd p h z hz).2 i hi y u hu huy

end MinimiserConstants

end CoreLean.WilsonLoop
