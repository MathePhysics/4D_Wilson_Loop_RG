module

public import CoreLean.WilsonLoop.Core.BodyCentres
public import CoreLean.WilsonLoop.Core.ChainCollars
public import CoreLean.WilsonLoop.Core.FreeDataRegion
public import CoreLean.WilsonLoop.Core.WilsonTailBox

/-!
# The full and free minimisers in the Wilson tail — `lem:wilson-tail`(2)

## Main statements

* `Label.IsSmallOld.sum_le_mul_wilsonCount` counts the inner plaquettes, including those in
  the old region, in terms of the sites outside it.
* `MinimiserConstants.exists_norm_wilsonTop_sub_le` handles common top data on a restriction.
* `MinimiserConstants.exists_norm_wilsonFree_sub_le` estimates the second bracket.

## Implementation notes

We may keep the whole common support `X` in (2). Its free sequence refines the new sequence
localised to the enlarged body. On the lower bonds of the free sequence the free data are
exactly the straight references for the full configuration. Only those lower bonds can contribute
to the distance estimate. We give the argument also for a region inside two top domains.

## References

Core, `lem:wilson-tail` (The restriction and (2)), `def:wilson-part`, `def:treated-components`,
`lem:two-minimisers-near`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks SupportField _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

namespace Label

local notation "W" => CubeGrid.unionSites (C.pi n ℓ.ord_le) X

/-- **The count in (2)** (Core, `lem:wilson-tail`, `def:treated-components`(i)).
The short box misses a site. A chain to that site gives an entire cube of `𝗋_n` outside
`X` in its enlargement, hence counted in `𝒩_𝖻`. At most `100⁴` such cubes cover `X`. -/
theorem IsSmallOld.sum_le_mul_wilsonCount (hX : ℓ.IsSmallOld P X)
    {Y : Finset (Site C.size)} (hY : Y ⊆ ℓ.componentNbhd X 1)
    {j : Site C.size → ℕ} (hj : ∀ x, j x ≤ n) :
    (∑ _x ∈ Y, (C.spacing 0 / C.spacing n) ^ 4) ≤ (100 ^ 4 + 1) * ℓ.wilsonCount P X j := by
  let g := C.r n ℓ.ord_le
  let E := ℓ.componentNbhd X 1 \ ℓ.oldNbhd X (P.oldOrder n) 0
  obtain ⟨x, hx⟩ := CubeGrid.unionSites_nonempty.2
    (nonempty_of_mem_largeComponents hX.mem_largeComponents)
  obtain ⟨w, hw⟩ := hX.inShortBox.exists_forall_ne 0
  let y : Site C.size := fun _ ↦ w
  have hy : y ∉ W := fun h ↦ hw y h rfl
  rw [← hX.isUnion_r.unionSites_inner, CubeGrid.mem_unionSites] at hx hy
  obtain ⟨q, hq, ho, -⟩ :=
    (g.near_cubeOf_of_dinf_le (x := x) (y := y) le_rfl).exists_mem_enlarge_notMem hx hy
  have hW : ℓ.oldNbhd X (P.oldOrder n) 0 ⊆ W := by
    have h₁ := hX.isActive.oldOrder_lt_baseOrder
    have h₂ := hX.isActive.baseOrder_add_one_lt
    exact fun _ h ↦ hX.treatedBox_subset_unionSites (oldNbhd_mono (by norm_num : 0 ≤ 4)
      (hX.oldNbhd_subset_oldNbhd le_rfl h₁ (by omega) (by norm_num) h))
  have hE : g.unionSites {q} ⊆ E := by
    intro z hz
    have hzq := mem_singleton.1 (CubeGrid.mem_unionSites.1 hz)
    refine mem_sdiff.2 ⟨?_, fun h ↦ ?_⟩
    · rw [componentNbhd, ← hX.isUnion_r.unionSites_inner, CubeGrid.enlargeSites_unionSites,
        CubeGrid.mem_unionSites, hzq]
      exact hq
    · have hz' := hW h
      rw [← hX.isUnion_r.unionSites_inner, CubeGrid.mem_unionSites, hzq] at hz'
      exact ho hz'
  obtain ⟨_, c, hc⟩ := hX.inCube
  have hcard : #Y ≤ (100 ^ 4 + 1) * #E := by
    have he := card_le_card hE
    rw [CubeGrid.card_unionSites, card_singleton, one_mul] at he
    have hsub : Y ⊆ W ∪ E := fun z hz ↦ mem_union.2 (or_iff_not_imp_left.2 fun ho ↦
      mem_sdiff.2 ⟨hY hz, fun h ↦ ho (hW h)⟩)
    rw [add_mul, one_mul]
    refine (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right ((card_le_card hc).trans ?_) _))
    rw [CubeGrid.card_unionSites]
    exact Nat.mul_le_mul (by simpa using Cubes.card_box_le c fun _ ↦ 100) he
  have hs := C.spacing_pos
  calc
    _ ≤ (100 ^ 4 + 1) * ∑ _x ∈ E, (C.spacing 0 / C.spacing n) ^ 4 := by
      rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum fun x _ ↦ pow_le_pow_left₀
      (div_nonneg (hs _).le (hs _).le)
      (div_le_div_of_nonneg_left (hs _).le (hs _) (C.spacing_monotone (hj x))) _) (by positivity)

omit [CompactSpace G.carrier] in
/-- **The full configuration has layer `n` on `X`** (Core, `lem:wilson-tail`(2)).
The localisation to the enlarged body retains that layer throughout `X`. -/
theorem AreSmallOld.unionSites_subset_newSeqOn_Ω (h𝒳 : ℓ.AreSmallOld P 𝒳) (hX : X ∈ 𝒳)
    (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L) :
    W ⊆ (h𝒳.newSeqOn 𝔟 hL (ℓ.bodyDomain X 2)).Ω n := by
  rw [AreSmallOld.newSeqOn, DomainSeq.localisedSeq_Ω_of_le le_rfl]
  exact subset_inter (h𝒳.unionSites_subset_chainNewSeq_Ω hL hX) fun x hx ↦
    CubeSystem.mem_minimalDomain_of_enlargeSites_subset (by omega) 𝔟.M₁_le 𝔟.eMc_add_two_le
      (enlargeSites_bodyDomain (k := 1) (l := 1)).subset
      (unionSites_subset_bodyDomain hx) (by simp) le_rfl

end Label

namespace MinimiserConstants

open Label

local notation "width" => C.M * C.R n * C.L ^ n

omit [CompactSpace G.carrier] in
/-- **The half-width margin on a general restriction** (Core, `lem:wilson-tail`(2),(4)).
As in `Label.wilsonRegion_distance`, deduct the depth of the lower layers and one spacing
for the centre. Here the restriction need only be a union on the support grid. -/
private theorem free_distance (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L) {hn : n ≤ C.k}
    {Z : Finset (Site C.size)} {z : Site C.size}
    (hd : ∀ y ∈ Zᶜ, width ≤ 2 * dinf z y) :
    z ∈ Z ∧ (𝔟.toCubeTestParams.freeSeq n hn Z).toDomSeq.sc z = n ∧
    ∀ i (hi : i ≤ C.k), i ≠ n → ∀ c ∈ (𝔟.toCubeTestParams.freeSeq n hn Z).layerBonds i hi,
      ∀ y ∈ bondEnds c, (C.M : ℝ) * C.R n / 4 ≤ (𝔟.toCubeTestParams.freeSeq n hn Z).siteDist
        (SmallFieldBlocks.bc (𝔟.toCubeTestParams.freeSeq n hn Z).toDomSeq z)
        ((C.cells i hi).centre y) := by
  let S := 𝔟.toCubeTestParams.freeSeq n hn Z
  have hm : 32 * (C.L ^ 𝔟.eMc * C.L ^ n) ≤ width := by
    rw [← mul_assoc]
    refine Nat.mul_le_mul_right _ (le_trans ?_ (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _)))
    exact (Nat.mul_le_mul_right _ (show 32 ≤ C.L ^ 2 by nlinarith)).trans
      (by rw [← pow_add, add_comm]; exact Nat.pow_le_pow_right C.L_pos 𝔟.eMc_add_two_le)
  have hl := Nat.le_mul_of_pos_left (C.L ^ n) (pow_pos C.L_pos 𝔟.eMc)
  have ht : S.Ω (n + 1) = ∅ := minimalSeq_Ω_succ
  have hs : S.toDomSeq.sc z = n := by
    refine le_antisymm (DomainSeq.le_of_mem_Ω ht ((S.toDomSeq.mem_iff _ _).2 le_rfl))
      ((S.toDomSeq.mem_iff _ _).1 (S.mem_toDomSeq_Ω.2 ?_))
    rw [minimalSeq_Ω_of_le le_rfl]
    refine mem_minimalDomain_of_distGE (Nat.add_le_add 𝔟.heMc hn) fun y hy v hv ↦ ?_
    obtain rfl := mem_singleton.1 hv
    have h := minimalDepth_le_four_mul (S := C.toScales) (by omega) 𝔟.M₁_le n
    rw [mul_assoc 4] at h
    rw [dinf_comm y]
    have := hd y hy
    omega
  refine ⟨by_contra fun h ↦ ?_, hs, ?_⟩
  · have := hd z (mem_compl.2 h)
    rw [dinf_self] at this
    have := C.one_le_M_mul_R_mul_pow n
    omega
  intro i hi hin c hc y hy
  obtain ⟨v, hv, hvy⟩ := mem_siteNbhd.1
    (centre_mem_siteNbhd_of_mem_layerBonds_minimalSeq (by omega) 𝔟.M₁_le hin hc hy)
  have hbc : dinf z (SmallFieldBlocks.bc S.toDomSeq z) ≤ C.L ^ n := by
    rw [← hs]
    exact (SmallFieldBlocks.dinf_bc_lt _ _).le
  refine le_trans ?_ (S.dinf_div_pow_le_siteDist ht _ _)
  rw [le_div_iff₀ (pow_pos (by exact_mod_cast C.L_pos) _), div_mul_eq_mul_div,
    div_le_iff₀ (by norm_num), mul_comm _ (4 : ℝ)]
  have := hd v hv
  have h₁ := dinf_triangle z (SmallFieldBlocks.bc S.toDomSeq z) v
  have h₂ := dinf_triangle (SmallFieldBlocks.bc S.toDomSeq z) ((C.cells i hi).centre y) v
  rw [mul_assoc 4] at hvy
  exact_mod_cast (show width ≤ 4 * dinf (SmallFieldBlocks.bc S.toDomSeq z)
    ((C.cells i hi).centre y) by omega)

/-- **The full configuration against a minimiser with matching top data** (Core,
`lem:wilson-tail`(2),(4)). On `Z` the second problem is either the free problem or also has
layer `n` throughout. The nonzero weights are one and the corners have a half-width margin. -/
theorem exists_norm_wilsonTop_sub_le [NeZero N] (hr : G.IsLogRadius r) (hG : G.LieInput)
    {L : ℕ} (K : MinimiserConstants G r L) (Q : LocalisedBackgroundConstants) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧
    ∀ {C : CubeSystem} (𝔟 : BoundaryParams C G), C.L = L → ∀ (hL : 28 ≤ C.L),
      K.R₂ * K.M₁ ≤ C.L ^ 𝔟.eMc → 0 < 𝔟.M₁ → 𝔟.eMc ≤ C.eM₂ →
    ∀ {Kd : BackgroundFieldNumbers}, K.IsMinimalOrbit hr hG →
      K.TwoMinimisersComparison hr hG 𝔟.eMc Kd Q → Cs ≤ Q.Cs →
    ∀ {aStar b : ℝ}, 0 ≤ aStar → 2 * aStar ≤ K.a₁v → 2 * K.B₃ * aStar ≤ cs →
      K.IsOperationClass Kd 𝔟.eMc (2 * K.B₃ * aStar) →
      b + 4 * Q.Cs * K.B₃ * aStar ≤ 4 * Q.Cs * K.B₃ * Q.aCirc →
      4 * Q.Cs * K.B₃ * aStar + b ≤ r →
    ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳), X ∈ 𝒳 →
    ∀ {F : GField G C.size} {V : Data G C.toScales} {D : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27}
      {W Z : Finset (Site C.size)} {hg : 𝔟.eMc + n ≤ C.mT + C.k},
      (C.pi n ℓ.ord_le).IsUnion W → (C.grid (𝔟.eMc + n) hg).IsUnion Z →
      D.Ω 1 ⊆ (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le W).Ω 1 → D.Ω (n + 1) = ∅ →
      Z ⊆ ℓ.bodyDomain X 2 → Z ⊆ W → Z ⊆ (h𝒳.newSeqOn 𝔟 hL (ℓ.bodyDomain X 2)).Ω n →
      (Z ⊆ D.Ω n ∨ (D = 𝔟.toCubeTestParams.freeSeq n ℓ.ord_le Z ∧
        V = cubeData C hr n ℓ.ord_le (Data.averages hr F n))) →
      (∀ c ∈ C.bondsWithin n ℓ.ord_le Z, V n c.1 c.2 = Data.averages hr F n c.1 c.2) →
    ∀ {w : Site C.size × Fin 4 × Fin 4 → ℝ},
      (∀ p, p.2.1 < p.2.2 → w p ≠ 0 → p.1 ∈ ℓ.componentNbhd X 1 ∧ w p = 1 ∧
        ∀ z ∈ plaqCorners p.1 p.2.1 p.2.2, ∀ y ∈ Zᶜ, C.M * C.R n * C.L ^ n ≤ 2 * dinf z y) →
      ℓ.IsWilsonData X hr hG aStar b (h𝒳.newSeqOn 𝔟 hL (ℓ.bodyDomain X 2)) D
        (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) W
        (Data.averages hr F) V →
    ∀ {U U' : GField G C.size} {t t' : RetainedGauge.TransportRule},
      IsMinimal hr (h𝒳.newSeqOn 𝔟 hL (ℓ.bodyDomain X 2)) (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳)
        hG K.a₀v (Data.averages hr F) (restrict (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) U) →
      IsMinimal hr D W hG K.a₀v V (restrict W U') →
      (h𝒳.newSeqOn 𝔟 hL (ℓ.bodyDomain X 2)).IsAxialGaugeOn (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳)
        (TransportRule.ofRetained C.toScales hr hG t) hr (Data.averages hr F)
        (restrict (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) U) →
      D.IsAxialGaugeOn W (TransportRule.ofRetained C.toScales hr hG t') hr
        V (restrict W U') →
    ∀ (j : Site C.size → ℕ), (∀ x, j x ≤ n) → ∀ g : ℝ,
      ‖((g ^ 2)⁻¹ : ℝ) * (plaquetteAction w U.toConfig -
        plaquetteAction w U'.toConfig)‖ ≤
        A * (g ^ 2)⁻¹ * ℓ.wilsonCount P X j * (aStar + b) ^ 2 *
          Real.exp (-(Q.δ₂ * C.M * C.R n / 8)) := by
  classical
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_abs_action_sub_le_of_restrict hr hG
  obtain ⟨A, hA, hbr⟩ := exists_norm_wilsonBracket_le K Q
  refine ⟨A * (100 ^ 4 + 1), by positivity, Cs, hCs, cs, hcs, ?_⟩
  intro C 𝔟 hCL hL hMc hM₁ hM₂ Kd hK hcomp hCsQ a b ha ha₁ hac hα hroom hrb
    n ℓ P X 𝒳 h𝒳 hX F V D W Z hg hW hZ hD ht hY hZW htop hcase heq w hw
    hdata U U' t t' hU hU' hax hax' j hj g
  subst L
  rw [inter_eq_left.2 (h𝒳.bodyDomain_subset_chainNewSupport hX (by norm_num : 2 ≤ 3))]
    at hdata hU hax
  let T := 𝔟.toCubeTestParams
  let B := h𝒳.newSeqOn 𝔟 hL (ℓ.bodyDomain X 2)
  let S := T.freeSeq n ℓ.ord_le Z
  have fits (E : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27) : K.Fits E :=
    K.fits_of_le rfl 𝔟.heMc hMc (by norm_num) le_rfl E
  have he := K.eM₁_le_of_mul_le hMc
  have he' := he.trans (𝔟.heMc.trans (Nat.le_add_right _ C.k))
  let Y := (T.freeSeqSupport (heM₁ := he') K.R₂_pos hM₁ hMc hM₂
    (isUnion_bodyDomain (ℓ := ℓ) (X := X) (k := 2))).ofΩOneSubset
      (D := B) (DomainSeq.localisedSeq_Ω_subset_minimalSeq 1)
  let Y' := (T.freeSeqSupport (heM₁ := he') K.R₂_pos hM₁ hMc hM₂ hW).ofΩOneSubset (D := D) hD
  have hn := (h𝒳 X hX).oldOrder_lt
  have hg' : 𝔟.eMc + 1 ≤ C.mT + C.k := by omega
  let R := minimalSeqSupport (heMc := 𝔟.heMc) (hn := ℓ.ord_le)
    (hZ.of_dvd (Scales.grid_side_dvd he' hg (by omega)))
    (fun _ ↦ hZ.of_dvd (Scales.grid_side_dvd hg' hg (by omega))) hM₁ hMc
  have hΩ (i) : S.Ω i ⊆ D.Ω i := hcase.elim (fun h ↦ minimalSeq_Ω_subset_of_subset h i)
    (fun h ↦ by rw [h.1])
  have hBt : B.Ω (n + 1) = ∅ := DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self n)
  let Pl := univ.filter fun p : Site C.size × Fin 4 × Fin 4 ↦ p.2.1 < p.2.2 ∧ w p ≠ 0
  have hp (p) (h : p ∈ Pl) := hw p (mem_filter.1 h).2.1 (mem_filter.1 h).2.2
  have hd (p) (h : p ∈ Pl) (z) (hz : z ∈ plaqCorners p.1 p.2.1 p.2.2) :=
    free_distance 𝔟 hL (hn := ℓ.ord_le) ((hp p h).2.2 z hz)
  have hPl : Pl ⊆ plaquettesIn Z := fun p h ↦
    mem_plaquettesIn.2 ⟨(mem_filter.1 h).2.1, fun z hz ↦ (hd p h z hz).1⟩
  have hle := H hK hcomp hCsQ ha ha₁ hac hα hdata.nonneg hroom hrb R Y Y' (fits S) le_rfl le_rfl
    (fits B) (fits D) (minimalSeq_Ω_subset_of_subset htop) hΩ hY hZW
    hdata.regular_left hdata.regular_right hU hU' hax hax' (fun i hi c hc hz ↦ ?_)
    hPl (w := w) (w₀ := 1) (fun p h ↦ (hp p h).2.1.symm ▸ zero_le_one)
    (fun p h ↦ (hp p h).2.1.le) (j := fun _ ↦ n) (fun p h z hz ↦ (hd p h z hz).2.1.ge)
    (d := (C.M : ℝ) * C.R n / 4) (fun p h z hz i hi c hc hZc hne y hy ↦ ?_)
  · have cut (A : Config N C.size) :
        plaquetteAction (fun p ↦ if p ∈ Pl then w p else 0) A = plaquetteAction w A := by
      unfold plaquetteAction
      refine sum_congr rfl fun x _ ↦ sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ ?_
      by_cases h : μ < ν <;> by_cases hw : w (x, μ, ν) = 0 <;> simp [Pl, h, hw]
    rw [cut, cut, mul_one] at hle
    have hsub : Pl.image Prod.fst ⊆ ℓ.componentNbhd X 1 := by
      intro x hx
      obtain ⟨p, h, rfl⟩ := mem_image.1 hx
      exact (hp p h).1
    refine (hbr ha hdata.nonneg (by positivity)
      ((h𝒳 X hX).sum_le_mul_wilsonCount hsub hj) g hle).trans_eq ?_
    ring
  · have hin := DomainSeq.le_of_mem_layerBonds minimalSeq_Ω_succ hc
    have h₁ : Z ⊆ B.Ω n \ B.Ω (n + 1) := by rw [hBt, sdiff_empty]; exact htop
    have h₂ : D.IsLayerReference hr V hi c (cubeData C hr n ℓ.ord_le (V n) i) := by
      rcases hcase with h | ⟨rfl, rfl⟩
      · apply DomainSeq.IsLayerReference.straight ℓ.ord_le hin
        rw [ht, sdiff_empty]
        exact Scales.bondsWithin_mono h hz
      · rw [cubeData_self]
        exact .datum hc
    refine ⟨_, _, .straight ℓ.ord_le hin (Scales.bondsWithin_mono h₁ hz), h₂, ?_⟩
    have heV : EqOnBondsIn (n := C.cellNum n) ((C.cells n ℓ.ord_le).pointsIn Z)
        (V n) (Data.averages hr F n) := fun c hc ↦
      heq c (Scales.mem_bondsWithin_iff_mem_bondsIn.2 hc)
    have hcells : (C.cells n ℓ.ord_le).IsUnion Z := by
      exact hZ.of_dvd (Scales.grid_side_dvd _ _ (by omega))
    have hec := Data.eqOnBondsUpTo_iff.1 (heV.eqOnBondsUpTo_cubeData hr hcells) i hi hin c
      (Scales.mem_bondsWithin_iff_mem_bondsIn.1 hz)
    rw [bondDeviation_congr hec rfl, cubeData_eq_averages, bondDeviation_self]
    exact zero_le
  · refine (hd p h z hz).2.2 i hi (fun h ↦ ?_) c hc y hy
    subst i
    have key {E : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27} (Y : E.Support K.eM₁ he' K.R₂)
        (hsub : S.Ω n ⊆ E.Ω n) (htop : E.Ω (n + 1) = ∅) (hZ : Z ⊆ Y.sites)
        {A : Data G C.toScales} {B : GField G C.size}
        (hm : IsMinimal hr E Y.sites hG K.a₀v A (restrict Y.sites B)) :
        Data.averages hr B n c.1 c.2 = A n c.1 c.2 := by
      have hco : c ∈ E.layerBonds n hi := by
        rw [DomainSeq.mem_layerBonds, htop]
        exact ⟨((DomainSeq.mem_layerBonds S).1 hc).1.imp (@hsub _) (@hsub _), by simp⟩
      obtain ⟨hx, hy'⟩ := Scales.mem_bondsWithin.1 (Scales.bondsWithin_mono hZ hZc)
      have hb := Y.containsLayerBlocks (fits E).two_mul_L_le (fits E).two_le_R₂_mul
        n hi c hco hx hy'
      rw [Data.averages_apply_congr_of_restrict_eq
        (restrict_extend A.background (restrict Y.sites B)).symm hi hb,
        Data.averages_apply_of_le hr _ hi]
      exact hm.1.2 n hi c hco hx hy'
    exact hne ((key Y' (hΩ n) ht hZW hU').trans ((heq c hZc).trans
      (key Y (minimalSeq_Ω_subset_of_subset htop n) hBt hY hU).symm))

/-- **The second bracket of the Wilson tail** (Core, `lem:wilson-tail`(2)). The new sequence
on the enlarged body and the free sequence on `X` use respectively the averages of `F` and
their straight continuation from the order `n` (`def:wilson-part`). In particular the top data
agree. The constant is chosen before the lattice, the component and the fields. -/
theorem exists_norm_wilsonFree_sub_le [NeZero N] (hr : G.IsLogRadius r) (hG : G.LieInput)
    {L : ℕ} (K : MinimiserConstants G r L) (Q : LocalisedBackgroundConstants) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧
    ∀ {C : CubeSystem} (𝔟 : BoundaryParams C G), C.L = L → ∀ (hL : 28 ≤ C.L),
      K.R₂ * K.M₁ ≤ C.L ^ 𝔟.eMc → 0 < 𝔟.M₁ → 𝔟.eMc ≤ C.eM₂ →
    ∀ {Kd : BackgroundFieldNumbers}, K.IsMinimalOrbit hr hG →
      K.TwoMinimisersComparison hr hG 𝔟.eMc Kd Q → Cs ≤ Q.Cs →
    ∀ {aStar b : ℝ}, 0 ≤ aStar → 2 * aStar ≤ K.a₁v → 2 * K.B₃ * aStar ≤ cs →
      K.IsOperationClass Kd 𝔟.eMc (2 * K.B₃ * aStar) →
      b + 4 * Q.Cs * K.B₃ * aStar ≤ 4 * Q.Cs * K.B₃ * Q.aCirc →
      4 * Q.Cs * K.B₃ * aStar + b ≤ r →
    ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳), X ∈ 𝒳 →
    ∀ {F : GField G C.size},
      ℓ.IsWilsonData X hr hG aStar b (h𝒳.newSeqOn 𝔟 hL (ℓ.bodyDomain X 2))
        (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X))
        (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) ((C.pi n ℓ.ord_le).unionSites X)
        (Data.averages hr F) (cubeData C hr n ℓ.ord_le (Data.averages hr F n)) →
    ∀ {U U' : GField G C.size} {t t' : RetainedGauge.TransportRule},
      IsMinimal hr (h𝒳.newSeqOn 𝔟 hL (ℓ.bodyDomain X 2)) (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳)
        hG K.a₀v (Data.averages hr F) (restrict (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) U) →
      IsMinimal hr (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X))
        ((C.pi n ℓ.ord_le).unionSites X) hG K.a₀v (cubeData C hr n ℓ.ord_le (Data.averages hr F n))
        (restrict ((C.pi n ℓ.ord_le).unionSites X) U') →
      (h𝒳.newSeqOn 𝔟 hL (ℓ.bodyDomain X 2)).IsAxialGaugeOn (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳)
        (TransportRule.ofRetained C.toScales hr hG t) hr (Data.averages hr F)
        (restrict (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) U) →
      (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).IsAxialGaugeOn
        ((C.pi n ℓ.ord_le).unionSites X) (TransportRule.ofRetained C.toScales hr hG t') hr
        (cubeData C hr n ℓ.ord_le (Data.averages hr F n))
        (restrict ((C.pi n ℓ.ord_le).unionSites X) U') →
    ∀ (j : Site C.size → ℕ), (∀ x, j x ≤ n) → ∀ g : ℝ,
      ‖((g ^ 2)⁻¹ : ℝ) * (plaquetteAction (ℓ.wilsonInnerWeight X) U.toConfig -
        plaquetteAction (ℓ.wilsonInnerWeight X) U'.toConfig)‖ ≤
        A * (g ^ 2)⁻¹ * ℓ.wilsonCount P X j * (aStar + b) ^ 2 *
          Real.exp (-(Q.δ₂ * C.M * C.R n / 8)) := by
  obtain ⟨A, hA, Cs, hCs, cs, hcs, H⟩ := exists_norm_wilsonTop_sub_le hr hG K Q
  refine ⟨A, hA, Cs, hCs, cs, hcs, ?_⟩
  intro C 𝔟 hCL hL hMc hM₁ hM₂ Kd hK hcomp hCsQ a b ha ha₁ hac hα hroom hrb
    n ℓ P X 𝒳 h𝒳 hX F hdata U U' t t' hU hU' hax hax' j hj g
  have hZ := CubeGrid.isUnion_unionSites X
  have hgrid := hZ.of_dvd (Scales.grid_side_dvd (Nat.add_le_add 𝔟.heMc ℓ.ord_le)
    (Nat.add_le_add C.eM_le_mT ℓ.ord_le) (Nat.add_le_add_right 𝔟.eMc_le_eM n))
  refine H 𝔟 hCL hL hMc hM₁ hM₂ hK hcomp hCsQ ha ha₁ hac hα hroom hrb h𝒳 hX
    hZ hgrid subset_rfl minimalSeq_Ω_succ unionSites_subset_bodyDomain subset_rfl
    (h𝒳.unionSites_subset_newSeqOn_Ω hX 𝔟 hL) (.inr ⟨rfl, rfl⟩)
    (fun _ _ ↦ by rw [cubeData_self]) (w := ℓ.wilsonInnerWeight X) ?_ hdata hU hU' hax hax' j hj g
  intro p _ hp
  have h := of_not_not (fun hn ↦ hp (ite_eq_right hn))
  exact ⟨ℓ.unionSites_subset_componentNbhd X (by_contra fun ho ↦
    hp (wilsonInnerWeight_eq_zero_of_notMem (mem_plaqCorners_self _ _ _) ho)), ite_eq_left h, h⟩

end MinimiserConstants

end CoreLean.WilsonLoop
