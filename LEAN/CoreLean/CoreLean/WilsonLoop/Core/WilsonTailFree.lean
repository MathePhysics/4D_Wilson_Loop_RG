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
* `MinimiserConstants.exists_norm_wilsonTop_sub_le_sum` handles common top data on a restriction,
  for weights in `[0, 1]`; `MinimiserConstants.exists_norm_wilsonTop_sub_le` is the case of `X^∼`.
* `MinimiserConstants.exists_norm_wilsonFree_sub_le` estimates the second bracket.

The two configurations have arbitrary data which agree on the common top bonds; they need not come
from one gauge field.

## Implementation notes

We may keep the whole common support `X` in (2). Its free sequence refines the new sequence
localised to the enlarged body. On the lower bonds of the free sequence the free data are
close to the straight references for the full configuration (in `def:wilson-part` equal to them).
Only those lower bonds can contribute to the distance estimate. We give the argument also for a
region inside two top domains.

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
/-- `32 M_c a_n ≤ M R_n a_n` (Core, `def:parameters`): the lower layers near the boundary of a
localisation are thin against the width of a cube of `𝗋_n`. -/
theorem _root_.CoreLean.WilsonLoop.BoundaryParams.thirtyTwo_mul_le_width (𝔟 : BoundaryParams C G)
    (hL : 28 ≤ C.L) (n : ℕ) : 32 * (C.L ^ 𝔟.eMc * C.L ^ n) ≤ C.M * C.R n * C.L ^ n := by
  rw [← mul_assoc]
  refine Nat.mul_le_mul_right _ (le_trans ?_ (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _)))
  exact (Nat.mul_le_mul_right _ (show 32 ≤ C.L ^ 2 by nlinarith)).trans
    (by rw [← pow_add, add_comm]; exact Nat.pow_le_pow_right C.L_pos 𝔟.eMc_add_two_le)

omit [CompactSpace G.carrier] in
/-- **The weighted distance of the plaquettes to thin lower layers** (Core, `lem:wilson-tail`): if
`z` has the layer `n`, the last one of the sequence, and the distance `½ M R_n a_n` from `v`, then
the centre of its block is at the weighted distance `¼ M R_n` from the points within `5 M_c a_n` of
`v`. -/
theorem le_siteDist_bc_of_le_dinf (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L)
    {S : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27} (ht : S.Ω (n + 1) = ∅) {z v y : Site C.size}
    (hs : S.toDomSeq.sc z = n) (hd : width ≤ 2 * dinf z v)
    (hvy : dinf v y ≤ 5 * (C.L ^ 𝔟.eMc * C.L ^ n)) :
    (C.M : ℝ) * C.R n / 4 ≤ S.siteDist (SmallFieldBlocks.bc S.toDomSeq z) y := by
  have hm := 𝔟.thirtyTwo_mul_le_width hL n
  have hl := Nat.le_mul_of_pos_left (C.L ^ n) (pow_pos C.L_pos 𝔟.eMc)
  have hbc : dinf z (SmallFieldBlocks.bc S.toDomSeq z) ≤ C.L ^ n := by
    rw [← hs]
    exact (SmallFieldBlocks.dinf_bc_lt _ _).le
  refine le_trans ?_ (S.dinf_div_pow_le_siteDist ht _ _)
  rw [le_div_iff₀ (pow_pos (by exact_mod_cast C.L_pos) _), div_mul_eq_mul_div,
    div_le_iff₀ (by norm_num), mul_comm _ (4 : ℝ)]
  have h₁ := dinf_triangle z (SmallFieldBlocks.bc S.toDomSeq z) v
  have h₂ := dinf_triangle (SmallFieldBlocks.bc S.toDomSeq z) y v
  rw [dinf_comm y v] at h₂
  exact_mod_cast (show width ≤ 4 * dinf (SmallFieldBlocks.bc S.toDomSeq z) y by omega)

omit [CompactSpace G.carrier] in
/-- **The half-width margin on a general restriction** (Core, `lem:wilson-tail`(2),(4)).
As in `Label.wilsonRegion_distance`, deduct the depth of the lower layers and one spacing
for the centre. Here the restriction need only be a union on the support grid. -/
theorem mem_and_sc_freeSeq_eq_and_le_siteDist (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L)
    {hn : n ≤ C.k} {Z : Finset (Site C.size)} {z : Site C.size}
    (hd : ∀ y ∈ Zᶜ, width ≤ 2 * dinf z y) :
    z ∈ Z ∧ (𝔟.toCubeTestParams.freeSeq n hn Z).toDomSeq.sc z = n ∧
    ∀ i (hi : i ≤ C.k), i ≠ n → ∀ c ∈ (𝔟.toCubeTestParams.freeSeq n hn Z).layerBonds i hi,
      ∀ y ∈ bondEnds c, (C.M : ℝ) * C.R n / 4 ≤ (𝔟.toCubeTestParams.freeSeq n hn Z).siteDist
        (SmallFieldBlocks.bc (𝔟.toCubeTestParams.freeSeq n hn Z).toDomSeq z)
        ((C.cells i hi).centre y) := by
  let S := 𝔟.toCubeTestParams.freeSeq n hn Z
  have hm := 𝔟.thirtyTwo_mul_le_width hL n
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
  rw [mul_assoc 4] at hvy
  exact le_siteDist_bc_of_le_dinf 𝔟 hL ht hs (hd v hv) (by rw [dinf_comm]; omega)

/-- **The full configuration against a minimiser with matching top data** (Core,
`lem:wilson-tail`(2),(4)). The data `V₁` of the full configuration and `V` of the second problem
are arbitrary data; the second problem lives on any support `W` of its sequence. On `Z` it either
has layer `n` throughout, and the data agree on the bonds of `T^{(n)}` in `Z`, or it is the free
problem, the data agree on the bonds of its layer `n`, and its data on the lower layers are within
`b` of the straight extension of the top data. The weights lie in `[0, 1]`, the corners have a
half-width margin, and the count is that of a set `E` which holds the base points. -/
theorem exists_norm_wilsonTop_sub_le_sum [NeZero N] (hr : G.IsLogRadius r) (hG : G.LieInput)
    {L : ℕ} (K : MinimiserConstants G r L) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ Q : LocalisedBackgroundConstants, ∃ A : ℝ, 0 ≤ A ∧
    ∀ {C : CubeSystem} (𝔟 : BoundaryParams C G) {Kd : BackgroundFieldNumbers},
      K.IsMinimalOrbit hr hG → K.TwoMinimisersComparison hr hG 𝔟.eMc Kd Q →
    ∀ {aStar b : ℝ} (hnum : K.IsWilsonTailNumbers Q Kd C 𝔟.eMc 𝔟.M₁ Cs cs aStar b),
    ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳), X ∈ 𝒳 →
    ∀ {V₁ V : Data G C.toScales} {D : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27}
      {heM₁ : K.eM₁ ≤ C.mT + C.k} (W : D.Support K.eM₁ heM₁ K.R₂) {Z : Finset (Site C.size)}
      {hg : 𝔟.eMc + n ≤ C.mT + C.k}, (C.grid (𝔟.eMc + n) hg).IsUnion Z → D.Ω (n + 1) = ∅ →
      Z ⊆ ℓ.bodyDomain X 2 → Z ⊆ W.sites → Z ⊆ (h𝒳.newSeqOn 𝔟 hnum.le_L (ℓ.bodyDomain X 2)).Ω n →
      ((Z ⊆ D.Ω n ∧ ∀ c ∈ C.bondsWithin n ℓ.ord_le Z, V n c.1 c.2 = V₁ n c.1 c.2) ∨
        (D = 𝔟.toCubeTestParams.freeSeq n ℓ.ord_le Z ∧
          (∀ c ∈ D.layerBonds n ℓ.ord_le, c ∈ C.bondsWithin n ℓ.ord_le Z →
            V n c.1 c.2 = V₁ n c.1 c.2) ∧
          ∀ i (hi : i ≤ C.k), ∀ c ∈ D.layerBonds i hi, c ∈ C.bondsWithin i hi Z →
            bondDeviation (V i) (cubeData C hr n ℓ.ord_le (V₁ n) i) c ≤ ENNReal.ofReal b)) →
    ∀ {w : Site C.size × Fin 4 × Fin 4 → ℝ} {E : Finset (Site C.size)},
      (∀ p, p.2.1 < p.2.2 → w p ≠ 0 → p.1 ∈ E ∧ w p ∈ Set.Icc (0 : ℝ) 1 ∧
        ∀ z ∈ plaqCorners p.1 p.2.1 p.2.2, ∀ y ∈ Zᶜ, C.M * C.R n * C.L ^ n ≤ 2 * dinf z y) →
      ℓ.IsWilsonTailData X hr hG aStar b (h𝒳.newSeqOn 𝔟 hnum.le_L (ℓ.bodyDomain X 2)) D
        (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) W.sites
        V₁ V →
    ∀ {U U' : GField G C.size} {t t' : RetainedGauge.TransportRule},
      IsMinimal hr (h𝒳.newSeqOn 𝔟 hnum.le_L (ℓ.bodyDomain X 2))
        (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳)
        hG K.a₀v V₁ (restrict (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) U) →
      IsMinimal hr D W.sites hG K.a₀v V (restrict W.sites U') →
      (h𝒳.newSeqOn 𝔟 hnum.le_L (ℓ.bodyDomain X 2)).IsAxialGaugeOn
        (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳)
        (TransportRule.ofRetained C.toScales hr hG t) hr V₁
        (restrict (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) U) →
      D.IsAxialGaugeOn W.sites (TransportRule.ofRetained C.toScales hr hG t') hr
        V (restrict W.sites U') →
    ∀ g : ℝ,
      ‖((g ^ 2)⁻¹ : ℝ) * (plaquetteAction w U.toConfig -
        plaquetteAction w U'.toConfig)‖ ≤
        A * (g ^ 2)⁻¹ * (∑ _x ∈ E, (C.spacing 0 / C.spacing n) ^ 4) * (aStar + b) ^ 2 *
          Real.exp (-(Q.δ₂ * C.M * C.R n / 8)) := by
  classical
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_abs_action_sub_le_of_restrict hr hG
  refine ⟨Cs, hCs, cs, hcs, fun Q ↦ ?_⟩
  obtain ⟨A, hA, hbr⟩ := exists_wilsonBracket_le K Q
  refine ⟨A, hA, ?_⟩
  intro C 𝔟 Kd hK hcomp a b hnum
    n ℓ P X 𝒳 h𝒳 hX V₁ V D heM₁ W Z hg hZ ht hY hZW htop hcase w E hw
    hdata U U' t t' hU hU' hax hax' g
  obtain rfl := hnum.L_eq
  have hMc := hnum.R₂_mul_M₁_le
  have hM₁ := hnum.M₁_pos
  have hM₂ := hnum.eMc_le_eM₂
  rw [inter_eq_left.2 (h𝒳.bodyDomain_subset_chainNewSupport hX (by norm_num : 2 ≤ 3))]
    at hdata hU hax
  let T := 𝔟.toCubeTestParams
  let B := h𝒳.newSeqOn 𝔟 hnum.le_L (ℓ.bodyDomain X 2)
  let S := T.freeSeq n ℓ.ord_le Z
  have fits (E : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27) : K.Fits E :=
    K.fits_of_le rfl 𝔟.heMc hMc (by norm_num) le_rfl E
  have he := K.eM₁_le_of_mul_le hMc
  have he' := he.trans (𝔟.heMc.trans (Nat.le_add_right _ C.k))
  let Y := (T.freeSeqSupport (heM₁ := he') K.R₂_pos hM₁ hMc hM₂
    (isUnion_bodyDomain (ℓ := ℓ) (X := X) (k := 2))).ofΩOneSubset
      (D := B) (DomainSeq.localisedSeq_Ω_subset_minimalSeq 1)
  have hn := (h𝒳 X hX).oldOrder_lt
  have hg' : 𝔟.eMc + 1 ≤ C.mT + C.k := by omega
  let R := minimalSeqSupport (heMc := 𝔟.heMc) (hn := ℓ.ord_le)
    (hZ.of_dvd (Scales.grid_side_dvd he' hg (by omega)))
    (fun _ ↦ hZ.of_dvd (Scales.grid_side_dvd hg' hg (by omega))) hM₁ hMc
  have hΩ (i) : S.Ω i ⊆ D.Ω i := hcase.elim (fun h ↦ minimalSeq_Ω_subset_of_subset h.1 i)
    (fun h ↦ by rw [h.1])
  have hBt : B.Ω (n + 1) = ∅ := DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self n)
  let Pl := univ.filter fun p : Site C.size × Fin 4 × Fin 4 ↦ p.2.1 < p.2.2 ∧ w p ≠ 0
  have hp (p) (h : p ∈ Pl) := hw p (mem_filter.1 h).2.1 (mem_filter.1 h).2.2
  have hd (p) (h : p ∈ Pl) (z) (hz : z ∈ plaqCorners p.1 p.2.1 p.2.2) :=
    mem_and_sc_freeSeq_eq_and_le_siteDist 𝔟 hnum.le_L (hn := ℓ.ord_le) ((hp p h).2.2 z hz)
  have hPl : Pl ⊆ plaquettesIn Z := fun p h ↦
    mem_plaquettesIn.2 ⟨(mem_filter.1 h).2.1, fun z hz ↦ (hd p h z hz).1⟩
  have hle := H hK hcomp hnum.Cs_le hnum.aStar_nonneg hnum.two_mul_le_a₁v
    hnum.two_mul_B₃_mul_le hnum.operationClass hdata.nonneg hnum.le_aCirc hnum.le_radius
    R Y W (fits S) le_rfl le_rfl
    (fits B) (fits D) (minimalSeq_Ω_subset_of_subset htop) hΩ hY hZW
    hdata.regular_left hdata.regular_right hU hU' hax hax' (fun i hi c hc hz ↦ ?_)
    hPl (w := w) (w₀ := 1) (fun p h ↦ (hp p h).2.1.1)
    (fun p h ↦ (hp p h).2.1.2) (j := fun _ ↦ n) (fun p h z hz ↦ (hd p h z hz).2.1.ge)
    (d := (C.M : ℝ) * C.R n / 4) (fun p h z hz i hi c hc hZc hne y hy ↦ ?_)
  · have cut := plaquetteAction_ite_of_mem (N := N) (Pl := Pl) (w := w)
      (fun _ h hw ↦ mem_filter.2 ⟨mem_univ _, h, hw⟩)
    rw [cut, cut, mul_one] at hle
    have hsub : Pl.image Prod.fst ⊆ E := by
      intro x hx
      obtain ⟨p, h, rfl⟩ := mem_image.1 hx
      exact (hp p h).1
    refine (norm_inv_sq_mul_plaquetteAction_sub_le g hle).trans ?_
    exact hbr (m := C.M) (R := C.R n) hnum.aStar_nonneg hdata.nonneg (by positivity)
      (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity) g
  · have hin := DomainSeq.le_of_mem_layerBonds minimalSeq_Ω_succ hc
    have h₁ : Z ⊆ B.Ω n \ B.Ω (n + 1) := by rw [hBt, sdiff_empty]; exact htop
    rcases hcase with h | ⟨rfl, -, h⟩
    · exact DomainSeq.exists_isLayerReference_of_top hr hBt ht
        (hZ.of_dvd (Scales.grid_side_dvd _ _ (by omega))) htop h.1 h.2 hin hz
    · exact ⟨_, _, .straight ℓ.ord_le hin (Scales.bondsWithin_mono h₁ hz), .datum hc,
        h i hi c hc hz⟩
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
      exact (hb.averages_eqOnLayers_of_restrict_mem hm.1.2).layer n hi c hco hx hy'
    have heq : V n c.1 c.2 = V₁ n c.1 c.2 := hcase.elim (fun h ↦ h.2 c hZc) fun h ↦
      h.2.1 c (h.1 ▸ hc) hZc
    exact hne ((key W (hΩ n) ht hZW hU').trans (heq.trans
      (key Y (minimalSeq_Ω_subset_of_subset htop n) hBt hY hU).symm))

/-- **The full configuration against a minimiser with matching top data** (Core,
`lem:wilson-tail`(2),(4)): `exists_norm_wilsonTop_sub_le_sum` for plaquettes based in `X^∼` of
weight one, with the count `𝒩_𝖻` in the units of any layers. -/
theorem exists_norm_wilsonTop_sub_le [NeZero N] (hr : G.IsLogRadius r) (hG : G.LieInput)
    {L : ℕ} (K : MinimiserConstants G r L) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ Q : LocalisedBackgroundConstants, ∃ A : ℝ, 0 ≤ A ∧
    ∀ {C : CubeSystem} (𝔟 : BoundaryParams C G) {Kd : BackgroundFieldNumbers},
      K.IsMinimalOrbit hr hG → K.TwoMinimisersComparison hr hG 𝔟.eMc Kd Q →
    ∀ {aStar b : ℝ} (hnum : K.IsWilsonTailNumbers Q Kd C 𝔟.eMc 𝔟.M₁ Cs cs aStar b),
    ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳), X ∈ 𝒳 →
    ∀ {V₁ V : Data G C.toScales} {D : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27}
      {heM₁ : K.eM₁ ≤ C.mT + C.k} (W : D.Support K.eM₁ heM₁ K.R₂) {Z : Finset (Site C.size)}
      {hg : 𝔟.eMc + n ≤ C.mT + C.k}, (C.grid (𝔟.eMc + n) hg).IsUnion Z → D.Ω (n + 1) = ∅ →
      Z ⊆ ℓ.bodyDomain X 2 → Z ⊆ W.sites → Z ⊆ (h𝒳.newSeqOn 𝔟 hnum.le_L (ℓ.bodyDomain X 2)).Ω n →
      ((Z ⊆ D.Ω n ∧ ∀ c ∈ C.bondsWithin n ℓ.ord_le Z, V n c.1 c.2 = V₁ n c.1 c.2) ∨
        (D = 𝔟.toCubeTestParams.freeSeq n ℓ.ord_le Z ∧
          (∀ c ∈ D.layerBonds n ℓ.ord_le, c ∈ C.bondsWithin n ℓ.ord_le Z →
            V n c.1 c.2 = V₁ n c.1 c.2) ∧
          ∀ i (hi : i ≤ C.k), ∀ c ∈ D.layerBonds i hi, c ∈ C.bondsWithin i hi Z →
            bondDeviation (V i) (cubeData C hr n ℓ.ord_le (V₁ n) i) c ≤ ENNReal.ofReal b)) →
    ∀ {w : Site C.size × Fin 4 × Fin 4 → ℝ},
      (∀ p, p.2.1 < p.2.2 → w p ≠ 0 → p.1 ∈ ℓ.componentNbhd X 1 ∧ w p = 1 ∧
        ∀ z ∈ plaqCorners p.1 p.2.1 p.2.2, ∀ y ∈ Zᶜ, C.M * C.R n * C.L ^ n ≤ 2 * dinf z y) →
      ℓ.IsWilsonTailData X hr hG aStar b (h𝒳.newSeqOn 𝔟 hnum.le_L (ℓ.bodyDomain X 2)) D
        (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) W.sites
        V₁ V →
    ∀ {U U' : GField G C.size} {t t' : RetainedGauge.TransportRule},
      IsMinimal hr (h𝒳.newSeqOn 𝔟 hnum.le_L (ℓ.bodyDomain X 2))
        (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳)
        hG K.a₀v V₁ (restrict (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) U) →
      IsMinimal hr D W.sites hG K.a₀v V (restrict W.sites U') →
      (h𝒳.newSeqOn 𝔟 hnum.le_L (ℓ.bodyDomain X 2)).IsAxialGaugeOn
        (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳)
        (TransportRule.ofRetained C.toScales hr hG t) hr V₁
        (restrict (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) U) →
      D.IsAxialGaugeOn W.sites (TransportRule.ofRetained C.toScales hr hG t') hr
        V (restrict W.sites U') →
    ∀ (j : Site C.size → ℕ), (∀ x, j x ≤ n) → ∀ g : ℝ,
      ‖((g ^ 2)⁻¹ : ℝ) * (plaquetteAction w U.toConfig -
        plaquetteAction w U'.toConfig)‖ ≤
        A * (g ^ 2)⁻¹ * ℓ.wilsonCount P X j * (aStar + b) ^ 2 *
          Real.exp (-(Q.δ₂ * C.M * C.R n / 8)) := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_norm_wilsonTop_sub_le_sum hr hG K
  refine ⟨Cs, hCs, cs, hcs, fun Q ↦ ?_⟩
  obtain ⟨A, hA, H⟩ := H Q
  refine ⟨A * (100 ^ 4 + 1), by positivity, ?_⟩
  intro C 𝔟 Kd hK hcomp a b hnum
    n ℓ P X 𝒳 h𝒳 hX V₁ V D heM₁ W Z hg hZ ht hY hZW htop hcase w hw
    hdata U U' t t' hU hU' hax hax' j hj g
  refine (H 𝔟 hK hcomp hnum h𝒳 hX W hZ ht hY hZW htop hcase (w := w)
    (fun p hp hne ↦ have h := hw p hp hne
      ⟨h.1, by simp [h.2.1], h.2.2⟩) hdata hU hU' hax hax' g).trans ?_
  calc _ ≤ A * (g ^ 2)⁻¹ * ((100 ^ 4 + 1) * ℓ.wilsonCount P X j) * (a + b) ^ 2 *
          Real.exp (-(Q.δ₂ * C.M * C.R n / 8)) := by
        gcongr
        exact (h𝒳 X hX).sum_le_mul_wilsonCount subset_rfl hj
    _ = _ := by ring

/-- **The second bracket of the Wilson tail** (Core, `lem:wilson-tail`(2)). The new sequence
on the enlarged body and the free sequence on `X` have arbitrary data `V₁` and `V`, which agree on
the bonds of the layer `n` of the free sequence in `X`, while `V` is within `b` of the straight
continuation of `V₁` from the order `n` on the lower layers. In `def:wilson-part`, `V₁` are the
averages of a gauge field and `V` is their straight continuation. The constant is chosen before the
lattice, the component and the fields. -/
theorem exists_norm_wilsonFree_sub_le [NeZero N] (hr : G.IsLogRadius r) (hG : G.LieInput)
    {L : ℕ} (K : MinimiserConstants G r L) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ Q : LocalisedBackgroundConstants, ∃ A : ℝ, 0 ≤ A ∧
    ∀ {C : CubeSystem} (𝔟 : BoundaryParams C G) {Kd : BackgroundFieldNumbers},
      K.IsMinimalOrbit hr hG → K.TwoMinimisersComparison hr hG 𝔟.eMc Kd Q →
    ∀ {aStar b : ℝ} (hnum : K.IsWilsonTailNumbers Q Kd C 𝔟.eMc 𝔟.M₁ Cs cs aStar b),
    ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳), X ∈ 𝒳 →
    ∀ {V₁ V : Data G C.toScales},
      (∀ c ∈ (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le
          ((C.pi n ℓ.ord_le).unionSites X)).layerBonds n ℓ.ord_le,
        c ∈ C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) →
        V n c.1 c.2 = V₁ n c.1 c.2) →
      (∀ i (hi : i ≤ C.k), ∀ c ∈ (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le
          ((C.pi n ℓ.ord_le).unionSites X)).layerBonds i hi,
        c ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X) →
        bondDeviation (V i) (cubeData C hr n ℓ.ord_le (V₁ n) i) c ≤ ENNReal.ofReal b) →
      ℓ.IsWilsonTailData X hr hG aStar b (h𝒳.newSeqOn 𝔟 hnum.le_L (ℓ.bodyDomain X 2))
        (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X))
        (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) ((C.pi n ℓ.ord_le).unionSites X)
        V₁ V →
    ∀ {U U' : GField G C.size} {t t' : RetainedGauge.TransportRule},
      IsMinimal hr (h𝒳.newSeqOn 𝔟 hnum.le_L (ℓ.bodyDomain X 2))
        (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳)
        hG K.a₀v V₁ (restrict (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) U) →
      IsMinimal hr (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X))
        ((C.pi n ℓ.ord_le).unionSites X) hG K.a₀v V
        (restrict ((C.pi n ℓ.ord_le).unionSites X) U') →
      (h𝒳.newSeqOn 𝔟 hnum.le_L (ℓ.bodyDomain X 2)).IsAxialGaugeOn
        (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳)
        (TransportRule.ofRetained C.toScales hr hG t) hr V₁
        (restrict (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) U) →
      (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).IsAxialGaugeOn
        ((C.pi n ℓ.ord_le).unionSites X) (TransportRule.ofRetained C.toScales hr hG t') hr
        V
        (restrict ((C.pi n ℓ.ord_le).unionSites X) U') →
    ∀ (j : Site C.size → ℕ), (∀ x, j x ≤ n) → ∀ g : ℝ,
      ‖((g ^ 2)⁻¹ : ℝ) * (plaquetteAction (ℓ.wilsonInnerWeight X) U.toConfig -
        plaquetteAction (ℓ.wilsonInnerWeight X) U'.toConfig)‖ ≤
        A * (g ^ 2)⁻¹ * ℓ.wilsonCount P X j * (aStar + b) ^ 2 *
          Real.exp (-(Q.δ₂ * C.M * C.R n / 8)) := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_norm_wilsonTop_sub_le hr hG K
  refine ⟨Cs, hCs, cs, hcs, fun Q ↦ ?_⟩
  obtain ⟨A, hA, H⟩ := H Q
  refine ⟨A, hA, ?_⟩
  intro C 𝔟 Kd hK hcomp a b hnum
    n ℓ P X 𝒳 h𝒳 hX V₁ V heq hlow hdata U U' t t' hU hU' hax hax' j hj g
  have hZ := CubeGrid.isUnion_unionSites X
  have hgrid := hZ.of_dvd (Scales.grid_side_dvd (Nat.add_le_add 𝔟.heMc ℓ.ord_le)
    (Nat.add_le_add C.eM_le_mT ℓ.ord_le) (Nat.add_le_add_right 𝔟.eMc_le_eM n))
  obtain rfl := hnum.L_eq
  have hMc := hnum.R₂_mul_M₁_le
  have he := (K.eM₁_le_of_mul_le hMc).trans (𝔟.heMc.trans (Nat.le_add_right _ C.k))
  refine H 𝔟 hK hcomp hnum h𝒳 hX
    (𝔟.toCubeTestParams.freeSeqSupport (heM₁ := he) K.R₂_pos hnum.M₁_pos hMc hnum.eMc_le_eM₂ hZ)
    hgrid minimalSeq_Ω_succ unionSites_subset_bodyDomain subset_rfl
    (h𝒳.unionSites_subset_newSeqOn_Ω hX 𝔟 hnum.le_L) (.inr ⟨rfl, heq, hlow⟩)
    (w := ℓ.wilsonInnerWeight X) ?_ hdata hU hU' hax hax' j hj g
  intro p _ hp
  have h := of_not_not (fun hn ↦ hp (ite_eq_right hn))
  exact ⟨ℓ.unionSites_subset_componentNbhd X (by_contra fun ho ↦
    hp (wilsonInnerWeight_eq_zero_of_notMem (mem_plaqCorners_self _ _ _) ho)), ite_eq_left h, h⟩

/-- **The set `Y ∩ W⁺` is a support of the sequence of the label localised to `Y`** (Core, the
convention after `def:successive-sequences`, `def:density`(i)), for a union `Y` of cubes of `π_n`,
at the numbers of the Wilson tail. -/
def IsWilsonTailNumbers.supportPlusOn [NeZero N] {C : CubeSystem} {K : MinimiserConstants G r C.L}
    {Q : LocalisedBackgroundConstants} {Kd : BackgroundFieldNumbers} {𝔟 : BoundaryParams C G}
    {Cs cs aStar b : ℝ} (h : K.IsWilsonTailNumbers Q Kd C 𝔟.eMc 𝔟.M₁ Cs cs aStar b) {n : ℕ}
    (ℓ : Label C n) {Y : Finset (Site C.size)} (hY : (C.pi n ℓ.ord_le).IsUnion Y)
    (heM₁ : K.eM₁ ≤ C.mT + C.k) : (ℓ.labelSeqOn 𝔟 Y).Support K.eM₁ heM₁ K.R₂ :=
  ((𝔟.toCubeTestParams.freeSeqSupport (heM₁ := heM₁) K.R₂_pos h.M₁_pos h.R₂_mul_M₁_le
    h.eMc_le_eM₂ hY).ofΩOneSubset (DomainSeq.localisedSeq_Ω_subset_minimalSeq 1)).inter
    ((ℓ.supportPlusSupport heM₁ ((K.eM₁_le_of_mul_le h.R₂_mul_M₁_le).trans 𝔟.eMc_le_eM)
      (h.R₂_mul_M₁_le.trans (Nat.pow_le_pow_right C.L_pos h.eMc_le_eM₂) |>.trans
        (Nat.pow_le_pow_right C.L_pos (by have := C.eM₂_add_two_le; omega)))).ofΩOneSubset
          (DomainSeq.localisedSeq_Ω_subset 1))

theorem IsWilsonTailNumbers.supportPlusOn_sites [NeZero N] {C : CubeSystem}
    {K : MinimiserConstants G r C.L} {Q : LocalisedBackgroundConstants}
    {Kd : BackgroundFieldNumbers} {𝔟 : BoundaryParams C G} {Cs cs aStar b : ℝ}
    (h : K.IsWilsonTailNumbers Q Kd C 𝔟.eMc 𝔟.M₁ Cs cs aStar b) {n : ℕ} (ℓ : Label C n)
    {Y : Finset (Site C.size)} (hY : (C.pi n ℓ.ord_le).IsUnion Y)
    (heM₁ : K.eM₁ ≤ C.mT + C.k) : (h.supportPlusOn ℓ hY heM₁).sites = Y ∩ ℓ.supportPlus :=
  rfl

end MinimiserConstants

end CoreLean.WilsonLoop
