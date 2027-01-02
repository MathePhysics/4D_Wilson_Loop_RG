module

public import CoreLean.WilsonLoop.Core.OuterOperationGeometry
public import CoreLean.WilsonLoop.Core.ChainSettingSupport
public import CoreLean.WilsonLoop.Core.ThirdOuterDomains

/-!
# Margins on the domains of the three expansions

Core, `def:term-pieces`, `def:chain-pair` and `prop:chain-excess`.
On the outer reading set the common cube lies in both supports.
The ball in the possibly larger unit of the old sequence stays in
the domain of the second configuration.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.Label.TermPieceChain

open Blocks Cubes CubeGrid

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {A : TermPieceChain ℓ G P 𝒳}

/-- The base of the reading set contains each treated component which meets its first enlargement.
Even a cube added to `D_*` in its first enlargement can meet only a
component already present in `D_*` (`def:term-pieces`). -/
theorem IsPieceGeometry.pieceBase_saturated (hg : A.IsPieceGeometry) :
    ∀ X ∈ 𝒳, ((C.pi n ℓ.ord_le).unionSites X ∩ A.Y₁).Nonempty →
      (C.pi n ℓ.ord_le).unionSites X ⊆ (C.pi n ℓ.ord_le).unionSites (pieceBase (fun B : 𝒳 ↦ B.val) A.D) := by
  let π := C.pi n ℓ.ord_le
  let B := pieceBase (fun X : 𝒳 ↦ X.val) A.D
  rintro X hX ⟨x, hx⟩
  have hxX : π.cubeOf x ∈ X := mem_unionSites.1 (mem_inter.1 hx).1
  have hxB : π.cubeOf x ∈ enlarge B := mem_unionSites.1 (hg.subset (mem_inter.1 hx).2)
  obtain ⟨b, hb, hbx⟩ : ∃ b ∈ B, Touch b (π.cubeOf x) := mem_enlarge.1 hxB
  have hD : (X ∩ enlarge A.D).Nonempty := by
    rcases (mem_pieceBase (X := fun X : 𝒳 ↦ X.val) (D := A.D) (c := b)).1 hb with
      hd | ⟨k, hk, hbk⟩
    · exact ⟨π.cubeOf x, mem_inter.2 ⟨hxX, mem_enlarge.2 ⟨b, hd, hbx⟩⟩⟩
    have he : k = ⟨X, hX⟩ := by
      by_contra hne
      exact disjoint_left.1 (hg.separated hne)
        (mem_enlarge.2 ⟨b, subset_enlargeIter 3 k.val hbk, hbx⟩) (subset_enlargeIter 3 X hxX)
    rw [he] at hk
    exact hk
  have hXB : X ⊆ B := fun c hc ↦
    (mem_pieceBase (X := fun X : 𝒳 ↦ X.val) (D := A.D) (c := c)).2
      (.inr ⟨⟨X, hX⟩, hD, hc⟩)
  exact CubeGrid.unionSites_mono (g := π) hXB

/-- The first domain contains each treated component which it meets. -/
theorem IsPieceGeometry.outerPieceSaturated (hg : A.IsPieceGeometry) :
    ∀ X ∈ 𝒳, ((C.pi n ℓ.ord_le).unionSites X ∩ A.Y₁).Nonempty →
      (C.pi n ℓ.ord_le).unionSites X ⊆ A.Y₁ := fun X hX hne ↦
  (hg.pieceBase_saturated X hX hne).trans (((C.grid (C.eM - 1 + n) (C.eM_sub_one_add_le ℓ.ord_le)).subset_enlargeSites
    1 ((C.pi n ℓ.ord_le).unionSites (pieceBase (fun B : 𝒳 ↦ B.val) A.D))).trans hg.layer)

/-- The domains at every stage, including the initial unexpanded domains
(`def:term-pieces`(i),(ii)). -/
theorem IsPieceGeometry.outerStageDomains (hg : A.IsPieceGeometry)
    {D : ℓ.ChainDomains} (hs : A.IsPieceStage D) :
    let π := C.pi n ℓ.ord_le
    D.Y₁ = A.Y₁ ∧ A.Y₁ ⊆ π.unionSites D.Y₂ ∧
    π.enlargeSites 1 (π.unionSites D.Y₂) ⊆ π.unionSites D.Y₃ ∧
    π.enlargeSites 1 (π.unionSites D.Y₃) ⊆ π.unionSites D.Y ∧
    IsUnionOfComponents 𝒳 D.Y₂ ∧ IsUnionOfComponents 𝒳 D.Y₃ ∧
    IsUnionOfComponents 𝒳 D.Y := by
  obtain ⟨σ, k, rfl⟩ : ∃ σ k, D = A.pieceStages σ k := hs
  intro π
  have hu : IsUnionOfComponents 𝒳 (univ : Finset π.Idx) := fun X _ _ ↦ subset_univ X
  have he (j : ℕ) :
      π.enlargeSites 1 (π.unionSites (pieceDomain (fun X : 𝒳 ↦ X.val) A.D σ j)) ⊆
      π.unionSites (pieceDomain (fun X : 𝒳 ↦ X.val) A.D σ (j + 1)) := by
    rw [π.enlargeSites_unionSites, enlargeIter_one]
    exact CubeGrid.unionSites_mono (g := π)
      (enlarge_pieceDomain_subset (X := fun X : 𝒳 ↦ X.val) (D := A.D) (σ := σ) j)
  have htop (Y : Finset (Site C.size)) : Y ⊆ π.unionSites univ := by
    rw [unionSites_univ]
    exact subset_univ Y
  have h1 : A.Y₁ ⊆ π.unionSites (pieceDomain (fun X : 𝒳 ↦ X.val) A.D σ 1) :=
    hg.pieceStage_subset (σ := σ)
  have ht (j : ℕ) : IsUnionOfComponents 𝒳 (pieceDomain (fun X : 𝒳 ↦ X.val) A.D σ j) :=
    hg.union_pieceDomain (σ := σ) j
  rcases k with _ | _ | _ | k
  · exact ⟨rfl, htop _, htop _, htop _, hu, hu, hu⟩
  · exact ⟨rfl, h1, htop _, htop _, ht 1, hu, hu⟩
  · exact ⟨rfl, h1, he 1, htop _, ht 1, ht 2, hu⟩
  · simp only [pieceStages, ite_eq_left (show 1 ≤ k + 3 by omega),
      ite_eq_left (show 2 ≤ k + 3 by omega), ite_eq_left (show 3 ≤ k + 3 by omega)]
    exact ⟨trivial, h1, he 1, he 2, ht 1, ht 2, ht 3⟩

/-- The ball of twice the old unit at a reading site stays in the second
domain and misses the cut. Above `h` this uses separation from the cut,
not merely the width of the transition strip (`lem:second-sequence`). -/
theorem IsPieceGeometry.outerSecondDomain (hg : A.IsPieceGeometry)
    {x : Site C.size} (hx : x ∈ A.outerReadingSet) :
    (A.h𝒳.chainOldSeq A.hL).unitCube x ⊆
      A.Y₁ ∩ ℓ.chainOuterRegion P.toOperationParams 𝒳 := by
  let b := A.𝔫.toBoundaryParams
  let i := (A.h𝒳.chainOldSeq A.hL).toDomSeq.sc x
  have hxΩ : x ∈ ℓ.chainOldΩ P.toOperationParams 𝒳 i :=
    (A.h𝒳.chainOldSeq A.hL).toDomSeq.mem_sc x
  have hi : i ≤ n := by
    by_contra! h
    rw [chainOldΩ_of_gt (ℓ := ℓ) (P := P.toOperationParams) (𝒳 := 𝒳) h] at hxΩ
    exact notMem_empty _ hxΩ
  intro y hy
  have hd : dinf y x ≤ 2 * C.L ^ i :=
    ((A.h𝒳.chainOldSeq A.hL).mem_unitCube (x := x) (z := y)).1 hy
  refine mem_inter.2 ⟨?_, mem_compl.2 (fun h ↦ ?_)⟩
  · by_contra hn
    exact (hg.outerReadingMargin hx y hn).not_ge (hd.trans
      (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right C.L_pos hi)))
  · rcases le_or_gt i (P.oldOrder n) with hih | hih
    · refine (mem_sdiff.1 hx).2 (mem_siteNbhd.2 ⟨y, h, ?_⟩)
      rw [dinf_comm]
      have hpos : 1 ≤ C.L ^ b.eMc := Nat.one_le_pow _ _ C.L_pos
      exact hd.trans (Nat.mul_le_mul (show 2 ≤ 4 * C.L ^ b.eMc + 1 by omega)
        (Nat.pow_le_pow_right C.L_pos hih))
    obtain ⟨j, hj⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [hj] at hxΩ hd
    have hd' : C.M * C.L ^ j ≤ dinf y x - 1 := by
      simpa only [Nat.add_sub_cancel] using
        A.h𝒳.distGE_chainNbhd_chainOldΩ_of_lt A.hL (j := j + 1) (by omega) y h x hxΩ
    have hL : 28 ≤ C.L := A.hL
    have he : 2 ≤ C.eM := le_trans (Nat.le_add_left 2 b.eMc) b.eMc_add_two_le
    have hM : 2 * C.L ≤ C.M :=
      (show 2 * C.L ≤ C.L ^ 2 from by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)).trans
        (Nat.pow_le_pow_right C.L_pos he)
    have hpos : 0 < C.M * C.L ^ j := Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
    rw [pow_succ', ← mul_assoc] at hd
    exact (Nat.not_lt_of_ge (hd.trans (Nat.mul_le_mul_right _ hM))) (by omega)

/-- **A site near an outer reading site lies in `W'`**: the sites within `2 L^j` of a reading site `x`
of the layer `j` of the old sequence.  For `j ≤ 1` they are within `4L ≤ M` of a site of `W`, or in `Ω₁`;
at the scales above one the separation of the old sequence keeps them in `Ω₁`. -/
theorem mem_linkSupport_of_mem_outerReadingSet {x y : Site C.size} (hx : x ∈ A.outerReadingSet)
    (hd : dinf y x ≤ 2 * C.L ^ (A.h𝒳.chainOldSeq A.hL).toDomSeq.sc x) : y ∈ ℓ.linkSupport := by
  obtain ⟨i, hi⟩ : ∃ i, i = (A.h𝒳.chainOldSeq A.hL).toDomSeq.sc x := ⟨_, rfl⟩
  have hxΩ : x ∈ (A.h𝒳.chainOldSeq A.hL).Ω i := hi ▸ (A.h𝒳.chainOldSeq A.hL).toDomSeq.mem_sc x
  rw [← hi] at hd
  have hL : 28 ≤ C.L := A.hL
  have he : 2 ≤ C.eM := le_trans (Nat.le_add_left 2 A.𝔫.toBoundaryParams.eMc) A.𝔫.toBoundaryParams.eMc_add_two_le
  have hM : 4 * C.L ≤ C.M :=
    (show 4 * C.L ≤ C.L ^ 2 from by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)).trans
      (Nat.pow_le_pow_right C.L_pos he)
  rcases le_or_gt i 1 with h | h
  · obtain ⟨l, hl, z, -, hzs, hzΩ, hxz⟩ := (mem_readingNbhd.1 (mem_sdiff.1 hx).1).1
    have hdL : dinf y x ≤ 2 * C.L := hd.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right C.L_pos h).trans_eq (pow_one _)))
    have hyz : dinf y z ≤ 2 * C.L + (C.L ^ l + 4) := (dinf_triangle y x z).trans (Nat.add_le_add hdL hxz)
    rcases le_or_gt l 1 with hl1 | hl1
    · refine ℓ.mem_linkSupport_of_dinf_le_of_mem_support (x := y) (y := z) hzs (hyz.trans ?_)
      have hl' : C.L ^ l ≤ C.L := (Nat.pow_le_pow_right C.L_pos hl1).trans_eq (pow_one _)
      omega
    obtain ⟨j, hj⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
    have hk : j < C.k := Nat.lt_of_succ_le ((hj.symm.le.trans hl).trans ℓ.ord_le)
    rw [hj] at hzΩ hyz
    have h1 : 1 ≤ C.L ^ j := Nat.one_le_pow _ _ C.L_pos
    have hLj : C.L ≤ C.L * C.L ^ j := Nat.le_mul_of_pos_right _ h1
    have hML : C.L * C.L ^ j ≤ C.M * C.L ^ j := Nat.mul_le_mul_right _ (by omega)
    have hyΩ : y ∈ ℓ.Ω j := by
      apply (ℓ.toDomainSeq.sep j (by omega) hk).mem_of_dinf_le (x := y) (y := z) (Nat.succ_pos _) hzΩ
      rw [pow_succ'] at hyz
      have h4 : 4 ≤ C.L * C.L ^ j := (show 4 ≤ C.L by omega).trans hLj
      have h5 : 2 * C.L + (C.L * C.L ^ j + 4) ≤ 4 * (C.M * C.L ^ j) := by omega
      have h6 : 4 * (C.M * C.L ^ j) ≤ 27 * C.M * C.L ^ j := by
        rw [mul_assoc 27]
        exact Nat.mul_le_mul_right _ (by norm_num)
      exact hyz.trans ((h5.trans h6).trans (Nat.le_succ _))
    exact ℓ.Ω_one_subset_linkSupport (by omega) (ℓ.toDomainSeq.Ω_anti (i := 1) (j := j) (by omega) hyΩ)
  obtain ⟨j, hj⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hin : i ≤ n := by
    by_contra! h'
    exact notMem_empty _ ((chainOldΩ_of_gt h').subset hxΩ)
  have hk : j < C.k := Nat.lt_of_succ_le ((hj.symm.le.trans hin).trans ℓ.ord_le)
  rw [hj] at hxΩ hd
  have hyΩ : y ∈ (A.h𝒳.chainOldSeq A.hL).Ω j := by
    apply ((A.h𝒳.chainOldSeq A.hL).sep j (by omega) hk).mem_of_dinf_le (x := y) (y := x)
      (Nat.succ_pos _) hxΩ
    rw [pow_succ', ← mul_assoc] at hd
    exact hd.trans ((Nat.mul_le_mul_right _ (show 2 * C.L ≤ 27 * C.M by omega)).trans
      (Nat.le_succ _))
  exact ℓ.Ω_one_subset_linkSupport (by omega) (A.h𝒳.chainOldΩ_one.subset
    ((A.h𝒳.chainOldSeq A.hL).Ω_anti (i := 1) (j := j) (by omega) hyΩ))

/-- The common cube is contained in the comparison support. -/
theorem IsPieceGeometry.outerPieceSupport (hg : A.IsPieceGeometry)
    {x : Site C.size} (hx : x ∈ A.outerReadingSet) :
    (A.h𝒳.thirdSetting A.𝔫.toBoundaryParams A.hL A.Y₁).D'.unitCube x ⊆
      A.Y₁ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.linkSupport) := by
  let D := (A.h𝒳.thirdSetting A.𝔫.toBoundaryParams A.hL A.Y₁).D'
  let i := D.toDomSeq.sc x
  have hxΩ : x ∈ ℓ.Ω i :=
    (A.h𝒳.thirdSetting A.𝔫.toBoundaryParams A.hL A.Y₁).Ω_subset i (D.toDomSeq.mem_sc x)
  have hi : i ≤ (A.h𝒳.chainOldSeq A.hL).toDomSeq.sc x :=
    ((A.h𝒳.chainOldSeq A.hL).toDomSeq.mem_iff x i).1 (A.h𝒳.Ω_subset_chainOldΩ i hxΩ)
  intro y hy
  have hd : dinf y x ≤ 2 * C.L ^ (A.h𝒳.chainOldSeq A.hL).toDomSeq.sc x :=
    ((D.mem_unitCube (x := x) (z := y)).1 hy).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos hi))
  have hmem : y ∈ A.Y₁ ∩ ℓ.chainOuterRegion P.toOperationParams 𝒳 :=
    hg.outerSecondDomain hx (((A.h𝒳.chainOldSeq A.hL).mem_unitCube (x := x) (z := y)).2 hd)
  exact mem_inter.2 ⟨(mem_inter.1 hmem).1, mem_inter.2 ⟨(mem_inter.1 hmem).2,
    mem_linkSupport_of_mem_outerReadingSet (A := A) (x := x) (y := y) hx hd⟩⟩

/-- The margins and the comparison of units used for the second flow
and the common comparison on every stage (`prop:chain-excess`). -/
theorem IsPieceGeometry.outerStageMargins (hg : A.IsPieceGeometry)
    {D : ℓ.ChainDomains} (hs : A.IsPieceStage D) :
    let b := A.𝔫.toBoundaryParams
    let Y₂ := (C.pi n ℓ.ord_le).unionSites D.Y₂
    let 𝔖 := A.h𝒳.secondSetting b A.hL Y₂
    let Dc := A.h𝒳.commonSeqOn b A.hL A.Y₁
    let T := A.Y₁ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.linkSupport)
    ∀ x ∈ A.outerReadingSet,
      (∀ μ, (μ, x) ∈ bondsIn T) ∧
      (∀ y, d1 x y ≤ C.L ^ 𝔖.D.toDomSeq.sc x → y ∈ 𝔖.Y) ∧
      Dc.toDomSeq.sc x ≤ 𝔖.D'.toDomSeq.sc x ∧
      Dc.unitCube x ⊆ T ∧ Dc.unitCube x ⊆ 𝔖.Y := by
  intro b Y₂ 𝔖 Dc T x hx
  have hsub : A.Y₁ ⊆ Y₂ := (hg.outerStageDomains (D := D) hs).2.1
  have hT : Dc.unitCube x ⊆ T := hg.outerPieceSupport (x := x) hx
  have hY {y : Site C.size} (hy : y ∈ A.Y₁ ∩ ℓ.chainOuterRegion P.toOperationParams 𝒳)
      (hyW : y ∈ ℓ.linkSupport) : y ∈ 𝔖.Y :=
    mem_inter.2 ⟨mem_sdiff.2 ⟨hsub (mem_inter.1 hy).1, mem_compl.1 (mem_inter.1 hy).2⟩, hyW⟩
  refine ⟨fun μ ↦ mem_bondsIn.2 ⟨hT (DomainSeq.self_mem_unitCube (D := Dc) x),
    hT (DomainSeq.add_unit_mem_unitCube (D := Dc) (x := x) μ)⟩, ?_, ?_, hT, ?_⟩
  · intro y hy
    have hd : dinf y x ≤ C.L ^ (A.h𝒳.chainOldSeq A.hL).toDomSeq.sc x :=
      (dinf_comm y x).trans_le ((dinf_le_d1 x y).trans hy)
    exact hY (hg.outerSecondDomain (x := x) hx (DomainSeq.mem_unitCube_of_dinf_le_succ
      (D := A.h𝒳.chainOldSeq A.hL) (x := x) (z := y) (hd.trans (Nat.le_succ _))))
      (mem_linkSupport_of_mem_outerReadingSet (A := A) (x := x) (y := y) hx
        (hd.trans (Nat.le_mul_of_pos_left _ two_pos)))
  · exact (𝔖.D'.toDomSeq.mem_iff x _).1
      (A.h𝒳.commonSeqOn_Ω_subset_outerSeqOn (Y := A.Y₁) (Y' := Y₂) b A.hL hsub _
        (Dc.toDomSeq.mem_sc x))
  · exact hT.trans fun _ hy ↦
      hY (mem_inter.2 ⟨(mem_inter.1 hy).1, (mem_inter.1 (mem_inter.1 hy).2).1⟩)
        (mem_inter.1 (mem_inter.1 hy).2).2

end CoreLean.WilsonLoop.Label.TermPieceChain

end
