module

public import CoreLean.WilsonLoop.Core.TermPieceChain
public import CoreLean.WilsonLoop.Core.ChainSecondSetting
public import CoreLean.WilsonLoop.Core.ExplicitConditionsTransport
public import CoreLean.WilsonLoop.Core.BaseNeighbourhoodSites

/-!
# The outer reading set of a piece

Core, `def:term-pieces`, `eq:third-sequence` and `prop:third-pair`.
The finer grid gives the margin towards the exterior of the first domain.
Towards the cut we use the region where the outer representative is read.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.Label.TermPieceChain

open Blocks Cubes Lattices SeqDom

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {A : TermPieceChain ℓ G P 𝒳}

/-- The radius of the reading neighbourhood around the sites of the layer `i`: `6M_c` units of the next layer, and of the last one for `i = n`. It contains the ball of the radius `a_i + 4a_0`, which the conditions on the reading domain can read, and a region on
which the current of a minimal configuration at a site within `4a_{i-1}` of the reading domain is determined. -/
def readingRadius (A : TermPieceChain ℓ G P 𝒳) (i : ℕ) : ℕ := 6 * C.L ^ A.𝔫.toBoundaryParams.eMc * C.L ^ min (i + 1) n

theorem le_readingRadius (A : TermPieceChain ℓ G P 𝒳) {i : ℕ} (hi : i ≤ n) : C.L ^ i + 4 ≤ A.readingRadius i := by
  have h₁ : 1 ≤ C.L ^ A.𝔫.toBoundaryParams.eMc := Nat.one_le_pow _ _ C.L_pos
  have h₂ : C.L ^ i ≤ C.L ^ min (i + 1) n := Nat.pow_le_pow_right C.L_pos (le_min (Nat.le_succ i) hi)
  have h₃ : 1 ≤ C.L ^ i := Nat.one_le_pow _ _ C.L_pos
  have h₄ : 6 * C.L ^ min (i + 1) n ≤ 6 * C.L ^ A.𝔫.toBoundaryParams.eMc * C.L ^ min (i + 1) n := Nat.mul_le_mul_right _ (by omega)
  unfold readingRadius
  omega

theorem readingRadius_le (A : TermPieceChain ℓ G P 𝒳) (i : ℕ) : A.readingRadius i ≤ 6 * C.L ^ A.𝔫.toBoundaryParams.eMc * C.L ^ n :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos (min_le_right _ _))

/-- The sites around the reading domain on which the third configuration is compared with the gauge field of the argument: the ball of the radius `readingRadius i` around every site of the
reading domain in the domain `Ω_i` of the label, inside the support of the pair. The gluing in `prop:third-pair` reads both representations there. -/
def readingNbhd (A : TermPieceChain ℓ G P 𝒳) : Finset (Site C.size) :=
  ((range (n + 1)).biUnion fun i ↦ siteNbhd (((C.pi n ℓ.ord_le).unionSites (pieceBase (fun B : 𝒳 ↦ B.val) A.D) ∩ ℓ.support) ∩ ℓ.Ω i) (A.readingRadius i)) ∩
    (ℓ.support ∪ ℓ.treatedRegion 𝒳)

theorem mem_readingNbhd {A : TermPieceChain ℓ G P 𝒳} {y : Site C.size} : y ∈ A.readingNbhd ↔ (∃ i ≤ n, ∃ x ∈ (C.pi n ℓ.ord_le).unionSites (pieceBase (fun B : 𝒳 ↦ B.val) A.D),
    x ∈ ℓ.support ∧ x ∈ ℓ.Ω i ∧ dinf y x ≤ A.readingRadius i) ∧ y ∈ ℓ.support ∪ ℓ.treatedRegion 𝒳 := by
  rw [readingNbhd, mem_inter]
  simp only [mem_biUnion, mem_range, Nat.lt_succ_iff, mem_siteNbhd, mem_inter, and_assoc]

/-- The part of the reading neighbourhood outside the strip of width `(4M_c + 1)a_h` around the second neighbourhoods, where
the sequence of the third link has the layers of the label. The overlap in `prop:third-pair` begins at the distance `5M_c a_h`. -/
def outerReadingSet (A : TermPieceChain ℓ G P 𝒳) : Finset (Site C.size) :=
  A.readingNbhd \ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
    ((4 * C.L ^ A.𝔫.toBoundaryParams.eMc + 1) * C.L ^ P.oldOrder n)

/-- On the neighbourhood of the reading set the extra layer of the finer grid gives more than the
depth of the minimal sequence, including a margin of two units of order `n`
(`def:term-pieces`). -/
theorem IsPieceGeometry.readingMargin (hg : A.IsPieceGeometry)
    {y : Site C.size} (hy : y ∈ A.readingNbhd) :
    ∀ z ∉ A.Y₁, (4 * C.L ^ A.𝔫.toBoundaryParams.eMc + 2) * C.L ^ n < dinf z y := by
  let e := A.𝔫.toBoundaryParams.eMc
  have he : e + 2 ≤ C.eM := A.𝔫.toBoundaryParams.eMc_add_two_le
  have hL : 28 ≤ C.L := A.hL
  have hp : 1 ≤ C.L ^ e := Nat.one_le_pow _ _ C.L_pos
  have hside : 10 * C.L ^ e + 2 ≤ C.L ^ (C.eM - 1) := by
    refine le_trans ?_ (Nat.pow_le_pow_right C.L_pos (show e + 1 ≤ C.eM - 1 by omega))
    rw [pow_succ]
    exact le_trans (by omega : 10 * C.L ^ e + 2 ≤ C.L ^ e * 28) (Nat.mul_le_mul_left _ hL)
  intro z hz
  by_contra! hzy
  apply hz
  apply hg.layer
  apply (C.grid (C.eM - 1 + n) (C.eM_sub_one_add_le ℓ.ord_le)).siteNbhd_subset_enlargeSites
    1 ((C.pi n ℓ.ord_le).unionSites (pieceBase (fun B : 𝒳 ↦ B.val) A.D))
  obtain ⟨i, hi, x, hx, -, -, hyx⟩ := (mem_readingNbhd.1 hy).1
  refine mem_siteNbhd.2 ⟨x, hx, ?_⟩
  rw [mul_one, Scales.grid_side, pow_add]
  refine le_trans ?_ (Nat.mul_le_mul_right _ hside)
  have hr : dinf y x ≤ 6 * C.L ^ e * C.L ^ n := hyx.trans (A.readingRadius_le i)
  refine (dinf_triangle z y x).trans ((Nat.add_le_add hzy hr).trans_eq ?_)
  ring

/-- The margin on the outer reading set (`def:term-pieces`). -/
theorem IsPieceGeometry.outerReadingMargin (hg : A.IsPieceGeometry)
    {y : Site C.size} (hy : y ∈ A.outerReadingSet) :
    ∀ z ∉ A.Y₁, (4 * C.L ^ A.𝔫.toBoundaryParams.eMc + 2) * C.L ^ n < dinf z y :=
  hg.readingMargin (mem_sdiff.1 hy).1

/-- The localised common sequence contains the domains of the old label at
every site of the outer part and at its neighbours (`eq:third-sequence`). -/
theorem IsPieceGeometry.outerPieceDomain (hg : A.IsPieceGeometry)
    {x y : Site C.size} (hy : y ∈ A.outerReadingSet) (hd : dinf x y ≤ 1)
    {i : ℕ} (hi : i ≤ n) (hx : x ∈ ℓ.Ω i) :
    x ∈ ((A.h𝒳.thirdSetting A.𝔫.toBoundaryParams A.hL A.Y₁).D').Ω i := by
  let b := A.𝔫.toBoundaryParams
  have hL : 11 ≤ C.L := le_trans (by decide : 11 ≤ 28) A.hL
  have hp : 1 ≤ C.L ^ n := Nat.one_le_pow _ _ C.L_pos
  have hY : x ∈ minimalDomain C.toScales b.eMc b.M₁ A.Y₁ i :=
    CubeSystem.mem_minimalDomain_of_le_dinf (C := C) (n := n) (eMc := b.eMc)
      (M₁ := b.M₁) (Y' := A.Y₁) (x := x) (y := y) (m := i)
      hL b.M₁_le b.eMc_add_two_le ℓ.ord_le (hg.outerReadingMargin hy) (by omega) hi
  change x ∈ cutΩ C.toScales b.eMc b.M₁ ℓ.Ω (ℓ.chainOuterRegion P.toOperationParams 𝒳)
    ∅ (P.oldOrder n) i ∩ minimalΩ C.toScales b.eMc b.M₁ A.Y₁ n i
  rw [minimalΩ_of_le (S := C.toScales) (eMc := b.eMc) (M₁ := b.M₁) (X := A.Y₁) hi]
  refine mem_inter.2 ⟨?_, hY⟩
  unfold cutΩ
  split_ifs with hih
  · refine mem_inter.2 ⟨hx, mem_union_left _ ?_⟩
    by_contra hm
    have hfit : b.eMc + i ≤ C.mT + C.k := Nat.add_le_add b.heMc (hi.trans ℓ.ord_le)
    obtain ⟨z, hz, hzx⟩ : ∃ z ∈ (ℓ.chainOuterRegion P.toOperationParams 𝒳)ᶜ,
        dinf z x ≤ 4 * C.L ^ b.eMc * C.L ^ P.oldOrder n :=
      exists_dinf_le_four_mul_of_notMem_minimalDomain (S := C.toScales)
        (eMc := b.eMc) (M₁ := b.M₁) (m := i) (p := P.oldOrder n)
        (X := ℓ.chainOuterRegion P.toOperationParams 𝒳) (x := x) hL b.M₁_le hih hfit hm
    rw [chainOuterRegion, compl_compl] at hz
    refine (mem_sdiff.1 hy).2 (mem_siteNbhd.2 ⟨z, hz, ?_⟩)
    rw [dinf_comm]
    have hp' : 1 ≤ C.L ^ P.oldOrder n := Nat.one_le_pow _ _ C.L_pos
    change dinf z y ≤ (4 * C.L ^ b.eMc + 1) * C.L ^ P.oldOrder n
    rw [add_mul, one_mul]
    exact (dinf_triangle z x y).trans (by omega)
  · exact hx

/-- The comparison of the domains on the torus for `rootBases`. A point of
two closed fine cells may have two different centres. Their distance is at
most one lattice spacing. -/
theorem IsPieceGeometry.outerReadingDomains (hg : A.IsPieceGeometry)
    {R : ℕ} [NeZero R] (D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R)
    {Ω : ℕ → Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))}
    {Y : Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))}
    (hΩ : ∀ l, Ω l = C.toScales.toTorus (ℓ.Ω l))
    (hY : Y = C.toScales.toTorus A.outerReadingSet) :
    ∀ l ≤ n, Ω l ∩ Y ⊆ ((A.h𝒳.thirdSetting A.𝔫.toBoundaryParams A.hL A.Y₁).D').toSeqDom.Ω l := by
  intro l hl z hz
  rw [hΩ l, hY] at hz
  obtain ⟨x, hx, hxz⟩ : ∃ x ∈ ℓ.Ω l, z ∈ Δ C.L C.k C.mT 0 (C.emb x) :=
    (Scales.mem_toTorus (S := C.toScales) (X := ℓ.Ω l) (z := z)).1 hz.1
  obtain ⟨y, hy, hyz⟩ : ∃ y ∈ A.outerReadingSet, z ∈ Δ C.L C.k C.mT 0 (C.emb y) :=
    (Scales.mem_toTorus (S := C.toScales) (X := A.outerReadingSet) (z := z)).1 hz.2
  have hd : dinf x y ≤ 1 := by
    refine Scales.dinf_le_of_dist_le (S := C.toScales) (x := x) (y := y) (d := 1)
      (z := z) hyz ?_
    rw [Nat.cast_one, one_mul]
    exact (Scales.dist_emb_le_of_mem_Δ_zero (S := C.toScales) (x := x) (z := z) hxz).trans
      (half_le_self (eta_pos C.L_pos).le)
  exact (Scales.mem_toTorus (S := C.toScales)
    (X := ((A.h𝒳.thirdSetting A.𝔫.toBoundaryParams A.hL A.Y₁).D').Ω l) (z := z)).2
    ⟨x, hg.outerPieceDomain (x := x) (y := y) (i := l) hy hd hl hx, hxz⟩

/-- The indices in the excess and Hölder allowances (`eq:excess-hypothesis`).
On the outer part the common index is the index of the old label. -/
theorem IsPieceGeometry.outerPieceScales (hg : A.IsPieceGeometry)
    {R : ℕ} [NeZero R] (D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R)
    {Ω : ℕ → Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))}
    (hΩ : ∀ l, Ω l = C.toScales.toTorus ((A.h𝒳.chainNewSeq A.hL).Ω l))
    {x : Site C.size} (hx : x ∈ A.outerReadingSet) {i m : ℕ} (hi : i ≤ n)
    (hil : x ∈ layerOf ℓ.Ω n A.outerReadingSet i)
    (hm : InLayer D₀.toSeqDom Ω n m (x.cast D₀.size_eq_N0)) :
    i = ((A.h𝒳.thirdSetting A.𝔫.toBoundaryParams A.hL A.Y₁).D').toDomSeq.sc x ∧ i ≤ m := by
  let D := (A.h𝒳.thirdSetting A.𝔫.toBoundaryParams A.hL A.Y₁).D'
  have hxΩ : x ∈ ℓ.Ω i := (mem_inter.1 (layerOf_subset_inter ℓ.Ω A.outerReadingSet hi hil)).2
  have hsub (j : ℕ) : D.Ω j ⊆ ℓ.Ω j :=
    (A.h𝒳.thirdSetting A.𝔫.toBoundaryParams A.hL A.Y₁).Ω_subset j
  have hsc : i ≤ D.toDomSeq.sc x := (D.toDomSeq.mem_iff x i).1
    (hg.outerPieceDomain (x := x) (y := x) (i := i) hx (by simp) hi hxΩ)
  refine ⟨Nat.le_antisymm hsc ?_, ?_⟩
  · by_contra! h
    have hs : x ∈ ℓ.Ω (i + 1) := hsub _ ((D.toDomSeq.mem_iff x (i + 1)).2 h)
    rcases hi.lt_or_eq with hlt | rfl
    · rw [layerOf_of_lt ℓ.Ω A.outerReadingSet hlt] at hil
      exact (mem_sdiff.1 (mem_inter.1 hil).2).2 hs
    · rw [ℓ.Ω_of_lt _ (Nat.lt_succ_self _)] at hs
      exact notMem_empty _ hs
  · by_contra! h
    have hn : m < n := h.trans_le hi
    apply hm.notMem hn
    rw [hΩ]
    apply (D₀.ef_cast_mem_toTorus_iff (Y := (A.h𝒳.chainNewSeq A.hL).Ω (m + 1)) (x := x)).2
    exact (A.h𝒳.chainNewSeq A.hL).Ω_anti (i := m + 1) (j := i) h
      (chainOldΩ_subset_chainNewΩ (ℓ := ℓ) (P := P.toOperationParams) (𝒳 := 𝒳) i
        (A.h𝒳.Ω_subset_chainOldΩ i hxΩ))

end CoreLean.WilsonLoop.Label.TermPieceChain

end
