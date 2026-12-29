module

public import CoreLean.SmallFieldBlocks

/-!
# The sites outside the determining set — `def:sequence`

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `def:sequence`: the determining set of a
sequence of domains is `𝐁 = ⨆_{j ≤ k} Γ_j` with the layers `Γ_j = Ω_j^{(j)} \ Ω_{j+1}`, and the
blocks `Δ(y) = B^j(y)`, `y ∈ 𝐁`, partition the fine lattice.  The domains may be empty (the remark
after `def:sequence`).  In upstream's model of the fine lattice (`Blocks.DomSeq`,
`SmallFieldBlocks.detB`), `𝐁` is the image of the block centre `bc`.  This file shows that `𝐁` is
the set of the fixed points of `bc`, and that a site lies outside `𝐁` if and only if `Ω_1`
contains a site: a block of scale `j ≥ 1` has `L^{4j} ≥ 2` sites, one of which is its centre.

## Main statements

* `SmallFieldBlocks.mem_detB_iff_bc_eq`, `SmallFieldBlocks.mem_detB_iff_inLat`: `y ∈ 𝐁` if and
  only if `bc(y) = y`, if and only if `y ∈ T^{(j(y))}`.
* `Blocks.dinf_cen_le`, `Blocks.dinf_cen_lt`: a point is within `(L^j - 1)/2` of the centre of its
  block of order `j`.
* `SmallFieldBlocks.dinf_bc_le`, `SmallFieldBlocks.dinf_bc_lt`: a site is within `(L^{j(x)} - 1)/2`
  of the centre of its block.
* `SmallFieldBlocks.card_Blk`: the block of a point of `𝐁` of scale `j` has `L^{4j}` sites.
* `SmallFieldBlocks.exists_mem_Blk_notMem_detB`: the block of a point of `𝐁` of scale `≥ 1`
  contains a site outside `𝐁`.
* `SmallFieldBlocks.exists_notMem_detB_iff`, `SmallFieldBlocks.detB_ne_univ_iff`: some site lies
  outside `𝐁` if and only if `Ω_1` contains a site; `SmallFieldBlocks.forall_mem_detB_iff`,
  `SmallFieldBlocks.detB_eq_univ_iff`: every site is a point of `𝐁` if and only if every site has
  the scale `0`, if and only if `Ω_1` contains no site.

## References

* Core, `def:sequence`, `eq:cells`.
-/

@[expose] public section

namespace CoreLean.Blocks

variable {N : ℕ} [NeZero N] {L : ℕ}

/-- **A point is within `(L^j - 1)/2` of the centre of its block of order `j`** (Core, `eq:cells`),
in the `ℓ^∞`-distance: `cd_sub_cen1_le` in each coordinate. -/
theorem dinf_cen_le (hL : Odd L) (j : ℕ) (x : Pt N) : dinf x (cen L j x) ≤ half L j :=
  Finset.sup_le fun ν _ ↦ cd_sub_cen1_le hL j (x ν)

/-- **A point is at a distance below `L^j` from the centre of its block of order `j`.** -/
theorem dinf_cen_lt (hL : Odd L) (j : ℕ) (x : Pt N) : dinf x (cen L j x) < L ^ j := by
  have := dinf_cen_le hL j x
  have := two_half_add_one hL j
  omega

end CoreLean.Blocks

namespace CoreLean.SmallFieldBlocks

open Blocks

variable {n : ℕ} [NeZero n] (S : DomSeq n)

/-- **A point of `T^{(j(y))}` is its own block centre.** -/
theorem bc_eq_self_of_inLat {y : Site n} (hy : InLat S.L (S.sc y) y) : bc S y = y :=
  funext fun ν ↦ (eq_cen1 S.L_odd (S.dvd_N (S.sc_le y)) (hy ν)
    (by rw [sub_self, cd_zero]; exact Nat.zero_le _)).symm

/-- **The block centre is idempotent**: `bc(bc(x)) = bc(x)`. -/
@[simp]
theorem bc_bc (x : Site n) : bc S (bc S x) = bc S x :=
  bc_eq_self_of_inLat S (inLat_bc (S := S) x)

/-- **A site is within `(L^{j(x)} - 1)/2` of the centre of its block** (Core, `eq:cells`), for
every sequence of domains.  Upstream states it for the sequences `SeqDom.toDomSeq`
(`WalkFamilies.dinf_bc_le`, with the strict form `WalkFamilies.dinf_bc_lt`). -/
theorem dinf_bc_le (x : Site n) : dinf x (bc S x) ≤ half S.L (S.sc x) :=
  dinf_cen_le S.L_odd _ x

/-- **A site is at a distance below `L^{j(x)}` from the centre of its block**, for every sequence
of domains (upstream's `WalkFamilies.dinf_bc_lt` for the sequences `SeqDom.toDomSeq`). -/
theorem dinf_bc_lt (x : Site n) : dinf x (bc S x) < S.L ^ S.sc x :=
  dinf_cen_lt S.L_odd _ x

/-- **`𝐁` is the set of the fixed points of the block centre.** -/
theorem mem_detB_iff_bc_eq (y : Site n) : y ∈ detB S ↔ bc S y = y := by
  refine ⟨fun hy ↦ ?_, fun h ↦ h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ y)⟩
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
  exact bc_bc S x

/-- **`y ∈ 𝐁` if and only if `y ∈ T^{(j(y))}`**, for any sequence of domains of the fine lattice
(upstream's `SeqDom.mem_detB_iff_inLat` for the walk sequences). -/
theorem mem_detB_iff_inLat (y : Site n) : y ∈ detB S ↔ InLat S.L (S.sc y) y :=
  ⟨fun hy ↦ (mem_detB_iff_bc_eq S y).1 hy ▸ inLat_bc (S := S) y,
    fun hy ↦ (mem_detB_iff_bc_eq S y).2 (bc_eq_self_of_inLat S hy)⟩

/-- **A block has `L^{4j}` sites**, `j` the scale of its point of `𝐁` (upstream's
`SFBounds.card_Blk` for the walk sequences). -/
theorem card_Blk {y : Site n} (hy : y ∈ detB S) :
    (Blk S (S.sc y) y).card = S.L ^ (4 * S.sc y) := by
  rw [Finset.card_eq_sum_ones, sum_Blk (S := S) _ (S.sc_le y) ((mem_detB_iff_inLat S y).1 hy),
    ← Finset.card_eq_sum_ones, DiscretePoincare.card_box, ← pow_mul, mul_comm]

/-- **A site of the scale `0` is a point of `𝐁`**: its block is the site itself. -/
theorem mem_detB_of_sc_eq_zero {x : Site n} (hx : S.sc x = 0) : x ∈ detB S :=
  (mem_detB_iff_inLat S x).2 fun ν ↦ ⟨(x ν).val, by simp [hx]⟩

/-- **The block of a point of `𝐁` of scale `≥ 1` contains a site outside `𝐁`**: it has
`L^{4j} ≥ 2` sites, all with the block centre `y`, and a point of `𝐁` is its own block centre. -/
theorem exists_mem_Blk_notMem_detB {y : Site n} (hy : y ∈ detB S) (h : 1 ≤ S.sc y) :
    ∃ x ∈ Blk S (S.sc y) y, x ∉ detB S := by
  have hcard : 1 < (Blk S (S.sc y) y).card := by
    rw [card_Blk S hy]
    exact Nat.one_lt_pow (by omega) (by have := S.three_le_L; omega)
  obtain ⟨x, hx, hxy⟩ := Finset.exists_mem_ne hcard y
  refine ⟨x, hx, fun hxB ↦ hxy ?_⟩
  have hby := (mem_detB_iff_bc_eq S y).1 hy
  have hbx : bc S x = bc S y := (fiber_eq S y x).2 (by rw [hby]; exact (Finset.mem_filter.1 hx).2)
  rw [← (mem_detB_iff_bc_eq S x).1 hxB, hbx, hby]

/-- **Some site lies outside `𝐁` if and only if `Ω_1` contains a site** (Core, `def:sequence`: the
domains may be empty, and then every block is a single site). -/
theorem exists_notMem_detB_iff : (∃ x, x ∉ detB S) ↔ (S.Ω 1).Nonempty := by
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, (S.mem_iff x 1).2 ?_⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  · by_contra h
    exact hx (mem_detB_of_sc_eq_zero S (by omega))
  · have h1 : 1 ≤ S.sc (bc S x) := (sc_bc S x).symm ▸ (S.mem_iff x 1).1 hx
    obtain ⟨x', -, hx'⟩ :=
      exists_mem_Blk_notMem_detB S (Finset.mem_image_of_mem _ (Finset.mem_univ x)) h1
    exact ⟨x', hx'⟩

/-- **Every site is a point of `𝐁` if and only if every site has the scale `0`.** -/
theorem forall_mem_detB_iff : (∀ x, x ∈ detB S) ↔ ∀ x, S.sc x = 0 := by
  refine ⟨fun h x ↦ ?_, fun h x ↦ mem_detB_of_sc_eq_zero S (h x)⟩
  by_contra hx
  obtain ⟨x', hx'⟩ := (exists_notMem_detB_iff S).2 ⟨x, (S.mem_iff x 1).2 (by omega)⟩
  exact hx' (h x')

/-- **`𝐁` is not the whole fine lattice if and only if `Ω_1` contains a site.** -/
theorem detB_ne_univ_iff : detB S ≠ Finset.univ ↔ (S.Ω 1).Nonempty := by
  rw [← exists_notMem_detB_iff, Ne, Finset.eq_univ_iff_forall, not_forall]

/-- **`𝐁` is the whole fine lattice if and only if `Ω_1` contains no site.** -/
theorem detB_eq_univ_iff : detB S = Finset.univ ↔ S.Ω 1 = ∅ := by
  rw [← not_iff_not, ← Ne, detB_ne_univ_iff, Set.nonempty_iff_ne_empty]

end CoreLean.SmallFieldBlocks
