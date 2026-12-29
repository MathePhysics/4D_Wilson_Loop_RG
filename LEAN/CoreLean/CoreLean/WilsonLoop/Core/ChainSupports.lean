module

public import CoreLean.WilsonLoop.Core.ChainSequences

/-!
# The supports of the sequences of the chain — `def:chain-members`, `lem:chain-sequences`(iii)

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:chain-members` and the remark after it)
takes the old and the cut sequence of the chain on the support `W` of the label and on `W⁺`, the new
sequence on `W⁺ ∪ 𝒵`, and the outer part of the cut sequence on `𝒴 ∩ W` (and `𝒴 ∩ W⁺`): "Since
`Ω''_1 = Ω_1` and `Ω^c_1 ⊂ Ω''_1`, the set `W` is a support of the old and of the cut sequence as
well", and "`𝒴 ∩ W` is a support of the outer part as well".  This file makes these sets supports of
`def:support` (`DomainSeq.Support`), from a support of the sequence of the label (for `W⁺`,
`Label.exists_support_toDomainSeq_eq_supportPlus`) and from the support `𝒴` of the outer part
(`Label.AreSmallOld.chainOuterSupport`), so that the theorems on a support
(`HasSupportBackgroundField`, `MinimiserConstants.IsMinimalOrbit`) apply to the members.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.Support.inter`: the intersection of two supports is a support.
* `CoreLean.WilsonLoop.DomainSeq.Support.union`: a support with a union of cubes and its collar
  added, as a support of a sequence whose first domain grows by these cubes.
* `CoreLean.WilsonLoop.Label.AreSmallOld.chainOldSupport`,
  `CoreLean.WilsonLoop.Label.AreSmallOld.chainCutSupport`: a support of the sequence of the label
  as a support of the old and of the cut sequence.
* `CoreLean.WilsonLoop.Label.AreSmallOld.chainOuterInterSupport`: `𝒴 ∩ W` as a support of the
  outer part, for a support `W` of the sequence of the label.
* `CoreLean.WilsonLoop.Label.AreSmallOld.chainNewUnionSupport`: `W ∪ 𝒵` and `W⁺ ∪ 𝒵` as supports
  of the new sequence, for a support `W` or `W⁺` of the sequence of the label.

## Main statements

* `CoreLean.WilsonLoop.Label.AreSmallOld.chainOldΩ_one`: `Ω''_1 = Ω_1`.
* `CoreLean.WilsonLoop.Label.AreSmallOld.chainCutSeq_Ω_one_subset`,
  `CoreLean.WilsonLoop.Label.AreSmallOld.chainOuterSeq_Ω_one_subset`: the first domains of the cut
  sequence and of its outer part lie in `Ω_1`.
* `CoreLean.WilsonLoop.Label.AreSmallOld.chainNewSeq_Ω_one_subset`,
  `CoreLean.WilsonLoop.Label.AreSmallOld.chainNewSeq_Ω_one`: the first domain of the new sequence
  lies in `Ω_1 ∪ 𝒵`, and is that set at the orders `n ≥ 1`.
* `CoreLean.WilsonLoop.Label.AreSmallOld.treatedRegion_inter_chainOuterRegion_subset_Ω_oldOrder`,
  `.treatedRegion_inter_chainOuterRegion_subset`: the part of `𝒵` outside `𝒲₂` lies in `Ω_h` and in
  `Ω_1`.
* `CoreLean.WilsonLoop.Label.AreSmallOld.mem_treatedRegion_or_mem_Λ`,
  `.mem_treatedRegion_or_mem_Λ_of_le`: the sites near `𝒵` lie in `𝒵` or in `Λ_n`.

## References

* Core, `def:chain-members` and the remark after it, `def:chain-sequences`(iii),
  `lem:chain-sequences`(i), (iii), `def:support`, `def:reduced-regions`,
  `def:treated-components`(iii), the proof of `lem:component-hypotheses`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-! ### Intersections of supports -/

namespace DomainSeq.Support

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {eM₁ : ℕ}
  {heM₁ : eM₁ ≤ S.mT + S.k} {R₂ : ℕ}

-- TODO(move): next to `DomainSeq.Support.mono` in `Core/SequenceSupport.lean`.
/-- **The intersection of two supports is a support** (Core, `def:support`): a union of cubes of
`π^{M₁}_0` which contains the collar of the width `R₂ M₁ a₁` about `Ω₁`, as both sets are. -/
def inter (W W' : D.Support eM₁ heM₁ R₂) : D.Support eM₁ heM₁ R₂ where
  sites := W.sites ∩ W'.sites
  isUnion := W.isUnion.inter W'.isUnion
  mem_of_dinf_le x y hy hxy :=
    mem_inter.2 ⟨W.mem_of_dinf_le x y hy hxy, W'.mem_of_dinf_le x y hy hxy⟩

@[simp]
theorem inter_sites (W W' : D.Support eM₁ heM₁ R₂) : (W.inter W').sites = W.sites ∩ W'.sites :=
  rfl

/-- **A support with a union of cubes added is a support of a sequence whose first domain grows by
these cubes** (Core, `def:support`): if `Z` is a union of cubes of `π^{M₁}_0`, the first domain of
`D'` lies in `Ω₁ ∪ Z`, and every site within `R₂ M₁ a₁` of `Z` lies in `W ∪ Z`, then `W ∪ Z` is a
support of `D'`. -/
def union (W : D.Support eM₁ heM₁ R₂) {e' : ℕ} {he' : e' ≤ S.mT} {R' : ℕ}
    {D' : DomainSeq S e' he' R'} {Z : Finset (Site S.size)} (hZ : (S.grid eM₁ heM₁).IsUnion Z)
    (hΩ : D'.Ω 1 ⊆ D.Ω 1 ∪ Z)
    (hcol : ∀ x y, y ∈ Z → Blocks.dinf x y ≤ R₂ * S.L ^ eM₁ * S.L → x ∈ W.sites ∪ Z) :
    D'.Support eM₁ heM₁ R₂ where
  sites := W.sites ∪ Z
  isUnion := W.isUnion.union hZ
  mem_of_dinf_le x y hy hxy := by
    rcases mem_union.1 (hΩ hy) with hy | hy
    · exact mem_union_left _ (W.mem_of_dinf_le x y hy hxy)
    · exact hcol x y hy hxy

@[simp]
theorem union_sites (W : D.Support eM₁ heM₁ R₂) {e' : ℕ} {he' : e' ≤ S.mT} {R' : ℕ}
    {D' : DomainSeq S e' he' R'} {Z : Finset (Site S.size)} (hZ : (S.grid eM₁ heM₁).IsUnion Z)
    (hΩ : D'.Ω 1 ⊆ D.Ω 1 ∪ Z)
    (hcol : ∀ x y, y ∈ Z → Blocks.dinf x y ≤ R₂ * S.L ^ eM₁ * S.L → x ∈ W.sites ∪ Z) :
    (W.union hZ hΩ hcol).sites = W.sites ∪ Z :=
  rfl

end DomainSeq.Support

/-! ### The first domains of the sequences of the chain -/

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

namespace AreSmallOld

variable (h𝒳 : ℓ.AreSmallOld P 𝒳)
include h𝒳

/-- **`Ω''_1 = Ω_1`** (Core, `def:reduced-regions`, where `h ≥ 1`; the remark after
`def:chain-members`): with no treated component the old sequence is the sequence of the label,
and otherwise the old order `h` of the components is at least `1`
(`OperationParams.IsActive.one_le_oldOrder`). -/
theorem chainOldΩ_one : ℓ.chainOldΩ P 𝒳 1 = ℓ.Ω 1 := by
  rcases 𝒳.eq_empty_or_nonempty with rfl | ⟨X, hX⟩
  · simp [chainOldΩ, treatedRegion]
  · exact chainOldΩ_of_le_oldOrder (h𝒳 X hX).isActive.one_le_oldOrder

variable {eMc M₁ : ℕ} (hL : 28 ≤ C.L) (hM₁ : M₁ ≤ C.L ^ eMc) (heMc : eMc + 2 ≤ C.eM)

/-- **The first domain of the cut sequence lies in `Ω_1`** (Core, `lem:chain-sequences`(i):
`Ω^c_1 ⊂ Ω''_1 = Ω_1`). -/
theorem chainCutSeq_Ω_one_subset : (h𝒳.chainCutSeq hL M₁ hM₁ heMc).Ω 1 ⊆ ℓ.Ω 1 := by
  rw [chainCutSeq_Ω, ← h𝒳.chainOldΩ_one]
  exact chainCutΩ_subset_chainOldΩ 1

/-- **The first domain of the outer part lies in `Ω_1`** (Core): it is `Ω^c_1 ∩ 𝒴`
(`def:chain-sequences`(iii)), and `Ω^c_1 ⊂ Ω''_1 = Ω_1` (`lem:chain-sequences`(i)). -/
theorem chainOuterSeq_Ω_one_subset : (h𝒳.chainOuterSeq hL M₁ hM₁ heMc).Ω 1 ⊆ ℓ.Ω 1 := by
  rw [h𝒳.chainOuterSeq_Ω hL hM₁ heMc le_rfl, ← h𝒳.chainOldΩ_one]
  exact inter_subset_left.trans (chainCutΩ_subset_chainOldΩ 1)

/-- **The first domain of the new sequence lies in `Ω_1 ∪ 𝒵`** (Core, `def:chain-sequences`(i):
`Ω^n_1 = Ω''_1 ∪ 𝒵` and `Ω''_1 = Ω_1`). -/
theorem chainNewSeq_Ω_one_subset : (h𝒳.chainNewSeq hL).Ω 1 ⊆ ℓ.Ω 1 ∪ ℓ.treatedRegion 𝒳 := by
  rw [chainNewSeq_Ω, chainNewΩ, ← h𝒳.chainOldΩ_one]
  split_ifs
  · exact Subset.rfl
  · exact empty_subset _

/-- **The first domain of the new sequence is `Ω_1 ∪ 𝒵`** (Core, `def:chain-sequences`(i):
`Ω^n_1 = Ω''_1 ∪ 𝒵` and `Ω''_1 = Ω_1`), at the orders `n ≥ 1`. -/
theorem chainNewSeq_Ω_one (hn : 1 ≤ n) :
    (h𝒳.chainNewSeq hL).Ω 1 = ℓ.Ω 1 ∪ ℓ.treatedRegion 𝒳 := by
  rw [chainNewSeq_Ω, chainNewΩ, ite_eq_left_of_eq_true _ _ (eq_true hn), h𝒳.chainOldΩ_one]

/-- **The part of `𝒵` outside `Ω_1` lies in `𝒲₀`** (Core, `def:treated-components`(iii) and
`def:label`): a site of a treated component `X` outside `Ω_1` lies in `Z_1 ⊂ Z_h`
(`Λ_1 ⊂ Ω_1`, `h ≥ 1`), hence in `Z_h ∩ X ⊂ W_h`. -/
theorem treatedRegion_sdiff_Ω_one_subset :
    ℓ.treatedRegion 𝒳 \ ℓ.Ω 1 ⊆ ℓ.chainNbhd P 𝒳 0 := fun x hx ↦ by
  obtain ⟨hxZ, hΩ⟩ := mem_sdiff.1 hx
  obtain ⟨X, hX, hxX⟩ := mem_treatedRegion.1 hxZ
  have hZ : x ∈ ℓ.Z (P.oldOrder n) :=
    ℓ.Z_mono (h𝒳 X hX).isActive.one_le_oldOrder
      (ℓ.compl_Ω_subset_Z 1 (mem_compl.2 hΩ))
  exact mem_chainNbhd.2
    ⟨X, hX, inter_Z_subset_oldNbhd (h𝒳 X hX).oldOrder_lt 0 (mem_inter.2 ⟨hZ, hxX⟩)⟩

/-- **The part of `𝒵` outside `𝒲₂` lies in `Ω_h`**, `h` the order of the old sequence (Core,
`def:treated-components`(iii)): a site of a treated component `X` outside `Ω_h` lies in
`W_h ⊂ W_h^{∼2}`. -/
theorem treatedRegion_inter_chainOuterRegion_subset_Ω_oldOrder :
    ℓ.treatedRegion 𝒳 ∩ ℓ.chainOuterRegion P 𝒳 ⊆ ℓ.Ω (P.oldOrder n) := fun x hx ↦ by
  obtain ⟨hxZ, hxY⟩ := mem_inter.1 hx
  obtain ⟨X, hX, hxX⟩ := mem_treatedRegion.1 hxZ
  by_contra hΩ
  exact mem_compl.1 hxY (mem_chainNbhd.2 ⟨X, hX, oldNbhd_mono (Nat.zero_le 2)
    ((h𝒳 X hX).sdiff_Ω_oldOrder_subset (mem_sdiff.2 ⟨hxX, hΩ⟩))⟩)

/-- The part of `𝒵` outside `𝒲₂` lies in `Ω_1` (Core, `def:label`): `Ω_h ⊂ Ω_1`, as `h ≥ 1`. -/
theorem treatedRegion_inter_chainOuterRegion_subset :
    ℓ.treatedRegion 𝒳 ∩ ℓ.chainOuterRegion P 𝒳 ⊆ ℓ.Ω 1 := fun x hx ↦ by
  obtain ⟨X, hX, -⟩ := mem_treatedRegion.1 (mem_inter.1 hx).1
  exact ℓ.toDomainSeq.Ω_anti (h𝒳 X hX).isActive.one_le_oldOrder
    (h𝒳.treatedRegion_inter_chainOuterRegion_subset_Ω_oldOrder hx)

/-- **The sites near `𝒵` lie in `𝒵` or in `Λ_n`** (Core, the proof of `lem:component-hypotheses`:
"the points of the complement of `X` near `X` lie in `Λ_n ⊂ Ω_n`"): a treated component has the
distance `M R_n a_n` from the rest of `Z_n = Λ_nᶜ` (`IsSmallOld.distGE_Z_sdiff`), so a site within
that distance of `𝒵` and outside `𝒵` lies in `Λ_n`. -/
theorem mem_treatedRegion_or_mem_Λ {x y : Site C.size} (hy : y ∈ ℓ.treatedRegion 𝒳)
    (hxy : Blocks.dinf x y ≤ C.M * C.R n * C.L ^ n) : x ∈ ℓ.treatedRegion 𝒳 ∨ x ∈ ℓ.Λ n := by
  by_contra! h
  obtain ⟨X, hX, hyX⟩ := mem_treatedRegion.1 hy
  have hxZ : x ∈ ℓ.Z n \ (C.pi n ℓ.ord_le).unionSites X := by
    refine mem_sdiff.2 ⟨by simpa [Z] using h.2, fun hx ↦ h.1 ?_⟩
    exact unionSites_subset_treatedRegion hX hx
  have := (h𝒳 X hX).distGE_Z_sdiff y hyX x hxZ
  rw [Blocks.dinf_comm] at hxy
  have : 0 < Blocks.dinf y x := by
    rw [Blocks.dinf_pos]
    rintro rfl
    exact (mem_sdiff.1 hxZ).2 hyX
  omega

/-- **The sites within `M a₁` of `𝒵` lie in `𝒵` or in `Λ_n`** (`mem_treatedRegion_or_mem_Λ`): the
treated components are of the order `n ≥ 1`, and `M L ≤ M R_n L^n`. -/
theorem mem_treatedRegion_or_mem_Λ_of_le {x y : Site C.size} (hy : y ∈ ℓ.treatedRegion 𝒳)
    (hxy : Blocks.dinf x y ≤ C.M * C.L) : x ∈ ℓ.treatedRegion 𝒳 ∨ x ∈ ℓ.Λ n := by
  obtain ⟨X, hX, -⟩ := mem_treatedRegion.1 hy
  have hn : 1 ≤ n := Nat.one_le_of_lt (h𝒳 X hX).oldOrder_lt
  have hL₀ := C.L_pos
  have hR : 1 ≤ C.R n := Nat.one_le_pow _ _ hL₀
  have hLn : C.L ≤ C.L ^ n := by
    calc C.L = C.L ^ 1 := (pow_one _).symm
      _ ≤ C.L ^ n := Nat.pow_le_pow_right hL₀ hn
  refine h𝒳.mem_treatedRegion_or_mem_Λ hy (hxy.trans ?_)
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (hLn.trans (Nat.le_mul_of_pos_left _ hR))

/-! ### The supports -/

variable {eM₁ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k} {R₂ : ℕ}

/-- **A support of the sequence of the label is one of the old sequence** (Core, the remark after
`def:chain-members`: "since `Ω''_1 = Ω_1` … the set `W` is a support of the old … sequence"),
with the same sites. -/
def chainOldSupport (W : ℓ.toDomainSeq.Support eM₁ heM₁ R₂) :
    (h𝒳.chainOldSeq hL).Support eM₁ heM₁ R₂ :=
  W.ofΩOneSubset (by rw [chainOldSeq_Ω, h𝒳.chainOldΩ_one]; rfl)

@[simp]
theorem chainOldSupport_sites (W : ℓ.toDomainSeq.Support eM₁ heM₁ R₂) :
    (h𝒳.chainOldSupport hL W).sites = W.sites :=
  rfl

/-- **A support of the sequence of the label is one of the cut sequence** (Core, the remark after
`def:chain-members`: "since `Ω''_1 = Ω_1` and `Ω^c_1 ⊂ Ω''_1` … the set `W` is a support of the
… cut sequence as well"), with the same sites. -/
def chainCutSupport (W : ℓ.toDomainSeq.Support eM₁ heM₁ R₂) :
    (h𝒳.chainCutSeq hL M₁ hM₁ heMc).Support eM₁ heM₁ R₂ :=
  W.ofΩOneSubset (h𝒳.chainCutSeq_Ω_one_subset hL hM₁ heMc)

@[simp]
theorem chainCutSupport_sites (W : ℓ.toDomainSeq.Support eM₁ heM₁ R₂) :
    (h𝒳.chainCutSupport hL hM₁ heMc W).sites = W.sites :=
  rfl

/-- **`𝒴 ∩ W` is a support of the outer part** (Core, the remark after `def:chain-members`:
"`𝒴 ∩ W` is a support of the outer part as well"), for a support `W` of the sequence of the label
(`W` or `W⁺`), under the conditions of `chainOuterSupport` (`M₁ ≥ 1`, `M₁ ≤ M`, `R₂ M₁ ≤ M_c`):
the intersection of the support `𝒴` of the outer part (`lem:chain-sequences`(iii)) and of `W`, a
support of the outer part since its first domain lies in `Ω_1`. -/
def chainOuterInterSupport (hM₁pos : 0 < M₁) (he₁ : eM₁ ≤ C.eM)
    (hR₂ : R₂ * C.L ^ eM₁ ≤ C.L ^ eMc) (W : ℓ.toDomainSeq.Support eM₁ heM₁ R₂) :
    (h𝒳.chainOuterSeq hL M₁ hM₁ heMc).Support eM₁ heM₁ R₂ :=
  (h𝒳.chainOuterSupport hL hM₁ heMc hM₁pos he₁ hR₂).inter
    (W.ofΩOneSubset (h𝒳.chainOuterSeq_Ω_one_subset hL hM₁ heMc))

@[simp]
theorem chainOuterInterSupport_sites (hM₁pos : 0 < M₁) (he₁ : eM₁ ≤ C.eM)
    (hR₂ : R₂ * C.L ^ eM₁ ≤ C.L ^ eMc) (W : ℓ.toDomainSeq.Support eM₁ heM₁ R₂) :
    (h𝒳.chainOuterInterSupport hL hM₁ heMc hM₁pos he₁ hR₂ W).sites =
      ℓ.chainOuterRegion P 𝒳 ∩ W.sites :=
  rfl

/-- **`W ∪ 𝒵` and `W⁺ ∪ 𝒵` are supports of the new sequence** (Core, `def:chain-members`: "the
new sequence on the union of this support and of `𝒵`, on which its data is given"), for a support
`W` of the sequence of the label (`W`, or `W⁺`, `Label.exists_support_toDomainSeq_eq_supportPlus`;
the identity (ii) of the chain is formed on `W ∪ 𝒵`), when
`R₂ M₁ ≤ M` (as `R₂ M₁ ≤ M_c ≤ M`) and `M₁ ≤ M`: the first domain of the new sequence is `Ω_1 ∪ 𝒵`
(`chainNewSeq_Ω_one_subset`), `𝒵` is a union of cubes of `π_n` and so of `π^{M₁}_0`, and a site
within `R₂ M₁ a₁ ≤ M R_n a_n` of `𝒵` lies in `𝒵` or in `Λ_n ⊂ Ω_n ⊂ Ω_1 ⊂ W`
(`mem_treatedRegion_or_mem_Λ`). -/
def chainNewUnionSupport (he₁ : eM₁ ≤ C.eM) (hR₂ : R₂ * C.L ^ eM₁ ≤ C.M)
    (W : ℓ.toDomainSeq.Support eM₁ heM₁ R₂) : (h𝒳.chainNewSeq hL).Support eM₁ heM₁ R₂ :=
  W.union ((ℓ.isUnion_treatedRegion 𝒳).of_dvd (by
      rw [CubeSystem.pi_side, CubeSystem.M, ← pow_add]
      exact pow_dvd_pow _ (he₁.trans (Nat.le_add_right _ _))))
    (h𝒳.chainNewSeq_Ω_one_subset hL) fun x y hy hxy ↦ by
    obtain ⟨X, hX, -⟩ := mem_treatedRegion.1 hy
    have hn : 1 ≤ n := Nat.one_le_of_lt (h𝒳 X hX).oldOrder_lt
    rcases h𝒳.mem_treatedRegion_or_mem_Λ_of_le hy (hxy.trans (Nat.mul_le_mul_right _ hR₂))
      with h | h
    · exact mem_union_right _ h
    · exact mem_union_left _
        (W.Ω_one_subset (ℓ.toDomainSeq.Ω_anti hn (ℓ.Λ_subset_Ω n h)))

@[simp]
theorem chainNewUnionSupport_sites (he₁ : eM₁ ≤ C.eM) (hR₂ : R₂ * C.L ^ eM₁ ≤ C.M)
    (W : ℓ.toDomainSeq.Support eM₁ heM₁ R₂) :
    (h𝒳.chainNewUnionSupport hL he₁ hR₂ W).sites = W.sites ∪ ℓ.treatedRegion 𝒳 :=
  rfl

end AreSmallOld

end Label

end WilsonLoop

end CoreLean
