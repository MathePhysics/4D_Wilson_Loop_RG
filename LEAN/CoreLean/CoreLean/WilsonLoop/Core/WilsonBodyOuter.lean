module

public import CoreLean.WilsonLoop.Core.WilsonTailUniform

/-!
# The Wilson action in the body of a component outside its inner part — `prop:lumped-real`

The lumped term of a small old component `X` contains, besides the Wilson part `𝖶_X`, the terms
`-A(g''(·)⁻²χ_Δ, c₁) + g_n⁻² A(χ_Δ, c₃^full)` of the cubes `Δ` of `π_n` outside the inner part `X^∼`
with `Δ^∼ ⊂ 𝖻_X` (`def:left-behind`(K4)).  This file bounds their sum, the number `ω'_T` in the
proof of `prop:lumped-real` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`).

The Core refers to the bracket (4) of `lem:wilson-tail`.  That bracket needs a distance of order
`M R_n a_n` from the plaquettes to the complement of `𝖻_X`, and a cube of (K4) has the distance
`M a_n` only.  So the bonds of the layers `i < n` of the sequence localised to `𝖻_X`, which lie near
the complement (the *outer bonds*), can be near the plaquettes.  At these bonds the data of `c₁` are
those of the chain, and those of `c₃^full` the averages of the pair.  The size `b_out` of their
difference is a parameter here, which `Core/WilsonBodyOuterData.lean` bounds.  It enters the bound
linearly, without the exponential factor.

## Main definitions

* `CoreLean.WilsonLoop.Label.IsBodySeq`: the sequences of the links of the body.
* `CoreLean.WilsonLoop.Label.bodyOuterSeq`: the common sequence of two configurations of the body
  off `X^{∼-2}`.

## Main statements

* `CoreLean.WilsonLoop.Label.AreSmallOld.bodyDomain_sdiff_subset_chainOuterRegion`: the body off
  `X^{∼-2}` lies in the region `𝒴` of the second link.
* `CoreLean.WilsonLoop.Label.mem_layerBonds_or_of_mem_bodyOuterSeq`: a bond of a lower layer of the
  common sequence is an outer bond, or it is near the second shrink `X^{∼-2}`.
* `CoreLean.WilsonLoop.MinimiserConstants.exists_support_bodyOuterSeq`: the support of the common
  sequence, and the comparison of the data of the two configurations at its bonds.
* `CoreLean.WilsonLoop.MinimiserConstants.exists_norm_wilsonBodyOuter_sub_le`: the difference of the
  two actions with one coupling.
* `CoreLean.WilsonLoop.MinimiserConstants.exists_norm_wilsonBodyOuter_le`: the bound of `ω'_T` at a
  real pair, with the count of the sites; `exists_norm_wilsonBodyOuter_le_pow` has `(500 M R_n)⁴`.

## Implementation notes

* The common sequence is the finer one of the two sequences, which for the bound of `ω'_T` is that
  of the label localised to `𝖻_X`, intersected with the minimal sequence of the complement of
  `X^{∼-2}`.  So its lower layers are of two kinds.  Near the complement of the body they are those
  of the finer sequence, where both configurations have data.  Near `X^{∼-2}` they are new, both
  configurations have there the data of the layer `n`, which agree, and the distance to the
  plaquettes is of order `M R_n a_n`.
* The weights take values in `[0, 1]` and the plaquettes are based in any set `Y` outside `X` with
  `Y^∼ ⊆ 𝖻_X`.  For the sum over the cubes of (K4), `Y` is their union and the weight its indicator.
* For plaquettes at a distance of order `M R_n a_n` from the complement of `𝖻_X` there is no term
  with `b_out` (`MinimiserConstants.exists_norm_wilsonTop_sub_le_sum`).

## References

* Core, `prop:lumped-real`, `def:left-behind`(K4), `def:wilson-part`, `lem:wilson-tail`(4),
  `lem:two-minimisers-near`, `lem:treated-coupling`(iii).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks SupportField _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

local notation "width" => C.M * C.R n * C.L ^ n

/-- The cubes deep in an intersection are those which are deep in both sets. -/
theorem CubeGrid.deep_inter {m : ℕ} [NeZero m] (g : CubeGrid m) (Y Y' : Finset (Site m)) (d : ℕ) :
    g.deep (Y ∩ Y') d = g.deep Y d ∩ g.deep Y' d := by
  ext x
  simp only [deep, mem_unionSites, mem_deepCubes, mem_inter, subset_inter_iff, compl_inter,
    DistGE, mem_union]
  grind

namespace Label

/-! ### The common sequence -/

variable (ℓ X) in
/-- **The sequences of the links of the body** (Core, `def:chain-pair`(iii)–(v), `def:wilson-part`),
as far as they are read off the second shrink of `X`: the sequence `S` is one of the order `n`
localised to `𝖻_X^{∼k}`, and off `X^{∼-2}` the localisation alone bounds its last domain. -/
structure IsBodySeq (𝔟 : BoundaryParams C G) (k : ℕ)
    (S : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27) : Prop where
  /-- The sequence is localised to `𝖻_X^{∼k}`. -/
  subset_minimalSeq (i : ℕ) :
    S.Ω i ⊆ (minimalSeq C.toScales 𝔟.eMc 𝔟.M₁ (ℓ.bodyDomain X k) 𝔟.heMc n ℓ.ord_le).Ω i
  /-- The sequence has the order `n`. -/
  Ω_succ : S.Ω (n + 1) = ∅
  /-- The last domain of the localisation, off `X^{∼-2}`, lies in that of the sequence. -/
  subset_Ω : minimalDomain C.toScales 𝔟.eMc 𝔟.M₁ (ℓ.bodyDomain X k) n \ ℓ.componentInterior X 2 ⊆
    S.Ω n

/-- A sequence localised to `𝖻_X^{∼k}` whose last domain before the localisation contains
`𝖻_X^{∼k} ∖ X^{∼-2}` is one of the body. -/
theorem isBodySeq_localisedSeq (hn : 1 ≤ n) {𝔟 : BoundaryParams C G} {k e : ℕ} {he : e ≤ C.mT}
    {D : DomainSeq C.toScales e he 27} {hle : 𝔟.eMc ≤ e}
    (h : ℓ.bodyDomain X k \ ℓ.componentInterior X 2 ⊆ D.Ω n) :
    ℓ.IsBodySeq X 𝔟 k
      (D.localisedSeq 𝔟.eMc 𝔟.M₁ (ℓ.bodyDomain X k) 𝔟.heMc hle le_rfl n ℓ.ord_le) where
  subset_minimalSeq := DomainSeq.localisedSeq_Ω_subset_minimalSeq
  Ω_succ := DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self n)
  subset_Ω := by
    rw [DomainSeq.localisedSeq_Ω_of_le le_rfl]
    exact subset_inter ((sdiff_subset_sdiff (minimalDomain_subset hn) subset_rfl).trans h)
      sdiff_subset

/-- The sequence of the third link, that of the label localised to the body (Core,
`def:chain-pair`(v)). -/
theorem IsSmallOld.isBodySeq_labelSeqOn (hX : ℓ.IsSmallOld P X) (𝔟 : BoundaryParams C G) {k : ℕ}
    (hk : k ≤ 3) : ℓ.IsBodySeq X 𝔟 k (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X k)) :=
  isBodySeq_localisedSeq (Nat.one_le_of_lt hX.oldOrder_lt) (hX.bodyDomain_sdiff_subset_Ω hk)

namespace AreSmallOld

variable {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳)
include h𝒳

/-- The sequence of the first link and of the full configuration, the new sequence localised to the
body (Core, `def:chain-pair`(iii), `def:wilson-part`). -/
theorem isBodySeq_newSeqOn (hX : X ∈ 𝒳) (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L) {k : ℕ}
    (hk : k ≤ 3) : ℓ.IsBodySeq X 𝔟 k (h𝒳.newSeqOn 𝔟 hL (ℓ.bodyDomain X k)) :=
  isBodySeq_localisedSeq (Nat.one_le_of_lt (h𝒳 X hX).oldOrder_lt)
    (((h𝒳 X hX).bodyDomain_sdiff_subset_Ω hk).trans
      ((h𝒳.Ω_subset_chainOldΩ n).trans (chainOldΩ_subset_chainNewΩ n)))

/-- **The body off the second shrink of `X` lies in `𝒴`** (Core, `def:chain-sequences`): it lies in
`Ω_n`, and above the order `h` the old sequence does not meet `𝒲₂`. -/
theorem bodyDomain_sdiff_subset_chainOuterRegion (hX : X ∈ 𝒳) (hL : 28 ≤ C.L) {k : ℕ}
    (hk : k ≤ 3) : ℓ.bodyDomain X k \ ℓ.componentInterior X 2 ⊆ ℓ.chainOuterRegion P 𝒳 :=
  ((h𝒳 X hX).bodyDomain_sdiff_subset_Ω hk).trans ((h𝒳.Ω_subset_chainOldΩ n).trans
    (h𝒳.chainOldΩ_subset_chainOuterRegion hL (h𝒳 X hX).oldOrder_lt))

/-- The sequence of the second link, the outer part of the cut sequence localised to the body
(Core, `def:chain-pair`(iv)). -/
theorem isBodySeq_outerSeqOn (hX : X ∈ 𝒳) (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L) {k : ℕ}
    (hk : k ≤ 3) : ℓ.IsBodySeq X 𝔟 k (h𝒳.outerSeqOn 𝔟 hL (ℓ.bodyDomain X k)) := by
  have hn := (h𝒳 X hX).oldOrder_lt
  refine isBodySeq_localisedSeq (Nat.one_le_of_lt hn) ?_
  rw [h𝒳.chainOuterSeq_Ω hL 𝔟.M₁_le 𝔟.eMc_add_two_le (Nat.one_le_of_lt hn), chainCutΩ_of_gt hn]
  exact subset_inter (((h𝒳 X hX).bodyDomain_sdiff_subset_Ω hk).trans (h𝒳.Ω_subset_chainOldΩ n))
    (h𝒳.bodyDomain_sdiff_subset_chainOuterRegion hX hL hk)

/-- The sequence of the label on a domain refines the new sequence on a larger one. -/
theorem labelSeqOn_Ω_subset_newSeqOn (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L)
    {Y Y' : Finset (Site C.size)} (hY : Y ⊆ Y') (i : ℕ) :
    (ℓ.labelSeqOn 𝔟 Y).Ω i ⊆ (h𝒳.newSeqOn 𝔟 hL Y').Ω i :=
  inter_subset_inter ((h𝒳.Ω_subset_chainOldΩ i).trans (chainOldΩ_subset_chainNewΩ i))
    (minimalSeq_Ω_mono hY i)

/-- The outer part of the cut sequence on a domain refines the new sequence on a larger one. -/
theorem outerSeqOn_Ω_subset_newSeqOn (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L)
    {Y Y' : Finset (Site C.size)} (hY : Y ⊆ Y') (i : ℕ) :
    (h𝒳.outerSeqOn 𝔟 hL Y).Ω i ⊆ (h𝒳.newSeqOn 𝔟 hL Y').Ω i := by
  refine inter_subset_inter ?_ (minimalSeq_Ω_mono hY i)
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [DomainSeq.Ω_zero, DomainSeq.Ω_zero]
  rw [h𝒳.chainOuterSeq_Ω hL 𝔟.M₁_le 𝔟.eMc_add_two_le hi]
  exact inter_subset_left.trans
    ((chainCutΩ_subset_chainOldΩ i).trans (chainOldΩ_subset_chainNewΩ i))

end AreSmallOld

variable (ℓ X) in
/-- **The common sequence of two configurations of the body off `X^{∼-2}`** (Core,
`prop:lumped-real`): the finer one of their sequences, such as that of the label localised to
`𝖻_X`, localised to the complement of the second shrink. -/
def bodyOuterSeq (𝔟 : BoundaryParams C G) (S : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27) :
    DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27 :=
  S.localisedSeq 𝔟.eMc 𝔟.M₁ (ℓ.componentInterior X 2)ᶜ 𝔟.heMc le_rfl le_rfl n ℓ.ord_le

section BodySeq

variable {𝔟 : BoundaryParams C G} {k : ℕ} {S : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27}

theorem bodyOuterSeq_Ω_of_le {i : ℕ} (hi : i ≤ n) :
    (ℓ.bodyOuterSeq X 𝔟 S).Ω i = S.Ω i ∩
      minimalDomain C.toScales 𝔟.eMc 𝔟.M₁ (ℓ.componentInterior X 2)ᶜ i :=
  DomainSeq.localisedSeq_Ω_of_le hi

theorem bodyOuterSeq_Ω_succ : (ℓ.bodyOuterSeq X 𝔟 S).Ω (n + 1) = ∅ :=
  DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self n)

/-- The common sequence refines the sequence from which it is made. -/
theorem bodyOuterSeq_Ω_subset (i : ℕ) : (ℓ.bodyOuterSeq X 𝔟 S).Ω i ⊆ S.Ω i :=
  DomainSeq.localisedSeq_Ω_subset i

/-- The first domain of the common sequence lies in that of the minimal sequence of
`𝖻_X^{∼k} ∖ X^{∼-2}`. -/
theorem IsBodySeq.bodyOuterSeq_Ω_one_subset (hS : ℓ.IsBodySeq X 𝔟 k S) (hn : 1 ≤ n) :
    (ℓ.bodyOuterSeq X 𝔟 S).Ω 1 ⊆ (minimalSeq C.toScales 𝔟.eMc 𝔟.M₁
      (ℓ.bodyDomain X k \ ℓ.componentInterior X 2) 𝔟.heMc n ℓ.ord_le).Ω 1 := by
  have h := ℓ.ord_le
  have h' := 𝔟.heMc
  have hs := hS.subset_minimalSeq 1
  rw [minimalSeq_Ω_of_le hn, minimalDomain_one (by omega)] at hs
  rw [bodyOuterSeq_Ω_of_le hn, minimalSeq_Ω_of_le hn, minimalDomain_one (by omega),
    minimalDomain_one (by omega), sdiff_eq_inter_compl, CubeGrid.deep_inter]
  exact inter_subset_inter_right hs

end BodySeq

/-- The body `𝖻_X` is `X^{∼2}`, with the operation of `𝗋_n` (Core, `def:wilson-part`). -/
theorem bodyDomain_zero : ℓ.bodyDomain X 0 = ℓ.componentNbhd X 2 := by
  have h : (C.pi n ℓ.ord_le).IsUnion (ℓ.componentNbhd X 2) :=
    (CubeGrid.isUnion_unionSites _).of_dvd (C.pi_side_dvd_r ℓ.ord_le)
  rw [bodyDomain, CubeGrid.enlargeSites, Cubes.enlargeIter_zero, h.meeting_eq_inner,
    h.unionSites_inner]

/-- **The number of the sites of a part of the body** (Core, `prop:lumped-real`), in units of `a_n`:
at most `(500 M R_n)⁴`. -/
theorem IsSmallOld.sum_spacing_pow_le_of_subset_bodyDomain (hX : ℓ.IsSmallOld P X)
    {Y : Finset (Site C.size)} (hY : Y ⊆ ℓ.bodyDomain X 0) :
    ∑ _x ∈ Y, (C.spacing 0 / C.spacing n) ^ 4 ≤ (500 * (C.M * C.R n : ℝ)) ^ 4 := by
  have hsp : (C.spacing 0 / C.spacing n : ℝ) = ((C.L : ℝ) ^ n)⁻¹ := by
    rw [Scales.spacing_div_spacing]
    simp
  have hL₀ : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  have hcard : #Y ≤ (100 * (2 * 2 + 1) * (C.M * C.R n * C.L ^ n)) ^ 4 :=
    (card_le_card (hY.trans bodyDomain_zero.subset)).trans
      (hX.card_componentNbhd_le 2)
  rw [sum_const, nsmul_eq_mul, hsp]
  calc _ ≤ (100 * (2 * 2 + 1) * (C.M * C.R n * C.L ^ n) : ℝ) ^ 4 * ((C.L : ℝ) ^ n)⁻¹ ^ 4 := by
        gcongr
        exact_mod_cast hcard
    _ = _ := by
        field_simp
        ring

/-- **The two kinds of bonds of the lower layers of the common sequence** (Core,
`prop:lumped-real`): a bond of a layer `i < n` in `𝖻_X^{∼k} ∖ X^{∼-2}` is an outer bond, that is a
bond of the layer `i` of the sequence `S`, or its ends lie in the last domain of the localisation to
`𝖻_X^{∼k}` and within `5 M_c a_n` of `X^{∼-2}`. -/
theorem mem_layerBonds_or_of_mem_bodyOuterSeq {𝔟 : BoundaryParams C G}
    {S : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27} (hL : 28 ≤ C.L) {i k : ℕ} {hi : i ≤ C.k}
    (hin : i < n) {c : Fin 4 × Site (C.cellNum i)}
    (hc : c ∈ (ℓ.bodyOuterSeq X 𝔟 S).layerBonds i hi)
    (hZ : c ∈ C.bondsWithin i hi (ℓ.bodyDomain X k \ ℓ.componentInterior X 2)) :
    c ∈ S.layerBonds i hi ∨
      c ∈ C.bondsWithin i hi (minimalDomain C.toScales 𝔟.eMc 𝔟.M₁ (ℓ.bodyDomain X k) n \
        ℓ.componentInterior X 2) ∧
      ∀ y ∈ bondEnds c, ∃ v ∈ ℓ.componentInterior X 2,
        dinf v ((C.cells i hi).centre y) ≤ 5 * (C.L ^ 𝔟.eMc * C.L ^ n) := by
  set I := ℓ.componentInterior X 2
  refine or_iff_not_imp_left.2 fun hS ↦ ?_
  obtain ⟨h₁, h₂, h₃⟩ := (DomainSeq.mem_layerBonds _).1 hc
  have hpow : C.L ^ i ≤ C.L ^ n := Nat.pow_le_pow_right C.L_pos hin.le
  have hMc := Nat.le_mul_of_pos_left (C.L ^ n) (pow_pos C.L_pos 𝔟.eMc)
  have hwidth := 𝔟.thirtyTwo_mul_le_width hL n
  -- an end in `Ω_{i+1}` of the first sequence which has left the second one
  obtain ⟨y₀, hy₀, hy₁, hy₂⟩ : ∃ y₀ ∈ bondEnds c, (C.cells i hi).centre y₀ ∈ S.Ω (i + 1) ∧
      (C.cells i hi).centre y₀ ∉ (ℓ.bodyOuterSeq X 𝔟 S).Ω (i + 1) := by
    by_contra! h
    refine hS ((DomainSeq.mem_layerBonds _).2 ⟨h₁.imp (fun h ↦ bodyOuterSeq_Ω_subset i h)
      (fun h ↦ bodyOuterSeq_Ω_subset i h), fun hx ↦ ?_, fun hx ↦ ?_⟩)
    · exact h₂ (h _ (mem_bondEnds.2 (.inl rfl)) hx)
    · exact h₃ (h _ (mem_bondEnds.2 (.inr rfl)) hx)
  obtain ⟨v, hv, hvy⟩ : ∃ v ∈ I, dinf v ((C.cells i hi).centre y₀) ≤
      4 * (C.L ^ 𝔟.eMc * C.L ^ n) := by
    obtain ⟨v, hv, hvy⟩ := exists_dinf_le_of_not_distGE fun h ↦ hy₂ (by
      rw [bodyOuterSeq_Ω_of_le hin]
      exact mem_inter.2 ⟨hy₁, minimalDomain_anti hin (mem_minimalDomain_of_distGE
        (Nat.add_le_add 𝔟.heMc ℓ.ord_le) h)⟩)
    refine ⟨v, by simpa using hv, hvy.trans ?_⟩
    rw [← mul_assoc]
    exact minimalDepth_le_four_mul (S := C.toScales) (by omega) 𝔟.M₁_le n
  have near (y) (hy : y ∈ bondEnds c) :
      dinf ((C.cells i hi).centre y) ((C.cells i hi).centre y₀) ≤ C.L ^ i := by
    have hd := (C.cells i hi).dinf_centre_add_unit_le c.2 c.1
    rcases mem_bondEnds.1 hy with rfl | rfl <;> rcases mem_bondEnds.1 hy₀ with rfl | rfl
    · simp
    · exact hd
    · rwa [dinf_comm]
    · simp
  have hbody (y) (hy : y ∈ bondEnds c) : (C.cells i hi).centre y ∈
      minimalDomain C.toScales 𝔟.eMc 𝔟.M₁ (ℓ.bodyDomain X k) n := by
    refine CubeSystem.mem_minimalDomain_of_le_dinf (by omega) 𝔟.M₁_le 𝔟.eMc_add_two_le ℓ.ord_le
      (y := (C.cells i hi).centre y₀) (fun z hz ↦ ?_) ((near y hy).trans (by omega)) le_rfl
    have h := distGE_componentInterior X 2 v hv z (mem_compl.2 fun h ↦
      hz (unionSites_subset_bodyDomain h))
    have ht := dinf_triangle v ((C.cells i hi).centre y₀) z
    rw [dinf_comm ((C.cells i hi).centre y₀) z] at ht
    have : (4 * C.L ^ 𝔟.eMc + 2) * C.L ^ n =
      4 * (C.L ^ 𝔟.eMc * C.L ^ n) + 2 * C.L ^ n := by ring
    have := C.one_le_M_mul_R_mul_pow n
    omega
  obtain ⟨hz₁, hz₂⟩ := Scales.mem_bondsWithin.1 hZ
  refine ⟨Scales.mem_bondsWithin.2
    ⟨mem_sdiff.2 ⟨hbody _ (mem_bondEnds.2 (.inl rfl)), (mem_sdiff.1 hz₁).2⟩,
      mem_sdiff.2 ⟨hbody _ (mem_bondEnds.2 (.inr rfl)), (mem_sdiff.1 hz₂).2⟩⟩, fun y hy ↦
    ⟨v, hv, ?_⟩⟩
  have ht := dinf_triangle v ((C.cells i hi).centre y₀) ((C.cells i hi).centre y)
  have := near y hy
  rw [dinf_comm] at this
  omega

/-- **The sites of the body off the inner part** (Core, `prop:lumped-real`), such as the corners of
the plaquettes there: a site of the last domain of the localisation to `𝖻_X^{∼k}` at the distance
`½ M R_n a_n` from `X^{∼-2}` has the layer `n` of the common sequence, and it is at the weighted
distance `¼ M R_n` from the points within `5 M_c a_n` of `X^{∼-2}`. -/
theorem IsBodySeq.sc_bodyOuterSeq_eq_and_le_siteDist {𝔟 : BoundaryParams C G} {k : ℕ}
    {S : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27} (hS : ℓ.IsBodySeq X 𝔟 k S) (hn : 1 ≤ n)
    (hL : 28 ≤ C.L) {z : Site C.size}
    (hz : z ∈ minimalDomain C.toScales 𝔟.eMc 𝔟.M₁ (ℓ.bodyDomain X k) n)
    (hd : ∀ v ∈ ℓ.componentInterior X 2, width ≤ 2 * dinf z v) :
    z ∈ ℓ.bodyDomain X k \ ℓ.componentInterior X 2 ∧
      (ℓ.bodyOuterSeq X 𝔟 S).toDomSeq.sc z = n ∧
      ∀ v ∈ ℓ.componentInterior X 2, ∀ y, dinf v y ≤ 5 * (C.L ^ 𝔟.eMc * C.L ^ n) →
        (C.M : ℝ) * C.R n / 4 ≤ (ℓ.bodyOuterSeq X 𝔟 S).siteDist
          (SmallFieldBlocks.bc (ℓ.bodyOuterSeq X 𝔟 S).toDomSeq z) y := by
  have hMc := Nat.le_mul_of_pos_left (C.L ^ n) (pow_pos C.L_pos 𝔟.eMc)
  have hwidth := 𝔟.thirtyTwo_mul_le_width hL n
  have hzI : z ∉ ℓ.componentInterior X 2 := fun h ↦ by
    have := hd z h
    rw [dinf_self] at this
    have := C.one_le_M_mul_R_mul_pow n
    omega
  have hzB : z ∈ ℓ.bodyDomain X k \ ℓ.componentInterior X 2 :=
    mem_sdiff.2 ⟨minimalDomain_subset (by omega) hz, hzI⟩
  have ht : (ℓ.bodyOuterSeq X 𝔟 S).Ω (n + 1) = ∅ := bodyOuterSeq_Ω_succ
  have hs : (ℓ.bodyOuterSeq X 𝔟 S).toDomSeq.sc z = n := by
    refine le_antisymm
      (DomainSeq.le_of_mem_Ω ht (((ℓ.bodyOuterSeq X 𝔟 S).toDomSeq.mem_iff _ _).2 le_rfl))
      (((ℓ.bodyOuterSeq X 𝔟 S).toDomSeq.mem_iff _ _).1 (DomainSeq.mem_toDomSeq_Ω _ |>.2 ?_))
    rw [bodyOuterSeq_Ω_of_le le_rfl]
    refine mem_inter.2 ⟨hS.subset_Ω (mem_sdiff.2 ⟨hz, hzI⟩),
      mem_minimalDomain_of_distGE (Nat.add_le_add 𝔟.heMc ℓ.ord_le) fun v hv y hy ↦ ?_⟩
    obtain rfl := mem_singleton.1 hy
    have h := minimalDepth_le_four_mul (S := C.toScales) (by omega) 𝔟.M₁_le n
    rw [mul_assoc 4] at h
    rw [dinf_comm]
    have := hd v (by simpa using hv)
    omega
  exact ⟨hzB, hs, fun v hv y hvy ↦
    MinimiserConstants.le_siteDist_bc_of_le_dinf 𝔟 hL ht hs (hd v hv) hvy⟩

/-- **The plaquettes of the cubes of (K4)** (Core, `def:left-behind`(K4)): if `Y` lies outside `X`
and `Y^∼ ⊆ 𝖻_X`, the corners of a plaquette based in `Y` lie in the last domain of the body, at the
distance `½ M R_n a_n` from `X^{∼-2}`. -/
theorem mem_minimalDomain_bodyDomain_and_le_dinf (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L)
    {Y : Finset (Site C.size)} (hY : (C.pi n ℓ.ord_le).enlargeSites 1 Y ⊆ ℓ.bodyDomain X 0)
    (hYX : Disjoint Y ((C.pi n ℓ.ord_le).unionSites X)) {p : Site C.size × Fin 4 × Fin 4}
    (hp : p.2.1 < p.2.2) (hpY : p.1 ∈ Y) {z : Site C.size}
    (hz : z ∈ plaqCorners p.1 p.2.1 p.2.2) :
    z ∈ minimalDomain C.toScales 𝔟.eMc 𝔟.M₁ (ℓ.bodyDomain X 0) n ∧
      ∀ v ∈ ℓ.componentInterior X 2, width ≤ 2 * dinf z v := by
  have hzp : dinf p.1 z ≤ 1 := dinf_le_iff.2 (Cubes.near_iff.1 (touch_of_corners hp.ne (.inl rfl)
    (by simpa [plaqCorners] using hz)))
  have hpos := Nat.one_le_pow n C.L C.L_pos
  refine ⟨CubeSystem.mem_minimalDomain_of_enlargeSites_subset (by omega) 𝔟.M₁_le
    𝔟.eMc_add_two_le hY hpY (by rw [dinf_comm]; omega) le_rfl, fun v hv ↦ ?_⟩
  have h := distGE_componentInterior X 2 v hv p.1 (mem_compl.2 (disjoint_left.1 hYX hpY))
  have := C.one_le_M_mul_R_mul_pow n
  have ht := dinf_triangle p.1 z v
  rw [dinf_comm v] at h
  omega

end Label

/-! ### The difference of the two actions -/

namespace MinimiserConstants

open Label

variable [CompactSpace G.carrier] {r : ℝ}

/-- **Two configurations of the body on their common sequence** (Core, `prop:lumped-real`): let the
sequence `S₂` be one of the body localised to `𝖻_X^{∼k}` and refine a sequence `S₁` of the order
`n`, and let `U₁`, `U₂` have on their supports, which contain `𝖻_X^{∼k} ∖ X^{∼-2}`, the averages
`V₁`, `V₂`.  Let the data agree on the bonds of `T^{(n)}` in this set, and on the outer bonds, those
of the layers `i < n` of `S₂` in it, let `V₂` be within `b_out` of the averages of `U₁`.  Then the
set is the support of the common sequence.  At its bonds of the layers in the set the averages of
the two are within `b_out`, or the bond lies within the layer `n`, on which the data agree, and
within `5 M_c a_n` of `X^{∼-2}`. -/
theorem exists_support_bodyOuterSeq [NeZero N] {hr : G.IsLogRadius r} {L : ℕ}
    (K : MinimiserConstants G r L) {𝔟 : BoundaryParams C G} (hCL : C.L = L) (hL : 28 ≤ C.L)
    (hMc : K.R₂ * K.M₁ ≤ C.L ^ 𝔟.eMc) (hM₁ : 0 < 𝔟.M₁) {heM₁ : K.eM₁ ≤ C.mT + C.k} (hn : 1 ≤ n)
    {S₁ S₂ : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27} {k : ℕ} (hS : ℓ.IsBodySeq X 𝔟 k S₂)
    (hS₁ : S₁.Ω (n + 1) = ∅) (hsub : ∀ i, S₂.Ω i ⊆ S₁.Ω i)
    (W₁ : S₁.Support K.eM₁ heM₁ K.R₂) (W₂ : S₂.Support K.eM₁ heM₁ K.R₂)
    (hW₁ : ℓ.bodyDomain X k \ ℓ.componentInterior X 2 ⊆ W₁.sites)
    (hW₂ : ℓ.bodyDomain X k \ ℓ.componentInterior X 2 ⊆ W₂.sites)
    {V₁ V₂ : Data G C.toScales} {U₁ U₂ : GField G C.size}
    (hU₁ : restrict W₁.sites U₁ ∈ fieldsWithData hr S₁ W₁.sites V₁)
    (hU₂ : restrict W₂.sites U₂ ∈ fieldsWithData hr S₂ W₂.sites V₂)
    (htop : ∀ c ∈ C.bondsWithin n ℓ.ord_le (ℓ.bodyDomain X k \ ℓ.componentInterior X 2),
      V₂ n c.1 c.2 = V₁ n c.1 c.2) {bOut : ℝ}
    (hout : ∀ i (hi : i ≤ C.k), i < n → ∀ c ∈ S₂.layerBonds i hi,
      c ∈ C.bondsWithin i hi (ℓ.bodyDomain X k \ ℓ.componentInterior X 2) →
      bondDeviation (V₂ i) (Data.averages hr U₁ i) c ≤ ENNReal.ofReal bOut) :
    ∃ Z : (ℓ.bodyOuterSeq X 𝔟 S₂).Support K.eM₁ heM₁ K.R₂,
      Z.sites = ℓ.bodyDomain X k \ ℓ.componentInterior X 2 ∧
      ∀ i (hi : i ≤ C.k), ∀ c ∈ (ℓ.bodyOuterSeq X 𝔟 S₂).layerBonds i hi,
        c ∈ C.bondsWithin i hi Z.sites →
        bondDeviation (Data.averages hr U₂ i) (Data.averages hr U₁ i) c ≤ ENNReal.ofReal bOut ∨
        (∃ A₁ A₂, S₁.IsLayerReference hr V₁ hi c A₁ ∧ S₂.IsLayerReference hr V₂ hi c A₂ ∧
          bondDeviation A₂ A₁ c ≤ ENNReal.ofReal 0) ∧
        ∀ y ∈ bondEnds c, ∃ v ∈ ℓ.componentInterior X 2,
          dinf v ((C.cells i hi).centre y) ≤ 5 * (C.L ^ 𝔟.eMc * C.L ^ n) := by
  subst hCL
  set Z := ℓ.bodyDomain X k \ ℓ.componentInterior X 2 with hZdef
  let D := ℓ.bodyOuterSeq X 𝔟 S₂
  let Z₁ := minimalDomain C.toScales 𝔟.eMc 𝔟.M₁ (ℓ.bodyDomain X k) n \ ℓ.componentInterior X 2
  have hgrid := Nat.add_le_add 𝔟.heMc ℓ.ord_le
  have hI : (C.grid (𝔟.eMc + n) hgrid).IsUnion (ℓ.componentInterior X 2) :=
    ((C.r n ℓ.ord_le).isUnion_shrinkSites _ 2).of_dvd
      ((Scales.grid_side_dvd hgrid (Nat.add_le_add C.eM_le_mT ℓ.ord_le)
        (Nat.add_le_add_right 𝔟.eMc_le_eM n)).trans (C.pi_side_dvd_r ℓ.ord_le))
  have hZ : (C.grid (𝔟.eMc + n) hgrid).IsUnion Z :=
    (isUnion_bodyDomain.of_dvd (Scales.grid_side_dvd hgrid (Nat.add_le_add C.eM_le_mT ℓ.ord_le)
      (Nat.add_le_add_right 𝔟.eMc_le_eM n))).sdiff hI
  have hZ₁ : (C.grid (𝔟.eMc + n) hgrid).IsUnion Z₁ := (isUnion_minimalDomain hgrid).sdiff hI
  have fits (E : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27) : K.Fits E :=
    K.fits_of_le rfl 𝔟.heMc hMc (by norm_num) le_rfl E
  have he := K.eM₁_le_of_mul_le hMc
  have hg' : 𝔟.eMc + 1 ≤ C.mT + C.k := by omega
  have hDt : D.Ω (n + 1) = ∅ := bodyOuterSeq_Ω_succ
  refine ⟨(minimalSeqSupport (heMc := 𝔟.heMc) (hn := ℓ.ord_le)
    (hZ.of_dvd (Scales.grid_side_dvd heM₁ hgrid (by omega)))
    (fun _ ↦ hZ.of_dvd (Scales.grid_side_dvd hg' hgrid (by omega))) hM₁ hMc).ofΩOneSubset
      (D := D) (hS.bodyOuterSeq_Ω_one_subset hn), rfl,
        fun i hi c hc (hZc : c ∈ C.bondsWithin i hi Z) ↦ ?_⟩
  -- the averages of the two configurations at the bonds of their layers
  have avg {E : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27} (Y : E.Support K.eM₁ heM₁ K.R₂)
      (hZY : Z ⊆ Y.sites) {A : Data G C.toScales} {A' : GField G C.size}
      (hm : restrict Y.sites A' ∈ fieldsWithData hr E Y.sites A) (hc : c ∈ E.layerBonds i hi) :
      Data.averages hr A' i c.1 c.2 = A i c.1 c.2 := by
    obtain ⟨hx, hy⟩ := Scales.mem_bondsWithin.1 (Scales.bondsWithin_mono hZY hZc)
    have hb := Y.containsLayerBlocks (fits E).two_mul_L_le (fits E).two_le_R₂_mul
    exact (hb.averages_eqOnLayers_of_restrict_mem hm).layer i hi c hc hx hy
  rcases (DomainSeq.le_of_mem_layerBonds hDt hc).eq_or_lt with rfl | hin
  · -- the bonds of the layer `n`
    have top {E : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27} (hsub : D.Ω i ⊆ E.Ω i)
        (ht : E.Ω (i + 1) = ∅) : c ∈ E.layerBonds i hi := by
      rw [DomainSeq.mem_layerBonds, ht]
      exact ⟨((DomainSeq.mem_layerBonds D).1 hc).1.imp (@hsub _) (@hsub _), by simp⟩
    have hD : D.Ω i ⊆ S₂.Ω i := bodyOuterSeq_Ω_subset i
    have heq := (avg W₂ hW₂ hU₂ (top hD hS.Ω_succ)).trans
      ((htop c hZc).trans (avg W₁ hW₁ hU₁ (top (hD.trans (hsub i)) hS₁)).symm)
    rw [bondDeviation_congr heq rfl, bondDeviation_self]
    exact .inl zero_le
  rcases mem_layerBonds_or_of_mem_bodyOuterSeq hL hin hc hZc with h | ⟨h, hd⟩
  · -- the outer bonds
    rw [bondDeviation_congr (avg W₂ hW₂ hU₂ h) rfl]
    exact .inl (hout i hi hin c h hZc)
  · -- the bonds near `X^{∼-2}`
    exact .inr ⟨DomainSeq.exists_isLayerReference_of_top hr hS₁ hS.Ω_succ
      (hZ₁.of_dvd (Scales.grid_side_dvd _ _ (by omega))) (hS.subset_Ω.trans (hsub n)) hS.subset_Ω
      (fun c hc ↦ htop c (Scales.bondsWithin_mono
        (sdiff_subset_sdiff (minimalDomain_subset hn) subset_rfl) hc)) hin.le h, hd⟩

/-- **The full configuration against the third link in the body off the inner part** (Core,
`prop:lumped-real`, the number `ω'_T`; `lem:wilson-tail`(4)).  Let `U` be the minimiser for data
`V₁` on the new sequence localised to `𝖻_X^{∼2}`, and `U'` the one for data `V` on the sequence of
the label localised to `𝖻_X`, both in the axial gauge.  Let the data agree on the bonds of
`T^{(n)}` in `𝖻_X ∖ X^{∼-2}`.  On the outer bonds, those of the layers `i < n` of the second
sequence in this set, let `V_i` be within `b_out` of the averages of `U`.  Let `w` be a weight with
values in `[0, 1]` of plaquettes based in `E`, with corners in the last domain `Ω_n(𝖻_X)` at the
distance `½ M R_n a_n` from `X^{∼-2}`.  Then

`g⁻² |A(w, U) - A(w, U')| ≤ A g⁻² ∑_{x ∈ E} (a₀/a_n)⁴ (a_⋆² e^{-δ₂MR_n/8} + a_⋆ b_out)`.

The number `b_out` is at most the threshold of `lem:two-minimisers`(ii), by the entries `le_aCirc`
and `le_radius` of `IsWilsonTailNumbers`; with `b_out = 0` the bound is that of the bracket (4). -/
theorem exists_norm_wilsonBodyOuter_sub_le [NeZero N] (hr : G.IsLogRadius r) (hG : G.LieInput)
    {L : ℕ} (K : MinimiserConstants G r L) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ Q : LocalisedBackgroundConstants, ∃ A : ℝ, 0 ≤ A ∧
    ∀ {C : CubeSystem} (𝔟 : BoundaryParams C G) {Kd : BackgroundFieldNumbers},
      K.IsMinimalOrbit hr hG → K.TwoMinimisersComparison hr hG 𝔟.eMc Kd Q →
    ∀ {aStar bOut : ℝ} (hnum : K.IsWilsonTailNumbers Q Kd C 𝔟.eMc 𝔟.M₁ Cs cs aStar bOut),
      0 ≤ bOut →
    ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳), X ∈ 𝒳 →
    ∀ {V₁ V : Data G C.toScales},
      IsRegularData hr (h𝒳.newSeqOn 𝔟 hnum.le_L (ℓ.bodyDomain X 2))
        (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) V₁ (2 * aStar) →
      IsRegularData hr (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0))
        (ℓ.bodyDomain X 0 ∩ ℓ.chainNewSupport 𝒳) V (2 * aStar) →
      (∀ c ∈ C.bondsWithin n ℓ.ord_le (ℓ.bodyDomain X 0 \ ℓ.componentInterior X 2),
        V n c.1 c.2 = V₁ n c.1 c.2) →
    ∀ {U U' : GField G C.size} {t t' : RetainedGauge.TransportRule},
      IsMinimal hr (h𝒳.newSeqOn 𝔟 hnum.le_L (ℓ.bodyDomain X 2))
        (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳)
        hG K.a₀v V₁ (restrict (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) U) →
      IsMinimal hr (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0))
        (ℓ.bodyDomain X 0 ∩ ℓ.chainNewSupport 𝒳) hG K.a₀v V
        (restrict (ℓ.bodyDomain X 0 ∩ ℓ.chainNewSupport 𝒳) U') →
      (h𝒳.newSeqOn 𝔟 hnum.le_L (ℓ.bodyDomain X 2)).IsAxialGaugeOn
        (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳)
        (TransportRule.ofRetained C.toScales hr hG t) hr V₁
        (restrict (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) U) →
      (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0)).IsAxialGaugeOn
        (ℓ.bodyDomain X 0 ∩ ℓ.chainNewSupport 𝒳) (TransportRule.ofRetained C.toScales hr hG t') hr
        V (restrict (ℓ.bodyDomain X 0 ∩ ℓ.chainNewSupport 𝒳) U') →
      (∀ i (hi : i ≤ C.k), i < n → ∀ c ∈ (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0)).layerBonds i hi,
        c ∈ C.bondsWithin i hi (ℓ.bodyDomain X 0 \ ℓ.componentInterior X 2) →
        bondDeviation (V i) (Data.averages hr U i) c ≤ ENNReal.ofReal bOut) →
    ∀ {w : Site C.size × Fin 4 × Fin 4 → ℝ} {E : Finset (Site C.size)},
      (∀ p, p.2.1 < p.2.2 → w p ≠ 0 → p.1 ∈ E ∧ w p ∈ Set.Icc (0 : ℝ) 1 ∧
        ∀ z ∈ plaqCorners p.1 p.2.1 p.2.2,
          z ∈ minimalDomain C.toScales 𝔟.eMc 𝔟.M₁ (ℓ.bodyDomain X 0) n ∧
          ∀ v ∈ ℓ.componentInterior X 2, C.M * C.R n * C.L ^ n ≤ 2 * dinf z v) →
    ∀ g : ℝ,
      ‖((g ^ 2)⁻¹ : ℝ) * (plaquetteAction w U.toConfig - plaquetteAction w U'.toConfig)‖ ≤
        A * ((g ^ 2)⁻¹ * (∑ _x ∈ E, (C.spacing 0 / C.spacing n) ^ 4) *
          (aStar ^ 2 * Real.exp (-(Q.δ₂ * C.M * C.R n / 8)) + aStar * bOut)) := by
  classical
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_abs_action_sub_le_of_restrict_add hr hG
  refine ⟨Cs, hCs, cs, hcs, fun Q ↦ ?_⟩
  have hB₃ := K.B₃_nonneg
  have hQs := Q.Cs_nonneg
  have hCc := Q.Cc_nonneg
  refine ⟨6 * (10 * Q.Cc) * (2 * K.B₃) * (2 + 8 * Q.Cs * K.B₃), by positivity, ?_⟩
  intro C 𝔟 Kd hK hcomp a bOut hnum hbOut n ℓ P X 𝒳 h𝒳 hX V₁ V hreg₁ hreg htop U U' t t'
    hU hU' hax hax' hout w E hw g
  obtain rfl := hnum.L_eq
  have hMc := hnum.R₂_mul_M₁_le
  have hM₁ := hnum.M₁_pos
  have hM₂ := hnum.eMc_le_eM₂
  have hL := hnum.le_L
  have ha := hnum.aStar_nonneg
  have hs := h𝒳 X hX
  have hn := hs.oldOrder_lt
  rw [inter_eq_left.2 (h𝒳.bodyDomain_subset_chainNewSupport hX (by norm_num : 2 ≤ 3))]
    at hreg₁ hU hax
  rw [inter_eq_left.2 (h𝒳.bodyDomain_subset_chainNewSupport hX (by norm_num : 0 ≤ 3))]
    at hreg hU' hax'
  let T := 𝔟.toCubeTestParams
  let B := h𝒳.newSeqOn 𝔟 hL (ℓ.bodyDomain X 2)
  let S := ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0)
  let D := ℓ.bodyOuterSeq X 𝔟
  let Z := ℓ.bodyDomain X 0 \ ℓ.componentInterior X 2
  have fits (E : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27) : K.Fits E :=
    K.fits_of_le rfl 𝔟.heMc hMc (by norm_num) le_rfl E
  have he' := (K.eM₁_le_of_mul_le hMc).trans (𝔟.heMc.trans (Nat.le_add_right _ C.k))
  let Y := (T.freeSeqSupport (heM₁ := he') K.R₂_pos hM₁ hMc hM₂
    (isUnion_bodyDomain (ℓ := ℓ) (X := X) (k := 2))).ofΩOneSubset
      (D := B) (DomainSeq.localisedSeq_Ω_subset_minimalSeq 1)
  let Y' := (T.freeSeqSupport (heM₁ := he') K.R₂_pos hM₁ hMc hM₂
    (isUnion_bodyDomain (ℓ := ℓ) (X := X) (k := 0))).ofΩOneSubset
      (D := S) (DomainSeq.localisedSeq_Ω_subset_minimalSeq 1)
  have hZB : Z ⊆ ℓ.bodyDomain X 0 := sdiff_subset
  have hZB₂ := hZB.trans (bodyDomain_mono (Nat.zero_le 2))
  have hS := hs.isBodySeq_labelSeqOn 𝔟 (Nat.zero_le 3)
  have hSB (i) : S.Ω i ⊆ B.Ω i :=
    h𝒳.labelSeqOn_Ω_subset_newSeqOn 𝔟 hL (bodyDomain_mono (Nat.zero_le 2)) i
  obtain ⟨R, hR, href⟩ := K.exists_support_bodyOuterSeq rfl hL hMc hM₁ (by omega) hS
    (DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self n)) hSB Y Y' hZB₂ hZB hU.1.2 hU'.1.2 htop hout
  let Pl := univ.filter fun p : Site C.size × Fin 4 × Fin 4 ↦ p.2.1 < p.2.2 ∧ w p ≠ 0
  have hp (p) (h : p ∈ Pl) := hw p (mem_filter.1 h).2.1 (mem_filter.1 h).2.2
  have hd (p) (h : p ∈ Pl) (z) (hz : z ∈ plaqCorners p.1 p.2.1 p.2.2) :=
    hS.sc_bodyOuterSeq_eq_and_le_siteDist (by omega) hL ((hp p h).2.2 z hz).1 ((hp p h).2.2 z hz).2
  have hPl : Pl ⊆ plaquettesIn Z := fun p h ↦
    mem_plaquettesIn.2 ⟨(mem_filter.1 h).2.1, fun z hz ↦ (hd p h z hz).1⟩
  have hle := H hK hcomp hnum.Cs_le (b := 0) ha hnum.two_mul_le_a₁v
    hnum.two_mul_B₃_mul_le hnum.operationClass le_rfl hbOut
    (by have := hnum.le_radius; have : 0 ≤ 4 * Q.Cs * K.B₃ * a := by positivity
        linarith) (by rw [add_zero]; exact hnum.le_aCirc)
    (by have := hnum.le_radius; linarith)
    R Y Y' (fits _) le_rfl le_rfl (fits B) (fits S)
    (fun i ↦ (bodyOuterSeq_Ω_subset i).trans (hSB i)) bodyOuterSeq_Ω_subset
    (hR.trans_subset hZB₂) (hR.trans_subset hZB) hreg₁ hreg hU hU' hax hax'
    (fun i hi c hc hZc ↦ (href i hi c hc hZc).imp_right And.left)
    (hPl.trans_eq (congrArg plaquettesIn hR.symm)) (w := w) (w₀ := 1)
    (fun p h ↦ (hp p h).2.1.1) (fun p h ↦ (hp p h).2.1.2) (j := fun _ ↦ n)
    (fun p h z hz ↦ (hd p h z hz).2.1.ge)
    (d := (C.M : ℝ) * C.R n / 4) (fun p hpl z hz i hi c hc hZc hne y hy ↦ ?_)
  · have cut := plaquetteAction_ite_of_mem (N := N) (Pl := Pl) (w := w)
      (fun _ h hw ↦ mem_filter.2 ⟨mem_univ _, h, hw⟩)
    rw [cut, cut, mul_one, add_zero] at hle
    refine (norm_inv_sq_mul_plaquetteAction_sub_le g hle).trans ?_
    have hsub : Pl.image Prod.fst ⊆ E := by
      intro x hx
      obtain ⟨p, h, rfl⟩ := mem_image.1 hx
      exact (hp p h).1
    have hexp : Real.exp (-(Q.δ₂ / 2 * ((C.M : ℝ) * C.R n / 4))) =
        Real.exp (-(Q.δ₂ * C.M * C.R n / 8)) := by ring_nf
    rw [hexp]
    set e := Real.exp (-(Q.δ₂ * C.M * C.R n / 8))
    set s := ∑ _x ∈ E, (C.spacing 0 / C.spacing n) ^ 4
    have he₀ : 0 ≤ e := (Real.exp_pos _).le
    have hs₀ : 0 ≤ s := sum_nonneg fun _ _ ↦ by positivity
    have hsum : ∑ _x ∈ Pl.image Prod.fst, (C.spacing 0 / C.spacing n) ^ 4 ≤ s :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    calc _ ≤ (g ^ 2)⁻¹ * (6 * (10 * Q.Cc) * (2 * K.B₃ * a) * s *
          (2 * bOut + 2 * (4 * Q.Cs * K.B₃ * a) * e)) := by
          gcongr
      _ = 6 * (10 * Q.Cc) * (2 * K.B₃) * ((g ^ 2)⁻¹ * s) *
          (2 * (a * bOut) + 8 * Q.Cs * K.B₃ * (a ^ 2 * e)) := by ring
      _ ≤ 6 * (10 * Q.Cc) * (2 * K.B₃) * ((g ^ 2)⁻¹ * s) *
          ((2 + 8 * Q.Cs * K.B₃) * (a ^ 2 * e + a * bOut)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h₁ : 0 ≤ a ^ 2 * e := by positivity
          have h₂ : 0 ≤ 8 * Q.Cs * K.B₃ * (a * bOut) := by positivity
          linear_combination 2 * h₁ + h₂
      _ = _ := by ring
  · obtain ⟨v, hv, hvy⟩ := ((href i hi c hc hZc).resolve_left hne).2 y hy
    exact (hd p hpl z hz).2.2 v hv _ hvy

/-- **The terms of the cubes outside the inner part of a component** (Core, `prop:lumped-real`, the
bound of `ω'_T` in its proof; `def:left-behind`(K4)) at a real pair.  Let `c₁`, `c₃` represent the
third link `body` and the full configuration `full` of the Wilson part (`IsWilsonTailAt`).  Let `Y`
lie outside `X`, `Y^∼ ⊆ 𝖻_X`, and let `w` be a weight with values in `[0, 1]` of plaquettes based in
`Y`, for instance the indicator of the plaquettes based in the union `Y` of the cubes `Δ` of (K4).
Then

`|-A(g''(·)⁻² w, c₁) + g_n⁻² A(w, c₃^full)| ≤
  A g_n⁻² 𝒩 (a_⋆² e^{-δ₂MR_n/8} + a_⋆ b_out) + 3 β 𝒩 t₁²`,

where `𝒩 = ∑_{x ∈ Y} (a₀/a_n)⁴` counts the sites of `Y` in units of `a_n`, `β` is a bound of the
last decrement of `g⁻²` and `t₁ (a₀/a_n)²` one of the plaquettes of `c₁`.  The Core has a bound `t`
of these plaquettes on the whole body, so that `t₁ = t` there.  Here `t₁` is a number of its own,
because `IsWilsonTailAt.body_plaq` bounds the plaquettes in `X^∼` only.

The number `b_out` bounds the difference of the data of `c₁` and the averages of `c₃^full` on the
outer bonds, those of the layers `i < n` of the sequence localised to `𝖻_X`.  The Core refers for
`ω'_T` to the bracket (4) of `lem:wilson-tail` and has no term with `b_out`, but the cubes of (K4)
are at the distance `M a_n` of these bonds only (issue #339).  The bound of `b_out` has two inputs:
`lem:two-averages` on the body cut at `X^{∼-2}`, which gives a multiple of `a_⋆ e^{-δ₂MR_n/8}` and
of the changes of the averages at the outer bonds by the links of the chain
(`MinimiserConstants.exists_bondDeviation_outerData_le`), and for these changes the decay
`N(𝐇_i; z) ≤ K_𝐇 e^{-½δ₅ d(z,𝒵)}` of the fields of the chain away from the treated components,
from the proof of `lem:kept-anchors`(i) (`Label.AreSmallOld.unitDecaysFrom_firstField`,
`unitDecaysFrom_secondField`, `unitDecaysFrom_thirdField`).  With them the rate of `ω'_T` in
`M R_n` is `min(⅛δ₂, ½δ₅)`, where the Core has `⅛δ₂`.

The threshold of `lem:two-minimisers`(ii) on `b_out` is in `IsWilsonTailNumbers`, which is taken at
the number `b_out`.  So a proof which uses the bounds of the other terms of the Wilson tail, at the
number `b` of `IsWilsonTailAt`, needs it at both `b` and `b_out`. -/
theorem exists_norm_wilsonBodyOuter_le [NeZero N] (hr : G.IsLogRadius r) (hG : G.LieInput)
    {L : ℕ} (K : MinimiserConstants G r L) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ Q : LocalisedBackgroundConstants, ∃ A : ℝ, 0 ≤ A ∧
    ∀ {C : CubeSystem} (𝔫 : StageNumbers C G) {eMc : ℕ} {Kd : BackgroundFieldNumbers},
      𝔫.MinimiserSetting K hr hG eMc → K.TwoMinimisersComparison hr hG eMc Kd Q →
    ∀ {aStar bOut : ℝ}
      (hnum : K.IsWilsonTailNumbers Q Kd C eMc 𝔫.cubeTest.M₁ Cs cs aStar bOut), 0 ≤ bOut →
    ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
      (h𝒳 : ℓ.AreSmallOld P 𝒳) {g : ℕ → ℝ} {β : ℝ} {φ : ℕ → Site C.size → ℝ},
      ℓ.Separated → ℓ.AreCutoffs φ → |(g (n - 1) ^ 2)⁻¹ - (g n ^ 2)⁻¹| ≤ β →
    ∀ {X : Finset (C.pi n ℓ.ord_le).Idx} {b t t₁ : ℝ} {F c₁ c₃ c₀ U₀ Uₙ : GField G C.size}
      {V₁ V₀ : Data G C.toScales} {V : GField G (C.cellNum n)}
      {body full box free : Config N C.size},
      h𝒳.IsWilsonTailAt hnum.le_L 𝔫.toBoundaryParams X aStar b t F c₁ c₃ c₀ U₀ Uₙ V₁ V₀ V
        body full box free →
      (∀ i (hi : i ≤ C.k), i < n →
        ∀ c ∈ (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).layerBonds i hi,
        c ∈ C.bondsWithin i hi (ℓ.bodyDomain X 0 \ ℓ.componentInterior X 2) →
        bondDeviation (V₁ i) (Data.averages 𝔫.cubeTest.hr c₃ i) c ≤ ENNReal.ofReal bOut) →
    ∀ {Y : Finset (Site C.size)}, (C.pi n ℓ.ord_le).enlargeSites 1 Y ⊆ ℓ.bodyDomain X 0 →
      Disjoint Y ((C.pi n ℓ.ord_le).unionSites X) →
    ∀ {w : Site C.size × Fin 4 × Fin 4 → ℝ},
      (∀ p, p.2.1 < p.2.2 → w p ≠ 0 → p.1 ∈ Y ∧ w p ∈ Set.Icc (0 : ℝ) 1 ∧
        (plaqDev c₁ p : ℝ) ≤ t₁ * (C.spacing 0 / C.spacing n) ^ 2) →
      ‖-plaquetteAction (fun p ↦ invCouplingSq g φ n p.1 * w p) body +
          ((g n ^ 2)⁻¹ : ℝ) * plaquetteAction w full‖ ≤
        A * ((g n ^ 2)⁻¹ * (∑ _x ∈ Y, (C.spacing 0 / C.spacing n) ^ 4) *
          (aStar ^ 2 * Real.exp (-(Q.δ₂ * C.M * C.R n / 8)) + aStar * bOut)) +
        3 * β * (∑ _x ∈ Y, (C.spacing 0 / C.spacing n) ^ 4) * t₁ ^ 2 := by
  classical
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_norm_wilsonBodyOuter_sub_le hr hG K
  refine ⟨Cs, hCs, cs, hcs, fun Q ↦ ?_⟩
  obtain ⟨A, hA, H⟩ := H Q
  refine ⟨A, hA, ?_⟩
  intro C 𝔫 eMc Kd hS hcomp a bOut hnum hbOut n ℓ P 𝒳 h𝒳 g β φ hsep hφ hβ X b t t₁
    F c₁ c₃ c₀ U₀ Uₙ V₁ V₀ V body full box free h hout Y hY hYX w hw
  obtain rfl := hS.r_eq
  obtain rfl := hS.eMc_eq
  let 𝔟 := 𝔫.toBoundaryParams
  have hL := hnum.le_L
  have hX := h𝒳 X h.mem
  have ha₀ := hnum.aStar_nonneg
  have hβ₀ := (abs_nonneg _).trans hβ
  have m₁ := h.body_min
  have m₃ := h.full_min
  have ha₀v : 𝔫.toBoundaryParams.a₀v = K.a₀v := hS.a₀v_eq
  rw [ha₀v] at m₁ m₃
  obtain ⟨_, ax₁⟩ := h.body_ax
  obtain ⟨_, ax₃⟩ := h.full_ax
  have hYB : Y ⊆ ℓ.bodyDomain X 0 := (CubeGrid.subset_enlargeSites _ _ _).trans hY
  have hcorner {p : Site C.size × Fin 4 × Fin 4} (hp : p.2.1 < p.2.2) (hne : w p ≠ 0)
      {z : Site C.size} (hz : z ∈ plaqCorners p.1 p.2.1 p.2.2) :=
    mem_minimalDomain_bodyDomain_and_le_dinf 𝔟 hL hY hYX hp (hw p hp hne).1 hz
  -- only the bonds of the body enter
  have hreal {v : Site C.size × Fin 4 × Fin 4 → ℝ} (hv : ∀ p, v p ≠ 0 → w p ≠ 0)
      {U U' : Config N C.size} (hU : EqOnBondsIn (ℓ.bodyDomain X 0) U U') :
      plaquetteAction v U = plaquetteAction v U' := by
    have cut := plaquetteAction_ite_of_mem (N := N) (w := v)
      (Pl := univ.filter fun p : Site C.size × Fin 4 × Fin 4 ↦ p.2.1 < p.2.2 ∧ w p ≠ 0)
      fun p hp hn ↦ mem_filter.2 ⟨mem_univ _, hp, hv p hn⟩
    rw [← cut, ← cut U']
    refine plaquetteAction_congr_of_eqOnBondsIn (fun p hp ↦ ite_eq_right fun hpl ↦ (hp ?_).elim) hU
    obtain ⟨-, hp', hn⟩ := mem_filter.1 hpl
    exact fun z hz ↦ minimalDomain_subset (Nat.one_le_of_lt hX.oldOrder_lt) (hcorner hp' hn hz).1
  rw [hreal (fun p hp ↦ right_ne_zero_of_mul hp) h.body_eq,
    hreal (fun p hp ↦ hp) (h.full_eq.mono (bodyDomain_mono (Nat.zero_le 2)))]
  have hsplit : -plaquetteAction (fun p ↦ invCouplingSq g φ n p.1 * w p) c₁.toConfig +
        ((g n ^ 2)⁻¹ : ℝ) * plaquetteAction w c₃.toConfig =
      ((g n ^ 2)⁻¹ : ℝ) * (plaquetteAction w c₃.toConfig - plaquetteAction w c₁.toConfig) -
        plaquetteAction ((fun p ↦ invCouplingSq g φ n p.1 - (g n ^ 2)⁻¹) * w) c₁.toConfig := by
    have hw' : (fun p ↦ invCouplingSq g φ n p.1 * w p) =
        (g n ^ 2)⁻¹ • w + (fun p ↦ invCouplingSq g φ n p.1 - (g n ^ 2)⁻¹) * w := by
      ext p
      simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
      ring
    rw [hw', plaquetteAction_add, plaquetteAction_smul]
    ring
  rw [hsplit]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact (H 𝔟 hS.isMinimalOrbit hcomp hnum hbOut h𝒳 h.mem h.outerData.regular_left
      h.outerData.regular_right (fun c hc ↦
        have hc := hX.mem_layerBonds_of_mem_bodyDomain_sdiff hc
        h.body_top hL c hc.1 hc.2.1 hc.2.2) m₃ m₁ ax₃ ax₁ hout (w := w) (E := Y)
      (fun p hp hne ↦ ⟨(hw p hp hne).1, (hw p hp hne).2.1, fun z hz ↦ hcorner hp hne hz⟩)
      (g n))
  · refine (norm_plaquetteAction_coupling_le_of_forall (E := Y) (t := t₁) hβ₀ (fun x hx ↦
      (abs_invCouplingSq_sub_le_of_mem_Ω hsep hφ (hX.mem_Ω_of_mem_bodyDomain_of_notMem
        (Nat.zero_le 3) (hYB hx) (disjoint_left.1 hYX hx))).trans hβ) (fun _ ↦ n) w c₁
      fun p hp hne ↦ ?_).trans_eq (by ring)
    obtain ⟨h₁, ⟨h₂, h₃⟩, h₄⟩ := hw p hp hne
    exact ⟨h₁, by rwa [abs_of_nonneg h₂], h₄⟩

/-- **The terms of the cubes outside the inner part of a component, in powers of `M R_n`** (Core,
`prop:lumped-real`): the bound of `exists_norm_wilsonBodyOuter_le` with the count of the sites of
the whole body, `𝒩 ≤ (500 M R_n)⁴` (`Label.IsSmallOld.sum_spacing_pow_le_of_subset_bodyDomain`). -/
theorem exists_norm_wilsonBodyOuter_le_pow [NeZero N] (hr : G.IsLogRadius r) (hG : G.LieInput)
    {L : ℕ} (K : MinimiserConstants G r L) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ Q : LocalisedBackgroundConstants, ∃ A : ℝ, 0 ≤ A ∧
    ∀ {C : CubeSystem} (𝔫 : StageNumbers C G) {eMc : ℕ} {Kd : BackgroundFieldNumbers},
      𝔫.MinimiserSetting K hr hG eMc → K.TwoMinimisersComparison hr hG eMc Kd Q →
    ∀ {aStar bOut : ℝ}
      (hnum : K.IsWilsonTailNumbers Q Kd C eMc 𝔫.cubeTest.M₁ Cs cs aStar bOut), 0 ≤ bOut →
    ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
      (h𝒳 : ℓ.AreSmallOld P 𝒳) {g : ℕ → ℝ} {β : ℝ} {φ : ℕ → Site C.size → ℝ},
      ℓ.Separated → ℓ.AreCutoffs φ → |(g (n - 1) ^ 2)⁻¹ - (g n ^ 2)⁻¹| ≤ β →
    ∀ {X : Finset (C.pi n ℓ.ord_le).Idx} {b t t₁ : ℝ} {F c₁ c₃ c₀ U₀ Uₙ : GField G C.size}
      {V₁ V₀ : Data G C.toScales} {V : GField G (C.cellNum n)}
      {body full box free : Config N C.size},
      h𝒳.IsWilsonTailAt hnum.le_L 𝔫.toBoundaryParams X aStar b t F c₁ c₃ c₀ U₀ Uₙ V₁ V₀ V
        body full box free →
      (∀ i (hi : i ≤ C.k), i < n →
        ∀ c ∈ (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).layerBonds i hi,
        c ∈ C.bondsWithin i hi (ℓ.bodyDomain X 0 \ ℓ.componentInterior X 2) →
        bondDeviation (V₁ i) (Data.averages 𝔫.cubeTest.hr c₃ i) c ≤ ENNReal.ofReal bOut) →
    ∀ {Y : Finset (Site C.size)}, (C.pi n ℓ.ord_le).enlargeSites 1 Y ⊆ ℓ.bodyDomain X 0 →
      Disjoint Y ((C.pi n ℓ.ord_le).unionSites X) →
    ∀ {w : Site C.size × Fin 4 × Fin 4 → ℝ},
      (∀ p, p.2.1 < p.2.2 → w p ≠ 0 → p.1 ∈ Y ∧ w p ∈ Set.Icc (0 : ℝ) 1 ∧
        (plaqDev c₁ p : ℝ) ≤ t₁ * (C.spacing 0 / C.spacing n) ^ 2) →
      ‖-plaquetteAction (fun p ↦ invCouplingSq g φ n p.1 * w p) body +
          ((g n ^ 2)⁻¹ : ℝ) * plaquetteAction w full‖ ≤
        A * ((g n ^ 2)⁻¹ * (500 * (C.M * C.R n : ℝ)) ^ 4 *
          (aStar ^ 2 * Real.exp (-(Q.δ₂ * C.M * C.R n / 8)) + aStar * bOut)) +
        3 * β * (500 * (C.M * C.R n : ℝ)) ^ 4 * t₁ ^ 2 := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_norm_wilsonBodyOuter_le hr hG K
  refine ⟨Cs, hCs, cs, hcs, fun Q ↦ ?_⟩
  obtain ⟨A, hA, H⟩ := H Q
  refine ⟨A, hA, ?_⟩
  intro C 𝔫 eMc Kd hS hcomp a bOut hnum hbOut n ℓ P 𝒳 h𝒳 g β φ hsep hφ hβ X b t t₁
    F c₁ c₃ c₀ U₀ Uₙ V₁ V₀ V body full box free h hout Y hY hYX w hw
  have ha₀ := hnum.aStar_nonneg
  have hβ₀ := (abs_nonneg _).trans hβ
  have hcount := (h𝒳 X h.mem).sum_spacing_pow_le_of_subset_bodyDomain
    ((CubeGrid.subset_enlargeSites _ _ _).trans hY)
  refine (H 𝔫 hS hcomp hnum hbOut h𝒳 hsep hφ hβ h hout hY hYX hw).trans ?_
  gcongr

end MinimiserConstants

end CoreLean.WilsonLoop
