module

public import CoreLean.WilsonLoop.Core.BodyCentres
public import CoreLean.WilsonLoop.Core.ChainThirdCentre
public import CoreLean.WilsonLoop.Core.OldRegionStages
public import CoreLean.WilsonLoop.Core.WilsonTailReal

/-!
# The data of the Wilson tail agree on the shell — `lem:component-hypotheses`(ii)

`lem:wilson-tail` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) compares five minimisers
near a small and old component `X`.  It asks that on the bonds of the layers in
`X^{∼1} ∖ X^{∼-2}` any two of the data which belong to bonds of the same layer differ by factors
`e^{iB}`, `‖B‖ ≤ b`.  By the proof of `lem:component-hypotheses`(ii) this holds with `b = 0`.  In
the shell the label and the new sequence have the layer `n` only, and there all five data are the
averages `M^n(U)`.  The bonds of lower layers are outer bonds of the localisations to `X`, where the
three minimisers on `X` have the straight extension of `M^n(U)` as data.

## Main statements

* `Label.IsSmallOld.bodyDomain_sdiff_subset_Ω`, `Label.componentNbhd_one_subset_minimalDomain`: the
  shell lies in `Ω_n` and in the last domain of the localisations to the body.
* `Label.IsWilsonTailData.of_eq`: data which agree on the shell satisfy the condition with `b = 0`.
* `Label.WilsonTailDataAgree`: the agreements `chain`, `label` and `outer` of the data, which
  `Label.AreSmallOld.IsWilsonTailAt` asks for.
* `Label.WilsonTailDataAgree.inner`, `….box`, `….body`, `….collar` and
  `Label.AreSmallOld.isWilsonTailData_free`: the five pairs of the lemma, for regular data.
* `Label.IsSmallOld.realLabelData_eq_cubeData`: the agreement `label` at every real pair.
* `Label.RChoice.ChainHyp.exists_wilsonTailDataAgree`: the agreements at the new background.

## References

* Core, `lem:component-hypotheses`(ii), `lem:wilson-tail`, `def:label-data`(i), (iii),
  `def:chain-pair`(i), (v), `def:box-pair`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks SupportField _root_.CoreLean.GaugeGroup

/-- **A bond of a layer in the last domain is a bond of the last layer** (Core,
`def:domain-sequences`): if `Ω_{n+1} = ∅`, a bond of the layer `i` within a subset of `Ω_n` has
`i = n`. -/
theorem DomainSeq.eq_of_mem_layerBonds_of_subset_Ω {S : Scales} {e R : ℕ} {he : e ≤ S.mT}
    {D : DomainSeq S e he R} {n : ℕ} (hΩ : D.Ω (n + 1) = ∅) {Z : Finset (Site S.size)}
    (hZ : Z ⊆ D.Ω n) {i : ℕ} {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)}
    (hb : b ∈ D.layerBonds i hi) (hbZ : b ∈ S.bondsWithin i hi Z) : i = n :=
  (le_of_mem_layerBonds hΩ hb).eq_or_lt.resolve_right fun h ↦
    (D.mem_layerBonds.1 hb).2.1 (D.Ω_anti h (hZ (Scales.mem_bondsWithin.1 hbZ).1))

namespace Label

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

local notation "W" => CubeGrid.unionSites (C.pi n ℓ.ord_le) X
local notation "I₂" => Label.componentInterior ℓ X 2
local notation "shell" => Label.componentNbhd ℓ X 1 \ Label.componentInterior ℓ X 2

/-! ### The shell -/

/-- **The body of a component without its second shrink lies in `Ω_n`** (Core, the proofs of
`lem:wilson-tail`(4) and `lem:component-hypotheses`(ii)): `X ∖ Ω_n = X^{∼-2}`, and near `X` the
complement of `X` lies in `Λ_n`. -/
theorem IsSmallOld.bodyDomain_sdiff_subset_Ω (hX : ℓ.IsSmallOld P X) {k : ℕ} (hk : k ≤ 3) :
    ℓ.bodyDomain X k \ I₂ ⊆ ℓ.Ω n := by
  intro x hx
  obtain ⟨hxY, hxI⟩ := mem_sdiff.1 hx
  by_cases hxX : x ∈ W
  · by_contra h
    exact hxI (hX.unionSites_sdiff_Ω_eq_componentInterior_two ▸ mem_sdiff.2 ⟨hxX, h⟩)
  apply ℓ.Λ_subset_Ω
  have hxZ : x ∉ ℓ.Z n := by
    intro h
    obtain ⟨X', hX', hx'⟩ := ℓ.exists_mem_largeComponents_of_mem_Z h
    exact disjoint_left.1 (hX.disjoint_bodyDomain hX' (fun he ↦ hxX (he ▸ hx')) hk) hxY hx'
  simpa [Label.Z] using hxZ

/-- **The localisations to the body keep the layer `n` on `X^∼`** (Core, the proof of
`lem:component-hypotheses`(ii)): `X^∼` lies in the last domain of the minimal sequence of the
body, whose complement has the distance `M R_n a_n` from it. -/
theorem componentNbhd_one_subset_minimalDomain (hL : 28 ≤ C.L) {eMc M₁ k : ℕ}
    (hM₁ : M₁ ≤ C.L ^ eMc) (heMc : eMc + 2 ≤ C.eM) :
    ℓ.componentNbhd X 1 ⊆ minimalDomain C.toScales eMc M₁ (ℓ.bodyDomain X k) n := by
  have h := (C.r n ℓ.ord_le).distGE_enlargeSites_compl 1 (ℓ.componentNbhd X 1)
  rw [one_mul, CubeSystem.r_side, componentNbhd, CubeGrid.enlargeSites_enlargeSites] at h
  have hmT := C.eM_le_mT
  refine subset_minimalDomain_of_distGE (Nat.add_le_add (by omega) ℓ.ord_le)
    (h.symm.mono ?_ (compl_subset_compl.2 componentNbhd_two_subset_bodyDomain) Subset.rfl)
  have hd := minimalDepth_le_four_mul (S := C.toScales) (by omega) hM₁ n
  refine hd.trans (le_trans ?_ (C.two_mul_pow_mul_pow_le_M_mul_R_mul_pow
    (show eMc + 1 < C.eM from heMc) n n))
  rw [pow_succ', ← mul_assoc 2]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

/-- The last domain of the label localised to the body contains the shell. -/
theorem IsSmallOld.shell_subset_labelSeqOn_Ω (hX : ℓ.IsSmallOld P X) (𝔟 : BoundaryParams C G)
    (hL : 28 ≤ C.L) : shell ⊆ (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0)).Ω n := by
  rw [labelSeqOn, DomainSeq.localisedSeq_Ω_of_le le_rfl]
  have hn := hX.oldOrder_lt
  have h := componentNbhd_one_subset_minimalDomain (ℓ := ℓ) (X := X) (k := 0) hL 𝔟.M₁_le
    𝔟.eMc_add_two_le
  exact subset_inter ((sdiff_subset_sdiff (h.trans (minimalDomain_subset (by omega)))
    subset_rfl).trans (hX.bodyDomain_sdiff_subset_Ω (by norm_num))) (sdiff_subset.trans h)

/-- The last domain of the new sequence localised to the enlarged body contains the shell. -/
theorem AreSmallOld.shell_subset_newSeqOn_Ω {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    (h𝒳 : ℓ.AreSmallOld P 𝒳) (hX : X ∈ 𝒳) (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L) :
    shell ⊆ (h𝒳.newSeqOn 𝔟 hL (ℓ.bodyDomain X 2)).Ω n := by
  rw [AreSmallOld.newSeqOn, DomainSeq.localisedSeq_Ω_of_le le_rfl]
  have hn := (h𝒳 X hX).oldOrder_lt
  have h := componentNbhd_one_subset_minimalDomain (ℓ := ℓ) (X := X) (k := 2) hL 𝔟.M₁_le
    𝔟.eMc_add_two_le
  exact subset_inter ((sdiff_subset_sdiff (h.trans (minimalDomain_subset (by omega)))
    subset_rfl).trans (((h𝒳 X hX).bodyDomain_sdiff_subset_Ω (by norm_num)).trans
      ((h𝒳.Ω_subset_chainOldΩ n).trans (chainOldΩ_subset_chainNewΩ n)))) (sdiff_subset.trans h)

/-- A bond within the shell has no end in the second shrink `X^{∼-2}`. -/
theorem notMem_bondsMeeting_of_mem_shell {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ C.bondsWithin i hi (shell)) : b ∉ C.bondsMeeting i hi I₂ := by
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
  exact fun h ↦ (Scales.mem_bondsMeeting.1 h).elim (mem_sdiff.1 h₁).2 (mem_sdiff.1 h₂).2

/-- **The box `Λ_X` lies in the second shrink** (Core, `lem:reduced-regions`(ii), as used in the
proof of `lem:component-hypotheses`(ii)): `Λ_X ⊆ W_{n-1} ⊆ X ∖ Ω_n = X^{∼-2}`. -/
theorem IsSmallOld.treatedBox_subset_componentInterior_two (hX : ℓ.IsSmallOld P X) :
    ℓ.treatedBox P X ⊆ I₂ := by
  have h₁ := hX.isActive.oldOrder_lt_baseOrder
  have h₂ := hX.isActive.baseOrder_add_one_lt
  rw [← hX.unionSites_sdiff_Ω_eq_componentInterior_two, hX.unionSites_sdiff_Ω_eq_oldNbhd]
  exact (hX.oldNbhd_subset_oldNbhd h₁.le (by omega) (by omega) (by norm_num)).trans
    (oldNbhd_mono (Nat.zero_le 8))

/-- **The regions `D_j` of the stages lie in the second shrink** (Core, `def:label-data`(iii)):
`D_j ⊆ W_j^{∼8} ⊆ X^{∼-2}` for `h ≤ j < n`. -/
theorem IsSmallOld.stageDomain_subset_componentInterior_two (hX : ℓ.IsSmallOld P X) {j : ℕ}
    (hj : P.oldOrder n ≤ j) (hjn : j < n) : ℓ.stageDomain P X j ⊆ I₂ := by
  rw [← hX.unionSites_sdiff_Ω_eq_componentInterior_two, hX.unionSites_sdiff_Ω_eq_oldNbhd]
  refine (hX.stageDomain_subset_oldNbhd j).trans ?_
  rcases (Nat.le_sub_one_of_lt hjn).eq_or_lt with rfl | h
  · exact subset_rfl
  · exact (hX.oldNbhd_subset_oldNbhd hj h (by omega) (by norm_num)).trans
      (oldNbhd_mono (Nat.zero_le 8))

/-- `W_h^{∼1}` lies in the second shrink. -/
theorem IsSmallOld.oldNbhd_one_subset_componentInterior_two (hX : ℓ.IsSmallOld P X) :
    ℓ.oldNbhd X (P.oldOrder n) 1 ⊆ I₂ := by
  have h₁ := hX.isActive.oldOrder_lt_baseOrder
  have h₂ := hX.isActive.baseOrder_add_one_lt
  exact ((hX.oldNbhd_subset_oldNbhd le_rfl h₁ (by omega) (by norm_num)).trans
    (oldNbhd_mono (Nat.zero_le 4))).trans hX.treatedBox_subset_componentInterior_two

/-! ### Data which agree on the shell -/

variable [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **Data which agree on the common bonds of the shell satisfy the condition of the Wilson tail
with `b = 0`** (Core, `lem:component-hypotheses`(ii)). -/
theorem IsWilsonTailData.of_eq {e₁ e₂ R₁ R₂ : ℕ} {he₁ : e₁ ≤ C.mT} {he₂ : e₂ ≤ C.mT} {aStar : ℝ}
    {D₁ : DomainSeq C.toScales e₁ he₁ R₁} {D₂ : DomainSeq C.toScales e₂ he₂ R₂}
    {W₁ W₂ : Finset (Site C.size)} {V₁ V₂ : Data G C.toScales}
    (h₁ : IsRegularData hr D₁ W₁ V₁ (2 * aStar)) (h₂ : IsRegularData hr D₂ W₂ V₂ (2 * aStar))
    (h : ∀ i (hi : i ≤ C.k), ∀ c ∈ D₁.layerBonds i hi, c ∈ D₂.layerBonds i hi →
      c ∈ C.bondsWithin i hi W₁ → c ∈ C.bondsWithin i hi W₂ → c ∈ C.bondsWithin i hi (shell) →
      V₁ i c.1 c.2 = V₂ i c.1 c.2) :
    ℓ.IsWilsonTailData X hr hG aStar 0 D₁ D₂ W₁ W₂ V₁ V₂ where
  regular_left := h₁
  regular_right := h₂
  nonneg := le_rfl
  close i hi c hc₁ hc₂ hw₁ hw₂ hs :=
    ⟨0, by simp, by rw [LieSpace.expChart_zero, one_mul, h i hi c hc₁ hc₂ hw₁ hw₂ hs]⟩

/-- **The straight extensions of two fields agree off the box** (Core, `def:box-pair`, the proof of
`lem:component-hypotheses`(ii)), if the fields agree on the bonds in `X` with no end in `Λ_X`: at
every bond of `T^{(i)}`, `i ≤ n`, in `X` with no end in `X^{∼-2} ⊇ Λ_X`. -/
theorem IsSmallOld.cubeData_eq_of_outerBonds (hX : ℓ.IsSmallOld P X) (hr : G.IsLogRadius r)
    {V V' : GField G (C.cellNum n)}
    (h : ∀ c ∈ C.outerBonds n ℓ.ord_le W (ℓ.treatedBox P X), V c.1 c.2 = V' c.1 c.2) {i : ℕ}
    {hi : i ≤ C.k} (hin : i ≤ n) {c : Fin 4 × Site (C.cellNum i)} (hcX : c ∈ C.bondsWithin i hi W)
    (hc : c ∉ C.bondsMeeting i hi I₂) :
    cubeData C hr n ℓ.ord_le V i c.1 c.2 = cubeData C hr n ℓ.ord_le V' i c.1 c.2 := by
  have hZ : (C.cells n ℓ.ord_le).IsUnion (W \ ℓ.treatedBox P X) :=
    ((CubeGrid.isUnion_unionSites X).sdiff hX.isUnion_treatedBox).of_dvd
      (C.cells_side_dvd_pi ℓ.ord_le)
  have he : EqOnBondsIn (n := C.cellNum n)
      ((C.cells n ℓ.ord_le).pointsIn (W \ ℓ.treatedBox P X)) V V' := by
    intro b hb
    obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 (Scales.mem_bondsWithin_iff_mem_bondsIn.2 hb)
    refine h b (Scales.mem_outerBonds.2 ⟨Scales.mem_bondsWithin.2
      ⟨(mem_sdiff.1 h₁).1, (mem_sdiff.1 h₂).1⟩, fun h ↦ ?_⟩)
    exact (Scales.mem_bondsMeeting.1 h).elim (mem_sdiff.1 h₁).2 (mem_sdiff.1 h₂).2
  refine Data.eqOnBondsUpTo_iff.1 (he.eqOnBondsUpTo_cubeData hr hZ) i hi hin c
    (Scales.mem_bondsWithin_iff_mem_bondsIn.1 ?_)
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hcX
  have hc' := not_or.1 (mt Scales.mem_bondsMeeting.2 hc)
  have hsub := hX.treatedBox_subset_componentInterior_two
  exact Scales.mem_bondsWithin.2 ⟨mem_sdiff.2 ⟨h₁, fun h ↦ hc'.1 (hsub h)⟩,
    mem_sdiff.2 ⟨h₂, fun h ↦ hc'.2 (hsub h)⟩⟩

/-! ### The five pairs of the lemma -/

local notation "Y₁" => Label.bodyDomain ℓ X 0
local notation "Y₃" => Label.bodyDomain ℓ X 2

variable (ℓ P X) in
/-- **The agreements of the data of the Wilson tail** (Core, `lem:component-hypotheses`(ii),
`def:chain-pair`(i), `def:label-data`(i), (iii), `def:box-pair`), for a gauge field `F`, the data
`V₁` of the body, the data `V₀` of the component and the field `V` of the box.  They are the fields
`chain`, `label` and `outer` of `AreSmallOld.IsWilsonTailAt`. -/
structure WilsonTailDataAgree (𝔟 : BoundaryParams C G) (F : GField G C.size)
    (V₁ V₀ : Data G C.toScales) (V : GField G (C.cellNum n)) : Prop where
  /-- On the bonds of the layers of the label in the body, `V₁` is `V₀` in `X^{∼-1}`, and the
  averages of `F` elsewhere. -/
  chain : ∀ i (hi : i ≤ C.k), ∀ c ∈ ℓ.toDomainSeq.layerBonds i hi, c ∈ C.bondsWithin i hi Y₁ →
    V₁ i c.1 c.2 = if c ∈ C.bondsWithin i hi (ℓ.componentInterior X) then V₀ i c.1 c.2
      else Data.averages 𝔟.hr F i c.1 c.2
  /-- On the bonds of the layers of the label localised to `X` with no end in `X^{∼-2}`, `V₀` is the
  straight extension of `M^n(F)`. -/
  label : ∀ i (hi : i ≤ C.k), ∀ c ∈ (ℓ.labelSeqOn 𝔟 W).layerBonds i hi, c ∈ C.bondsWithin i hi W →
    c ∉ C.bondsMeeting i hi I₂ →
      V₀ i c.1 c.2 = cubeData C 𝔟.hr n ℓ.ord_le (Data.averages 𝔟.hr F n) i c.1 c.2
  /-- On the bonds of `T^{(n)}` in `X` with no end in `Λ_X`, `V` is `M^n(F)`. -/
  outer : ∀ c ∈ C.outerBonds n ℓ.ord_le W (ℓ.treatedBox P X),
    V c.1 c.2 = Data.averages 𝔟.hr F n c.1 c.2

namespace WilsonTailDataAgree

variable {𝔟 : BoundaryParams C G} {F : GField G C.size} {V₁ V₀ : Data G C.toScales}
  {V : GField G (C.cellNum n)} (h : ℓ.WilsonTailDataAgree P X 𝔟 F V₁ V₀ V)
include h

/-- **In the shell the data of the body are the averages of `F`** (Core, the proof of
`lem:component-hypotheses`(ii)), on the bonds of `T^{(n)}`. -/
theorem chain_eq_averages (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
    {c : Fin 4 × Site (C.cellNum n)} (hc : c ∈ C.bondsWithin n ℓ.ord_le (shell)) :
    V₁ n c.1 c.2 = Data.averages 𝔟.hr F n c.1 c.2 := by
  have hY : ℓ.componentNbhd X 1 ⊆ Y₁ :=
    (CubeGrid.enlargeSites_mono_left _ one_le_two _).trans componentNbhd_two_subset_bodyDomain
  have hΩ := Scales.mem_bondsWithin.1 (Scales.bondsWithin_mono ((sdiff_subset_sdiff hY
    subset_rfl).trans (hX.bodyDomain_sdiff_subset_Ω (by norm_num))) hc)
  have hcL : c ∈ ℓ.toDomainSeq.layerBonds n ℓ.ord_le := by
    rw [DomainSeq.mem_layerBonds, show ℓ.toDomainSeq.Ω (n + 1) = ∅ from ℓ.Ω_of_lt _ n.lt_succ_self]
    exact ⟨.inl hΩ.1, by simp⟩
  rw [h.chain n _ c hcL (Scales.bondsWithin_mono (sdiff_subset.trans hY) hc)]
  split_ifs with hI
  · have hmin := Scales.mem_bondsWithin.1 (Scales.bondsWithin_mono
      (componentInterior_subset_minimalDomain (ℓ := ℓ) (X := X) hL 𝔟.M₁_le 𝔟.eMc_add_two_le le_rfl)
      hI)
    have hcD : c ∈ (ℓ.labelSeqOn 𝔟 W).layerBonds n ℓ.ord_le := by
      rw [DomainSeq.mem_layerBonds, labelSeqOn, DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self,
        DomainSeq.localisedSeq_Ω_of_le le_rfl]
      exact ⟨.inl (mem_inter.2 ⟨hΩ.1, hmin.1⟩), by simp⟩
    rw [h.label n _ c hcD (Scales.bondsWithin_mono (componentInterior_subset X) hI)
      (notMem_bondsMeeting_of_mem_shell hc), cubeData_self]
  · rfl

/-- **The pair (1) of the Wilson tail**: `c₁` and `c^{(0)}_X` (Core,
`lem:component-hypotheses`(ii)). -/
theorem inner (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) {aStar : ℝ} {W₁ : Finset (Site C.size)}
    (h₁ : IsRegularData 𝔟.hr (ℓ.labelSeqOn 𝔟 Y₁) W₁ V₁ (2 * aStar))
    (h₂ : IsRegularData 𝔟.hr (ℓ.labelSeqOn 𝔟 W) W V₀ (2 * aStar)) :
    ℓ.IsWilsonTailData X 𝔟.hr 𝔟.hG aStar 0 (ℓ.labelSeqOn 𝔟 Y₁) (ℓ.labelSeqOn 𝔟 W) W₁ W V₁ V₀ :=
  .of_eq h₁ h₂ fun i hi c hc₁ hc₂ _ hw hs ↦ by
    obtain rfl := DomainSeq.eq_of_mem_layerBonds_of_subset_Ω
      (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) (hX.shell_subset_labelSeqOn_Ω 𝔟 hL) hc₁ hs
    rw [h.chain_eq_averages hX hL hs, h.label _ hi c hc₂ hw (notMem_bondsMeeting_of_mem_shell hs),
      cubeData_self]

/-- **The pair (3) of the Wilson tail**: `U^r_0` and `U_{n,X}` (Core,
`lem:component-hypotheses`(ii)), for a sequence with `Ω_{n+1} = ∅`. -/
theorem box (hX : ℓ.IsSmallOld P X) {aStar : ℝ} {e R : ℕ} {he : e ≤ C.mT}
    {S : DomainSeq C.toScales e he R} (hS : S.Ω (n + 1) = ∅)
    (h₁ : IsRegularData 𝔟.hr S W (cubeData C 𝔟.hr n ℓ.ord_le V) (2 * aStar))
    (h₂ : IsRegularData 𝔟.hr S W
      (cubeData C 𝔟.hr n ℓ.ord_le (Data.averages 𝔟.hr F n)) (2 * aStar)) :
    ℓ.IsWilsonTailData X 𝔟.hr 𝔟.hG aStar 0 S S W W (cubeData C 𝔟.hr n ℓ.ord_le V)
      (cubeData C 𝔟.hr n ℓ.ord_le (Data.averages 𝔟.hr F n)) :=
  .of_eq h₁ h₂ fun _ _ _ hc _ hw _ hs ↦ hX.cubeData_eq_of_outerBonds 𝔟.hr h.outer
    (DomainSeq.le_of_mem_layerBonds hS hc) hw (notMem_bondsMeeting_of_mem_shell hs)

/-- **The pair (4) of the Wilson tail**: `c^{full}_3` and `c₁` (Core,
`lem:component-hypotheses`(ii)). -/
theorem body {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) (hX : X ∈ 𝒳)
    (hL : 28 ≤ C.L) {aStar : ℝ} {W₁ W₂ : Finset (Site C.size)}
    (h₁ : IsRegularData 𝔟.hr (h𝒳.newSeqOn 𝔟 hL Y₃) W₁ (Data.averages 𝔟.hr F) (2 * aStar))
    (h₂ : IsRegularData 𝔟.hr (ℓ.labelSeqOn 𝔟 Y₁) W₂ V₁ (2 * aStar)) :
    ℓ.IsWilsonTailData X 𝔟.hr 𝔟.hG aStar 0 (h𝒳.newSeqOn 𝔟 hL Y₃) (ℓ.labelSeqOn 𝔟 Y₁) W₁ W₂
      (Data.averages 𝔟.hr F) V₁ :=
  .of_eq h₁ h₂ fun i hi c hc₁ _ _ _ hs ↦ by
    obtain rfl := DomainSeq.eq_of_mem_layerBonds_of_subset_Ω
      (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) (h𝒳.shell_subset_newSeqOn_Ω hX 𝔟 hL) hc₁ hs
    exact (h.chain_eq_averages (h𝒳 X hX) hL hs).symm

/-- **The pair (5) of the Wilson tail**: `c^{(0)}_X` and `U^r_0` (Core,
`lem:component-hypotheses`(ii)).  On the outer bonds of the localisations to `X`, of lower layers,
both data are the straight extension of `M^n(F)`. -/
theorem collar (hX : ℓ.IsSmallOld P X) {aStar : ℝ} {e R : ℕ} {he : e ≤ C.mT}
    {S : DomainSeq C.toScales e he R}
    (h₁ : IsRegularData 𝔟.hr (ℓ.labelSeqOn 𝔟 W) W V₀ (2 * aStar))
    (h₂ : IsRegularData 𝔟.hr S W (cubeData C 𝔟.hr n ℓ.ord_le V) (2 * aStar)) :
    ℓ.IsWilsonTailData X 𝔟.hr 𝔟.hG aStar 0 (ℓ.labelSeqOn 𝔟 W) S W W V₀
      (cubeData C 𝔟.hr n ℓ.ord_le V) :=
  .of_eq h₁ h₂ fun i hi c hc _ hw _ hs ↦ by
    have ho := notMem_bondsMeeting_of_mem_shell hs
    rw [h.label i hi c hc hw ho, hX.cubeData_eq_of_outerBonds 𝔟.hr h.outer
      (DomainSeq.le_of_mem_layerBonds (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hc) hw ho]

end WilsonTailDataAgree

/-- **The pair (2) of the Wilson tail**: `c^{full}_3` and `U_{n,X}` (Core,
`lem:component-hypotheses`(ii)).  On the bonds of the layer `n` both data are `M^n(F)`. -/
theorem AreSmallOld.isWilsonTailData_free {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    (h𝒳 : ℓ.AreSmallOld P 𝒳) (hX : X ∈ 𝒳) (hL : 28 ≤ C.L) {𝔟 : BoundaryParams C G}
    {F : GField G C.size} {aStar : ℝ} {W₁ : Finset (Site C.size)} {e R : ℕ} {he : e ≤ C.mT}
    {S : DomainSeq C.toScales e he R}
    (h₁ : IsRegularData 𝔟.hr (h𝒳.newSeqOn 𝔟 hL Y₃) W₁ (Data.averages 𝔟.hr F) (2 * aStar))
    (h₂ : IsRegularData 𝔟.hr S W
      (cubeData C 𝔟.hr n ℓ.ord_le (Data.averages 𝔟.hr F n)) (2 * aStar)) :
    ℓ.IsWilsonTailData X 𝔟.hr 𝔟.hG aStar 0 (h𝒳.newSeqOn 𝔟 hL Y₃) S W₁ W (Data.averages 𝔟.hr F)
      (cubeData C 𝔟.hr n ℓ.ord_le (Data.averages 𝔟.hr F n)) :=
  .of_eq h₁ h₂ fun i hi c hc₁ _ _ _ hs ↦ by
    obtain rfl := DomainSeq.eq_of_mem_layerBonds_of_subset_Ω
      (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) (h𝒳.shell_subset_newSeqOn_Ω hX 𝔟 hL) hc₁ hs
    rw [cubeData_self]

/-! ### The data of the component at a real pair -/

/-- **Near the complement of `X` the data of the stages are the straight extension of the averages**
(Core, `def:label-data`(i), (iii), the proof of `lem:component-hypotheses`(ii)), at every real pair:
let the data `Z = 𝖵^{(N)}_X` of the last stage be formed with the averages `Vn`, which on the bonds
in `X` are those of a gauge field `U`.  Then at the bonds of the layers of `𝒮^X_m` in `X` with no
end in `X^{∼-2}` the data `𝖵^{(m)}_X` are the averages of the straight extension of `U`, whatever
the coordinates `B` of the stages are.  The box, `W_h^{∼1}` and the regions `D_j`, where the data
are others, lie in `X^{∼-2}`. -/
theorem IsSmallOld.realLabelData_eq_cubeData {P : ROperationParams}
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    {Z : Data G C.toScales} {Vn : Config N (C.cellNum n)} {V₀ : ComplexData N C.toScales}
    {B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ} {F : ComplexData N C.toScales}
    (hZ : Z.toComplex = hX.lastStageData hL 𝔫 Vn V₀ B' F) {U : GField G (C.cellNum n)}
    (hU : ∀ b ∈ C.bondsWithin n ℓ.ord_le W, Vn b.1 b.2 = U.toConfig b.1 b.2)
    (B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG) (m : ℕ)
    (hm : P.oldOrder n + m ≤ n) {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi) (hbX : b ∈ C.bondsWithin i hi W)
    (hbI : b ∉ C.bondsMeeting i hi I₂) :
    hX.realLabelData hL 𝔫 Z B m i b.1 b.2 = cubeData C 𝔫.cubeTest.hr n ℓ.ord_le U i b.1 b.2 := by
  by_cases hmn : P.oldOrder n + m < n
  · have hD : b ∉ C.bondsMeeting i hi (ℓ.stageDomain P.toOperationParams X (P.oldOrder n + m)) :=
      fun h ↦ hbI (Scales.bondsMeeting_mono
        (hX.stageDomain_subset_componentInterior_two (Nat.le_add_right _ m) hmn) h)
    rw [hX.realLabelData_of_lt hL 𝔫 hmn, realStageStep]
    refine Eq.trans ?_ (realLabelData_eq_cubeData hX hL 𝔫 hZ hU B (m + 1) (by omega)
      (hX.mem_layerBonds_stageLocalSeq_succ hL 𝔫 hmn hi hb fun _ h ↦ (hD h).elim) hbX hbI)
    rcases eq_or_ne i (P.oldOrder n + m) with rfl | hij
    · refine stageFieldData_apply_of_notMem fun hmem ↦ ?_
      rw [hX.fine_stageCoordinateSets] at hmem
      exact hD (mem_stageFineBonds.1 ((mem_map' _).1 hmem)).1
    · exact congrFun₂ (stageFieldData_of_ne hij) _ _
  have hmN : m = P.depth := by
    have := hX.isActive.depth_lt
    unfold OperationParams.oldOrder at hm hmn
    omega
  subst hmN
  have hin := DomainSeq.le_of_mem_layerBonds (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hb
  rw [hX.realLabelData_of_not_lt hL 𝔫 hmn]
  refine Subtype.ext ((congrFun₂ (congrFun hZ i) b.1 b.2).trans ?_)
  have hbox : b ∉ hX.boxBonds hL i hi := fun h ↦ hbI (Scales.bondsMeeting_mono
    (sdiff_subset.trans hX.treatedBox_subset_componentInterior_two) ((hX.mem_boxBonds hL).1 h).2.1)
  rw [lastStageData, ComplexData.piecewise_apply_of_mem hi (mem_inter.2 ⟨hb, hbX⟩),
    ComplexData.piecewise_apply_of_notMem hi hbox,
    ComplexData.piecewise_apply_of_notMem hi fun h ↦ hbI (Scales.bondsMeeting_mono
      hX.oldNbhd_one_subset_componentInterior_two h),
    Scales.complexStraightData_congr (isUnion_cells_unionSites ℓ X) hU hin hbX,
    ← toComplex_cubeData_apply 𝔫.cubeTest.hr C _ _ hin]
  rfl
termination_by n - m
decreasing_by omega

omit [CompactSpace G.carrier] in
/-- The sequence of the stage `0` localised to `X` is that of the label (Core,
`def:successive-sequences`(i), (iii)). -/
theorem IsSmallOld.stageLocalSeq_zero (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) :
    hX.stageLocalSeq hL 𝔫 0 = ℓ.labelSeqOn 𝔫.toBoundaryParams W :=
  DomainSeq.ext (funext fun i ↦ by
    simp only [stageLocalSeq, labelSeqOn, DomainSeq.localisedSeq_Ω, stageSeq_Ω, stageΩ_zero]
    rfl)

/-! ### The new background -/

variable [NeZero N]

/-- **At the new background the data of the Wilson tail agree on the shell** (Core,
`lem:component-hypotheses`(ii), its proof): there is `c > 0`, depending on `G`, `r` and `L`, such
that for `B₃ε₁ ≤ c` and a continuation `U` of the new background `U_n` the agreements hold in a
treated component `X` for the averages of the background `U^{(0)}_n` of the label, the data
`𝖵^{(0)}_X` formed with the averages of `U_n`, and the background `V^r_Λ` of the box of `X` at the
field `V_n` after the operation, for every isometry `R` and number `s`: it is `V_n` on the bonds
with no end in the box.  The data `V₀` of the label have to be `𝖵^{(0)}_X` in `X^{∼-1}`, as
`exists_labelData_apply_eq` gives. -/
theorem RChoice.ChainHyp.exists_wilsonTailDataAgree {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {𝔫 : StageNumbers C G}, 𝔫.cubeTest.r = r → ∀ {hL : 28 ≤ C.L} {ρ : ℓ.RChoice}
      {hρ : ρ.TreatsSmallOld P.toOperationParams}
      {K' : MinimiserConstants G 𝔫.toBoundaryParams.r C.L} {Kd : BackgroundFieldNumbers}
      {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ} {V W₀ V₀ : Data G C.toScales}
      {VΛ Vn : GField G (C.cellNum n)}
      (_ : ρ.ChainHyp 𝔫.toBoundaryParams hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
      (_ : ThirdLinkHyp hρ 𝔫.toBoundaryParams hL ε₁ α₀ α₁ V W₀ V₀),
      K'.IsMinimalOrbit 𝔫.cubeTest.hr 𝔫.cubeTest.hG → K'.B₃ * ε₁ ≤ c → ∀ {U : GField G C.size},
      restrict (ℓ.chainNewSupport ρ.treated) U =
        ρ.chainNewMember 𝔫.toBoundaryParams hL hρ V Vn →
      ∀ {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.treated) {Z : Data G C.toScales}
        {W' : ComplexData N C.toScales}
        {B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ}
        {F : ComplexData N C.toScales}
        {B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG},
      Z.toComplex = (hρ X hX).lastStageData hL 𝔫 (C.complexAverages U.toConfig n) W' B' F →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
        b ∈ C.bondsWithin i hi (ℓ.componentInterior X) →
          (hρ X hX).realLabelData hL 𝔫 Z B 0 i b.1 b.2 = V₀ i b.1 b.2) →
      ∀ (R : SignedPerm (Fin 4)) (s : ℝ),
      ℓ.WilsonTailDataAgree P.toOperationParams X 𝔫.toBoundaryParams U
        (Data.averages 𝔫.cubeTest.hr (ℓ.backgroundField 𝔫.cubeTest 𝔫.𝔱 V₀))
        ((hρ X hX).realLabelData hL 𝔫 Z B 0) (ℓ.boxBackgroundAt P X 𝔫 R s Vn) := by
  obtain ⟨c₁, hc₁, Hnew⟩ := exists_complexAverages_eq_newField hr L
  obtain ⟨c₂, hc₂, Havg⟩ := exists_complexAverages_eq_averages hr L
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun {C} hCL {n ℓ P 𝔫} h𝔫 {hL ρ hρ K' Kd K ε₁ α₀ α₁ V W₀ V₀ VΛ
    Vn} H H₀ hK hεc {U} hU {X} hX {Z W' B' F B} hZ hlabel R s ↦ ?_⟩
  have hn : n ≠ 0 := by have := (hρ X hX).oldOrder_lt; omega
  have hY := hρ.isChainDomains_bodyDomain hX 𝔫.toBoundaryParams
  have hYW := hρ.bodyDomain_subset_chainNewSupport (P := P.toOperationParams) hX (Nat.zero_le 3)
  have hnew := Hnew hCL h𝔫 H hK (hεc.trans (min_le_left _ _)) hU hX
  -- on the bonds of `T^{(n)}` in `X` the averages of `U` are those with values in `G`
  have havg (b) (hb : b ∈ C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)) :
      C.complexAverages U.toConfig n b.1 b.2 =
        (Data.averages 𝔫.cubeTest.hr U n).toConfig b.1 b.2 := by
    have hbX := Scales.mem_bondsWithin.1 hb
    have hW₃ : (C.pi n ℓ.ord_le).unionSites X ⊆ ℓ.bodyDomain X 2 := unionSites_subset_bodyDomain
    refine Havg hCL h𝔫 H hK (hεc.trans (min_le_right _ _)) hU (Y := ℓ.bodyDomain X 2)
      isUnion_bodyDomain n ℓ.ord_le b ?_ (Scales.bondsWithin_mono (subset_inter hW₃
        ((unionSites_subset_treatedRegion hX).trans subset_union_right)) hb)
    rw [DomainSeq.mem_layerBonds, AreSmallOld.newSeqOn,
      DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self, DomainSeq.localisedSeq_Ω_of_le le_rfl]
    exact ⟨.inl (mem_inter.2 ⟨hρ.unionSites_subset_chainNewSeq_Ω hL hX hbX.1,
      componentNbhd_one_subset_minimalDomain hL 𝔫.M₁_le 𝔫.eMc_add_two_le
        (ℓ.unionSites_subset_componentNbhd X hbX.1)⟩), by simp⟩
  refine ⟨fun i hi c hc hcY ↦ ?_, fun i hi c hc hcX hcI ↦ ?_, fun c hc ↦ ?_⟩
  · have h₀ := H₀.background_mem_regularFields H.isOfMinimiser hK hn H.ε₁_pos.le H.ε₁_le_a₁v
    obtain ⟨W₁, -⟩ := H.isOfMinimiser.exists_support_toDomainSeq_eq_supportPlus ℓ
    refine (DomainSeq.averages_extend_background_of_mem_layerBonds h₀.2 ℓ.hasCollar_supportPlus
      (H.isOfMinimiser.minimiserHyp hK 𝔫.eMc_le_eM _ W₁).two_mul_L_le hc).trans ?_
    split_ifs with hI
    · exact (hlabel i hi c hc hI).symm
    · refine (H.averages_eq_label_of_notMem_componentInterior H₀ hK hY.unionSites_subset hU hc
        (Scales.bondsWithin_mono (subset_inter subset_rfl hYW) hcY) fun X' hX' ↦ ?_).symm
      rw [hρ.componentsIn_bodyDomain hX (Nat.zero_le 3), mem_singleton] at hX'
      exact hX' ▸ hI
  · rw [← (hρ X hX).stageLocalSeq_zero hL 𝔫] at hc
    exact (hρ X hX).realLabelData_eq_cubeData hL 𝔫 hZ havg B 0 (hρ X hX).oldOrder_lt.le hc hcX hcI
  · obtain ⟨hcX, hcΛ⟩ := Scales.mem_outerBonds.1 hc
    refine (CubeTestParams.boxBackground_mem_extensions c hcΛ).trans ?_
    exact Subtype.ext ((hnew c hcX).symm.trans (havg c hcX))

end Label

end CoreLean.WilsonLoop
