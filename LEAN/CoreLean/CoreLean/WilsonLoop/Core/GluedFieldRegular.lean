module

public import CoreLean.WilsonLoop.Core.BodyChainReal
public import CoreLean.WilsonLoop.Core.BodySecondConfig
public import CoreLean.WilsonLoop.Core.ChainPairSource
public import CoreLean.WilsonLoop.Core.ChainSecondLink
public import CoreLean.WilsonLoop.Core.InnerRegular

/-!
# The gauge field of the third pair is regular (`lem:glued-admissible`(i))

The third field `𝐇₁` of the chain is formed at the pair whose configuration is the second
configuration `c₂` on the bonds of the outer region `𝒴`, and on the others the configuration `U₂` of
the fields of the term, continued by `1` across the surface `∂𝒲₂` (Core, `Continuum Limit
Drafts/BALABAN_CORE.tex`, `def:chain-fields`).  At a real pair `c₂` is on its support a gauge field
`F₂`, so that this configuration is a gauge field `𝖦'`.  This file proves for the body of a
component `X` that `𝖦'` lies on `𝖻_X^{∼1} ∩ W⁺` in the set `𝔘(C a)` of the old sequence and of that
of the label, if the data `D_h` of the fields of the term are regular with `a` and the plaquettes of
`F₂` are small.

## Main definitions

* `Label.AreSmallOld.chainGluedField`: the gauge field `𝖦'`.

## Main statements

* `Label.AreSmallOld.linkData_pairCutData_eq_one`: the data of `c₂` are `1` in `𝒲₃`.
* `Label.AreSmallOld.outer_eq_one_of_dinf_le`,
  `Label.AreSmallOld.exists_outer_eq_spacingMove_one`: so `F₂` is trivial next to `𝒲₂`, and a small
  move of the trivial field within half the width of the surface.
* `Label.AreSmallOld.restrict_chainGluedField_mem_regularFields`: `lem:glued-admissible`(i) on the
  plaquettes and the current of `𝖦'`, from the regularity of `𝖢₂` and of `F₂`.
* `MinimiserConstants.exists_forall_eventually_chainGluedField_mem_regularFields`: the numbers.
* `DomainSeq.IsRealMinimiser.chainGluedField_eqOnBondsIn`: `𝖦'` is the configuration of the pair.

## Implementation notes

* **Real pairs.**  The Core writes `c₂ = e^{ia₀𝔞''}U'` with a gauge field `U'`, as its pairs are
  complex, and glues `U'` with `U₂`.  At a real pair the form `𝔞'` can vanish, and `𝖦'` is the
  configuration of the pair itself.  The regularity of `c₂` then comes from `thm:minimiser`(i) and
  the size of its plaquettes, in place of `lem:second-pair-frame`(ii).
* **The surface.**  `F₂` is regular for the outer part of the cut sequence, whose domains are finer
  next to the surface than those of the old one.  The passage to the old sequence is that of
  `lem:inner-regular`, from the other side: `exists_eq_spacingMove_one_of_data_eq_one` with
  `W_h^{∼3}(X)` for the set where the data are trivial.
* **The localisation.**  The conclusion is for the sequences localised to `𝖻_X^{∼1}`, as `F₂` is the
  minimiser of a localised sequence: next to the complement of `𝖻_X^{∼1}` it is regular only in the
  units of the localisation.  On the cubes of `(𝖻_X^{∼1})⁻`, on which `𝐇₁` is formed, the localised
  domains are those of the sequence itself (`DomainSeq.Ω_inter_enlargeSites_grid_subset`).

## References

* Core `lem:glued-admissible`(i), `lem:inner-regular`, `lem:cut-source-size` (the step on the
  configuration at the surface), `prop:chain-regular`, `def:chain-fields`, `def:chain-pair`,
  `def:regular-fields`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks

open scoped Label

variable {N : ℕ} {G : GaugeGroup N}

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳)
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳)

section Geometry

include h𝒳 hX

/-- The points of `𝒲_r` within the width `M R_{h+1} a_{h+1}` of `W_h^{∼q}(X)` belong to the same
component. -/
theorem mem_oldNbhd_of_dinf_le {q r : ℕ} (hq : q ≤ 9) (hr : r ≤ 10) {x y : Site C.size}
    (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) q) (hy : y ∈ ℓ.chainNbhd P 𝒳 r)
    (hxy : dinf x y ≤ chainWidth C n P) : y ∈ ℓ.oldNbhd X (P.oldOrder n) r := by
  refine (h𝒳.mem_chainNbhd_iff_of_mem_unionSites hX hr
    ((h𝒳 X hX).oldNbhd_subset_unionSites (k := q + 1) le_rfl (h𝒳 X hX).oldOrder_lt (by omega) ?_)).1
      hy
  by_contra h
  have key := distGE_oldNbhd (ℓ := ℓ) (X := X) (h𝒳 X hX).oldOrder_lt q 1 x hx y (mem_compl.2 h)
  have hpos : 0 < chainWidth C n P :=
    Nat.mul_pos (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)) (pow_pos C.L_pos _)
  rw [one_mul] at key
  change chainWidth C n P ≤ _ at key
  omega

/-- The points of `𝖻_X^{∼k}` in `𝒲₃` belong to the component `X`. -/
theorem mem_oldNbhd_three_of_mem_bodyDomain {k : ℕ} (hk : k ≤ 3) {x : Site C.size}
    (hx : x ∈ ℓ.bodyDomain X k) (hx₃ : x ∈ ℓ.chainNbhd P 𝒳 3) :
    x ∈ ℓ.oldNbhd X (P.oldOrder n) 3 := by
  obtain ⟨X', hX', hxX'⟩ := mem_chainNbhd.1 hx₃
  have hX₃ := h𝒳 X' hX'
  have hx' := hX₃.oldNbhd_subset_unionSites le_rfl hX₃.oldOrder_lt (by norm_num) hxX'
  by_cases hne : X' = X
  · exact hne ▸ hxX'
  · exact (disjoint_left.1 ((h𝒳 X hX).disjoint_bodyDomain (h𝒳 X' hX').mem_largeComponents hne hk)
      hx hx').elim

/-- `W_h^{∼3}(X)` lies in the last domain of the localisation to `𝖻_X^{∼k}`. -/
theorem oldNbhd_three_subset_minimalDomain (hL : 28 ≤ C.L) (𝔟 : BoundaryParams C G) {k : ℕ} :
    ℓ.oldNbhd X (P.oldOrder n) 3 ⊆ minimalDomain C.toScales 𝔟.eMc 𝔟.M₁ (ℓ.bodyDomain X k) n :=
  (h𝒳.oldNbhd_three_subset_componentInterior hX (by norm_num)).trans
    ((componentInterior_subset_minimalDomain hL 𝔟.M₁_le 𝔟.eMc_add_two_le le_rfl).trans
      (minimalDomain_mono unionSites_subset_bodyDomain n))

end Geometry

/-! ### The second configuration next to the surface -/

section Outer

variable [CompactSpace G.carrier] {𝔟 : BoundaryParams C G} (hL : 28 ≤ C.L) {k : ℕ} (hk : k ≤ 3)

omit [CompactSpace G.carrier] in
include hX in
/-- **The data of the second configuration are trivial in `𝒲₃ \ 𝒲₂`** (Core, `def:chain-pair`(i),
(iv); the proof of `lem:cut-source-size`, the step on the configuration at the surface): there the
bonds of the layers of the localised sequence are bonds of the layers of the outer part, on which
the data are `𝖵^c[𝐔]`, and these are `1` in `𝒲₃` off `𝒲₁`. -/
theorem linkData_pairCutData_eq_one {W₀ : ComplexData N C.toScales} {U c₀ : Config N C.size}
    {H : Form1 N C.size} {j : ℕ} {hj : j ≤ C.k} {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∈ (h𝒳.outerSeqOn 𝔟 hL (ℓ.bodyDomain X k)).layerBonds j hj)
    (hbY : b ∈ C.bondsWithin j hj (ℓ.oldNbhd X (P.oldOrder n) 3 ∩ ℓ.chainOuterRegion P 𝒳)) :
    outerSeq[h𝒳, hL, 𝔟].linkData (ℓ.pairCutData P 𝒳 W₀ U) H c₀ j b.1 b.2 = 1 := by
  have hb' : b ∈ outerSeq[h𝒳, hL, 𝔟].layerBonds j hj :=
    DomainSeq.mem_layerBonds_of_localisedSeq
      (chainOuterSeq_Ω_succ 𝔟.M₁_le 𝔟.eMc_add_two_le) hb (Scales.bondsWithin_mono
        (inter_subset_left.trans (h𝒳.oldNbhd_three_subset_minimalDomain hX hL 𝔟)) hbY)
  have hcol : ∀ {x}, x ∈ ℓ.oldNbhd X (P.oldOrder n) 3 ∩ ℓ.chainOuterRegion P 𝒳 →
      x ∈ ℓ.chainCollar P 𝒳 := fun hx ↦ by
    obtain ⟨h₃, h₂⟩ := mem_inter.1 hx
    exact mem_chainCollar.2 ⟨mem_chainNbhd.2 ⟨X, hX, h₃⟩,
      fun h ↦ mem_compl.1 h₂ (chainNbhd_mono (by norm_num) h)⟩
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbY
  have hold : ∀ {x}, x ∈ outerSeq[h𝒳, hL, 𝔟].Ω j → x ∈ ℓ.chainOldΩ P 𝒳 j := fun hx ↦
    chainCutΩ_subset_chainOldΩ j (h𝒳.chainOuterSeq_Ω_subset_chainCutSeq_Ω hL 𝔟.M₁_le
      𝔟.eMc_add_two_le j hx)
  have hjh : j ≤ P.oldOrder n := ((DomainSeq.mem_layerBonds _).1 hb').1.elim
    (fun h ↦ h𝒳.le_oldOrder_of_mem_chainCollar hL (hcol h₁) (hold h))
    fun h ↦ h𝒳.le_oldOrder_of_mem_chainCollar hL (hcol h₂) (hold h)
  rw [DomainSeq.linkData_of_mem hj hb']
  refine pairCutData_of_mem_chainCutTrivialBonds (mem_chainCutTrivialBonds.2
    ⟨hjh.trans_lt (h𝒳 X hX).oldOrder_lt, Scales.mem_bondsMeeting.2 (.inl
      (h𝒳.chainNbhd_three_subset_chainReducedRegion (mem_chainCollar.1 (hcol h₁)).1)), fun h ↦ ?_⟩)
  exact (Scales.mem_bondsMeeting.1 h).elim (mem_chainCollar.1 (hcol h₁)).2
    (mem_chainCollar.1 (hcol h₂)).2

include hX hk in
/-- **A field on `𝖻_X^{∼k} ∩ 𝒴` with data which are trivial in `𝒲₃` is trivial next to `𝒲₂`**
(Core, the proof of `lem:glued-admissible`(i)): the bonds with both ends within `M_c a₁` of `𝒲₂` are
bonds of the layer `0`. -/
theorem outer_eq_one_of_dinf_le (hM₁ : 0 < 𝔟.M₁) {V : Data G C.toScales} {F₂ : GField G C.size}
    (hF₂ : SupportField.restrict (ℓ.bodyDomain X k ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)) F₂ ∈
      fieldsWithData 𝔟.hr (h𝒳.outerSeqOn 𝔟 hL (ℓ.bodyDomain X k))
        (ℓ.bodyDomain X k ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)) V)
    (hV : V.EqOnLayers (h𝒳.outerSeqOn 𝔟 hL (ℓ.bodyDomain X k)) (ℓ.oldNbhd X (P.oldOrder n) 3 ∩
      (ℓ.bodyDomain X k ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus))) 1) {b : Fin 4 × Site C.size}
    (hb : b ∈ bondsIn (ℓ.bodyDomain X k ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)))
    (h₁ : ∃ z ∈ ℓ.chainNbhd P 𝒳 2, dinf b.2 z ≤ C.L ^ (𝔟.eMc + 1))
    (h₂ : ∃ z ∈ ℓ.chainNbhd P 𝒳 2, dinf (b.2 + unit _ b.1) z ≤ C.L ^ (𝔟.eMc + 1)) :
    F₂ b.1 b.2 = 1 := by
  have hwidth : C.L ^ (𝔟.eMc + 1) ≤ chainWidth C n P := by
    refine le_trans ?_ (pow_three_mul_le_chainWidth (n := n) (P := P) 𝔟.eMc_add_two_le)
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right C.L_pos (by omega)
  have key : ∀ {x}, x ∈ ℓ.bodyDomain X k ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus) →
      (∃ z ∈ ℓ.chainNbhd P 𝒳 2, dinf x z ≤ C.L ^ (𝔟.eMc + 1)) →
        x ∈ ℓ.oldNbhd X (P.oldOrder n) 3 ∧
          x ∉ (h𝒳.outerSeqOn 𝔟 hL (ℓ.bodyDomain X k)).Ω 1 := fun {x} hx ⟨z, hz, hxz⟩ ↦ by
    obtain ⟨hxk, hx⟩ := mem_inter.1 hx
    have hx₂ := mem_compl.1 (mem_inter.1 hx).1
    refine ⟨h𝒳.mem_oldNbhd_three_of_mem_bodyDomain hX hk hxk (by_contra fun h ↦ ?_), fun hΩ ↦ ?_⟩
    · have := h𝒳.chainWidth_lt_dinf hz h
      rw [dinf_comm] at this
      omega
    · refine h𝒳.notMem_chainCutΩ_one_of_dinf_le hM₁ (by have := 𝔟.eMc_add_two_le; omega)
        (iff_of_false hx₂ (not_not.2 hz)) hxz ?_
      have := h𝒳.chainOuterSeq_Ω_subset_chainCutSeq_Ω hL 𝔟.M₁_le 𝔟.eMc_add_two_le 1
        (DomainSeq.localisedSeq_Ω_subset 1 hΩ)
      rwa [chainCutSeq_Ω] at this
  obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
  obtain ⟨hy₁, hn₁⟩ := key hb₁ h₁
  obtain ⟨hy₂, hn₂⟩ := key hb₂ h₂
  exact (SupportField.extend_of_mem F₂ _ hb).symm.trans (extend_apply_eq_one_of_data_eq_one hF₂ hV
    hb (mem_bondsIn.2 ⟨mem_inter.2 ⟨hy₁, hb₁⟩, mem_inter.2 ⟨hy₂, hb₂⟩⟩) hn₁ hn₂ F₂)

variable [NeZero N] {K : MinimiserConstants G 𝔟.r C.L} {Q : ComparisonConstants} {Cs a₁ a : ℝ}

include hX hk in
/-- **The second configuration next to the surface** (Core, the proof of `lem:glued-admissible`(i),
with the surface step of `prop:chain-regular`): a gauge field which is minimal on `𝖻_X^{∼k} ∩ 𝒴` for
data regular with `a ≤ a₁` and trivial in `𝒲₃` is a small move of the trivial field within half the
width of the surface `∂𝒲₂`, as in `exists_eq_spacingMove_one_of_data_eq_one`. -/
theorem exists_outer_eq_spacingMove_one (h : 𝔟.IsOfMinimiser K)
    (hT : K.HasTrivialDataBound 𝔟.hr 𝔟.hG Q Cs a₁) (hQ : Q.LayerCondition C.L 𝔟.eMc)
    (ha₀ : 0 ≤ a) (ha : a ≤ a₁) {V : Data G C.toScales} {F₂ : GField G C.size}
    (hreg : IsRegularData 𝔟.hr (h𝒳.outerSeqOn 𝔟 hL (ℓ.bodyDomain X k))
      (ℓ.bodyDomain X k ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)) V a)
    (hF₂ : IsMinimal 𝔟.hr (h𝒳.outerSeqOn 𝔟 hL (ℓ.bodyDomain X k))
      (ℓ.bodyDomain X k ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)) 𝔟.hG K.a₀v V
        (SupportField.restrict _ F₂))
    (hV : V.EqOnLayers (h𝒳.outerSeqOn 𝔟 hL (ℓ.bodyDomain X k)) (ℓ.oldNbhd X (P.oldOrder n) 3 ∩
      (ℓ.bodyDomain X k ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus))) 1) :
    ∃ (H : Form1 N C.size) (hH : ∀ μ x, H μ x ∈ G.lie) (w : Site C.size → G.carrier),
      EqOnBondsIn (ℓ.bodyDomain X k ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus) ∩
          ℓ.chainStrip P 𝒳 (chainWidth C n P / 2)) F₂.toConfig
        ((1 : GField G C.size).spacingMove hH w).toConfig ∧
      ∀ x ∈ ℓ.bodyDomain X k ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus) ∩
          ℓ.chainStrip P 𝒳 (chainWidth C n P / 2),
        comparisonFieldSize (1 : GField G C.size) H (C.spacing (P.oldOrder n)) x ≤
          (C.L : ℝ) ^ 8 * Q.Cc C.L * (4 * Cs * K.B₃ * a) := by
  have hlt := (h𝒳 X hX).oldOrder_lt
  have hc := 𝔟.eMc_add_two_le
  have hhalf := minimalDepthBound_add_le_half_chainWidth (n := n) (P := P) hL hc
  set S := ℓ.bodyDomain X k ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)
  -- the points of the localised domains lie in those of the old and of the cut sequence, off `𝒲₂`
  have hout : ∀ {j x}, 1 ≤ j → x ∈ (h𝒳.outerSeqOn 𝔟 hL (ℓ.bodyDomain X k)).Ω j →
      x ∈ ℓ.chainOldΩ P 𝒳 j ∧ x ∉ ℓ.chainNbhd P 𝒳 2 := fun {j x} hj hx ↦ by
    have hx := DomainSeq.localisedSeq_Ω_subset j hx
    refine ⟨chainCutΩ_subset_chainOldΩ j
      (h𝒳.chainOuterSeq_Ω_subset_chainCutSeq_Ω hL 𝔟.M₁_le hc j hx), ?_⟩
    rw [h𝒳.chainOuterSeq_Ω hL 𝔟.M₁_le hc hj] at hx
    exact mem_compl.1 (mem_inter.1 hx).2
  -- the points of `𝒴` next to the surface in the domain of the body belong to the component
  have hstrip : S ∩ ℓ.chainStrip P 𝒳 (chainWidth C n P / 2) ⊆
      ℓ.oldNbhd X (P.oldOrder n) 3 ∩ siteNbhd (ℓ.oldNbhd X (P.oldOrder n) 2)
        (chainWidth C n P / 2) := fun x hx ↦ by
    obtain ⟨hxS, hx⟩ := mem_inter.1 hx
    obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 (mem_inter.1 hx).1
    have hx₃ := h𝒳.mem_oldNbhd_three_of_mem_bodyDomain hX hk (mem_inter.1 hxS).1
      (mem_chainCollar.1 (h𝒳.chainStrip_subset_chainCollar (Nat.div_le_self _ _) hx)).1
    exact mem_inter.2 ⟨hx₃, mem_siteNbhd.2 ⟨y, h𝒳.mem_oldNbhd_of_dinf_le hX (by norm_num)
      (by norm_num) hx₃ hy (hxy.trans (Nat.div_le_self _ _)), hxy⟩⟩
  obtain ⟨H, hH, w, heq, -, -, hsize⟩ := exists_eq_spacingMove_one_of_data_eq_one (P := P)
    (Y := ℓ.oldNbhd X (P.oldOrder n) 3) (B := siteNbhd (ℓ.oldNbhd X (P.oldOrder n) 2)) h hL
    ℓ.ord_le hT hQ ha₀ ha (h.exists_support_outerSeqOn h𝒳 hL isUnion_bodyDomain) hreg hF₂
    (fun _ he' he ↦ (isUnion_oldNbhd hlt 3).of_dvd (Scales.grid_side_dvd _ _ (by omega)))
    (disjoint_left.2 fun x hx hΩ ↦ by
      obtain ⟨hΩ, hx₂⟩ := hout (Nat.succ_pos _) hΩ
      exact disjoint_left.1 h𝒳.disjoint_chainCollar_chainOldΩ (mem_chainCollar.2
        ⟨mem_chainNbhd.2 ⟨X, hX, hx⟩, fun h ↦ hx₂ (chainNbhd_mono (by norm_num) h)⟩) hΩ)
    (fun {d r x y} hx hxy ↦ by
      obtain ⟨z, hz, hxz⟩ := mem_siteNbhd.1 hx
      exact mem_siteNbhd.2 ⟨z, hz, (dinf_triangle y x z).trans (add_le_add hxy hxz)⟩)
    (fun {d x z} hx hz ↦ by
      obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 hx
      by_contra! hlt'
      have h₁ := dinf_triangle y x z
      rw [dinf_comm y x] at h₁
      have hz₃ : z ∉ ℓ.chainNbhd P 𝒳 3 := fun h ↦
        hz (h𝒳.mem_oldNbhd_of_dinf_le hX (by norm_num) (by norm_num) hy h (by omega))
      have := h𝒳.chainWidth_lt_dinf (mem_chainNbhd.2 ⟨X, hX, hy⟩) hz₃
      omega)
    (fun x hx hxB ↦ by
      have hx₂ : x ∉ ℓ.chainNbhd P 𝒳 2 := fun h ↦ hxB (mem_siteNbhd.2 ⟨x,
        h𝒳.mem_oldNbhd_of_dinf_le hX (by norm_num) (by norm_num) hx h (by simp), by simp⟩)
      have hcol := mem_chainCollar.2 ⟨mem_chainNbhd.2 ⟨X, hX, hx⟩,
        fun h ↦ hx₂ (chainNbhd_mono (by norm_num) h)⟩
      have hcut := mem_chainCutΩ_of_notMem_chainStrip 𝔟.M₁_le (by omega)
        (h𝒳.chainCollar_subset_chainOldΩ hcol) le_rfl fun hs ↦ by
          obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 (mem_inter.1 hs).1
          exact hxB (mem_siteNbhd.2 ⟨y, h𝒳.mem_oldNbhd_of_dinf_le hX (by norm_num) (by norm_num) hx
            hy (hxy.trans (by omega)), hxy⟩)
      rw [outerSeqOn, DomainSeq.localisedSeq_Ω_of_le hlt.le, mem_inter,
        h𝒳.chainOuterSeq_Ω hL 𝔟.M₁_le hc (h𝒳 X hX).isActive.one_le_oldOrder]
      exact ⟨mem_inter.2 ⟨hcut, mem_compl.2 hx₂⟩,
        minimalDomain_anti hlt.le (h𝒳.oldNbhd_three_subset_minimalDomain hX hL 𝔟 hx)⟩)
    (fun j hj b hb hbY ↦ hV.layer j hj b hb (Scales.mem_bondsWithin.1 hbY).1
      (Scales.mem_bondsWithin.1 hbY).2)
  refine ⟨H, hH, w, fun b hb ↦ ?_, fun x hx ↦ hsize x (mem_inter.1 (hstrip hx)).2⟩
  have hbS := bondsIn_mono inter_subset_left hb
  refine Eq.trans ?_ (congrArg Subtype.val (congrFun heq ⟨b, bondsIn_mono (fun x hx ↦
    mem_inter.2 ⟨(mem_inter.1 (hstrip hx)).1, (mem_inter.1 hx).1⟩) hb⟩))
  exact congrArg Subtype.val (SupportField.extend_of_mem 1 (SupportField.restrict S F₂) hbS).symm

end Outer

/-! ### The glued field -/

section Glued

variable [CompactSpace G.carrier] {𝔟 : BoundaryParams C G} (hL : 28 ≤ C.L)

variable (𝔟) in
/-- **The gauge field `𝖦'` of the pair of the third field, at a real pair** (Core,
`lem:glued-admissible`, `def:chain-fields`): the second configuration `F₂` on the bonds of `𝒴`, and
on the others the field `𝖢₂` of `lem:inner-regular`, that is `U₂` on the bonds of `𝒲₂` and `1` on
those which cross the surface. -/
def chainGluedField (F : Data G C.toScales) (F₂ : GField G C.size) : GField G C.size :=
  (SupportField.restrict (ℓ.chainOuterRegion P 𝒳) F₂).extend (h𝒳.chainInnerField 𝔟 hL F)

/-- The glued field on the bonds of `𝒴`. -/
theorem chainGluedField_of_mem {F : Data G C.toScales}
    {F₂ : GField G C.size} {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn (ℓ.chainOuterRegion P 𝒳)) :
    h𝒳.chainGluedField 𝔟 hL F F₂ b.1 b.2 = F₂ b.1 b.2 :=
  SupportField.extend_of_mem _ _ hb

/-- The glued field on the other bonds. -/
theorem chainGluedField_of_notMem {F : Data G C.toScales} {F₂ : GField G C.size}
    {b : Fin 4 × Site C.size} (hb : b ∉ bondsIn (ℓ.chainOuterRegion P 𝒳)) :
    h𝒳.chainGluedField 𝔟 hL F F₂ b.1 b.2 = h𝒳.chainInnerField 𝔟 hL F b.1 b.2 :=
  SupportField.extend_of_notMem _ _ hb

/-- **The glued field is the configuration of the third pair** (Core, `def:chain-fields`), if `F₂`
is `c₂` on `Y ∩ 𝒴`. -/
theorem chainGluedField_eqOnBondsIn_cutPairConfig {F : Data G C.toScales} {F₂ : GField G C.size}
    {Y : Finset (Site C.size)} {c₂ : Config N C.size}
    (h : EqOnBondsIn (Y ∩ ℓ.chainOuterRegion P 𝒳) c₂ F₂.toConfig) :
    EqOnBondsIn Y (h𝒳.chainGluedField 𝔟 hL F F₂).toConfig
      (ℓ.cutPairConfig P 𝒳 c₂ (h𝒳.chainInnerField 𝔟 hL F).toConfig) := fun b hb ↦ by
  rw [cutPairConfig]
  split_ifs with hbY
  · obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
    obtain ⟨h₁', h₂'⟩ := mem_bondsIn.1 hbY
    exact (congrArg Subtype.val (h𝒳.chainGluedField_of_mem hL hbY)).trans
      (h b (mem_bondsIn.2 ⟨mem_inter.2 ⟨h₁, h₁'⟩, mem_inter.2 ⟨h₂, h₂'⟩⟩)).symm
  · exact congrArg Subtype.val (h𝒳.chainGluedField_of_notMem hL hbY)

variable [NeZero N] {k : ℕ} (hk : k ≤ 3) {F : Data G C.toScales} {F₂ : GField G C.size}
  {V : Data G C.toScales} {α θ : ℝ}

include hX hk in
/-- **The glued field is regular for the old sequence** (Core, `lem:glued-admissible`(i)), localised
to `𝖻_X^{∼k}`, on the support `𝖻_X^{∼k} ∩ W⁺` (the convention after
`def:successive-sequences`).  Let `𝖢₂` satisfy `lem:inner-regular` with `α`, let `F₂` lie on
`𝖻_X^{∼k} ∩ 𝒴` in the set `𝔘(α)` of the outer part of the cut sequence, with data which are trivial
in `𝒲₃`, and let it be a small move of the trivial field next to the surface.  Then `𝖦'` lies in the
set `𝔘(α)` of the old sequence on `𝖻_X^{∼k} ∩ W⁺`.

Next to every site `𝖦'` is `F₂`, continued by `1`, or `𝖢₂`: if a neighbour lies in `𝒲₂`, then `F₂`
is trivial on the bonds of `𝒴` there. -/
theorem restrict_chainGluedField_mem_regularFields (hM₁ : 0 < 𝔟.M₁) (hα : 0 ≤ α)
    (hin : h𝒳.IsInnerRegular 𝔟 hL F α)
    (hreg : SupportField.restrict (ℓ.bodyDomain X k ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)) F₂ ∈
      regularFields (h𝒳.outerSeqOn 𝔟 hL (ℓ.bodyDomain X k))
        (ℓ.bodyDomain X k ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)) 𝔟.hG α)
    (hF₂ : SupportField.restrict (ℓ.bodyDomain X k ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)) F₂ ∈
      fieldsWithData 𝔟.hr (h𝒳.outerSeqOn 𝔟 hL (ℓ.bodyDomain X k))
        (ℓ.bodyDomain X k ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)) V)
    (hV : V.EqOnLayers (h𝒳.outerSeqOn 𝔟 hL (ℓ.bodyDomain X k)) (ℓ.oldNbhd X (P.oldOrder n) 3 ∩
      (ℓ.bodyDomain X k ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus))) 1)
    (hθ : 1536 * N * θ ≤ 1) (hθα : 10 * θ ≤ α)
    (hsurf : ∃ (H : Form1 N C.size) (hH : ∀ μ x, H μ x ∈ G.lie) (w : Site C.size → G.carrier),
      EqOnBondsIn (ℓ.bodyDomain X k ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus) ∩
          ℓ.chainStrip P 𝒳 (chainWidth C n P / 2)) F₂.toConfig
        ((1 : GField G C.size).spacingMove hH w).toConfig ∧
      ∀ z ∈ ℓ.bodyDomain X k ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus) ∩
          ℓ.chainStrip P 𝒳 (chainWidth C n P / 2),
        comparisonFieldSize (1 : GField G C.size) H (C.spacing (P.oldOrder n)) z ≤ θ) :
    SupportField.restrict (ℓ.bodyDomain X k ∩ ℓ.supportPlus) (h𝒳.chainGluedField 𝔟 hL F F₂) ∈
      regularFields ((h𝒳.chainOldSeq hL).localisedSeq 𝔟.eMc 𝔟.M₁ (ℓ.bodyDomain X k) 𝔟.heMc
        𝔟.eMc_le_eM le_rfl n ℓ.ord_le) (ℓ.bodyDomain X k ∩ ℓ.supportPlus) 𝔟.hG α := by
  set Y := ℓ.bodyDomain X k
  set S := Y ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)
  have hS : ∀ {x}, x ∈ Y → x ∈ ℓ.chainOuterRegion P 𝒳 → x ∈ S := fun hx hx' ↦
    mem_inter.2 ⟨hx, mem_inter.2 ⟨hx', ℓ.linkSupport_subset_supportPlus (h𝒳.bodyDomain_sdiff_chainNbhd_subset hX hk
      (mem_sdiff.2 ⟨hx, mem_compl.1 hx'⟩))⟩⟩
  -- the neighbours of a site lie in `𝒴`, or `F₂` is trivial on the bonds between them
  have htriv : ∀ x, siteNbhd {x} 1 ∩ Y ⊆ ℓ.chainOuterRegion P 𝒳 ∨
      ∀ b ∈ bondsIn (siteNbhd {x} 1 ∩ Y), b ∈ bondsIn S → F₂ b.1 b.2 = 1 := fun x ↦ by
    refine or_iff_not_imp_left.2 fun hx b hb hbS ↦ ?_
    obtain ⟨z, hz, hzY⟩ := not_subset.1 hx
    have hnear : ∀ y ∈ siteNbhd {x} 1 ∩ Y, dinf y z ≤ C.L ^ (𝔟.eMc + 1) := fun y hy ↦ by
      have h₁ : dinf y x ≤ 1 := by simpa [mem_siteNbhd] using (mem_inter.1 hy).1
      have h₂ : dinf x z ≤ 1 := by
        rw [dinf_comm]
        simpa [mem_siteNbhd] using (mem_inter.1 hz).1
      have h₃ := dinf_triangle y x z
      have h₄ : C.L ^ 1 ≤ C.L ^ (𝔟.eMc + 1) := Nat.pow_le_pow_right C.L_pos (by omega)
      rw [pow_one] at h₄
      omega
    have hz₂ : z ∈ ℓ.chainNbhd P 𝒳 2 := not_not.1 fun h ↦ hzY (mem_compl.2 h)
    exact h𝒳.outer_eq_one_of_dinf_le hX hL hk hM₁ hF₂ hV hbS
      ⟨z, hz₂, hnear _ (mem_bondsIn.1 hb).1⟩ ⟨z, hz₂, hnear _ (mem_bondsIn.1 hb).2⟩
  -- the field `F₂`, continued by `1`, is regular for the old sequence
  have houter : SupportField.restrict Y ((SupportField.restrict S F₂).extend 1) ∈
      regularFields ((h𝒳.chainOldSeq hL).localisedSeq 𝔟.eMc 𝔟.M₁ Y 𝔟.heMc 𝔟.eMc_le_eM le_rfl n
        ℓ.ord_le) Y 𝔟.hG α := by
    refine h𝒳.restrict_mem_regularFields_of_chainCutSeq hL (𝔟 := 𝔟) (S := S)
      (D := h𝒳.outerSeqOn 𝔟 hL Y) hα (by rwa [SupportField.restrict_extend])
      (fun {j _} _ hx ↦ DomainSeq.localisedSeq_Ω_subset j hx) (fun {j x} _ hxS hx hxc ↦ ?_)
      (fun x _ ↦ (htriv x).imp (fun h y hy ↦ hS (mem_inter.1 hy).2 (h hy)) fun h ↦
        eqOnBondsIn_toConfig_iff.2 fun b hb ↦ ?_) hθ hθα ?_
    · rw [outerSeqOn, DomainSeq.localisedSeq_Ω, mem_inter]
      rw [DomainSeq.localisedSeq_Ω, mem_inter] at hx
      exact ⟨(h𝒳.mem_chainOuterSeq_Ω_iff_mem_chainCutSeq_Ω hL 𝔟.M₁_le 𝔟.eMc_add_two_le
        (mem_inter.1 (mem_inter.1 hxS).2).1 j).2 hxc, hx.2⟩
    · by_cases hbS : b ∈ bondsIn S
      · exact (SupportField.extend_of_mem 1 _ hbS).trans (h b hb hbS)
      · exact SupportField.extend_of_notMem 1 _ hbS
    · obtain ⟨H, hH, w, heq, hsize⟩ := hsurf
      refine ⟨H, hH, w, EqOnBondsIn.trans (fun b hb ↦ ?_) heq, hsize⟩
      exact congrArg Subtype.val
        (SupportField.extend_of_mem 1 (SupportField.restrict S F₂)
          (bondsIn_mono inter_subset_left hb))
  refine restrict_mem_regularFields_of_local fun x _ ↦ ?_
  have hYW : siteNbhd {x} 1 ∩ (Y ∩ ℓ.supportPlus) ⊆ siteNbhd {x} 1 ∩ Y :=
    inter_subset_inter subset_rfl inter_subset_left
  rcases htriv x with h | h
  · refine ⟨_, _, _, _, Y, _, houter, eqOnBondsIn_toConfig_iff.2 fun b hb ↦ ?_, fun y hy ↦
      ⟨(mem_inter.1 (hYW hy)).2, fun _ ↦ id⟩⟩
    replace hb := bondsIn_mono hYW hb
    obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
    exact (h𝒳.chainGluedField_of_mem hL (bondsIn_mono h hb)).trans
      (SupportField.extend_of_mem 1 (SupportField.restrict S F₂) (mem_bondsIn.2
        ⟨hS (mem_inter.1 h₁).2 (h h₁), hS (mem_inter.1 h₂).2 (h h₂)⟩)).symm
  · refine ⟨_, _, _, _, _, _, hin.mem_regularFields, eqOnBondsIn_toConfig_iff.2 fun b hb ↦ ?_,
      fun y hy ↦ ⟨(mem_inter.1 (mem_inter.1 hy).2).2, fun j hy ↦
        DomainSeq.localisedSeq_Ω_subset j hy⟩⟩
    replace hb := bondsIn_mono hYW hb
    by_cases hbY : b ∈ bondsIn (ℓ.chainOuterRegion P 𝒳)
    · obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
      obtain ⟨h₁', h₂'⟩ := mem_bondsIn.1 hbY
      refine (h𝒳.chainGluedField_of_mem hL hbY).trans ((h b hb (mem_bondsIn.2
        ⟨hS (mem_inter.1 h₁).2 h₁', hS (mem_inter.1 h₂).2 h₂'⟩)).trans ?_)
      exact (h𝒳.chainInnerField_of_notMem hL fun hbW ↦
        mem_compl.1 h₁' (mem_bondsIn.1 hbW).1).symm
    · exact h𝒳.chainGluedField_of_notMem hL hbY

include hX in
/-- **The glued field is the configuration of the third pair of the body** (Core,
`def:chain-fields`, `lem:glued-admissible`): if the second configuration `c₂` is on its support a
gauge field `F₂`, then on `𝖻_X^{∼1}` the glued field is `c₂` on `𝒴`, continued by `𝖢₂`. -/
theorem _root_.CoreLean.WilsonLoop.DomainSeq.IsRealMinimiser.chainGluedField_eqOnBondsIn
    {𝔫 : StageNumbers C G} {Z : MinimiserCentre G C.toScales} {W : ComplexData N C.toScales}
    (h : (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 1)).IsRealMinimiser 𝔫.cubeTest.hG
      (ℓ.bodyDomain X 1 ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)) 𝔫.cubeTest.a₀v Z W F₂ α) :
    EqOnBondsIn (ℓ.bodyDomain X 1) (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F F₂).toConfig
      (ℓ.cutPairConfig P 𝒳 ((h𝒳.outerSeqOn 𝔫.toBoundaryParams hL
        (ℓ.bodyDomain X 1)).centredMinimiser 𝔫.cubeTest.hG
          (ℓ.bodyDomain X 1 ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)) Z W)
        (h𝒳.chainInnerField 𝔫.toBoundaryParams hL F).toConfig) :=
  h𝒳.chainGluedField_eqOnBondsIn_cutPairConfig hL <| h.eq.mono fun x hx ↦ by
    obtain ⟨h₁, h₂⟩ := mem_inter.1 hx
    exact mem_inter.2 ⟨h₁, mem_inter.2 ⟨h₂, ℓ.linkSupport_subset_supportPlus (h𝒳.bodyDomain_sdiff_chainNbhd_subset hX (k := 1) (by norm_num)
      (mem_sdiff.2 ⟨h₁, mem_compl.1 h₂⟩))⟩⟩

end Glued

end Label.AreSmallOld

/-! ### The numbers -/

open Label

variable [CompactSpace G.carrier] [NeZero N]

/-- **The glued field of the body at a real pair is regular** (Core, `lem:glued-admissible`(i)).
There is `c > 0`, depending on `G`, `r_G` and `L` only; for the numbers `K` of `thm:minimiser` and
`Q` of `prop:comparison` there are `C_s ≥ 1` and `0 < a₂ ≤ a^v_1`; and then for every large block
size `M_c` the following holds.  Let the data `D_h` of the fields `F` of the term be regular in
every component with a constant `0 ≤ a ≤ a₂`.  Let the centre of the second configuration `c₂` of
the body be regular with a small polydisc, and let `c₂` be on its support a gauge field `F₂` with
plaquettes of the size `α` in the units of its sequence, `L²α ≤ c` and `2L²α ≤ a`.  Then the gauge
field `𝖦'`, which is `F₂` on the bonds of `𝒴` and `𝖢₂` on the others, lies on `𝖻_X^{∼1} ∩ W⁺` in the
set `𝔘(C a)`, `C = B₃ max{1, 40 L⁸ C_c C_s}`, of the old sequence localised to `𝖻_X^{∼1}`, and so in
that of the sequence of the label localised there.

For the Core take `a = max(a_⋆, 2L²α) ≤ a₂`.  With the same `C_s`, the first contribution
`C a_⋆` is bounded by `α₀` (`eq:chain-constants`).  Absorbing the factor `2L²C` in the bound
for `α` into `C₄₀` gives `t' = max{C₄₀(t + ς), α₀}` of `lem:glued-admissible`(i). -/
theorem MinimiserConstants.exists_forall_eventually_chainGluedField_mem_regularFields {r : ℝ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {K : MinimiserConstants G r L}, K.IsMinimalOrbit hr hG →
      ∀ {Q : ComparisonConstants}, Q.ComparesAt hG hr L K.eM₁ K.R₂ →
      ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ a₂ : ℝ, 0 < a₂ ∧ a₂ ≤ K.a₁v ∧ ∀ᶠ eMc in Filter.atTop,
        ∀ {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.UsesMinimiserConstants K hr hG eMc →
        ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
          {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
          (hL : 28 ≤ C.L) {X : Finset (C.pi n ℓ.ord_le).Idx}, X ∈ 𝒳 →
        ∀ {F : Data G C.toScales} {a : ℝ}, 0 ≤ a → a ≤ a₂ →
          (∀ X ∈ 𝒳, IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.boxHalfSites P X)
            (ℓ.boxHalfData P X F) a) →
        ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
          {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
          {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G},
          (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 1)).IsRegularCentre 𝔫.cubeTest.hr
            𝔫.cubeTest.hG (ℓ.bodyDomain X 1 ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩
              ℓ.supportPlus)) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v
                (h𝒳.secondLink 𝔫.toBoundaryParams hL (𝒵.chainAt (f X))) →
          0 ≤ 𝒵.chain.bound → (𝒵.chainAt (f X)).HasSmallPolydisc 𝔫.cubeTest.a₀v c →
        ∀ {U : Config N C.size} {H₁ H₂ H₃ : Form1 N C.size} {F₂ : GField G C.size} {α : ℝ},
          (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 1)).IsRealMinimiser 𝔫.cubeTest.hG
            (ℓ.bodyDomain X 1 ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus))
              𝔫.cubeTest.a₀v (h𝒳.secondLink 𝔫.toBoundaryParams hL (𝒵.chainAt (f X)))
                (h𝒳.bodySecondData hL 𝔫 R s X 𝒵 f U H₁ H₂ H₃) F₂ α →
          0 ≤ α → (L : ℝ) ^ 2 * α ≤ c → 2 * ((L : ℝ) ^ 2 * α) ≤ a →
          SupportField.restrict (ℓ.bodyDomain X 1 ∩ ℓ.supportPlus)
              (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F F₂) ∈
            regularFields ((h𝒳.chainOldSeq hL).localisedSeq 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁
              (ℓ.bodyDomain X 1) 𝔫.cubeTest.heMc 𝔫.toBoundaryParams.eMc_le_eM le_rfl n ℓ.ord_le)
                (ℓ.bodyDomain X 1 ∩ ℓ.supportPlus) 𝔫.cubeTest.hG (K.cutFactor Q Cs * a) ∧
          SupportField.restrict (ℓ.bodyDomain X 1 ∩ ℓ.supportPlus)
              (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F F₂) ∈
            regularFields (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 1))
              (ℓ.bodyDomain X 1 ∩ ℓ.supportPlus) 𝔫.cubeTest.hG (K.cutFactor Q Cs * a) := by
  obtain ⟨c, hc, Hreg⟩ :=
    DomainSeq.IsRegularCentre.exists_regular_of_centredMinimiser_eq (N := N) hr hG L
  obtain ⟨c', hc', Hmin⟩ := exists_isRegularMinimiser_of_isRealMinimiser (N := N) hr hG L
  refine ⟨min c c', lt_min hc hc', ?_⟩
  intro K hK Q hQ
  obtain ⟨Cs, hCs, a₂, ha₂, ha₂v, hT, hθ, hev⟩ := hK.exists_surfaceNumbers hQ
  refine ⟨Cs, hCs, a₂, ha₂, ha₂v, hev.mono ?_⟩
  rintro eMc ⟨hMc, hRM⟩ C 𝔫 h𝔫 n ℓ P 𝒳 h𝒳 hL X hX F a ha₀ ha hF R s 𝒵 f hZ hB₆ hpoly U H₁ H₂ H₃ F₂
    α hF₂ hα hαc hαa
  have hCL := h𝔫.L_eq
  have hr𝔫 := h𝔫.r_eq
  have he𝔫 := h𝔫.eMc_eq
  subst hCL hr𝔫 he𝔫
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hRM⟩
  have hav₀ : 𝔫.cubeTest.a₀v = K.a₀v := h𝔟.a₀v_eq
  have hav₁ : 𝔫.cubeTest.a₁v = K.a₁v := h𝔟.a₁v_eq
  have ha₀v := hpoly.a₀v_le
  have hρ := hpoly.radius_le
  have hBρ := hpoly.bound_mul_radius_le
  simp only [le_min_iff] at ha₀v hρ hBρ hαc
  have H := h𝔟.minimiserHyp_outerSeqOn hK h𝒳 hL (isUnion_bodyDomain (ℓ := ℓ) (X := X) (k := 1))
  have hempty : (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 1)).Ω (n + 1) = ∅ :=
    DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self
  have hαv : 2 * ((C.L : ℝ) ^ 2 * α) ≤ 𝔫.cubeTest.a₁v :=
    (hαa.trans (ha.trans ha₂v)).trans_eq hav₁.symm
  -- `F₂` is minimal for its averages, which are regular and trivial next to the surface
  obtain ⟨hreg, hdata, hreg₂⟩ := Hreg rfl C.two_le_mT H.toMinimiserUniquenessHyp H.hasCollar ha₀v.1
    hempty hZ hB₆ hρ.1 hBρ.1 hF₂.defined hF₂.eq hα hαc.1 hαv
      fun i hi ↦ hF₂.plaqDev_le i (hi.trans ℓ.ord_le)
  have hmin := ((Hmin rfl C.two_le_mT hav₀ H.toMinimiserUniquenessHyp H.hasCollar ha₀v.2 ℓ.ord_le
    hempty hZ hB₆ hρ.2 hBρ.2 hF₂ hα hαc.2 hαv).2 (.refl _ _ _)).isMinimal
  have hV : (Data.averages 𝔫.cubeTest.hr F₂).EqOnLayers
      (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 1)) (ℓ.oldNbhd X (P.oldOrder n) 3 ∩
        (ℓ.bodyDomain X 1 ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus))) 1 := by
    refine ⟨fun j hj b hb h₁ h₂ ↦ Subtype.ext ?_⟩
    rw [← hdata j hj b hb (Scales.mem_bondsWithin.2 ⟨(mem_inter.1 h₁).2, (mem_inter.1 h₂).2⟩)]
    exact h𝒳.linkData_pairCutData_eq_one hX hL hb (Scales.mem_bondsWithin.2
      ⟨inter_subset_inter subset_rfl (inter_subset_right.trans inter_subset_left) h₁,
        inter_subset_inter subset_rfl (inter_subset_right.trans inter_subset_left) h₂⟩)
  have hsurf := h𝒳.exists_outer_eq_spacingMove_one hX hL (by norm_num) h𝔟 hT hMc ha₀ ha
    (hreg.mono hαa) hmin hV
  have hin := h𝒳.isInnerRegular hL h𝔟 hK hT ha₂v hMc ha₀ ha (hθ a ha₀ ha)
    (h𝒳.isRegularData_chainInnerData_on (Y := ℓ.supportPlus) (𝔟 := 𝔫.toBoundaryParams) hL rfl ha₀ hF
      (W := ℓ.chainInnerSites P.toOperationParams 𝒳) inter_subset_right)
  have hα' := (mul_nonneg K.B₃_nonneg ha₀).trans (K.B₃_mul_le_cutFactor_mul Q Cs ha₀)
  have hglued := h𝒳.restrict_chainGluedField_mem_regularFields hX hL (by norm_num)
    (h𝔟.M₁_eq.symm ▸ K.M₁_pos) hα' hin (regularFields_mono ((mul_le_mul_of_nonneg_left hαa
      K.B₃_nonneg).trans (K.B₃_mul_le_cutFactor_mul Q Cs ha₀)) hreg₂) hmin.1.2 hV (hθ a ha₀ ha)
        (K.ten_mul_le_cutFactor_mul Q Cs ha₀) hsurf
  exact ⟨hglued, regularFields_subset_of_Ω_subset
    (DomainSeq.localisedSeq_Ω_mono (fun j ↦ h𝒳.Ω_subset_chainOldΩ j) subset_rfl) hglued⟩

end CoreLean.WilsonLoop
