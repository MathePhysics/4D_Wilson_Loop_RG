module

public import CoreLean.WilsonLoop.Core.BodyDataRegular
public import CoreLean.WilsonLoop.Core.BodyLinkData
public import CoreLean.WilsonLoop.Core.CentredMinimiserRegular
public import CoreLean.WilsonLoop.Core.ChainPairDomains
public import CoreLean.WilsonLoop.Core.LinkRealAverages
public import CoreLean.WilsonLoop.Core.WilsonBodyOuter

/-!
# The data of `c₁` outside the component at a real pair

The data of the third configuration `c₁` on `𝖻_X` are, on the outer bonds, the averages of the
gauged move `𝒢(𝐇₁; c₂)` of the second configuration (Core, `Continuum Limit
Drafts/BALABAN_CORE.tex`, `def:chain-pair`(v)).  At real data `c₂` is a gauge field with small
plaquettes on `𝖻_X^{∼1} ∖ 𝒲₂` (`prop:second-configuration`).  Here this gives the condition
`Label.AreSmallOld.IsBodyDataNear` on the data of `c₁`, from which the hypotheses of
`lem:wilson-tail` follow.

The outer bonds of the localisation to `𝖻_X` have their blocks off `X^{∼1}`, at the distance
`MR_na_n` from `X`.  There the sequences of the label and of the second configuration both have the
layer `n` only.

## Main statements

* `CoreLean.WilsonLoop.Label.AreSmallOld.bondCells_subset_bodyDomain_sdiff`: the outer bonds.
* `CoreLean.WilsonLoop.Label.IsBodySeq.mem_bondsWithin_sdiff`: the outer bonds of a link of the body
  lie off `X^{∼1}`.
* `CoreLean.WilsonLoop.Label.IsBodySeq.bodyDomain_sdiff_subset_Ω`: off `X^{∼-2}` the domains of the
  body lie in the last domains of the sequences of the chain.
* `CoreLean.WilsonLoop.Label.AreSmallOld.pairBoxData_apply_of_mem_bodyDomain_sdiff`,
  `pairCutData_apply_of_mem_bodyDomain_sdiff`: there the data of the first two links on `T^{(n)}`
  are the averages of the pair.
* `CoreLean.WilsonLoop.Label.AreSmallOld.exists_isBodyDataNear`: the condition at a second
  configuration with values in `G` and small plaquettes.

## References

* Core, `lem:component-hypotheses`(ii), `def:chain-pair`(iv), (v), `prop:second-configuration`,
  `prop:regular-averages`(ii), `lem:gauged-bound`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

namespace Label.AreSmallOld

section Geometry

variable {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (h𝒳 : ℓ.AreSmallOld P 𝒳) (hX : X ∈ 𝒳)
include h𝒳 hX

/-- **For `k ≤ l ≤ 3`, the part of the `k`-fold enlargement of the body outside `X^{∼-2}`
lies in the `l`-fold enlargement, outside `𝒲₂` and in `W⁺`** (Core, `def:chain-pair`(iv)).
At `k = 0` and `l = 1` this puts it in the support of the second configuration. -/
theorem bodyDomain_sdiff_subset_secondSupport {k l : ℕ} (hkl : k ≤ l) (hl : l ≤ 3) :
    ℓ.bodyDomain X k \ ℓ.componentInterior X 2 ⊆
      ℓ.bodyDomain X l ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus) :=
  subset_inter (sdiff_subset.trans (bodyDomain_mono hkl)) (subset_inter
    (fun _ hx ↦ mem_compl.2 (h𝒳.notMem_chainNbhd_of_notMem_componentInterior hX (hkl.trans hl)
      (mem_sdiff.1 hx).1 (mem_sdiff.1 hx).2))
      (((h𝒳 X hX).bodyDomain_sdiff_subset_Ω (hkl.trans hl)).trans
        (ℓ.Ω_self_subset_supportPlus (Nat.one_le_of_lt (h𝒳 X hX).oldOrder_lt))))

omit h𝒳 hX in
/-- **The body off `X^{∼-2}` lies in the last domain of a link on a larger domain** (Core,
`def:chain-pair`(iii)–(v), `def:localised-sequence`): the localisation to `𝖻_X^{∼(k+1)}` leaves
`𝖻_X^{∼k}`, because of the layer of cubes between the two sets. -/
theorem _root_.CoreLean.WilsonLoop.Label.IsBodySeq.bodyDomain_sdiff_subset_Ω
    {𝔟 : BoundaryParams C G} {k : ℕ} {S : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27}
    (hS : ℓ.IsBodySeq X 𝔟 (k + 1) S) (hL : 28 ≤ C.L) :
    ℓ.bodyDomain X k \ ℓ.componentInterior X 2 ⊆ S.Ω n := fun x hx ↦ by
  obtain ⟨hxY, hxI⟩ := mem_sdiff.1 hx
  exact hS.subset_Ω (mem_sdiff.2 ⟨CubeSystem.mem_minimalDomain_of_enlargeSites_subset (by omega)
    𝔟.M₁_le 𝔟.eMc_add_two_le enlargeSites_bodyDomain.subset hxY
      (by rw [Blocks.dinf_self]; exact Nat.zero_le _) le_rfl, hxI⟩)

omit h𝒳 hX in
/-- `(X^{∼1})^{∼1} ⊆ 𝖻_X^{∼k}`, the outer operation with the cubes of `π_n` (Core,
`def:wilson-part`). -/
theorem _root_.CoreLean.WilsonLoop.Label.enlargeSites_componentNbhd_one_subset_bodyDomain
    {k : ℕ} : (C.pi n ℓ.ord_le).enlargeSites 1 (ℓ.componentNbhd X 1) ⊆ ℓ.bodyDomain X k := by
  refine (CubeGrid.enlargeSites_subset_of_dvd (C.pi_side_dvd_r ℓ.ord_le) (by norm_num) _).trans
    (Subset.trans ?_ componentNbhd_two_subset_bodyDomain)
  rw [componentNbhd, CubeGrid.enlargeSites_enlargeSites, componentNbhd]

omit h𝒳 hX in
/-- **The outer bonds of a link lie off `X^{∼1}`** (Core, `def:chain-pair`(iii)–(v),
`def:localised-sequence`): the localisation to `𝖻_X^{∼k}` leaves `X^{∼1}`, because of the layer of
cubes of `X^{∼2} ⊆ 𝖻_X^{∼k}` about it. -/
theorem _root_.CoreLean.WilsonLoop.Label.IsBodySeq.mem_bondsWithin_sdiff
    {𝔟 : BoundaryParams C G} {k : ℕ} {S : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27}
    (hS : ℓ.IsBodySeq X 𝔟 k S) (hL : 28 ≤ C.L) {i : ℕ} {hi : i ≤ C.k} (hin : i < n)
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ S.layerBonds i hi)
    (hbT : b ∈ C.bondsWithin i hi (ℓ.bodyDomain X k \ ℓ.componentInterior X 2)) :
    b ∈ C.bondsWithin i hi (ℓ.bodyDomain X k \ ℓ.componentNbhd X 1) := by
  obtain ⟨-, h₁, h₂⟩ := (DomainSeq.mem_layerBonds _).1 hb
  obtain ⟨hz₁, hz₂⟩ := Scales.mem_bondsWithin.1 hbT
  have key {x : Site C.size} (hx : x ∈ ℓ.bodyDomain X k \ ℓ.componentInterior X 2)
      (hxΩ : x ∉ S.Ω (i + 1)) : x ∈ ℓ.bodyDomain X k \ ℓ.componentNbhd X 1 := by
    obtain ⟨hxY, hxI⟩ := mem_sdiff.1 hx
    refine mem_sdiff.2 ⟨hxY, fun h ↦ hxΩ (S.Ω_anti hin (hS.subset_Ω (mem_sdiff.2 ⟨?_, hxI⟩)))⟩
    exact CubeSystem.mem_minimalDomain_of_enlargeSites_subset (by omega) 𝔟.M₁_le
      𝔟.eMc_add_two_le enlargeSites_componentNbhd_one_subset_bodyDomain h
        (by rw [Blocks.dinf_self]; exact Nat.zero_le _) le_rfl
  exact Scales.mem_bondsWithin.2 ⟨key hz₁ h₁, key hz₂ h₂⟩

omit h𝒳 hX in
/-- **The blocks of an outer bond of the body lie off `X^{∼1}`** (Core, `def:chain-pair`(v), the
proof of `lem:component-hypotheses`(ii)): both ends of a bond whose blocks meet `X^{∼1}` are within
`2a_n` of this set, and there the localisation to `𝖻_X` leaves the domains, because of the layer of
cubes of `X^{∼2} ⊆ 𝖻_X` about it. -/
theorem bondCells_subset_bodyDomain_sdiff (hL : 28 ≤ C.L) (𝔟 : BoundaryParams C G) {i : ℕ}
    {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0)).layerBonds i hi)
    (hbY : b ∈ C.bondsWithin i hi (ℓ.bodyDomain X 0)) (hbℓ : b ∉ ℓ.toDomainSeq.layerBonds i hi) :
    C.bondCells hi b ⊆ ℓ.bodyDomain X 0 \ ℓ.componentNbhd X 1 := by
  have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds
    (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hb
  have hbY' := Scales.mem_bondsWithin.1 hbY
  intro z hz
  refine mem_sdiff.2 ⟨C.bondCells_subset hi (isUnion_cells_bodyDomain.of_dvd
    (C.cells_side_dvd_cells hi ℓ.ord_le hin)) hbY'.1 hbY'.2 hz, fun hzI ↦ hbℓ ?_⟩
  have hend {y : Site (C.cellNum i)} (hy : y = b.2 ∨ y = b.2 + unit _ b.1) :
      (C.cells i hi).centre y ∈ minimalDomain C.toScales 𝔟.eMc 𝔟.M₁ (ℓ.bodyDomain X 0) n :=
    CubeSystem.mem_minimalDomain_of_enlargeSites_subset (by omega) 𝔟.M₁_le 𝔟.eMc_add_two_le
      enlargeSites_componentNbhd_one_subset_bodyDomain hzI (by
        rw [Blocks.dinf_comm]
        exact (C.dinf_centre_le_of_mem_bondCells hz hy).trans ((show _ ≤ 2 * C.L ^ i by omega).trans
          (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right C.L_pos hin)))) le_rfl
  exact DomainSeq.mem_layerBonds_of_localisedSeq (ℓ.Ω_of_lt _ n.lt_succ_self) hb
    (Scales.mem_bondsWithin.2 ⟨hend (.inl rfl), hend (.inr rfl)⟩)

/-- **The boxes do not reach the bonds of the body off `X^{∼-2}`** (Core, `def:chain-pair`(i)): they
lie in the sets `X^{∼-2}` of the components, and `𝖻_X^{∼3} ∖ X^{∼-2}` lies in `Ω_n`. -/
theorem notMem_chainBoxBonds_of_mem_bodyDomain_sdiff {k : ℕ} (hk : k ≤ 3)
    {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ C.bondsWithin n ℓ.ord_le (ℓ.bodyDomain X k \ ℓ.componentInterior X 2)) :
    b ∉ ℓ.chainBoxBonds P 𝒳 n ℓ.ord_le := fun h ↦ by
  have hΛ : ℓ.treatedBoxRegion P 𝒳 ⊆ (ℓ.bodyDomain X k \ ℓ.componentInterior X 2)ᶜ := fun x hx ↦ by
    refine mem_compl.2 fun hx' ↦ ?_
    obtain ⟨X', hX', hxX'⟩ := mem_treatedBoxRegion.1 hx
    have h₁ := (h𝒳 X' hX').treatedBox_subset_componentInterior_two hxX'
    rw [← (h𝒳 X' hX').unionSites_sdiff_Ω_eq_componentInterior_two] at h₁
    exact (mem_sdiff.1 h₁).2 ((h𝒳 X hX).bodyDomain_sdiff_subset_Ω hk hx')
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
  rcases Scales.mem_bondsMeeting.1 (mem_chainBoxBonds.1 h).2 with h | h
  exacts [mem_compl.1 (hΛ h) h₁, mem_compl.1 (hΛ h) h₂]

/-- **The data `𝖵^Λ[𝐔]` off `X^{∼-2}` are the averages of `𝐔`** (Core, `def:chain-pair`(i)). -/
theorem pairBoxData_apply_of_mem_bodyDomain_sdiff {k : ℕ} (hk : k ≤ 3)
    {VΛ : Config N (C.cellNum n)} {U : Config N C.size} {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ C.bondsWithin n ℓ.ord_le (ℓ.bodyDomain X k \ ℓ.componentInterior X 2)) :
    ℓ.pairBoxData P 𝒳 VΛ U n b.1 b.2 = C.complexAverages U n b.1 b.2 :=
  ComplexData.piecewise_apply_of_notMem ℓ.ord_le
    (h𝒳.notMem_chainBoxBonds_of_mem_bodyDomain_sdiff hX hk hb)

/-- **The data `𝖵^c[𝐔]` off `X^{∼-2}` are the averages of `𝐔`** (Core, `def:chain-pair`(i)): the
boxes and the set `𝒵''` on which they are other data lie in the sets `X^{∼-2}`. -/
theorem pairCutData_apply_of_mem_bodyDomain_sdiff {k : ℕ} (hk : k ≤ 3)
    {W₀ : ComplexData N C.toScales} {U : Config N C.size} {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ C.bondsWithin n ℓ.ord_le (ℓ.bodyDomain X k \ ℓ.componentInterior X 2)) :
    ℓ.pairCutData P 𝒳 W₀ U n b.1 b.2 = C.complexAverages U n b.1 b.2 := by
  rw [pairCutData, ComplexData.piecewise_apply_of_notMem ℓ.ord_le
      (h𝒳.notMem_chainBoxBonds_of_mem_bodyDomain_sdiff hX hk hb),
    ComplexData.piecewise_apply_of_notMem ℓ.ord_le fun h ↦ (mem_chainCutTrivialBonds.1 h).1.false]

end Geometry

variable [NeZero N] [CompactSpace G.carrier]

/-- **The data of `c₁` outside the component at a real pair** (Core, the proof of
`lem:component-hypotheses`(ii), the outer bonds): there are `c > 0` and `K₁ ≥ 1`, depending on `G`,
`r_G` and `L` only, with the following property at numbers `𝔫` for which `thm:minimiser` holds, and
at a regular centre of `c₂` whose numbers `a^v_0`, `ρ` and `B₆ρ` are at most `c`.  Let `c₂` be
defined at the pair and be on its support `𝖻_X^{∼1} ∩ (𝒴 ∩ W⁺)` a gauge field `F₂` with plaquettes
of the size `α` in the units of its sequence (`DomainSeq.IsRealMinimiser`), and let `𝐇₁` have values
in `𝔤` and `a_n‖𝐇₁‖ ≤ t ≤ c` on the bonds of `𝖻_X ∖ X^{∼1}`, where the outer bonds lie.
Then the data of `c₁` are outside `X^{∼-2}` within `ε` of the averages of `F₂`, which are regular
with `ε`, for every `ε ≥ 2L²α, K₁t`.  Here `L²α`, `2L²B₃α ≤ c`. -/
theorem exists_isBodyDataNear {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c K₁ : ℝ, 0 < c ∧ 1 ≤ K₁ ∧ ∀ {C : CubeSystem}, C.L = L → ∀ {𝔫 : StageNumbers C G},
      𝔫.toBoundaryParams.r = r → ∀ {K : MinimiserConstants G 𝔫.toBoundaryParams.r C.L},
      𝔫.toBoundaryParams.IsOfMinimiser K → K.IsMinimalOrbit 𝔫.cubeTest.hr 𝔫.cubeTest.hG →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
        {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
        {hL : 28 ≤ C.L} {X : Finset (C.pi n ℓ.ord_le).Idx}, X ∈ 𝒳 →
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
      0 ≤ α → (C.L : ℝ) ^ 2 * α ≤ c → 2 * ((C.L : ℝ) ^ 2 * α) ≤ 𝔫.cubeTest.a₁v →
      K.B₃ * (2 * ((C.L : ℝ) ^ 2 * α)) ≤ c →
      ∀ {t : ℝ}, 0 ≤ t → t ≤ c →
      (∀ b ∈ bondsIn (ℓ.bodyDomain X 0 \ ℓ.componentNbhd X 1),
        H₁ b.1 b.2 ∈ G.lie ∧ C.spacing n * ‖H₁ b.1 b.2‖ ≤ t) →
      ∀ {A : Data G C.toScales},
      (∀ i hi, ∀ b ∈ (h𝒳.chainNewSeq hL).layerBonds i hi,
        b ∈ C.bondsWithin i hi (ℓ.bodyDomain X 0) →
          C.complexAverages U i b.1 b.2 = A i b.1 b.2) →
      ∀ {ε : ℝ}, 2 * ((C.L : ℝ) ^ 2 * α) ≤ ε → K₁ * t ≤ ε →
      h𝒳.IsBodyDataNear hL 𝔫 R s X 𝒵 f U H₁ H₂ H₃ A ε := by
  classical
  rcases Nat.eq_zero_or_pos L with rfl | hL₀
  · exact ⟨1, 1, one_pos, le_rfl, fun {C} hC ↦ absurd C.L_pos (by omega)⟩
  obtain ⟨c₁, K₁, hc₁, hK₁, Hout⟩ :=
    DomainSeq.exists_complexAverage_gaugedMove_real_of_subset_Ω hr hG L
  obtain ⟨c₂, hc₂, Hreg⟩ :=
    DomainSeq.IsRegularCentre.exists_regular_of_centredMinimiser_eq (N := N) hr hG L
  refine ⟨min (min c₁ c₂) (regAvgSmallConst G r L), K₁,
    lt_min (lt_min hc₁ hc₂) (regAvgSmallConst_pos G hr.pos hL₀), hK₁, ?_⟩
  intro C hCL 𝔫 hrr K h𝔟 hK n ℓ P 𝒳 h𝒳 hL X hX R s 𝒵 f hZ hB₆ hpoly U H₁ H₂ H₃ F₂ α ⟨hdef, hF₂, hp⟩
    hα hαc hαa hαB t ht htc hH₁ A hA ε hεα hεt
  subst hCL hrr
  have ha₀ := hpoly.a₀v_le
  have hρ : 𝒵.chain.radius ≤ _ := hpoly.radius_le
  have hBρ : 𝒵.chain.bound * 𝒵.chain.radius ≤ _ := hpoly.bound_mul_radius_le
  simp only [le_min_iff] at ha₀ hρ hBρ hαc hαB htc
  have hmT : 2 ≤ C.mT := by
    have := 𝔫.toBoundaryParams.eMc_add_two_le
    have := C.eM_le_mT
    omega
  have H := h𝔟.minimiserHyp_outerSeqOn hK h𝒳 hL (isUnion_bodyDomain (ℓ := ℓ) (X := X) (k := 1))
  have hempty : (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 1)).Ω (n + 1) = ∅ :=
    DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self
  have hempty' : outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].Ω (n + 1) = ∅ :=
    chainOuterSeq_Ω_succ _ _
  -- the second configuration is regular, and its averages are its data
  obtain ⟨-, hV, hreg⟩ := Hreg rfl hmT H.toMinimiserUniquenessHyp H.hasCollar ha₀.1.2 hempty hZ hB₆
    hρ.1.2 hBρ.1.2 hdef hF₂ hα hαc.1.2 hαa fun i hi ↦ hp i (hi.trans ℓ.ord_le)
  set T := ℓ.bodyDomain X 0 \ ℓ.componentInterior X 2 with hT
  have hTW := h𝒳.bodyDomain_sdiff_subset_secondSupport hX (Nat.zero_le 1) (by norm_num)
  have hTΩ := (h𝒳.isBodySeq_outerSeqOn hX 𝔫.toBoundaryParams hL (k := 1)
    (by norm_num)).bodyDomain_sdiff_subset_Ω hL
  have hTℓ : T ⊆ ℓ.Ω n := (h𝒳 X hX).bodyDomain_sdiff_subset_Ω (Nat.zero_le 3)
  -- the part of it off `X^{∼1}`, which contains the blocks of the outer bonds
  have hT'U : (C.cells n ℓ.ord_le).IsUnion (ℓ.bodyDomain X 0 \ ℓ.componentNbhd X 1) :=
    isUnion_cells_bodyDomain.sdiff
      ((CubeGrid.isUnion_enlargeSites _ _ _).of_dvd (C.cells_side_dvd_r ℓ.ord_le))
  have hT'T : ℓ.bodyDomain X 0 \ ℓ.componentNbhd X 1 ⊆ T := sdiff_subset_sdiff subset_rfl
    ((componentInterior_subset X).trans (ℓ.unionSites_subset_componentNbhd X))
  -- the averages of the gauged move on the outer bonds
  have hout (i) (hi : i ≤ C.k) (b)
      (hb : b ∈ (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).layerBonds i hi)
      (hbY : b ∈ C.bondsWithin i hi (ℓ.bodyDomain X 0))
      (hbℓ : b ∉ ℓ.toDomainSeq.layerBonds i hi) := by
    have hbT := bondCells_subset_bodyDomain_sdiff hL 𝔫.toBoundaryParams hb hbY hbℓ
    have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds
      (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hb
    exact Hout rfl hmT (D := ℓ.toDomainSeq) ℓ.ord_le (ℓ.Ω_of_lt _ n.lt_succ_self) hT'U
      (hT'T.trans hTℓ)
      (U₀ := F₂) (mul_nonneg K.B₃_nonneg (by positivity)) hαB.1.1
      (fun p hp ↦ (restrict_mem_regularFields_iff F₂ |>.1 hreg).1 n ℓ.ord_le p
        (plaquettesIn_mono (hT'T.trans (subset_inter hTW hTΩ)) hp))
      (fun d hd ↦ hF₂ d (bondsIn_mono (hT'T.trans hTW) hd)) ht htc.1.1 hH₁ hi hin hbT
  choose! g hg hgn using hout
  refine ⟨Data.averages 𝔫.cubeTest.hr F₂, fun i μ y ↦ g i (μ, y),
    ?_, fun i hi b hb hbY hbI ↦ ?_, fun i hi b hb hbY hbℓ ↦ ⟨?_, ?_⟩⟩
  · -- regularity for the sequence localised to `𝖻_X`
    have H₀ := h𝔟.minimiserHyp_outerSeqOn hK h𝒳 hL
      (isUnion_bodyDomain (ℓ := ℓ) (X := X) (k := 0))
    exact (DomainSeq.isRegularData_averages_of_mem_Ω 𝔫.cubeTest.hr H₀.two_mul_L_le
      (DomainSeq.localisedSeq_Ω_mono (fun _ ↦ subset_rfl) (bodyDomain_mono (Nat.zero_le 1))) hempty
      (inter_subset_inter (bodyDomain_mono (Nat.zero_le 1)) subset_rfl) H₀.hasCollar hα hαc.2
        fun i hi ↦ hp i (hi.trans ℓ.ord_le)).mono hεα
  · -- off `X^{∼-2}` the averages of `𝐔` are data of the second configuration
    obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbY
    rw [Scales.mem_bondsMeeting, not_or] at hbI
    have hbT : b ∈ C.bondsWithin i hi T :=
      Scales.mem_bondsWithin.2 ⟨mem_sdiff.2 ⟨h₁, hbI.1⟩, mem_sdiff.2 ⟨h₂, hbI.2⟩⟩
    obtain rfl := DomainSeq.eq_of_mem_layerBonds_of_subset_Ω (ℓ.Ω_of_lt _ n.lt_succ_self) hTℓ hb hbT
    obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbT
    have hlayer {e : ℕ} {he : e ≤ C.mT} {R : ℕ} {D : DomainSeq C.toScales e he R}
        (hD : D.Ω (i + 1) = ∅) (hTD : T ⊆ D.Ω i) : b ∈ D.layerBonds i hi := by
      simp [DomainSeq.mem_layerBonds, hD, hTD h₁]
    have e : A i b.1 b.2 = Data.averages 𝔫.cubeTest.hr F₂ i b.1 b.2 := by
      refine Subtype.ext ?_
      refine Eq.trans ?_ (hV i hi b (hlayer hempty hTΩ) (Scales.bondsWithin_mono hTW hbT))
      rw [bodySecondData, DomainSeq.linkData_of_mem hi
        (hlayer hempty' (hTΩ.trans (DomainSeq.localisedSeq_Ω_subset i))),
        h𝒳.pairCutData_apply_of_mem_bodyDomain_sdiff hX (Nat.zero_le 3) hbT]
      exact (hA i hi b (hlayer h𝒳.chainNewSeq_Ω_succ (hTℓ.trans ((h𝒳.Ω_subset_chainOldΩ i).trans
        (chainOldΩ_subset_chainNewΩ i)))) hbY).symm
    rw [bondDeviation_congr e rfl, bondDeviation_self]
    exact zero_le
  · rw [bodyData, DomainSeq.linkData_of_notMem hi hbℓ]
    exact hg i hi b hb hbY hbℓ
  · rw [bondDeviation_le_ofReal_iff_norm_sub_le ((mul_nonneg (by linarith) ht).trans hεt)]
    exact (hgn i hi b hb hbY hbℓ).trans hεt

end Label.AreSmallOld

end CoreLean.WilsonLoop
