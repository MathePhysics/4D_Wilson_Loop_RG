module

public import CoreLean.WilsonLoop.Core.ChainMinimiserSetting
public import CoreLean.WilsonLoop.Core.ComparisonBounds
public import CoreLean.WilsonLoop.Core.LabelDataNewBackground
public import CoreLean.WilsonLoop.Core.ThirdConfigDomains
public import CoreLean.WilsonLoop.Core.WilsonPart

/-!
# The data of the third configuration of the body near the component

Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of `lem:wilson-configurations`: the data
of `c₁` at a pair, on the domain `Y₁ = 𝖻_X`, against the regular data of its centre.  The bonds of
the layers in `Y₁` are of four kinds:

* those with an end in `W_h^{∼1}`, where both data are the field `F` of the label;
* the others in `X^{∼-1}`, with the data of the label in `X`;
* the other bonds of the layers of the label, with the averages of the pair;
* the outer bonds of the localisation, within `(4M_c + 1)a_n` of the complement of `𝖻_X`, where only
  the bound `C_dε_⋆` of the polydisc of the centre is known.

The outer bonds have the weighted distance `⅛MR_n` at least from the sites within `(7/4)MR_na_n` of
`X`, so that seen from there their rows are small against the exponential of the distance.

## Main definitions and statements

* `CoreLean.WilsonLoop.DomainSeq.centredRows`: the rows of data about a centre.
* `CoreLean.WilsonLoop.Label.nearComponent`: the sites within `(7/4)MR_na_n` of `X`.
* `CoreLean.WilsonLoop.Label.nearSize`: a size which is better at these sites.
* `CoreLean.WilsonLoop.Label.le_siteDist_of_notMem_layerBonds`: the distance of the outer bonds.
* `CoreLean.WilsonLoop.Label.AreSmallOld.rowGrowthLE_thirdLink`: the growth of the rows.

## References

* Core, `lem:wilson-configurations`, `def:chain-pair`(i), (v), `def:wilson-part`, `eq:summation`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks SequenceIndex

variable {N : ℕ}

/-- **The rows of data `V` about a centre** (Core, `def:chain-pair`(ii)): the logarithms
`(1/i) log(V(𝖣^r)⁻¹)` on the bonds of the layers with both ends in `W`, and `0` on the others, where
the minimiser about the centre does not read `V`. -/
def DomainSeq.centredRows {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    [NeZero R] (D : DomainSeq S e he R) (W : Finset (Site S.size)) (Z : MinimiserCentre G S)
    (V : ComplexData N S) : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ :=
  WilsonLoop.layerRows ((ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W) V
    Z.data.toComplex).toLayer D) (Z.data.toLayer D)

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {X : Finset (C.pi n ℓ.ord_le).Idx}

variable (ℓ X) in
/-- **The sites within `(7/4)MR_na_n` of `X`** (Core, `lem:wilson-configurations`), in the
`ℓ^∞`-distance.  The body `𝖻_X` contains the sites within `2MR_na_n`. -/
def nearComponent : Finset (Site C.size) :=
  siteNbhd ((C.pi n ℓ.ord_le).unionSites X) (7 * (C.M * C.R n * C.L ^ n) / 4)

variable (ℓ X) in
/-- **A size which is `t` near `X` and `t'` elsewhere** (Core, `lem:wilson-configurations`, which
bounds the moves at the sites of `nearComponent`). -/
def nearSize (t t' : ℝ) (x : Site C.size) : ℝ :=
  if x ∈ ℓ.nearComponent X then t else t'

/-- The size is monotone in its two values. -/
theorem nearSize_mono {t t' u u' : ℝ} (h : t ≤ u) (h' : t' ≤ u') (x : Site C.size) :
    ℓ.nearSize X t t' x ≤ ℓ.nearSize X u u' x := by
  unfold nearSize; split_ifs <;> assumption

/-- A multiple of the size. -/
theorem mul_nearSize (c t t' : ℝ) (x : Site C.size) :
    c * ℓ.nearSize X t t' x = ℓ.nearSize X (c * t) (c * t') x :=
  mul_ite _ _ _ _

/-- The component `X` lies in the set of the sites within `(7/4)MR_na_n` of it. -/
theorem unionSites_subset_nearComponent :
    (C.pi n ℓ.ord_le).unionSites X ⊆ ℓ.nearComponent X := fun x hx ↦
  mem_siteNbhd.2 ⟨x, hx, by simp⟩

/-- **The body contains the sites within `2MR_na_n` of `X`** (Core, `def:wilson-part`). -/
theorem distGE_unionSites_compl_bodyDomain :
    DistGE (2 * (C.M * C.R n * C.L ^ n)) ((C.pi n ℓ.ord_le).unionSites X) (ℓ.bodyDomain X 0)ᶜ :=
  ((C.r n ℓ.ord_le).distGE_enlargeSites_compl 2 _).mono (by rw [CubeSystem.r_side]) subset_rfl
    (compl_subset_compl.2 componentNbhd_two_subset_bodyDomain)

theorem nearComponent_subset_bodyDomain : ℓ.nearComponent X ⊆ ℓ.bodyDomain X 0 := fun x hx ↦ by
  obtain ⟨w, hw, hxw⟩ := mem_siteNbhd.1 hx
  by_contra h
  have h₁ := distGE_unionSites_compl_bodyDomain w hw x (mem_compl.2 h)
  have h₂ := C.one_le_M_mul_R_mul_pow n
  rw [dinf_comm] at h₁
  omega

/-- **`X^∼` lies in the closed neighbourhood of `X` of the radius `MR_na_n`** (Core,
`def:wilson-part`), as `X` consists of cubes of the grid `𝗋_n`. -/
theorem IsSmallOld.componentNbhd_one_subset_nearComponent {P : OperationParams}
    (hX : ℓ.IsSmallOld P X) : ℓ.componentNbhd X 1 ⊆ ℓ.nearComponent X := fun x hx ↦ by
  rw [componentNbhd, CubeGrid.enlargeSites, CubeGrid.mem_unionSites, Cubes.mem_enlargeIter] at hx
  obtain ⟨c, hc, hcx⟩ := hx
  obtain ⟨z, hz, rfl⟩ := CubeGrid.mem_meeting_iff_exists_cubeOf_eq.1 hc
  obtain ⟨y, hy, hxy⟩ := (C.r n ℓ.ord_le).exists_cubeOf_eq_dinf_le hcx.symm
  refine mem_siteNbhd.2 ⟨y, hX.isUnion_r z hz (CubeGrid.mem_sites.2 hy), hxy.trans ?_⟩
  rw [CubeSystem.r_side]
  omega

/-- **The outer bonds of the third link are far from `X`** (Core, the proof of
`lem:wilson-configurations`): a bond of the sequence of the label localised to `𝖻_X` which is not
one of a layer of the label has the weighted distance `⅛MR_n` at least from the centres of the
blocks of the sites within `(7/4)MR_na_n` of `X`. -/
theorem le_siteDist_of_notMem_layerBonds {G : GaugeGroup N} (𝔟 : BoundaryParams C G)
    (hL : 28 ≤ C.L) {x : Site C.size} (hx : x ∈ ℓ.nearComponent X) {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0)).layerBonds i hi)
    (hbℓ : b ∉ ℓ.toDomainSeq.layerBonds i hi) :
    (C.M * C.R n : ℝ) / 8 ≤ (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0)).siteDist
      (SmallFieldBlocks.bc (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0)).toDomSeq x)
      ((C.cells i hi).centre b.2) := by
  set D := ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0)
  have ht : D.Ω (n + 1) = ∅ := DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self
  obtain ⟨v, hv, hbv⟩ := mem_siteNbhd.1 (Scales.mem_bondsWithin.1
    (DomainSeq.bondsWithin_siteNbhd_of_notMem_layerBonds (by omega) 𝔟.M₁_le
      (ℓ.Ω_of_lt (n + 1) n.lt_succ_self) hb hbℓ)).1
  obtain ⟨w, hw, hxw⟩ := mem_siteNbhd.1 hx
  have h₁ := distGE_unionSites_compl_bodyDomain w hw v hv
  have h₂ : dinf x (SmallFieldBlocks.bc D.toDomSeq x) ≤ C.L ^ n :=
    (SmallFieldBlocks.dinf_bc_lt _ _).le.trans (Nat.pow_le_pow_right C.L_pos
      (DomainSeq.le_of_mem_Ω ht ((D.toDomSeq.mem_iff _ _).2 le_rfl)))
  have h₃ : 64 * (C.L ^ 𝔟.eMc * C.L ^ n) ≤ C.M * C.R n * C.L ^ n := by
    rw [← mul_assoc]
    refine Nat.mul_le_mul_right _ (le_trans ?_ (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _)))
    exact (Nat.mul_le_mul_right _ (show 64 ≤ C.L ^ 2 by nlinarith)).trans
      (by rw [← pow_add, add_comm]; exact Nat.pow_le_pow_right C.L_pos 𝔟.eMc_add_two_le)
  have h₄ := Nat.le_mul_of_pos_left (C.L ^ n) (pow_pos C.L_pos 𝔟.eMc)
  have h₅ := dinf_triangle w x v
  have h₆ := dinf_triangle x (SmallFieldBlocks.bc D.toDomSeq x) v
  have h₇ := dinf_triangle (SmallFieldBlocks.bc D.toDomSeq x) ((C.cells i hi).centre b.2) v
  rw [dinf_comm] at hxw
  rw [add_mul, one_mul, mul_assoc 4] at hbv
  refine le_trans ?_ (D.dinf_div_pow_le_siteDist ht _ _)
  rw [le_div_iff₀ (pow_pos (by exact_mod_cast C.L_pos) _), div_mul_eq_mul_div,
    div_le_iff₀ (by norm_num), mul_comm _ (8 : ℝ)]
  exact_mod_cast (show C.M * C.R n * C.L ^ n ≤ 8 * dinf (SmallFieldBlocks.bc D.toDomSeq x)
    ((C.cells i hi).centre b.2) by omega)

namespace AreSmallOld

variable {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) {G : GaugeGroup N} [CompactSpace G.carrier]
  {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {Z : ℓ.ChainCentre G} {A : ℓ.ChainArguments N} {β : ℝ}

/-- **The data of the label at a pair, against those of the centre** (Core, the proof of
`lem:wilson-configurations`), on the domain `𝖻_X`: if the data of the label in `X`, and the averages
of the pair on the bonds of the layers of the new sequence in `𝖻_X`, are moves of those of the
centre of the size `β`, then so are the data `𝖵^{(0)}[𝐔]` on the bonds of the layers of the label in
`𝖻_X`.  On the bonds with an end in `W_h^{∼1}` both data are the field `F`. -/
theorem isMoveOn_pairLabelData (hX : X ∈ 𝒳) (hβ : 0 ≤ β)
    (hlab : ∀ i (hi : i ≤ C.k), G.IsMoveOn (((h𝒳 X hX).stageLocalSeq hL 𝔫 0).layerBonds i hi)
      ((Z.labelData X).toComplex i) β (A.labelData X i))
    (havg : ∀ i (hi : i ≤ C.k), G.IsMoveOn ((h𝒳.chainNewSeq hL).layerBonds i hi ∩
      C.bondsWithin i hi (ℓ.bodyDomain X 0)) ((Data.averages 𝔫.cubeTest.hr Z.base).toComplex i) β
        (C.complexAverages A.config i)) (i : ℕ) (hi : i ≤ C.k) :
    G.IsMoveOn (ℓ.toDomainSeq.layerBonds i hi ∩ C.bondsWithin i hi (ℓ.bodyDomain X 0))
      ((Z.realLabelData P.toOperationParams 𝒳 𝔫.cubeTest.hr (ℓ.bodyDomain X 0)).toComplex i) β
        (Z.pairLabelData P.toOperationParams 𝒳 A (ℓ.bodyDomain X 0) i) := by
  intro b hb
  obtain ⟨hbℓ, hbY⟩ := mem_inter.1 hb
  have hcomp := h𝒳.componentsIn_bodyDomain hX (Nat.zero_le 3)
  rw [Data.toComplex_apply, ChainCentre.realLabelData, ChainCentre.pairLabelData]
  by_cases hF : b ∈ C.bondsMeeting i hi
      (ℓ.chainNbhd P.toOperationParams (ℓ.componentsIn 𝒳 (ℓ.bodyDomain X 0)) 1)
  · rw [gluedLabelData_of_mem_chainNbhd hF, gluedLabelData_of_mem_chainNbhd hF]
    exact ⟨0, (G.lieCSubmodule 𝔫.cubeTest.hG).zero_mem, by simpa using hβ, by simp⟩
  by_cases hI : b ∈ C.bondsWithin i hi (ℓ.componentInterior X)
  · have hX' : X ∈ ℓ.componentsIn 𝒳 (ℓ.bodyDomain X 0) := by simp [hcomp]
    rw [h𝒳.gluedLabelData_of_mem_componentInterior hX' hF hI,
      h𝒳.gluedLabelData_of_mem_componentInterior hX' hF hI]
    exact hlab i hi b ((h𝒳 X hX).mem_layerBonds_stageLocalSeq_zero hL 𝔫 hbℓ hI)
  · have hI' : ∀ X' ∈ ℓ.componentsIn 𝒳 (ℓ.bodyDomain X 0),
        b ∉ C.bondsWithin i hi (ℓ.componentInterior X') := by
      simpa [hcomp] using hI
    rw [gluedLabelData_of_notMem hF hI', gluedLabelData_of_notMem hF hI']
    have hnew := h𝒳.mem_layerBonds_of_notMem_componentInterior hL
      (h𝒳.isChainDomains_bodyDomain hX 𝔫.toBoundaryParams).unionSites_subset hbℓ
      (Scales.bondsWithin_mono (subset_inter subset_rfl
        (h𝒳.bodyDomain_subset_chainNewSupport hX (Nat.zero_le 3))) hbY) hI'
    exact havg i hi b (mem_inter.2 ⟨hnew.2.1, hbY⟩)

/-- **The rows of the third link of the body, seen from a site near `X`** (Core, the proof of
`lem:wilson-configurations`): let the data of the label in `X` and the averages of the pair be moves
of those of the centre of the size `β < log 2`, as in `isMoveOn_pairLabelData`, and let all rows of
the data of the link against those of the centre be at most `ρ`, as they are where the configuration
is defined.  If `ρe^{-δMR_n/16} ≤ β`, then seen from the centre of the block of a site within
`(7/4)MR_na_n` of `X` the row at a bond `c'` is at most `βe^{δd(·, c'_-)}`.  The support `𝖻_X ∩ W_p`
of the link may be cut with any set `W_p` (`W⁺` in the use). -/
theorem rowGrowthLE_thirdLink (hX : X ∈ 𝒳) (hβ : 0 ≤ β) (hβ2 : β < Real.log 2)
    (hlab : ∀ i (hi : i ≤ C.k), G.IsMoveOn (((h𝒳 X hX).stageLocalSeq hL 𝔫 0).layerBonds i hi)
      ((Z.labelData X).toComplex i) β (A.labelData X i))
    (havg : ∀ i (hi : i ≤ C.k), G.IsMoveOn ((h𝒳.chainNewSeq hL).layerBonds i hi ∩
      C.bondsWithin i hi (ℓ.bodyDomain X 0)) ((Data.averages 𝔫.cubeTest.hr Z.base).toComplex i) β
        (C.complexAverages A.config i)) {H : Form1 N C.size} {U : Config N C.size} {δ ρ : ℝ}
    {Wp : Finset (Site C.size)} (hδ : 0 ≤ δ)
    (hρ : ∀ c, ‖(ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).centredRows
      (ℓ.bodyDomain X 0 ∩ Wp)
      (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams (ℓ.bodyDomain X 0) Z)
      (ℓ.toDomainSeq.linkData (Z.pairLabelData P.toOperationParams 𝒳 A (ℓ.bodyDomain X 0)) H U)
      c‖ ≤ ρ) (hρβ : ρ * Real.exp (-(δ * (C.M * C.R n) / 16)) ≤ β) {x : Site C.size}
    (hx : x ∈ ℓ.nearComponent X) :
    (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).RowGrowthLE
      ((ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).centredRows
        (ℓ.bodyDomain X 0 ∩ Wp)
        (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams (ℓ.bodyDomain X 0) Z)
        (ℓ.toDomainSeq.linkData (Z.pairLabelData P.toOperationParams 𝒳 A (ℓ.bodyDomain X 0)) H U))
      δ β (SmallFieldBlocks.bc
        (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).toDomSeq x) := by
  set D := ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)
  intro c
  have hρc := hρ c
  set b : Fin 4 × Site (C.cellNum c.scale) := (c.1.2.2, D.lbondSite c)
  have hbD : b ∈ D.layerBonds c.scale c.2.1 := D.mem_layerBonds_lbondSite c
  have hexp : β ≤ β * Real.exp (δ * D.siteDist (SmallFieldBlocks.bc D.toDomSeq x)
      ((C.cells c.scale c.2.1).centre (D.lbondSite c))) :=
    le_mul_of_one_le_right hβ (Real.one_le_exp (mul_nonneg hδ (D.siteDist_nonneg _ _)))
  by_cases hbℓ : b ∈ ℓ.toDomainSeq.layerBonds c.scale c.2.1
  · refine le_trans ?_ hexp
    by_cases hbY : b ∈ C.bondsWithin c.scale c.2.1 (ℓ.bodyDomain X 0 ∩ Wp)
    · obtain ⟨B, -, hBn, hBe⟩ := h𝒳.isMoveOn_pairLabelData hX hβ hlab havg c.scale c.2.1 b
        (mem_inter.2 ⟨hbℓ, Scales.bondsWithin_mono inter_subset_left hbY⟩)
      refine (congrArg norm (layerRows_eq_of_eq_expU_mul (hBn.trans_lt hβ2) ?_)).trans_le hBn
      refine (ComplexData.piecewise_apply_of_mem c.2.1 hbY).trans
        ((DomainSeq.linkData_of_mem c.2.1 hbℓ).trans (hBe.trans (congrArg _ ?_)))
      exact congrArg Subtype.val (Data.piecewise_apply_of_mem c.2.1 hbℓ).symm
    · refine le_of_eq_of_le ?_ hβ
      refine (congrArg norm (layerRows_eq_of_eq_expU_mul (B := 0) (by simp [Real.log_pos])
        ?_)).trans norm_zero
      rw [smul_zero, expU_zero, one_mul]
      exact ComplexData.piecewise_apply_of_notMem (B := fun i hi ↦
        C.bondsWithin i hi (ℓ.bodyDomain X 0 ∩ Wp)) c.2.1 hbY
  · have hd := le_siteDist_of_notMem_layerBonds 𝔫.toBoundaryParams hL hx hbD hbℓ
    have hMR : (0 : ℝ) ≤ C.M * C.R n := by positivity
    have hd' : δ * (C.M * C.R n) / 16 ≤ δ * D.siteDist (SmallFieldBlocks.bc D.toDomSeq x)
        ((C.cells c.scale c.2.1).centre (D.lbondSite c)) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) hδ
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at hρβ
    exact hρc.trans (hρβ.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hd') hβ))

end AreSmallOld

end Label

end CoreLean.WilsonLoop
