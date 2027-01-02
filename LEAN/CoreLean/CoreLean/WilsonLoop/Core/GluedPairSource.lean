module

public import CoreLean.ParamLocR
public import CoreLean.WilsonLoop.Core.BoundaryFieldFrame
public import CoreLean.WilsonLoop.Core.ChainSourceFrame
public import CoreLean.WilsonLoop.Core.CutSourceForms
public import CoreLean.WilsonLoop.Core.CutSourceRegion
public import CoreLean.WilsonLoop.Core.DomainFirstField
public import CoreLean.WilsonLoop.Core.FirstPairFrame
public import CoreLean.WilsonLoop.Core.GluedPairField
public import CoreLean.WilsonLoop.Core.LiftEstimate

/-!
# The source of the third field decays away from the old region — `lem:cut-source-size`

The source `𝔧` of the third field of a chain is formed at the glued pair. In the frame of `lem:second-pair-frame` it is `Ad_{𝗄₂}𝔧'`, and `𝔧'` has a divergence form whose numbers are at most a multiple of `α₀ + r + γ_c` and which vanishes beyond `11M_ca_h` from `𝒲₂`. So the source term
`G̃(s₁)𝔧'` decays from `N_𝒲` as `eq:cut-source-supposition` asks (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:cut-source-size`). This file joins the parts of the proof: the lift estimate, the charts of the averages, the forms of the source, and the bound of the source term.

## Main statements

* `Label.AreSmallOld.containsWalkCubes_linkSupport`: the walk cubes of the third field lie in `W'` with the plaquettes at their bonds.
* `Label.AreSmallOld.isSourceFrame_of_isCutSourceData`: the pair of the frame is the transform of the pair at which the source has bounded forms.
* `Label.exists_decaysFrom_pairSource`: **`lem:cut-source-size`**, with the two constants chosen after `L` and `G`.

## Implementation notes

* The forms are bounded on the sites of the cubes of the field whose neighbours lie in `W'`, where the data of the second link exist. The walks read no other sites.

## References

* Core `lem:cut-source-size`, `eq:cut-source-supposition`, `lem:boundary-field-third`, `lem:second-pair-frame`, `def:chain-fields`.
-/

@[expose] public section

open Finset Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Lattices SeqDom SequenceIndex SequenceOperators WalkFamilies WalkBridge WalkLocal

open scoped Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

/-- The sites of the cubes of the third field whose neighbours lie in `W'`. -/
def fieldSites (ℓ : Label C n) (A₀ : Finset (C.pi n ℓ.ord_le).Idx) (s : (C.pi n ℓ.ord_le).Idx → ℂ) : Finset (Site C.size) :=
  {x ∈ (C.pi n ℓ.ord_le).unionSites (CubeSystem.fieldCubes A₀ s) | siteNbhd {x} 1 ⊆ ℓ.linkSupport}

namespace AreSmallOld

variable {h𝒳 : ℓ.AreSmallOld P 𝒳} {hL : 28 ≤ C.L} {𝔟 : BoundaryParams C G} {κ : ℝ} {Y₂ : Finset (C.pi n ℓ.ord_le).Idx}

/-- **The walk cubes of the third field lie in `W'` with the plaquettes at their bonds** (Core, the convention after `def:chain-fields`), for radii `R_W ≥ 1`: a neighbour of a site of `□̃⁹` lies in `□̃¹⁰`. -/
theorem containsWalkCubes_linkSupport (E : ChainFamilies h𝒳 hL 𝔟 κ) (hΩD : E.label.ΩD = ℓ.supportDomain) (hRW : 1 ≤ E.label.RW) (hroom : (24 + 2 * E.label.RW) * C.L ^ E.eW * C.L ≤ C.L ^ C.eM) (A₀ : Finset (C.pi n ℓ.ord_le).Idx) (s : (C.pi n ℓ.ord_le).Idx → ℂ) :
    (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).ContainsWalkCubes (hn := ℓ.ord_le) E.label A₀ s (ℓ.fieldSites A₀ s) := by
  have hwalk : IsWalkSupport ℓ.toDomainSeq.toSeqDom n E.eW E.label.RW E.label.ΩD {x | x.cast ℓ.toDomainSeq.size_eq_N0.symm ∈ siteNbhd ℓ.support (C.L ^ C.eM)} := by
    rw [hΩD]
    exact ℓ.isWalkSupport_siteNbhd_support ℓ.toDomainSeq subset_rfl ℓ.walkDomain_subset_support hroom
  have hempty : ∀ j, n < j → ℓ.toDomainSeq.toSeqDom.Ω j = ∅ := fun j hj ↦ by
    change C.toTorus (ℓ.Ω j) = ∅
    rw [ℓ.Ω_of_lt j hj, Scales.toTorus_empty]
  intro q hq hqY x hx
  refine mem_filter.2 ⟨DomainSeq.containsWalkCubes_unionSites q hq hqY hx, fun z hz ↦ ℓ.siteNbhd_support_subset_linkSupport le_rfl ?_⟩
  have hzx : dinf z (x.cast (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).size_eq_N0.symm) ≤ 1 := by simpa [mem_siteNbhd] using hz
  obtain ⟨w, rfl⟩ := Site.cast_surjective (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).size_eq_N0.symm z
  rw [dinf_cast] at hzx
  have hw : w ∈ enl q (1 + 9) := by
    have h₁ : dist ((ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).toSeqDom.ef x) (cubeC E.label.hM E.label.hR (q := q)) ≤ (((9 : ℕ) : ℝ) + 1) * sM (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).toSeqDom q.1 := hx
    have h₂ := WalkFamilies.dist_ef_eq (S := (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).toSeqDom) w x
    have h₃ := WalkFamilies.a0_le_sM (S := (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).toSeqDom) q.1 E.label.hM
    have h₄ := SequenceAverages.a0_pos (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).toSeqDom
    have h₅ : ((dinf w x : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hzx
    have h₆ := mul_le_mul_of_nonneg_right h₅ h₄.le
    have h₇ := dist_triangle ((ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).toSeqDom.ef w) ((ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).toSeqDom.ef x) (cubeC E.label.hM E.label.hR (q := q))
    change dist ((ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).toSeqDom.ef w) (cubeC E.label.hM E.label.hR (q := q)) ≤ (((1 + 9 : ℕ) : ℝ) + 1) * sM (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).toSeqDom q.1
    push_cast at h₁ ⊢
    linarith only [h₁, h₂, h₃, h₄, h₆, h₇]
  exact hwalk.mem_of_mem_enl E.eW_le_eM hempty E.label.hD hq hRW hw

omit [NeZero N] in
/-- **The pair of the frame is the transform of the pair at which the source has bounded forms** (Core, the proof of `lem:cut-source-size`, "The source in the frame"), on a set `X` of sites of `Y₂`, for a bounded transformation: near the surface the configuration is `e^{ia₀𝔞}` with `a_h‖𝔞‖ ≤ r`, so that the
averages below the contributing bonds lie in the charts of the group mean, if `r` is small. -/
theorem isSourceFrame_of_isCutSourceData {a₁ : ℝ} (hch : HasGaugeCharts G C.L 16 a₁) (ha₁ : 0 ≤ a₁) (he : 1 ≤ 𝔟.eMc) (hY : ∀ X ∈ 𝒳, (X ∩ Y₂).Nonempty → X ⊆ Y₂) {θ θ₁ : Site C.size → ℝ} {V : Config N C.size} {A J₂ J' : Form1 N C.size} {F₂ : SecondEntryForms N C.size} {β α r γ : ℝ}
    (hr : 0 ≤ r) (hra : r ≤ a₁) (H : h𝒳.IsCutSourceData 𝔟 hL Y₂ θ θ₁ V A J₂ F₂ β α r γ) {F : PairFrame N C.size} (hF : F.IsBoundedOn G ((C.pi n ℓ.ord_le).unionSites Y₂)) (hconf : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.linkSupport ∪ ℓ.chainNbhd P 𝒳 2)) F.config (expMul (C.spacing 0 : ℂ) A V)) {X : Finset (Site C.size)} (hX : X ⊆ (C.pi n ℓ.ord_le).unionSites Y₂)
    (hJ : ∀ x ∈ X, ∀ μ, F.pairEntry (C.spacing 0 : ℂ) μ x = Ad (F.gauge x) (J' μ x)) :
    h𝒳.IsSourceFrame 𝔟 hL X F.pairConfig (F.pairEntry (C.spacing 0 : ℂ)) F.gauge (expMul (C.spacing 0 : ℂ) A V) J' where
  config_eq := fun x hx hxW b hb ↦ by
    obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
    have hxS : x ∈ ℓ.surfaceSites P 𝒳 Y₂ 𝔟.eMc := mem_inter.2 ⟨hX hx, hxW⟩
    have hsub : ∀ z ∈ siteNbhd {x} (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n), z ∈ ((C.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.linkSupport ∪ ℓ.chainNbhd P 𝒳 2)) := fun z hz ↦ by
      refine mem_inter.2 ⟨h𝒳.siteNbhd_subset_unionSites 𝔟 hL hY hxS hz, ?_⟩
      by_cases hzW : z ∈ ℓ.chainNbhd P 𝒳 2
      · exact mem_union_right _ hzW
      · exact mem_union_left _ (h𝒳.mem_linkSupport_of_near_surfaceSites 𝔟 hL hxS hz hzW)
    have h₁ : F.config b.1 b.2 = expMul (C.spacing 0 : ℂ) A V b.1 b.2 := hconf b (mem_bondsIn.2 ⟨hsub _ hb₁, hsub _ hb₂⟩)
    change F.gauge b.2 * F.config b.1 b.2 * (F.gauge (b.2 + unit _ b.1))⁻¹ = F.gauge b.2 * expMul (C.spacing 0 : ℂ) A V b.1 b.2 * (F.gauge (b.2 + unit _ b.1))⁻¹
    rw [h₁]
  entry_eq := fun x hx _ μ ↦ hJ x hx μ
  mem_lieCStabilizer := fun x hx hxW z hz ↦ hF.mem_lieCStabilizer z (h𝒳.siteNbhd_subset_unionSites 𝔟 hL hY (mem_inter.2 ⟨hX hx, hxW⟩) hz)
  chart := fun c hc x hx hxc ↦ by
    have hsub := AreSmallOld.bondCells_subset_surfaceSites (h𝒳 := h𝒳) (𝔟 := 𝔟) (hL := hL) he hY hc (hX hx) hxc
    refine isGaugeChartAt_of_eq_expMul_one hch ha₁ hc (A := A) (fun b hb ↦ ?_) fun z hz ↦ hF.norm_mul_norm_inv_le (mem_inter.1 (mem_sdiff.1 (hsub hz)).1).1
    obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
    have hbT := mem_sdiff.1 (hsub hb₁)
    refine ⟨?_, (H.isSurfaceMove.mul_norm_le hr hbT.1 b.1).trans hra⟩
    rw [expMul, expMul, H.isSurfaceMove.eq_one b (fun h ↦ hbT.2 (mem_bondsIn.1 h).1) hbT.1]
    rfl

end AreSmallOld

/-- **The source of the third field decays away from the old region** (Core, `lem:cut-source-size`), with a constant `C₃₉` and a bound `r₁` which depend on `L` and `G` only: let the source data of the lemma hold in the frame with numbers `α`, `r ≤ r₁`, `γ`, let the frame have the configuration
`e^{ia₀𝔞}V` on the bonds of `Y₂` with both ends in `W' ∪ 𝒲₂` and the second entry `Ad_k(θJ' + (1 - θ)𝕁'₂)`, with a bounded transformation `k`, and let the third field be defined in it. Then the source term of the third field at the pair of the frame decays from `N_𝒲` with the number `9C₁₉'e^{16κ₁}C₃₉(α + r + γ)`. -/
theorem exists_decaysFrom_pairSource (G : GaugeGroup N) [CompactSpace G.carrier] [ConnectedSpace G.carrier] {L : ℕ} (hL₃ : 3 ≤ L) :
    ∃ C₃₉ r₁ : ℝ, 0 ≤ C₃₉ ∧ 0 < r₁ ∧ ∀ {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y₂ : Finset (C.pi n ℓ.ord_le).Idx} (_ : C.L = L) {h𝒳 : ℓ.AreSmallOld P 𝒳} {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L} (_ : 1 ≤ 𝔟.eMc)
      (_ : ∀ X ∈ 𝒳, (X ∩ Y₂).Nonempty → X ⊆ Y₂) {κ : ℝ} {E : ChainFamilies h𝒳 hL 𝔟 κ} (_ : E.label.ReadsCurrent) (_ : E.label.ΩD = ℓ.supportDomain) (_ : 1 ≤ E.label.RW) (_ : (24 + 2 * E.label.RW) * C.L ^ E.eW * C.L ≤ C.L ^ C.eM) (_ : E.label.β ≤ 1)
      {s : (C.pi n ℓ.ord_le).Idx → ℂ} {F : PairFrame N C.size} (_ : (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).IsCubeFieldDefined E.label (ℓ.labelFieldCentre 𝒳 Y₂) s F (Cubes.shrink 1 Y₂)) (_ : F.IsBoundedOn G ((C.pi n ℓ.ord_le).unionSites Y₂))
      {θ θ₁ : Site C.size → ℝ} {V : Config N C.size} {A J₂ : Form1 N C.size} {F₂ : SecondEntryForms N C.size} {α r γ : ℝ} (_ : 0 ≤ α) (_ : 0 ≤ r) (_ : 0 ≤ γ) (_ : r ≤ r₁) (_ : h𝒳.IsCutSourceData 𝔟 hL Y₂ θ θ₁ V A J₂ F₂ E.label.β α r γ)
      (_ : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.linkSupport ∪ ℓ.chainNbhd P 𝒳 2)) F.config (expMul (C.spacing 0 : ℂ) A V))
      (_ : ∀ b ∈ innerBondsIn ((C.pi n ℓ.ord_le).unionSites Y₂ ∩ ℓ.linkSupport), F.pairEntry (C.spacing 0 : ℂ) b.1 b.2 = Ad (F.gauge b.2) ((θ b.2 : ℂ) • current (C.spacing 0 : ℂ) 𝔟.hG (expMul (C.spacing 0 : ℂ) A V) b.1 b.2 + (1 - θ b.2 : ℂ) • J₂ b.1 b.2)),
      (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).DecaysFrom (ℓ.cutSourceNbhd P 𝒳) (F.config.cast (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).size_eq_N0) E.label.β (E.label.θ / 2) (E.label.sourceConst * Real.exp (16 * κ) * (9 * (C₃₉ * (α + r + γ))))
        ((ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).cubeForce E.label (ℓ.labelFieldCentre 𝒳 Y₂) s F (h𝒳.pairSource 𝔟 hL θ θ₁ F.pairConfig (F.pairEntry (C.spacing 0 : ℂ)))) := by
  obtain ⟨Cμ, r₀, hCμ, hr₀, hlift⟩ := Label.exists_hasLiftEstimate G hL₃
  obtain ⟨a₀, ha₀, hforms⟩ := Label.exists_isOfUnitSizeOn_cutSourceForms G hL₃
  obtain ⟨a₁, ha₁, hch⟩ := exists_hasGaugeCharts G hL₃ (K := 16) (by norm_num)
  have hconst : 0 ≤ cutSourceFormsConst N L Cμ := by rw [cutSourceFormsConst]; positivity
  refine ⟨cutSourceFormsConst N L Cμ, min r₀ (min a₀ a₁), hconst, lt_min hr₀ (lt_min ha₀ ha₁), ?_⟩
  intro C n ℓ P 𝒳 Y₂ hCL h𝒳 𝔟 hL he hY κ E hread hΩD hRW hroom hβ s F hdef hF θ θ₁ V A J₂ F₂ α r γ hα hr hγ hr₁ H hconf hentry
  have hcubes : CubeSystem.fieldCubes (ℓ.labelFieldCentre 𝒳 Y₂) s ⊆ Cubes.shrink 1 Y₂ := hdef.parameters.fieldCubes_subset.trans (union_subset (labelFieldCentre_subset_shrink hY) subset_rfl)
  have hsh : Cubes.shrink 1 Y₂ ⊆ Y₂ := (Cubes.subset_enlargeIter 1 _).trans (Cubes.enlargeIter_shrink_subset 1 Y₂)
  have hXf : ℓ.fieldSites (ℓ.labelFieldCentre 𝒳 Y₂) s ⊆ (C.pi n ℓ.ord_le).unionSites (CubeSystem.fieldCubes (ℓ.labelFieldCentre 𝒳 Y₂) s) := filter_subset _ _
  have hXY : ℓ.fieldSites (ℓ.labelFieldCentre 𝒳 Y₂) s ⊆ (C.pi n ℓ.ord_le).unionSites Y₂ := hXf.trans (CubeGrid.unionSites_mono (hcubes.trans hsh))
  have hXW : ℓ.fieldSites (ℓ.labelFieldCentre 𝒳 Y₂) s ⊆ ℓ.linkSupport := fun x hx ↦ (mem_filter.1 hx).2 (subset_siteNbhd _ _ (mem_singleton_self x))
  -- the plaquettes at the bonds of these sites lie in the domain of the pair
  have hinner : ∀ x ∈ ℓ.fieldSites (ℓ.labelFieldCentre 𝒳 Y₂) s, ∀ μ, (μ, x) ∈ innerBondsIn ((C.pi n ℓ.ord_le).unionSites Y₂ ∩ ℓ.linkSupport) := fun x hx μ ↦ by
    refine innerBondsIn_mono (fun z hz ↦ mem_inter.2 ⟨?_, (mem_filter.1 hx).2 hz⟩) (mk_mem_innerBondsIn_siteNbhd (mem_singleton_self x) μ)
    have h₁ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y₂)) ⊆ (C.pi n ℓ.ord_le).unionSites Y₂ := by
      rw [CubeGrid.enlargeSites_unionSites]
      exact CubeGrid.unionSites_mono (Cubes.enlargeIter_shrink_subset 1 Y₂)
    refine h₁ (CubeGrid.siteNbhd_subset_enlargeSites (C.pi n ℓ.ord_le) 1 _ ?_)
    obtain ⟨w, hw, hzw⟩ := mem_siteNbhd.1 hz
    rw [mem_singleton.1 hw] at hzw
    exact mem_siteNbhd.2 ⟨x, CubeGrid.unionSites_mono hcubes (hXf hx), hzw.trans (by have := (C.pi n ℓ.ord_le).side_pos; omega)⟩
  have hsrc := AreSmallOld.isSourceFrame_of_isCutSourceData (h𝒳 := h𝒳) (𝔟 := 𝔟) (hL := hL) (a₁ := a₁) (hCL.symm ▸ hch) ha₁.le he hY hr (hr₁.trans ((min_le_right _ _).trans (min_le_right _ _))) H hF hconf hXY
    (J' := fun μ x ↦ (θ x : ℂ) • current (C.spacing 0 : ℂ) 𝔟.hG (expMul (C.spacing 0 : ℂ) A V) μ x + (1 - θ x : ℂ) • J₂ μ x) fun x hx μ ↦ hentry (μ, x) (hinner x hx μ)
  have hsize := (hforms hlift hCμ hCL (h𝒳 := h𝒳) (𝔟 := 𝔟) (hL := hL) he hY hXY hXW E.label.hβ hβ hα hr hγ (hr₁.trans ((min_le_right _ _).trans (min_le_left _ _))) (hr₁.trans (min_le_left _ _)) H).of_Ω_subset
    (D' := ℓ.toDomainSeq.reblock E.eW E.eW_le_eM) E.label.hβ fun i ↦ h𝒳.Ω_subset_chainOldΩ i
  have hconf' : EqOnBondsIn (ℓ.fieldSites (ℓ.labelFieldCentre 𝒳 Y₂) s) F.config (expMul (C.spacing 0 : ℂ) A V) := fun b hb ↦ hconf b (bondsIn_mono (fun x hx ↦ mem_inter.2 ⟨hXY hx, mem_union_left _ (hXW hx)⟩) hb)
  replace hsize := hsize.congr (U' := F.config) fun b hb ↦ (hconf' b hb).symm
  have hwM : 3 * C.L ^ E.eW ≤ C.M := by
    have h₁ : 1 * 3 ≤ C.L * (24 + 2 * E.label.RW) := Nat.mul_le_mul C.L_pos (by omega)
    have h₂ := Nat.mul_le_mul_right (C.L ^ E.eW) h₁
    have h₃ : C.L * (24 + 2 * E.label.RW) * C.L ^ E.eW = (24 + 2 * E.label.RW) * C.L ^ E.eW * C.L := by ring
    exact (by rw [one_mul, h₃] at h₂; exact h₂ : 3 * C.L ^ E.eW ≤ (24 + 2 * E.label.RW) * C.L ^ E.eW * C.L).trans hroom
  refine h𝒳.decaysFrom_cubeForce_cutSourceNbhd hL 𝔟.eMc_le_eM E.eW_le_eM hwM hread hY hsh hdef (mul_nonneg hconst (by positivity)) (AreSmallOld.containsWalkCubes_linkSupport E hΩD hRW hroom _ s) hXf (fun b hb ↦ ?_) hsize
    fun x _ hx ↦ AreSmallOld.cutSourceForms_eq_zero he H.isChainCut hx
  have hbX : b.2 ∈ ℓ.fieldSites (ℓ.labelFieldCentre 𝒳 Y₂) s := (mem_bondsIn.1 (innerBondsIn_subset_bondsIn _ hb)).1
  rw [AdF1, hsrc.pairSource_apply H.isChainCut he hbX b.1]
  refine (Ad_inv_Ad (F.gauge b.2) _).trans ((AreSmallOld.secondEntry_cutSourceForms (F := F₂) (b := b) hb).trans ?_)
  simp only [SecondEntryForms.secondEntry, Pi.add_apply]
  rw [Ds2_congr (C.spacing 0 : ℂ) hconf' _ hb, D0_congr (C.spacing 0 : ℂ) hconf' _ (innerBondsIn_subset_bondsIn _ hb)]

end Label

end CoreLean.WilsonLoop
