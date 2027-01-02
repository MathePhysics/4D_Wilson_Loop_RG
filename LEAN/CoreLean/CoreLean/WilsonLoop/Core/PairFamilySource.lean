module

public import CoreLean.WilsonLoop.Core.CutSourceHolomorphic
public import CoreLean.WilsonLoop.Core.GluedPairSource
public import CoreLean.WilsonLoop.Core.ParameterFieldComponents

/-!
# The pair of the third field along a family of second configurations

Core, `def:chain-fields`, `prop:chain-membership`(iii): the pair `(𝐔, 𝐉)` of the third field is `c₂` outside `𝒲₂` and `U₂` in `𝒲₂`. Where the walks of the field read it, the pair and the source are holomorphic along a family of second configurations `c₂` which is holomorphic in `Y₂ ∩ 𝒴 ∩ W'`.

## Main statements

* `DomainSeq.IsSmallCubeSource.congr_parameters`: the smallness of the data does not depend on the parameters in the centre of the field.
* `Label.AreSmallOld.siteNbhd_subset_linkSupport_of_mem_enl`: the cubes of the walks lie in `W'` with the neighbours of their sites.
* `Label.AreSmallOld.analyticAt_cutPairConfig`, `analyticAt_cutPairEntry`: **the pair is holomorphic**.
* `Label.AreSmallOld.exists_analyticAt_smoothPairSource`: **the source is holomorphic on `Y₂`**.
-/

@[expose] public section

open Filter Finset
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceIndex WalkFamilies WalkBridge WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The smallness of the data does not depend on the parameters in the centre** (Core, `def:parameter-operators`(i), `prop:parameter-field`(vii)): only the cubes outside the centre `A₀` carry parameters. -/
theorem DomainSeq.IsSmallCubeSource.congr_parameters {C : CubeSystem} {e R n : ℕ} {he : e ≤ C.mT} [NeZero R] {D : DomainSeq C.toScales e he R} {hn : n ≤ C.k} {κ : ℝ} {hG : G.LieInput} {E : ParameterFamilies D.toSeqDom hG C.eM n κ} {A₀ : Finset (C.pi n hn).Idx} {s s' : (C.pi n hn).Idx → ℂ} {F : PairFrame N C.size} {a : ℝ}
    {𝔧 : Form1 N C.size} {𝔟 : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ} (h : D.IsSmallCubeSource E A₀ s F a 𝔧 𝔟) (hs : ∀ i ∉ A₀, s i = s' i) : D.IsSmallCubeSource E A₀ s' F a 𝔧 𝔟 := by
  have hp : ∀ c ∈ D.torusCubes (CubeSystem.parameterCubes A₀ s), D.torusParameters s c = D.torusParameters s' c := fun c hc ↦ hs _ (DomainSeq.gridIndex_notMem_of_mem_torusCubes (D := D) hc)
  have hσ : CubeSystem.parameterCubes A₀ s = CubeSystem.parameterCubes A₀ s' := CubeSystem.parameterCubes_congr hs
  have hf : E.force (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s)) (D.torusParameters s) (F.toQuad D) (AdF1 (F.toGauge D)⁻¹ (Form1.cast D.size_eq_N0 𝔧)) =
      E.force (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s)) (D.torusParameters s') (F.toQuad D) (AdF1 (F.toGauge D)⁻¹ (Form1.cast D.size_eq_N0 𝔧)) := by
    simp only [ParameterFamilies.force, ParameterFamilies.operators, ParameterFamilies.extendParam_congr hp]
  have h₁ : E.IsSmallSource (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s)) (D.torusParameters s') (F.toQuad D) a (AdF1 (F.toGauge D)⁻¹ (Form1.cast D.size_eq_N0 𝔧)) (ParameterFamilies.gaugeRow (F.toGauge D)⁻¹ 𝔟) :=
    ⟨h.mem, by rw [← hf]; exact h.le⟩
  rw [hσ] at h₁
  exact h₁

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳} {hL : 28 ≤ C.L} {𝔟 : BoundaryParams C G} {κ : ℝ} {Y₂ : Finset (C.pi n ℓ.ord_le).Idx}

/-- **The cubes of the walks of the third field lie in `W'` with the neighbours of their sites** (Core, `def:support`, the convention after `def:chain-fields`): a neighbour of a site of `□̃^{r+9}` lies in `□̃^{r+10}`, and the walks of the radius `R_W + 1` stay in `W'`. -/
theorem siteNbhd_subset_linkSupport_of_mem_enl (E : ChainFamilies h𝒳 hL 𝔟 κ) (hΩD : E.label.ΩD = ℓ.supportDomain) (hroom : (24 + 2 * (E.label.RW + 1)) * C.L ^ E.eW * C.L ≤ C.L ^ C.eM)
    {q : WalkFamilies.Cube (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).toSeqDom E.label.hM E.label.hR} (hq : (toDomainsDirichlet (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).toSeqDom E.label.hM E.label.hR E.label.hD).InD q) {r : ℕ} (hr : r ≤ E.label.RW)
    {x : Site (SequenceAverages.N0 (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).toSeqDom)} (hx : x ∈ enl q (r + 9)) : siteNbhd {x.cast (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).size_eq_N0.symm} 1 ⊆ ℓ.linkSupport := by
  have hwalk : IsWalkSupport ℓ.toDomainSeq.toSeqDom n E.eW (E.label.RW + 1) E.label.ΩD {x | x.cast ℓ.toDomainSeq.size_eq_N0.symm ∈ siteNbhd ℓ.support (C.L ^ C.eM)} := by
    rw [hΩD]
    exact ℓ.isWalkSupport_siteNbhd_support ℓ.toDomainSeq subset_rfl ℓ.walkDomain_subset_support hroom
  have hempty : ∀ j, n < j → ℓ.toDomainSeq.toSeqDom.Ω j = ∅ := fun j hj ↦ by
    change C.toTorus (ℓ.Ω j) = ∅
    rw [ℓ.Ω_of_lt j hj, Scales.toTorus_empty]
  intro z hz
  refine ℓ.siteNbhd_support_subset_linkSupport le_rfl ?_
  have hzx : Blocks.dinf z (x.cast (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).size_eq_N0.symm) ≤ 1 := by simpa [mem_siteNbhd] using hz
  obtain ⟨w, rfl⟩ : ∃ w : Site (SequenceAverages.N0 (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).toSeqDom), w.cast (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).size_eq_N0.symm = z := Site.cast_surjective (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).size_eq_N0.symm z
  rw [Blocks.dinf_cast] at hzx
  have hw : w ∈ enl q (r + 1 + 9) := by
    have h₁ : dist ((ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).toSeqDom.ef x) (cubeC E.label.hM E.label.hR (q := q)) ≤ (((r + 9 : ℕ) : ℝ) + 1) * sM (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).toSeqDom q.1 := hx
    have h₂ : dist ((ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).toSeqDom.ef w) ((ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).toSeqDom.ef x) = (Blocks.dinf w x : ℝ) * SequenceAverages.a0 (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).toSeqDom := WalkFamilies.dist_ef_eq (S := (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).toSeqDom) w x
    have h₃ : 12 * SequenceAverages.a0 (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).toSeqDom ≤ sM (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).toSeqDom q.1 := WalkFamilies.a0_le_sM (S := (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).toSeqDom) q.1 E.label.hM
    have h₄ : 0 < SequenceAverages.a0 (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).toSeqDom := SequenceAverages.a0_pos (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).toSeqDom
    have h₅ : ((Blocks.dinf w x : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hzx
    have h₆ : ((Blocks.dinf w x : ℕ) : ℝ) * SequenceAverages.a0 (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).toSeqDom ≤ 1 * SequenceAverages.a0 (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).toSeqDom := mul_le_mul_of_nonneg_right h₅ h₄.le
    have h₇ : dist ((ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).toSeqDom.ef w) (cubeC E.label.hM E.label.hR (q := q)) ≤ dist ((ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).toSeqDom.ef w) ((ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).toSeqDom.ef x) + dist ((ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).toSeqDom.ef x) (cubeC E.label.hM E.label.hR (q := q)) := dist_triangle ((ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).toSeqDom.ef w) ((ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).toSeqDom.ef x) (cubeC E.label.hM E.label.hR (q := q))
    change dist ((ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).toSeqDom.ef w) (cubeC E.label.hM E.label.hR (q := q)) ≤ (((r + 1 + 9 : ℕ) : ℝ) + 1) * sM (ℓ.toDomainSeq.reblock E.eW E.eW_le_eM).toSeqDom q.1
    push_cast at h₁ ⊢
    linarith only [h₁, h₂, h₃, h₄, h₆, h₇]
  exact hwalk.mem_of_mem_enl E.eW_le_eM hempty E.label.hD hq (Nat.succ_le_succ hr) hw

omit [NeZero N] in
/-- **The configuration of the pair is holomorphic** along a family of second configurations (Core, `def:chain-fields`), on the bonds of a set `X` of sites with both ends in `W' ∪ 𝒲₂`, if `c₂` is holomorphic on the bonds of `X ∩ 𝒴 ∩ W'`. -/
theorem analyticAt_cutPairConfig {𝓔 : Type*} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔] {X : Finset (Site C.size)} {c₂ : 𝓔 → Config N C.size} {U₂ : Config N C.size} {z₀ : 𝓔} (hc : ∀ b ∈ bondsIn (X ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)), AnalyticAt ℂ (fun z ↦ (c₂ z b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) z₀)
    {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn (X ∩ (ℓ.linkSupport ∪ ℓ.chainNbhd P 𝒳 2))) : AnalyticAt ℂ (fun z ↦ (ℓ.cutPairConfig P 𝒳 (c₂ z) U₂ b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) z₀ := by
  obtain ⟨h₁, h₂⟩ : b.2 ∈ X ∩ (ℓ.linkSupport ∪ ℓ.chainNbhd P 𝒳 2) ∧ b.2 + unit _ b.1 ∈ X ∩ (ℓ.linkSupport ∪ ℓ.chainNbhd P 𝒳 2) := mem_bondsIn.1 hb
  by_cases hbY : (b.1, b.2) ∈ bondsIn (ℓ.chainOuterRegion P 𝒳)
  · obtain ⟨h₃, h₄⟩ : b.2 ∈ ℓ.chainOuterRegion P 𝒳 ∧ b.2 + unit _ b.1 ∈ ℓ.chainOuterRegion P 𝒳 := mem_bondsIn.1 hbY
    have hsub {x : Site C.size} (hx : x ∈ X ∩ (ℓ.linkSupport ∪ ℓ.chainNbhd P 𝒳 2)) (hxY : x ∈ ℓ.chainOuterRegion P 𝒳) : x ∈ X ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport) :=
      mem_inter.2 ⟨(mem_inter.1 hx).1, mem_inter.2 ⟨hxY, (mem_union.1 (mem_inter.1 hx).2).resolve_right (mem_compl.1 hxY)⟩⟩
    have e : (fun z ↦ (ℓ.cutPairConfig P 𝒳 (c₂ z) U₂ b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) = fun z ↦ (c₂ z b.1 b.2 : Matrix (Fin N) (Fin N) ℂ) := funext fun z ↦ congrArg Units.val (ite_eq_left hbY)
    rw [e]
    exact hc b (mem_bondsIn.2 ⟨hsub h₁ h₃, hsub h₂ h₄⟩)
  · have e : (fun z ↦ (ℓ.cutPairConfig P 𝒳 (c₂ z) U₂ b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) = fun _ ↦ (U₂ b.1 b.2 : Matrix (Fin N) (Fin N) ℂ) := funext fun z ↦ congrArg Units.val (ite_eq_right hbY)
    rw [e]
    exact analyticAt_const

/-- **The second entry of the pair is holomorphic** along a family of second configurations (Core, `def:chain-fields`), at an inner bond of `X` whose neighbours lie in `W' ∪ 𝒲₂`: within `5M_c a_h` of `𝒲₂` the function `θ` is `1`, and beyond the current of `c₂` is read in `𝒴` only. -/
theorem analyticAt_cutPairEntry {𝓔 : Type*} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔] {hG : G.LieInput} {eMc : ℕ} {X : Finset (Site C.size)} {c₂ : 𝓔 → Config N C.size} {U₂ : Config N C.size} {z₀ : 𝓔} (hc : ∀ b ∈ bondsIn (X ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)), AnalyticAt ℂ (fun z ↦ (c₂ z b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) z₀)
    {b : Fin 4 × Site C.size} (hb : b ∈ innerBondsIn X) (hbT : siteNbhd {b.2} 1 ⊆ ℓ.linkSupport ∪ ℓ.chainNbhd P 𝒳 2) :
    AnalyticAt ℂ (fun z ↦ ℓ.cutPairEntry P 𝒳 hG (ℓ.chainCutoff P 𝒳 eMc (11 / 2)) (c₂ z) U₂ (current (C.spacing 0 : ℂ) hG (c₂ z)) b.1 b.2) z₀ := by
  have hinter {T : Finset (Site C.size)} (hT : siteNbhd {b.2} 1 ⊆ T) : b ∈ innerBondsIn (X ∩ T) := by
    have h₁ : b ∈ innerBondsIn T := innerBondsIn_mono hT (mk_mem_innerBondsIn_siteNbhd (mem_singleton_self b.2) b.1)
    exact mem_innerBondsIn.2 fun ν hν ↦ ⟨subset_inter (mem_innerBondsIn.1 hb ν hν).1 (mem_innerBondsIn.1 h₁ ν hν).1, subset_inter (mem_innerBondsIn.1 hb ν hν).2 (mem_innerBondsIn.1 h₁ ν hν).2⟩
  have h₁ : AnalyticAt ℂ (fun z ↦ current (C.spacing 0 : ℂ) hG (ℓ.cutPairConfig P 𝒳 (c₂ z) U₂) b.1 b.2) z₀ :=
    analyticAt_current_of_bondsIn (C.spacing 0 : ℂ) hG (W := fun z ↦ ℓ.cutPairConfig P 𝒳 (c₂ z) U₂) (X := X ∩ (ℓ.linkSupport ∪ ℓ.chainNbhd P 𝒳 2)) (fun d hd ↦ analyticAt_cutPairConfig hc hd) (hinter hbT)
  have hρ : 1 ≤ C.L ^ eMc * C.L ^ P.oldOrder n := Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
  by_cases hx : b.2 ∈ siteNbhd (ℓ.chainNbhd P 𝒳 2) (5 * (C.L ^ eMc * C.L ^ P.oldOrder n))
  · have hθ : ℓ.chainCutoff P 𝒳 eMc (11 / 2) b.2 = 1 := chainCutoff_eq_one (k := 5) (by norm_num) hx
    have e : (fun z ↦ ℓ.cutPairEntry P 𝒳 hG (ℓ.chainCutoff P 𝒳 eMc (11 / 2)) (c₂ z) U₂ (current (C.spacing 0 : ℂ) hG (c₂ z)) b.1 b.2) = fun z ↦ current (C.spacing 0 : ℂ) hG (ℓ.cutPairConfig P 𝒳 (c₂ z) U₂) b.1 b.2 := funext fun z ↦ by
      rw [cutPairEntry, hθ, Complex.ofReal_one, one_smul, sub_self, zero_smul, add_zero]
    rw [e]
    exact h₁
  · have hY : siteNbhd {b.2} 1 ⊆ ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport := fun z hz ↦ by
      have hzW : z ∉ ℓ.chainNbhd P 𝒳 2 := fun h ↦ hx (by
        have h₂ : Blocks.dinf z b.2 ≤ 1 := by simpa [mem_siteNbhd] using hz
        exact mem_siteNbhd.2 ⟨z, h, (Blocks.dinf_comm b.2 z).trans_le (h₂.trans (hρ.trans (Nat.le_mul_of_pos_left _ (by norm_num))))⟩)
      exact mem_inter.2 ⟨mem_compl.2 hzW, (mem_union.1 (hbT hz)).resolve_right hzW⟩
    have h₂ : AnalyticAt ℂ (fun z ↦ current (C.spacing 0 : ℂ) hG (c₂ z) b.1 b.2) z₀ := analyticAt_current_of_bondsIn (C.spacing 0 : ℂ) hG (W := c₂) (X := X ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) hc (hinter hY)
    exact (h₁.fun_const_smul (c := (ℓ.chainCutoff P 𝒳 eMc (11 / 2) b.2 : ℂ))).fun_add (h₂.fun_const_smul (c := (1 - ℓ.chainCutoff P 𝒳 eMc (11 / 2) b.2 : ℂ)))

/-- **The source of the third field is holomorphic on `Y₂`** along a family of pairs (Core, `eq:cut-source`, `prop:chain-membership`(iii)): for `L ≥ 3` there is `a > 0`, depending on `G` and `L` only, with the following property. Let a frame of the pair at `z₀` be bounded on `Y₂`, and let its configuration be `e^{ia₀A}` with `a_h‖A‖ ≤ a` near the surface of `𝒲₂`. If the configurations are holomorphic at `z₀` on the bonds of `Y₂` with both ends in `W' ∪ 𝒲₂`, the source is holomorphic at every bond with first end in `Y₂` at which the second entry is. -/
theorem exists_analyticAt_smoothPairSource (G : GaugeGroup N) [CompactSpace G.carrier] {L : ℕ} (hL₃ : 3 ≤ L) :
    ∃ a > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳} {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}, 1 ≤ 𝔟.eMc →
      ∀ {Y₂ : Finset (C.pi n ℓ.ord_le).Idx}, (∀ X ∈ 𝒳, (X ∩ Y₂).Nonempty → X ⊆ Y₂) → ∀ {F₀ : PairFrame N C.size}, F₀.IsBoundedOn G ((C.pi n ℓ.ord_le).unionSites Y₂) →
      (∃ A : Form1 N C.size, ∀ b ∈ bondsIn (ℓ.surfaceSites P 𝒳 Y₂ 𝔟.eMc \ ℓ.chainNbhd P 𝒳 2), F₀.config b.1 b.2 = expMul (C.spacing 0 : ℂ) A 1 b.1 b.2 ∧ C.spacing (P.oldOrder n) * ‖A b.1 b.2‖ ≤ a) →
      ∀ {𝓔 : Type} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔] {U : 𝓔 → Config N C.size} {J : 𝓔 → Form1 N C.size} {z₀ : 𝓔}, U z₀ = F₀.pairConfig →
      (∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.linkSupport ∪ ℓ.chainNbhd P 𝒳 2)), AnalyticAt ℂ (fun z ↦ (U z b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) z₀) →
      ∀ {x : Site C.size} {μ : Fin 4}, x ∈ (C.pi n ℓ.ord_le).unionSites Y₂ → AnalyticAt ℂ (fun z ↦ J z μ x) z₀ → AnalyticAt ℂ (fun z ↦ h𝒳.smoothPairSource 𝔟 hL (U z) (J z) μ x) z₀ := by
  obtain ⟨a, ha, H⟩ : ∃ a > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳} {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}, 1 ≤ 𝔟.eMc →
      ∀ {θ θ₁ : Site C.size → ℝ} {𝓔 : Type} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔] {U : 𝓔 → Config N C.size} {J : 𝓔 → Form1 N C.size} {z₀ : 𝓔} {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {x : Site C.size} {μ : Fin 4},
      (∀ y ∈ siteNbhd {x} (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n), v y ∈ G.lieCStabilizer ∧ ‖(v y : Matrix (Fin N) (Fin N) ℂ)‖ * ‖(((v y)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 16) →
      (∀ c ∈ ℓ.liftBonds P 𝒳 𝔟.eMc outerSeq[h𝒳, hL, 𝔟], x ∈ C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c) → ∃ A : Form1 N C.size, ∀ b ∈ bondsIn (C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c)),
        U z₀ b.1 b.2 = (expMul (C.spacing 0 : ℂ) A 1).gauge v b.1 b.2 ∧ C.spacing (P.oldOrder n) * ‖A b.1 b.2‖ ≤ a) →
      (∀ b ∈ bondsIn (siteNbhd {x} (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n)), AnalyticAt ℂ (fun z ↦ (U z b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) z₀) → AnalyticAt ℂ (fun z ↦ J z μ x) z₀ →
      AnalyticAt ℂ (fun z ↦ h𝒳.pairSource 𝔟 hL θ θ₁ (U z) (J z) μ x) z₀ := exists_analyticAt_pairSource G hL₃ (K := 16) (by norm_num)
  refine ⟨a, ha, fun {C} hCL {n ℓ P 𝒳 h𝒳 𝔟 hL} he {Y₂} hY {F₀} hF hS {𝓔} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔] {U J z₀} hU₀ hUa {x μ} hx hJ ↦ ?_⟩
  by_cases hxW : x ∈ siteNbhd (ℓ.chainNbhd P 𝒳 2) (9 * (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n))
  swap
  · have e : (fun z ↦ h𝒳.smoothPairSource 𝔟 hL (U z) (J z) μ x) = fun _ ↦ 0 := funext fun z ↦ pairSource_apply_eq_zero (h𝒳 := h𝒳) (𝔟 := 𝔟) (hL := hL) (U := U z) (J := J z) isChainCut_chainCutoff he hxW μ
    rw [e]
    exact analyticAt_const
  have hxS : x ∈ ℓ.surfaceSites P 𝒳 Y₂ 𝔟.eMc := mem_inter.2 ⟨hx, hxW⟩
  have hsub : siteNbhd {x} (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n) ⊆ (C.pi n ℓ.ord_le).unionSites Y₂ := h𝒳.siteNbhd_subset_unionSites 𝔟 hL hY hxS
  obtain ⟨A, hA⟩ : ∃ A : Form1 N C.size, ∀ b ∈ bondsIn (ℓ.surfaceSites P 𝒳 Y₂ 𝔟.eMc \ ℓ.chainNbhd P 𝒳 2), F₀.config b.1 b.2 = expMul (C.spacing 0 : ℂ) A 1 b.1 b.2 ∧ C.spacing (P.oldOrder n) * ‖A b.1 b.2‖ ≤ a := hS
  refine H hCL (h𝒳 := h𝒳) (𝔟 := 𝔟) (hL := hL) he (θ := ℓ.chainCutoff P 𝒳 𝔟.eMc (11 / 2)) (θ₁ := ℓ.chainCutoff P 𝒳 𝔟.eMc (15 / 2)) (U := U) (J := J) (z₀ := z₀) (v := F₀.gauge) (x := x) (μ := μ) (fun y hy ↦ ⟨hF.mem_lieCStabilizer y (hsub hy), hF.norm_mul_norm_inv_le (hsub hy)⟩) (fun c hc hxc ↦ ⟨A, fun b hb ↦ ?_⟩) (fun b hb ↦ hUa b ?_) hJ
  · have hcells : C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c) ⊆ ℓ.surfaceSites P 𝒳 Y₂ 𝔟.eMc \ ℓ.chainNbhd P 𝒳 2 := bondCells_subset_surfaceSites (h𝒳 := h𝒳) (𝔟 := 𝔟) (hL := hL) he hY hc hx hxc
    obtain ⟨h₁, h₂⟩ : F₀.config b.1 b.2 = expMul (C.spacing 0 : ℂ) A 1 b.1 b.2 ∧ C.spacing (P.oldOrder n) * ‖A b.1 b.2‖ ≤ a := hA b (bondsIn_mono hcells hb)
    refine ⟨?_, h₂⟩
    rw [hU₀, PairFrame.pairConfig, Config.gauge, Config.gauge, h₁]
  · obtain ⟨h₁, h₂⟩ : b.2 ∈ siteNbhd {x} (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n) ∧ b.2 + unit _ b.1 ∈ siteNbhd {x} (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n) := mem_bondsIn.1 hb
    have hmem {z : Site C.size} (hz : z ∈ siteNbhd {x} (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n)) : z ∈ (C.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.linkSupport ∪ ℓ.chainNbhd P 𝒳 2) := by
      refine mem_inter.2 ⟨hsub hz, ?_⟩
      by_cases hzW : z ∈ ℓ.chainNbhd P 𝒳 2
      · exact mem_union_right _ hzW
      · exact mem_union_left _ (h𝒳.mem_linkSupport_of_near_surfaceSites 𝔟 hL hxS hz hzW)
    exact mem_bondsIn.2 ⟨hmem h₁, hmem h₂⟩

end Label.AreSmallOld

end CoreLean.WilsonLoop

end
