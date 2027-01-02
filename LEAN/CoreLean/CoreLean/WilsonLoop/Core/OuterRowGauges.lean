module

public import CoreLean.WilsonLoop.Core.OuterRowGeometry
public import CoreLean.WilsonLoop.Core.OuterRowRadii
public import CoreLean.WilsonLoop.Core.OuterStageRows
public import CoreLean.WilsonLoop.Core.OuterSurfaceRows

/-!
# The gauges of the components for the third configuration

Core, the proof of `prop:third-configuration`: the comparisons in the single components are put together to one transformation, since the components are disjoint.

* `forSmall_stageGauge`: the transformation in the interiors of the components, with the rows of the bonds of the stages.
* `forSmall_surfaceGauge`: the transformation next to the old region, with the rows of the finer bonds.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Label Cubes Blocks Lattices SeqDom AverageHolo Finset

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

open OperationFamily

/-- **One transformation for the interiors of all components at a point** (Core, `prop:third-configuration`, `prop:chain-excess`): the statement of `forSmall_stageGauge` at every point whose links are close to the real centre, so at the members and at the centre. -/
theorem forSmall_stageGauge_point [ConnectedSpace G.carrier] (B : OperationBase G) {β : OperationConstants G B → ℝ} (hβ : ∀ K, 0 < β K) : ∃ ϑ D : OperationConstants G B → ℝ, (∀ K, 0 < ϑ K) ∧ (∀ K, 0 < D K) ∧ ForSmallOperations B fun {K _ _ _ _ a C n} S ↦ ∀ (L : S.SecondLink) (V : S.PointValues), L.IsPoint V → V.HasSource → V.IsCloseSecond (ϑ K) →
    ∃ gC : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ z, ∃ l ∈ G.lieC, ‖l‖ ≤ D K * (a.ε n + S.Φ.ρ.ρ₀ n) ∧ gC z = expU (Complex.I • l)) ∧
      (∀ X ∈ S.ξ.treated, (C.pi S.n S.ℓ.ord_le).unionSites X ⊆ S.D.Y₁ → ∀ z ∈ S.ℓ.componentInterior X, (S.A.h𝒳.chainOldSeq S.A.hL).toDomSeq.sc z ≤ S.ℓ.toDomainSeq.toDomSeq.sc z + 1 → ∃ l ∈ G.lieC, ‖l‖ ≤ B.L * (β K * S.labelProfile z + D K * a.ε n) ∧ gC z = expU (Complex.I • l)) ∧
      ∀ X ∈ S.ξ.treated, (C.pi S.n S.ℓ.ord_le).unionSites X ⊆ S.D.Y₁ → ∀ m (hm : S.old + m < S.n), ∀ b ∈ S.ℓ.stageFineBonds S.ops X (S.old + m) hm, b ∈ S.ℓ.toDomainSeq.layerBonds (S.old + m) (hm.trans_le S.ℓ.ord_le).le → b ∈ C.bondsWithin (S.old + m) (hm.trans_le S.ℓ.ord_le).le (S.ℓ.componentInterior X) →
        b ∈ C.bondsWithin (S.old + m) (hm.trans_le S.ℓ.ord_le).le S.outerSites → ∃ Y₀ ∈ G.lieC, ‖Y₀‖ ≤ β K * (2⁻¹ ^ (n - (S.old + m)) * S.Φ.ρ.ρ₀ (S.old + m)) + D K * a.ε n ∧
          S.ℓ.toDomainSeq.linkData (S.centre.pairLabelData S.ops S.ξ.treated V.args S.D.Y₁) V.args.form₁ V.config₂ (S.old + m) b.1 b.2 =
            expU (Complex.I • Y₀) * (C.complexAverages V.config₂ (S.old + m)).gauge (fun y ↦ gC ((C.cells (S.old + m) (hm.trans_le S.ℓ.ord_le).le).centre y)) b.1 b.2 := by
  classical
  obtain ⟨ϑ, D, hϑ, hD, H⟩ := forSmall_stageRows_point B hβ
  refine ⟨ϑ, D, hϑ, hD, ((H.and (forSmall_threshold_pos B))).mono ?_⟩
  intro K T f c' ϖ' a C n S ⟨Hs, hε₀⟩ L V hpt hV hcl
  have hCL : C.L = B.L := S.hCL
  have hρ₀ : ∀ i, 0 ≤ S.Φ.ρ.ρ₀ i := S.hΦ.valid.ρ₀_nonneg
  have hBL : (0 : ℝ) < B.L := by
    rw [← hCL]
    exact_mod_cast C.L_pos
  have hY₁₂ : S.D.Y₁ ⊆ S.Y₂ := by
    obtain ⟨hD₁, hD₁₂, -⟩ := (S.hv.geometry).outerStageDomains (D := S.D) (S.h𝒟 S.D S.hD).1
    exact hD₁.le.trans hD₁₂
  choose! g hg hrow using Hs L V hpt hV hcl
  -- the component of a site is unique
  obtain ⟨gC, hgC⟩ : ∃ gC : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, gC = fun z ↦ if h : ∃ X, X ∈ S.ξ.treated ∧ (C.pi S.n S.ℓ.ord_le).unionSites X ⊆ S.D.Y₁ ∧ z ∈ S.ℓ.componentInterior X then g h.choose z else 1 := ⟨_, rfl⟩
  have hin {X : Finset (C.pi S.n S.ℓ.ord_le).Idx} (hX : X ∈ S.ξ.treated) (hXY : (C.pi S.n S.ℓ.ord_le).unionSites X ⊆ S.D.Y₁) {z : Site C.size} (hz : z ∈ S.ℓ.componentInterior X) : gC z = g X z := by
    have h : ∃ X, X ∈ S.ξ.treated ∧ (C.pi S.n S.ℓ.ord_le).unionSites X ⊆ S.D.Y₁ ∧ z ∈ S.ℓ.componentInterior X := ⟨X, hX, hXY, hz⟩
    have e : h.choose = X := by
      by_contra hne
      exact disjoint_left.1 (IsSmallOld.disjoint_unionSites (S.A.h𝒳 _ h.choose_spec.1) (S.A.h𝒳 X hX) hne) (componentInterior_subset _ h.choose_spec.2.2) (componentInterior_subset X hz)
    rw [hgC]
    simp only [dite_eq_left h, e]
  refine ⟨gC, fun z ↦ ?_, fun X hX hXY z hz hsc ↦ ?_, fun X hX hXY m hm b hbf hbℓ hbX hbW ↦ ?_⟩
  · by_cases h : ∃ X, X ∈ S.ξ.treated ∧ (C.pi S.n S.ℓ.ord_le).unionSites X ⊆ S.D.Y₁ ∧ z ∈ S.ℓ.componentInterior X
    · obtain ⟨X, hX, hXY, hz⟩ := h
      obtain ⟨l, hl, hln, e, -⟩ := hg X hX (hXY.trans hY₁₂) z
      exact ⟨l, hl, hln, (hin hX hXY hz).trans e⟩
    · refine ⟨0, (G.lieCSubmodule B.hG).zero_mem, ?_, ?_⟩
      · rw [norm_zero]
        exact mul_nonneg (hD K).le (add_nonneg hε₀.le (hρ₀ n))
      · rw [hgC, smul_zero, expU_zero]
        exact dite_eq_right h
  · obtain ⟨l, hl, -, e, hlz⟩ := hg X hX (hXY.trans hY₁₂) z
    refine ⟨l, hl, ?_, (hin hX hXY hz).trans e⟩
    have h := hlz hz
    have hpos : 0 < (S.A.h𝒳.chainOldSeq S.A.hL).spacingAt z := C.spacing_pos _
    have hle : (S.A.h𝒳.chainOldSeq S.A.hL).spacingAt z ≤ B.L * S.ℓ.toDomainSeq.spacingAt z := by
      have h₁ := C.toScales.spacing_monotone hsc
      rw [C.toScales.spacing_succ] at h₁
      rw [← hCL]
      exact h₁
    have hr : 1 ≤ B.L * (S.ℓ.toDomainSeq.spacingAt z / (S.A.h𝒳.chainOldSeq S.A.hL).spacingAt z) := by
      rw [← mul_div_assoc, one_le_div hpos]
      exact hle
    calc ‖l‖ ≤ B.L * (S.ℓ.toDomainSeq.spacingAt z / (S.A.h𝒳.chainOldSeq S.A.hL).spacingAt z) * ‖l‖ := le_mul_of_one_le_left (norm_nonneg _) hr
      _ = B.L * (S.ℓ.toDomainSeq.spacingAt z / (S.A.h𝒳.chainOldSeq S.A.hL).spacingAt z * ‖l‖) := mul_assoc _ _ _
      _ ≤ B.L * (β K * S.labelProfile z + D K * a.ε n) := mul_le_mul_of_nonneg_left h hBL.le
  · obtain ⟨Y₀, hY₀, hY₀n, e⟩ := hrow X hX (hXY.trans hY₁₂) m hm b hbf hbℓ hbX (Scales.bondsWithin_mono (Finset.inter_subset_inter_right hY₁₂) hbW)
    refine ⟨Y₀, hY₀, hY₀n, ?_⟩
    obtain ⟨hx₁, hx₂⟩ := Scales.mem_bondsWithin.1 hbX
    obtain ⟨hw₁, hw₂⟩ := Scales.mem_bondsWithin.1 hbW
    have hout {x : Site C.size} (hx : x ∈ S.outerSites) : x ∉ S.ℓ.chainNbhd S.ops (S.ℓ.componentsIn S.ξ.treated S.D.Y₁) 1 := fun h ↦ by
      obtain ⟨X', hX', hxX'⟩ := mem_chainNbhd.1 h
      exact mem_compl.1 (mem_inter.1 (mem_inter.1 hx).2).1 (mem_chainNbhd.2 ⟨X', (mem_componentsIn.1 hX').1, oldNbhd_mono (by norm_num) hxX'⟩)
    have hF : b ∉ C.bondsMeeting (S.old + m) (hm.trans_le S.ℓ.ord_le).le (S.ℓ.chainNbhd S.ops (S.ℓ.componentsIn S.ξ.treated S.D.Y₁) 1) := fun h ↦ (Scales.mem_bondsMeeting.1 h).elim (hout hw₁) (hout hw₂)
    rw [DomainSeq.linkData_of_mem _ hbℓ, ChainCentre.pairLabelData, S.A.h𝒳.gluedLabelData_of_mem_componentInterior (mem_componentsIn.2 ⟨hX, hXY⟩) hF hbX]
    exact e.trans (congrArg₂ (fun u v ↦ expU (Complex.I • Y₀) * (u * C.complexAverages V.config₂ (S.old + m) b.1 b.2 * v⁻¹)) (hin hX hXY hx₁).symm (hin hX hXY hx₂).symm)

/-- **One transformation for the interiors of all components** (Core, the proof of `prop:third-configuration`, "In a component"): it differs from `1` by at most `D(ε_n + ρ_{0,n})`, by at most `L(β2^{-(n-m)}ρ_{0,m} + Dε_n)` at a site of the layer `m` of the label at which the old sequence is at most one layer higher, and it carries the averages
of the second configuration on the bonds of the stages into the data of the third link, up to rows of the size `β2^{-(n-j)}ρ_{0,j} + Dε_n`. -/
theorem forSmall_stageGauge [ConnectedSpace G.carrier] (B : OperationBase G) {β : OperationConstants G B → ℝ} (hβ : ∀ K, 0 < β K) : ∃ D : OperationConstants G B → ℝ, (∀ K, 0 < D K) ∧ ForSmallOperations B fun {K _ _ _ _ a C n} S ↦ S.SecondLink →
    ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∃ gC : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ z, ∃ l ∈ G.lieC, ‖l‖ ≤ D K * (a.ε n + S.Φ.ρ.ρ₀ n) ∧ gC z = expU (Complex.I • l)) ∧
      (∀ X ∈ S.ξ.treated, (C.pi S.n S.ℓ.ord_le).unionSites X ⊆ S.D.Y₁ → ∀ z ∈ S.ℓ.componentInterior X, (S.A.h𝒳.chainOldSeq S.A.hL).toDomSeq.sc z ≤ S.ℓ.toDomainSeq.toDomSeq.sc z + 1 → ∃ l ∈ G.lieC, ‖l‖ ≤ B.L * (β K * S.labelProfile z + D K * a.ε n) ∧ gC z = expU (Complex.I • l)) ∧
      ∀ X ∈ S.ξ.treated, (C.pi S.n S.ℓ.ord_le).unionSites X ⊆ S.D.Y₁ → ∀ m (hm : S.old + m < S.n), ∀ b ∈ S.ℓ.stageFineBonds S.ops X (S.old + m) hm, b ∈ S.ℓ.toDomainSeq.layerBonds (S.old + m) (hm.trans_le S.ℓ.ord_le).le → b ∈ C.bondsWithin (S.old + m) (hm.trans_le S.ℓ.ord_le).le (S.ℓ.componentInterior X) →
        b ∈ C.bondsWithin (S.old + m) (hm.trans_le S.ℓ.ord_le).le S.outerSites → ∃ Y₀ ∈ G.lieC, ‖Y₀‖ ≤ β K * (2⁻¹ ^ (n - (S.old + m)) * S.Φ.ρ.ρ₀ (S.old + m)) + D K * a.ε n ∧
          S.ℓ.toDomainSeq.linkData (S.centre.pairLabelData S.ops S.ξ.treated (S.args (y * Complex.I)) S.D.Y₁) (S.args (y * Complex.I)).form₁ (S.config₂ (y * Complex.I)) (S.old + m) b.1 b.2 =
            expU (Complex.I • Y₀) * (C.complexAverages (S.config₂ (y * Complex.I)) (S.old + m)).gauge (fun y ↦ gC ((C.cells (S.old + m) (hm.trans_le S.ℓ.ord_le).le).centre y)) b.1 b.2 := by
  obtain ⟨ϑ, D, hϑ, hD, H⟩ := forSmall_stageGauge_point B hβ
  refine ⟨D, hD, ((H.and (forSmall_hasSource B)).and (forSmall_isCloseSecond_member B hϑ)).mono ?_⟩
  intro K T f c' ϖ' a C n S ⟨⟨H, hS⟩, hC⟩ L y hy
  exact H L (L.member (y * Complex.I)) (L.isPoint_member hy) ((hS L).1 y hy) (hC L y hy)

/-- **One transformation next to the old region at a point** (Core, `prop:third-configuration`, `prop:chain-excess`): the statement of `forSmall_surfaceGauge` at every point whose links are close to the real centre, so at the members and at the centre. -/
theorem forSmall_surfaceGauge_point [ConnectedSpace G.carrier] (B : OperationBase G) {β : OperationConstants G B → ℝ} (hβ : ∀ K, 0 < β K) : ∃ ϑ D : OperationConstants G B → ℝ, (∀ K, 0 < ϑ K) ∧ (∀ K, 0 < D K) ∧ ForSmallOperations B fun {K _ _ _ _ a C n} S ↦ ∀ (L : S.SecondLink) (V : S.PointValues), L.IsPoint V → V.HasSource → V.IsClose (ϑ K) →
    ∃ gs : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ,
      (∀ z ∈ S.outerSites, z ∈ siteNbhd (S.ℓ.chainNbhd S.ops S.ξ.treated 2) (5 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old)) → SmallFieldBlocks.bc (S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL S.Y₂).toDomSeq z = z →
        ∃ l ∈ G.lieC, ‖l‖ ≤ β K * (2⁻¹ ^ (n - S.old) * S.Φ.ρ.ρ₀ S.old) + D K * a.ε n ∧ gs z = expU (Complex.I • l)) ∧
      ∀ i (hi : i ≤ C.k), i < S.old → ∀ b ∈ C.bondsWithin i hi S.outerSites, b ∈ C.bondsWithin i hi (siteNbhd (S.ℓ.chainNbhd S.ops S.ξ.treated 2) (5 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old))) →
        ∃ Y₀ ∈ G.lieC, ‖Y₀‖ ≤ β K * (2⁻¹ ^ (n - i) * S.Φ.ρ.ρ₀ i) + D K * a.ε n ∧
          C.complexAverages V.config₁ i b.1 b.2 = expU (Complex.I • Y₀) * (C.complexAverages V.config₂ i).gauge (fun y ↦ gs ((C.cells i hi).centre y)) b.1 b.2 := by
  classical
  obtain ⟨ϑ, D, hϑ, hD, H⟩ := forSmall_surfaceRows_point B hβ
  refine ⟨ϑ, D, hϑ, hD, H.mono ?_⟩
  intro K T f c' ϖ' a C n S Hs L V hpt hV hcl
  have hltn : S.old < S.n := S.lt
  have hg : S.A.IsPieceGeometry := S.hv.geometry
  have hpst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  obtain ⟨hD₁, -⟩ := hg.outerStageDomains (D := S.D) hpst
  have hYX : ∀ X ∈ S.ξ.treated, ((C.pi S.n S.ℓ.ord_le).unionSites X ∩ S.D.Y₁).Nonempty → (C.pi S.n S.ℓ.ord_le).unionSites X ⊆ S.D.Y₁ := by rw [hD₁]; exact hg.outerPieceSaturated
  choose! g hgs hrow using Hs L V hpt hV hcl
  obtain ⟨gs, hgs'⟩ : ∃ gs : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, gs = fun z ↦ if h : ∃ X, X ∈ S.ξ.treated ∧ (C.pi S.n S.ℓ.ord_le).unionSites X ⊆ S.D.Y₁ ∧ z ∈ (C.pi S.n S.ℓ.ord_le).unionSites X then g h.choose z else 1 := ⟨_, rfl⟩
  have hin {X : Finset (C.pi S.n S.ℓ.ord_le).Idx} (hX : X ∈ S.ξ.treated) (hXY : (C.pi S.n S.ℓ.ord_le).unionSites X ⊆ S.D.Y₁) {z : Site C.size} (hz : z ∈ (C.pi S.n S.ℓ.ord_le).unionSites X) : gs z = g X z := by
    have h : ∃ X, X ∈ S.ξ.treated ∧ (C.pi S.n S.ℓ.ord_le).unionSites X ⊆ S.D.Y₁ ∧ z ∈ (C.pi S.n S.ℓ.ord_le).unionSites X := ⟨X, hX, hXY, hz⟩
    have e : h.choose = X := by
      by_contra hne
      exact disjoint_left.1 (IsSmallOld.disjoint_unionSites (S.A.h𝒳 _ h.choose_spec.1) (S.A.h𝒳 X hX) hne) h.choose_spec.2.2 hz
    rw [hgs']
    simp only [dite_eq_left h, e]
  -- a site next to the old region lies in the box of a component
  have hbox {z : Site C.size} (hz : z ∈ S.outerSites) (hzn : z ∈ siteNbhd (S.ℓ.chainNbhd S.ops S.ξ.treated 2) (5 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old))) : ∃ X, X ∈ S.ξ.treated ∧ (C.pi S.n S.ℓ.ord_le).unionSites X ⊆ S.D.Y₁ ∧ z ∈ S.ℓ.treatedBox S.ops X := by
    obtain ⟨X, hX, hzX⟩ := mem_chainNbhd.1 (S.A.h𝒳.siteNbhd_chainNbhd_subset_chainNbhd S.A.hL S.A.𝔫.eMc_add_two_le (siteNbhd_mono subset_rfl (Nat.mul_le_mul_right _ (by norm_num : 5 ≤ 9)) hzn))
    have hzX' := (S.A.h𝒳 X hX).oldNbhd_subset_unionSites le_rfl (S.A.h𝒳 X hX).oldOrder_lt (by norm_num) hzX
    exact ⟨X, hX, hYX X hX ⟨z, mem_inter.2 ⟨hzX', (mem_inter.1 hz).1⟩⟩, (S.A.h𝒳 X hX).oldNbhd_oldOrder_three_subset_treatedBox hzX⟩
  have hout {z : Site C.size} (hz : z ∈ S.outerSites) : z ∉ S.ℓ.chainNbhd S.ops S.ξ.treated 2 := mem_compl.1 (mem_inter.1 (mem_inter.1 hz).2).1
  refine ⟨gs, fun z hz hzn hbc ↦ ?_, fun i hi hih b hbW hbn ↦ ?_⟩
  · obtain ⟨X, hX, hXY, hzB⟩ := hbox hz hzn
    have hzX : z ∈ (C.pi S.n S.ℓ.ord_le).unionSites X := (S.A.h𝒳 X hX).treatedBox_subset_unionSites hzB
    rw [hin hX hXY hzX]
    exact hgs X hX hXY z (mem_sdiff.2 ⟨hzX, hout hz⟩) hzn hbc
  · obtain ⟨hw₁, hw₂⟩ := Scales.mem_bondsWithin.1 hbW
    obtain ⟨X, hX, hXY, hzB⟩ := hbox hw₁ (Scales.mem_bondsWithin.1 hbn).1
    have hx₁ : (C.cells i hi).centre b.2 ∈ (C.pi S.n S.ℓ.ord_le).unionSites X := (S.A.h𝒳 X hX).treatedBox_subset_unionSites hzB
    have hx₂ : (C.cells i hi).centre (b.2 + unit _ b.1) ∈ (C.pi S.n S.ℓ.ord_le).unionSites X := by
      by_contra h
      have h₁ : 10 * (C.M * C.R S.n * C.L ^ S.n) ≤ dinf ((C.cells i hi).centre b.2) ((C.cells i hi).centre (b.2 + unit _ b.1)) - 1 := (S.A.h𝒳 X hX).distGE_treatedBox_compl _ hzB _ (mem_compl.2 h)
      have h₂ : dinf ((C.cells i hi).centre b.2) ((C.cells i hi).centre (b.2 + unit _ b.1)) ≤ C.L ^ i := (C.cells i hi).dinf_centre_add_unit_le b.2 b.1
      have h₃ : C.L ^ i ≤ C.L ^ S.n := Nat.pow_le_pow_right C.L_pos (hih.trans hltn).le
      have h₄ : 1 * C.L ^ S.n ≤ C.M * C.R S.n * C.L ^ S.n := Nat.mul_le_mul_right _ (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _))
      have h₅ : 0 < C.L ^ S.n := pow_pos C.L_pos _
      omega
    obtain ⟨Y₀, hY₀, hY₀n, e⟩ := hrow X hX hXY i hi hih b (Scales.mem_bondsWithin.2 ⟨mem_sdiff.2 ⟨hx₁, hout hw₁⟩, mem_sdiff.2 ⟨hx₂, hout hw₂⟩⟩) hbn
    refine ⟨Y₀, hY₀, hY₀n, ?_⟩
    exact e.trans (congrArg₂ (fun u v ↦ expU (Complex.I • Y₀) * (u * C.complexAverages V.config₂ i b.1 b.2 * v⁻¹)) (hin hX hXY hx₁).symm (hin hX hXY hx₂).symm)

/-- **One transformation next to the old region** (Core, the proof of `prop:third-configuration`, "Next to `𝒲₂`"): at the sites which are their own block centres it differs from `1` by at most `β2^{-(n-h)}ρ_{0,h} + Dε_n`, and it carries the averages of the second configuration on the bonds of the layers `i < h` into those of the third one, up to rows
of the size `β2^{-(n-i)}ρ_{0,i} + Dε_n`. -/
theorem forSmall_surfaceGauge [ConnectedSpace G.carrier] (B : OperationBase G) {β : OperationConstants G B → ℝ} (hβ : ∀ K, 0 < β K) : ∃ D : OperationConstants G B → ℝ, (∀ K, 0 < D K) ∧ ForSmallOperations B fun {K _ _ _ _ a C n} S ↦ S.ThirdLink →
    ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∃ gs : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ,
      (∀ z ∈ S.outerSites, z ∈ siteNbhd (S.ℓ.chainNbhd S.ops S.ξ.treated 2) (5 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old)) → SmallFieldBlocks.bc (S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL S.Y₂).toDomSeq z = z →
        ∃ l ∈ G.lieC, ‖l‖ ≤ β K * (2⁻¹ ^ (n - S.old) * S.Φ.ρ.ρ₀ S.old) + D K * a.ε n ∧ gs z = expU (Complex.I • l)) ∧
      ∀ i (hi : i ≤ C.k), i < S.old → ∀ b ∈ C.bondsWithin i hi S.outerSites, b ∈ C.bondsWithin i hi (siteNbhd (S.ℓ.chainNbhd S.ops S.ξ.treated 2) (5 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old))) →
        ∃ Y₀ ∈ G.lieC, ‖Y₀‖ ≤ β K * (2⁻¹ ^ (n - i) * S.Φ.ρ.ρ₀ i) + D K * a.ε n ∧
          C.complexAverages (S.config₁ (y * Complex.I)) i b.1 b.2 = expU (Complex.I • Y₀) * (C.complexAverages (S.config₂ (y * Complex.I)) i).gauge (fun y ↦ gs ((C.cells i hi).centre y)) b.1 b.2 := by
  obtain ⟨ϑ, D, hϑ, hD, H⟩ := forSmall_surfaceGauge_point B hβ
  refine ⟨D, hD, ((H.and (forSmall_hasSource B)).and (forSmall_isClose_member B hϑ)).mono ?_⟩
  intro K T f c' ϖ' a C n S ⟨⟨H, hS⟩, hC⟩ L y hy
  exact H L.toSecondLink (L.toSecondLink.member (y * Complex.I)) (L.toSecondLink.isPoint_member hy) ((hS L.toSecondLink).1 y hy) (hC L y hy)

end CoreLean.WilsonLoop

end
