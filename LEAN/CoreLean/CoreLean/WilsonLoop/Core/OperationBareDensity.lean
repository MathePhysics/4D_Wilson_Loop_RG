module

public import CoreLean.WilsonLoop.Core.BareDensity
public import CoreLean.WilsonLoop.Core.OperationRelicSupport
public import CoreLean.WilsonLoop.Core.RHaarBlock
public import CoreLean.WilsonLoop.Core.ROperationNewTerm

/-!
# The density of a component on which an operation does not act

An operation of an order between `h` and `n` does not act on the component which contains the old region `Z` (Core, `BALABAN_CORE.tex`, `lem:untreated-factor`).  Its fields, its density up to a factor
at most one, and its relic terms stay, so that the least constant of the density does not increase.

* `Label.RChoice.TreatsSmallOld.mem_rLabel_relics_iff`: the relic regions in an untreated component are the old ones.
* `ROperationData.relicSup_rNewTerm_le`: the factor `e^Ĉ` of such a region does not increase.
* `ROperationData.bareDensity_rNewTerm_le`: the density without the action at a field of the new term is at most the old one at the field `basePoint` under it.
* `ROperationData.leastMass_bareDensity_rNewTerm_le`: the least constant with a weight.
-/

@[expose] public section

open Finset MeasureTheory

open scoped Matrix.Norms.L2Operator ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid HistoryTests CoreTerm

namespace Label.RChoice.TreatsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {ρ : ℓ.RChoice} {Y : Finset (C.pi n ℓ.ord_le).Idx}

/-- An untreated component does not meet the treated ones. -/
theorem _root_.CoreLean.WilsonLoop.Label.RChoice.disjoint_region (hY : Y ∈ ℓ.largeComponents) (hYt : Y ∉ ρ.treated) : Disjoint ((C.pi n ℓ.ord_le).unionSites Y) ρ.region := by
  refine disjoint_left.2 fun x hx hx' ↦ ?_
  obtain ⟨X, hX, hxX⟩ := ρ.mem_region.1 hx'
  exact disjoint_left.1 (disjoint_unionSites_of_mem_largeComponents hY (ρ.treated_subset hX) fun h ↦ hYt (h ▸ hX)) hx hxX

/-- **The relic regions in an untreated component are the old ones.** -/
theorem _root_.CoreLean.WilsonLoop.Label.RChoice.mem_rLabel_relics_iff (hLR : 27 < C.L * C.R n) (hY : Y ∈ ℓ.largeComponents) (hYt : Y ∉ ρ.treated) {q : ℕ × Finset (Site C.size)}
    (hq : q.2 ⊆ (C.pi n ℓ.ord_le).unionSites Y) : q ∈ (ℓ.rLabel ρ hLR).relics ↔ q ∈ ℓ.relics := by
  have hd := ρ.disjoint_region hY hYt
  rw [mem_rLabel_relics]
  refine ⟨?_, fun h ↦ .inr ⟨h, fun h' ↦ ?_⟩⟩
  · rintro (⟨X, hX, rfl⟩ | h)
    · obtain ⟨x, hx⟩ := unionSites_nonempty.2 (nonempty_of_mem_largeComponents (ρ.treated_subset (mem_sdiff.1 hX).1))
      exact absurd (ρ.mem_region.2 ⟨X, (mem_sdiff.1 hX).1, hx⟩) (disjoint_left.1 hd (hq hx))
    · exact h.1
  · obtain ⟨x, hx⟩ := (ℓ.relic_box q h).nonempty
    exact disjoint_left.1 hd (hq hx) (h' hx)

/-- The bonds of the layer `n` which are bonds of an untreated component are bonds of the layer `n` of the old label. -/
theorem _root_.CoreLean.WilsonLoop.Label.RChoice.componentBonds_inter_layerBonds_subset (hLR : 27 < C.L * C.R n) (hY : Y ∈ ℓ.largeComponents) (hYt : Y ∉ ρ.treated) :
    (ℓ.rLabel ρ hLR).componentBonds Y ∩ (ℓ.rLabel ρ hLR).toDomainSeq.layerBonds n ℓ.ord_le ⊆ ℓ.componentBonds Y ∩ ℓ.toDomainSeq.layerBonds n ℓ.ord_le := by
  intro b hb
  obtain ⟨h1, h2⟩ := mem_inter.1 hb
  obtain ⟨h1, h3⟩ := mem_componentBonds.1 h1
  have hnot : ∀ X ∈ ρ.treated, b ∉ ℓ.regionBonds X := fun X hX hbX ↦ hYt (eq_of_mem_regionBonds (ρ.treated_subset hX) hY hbX h1 ▸ hX)
  have h4 : b ∉ ℓ.haarBonds := fun h ↦ h3 ((mem_haarBonds_rLabel ρ hLR).2 ⟨.inl h, fun X hX ↦ hnot X (mem_sdiff.1 hX).1⟩)
  have h5 : ∀ x, x ∈ (ℓ.rLabel ρ hLR).Ω n → x ∈ ρ.region ∨ x ∈ ℓ.Ω n := fun x hx ↦ by
    rw [rLabel_Ω_of_le _ _ le_rfl] at hx
    exact (mem_union.1 hx).symm
  have h6 : ∀ x, x ∉ ℓ.toDomainSeq.Ω (n + 1) := fun x hx ↦ by
    have h : x ∈ ℓ.Ω (n + 1) := hx
    rw [ℓ.Ω_of_lt _ (Nat.lt_succ_self n)] at h
    exact absurd h (notMem_empty x)
  have h7 : b ∉ C.bondsMeeting n ℓ.ord_le ρ.region := fun h ↦ by
    obtain ⟨X, hX, hbX⟩ := ρ.mem_bondsMeeting_region.1 h
    exact hnot X hX hbX
  refine mem_inter.2 ⟨mem_componentBonds.2 ⟨h1, h4⟩, (DomainSeq.mem_layerBonds _).2 ⟨?_, h6 _, h6 _⟩⟩
  rcases ((DomainSeq.mem_layerBonds _).1 h2).1 with h | h
  · exact .inl ((h5 _ h).resolve_left fun h' ↦ h7 (Scales.mem_bondsMeeting.2 (.inl h')))
  · exact .inr ((h5 _ h).resolve_left fun h' ↦ h7 (Scales.mem_bondsMeeting.2 (.inr h')))

/-- The region of the test function near an untreated component is the old one. -/
theorem densityTestRegion_inter_testNbhd (hρ : ρ.TreatsSmallOld P) (hLR : 27 < C.L * C.R n) (hY : Y ∈ ℓ.largeComponents) (hYt : Y ∉ ρ.treated) :
    (ℓ.rLabel ρ hLR).densityTestRegion ∩ ℓ.testNbhd Y = ℓ.densityTestRegion ∩ ℓ.testNbhd Y := by
  ext x
  simp only [mem_inter, mem_densityTestRegion, mem_relicsAt]
  refine and_congr_left fun hx ↦ ?_
  obtain ⟨y, hy, hd⟩ := mem_testNbhd.1 hx
  have hxZ : x ∉ ρ.region := hρ.notMem_region_of_dinf_le hY hYt hy (by
    have : (C.r n ℓ.ord_le).side ≤ (2 * P.width + 2) * (C.r n ℓ.ord_le).side := Nat.le_mul_of_pos_left _ (by omega)
    omega)
  rw [rLabel_Ω_of_le _ _ le_rfl, mem_union, or_iff_left hxZ]
  refine and_congr_right fun _ ↦ ⟨fun h q hq ↦ ?_, fun h q hq ↦ ?_⟩
  · intro hxq
    have hxq' := (C.r n ℓ.ord_le).shrinkSites_subset _ _ hxq
    exact h q ⟨(mem_rLabel_relics ρ hLR).2 (.inr ⟨hq.1, fun h' ↦ hxZ (h' hxq')⟩), hq.2⟩ hxq
  · rcases (mem_rLabel_relics ρ hLR).1 hq.1 with ⟨X, hX, rfl⟩ | h'
    · exact fun hxq ↦ hxZ (ρ.mem_region.2 ⟨X, (mem_sdiff.1 hX).1, (C.r n ℓ.ord_le).shrinkSites_subset _ _ hxq⟩)
    · exact h q ⟨h'.1, hq.2⟩

end Label.RChoice.TreatsSmallOld

/-- The families of a relic term depend on the support `W` of the label through `Y ∩ W` only. -/
theorem DensitySpaces.relicFamiliesIn_congr {N : ℕ} {C : CubeSystem} (S : DensitySpaces N C) {m : ℕ} {W W₀ Y : Finset (Site C.size)} (hW : Y ∩ W = Y ∩ W₀) :
    S.relicFamiliesIn m W Y = S.relicFamiliesIn m W₀ Y := by
  have key : ∀ (A : Finset (Site C.size)) (hA : A ⊆ Y) (hAW : A = Y ∩ W₀),
      PolydiscFamily.map (Prod.map (PairOn.restrict hA) id) ⁻¹' S.relicFamilies m A = S.relicFamiliesIn m W₀ Y := by
    rintro A hA rfl
    rfl
  exact key _ inter_subset_left hW

/-- **The factor `e^Ĉ` does not increase if the relic term is kept**: for a term `u` whose fields `y` lie over fields `b y` of a term `t`, with the same relic term of `q` up to the map `φ` of the pending
variables, and with labels whose supports agree on the support of this relic term. -/
theorem CoreTerm.relicSup_le_of_mapPending {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] {n : ℕ} {t u : CoreTerm C G n} {f : t.ComponentForm} {uf : u.ComponentForm}
    {Sp : DensitySpaces N C} {q : ℕ × Finset (Site C.size)} {hq : q ∈ u.label.relics} {hq' : q ∈ t.label.relics} (φ : u.Pending → t.Pending) (b : u.Field → t.Field)
    (hT : u.relicTerm q hq = (t.relicTerm q hq').mapPending φ)
    (hsup : (t.relicTerm q hq').term.support {(t.relicTerm q hq').cube} ∩ u.label.support = (t.relicTerm q hq').term.support {(t.relicTerm q hq').cube} ∩ t.label.support)
    (hhist : ∀ y ∈ u.history, b y ∈ t.history) (hfl : ∀ y, u.fluct y = t.fluct (b y)) (hpe : ∀ y, φ (u.pending y) = t.pending (b y))
    {Y : u.label.largeComponents} {Y₀ : t.label.largeComponents} {ψ : uf.Φ Y} {ψ₀ : f.Φ Y₀} (hψ : ∀ y, (uf.split y).2 Y = ψ → (f.split (b y)).2 Y₀ = ψ₀) :
    u.relicSup Sp uf Y ⟨q, hq⟩ ψ ≤ t.relicSup Sp f Y₀ ⟨q, hq'⟩ ψ₀ := by
  have hfam := Sp.relicFamiliesIn_congr (m := q.1) hsup
  refine iSup₂_le fun y hy ↦ iSup_le fun h ↦ le_iSup₂_of_le (b y) (hhist y hy) (le_iSup_of_le (hψ y h) ?_)
  unfold relicArguments
  dsimp only
  rw [hT, hfl, ← hpe]
  refine iSup₂_le fun s hs ↦ le_iSup₂_of_le s ?_ le_rfl
  obtain ⟨h1, h2, h3⟩ := hs
  refine ⟨h1, h2, h3.imp id ?_⟩
  rintro ⟨χ, h4, h5⟩
  exact ⟨χ, (Set.ext_iff.1 hfam χ).1 h4, h5⟩

namespace DensityTerm.ComponentForm.ROperationData

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G} {f : t.ComponentForm}
  {P : ROperationParams} {D : f.ROperationData P} {hL : 28 ≤ C.L} {r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)} {ρ : t.label.RChoice}
  {w : f.RWeights P ρ} {F : f.RSpace P hL ρ → ℂ} {hF : Measurable F} {𝒜 : TermAction N C (RPending f P ρ)} {S : Set (f.RSpace P hL ρ)} {hS : MeasurableSet S}
  {Dc : DensityCouplings N C} {Sp : DensitySpaces N C}

/-- **The factor `e^Ĉ` of a relic region in an untreated component does not increase.** -/
theorem relicSup_rNewTerm_le (ht : t.IsDensityTerm c Dc Sp) (hk : D.IsKept hL 𝒜 S) (hρ : ρ.TreatsSmallOld P.toOperationParams) (h8 : 8 ≤ P.width)
    (Y : (D.rNewTerm hL r c w F hF 𝒜 S hS).label.largeComponents) (hY : Y.1 ∈ t.label.largeComponents) (hYt : Y.1 ∉ ρ.treated)
    (q : (D.rNewTerm hL r c w F hF 𝒜 S hS).label.relics) (hq : q.1.2 ⊆ (C.pi n t.label.ord_le).unionSites Y.1) (hq' : q.1 ∈ t.label.relics) (ψ : f.RField P ρ Y.1) :
    (D.rNewTerm hL r c w F hF 𝒜 S hS).relicSup Sp (D.rNewForm hL r c w F hF 𝒜 S hS) Y q ψ ≤ t.relicSup Sp f ⟨Y.1, hY⟩ ⟨q.1, hq'⟩ ψ.1 := by
  have hqs := t.label.relic_scale q.1 hq'
  have hYf : Y.1 ∉ ρ.first := fun h ↦ hYt (ρ.first_subset h)
  obtain ⟨ρb, hb, -⟩ := ht.relic q.1 hq'
  have hcube := mem_inner.1 (ht.relic_cube q.1 hq').1
  have hnr : ¬ q.1.2 ⊆ ρ.region := fun h ↦ by
    obtain ⟨x, hx⟩ := (t.label.relic_box q.1 hq').nonempty
    exact disjoint_left.1 (ρ.disjoint_region hY hYt) (hq hx) (h hx)
  -- the support of the relic term does not see the change of the label
  have hsup : (t.relicTerm q.1 hq').term.support {(t.relicTerm q.1 hq').cube} ∩ (D.rNewTerm hL r c w F hF 𝒜 S hS).label.support =
      (t.relicTerm q.1 hq').term.support {(t.relicTerm q.1 hq').cube} ∩ t.label.support := by
    rw [hb.support_eq _ (Set.mem_singleton _)]
    exact hρ.boundarySupport_inter_support (C.lt_L_mul_R_of_le_L hL n) h8 (hqs.1.trans hqs.2) hY hYt hqs.2 (by rcases hb.width_eq with h | h <;> omega) hb.range_le (hcube.trans hq)
  have hT : (D.rNewTerm hL r c w F hF 𝒜 S hS).relicTerm q.1 q.2 = (t.relicTerm q.1 hq').mapPending Prod.fst := hk.relic q.1 hq' hnr
  refine relicSup_le_of_mapPending (u := D.rNewTerm hL r c w F hF 𝒜 S hS) (uf := D.rNewForm hL r c w F hF 𝒜 S hS) (fun p : RPending f P ρ ↦ p.1) (fun y : f.RSpace P hL ρ ↦ D.basePoint y)
    ?_ ?_ ?_ ?_ ?_ ?_
  · exact hT
  · exact hsup
  · exact fun y hy ↦ hk.history y hy
  · exact fun y ↦ D.fluct_rNewTerm hL r c w F hF 𝒜 S hS y
  · intro (y : f.RSpace P hL ρ)
    have h1 : ((D.rNewTerm hL r c w F hF 𝒜 S hS).pending y : RPending f P ρ) = D.rPending hL y := D.pending_rNewTerm hL r c w F hF 𝒜 S hS y
    exact (congrArg (fun p : RPending f P ρ ↦ p.1) h1).trans rfl
  · intro (y : f.RSpace P hL ρ) hψ
    have h1 : y.2 ⟨Y.1, Label.mem_largeComponents_rLabel.2 ⟨hY, hYf⟩⟩ = ψ := hψ
    have h2 : (y.2 ⟨Y.1, Label.mem_largeComponents_rLabel.2 ⟨hY, hYf⟩⟩).1 = ψ.1 := by rw [h1]
    exact (D.split_basePoint_snd_of_notMem hL y hY hYf).trans h2

/-- **The factor of the measure of an untreated component after an operation** is at most the old one (Core, `def:r-operation`(ii)). -/
theorem weight_rNewTerm_le {𝔫 : StageNumbers C G} {s : ℝ} (hw : D.IsOperationWeights hL r 𝔫 s w) (Y : (D.rNewTerm hL r c w F hF 𝒜 S hS).label.largeComponents) (hYt : Y.1 ∉ ρ.treated) (y : f.RSpace P hL ρ) :
    w.weight Y (D.rBlock y) (y.2 Y) ≤ f.weight Y.1 (t.toBlock (D.basePoint y)) (y.2 Y).1 := by
  by_cases hYa : Y.1 ∈ ρ.treatable
  · rw [← NNReal.coe_le_coe]
    refine (hw.untreated y Y hYa hYt).trans_le (mul_le_of_le_one_right (NNReal.coe_nonneg _) ?_)
    have h1 : ∑ R : SignedPerm (Fin 4), (1 - t.operationAverageFactor P hL 𝔫 Y.1 R s (D.basePoint y)) ≤ ∑ _R : SignedPerm (Fin 4), (1 : ℝ) :=
      sum_le_sum fun R _ ↦ (t.one_sub_operationAverageFactor_mem_Icc P hL 𝔫 (D.basePoint y)).2
    rw [sum_const, card_univ, card_signedPerm, nsmul_one] at h1
    norm_num at h1 ⊢
    linarith only [h1]
  · exact (hw.kept y Y hYa).le

/-- **The factor of the measure of an untreated component after an operation, with the tests of its density** (Core, `def:r-operation`(ii)): at most `θ` times the old one at the field under the new one, if the factor without the tests is. -/
theorem testedWeight_rNewTerm_le_mul (hρ : ρ.TreatsSmallOld P.toOperationParams) (h8 : 8 ≤ P.width)
    (Y : (D.rNewTerm hL r c w F hF 𝒜 S hS).label.largeComponents) (hY : Y.1 ∈ t.label.largeComponents) (hYt : Y.1 ∉ ρ.treated) (y : f.RSpace P hL ρ) {θ : ℝ≥0∞}
    (hwt : (w.weight Y (D.rBlock y) (y.2 Y) : ℝ≥0∞) ≤ θ * f.weight Y.1 (t.toBlock (D.basePoint y)) (y.2 Y).1) :
    (D.rNewTerm hL r c w F hF 𝒜 S hS).testedWeight c (D.rNewForm hL r c w F hF 𝒜 S hS) Y y ≤ θ * t.testedWeight c f ⟨Y.1, hY⟩ (D.basePoint y) := by
  have hsplit := D.split_basePoint_snd_of_notMem hL y hY fun h ↦ hYt (ρ.first_subset h)
  -- the fields agree near the component
  have hfield : ∀ b : Fin 4 × Site (C.cellNum n), (∃ z ∈ (C.pi n t.label.ord_le).unionSites Y.1, dinf ((C.cells n t.label.ord_le).centre b.2) z ≤ (C.r n t.label.ord_le).side) →
      (∃ z ∈ (C.pi n t.label.ord_le).unionSites Y.1, dinf ((C.cells n t.label.ord_le).centre (b.2 + unit _ b.1)) z ≤ (C.r n t.label.ord_le).side) →
      t.toBlock (D.basePoint y) b.1 b.2 = D.rBlock y b.1 b.2 := fun b ⟨z, hz, h1⟩ ⟨z', hz', h2⟩ ↦ by
    have hs : (C.r n t.label.ord_le).side ≤ (2 * P.width + 2) * (C.r n t.label.ord_le).side := Nat.le_mul_of_pos_left _ (by omega)
    refine toBlock_basePoint_eq_of_notMem_region y hρ fun hb ↦ ?_
    rcases Scales.mem_bondsMeeting.1 hb with h | h
    · exact hρ.notMem_region_of_dinf_le hY hYt hz (h1.trans hs) h
    · exact hρ.notMem_region_of_dinf_le hY hYt hz' (h2.trans hs) h
  have htest : c.historyTests.regionTest n t.label.ord_le ((D.rNewTerm hL r c w F hF 𝒜 S hS).label.densityTestRegion ∩ (D.rNewTerm hL r c w F hF 𝒜 S hS).label.testNbhd Y.1) (D.rBlock y) =
      c.historyTests.regionTest n t.label.ord_le (t.label.densityTestRegion ∩ t.label.testNbhd Y.1) (t.toBlock (D.basePoint y)) := by
    have h0 : (D.rNewTerm hL r c w F hF 𝒜 S hS).label.densityTestRegion ∩ (D.rNewTerm hL r c w F hF 𝒜 S hS).label.testNbhd Y.1 = t.label.densityTestRegion ∩ t.label.testNbhd Y.1 :=
      hρ.densityTestRegion_inter_testNbhd (C.lt_L_mul_R_of_le_L hL n) hY hYt
    rw [h0]
    unfold HistoryTests.regionTest
    split_ifs
    · rfl
    refine c.historyTests.cubeTest.testProduct_congr _ _ fun e he b hb ↦ ?_
    obtain ⟨z, hz, hd⟩ := Label.mem_testNbhd.1 (mem_inter.1 (mem_inner.1 he ((C.s n t.label.ord_le).centre_mem_sites e))).2
    have hside := two_mul_cubeSupport_le (C := C) (n := n) hL t.label.ord_le
    have key : ∀ x ∈ cubeSupport C n t.label.ord_le e 4, dinf x z ≤ (C.r n t.label.ord_le).side := fun x hx ↦ by
      have h2 := CubeSystem.dinf_le_of_mem_cubeSupport_four (z := (C.s n t.label.ord_le).centre e) (y := x) (by rwa [cubeOf_centre])
      have h3 := dinf_triangle x ((C.s n t.label.ord_le).centre e) z
      omega
    obtain ⟨h2, h3⟩ := mem_bondsIn.1 hb
    exact (hfield b ⟨z, hz, key _ (mem_pointsIn.1 h2)⟩ ⟨z, hz, key _ (mem_pointsIn.1 h3)⟩).symm
  change (if c.historyTests.regionTest n t.label.ord_le ((D.rNewTerm hL r c w F hF 𝒜 S hS).label.densityTestRegion ∩ (D.rNewTerm hL r c w F hF 𝒜 S hS).label.testNbhd Y.1) (D.rBlock y) = 0
    then 0 else (w.weight Y (D.rBlock y) (y.2 Y) : ℝ≥0∞)) ≤ _
  unfold testedWeight
  rw [htest, hsplit]
  split_ifs
  · exact zero_le
  · exact hwt

/-- **The density of an untreated component after an operation** (Core, `def:r-operation`(ii)): without its action it is at most `θ` times the old density at the field under the new one, if the factor of its measure is. -/
theorem bareDensity_rNewTerm_le_mul (ht : t.IsDensityTerm c Dc Sp) (hk : D.IsKept hL 𝒜 S) (hρ : ρ.TreatsSmallOld P.toOperationParams) (h8 : 8 ≤ P.width)
    (Y : (D.rNewTerm hL r c w F hF 𝒜 S hS).label.largeComponents) (hY : Y.1 ∈ t.label.largeComponents) (hYt : Y.1 ∉ ρ.treated) (y : f.RSpace P hL ρ) {θ : ℝ≥0∞}
    (hwt : (w.weight Y (D.rBlock y) (y.2 Y) : ℝ≥0∞) ≤ θ * f.weight Y.1 (t.toBlock (D.basePoint y)) (y.2 Y).1) :
    (D.rNewTerm hL r c w F hF 𝒜 S hS).bareDensity c Sp (D.rNewForm hL r c w F hF 𝒜 S hS) Y y (y.2 Y) ≤ θ * t.bareDensity c Sp f ⟨Y.1, hY⟩ (D.basePoint y) (y.2 Y).1 := by
  have hYf : Y.1 ∉ ρ.first := fun h ↦ hYt (ρ.first_subset h)
  -- the relic regions
  have hrel : ∏ q ∈ (D.rNewTerm hL r c w F hF 𝒜 S hS).relicsIn Y.1, (D.rNewTerm hL r c w F hF 𝒜 S hS).relicSup Sp (D.rNewForm hL r c w F hF 𝒜 S hS) Y q (y.2 Y) ≤
      ∏ q ∈ t.relicsIn Y.1, t.relicSup Sp f ⟨Y.1, hY⟩ q (y.2 Y).1 := by
    have hiff : ∀ q : ℕ × Finset (Site C.size), q.2 ⊆ (C.pi n t.label.ord_le).unionSites Y.1 → (q ∈ (D.rNewTerm hL r c w F hF 𝒜 S hS).label.relics ↔ q ∈ t.label.relics) :=
      fun q hq ↦ ρ.mem_rLabel_relics_iff (C.lt_L_mul_R_of_le_L hL n) hY hYt hq
    have hsub : ∀ q ∈ (D.rNewTerm hL r c w F hF 𝒜 S hS).relicsIn Y.1, q.1.2 ⊆ (C.pi n t.label.ord_le).unionSites Y.1 := fun q hq ↦ (mem_filter.1 hq).2
    have hsub' : ∀ q ∈ t.relicsIn Y.1, q.1.2 ⊆ (C.pi n t.label.ord_le).unionSites Y.1 := fun q hq ↦ (mem_filter.1 hq).2
    refine (prod_le_prod fun q hq ↦ ?_).trans (prod_bij (fun q hq ↦ (⟨q.1, (hiff q.1 (hsub q hq)).1 q.2⟩ : t.label.relics)) (fun q hq ↦ mem_filter.2 ⟨mem_univ _, hsub q hq⟩)
      (fun q _ q' _ h ↦ Subtype.ext (congrArg (fun z : t.label.relics ↦ z.1) h)) (fun q hq ↦ ⟨⟨q.1, (hiff q.1 (hsub' q hq)).2 q.2⟩, mem_filter.2 ⟨mem_univ _, hsub' q hq⟩, rfl⟩)
      (g := fun q ↦ t.relicSup Sp f ⟨Y.1, hY⟩ q (y.2 Y).1) (f := fun q ↦ if h : q.1 ∈ t.label.relics then t.relicSup Sp f ⟨Y.1, hY⟩ ⟨q.1, h⟩ (y.2 Y).1 else 0) fun q hq ↦ ?_).le
    · rw [dite_eq_left ((hiff q.1 (hsub q hq)).1 q.2)]
      exact relicSup_rNewTerm_le ht hk hρ h8 Y hY hYt q (hsub q hq) _ _
    · exact dite_eq_left ((hiff q.1 (hsub q hq)).1 q.2)
  have hsplit : (f.split (D.basePoint y)).2 ⟨Y.1, hY⟩ = (y.2 Y).1 := D.split_basePoint_snd_of_notMem hL y hY hYf
  have h1 : t.bareDensity c Sp f ⟨Y.1, hY⟩ (D.basePoint y) (y.2 Y).1 = t.testedWeight c f ⟨Y.1, hY⟩ (D.basePoint y) * ∏ q ∈ t.relicsIn Y.1, t.relicSup Sp f ⟨Y.1, hY⟩ q (y.2 Y).1 := by
    rw [← hsplit]
    exact bareDensity_split t c Sp f ⟨Y.1, hY⟩ _
  rw [h1, ← mul_assoc]
  exact (bareDensity_split _ c Sp (D.rNewForm hL r c w F hF 𝒜 S hS) Y y).trans_le (mul_le_mul' (testedWeight_rNewTerm_le_mul hρ h8 Y hY hYt y hwt) hrel)

/-- **An operation which does not act on a component does not increase the least constant** of a density `d` of the component which is at most a density `d₀` of the old one at the field under the new one. The term has no Haar distributed bond of the
exceptional case in the component, as after a step. -/
theorem leastMass_rNewForm_of_notMem_le (Y : (D.rNewTerm hL r c w F hF 𝒜 S hS).label.largeComponents) (hY : Y.1 ∈ t.label.largeComponents)
    (hYt : Y.1 ∉ ρ.treated) (hfree : t.label.componentBonds Y.1 ∩ t.label.toDomainSeq.layerBonds n t.label.ord_le = ∅) (Q Q' : ROperationParams)
    {d : f.RSpace P hL ρ → f.RField P ρ Y.1 → ℝ≥0∞} {d₀ : t.Field → f.Φ Y.1 → ℝ≥0∞} (hd₀ : ∀ x x' φ, f.replace ⟨Y.1, hY⟩ x φ = f.replace ⟨Y.1, hY⟩ x' φ → d₀ x φ = d₀ x' φ)
    (hd : ∀ (x y : f.RSpace P hL ρ) ψ, (D.rNewForm hL r c w F hF 𝒜 S hS).replace Y x ψ = y → y.2 Y = ψ → d x ψ ≤ d₀ (D.basePoint y) ψ.1) :
    leastMass (D.rNewForm hL r c w F hF 𝒜 S hS) Q Y d ≤ leastMass f Q' ⟨Y.1, hY⟩ d₀ := by
  have hYf : Y.1 ∉ ρ.first := fun h ↦ hYt (ρ.first_subset h)
  by_cases hfin : leastMass f Q' ⟨Y.1, hY⟩ d₀ = ∞
  · rw [hfin]
    exact le_top
  obtain ⟨H, hHm, hHle, hHint⟩ := exists_majorant_leastMass f Q' ⟨Y.1, hY⟩ _ (Or.inl hfin)
  have hHint1 : ∀ x, ∫⁻ φ, H x φ ∂f.τ Y.1 ≤ leastMass f Q' ⟨Y.1, hY⟩ d₀ := fun x ↦ by
    simpa using hHint x (fun _ ↦ 1) measurable_const
  have hBm : Measurable (Function.uncurry fun (x : f.RSpace P hL ρ) (ψ : f.RField P ρ Y.1) ↦ H (D.basePoint x) ψ.1) :=
    hHm.comp (((D.measurable_basePoint hL ρ).comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  refine sInf_le ⟨fun (x : f.RSpace P hL ρ) (ψ : f.RField P ρ Y.1) ↦ H (D.basePoint x) ψ.1, hBm, fun (x : f.RSpace P hL ρ) (ψ : f.RField P ρ Y.1) ↦ ?_, fun (x : f.RSpace P hL ρ) q hq ↦ ?_⟩
  · -- the bound of the density
    obtain ⟨y, hy⟩ : ∃ y : f.RSpace P hL ρ, y = (x.1, Function.update x.2 Y ψ) := ⟨_, rfl⟩
    have hyY : y.2 Y = ψ := by rw [hy]; exact Function.update_self ..
    have hyne : ∀ Y' : (t.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)).largeComponents, Y' ≠ Y → y.2 Y' = x.2 Y' := fun Y' h ↦ by rw [hy]; exact Function.update_of_ne h ..
    have hy1 : y.1 = x.1 := by rw [hy]
    have hr1 : (D.rNewForm hL r c w F hF 𝒜 S hS).replace Y x ψ = y := hy.symm
    -- the old field under `y`
    have hhaar : GField.restrict t.haarBonds (D.rBlock x) = GField.restrict t.haarBonds (D.rBlock y) := by
      funext ⟨b, hb⟩
      change D.rBlock x b.1 b.2 = D.rBlock y b.1 b.2
      unfold rBlock
      by_cases hb' : b ∈ (t.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)).haarBonds
      · rw [GField.glue_of_mem hb', GField.glue_of_mem hb', hy1]
      · obtain ⟨Y', hY', hbY'⟩ := Label.exists_mem_regionBonds_of_notMem_haarBonds_rLabel hb hb'
        have hY'l := ρ.treated_subset (mem_sdiff.1 hY').1
        have hbf : b ∈ ρ.fieldBonds P Y' := Label.RChoice.mem_fieldBonds_of_mem_haarBonds hY'l hbY' hb hb'
        have hne : (⟨Y', Label.mem_largeComponents_rLabel.2 ⟨hY'l, (mem_sdiff.1 hY').2⟩⟩ : (t.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)).largeComponents) ≠ Y :=
          fun h ↦ hYt (congrArg Subtype.val h ▸ (mem_sdiff.1 hY').1)
        rw [GField.glue_of_notMem hb', GField.glue_of_notMem hb', rRest_of_mem x.2 ⟨Y', _⟩ hbf, rRest_of_mem y.2 ⟨Y', _⟩ hbf, hyne _ hne]
    have hrep : f.replace ⟨Y.1, hY⟩ (D.basePoint x) ψ.1 = D.basePoint y := by
      have hjoin : Function.update (x.2.join fun X hX ↦ D.base ⟨X, ρ.first_subset_largeComponents hX⟩) ⟨Y.1, hY⟩ ψ.1 =
          y.2.join fun X hX ↦ D.base ⟨X, ρ.first_subset_largeComponents hX⟩ := by
        funext ⟨X, hX⟩
        by_cases hXY : X = Y.1
        · subst hXY
          rw [Function.update_self]
          refine Eq.trans ?_ (RFields.joinAt_of_notMem _ _ hX hYf).symm
          exact congrArg (fun z : f.RField P ρ Y.1 ↦ z.1) hyY.symm
        · rw [Function.update_of_ne fun h ↦ hXY (congrArg Subtype.val h)]
          by_cases hXf : X ∈ ρ.first
          · exact (RFields.joinAt_of_mem _ _ hX hXf).trans (RFields.joinAt_of_mem y.2 (fun X hX ↦ D.base ⟨X, ρ.first_subset_largeComponents hX⟩) hX hXf).symm
          · refine (RFields.joinAt_of_notMem _ _ hX hXf).trans (Eq.trans ?_ (RFields.joinAt_of_notMem _ _ hX hXf).symm)
            exact congrArg (fun z : f.RField P ρ X ↦ z.1) (hyne ⟨X, Label.mem_largeComponents_rLabel.2 ⟨hX, hXf⟩⟩ fun h ↦ hXY (congrArg Subtype.val h)).symm
      rw [DensityTerm.ComponentForm.replace, basePoint, split_fibrePoint, hjoin, hhaar]
      rfl
    have hrep' : f.replace ⟨Y.1, hY⟩ (D.basePoint y) ψ.1 = D.basePoint y := by
      have h1 := D.split_basePoint_snd_of_notMem hL y hY hYf
      have h2 : ψ.1 = (f.split (D.basePoint y)).2 ⟨Y.1, hY⟩ := (congrArg (fun z : f.RField P ρ Y.1 ↦ z.1) hyY.symm).trans h1.symm
      rw [h2]
      exact f.replace_self _ _
    exact (hd x y ψ hr1 hyY).trans ((hd₀ _ _ _ (hrep'.trans hrep.symm)).trans_le (hHle _ _))
  · -- the integral
    have hfb : (D.rNewTerm hL r c w F hF 𝒜 S hS).freeBonds Q Y.1 = ∅ :=
      eq_empty_of_forall_notMem fun b hb ↦ notMem_empty b (hfree ▸ ρ.componentBonds_inter_layerBonds_subset (C.lt_L_mul_R_of_le_L hL n) hY hYt (mem_sdiff.1 hb).1)
    have : IsEmpty ((D.rNewTerm hL r c w F hF 𝒜 S hS).freeBonds Q Y.1) := Finset.isEmpty_coe_sort.2 hfb
    have hq1 : ∀ z, q z = q default := fun z ↦ congrArg q (Subsingleton.elim _ _)
    have hq2 : ∫⁻ v, q v ∂(Measure.pi fun _ ↦ haar G) = q default := by
      rw [lintegral_congr hq1, lintegral_const, measure_univ, mul_one]
    have hBx : Measurable fun ψ : f.RField P ρ Y.1 ↦ H (D.basePoint x) ψ.1 := hHm.comp (measurable_const.prodMk measurable_fst)
    have hI : ∫⁻ ψ, H (D.basePoint x) ψ.1 ∂f.refMeasure P ρ r Y.1 = ∫⁻ φ, H (D.basePoint x) φ ∂f.τ Y.1 := by
      refine (lintegral_prod _ hBx.aemeasurable).trans (lintegral_congr fun φ ↦ ?_)
      change ∫⁻ _, H (D.basePoint x) φ ∂Measure.piDiracOn {b : ρ.fieldBonds P Y.1 | b.1 ∈ t.label.boxGaugeTreeAt P Y.1 (r Y.1)} 1 (haar G) = _
      rw [lintegral_const, measure_univ, mul_one]
    have hq3 : ∀ z : f.RField P ρ Y.1 → ((D.rNewTerm hL r c w F hF 𝒜 S hS).freeBonds Q Y.1 → G.carrier),
        ∫⁻ ψ, q (z ψ) * H (D.basePoint x) ψ.1 ∂f.refMeasure P ρ r Y.1 = q default * ∫⁻ φ, H (D.basePoint x) φ ∂f.τ Y.1 := fun z ↦ by
      rw [← hI, ← lintegral_const_mul _ hBx]
      exact lintegral_congr fun ψ ↦ by rw [hq1 (z ψ)]
    rw [hq2, mul_comm]
    exact (hq3 _).trans_le (mul_le_mul' le_rfl (hHint1 _))

/-- **An operation which does not act on a component does not increase the least constant** of its density with a weight (Core, the proofs of `lem:untreated-factor` and `lem:second-class-factor`), if
`p₁ θ ≤ p` at the field under the new one, where `θ` bounds the quotient of the factors of the measures.  The term has no Haar distributed bond of the exceptional case in the component, as after a step. -/
theorem leastMass_bareDensity_rNewTerm_le_of_weight_le (ht : t.IsDensityTerm c Dc Sp) (hk : D.IsKept hL 𝒜 S) (hρ : ρ.TreatsSmallOld P.toOperationParams) (h8 : 8 ≤ P.width)
    (Y : (D.rNewTerm hL r c w F hF 𝒜 S hS).label.largeComponents) (hY : Y.1 ∈ t.label.largeComponents)
    (hYt : Y.1 ∉ ρ.treated) (hfree : t.label.componentBonds Y.1 ∩ t.label.toDomainSeq.layerBonds n t.label.ord_le = ∅) (Q Q' : ROperationParams)
    {p₁ : f.RSpace P hL ρ → ℝ≥0∞} {θ p : t.Field → ℝ≥0∞} (hwt : ∀ y : f.RSpace P hL ρ, (w.weight Y (D.rBlock y) (y.2 Y) : ℝ≥0∞) ≤ θ (D.basePoint y) * f.weight Y.1 (t.toBlock (D.basePoint y)) (y.2 Y).1)
    (hp : ∀ y : f.RSpace P hL ρ, p₁ y * θ (D.basePoint y) ≤ p (D.basePoint y)) :
    leastMass (D.rNewForm hL r c w F hF 𝒜 S hS) Q Y (fun x ψ ↦ p₁ ((D.rNewForm hL r c w F hF 𝒜 S hS).replace Y x ψ) *
        (D.rNewTerm hL r c w F hF 𝒜 S hS).bareDensity c Sp (D.rNewForm hL r c w F hF 𝒜 S hS) Y x ψ) ≤
      leastMass f Q' ⟨Y.1, hY⟩ (fun x φ ↦ p (f.replace ⟨Y.1, hY⟩ x φ) * t.bareDensity c Sp f ⟨Y.1, hY⟩ x φ) := by
  refine leastMass_rNewForm_of_notMem_le Y hY hYt hfree Q Q' (fun x x' φ h ↦ ?_) fun x y ψ hr1 hyY ↦ ?_
  · simp only [bareDensity, h]
  have hYf : Y.1 ∉ ρ.first := fun h ↦ hYt (ρ.first_subset h)
  have hr2 : (D.rNewForm hL r c w F hF 𝒜 S hS).replace Y y ψ = y := (congrArg ((D.rNewForm hL r c w F hF 𝒜 S hS).replace Y y) hyY.symm).trans ((D.rNewForm hL r c w F hF 𝒜 S hS).replace_self Y y)
  have h4 : (D.rNewTerm hL r c w F hF 𝒜 S hS).bareDensity c Sp (D.rNewForm hL r c w F hF 𝒜 S hS) Y x ψ = (D.rNewTerm hL r c w F hF 𝒜 S hS).bareDensity c Sp (D.rNewForm hL r c w F hF 𝒜 S hS) Y y (y.2 Y) := by
    rw [hyY]
    unfold bareDensity
    rw [hr1, hr2]
  have hrep' : f.replace ⟨Y.1, hY⟩ (D.basePoint y) ψ.1 = D.basePoint y := by
    have h1 := D.split_basePoint_snd_of_notMem hL y hY hYf
    have h2 : ψ.1 = (f.split (D.basePoint y)).2 ⟨Y.1, hY⟩ := (congrArg (fun z : f.RField P ρ Y.1 ↦ z.1) hyY.symm).trans h1.symm
    rw [h2]
    exact f.replace_self _ _
  refine (congrArg₂ (· * ·) (congrArg p₁ hr1) h4).trans_le (((mul_le_mul' le_rfl (bareDensity_rNewTerm_le_mul ht hk hρ h8 Y hY hYt y (hwt y))).trans ((mul_assoc _ _ _).symm.trans_le (mul_le_mul' (hp y) le_rfl))).trans (le_of_eq ?_))
  rw [hyY, hrep']

/-- **An operation which does not act on a component does not increase the least constant** of its density with a weight (Core, the proofs of `lem:untreated-factor` and `lem:second-class-factor`), if
`p₁ ≤ p` at the field under the new one. -/
theorem leastMass_bareDensity_rNewTerm_le (ht : t.IsDensityTerm c Dc Sp) (hk : D.IsKept hL 𝒜 S) (hρ : ρ.TreatsSmallOld P.toOperationParams) (h8 : 8 ≤ P.width)
    {𝔫 : StageNumbers C G} {s : ℝ} (hw : D.IsOperationWeights hL r 𝔫 s w) (Y : (D.rNewTerm hL r c w F hF 𝒜 S hS).label.largeComponents) (hY : Y.1 ∈ t.label.largeComponents)
    (hYt : Y.1 ∉ ρ.treated) (hfree : t.label.componentBonds Y.1 ∩ t.label.toDomainSeq.layerBonds n t.label.ord_le = ∅) (Q Q' : ROperationParams)
    {p₁ : f.RSpace P hL ρ → ℝ≥0∞} {p : t.Field → ℝ≥0∞} (hp : ∀ y : f.RSpace P hL ρ, p₁ y ≤ p (D.basePoint y)) :
    leastMass (D.rNewForm hL r c w F hF 𝒜 S hS) Q Y (fun x ψ ↦ p₁ ((D.rNewForm hL r c w F hF 𝒜 S hS).replace Y x ψ) *
        (D.rNewTerm hL r c w F hF 𝒜 S hS).bareDensity c Sp (D.rNewForm hL r c w F hF 𝒜 S hS) Y x ψ) ≤
      leastMass f Q' ⟨Y.1, hY⟩ (fun x φ ↦ p (f.replace ⟨Y.1, hY⟩ x φ) * t.bareDensity c Sp f ⟨Y.1, hY⟩ x φ) :=
  leastMass_bareDensity_rNewTerm_le_of_weight_le ht hk hρ h8 Y hY hYt hfree Q Q' (θ := fun _ ↦ 1)
    (fun y ↦ by rw [one_mul]; exact ENNReal.coe_le_coe.2 (weight_rNewTerm_le (c := c) (F := F) (hF := hF) (𝒜 := 𝒜) (S := S) (hS := hS) hw Y hYt y)) fun y ↦ by rw [mul_one]; exact hp y

end DensityTerm.ComponentForm.ROperationData

end CoreLean.WilsonLoop

end

end
