module

public import CoreLean.WilsonLoop.Core.CascadeCount
public import CoreLean.WilsonLoop.Core.ComponentStep
public import CoreLean.WilsonLoop.Core.StepComponentFactor
public import CoreLean.WilsonLoop.Core.StepRelativeCosts

/-!
# The components after a step

A component `𝒳` of the region of large fields of a term of `Tϱ_n` is covered by the sets `S(Z)` of the components `Z` of `Z_n` in `𝒳`, by a box for every failed test of `𝒳`, and by the hulls of the fillings, whose number is at
most `m + 868 f_𝒳` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:step-components`).

## Main statements

* `CoreLean.WilsonLoop.StepFrame.StepTermData.compCubes_eq_of_failures_eq_zero`: `lem:step-components`(i).
* `CoreLean.WilsonLoop.StepFrame.StepTermData.boxCount_compCubes_le`: `lem:step-components`(ii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid HistoryTests CoreTerm Label

/-! ### Touching cubes on two grids -/

namespace CubeGrid

variable {m : ℕ} [NeZero m] {g G H : CubeGrid m}

/-- The cubes of a grid in a cube of a coarser grid are connected. -/
theorem isConn_refine_singleton (h : g.side ∣ G.side) (Q : G.Idx) : IsConn (refine g G {Q}) := by
  have h1 : refine g G {Q} = enlargeIter ((G.side / g.side - 1) / 2) {fun μ ↦ blockCtr (G.side / g.side) (Q μ)} := by
    ext c
    rw [mem_refine, mem_singleton, mem_enlargeIter]
    have h2 := exists_parent_eq_near_iff h Q c 0
    simp only [mem_singleton, exists_eq_left, near_iff', add_zero] at h2 ⊢
    rw [← h2]
    refine ⟨fun h3 ↦ ⟨c, h3, fun μ ↦ by rw [sub_self, cd, ZMod.valMinAbs_zero, Int.natAbs_zero]⟩, fun ⟨q, h3, h4⟩ ↦ ?_⟩
    have h5 : q = c := funext fun μ ↦ (sub_eq_zero.1 (cd_eq_zero (Nat.le_zero.1 (h4 μ)))).symm
    exact h5 ▸ h3
  rw [h1]
  exact (isConn_singleton _).enlargeIter _

theorem parent_parent (h : g.side ∣ G.side) (h' : G.side ∣ H.side) (q : g.Idx) : parent G H (parent g G q) = parent g H q := by
  rw [← cubeOf_centre_eq_parent h, parent_cubeOf h', cubeOf_centre_eq_parent (h.trans h')]

/-- The cubes of a third grid which meet a union of cubes of the second one can be read on the first grid. -/
theorem meet_cover (h : g.side ∣ G.side) (h' : G.side ∣ H.side) {Z : Finset g.Idx} (hZ : G.IsUnion (g.unionSites Z)) : meet G H (cover g G Z) = meet g H Z := by
  ext Q
  rw [mem_meet, mem_meet]
  constructor
  · rintro ⟨q, rfl, c, hc, hcq⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := exists_dinf_le_one_of_touch hcq
    rw [mem_sites] at hx hy
    refine ⟨g.cubeOf y, ?_, g.cubeOf x, ?_, near_of_dinf_le_mul_side ((one_mul g.side).symm ▸ hxy.trans g.side_pos)⟩
    · rw [parent_cubeOf (h.trans h'), ← hy, parent_cubeOf h']
    · rw [← hZ.refine_cover h, mem_refine, parent_cubeOf h, hx]
      exact hc
  · rintro ⟨q, rfl, c, hc, hcq⟩
    exact ⟨parent g G q, parent_parent h h' q, _, mem_cover.2 ⟨c, hc, rfl⟩, Touch.parent h hcq⟩

end CubeGrid

/-- **A component of `Z_n` is a union of cubes of `𝗋_n`** if `Z_n` is. -/
theorem Label.isUnion_r_of_mem_largeComponents {C : CubeSystem} {n : ℕ} {ℓ : Label C n} (hZ : (C.r n ℓ.ord_le).IsUnion (ℓ.Z n)) {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ℓ.largeComponents) :
    (C.r n ℓ.ord_le).IsUnion ((C.pi n ℓ.ord_le).unionSites X) := fun x hx y hy ↦ by
  have h1 : (C.pi n ℓ.ord_le).unionSites (refine (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) {(C.r n ℓ.ord_le).cubeOf x}) = (C.r n ℓ.ord_le).sites ((C.r n ℓ.ord_le).cubeOf x) := by
    rw [unionSites_refine (C.pi_side_dvd_r ℓ.ord_le), unionSites_eq_biUnion, singleton_biUnion]
  refine (compAt_eq_iff hX).1 ((compAt_eq_of_isConn dvd_rfl (isConn_refine_singleton (C.pi_side_dvd_r ℓ.ord_le) ((C.r n ℓ.ord_le).cubeOf x)) ?_ ?_ ?_).trans (compAt_eq_of_mem hX hx))
  · rw [h1]
    exact hZ x (unionSites_subset_Z_of_mem_largeComponents hX hx)
  · rw [h1]
    exact hy
  · rw [h1]
    exact mem_sites.2 rfl

/-! ### The pieces of the failed tests -/

namespace Cubes

variable {m : ℕ} [NeZero m] {X Y : Finset (Fin 4 → ZMod m)}

/-- The enlargement of a set which is connected through touching cubes is connected through walls. -/
theorem IsTouchConn.isConn_enlarge (hY : IsTouchConn Y) : IsConn (Cubes.enlarge Y) := by
  obtain ⟨a, ha⟩ := hY.nonempty
  have hpt : ∀ b ∈ Y, Cubes.enlargeIter 1 {b} ⊆ Cubes.enlarge Y := fun b hb ↦ enlarge_mono (singleton_subset_iff.2 hb)
  have ha' := subset_enlarge Y ha
  have hK : component (Cubes.enlarge Y) a ∈ components (Cubes.enlarge Y) := mem_components.2 ⟨a, ha', rfl⟩
  have key : ∀ b ∈ Y, Cubes.enlargeIter 1 {b} ⊆ component (Cubes.enlarge Y) a := by
    intro b hb
    have h := hY.preconnected ⟨a, mem_coe.2 ha⟩ ⟨b, mem_coe.2 hb⟩
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    have : ∀ d : (Y : Set (Fin 4 → ZMod m)), Relation.ReflTransGen ((touchGraph m).induce (Y : Set (Fin 4 → ZMod m))).Adj ⟨a, mem_coe.2 ha⟩ d → Cubes.enlargeIter 1 {d.1} ⊆ component (Cubes.enlarge Y) a := by
      intro d hd
      induction hd with
      | refl => exact ((isConn_singleton a).enlargeIter 1).subset_component (hpt a ha) (subset_enlargeIter 1 _ (mem_singleton_self a))
      | @tail d e _ hde ih =>
        refine ((isConn_singleton e.1).enlargeIter 1).subset_of_mem_components (hpt e.1 (mem_coe.1 e.2)) hK ⟨e.1, mem_inter.2 ⟨subset_enlargeIter 1 _ (mem_singleton_self e.1), ih ?_⟩⟩
        exact mem_enlargeIter.2 ⟨d.1, mem_singleton_self _, (touchGraph_adj.1 hde).2⟩
    exact this _ h
  have : Cubes.enlarge Y = component (Cubes.enlarge Y) a := Subset.antisymm (fun c hc ↦ by
    obtain ⟨b, hb, hbc⟩ := mem_enlarge.1 hc
    exact key b hb (mem_enlargeIter.2 ⟨b, mem_singleton_self b, hbc⟩)) (component_subset _ _)
  rw [this]
  exact isConn_component ha'

/-- The set `S(Z)` of a connected set is connected through walls. -/
theorem IsTouchConn.isConn_componentStep {n : ℕ} [NeZero n] {g G : CubeGrid n} (h : g.side ∣ G.side) {Z : Finset g.Idx} (hZ : IsTouchConn Z) : IsConn (CubeGrid.componentStep g G Z) := by
  have h2 := ((hZ.enlargeIter 1).cover h).isConn_enlarge.enlargeIter 9
  have h3 : Cubes.enlargeIter 9 (Cubes.enlarge (meet g G Z)) = CubeGrid.componentStep g G Z := by
    rw [← enlargeIter_one, enlargeIter_enlargeIter]
    rfl
  exact h3 ▸ h2

/-- The pieces of a cube with a failed test (Core, the proof of `lem:step-components`): the sets `P^{∼6}`, `Q^{∼4}` of the cubes `P`, `Q` which touch it, the sets `R^∼` of the cubes `R` in its second layer, and the cubes which
touch it. -/
def failPieces (Q : Fin 4 → ZMod m) : Finset (Finset (Fin 4 → ZMod m)) :=
  (((enlargeIter 1 {Q}).image fun e ↦ enlargeIter 6 {e}) ∪ (enlargeIter 1 {Q}).image fun e ↦ enlargeIter 4 {e}) ∪
    (((enlargeIter 2 {Q}).image fun e ↦ enlargeIter 1 {e}) ∪ (enlargeIter 1 {Q}).image fun e ↦ enlargeIter 0 {e})

theorem card_failPieces_le (Q : Fin 4 → ZMod m) : #(failPieces Q) ≤ 868 := by
  have h1 := card_enlargeIter_le_two_mul_add_one 1 {Q}
  have h2 := card_enlargeIter_le_two_mul_add_one 2 {Q}
  rw [card_singleton] at h1 h2
  refine (card_union_le _ _).trans ((add_le_add (card_union_le _ _) (card_union_le _ _)).trans ?_)
  have h3 := card_image_le (s := enlargeIter 1 {Q}) (f := fun e : Fin 4 → ZMod m ↦ enlargeIter 6 {e})
  have h4 := card_image_le (s := enlargeIter 1 {Q}) (f := fun e : Fin 4 → ZMod m ↦ enlargeIter 4 {e})
  have h5 := card_image_le (s := enlargeIter 2 {Q}) (f := fun e : Fin 4 → ZMod m ↦ enlargeIter 1 {e})
  have h6 := card_image_le (s := enlargeIter 1 {Q}) (f := fun e : Fin 4 → ZMod m ↦ enlargeIter 0 {e})
  omega

theorem mem_failPieces {Q : Fin 4 → ZMod m} {V : Finset (Fin 4 → ZMod m)} : V ∈ failPieces Q ↔
    ((∃ e, Near 1 Q e ∧ enlargeIter 6 {e} = V) ∨ ∃ e, Near 1 Q e ∧ enlargeIter 4 {e} = V) ∨ (∃ e, Near 2 Q e ∧ enlargeIter 1 {e} = V) ∨ ∃ e, Near 1 Q e ∧ enlargeIter 0 {e} = V := by
  simp only [failPieces, mem_union, mem_image, mem_enlargeIter, mem_singleton, exists_eq_left]

theorem isConn_of_mem_failPieces {Q : Fin 4 → ZMod m} {V : Finset (Fin 4 → ZMod m)} (h : V ∈ failPieces Q) : IsConn V := by
  rcases mem_failPieces.1 h with (⟨e, -, rfl⟩ | ⟨e, -, rfl⟩) | ⟨e, -, rfl⟩ | ⟨e, -, rfl⟩ <;> exact (isConn_singleton e).enlargeIter _

theorem subset_of_mem_failPieces {Q : Fin 4 → ZMod m} {V : Finset (Fin 4 → ZMod m)} (h : V ∈ failPieces Q) : V ⊆ enlargeIter 7 {Q} := by
  have key : ∀ {a b : ℕ} {e : Fin 4 → ZMod m}, Near a Q e → a + b ≤ 7 → enlargeIter b {e} ⊆ enlargeIter 7 {Q} := fun {a b e} h1 h2 c hc ↦ by
    obtain ⟨e', he', hc⟩ := mem_enlargeIter.1 hc
    rw [mem_singleton.1 he'] at hc
    exact mem_enlargeIter.2 ⟨Q, mem_singleton_self Q, (h1.trans hc).mono h2⟩
  rcases mem_failPieces.1 h with (⟨e, h1, rfl⟩ | ⟨e, h1, rfl⟩) | ⟨e, h1, rfl⟩ | ⟨e, h1, rfl⟩ <;> exact key h1 (by norm_num)

/-- **The number of boxes** of a union with the pieces `S i` and the pieces of the cubes of `F` (Core, `lem:step-components`(ii)). -/
theorem IsPieceCover.boxCount_le {ι : Type*} [Fintype ι] {S : ι → Finset (Fin 4 → ZMod m)} {F : Finset (Fin 4 → ZMod m)} (h : IsPieceCover (univ.image S ∪ F.biUnion failPieces) 100 X) :
    boxCount X ≤ ∑ i, (boxCount (S i) + 16) + 13889 * #F := by
  classical
  obtain ⟨𝓗, hcard, hsmall, hcov⟩ := h.cover
  have h1 : ∀ Y : Finset (Fin 4 → ZMod m), ∃ A : Finset (Fin 4 → ZMod m), #A = boxCount Y ∧ ∀ z ∈ Y, ∃ a ∈ A, z ∈ box a fun _ ↦ 50 := exists_boxCover
  choose A hA hAc using h1
  have h2 : ∀ Q : Fin 4 → ZMod m, ∃ a, enlargeIter 7 {Q} ⊆ box a fun _ ↦ 50 := fun Q ↦ by
    obtain ⟨a, ha⟩ := (isSmall_iff_exists_subset_box.2 ⟨Q, (box_one Q).symm.subset⟩ : IsSmall 1 {Q}).exists_enlargeIter_subset_box 7
    exact ⟨a, ha.trans fun c hc ↦ mem_box.2 fun μ ↦ mem_arc.2 ((mem_arc.1 (mem_box.1 hc μ)).trans_le (by norm_num))⟩
  choose a ha using h2
  have hpieces : #𝓗 ≤ Fintype.card ι + 868 * #F := by
    refine hcard.trans ((card_filter_le _ _).trans ((card_union_le _ _).trans (add_le_add card_image_le ?_)))
    refine card_biUnion_le.trans ((sum_le_sum fun Q _ ↦ card_failPieces_le Q).trans ?_)
    rw [sum_const, smul_eq_mul, mul_comm]
  calc boxCount X ≤ #((univ.biUnion fun i ↦ A (S i)) ∪ F.image a ∪ 𝓗.biUnion A) := by
        refine boxCount_le_of_cover fun c hc ↦ ?_
        rcases hcov c hc with ⟨V, hV, -, hcV⟩ | ⟨H, hH, hcH⟩
        · rcases mem_union.1 hV with hV | hV
          · obtain ⟨i, -, rfl⟩ := mem_image.1 hV
            obtain ⟨b, hb, hcb⟩ := hAc _ c hcV
            exact ⟨b, mem_union_left _ (mem_union_left _ (mem_biUnion.2 ⟨i, mem_univ i, hb⟩)), hcb⟩
          · obtain ⟨Q, hQ, hV⟩ := mem_biUnion.1 hV
            exact ⟨a Q, mem_union_left _ (mem_union_right _ (mem_image_of_mem a hQ)), ha Q (subset_of_mem_failPieces hV hcV)⟩
        · obtain ⟨b, hb, hcb⟩ := hAc _ c hcH
          exact ⟨b, mem_union_right _ (mem_biUnion.2 ⟨H, hH, hb⟩), hcb⟩
    _ ≤ (∑ i, boxCount (S i) + #F) + 16 * #𝓗 := by
        refine (card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans (add_le_add ?_ card_image_le)) ?_)
        · exact card_biUnion_le.trans (sum_le_sum fun i _ ↦ (hA _).le)
        · refine card_biUnion_le.trans ((sum_le_sum fun H hH ↦ (hA H).trans_le (hsmall H hH).boxCount_le).trans ?_)
          rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ _ := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, card_univ]
        omega

end Cubes

/-! ### The step -/

namespace StepFrame.StepTermData

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {Φ : StepFrame C G} {n : ℕ} {hk : n < C.k} {K : StepConsts G} {D : DensityCouplings N C} {t : FormedTerm C G n}
  {p : t.1.label.StepTermIndex hk} (d : Φ.StepTermData hk K D t p)

/-- **The set `S(Z)`** (Core, `def:component-sizes`(iii)) of a component `Z` of `Z_n` in a component of `Z_{n+1}`. -/
def oldPiece (X : (stepLabel d.T p.region p.R p.newΛ).largeComponents) (Z : OldIn d.T p.region p.R p.newΛ X.1) : Finset (C.r (n + 1) hk).Idx :=
  componentStep (C.r n hk.le) (C.r (n + 1) hk) (cover (C.pi n hk.le) (C.r n hk.le) Z.1.1)

/-- **What a nonvanishing density of a component gives**: the cascade in the component ends at the component, and at every cube of `𝖱` in the component the test of the fluctuation fails. -/
theorem cascade_of_weight_ne_zero (X : (stepLabel d.T p.region p.R p.newΛ).largeComponents) (y : t.1.stepTermField Φ.c t.2 d.T p.region p.R p.newΛ)
    (hw : d.weights.weight X (t.1.stepTermToBlock Φ.c t.2 d.T p.region p.R p.newΛ y) ((stepSplit t.2 d.T d.isRegionStep.newΛ_eq y).2 X) ≠ 0) :
    cascadeLimit 100 (C.badOf hk p.region (failingBonds (fluctMagnitude d.T.g (C.fluctOnBonds n hk _ (stepTermAout y))) d.t'))
        (C.cascadeStart hk p.region p.R ∪ (compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X.1)ᶜ) = (compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X.1)ᶜ ∧
      ∀ e ∈ p.R, sCube hk e ∈ compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X.1 →
        Φ.c.historyTests.ϑ n ≤ fluctuationTest hk (fluctMagnitude d.T.g (C.fluctOnBonds n hk _ (stepTermAout y))) e := by
  classical
  haveI := d.isWide
  have h1 := toStepWeights_weight_split (hΛ := d.isRegionStep.newΛ_eq)
    (stepLocalWeights d.A₀ d.γr_nonneg d.innerSet_subset d.m (WalkFamilies.gammaGap Φ.c.hG d.𝒲.R₀ d.𝒲.𝔫.rM) d.M_le d.isRegionStep.newΛ_eq d.isRegionStep.stateLocal d.t') X
    (t.1.stepTermToBlock Φ.c t.2 d.T p.region p.R p.newΛ y) y
  have h2 := h1.symm.trans_ne hw
  simp only [stepLocalWeights, LocalWeights.step, LocalWeights.mul, mul_ne_zero_iff] at h2
  obtain ⟨⟨-, -, h3, h4, -⟩, -⟩ := h2
  constructor
  · simp only [LocalWeights.region, LocalWeights.ofReal, CubeSystem.componentIndicator] at h3
    by_contra h5
    rw [ite_eq_right h5, Real.toNNReal_zero] at h3
    exact h3 rfl
  · intro e he heX
    simp only [LocalWeights.fluctTests, LocalWeights.ofReal] at h4
    by_contra h5
    refine h4 ?_
    rw [fluctFailProduct, sharpFailProduct, prod_eq_zero (mem_filter.2 ⟨he, heX⟩) (ite_eq_right h5), mul_zero, Real.toNNReal_zero]

/-- **The pieces of a component `𝒳`** (Core, the proof of `lem:step-components`): at a field at which the density of `𝒳` does not vanish and for a pair of `𝒳`, the component is covered by the sets `S(Z)` and the pieces of the
cubes with a failed test, with at most as many hulls. -/
theorem isPieceCover_compCubes (hK : 0 < Φ.K₁) (hK1 : Φ.K₁ ≤ 1) (hϑ : 0 < Φ.s.ϑ n) (hϑc : (Φ.c.ϑ n).toReal = Φ.s.ϑ n) (hZ : (C.r n hk.le).IsUnion (t.1.label.Z n))
    (X : (stepLabel d.T p.region p.R p.newΛ).largeComponents) (y : t.1.stepTermField Φ.c t.2 d.T p.region p.R p.newΛ) {q : Finset (C.s (n + 1) hk).Idx × Finset (C.s (n + 1) hk).Idx}
    (hq : q ∈ t.1.label.zetaPairs hk p.region (compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X.1))
    (hw : d.weights.weight X (t.1.stepTermToBlock Φ.c t.2 d.T p.region p.R p.newΛ y) ((stepSplit t.2 d.T d.isRegionStep.newΛ_eq y).2 X) ≠ 0) :
    open Classical in
    IsPieceCover (univ.image (d.oldPiece X) ∪ (d.failedCubes X.1 q y).biUnion failPieces) 100 (compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X.1) ∧
      ∀ V, (univ.image (d.oldPiece X) ∪ (d.failedCubes X.1 q y).biUnion failPieces).filter (· ⊆ compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X.1) = {V} →
        compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X.1 = if IsSmall 100 V then hull V else V := by
  classical
  obtain ⟨hlim, hR⟩ := d.cascade_of_weight_ne_zero X y hw
  set 𝒞 := compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X.1 with h𝒞
  set a := fluctMagnitude d.T.g (C.fluctOnBonds n hk _ (stepTermAout y)) with ha
  set 𝒱 := univ.image (d.oldPiece X) ∪ (d.failedCubes X.1 q y).biUnion failPieces with h𝒱
  have hXm := compCubes_mem X.2
  rw [show (StepChoice.ofCascade (ℓ := t.1.label) p.region p.R p.newΛ).newΛ = p.newΛ from d.isRegionStep.newΛ_eq] at hXm
  have hstart : (C.cascadeStart hk p.region p.R)ᶜ ⊆ p.newΛᶜ := compl_subset_compl.2 d.isRegionStep.Λ_sub
  have hsc : (C.cascadeStart hk p.region p.R)ᶜ = enlargeIter 2 (p.region : Finset (C.r (n + 1) hk).Idx)ᶜ ∪ enlarge (meet (C.s (n + 1) hk) (C.r (n + 1) hk) p.R) := by
    rw [CubeSystem.cascadeStart, sdiff_eq_inter_compl, compl_inter, compl_compl, compl_shrink]
  have hconn : ∀ Z ∈ t.1.label.largeComponents, IsConn (componentStep (C.r n hk.le) (C.r (n + 1) hk) (cover (C.pi n hk.le) (C.r n hk.le) Z)) := by
    intro Z hZ
    exact ((isTouchConn_of_mem_touchComponents hZ).cover (C.pi_side_dvd_r hk.le)).isConn_componentStep (C.r_side_dvd_r_of_le n.le_succ hk)
  -- the numbers of the tests
  have hts : d.t' = ENNReal.ofReal (Φ.K₁ * Φ.s.ϑ n) := d.threshold_eq
  have ht0 : d.t' ≠ 0 := by
    rw [hts]
    exact (ENNReal.ofReal_pos.2 (mul_pos hK hϑ)).ne'
  have htϑ : d.t' ≤ Φ.c.historyTests.ϑ n := by
    rw [hts]
    refine (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left hϑ.le hK1)).trans ?_
    rw [← hϑc]
    exact ENNReal.ofReal_toReal_le
  -- a cube of the component at an end of a failing bond has a failed test
  have hfail : ∀ b Q, d.t' ≤ a b → Q ∈ 𝒞 → ((C.r (n + 1) hk).cubeOf ((C.cells n hk.le).centre b.2) = Q ∨ (C.r (n + 1) hk).cubeOf ((C.cells n hk.le).centre (b.2 + unit _ b.1)) = Q) →
      Q ∈ d.failedCubes X.1 q y := by
    intro b Q hb hQ hbQ
    have h1 : C.unitBond n hk b ∈ (StepChoice.ofCascade (ℓ := t.1.label) p.region p.R p.newΛ).outerBonds p.newΛ := by
      by_contra h2
      rw [ha, fluctMagnitude, Scales.fluctOnBonds, dite_eq_right h2] at hb
      simp only [map_zero, norm_zero, mul_zero, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hb
      exact ht0 hb
    refine mem_filter.2 ⟨hQ, Or.inr ⟨b, h1, ENNReal.half_le_self.trans ?_, hbQ⟩⟩
    rw [ha, fluctMagnitude, Scales.fluctOnBonds, dite_eq_left h1, d.isRegionStep.g_eq] at hb
    exact hb
  -- a connected set in the complement of the start which meets the component lies in it
  have hin : ∀ {V : Finset (C.r (n + 1) hk).Idx}, IsConn V → V ⊆ (C.cascadeStart hk p.region p.R)ᶜ → ∀ c ∈ V, c ∈ 𝒞 → V ⊆ 𝒞 := fun hV hVs c hcV hc ↦
    hV.isTouchConn.subset_of_mem_touchComponents (hVs.trans hstart) hXm ⟨c, mem_inter.2 ⟨hcV, hc⟩⟩
  have hin' : ∀ {V : Finset (C.r (n + 1) hk).Idx}, IsConn V → V ⊆ (C.cascadeStart hk p.region p.R)ᶜ → ∀ c ∈ V, c ∈ 𝒞 → V ⊆ (C.cascadeStart hk p.region p.R ∪ 𝒞ᶜ)ᶜ := fun hV hVs c hcV hc e he ↦ by
    rw [compl_union, compl_compl]
    exact mem_inter.2 ⟨hVs he, hin hV hVs c hcV hc he⟩
  have hΩs : ∀ {Y : Finset (C.r (n + 1) hk).Idx}, Y ⊆ (p.region : Finset (C.r (n + 1) hk).Idx)ᶜ → enlargeIter 2 Y ⊆ (C.cascadeStart hk p.region p.R)ᶜ := fun hY ↦ by
    rw [hsc]
    exact (enlargeIter_mono hY 2).trans subset_union_left
  obtain ⟨hq1, hq2, hq3, hq4, hq5⟩ := mem_zetaPairs.1 hq
  have hlim' : 𝒞 ∈ touchComponents (cascadeLimit 100 (C.badOf hk p.region (failingBonds a d.t')) (C.cascadeStart hk p.region p.R ∪ 𝒞ᶜ))ᶜ := by
    rw [hlim, compl_compl, isTouchConn_iff_touchComponents_eq.1 (isTouchConn_of_mem_touchComponents hXm)]
    exact mem_singleton_self _
  refine cascadeLimit_component_cover (𝒱 := 𝒱) (fun V hV ↦ ?_) (fun c hc ↦ ?_) (fun i c hc hcb ↦ ?_) hlim'
  · -- the pieces are connected
    rcases mem_union.1 hV with hV | hV
    · obtain ⟨Z, -, rfl⟩ := mem_image.1 hV
      exact hconn _ Z.1.2
    · obtain ⟨Q, -, hV⟩ := mem_biUnion.1 hV
      exact isConn_of_mem_failPieces hV
  · -- they cover the complement of the start in the component
    rw [compl_union, compl_compl, mem_inter] at hc
    obtain ⟨hcs, hc𝒞⟩ := hc
    have hcs' := hcs
    rw [hsc] at hcs'
    rcases mem_union.1 hcs' with h | h
    · have h1 := (isTouchClosed_of_mem_touchComponents hXm).enlargeIter_inter (k := 2) (Y := (p.region : Finset (C.r (n + 1) hk).Idx)ᶜ) ((hΩs Subset.rfl).trans hstart)
      have h2 : c ∈ enlargeIter 2 ((p.region : Finset (C.r (n + 1) hk).Idx)ᶜ ∩ 𝒞) := h1 ▸ mem_inter.2 ⟨h, hc𝒞⟩
      obtain ⟨e, he, hec⟩ := mem_enlargeIter.1 h2
      obtain ⟨heΩ, he𝒞⟩ := mem_inter.1 he
      have h3 : e ∉ t.1.label.newΩ hk q.1 q.2 := fun h4 ↦ mem_compl.1 heΩ ((hq5 e he𝒞).1 h4)
      have hball : ∀ {j : ℕ} {f : (C.r (n + 1) hk).Idx}, enlargeIter j {f} ⊆ 𝒞 → (∀ e' ∈ enlargeIter j {f}, e' ∉ t.1.label.newΩ hk q.1 q.2) → Near j f e →
          c ∈ enlargeIter (j + 2) {f} ∧ enlargeIter (j + 2) {f} ⊆ (C.cascadeStart hk p.region p.R ∪ 𝒞ᶜ)ᶜ := by
        intro j f h4 h5 h6
        have h7 : enlargeIter (j + 2) {f} ⊆ (C.cascadeStart hk p.region p.R)ᶜ := by
          rw [← enlargeIter_enlargeIter]
          exact hΩs fun e' he' ↦ mem_compl.2 fun h ↦ h5 e' he' ((hq5 e' (h4 he')).2 h)
        have h8 : c ∈ enlargeIter (j + 2) {f} := mem_enlargeIter.2 ⟨f, mem_singleton_self f, h6.trans hec⟩
        exact ⟨h8, hin' ((isConn_singleton f).enlargeIter _) h7 c h8 hc𝒞⟩
      rcases notMem_newΩ_iff.1 h3 with h4 | h4 | h4
      · -- a cube with a failed second test
        obtain ⟨f, hf, hfe⟩ := mem_enlargeIter.1 h4
        have h5 : enlargeIter 2 {f} ⊆ enlargeIter 2 (meet _ (C.r (n + 1) hk) q.2) := enlargeIter_mono (singleton_subset_iff.2 hf) 2
        obtain ⟨h6, h7⟩ := hball (h5.trans hq4) (fun e' he' ↦ notMem_newΩ_iff.2 (Or.inl (h5 he'))) hfe
        obtain ⟨q', rfl, d0, hd0, ht⟩ := mem_meet.1 hf
        exact ⟨_, mem_union_right _ (mem_biUnion.2 ⟨sCube hk d0, mem_filter.2 ⟨(hq2 d0 hd0).1, Or.inl ⟨d0, mem_union_right _ hd0, rfl⟩⟩,
          mem_failPieces.2 (Or.inl (Or.inr ⟨_, Touch.parent (C.s_side_dvd_r hk) ht, rfl⟩))⟩), h6, h7⟩
      · -- a cube with a failed first test
        obtain ⟨f, hf, hfe⟩ := mem_enlargeIter.1 h4
        have h5 : enlargeIter 4 {f} ⊆ enlargeIter 4 (meet _ (C.r (n + 1) hk) q.1) := enlargeIter_mono (singleton_subset_iff.2 hf) 4
        obtain ⟨h6, h7⟩ := hball (h5.trans hq3) (fun e' he' ↦ notMem_newΩ_iff.2 (Or.inr (Or.inl (h5 he')))) hfe
        obtain ⟨q', rfl, d0, hd0, ht⟩ := mem_meet.1 hf
        exact ⟨_, mem_union_right _ (mem_biUnion.2 ⟨sCube hk d0, mem_filter.2 ⟨(hq1 d0 hd0).1, Or.inl ⟨d0, mem_union_left _ hd0, rfl⟩⟩,
          mem_failPieces.2 (Or.inl (Or.inl ⟨_, Touch.parent (C.s_side_dvd_r hk) ht, rfl⟩))⟩), h6, h7⟩
      · -- a component of the old region
        obtain ⟨f, hf, hfe⟩ := mem_enlargeIter.1 h4
        obtain ⟨q', hq', c0, hc0, ht⟩ := mem_meet.1 hf
        have hxZ : (C.pi n hk.le).centre c0 ∈ t.1.label.Z n := (mem_largeCubes _).1 hc0 (centre_mem_sites c0)
        have hZ0 := compAt_mem_largeComponents hxZ
        have hx0 := mem_unionSites_compAt hxZ
        set Z0 := t.1.label.compAt ((C.pi n hk.le).centre c0) with hZ0d
        have hc0Z : c0 ∈ Z0 := by
          have := mem_unionSites.1 hx0
          rwa [cubeOf_centre] at this
        have hS : componentStep (C.r n hk.le) (C.r (n + 1) hk) (cover (C.pi n hk.le) (C.r n hk.le) Z0) = enlargeIter 10 (meet (C.pi n hk.le) (C.r (n + 1) hk) Z0) :=
          congrArg (enlargeIter 10) (meet_cover (C.pi_side_dvd_r hk.le) (C.r_side_dvd_r_of_le n.le_succ hk) (isUnion_r_of_mem_largeComponents hZ hZ0))
        have hVs : componentStep (C.r n hk.le) (C.r (n + 1) hk) (cover (C.pi n hk.le) (C.r n hk.le) Z0) ⊆ (C.cascadeStart hk p.region p.R)ᶜ := by
          obtain ⟨P, -, Q, -, hPQ⟩ := mem_newRegions.1 p.region.2
          rw [hS, ← enlargeIter_enlargeIter 8 2]
          refine hΩs fun e' he' ↦ mem_compl.2 fun h5 ↦ ?_
          rw [← hPQ] at h5
          exact notMem_newΩ_iff.2 (Or.inr (Or.inr (enlargeIter_mono (meet_mono (subset_of_mem_touchComponents hZ0)) 8 he'))) h5
        have hcV : c ∈ componentStep (C.r n hk.le) (C.r (n + 1) hk) (cover (C.pi n hk.le) (C.r n hk.le) Z0) := by
          rw [hS]
          exact mem_enlargeIter.2 ⟨f, mem_meet.2 ⟨q', hq', c0, hc0Z, ht⟩, hfe.trans hec⟩
        have hV𝒞 := hin (hconn _ hZ0) hVs c hcV hc𝒞
        have hxX : (C.pi n hk.le).centre c0 ∈ (C.pi (n + 1) (stepLabel d.T p.region p.R p.newΛ).ord_le).unionSites X.1 := by
          rw [← unionSites_compCubes X.2, mem_unionSites, cubeOf_centre_eq_parent ((C.pi_side_dvd_r hk.le).trans (C.r_side_dvd_r_of_le n.le_succ hk))]
          refine hV𝒞 ?_
          rw [hS]
          exact subset_enlargeIter _ _ (mem_meet.2 ⟨c0, rfl, c0, hc0Z, near_refl _ _⟩)
        have hstep : stepComp d.T p.region p.R p.newΛ (.inl ⟨Z0, hZ0⟩) = X.1 := (stepComp_inl d.T (X := ⟨Z0, hZ0⟩) hx0).trans (compAt_eq_of_mem X.2 hxX)
        exact ⟨_, mem_union_left _ (mem_image.2 ⟨⟨⟨Z0, hZ0⟩, hstep⟩, mem_univ _, rfl⟩), hcV, hin' (hconn _ hZ0) hVs c hcV hc𝒞⟩
    · -- a cube with a failed test of the fluctuation
      obtain ⟨e, he, hec⟩ := mem_enlarge.1 h
      have hball : ∀ f ∈ meet (C.s (n + 1) hk) (C.r (n + 1) hk) p.R, enlargeIter 1 {f} ⊆ (C.cascadeStart hk p.region p.R)ᶜ := fun f hf ↦ by
        rw [hsc]
        exact (enlarge_mono (singleton_subset_iff.2 hf)).trans subset_union_right
      have hcV : c ∈ enlargeIter 1 {e} := mem_enlargeIter.2 ⟨e, mem_singleton_self e, hec⟩
      have he𝒞 : e ∈ 𝒞 := hin ((isConn_singleton e).enlargeIter 1) (hball e he) c hcV hc𝒞 (subset_enlargeIter 1 _ (mem_singleton_self e))
      obtain ⟨q', hq', d0, hd0, ht⟩ := mem_meet.1 he
      have hR0e : Touch (sCube hk d0) e := hq' ▸ Touch.parent (C.s_side_dvd_r hk) ht
      have hR0 := hin ((isConn_singleton (sCube hk d0)).enlargeIter 1) (hball _ (mem_meet.2 ⟨d0, rfl, d0, hd0, near_refl _ _⟩)) e (mem_enlargeIter.2 ⟨_, mem_singleton_self _, hR0e⟩) he𝒞
      obtain ⟨b, hb, hab⟩ : ∃ b ∈ deviationBonds n hk d0, Φ.c.historyTests.ϑ n ≤ a b := by
        by_contra! h1
        exact absurd ((fluctuationTest_lt_iff (lt_of_lt_of_le (pos_iff_ne_zero.2 ht0) htϑ)).2 h1) (not_lt.2 (hR d0 hd0 (hR0 (subset_enlargeIter 1 _ (mem_singleton_self _)))))
      have h1 : ∀ x, x ∈ cubeSupport C (n + 1) hk d0 2 → Touch (sCube hk d0) ((C.r (n + 1) hk).cubeOf x) := fun x hx ↦ by
        obtain ⟨f, hf, hfx⟩ := mem_enlarge.1 (mem_unionSites.1 (cubeSupport_two_subset_unionSites_enlarge C (n + 1) hk d0 hx))
        rw [mem_singleton.1 hf] at hfx
        exact hfx
      obtain ⟨Q, hQ, hbQ⟩ : ∃ Q, Touch (sCube hk d0) Q ∧ ((C.r (n + 1) hk).cubeOf ((C.cells n hk.le).centre b.2) = Q ∨ (C.r (n + 1) hk).cubeOf ((C.cells n hk.le).centre (b.2 + unit _ b.1)) = Q) := by
        rcases Scales.mem_bondsMeeting.1 (C.stepStarBonds_subset _ _ _ hb) with h2 | h2
        · exact ⟨_, h1 _ h2, Or.inl rfl⟩
        · exact ⟨_, h1 _ h2, Or.inr rfl⟩
      have hQF := hfail b Q (htϑ.trans hab) (hR0 (mem_enlargeIter.2 ⟨_, mem_singleton_self _, hQ⟩)) hbQ
      have hQe : Near (1 + 1) Q e := Near.trans hQ.symm hR0e
      have hV : enlargeIter 1 {e} ∈ failPieces Q := mem_failPieces.2 (Or.inr (Or.inl ⟨e, hQe, rfl⟩))
      have hVΛ : enlargeIter 1 {e} ⊆ (C.cascadeStart hk p.region p.R ∪ 𝒞ᶜ)ᶜ := hin' ((isConn_singleton e).enlargeIter 1) (hball e he) c hcV hc𝒞
      have hV𝒱 : enlargeIter 1 {e} ∈ 𝒱 := mem_union_right _ (mem_biUnion.2 ⟨Q, hQF, hV⟩)
      exact ⟨_, hV𝒱, hcV, hVΛ⟩
  · -- a removed cube touches a cube with a failed test
    have h1 : ∀ e, e ∉ cascade 100 (C.badOf hk p.region (failingBonds a d.t')) (C.cascadeStart hk p.region p.R ∪ 𝒞ᶜ) (i + 1) → e ∈ 𝒞 := fun e he ↦ by
      by_contra h2
      have h3 : e ∈ cascadeLimit 100 (C.badOf hk p.region (failingBonds a d.t')) (C.cascadeStart hk p.region p.R ∪ 𝒞ᶜ) := by
        rw [hlim]
        exact mem_compl.2 h2
      exact he (cascadeLimit_subset_cascade (i + 1) h3)
    have h2 : ∀ e ∈ enlarge (C.badOf hk p.region (failingBonds a d.t') (cascade 100 (C.badOf hk p.region (failingBonds a d.t')) (C.cascadeStart hk p.region p.R ∪ 𝒞ᶜ) i)), e ∈ 𝒞 := fun e he ↦ h1 e fun h3 ↦ by
      rw [cascade_succ] at h3
      exact (mem_sdiff.1 (fill_subset _ _ h3)).2 he
    obtain ⟨e, he, hec⟩ := mem_enlarge.1 hcb
    have he' := h2 e (subset_enlarge _ he)
    obtain ⟨b, hb, hbe⟩ := Scales.mem_endCubes.1 he
    refine mem_union_right _ (mem_biUnion.2 ⟨e, hfail b e (mem_failingBonds.1 (mem_inter.1 hb).2) he' hbe, mem_failPieces.2 (Or.inr (Or.inr ⟨c, hec, rfl⟩))⟩)

/-- The number `𝖿_𝒳` is that of all cubes, or that of the cubes with a failed test at a field and for a pair at which the density does not vanish. -/
theorem failures_eq (X : (stepLabel d.T p.region p.R p.newΛ).largeComponents) : d.failures X = #(compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X.1) ∨
    ∃ y : t.1.stepTermField Φ.c t.2 d.T p.region p.R p.newΛ, ∃ q ∈ t.1.label.zetaPairs hk p.region (compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X.1),
      d.weights.weight X (t.1.stepTermToBlock Φ.c t.2 d.T p.region p.R p.newΛ y) ((stepSplit t.2 d.T d.isRegionStep.newΛ_eq y).2 X) ≠ 0 ∧ d.failures X = #(d.failedCubes X.1 q y) := by
  have h0 : d.failures X ∈ insert #(compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X.1) _ := Nat.sInf_mem (Set.insert_nonempty _ _)
  rcases h0 with h | ⟨y, q, hq, hw, -, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨y, q, hq, hw, h⟩

/-- **The components after a step without failed tests** (Core, `lem:step-components`(i)): a component `𝒳` with `𝖿_𝒳 = 0` contains a component of `Z_n`; if it contains only one, `Z`, it is `S(Z)`, or the smallest product of
intervals which contains `S(Z)` if this set lies in a cube of side `100 s_{n+1}`, and then it lies in every product of intervals which contains `S(Z)`. -/
theorem compCubes_eq_of_failures_eq_zero (hK : 0 < Φ.K₁) (hK1 : Φ.K₁ ≤ 1) (hϑ : 0 < Φ.s.ϑ n) (hϑc : (Φ.c.ϑ n).toReal = Φ.s.ϑ n) (hZ : (C.r n hk.le).IsUnion (t.1.label.Z n))
    (X : (stepLabel d.T p.region p.R p.newΛ).largeComponents) (hf : d.failures X = 0) :
    Nonempty (OldIn d.T p.region p.R p.newΛ X.1) ∧ ∀ Z : OldIn d.T p.region p.R p.newΛ X.1, (∀ Z' : OldIn d.T p.region p.R p.newΛ X.1, Z' = Z) →
      (¬IsSmall 100 (d.oldPiece X Z) → compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X.1 = d.oldPiece X Z) ∧
      (IsSmall 100 (d.oldPiece X Z) → compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X.1 = hull (d.oldPiece X Z) ∧
        ∀ c l, d.oldPiece X Z ⊆ box c l → compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X.1 ⊆ box c l) := by
  classical
  rcases d.failures_eq X with h | ⟨y, q, hq, hw, h⟩
  · have h1 := nonempty_of_mem_touchComponents (compCubes_mem X.2)
    exact absurd (card_eq_zero.1 (h.symm.trans hf)) h1.ne_empty
  obtain ⟨h1, h2⟩ := d.isPieceCover_compCubes hK hK1 hϑ hϑc hZ X y hq hw
  rw [card_eq_zero.1 (h.symm.trans hf), biUnion_empty, union_empty] at h1 h2
  obtain ⟨V, hV⟩ := h1.nonempty
  obtain ⟨hV, hVX⟩ := mem_filter.1 hV
  obtain ⟨Z₀, -, rfl⟩ := mem_image.1 hV
  refine ⟨⟨Z₀⟩, fun Z hun ↦ ?_⟩
  obtain rfl := hun Z₀
  have h3 := h2 (d.oldPiece X Z₀) (by
    ext V
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨h4, -⟩
      obtain ⟨Z', -, rfl⟩ := mem_image.1 h4
      rw [hun Z']
    · rintro rfl
      exact ⟨hV, hVX⟩)
  refine ⟨fun h4 ↦ h3.trans (ite_eq_right h4), fun h4 ↦ ⟨h3.trans (ite_eq_left h4), fun c l h5 ↦ ?_⟩⟩
  rw [h3, ite_eq_left h4]
  exact (((isTouchConn_of_mem_touchComponents Z₀.1.2).cover (C.pi_side_dvd_r hk.le)).isConn_componentStep (C.r_side_dvd_r_of_le n.le_succ hk)).hull_subset_box h5

/-- **The size of a component after a step** (Core, `lem:step-components`(ii)), with `C_𝖥 = 13889`. -/
theorem boxCount_compCubes_le (hK : 0 < Φ.K₁) (hK1 : Φ.K₁ ≤ 1) (hϑ : 0 < Φ.s.ϑ n) (hϑc : (Φ.c.ϑ n).toReal = Φ.s.ϑ n) (hZ : (C.r n hk.le).IsUnion (t.1.label.Z n))
    (X : (stepLabel d.T p.region p.R p.newΛ).largeComponents) :
    boxCount (compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X.1) ≤ ∑ Z : OldIn d.T p.region p.R p.newΛ X.1, (boxCount (d.oldPiece X Z) + 16) + 13889 * d.failures X := by
  rcases d.failures_eq X with h | ⟨y, q, hq, hw, h⟩
  · have h1 : boxCount (compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X.1) ≤ #(compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X.1) :=
      boxCount_le_of_cover fun z hz ↦ ⟨z, hz, mem_box.2 fun μ ↦ mem_arc.2 (by rw [sub_self, ZMod.val_zero]; norm_num)⟩
    rw [h]
    omega
  · rw [h]
    exact (d.isPieceCover_compCubes hK hK1 hϑ hϑc hZ X y hq hw).1.boxCount_le

end StepFrame.StepTermData

end CoreLean.WilsonLoop

end

end
