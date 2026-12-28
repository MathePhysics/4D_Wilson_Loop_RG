module

public import CoreLean.WilsonLoop.Core.CreatedQuadGrid
public import CoreLean.WilsonLoop.Core.PairTermGrid

@[expose] public section

/-!
# Cubes, terms, and fields under the extended grid map

Core (`BALABAN_CORE.tex`), `cor:step-r-invariance`(ii): the grid map of the step is given on `W`, and the potentials `𝐕_𝐑(Y)`, `Y^{∼3} ⊂ Z ⊂ W`, are transported by
an extension of it to a neighbourhood of `Z`. On the cubes, the terms, and the bonds inside `Z` the two maps agree.

* `StepMap.cubeφ_ext`, `StepMap.finerMap_ext`: the images of the cubes and of the terms.
* `StepMap.im_coarse`, `StepMap.finerMap_hat`: the operations `Y ↦ Y^{∼3}` and `X ↦ X̂` are carried.
* `StepMap.push_real`: the transport of a real pair is real.
* `StepMap.yRegion`: the domain `Y` satisfies the conditions of the transport of the walks.
* `StepMap.field_ext`: corresponding small fields on the bonds of `Y` are transported fields.
-/

open Set
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField LatticePaths
  ActStep Contracted Contracted.Grid RetainedVariational GridMaps BlockFormDirichlet.LayerBump
open CoreLean.WilsonLoop (FinerIdx gset_enlarge_subset wcells gcells gset_eq_gcells gcells_subset_lat)

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒢 𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}
  {𝒞' : StepCouplings ρ 𝒢' α₀ α₁ E₀} {X : FluctStep 𝔫 𝒢 𝒞} {X' : FluctStep 𝔫 𝒢' 𝒞'}
  {𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀}
  {W : Finset (scaleGrid 𝒢.S (n + 1)).Idx} {F : WalkNums} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
  {O : StepObjs hG 𝔫.rM F 𝒢.step.lt_k X.hmw X.hC 𝒢.ΩD 𝒢.Q 𝒢.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {O' : StepObjs hG 𝔫.rM F 𝒢'.step.lt_k X'.hmw X'.hC 𝒢'.ΩD 𝒢'.Q 𝒢'.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}

namespace StepMap

variable (m : StepMap X X' 𝒱 W) {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hZ : Z ⊆ W)

include hZ in
/-- **The operation `Y ↦ Y^{∼3}` is carried.** -/
theorem im_coarse {Y : Finset (scaleGrid 𝒢.S n).Idx} (hY : coarseSet 𝒢.S 𝒢.step.lt_k Y ⊆ Z) :
    coarseSet 𝒢'.S 𝒢'.step.lt_k (Y.image (m.D.φ n)) = m.im (coarseSet 𝒢.S 𝒢.step.lt_k Y) := by
  have h3 := tilde3_sub (hj := 𝒢.step.lt_k) (hY.trans hZ)
  unfold coarseSet prime
  rw [m.D.isoN.tilde_image ((Contracted.Grid.subset_tilde _).trans ((Contracted.Grid.subset_tilde _).trans h3)), m.D.isoN.tilde_image ((Contracted.Grid.subset_tilde _).trans h3), m.D.isoN.tilde_image h3]
  exact Finset.image_image.trans ((Finset.image_congr fun c hc => m.D.K_map (h3 hc)).trans Finset.image_image.symm)

/-- **The set `X̂` of the image of a term** is the image of `X̂`. -/
theorem finerMap_hat {i : FinerIdx 𝒢.step.lt_k.le} (hi : coarseSet 𝒢.S 𝒢.step.lt_k i.hat ⊆ W) :
    (i.map m.τ : FinerIdx 𝒢'.step.lt_k.le).hat = i.hat.image (m.D.φ n) :=
  FinerIdx.hat_map m.τ (StepGrid.k_same 𝒢 𝒢') (StepGrid.L_same 𝒢 𝒢') (StepGrid.mM_same 𝒢 𝒢') 𝒢.step.lt_k fun _ hx =>
    gset_mono hi (gset_enlarge_subset 𝒢.step.lt_k _ (gset_mono (i.natural_subset_enlarge (Finset.Subset.refl _)) hx))

/-- **The transport of a real pair is real.** -/
theorem push_real {q : PairOn (N := N) 𝒢.S (X.gs Z)} (hq : 𝒢.PairReal q) : 𝒢'.PairReal (m.push hZ q) := by
  have him : (m.D.restr hZ).W.τ.map '' gfine 𝒢.S (n + 1) Z = gfine 𝒢'.S (n + 1) (m.im Z) := (m.D.restr hZ).image_gfine
  have key : ∀ b : XBonds 𝒢'.S (X'.gs (m.im Z)), (m.push hZ q).1 b ∈ G.carrier ∧ (m.push hZ q).2 b ∈ G.lie := by
    rintro ⟨⟨μ', y⟩, hb⟩
    obtain ⟨x, hx, rfl⟩ := him.ge hb.1
    obtain ⟨μ, rfl⟩ := m.τ.σ.surjective μ'
    have hbx : (μ, x) ∈ supportBondSet 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) := by
      refine (GridMaps.WGrid.supportBond_map_iff (G := (m.D.restr hZ).W) (W := gfine 𝒢.S (n + 1) Z) Set.Subset.rfl hx μ).1 ?_
      rw [him]; exact hb
    obtain ⟨h3, h4⟩ := m.push_corr hZ q μ x hbx hb
    exact ⟨Set.mem_of_eq_of_mem h3 (hq.1 _), Set.mem_of_eq_of_mem h4 (hq.2 _)⟩
  exact ⟨fun b => (key b).1, fun b => (key b).2⟩

omit [NeZero N] in
/-- The sites within `4` fine steps of a site of `Z` lie in the neighbourhood of `Z`. -/
theorem _root_.CoreLean.GridMaps.ofs_mem_nearZ {S : SeqDom} {Zs : Set (Tor (ellT S.L S.mT))} {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ RetainedSmallField.fineSet S Zs) {w : Fin 4 → ℤ} (hw : ∀ ν, |w ν| ≤ 4) : ofs x w ∈ nearZ S n Zs := by
  refine ⟨x, hx, (dinf_ofs_self_le x (B := 4) hw).trans ?_⟩
  have h1 : 1 ≤ S.L ^ (S.mM + n) := Nat.one_le_pow _ _ S.Lpos
  omega

section Maps

variable {X₀ : Set (Site (SequenceAverages.N0 𝒢.S))} {τ : GridMap 𝒢.S 𝒢'.S n X₀}
  (hmap : ∀ x ∈ RetainedSmallField.fineSet 𝒢.S (X.gs Z), τ.map x = m.τ.map x)
include hmap

/-- The image of a cube whose centre lies in `Z`. -/
theorem cubeφ_ext {i : ℕ} {c : (scaleGrid 𝒢.S i).Idx} (hc : 𝒢.S.ef (refSite (N := SequenceAverages.N0 𝒢.S) 𝒢.S.L 𝒢.S.mM i c) ∈ X.gs Z) :
    cubeφ τ i c = cubeφ m.τ i c := by
  have e := hmap _ hc
  unfold cubeφ GridMap.cubeIdx
  rw [e]

/-- The image of a set of cubes of `π_n` in `Z`. -/
theorem image_ext {Y : Finset (scaleGrid 𝒢.S n).Idx} (hYZ : gset 𝒢.S n Y ⊆ X.gs Z) : Y.image (cubeφ τ n) = Y.image (m.D.φ n) :=
  Finset.image_congr fun c hc => m.cubeφ_ext hmap (hYZ (mem_iUnion₂.2 ⟨c, hc, refSite_mem_cell 𝒢.S n c⟩))

/-- The image of a term with `X̂^{∼3} ⊂ Z`. -/
theorem finerMap_ext {i : FinerIdx 𝒢.step.lt_k.le} (hi : coarseSet 𝒢.S 𝒢.step.lt_k i.hat ⊆ Z) :
    (i.map τ : FinerIdx 𝒢'.step.lt_k.le) = i.map m.τ := by
  refine Sigma.ext rfl (heq_of_eq (Finset.image_congr fun c hc => m.cubeφ_ext hmap (i.dom_subset_coarse hi ?_)))
  exact mem_iUnion₂.2 ⟨c, WilsonLoop.Cubes.subset_enlargeIter 3 i.2 hc, refSite_mem_cell 𝒢.S i.1 c⟩

end Maps

variable (D : StepGrid 𝒢 𝒢' O O' (X.gs Z) (X'.gs (m.im Z))) (hσ : D.τ.σ = m.τ.σ)
  (hmap : ∀ x ∈ RetainedSmallField.fineSet 𝒢.S (X.gs Z), D.τ.map x = m.τ.map x)
include hmap

include hZ in
/-- **The region of the walks of `Y`**, for `Y^{∼3} ⊂ Z`. -/
theorem yRegion (hZc : (scaleGrid 𝒢.S (n + 1)).Conn Z) {Y : Finset (scaleGrid 𝒢.S n).Idx} (hY : (scaleGrid 𝒢.S n).Conn Y)
    (hYZ : coarseSet 𝒢.S 𝒢.step.lt_k Y ⊆ Z) (hY' : (scaleGrid 𝒢'.S n).Conn (Y.image (m.D.φ n)))
    (hYZ' : coarseSet 𝒢'.S 𝒢'.step.lt_k (Y.image (m.D.φ n)) ⊆ m.im Z) :
    WGrid.YRegion D.W (wcells 𝒢.S n 𝔫.mw X.hmw X.hC Y) := by
  have hmn : 𝒢.S.mM + n ≤ 𝒢.S.mT + 𝒢.S.k := Nat.add_le_add 𝒢.S.mM_le 𝒢.step.lt_k.le
  have hmn' : 𝒢'.S.mM + n ≤ 𝒢'.S.mT + 𝒢'.S.k := Nat.add_le_add 𝒢'.S.mM_le 𝒢'.step.lt_k.le
  have h1 : 𝒢.YIn (gset 𝒢.S n Y) (X.gs Z) := FluctStep.yIn_of_covers (X := X) hY (Finset.Subset.refl _) hYZ
  have h2 : 𝒢'.YIn (gset 𝒢'.S n (Y.image (m.D.φ n))) (X'.gs (m.im Z)) := FluctStep.yIn_of_covers (X := X') hY' (Finset.Subset.refl _) hYZ'
  have h3 : gset 𝒢.S n Y ⊆ X.gs Z := subset_union_left.trans h1.2
  have h4 := m.maps_fine hZ (subset_fineSet 𝒢.step.lt_k hYZ) h3 (subset_union_left.trans h2.2)
  have h5 : MapsOnto 𝒢 𝒢' D.τ (gset 𝒢.S n Y) (gset 𝒢'.S n (Y.image (m.D.φ n))) := (Set.image_congr fun x hx => hmap x (h3 hx)).trans h4
  have h6 := D.region (X.zcond (hZ.trans m.sub) hZc) (X'.zcond (m.im_sub hZ) ((m.im_conn hZ).2 hZc)) h1 h2 h5 hmn hmn'
  have h7 : cellsOf 𝒢.S n hmn (gset 𝒢.S n Y) = gcells 𝒢.S n Y := by
    rw [gset_eq_gcells]
    exact cellsOf_cubesOf hmn (Finset.mem_powerset.2 fun c hc => (Set.Finite.mem_toFinset _).2 (gcells_subset_lat 𝒢.step.lt_k.le Y (Finset.mem_coe.2 hc)))
  rw [h7] at h6
  exact h6

include hσ in
/-- **Corresponding small fields are transported fields**: a field which corresponds to `A` on the bonds of `𝖲` in `Y` and vanishes at the other bonds is `τ_*A`. -/
theorem field_ext {Y : Finset (scaleGrid 𝒢.S n).Idx} (hYZ : coarseSet 𝒢.S 𝒢.step.lt_k Y ⊆ Z)
    (hYZ' : coarseSet 𝒢'.S 𝒢'.step.lt_k (Y.image (m.D.φ n)) ⊆ m.im Z) {t : ℝ} {A : 𝒢.Fld} (hA : A ∈ SmallFd G (S₀ 𝒢.S n 𝒢.bs Y) t) {A' : 𝒢'.Fld}
    (hA' : A' ∈ SmallFd G (S₀ 𝒢'.S n 𝒢'.bs (Y.image (m.D.φ n))) t) (hAA : ∀ b b', (m.D.restr hZ).BRel b b' → A' b'.1 b'.2 = A b.1 b.2) :
    A' = D.W.transportNL A := by
  have hn : n ≤ 𝒢.S.k := 𝒢.step.lt_k.le
  have hn' : n ≤ 𝒢'.S.k := 𝒢'.step.lt_k.le
  have hsub : RetainedSmallField.fineSet 𝒢.S (X.gs Z) ⊆ nearZ 𝒢.S n (X.gs Z) := sub_nearZ _ _ _
  -- the fine sites of the points of the two lattices
  have up : ∀ y : Site (nn (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n), upN (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n y = SFCov.ups (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n y := fun y => by
    rw [upN_eq_upTo, RetainedUnit.ups_eq_upTo]
  have up' : ∀ y : Site (nn (hS 𝒢'.S) 𝒢'.S.mT 𝒢'.S.k n), upN (hS 𝒢'.S) 𝒢'.S.mT 𝒢'.S.k n y = SFCov.ups (hS 𝒢'.S) 𝒢'.S.mT 𝒢'.S.k n y := fun y => by
    rw [upN_eq_upTo, RetainedUnit.ups_eq_upTo]
  -- corresponding bonds
  have hrel : ∀ b b', (m.D.restr hZ).BRel b b' → upN (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n b.2 ∈ nearZ 𝒢.S n (X.gs Z) ∧ b' = (D.τ.σ b.1, D.W.τn b.2) := fun b b' hbb => by
    obtain ⟨e1, e2⟩ := (m.D.restr hZ).brel_ups hbb
    obtain ⟨x, hx, l1, -⟩ := (m.D.restr hZ).brel_end hbb
    have hbx : SFCov.ups (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n b.2 ∈ RetainedSmallField.fineSet 𝒢.S (X.gs Z) := by rw [ups_of_ef hn l1]; exact hx
    have h1 : upN (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n b.2 ∈ nearZ 𝒢.S n (X.gs Z) := by rw [up]; exact hsub hbx
    refine ⟨h1, Prod.ext (e1.trans (congrFun (congrArg _ hσ.symm) _)) (RetainedUnit.ups_injective' _ _ _ n hn' ?_)⟩
    have h2 : upN (hS 𝒢'.S) 𝒢'.S.mT 𝒢'.S.k n (D.W.τn b.2) = D.τ.map (upN (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n b.2) := D.W.upN_τn h1
    exact e2.symm.trans (((up' _).symm.trans (h2.trans ((congrArg D.τ.map (up b.2)).trans (hmap _ hbx)))).symm)
  funext μ' y'
  show A' μ' y' = D.W.transportN A μ' y'
  by_cases h' : (μ', y') ∈ S₀ 𝒢'.S n 𝒢'.bs (Y.image (m.D.φ n))
  · obtain ⟨b, hbb⟩ := (m.D.restr hZ).brel_ex' X'.bs_sub (m.corr hZ) hYZ' (b' := (μ', y')) h'
    obtain ⟨h1, e⟩ := hrel _ _ hbb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact (hAA _ _ hbb).trans (WGrid.transportN_τn (G := D.W) A h1 b.1).symm
  · rw [hA'.2.1 μ' y' h']
    by_cases hex : ∃ z, upN (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n z ∈ nearZ 𝒢.S n (X.gs Z) ∧ D.W.τn z = y'
    · obtain ⟨z, hz, rfl⟩ := hex
      obtain ⟨μ, rfl⟩ := D.τ.σ.surjective μ'
      refine Eq.trans ?_ (WGrid.transportN_τn (G := D.W) A hz μ).symm
      by_cases h : (μ, z) ∈ S₀ 𝒢.S n 𝒢.bs Y
      · obtain ⟨b', hbb⟩ := (m.D.restr hZ).brel_ex X.bs_sub (m.corr hZ) hYZ h
        obtain ⟨-, rfl⟩ := hrel _ _ hbb
        exact (hA'.2.1 _ _ h').symm.trans (hAA _ _ hbb)
      · exact (hA.2.1 _ _ h).symm
    · exact (show D.W.transportN A μ' y' = 0 by unfold WGrid.transportN; exact dite_eq_right hex).symm

end StepMap

end WalkFamilies
end CoreLean

end
