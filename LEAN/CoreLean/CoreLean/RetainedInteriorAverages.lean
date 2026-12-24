module

public import CoreLean.RetainedInteriorAveragesStep
public import CoreLean.RetainedInteriorAveragesTruncation

@[expose] public section

/-! The interior averages and the conclusions for truncated sequences. -/

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedInteriorAverages

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages
  LatticePaths LatticeKappa BlockPaths RelativeAverage RegularAverages AxialReference
  RetainedGauge RetainedAxialSmallness RetainedCloseTransports RetainedInteriorStraddling
  RetainedRegionalRegularAverages RetainedStraddlingRegularity RetainedInteriorParentChain
  RetainedInteriorAveragesStep RetainedInteriorAveragesTruncation

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)

/-- The bound in the conclusion of the interior-averages lemma. -/
def interiorRadius (S : SeqDom) (N : ℕ) (α₀ α₁ : ℝ) : ℝ :=
  (1 + 48 * Real.pi * S.L) * α₁ + 5 * (S.L : ℝ) ^ 2 * (59 * Real.sqrt N) * α₀

/-- The terminal bound before adding the geometric sum of the finer errors. -/
def terminalRadius (S : SeqDom) (N : ℕ) (α₀ α₁ : ℝ) : ℝ :=
  (1 + 48 * Real.pi * S.L) * α₁ + 2 * (S.L : ℝ) ^ 2 * (59 * Real.sqrt N) * α₀

/-- The interior relative bounds on positive bonds and all truncated
layer data, using the same fine fields on every prefix. -/
structure InteriorAveragesData (S : SeqDom) (U₀ U : Cfg[S]) (α₀ α₁ : ℝ) : Prop where
  bond : ∀ j ≤ S.k, ∀ x : Level[S,j], ∀ ν : Fin 4,
    (levelPoint S j x ∈ S.Ω j ∨ levelPoint S j (x + unit _ ν) ∈ S.Ω j) →
      levelDelta S U₀ U j x ν ≤ interiorRadius S N α₀ α₁
  truncated : ∀ m ≤ S.k, ∀ c : LBond (S.truncate m),
    ‖((layerData (S.truncate m) U c * (layerData (S.truncate m) U₀ c)⁻¹ : GLN) : Mat) - 1‖ ≤
      interiorRadius S N α₀ α₁

/-- The exact interior-averages conclusion, using the padded version of the
truncated domain sequence with the same fine lattice. -/
structure InteriorAveragesConclusion {G : GaugeGroup N} (S : SeqDom) (hG : G.LieInput)
    (U₀ U : Cfg[S]) (α₀ α₁ : ℝ) : Prop where
  bond : ∀ j ≤ S.k, ∀ x : Level[S,j], ∀ ν : Fin 4,
    (levelPoint S j x ∈ S.Ω j ∨ levelPoint S j (x + unit _ ν) ∈ S.Ω j) →
      levelDelta S U₀ U j x ν ≤ interiorRadius S N α₀ α₁
  orientedBond : ∀ j ≤ S.k, ∀ b : Bond (nn (hS S) S.mT S.k j),
    (levelPoint S j b.site ∈ S.Ω j ∨ levelPoint S j b.plus ∈ S.Ω j) →
      ‖(((averaged S U j).val b * ((averaged S U₀ j).val b)⁻¹ : GLN) : Mat) - 1‖ ≤
        interiorRadius S N α₀ α₁
  truncated : ∀ m ≤ S.k,
    RegularField (S.truncate m) hG U₀ α₀ ∧ RegularField (S.truncate m) hG U α₀ ∧
    InAxialGauge (S.truncate m) .mean U₀ U ∧
    ∀ c : LBond (S.truncate m),
      ‖((layerData (S.truncate m) U c * (layerData (S.truncate m) U₀ c)⁻¹ : GLN) : Mat) - 1‖ ≤
        interiorRadius S N α₀ α₁

/-- The interior-averages statement at the shared smallness constants. -/
def InteriorAveragesAt {G : GaugeGroup N} (S : SeqDom) (hG : G.LieInput)
    (c₂ cax ρG : ℝ) : Prop :=
  ∀ (U₀ U : Cfg[S]) (α₀ α₁ : ℝ),
    5 * S.L ≤ S.R * S.L ^ S.mM →
    RegularField S hG U₀ α₀ → RegularField S hG U α₀ → InAxialGauge S .mean U₀ U →
    (∀ c : LBond S, ‖((layerData S U c * (layerData S U₀ c)⁻¹ : GLN) : Mat) - 1‖ ≤ α₁) →
    0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ c₂ →
    2 * α₀ ≤ ρG / (200 * Real.sqrt N * (S.L : ℝ) ^ 2) →
    α₁ ≤ ρG / (24 * Real.pi * (S.L : ℝ)) →
    2 * (S.L : ℝ) ^ 2 * α₀ + interiorRadius S N α₀ α₁ ≤ cax →
    InteriorAveragesConclusion S hG U₀ U α₀ α₁

/-- A positive fine bond with the same parent at both ends has both
integer endpoints in that parent's block. -/
theorem same_parent_bond_offsets (S : SeqDom) {j : ℕ} (hj : j < S.k)
    (x : Level[S,j]) (ν : Fin 4)
    (hParent : parent S j (x + unit _ ν) = parent S j x) :
    ∃ m : Fin 4 → ℤ, InM (hS S) m ∧ InM (hS S) (m + Pi.single ν 1) ∧
      x = ofs (up (hS S) S.mT S.k j (parent S j x)) m := by
  let z := up (hS S) S.mT S.k j (parent S j x)
  obtain ⟨m, hm, hxm⟩ := parent_offset S hj x
  obtain ⟨m', hm', hxm'⟩ := parent_offset S hj (x + unit _ ν)
  rw [hParent] at hxm'
  have he : ofs z (m + Pi.single ν 1) = ofs z m' := by rw [ofs1, ← hxm, ← hxm']
  have hBounds (m : Fin 4 → ℤ) (hm : InM (hS S) m) (κ : Fin 4) :
      -(hS S : ℤ) - 1 ≤ m κ ∧ m κ ≤ 3 * (hS S : ℤ) + 2 := by
    have h := hm κ
    omega
  have hBoundsPlus (κ : Fin 4) :
      -(hS S : ℤ) - 1 ≤ (m + Pi.single ν 1 : Fin 4 → ℤ) κ ∧
        (m + Pi.single ν 1 : Fin 4 → ℤ) κ ≤ 3 * (hS S : ℤ) + 2 := by
    have h := hm κ
    by_cases hκ : κ = ν
    · subst κ
      simp only [Pi.add_apply, Pi.single_eq_same]
      omega
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hκ, add_zero]
      omega
  have hmPlus : InM (hS S) (m + Pi.single ν 1) := by
    rw [ofs_inj (level_size S hj) z hBoundsPlus (hBounds m' hm') he]
    exact hm'
  exact ⟨m, hm, hmPlus, hxm⟩

/-- The same-parent terminal estimate on the two observed level boxes. -/
theorem same_parent_terminal_of_box [NeZero N] {G : GaugeGroup N} (S : SeqDom)
    (U₀ U : Cfg[S]) {cax α₀ : ℝ}
    (hOne : AxialOneBlockSmallnessAt G (hS S) .mean cax)
    (hα₀ : 0 ≤ α₀) (hαax : 2 * (S.L : ℝ) ^ 2 * α₀ ≤ cax) (hAx : InAxialGauge S .mean U₀ U)
    {j : ℕ} (hj : j < S.k) (x : Level[S,j]) (ν : Fin 4)
    (hx : levelPoint S j x ∈ S.Ω (j + 1))
    (hParent : parent S j (x + unit _ ν) = parent S j x)
    (hBox₀ : let B := twoBlocks (up (hS S) S.mT S.k j (parent S j x)) (hS S) ν
      LocalGaugeField G B (averaged S U₀ j) ∧ BlockHolonomies.PlaqBoundHS (averaged S U₀ j) B (2 * α₀))
    (hBox : let B := twoBlocks (up (hS S) S.mT S.k j (parent S j x)) (hS S) ν
      LocalGaugeField G B (averaged S U j) ∧ BlockHolonomies.PlaqBoundHS (averaged S U j) B (2 * α₀)) :
    levelDelta S U₀ U j x ν ≤ 2 * (S.L : ℝ) ^ 2 * (59 * Real.sqrt N) * α₀ := by
  let y := parent S j x
  let z := up (hS S) S.mT S.k j y
  let B := twoBlocks z (hS S) ν
  let C := block z (hS S)
  let W₀ := averaged S U₀ j
  let W := averaged S U j
  let a : ℝ := 2 * (S.L : ℝ) ^ 2 * α₀
  have hy : levelPoint S (j + 1) y ∈ S.Ω (j + 1) := (parent_mem_Ω_iff S hj x).2 hx
  obtain ⟨hW₀, hP₀⟩ := hBox₀
  obtain ⟨hW, hP⟩ := hBox
  have hSub : C ⊆ B := left_subset z (hS S) ν
  have hg (F : Config N (nn (hS S) S.mT S.k j)) (hF : LocalGaugeField G B F) :
      IsGField G (extend C F) :=
    extend_isGField fun b hb hb' => hF b (hSub hb) (hSub hb')
  have hπ : a / (((2 * hS S + 1 : ℕ) : ℝ) ^ 2) = 2 * α₀ := by
    rw [← L_eq S]
    have hL : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
    dsimp [a]
    field_simp [hL.ne']
  have hbnd (F : Config N (nn (hS S) S.mT S.k j))
      (hF : BlockHolonomies.PlaqBoundHS F B (2 * α₀)) :
      BlockHolonomies.PlaqBoundHS (extend C F) C (a / (((2 * hS S + 1 : ℕ) : ℝ) ^ 2)) := by
    intro u v q hq
    rw [extend_plaq F hq, hπ]
    exact hF u v q ⟨hSub hq.1, hSub hq.2.1, hSub hq.2.2.1, hSub hq.2.2.2⟩
  have hAxHere := axis_at_interior_parent S U₀ U hAx hj y hy
  have hAxExt (p : Pts (hS S)) :
      blockTransport .mean (extend C W) z (hS S) p = blockTransport .mean (extend C W₀) z (hS S) p := by
    change trans (extend C W) z (hS S) p = trans (extend C W₀) z (hS S) p
    rw [extend_trans_of_subset W z (hS S) p (Set.Subset.rfl),
      extend_trans_of_subset W₀ z (hS S) p (Set.Subset.rfl)]
    exact hAxHere p
  obtain ⟨m, hm, hmPlus, hxm⟩ := same_parent_bond_offsets S hj x ν hParent
  let b : Bond (nn (hS S) S.mT S.k j) := ⟨ofs z m, ν, true⟩
  have hB₁ : b.site ∈ C := ⟨m, hm, rfl⟩
  have hB₂ : b.plus ∈ C := ⟨m + Pi.single ν 1, hmPlus, (ofs1 z m ν).symm⟩
  have H := hOne (extend C W₀) (extend C W) z a (hg W₀ hW₀) (hg W hW)
    (by dsimp [a]; positivity) hαax (hbnd W₀ hP₀) (hbnd W hP) hAxExt m ν hm hmPlus
  change ‖(((extend C W).val b * ((extend C W₀).val b)⁻¹ : GLN) : Mat) - 1‖ ≤ _ at H
  rw [extend_val W b hB₁ hB₂, extend_val W₀ b hB₁ hB₂] at H
  have ha : 59 * Real.sqrt N * a = 2 * (S.L : ℝ) ^ 2 * (59 * Real.sqrt N) * α₀ := by
    dsimp [a]; ring
  rw [ha] at H
  have hb : b = ⟨x, ν, true⟩ := by dsimp [b]; rw [← hxm]
  rw [hb] at H
  exact H

/-- The same-parent terminal estimate under the whole-torus regularity hypotheses. -/
theorem same_parent_terminal [NeZero N] {G : GaugeGroup N} (S : SeqDom) (hG : G.LieInput)
    (U₀ U : Cfg[S]) {ε cax α₀ : ℝ}
    (hRegional : RegionalAveragesAt G (hS S) ε)
    (hOne : AxialOneBlockSmallnessAt G (hS S) .mean cax)
    (hU₀ : RegularField S hG U₀ α₀) (hU : RegularField S hG U α₀)
    (hα₀ : 0 ≤ α₀) (hαε : (S.L : ℝ) ^ 2 * α₀ ≤ ε)
    (hαax : 2 * (S.L : ℝ) ^ 2 * α₀ ≤ cax)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (hAx : InAxialGauge S .mean U₀ U)
    {j : ℕ} (hj : j < S.k) (x : Level[S,j]) (ν : Fin 4)
    (hx : levelPoint S j x ∈ S.Ω (j + 1))
    (hParent : parent S j (x + unit _ ν) = parent S j x) :
    levelDelta S U₀ U j x ν ≤ 2 * (S.L : ℝ) ^ 2 * (59 * Real.sqrt N) * α₀ := by
  have hy := (parent_mem_Ω_iff S hj x).2 hx
  exact same_parent_terminal_of_box S U₀ U hOne hα₀ hαax hAx hj x ν hx hParent
    (retained_parent_box_regular S hG U₀ hRegional hRM hU₀ hα₀ hαε hj (parent S j x) ν hy)
    (retained_parent_box_regular S hG U hRegional hRM hU hα₀ hαε hj (parent S j x) ν hy)

/-- The one orientation of the terminal bound with the exterior parent
first in the positive parent bond. -/
def MirrorTerminal (S : SeqDom) (U₀ U : Cfg[S]) (α₀ α₁ : ℝ) : Prop :=
  ∀ j < S.k, ∀ (y : Level[S,j + 1]) (ν : Fin 4),
    levelPoint S (j + 1) y ∉ S.Ω (j + 1) →
    levelPoint S (j + 1) (y + unit _ ν) ∈ S.Ω (j + 1) →
    let z := up (hS S) S.mT S.k j y
    ∀ x : Level[S,j], x ∈ block z (hS S) →
      x + unit _ ν ∈ block (nextCentre z (hS S) ν) (hS S) →
      levelDelta S U₀ U j x ν ≤ terminalRadius S N α₀ α₁
-- Compare the stopping bond with its layer data or apply the appropriate local estimate.
private theorem terminal_bound [NeZero N] {G : GaugeGroup N}
    (S : SeqDom) (U₀ U : Cfg[S]) {cax cOne ρG α₀ α₁ : ℝ}
    (hOne : AxialOneBlockSmallnessAt G (hS S) .mean cOne)
    (hLocal : InteriorStraddlingAt G (hS S) cax ρG)
    (hU₀ : ParentAveragingChart S G U₀ α₀) (hU : ParentAveragingChart S G U α₀)
    (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁)
    (hOneSmall : 2 * (S.L : ℝ) ^ 2 * α₀ ≤ cOne)
    (hSmall : 2 * (S.L : ℝ) ^ 2 * α₀ + α₁ ≤ cax)
    (hPlaq : 2 * α₀ ≤ ρG / (200 * Real.sqrt N * (S.L : ℝ) ^ 2))
    (hα₁bound : α₁ ≤ ρG / (24 * Real.pi * (S.L : ℝ)))
    (hRM : 5 * S.L ≤ S.R * S.L ^ S.mM) (hAx : InAxialGauge S .mean U₀ U)
    (hData : ∀ c : LBond S, ‖((layerData S U c * (layerData S U₀ c)⁻¹ : GLN) : Mat) - 1‖ ≤ α₁)
    (hMirror : MirrorTerminal S U₀ U α₀ α₁) {j : ℕ} (hj : j ≤ S.k)
    (x : Level[S,j]) (ν : Fin 4)
    (hLive : levelPoint S j x ∈ S.Ω j ∨ levelPoint S j (x + unit _ ν) ∈ S.Ω j)
    (hStop : ¬ Continues S j x ν) :
    levelDelta S U₀ U j x ν ≤ terminalRadius S N α₀ α₁ := by
  have hA : 0 ≤ 48 * Real.pi * (S.L : ℝ) * α₁ := by positivity
  have hB : 0 ≤ 2 * (S.L : ℝ) ^ 2 * (59 * Real.sqrt N) * α₀ := by positivity
  have hParentLt (u : Tor (ellT S.L S.mT)) (hu : u ∈ S.Ω (j + 1)) : j < S.k := by
    by_contra! hh
    rw [S.Ω_top _ (by omega)] at hu
    exact hu
  have cross (hj' : j < S.k)
      (hOpp : levelPoint S j x ∈ S.Ω (j + 1) ↔ levelPoint S j (x + unit _ ν) ∉ S.Ω (j + 1)) :
      levelDelta S U₀ U j x ν ≤ terminalRadius S N α₀ α₁ := by
    let y := parent S j x
    let z := up (hS S) S.mT S.k j y
    have hL : levelPoint S (j + 1) y ∈ S.Ω (j + 1) ↔ levelPoint S j x ∈ S.Ω (j + 1) :=
      parent_mem_Ω_iff S hj' x
    have hR₀ := parent_mem_Ω_iff S hj' (x + unit _ ν)
    have hn : parent S j (x + unit _ ν) ≠ y := by
      intro he
      rw [he] at hR₀
      by_cases hx : levelPoint S j x ∈ S.Ω (j + 1)
      · exact hOpp.1 hx (hR₀.1 (hL.2 hx))
      · exact hx (hOpp.2 (fun hh => hx (hL.1 (hR₀.2 hh))))
    have hEq : parent S j (x + unit _ ν) = y + unit _ ν :=
      (parent_neighbour S hj' x ν).resolve_left hn
    have hR : levelPoint S (j + 1) (y + unit _ ν) ∈ S.Ω (j + 1) ↔
        levelPoint S j (x + unit _ ν) ∈ S.Ω (j + 1) := by rwa [hEq] at hR₀
    have hx₀ : x ∈ block z (hS S) := by
      obtain ⟨v, hv, he⟩ := parent_offset S hj' x
      exact ⟨v, hv, he⟩
    have hx₁ : x + unit _ ν ∈ block (nextCentre z (hS S) ν) (hS S) := by
      obtain ⟨v, hv, he⟩ := parent_offset S hj' (x + unit _ ν)
      have hEnd : nextCentre z (hS S) ν = up (hS S) S.mT S.k j (y + unit _ ν) :=
        SFCov.ofs_up_single _ _ _ _ hj' y ν
      rw [hEq, ← hEnd] at he
      exact ⟨v, hv, he⟩
    by_cases hx : levelPoint S j x ∈ S.Ω (j + 1)
    · exact retained_interior_straddling_from_parent S U₀ U hLocal hRM hAx hU₀ hU hData
        hj' y ν (hL.2 hx) (fun h => hOpp.1 hx (hR.1 h)) hα₀ hSmall hPlaq hα₁bound
        ⟨x, ν, true⟩ hx₀ hx₁
    · have hx' : levelPoint S j (x + unit _ ν) ∈ S.Ω (j + 1) := by
        by_contra h
        exact hx (hOpp.2 h)
      exact hMirror j hj' y ν (fun h => hx (hL.1 h)) (hR.2 hx') x hx₀ hx₁
  by_cases hx₀ : levelPoint S j x ∈ S.Ω (j + 1)
  · have hj' := hParentLt _ hx₀
    by_cases hx₁ : levelPoint S j (x + unit _ ν) ∈ S.Ω (j + 1)
    · have hn : parent S j (x + unit _ ν) = parent S j x := by
        by_contra h
        exact hStop ⟨hx₀, hx₁, h⟩
      have hy := (parent_mem_Ω_iff S hj' x).2 hx₀
      have H := same_parent_terminal_of_box S U₀ U hOne hα₀ hOneSmall hAx hj' x ν hx₀ hn
        (hU₀.endpoints hj' (parent S j x) ν (Or.inl hy)).2
        (hU.endpoints hj' (parent S j x) ν (Or.inl hy)).2
      unfold terminalRadius
      linarith only [H, hα₁, hA]
    · exact cross hj' (iff_of_true hx₀ hx₁)
  · by_cases hx₁ : levelPoint S j (x + unit _ ν) ∈ S.Ω (j + 1)
    · exact cross (hParentLt _ hx₁) (iff_of_false hx₀ (not_not.2 hx₁))
    · have ht : SequenceIndex.IsLayerBond S (j, levelPoint S j x, ν) := by
        change j ≤ S.k ∧ levelPoint S j x ∈ S.TL j ∧
          (levelPoint S j x ∈ S.Ω j ∨ levelPoint S j x + SequenceIndex.step S j ν ∈ S.Ω j) ∧
          levelPoint S j x ∉ S.Ω (j + 1) ∧
          levelPoint S j x + SequenceIndex.step S j ν ∉ S.Ω (j + 1)
        rw [← levelPoint_step S hj x ν]
        exact ⟨hj, levelPoint_mem_lattice S hj x, hLive, hx₀, hx₁⟩
      have H : levelDelta S U₀ U j x ν ≤ α₁ := ratio_on_layer S U₀ U hData hj x ν ht
      unfold terminalRadius
      linarith only [H, hA, hB]

/-- The interior-averages data from the two local parent observations. -/
theorem retained_interior_data_from_parent [NeZero N] {G : GaugeGroup N}
    (S : SeqDom) (U₀ U : Cfg[S]) {cax cOne ρG α₀ α₁ : ℝ}
    (hAxSmall : MeanAxialSmallnessAt G (hS S) cax)
    (hOne : AxialOneBlockSmallnessAt G (hS S) .mean cOne)
    (hLocal : InteriorStraddlingAt G (hS S) cax ρG)
    (hU₀ : ParentAveragingChart S G U₀ α₀) (hU : ParentAveragingChart S G U α₀)
    (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁)
    (hOneSmall : 2 * (S.L : ℝ) ^ 2 * α₀ ≤ cOne)
    (hSmall : 2 * (S.L : ℝ) ^ 2 * α₀ + interiorRadius S N α₀ α₁ ≤ cax)
    (hPlaq : 2 * α₀ ≤ ρG / (200 * Real.sqrt N * (S.L : ℝ) ^ 2))
    (hα₁bound : α₁ ≤ ρG / (24 * Real.pi * (S.L : ℝ)))
    (hRM : 5 * S.L ≤ S.R * S.L ^ S.mM) (hAx : InAxialGauge S .mean U₀ U)
    (hData : ∀ c : LBond S, ‖((layerData S U c * (layerData S U₀ c)⁻¹ : GLN) : Mat) - 1‖ ≤ α₁)
    (hMirror : MirrorTerminal S U₀ U α₀ α₁) :
    InteriorAveragesData S U₀ U α₀ α₁ := by
  have hA : 0 ≤ 48 * Real.pi * (S.L : ℝ) * α₁ := by positivity
  have hB : 0 ≤ 5 * (S.L : ℝ) ^ 2 * (59 * Real.sqrt N) * α₀ := by positivity
  have hSmall' : 2 * (S.L : ℝ) ^ 2 * α₀ + α₁ ≤ cax := by
    unfold interiorRadius at hSmall
    linarith only [hA, hB, hSmall]
  have hPrimary : ∀ j ≤ S.k, ∀ x : Level[S,j], ∀ ν : Fin 4,
      (levelPoint S j x ∈ S.Ω j ∨ levelPoint S j (x + unit _ ν) ∈ S.Ω j) →
        levelDelta S U₀ U j x ν ≤ interiorRadius S N α₀ α₁ := by
    intro j hj x ν hx
    obtain ⟨r, hr, hStop, hSteps⟩ := exists_parent_chain_stop S hj x ν
    have hrk : j + r ≤ S.k := by omega
    have hTopLive : levelPoint S (j + r) (chainSite S j x r) ∈ S.Ω (j + r) ∨
        levelPoint S (j + r) (chainSite S j x r + unit _ ν) ∈ S.Ω (j + r) := by
      by_cases h : r = 0
      · subst r; exact hx
      · exact Or.inl (parent_chain_origins_interior S hrk x ν hSteps (Nat.pos_of_ne_zero h) le_rfl).1
    have hTop := terminal_bound S U₀ U hOne hLocal hU₀ hU hα₀ hα₁
      hOneSmall hSmall' hPlaq hα₁bound hRM hAx hData hMirror hrk (chainSite S j x r) ν hTopLive hStop
    have hStep (l : ℕ) (hl : l < r) :=
      retained_interior_chain_step_from_parent S U₀ U hAxSmall hU₀ hU hα₀ hAx hrk x ν hSteps hl
    have h := retained_parent_chain_bound r (chainDelta S U₀ U j x ν)
      (by exact_mod_cast S.three_le_L) (by positivity : 0 ≤ 59 * Real.sqrt (N : ℝ))
      hα₀ hTop hSmall hStep 0 (Nat.zero_le _)
    exact h
  refine ⟨hPrimary,?_⟩
  intro m _ c
  let j := c.scale
  let y : Tor (ellT S.L S.mT) := c.val.2.1
  let ν := c.val.2.2
  let x := crd S j y
  have hj : j ≤ S.k := c.property.1
  have hy : y ∈ S.TL j := c.property.2.1
  have hEq : levelPoint S j x = y := levelPoint_crd S hj hy
  have hNext : levelPoint S j (x + unit _ ν) = y + SequenceIndex.step S j ν := by
    rw [levelPoint_step S hj, hEq]
  have hSome := c.property.2.2.1
  have hLive : levelPoint S j x ∈ S.Ω j ∨ levelPoint S j (x + unit _ ν) ∈ S.Ω j := by
    rw [hEq, hNext]
    exact hSome.elim (fun h => Or.inl (trunc_subset S m j h)) (fun h => Or.inr (trunc_subset S m j h))
  exact hPrimary j hj x ν hLive

 /-- Complete the torus conclusion by reversing level bonds and
inheriting regularity and the axial equations on each prefix. -/
theorem InteriorAveragesData.torus {G : GaugeGroup N}
    (S : SeqDom) (hG : G.LieInput) (U₀ U : Cfg[S]) {α₀ α₁ : ℝ}
    (H : InteriorAveragesData S U₀ U α₀ α₁)
    (hParent₀ : ParentAveragingChart S G U₀ α₀) (hParent : ParentAveragingChart S G U α₀)
    (hU₀ : RegularField S hG U₀ α₀) (hU : RegularField S hG U α₀) (hAx : InAxialGauge S .mean U₀ U) :
    InteriorAveragesConclusion S hG U₀ U α₀ α₁ := by
  have hOriented : ∀ j ≤ S.k, ∀ b : Bond (nn (hS S) S.mT S.k j),
      (levelPoint S j b.site ∈ S.Ω j ∨ levelPoint S j b.plus ∈ S.Ω j) →
        ‖(((averaged S U j).val b * ((averaged S U₀ j).val b)⁻¹ : GLN) : Mat) - 1‖ ≤
          interiorRadius S N α₀ α₁ := by
    rintro j hj ⟨x, ν, p⟩ hx
    cases p
    · let b : Bond (nn (hS S) S.mT S.k j) := ⟨x, ν, false⟩
      let W := averaged S U j
      let W₀ := averaged S U₀ j
      have hRev : levelPoint S j b.rev.site ∈ S.Ω j ∨
          levelPoint S j (b.rev.site + unit _ ν) ∈ S.Ω j := by
        change levelPoint S j b.rev.site ∈ S.Ω j ∨ levelPoint S j b.rev.plus ∈ S.Ω j
        rw [Bond.rev_site, Bond.rev_plus]
        exact hx.symm
      have hG₁ := hParent.bond hj b.rev.site ν hRev
      have hG₀ := hParent₀.bond hj b.rev.site ν hRev
      have huR : IsU (W.val b.rev) := G.unitary _ hG₁
      have hwR : IsU (W₀.val b.rev) := G.unitary _ hG₀
      rw [Config.val_rev] at huR hwR
      let v := W.val b
      let w := W₀.val b
      have hu : IsU v := by simpa only [inv_inv] using huR.inv
      have hw : IsU w := by simpa only [inv_inv] using hwR.inv
      have hRevNorm := H.bond j hj b.rev.site ν hRev
      change ‖((W.val b.rev * (W₀.val b.rev)⁻¹ : GLN) : Mat) - 1‖ ≤ _ at hRevNorm
      rw [Config.val_rev, Config.val_rev, inv_inv] at hRevNorm
      change ‖((v⁻¹ * w : GLN) : Mat) - 1‖ ≤ _ at hRevNorm
      have e : v⁻¹ * w = v⁻¹ * ((v * w⁻¹)⁻¹) * (v⁻¹)⁻¹ := by
        simp only [_root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
      rw [e, norm_conj_sub_one' hu.inv, norm_inv_sub_one' (hu.mul hw.inv)] at hRevNorm
      exact hRevNorm
    · exact H.bond j hj x ν hx
  exact ⟨H.bond, hOriented, fun m hm => ⟨regularField_truncate S hG U₀ hU₀ m,
    regularField_truncate S hG U hU m, axialGauge_truncate S .mean U₀ U hAx m, H.truncated m hm⟩⟩

/-- The interior-averages lemma after supplying the exterior-first
straddling estimate at the same constants. -/
theorem retained_interior_averages_from_mirror [NeZero N] {G : GaugeGroup N}
    (S : SeqDom) (hG : G.LieInput) (U₀ U : Cfg[S]) {ε cax cOne ρG α₀ α₁ : ℝ}
    (hRegional : RegionalAveragesAt G (hS S) ε)
    (hAxSmall : MeanAxialSmallnessAt G (hS S) cax)
    (hOne : AxialOneBlockSmallnessAt G (hS S) .mean cOne)
    (hLocal : InteriorStraddlingAt G (hS S) cax ρG)
    (hU₀ : RegularField S hG U₀ α₀) (hU : RegularField S hG U α₀)
    (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hαε : (S.L : ℝ) ^ 2 * α₀ ≤ ε)
    (hOneSmall : 2 * (S.L : ℝ) ^ 2 * α₀ ≤ cOne)
    (hSmall : 2 * (S.L : ℝ) ^ 2 * α₀ + interiorRadius S N α₀ α₁ ≤ cax)
    (hPlaq : 2 * α₀ ≤ ρG / (200 * Real.sqrt N * (S.L : ℝ) ^ 2))
    (hα₁bound : α₁ ≤ ρG / (24 * Real.pi * (S.L : ℝ)))
    (hRM : 5 * S.L ≤ S.R * S.L ^ S.mM) (hAx : InAxialGauge S .mean U₀ U)
    (hData : ∀ c : LBond S, ‖((layerData S U c * (layerData S U₀ c)⁻¹ : GLN) : Mat) - 1‖ ≤ α₁)
    (hMirror : MirrorTerminal S U₀ U α₀ α₁) :
    InteriorAveragesConclusion S hG U₀ U α₀ α₁ := by
  have hRM₄ : 4 * S.L ≤ S.R * S.L^S.mM := by omega
  have hParent₀ := ParentAveragingChart.ofRegular S hG U₀ hRegional hU₀ hα₀ hαε hRM₄
  have hParent := ParentAveragingChart.ofRegular S hG U hRegional hU hα₀ hαε hRM₄
  have H := retained_interior_data_from_parent S U₀ U hAxSmall hOne hLocal hParent₀ hParent hα₀ hα₁
    hOneSmall hSmall hPlaq hα₁bound hRM hAx hData hMirror
  exact H.torus S hG U₀ U hParent₀ hParent hU₀ hU hAx

end CoreLean.RetainedInteriorAverages
