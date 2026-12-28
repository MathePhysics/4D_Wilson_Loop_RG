module

public import CoreLean.WilsonLoop.Core.StepTorusTerms
public import CoreLean.WilsonLoop.Core.CreatedInputOf
public import CoreLean.WilsonLoop.Core.CreatedPotGrid

@[expose] public section

/-!
# The step in a region as a step on the torus

Core (`BALABAN_CORE.tex`), `thm:step-density`(iii), `cor:step-r-invariance`: "the terms `𝐑^{(n+1)}(X, ·)` are formed on the torus". The identity of the torus is a
grid map from the step in the region `Λ_{n+1}` of a label to the step with the trivial data, and on the polymers in the region the old terms of both steps
are the same functions.

* `idGridMap`, `cubeφ_idGridMap`, `finerIdx_map_idGridMap`: the identity as a grid map between two sequences of domains on one torus.
* `regionStepMap`: the map of the steps.
* `regionStepMap_inputCorr`: the old `𝐑`-terms correspond.
-/

open Finset MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit
  RetainedVariational RetainedSmallField GaugeGroup GaugeGroup.LieSpace WalkFamilies Cubes CubeGrid DomainSeq
open WalkFamilies.ActStep GridMaps

section Identity

variable {C : CubeSystem} {he : C.eM ≤ C.mT} {R R' : ℕ} [NeZero R] [NeZero R'] (D : DomainSeq C.toScales C.eM he R) (D' : DomainSeq C.toScales C.eM he R')

/-- **The identity as a grid map** between two sequences of domains on one torus. -/
def idGridMap (n : ℕ) (X₀ : Set (Site (SequenceAverages.N0 D.toSeqDom))) : GridMap D.toSeqDom D'.toSeqDom n X₀ where
  σ := 1
  map := fun x => x
  isId := true
  id_spec := fun _ => ⟨rfl, fun _ _ _ => rfl⟩
  lift := fun _ _ => 0
  v := fun _ => 0
  corner := fun _ => 0
  side := 0
  lift_spec := fun h => Bool.noConfusion h
  lift_box := fun h => Bool.noConfusion h
  side_lt := fun h => Bool.noConfusion h
  v_dvd := fun h => Bool.noConfusion h
  map_spec := fun h => Bool.noConfusion h

theorem cubeφ_idGridMap {n : ℕ} {X₀ : Set (Site (SequenceAverages.N0 D.toSeqDom))} {a : ℕ} (ha : a ≤ C.k) (c : (scaleGrid D.toSeqDom a).Idx) :
    cubeφ (idGridMap D D' n X₀) a c = c := funext fun μ => by
  haveI : NeZero (scaleCells D.toSeqDom a) := (scaleGrid D.toSeqDom a).hn
  have hP : scaleCells D.toSeqDom a * D.toSeqDom.L ^ (D.toSeqDom.mM + a) = SequenceAverages.N0 D.toSeqDom := scaleCells_mul D.toSeqDom ha
  have hpos : 0 < D.toSeqDom.L ^ (D.toSeqDom.mM + a) := pow_pos D.toSeqDom.Lpos _
  have h1 : ((c μ : ZMod (scaleCells D.toSeqDom a)).val * D.toSeqDom.L ^ (D.toSeqDom.mM + a)) < SequenceAverages.N0 D.toSeqDom := by
    rw [← hP]; exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt _) hpos
  show (((((c μ : ZMod (scaleCells D.toSeqDom a)).val * D.toSeqDom.L ^ (D.toSeqDom.mM + a) : ℕ) : ZMod (SequenceAverages.N0 D.toSeqDom)).val /
    D.toSeqDom.L ^ (D.toSeqDom.mM + a) : ℕ) : ZMod (scaleCells D.toSeqDom a)) = c μ
  rw [ZMod.val_natCast_of_lt h1, Nat.mul_div_cancel _ hpos]
  exact ZMod.natCast_zmod_val (c μ)

theorem finerIdx_map_idGridMap {n : ℕ} {X₀ : Set (Site (SequenceAverages.N0 D.toSeqDom))} {hn : n ≤ C.k} (i : FinerIdx (S := D.toSeqDom) hn) :
    (i.map (idGridMap D D' n X₀) : FinerIdx (S := D'.toSeqDom) hn) = i :=
  Sigma.ext rfl (heq_of_eq ((Finset.image_congr fun c _ => cubeφ_idGridMap D D' ((Nat.lt_succ_iff.1 i.1.2).trans hn) c).trans Finset.image_id'))

end Identity

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L}
  {C : CubeSystem} {he : C.eM ≤ C.mT} {R R' : ℕ} [NeZero R] [NeZero R']
  {D : DomainSeq C.toScales C.eM he R} {D' : DomainSeq C.toScales C.eM he R'} {r : ℝ} {hr : G.IsLogRadius r}
  {eM₁ R₂ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k} {W : D.Support eM₁ heM₁ R₂} {W' : D'.Support eM₁ heM₁ R₂} {ν : SettingNumbers}
  {κ mm a₀v a₁v B₃ εBF cloc ε₁ ε₁' : ℝ} {V V' : Data G C.toScales} {n : ℕ} {ΩD ΩD' : Set (Tor (ellT C.L C.mT))}
  {hst : W.IsStepSupport hr hG a₀v a₁v B₃ εBF cloc V ε₁ n ν.mc ν.mw ν.RW ΩD} {hst' : W'.IsStepSupport hr hG a₀v a₁v B₃ εBF cloc V' ε₁' n ν.mc ν.mw ν.RW ΩD'}
  {hL : C.L = R₀.L} {Q : PairSetting hG D.toSeqDom} {hQ : Q.HasNumbers P₀ ν κ} {Q' : PairSetting hG D'.toSeqDom} {hQ' : Q'.HasNumbers P₀ ν κ}
  {OD : OldTermData D.toSeqDom n} {hNt : IsLeast {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ mm} OD.Nt} {OD' : OldTermData D'.toSeqDom n}
  {hNt' : IsLeast {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ mm} OD'.Nt} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {Λ : Set (Tor (ellT C.L C.mT))}
  {hin : IsInner D.toSeqDom n Λ} {𝒞 : StepCouplings ρ ((hst.toStepGeometry hL Q hQ OD hNt).onRegion Λ hin) α₀ α₁ E₀}
  {𝒞' : StepCouplings ρ (hst'.toStepGeometry hL Q' hQ' OD' hNt') α₀ α₁ E₀} (X : FluctStep 𝔫 ((hst.toStepGeometry hL Q hQ OD hNt).onRegion Λ hin) 𝒞)
  (X' : FluctStep 𝔫 (hst'.toStepGeometry hL Q' hQ' OD' hNt') 𝒞') (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm a₀v a₁v B₃ εBF cloc C.k n C.eM ρ α₀ α₁ E₀)

/-- The old regular terms of the two steps are the same. -/
theorem termsCorr_idGridMap {E : (j : ℕ) → (hj : j ≤ C.k) → RegularFamily N (C.pi j hj) (C.cells j hj)}
    (hT : ∀ j, 1 ≤ j → j ≤ n → (𝒞.T j).E = regularTermFamily D E j) (hT' : ∀ j, 1 ≤ j → j ≤ n → (𝒞'.T j).E = regularTermFamily D' E j)
    (X₀ : Set (Site (SequenceAverages.N0 D.toSeqDom))) (Z : Set (Tor (ellT C.L C.mT))) :
    TermsCorr ((hst.toStepGeometry hL Q hQ OD hNt).onRegion Λ hin) (hst'.toStepGeometry hL Q' hQ' OD' hNt') 𝒞 𝒞' (idGridMap D D' n X₀) Z := by
  let 𝒢 := (hst.toStepGeometry hL Q hQ OD hNt).onRegion Λ hin
  let 𝒢' := hst'.toStepGeometry hL Q' hQ' OD' hNt'
  have hj : n + 1 ≤ 𝒢.S.k := 𝒢.step.lt_k
  have hsame : ∀ {j : ℕ}, j ≤ n + 1 → ∀ {Y Y' : Set 𝒢.Tr}, IsCubeUnion 𝒢.S (gridSide 𝒢.S (𝒢.S.L ^ 𝒢.S.mM) j) Y →
      IsCubeUnion 𝒢.S (gridSide 𝒢.S (𝒢.S.L ^ 𝒢.S.mM) j) Y' → (fun x => x) '' RetainedSmallField.fineSet 𝒢.S Y =
        RetainedSmallField.fineSet 𝒢.S Y' → Y' = Y := fun {j} hjn Y Y' hY hY' h => by
    have hmn : 𝒢.S.mM + j ≤ 𝒢.S.mT + 𝒢.S.k := by have := 𝒢.S.mM_le; omega
    rw [Set.image_id'] at h
    exact (cubeUnion_sub hmn hY' hY h.ge).antisymm (cubeUnion_sub hmn hY hY' h.subset)
  intro j h1 h2 Y _ hY Y' hY' hon x _ _ q₁ _ q₂ hqq _
  obtain rfl : Y' = Y := hsame (by omega) hY.isCubeUnion hY'.isCubeUnion hon
  obtain rfl : q₂ = q₁ := Prod.ext (funext fun b => (hqq b.val.1 b.val.2 b.2 b.2).1) (funext fun b => (hqq b.val.1 b.val.2 b.2 b.2).2)
  rw [hT j h1 h2, hT' j h1 h2]
  rfl

/-- **The identity as a map from the step in a region to the step on the torus**, on a set `Z` of cubes of the region. -/
def regionStepMap (hQB : Q'.Br = Q.Br) (hg : 𝒞'.g = 𝒞.g) (hβ : ∀ j, 1 ≤ j → j ≤ n → 𝒞'.β j = 𝒞.β j) (hχ : ∀ b b', X'.cut.χ b' = X.cut.χ b)
    {E : (j : ℕ) → (hj : j ≤ C.k) → RegularFamily N (C.pi j hj) (C.cells j hj)}
    (hT : ∀ j, 1 ≤ j → j ≤ n → (𝒞.T j).E = regularTermFamily D E j) (hT' : ∀ j, 1 ≤ j → j ≤ n → (𝒞'.T j).E = regularTermFamily D' E j)
    {Z : Finset (scaleGrid D.toSeqDom (n + 1)).Idx} (hZ : Z ⊆ X.ΛF) (hZΩ : gset D.toSeqDom (n + 1) Z ⊆ D'.toSeqDom.Ω (n + 1)) : StepMap X X' 𝒱 Z where
  sub := hZ
  τ := idGridMap D D' n (gfine D.toSeqDom (n + 1) Z)
  sub' := fun _ hx => hZΩ hx
  Br_eq := hQB
  g_eq := hg
  cut := fun _ _ _ _ _ _ _ => hχ _ _
  pots := potsCorr_of_terms (𝒢' := hst'.toStepGeometry hL Q' hQ' OD' hNt') X 𝒱 hZ (idGridMap D D' n (gfine D.toSeqDom (n + 1) Z)) hg hβ hQB (termsCorr_idGridMap hT hT' _ _)

variable {F : WalkNums} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ} {mv : MoveNums} {Bb cΓ Bb' cΓ' t : ℝ} {ϱ : Fin (n + 1) → ℝ}
  {O : StepObjs hG 𝔫.rM F ((hst.toStepGeometry hL Q hQ OD hNt).onRegion Λ hin).step.lt_k X.hmw X.hC ((hst.toStepGeometry hL Q hQ OD hNt).onRegion Λ hin).ΩD
    ((hst.toStepGeometry hL Q hQ OD hNt).onRegion Λ hin).Q ((hst.toStepGeometry hL Q hQ OD hNt).onRegion Λ hin).D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {O' : StepObjs hG 𝔫.rM F (hst'.toStepGeometry hL Q' hQ' OD' hNt').step.lt_k X'.hmw X'.hC (hst'.toStepGeometry hL Q' hQ' OD' hNt').ΩD
    (hst'.toStepGeometry hL Q' hQ' OD' hNt').Q (hst'.toStepGeometry hL Q' hQ' OD' hNt').D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}

/-- **The old `𝐑`-terms of the two steps correspond** if the families are the same and the domains near `Z` which carry a term are the same. -/
theorem regionStepMap_inputCorr (hQB : Q'.Br = Q.Br) (hg : 𝒞'.g = 𝒞.g) (hβ : ∀ j, 1 ≤ j → j ≤ n → 𝒞'.β j = 𝒞.β j) (hχ : ∀ b b', X'.cut.χ b' = X.cut.χ b)
    {E : (j : ℕ) → (hj : j ≤ C.k) → RegularFamily N (C.pi j hj) (C.cells j hj)}
    (hT : ∀ j, 1 ≤ j → j ≤ n → (𝒞.T j).E = regularTermFamily D E j) (hT' : ∀ j, 1 ≤ j → j ≤ n → (𝒞'.T j).E = regularTermFamily D' E j)
    {Z : Finset (scaleGrid D.toSeqDom (n + 1)).Idx} (hZ : Z ⊆ X.ΛF) (hZΩ : gset D.toSeqDom (n + 1) Z ⊆ D'.toSeqDom.Ω (n + 1)) {hn : n < C.k}
    (P : OldRTerms hG D.toSeqDom hn.le F.β κ mv.Λ ϱ) (P' : OldRTerms hG D'.toSeqDom hn.le F.β κ mv.Λ ϱ) (hs : X.StepSource O t Bb cΓ)
    (hs' : X'.StepSource O' t Bb' cΓ') (ν₁ : X.CreatedNums F κp c₁₂ C₁₉ P.T mv Bb t ϱ) (ν₂ : X'.CreatedNums F κp c₁₂ C₁₉ P'.T mv Bb' t ϱ)
    (hR : ∀ a, P'.R a = P.R a)
    (hTT : ∀ i : FinerIdx (S := D.toSeqDom) hn.le, coarseSet D.toSeqDom hn i.hat ⊆ Z → (i ∈ P.T ↔ (i : FinerIdx (S := D'.toSeqDom) hn.le) ∈ P'.T)) :
    (regionStepMap X X' 𝒱 hQB hg hβ hχ hT hT' hZ hZΩ).InputCorr (FluctStep.createdInput P hs ν₁) (FluctStep.createdInput P' hs' ν₂) := by
  have hid : ∀ i : FinerIdx (S := D.toSeqDom) hn.le, (i.map (idGridMap D D' n (gfine D.toSeqDom (n + 1) Z)) : FinerIdx (S := D'.toSeqDom) hn.le) = i :=
    finerIdx_map_idGridMap D D'
  have him : Z.image (cubeφ (idGridMap D D' n (gfine D.toSeqDom (n + 1) Z)) (n + 1)) = Z :=
    (Finset.image_congr fun c _ => cubeφ_idGridMap D D' hn c).trans Finset.image_id'
  refine ⟨rfl, rfl, fun i hi hiW => ?_, fun i' hi' hiW => ?_, fun i hi hiW q hq q' hq' _ hqq => ?_⟩
  · exact (hid i).symm ▸ (hTT i hiW).1 hi
  · have h1 : coarseSet D.toSeqDom hn (FinerIdx.hat (S := D.toSeqDom) (hn := hn.le) i') ⊆ Z := him ▸ hiW
    exact ⟨i', (hTT i' h1).2 hi', h1, hid i'⟩
  · obtain ⟨𝔘, r₁, hb, -⟩ := P.bounded i hi
    have h1 : ∀ i' : FinerIdx (S := D'.toSeqDom) hn.le, i = i' → (P'.R i'.1).onPairs i'.2 q' = (P.R i.1).onPairs i.2 q := by
      rintro _ rfl
      rw [hR]
      exact ((hb.onPairs_congr (P.mem i hi).1 hb.sites_subset (q := q) (q' := q') (fun μ x hx => (hqq.1 μ x hx).symm)
        fun μ x hx => (hqq.2 μ x hx).symm).2).symm
    exact h1 _ (hid i).symm

end WilsonLoop

end CoreLean

end
