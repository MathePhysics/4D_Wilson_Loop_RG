module

public import CoreLean.WilsonLoop.Core.ClassSymmetry
public import CoreLean.WilsonLoop.Core.NewRBackground

@[expose] public section

/-!
# The Arguments of the Old Terms in a Region and on the Torus

The value of the family of the new `𝐑`-terms at a background (`newR_ofCurrent`) compares the step in the region `Λ_{n+1}` of a label with the step on the torus along
the identity of the lattice. The classes of the arguments of the old terms depend on the lattice only, and not on the domains of the label, so they are the same.

* `argsCarried_region`: **the arguments in the region are arguments on the torus**.
-/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit
  RetainedVariational RetainedSmallField GaugeGroup GaugeGroup.LieSpace WalkFamilies Cubes CubeGrid DomainSeq
open WalkFamilies.ActStep GridMaps FluctStepRead

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L}
  {C : CubeSystem} {R R' : ℕ} [NeZero R] [NeZero R']
  {D : DomainSeq C.toScales C.eM C.eM_le_mT R} {D' : DomainSeq C.toScales C.eM C.eM_le_mT R'} {r : ℝ} {hr : G.IsLogRadius r}
  {eM₁ R₂ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k} {W : D.Support eM₁ heM₁ R₂} {W' : D'.Support eM₁ heM₁ R₂} {ν : SettingNumbers}
  {κ mm a₀v a₁v B₃ εBF cloc ε₁ ε₁' : ℝ} {V V' : Data G C.toScales} {n : ℕ} {ΩD ΩD' : Set (Tor (ellT C.L C.mT))}
  {hst : W.IsStepSupport hr hG a₀v a₁v B₃ εBF cloc V ε₁ n ν.mc ν.mw ν.RW ΩD} {hst' : W'.IsStepSupport hr hG a₀v a₁v B₃ εBF cloc V' ε₁' n ν.mc ν.mw ν.RW ΩD'}
  {hL : C.L = R₀.L} {Q : PairSetting hG D.toSeqDom} {hQ : Q.HasNumbers P₀ ν κ} {Q' : PairSetting hG D'.toSeqDom} {hQ' : Q'.HasNumbers P₀ ν κ}
  {OD : OldTermData D.toSeqDom n} {hNt : IsLeast {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ mm} OD.Nt} {OD' : OldTermData D'.toSeqDom n}
  {hNt' : IsLeast {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ mm} OD'.Nt} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {Λ : Set (Tor (ellT C.L C.mT))}
  {hin : IsInner D.toSeqDom n Λ} {𝒞 : StepCouplings ρ ((hst.toStepGeometry hL Q hQ OD hNt).onRegion Λ hin) α₀ α₁ E₀}
  {𝒞' : StepCouplings ρ (hst'.toStepGeometry hL Q' hQ' OD' hNt') α₀ α₁ E₀} (X : FluctStep 𝔫 ((hst.toStepGeometry hL Q hQ OD hNt).onRegion Λ hin) 𝒞)
  (X' : FluctStep 𝔫 (hst'.toStepGeometry hL Q' hQ' OD' hNt') 𝒞') (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm a₀v a₁v B₃ εBF cloc C.k n C.eM ρ α₀ α₁ E₀)

/-- **The arguments of the old terms in the region are arguments on the torus**, along the identity of the lattice, if the classes of the old terms are the same. -/
theorem argsCarried_region (hQB : Q'.Br = Q.Br) (hg : 𝒞'.g = 𝒞.g)
    (hβ : ∀ j, 1 ≤ j → j ≤ n → 𝒞'.β j = 𝒞.β j) (hχ : ∀ b b', X'.cut.χ b' = X.cut.χ b) {E : (j : ℕ) → (hj : j ≤ C.k) → RegularFamily N (C.pi j hj) (C.cells j hj)}
    (hT : ∀ j, 1 ≤ j → j ≤ n → (𝒞.T j).E = regularTermFamily D E j) (hT' : ∀ j, 1 ≤ j → j ≤ n → (𝒞'.T j).E = regularTermFamily D' E j)
    {Z : Finset (scaleGrid D.toSeqDom (n + 1)).Idx} (hZ : Z ⊆ X.ΛF) (hZΩ : gset D.toSeqDom (n + 1) Z ⊆ D'.toSeqDom.Ω (n + 1))
    (hZD : gset D.toSeqDom (n + 1) Z ⊆ D.toSeqDom.Ω (n + 1))
    (harg : ∀ j, 1 ≤ j → j ≤ n → ∀ Y : Set (Tor (ellT C.L C.mT)), (𝒞.T j).dom.arg Y ⊆ (𝒞'.T j).dom.arg Y)
    (q : RetainedSmallField.PairOn (N := N) D.toSeqDom (X.gs Z)) (U : SupportedConfig D.toSeqDom (RetainedSmallField.fineSet D.toSeqDom (X.gs Z)) N)
    (h : PairArgs ((hst.toStepGeometry hL Q hQ OD hNt).onRegion Λ hin).OD 𝒞.T (X.gs Z) q U) :
    ArgsCarried 𝒞' (regionStepMap X X' 𝒱 hQB hg hβ hχ hT hT' hZ hZΩ).τ (X'.gs ((regionStepMap X X' 𝒱 hQB hg hβ hχ hT hT' hZ hZΩ).im Z)) q U := by
  have him : (regionStepMap X X' 𝒱 hQB hg hβ hχ hT hT' hZ hZΩ).im Z = Z :=
    (Finset.image_congr fun c _ => cubeφ_idGridMap D D' ((hst.toStepGeometry hL Q hQ OD hNt).onRegion Λ hin).step.lt_k c).trans Finset.image_id'
  generalize hm : (regionStepMap X X' 𝒱 hQB hg hβ hχ hT hT' hZ hZΩ).im Z = Z' at him
  subst him
  intro q' U' hqq hUU j Y z hz hY
  obtain ⟨h1, hj, -, hYd, hzY, -⟩ := hz
  obtain ⟨z', hz', hzL⟩ := exists_mem_TL (S := D.toSeqDom) hYd hzY
  have hYΩ : Y ⊆ D.toSeqDom.Ω (j + 1) := (hY.trans hZD).trans (D.toSeqDom.Ω_anti (Nat.succ_le_succ hj))
  have h2 := h j Y z' ⟨h1, hj, OD.Zs_contains j ⟨hzL, hYΩ hz'⟩, hYd, hz', hYΩ.trans (OD.Λ_sub j h1 hj).1⟩ hY
  have hb : ∀ {μ x}, (μ, x) ∈ supportBondSet D.toSeqDom (fineSet D.toSeqDom Y) → (μ, x) ∈ supportBondSet D.toSeqDom (fineSet D.toSeqDom (X.gs Z')) := fun hx =>
    ⟨preimage_mono hY hx.1, preimage_mono hY hx.2⟩
  have e2 : restrictPairTo D.toSeqDom (X.gs Z') Y q' = restrictPairTo D.toSeqDom (X.gs Z') Y q := by
    refine Prod.ext (funext fun b => ?_) (funext fun b => ?_)
    · exact (configValue_on D.toSeqDom _ (hb b.2)).trans ((hqq b.1.1 b.1.2 (hb b.2) (hb b.2)).1.trans (configValue_on D.toSeqDom _ (hb b.2)).symm)
    · exact (formValue_on D.toSeqDom _ (hb b.2)).trans ((hqq b.1.1 b.1.2 (hb b.2) (hb b.2)).2.trans (formValue_on D.toSeqDom _ (hb b.2)).symm)
  have e3 : restrictRealTo D.toSeqDom (X.gs Z') Y U' = restrictRealTo D.toSeqDom (X.gs Z') Y U := funext fun b =>
    (configValue_on D.toSeqDom _ (hb b.2)).trans ((hUU b.1.1 b.1.2 (hb b.2) (hb b.2)).trans (configValue_on D.toSeqDom _ (hb b.2)).symm)
  exact harg j h1 hj Y (Set.mem_of_eq_of_mem (congrArg₂ Prod.mk e2 e3) h2)

end WilsonLoop

end CoreLean

end
