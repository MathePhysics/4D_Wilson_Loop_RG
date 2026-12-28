module

public import CoreLean.WilsonLoop.Core.NewRFamily
public import CoreLean.WilsonLoop.Core.StepRegionMap
public import CoreLean.WilsonLoop.Core.CreatedBackground

@[expose] public section

/-!
# The value of the family `𝐑^{(n+1)}` at the background of a step

Core (`BALABAN_CORE.tex`), `thm:step-density`(iii): the terms `𝐑^{(n+1)}(X, ·)` are formed on the torus, and the step in the region `Λ_{n+1}` of a label reads
them at the pair of its background.

* `createdR_region`: the new term of the step in the region and the one of the step on the torus agree at the pair of a configuration.
* `newR_ofCurrent`: the value of the family at the pair of a configuration is the real part of the new term of the step in the region.
-/

open Finset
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

variable {F : WalkNums} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ} {mv : MoveNums} {Bb cΓ Bb' cΓ' t : ℝ} {ϱ : Fin (n + 1) → ℝ}
  {O : StepObjs hG 𝔫.rM F ((hst.toStepGeometry hL Q hQ OD hNt).onRegion Λ hin).step.lt_k X.hmw X.hC ((hst.toStepGeometry hL Q hQ OD hNt).onRegion Λ hin).ΩD
    ((hst.toStepGeometry hL Q hQ OD hNt).onRegion Λ hin).Q ((hst.toStepGeometry hL Q hQ OD hNt).onRegion Λ hin).D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {O' : StepObjs hG 𝔫.rM F (hst'.toStepGeometry hL Q' hQ' OD' hNt').step.lt_k X'.hmw X'.hC (hst'.toStepGeometry hL Q' hQ' OD' hNt').ΩD
    (hst'.toStepGeometry hL Q' hQ' OD' hNt').Q (hst'.toStepGeometry hL Q' hQ' OD' hNt').D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {I : X.CreatedInput O} {I' : X'.CreatedInput O'}

/-- **The new term in a region is the one on the torus** (`thm:step-density`(iii)) at the pair of a configuration. -/
theorem createdR_region {hGc : IsClosed G.mats} {hP₀ : P₀.Good} (H : StepMap.GridNums X F γ C₁₉ hGc hP₀) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hh : 1 ≤ hS R₀) (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀) (hQB : Q'.Br = Q.Br) (hg : 𝒞'.g = 𝒞.g)
    (hβ : ∀ j, 1 ≤ j → j ≤ n → 𝒞'.β j = 𝒞.β j) (hχ : ∀ b b', X'.cut.χ b' = X.cut.χ b) {E : (j : ℕ) → (hj : j ≤ C.k) → RegularFamily N (C.pi j hj) (C.cells j hj)}
    (hT : ∀ j, 1 ≤ j → j ≤ n → (𝒞.T j).E = regularTermFamily D E j) (hT' : ∀ j, 1 ≤ j → j ≤ n → (𝒞'.T j).E = regularTermFamily D' E j)
    {Z : Finset (scaleGrid D.toSeqDom (n + 1)).Idx} (hZ : Z ⊆ X.ΛF) (hZΩ : gset D.toSeqDom (n + 1) Z ⊆ D'.toSeqDom.Ω (n + 1))
    (hI : (regionStepMap X X' 𝒱 hQB hg hβ hχ hT hT' hZ hZΩ).InputCorr I I')
    (hargs : ∀ (q : RetainedSmallField.PairOn (N := N) D.toSeqDom (X.gs Z)) (U : SupportedConfig D.toSeqDom (RetainedSmallField.fineSet D.toSeqDom (X.gs Z)) N),
      PairArgs ((hst.toStepGeometry hL Q hQ OD hNt).onRegion Λ hin).OD 𝒞.T (X.gs Z) q U →
      ArgsCarried 𝒞' (regionStepMap X X' 𝒱 hQB hg hβ hχ hT hT' hZ hZΩ).τ (X'.gs ((regionStepMap X X' 𝒱 hQB hg hβ hχ hT hT' hZ hZΩ).im Z)) q U)
    (hW : ∀ {Z₁ Z₂ : Set (Tor (ellT C.L C.mT))} (D₀ : StepGrid ((hst.toStepGeometry hL Q hQ OD hNt).onRegion Λ hin) (hst'.toStepGeometry hL Q' hQ' OD' hNt') O O' Z₁ Z₂),
      D₀.WalksCorr I.cΓ) (hZ' : Z ⊆ X'.ΛF) (hZc : (scaleGrid D.toSeqDom (n + 1)).Conn Z) {U : Config N (SequenceAverages.N0 D.toSeqDom)}
    (hq : currentPair D.toSeqDom hG (X.gs Z) U ∈ FluctStep.createdDom I Z) (hq' : currentPair D'.toSeqDom hG (X'.gs Z) U ∈ FluctStep.createdDom I' Z) :
    FluctStep.createdR 𝒱 I' hZ' hZc (currentPair D'.toSeqDom hG (X'.gs Z) U) = FluctStep.createdR 𝒱 I hZ hZc (currentPair D.toSeqDom hG (X.gs Z) U) := by
  have him : (regionStepMap X X' 𝒱 hQB hg hβ hχ hT hT' hZ hZΩ).im Z = Z :=
    (Finset.image_congr fun c _ => cubeφ_idGridMap D D' ((hst.toStepGeometry hL Q hQ OD hNt).onRegion Λ hin).step.lt_k c).trans Finset.image_id'
  generalize hm : regionStepMap X X' 𝒱 hQB hg hβ hχ hT hT' hZ hZΩ = m at hI him hargs
  have hσ : m.τ.σ = 1 := by rw [← hm]; rfl
  have hc : ∀ {Z' : Finset (scaleGrid D'.toSeqDom (n + 1)).Idx}, Z' = Z → PairCorr ((hst.toStepGeometry hL Q hQ OD hNt).onRegion Λ hin)
      (hst'.toStepGeometry hL Q' hQ' OD' hNt') m.τ (currentPair D.toSeqDom hG (X.gs Z) U) (currentPair D'.toSeqDom hG (X'.gs Z') U) := by
    rintro _ rfl μ x h h'
    subst hm
    exact ⟨rfl, rfl⟩
  have key : ∀ (Z' : Finset (scaleGrid D'.toSeqDom (n + 1)).Idx), Z' = m.im Z → ∀ (h₁ : Z' ⊆ X'.ΛF) (h₂ : (scaleGrid D'.toSeqDom (n + 1)).Conn Z'), Z' = Z →
      currentPair D'.toSeqDom hG (X'.gs Z') U ∈ FluctStep.createdDom I' Z' →
        FluctStep.createdR 𝒱 I' h₁ h₂ (currentPair D'.toSeqDom hG (X'.gs Z') U) = FluctStep.createdR 𝒱 I hZ hZc (currentPair D.toSeqDom hG (X.gs Z) U) := by
    rintro _ rfl h₁ h₂ h₃ h₄
    have e := m.eq_push (Finset.Subset.refl Z) (hc h₃)
    rw [e] at h₄ ⊢
    exact m.createdR_map (Finset.Subset.refl Z) H hconn hh hPG hI hZc h₂ (fun D₀ => hW D₀) hq h₄ (.inl hσ) fun U hU => hargs _ U hU
  exact key Z him.symm hZ' hZc rfl hq'

/-- **The value of `𝐑^{(n+1)}` at the pair of a configuration** is the real part of the new term of the step in the region. -/
theorem newR_ofCurrent {hGc : IsClosed G.mats} {hP₀ : P₀.Good} (H : StepMap.GridNums X F γ C₁₉ hGc hP₀) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hh : 1 ≤ hS R₀) (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀) (hQB : Q'.Br = Q.Br) (hg : 𝒞'.g = 𝒞.g)
    (hβ : ∀ j, 1 ≤ j → j ≤ n → 𝒞'.β j = 𝒞.β j) (hχ : ∀ b b', X'.cut.χ b' = X.cut.χ b) {E : (j : ℕ) → (hj : j ≤ C.k) → RegularFamily N (C.pi j hj) (C.cells j hj)}
    (hT : ∀ j, 1 ≤ j → j ≤ n → (𝒞.T j).E = regularTermFamily D E j) (hT' : ∀ j, 1 ≤ j → j ≤ n → (𝒞'.T j).E = regularTermFamily D' E j)
    {hk : n + 1 ≤ C.k} {Z : Finset (C.pi (n + 1) hk).Idx} (hZ : Z ⊆ X.ΛF) (hZΩ : gset D.toSeqDom (n + 1) Z ⊆ D'.toSeqDom.Ω (n + 1))
    (hI : (regionStepMap X X' 𝒱 hQB hg hβ hχ hT hT' hZ hZΩ).InputCorr I I')
    (hargs : ∀ (q : RetainedSmallField.PairOn (N := N) D.toSeqDom (X.gs Z)) (U : SupportedConfig D.toSeqDom (RetainedSmallField.fineSet D.toSeqDom (X.gs Z)) N),
      PairArgs ((hst.toStepGeometry hL Q hQ OD hNt).onRegion Λ hin).OD 𝒞.T (X.gs Z) q U →
      ArgsCarried 𝒞' (regionStepMap X X' 𝒱 hQB hg hβ hχ hT hT' hZ hZΩ).τ (X'.gs ((regionStepMap X X' 𝒱 hQB hg hβ hχ hT hT' hZ hZΩ).im Z)) q U)
    (hW : ∀ {Z₁ Z₂ : Set (Tor (ellT C.L C.mT))} (D₀ : StepGrid ((hst.toStepGeometry hL Q hQ OD hNt).onRegion Λ hin) (hst'.toStepGeometry hL Q' hQ' OD' hNt') O O' Z₁ Z₂),
      D₀.WalksCorr I.cΓ) (hZ' : Z ⊆ X'.ΛF) (hZc : (scaleGrid D.toSeqDom (n + 1)).Conn Z) {Bd : ℝ} {hBd : 1 ≤ Bd} {c₀ c₁ : ℝ}
    (hdom : ∀ q ∈ FluctStep.localDom I' hBd c₀ c₁ Z, q ∈ FluctStep.createdDom I' Z) {ρ₁ : CubeGrid C.size} {U : Config N C.size} (hU : ∀ μ x, U μ x ∈ G.carrier)
    (hq : currentPair D.toSeqDom hG (X.gs Z) (U.cast D.size_eq_N0) ∈ FluctStep.createdDom I Z)
    (hq' : PairOn.ofCurrent (PairConcrete.aC D'.toSeqDom) hG _ U ∈ (newR X' 𝒱 hk I' hBd c₀ c₁ ρ₁).domain Z) :
    (newR X' 𝒱 hk I' hBd c₀ c₁ ρ₁).toFun Z (PairOn.ofCurrent (PairConcrete.aC D'.toSeqDom) hG _ U) =
      ((FluctStep.createdR 𝒱 I hZ hZc (currentPair D.toSeqDom hG (X.gs Z) (U.cast D.size_eq_N0))).re : ℂ) := by
  have e : readPair X' hk Z (PairOn.ofCurrent (PairConcrete.aC D'.toSeqDom) hG _ U) = currentPair D'.toSeqDom hG (X'.gs Z) (U.cast D'.size_eq_N0) :=
    ((Equiv.symm_apply_eq _).1 (pairOnEquiv_symm_currentPair D' hG (fineSet_gset_cast D' hk Z) U)).symm
  have hd : readPair X' hk Z (PairOn.ofCurrent (PairConcrete.aC D'.toSeqDom) hG _ U) ∈ FluctStep.createdDom I' Z :=
    hdom _ (Set.mem_of_eq_of_mem (congrArg (readPair X' hk Z) (PairOn.gauge_one _).symm) (hq'.1.1 1 fun _ => G.carrier.one_mem))
  rw [e] at hd
  have h1 : createdVal X' 𝒱 hk I' Z (PairOn.ofCurrent (PairConcrete.aC D'.toSeqDom) hG _ U) =
      FluctStep.createdR 𝒱 I' hZ' hZc (readPair X' hk Z (PairOn.ofCurrent (PairConcrete.aC D'.toSeqDom) hG _ U)) := dite_eq_left (And.intro hZ' hZc)
  rw [e] at h1
  refine (newR_of_isReal X' 𝒱 hk I' hq' (PairOn.isReal_ofCurrent hG (Complex.ofReal_im _) hU)).trans ((congrArg (fun z : ℂ => (z.re : ℂ)) h1).trans ?_)
  exact congrArg (fun z : ℂ => (z.re : ℂ)) (createdR_region X X' 𝒱 H hconn hh hPG hQB hg hβ hχ hT hT' hZ hZΩ hI hargs hW hZ' hZc hq hd)

end WilsonLoop

end CoreLean

end
