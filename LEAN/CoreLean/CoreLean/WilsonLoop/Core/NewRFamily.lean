module

public import CoreLean.WilsonLoop.Core.CreatedDomainRead
public import CoreLean.WilsonLoop.Core.JoinedReal

@[expose] public section

/-!
# The new `𝐑`-terms as a family of the density

Core (`BALABAN_CORE.tex`), `prop:step-r-family`, `cor:step-r-invariance`, `thm:step-density`(iii). For a step on the torus the new terms `𝐑^{(n+1)}(Z, ·)`, read on the
lattice of the density and replaced by their real parts, form a family with the properties of `def:other-terms`(i); its domains are open, it is real at the real pairs,
and it is defined at the joined pairs of scale `n + 1` if the old families are defined at the joined pairs of their scales.

* `SetsInSpaces`: the conditions `eq:sets-in-spaces` on the radii.
* `FluctStepRead.newR`: the family; `FluctStepRead.newR_of_isReal`: its values at the real pairs.
* `FluctStepRead.exists_newR`: its properties.
-/

open Set Finset Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit
  RetainedVariational RetainedSmallField GaugeGroup GaugeGroup.LieSpace WalkFamilies Cubes CubeGrid DomainSeq
open WalkFamilies.ActStep GridMaps

/-- **The conditions `eq:sets-in-spaces`** on the radii `ρ` of the sets of the joined pairs, the radii `t` of the regular margin, the boxes with `R₁` cubes of side
`L^{m₁}`, and the radii `a₀`, `a₁` of the space, for the step from `n` to `n + 1`; and the bound `t_*` of the moves. -/
structure SetsInSpaces (N : ℕ) (S : SeqDom) (n m₁ R₁ : ℕ) (c₅ cdl Crm : ℝ) (ρs : StepRadii) (t : ℕ → ℝ) (a₀ a₁ ts : ℝ) : Prop where
  valid : ρs.IsValid N S.L
  one_le : 1 ≤ S.mM
  m₁_le : m₁ ≤ S.mM
  box : S.L * (R₁ * S.L ^ m₁) ≤ S.L ^ S.mM
  t_pos : 0 < t (n + 1)
  ρ₁_pos : 0 < ρs.ρ₁ (n + 1)
  layer : 20 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ S.mM * t (n + 1) ≤ c₅
  derived : (S.L : ℝ) ^ S.mM * (t (n + 1) + ρs.ρ₁ (n + 1)) ≤ cdl
  t_le : Real.sqrt N * t (n + 1) ≤ 1 / 512
  ρ₁_le : ρs.ρ₁ (n + 1) ≤ 1 / 512
  a₀_ge : Crm * (t (n + 1) + ρs.ρ₁ (n + 1)) ≤ a₀
  a₁_ge : ρs.ρ₁ (n + 1) ≤ a₁
  second : ρs.ρ₀ (n + 1) / ρs.CJ ≤ a₀
  ts_le : ts ≤ ρs.ρ₂ n

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

section Cast

variable {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ}
  {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} {X : FluctStep 𝔫 𝒢 𝒞}

/-- The old terms with another name of the Hölder exponent: the conditions on the families of pairs do not change. -/
theorem exists_oldRTerms_cast {β β' Λ : ℝ} (hβ : β = β') {ϱ : Fin (n + 1) → ℝ} (P : OldRTerms hG 𝒢.S 𝒢.step.lt_k.le β κ Λ ϱ) :
    ∃ P' : OldRTerms hG 𝒢.S 𝒢.step.lt_k.le β' κ Λ ϱ, P'.T = P.T ∧ P'.R = P.R ∧
      ∀ {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (f : X.PairFam Z) (rg : Fin (n + 1) → CubeGrid (SequenceAverages.N0 𝒢.S)) (ts : ℝ) {Br : ℝ} (hBr : 1 ≤ Br)
        (a₀ a₁ : ℝ), f.IsFormed P' rg ts hBr a₀ a₁ → f.IsFormed P rg ts hBr a₀ a₁ := by
  subst hβ
  exact ⟨P, rfl, rfl, fun _ _ _ _ _ _ _ h => h⟩

end Cast

namespace FluctStepRead

section Def

variable [CompactSpace G.carrier] {C : CubeSystem} {R : ℕ} [NeZero R] {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L}
  {D : DomainSeq C.toScales C.eM C.eM_le_mT R} {r : ℝ} {hr : G.IsLogRadius r} {eM₁ R₂ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k} {W : D.Support eM₁ heM₁ R₂}
  {ν : SettingNumbers} {κ mm a₀v a₁v B₃ εBF cloc ε₁ : ℝ} {V : Data G C.toScales} {n : ℕ} {ΩD : Set (Tor (ellT C.L C.mT))}
  {hst : W.IsStepSupport hr hG a₀v a₁v B₃ εBF cloc V ε₁ n ν.mc ν.mw ν.RW ΩD} {hL : C.L = R₀.L} {Q : PairSetting hG D.toSeqDom} {hQ : Q.HasNumbers P₀ ν κ}
  {OD : OldTermData D.toSeqDom n} {hNt : IsLeast {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ mm} OD.Nt} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒞 : StepCouplings ρ (hst.toStepGeometry hL Q hQ OD hNt) α₀ α₁ E₀} (X : FluctStep 𝔫 (hst.toStepGeometry hL Q hQ OD hNt) 𝒞)
  (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm a₀v a₁v B₃ εBF cloc C.k n C.eM ρ α₀ α₁ E₀) (hk : n + 1 ≤ C.k)
  {F : WalkNums} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
  {O : StepObjs hG 𝔫.rM F (hst.toStepGeometry hL Q hQ OD hNt).step.lt_k X.hmw X.hC (hst.toStepGeometry hL Q hQ OD hNt).ΩD
    (hst.toStepGeometry hL Q hQ OD hNt).Q (hst.toStepGeometry hL Q hQ OD hNt).D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} (I : X.CreatedInput O)

/-- **The family `𝐑^{(n+1)}`** of the density: the real part of the invariant core of the new terms, for the grid `𝗋_{n+1}`. -/
def newR {Bd : ℝ} (hBd : 1 ≤ Bd) (c₀ c₁ : ℝ) (ρ₁ : CubeGrid C.size) : RTermFamily N (C.pi (n + 1) hk) :=
  (RTermFamily.ofRead ρ₁ G 0 (createdDat X hk I hBd c₀ c₁) (createdVal X 𝒱 hk I)).realPart

/-- The value at a pair of the domain with values in `G` and `𝔤`. -/
theorem newR_of_isReal {Bd : ℝ} {hBd : 1 ≤ Bd} {c₀ c₁ : ℝ} {ρ₁ : CubeGrid C.size} {Z : Finset (C.pi (n + 1) hk).Idx} {q : PairOn N (termSites (C.pi (n + 1) hk) 0 Z)}
    (hq : q ∈ (newR X 𝒱 hk I hBd c₀ c₁ ρ₁).domain Z) (h : q.IsReal G) : (newR X 𝒱 hk I hBd c₀ c₁ ρ₁).toFun Z q = ((createdVal X 𝒱 hk I Z q).re : ℂ) :=
  ((RTermFamily.ofRead ρ₁ G 0 (createdDat X hk I hBd c₀ c₁) (createdVal X 𝒱 hk I)).realPart_of_isReal h).trans
    (congrArg (fun z : ℂ => (z.re : ℂ)) (RTermFamily.ofRead_apply hq.1))

end Def

/-- **The joined pairs lie in the domains of the new terms**, for every step, on the torus or in a region: for `𝔫.γ ≤ γ₀` and radii in the ranges given by `c₅`, `c_dl`, `C_rm`, the
restriction of a joined pair of the order `n + 1` to a set of cubes in the region of the step lies in the domain of the new `𝐑`-terms, if the old terms are defined at the joined pairs. -/
def HasJoinedDomains [CompactSpace G.carrier] (hG : G.LieInput) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (m₁ R₁ : ℕ) (r₀ γ₀ c₅ cdl Crm : ℝ) : Prop :=
  ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
    {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞) {F : WalkNums} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
    {O : StepObjs hG 𝔫.rM F 𝒢.step.lt_k X.hmw X.hC 𝒢.ΩD 𝒢.Q 𝒢.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} {mv : MoveNums} {Bb cΓ tb : ℝ} {ϱ : Fin (n + 1) → ℝ}
    (P : OldRTerms hG 𝒢.S 𝒢.step.lt_k.le F.β κ mv.Λ ϱ) (hs : X.StepSource O tb Bb cΓ) (ν' : X.CreatedNums F κp c₁₂ C₁₉ P.T mv Bb tb ϱ),
    𝔫.γ ≤ γ₀ → 𝒢.Q.P.ϱ ≤ 𝒢.Q.layer.ϱb → 2 * (27 + 𝒢.S.L) * 𝒢.S.L ^ 𝒢.Q.mc ≤ 𝒢.S.L ^ 𝒢.S.mM →
    (∀ j, 1 ≤ j → j ≤ n → IsPairClass G fun X => (𝒞.T j).dom.arg X) →
    ∀ {rg : Fin (n + 1) → CubeGrid (SequenceAverages.N0 𝒢.S)} {ρs : StepRadii} {t : ℕ → ℝ} {𝓡 : Set (Root 𝒢.S N)},
    (∀ i ∈ P.T, (P.R i.1).IsDefinedOnJoined (hj := (Nat.lt_succ_iff.1 i.1.2).trans 𝒢.step.lt_k.le) (rg i.1) 𝒢.Q ρs 𝓡) →
    HasRegularRoots hG 𝓡 (fun j => (R₁ * 𝒢.S.L ^ m₁ : ℕ) * sp 𝒢.S.L 𝒢.S.k j) t →
    ∀ {Br a₀ a₁ c₀ c₁ : ℝ} (hBr : 1 ≤ Br), Br ≤ 𝒢.Q.Br → X.SpaceRadii Br c₀ c₁ → 0 < a₀ ∧ 0 < a₁ ∧ a₀ < c₀ ∧ a₁ < c₁ → SetsInSpaces N 𝒢.S n m₁ R₁ c₅ cdl Crm ρs t a₀ a₁ mv.ts →
    (FluctStep.createdInput P hs ν').RadiiLe Br (2 * c₀) (2 * c₁) → Real.exp mv.tA - 1 ≤ r₀ → 4 * max c₁ c₀ < 𝒢.S.L * mv.tJ →
    ∀ {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx}, Z ⊆ X.ΛF → ∀ {p : PairData 𝒢.S N × BaseForms N 𝒢.S}, JoinedToReal G (formedSet 𝒢.Q ρs 𝓡 .large) p →
      p.1.IsInterior → p.1.IsSeparated → p.1.j = n + 1 → p.1.X = X.gs Z →
      PairArgs 𝒢.OD 𝒞.T (X.gs Z) (restrictPair 𝒢.S (X.gs Z) p.1.Ub p.1.J) (restrictSupport 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) p.1.U) →
        restrictPair 𝒢.S (X.gs Z) p.1.Ub p.1.J ∈ FluctStep.createdDom (FluctStep.createdInput P hs ν') Z

/-- **The set at which a new term is formed lies in the domain of the new term**, for every step, on the torus or in a region: for `𝔫.γ ≤ γ₀` and radii `c₀`, `c₁` with the conditions of a new term.
The set is open in the set of the complex pairs, and it is invariant under the gauge transformations with values in `G`. -/
def HasLocalDomains (hG : G.LieInput) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (r₀ γ₀ : ℝ) : Prop :=
  ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
    {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞) {F : WalkNums} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
    {O : StepObjs hG 𝔫.rM F 𝒢.step.lt_k X.hmw X.hC 𝒢.ΩD 𝒢.Q 𝒢.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} {mv : MoveNums} {Bb cΓ tb : ℝ} {ϱ : Fin (n + 1) → ℝ}
    (P : OldRTerms hG 𝒢.S 𝒢.step.lt_k.le F.β κ mv.Λ ϱ) (hs : X.StepSource O tb Bb cΓ) (ν' : X.CreatedNums F κp c₁₂ C₁₉ P.T mv Bb tb ϱ),
    𝔫.γ ≤ γ₀ → 𝒢.Q.P.ϱ ≤ 𝒢.Q.layer.ϱb → 2 * (27 + 𝒢.S.L) * 𝒢.S.L ^ 𝒢.Q.mc ≤ 𝒢.S.L ^ 𝒢.S.mM →
    (∀ j, 1 ≤ j → j ≤ n → IsPairClass G fun X => (𝒞.T j).dom.arg X) →
    ∀ {Br c₀ c₁ : ℝ} (hBr : 1 ≤ Br), Br ≤ 𝒢.Q.Br → X.SpaceRadii Br c₀ c₁ → (FluctStep.createdInput P hs ν').RadiiLe Br (2 * c₀) (2 * c₁) → Real.exp mv.tA - 1 ≤ r₀ →
    ∀ {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx},
      (Z ⊆ X.ΛF → ∀ q ∈ FluctStep.localDom (FluctStep.createdInput P hs ν') hBr c₀ c₁ Z, q ∈ FluctStep.createdDom (FluctStep.createdInput P hs ν') Z) ∧
      (∀ q ∈ FluctStep.localDom (FluctStep.createdInput P hs ν') hBr c₀ c₁ Z, ∀ᶠ a in 𝓝 (pairCoords 𝒢.S q), ∀ q' : RetainedSmallField.PairOn (N := N) 𝒢.S (X.gs Z), pairCoords 𝒢.S q' = a →
        q' ∈ PairManifold 𝒢.S G (X.gs Z) → q' ∈ FluctStep.localDom (FluctStep.createdInput P hs ν') hBr c₀ c₁ Z) ∧
      ∀ w : Site (SequenceAverages.N0 𝒢.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, w x ∈ G.carrier) → ∀ q ∈ FluctStep.localDom (FluctStep.createdInput P hs ν') hBr c₀ c₁ Z,
        gaugePair 𝒢.S w q ∈ FluctStep.localDom (FluctStep.createdInput P hs ν') hBr c₀ c₁ Z

/-- **The numbers of `prop:step-r-family`**: for `𝔫.γ ≤ γ₀` and radii in the ranges given by `c₅`, `c_dl`, `C_rm`, the new `𝐑`-terms of every step on the torus are bounded, have
open domains, are real at the real pairs, and are defined at the pairs of the constructions; the joined pairs lie in the domains of the new terms also for the steps in a region. -/
def IsNewRConstants [CompactSpace G.carrier] (hG : G.LieInput) (hGc : IsClosed G.mats) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (m₁ R₁ : ℕ) (r₀ γ₀ c₅ cdl Crm : ℝ) : Prop :=
  G.IsLogRadius r₀ ∧ 0 < γ₀ ∧ 0 < c₅ ∧ 0 < cdl ∧ 0 < Crm ∧ γ₀ ≤ Real.log (1 + r₀) / 3 ∧ HasJoinedDomains hG R₀ P₀ m₁ R₁ r₀ γ₀ c₅ cdl Crm ∧
    HasLocalDomains hG R₀ P₀ r₀ γ₀ ∧
    ∀ {C : CubeSystem} {R : ℕ} [NeZero R] {D : DomainSeq C.toScales C.eM C.eM_le_mT R} {r : ℝ} {hr : G.IsLogRadius r} {eM₁ R₂ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k}
      {W : D.Support eM₁ heM₁ R₂} {ν : SettingNumbers} {κ mm a₀v a₁v B₃ εBF cloc ε₁ : ℝ} {V : Data G C.toScales} {n : ℕ} {ΩD : Set (Tor (ellT C.L C.mT))}
      {hst : W.IsStepSupport hr hG a₀v a₁v B₃ εBF cloc V ε₁ n ν.mc ν.mw ν.RW ΩD} {hL : C.L = R₀.L} {Q : PairSetting hG D.toSeqDom} {hQ : Q.HasNumbers P₀ ν κ}
      {OD : OldTermData D.toSeqDom n} {hNt : IsLeast {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ mm} OD.Nt} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
      {𝒞 : StepCouplings ρ (hst.toStepGeometry hL Q hQ OD hNt) α₀ α₁ E₀} (X : FluctStep 𝔫 (hst.toStepGeometry hL Q hQ OD hNt) 𝒞)
      (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm a₀v a₁v B₃ εBF cloc C.k n C.eM ρ α₀ α₁ E₀) (hk : n + 1 ≤ C.k) {F : WalkNums} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
      {O : StepObjs hG 𝔫.rM F (hst.toStepGeometry hL Q hQ OD hNt).step.lt_k X.hmw X.hC (hst.toStepGeometry hL Q hQ OD hNt).ΩD
        (hst.toStepGeometry hL Q hQ OD hNt).Q (hst.toStepGeometry hL Q hQ OD hNt).D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} {mv : MoveNums} {Bb cΓ tb : ℝ} {ϱ : Fin (n + 1) → ℝ}
      (P : OldRTerms hG (hst.toStepGeometry hL Q hQ OD hNt).S (hst.toStepGeometry hL Q hQ OD hNt).step.lt_k.le F.β κ mv.Λ ϱ) (hs : X.StepSource O tb Bb cΓ)
      (ν' : X.CreatedNums F κp c₁₂ C₁₉ P.T mv Bb tb ϱ),
      𝔫.γ ≤ γ₀ → StepMap.GridNums X F γ C₁₉ hGc hP₀ →
      -- the step is one on the torus with the same cut-off at every bond
      (hst.toStepGeometry hL Q hQ OD hNt).Λ = Set.univ → (∀ c, c ∈ X.ΛF) → (∀ b b', X.cut.χ b = X.cut.χ b') → X.SpaceRadii (hst.toStepGeometry hL Q hQ OD hNt).Q.Br α₀ α₁ →
      -- the old regular terms
      (∀ j, 1 ≤ j → j ≤ n → IsPairClass G fun X => (𝒞.T j).dom.arg X) →
      (∀ {Z Z' : Set (hst.toStepGeometry hL Q hQ OD hNt).Tr}
        (D' : StepGrid (hst.toStepGeometry hL Q hQ OD hNt) (hst.toStepGeometry hL Q hQ OD hNt) O O Z Z'), D'.WalksCorr cΓ) →
      -- the old `𝐑`-terms are given on the torus, and they are defined at the joined pairs
      (∀ i ∈ P.T, ∀ Y, Cubes.IsConn Y → (⟨i.1, Y⟩ : FinerIdx (hst.toStepGeometry hL Q hQ OD hNt).step.lt_k.le) ∈ P.T) →
      ∀ {rg : Fin (n + 1) → CubeGrid (SequenceAverages.N0 D.toSeqDom)} {ρ₁ : CubeGrid C.size}, P.side ∣ ρ₁.side → (∀ j, (rg j).side ∣ ρ₁.side) →
      (∀ ρ' : CubeGrid (SequenceAverages.N0 D.toSeqDom), ρ'.side = ρ₁.side → X.OverSymmetric ρ') →
      (∀ ρ' : CubeGrid (SequenceAverages.N0 D.toSeqDom), ρ'.side = ρ₁.side → X.ArgsSymmetric 𝒱 ρ') →
      ∀ {ρs : StepRadii} {t : ℕ → ℝ} {𝓡 : Set (Root D.toSeqDom N)},
      (∀ i ∈ P.T, (P.R i.1).IsDefinedOnJoined (hj := (Nat.lt_succ_iff.1 i.1.2).trans (hst.toStepGeometry hL Q hQ OD hNt).step.lt_k.le) (rg i.1) Q ρs 𝓡) →
      HasRegularRoots hG 𝓡 (fun j => (R₁ * D.toSeqDom.L ^ m₁ : ℕ) * sp D.toSeqDom.L D.toSeqDom.k j) t → ∀ {k' : ℕ}, trivialRoot D.toSeqDom N k' ∈ 𝓡 → n + 1 ≤ k' →
      -- the joined pairs are arguments of the classes of the old regular terms
      (∀ (Z : Finset (scaleGrid D.toSeqDom (n + 1)).Idx) (p : PairData D.toSeqDom N × BaseForms N D.toSeqDom), JoinedToReal G (formedSet Q ρs 𝓡 .large) p →
        p.1.IsInterior → p.1.IsSeparated → p.1.j = n + 1 → p.1.X = X.gs Z →
          PairArgs (hst.toStepGeometry hL Q hQ OD hNt).OD 𝒞.T (X.gs Z) (restrictPair D.toSeqDom (X.gs Z) p.1.Ub p.1.J) (restrictSupport D.toSeqDom (RetainedSmallField.fineSet D.toSeqDom (X.gs Z)) p.1.U)) →
      -- the radii
      ∀ {Br a₀ a₁ c₀ c₁ : ℝ} (hBr : 1 ≤ Br), Br ≤ Q.Br → X.SpaceRadii Br c₀ c₁ → 0 < a₀ ∧ 0 < a₁ ∧ a₀ < c₀ ∧ a₁ < c₁ → SetsInSpaces N D.toSeqDom n m₁ R₁ c₅ cdl Crm ρs t a₀ a₁ mv.ts →
      (FluctStep.createdInput P hs ν').RadiiLe Br (2 * c₀) (2 * c₁) → Real.exp mv.tA - 1 ≤ r₀ → 4 * max c₁ c₀ < D.toSeqDom.L * mv.tJ →
      -- the space and the bound of the new terms
      ∀ {𝔘 : (Z : Finset (C.pi (n + 1) hk).Idx) → Set (PairOn N (termSites (C.pi (n + 1) hk) 0 Z))},
      (∀ Z, ∀ q : PairOn N (termSites (C.pi (n + 1) hk) 0 Z), readPair X hk Z q ∈ RetainedSmallField.pairSpace Q (n + 1) (X.gs Z) ν'.b₀ ν'.b₁ ν'.b₀ → q ∈ 𝔘 Z) →
      ∀ {ϱ' κ' : ℝ}, κ' ≤ ν'.κr - PolymerGrid.kappa2 →
      2 ^ 13 * PolymerGrid.C7 * epsHm 𝔫.cA E₀ ν'.εV' κ D.toSeqDom.L ((D.toSeqDom.L : ℝ) ^ D.toSeqDom.mM) tb 0 * (ν'.εW / ν'.εV') ≤ ϱ' → 0 ≤ ϱ' →
        (newR X 𝒱 hk (FluctStep.createdInput P hs ν') hBr c₀ c₁ ρ₁).IsBounded G 𝔘 ρ₁ ϱ' κ' ∧
        (newR X 𝒱 hk (FluctStep.createdInput P hs ν') hBr c₀ c₁ ρ₁).HasOpenDomains G ∧
        (newR X 𝒱 hk (FluctStep.createdInput P hs ν') hBr c₀ c₁ ρ₁).IsRealOnReal G ∧
        ∀ {ρ₂ : CubeGrid (SequenceAverages.N0 D.toSeqDom)}, ρ₂.side = ρ₁.side →
          ((newR X 𝒱 hk (FluctStep.createdInput P hs ν') hBr c₀ c₁ ρ₁).castGrid D.size_eq_N0 (stepGrid D.toSeqDom hk) rfl).IsDefinedOnJoined (hj := hk) ρ₂ Q ρs 𝓡 .large

/-- **The family of the new `𝐑`-terms of a step on the torus** (`prop:step-r-family`, `cor:step-r-invariance`, `thm:step-density`(iii)). -/
theorem exists_newR [CompactSpace G.carrier] (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hsimple : G.IsSimple) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (hR₀ : 28 ≤ R₀.L) (hh : 1 ≤ hS R₀) (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀) {m₁ R₁ : ℕ}
    (hSize : 2 ≤ R₁ * R₀.L ^ m₁) (hBox : RetainedBoxGaugeTheorem hG R₀.L m₁ R₁) :
    ∃ r₀ γ₀ c₅ cdl Crm : ℝ, IsNewRConstants hG hGc R₀ P₀ hP₀ m₁ R₁ r₀ γ₀ c₅ cdl Crm := by
  have hc : G.carrier ≤ G.complexified := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨γ₁, hγ₁, H₁⟩ := exists_createdR_symm hG hGc hconn R₀ P₀ hP₀ hh hPG
  obtain ⟨γ₂, hγ₂, H₂⟩ := exists_symmStepMap hG hGc hconn R₀ P₀ hP₀ hh hPG
  obtain ⟨r₀, γ₃, hr₀, hγ₃, H₃⟩ := FluctStep.exists_localDom G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨c₅, cdl, Crm, h5, hd, hC, H₄⟩ := FluctStep.exists_joined_family (hG := hG) (P₀ := P₀) hGc hconn hR₀ hP₀ hSize hBox
  have hl : 0 < Real.log (1 + r₀) / 3 := div_pos (Real.log_pos (by linarith only [hr₀.pos])) (by norm_num)
  refine ⟨r₀, min (min γ₁ γ₂) (min γ₃ (Real.log (1 + r₀) / 3)), c₅, cdl, Crm, ?_⟩
  unfold IsNewRConstants
  -- the sets of the new terms
  have HL : HasLocalDomains hG R₀ P₀ r₀ (min (min γ₁ γ₂) (min γ₃ (Real.log (1 + r₀) / 3))) := by
    intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀ 𝔫 𝒢 𝒞 X F γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ O mv Bb cΓ tb ϱ P hs ν' hγ hϱ hM hcl Br c₀ c₁ hBr hBrQ hRc hle htA Z
    have hϱ₀ : P₀.ϱ ≤ ν.layer.ϱb := by
      have h := hϱ
      rw [𝒢.numbers.layer_eq] at h
      exact (𝒢.numbers.P_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).symm.le.trans h
    have hM₀ : 2 * (27 + R₀.L) * R₀.L ^ ν.mc ≤ R₀.L ^ mM := by
      have h := hM
      rwa [𝒢.L_eq, 𝒢.numbers.mc_eq, 𝒢.mM_eq] at h
    exact H₃ (FluctStep.createdInput_isReady (X := X) hsimple P hs ν') (FluctStep.createdInput_gaugeStable P hs ν') hcl (hγ.trans ((min_le_right _ _).trans (min_le_left _ _))) hϱ₀ hM₀ hBr hBrQ hRc hle htA
  -- the pairs of the families lie in these sets
  have HF : ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
      {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} {X : FluctStep 𝔫 𝒢 𝒞} {F : WalkNums} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
      {O : StepObjs hG 𝔫.rM F 𝒢.step.lt_k X.hmw X.hC 𝒢.ΩD 𝒢.Q 𝒢.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} {mv : MoveNums} {Bb cΓ tb : ℝ} {ϱ : Fin (n + 1) → ℝ}
      {P : OldRTerms hG 𝒢.S 𝒢.step.lt_k.le F.β κ mv.Λ ϱ} (hs : X.StepSource O tb Bb cΓ) (ν' : X.CreatedNums F κp c₁₂ C₁₉ P.T mv Bb tb ϱ),
      (∀ j, 1 ≤ j → j ≤ n → IsPairClass G fun X => (𝒞.T j).dom.arg X) → ∀ {Br a₀ a₁ c₀ c₁ : ℝ} (hBr : 1 ≤ Br), 0 < a₀ ∧ 0 < a₁ ∧ a₀ < c₀ ∧ a₁ < c₁ → 4 * max c₁ c₀ < 𝒢.S.L * mv.tJ →
      ∀ {rg : Fin (n + 1) → CubeGrid (SequenceAverages.N0 𝒢.S)} {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} {f : X.PairFam Z}, f.IsFormed P rg mv.ts hBr a₀ a₁ →
        f.q Complex.I ∈ FluctStep.localDom (FluctStep.createdInput P hs ν') hBr c₀ c₁ Z := by
    intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀ 𝔫 𝒢 𝒞 X F γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ O mv Bb cΓ tb ϱ P hs ν' hcl Br a₀ a₁ c₀ c₁ hBr har htJ rg Z f hf
    have h1 := (hf.rep 1 ⟨by norm_num, le_rfl⟩).innerPair.rep
    rw [Complex.ofReal_one, one_mul] at h1
    have hJ : 4 * max a₁ a₀ < 𝒢.S.L * mv.tJ :=
      (mul_le_mul_of_nonneg_left (max_le_max har.2.2.2.le har.2.2.1.le) (by norm_num : (0 : ℝ) ≤ 4)).trans_lt htJ
    exact ⟨a₀, a₁, f.U, f.A Complex.I, har, h1, (hf.movesOver har.1.le hs ν' hJ).innerPair, pairArgs_innerPair hcl Set.Subset.rfl hf.args⟩
  refine ⟨hr₀, lt_min (lt_min hγ₁ hγ₂) (lt_min hγ₃ hl), h5, hd, hC, (min_le_right _ _).trans (min_le_right _ _), ?_, HL, ?_⟩
  · -- the joined pairs of a step on the torus or in a region
    intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀ 𝔫 𝒢 𝒞 X F γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ O mv Bb cΓ tb ϱ P hs ν' hγ hϱ hM hcl rg ρs t 𝓡 hdef hreg Br a₀ a₁ c₀ c₁ hBr hBrQ hRc har hset hle htA htJ
      Z hZ p hp hi hsep hj hX harg
    have hRa := hRc.mono hBr har
    have hγ4 := hγ.trans ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨P', hPT, hPR, hPf⟩ := exists_oldRTerms_cast (X := X) ν'.βd_eq.symm P
    obtain ⟨f, hf, hfq⟩ := H₄ (X := X) (hBr := hBr) hZ hRa hr₀ hγ4 hϱ hM hset.m₁_le hset.one_le hset.box hset.valid hset.t_pos hset.ρ₁_pos hset.layer hset.derived hset.t_le
      hset.ρ₁_le hset.a₀_ge hset.a₁_ge hset.second hreg hp hi hsep hj hX (P := P') (rg := rg) (by rw [hPT, hPR]; exact hdef) hset.ts_le hcl harg
    have h2 := (HL X P hs ν' hγ hϱ hM hcl hBr hBrQ hRc hle htA).1 hZ _ (HF hs ν' hcl hBr har htJ (hPf f rg mv.ts hBr a₀ a₁ hf))
    rw [hfq] at h2
    exact (FluctStep.mem_createdDom_congr (innerPair_innerPair _)).1 h2
  intro C R _ D r hr eM₁ R₂ heM₁ W ν κ mm a₀v a₁v B₃ εBF cloc ε₁ V n ΩD hst hL Q hQ OD hNt ρ α₀ α₁ E₀ 𝔫 𝒞 X 𝒱 hk F γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ O mv Bb cΓ tb ϱ
    P hs ν' hγ H hΛ hΛF hχ hRo hcl hW hT rg ρ₁ hside hrg hover hsymm ρs t 𝓡 hdef hreg k' htriv hk' hjarg Br a₀ a₁ c₀ c₁ hBr hBrQ hRc har hset hle htA htJ 𝔘 h𝔘 ϱ' κ' hκ hϱ hϱ0
  have hγ1 := hγ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγ2 := hγ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hRa := hRc.mono hBr har
  have hγ4 := hγ.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨ρ₂, hρ₂⟩ := CubeGrid.exists_cast D.size_eq_N0 ρ₁
  have hϱ₀ : P₀.ϱ ≤ ν.layer.ϱb := by
    have h := H.ϱ_le
    rw [(hst.toStepGeometry hL Q hQ OD hNt).numbers.layer_eq] at h
    exact ((hst.toStepGeometry hL Q hQ OD hNt).numbers.P_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).symm.le.trans h
  have hM₀ : 2 * (27 + R₀.L) * R₀.L ^ ν.mc ≤ R₀.L ^ C.eM := by
    have h := H.mc_le
    rwa [(hst.toStepGeometry hL Q hQ OD hNt).L_eq, (hst.toStepGeometry hL Q hQ OD hNt).numbers.mc_eq, (hst.toStepGeometry hL Q hQ OD hNt).mM_eq] at h
  -- the old terms with the exponent of the pairs
  obtain ⟨P', hPT, hPR, hPf⟩ := exists_oldRTerms_cast (X := X) ν'.βd_eq.symm P
  -- the pairs of the families lie in the sets of the new terms
  have Hloc := fun Z => HL X P hs ν' hγ H.ϱ_le H.mc_le hcl hBr hBrQ hRc hle htA (Z := Z)
  have hmem : ∀ (Z : Finset (scaleGrid D.toSeqDom (n + 1)).Idx) (f : X.PairFam Z), f.IsFormed P' rg mv.ts hBr a₀ a₁ →
      ∀ w : Site (SequenceAverages.N0 D.toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, w x ∈ G.carrier) →
        gaugePair D.toSeqDom w (f.q Complex.I) ∈ FluctStep.localDom (FluctStep.createdInput P hs ν') hBr c₀ c₁ Z := fun Z f hf w hw =>
    (Hloc Z).2.2 w hw _ (HF hs ν' hcl hBr har htJ (hPf f rg mv.ts hBr a₀ a₁ hf))
  -- the families of the joined pairs
  have hfam : ∀ (Z : Finset (scaleGrid D.toSeqDom (n + 1)).Idx) (p : PairData D.toSeqDom N × BaseForms N D.toSeqDom), JoinedToReal G (formedSet Q ρs 𝓡 .large) p →
      p.1.IsInterior → p.1.IsSeparated → p.1.j = n + 1 → p.1.X = X.gs Z →
        ∃ f : X.PairFam Z, f.IsFormed P' rg mv.ts hBr a₀ a₁ ∧ f.q Complex.I = innerPair (restrictPair D.toSeqDom (X.gs Z) p.1.Ub p.1.J) := fun Z p hp hi hsep hj hX =>
    H₄ (X := X) (fun c _ => hΛF c) hRa hr₀ hγ4 H.ϱ_le H.mc_le hset.m₁_le hset.one_le hset.box hset.valid hset.t_pos hset.ρ₁_pos hset.layer hset.derived hset.t_le
      hset.ρ₁_le hset.a₀_ge hset.a₁_ge hset.second hreg hp hi hsep hj hX (P := P') (rg := rg) (by rw [hPT, hPR]; exact hdef) hset.ts_le hcl (hjarg Z p hp hi hsep hj hX)
  have hB : (RTermFamily.ofRead ρ₁ G 0 (createdDat X hk (FluctStep.createdInput P hs ν') hBr c₀ c₁) (createdVal X 𝒱 hk (FluctStep.createdInput P hs ν'))).IsBounded G 𝔘 ρ₁ ϱ' κ' :=
    (isReadTerm_created (X := X) (𝒱 := 𝒱) hk hGc hΛF (fun Z => (Hloc Z).1 fun c _ => hΛF c) h𝔘 hρ₂ hκ hϱ hϱ0
      (H₁ X 𝒱 P hs ν' hγ1 hϱ₀ hM₀ H hΛ hχ hRo hW (hρ₂ ▸ hside) (hover ρ₂ hρ₂) (hsymm ρ₂ hρ₂) hT) (trivial_mem_of_families (𝒢 := hst.toStepGeometry hL Q hQ OD hNt) (X := X) (P := P') (rg := rg)
        (hBr := hBr) hc hset.valid htriv hk' hmem hfam)).isBounded
  have hO : (RTermFamily.ofRead ρ₁ G 0 (createdDat X hk (FluctStep.createdInput P hs ν') hBr c₀ c₁) (createdVal X 𝒱 hk (FluctStep.createdInput P hs ν'))).HasOpenDomains G :=
    fun Z _ => RTermFamily.isRelOpen_coreDomain hG hGc hc (fun Z => isRelOpen_createdDat hk Z (Hloc Z).2.1) Z
  refine ⟨hB.realPart, hO.realPart, RTermFamily.realPart_isRealOnReal _, fun {ρ₂'} hρ₂' => ?_⟩
  have e := RTermFamily.castGrid_realPart (RTermFamily.ofRead ρ₁ G 0 (createdDat X hk (FluctStep.createdInput P hs ν') hBr c₀ c₁) (createdVal X 𝒱 hk (FluctStep.createdInput P hs ν')))
    D.size_eq_N0 (stepGrid D.toSeqDom hk) rfl
  refine (congrArg (fun R' : RTermFamily N (stepGrid D.toSeqDom hk) => R'.IsDefinedOnJoined (S := D.toSeqDom) (hj := hk) ρ₂' Q ρs 𝓡 .large) e).mpr ?_
  exact (isDefinedOnJoined_created (X := X) 𝒱 (P := P') hρ₂' hB (HasFamily.transport (X := X) 𝒱 (P := P') hΛF (hRa.radii_of hBr) H hconn hh hPG (by rw [hPT]; exact hT) hrg hsymm
    fun ρ' hρ' _ hh' _ hZ hc => H₂ X 𝒱 hγ2 hϱ₀ hM₀ hΛ hχ hRo (hover ρ' hρ') hh' hZ hc) hmem hset.valid hfam).realPart

end FluctStepRead

end WilsonLoop

end CoreLean

end
