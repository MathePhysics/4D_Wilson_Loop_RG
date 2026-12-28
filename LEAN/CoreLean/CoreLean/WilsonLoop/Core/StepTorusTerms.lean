module

public import CoreLean.SmallFieldStep
public import CoreLean.LAStepRep
public import CoreLean.WilsonLoop.Core.OldTermsLink
public import CoreLean.WilsonLoop.Core.StepPolymers

@[expose] public section

/-!
# The new regular terms of a step in a region are those of the step on the torus

Core, `thm:small-field-step`(ii) and `thm:collected-step`(ii) at the background of a step: the family of regular terms of the new scale is formed on the torus, with the
trivial data, and its terms at the polymers in the region of a step on a term of the density are the terms of this step.  The two steps have different sequences of
domains on the same torus, and the grid map between them is the identity.

* `regularTermFamily_eq`: the terms of a family of a density on the sets of the torus do not depend on the sequence of domains.
* `exists_newE_eq`: the new terms of two steps whose old terms are those of the same families, at the restriction of the background of the first.
-/

open Finset MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit
  RetainedVariational RetainedSmallField GaugeGroup GaugeGroup.LieSpace WalkFamilies Cubes CubeGrid DomainSeq
open WalkFamilies.ActStep GridMaps

variable {N : ℕ} [NeZero N]

/-- **The terms of a family on the sets of the torus do not depend on the sequence of domains.** -/
theorem regularTermFamily_eq {C : CubeSystem} {he : C.eM ≤ C.mT} {R R' : ℕ} [NeZero R] [NeZero R'] (D : DomainSeq C.toScales C.eM he R) (D' : DomainSeq C.toScales C.eM he R')
    (E : (j : ℕ) → (hj : j ≤ C.k) → RegularFamily N (C.pi j hj) (C.cells j hj)) (j : ℕ) (X : Set (Tor (ellT C.L C.mT)))
    (q : RetainedSmallField.PairOn (N := N) D.toSeqDom X) (z : Tor (ellT C.L C.mT)) :
    regularTermFamily D' E j X q z = regularTermFamily D E j X q z := rfl

variable {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The new terms of a step at its background are those of a second step** with a sequence of domains on the same torus, the same numbers, and the same old
families. -/
theorem exists_newE_eq [ConnectedSpace G.carrier] (hG : G.LieInput) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    (hh : 1 ≤ hS R₀) (hPG : GridGood G hG G.isClosed_mats G.isConnected_carrier (hS R₀) hh P₀) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ {C : CubeSystem} {he : C.eM ≤ C.mT} {R R' : ℕ} [NeZero R] [NeZero R']
      {D : DomainSeq C.toScales C.eM he R} {D' : DomainSeq C.toScales C.eM he R'} {r : ℝ} {hr : G.IsLogRadius r}
      {eM₁ R₂ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k} {W : D.Support eM₁ heM₁ R₂} {W' : D'.Support eM₁ heM₁ R₂} {ν : SettingNumbers}
      {κ mm a₀v a₁v B₃ εBF cloc ε₁ ε₁' : ℝ} {V V' : Data G C.toScales} {n : ℕ} {ΩD ΩD' : Set (Tor (ellT C.L C.mT))}
      (hst : W.IsStepSupport hr hG a₀v a₁v B₃ εBF cloc V ε₁ n ν.mc ν.mw ν.RW ΩD) (hst' : W'.IsStepSupport hr hG a₀v a₁v B₃ εBF cloc V' ε₁' n ν.mc ν.mw ν.RW ΩD')
      (hL : C.L = R₀.L) (Q : PairSetting hG D.toSeqDom) (hQ : Q.HasNumbers P₀ ν κ) (Q' : PairSetting hG D'.toSeqDom) (hQ' : Q'.HasNumbers P₀ ν κ)
      (OD : OldTermData D.toSeqDom n) (hNt : IsLeast {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ mm} OD.Nt) (OD' : OldTermData D'.toSeqDom n)
      (hNt' : IsLeast {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ mm} OD'.Nt) {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {Λ : Set (Tor (ellT C.L C.mT))}
      (hin : IsInner D.toSeqDom n Λ) {𝒞 : StepCouplings ρ ((hst.toStepGeometry hL Q hQ OD hNt).onRegion Λ hin) α₀ α₁ E₀}
      {𝒞' : StepCouplings ρ (hst'.toStepGeometry hL Q' hQ' OD' hNt') α₀ α₁ E₀} (X : FluctStep 𝔫 ((hst.toStepGeometry hL Q hQ OD hNt).onRegion Λ hin) 𝒞)
      (X' : FluctStep 𝔫 (hst'.toStepGeometry hL Q' hQ' OD' hNt') 𝒞') (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm a₀v a₁v B₃ εBF cloc C.k n C.eM ρ α₀ α₁ E₀),
      𝔫.F.cGam ≤ c₀ → 𝔫.γ ≤ γ₀ → P₀.ϱ ≤ ν.layer.ϱb → 2 * (27 + R₀.L) * R₀.L ^ ν.mc ≤ R₀.L ^ C.eM → Q'.Br = Q.Br → 𝒞'.g = 𝒞.g →
      (∀ j, 1 ≤ j → j ≤ n → 𝒞'.β j = 𝒞.β j) → (∀ b b', X'.cut.χ b' = X.cut.χ b) →
      -- the old terms
      ∀ (E : (j : ℕ) → (hj : j ≤ C.k) → RegularFamily N (C.pi j hj) (C.cells j hj)), (∀ j, 1 ≤ j → j ≤ n → (𝒞.T j).E = regularTermFamily D E j) →
      (∀ j, 1 ≤ j → j ≤ n → (𝒞'.T j).E = regularTermFamily D' E j) →
      BgArgs OD 𝒞.T (hst.toStepGeometry hL Q hQ OD hNt).D.U →
      ∀ {Br : ℝ} (hBr : 1 ≤ Br), Br ≤ Q.Br → ∀ {a₀ a₁ : ℝ}, X.SpaceRadii Br a₀ a₁ → mm / 2 ≤ a₀ →
      ∀ {Z : Set (Tor (ellT C.L C.mT))}, IsLocDomain D.toSeqDom (n + 1) Z → Z.Nonempty → Z ⊆ Λ → Z ⊆ D'.toSeqDom.Ω (n + 1) →
      PairArgs OD' 𝒞'.T Z (currentPair D'.toSeqDom hG Z (hst.toStepGeometry hL Q hQ OD hNt).D.U)
        (restrictSupport D'.toSeqDom (RetainedSmallField.fineSet D'.toSeqDom Z) (hst.toStepGeometry hL Q hQ OD hNt).D.U) →
      ∀ z z', X'.newE 𝒱 Br hBr Z (currentPair D'.toSeqDom hG Z (hst.toStepGeometry hL Q hQ OD hNt).D.U) z' =
        X.newE 𝒱 Br hBr Z (((hst.toStepGeometry hL Q hQ OD hNt).onRegion Λ hin).bg Z) z := by
  obtain ⟨c₀, hc₀, γ₀, hγ₀, H⟩ := step_region hG G.isClosed_mats G.isConnected_carrier (Nat.one_le_iff_ne_zero.2 (NeZero.ne N)) R₀ hR₀ P₀ hP₀ hh hPG
  refine ⟨c₀, hc₀, γ₀, hγ₀, ?_⟩
  intro C he R R' _ _ D D' r hr eM₁ R₂ heM₁ W W' ν κ mm a₀v a₁v B₃ εBF cloc ε₁ ε₁' V V' n ΩD ΩD' hst hst' hL Q hQ Q' hQ' OD hNt OD' hNt' ρ α₀ α₁ E₀ 𝔫 Λ hin 𝒞 𝒞' X X' 𝒱
    hc hγ hϱ hM hQB hg hβ hχ E hT hT' hargs Br hBr hBQ a₀ a₁ hR hmm Z hZ hZn hZΛ hZΛ' hargs' z z'
  let 𝒢 := (hst.toStepGeometry hL Q hQ OD hNt).onRegion Λ hin
  let 𝒢' := hst'.toStepGeometry hL Q' hQ' OD' hNt'
  have hj : n + 1 ≤ 𝒢.S.k := 𝒢.step.lt_k
  -- the identity as a grid map
  let τ : GridMap 𝒢.S 𝒢'.S n (RetainedSmallField.fineSet 𝒢.S Z) :=
    { σ := 1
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
      map_spec := fun h => Bool.noConfusion h }
  have hsame : ∀ {j : ℕ}, j ≤ n + 1 → ∀ {Y Y' : Set 𝒢.Tr}, IsCubeUnion 𝒢.S (gridSide 𝒢.S (𝒢.S.L ^ 𝒢.S.mM) j) Y →
      IsCubeUnion 𝒢.S (gridSide 𝒢.S (𝒢.S.L ^ 𝒢.S.mM) j) Y' → (fun x => x) '' RetainedSmallField.fineSet 𝒢.S Y =
        RetainedSmallField.fineSet 𝒢.S Y' → Y' = Y := fun {j} hjn Y Y' hY hY' h => by
    have hmn : 𝒢.S.mM + j ≤ 𝒢.S.mT + 𝒢.S.k := by have := 𝒢.S.mM_le; omega
    rw [Set.image_id'] at h
    exact (cubeUnion_sub hmn hY' hY h.ge).antisymm (cubeUnion_sub hmn hY hY' h.subset)
  have hpair : ∀ {Y : Set 𝒢.Tr} (q₁ : RetainedSmallField.PairOn (N := N) 𝒢.S Y) (q₂ : RetainedSmallField.PairOn (N := N) 𝒢'.S Y), PairCorr 𝒢 𝒢' τ q₁ q₂ → q₂ = q₁ :=
    fun q₁ q₂ h => Prod.ext (funext fun b => (h b.val.1 b.val.2 b.2 b.2).1) (funext fun b => (h b.val.1 b.val.2 b.2 b.2).2)
  have hTC : TermsCorr 𝒢 𝒢' 𝒞 𝒞' τ Z := by
    intro j h1 h2 Y _ hY Y' hY' hon x _ _ q₁ _ q₂ hqq _
    obtain rfl : Y' = Y := hsame (by omega) hY.isCubeUnion hY'.isCubeUnion hon
    obtain rfl := hpair q₁ q₂ hqq
    rw [hT j h1 h2, hT' j h1 h2]
    rfl
  have hrep := (𝒱.clauses 𝒢).2.2.2.2.2.1 (n + 1) (by omega) le_rfl Z hZ (hZΛ.trans X.inner.sub) Br hBr a₀ a₁ hmm hR.pos₁
  -- the arguments of the old terms of the second step
  have hcar : ArgsCarried 𝒞' τ Z (𝒢.bg Z) (restrictSupport 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) 𝒢.D.U) := fun q₁ U₁ hq hU => by
    obtain rfl := hpair _ q₁ hq
    obtain rfl : U₁ = restrictSupport D'.toSeqDom (RetainedSmallField.fineSet D'.toSeqDom Z) (hst.toStepGeometry hL Q hQ OD hNt).D.U :=
      funext fun b => hU b.val.1 b.val.2 b.2 b.2
    exact hargs'
  exact (H X X' 𝒱 hc hγ hϱ hM hQB hg hβ hχ hBr hBQ hR Z hZ hZn hZΛ τ rfl Z hZ hZΛ' (Set.image_id' _) hTC _ _ _ hrep (hargs.pair subset_rfl)
    (currentPair D'.toSeqDom hG Z (hst.toStepGeometry hL Q hQ OD hNt).D.U) (fun _ _ _ _ => ⟨rfl, rfl⟩) hcar).2.2 z z'

end WilsonLoop

end CoreLean

end
