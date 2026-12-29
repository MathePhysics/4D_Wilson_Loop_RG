module

public import CoreLean.WilsonLoop.Core.LevelBlochAnalytic
public import CoreLean.WilsonLoop.Core.LevelLandauExpansion

/-!
# The operators of the Landau gauge of the levels are covariant under the translations

Supplement `S-sec:symbols`, "Cosets": "every operator above is a translation-covariant function of
the background".  For the operators `G'`, `R`, `Δ_𝖺` and `Δ'_π` formed from covariant families this
is a closure property.  The operator `G⁻¹ = 𝐇 - Δ'_π + D R Dᵀ + QᵀQ` of a level is read at the
current `J(U)` of the configuration, where the defect of the Hessian is `𝐇 D` at the configurations
with values in `G` (`ZeroCouplingSetting.hessianDefect_levelUnitCurrent`); so it is covariant at
these (`IsGaugeTranslationCovariant`), which is enough for the families along the background.

## Main statements

* `IsTranslationCovariant.smul`, `.landauProjection`, `.landauGaugeParameter`, `.landauOperator`,
  `.hessianDifferenceOperator`, `.landauOperator_sub_hessianDifferenceOperator`,
  `.constrainedMinimiser`: the closure properties.
* `IsTranslationCovariant.isGaugeTranslationCovariant_of_eq`,
  `IsGaugeTranslationCovariant.exists_isTranslationCovariant`: the families which are covariant at
  the configurations with values in `G` are those which agree there with covariant families;
  `IsGaugeTranslationCovariant.isCovariantNear_configFamily`: the families along a map into these.
* `isTranslationCovariant_levelGaugeAverage`, `isTranslationCovariant_seqComp_levelGaugeAverage`:
  the averages `Q'` of the `0`-forms of the levels.
* `ZeroCouplingSetting.isGaugeTranslationCovariant_levelLandauPrecision`,
  `…_levelLandauMinimiser`, `…_levelAnalyticTerm`: **the operator `G⁻¹`, the minimiser `H` and the
  analytic term `(Q G Qᵀ)⁻¹ - 1` of a level are covariant.**
* `ZeroCouplingSetting.isTranslationCovariant_cosetLevelGaugeParameter`: the gauge parameter of the
  cosets.

## References

* Supplement `S-sec:symbols` ("Cosets"), `S-eq:pbg-propagators`, `S-eq:top-expansion`.
* Core `def:operators`, `def:landau-operators`, `lem:average`(iv).
-/

@[expose] public section

open LinearMap Representation Filter Topology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup _root_.CoreLean.StraightExtension MultiscaleAverages
open SequenceOperators (aseq)
open scoped LieSpace

/-! ### Closure properties -/

section Closure

variable {N n : ℕ} {H : Type*} [AddCommGroup H] {φ : H →+ Site n}

theorem IsTranslationCovariant.smul {W W' : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup W']
    [Module ℝ W'] {ρ : Representation ℝ (Multiplicative H) W}
    {σ : Representation ℝ (Multiplicative H) W'} {A : Config N n → W →ₗ[ℝ] W'}
    (hA : IsTranslationCovariant φ ρ σ A) (r : ℝ) :
    IsTranslationCovariant φ ρ σ fun U ↦ r • A U :=
  ⟨fun g U ↦ by rw [hA.apply_translate, map_smul]⟩

variable {X Y Z Z' : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup Z'] [InnerProductSpace ℝ Z'] [FiniteDimensional ℝ Z']
  {ρ : Representation ℝ (Multiplicative H) X} {σ : Representation ℝ (Multiplicative H) Y}
  {τ : Representation ℝ (Multiplicative H) Z} {τ' : Representation ℝ (Multiplicative H) Z'}
  {h : Config N n → Module.End ℝ X} {D : Config N n → Y →ₗ[ℝ] X} {Q : Config N n → X →ₗ[ℝ] Z}
  {P : Config N n → Y →ₗ[ℝ] Z'}

/-- `Δ'_𝖺 = DᵀD + 𝖺 PᵀP` of covariant families is covariant (`constraintLaplacian`). -/
theorem IsTranslationCovariant.constraintLaplacian (hD : IsTranslationCovariant φ σ ρ D)
    (hP : IsTranslationCovariant φ σ τ' P) (hρ : ρ.IsUnitary) (hσ : σ.IsUnitary)
    (hτ' : τ'.IsUnitary) (a : ℝ) :
    IsTranslationCovariant φ σ σ fun U ↦ constraintLaplacian (D U) (P U) a :=
  ((hD.adjoint hσ hρ).comp hD).add (((hP.adjoint hσ hτ').comp hP).smul a)

/-- The projection `R` of the Landau gauge of covariant families is covariant
(`landauProjection`). -/
theorem IsTranslationCovariant.landauProjection (hD : IsTranslationCovariant φ σ ρ D)
    (hP : IsTranslationCovariant φ σ τ' P) (hρ : ρ.IsUnitary) (hσ : σ.IsUnitary)
    (hτ' : τ'.IsUnitary) (a : ℝ) :
    IsTranslationCovariant φ σ σ fun U ↦ landauProjection (D U) (P U) a :=
  have hG := hD.constraintLaplacian hP hρ hσ hτ' a
  (IsTranslationCovariant.one φ _).sub (hG.ringInverse.comp ((hP.adjoint hσ hτ').comp
    ((hG.averageInverseSq hP hσ hτ').ringInverse.comp (hP.comp hG.ringInverse))))

/-- The gauge parameter `λ = G' R Dᵀ` of the Landau gauge of covariant families is covariant
(`landauGaugeParameter`). -/
theorem IsTranslationCovariant.landauGaugeParameter (hD : IsTranslationCovariant φ σ ρ D)
    (hP : IsTranslationCovariant φ σ τ' P) (hρ : ρ.IsUnitary) (hσ : σ.IsUnitary)
    (hτ' : τ'.IsUnitary) (a : ℝ) :
    IsTranslationCovariant φ ρ σ fun U ↦ landauGaugeParameter (D U) (P U) a :=
  (hD.constraintLaplacian hP hρ hσ hτ' a).ringInverse.comp
    ((hD.landauProjection hP hρ hσ hτ' a).comp (hD.adjoint hσ hρ))

/-- The operator `Δ_𝖺 = h + D R Dᵀ + b QᵀQ` of covariant families is covariant
(`landauOperator`). -/
theorem IsTranslationCovariant.landauOperator (hh : IsTranslationCovariant φ ρ ρ h)
    (hD : IsTranslationCovariant φ σ ρ D) (hQ : IsTranslationCovariant φ ρ τ Q)
    (hP : IsTranslationCovariant φ σ τ' P) (hρ : ρ.IsUnitary) (hσ : σ.IsUnitary)
    (hτ : τ.IsUnitary) (hτ' : τ'.IsUnitary) (a b : ℝ) :
    IsTranslationCovariant φ ρ ρ fun U ↦ landauOperator (h U) (D U) (Q U) (P U) a b :=
  (hh.add (hD.comp ((hD.landauProjection hP hρ hσ hτ' a).comp (hD.adjoint hσ hρ)))).add
    (((hQ.adjoint hρ hτ).comp hQ).smul b)

/-- The operator of the Hessian difference of covariant families is covariant
(`hessianDifferenceOperator`). -/
theorem IsTranslationCovariant.hessianDifferenceOperator {l : Config N n → X →ₗ[ℝ] Y}
    {M : Config N n → Y →ₗ[ℝ] X} (hD : IsTranslationCovariant φ σ ρ D)
    (hl : IsTranslationCovariant φ ρ σ l) (hM : IsTranslationCovariant φ σ ρ M)
    (hρ : ρ.IsUnitary) (hσ : σ.IsUnitary) :
    IsTranslationCovariant φ ρ ρ fun U ↦ hessianDifferenceOperator (D U) (l U) (M U) :=
  have hla := hl.adjoint hρ hσ
  have hMa := hM.adjoint hσ hρ
  ((hM.comp hl).add (hla.comp hMa)).sub
    ((hla.comp ((((hD.adjoint hσ hρ).comp hM).add (hMa.comp hD)).comp hl)).smul (2 : ℝ)⁻¹)

/-- The operator `h - Δ'_π + D R Dᵀ + b QᵀQ` of covariant families, with the defect `h D` of the
Hessian, is covariant (Core `def:landau-operators`(ii)). -/
theorem IsTranslationCovariant.landauOperator_sub_hessianDifferenceOperator
    (hh : IsTranslationCovariant φ ρ ρ h) (hD : IsTranslationCovariant φ σ ρ D)
    (hQ : IsTranslationCovariant φ ρ τ Q) (hP : IsTranslationCovariant φ σ τ' P)
    (hρ : ρ.IsUnitary) (hσ : σ.IsUnitary) (hτ : τ.IsUnitary) (hτ' : τ'.IsUnitary) (a b : ℝ) :
    IsTranslationCovariant φ ρ ρ fun U ↦ WilsonLoop.landauOperator
      (h U - WilsonLoop.hessianDifferenceOperator (D U)
        (WilsonLoop.landauGaugeParameter (D U) (P U) a) (h U ∘ₗ D U))
      (D U) (Q U) (P U) a b :=
  (hh.sub (hD.hessianDifferenceOperator (hD.landauGaugeParameter hP hρ hσ hτ' a) (hh.comp hD) hρ
    hσ)).landauOperator hD hQ hP hρ hσ hτ hτ' a b

/-- The constrained minimiser `T⁻¹Qᵀ(QT⁻¹Qᵀ)⁻¹` of covariant families is covariant
(`LinearMap.constrainedMinimiser`). -/
theorem IsTranslationCovariant.constrainedMinimiser (hh : IsTranslationCovariant φ ρ ρ h)
    (hQ : IsTranslationCovariant φ ρ τ Q) (hρ : ρ.IsUnitary) (hτ : τ.IsUnitary) :
    IsTranslationCovariant φ τ ρ fun U ↦ (h U).constrainedMinimiser (Q U) :=
  hh.ringInverse.comp ((hQ.adjoint hρ hτ).comp (hh.averageCovariance hQ hρ hτ).ringInverse)

end Closure

section Gauge

variable {N n : ℕ} {G : GaugeGroup N} {H : Type*} [AddCommGroup H] {φ : H →+ Site n}

/-- The translates of a configuration with values in `G` are the ones with values in `G`. -/
theorem isGField_translate_iff {U : Config N n} (t : Site n) :
    LatticeKappa.IsGField G (translate U t) ↔ LatticeKappa.IsGField G U :=
  ⟨fun h μ x ↦ by simpa [StraightExtension.translate] using h μ (x + t), fun h μ _ ↦ h μ _⟩

/-- **A family which agrees with a covariant one at the gauge fields is covariant at these.** -/
theorem IsTranslationCovariant.isGaugeTranslationCovariant_of_eq {W W' : Type*} [AddCommGroup W]
    [Module ℝ W] [AddCommGroup W'] [Module ℝ W'] {ρ : Representation ℝ (Multiplicative H) W}
    {σ : Representation ℝ (Multiplicative H) W'} {A B : Config N n → W →ₗ[ℝ] W'}
    (hB : IsTranslationCovariant φ ρ σ B) (h : ∀ U, LatticeKappa.IsGField G U → A U = B U) :
    IsGaugeTranslationCovariant G φ ρ σ A :=
  ⟨fun g U hU ↦ by rw [h U hU, h _ ((isGField_translate_iff _).2 hU), hB.apply_translate]⟩

/-- **A family covariant at the gauge fields agrees there with a covariant family**, the same family
continued by `0`: the closure properties of the covariant families hold for it. -/
theorem IsGaugeTranslationCovariant.exists_isTranslationCovariant {W W' : Type*} [AddCommGroup W]
    [Module ℝ W] [AddCommGroup W'] [Module ℝ W'] {ρ : Representation ℝ (Multiplicative H) W}
    {σ : Representation ℝ (Multiplicative H) W'} {A : Config N n → W →ₗ[ℝ] W'}
    (hA : IsGaugeTranslationCovariant G φ ρ σ A) :
    ∃ B, IsTranslationCovariant φ ρ σ B ∧ ∀ U, LatticeKappa.IsGField G U → A U = B U := by
  classical
  refine ⟨fun U ↦ if LatticeKappa.IsGField G U then A U else 0, ⟨fun g U ↦ ?_⟩,
    fun U hU ↦ (ite_eq_left hU).symm⟩
  simp only [isGField_translate_iff]
  split_ifs with hU
  · exact hA.apply_translate g hU
  · exact (map_zero _).symm

/-- **The family of a map covariant at the gauge fields along a covariant map into these is
covariant** (`IsTranslationCovariant.isCovariantNear_configFamily`). -/
theorem IsGaugeTranslationCovariant.isCovariantNear_configFamily {E V W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {τ : Representation ℝ (Multiplicative H) E} {ρ : Representation ℝ (Multiplicative H) V}
    {σ : Representation ℝ (Multiplicative H) W} {A : Config N n → V →ₗ[ℝ] W}
    (hA : IsGaugeTranslationCovariant G φ ρ σ A) {c : E → Config N n} {x₀ : E}
    (hG : ∀ᶠ x in 𝓝 x₀, LatticeKappa.IsGField G (c x))
    (hc : ∀ g, ∀ᶠ x in 𝓝 x₀, c (τ g x) = translate (c x) (-φ g.toAdd)) :
    τ.IsCovariantNear ρ σ (configFamily c A) x₀ :=
  fun g ↦ ((hc g).and hG).mono fun x hx ↦ by
    rw [coe_configFamily, coe_configFamily, hx.1]
    exact hA.apply_translate g hx.2

end Gauge

/-! ### The averages of the `0`-forms of the levels -/

section Averages

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {h m k : ℕ}
  {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ} {K : Type*} [AddCommGroup K]

/-- **The coarse gauge average `P̃_j` is covariant under the translations of the levels**
(Supplement `S-sec:symbols`, "Cosets"; `MultiscaleAverages.QpStep_translate`), as the step `Q̃_j`
(`isTranslationCovariant_levelStep`). -/
theorem isTranslationCovariant_levelGaugeAverage {j : ℕ} (hj : j < k)
    (θ : ∀ i, K →+ Site (nn h m k i)) (hθ : ∀ i ≤ j, ∀ a, up h m k i (θ (i + 1) a) = θ i a) :
    IsTranslationCovariant (θ 0) (siteTranslationRep (θ j) hG) (siteTranslationRep (θ (j + 1)) hG)
      fun U ↦ levelGaugeAverage hG h m k inN log U j := by
  refine ⟨fun g U ↦ eq_linHom_apply_iff.2 ?_⟩
  have hM := Mpow_translate h m k inN log hj.le (fun i ↦ θ i (-g.toAdd))
    (fun i hi ↦ hθ i hi.le _) U j le_rfl
  simp only [map_neg] at hM
  rw [levelGaugeAverage, levelGaugeAverage, hM]
  refine compressL2_comp_translationL2 (instX := siteAddAction (θ j))
    (instY := siteAddAction (θ (j + 1))) g fun l ↦ ?_
  have e := QpStep_translate h m k hj (θ (j + 1) (-g.toAdd)) (Mpow h m k inN log U j) l
  rw [hθ j le_rfl] at e
  simp only [map_neg, sub_neg_eq_add] at e
  change (((2 * h + 1 : ℕ) : ℂ) ^ 2 • SequenceOperators.QpStep h m k j
    (translate (Mpow h m k inN log U j) (-θ j g.toAdd)) fun x ↦ l (θ j g.toAdd + x)) =
      fun y ↦ ((2 * h + 1 : ℕ) : ℂ) ^ 2 • SequenceOperators.QpStep h m k j
        (Mpow h m k inN log U j) l (θ (j + 1) g.toAdd + y)
  simp only [add_comm (θ j _), add_comm (θ (j + 1) _), e]
  rfl

/-- **The composite `Q'_j = P̃_{j-1} ⋯ P̃_0` of the averages is covariant under the translations of
the levels**, for `j ≤ k` (`isTranslationCovariant_seqComp_levelStep`). -/
theorem isTranslationCovariant_seqComp_levelGaugeAverage {j : ℕ} (hj : j ≤ k)
    (θ : ∀ i, K →+ Site (nn h m k i)) (hθ : ∀ i < j, ∀ a, up h m k i (θ (i + 1) a) = θ i a) :
    IsTranslationCovariant (θ 0) (siteTranslationRep (θ 0) hG) (siteTranslationRep (θ j) hG)
      fun U ↦ seqComp (levelGaugeAverage hG h m k inN log U) j := by
  induction j with
  | zero => exact IsTranslationCovariant.one _ _
  | succ j ih =>
    exact (isTranslationCovariant_levelGaugeAverage hG (by omega) θ fun i hi ↦ hθ i (by omega)).comp
      (ih (by omega) fun i hi ↦ hθ i (by omega))

end Averages

namespace ZeroCouplingSetting

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n m j : ℕ} {H : Type*} [AddCommGroup H]
  (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1)))

local notation "lie" => G.lieInput_of_compactSpace

/-- **The average `Q'_j` of the `0`-forms of the chain is covariant** under the translations of the
top lattice, for `j ≤ n + 1` (`isTranslationCovariant_seqComp_chainLevelStep`). -/
theorem isTranslationCovariant_seqComp_chainLevelGaugeAverage (hj : j ≤ n + 1) :
    IsTranslationCovariant ((P.fineTranslationHom n m).comp θ) (P.levelSiteRep n m θ 0)
      (P.levelSiteRep n m θ j) fun U ↦ seqComp (P.chainLevelGaugeAverage n m U) j :=
  (isTranslationCovariant_seqComp_levelGaugeAverage lie (P.le_chainScales_k m hj)
    (fun i ↦ (P.towerTranslationHom n m i).comp θ)
    fun i hi a ↦ P.up_towerTranslationHom (by omega) (θ a)).comp_towerConfig θ

/-- `D` in the units of the level `j` is covariant (Supplement `S-sec:symbols`, "Cosets"). -/
theorem isTranslationCovariant_levelUnitGaugeAction (j : ℕ) :
    IsTranslationCovariant ((P.fineTranslationHom n m).comp θ) (P.levelSiteRep n m θ 0)
      (P.levelBondRep n m θ 0) fun U ↦ P.levelUnitGaugeAction n m U j :=
  (P.isTranslationCovariant_chainLevelGaugeAction (m := m) θ (Nat.zero_le _)).smul _

/-- **The operator `G⁻¹ = 𝐇 - Δ'_π + D R Dᵀ + QᵀQ` of the level `j` at the configuration and its
current is covariant at the gauge fields** (Supplement `S-sec:symbols`, "Cosets"), for
`j ≤ n + 1`. -/
theorem isGaugeTranslationCovariant_levelLandauPrecision [ConnectedSpace G.carrier]
    (hj : j ≤ n + 1) :
    IsGaugeTranslationCovariant G ((P.fineTranslationHom n m).comp θ) (P.levelBondRep n m θ 0)
      (P.levelBondRep n m θ 0) fun U ↦ P.levelLandauPrecision n m U j :=
  have hs {i : ℕ} : (P.levelSiteRep n m θ i).IsUnitary := isUnitary_siteTranslationRep
  have hb {i : ℕ} : (P.levelBondRep n m θ i).IsUnitary := isUnitary_bondTranslationRep
  have hH := ((isTranslationCovariant_levelHessian lie
    ((P.towerTranslationHom n m 0).comp θ)).comp_towerConfig θ).smul (((L : ℝ) ^ j) ^ 2)
  have hD := P.isTranslationCovariant_levelUnitGaugeAction (m := m) θ j
  IsTranslationCovariant.isGaugeTranslationCovariant_of_eq
    (A := fun U ↦ P.levelLandauPrecision n m U j)
      (hH.landauOperator_sub_hessianDifferenceOperator hD
      (P.isTranslationCovariant_seqComp_chainLevelStep θ hj)
      (P.isTranslationCovariant_seqComp_chainLevelGaugeAverage θ hj) hb hs hb hs (aseq 1 L j) 1)
    fun U hU ↦ (levelLandauPrecision_eq_landauOperator (U := U) hU j).trans (by with_reducible rfl)

/-- **The minimiser `H` of the level `j` is covariant at the gauge fields** (Supplement
`S-sec:symbols`, "Cosets"), for `j ≤ n + 1`. -/
theorem isGaugeTranslationCovariant_levelLandauMinimiser [ConnectedSpace G.carrier]
    (hj : j ≤ n + 1) :
    IsGaugeTranslationCovariant G ((P.fineTranslationHom n m).comp θ) (P.levelBondRep n m θ j)
      (P.levelBondRep n m θ 0) fun U ↦ P.levelLandauMinimiser n m U j := by
  obtain ⟨T, hT, h⟩ :=
    (P.isGaugeTranslationCovariant_levelLandauPrecision (m := m) θ hj).exists_isTranslationCovariant
  exact IsTranslationCovariant.isGaugeTranslationCovariant_of_eq
    (hT.constrainedMinimiser (P.isTranslationCovariant_seqComp_chainLevelStep θ hj)
      isUnitary_bondTranslationRep isUnitary_bondTranslationRep)
    fun (U : Config N (P.chainScales n m).size) hU ↦ by rw [levelLandauMinimiser, h U hU]

/-- **The gauge parameter `φ` of the cosets is covariant** (Supplement `S-sec:symbols`,
"Cosets"). -/
theorem isTranslationCovariant_cosetLevelGaugeParameter [Fintype H] (ψ₀ : AddChar H ℂ) (j : ℕ) :
    IsTranslationCovariant ((P.fineTranslationHom n m).comp θ) (P.levelBondRep n m θ 0)
      (P.levelSiteRep n m θ 0) fun U ↦ P.cosetLevelGaugeParameter n m θ ψ₀ U j :=
  ((((isTranslationCovariant_cosetGhostOperator lie ((P.towerTranslationHom n m 0).comp θ)
    ψ₀).comp_towerConfig θ).ringInverse).comp
      ((P.isTranslationCovariant_chainLevelGaugeAction (m := m) θ (Nat.zero_le _)).adjoint
        isUnitary_siteTranslationRep isUnitary_bondTranslationRep)).smul _

/-- **The analytic term `(Q G Qᵀ)⁻¹ - 1` of the level `j` is covariant at the gauge fields**
(Supplement `S-sec:symbols`, "Cosets"), for `j ≤ n + 1`. -/
theorem isGaugeTranslationCovariant_levelAnalyticTerm [ConnectedSpace G.carrier]
    (hj : j ≤ n + 1) :
    IsGaugeTranslationCovariant G ((P.fineTranslationHom n m).comp θ) (P.levelBondRep n m θ j)
      (P.levelBondRep n m θ j) fun U ↦ P.levelAnalyticTerm n m U j := by
  obtain ⟨T, hT, h⟩ :=
    (P.isGaugeTranslationCovariant_levelLandauPrecision (m := m) θ hj).exists_isTranslationCovariant
  exact IsTranslationCovariant.isGaugeTranslationCovariant_of_eq
    ((hT.averageCovariance (P.isTranslationCovariant_seqComp_chainLevelStep θ hj)
      isUnitary_bondTranslationRep isUnitary_bondTranslationRep).ringInverse.sub (.one _ _))
    fun (U : Config N (P.chainScales n m).size) hU ↦ by rw [levelAnalyticTerm, h U hU]; rfl

end ZeroCouplingSetting

end CoreLean.WilsonLoop
