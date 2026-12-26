module

public import CoreLean.WilsonLoop.Core.LevelConfigAgreement
public import CoreLean.WilsonLoop.Core.LevelFineReading
public import CoreLean.WilsonLoop.Core.StepFormTermsAnalytic
public import CoreLean.WilsonLoop.Core.UnitSecondOrder

/-!
# The second-order part `h C̃^{(2)}` of the average of a step at the averaged configuration

The second term of the form of the unit lattice (Core `eq:unit-form`) reads the second-order part
`h(V̄) C̃^{(2)}(V̄)` of the average of the step at the configuration `V̄ = M^j(V)` of the level `j`.
Here the configuration `V = e^{iz}` is free on the fine lattice, and the two `1`-forms of the level
are read from `1`-forms of the fine lattice at the initial sites of the bonds of the level
(`levelFineReading`).  The bilinear maps which result are one local function on all the tori of the
chain, so that their pairings with a field are a Bloch vertex family in the pair `(z, w)`.

## Main definitions

* `ZeroCouplingSetting.levelUnitSecondOrderAt`: `h C̃^{(2)}` at `M^j(V)`, on the `𝔤`-valued
  `1`-forms of the level.
* `ZeroCouplingSetting.levelUnitSecondOrderReading`: the same with the two forms read from forms on
  the fine lattice.
* `ZeroCouplingSetting.levelUnitSecondOrderFamily`: its pairing with a field, as a family in the
  pair `(z, w)`.

## Main statements

* `unitSecondOrderL2_apply_eq_of_agree`: the locality of `h C̃^{(2)}` on the `𝔤`-valued forms.
* `ZeroCouplingSetting.isLevelLocalBilinear_levelUnitSecondOrderReading`: the locality on the chain.
* `ZeroCouplingSetting.exists_isBlochFibreFamilyAlong_levelUnitSecondOrderFamily`: the vertices.

## References

Core `def:unit-average`(i), (ii), `lem:unit-average-bond`(i), `prop:relative-average`(viii),
`lem:average`(ii), `eq:unit-form`.  Supplement `S-sec:symbols`, `S-eq:vertex-symbols`,
`S-prop:current-terms`(c), (d).
-/

@[expose] public section

open Filter
open scoped Matrix.Norms.L2Operator LinearMap.ModuleTopology

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup GridMaps LatticePaths

/-- The box of the radius `(2h + 1)^j R` of the fine lattice is in the box which the averages of
`j` steps read for the box of the radius `R` of the level `j`. -/
theorem pow_mul_le_radL (h j R : ℕ) : (2 * h + 1) ^ j * R ≤ radL h j R := by
  induction j generalizing R with
  | zero => simp [radL]
  | succ j ih =>
    refine le_trans ?_ (ih _)
    rw [pow_succ, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)

/-- **`h C̃^{(2)}` of the `𝔤`-valued forms is one local function on all the tori** (Core
`def:unit-average`(i), (ii), `prop:relative-average`(viii)): `unitH_unitC2Bilin_apply_eq_of_agree`
for `unitSecondOrderL2`. -/
theorem unitSecondOrderL2_apply_eq_of_agree {N : ℕ} {G : GaugeGroup N}
    (hG : G.LieInput) {r : ℝ} {L m m' : ℕ} [NeZero m] [NeZero m'] [NeZero (L * m)]
    [NeZero (L * m')] (hL : Odd L) (hm : 4 < m) (hm' : 4 < m') {V : Config N (L * m)}
    {V' : Config N (L * m')} {A₁ A₂ : LieSpace.L2 hG (Fin 4 × Site (L * m))}
    {A₁' A₂' : LieSpace.L2 hG (Fin 4 × Site (L * m'))} (μ : Fin 4) {y : Site m} {y' : Site m'}
    {R : ℕ} {o : Fin 4 → ℤ} (ho : ∀ i, |o i| ≤ (R : ℤ))
    (hV : AgreeOn V V' (scaleSite L y) (scaleSite L y') (R + 3 * L))
    (h₁ : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((R + 3 * L : ℕ) : ℤ)) → ∀ ν,
      A₁'.ofLp (ν, ofs (scaleSite L y') v) = A₁.ofLp (ν, ofs (scaleSite L y) v))
    (h₂ : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((R + 3 * L : ℕ) : ℤ)) → ∀ ν,
      A₂'.ofLp (ν, ofs (scaleSite L y') v) = A₂.ofLp (ν, ofs (scaleSite L y) v)) :
    (unitSecondOrderL2 r L V' hG A₁' A₂').ofLp (μ, ofs (scaleSite L y') o) =
      (unitSecondOrderL2 r L V hG A₁ A₂).ofLp (μ, ofs (scaleSite L y) o) := by
  rw [unitSecondOrderL2_apply, unitSecondOrderL2_apply, LieSpace.ofLp_projForm1L2_apply,
    LieSpace.ofLp_projForm1L2_apply]
  refine congrArg _ (unitH_unitC2Bilin_apply_eq_of_agree hL hm hm' μ ho hV
    (fun v hv ν ↦ ?_) fun v hv ν ↦ ?_)
  · exact congrArg LieSpace.val (h₁ v hv ν)
  · exact congrArg LieSpace.val (h₂ v hv ν)

namespace ZeroCouplingSetting

open scoped TowerAction LevelAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᶜ" => G.lieCSubmodule h𝔤

section Def

variable (n m j : ℕ) (hj : j ≤ n)

/-- **The second-order part `h C̃^{(2)}` of the average of the step at the averaged configuration
`M^j(V)`** (Core `def:unit-average`(i), (ii), `eq:unit-form`), on the `𝔤`-valued `1`-forms of the
level `j`. -/
def levelUnitSecondOrderAt (V : Config N (P.levelSize n m 0)) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j)) →ₗ[ℝ]
        LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j)) :=
  unitSecondOrderL2 P.r (P.chainScales n m).L (P.levelUnitDataAt n m j hj V).config h𝔤

/-- The second-order part in the terms of the data of the level, as it enters `eq:unit-form`. -/
theorem levelUnitSecondOrderAt_apply (V : Config N (P.levelSize n m 0))
    (B B' : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j))) :
    P.levelUnitSecondOrderAt n m j hj V B B' = LieSpace.projForm1L2 h𝔤 _
      (unitH (P.levelUnitDataAt n m j hj V).r (P.chainScales n m).L
        (P.levelUnitDataAt n m j hj V).config (P.levelUnitDataAt n m j hj V).sets.coarse
          (unitC2Bilin (P.levelUnitDataAt n m j hj V).r (P.chainScales n m).L
            (P.levelUnitDataAt n m j hj V).config (LieSpace.valForm1L2 h𝔤 _ B)
              (LieSpace.valForm1L2 h𝔤 _ B'))) := by
  have h : (P.levelUnitDataAt n m j hj V).sets.coarse = Finset.univ := P.coarse_levelSets n m j hj
  rw [h]
  rfl

/-- **`h C̃^{(2)}` at `M^j(e^{iz})` of two forms read from the fine lattice** at the initial sites
of the bonds of the level (Core `eq:unit-form`). -/
def levelUnitSecondOrderReading
    (z : Fin 4 × Site (P.levelSize n m 0) → LieSpace G.lieInput_of_compactSpace) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) →ₗ[ℝ]
        LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j)) :=
  (P.levelUnitSecondOrderAt n m j hj (expField h𝔤 1 z).toConfig).compl₁₂
    (P.levelFineReading n m j hj) (P.levelFineReading n m j hj)

/-- **The pairing of `h C̃^{(2)}` with a field, as a family in a field `(z, w)` on the fine bonds**
(Core `eq:unit-form`): the operator `F` with `⟨F(z, w) A, A'⟩ = ⟨w, h C̃^{(2)}(A', A)⟩` at the
configuration `M^j(e^{iz})`, the field `w` and the two forms being read at the initial sites of the
bonds of the level. -/
def levelUnitSecondOrderFamily :
    (Fin 4 × Site (P.levelSize n m 0) →
      LieSpace G.lieInput_of_compactSpace × LieSpace G.lieInput_of_compactSpace) →
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) →L[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) :=
  levelPairingFamily (P.levelFineBond n m j hj) (P.levelUnitSecondOrderReading n m j hj)

/-- The family is the pairing on the level between the reading of the fine bonds and its adjoint. -/
theorem levelUnitSecondOrderFamily_eq
    (b : Fin 4 × Site (P.levelSize n m 0) →
      LieSpace G.lieInput_of_compactSpace × LieSpace G.lieInput_of_compactSpace) :
    P.levelUnitSecondOrderFamily n m j hj b = LinearMap.toContinuousLinearMap
      ((P.levelFineReading n m j hj).adjoint ∘ₗ
        (P.levelUnitSecondOrderAt n m j hj (expField h𝔤 1 fun x ↦ (b x).1).toConfig).pairingOperator
          (WithLp.toLp 2 fun c ↦ (b (P.levelFineBond n m j hj c)).2) ∘ₗ
            P.levelFineReading n m j hj) := by
  refine congrArg LinearMap.toContinuousLinearMap (LinearMap.ext fun A ↦
    ext_inner_right ℝ fun A' ↦ ?_)
  rw [LinearMap.inner_pairingOperator_left, LinearMap.comp_apply, LinearMap.adjoint_inner_left,
    LinearMap.comp_apply, LinearMap.inner_pairingOperator_left]
  rfl

/-- **`z ↦ h C̃^{(2)}` at `M^j(e^{iz})` is real analytic at `0`** (Core
`lem:unit-average-bond`(i)). -/
theorem analyticAt_levelUnitSecondOrderReading
    (A A' : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    AnalyticAt ℝ (fun z ↦ P.levelUnitSecondOrderReading n m j hj z A A') 0 := by
  have h := analyticAt_unitH_unitC2Bilin_levelUnitData hj
    ((analyticFamilyAt_expField h𝔤 1 0).cast (P.chainScales n m).size_eq_nn.symm)
    (by rw [expField_zero, GField.toConfig_one, Config.cast_one])
    (LieSpace.valForm1L2 h𝔤 _ (P.levelFineReading n m j hj A))
    (LieSpace.valForm1L2 h𝔤 _ (P.levelFineReading n m j hj A'))
  rw [P.coarse_levelSets n m j hj] at h
  exact ((LieSpace.projForm1L2 h𝔤 (P.levelFineSize n m j)).toContinuousLinearMap.analyticAt
    _).comp h

end Def

/-- **`h C̃^{(2)}` at the averaged configuration is one local function on all the tori** (Core
`prop:relative-average`(viii), `lem:average`(ii), Supplement `S-sec:symbols`). -/
theorem isLevelLocalBilinear_levelUnitSecondOrderReading (n j : ℕ) (hj : j ≤ n) :
    P.IsLevelLocalBilinear n 0 (fun m ↦ P.levelBondChart n m j hj)
      (fun m ↦ P.levelFineBond n m j hj) (fun m ↦ P.levelUnitSecondOrderReading n m j hj)
      (radL ((L - 1) / 2) j (L ^ (n + 1 - j) + 3 * L)) where
  agree {m m'} hm hm' z z' A₁ A₁' A₂ A₂' a a' hz h₁ h₂ d := by
    have hL := P.odd_L.pos
    have hL' : 2 * ((L - 1) / 2) + 1 = L := by
      obtain ⟨r, hr⟩ := P.odd_L
      omega
    have hR := pow_mul_le_radL ((L - 1) / 2) j (L ^ (n + 1 - j) + 3 * L)
    rw [hL'] at hR
    have hc {l : ℕ} (hl : 2 * radL ((L - 1) / 2) j (L ^ (n + 1 - j) + 3 * L) < P.levelSize n l 0) :
        4 < (P.chainScales n l).cellNum (j + 1) := by
      have h0 := P.pow_mul_cellNum_eq_levelSize n l 0 (Nat.zero_le _)
      have h1 := P.pow_mul_cellNum_eq_levelSize n l j (hj.trans n.le_succ)
      rw [P.levelSize_eq_L_mul_cellNum n l j hj] at h1
      have h2 : P.levelSize n l 0 = L ^ j * (L * (P.chainScales n l).cellNum (j + 1)) := by
        rw [← h0, show L * (P.chainScales n l).cellNum (j + 1) = _ from h1.symm, ← mul_assoc,
          ← pow_add]
        congr 2
        omega
      rw [h2] at hl
      have h3 : L ^ j * (2 * (L ^ (n + 1 - j) + 3 * L)) <
          L ^ j * (L * (P.chainScales n l).cellNum (j + 1)) := by
        refine lt_of_le_of_lt ?_ hl
        rw [mul_left_comm]
        exact Nat.mul_le_mul_left _ hR
      have h4 := lt_of_mul_lt_mul_left h3 (Nat.zero_le _)
      exact lt_of_mul_lt_mul_left (by omega : L * 4 < _) hL.le
    -- the forms read at the bonds of the level agree on the box of the level
    have hread {A : LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0))}
        {A' : LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m' 0))}
        (h : ∀ v : Fin 4 → ℤ,
          (∀ ν, |v ν| ≤ (radL ((L - 1) / 2) j (L ^ (n + 1 - j) + 3 * L) : ℤ)) → ∀ μ,
            A'.ofLp (μ, ofs (P.towerTranslationHom n m' 0 a') v) =
              A.ofLp (μ, ofs (P.towerTranslationHom n m 0 a) v))
        (v : Fin 4 → ℤ) (hv : ∀ i, |v i| ≤ ((L ^ (n + 1 - j) + 3 * L : ℕ) : ℤ)) (ν : Fin 4) :
        (P.levelFineReading n m' j hj A').ofLp (ν, ofs (P.levelFineSiteHom n m' j a') v) =
          (P.levelFineReading n m j hj A).ofLp (ν, ofs (P.levelFineSiteHom n m j a) v) := by
      change A'.ofLp (P.levelFineBond n m' j hj _) = A.ofLp (P.levelFineBond n m j hj _)
      rw [P.levelFineBond_ofs hj, P.levelFineBond_ofs hj]
      refine h _ (fun i ↦ ?_) ν
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      refine (mul_le_mul_of_nonneg_left (hv i) (Int.natCast_nonneg _)).trans ?_
      exact_mod_cast hR
    have ho (i : Fin 4) :
        |blockOffset (L ^ (n + 1 - j)) (d.2 i)| ≤ ((L ^ (n + 1 - j) : ℕ) : ℤ) := by
      have h := natAbs_blockOffset_le P.odd_L.pow (d.2 i)
      rw [Int.abs_eq_natAbs]
      omega
    have hV := P.levelUnitDataAt_config_agree (m := m) (m' := m') hj (a := a) (a' := a')
      (U := (expField h𝔤 1 z).toConfig) (U' := (expField h𝔤 1 z').toConfig)
      (R := L ^ (n + 1 - j) + 3 * L) (fun v hv μ ↦ by
        simp only [GField.toConfig_apply, expField_apply]
        rw [hz v hv μ]
        rfl)
    have (l : ℕ) : NeZero (L * (P.chainScales n l).cellNum (j + 1)) :=
      inferInstanceAs (NeZero ((P.chainScales n l).L * (P.chainScales n l).cellNum (j + 1)))
    rw [P.levelBondChart_equiv_apply n m j hj a d, P.levelBondChart_equiv_apply n m' j hj a' d]
    exact unitSecondOrderL2_apply_eq_of_agree h𝔤 P.odd_L (hc hm) (hc hm') d.1 ho hV
      (hread h₁) (hread h₂)
  exists_offset := P.exists_levelFineBond_offset n j hj _

/-- **The vertices of `h C̃^{(2)}` at the averaged configuration paired with a field** (Core
`eq:unit-form`, Supplement `S-sec:symbols`, `S-eq:vertex-symbols`): in a field `b` on the fine bonds
from which the pair `(z, w)` is read bond by bond by a linear map `φ`, the operators of
`levelUnitSecondOrderFamily` are a Bloch vertex family. -/
theorem exists_isBlochFibreFamilyAlong_levelUnitSecondOrderFamily (n j : ℕ) (hj : j ≤ n)
    {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup E'] [Module ℂ E'] [FiniteDimensional ℂ E'] (eE : RealForm E E')
    (φ : E →L[ℝ] LieSpace G.lieInput_of_compactSpace × LieSpace G.lieInput_of_compactSpace) :
    ∃ s : BlochVertexSymbols (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0)))) E'
        (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0)))) 𝔤ᶜ
        (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0)))) 𝔤ᶜ,
      IsBlochFibreFamilyAlong atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ RealForm.piLp (fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ LieSpace.realForm h𝔤) 2)
        (fun m ↦ RealForm.piLp (fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ LieSpace.realForm h𝔤) 2)
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ eE)
        (fun m ↦ Representation.translation ℝ E (Site ((P.chainScales n m).cellNum (n + 1)))
          (Fin 4 × Site (P.levelSize n m 0)))
        (fun m ↦ P.levelBondRep n m (.id _) 0) (fun m ↦ P.levelBondRep n m (.id _) 0)
        (fun m _ b ↦ P.levelUnitSecondOrderFamily n m j hj (φ ∘ b)) s :=
  (P.isLevelLocalBilinear_levelUnitSecondOrderReading n j hj).exists_isBlochFibreFamilyAlong
    (Nat.zero_le _) (fun m ↦ P.analyticAt_levelUnitSecondOrderReading n m j hj) eE φ

end ZeroCouplingSetting

end CoreLean.WilsonLoop
