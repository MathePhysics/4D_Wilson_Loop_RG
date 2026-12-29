module

public import CoreLean.WilsonLoop.Core.BoundedFieldCoefficients
public import CoreLean.WilsonLoop.Core.LevelAverageJet
public import CoreLean.WilsonLoop.Core.LevelSlotBilinear

/-!
# The bilinear maps of one step at a background, paired with a field

The second-order part of one step of the averages at a configuration `V` of the level `i` is a
bilinear map of two bond fields: its value at the bond `(μ, y)` of the level `i + 1` is a bilinear
function of the values of the fields at the bonds `(ν_s, L y + w_s)` of a finite stencil, and this
function depends on `V` at the bonds of the same stencil only (Core `prop:relative-average`(viii)).
Paired with a field `u(x, y)` with a bounded mixed jet (`IsBoundedFieldJet`), along a background
`V = e^{iz(x)}`, it has a one-loop mixed jet of the degree `0`, with a constant which depends on the
coefficients only (Supplement `S-prop:current-terms`(d)).  The dependence on `z` is moved to the
field: the components of the coefficients in an orthonormal basis act pointwise on `u`
(`IsBoundedFieldJet.isOneLoopMixedJet_pointwiseL`).

## Main definitions

* `ZeroCouplingSetting.levelSlotBilinearAt`: the bilinear map, with coefficients which depend on
  the bond.

## Main statements

* `ZeroCouplingSetting.pairingOperator_levelSlotBilinearAt`: the form by the readings.
* `ZeroCouplingSetting.isOneLoopMixedJet_pairingOperator_levelSlotBilinearAt`: the bounds.
* `contDiffAt_slotPairing`: the regularity of the pairing in the coefficients.
* `ZeroCouplingSetting.exists_isCellReindex_levelSlot`: the bonds of a reading in the charts.

## References

* Core `prop:relative-average`(viii), `def:landau-operators`(iii).  Supplement
  `S-prop:current-terms`(d), `S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter Representation AddAction
open scoped RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

attribute [local instance] AddAction.prodSnd

/-! ### The regularity of the coefficients -/

section Slots

variable {E J X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq J] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The bilinear map `(W, Y) ↦ ⟨v, W⟩ ⟨f, Y⟩ e`, linear in `v`. -/
private def pairingUnit (e f : E) : E →ₗ[ℝ] E →L[ℝ] E →L[ℝ] E where
  toFun v := (innerSL ℝ v).smulRight ((innerSL ℝ f).smulRight e)
  map_add' _ _ := by ext; simp [add_smul]
  map_smul' _ _ := by ext; simp [mul_smul]

/-- The pairing in an orthonormal basis. -/
private theorem slotPairing_eq_sum (γ : (J → E) →ₗ[ℝ] (J → E) →ₗ[ℝ] E) (s s' : J) :
    slotPairing γ s s' = ∑ p, ∑ q, pairingUnit (stdOrthonormalBasis ℝ E p)
      (stdOrthonormalBasis ℝ E q) (γ (Pi.single s (stdOrthonormalBasis ℝ E p))
        (Pi.single s' (stdOrthonormalBasis ℝ E q))) := by
  set b := stdOrthonormalBasis ℝ E
  refine ContinuousLinearMap.ext fun W ↦ ContinuousLinearMap.ext fun Y ↦
    ext_inner_right ℝ fun X ↦ ?_
  have h (t : J) (X : E) : (Pi.single t X : J → E) = ∑ p, ⟪b p, X⟫ • Pi.single t (b p) := by
    refine (congrArg (LinearMap.single ℝ (fun _ ↦ E) t) (b.sum_repr X).symm).trans ?_
    simp only [map_sum, map_smul, b.repr_apply_apply]
    rfl
  rw [inner_slotPairing, h s X, h s' Y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, inner_sum,
    _root_.sum_apply, sum_inner, inner_smul_right, pairingUnit, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousLinearMap.smulRight_apply, _root_.smul_apply, innerSL_apply_apply, inner_smul_left,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [conj_trivial, real_inner_comm W]
  ring

/-- **The pairing is as regular as the values of the coefficients.** -/
theorem contDiffAt_slotPairing {n : WithTop ℕ∞} {x : X}
    {γ : X → (J → E) →ₗ[ℝ] (J → E) →ₗ[ℝ] E}
    (hγ : ∀ A A', ContDiffAt ℝ n (fun x ↦ γ x A A') x) (s s' : J) :
    ContDiffAt ℝ n (fun x ↦ slotPairing (γ x) s s') x := by
  simp only [slotPairing_eq_sum]
  exact ContDiffAt.sum fun p _ ↦ ContDiffAt.sum fun q _ ↦
    (LinearMap.toContinuousLinearMap (pairingUnit (stdOrthonormalBasis ℝ E p)
      (stdOrthonormalBasis ℝ E q))).contDiff.contDiffAt.comp x (hγ _ _)

end Slots

namespace ZeroCouplingSetting

open GaugeGroup LatticePaths MultiscaleAverages
open scoped TowerAction LinearMap.ModuleTopology

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤

variable {J : Type*} (ν : J → Fin 4) (w : J → Fin 4 → ℤ)

/-- **The bilinear map of one step with coefficients which depend on the bond** (Core
`prop:relative-average`(viii), `def:landau-operators`(iii)): its value at the bond `b = (μ, y)` of
the level `i + 1` is `γ_b` of the values of the two fields at the bonds `(ν_s, L y + w_s)`. -/
def levelSlotBilinearAt (n m i : ℕ) (γ : Fin 4 × Site (P.levelSize n m (i + 1)) →
      (J → LieSpace G.lieInput_of_compactSpace) →ₗ[ℝ]
        (J → LieSpace G.lieInput_of_compactSpace) →ₗ[ℝ] LieSpace G.lieInput_of_compactSpace) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m i)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m i)) →ₗ[ℝ]
        LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m (i + 1))) :=
  LinearMap.mk₂ ℝ (fun A A' ↦ WithLp.toLp 2 fun b ↦
      γ b (fun s ↦ (P.levelSlotReading n m i (ν s) (w s) A).ofLp b)
        fun s ↦ (P.levelSlotReading n m i (ν s) (w s) A').ofLp b)
    (fun _ _ _ ↦ PiLp.ext fun b ↦ congr($((γ b).map_add _ _) _))
    (fun r _ _ ↦ PiLp.ext fun b ↦ congr($((γ b).map_smul r _) _))
    (fun _ _ _ ↦ PiLp.ext fun b ↦ (γ b _).map_add _ _)
    fun r _ _ ↦ PiLp.ext fun b ↦ (γ b _).map_smul r _

@[simp]
theorem levelSlotBilinearAt_apply (n m i : ℕ) (γ : Fin 4 × Site (P.levelSize n m (i + 1)) →
      (J → LieSpace G.lieInput_of_compactSpace) →ₗ[ℝ]
        (J → LieSpace G.lieInput_of_compactSpace) →ₗ[ℝ] LieSpace G.lieInput_of_compactSpace)
    (A A' : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m i)))
    (b : Fin 4 × Site (P.levelSize n m (i + 1))) :
    (P.levelSlotBilinearAt ν w n m i γ A A').ofLp b =
      γ b (fun s ↦ (P.levelSlotReading n m i (ν s) (w s) A).ofLp b)
        fun s ↦ (P.levelSlotReading n m i (ν s) (w s) A').ofLp b :=
  rfl

variable [Fintype J] [DecidableEq J]

/-- **The form of the pairing with a field `c`** (Core `def:landau-operators`(iii)): the sum over
the pairs of the stencil of the composites of the readings with a pointwise map. -/
theorem pairingOperator_levelSlotBilinearAt (n m i : ℕ)
    (γ : Fin 4 × Site (P.levelSize n m (i + 1)) →
      (J → LieSpace G.lieInput_of_compactSpace) →ₗ[ℝ]
        (J → LieSpace G.lieInput_of_compactSpace) →ₗ[ℝ] LieSpace G.lieInput_of_compactSpace)
    (c : Fin 4 × Site (P.levelSize n m (i + 1)) → LieSpace G.lieInput_of_compactSpace) :
    LinearMap.toContinuousLinearMap
        ((P.levelSlotBilinearAt ν w n m i γ).pairingOperator (WithLp.toLp 2 c)) =
      ∑ x : J × J, ContinuousLinearMap.adjoint
          (LinearMap.toContinuousLinearMap (P.levelSlotReading n m i (ν x.1) (w x.1))) ∘L
        (PiLp.pointwiseL (fun b ↦ slotPairing (γ b) x.1 x.2) c ∘L
          LinearMap.toContinuousLinearMap (P.levelSlotReading n m i (ν x.2) (w x.2))) := by
  refine ContinuousLinearMap.ext fun A' ↦ ext_inner_right ℝ fun A ↦ ?_
  rw [LinearMap.coe_toContinuousLinearMap', LinearMap.inner_pairingOperator_left,
    _root_.sum_apply, sum_inner]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    PiLp.inner_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [levelSlotBilinearAt_apply, ← sum_inner_slotPairing, Fintype.sum_prod_type]
  rfl

omit [Fintype J] [DecidableEq J] in
/-- **The bonds which a reading reads, in the charts of the cells** (Supplement `S-sec:symbols`,
"Cosets"): the data do not depend on the torus, and the displacements are bounded by that of the
reading. -/
theorem exists_isCellReindex_levelSlot {n i R : ℕ} (hi : i ≤ n) (ν : Fin 4) {w : Fin 4 → ℤ}
    (hw : ∀ μ, |w μ| ≤ R) :
    ∃ (k : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (i + 1)))) → Fin 4 → ℤ)
      (δ : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (i + 1)))) → Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - i)))),
      (∀ b μ, |k b μ| ≤ R + 1) ∧ ∀ m, IsCellReindex
        (P.towerBondChart n m i (hi.trans n.le_succ))
        (P.towerBondChart n m (i + 1) (Nat.succ_le_succ hi))
        (fun b : Fin 4 × Site (P.levelSize n m (i + 1)) ↦ (ν, ofs (up
          (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k i b.2) w))
        k δ := by
  have hs : L * L ^ (n + 1 - (i + 1)) = L ^ (n + 1 - i) := by
    rw [P.pow_sub_eq_mul hi, P.two_mul_half_add_one]
  obtain ⟨k, δ, hk, -, h⟩ := exists_isCellReindex_of_isAffineIntOver hs
    (isCellDivision_towerBondOffset P.odd_L n i) (isCellDivision_towerBondOffset P.odd_L n (i + 1))
    (fun _ ↦ (ν, ())) (v := fun _ ↦ w) fun _ ↦ hw
  refine ⟨k, δ, hk, fun m ↦ h (P.towerBondChart_isAffineIntOver n m i (hi.trans n.le_succ))
    (P.towerBondChart_isAffineIntOver n m (i + 1) (Nat.succ_le_succ hi))
    (P.pow_mul_cellNum_eq_levelSize n m i (hi.trans n.le_succ)) fun z d ↦ ?_⟩
  change (ν, up _ _ _ i (fun μ ↦ (z μ : ZMod (P.levelSize n m (i + 1)))) + _) = _
  rw [P.levelUp_intCast m hi, FundamentalChart.prodSnd_equiv_apply]
  refine Prod.ext rfl (funext fun μ ↦ ?_)
  exact (Int.cast_add _ _).symm

/-- The constant of the pairing of a bilinear map of one step with a field, at a background. -/
def slotJetConst (Γ : Fin 4 → (J → LieSpace G.lieInput_of_compactSpace) →
    (J → LieSpace G.lieInput_of_compactSpace) →ₗ[ℝ]
      (J → LieSpace G.lieInput_of_compactSpace) →ₗ[ℝ] LieSpace G.lieInput_of_compactSpace)
    (R : ℕ) : ℝ :=
  ∑ x : J × J, 6 * 40 * (6 * (pointwiseJetConst 𝔤ᵣ 𝔤ᵣ 𝔤ᵣ 𝔤ᵣ
    (fun μ z ↦ slotPairing (Γ μ z) x.1 x.2) * (1 + 2 * (R + 1))) * 40)

omit [NeZero N] in
theorem slotJetConst_nonneg (Γ : Fin 4 → (J → LieSpace G.lieInput_of_compactSpace) →
    (J → LieSpace G.lieInput_of_compactSpace) →ₗ[ℝ]
      (J → LieSpace G.lieInput_of_compactSpace) →ₗ[ℝ] LieSpace G.lieInput_of_compactSpace)
    (R : ℕ) : 0 ≤ slotJetConst Γ R :=
  Finset.sum_nonneg fun x _ ↦ by
    have := pointwiseJetConst_nonneg 𝔤ᵣ 𝔤ᵣ 𝔤ᵣ 𝔤ᵣ fun μ z ↦ slotPairing (Γ μ z) x.1 x.2
    positivity

/-- **The pairing of a bilinear map of one step at a background with a field** `u(x, y)`
(Supplement `S-prop:current-terms`(d), `S-eq:vertex-symbols`): the coefficients at the bond
`(μ, y)` of the level `i + 1` are functions `Γ_μ` of the coordinates `z(x)` of the background at the
bonds of the stencil.  If `u` has a bounded mixed jet and the derivative of `z` is bounded, then the
pairing has a one-loop mixed jet of the degree `0` and the cost `0` of an insertion, with a constant
which depends on the coefficients and the stencil only. -/
theorem isOneLoopMixedJet_pairingOperator_levelSlotBilinearAt [Nonempty J] {n i R : ℕ} (hi : i ≤ n)
    (hw : ∀ s μ, |((w s μ + ((L - 1) / 2 : ℕ) : ℤ) : ℝ)| ≤ 2 * L) (hwR : ∀ s μ, |w s μ| ≤ R)
    {Γ : Fin 4 → (J → LieSpace G.lieInput_of_compactSpace) →
      (J → LieSpace G.lieInput_of_compactSpace) →ₗ[ℝ]
        (J → LieSpace G.lieInput_of_compactSpace) →ₗ[ℝ] LieSpace G.lieInput_of_compactSpace}
    (hΓ : ∀ μ A A', ContDiffAt ℝ 2 (fun z ↦ Γ μ z A A') 0)
    {u : ∀ m, (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) ×
      (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) →
        Fin 4 × Site (P.levelSize n m (i + 1)) → LieSpace h𝔤} {M M' : ℝ}
    (hu : IsBoundedFieldJet atTop (fun m ↦ P.towerBondChart n m (i + 1) (Nat.succ_le_succ hi))
      𝔤ᵣ 𝔤ᵣ u M)
    {S : ∀ m, (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) →L[ℝ]
      (Fin 4 × Site (P.levelSize n m i) → LieSpace h𝔤)}
    (hS : IsBoundedFieldMap atTop (fun m ↦ P.towerBondChart n m i (hi.trans n.le_succ)) 𝔤ᵣ 𝔤ᵣ S M')
    {z : ∀ m, (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) →
      Fin 4 × Site (P.levelSize n m i) → LieSpace h𝔤}
    (hz : ∀ᶠ m in atTop, z m 0 = 0 ∧ ContDiffAt ℝ 2 (z m) 0 ∧ fderiv ℝ (z m) 0 = S m) :
    IsOneLoopMixedJet atTop (fun m ↦ P.towerBondChart n m i (hi.trans n.le_succ))
      (fun m ↦ P.towerBondChart n m i (hi.trans n.le_succ)) 𝔤ᵣ 𝔤ᵣ
      (fun m ↦ P.levelBondRep n m (.id _) i) (fun m ↦ P.levelBondRep n m (.id _) i)
      (fun m _ p ↦ LinearMap.toContinuousLinearMap ((P.levelSlotBilinearAt ν w n m i fun b ↦
        Γ b.1 fun s ↦ z m p.1 (ν s, ofs (up (P.chainScales n m).blockRadius (P.chainScales n m).mT
          (P.chainScales n m).k i b.2) (w s))).pairingOperator (WithLp.toLp 2 (u m p)))) 0 0
      (slotJetConst Γ R * (1 + M') * M) := by
  have hM : 0 ≤ M := hu.elim fun _ h ↦ h.elim fun _ h ↦ h.1.nonneg
  have hM' := hS.nonneg
  choose k δ hk hφ using fun s ↦ P.exists_isCellReindex_levelSlot hi (ν s) (hwR s)
  have hR (s : J) :=
    (P.isOneLoopLevelBond_levelSlotReading (ν := ν s) hi (hw s) 0).isOneLoopMixedJet_snd
  have hx (x : J × J) := hu.isOneLoopMixedJet_pointwiseL (e₀ := 𝔤ᵣ) (e₀' := 𝔤ᵣ) (e₂ := 𝔤ᵣ)
    (β := fun μ z ↦ slotPairing (Γ μ z) x.1 x.2)
    (fun μ ↦ contDiffAt_slotPairing (hΓ μ) x.1 x.2) Prod.fst
    (M' := (1 + 2 * (R + 1)) * M') (by positivity)
    (fun s ↦ hS.funLeft (hφ s) (r := R + 1) (by positivity) fun b μ ↦ by exact_mod_cast hk s b μ)
    (z := fun s m x b ↦ z m x (ν s, ofs (up (P.chainScales n m).blockRadius (P.chainScales n m).mT
      (P.chainScales n m).k i b.2) (w s)))
    (hz.mono fun m hm s ↦ by
      set r := ContinuousLinearMap.funLeft ℝ (LieSpace h𝔤) fun b : Fin 4 ×
        Site (P.levelSize n m (i + 1)) ↦ (ν s, ofs (up (P.chainScales n m).blockRadius
          (P.chainScales n m).mT (P.chainScales n m).k i b.2) (w s))
      refine ⟨funext fun b ↦ congrFun hm.1 _, r.contDiff.contDiffAt.comp _ hm.2.1, ?_⟩
      exact (r.hasFDerivAt.comp _ (hm.2.2 ▸
        (hm.2.1.differentiableAt two_ne_zero).hasFDerivAt)).fderiv)
  have hsum := IsOneLoopMixedJet.sum (M := fun x ↦ _) Finset.univ_nonempty fun x (_ : x ∈
    (Finset.univ : Finset (J × J))) ↦ (hR x.1).adjoint.comp ((hx x).comp (hR x.2) le_rfl le_rfl
      (add_zero 0)) le_rfl le_rfl (add_zero 0)
  refine (hsum.congr_of_eventuallyEq (.of_forall fun m _ ↦ .of_eq (funext fun p ↦ ?_))).mono ?_
  · exact P.pairingOperator_levelSlotBilinearAt ν w n m i _ _
  · rw [slotJetConst, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have := pointwiseJetConst_nonneg 𝔤ᵣ 𝔤ᵣ 𝔤ᵣ 𝔤ᵣ fun μ z ↦ slotPairing (Γ μ z) x.1 x.2
    have h1 : 0 ≤ pointwiseJetConst 𝔤ᵣ 𝔤ᵣ 𝔤ᵣ 𝔤ᵣ (fun μ z ↦ slotPairing (Γ μ z) x.1 x.2) * M *
      (2 * ((R : ℝ) + 1)) := by positivity
    nlinarith

end ZeroCouplingSetting

end CoreLean.WilsonLoop
