module

public import CoreLean.WilsonLoop.Core.LevelCurrentField
public import CoreLean.WilsonLoop.Core.StepSlotReading
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.BilinearAdjoint
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# The bilinear maps of one step of the averages, paired with the current

The second-order part of one step of the nonlinear average is a bilinear map of two bond fields of
the level `i`, with values at the bonds of the level `i + 1`: at the bond `(μ, y)` it is a bilinear
function `γ_μ`, the same at all the sites, of the values of the two fields at the bonds
`(ν_s, L y + w_s)` of a finite stencil.  Paired with a field `c` of the level `i + 1` it is a form
of the two fields, the sum over the pairs of the stencil of the composites
`R_sᵀ ∘ (pointwise multiplication by c) ∘ R_{s'}` of the readings `R_s`.  At the current
`c = L^{2(n-i)} Q_{i+1 → n+1}ᵀ B` of a field `B` of the top lattice these are one-loop vertex
families, uniformly in the levels.

## Main definitions

* `ZeroCouplingSetting.levelSlotBilinear`: the bilinear map of the coefficients `γ`.
* `slotPairing`: the pairing of the coefficients with a vector.
* `ZeroCouplingSetting.slotPairingConst`: the constant of the bounds.

## Main statements

* `ZeroCouplingSetting.pairingOperator_levelSlotBilinear`: the form by the readings.
* `ZeroCouplingSetting.isOneLoopLevelBond_pairingOperator_levelSlotBilinear`: the bounds.

## References

* Core `prop:relative-average`(viii), `def:landau-operators`(ii), (iii).  Supplement
  `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`, `S-prop:current-terms`(d).
-/

@[expose] public section

open Filter Representation AddAction
open scoped RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The coefficients -/

section Slots

variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq J]

/-- **The pairing of a bilinear function of the values on a stencil with a vector**, at a pair
`(s, s')` of points of the stencil: `⟨γ_{s s'}(W, Y), X⟩ = ⟨W, γ(X at s, Y at s')⟩`. -/
def slotPairing (γ : (J → E) →ₗ[ℝ] (J → E) →ₗ[ℝ] E) (s s' : J) : E →L[ℝ] E →L[ℝ] E :=
  LinearMap.toContinuousBilinearMap
    (γ.compl₁₂ (.single ℝ (fun _ ↦ E) s) (.single ℝ (fun _ ↦ E) s')).pairingOperator

theorem inner_slotPairing (γ : (J → E) →ₗ[ℝ] (J → E) →ₗ[ℝ] E) (s s' : J) (W Y X : E) :
    ⟪slotPairing γ s s' W Y, X⟫ = ⟪W, γ (Pi.single s X) (Pi.single s' Y)⟫ :=
  LinearMap.inner_pairingOperator_left _ _ _ _

theorem sum_inner_slotPairing [Fintype J] (γ : (J → E) →ₗ[ℝ] (J → E) →ₗ[ℝ] E) (W : E)
    (X Y : J → E) : ∑ s, ∑ s', ⟪slotPairing γ s s' W (Y s'), X s⟫ = ⟪W, γ X Y⟫ := by
  simp only [inner_slotPairing, ← inner_sum]
  congr 1
  conv_rhs => rw [← Finset.univ_sum_single X, ← Finset.univ_sum_single Y]
  simp only [map_sum, LinearMap.sum_apply]
  exact Finset.sum_comm

end Slots

namespace ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction LinearMap.ModuleTopology

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤

variable {J : Type*} (ν : J → Fin 4) (w : J → Fin 4 → ℤ)
  (γ : Fin 4 → (J → LieSpace G.lieInput_of_compactSpace) →ₗ[ℝ]
    (J → LieSpace G.lieInput_of_compactSpace) →ₗ[ℝ] LieSpace G.lieInput_of_compactSpace)

/-- **The bilinear map of one step with the coefficients `γ_μ` on the stencil `(ν_s, w_s)`** (Core
`prop:relative-average`(viii), `def:landau-operators`(ii)): its value at the bond `(μ, y)` of the
level `i + 1` is `γ_μ` of the values of the two fields at the bonds `(ν_s, L y + w_s)`. -/
def levelSlotBilinear (n m i : ℕ) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m i)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m i)) →ₗ[ℝ]
        LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m (i + 1))) :=
  LinearMap.mk₂ ℝ (fun A A' ↦ WithLp.toLp 2 fun b ↦
      γ b.1 (fun s ↦ (P.levelSlotReading n m i (ν s) (w s) A).ofLp b)
        fun s ↦ (P.levelSlotReading n m i (ν s) (w s) A').ofLp b)
    (fun _ _ _ ↦ PiLp.ext fun b ↦ congr($((γ b.1).map_add _ _) _))
    (fun r _ _ ↦ PiLp.ext fun b ↦ congr($((γ b.1).map_smul r _) _))
    (fun _ _ _ ↦ PiLp.ext fun b ↦ (γ b.1 _).map_add _ _)
    fun r _ _ ↦ PiLp.ext fun b ↦ (γ b.1 _).map_smul r _

@[simp]
theorem levelSlotBilinear_apply (n m i : ℕ)
    (A A' : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m i)))
    (b : Fin 4 × Site (P.levelSize n m (i + 1))) :
    (P.levelSlotBilinear ν w γ n m i A A').ofLp b =
      γ b.1 (fun s ↦ (P.levelSlotReading n m i (ν s) (w s) A).ofLp b)
        fun s ↦ (P.levelSlotReading n m i (ν s) (w s) A').ofLp b :=
  rfl

variable [Fintype J] [DecidableEq J]

/-- **The form of the pairing with a field `c`** (Core `def:landau-operators`(iii)): the sum over
the pairs of the stencil of the composites of the readings with a pointwise multiplication
by `c`. -/
theorem pairingOperator_levelSlotBilinear {n i : ℕ} (hi : i ≤ n) (m : ℕ)
    (c : Fin 4 × Site (P.levelSize n m (i + 1)) → LieSpace G.lieInput_of_compactSpace) :
    LinearMap.toContinuousLinearMap
        ((P.levelSlotBilinear ν w γ n m i).pairingOperator (WithLp.toLp 2 c)) =
      ∑ x : J × J, ContinuousLinearMap.adjoint
          (LinearMap.toContinuousLinearMap (P.levelSlotReading n m i (ν x.1) (w x.1))) ∘L
        (pointwiseMul (P.towerBondChart n m (i + 1) (Nat.succ_le_succ hi))
          (fun d ↦ slotPairing (γ d.1) x.1 x.2) c ∘L
            LinearMap.toContinuousLinearMap (P.levelSlotReading n m i (ν x.2) (w x.2))) := by
  refine ContinuousLinearMap.ext fun A' ↦ ext_inner_right ℝ fun A ↦ ?_
  rw [LinearMap.coe_toContinuousLinearMap', LinearMap.inner_pairingOperator_left,
    _root_.sum_apply, sum_inner]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    PiLp.inner_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [levelSlotBilinear_apply, ← sum_inner_slotPairing, Fintype.sum_prod_type]
  rfl

/-- The constant of the bounds of the pairing of a bilinear map of one step with the current. -/
def slotPairingConst (γ : Fin 4 → (J → LieSpace G.lieInput_of_compactSpace) →ₗ[ℝ]
    (J → LieSpace G.lieInput_of_compactSpace) →ₗ[ℝ] LieSpace G.lieInput_of_compactSpace) : ℝ :=
  ∑ x : J × J, 6 * 40 * (6 * ((∑ μ, ‖(𝔤ᵣ).valueL₂ 𝔤ᵣ 𝔤ᵣ
    (complexDerivMap 𝔤ᵣ 𝔤ᵣ 𝔤ᵣ (slotPairing (γ μ) x.1 x.2))‖) * 8) * 40)

omit [NeZero N] in
theorem slotPairingConst_nonneg : 0 ≤ slotPairingConst γ := by
  unfold slotPairingConst
  positivity

/-- **The pairing of a bilinear map of one step with the current of a field of the top lattice is a
one-loop vertex family** (Supplement `S-prop:current-terms`(d), `S-eq:vertex-symbols`), of the
degree `0` and the cost `0` of an insertion, with a constant which depends on the coefficients
only. -/
theorem isOneLoopLevelBond_pairingOperator_levelSlotBilinear [Nonempty J] {n i : ℕ} (hi : i ≤ n)
    (hw : ∀ s μ, |((w s μ + ((L - 1) / 2 : ℕ) : ℤ) : ℝ)| ≤ 2 * L) :
    P.IsOneLoopLevelBond n (hi.trans n.le_succ) (hi.trans n.le_succ)
      (fun m B ↦ LinearMap.toContinuousLinearMap ((P.levelSlotBilinear ν w γ n m i).pairingOperator
        (WithLp.toLp 2 (P.levelCurrentField n m (Nat.succ_le_succ hi) B)))) 0 0
      (slotPairingConst γ) := by
  refine (IsOneLoopVertexFamily.sum Finset.univ (M := fun x : J × J ↦ _)
    Finset.univ_nonempty fun x _ ↦ ?_).congr
      fun m _ B ↦ (P.pairingOperator_levelSlotBilinear ν w γ hi m _).symm
  have h := (P.isBoundedFieldSymbol_levelCurrentSymbol n
    (Nat.succ_le_succ hi)).isOneLoopVertexFamily_pointwiseMul (e₀ := 𝔤ᵣ) (e₀' := 𝔤ᵣ)
    (b := ∑ μ, ‖(𝔤ᵣ).valueL₂ 𝔤ᵣ 𝔤ᵣ (complexDerivMap 𝔤ᵣ 𝔤ᵣ 𝔤ᵣ (slotPairing (γ μ) x.1 x.2))‖)
    (β := fun d ↦ slotPairing (γ d.1) x.1 x.2) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (fun d ↦ Finset.single_le_sum (f := fun μ ↦ ‖(𝔤ᵣ).valueL₂ 𝔤ᵣ 𝔤ᵣ
      (complexDerivMap 𝔤ᵣ 𝔤ᵣ 𝔤ᵣ (slotPairing (γ μ) x.1 x.2))‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ d.1))
    (T := fun m ↦ P.levelCurrentField n m (Nat.succ_le_succ hi))
    (fun m ↦ P.isIntertwiningMap_levelCurrentField n m (Nat.succ_le_succ hi))
    (P.hasFibreSymbol_levelCurrentField n (Nat.succ_le_succ hi))
  have hR (s : J) := P.isOneLoopLevelBond_levelSlotReading (ν := ν s) hi (hw s) 0
  exact (hR x.1).adjoint.comp (h.comp (hR x.2) le_rfl le_rfl (add_zero 0)) le_rfl le_rfl
    (add_zero 0)

end ZeroCouplingSetting

end CoreLean.WilsonLoop
