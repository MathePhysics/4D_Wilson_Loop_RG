module

public import CoreLean.WilsonLoop.Core.LevelGaugeVertexFamilies
public import CoreLean.WilsonLoop.Core.StencilBlochBounds
public import CoreLean.WilsonLoop.Core.TopGaugeSymbol
public import CoreLean.WilsonLoop.Core.TopLogField
public import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Bounds on the coarse gauge action along the chain

## Main statements

* `VertexSymbols.HasUniformBounds` bounds all three variations and the constant coefficient.
* `eventually_exists_hasUniformBounds_levelGaugeActionFamily` gives the uniform estimate
  up to the inverse spacing, using `eventually_norm_chainLevelLogField_top_le`.

## Implementation notes

Supplement `S-prop:top-level` (d) estimates the coarse derivative by the first two Taylor
coefficients of the logarithm of the averaged configuration (`S-lem:top-taylor` (i)).
The only variable coefficient of the unit stencil is the transport at the forward shift
(`covariantDerivativeCoeff`), so its derivatives contain no difference of fields.
In fine-lattice units each vertex carries the same factor of inverse spacing.
-/

@[expose] public section

open Filter Representation
open scoped Matrix.Norms.L2Operator Real LinearMap.ModuleTopology

noncomputable section

namespace CoreLean.WilsonLoop

local notation "op" T:max => LinearMap.toContinuousLinearMap T
local notation "Mom" => EuclideanSpace ℝ (Fin 4)

namespace VertexSymbols

variable {E D D' V W : Type*} [NormedAddCommGroup E] [Fintype D] [Fintype D']
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

/-- Regular coefficients through second order, with a common operator norm bound.
The internal momentum is unrestricted, as for the coarse derivative before inversion. -/
structure HasUniformBounds (s : VertexSymbols E D V D' W) (C : ℝ) : Prop where
  /-- The unperturbed operator. -/
  zero (q : Mom) : ‖op (s.f₀ q)‖ ≤ C
  /-- The first variation at the positive frequency. -/
  vertex (q p : Mom) (hp : 0 < momentumDist p) (ν : Fin 4) (X : E) :
    ‖op (s.s₁ q p ν X)‖ ≤ C * ‖X‖
  /-- The first variation at the negative frequency. -/
  vertex' (q p : Mom) (hp : 0 < momentumDist p) (μ : Fin 4) (X : E) :
    ‖op (s.s₁' q p μ X)‖ ≤ C * ‖X‖
  /-- The mixed second variation. -/
  vertex₂ (q p : Mom) (hp : 0 < momentumDist p) (μ ν : Fin 4) (X : E) :
    ‖op (s.s₂ q p μ ν X)‖ ≤ C * ‖X‖ ^ 2

/-- Transposition exchanges the legs of the mixed vertex. -/
theorem HasUniformBounds.adjoint {E₀ F₀ : Type*} [NormedAddCommGroup E₀]
    [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀] [NormedAddCommGroup F₀]
    [InnerProductSpace ℝ F₀] [FiniteDimensional ℝ F₀] {e : RealForm E₀ V} {f : RealForm F₀ W}
    {s : VertexSymbols E D V D' W} {C A : ℝ} (h : s.HasUniformBounds C) (hA : 0 ≤ A)
    (ha : ∀ T, ‖LinearMap.toContinuousLinearMap ((RealForm.piLp (fun _ : D ↦ e) 2).adjoint
      (RealForm.piLp (fun _ : D' ↦ f) 2) T)‖ ≤ A * ‖op T‖) :
    (s.adjoint e f).HasUniformBounds (A * C) where
  zero q := (ha _).trans (mul_le_mul_of_nonneg_left (h.zero q) hA)
  vertex q p hp ν X := by
    rw [mul_assoc]
    exact (ha _).trans (mul_le_mul_of_nonneg_left (h.vertex' _ p hp ν X) hA)
  vertex' q p hp μ X := by
    rw [mul_assoc]
    exact (ha _).trans (mul_le_mul_of_nonneg_left (h.vertex _ p hp μ X) hA)
  vertex₂ q p hp μ ν X := by
    rw [mul_assoc]
    exact (ha _).trans (mul_le_mul_of_nonneg_left (h.vertex₂ q p hp ν μ X) hA)

end VertexSymbols

namespace ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

local notation "lie" => G.lieInput_of_compactSpace
local notation "𝔤ᶜ" => G.lieCSubmodule lie
local notation "𝔤" => LieSpace lie
local notation "cellForm" D => RealForm.piLp (fun _ : D ↦ LieSpace.realForm lie) 2
local notation "side" n:max => (L ^ (n + 1 - (n + 1)))
local notation "sites" n:max => (Fin 4 → Fin (side n))
local notation "bonds" n:max => (Fin 4 × sites n)
local notation "scale" n:max => ((L : ℝ) ^ (n + 1))

local notation "offS" n:max =>
  fun (t : sites n) (μ : Fin 4) ↦ blockOffset (side n) (t μ)
local notation "offB" n:max =>
  fun (b : bonds n) (μ : Fin 4) ↦ blockOffset (side n) (Prod.snd b μ)
local notation "dirB" n:max => fun b : bonds n ↦ (Prod.fst b, ())
local notation "readS" n:max => stencilReading (side n) (offS n) (fun _ ↦ ()) (offB n) (unitShift 1)
local notation "slotB" n:max => stencilSlots (side n) (offB n) (dirB n) (offB n) id 0
local notation "rf" => LieSpace.realForm lie
local notation "coeffD" => covariantDerivativeCoeff lie

omit [NeZero N] in
private theorem exists_norm_top_stencil_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ∀ q p : Mom,
      (∀ ε u, ‖op (stencilBlochSymbol rf rf rf (dirB n) coeffD
        (readS n) (slotB n) ε q p u)‖ ≤ K * ‖u‖) ∧
      ∀ u v, ‖op (stencilBlochSymbol₂ rf rf rf (dirB n) coeffD
        (readS n) (slotB n) q p u v)‖ ≤ K * ‖u‖ * ‖v‖ := by
  obtain ⟨K, hK, h⟩ := exists_norm_stencilBlochSymbol_le 1 rf rf rf
    (fun (t : Fin 4 → Fin 1) μ ↦ blockOffset 1 (t μ)) (fun _ ↦ ())
    (fun (b : Fin 4 × (Fin 4 → Fin 1)) μ ↦ blockOffset 1 (Prod.snd b μ)) (fun b ↦ (Prod.fst b, ()))
    (fun (b : Fin 4 × (Fin 4 → Fin 1)) μ ↦ blockOffset 1 (Prod.snd b μ)) (fun b ↦ (Prod.fst b, ()))
    (unitShift 1) id 0 coeffD
  refine ⟨K, hK, fun n ↦ ?_⟩
  rw [Nat.sub_self, pow_zero]
  exact h

/-- Uniform bounds for the top derivative and both vertices, including the spacing
in `levelGaugeAction` (Supplement `S-prop:top-level` (d)). -/
theorem eventually_exists_hasUniformBounds_levelGaugeActionFamily [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ∃ s : VertexSymbols 𝔤 (sites n) 𝔤ᶜ (bonds n) 𝔤ᶜ,
        s.f₀ = P.levelGaugeSymbol n (n + 1) ∧
        s.HasUniformBounds ((scale n)⁻¹ * C) ∧
        IsVertexFamilyAlong atTop (fun m ↦ P.towerChart n m (n + 1) le_rfl)
          (fun m ↦ P.towerBondChart n m (n + 1) le_rfl)
          (fun m ↦ cellForm (Site (P.levelSize n m (n + 1))))
          (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m (n + 1))))
          (fun m ↦ siteTranslationRep (P.towerTranslationHom n m (n + 1)) lie)
          (fun m ↦ bondTranslationRep (P.towerTranslationHom n m (n + 1)) lie)
          (fun m _ ↦ P.levelGaugeActionFamily n m (n + 1)) s := by
  filter_upwards [eventually_exists_isVertexFamilyAlong_levelGaugeActionFamily,
    eventually_exists_hasTaylorSymbolsAlong_chainLevelLogField,
    eventually_norm_chainLevelLogField_top_le] with P hD hT hb
  obtain ⟨B, hB, hb⟩ := hb
  obtain ⟨K, hK, hk⟩ := exists_norm_top_stencil_le (G := G) (L := L)
  let C := π * 2 + K * B + K * B ^ 2
  refine ⟨C, by unfold C; positivity, fun n ↦ ?_⟩
  obtain ⟨s, hs, hv⟩ := hD n (n + 1) le_rfl
  obtain ⟨φ, ψ, χ, ht⟩ := hT n (n + 1) le_rfl
  have hh := hb n φ ψ χ ht.toHasTaylorCellSymbolsAlong
  have h := (P.hasVertexSymbolsAlong_chainLevelConfigFamily le_rfl ht
    (P.hasStencilBlochVertexSymbolsAlong_bareCovariantDerivativeFamily n (n + 1)
      le_rfl).hasBlochVertexSymbolsAlong
    fun _ ↦ (isBondLocalStencil_bareCovariantDerivativeFamily _ _).contDiffAt
      fun r d' d ↦ contDiffAt_covariantDerivativeCoeff _ r d' d).const_smul (scale n)⁻¹
  have e (m : ℕ) : P.levelGaugeActionFamily n m (n + 1) = fun b ↦ (scale n)⁻¹ •
      configFamily (P.chainLandauConfig n m) (fun U ↦ covariantDerivative
        lie 1 (P.chainLevelConfig n m U (n + 1))) b := by
    funext b
    simp only [levelGaugeActionFamily, configFamily, chainLevelGaugeAction_eq_smul, map_smul]
  simp only [e] at hv ⊢
  refine ⟨_, ?_, ?_, hv.withVertexSymbols h⟩
  · exact hs
  have ha : 0 ≤ (scale n)⁻¹ := by positivity
  have hC : K * B + K * B ^ 2 ≤ C := by
    unfold C
    rw [add_assoc]
    exact le_add_of_nonneg_left (by positivity)
  have first (q p : Mom) (ε : ℤ) (u : bonds n → 𝔤ᶜ) (X : 𝔤) (hu : ‖u‖ ≤ B * ‖X‖) :
      ‖op ((↑((scale n)⁻¹) : ℂ) •
        stencilBlochSymbol rf rf rf (dirB n) coeffD (readS n) (slotB n) ε q p u)‖ ≤
        (scale n)⁻¹ * C * ‖X‖ := by
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg ha, mul_assoc]
    refine mul_le_mul_of_nonneg_left (((hk n q p).1 ε u).trans ?_) ha
    exact (mul_le_mul_of_nonneg_left hu hK).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (by positivity)).trans hC)
        (norm_nonneg _))
  constructor
  · intro q
    rw [VertexSymbols.withVertexSymbols_f₀, hs]
    refine (P.norm_levelGaugeSymbol_top_le n q).trans
      (mul_le_mul_of_nonneg_left ((momentumDist_le q).trans ?_) ha)
    rw [Fintype.card_fin, Nat.cast_ofNat, show √4 = 2 by norm_num]
    unfold C
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  · intro q p hp ν X
    exact first q p 1 _ X (hh p hp ν ν X).1
  · intro q p hp μ X
    exact first q p (-1) _ X (hh p hp μ μ X).2.1
  · intro q p hp μ ν X
    obtain ⟨hu, hv, hw⟩ := hh p hp μ ν X
    rw [VertexSymbols.withVertexSymbols_s₂]
    simp only [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg ha, map_add]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) ha
    refine (add_le_add ((hk n q p).2 _ _) ((hk n q 0).1 0 _)).trans ?_
    refine le_trans (b := K * (B * ‖X‖) * (B * ‖X‖) + K * (B * ‖X‖ ^ 2)) (by gcongr) ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hC (sq_nonneg _))

end ZeroCouplingSetting

end CoreLean.WilsonLoop
