module

public import CoreLean.WilsonLoop.Core.LevelAverageColumn
public import CoreLean.WilsonLoop.Core.PointwiseVertices
public import CoreLean.WilsonLoop.Core.TowerStepSymbol
public import CoreLean.WilsonLoop.Core.WindowLoopIntegrand
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.PhaseTwistColumn

/-!
# The currents of a field of the top lattice on the levels

Supplement `S-eq:current-leg`, `S-sec:symbols` ("Symbols"): the leg of the current is
`j₁ = Q_{n+1}ᵀ Δ_{n+1} B`, and the insertions of the current are read at `Q_{n+1}ᵀ` of the fields
of the top lattice.  With `Q_{n+1} = Q_{i → n+1} Q_i` the current is `Q_iᵀ` of a current of the
level `i`, the transpose of the average `Q_{i → n+1}(1)` at the field `B`, in the volume-weighted
pairings of the lattices.  This map from the fields of the bonds of the top lattice to those of the
level `i` commutes with the translations and has a continuous periodic fibre symbol.  At a plane
wave its values on the cell are bounded, with their derivative in the momentum, in the norm of the
supremum and uniformly in the levels: in this norm the transpose of the average is bounded by the
sums over the columns (`norm_columnL_phaseTwist_levelAverageFromSymbol_le`).

## Main definitions

* `ZeroCouplingSetting.levelCurrentField n m hi`: `B ↦ Q_{i → n+1}ᵀ B` as a map of fields;
  `ZeroCouplingSetting.currentAverageField` is the one of the fine lattice, `i = 0`.
* `ZeroCouplingSetting.levelCurrentSymbol`: its symbol.

## Main statements

* `ZeroCouplingSetting.isIntertwiningMap_levelCurrentField`,
  `ZeroCouplingSetting.hasFibreSymbol_levelCurrentField`.
* `ZeroCouplingSetting.isBoundedFieldSymbol_levelCurrentSymbol`: the bounds, by `8`.
* `ZeroCouplingSetting.isVertexFamilyAlong_levelCurrentField`: a Bloch vertex family in a free
  current of the level `i` is a vertex family in `B` along `Q_{i → n+1}ᵀ B`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-eq:current-leg`, `S-prop:current-terms`(d),
  `S-sec:symbols` ("Cosets", "Symbols").
-/

@[expose] public section

open Filter Representation AddAction
open scoped Real

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

attribute [local instance] AddAction.prodSnd

/-- A composite of maps which commute with the translations commutes with them. -/
theorem isIntertwiningMap_seqCompFrom {R Γ : Type*} [CommSemiring R] [Monoid Γ] {E : ℕ → Type*}
    [∀ j, AddCommMonoid (E j)] [∀ j, Module R (E j)] {ρ : ∀ j, Representation R Γ (E j)}
    {f : ∀ j, E j →ₗ[R] E (j + 1)} {i j : ℕ} (hij : i ≤ j)
    (h : ∀ l < j, (ρ l).IsIntertwiningMap (ρ (l + 1)) (f l)) :
    (ρ i).IsIntertwiningMap (ρ j) (seqCompFrom f hij) := by
  induction j, hij using Nat.le_induction with
  | base => simpa only [seqCompFrom_self] using isIntertwiningMap_id (ρ i)
  | succ j hij ih =>
    rw [seqCompFrom_succ f hij]
    exact (h j j.lt_succ_self).comp (ih fun l hl ↦ h l (hl.trans j.lt_succ_self))

/-- A real map commutes with two representations if its complex extension commutes with their
complexifications. -/
theorem _root_.RealForm.IsComplexification.isIntertwiningMap_of_extendHom {Γ E E' V V' : Type*}
    [Monoid Γ] [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E'] [AddCommGroup V]
    [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {e : RealForm E V} {e' : RealForm E' V'}
    {ρ : Representation ℝ Γ E} {ρ' : Representation ℝ Γ E'} {σ : Representation ℂ Γ V}
    {σ' : Representation ℂ Γ V'} (h : e.IsComplexification ρ σ) (h' : e'.IsComplexification ρ' σ')
    {f : E →ₗ[ℝ] E'} (hf : σ.IsIntertwiningMap σ' (e.extendHom e' f)) :
    ρ.IsIntertwiningMap ρ' f :=
  ⟨fun g x ↦ e'.incl_injective <| by
    rw [← e.extendHom_incl e', h g x, hf.isIntertwining, e.extendHom_incl e', h' g]⟩

namespace ZeroCouplingSetting

open scoped TowerAction LinearMap.ModuleTopology

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᶜ" => G.lieCSubmodule h𝔤
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤
local notation "fieldForm " D => RealForm.pi fun _ : D ↦ LieSpace.realForm h𝔤
local notation "cellForm " D => RealForm.piLp (fun _ : D ↦ LieSpace.realForm h𝔤) 2

/-- **The average `Q_{i → j}(1)` commutes with the translations of the top lattice** (Supplement
`S-sec:symbols`, "Symbols"). -/
theorem isIntertwiningMap_seqCompFrom_chainLevelStep_one {n m i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ n + 1) : (P.levelBondRep n m (.id _) i).IsIntertwiningMap
      (P.levelBondRep n m (.id _) j) (seqCompFrom (P.chainLevelStep n m 1) hij) :=
  isIntertwiningMap_seqCompFrom (ρ := fun i ↦ P.levelBondRep n m (.id _) i) hij
    fun _ _ ↦ P.isIntertwiningMap_chainLevelStep_one _ (by omega)

/-- **The current of the level `i` of a field `B` of the top lattice** (Supplement
`S-eq:current-leg`): `Q_{i → n+1}ᵀ B` as a map of fields, with the weight `L^{2(n+1-i)}` of the
volume-weighted pairings. -/
def levelCurrentField (n m : ℕ) {i : ℕ} (hi : i ≤ n + 1) :
    (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace)
      →L[ℝ] (Fin 4 × Site (P.levelSize n m i) → LieSpace G.lieInput_of_compactSpace) :=
  LinearMap.toContinuousLinearMap ((WithLp.linearEquiv 2 ℝ _).toLinearMap ∘ₗ
    ((L : ℝ) ^ (2 * (n + 1 - i)) •
      ((seqCompFrom (P.chainLevelStep n m 1) hi).adjoint ∘ₗ P.topFieldCast n m)))

/-- **`B ↦ Q_{n+1}ᵀ B` as a map of fields** (Supplement `S-eq:current-leg`), from the bonds of the
top lattice to those of the fine lattice. -/
def currentAverageField (n m : ℕ) :
    (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace)
      →L[ℝ] (Fin 4 × Site (P.levelSize n m 0) → LieSpace G.lieInput_of_compactSpace) :=
  P.levelCurrentField n m (Nat.zero_le _)

theorem toLp_currentAverageField (n m : ℕ)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
      LieSpace G.lieInput_of_compactSpace) :
    WithLp.toLp 2 (P.currentAverageField n m B) = P.currentAverageTranspose n m B := by
  refine congrArg (fun T ↦ (L : ℝ) ^ (2 * (n + 1)) •
    LinearMap.adjoint T (P.topFieldCast n m B)) (seqCompFrom_zero (P.chainLevelStep n m 1) (n + 1))

/-- **`Q_{i → n+1}ᵀ` commutes with the translations of the top lattice** (Supplement
`S-sec:symbols`, "Cosets"). -/
theorem isIntertwiningMap_levelCurrentField (n m : ℕ) {i : ℕ} (hi : i ≤ n + 1) :
    (translation ℝ (LieSpace G.lieInput_of_compactSpace)
        (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)))).IsIntertwiningMap
      (P.towerFieldRep n m i) (P.levelCurrentField n m hi).toLinearMap := by
  have hT := (RealForm.isComplexification_translation _ _ 𝔤ᵣ).isIntertwiningMap_of_extendHom
    (isComplexification_bondTranslationRep ((P.towerTranslationHom n m (n + 1)).comp (.id _)) h𝔤)
    (P.isIntertwiningMap_translation_complexTopFieldCast n m)
  have h := (((P.isIntertwiningMap_seqCompFrom_chainLevelStep_one (m := m) hi le_rfl).adjoint
    isUnitary_bondTranslationRep isUnitary_bondTranslationRep).comp hT)
  refine ⟨fun g B ↦ congrArg (WithLp.ofLp (p := 2)) ?_⟩
  exact (congrArg (fun z ↦ (L : ℝ) ^ (2 * (n + 1 - i)) • z) (h.isIntertwining g B)).trans
    (map_smul (P.levelBondRep n m (.id _) i g) _ _).symm

/-- **The symbol of `Q_{i → n+1}ᵀ`** (Supplement `S-eq:current-leg`): the adjoint of the symbol of
`Q_{i → n+1}(1)` at the relabelling of the top fields, times the weight of the pairing. -/
def levelCurrentSymbol (n : ℕ) {i : ℕ} (hi : i ≤ n + 1) (p : EuclideanSpace ℝ (Fin 4)) :
    (Fin 4 × Unit → 𝔤ᶜ) →ₗ[ℂ] (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - i))) → 𝔤ᶜ) :=
  (((L : ℝ) ^ (2 * (n + 1 - i)) : ℝ) : ℂ) •
    ((cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - i))))).adjoint
        (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (n + 1))))))
        (P.levelAverageFromSymbol n hi p) ∘ₗ
      LinearMap.funLeft ℂ 𝔤ᶜ
        fun d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (n + 1)))) ↦ (d.1, ()))

/-- **The fibres of `Q_{i → n+1}ᵀ` along the chain** (Supplement `S-sec:symbols`, "Symbols";
`S-eq:current-leg`): `HasFibreSymbol.adjoint` for the symbol of `Q_{i → n+1}(1)`
(`hasFibreSymbol_seqCompFrom_chainLevelStep_one`), at the relabelling of the top fields
(`hasFibreSymbol_complexTopFieldCast`). -/
theorem hasFibreSymbol_levelCurrentField (n : ℕ) {i : ℕ} (hi : i ≤ n + 1) :
    HasFibreSymbol atTop
      (fun m ↦ (FundamentalChart.self
        (Site ((P.chainScales n m).cellNum (n + 1)))).prodSnd (Fin 4))
      (fun m ↦ P.towerBondChart n m i hi)
      (fun m ↦ (fieldForm (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)))).extendHom
        (fieldForm (Fin 4 × Site (P.levelSize n m i)))
        (P.levelCurrentField n m hi).toLinearMap) (P.levelCurrentSymbol n hi) := by
  have hq := P.hasFibreSymbol_seqCompFrom_chainLevelStep_one hi le_rfl
  have hQ (m : ℕ) := (isComplexification_bondTranslationRep
    ((P.towerTranslationHom n m i).comp (AddMonoidHom.id _)) h𝔤).isIntertwiningMap_extendHom
      (isComplexification_bondTranslationRep
        ((P.towerTranslationHom n m (n + 1)).comp (AddMonoidHom.id _)) h𝔤)
      (P.isIntertwiningMap_seqCompFrom_chainLevelStep_one (n := n) (m := m) hi le_rfl)
  have h := (((P.hasFibreSymbol_complexTopFieldCast n).comp
    (hq.adjoint (LieSpace.realForm h𝔤) (LieSpace.realForm h𝔤) (.of_forall hQ))
    (.of_forall fun m ↦ P.isIntertwiningMap_translation_complexTopFieldCast n m)).smul
      (((L : ℝ) ^ (2 * (n + 1 - i)) : ℝ) : ℂ))
  have e (m : ℕ) : (((L : ℝ) ^ (2 * (n + 1 - i)) : ℝ) : ℂ) •
      ((cellForm _).extendHom (cellForm _)
        (LinearMap.adjoint (seqCompFrom (P.chainLevelStep n m 1) hi)) ∘ₗ
        (fieldForm _).extendHom (cellForm _) (P.topFieldCast n m)) =
      (fieldForm (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)))).extendHom
        (fieldForm (Fin 4 × Site (P.levelSize n m i)))
          (P.levelCurrentField n m hi).toLinearMap := by
    refine RealForm.ext_incl (fieldForm _) fun B ↦ ?_
    rw [RealForm.extendHom_incl, LinearMap.smul_apply, LinearMap.comp_apply,
      RealForm.extendHom_incl, RealForm.extendHom_incl, Complex.coe_smul, ← map_smul]
    rfl
  simp only [e] at h
  exact h

variable (n : ℕ) {i : ℕ} (hi : i ≤ n + 1)

theorem continuous_levelCurrentSymbol : Continuous (P.levelCurrentSymbol n hi) := by
  have h := ((RealForm.continuous_adjoint
    (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - i)))))
    (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (n + 1))))))).comp
      (P.continuous_levelAverageFromSymbol hi)).linearMap_comp
    (continuous_const (y := LinearMap.funLeft ℂ 𝔤ᶜ
      fun d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (n + 1)))) ↦ (d.1, ())))
  exact h.const_smul (((L : ℝ) ^ (2 * (n + 1 - i)) : ℝ) : ℂ)

theorem momentumPeriodic_levelCurrentSymbol :
    MomentumPeriodic (P.levelCurrentSymbol n hi) := fun ℓ hℓ p ↦ by
  rw [levelCurrentSymbol, levelCurrentSymbol, P.momentumPeriodic_levelAverageFromSymbol hi ℓ hℓ]

/-- **A Bloch vertex family in the current is a vertex family along `Q_{i → n+1}ᵀ B`** (Supplement
`S-prop:current-terms`(d), `S-eq:vertex-symbols`): the symbols of the vertices at the plane waves
of the top lattice are those at the Bloch waves of the current, read at the symbol of
`Q_{i → n+1}ᵀ` (`IsBlochVertexFamilyOn.comp_field`,
`IsBlochVertexFamilyAlong.isVertexFamilyAlong`). -/
theorem isVertexFamilyAlong_levelCurrentField {D D' V' W' : Type*}
    [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W'] {Y Y' V W : ℕ → Type*}
    [∀ m, AddAction (Site ((P.chainScales n m).cellNum (n + 1))) (Y m)]
    [∀ m, AddAction (Site ((P.chainScales n m).cellNum (n + 1))) (Y' m)]
    [∀ m, NormedAddCommGroup (V m)] [∀ m, NormedSpace ℝ (V m)] [∀ m, NormedAddCommGroup (W m)]
    [∀ m, NormedSpace ℝ (W m)]
    {c : ∀ m, FundamentalChart (Site ((P.chainScales n m).cellNum (n + 1))) D (Y m)}
    {c' : ∀ m, FundamentalChart (Site ((P.chainScales n m).cellNum (n + 1))) D' (Y' m)}
    {e : ∀ m, RealForm (V m) (Y m → V')} {e' : ∀ m, RealForm (W m) (Y' m → W')}
    {ρ : ∀ m, Representation ℝ (Multiplicative (Site ((P.chainScales n m).cellNum (n + 1)))) (V m)}
    {σ : ∀ m, Representation ℝ (Multiplicative (Site ((P.chainScales n m).cellNum (n + 1)))) (W m)}
    {A : ∀ m, Site ((P.chainScales n m).cellNum (n + 1)) →
      (Fin 4 × Site (P.levelSize n m i) → LieSpace G.lieInput_of_compactSpace) → V m →L[ℝ] W m}
    {s : BlochVertexSymbols (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - i)))) 𝔤ᶜ D V' D' W'}
    (h : IsBlochVertexFamilyAlong atTop c c' (fun m ↦ P.towerBondChart n m i hi) e e'
      (fun m ↦ fieldForm (Fin 4 × Site (P.levelSize n m i))) (fun m ↦ P.towerFieldRep n m i)
      ρ σ A s) :
    IsVertexFamilyAlong atTop c c' e e' ρ σ (fun m q B ↦ A m q (P.levelCurrentField n m hi B))
      ((s.compFieldMap (P.levelCurrentSymbol n hi) 0).toVertexSymbols (LieSpace.realForm h𝔤)) := by
  have hf := h.comp_field (isShiftReading_torusSymbolRegularSet _)
    (cz₁ := fun m ↦ (FundamentalChart.self
      (Site ((P.chainScales n m).cellNum (n + 1)))).prodSnd (Fin 4))
    (ez₁ := fun m ↦ fieldForm (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1))))
    (fun _ ↦ RealForm.isComplexification_translation _ _ _)
    (T := fun m ↦ P.levelCurrentField n m hi)
    (fun m ↦ P.isIntertwiningMap_levelCurrentField n m hi)
    (P.hasFibreSymbol_levelCurrentField n hi) (P.momentumPeriodic_levelCurrentSymbol n hi)
    ((P.continuous_levelCurrentSymbol n hi).comp continuous_snd).continuousOn
  exact IsBlochVertexFamilyAlong.isVertexFamilyAlong hf

/-! ### The bounds -/

section Bounds

variable (u : Fin 4 × Unit → G.lieCSubmodule G.lieInput_of_compactSpace)
  (p : EuclideanSpace ℝ (Fin 4))

/-- The values of the field on the cell of the top lattice, which is one point. -/
private def topCell : PiLp 2 fun _ : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (n + 1)))) ↦
    (𝔤ᵣ).WithInner :=
  (𝔤ᵣ).cellEquiv _ fun d ↦ u (d.1, ())

/-- The values of the current on the cell are those of the transpose of the symbol of the
average. -/
private theorem levelCurrentSymbol_eq :
    (fun p b ↦ (𝔤ᵣ).toWithInner (P.levelCurrentSymbol n hi p u b)) =
    fun p ↦ (L : ℝ) ^ (2 * (n + 1 - i)) •
    fun b ↦ ContinuousLinearMap.adjoint ((𝔤ᵣ).cellL 𝔤ᵣ (P.levelAverageFromSymbol n hi p))
      (topCell (G := G) (L := L) n u) b := by
  funext p b
  rw [RealForm.adjoint_cellL]
  rfl

/-- The bounds of the symbol of `Q_{i → n+1}(1)`: the cell of the top lattice is one point, without
a phase. -/
private theorem bounds :
    let S := phaseTwist (0 : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (n + 1)))) → _)
      (fun a : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - i))) ↦ boxPosition _ a.2)
      fun p ↦ (𝔤ᵣ).cellL 𝔤ᵣ (P.levelAverageFromSymbol n hi p)
    DifferentiableAt ℝ S p ∧ ‖PiLp.columnL (S p)‖ ≤ ((L : ℝ) ^ (2 * (n + 1 - i)))⁻¹ ∧
      ∀ v, ‖PiLp.columnL (fderiv ℝ S p v)‖ ≤ ((L : ℝ) ^ (2 * (n + 1 - i)))⁻¹ * 6 * ‖v‖ := by
  have h0 : (fun b : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (n + 1)))) ↦ boxPosition _ b.2) = 0 := by
    funext b
    have hb (μ : Fin 4) : (b.2 μ : ℕ) = 0 := by
      have := (b.2 μ).isLt
      simp only [Nat.sub_self, pow_zero] at this
      omega
    refine ContinuousLinearMap.ext fun q ↦ ?_
    simp [boxPosition, positionDual_apply, hb]
  have h (v) := P.norm_columnL_phaseTwist_levelAverageFromSymbol_le hi le_rfl p v
  simp only [h0, Nat.sub_self, pow_zero, Nat.cast_one, div_one, inv_pow, ← pow_mul,
    ← mul_assoc] at h
  exact ⟨(h 0).1, (h 0).2.1, fun v ↦ (h v).2.2⟩

/-- **The current of a plane wave is bounded by the plane wave** in the norm of the supremum on the
cell, with its derivative in the momentum, uniformly in the levels (Supplement
`S-prop:current-terms`(d)). -/
theorem isBoundedFieldSymbol_levelCurrentSymbol :
    IsBoundedFieldSymbol 𝔤ᵣ 𝔤ᵣ (P.levelCurrentSymbol n hi) 8 := by
  have hL := P.L_pow_pos (2 * (n + 1 - i))
  have hd (u p) := differentiableAt_adjoint_apply_pi (g := topCell (G := G) (L := L) n u)
    (P.bounds n hi p).1
  refine ⟨P.momentumPeriodic_levelCurrentSymbol n hi, P.continuous_levelCurrentSymbol n hi,
    fun u p ↦ ?_, fun u hu p ↦ ?_, fun u hu p ↦ ?_⟩
  · rw [levelCurrentSymbol_eq]
    exact (hd u p).const_smul ((L : ℝ) ^ (2 * (n + 1 - i)))
  · refine (congrArg Norm.norm (congrFun (P.levelCurrentSymbol_eq n hi u) p)).trans_le ?_
    rw [norm_smul, Real.norm_of_nonneg hL.le]
    refine (mul_le_mul_of_nonneg_left (norm_adjoint_apply_pi_le (fun d ↦ hu _)
      (P.bounds n hi p).2.1) hL.le).trans ?_
    rw [mul_inv_cancel₀ hL.ne']
    norm_num
  · have h2 : ∀ a : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - i))),
        ‖boxPosition (L ^ (n + 1 - i)) a.2‖ ≤ 2 := fun a ↦
      (norm_boxPosition_le _ a.2).trans_eq (by
        rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two])
    have hb := P.bounds n hi p
    have h := norm_fderiv_adjoint_apply_pi_le (g := topCell (G := G) (L := L) n u) zero_le_two h2
      (fun d ↦ hu _) hb.1 (by positivity) hb.2.1 hb.2.2
    rw [levelCurrentSymbol_eq, fderiv_fun_const_smul (hd u p) ((L : ℝ) ^ (2 * (n + 1 - i))),
      norm_smul, Real.norm_of_nonneg hL.le]
    refine (mul_le_mul_of_nonneg_left h hL.le).trans_eq ?_
    field_simp
    norm_num

end Bounds

end ZeroCouplingSetting

end CoreLean.WilsonLoop
