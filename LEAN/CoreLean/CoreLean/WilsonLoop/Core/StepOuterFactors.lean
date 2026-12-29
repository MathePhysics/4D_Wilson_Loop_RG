module

public import CoreLean.WilsonLoop.Core.StepGaussian
public import CoreLean.WilsonLoop.Core.StepInnerOuter
public import CoreLean.WilsonLoop.Core.StepTestsPass
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.Add
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.PiSumSplitInl

/-!
# The factors of a step as functions of the outer variable

The proof of `lem:step-term` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, "The change of
variables") writes the variable of the integral of a union `Λ = Λ_{n+1}` as
`A' = A^in + A'^out`, the inner variable on `𝖡^in = 𝖻^*(Λ)` and the outer variable on
`𝖡^out = 𝖻^*(Ω_{n+1}) \ 𝖻^*(Λ)`, and reads the factors of the term, but `χ^{(n)}(Λ)` and `F`, as
functions of the outer variable. (`def:step-operation` splits the field `A = Ψ_{n+1}(A')` in the
same way, `A = A^in + A^out`, with the outer field `A^out`.) This file proves this at the level of
the fields and of their magnitudes, for a union `Λ` in the start of the cascade
(`Core/StepInnerOuter.lean`):

* `Ψ_{n+1}` commutes with the translations by inner fields, and its derivative is invariant under
  them, so that the Jacobian is a function of the outer variable;
* `𝟏_Λ`, `χ^{(n)c}(𝖱)` and `χ'^{loc}_n(S_{n+1})` read the field at outer bonds only
  (`lem:region-cascade`(iii), the remark after `def:step-operation`);
* `χ^{(n)}((Ω^{∼-1}_{n+1} \ 𝖱) \ Λ)` reads inner bonds too, but the product
  `χ^{(n)}((Ω^{∼-1}_{n+1} \ 𝖱) \ Λ) χ^{(n)}(Λ)` does not change when the first factor is read at
  the outer variable (the remark after `def:step-operation`).

## Main definitions

* `Scales.innerOuterFluct`: the sum on `𝖻^*(Ω_{n+1})` of a function on the inner bonds and one on
  the outer bonds, each extended by zero (`extendFluct`): the split `A' = A^in + A'^out` of the
  variable of `lem:step-term`, and the split `A = A^in + A^out` of the field of
  `def:step-operation`.
* `fluctSumEquiv`: for a partition `T = T₁ ⊔ T₂` of bonds, the functions on `T` as the pairs of
  functions on `T₁` and on `T₂`, a continuous linear equivalence which preserves the volume
  (`measurePreserving_fluctSumEquiv`).
* `Label.StepChoice.innerBonds`, `Label.StepChoice.outerBonds`: `𝖡^in` and `𝖡^out` of a step;
  `Label.StepChoice.innerOuterFluct`: `A^in + A'^out` on the bonds of the step;
  `Label.StepChoice.innerOuterEquiv`: the split `(A'^out, A^in) ↦ A^in + A'^out`, which preserves
  the volume.

## Main statements

* `fluctPassProduct_mul_fluctPassProduct_eq_of_le`, `fluctPassProduct_eq_sdiff_mul_of_le`: the
  remark after `def:step-operation`, for magnitudes;
  `CubeSystem.fluctPassProduct_innerOuterFluct_eq_mul`: at the step,
  `χ_t(X)(a) = χ_t(X \ Λ)(a^out) χ_t(Λ)(a)`, for every threshold `t` and every `X ⊇ Λ` (the
  Core's `X` is `Ω^{∼-1} \ 𝖱`).
* `CubeSystem.regionIndicator_innerOuterFluct`, `CubeSystem.fluctFailProduct_innerOuterFluct`,
  `Label.StepChoice.localDeviationProduct_innerOuterFluct`: `𝟏_Λ`, `χ^{(n)c}(𝖱)` and
  `χ'^{loc}_n(S_{n+1})` are functions of the outer variable.
* `boundaryChange_add_of_forall_mem_eq_zero`, `HistoryTests.stepChange_add_extendFluct`:
  `Ψ_{n+1}` commutes with the translations by the fields which vanish on `𝖲`, among them the
  inner fields; `HistoryTests.fderiv_stepChange_add_extendFluct`: its derivative is invariant
  under them; `HistoryTests.stepChange_innerOuterFluct`,
  `HistoryTests.fderiv_stepChange_innerOuterFluct`: the same at `A^in + A'^out`;
  `HistoryTests.stepChange_apply_of_mem_innerBonds`: `Ψ_{n+1}` is the identity at inner bonds.
* `Label.StepChoice.forall_innerOuterFluct_mem_iff`: a bound at every bond of `A^in + A'^out` is
  the bound on `A^in` and on `A'^out` (for `𝒜`, `innerOuterFluct_mem_boundaryDomain_iff`, and for
  the domain of `f`, `innerOuterFluct_mem_fluctDomain_iff`).

## Implementation notes

* The outer part of `A^in + A'^out`, read on the bonds of `T^{(n)}`, is `A'^out` read there
  (`Scales.fluctOnBonds_extendFluct`), a function of the outer variable alone; its magnitudes are
  at most those of `A^in + A'^out` and differ from them only at inner bonds.
* `Ψ_{n+1}` has no differentiability hypothesis in the invariance of its derivative: a map which
  commutes with a translation has an invariant derivative (`fderiv_add_eq_of_forall_add`).
* The remark is stated for every threshold `t`; the Core's is `ϑ_n`.
-/

@[expose] public section

open Finset Function MeasureTheory

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup

variable {N : ℕ}

/-! ### The remark after `def:step-operation` -/

section Remark

variable {C : CubeSystem} {n : ℕ} {hk : n < C.k} {a a' : Fin 4 × Site (C.cellNum n) → ℝ≥0∞}
  {t : ℝ≥0∞} {X Y : Finset (C.s (n + 1) hk).Idx}

/-- **The remark after `def:step-operation`, for magnitudes**: in the product `χ(X) χ(Y)`, the
factor `χ(X)` may be read at magnitudes `a' ≤ a` which differ from `a` only at bonds of the tests
of `Y`. Where `χ(Y)(a) ≠ 0`, these bonds pass at `a`, hence at `a'`. -/
theorem fluctPassProduct_mul_fluctPassProduct_eq_of_le (hle : a' ≤ a)
    (h : ∀ b, a' b ≠ a b → ∃ c ∈ Y, b ∈ deviationBonds n hk c) :
    fluctPassProduct hk t a X * fluctPassProduct hk t a Y =
      fluctPassProduct hk t a' X * fluctPassProduct hk t a Y := by
  rcases eq_or_ne (fluctPassProduct hk t a Y) 0 with hY | hY
  · rw [hY, mul_zero, mul_zero]
  refine congrArg (· * _) (fluctPassProduct_congr fun _ _ b _ ↦ ?_)
  rcases eq_or_ne (a' b) (a b) with hb | hb
  · rw [hb]
  obtain ⟨c, hc, hbc⟩ := h b hb
  have hlt := (le_sup hbc).trans_lt (sharpProduct_ne_zero_iff.1 hY c hc)
  exact iff_of_true hlt ((hle b).trans_lt hlt)

/-- **The remark after `def:step-operation`, for magnitudes**: for `Y ⊆ X`,
`χ(X)(a) = χ(X \ Y)(a') χ(Y)(a)` for magnitudes `a' ≤ a` which differ from `a` only at bonds of
the tests of `Y`. -/
theorem fluctPassProduct_eq_sdiff_mul_of_le (hYX : Y ⊆ X) (hle : a' ≤ a)
    (h : ∀ b, a' b ≠ a b → ∃ c ∈ Y, b ∈ deviationBonds n hk c) :
    fluctPassProduct hk t a X = fluctPassProduct hk t a' (X \ Y) * fluctPassProduct hk t a Y := by
  rw [← fluctPassProduct_mul_fluctPassProduct_eq_of_le hle h]
  exact (prod_sdiff hYX).symm

end Remark

/-! ### The functions on a disjoint union of bonds -/

section Split

variable {G : GaugeGroup N} {hG : G.LieInput} {m : ℕ} {T T₁ T₂ : Finset (Fin 4 × Site m)}

/-- **The bonds of `T = T₁ ⊔ T₂` are the sum of the bonds of `T₁` and of `T₂`**
(`Equiv.Finset.union`). -/
def bondSumEquiv (hd : Disjoint T₁ T₂) (hT : T₁ ∪ T₂ = T) : T₁ ⊕ T₂ ≃ T :=
  (Equiv.Finset.union T₁ T₂ hd).trans (Equiv.subtypeEquivProp (by rw [hT]))

variable (hd : Disjoint T₁ T₂) (hT : T₁ ∪ T₂ = T)

@[simp]
theorem bondSumEquiv_inl (b : T₁) :
    bondSumEquiv hd hT (.inl b) = bondInclusion (union_subset_left hT.subset) b :=
  rfl

@[simp]
theorem bondSumEquiv_inr (b : T₂) :
    bondSumEquiv hd hT (.inr b) = bondInclusion (union_subset_right hT.subset) b :=
  rfl

variable (hG) in
/-- **The functions on `T = T₁ ⊔ T₂` with values in `𝔤` are the pairs of functions on `T₁` and on
`T₂`**: `(A₁, A₂) ↦ A₁ + A₂`, each extended by zero (`fluctSumEquiv_apply`), the inverse of the
splitting `ContinuousLinearEquiv.piSumSplit` along `bondSumEquiv`.  It preserves the volume
(`measurePreserving_fluctSumEquiv`). -/
def fluctSumEquiv : ((T₁ → LieSpace hG) × (T₂ → LieSpace hG)) ≃L[ℝ] (T → LieSpace hG) :=
  (ContinuousLinearEquiv.piSumSplit (bondSumEquiv hd hT) ℝ (LieSpace hG)).symm

/-- `(A₁, A₂) ↦ A₁ + A₂`, each extended by zero. -/
theorem fluctSumEquiv_apply (p : (T₁ → LieSpace hG) × (T₂ → LieSpace hG)) :
    fluctSumEquiv hG hd hT p = extendFluct hG (union_subset_left hT.subset) p.1 +
      extendFluct hG (union_subset_right hT.subset) p.2 := by
  rw [fluctSumEquiv, ContinuousLinearEquiv.piSumSplit_symm_apply_eq_add]
  rfl

@[simp]
theorem fluctSumEquiv_apply_bondInclusion_left (p : (T₁ → LieSpace hG) × (T₂ → LieSpace hG))
    (b : T₁) : fluctSumEquiv hG hd hT p (bondInclusion (union_subset_left hT.subset) b) = p.1 b :=
  Equiv.piSumSplit_symm_apply_inl (e := bondSumEquiv hd hT) p b

@[simp]
theorem fluctSumEquiv_apply_bondInclusion_right (p : (T₁ → LieSpace hG) × (T₂ → LieSpace hG))
    (b : T₂) : fluctSumEquiv hG hd hT p (bondInclusion (union_subset_right hT.subset) b) = p.2 b :=
  Equiv.piSumSplit_symm_apply_inr (e := bondSumEquiv hd hT) p b

/-- **`T₁ ⊔ T₂` splits the functions on `T` with the volumes**: the product of the volumes on the
functions on `T₁` and on `T₂` is carried to the volume on the functions on `T`. -/
theorem measurePreserving_fluctSumEquiv :
    MeasurePreserving (fluctSumEquiv hG hd hT) volume volume :=
  (volume_measurePreserving_piSumSplit (bondSumEquiv hd hT)).symm

/-- **A condition at every bond holds for `A₁ + A₂` if and only if it holds for `A₁` and for
`A₂`**: the sets of the functions with values in a set `s` at every bond, as the domains `𝒜`
(`boundaryDomain`) and `{g ‖A‖_∞ ≤ a}` (`fluctDomain`), are products. -/
theorem forall_fluctSumEquiv_mem_iff {s : Set (LieSpace hG)}
    (p : (T₁ → LieSpace hG) × (T₂ → LieSpace hG)) :
    (∀ b, fluctSumEquiv hG hd hT p b ∈ s) ↔ (∀ b, p.1 b ∈ s) ∧ (∀ b, p.2 b ∈ s) :=
  ContinuousLinearEquiv.forall_piSumSplit_symm_apply_mem_iff p

end Split

/-! ### The field of the inner and outer variables -/

namespace Scales

variable {S : Scales} {n : ℕ} {hn : n + 1 ≤ S.k}
  {T T₁ : Finset (Fin 4 × Site (S.L * S.cellNum (n + 1)))}

/-- Reading a field on the bonds of `T^{(n)}` is additive. -/
theorem fluctOnBonds_add {E : Type*} [AddZeroClass E] (A B : T → E) :
    S.fluctOnBonds n hn T (A + B) = S.fluctOnBonds n hn T A + S.fluctOnBonds n hn T B := by
  simp only [fluctOnBonds_eq_extend, ← extend_add, add_zero]

variable {G : GaugeGroup N} {hG : G.LieInput}

/-- **A field extended by zero from `T₁ ⊆ T`, read on the bonds of `T^{(n)}`, is the field read
there.** -/
@[simp]
theorem fluctOnBonds_extendFluct (h : T₁ ⊆ T) (B : T₁ → LieSpace hG) :
    S.fluctOnBonds n hn T (extendFluct hG h B) = S.fluctOnBonds n hn T₁ B := by
  rw [fluctOnBonds_eq_extend, fluctOnBonds_eq_extend]
  exact ((injective_bondInclusion h).extend_comp
    ((S.unitBond n hn).symm.injective.comp Subtype.val_injective) B 0).symm

variable (S n hn hG) in
/-- **The sum `A^in + A^out` of an inner and an outer function**, for a region `Ω` and a union `Λ`:
`Ain` on `𝖡^in = 𝖻^*(Λ)` and `Aout` on `𝖡^out = 𝖻^*(Ω) \ 𝖻^*(Λ)`, each extended by zero to
`𝖻^*(Ω)`. With `Aout` the outer variable `A'^out`, it is the split `A' = A^in + A'^out` of the
variable of `lem:step-term` (Core, "The change of variables"), at which `𝟏_Λ`, the factors `χ`
and `χ'^{loc}` are read; with `Aout` the restriction of `Ψ_{n+1}(A')` to `𝖡^out`, it is the split
`A = A^in + A^out` of the field of `def:step-operation`, with the outer field `A^out`. -/
def innerOuterFluct (Ω Λ : Finset (Site S.size)) (Ain : S.unitStarBondsIn n hn Ω Λ → LieSpace hG)
    (Aout : S.unitStarBondsOut n hn Ω Λ → LieSpace hG) : S.unitStarBonds n hn Ω → LieSpace hG :=
  extendFluct hG (S.unitStarBondsIn_subset n hn Ω Λ) Ain +
    extendFluct hG (S.unitStarBondsOut_subset n hn Ω Λ) Aout

variable {Ω Λ : Finset (Site S.size)} (Ain : S.unitStarBondsIn n hn Ω Λ → LieSpace hG)
  (Aout : S.unitStarBondsOut n hn Ω Λ → LieSpace hG)

/-- **At an inner bond `A^in + A^out` is `A^in`.** -/
@[simp]
theorem innerOuterFluct_apply_of_mem_in {b : S.unitStarBonds n hn Ω}
    (hb : b.1 ∈ S.unitStarBondsIn n hn Ω Λ) :
    S.innerOuterFluct n hn hG Ω Λ Ain Aout b = Ain ⟨b.1, hb⟩ := by
  rw [innerOuterFluct, Pi.add_apply, extendFluct_apply_of_mem _ _ hb,
    extendFluct_apply_of_notMem _ _
      (disjoint_left.1 (S.disjoint_unitStarBondsIn_unitStarBondsOut n hn Ω Λ) hb), add_zero]

/-- **At an outer bond `A^in + A^out` is `A^out`.** -/
@[simp]
theorem innerOuterFluct_apply_of_mem_out {b : S.unitStarBonds n hn Ω}
    (hb : b.1 ∈ S.unitStarBondsOut n hn Ω Λ) :
    S.innerOuterFluct n hn hG Ω Λ Ain Aout b = Aout ⟨b.1, hb⟩ := by
  rw [innerOuterFluct, Pi.add_apply, extendFluct_apply_of_mem _ _ hb,
    extendFluct_apply_of_notMem _ _
      (disjoint_right.1 (S.disjoint_unitStarBondsIn_unitStarBondsOut n hn Ω Λ) hb), zero_add]

/-- **At an outer bond the fluctuation is the outer variable**: off the bonds with both ends in
`Λ`, `A^in + A^out` read on the bonds of `T^{(n)}` is `A^out` read there. -/
theorem fluctOnBonds_innerOuterFluct_of_notMem {b : Fin 4 × Site (S.cellNum n)}
    (hb : b ∉ S.bondsWithin n (by omega) Λ) :
    S.fluctOnBonds n hn _ (S.innerOuterFluct n hn hG Ω Λ Ain Aout) b =
      S.fluctOnBonds n hn _ Aout b := by
  rw [innerOuterFluct, fluctOnBonds_add, Pi.add_apply, fluctOnBonds_extendFluct,
    fluctOnBonds_extendFluct, fluctOnBonds_of_notMem _ fun h ↦ hb (mem_unitStarBondsIn.1 h).2,
    zero_add]

/-- **At an outer bond the magnitude of the fluctuation is that of the outer variable.** -/
theorem fluctMagnitude_innerOuterFluct_of_notMem (g : ℝ) {b : Fin 4 × Site (S.cellNum n)}
    (hb : b ∉ S.bondsWithin n (by omega) Λ) :
    fluctMagnitude g (S.fluctOnBonds n hn _ (S.innerOuterFluct n hn hG Ω Λ Ain Aout)) b =
      fluctMagnitude g (S.fluctOnBonds n hn _ Aout) b := by
  unfold fluctMagnitude
  rw [fluctOnBonds_innerOuterFluct_of_notMem Ain Aout hb]

/-- **The outer variable vanishes at the inner bonds.** -/
theorem fluctOnBonds_unitStarBondsOut_of_mem {b : Fin 4 × Site (S.cellNum n)}
    (hb : S.unitBond n hn b ∈ S.unitStarBondsIn n hn Ω Λ) : S.fluctOnBonds n hn _ Aout b = 0 :=
  fluctOnBonds_of_notMem _
    (disjoint_left.1 (S.disjoint_unitStarBondsIn_unitStarBondsOut n hn Ω Λ) hb)

/-- **The magnitudes of the outer variable are at most those of the fluctuation.** -/
theorem fluctMagnitude_outer_le_innerOuterFluct (g : ℝ) :
    fluctMagnitude g (S.fluctOnBonds n hn _ Aout) ≤
      fluctMagnitude g (S.fluctOnBonds n hn _ (S.innerOuterFluct n hn hG Ω Λ Ain Aout)) := by
  intro b
  unfold fluctMagnitude
  by_cases hb : S.unitBond n hn b ∈ S.unitStarBondsOut n hn Ω Λ
  · rw [fluctOnBonds_innerOuterFluct_of_notMem Ain Aout (mem_unitStarBondsOut.1 hb).2]
  · simp [fluctOnBonds_of_notMem _ hb]

/-- **The magnitudes of the outer variable differ from those of the fluctuation only at inner
bonds**: bonds of `𝖻^*(Ω)` with both ends in `Λ`. -/
theorem unitBond_mem_unitStarBondsIn_of_fluctMagnitude_ne {g : ℝ}
    {b : Fin 4 × Site (S.cellNum n)}
    (h : fluctMagnitude g (S.fluctOnBonds n hn _ Aout) b ≠
      fluctMagnitude g (S.fluctOnBonds n hn _ (S.innerOuterFluct n hn hG Ω Λ Ain Aout)) b) :
    S.unitBond n hn b ∈ S.unitStarBondsIn n hn Ω Λ := by
  rw [mem_unitStarBondsIn]
  by_contra hb
  refine h ?_
  unfold fluctMagnitude
  by_cases hΛ : b ∈ S.bondsWithin n (by omega) Λ
  · have hT : S.unitBond n hn b ∉ S.unitStarBonds n hn Ω := fun hT ↦
      hb ⟨mem_unitStarBonds.1 hT, hΛ⟩
    rw [fluctOnBonds_of_notMem _ hT,
      fluctOnBonds_of_notMem _ fun hO ↦ hT (S.unitStarBondsOut_subset n hn Ω Λ hO)]
  · rw [fluctOnBonds_innerOuterFluct_of_notMem Ain Aout hΛ]

end Scales

/-! ### The inner and outer variables of a step -/

namespace Label.StepChoice

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {hk : n < C.k} (σ : ℓ.StepChoice hk)
  {G : GaugeGroup N} (hG : G.LieInput) (Λ : Finset (C.r (n + 1) hk).Idx)

/-- **The inner bonds `𝖡^in = 𝖻^*(Λ)` of a step** (Core, `def:step-operation`), for a union `Λ` of
cubes of `𝗋_{n+1}`: the bonds of `𝖻^*(Ω_{n+1})` with both ends in `Λ`
(`Scales.unitStarBondsIn`). -/
abbrev innerBonds : Finset (Fin 4 × Site (C.L * C.cellNum (n + 1))) :=
  C.unitStarBondsIn n hk ((C.r (n + 1) hk).unionSites σ.region) ((C.r (n + 1) hk).unionSites Λ)

/-- **The outer bonds `𝖡^out = 𝖻^*(Ω_{n+1}) \ 𝖻^*(Λ)` of a step** (Core, `def:step-operation`,
`def:component-weight`; `Scales.unitStarBondsOut`). -/
abbrev outerBonds : Finset (Fin 4 × Site (C.L * C.cellNum (n + 1))) :=
  C.unitStarBondsOut n hk ((C.r (n + 1) hk).unionSites σ.region) ((C.r (n + 1) hk).unionSites Λ)

theorem innerBonds_subset_stepUnitBonds : σ.innerBonds Λ ⊆ ℓ.stepUnitBonds σ :=
  C.unitStarBondsIn_subset n hk _ _

theorem outerBonds_subset_stepUnitBonds : σ.outerBonds Λ ⊆ ℓ.stepUnitBonds σ :=
  C.unitStarBondsOut_subset n hk _ _

theorem disjoint_outerBonds_innerBonds : Disjoint (σ.outerBonds Λ) (σ.innerBonds Λ) :=
  (C.disjoint_unitStarBondsIn_unitStarBondsOut n hk _ _).symm

/-- **`𝖻^*(Ω_{n+1}) = 𝖡^out ⊔ 𝖡^in`.** -/
theorem outerBonds_union_innerBonds : σ.outerBonds Λ ∪ σ.innerBonds Λ = ℓ.stepUnitBonds σ := by
  rw [union_comm]
  exact C.unitStarBondsIn_union_unitStarBondsOut n hk _ _

/-- **The variable `A' = A^in + A'^out` of a step** (Core, the proof of `lem:step-term`, "The
change of variables"): an inner function on `𝖡^in` and an outer function on `𝖡^out`, each
extended by zero to `𝖻^*(Ω_{n+1})`; `Scales.innerOuterFluct` at the step, with the type of the
variables of `Ψ_{n+1}` (`Label.stepUnitBonds`). -/
def innerOuterFluct (Ain : σ.innerBonds Λ → LieSpace hG) (Aout : σ.outerBonds Λ → LieSpace hG) :
    ℓ.stepUnitBonds σ → LieSpace hG :=
  extendFluct hG (σ.innerBonds_subset_stepUnitBonds Λ) Ain +
    extendFluct hG (σ.outerBonds_subset_stepUnitBonds Λ) Aout

/-- **The split `𝖻^*(Ω_{n+1}) = 𝖡^out ⊔ 𝖡^in` of the variables of a step**, a continuous linear
equivalence which preserves the volume (`measurePreserving_innerOuterEquiv`):
`(A'^out, A^in) ↦ A^in + A'^out` (`innerOuterEquiv_apply`).  The outer variable comes first, so
that Fubini's theorem (`MeasureTheory.setIntegral_prod`) integrates over `A^in` first and over
`A'^out` last, as the Core does. -/
def innerOuterEquiv :
    ((σ.outerBonds Λ → LieSpace hG) × (σ.innerBonds Λ → LieSpace hG)) ≃L[ℝ]
      (ℓ.stepUnitBonds σ → LieSpace hG) :=
  fluctSumEquiv hG (σ.disjoint_outerBonds_innerBonds Λ) (σ.outerBonds_union_innerBonds Λ)

variable {hG Λ}

theorem innerOuterEquiv_apply
    (p : (σ.outerBonds Λ → LieSpace hG) × (σ.innerBonds Λ → LieSpace hG)) :
    σ.innerOuterEquiv hG Λ p = σ.innerOuterFluct hG Λ p.2 p.1 := by
  rw [innerOuterEquiv, fluctSumEquiv_apply, innerOuterFluct]
  exact add_comm _ _

theorem measurePreserving_innerOuterEquiv :
    MeasurePreserving (σ.innerOuterEquiv hG Λ) volume volume :=
  measurePreserving_fluctSumEquiv ..

/-- **`A^in + A'^out` is `Scales.innerOuterFluct`**, read with the type of the bonds of the
region. -/
theorem innerOuterFluct_eq (Ain : σ.innerBonds Λ → LieSpace hG)
    (Aout : σ.outerBonds Λ → LieSpace hG) :
    σ.innerOuterFluct hG Λ Ain Aout = C.innerOuterFluct n hk hG _ _ Ain Aout :=
  rfl

@[simp]
theorem innerOuterFluct_zero_left (Aout : σ.outerBonds Λ → LieSpace hG) :
    σ.innerOuterFluct hG Λ 0 Aout = extendFluct hG (σ.outerBonds_subset_stepUnitBonds Λ) Aout := by
  rw [innerOuterFluct, map_zero, zero_add]

/-- **A condition at every bond holds for `A^in + A'^out` if and only if it holds for `A^in` and
for `A'^out`**: for the sets `𝒜` (`boundaryDomain`), `{g ‖A‖_∞ ≤ a}` (`fluctDomain`) and the ball
`g ‖A'‖_∞ < 1/64` of `𝒜'` (`forall_fluctSumEquiv_mem_iff`). -/
theorem forall_innerOuterFluct_mem_iff {s : Set (LieSpace hG)} {Ain : σ.innerBonds Λ → LieSpace hG}
    {Aout : σ.outerBonds Λ → LieSpace hG} :
    (∀ b, σ.innerOuterFluct hG Λ Ain Aout b ∈ s) ↔ (∀ b, Ain b ∈ s) ∧ (∀ b, Aout b ∈ s) := by
  rw [← and_comm, ← forall_fluctSumEquiv_mem_iff (σ.disjoint_outerBonds_innerBonds Λ)
    (σ.outerBonds_union_innerBonds Λ) (Aout, Ain)]
  exact forall_congr' fun b ↦ by rw [← innerOuterEquiv, innerOuterEquiv_apply]

theorem innerOuterFluct_mem_boundaryDomain_iff {g : ℝ} {Ain : σ.innerBonds Λ → LieSpace hG}
    {Aout : σ.outerBonds Λ → LieSpace hG} :
    σ.innerOuterFluct hG Λ Ain Aout ∈ boundaryDomain g ↔
      Ain ∈ boundaryDomain g ∧ Aout ∈ boundaryDomain g :=
  σ.forall_innerOuterFluct_mem_iff (s := {x | g * ‖LieSpace.val x‖ < 1 / 160})

theorem innerOuterFluct_mem_fluctDomain_iff {g a : ℝ} {Ain : σ.innerBonds Λ → LieSpace hG}
    {Aout : σ.outerBonds Λ → LieSpace hG} :
    σ.innerOuterFluct hG Λ Ain Aout ∈ fluctDomain hG g a ↔
      Ain ∈ fluctDomain hG g a ∧ Aout ∈ fluctDomain hG g a :=
  σ.forall_innerOuterFluct_mem_iff (s := {x | g * ‖LieSpace.val x‖ ≤ a})

end Label.StepChoice

/-! ### The factors as functions of the outer variable -/

namespace CubeSystem

variable {C : CubeSystem} {n : ℕ} {hk : n < C.k} {Ω Λ : Finset (C.r (n + 1) hk).Idx}
  {R : Finset (C.s (n + 1) hk).Idx} {G : GaugeGroup N} {hG : G.LieInput}
  (Ain : C.unitStarBondsIn n hk ((C.r (n + 1) hk).unionSites Ω) ((C.r (n + 1) hk).unionSites Λ) →
    LieSpace hG)
  (Aout : C.unitStarBondsOut n hk ((C.r (n + 1) hk).unionSites Ω)
    ((C.r (n + 1) hk).unionSites Λ) → LieSpace hG) (g : ℝ) (t : ℝ≥0∞)

/-- **The remark after `def:step-operation`**: for a set `X` of cubes of `𝗌_{n+1}` which contains
the cubes of `Λ` and a threshold `t`, `χ_t(X)` at the fluctuation `A^in + A^out` is `χ_t(X \ Λ)`
at the outer variable times `χ_t(Λ)` at the fluctuation: the factors of the cubes outside `Λ` may
be read at the outer bonds only.  The Core's set is `X = Ω^{∼-1}_{n+1} \ 𝖱`, which contains the
cubes of a union `Λ` in the start of the cascade (`refine_subset_innerCubes_sdiff`), and its
threshold is `t = ϑ_n`. -/
theorem fluctPassProduct_innerOuterFluct_eq_mul {X : Finset (C.s (n + 1) hk).Idx}
    (hX : refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ ⊆ X) :
    fluctPassProduct hk t
        (fluctMagnitude g (C.fluctOnBonds n hk _ (C.innerOuterFluct n hk hG _ _ Ain Aout))) X =
      fluctPassProduct hk t (fluctMagnitude g (C.fluctOnBonds n hk _ Aout))
          (X \ CubeGrid.refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ) *
        fluctPassProduct hk t
          (fluctMagnitude g (C.fluctOnBonds n hk _ (C.innerOuterFluct n hk hG _ _ Ain Aout)))
          (refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ) :=
  fluctPassProduct_eq_sdiff_mul_of_le hX
    (Scales.fluctMagnitude_outer_le_innerOuterFluct Ain Aout g) fun _ hb ↦
      have h := Scales.mem_unitStarBondsIn.1
        (Scales.unitBond_mem_unitStarBondsIn_of_fluctMagnitude_ne Ain Aout hb)
      exists_mem_refine_mem_deviationBonds h.1 h.2

/-- **`𝟏_Λ` is a function of the outer variable** (Core, the remark after `def:step-operation`, by
`lem:region-cascade`(iii)). -/
theorem regionIndicator_innerOuterFluct :
    C.regionIndicator hk Ω R t Λ
        (fluctMagnitude g (C.fluctOnBonds n hk _ (C.innerOuterFluct n hk hG _ _ Ain Aout))) =
      C.regionIndicator hk Ω R t Λ (fluctMagnitude g (C.fluctOnBonds n hk _ Aout)) := by
  unfold regionIndicator
  exact if_congr (cascadeRegion_failingBonds_eq_iff_of_eqOn fun b _ hb ↦
    Scales.fluctMagnitude_innerOuterFluct_of_notMem Ain Aout g hb) rfl rfl

/-- **`χ^{(n)c}_t(𝖱)` is a function of the outer variable**, for a union `Λ` in the start of the
cascade: the tests of the cubes of `𝖱` read no inner bond, since `Λ` touches no cube of `𝖱'`. -/
theorem fluctFailProduct_innerOuterFluct (hΛ : Λ ⊆ C.cascadeStart hk Ω R) :
    fluctFailProduct hk t
        (fluctMagnitude g (C.fluctOnBonds n hk _ (C.innerOuterFluct n hk hG _ _ Ain Aout))) R =
      fluctFailProduct hk t (fluctMagnitude g (C.fluctOnBonds n hk _ Aout)) R :=
  fluctFailProduct_congr fun c hc b hb ↦ by
    rw [Scales.fluctMagnitude_innerOuterFluct_of_notMem Ain Aout g
      (notMem_bondsWithin_of_mem_deviationBonds
        (disjoint_cascadeStart_enlarge_meet.symm.mono (enlarge_mono (singleton_subset_iff.2
          (cover_subset_meet _ (mem_cover.2 ⟨c, hc, rfl⟩)))) hΛ) hb)]

end CubeSystem

namespace Label.StepChoice

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {hk : n < C.k} (σ : ℓ.StepChoice hk)
  {Λ : Finset (C.r (n + 1) hk).Idx} {G : GaugeGroup N} {hG : G.LieInput}

/-- **`χ'^{loc}_n(S_{n+1})` is a function of the outer variable** (Core, `def:step-operation`, the
proof of `lem:step-term`: "`χ'^{loc}_n(S_{n+1})` … are functions of the outer variable"), for a
union `Λ` in the start of the cascade: the local tests of `def:boundary-field`(v) of the cubes of
`S_{n+1}` read the field on `S_{n+1}^{∼2}`, which shares no site with `Λ`. -/
theorem localDeviationProduct_innerOuterFluct (hΛ : Λ ⊆ C.cascadeStart hk σ.region σ.R)
    (Ain : σ.innerBonds Λ → LieSpace hG) (Aout : σ.outerBonds Λ → LieSpace hG)
    (κ : ℝ) (ϑ : ℝ≥0∞) (g : ℝ) (VY : GField G (C.cellNum n))
    (Vref : (C.s (n + 1) hk).Idx → GField G (C.cellNum n)) :
    localDeviationProduct hk κ ϑ g
        (C.fluctOnBonds n hk _ (σ.innerOuterFluct hG Λ Ain Aout)) VY Vref
        ((C.s (n + 1) hk).inner σ.newS) =
      localDeviationProduct hk κ ϑ g (C.fluctOnBonds n hk _ Aout) VY Vref
        ((C.s (n + 1) hk).inner σ.newS) :=
  localDeviationProduct_congr fun c hc _ hb ↦ Scales.fluctOnBonds_innerOuterFluct_of_notMem Ain
    Aout (CubeSystem.notMem_bondsWithin_of_mem_deviationBonds
      ((σ.disjoint_enlarge_cover_inner_newS hΛ).mono_left
        (enlarge_mono (singleton_subset_iff.2 (mem_cover.2 ⟨c, hc, rfl⟩)))) hb)

end Label.StepChoice

/-! ### `Ψ_{n+1}` and the inner variable -/

section BoundaryChange

variable {G : GaugeGroup N} {hG : G.LieInput} {β : Type*} {g ϑ : ℝ} {Sb Tb : Set β}
  {H : β → LieSpace hG}

/-- **`Ψ_{n+1}` commutes with the translations by the fields which vanish on `𝖲`**: it acts on the
variable of each bond separately, as the identity off `𝖲`. -/
theorem boundaryChange_add_of_forall_mem_eq_zero {v : β → LieSpace hG} (hv : ∀ b ∈ Sb, v b = 0)
    (A : β → LieSpace hG) :
    boundaryChange g ϑ Sb Tb H (A + v) = boundaryChange g ϑ Sb Tb H A + v := by
  funext b
  by_cases hb : b ∈ Sb
  · simp only [boundaryChange_apply, Pi.add_apply, hv b hb, add_zero]
  · rw [Pi.add_apply, boundaryChange_apply_of_notMem hb, boundaryChange_apply_of_notMem hb,
      Pi.add_apply]

end BoundaryChange

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (H : HistoryTests C G)
  (P : BoundaryParams C G) {n : ℕ} {ℓ : Label C n} {hk : n < C.k} (σ : ℓ.StepChoice hk)
  (hLR : 27 < 8 * C.L * C.R (n + 1)) (W : Finset (Site C.size)) (V : Data G C.toScales)
  (Vn : GField G (C.cellNum n)) (g : ℝ) {Λ : Finset (C.r (n + 1) hk).Idx}

/-- **`Ψ_{n+1}` is the identity at the inner bonds** (Core, `def:step-operation`: the bonds of `𝖲`,
the only ones which `Ψ_{n+1}` changes, are outer bonds), for a union `Λ` in the start of the
cascade. -/
theorem stepChange_apply_of_mem_innerBonds (hΛ : Λ ⊆ C.cascadeStart hk σ.region σ.R)
    (A' : ℓ.stepUnitBonds σ → LieSpace P.hG) {u : ℓ.stepUnitBonds σ} (hu : u.1 ∈ σ.innerBonds Λ) :
    H.stepChange P ℓ σ hLR W V Vn g A' u = A' u := by
  rw [stepChange, Scales.stepBoundaryChange]
  refine boundaryChange_apply_of_notMem fun hS ↦ ?_
  have hout := Label.unitBond_mem_unitStarBondsOut_of_mem_stepBoundaryBonds σ hLR hΛ hS
  rw [Scales.unitBond_bondOfUnitBond] at hout
  exact disjoint_left.1 (C.disjoint_unitStarBondsIn_unitStarBondsOut n hk _ _) hu hout

/-- **`Ψ_{n+1}` commutes with the translations by the inner fields** (Core, `def:step-operation`:
`Ψ_{n+1}` acts on the outer variable): for a union `Λ` in the start of the cascade and a field `v`
on `𝖡^in = 𝖻^*(Λ)`, extended by zero, `Ψ_{n+1}(A' + v) = Ψ_{n+1}(A') + v`, since `𝖲 ⊆ 𝖡^out`. -/
theorem stepChange_add_extendFluct (hΛ : Λ ⊆ C.cascadeStart hk σ.region σ.R)
    (A' : ℓ.stepUnitBonds σ → LieSpace P.hG) (v : σ.innerBonds Λ → LieSpace P.hG) :
    H.stepChange P ℓ σ hLR W V Vn g
        (A' + extendFluct P.hG (σ.innerBonds_subset_stepUnitBonds Λ) v) =
      H.stepChange P ℓ σ hLR W V Vn g A' +
        extendFluct P.hG (σ.innerBonds_subset_stepUnitBonds Λ) v := by
  refine boundaryChange_add_of_forall_mem_eq_zero (fun u hu ↦ ?_) A'
  have hout := Label.unitBond_mem_unitStarBondsOut_of_mem_stepBoundaryBonds σ hLR hΛ hu
  rw [Scales.unitBond_bondOfUnitBond] at hout
  exact extendFluct_apply_of_notMem _ _ fun hin ↦
    disjoint_left.1 (C.disjoint_unitStarBondsIn_unitStarBondsOut n hk _ _) hin hout

/-- **The derivative of `Ψ_{n+1}` is invariant under the translations by the inner fields**, so
that the Jacobian `|det DΨ_{n+1}(A')|` is a function of the outer variable (Core, the proof of
`lem:step-term`, "The change of variables"); no differentiability is needed
(`fderiv_add_eq_of_forall_add`). -/
theorem fderiv_stepChange_add_extendFluct (hΛ : Λ ⊆ C.cascadeStart hk σ.region σ.R)
    (A' : ℓ.stepUnitBonds σ → LieSpace P.hG) (v : σ.innerBonds Λ → LieSpace P.hG) :
    fderiv ℝ (H.stepChange P ℓ σ hLR W V Vn g)
        (A' + extendFluct P.hG (σ.innerBonds_subset_stepUnitBonds Λ) v) =
      fderiv ℝ (H.stepChange P ℓ σ hLR W V Vn g) A' :=
  fderiv_add_eq_of_forall_add (fun A ↦ H.stepChange_add_extendFluct P σ hLR W V Vn g hΛ A v) A'

variable (Ain : σ.innerBonds Λ → LieSpace P.hG) (Aout : σ.outerBonds Λ → LieSpace P.hG)

/-- **`Ψ_{n+1}` at `A' = A^in + A'^out` is `Ψ_{n+1}(A'^out) + A^in`**, for a union `Λ` in the start
of the cascade (Core, the proof of `lem:step-term`, "The change of variables"). -/
theorem stepChange_innerOuterFluct (hΛ : Λ ⊆ C.cascadeStart hk σ.region σ.R) :
    H.stepChange P ℓ σ hLR W V Vn g (σ.innerOuterFluct P.hG Λ Ain Aout) =
      H.stepChange P ℓ σ hLR W V Vn g
          (extendFluct P.hG (σ.outerBonds_subset_stepUnitBonds Λ) Aout) +
        extendFluct P.hG (σ.innerBonds_subset_stepUnitBonds Λ) Ain := by
  rw [Label.StepChoice.innerOuterFluct, add_comm (extendFluct P.hG _ Ain)]
  exact H.stepChange_add_extendFluct P σ hLR W V Vn g hΛ _ Ain

/-- **The derivative of `Ψ_{n+1}` at `A' = A^in + A'^out` is its derivative at `A'^out`**, for a
union `Λ` in the start of the cascade: the Jacobian `|det DΨ_{n+1}(A')|` is a function of the outer
variable (Core, the proof of `lem:step-term`, "The change of variables"). -/
theorem fderiv_stepChange_innerOuterFluct (hΛ : Λ ⊆ C.cascadeStart hk σ.region σ.R) :
    fderiv ℝ (H.stepChange P ℓ σ hLR W V Vn g) (σ.innerOuterFluct P.hG Λ Ain Aout) =
      fderiv ℝ (H.stepChange P ℓ σ hLR W V Vn g)
        (extendFluct P.hG (σ.outerBonds_subset_stepUnitBonds Λ) Aout) := by
  rw [Label.StepChoice.innerOuterFluct, add_comm (extendFluct P.hG _ Ain)]
  exact H.fderiv_stepChange_add_extendFluct P σ hLR W V Vn g hΛ _ Ain

end HistoryTests

end WilsonLoop

end CoreLean
