module

public import CoreLean.WilsonLoop.Core.StepWalksResolventIntegral
public import CoreLean.WilsonLoop.Core.WalkTermFamilyProduct
public import CoreLean.WilsonLoop.ForMathlib.Algebra.Ring.CornerInverse
public import CoreLean.BlockInverseInst
public import CoreLean.LocalUnitsProof
public import CoreLean.ParametrixIII
public import CoreLean.UnitInverseIV10

/-!
# The family of the identity, and the resolvents of a step for large `x`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proofs of `lem:square-root-walks` and
`lem:logarithm-walks`, "The identity" and "Large `x`": for `x ≥ γ_r` the resolvent
`(x + Γ_S(𝐔, 𝐉))^{-1}` is expanded by Neumann series in the families `(Γ_ι)` of `Γ^0 = Γ_S(𝐔, 0)`
(`lem:unit-form-walks`(i)) and `(Γ'_κ)` of `Γ^J = Γ_S(𝐔, 𝐉) - Γ^0` (`lem:unit-second-entry`(ii)),
with the family of the identity `(h̄²_□)` on the functions on `S`:
`(x + Γ^0)^{-1} = x^{-1} + x^{-1}((I + x^{-1}Γ^0)^{-1} - I)` and
`(x + Γ_S(𝐔, 𝐉))^{-1} = (x + Γ^0)^{-1} + (x + Γ^0)^{-1}((I + Γ^J(x + Γ^0)^{-1})^{-1} - I)`.

## Main definitions

* `CoreLean.WilsonLoop.unitDataFamily`: the family of the identity on the data on a set of bonds,
  the terms `1_S h̄²_□` with the walks `((□, 0))` and the numbers `1`; `unitStepFamily` on the
  bonds of `S ⊆ 𝖻^*(𝒪)` of a step.

## Main statements

* `unitDataFamily_isFamily`, `unitDataFamily_isExpansion`: the family of the identity is a family
  with the constants `(1, 0, δ)` for every `δ ≥ 0`, and an expansion of `1_S`;
  `isDataFamilyOn_unitStepFamily`: it is a family on the data on `S`.
* `ContinuousLinearMap.IsInverseOn.of_isCornerInverse`: an inverse in the corner of `1_S` of the
  ring of operators (`IsCornerInverse`) which maps `V` to `V` is an inverse on `V`.
* `IsShiftedResolventWalksOn.unshift`: the union of a family of the resolvents less `c(x)1_S` and
  the family of the identity multiplied by `c(x)` is a family of the resolvents.

## References

* Core, `def:walk-expansion`, `lem:block-walks`, `lem:walk-expansion-product`,
  `lem:unit-form-walks`, `lem:unit-second-entry`, `lem:square-root-walks`, `lem:logarithm-walks`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Set

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies RetainedUnit
  MultiscaleAverages ContinuousLinearMap BlockFormDirichlet.LayerBump

/-! ### The family of the identity -/

section Unit

variable {N : ℕ} [NeZero N] {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R}
  {ΩD : Set (Tor (ellT T.L T.mT))}

variable (hD : GridDirichlet T hM hR ΩD) (RW : ℕ) (Sbs : Set (LBond T)) in
/-- **The family of the identity on the data on a set of bonds** (Core, the proofs of
`lem:square-root-walks` and `lem:logarithm-walks`, "The identity"): the terms `1_S h̄²_□`, the
multiplication by the squares of the functions `h̄_□` of the cubes `□` of the Dirichlet domain
(`lem:block-walks`) on the data on the bonds of `S`, with the walks `((□, 0))` and the numbers
`1`. -/
@[simps Idx walk bound]
def unitDataFamily : DataFamily hD RW N where
  Idx := DCube hD
  walk := walkZ hD RW
  bound _ := 1
  term q _ := (restrBonds Sbs).comp (hMul fun c ↦ hWDir T hM hR hD q.1 (cm c) ^ 2)

variable {hD : GridDirichlet T hM hR ΩD} {RW : ℕ} {Sbs : Set (LBond T)}

omit [NeZero N] in
/-- The condition `L ≤ R L^{m_M}` of upstream's families of one cube (`oneCube_family_self`), from
`12 L ≤ R`. -/
theorem _root_.CoreLean.Lattices.SeqDom.L_le_R_mul_pow (T : SeqDom) (hR : 12 * T.L ≤ T.R) :
    T.L ≤ T.R * T.L ^ T.mM :=
  calc T.L ≤ 12 * T.L := by omega
    _ ≤ T.R := hR
    _ ≤ T.R * T.L ^ T.mM := Nat.le_mul_of_pos_right _ (pow_pos T.Lpos _)

open Classical in
@[simp]
theorem unitDataFamily_term_apply (q : (unitDataFamily hD RW Sbs).Idx) (Φ : Quad T N)
    (f : LBond T → Matrix (Fin N) (Fin N) ℂ) (c : LBond T) :
    (unitDataFamily hD RW Sbs).term q Φ f c =
      if c ∈ Sbs then ((hWDir T hM hR hD q.1 (cm c) ^ 2 : ℝ) : ℂ) • f c else 0 := by
  simp [unitDataFamily, restr_apply, hMul_apply]

/-- **The family of the identity is a family of walk terms** (Core, "The identity"), on every
family of local domains, with the constants `(1, 0, δ)` for every rate `δ ≥ 0`: the output of
`1_S h̄²_□` vanishes off the bonds with first ends in `□̃⁴` and depends on the input there,
`[1_S h̄²_□ f]_y ≤ [f]_y`, the terms do not depend on the quadruple and commute with the adjoint
action, and each walk `((□, 0))` is the walk of one term. -/
theorem unitDataFamily_isFamily (G : GaugeGroup N)
    (𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)) {δ : ℝ} (hδ : 0 ≤ δ) :
    (unitDataFamily hD RW Sbs).IsFamily G (dataKind T) (dataKind T) 𝔔 1 0 δ := by
  classical
  refine oneCube_family_self (dataKind T) (dataKind T) 𝔔 Subtype.val Subtype.val_injective
    (walkZ hD RW) (fun _ ↦ rfl) _ zero_le_one 0 hδ (dataKind_blk_nonneg T)
    (fun q Φ _ f ↦ ?_) (fun q Φ _ f y hy ↦ ?_) (fun q Φ _ f y hy ↦ ?_) (fun _ _ _ _ ↦ rfl)
    (fun _ _ _ _ ↦ analyticAt_const) (fun q Φ u hu _ _ f ↦ ?_)
  all_goals simp only [unitDataFamily, ContinuousLinearMap.coe_comp, Function.comp_apply]
  · -- the term reads its input on `□̃⁴`
    ext c : 1
    simp only [restr_apply, hMul_apply, dataKind]
    by_cases hc : initialFine T c ∈ enl q.1 4
    · simp [hc]
    · have h0 : hWDir T hM hR hD q.1 (cm c) = 0 := hWDir_zero_of_not_mem hD hc
      simp [h0]
  · -- it vanishes off `□̃⁴`
    refine le_antisymm (dataKind_blk_le T Φ.U _ y (fun c hc ↦ ?_) le_rfl)
      (dataKind_blk_nonneg T Φ.U _ y)
    have hcy : cm c = y.1 := by
      rw [← hc]
      exact (layerInitialCenter_val T (T.L_le_R_mul_pow hR) c).symm
    have h0 : hWDir T hM hR hD q.1 (cm c) = 0 := hWDir_zero_of_not_mem hD (hcy ▸ hy)
    simp [restr_apply, hMul_apply, h0]
  · -- the pointwise bound `[1_S h̄²_□ f]_y ≤ [f]_y`
    refine dataKind_blk_le T Φ.U _ y (fun c hc ↦ ?_) (by
      simpa using dataKind_blk_nonneg T Φ.U f y)
    have hh : 0 ≤ hWDir T hM hR hD q.1 (cm c) ∧ hWDir T hM hR hD q.1 (cm c) ≤ 1 :=
      (toDomainsDirichlet T hM hR hD).pu_mem q.1 (WalkBridge.lift T (cm c))
    have hh2 : hWDir T hM hR hD q.1 (cm c) ^ 2 ≤ 1 := by nlinarith [hh.1, hh.2]
    have hle : ‖restrBonds Sbs (hMul (fun c ↦ hWDir T hM hR hD q.1 (cm c) ^ 2) f) c‖ ≤ ‖f c‖ := by
      rw [restr_apply, hMul_apply]
      split_ifs
      · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
        exact mul_le_of_le_one_left (norm_nonneg _) hh2
      · simp
    simpa using hle.trans (le_dataKind_blk T Φ.U f hc)
  · -- covariance
    ext c : 1
    simp only [restr_apply, hMul_apply, dataKind]
    split_ifs
    · rw [Ad_smul]
    · simp [Ad]

/-- **The family of the identity is an expansion of `1_S`** (Core, "The identity":
`Σ_□ h̄²_□ = 1` on `S`), at every quadruple, if the first ends of the bonds of `S` lie in the
Dirichlet domain. -/
theorem unitDataFamily_isExpansion (hS : ∀ c ∈ Sbs, T.ef (cm c) ∈ ΩD) (Φ : Quad T N) :
    (unitDataFamily hD RW Sbs).IsExpansion Φ (restrBonds Sbs) := by
  classical
  intro f
  change HasSum (fun q : DCube hD ↦ (unitDataFamily hD RW Sbs).term q Φ f) (restrBonds Sbs f)
  convert hasSum_fintype (fun q : DCube hD ↦ (unitDataFamily hD RW Sbs).term q Φ f) using 1
  ext c : 1
  rw [Finset.sum_apply]
  simp only [unitDataFamily, ContinuousLinearMap.coe_comp, Function.comp_apply, restr_apply,
    hMul_apply]
  split_ifs with hc
  · rw [← Finset.sum_smul, ← Complex.ofReal_sum, hWDir_sum_D hD (hS c hc), Complex.ofReal_one,
      one_smul]
  · simp

/-- The family of the identity is compressed by `1_S`. -/
theorem unitDataFamily_isCompressedBy :
    (unitDataFamily (N := N) hD RW Sbs).IsCompressedBy (restrBonds Sbs) (restrBonds Sbs) := by
  classical
  refine fun q Φ ↦ ⟨?_, ?_⟩ <;> ext f c : 2 <;>
    simp only [ContinuousLinearMap.comp_apply, unitDataFamily_term_apply, restr_apply] <;>
    split_ifs <;> simp_all

/-- The family of the identity maps the data with values in `𝔤^c` to such data. -/
theorem unitDataFamily_mapsToOn {G : GaugeGroup N} (hG : G.LieInput)
    (𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)) :
    (unitDataFamily hD RW Sbs).MapsToOn 𝔔 (lieCData hG T : Set _) (lieCData hG T : Set _) := by
  classical
  intro q Φ _ f hf
  refine mem_lieCData.2 fun c ↦ ?_
  rw [unitDataFamily_term_apply]
  split_ifs
  · exact (G.lieCSubmodule hG).smul_mem _ (mem_lieCData.1 hf c)
  · exact (G.lieCSubmodule hG).zero_mem

omit [NeZero N] in
/-- The terms of the family of the identity do not depend on the quadruple
(`lem:second-entry`(i)). -/
theorem unitDataFamily_isPairFunction {G : GaugeGroup N}
    (𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)) :
    (unitDataFamily hD RW Sbs).IsPairFunction G 𝔔 :=
  fun _ _ _ _ _ _ _ _ ↦ rfl

end Unit

/-! ### Inverses in a corner of the operators -/

/-- **An inverse in the corner of `R` of the ring of operators is an inverse on `V`**
(`ContinuousLinearMap.IsInverseOn`) if it maps `V` to `V`. -/
theorem _root_.ContinuousLinearMap.IsInverseOn.of_isCornerInverse {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {R A X : E →L[𝕜] E} {V : Set E}
    (h : IsCornerInverse R A X) (hV : Set.MapsTo X V V) : IsInverseOn R V A X :=
  .of_comp_eq' h.right_inv h.left_inv h.mul_idem h.idem_mul hV

/-! ### The families on the data on `S` -/

section Step

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {n mw : ℕ}
  {hmw : mw ≤ S.mM} {hC : RetainedBaseCells (oldSeq S n) mw}
  {hM : 12 ≤ (retainedBaseReblock (oldSeq S n) mw hmw hC).L ^
    (retainedBaseReblock (oldSeq S n) mw hmw hC).mM}
  {hR : 12 * (retainedBaseReblock (oldSeq S n) mw hmw hC).L ≤
    (retainedBaseReblock (oldSeq S n) mw hmw hC).R}
  {hD : GridDirichlet (retainedBaseReblock (oldSeq S n) mw hmw hC) hM hR Set.univ} {RW : ℕ}
  {Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))}
  {𝔔 : DomFamily (S := retainedBaseReblock (oldSeq S n) mw hmw hC) (hM := hM) (hR := hR)
    (N := N)} {aw rM : ℝ}

variable (hD RW Sb) in
/-- **The family of the identity `1_S` of a step** (Core, the proofs of `lem:square-root-walks`
and `lem:logarithm-walks`, "The identity"): `unitDataFamily` on the bonds of `S`. -/
abbrev unitStepFamily : DataFamily hD RW N :=
  unitDataFamily hD RW (sBondSet S n Sb)

/-- **The family of the identity is an expansion of `1_S`** at every quadruple. -/
theorem unitStepFamily_isExpansion (Φ : Quad (retainedBaseReblock (oldSeq S n) mw hmw hC) N) :
    (unitStepFamily hD RW Sb).IsExpansion Φ (restrS S n Sb) := by
  rw [restrS_eq]
  exact unitDataFamily_isExpansion (fun _ _ ↦ Set.mem_univ _) Φ

/-- **The family of the identity is a family on the data on `S`** (Core, "The identity"), with
the constants `(1, 0, δ)` for every rate `δ ≥ 0`. -/
theorem isDataFamilyOn_unitStepFamily {δ : ℝ} (hδ : 0 ≤ δ) :
    IsDataFamilyOn hG Sb 𝔔 1 δ (unitStepFamily hD RW Sb) where
  isFamily := unitDataFamily_isFamily G 𝔔 hδ
  mapsToOn := unitDataFamily_mapsToOn hG 𝔔
  isCompressedBy := by
    rw [restrS_eq]
    exact unitDataFamily_isCompressedBy

/-! ### From the shifted resolvents to the resolvents -/

/-- **The resolvents from the shifted resolvents** (Core, the proof of `lem:square-root-walks`,
"Large `x`": the family of `(x + Γ_S(𝐔, 𝐉))^{-1}` is the union of `x^{-1}(h̄²_□)` and
`(ℛ'_λ(x))`): the union of a family of the resolvents less `c(x)1_S` and of the family of the
identity multiplied by `c(x)` is a family of the resolvents, with the constants `B(x) + |c(x)|`,
for `c` continuous on `s` and a rate `δ ≥ 0`. -/
theorem IsShiftedResolventWalksOn.unshift {s : Set ℝ} {c : ℝ → ℂ} {B : ℝ → ℝ} {δ : ℝ}
    {F : DataParamFamily hD RW N} (h : IsShiftedResolventWalksOn hG Sb 𝔔 aw rM s c B δ F)
    (hc : ContinuousOn c s) (hδ : 0 ≤ δ) :
    IsResolventWalksOn hG Sb 𝔔 aw rM s (fun x ↦ B x + ‖c x‖) δ
      (F.union ((ParamWalkTermFamily.const (unitStepFamily hD RW Sb)).smul c)) where
  isDataFamilyOn x hx := by
    rw [ParamWalkTermFamily.eval_union, ParamWalkTermFamily.eval_smul,
      ParamWalkTermFamily.eval_const]
    simpa only [mul_one] using
      (h.isDataFamilyOn x hx).union hG ((isDataFamilyOn_unitStepFamily hG hδ).smul hG (c x))
  isPairFunction x hx := by
    rw [ParamWalkTermFamily.eval_union, ParamWalkTermFamily.eval_smul,
      ParamWalkTermFamily.eval_const]
    exact (h.isPairFunction x hx).union ((unitDataFamily_isPairFunction 𝔔).smul (c x))
  continuousOn := by
    refine ParamWalkTermFamily.continuousOn_union_term h.continuousOn ?_
    exact ParamWalkTermFamily.continuousOn_smul_term
      (F := ParamWalkTermFamily.const (unitStepFamily hD RW Sb)) hc fun _ _ ↦ continuousOn_const
  isExpansion x hx Φ hΦ σ hσ := by
    obtain ⟨X, hX, hexp⟩ := h.isExpansion x hx Φ hΦ σ hσ
    have e : X - (0 : ℝ → ℂ) x • restrS S n Sb =
        X - c x • restrS S n Sb + c x • restrS S n Sb := by
      rw [Pi.zero_apply, zero_smul, sub_zero, sub_add_cancel]
    exact ⟨X, hX, e ▸ hexp.union ((unitStepFamily_isExpansion (hD := hD) (RW := RW) Φ).smul (c x))⟩

end Step

end CoreLean.WilsonLoop
