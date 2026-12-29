module

public import CoreLean.RetainedUnitReblockTransfer
public import CoreLean.WilsonLoop.Core.DataActionExpansion
public import CoreLean.WilsonLoop.Core.StraightRows
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.SecondOrderExpansion

/-!
# The least action as a function of a field on one lattice

Core `lem:data-action` describes the least action on a support as a function of the rows on the
layers of a sequence `D`. When the sequence ends at the order `n`, the rows of `e^{iB}V` for a field
`B` on the bonds of `T^{(n)}` are `B̂ = D.straightRows n hn B`. This file composes the function of
`lem:data-action` with the linear map `B ↦ B̂`, as in Core `prop:free-data`, "The function".

## Main statements

* `IsDataAction.norm_fderiv_comp_straightRows_le`: the derivative in the direction of one bond of
  the layer `n` (Core `lem:data-action`(ii)).
* `HasDataActionExpansion.fderiv_fderiv_comp_straightRows`: the second derivative at `0` is the
  bracket of `eq:data-expansion` (Core `lem:data-action`(iii)).
* `DomainSeq.isDataActionDirection_layerRows`: which fields of a layer are directions of the
  expansion.
* `IsDataAction.of_reblock`, `HasDataActionExpansion.of_reblock`: independence of the block size.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceIndex RetainedVariational BlockFormDirichlet WalkLocal PairConcrete
  ConcretePairing PotentialOrders DomainSeq _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### Independence of the block size -/

section Reblock

variable {S : SeqDom} {m : ℕ} {hm : m ≤ S.mM} {W : Set (Site (SequenceAverages.N0 S))}
  {U : Config N (SequenceAverages.N0 S)} {φ : (LBond S → Matrix (Fin N) (Fin N) ℂ) →
    Form1 N (SequenceAverages.N0 S)}

local notation "T[" hm "]" => retainedBaseReblock _ _ hm (retained_base_cells hm)

omit [NeZero N] in
/-- The conclusions (i), (ii) of Core `lem:data-action` do not depend on the block size with which
the sequence is read. -/
theorem _root_.CoreLean.RetainedVariational.IsDataAction.of_reblock
    {V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ} {a α r C : ℝ}
    (h : IsDataAction (S := T[hm]) hG W U V₀ a α r C φ) :
    IsDataAction (S := S) hG W U V₀ a α r C φ :=
  ⟨h.zero, h.analytic, h.real, h.gradient⟩

/-- The expansion `eq:data-expansion` does not depend on the block size with which the sequence is
read. -/
theorem _root_.CoreLean.RetainedVariational.HasDataActionExpansion.of_reblock
    {Ω : Set (Tor (ellT S.L S.mT))} {j : ℕ} {δ : LBond S → Matrix (Fin N) (Fin N) ℂ}
    (h : HasDataActionExpansion (S := T[hm]) hG W Ω U φ j δ) :
    HasDataActionExpansion (S := S) hG W Ω U φ j δ := by
  let μ : LBond S → Matrix (Fin N) (Fin N) ℂ := (sp S.L S.k j)⁻¹ • δ
  let J := current (aC S) hG U
  have hG₁ : dirichletG1 (S := T[hm]) hG Ω U J = dirichletG1 (S := S) hG Ω U J :=
    RetainedUnit.reblock_dirichletG1 hG S m hm _ Ω U J
  have hH₁ : dirichletH1 (S := T[hm]) hG Ω U J = dirichletH1 (S := S) hG Ω U J :=
    RetainedUnit.reblock_dirichletH1 hG S m hm _ Ω U J
  have hf : dataActionForm (S := T[hm]) hG Ω U J μ = dataActionForm (S := S) hG Ω U J μ :=
    congrArg (fun F : Module.End ℂ (Form1 N (SequenceAverages.N0 S)) ↦
      pairLB S N μ (retainedLayerInverseL (S := S) hG Ω U F μ) -
        pairLB S N μ (PairConcrete.constraintMul S (retainedFunctionalData Ω U J) μ)) hG₁
  refine Eq.mp (congrArg (Order · 3) (funext fun t : ℝ ↦ congrArg₂ (· - ·) rfl
    (congrArg₂ (· + ·) (congrArg (fun H : (LBond S → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ]
      Form1 N (SequenceAverages.N0 S) ↦ (t : ℂ) * pairForm1 (aC S) (H μ) J) hH₁)
        (congrArg ((t : ℂ) ^ 2 / 2 * ·) hf)))) h

end Reblock

/-! ### The rows of a field on one lattice -/

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}

omit [NeZero N] in
/-- **A field of the layer `j` whose bonds have both ends in `Ω_j \ Ω_{j+1}` is a direction of the
expansion of the least action** (Core `lem:data-action`(iii)), when the inner domain `ΩD` retains
the layer. -/
theorem DomainSeq.isDataActionDirection_layerRows {ΩD : Set (Tor (ellT S.L S.mT))} {j : ℕ}
    (hj : j ≤ S.k)
    (hR : ∀ c : LBond D.toSeqDom, c.scale = j → c ∈ retainedLayerBonds D.toSeqDom ΩD)
    {δ : Fin 4 × Site (S.cellNum j) → LieSpace hG}
    (hδ : ∀ b, δ b ≠ 0 → ∀ y, y = b.2 ∨ y = b.2 + unit _ b.1 →
      (S.cells j hj).centre y ∈ D.Ω j ∧ (S.cells j hj).centre y ∉ D.Ω (j + 1)) :
    IsDataActionDirection (S := D.toSeqDom) G ΩD j (D.layerRows hG j δ) := by
  refine ⟨fun c ↦ lieRows_mem_lie _ c, fun c hc ↦ ?_⟩
  rw [layerRows_apply, lieRows_apply] at hc
  have hcj : c.scale = j := by
    by_contra h
    exact hc (by rw [Pi.single_eq_of_ne h, Pi.zero_apply, map_zero])
  refine ⟨hcj, hR c hcj, ?_⟩
  obtain ⟨⟨i, b, hb⟩, rfl⟩ := D.layerBondEquiv.surjective c
  obtain rfl : i.val = j := hcj
  have hb₀ : δ b ≠ 0 := fun h ↦ hc (by
    rw [layerBondEquiv_apply, lbondSite_toLBond]
    simpa using congrArg LieSpace.val h)
  have hΓ (y : Site (S.cellNum i)) (hy : y = b.2 ∨ y = b.2 + unit _ b.1) :
      S.emb ((S.cells i hj).centre y) ∈ D.toSeqDom.Γ i :=
    ⟨⟨D.emb_mem_toSeqDom_Ω'.2 (hδ b hb₀ y hy).1,
      Scales.emb_mem_T_iff.2 (CubeGrid.inLat_centre rfl _)⟩,
      fun h ↦ (hδ b hb₀ y hy).2 (D.emb_mem_toSeqDom_Ω'.1 h)⟩
  refine ⟨hΓ _ (.inl rfl), ?_⟩
  exact Eq.mp (congrArg (· ∈ D.toSeqDom.Γ i) (Scales.emb_centre_add_unit hj b.2 b.1))
    (hΓ _ (.inr rfl))

variable {n : ℕ} {hn : n ≤ S.k} {W : Set (Site (SequenceAverages.N0 D.toSeqDom))}
  {U : Config N (SequenceAverages.N0 D.toSeqDom)}
  {φ : (LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 D.toSeqDom)}
  {B : Fin 4 × Site (S.cellNum n) → Matrix (Fin N) (Fin N) ℂ} {r : ℝ}

omit [NeZero N] in
/-- The rows of a field in a complex polydisc lie in the polydisc of the same radius. -/
theorem DomainSeq.straightRows_mem_rowPolydiscC (hG : G.LieInput) (hB : B ∈ rowPolydiscC G _ r) :
    D.straightRows n hn B ∈ rowPolydiscC G _ r :=
  ⟨straightRows_mem (Submodule.zero_mem (G.lieCSubmodule hG)) hB.1,
    (D.norm_straightRows_le n hn B).trans hB.2⟩

omit [NeZero N] in
/-- The rows of a field in a real polydisc lie in the polydisc of the same radius. -/
theorem DomainSeq.straightRows_mem_rowPolydisc (hB : B ∈ rowPolydisc G _ r) :
    D.straightRows n hn B ∈ rowPolydisc G _ r :=
  ⟨straightRows_mem G.zero_mem_lie hB.1, (D.norm_straightRows_le n hn B).trans hB.2⟩

omit [NeZero N] in
/-- **The gradient of the least action as a function of the field** (Core `lem:data-action`(ii),
`prop:free-data`): for a sequence which ends at the order `n ≥ 1`, the derivative in the direction
of a single bond `b` of the layer `n` is at most `C (α + ‖B‖) ‖X(b)‖`. -/
theorem _root_.CoreLean.RetainedVariational.IsDataAction.norm_fderiv_comp_straightRows_le
    {V₀ : LBond D.toSeqDom → (Matrix (Fin N) (Fin N) ℂ)ˣ} {a α C : ℝ}
    (h : IsDataAction (S := D.toSeqDom) hG W U V₀ a α r C φ) (hC : 0 ≤ C) (h1 : 1 ≤ n)
    (hΩ : D.Ω (n + 1) = ∅) (hB : B ∈ rowPolydiscC G _ r) {b : Fin 4 × Site (S.cellNum n)}
    (hb : b ∈ D.layerBonds n hn) {X : Fin 4 × Site (S.cellNum n) → Matrix (Fin N) (Fin N) ℂ}
    (hX : ∀ b', X b' ∈ G.lieC) (hXb : ∀ b' ≠ b, X b' = 0) :
    ‖fderiv ℂ (dataAction (S := D.toSeqDom) W U φ ∘ D.straightRows n hn) B X‖ ≤
      C * (α + ‖B‖) * ‖X b‖ := by
  let ℓ := D.straightRows (N := N) n hn
  have hℓ : ℓ B ∈ rowPolydiscC G _ r := straightRows_mem_rowPolydiscC hG hB
  have hval : ℓ X (D.toLBond hn b hb) = X b := straightRows_toLBond X hb
  rw [fderiv_comp B (h.analytic _ hℓ).differentiableAt ℓ.differentiableAt, ℓ.fderiv]
  refine (h.gradient _ hℓ (D.toLBond hn b hb) h1 _
    (straightRows_mem (Submodule.zero_mem (G.lieCSubmodule hG)) hX)
    fun d hd ↦ straightRows_eq_zero_of_ne hΩ hb hXb hd).trans ?_
  rw [hval]
  gcongr
  exact D.norm_straightRows_le n hn B

/-- **The second derivative of the least action as a function of the field** (Core
`lem:data-action`(iii), `prop:free-data`): for a sequence which ends at the order `n`, its value on
a field `δ` of `𝔤` on the bonds which meet `Ω_n` is the bracket of `eq:data-expansion`. -/
theorem _root_.CoreLean.RetainedVariational.HasDataActionExpansion.fderiv_fderiv_comp_straightRows
    {ΩD : Set (Tor (ellT S.L S.mT))} {δ : Fin 4 × Site (S.cellNum n) → LieSpace hG}
    (h : HasDataActionExpansion (S := D.toSeqDom) hG W ΩD U φ n (D.layerRows hG n δ))
    (hφ : ContDiffAt ℂ 2 (dataAction (S := D.toSeqDom) W U φ) 0) (hΩ : D.Ω (n + 1) = ∅)
    (hδ : ∀ b ∉ S.bondsMeeting n hn (D.Ω n), δ b = 0) :
    fderiv ℂ (fderiv ℂ (dataAction (S := D.toSeqDom) W U φ ∘ D.straightRows n hn)) 0
        (fun b ↦ LieSpace.val (δ b)) (fun b ↦ LieSpace.val (δ b)) =
      D.dataActionBracket hG ΩD U (current (aC D.toSeqDom) hG U) n δ := by
  let ℓ := D.straightRows (N := N) n hn
  have hrow : ℓ (fun b ↦ LieSpace.val (δ b)) = D.layerRows hG n δ :=
    D.straightRows_val_eq_layerRows hΩ hδ
  have hsd : ContDiffAt ℂ 2 (dataAction (S := D.toSeqDom) W U φ ∘ ℓ) 0 :=
    ContDiffAt.comp 0 (by rwa [map_zero]) ℓ.contDiff.contDiffAt
  let μ : LBond D.toSeqDom → Mat := (sp S.L S.k n)⁻¹ • D.layerRows hG n δ
  let J := current (aC D.toSeqDom) hG U
  refine (hsd.fderiv_fderiv_apply_self_of_isBigO (c := 0)
    (a := pairForm1 (aC D.toSeqDom) (dirichletH1 (S := D.toSeqDom) hG ΩD U J μ) J)
    (b := dataActionForm (S := D.toSeqDom) hG ΩD U J μ / 2) (n := 3) (by norm_num) ?_).trans ?_
  · refine (order_iff_isBigO.1 h).congr_left fun t ↦ ?_
    have hℓt : ℓ (t • fun b ↦ LieSpace.val (δ b)) = t • D.layerRows hG n δ := by
      rw [← hrow]
      exact (ℓ.restrictScalars ℝ).map_smul t _
    rw [Function.comp_apply, hℓt, zero_add, smul_eq_mul, smul_eq_mul, ← mul_div_assoc,
      ← div_mul_eq_mul_div]
    rfl
  · have hμ : μ = D.layerConstraint hG n δ :=
      congrArg (fun x : ℝ ↦ x⁻¹ • D.layerRows hG n δ) (S.sp_eq_spacing n)
    rw [smul_eq_mul, mul_div_cancel₀ _ two_ne_zero, hμ]
    rfl

end CoreLean.WilsonLoop
