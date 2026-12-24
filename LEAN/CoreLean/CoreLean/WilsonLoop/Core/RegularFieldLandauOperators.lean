module

public import CoreLean.RetainedCriticalReference
public import CoreLean.RetainedGaugeFixing
public import CoreLean.RetainedLandauOperatorsFinal
public import CoreLean.RetainedPlaquetteFieldsUniform
public import CoreLean.WilsonLoop.Core.BlocksPatches
public import CoreLean.WilsonLoop.Core.LandauOperatorsReal
public import CoreLean.WilsonLoop.Lattice.CurrentLie

@[expose] public section

/-!
# `thm:landau-operators` and its realness at the regular fields of a sequence

In the proof of `thm:unit-lattice` of the Balaban Core ("The background"), the configuration `U`
of a step lies in the set `𝔘(ε)` of the old sequence; `lem:plaquette-fields` then makes the old
sequence, regarded with the block size `M₁`, a sequence with separation at least `R₁` on whose
wide class `U` is regular to the second order with the constant `C_pf ε`; with the current
bounded by `ε a_j^{-3}` the pair `(U, J(U))` is regular, and `thm:landau-operators` applies to the
old sequence regarded with the block size `M₁`. "The operators … do not involve the block size,
which enters only the hypotheses of the two theorems." This file carries out that argument on
upstream's sequences `SeqDom` and its regular fields `RegularField`, together with the realness of
the operators (`thm:landau-operators`(iv), "A gauge field"). It imports upstream's library and
files of ours which import upstream only (`Core/LandauOperatorsReal.lean`,
`Core/ReblockInvariance.lean`, `Core/BlocksPatches.lean`, `Lattice/ConfigCast.lean`,
`Lattice/CurrentLie.lean`), so that statements in upstream's terms (`Core/UnitLatticeKernel.lean`)
can use it; the statements on our sequences of domains are in `Core/StepLandauOperators.lean`.

## Main definitions

* `CoreLean.WilsonLoop.LandauOperatorsConstants`: the constants `δ₁`, `B₁`, `B₁(β)`, `B'₁(ε, β)`
  of `thm:landau-operators`.
* `CoreLean.WilsonLoop.LandauOperatorsConstants.HoldsAt`: upstream's conclusion
  `RetainedLandauOperatorsAt` of `thm:landau-operators` with these constants at a pair `(U, J(U))`.

## Main statements

* `CoreLean.WilsonLoop.exists_holdsAt_and_retainedLandauRealAt_reblock_of_regularField`: there are
  constants depending on `L` and `G` only such that at every regular field `U ∈ 𝔘(α)` of every
  sequence with a large block size the conclusion of `thm:landau-operators` holds at `(U, J(U))`
  and the Landau operators there preserve `𝔤` (`WalkLocal.RetainedLandauRealAt`), for the sequence
  regarded with the block size `L^{m₁}`.
* `CoreLean.WilsonLoop.exists_holdsAt_and_retainedLandauRealAt_of_regularField`: the same on the
  sequence itself.

## Implementation notes

The chain is: `RetainedVariational.retained_regularField_mono` (from `α` to the constant `a`),
`RetainedVariational.retained_plaquette_fields` (`lem:plaquette-fields`, at the box grid `m₁` above
the `M₁` of `thm:landau-operators`), whose conclusion on the truncation at the depth `k` of the
reblocked sequence is the regularity for the reblocked sequence (`SeqDom.toDomSeq_truncate_k`);
`retained_critical_reference_current_norm` for the bound of the current; and
`retained_landau_operators` (`thm:landau-operators`) and
`WalkLocal.exists_retainedLandauRealAt_of_regWide` (its realness) on the reblocked sequence.

The numbers: with the numbers `a₂, M₁, R₁, ϱ_b` of `thm:landau-operators` (taken at `ā₀ = c_pair =
c'₄ = c_rs = c_div = 1`, which upstream's `retained_landau_operators` allows),
`m₁, R₂, ρ, c_box, C_pf` of `lem:plaquette-fields` and the number `a_R` of the realness, the
smallness constant is `a = min (min (a₂ / (L^{m₁} C_pf + L³)) (c_box / ((20L + 3R₂) L^{m₁} L³)))
(a_R / (L^{m₁} C_pf))` and the block size bound `M_c` is a sum of the lower bounds which the
statements put on `M` and `R M`.

From the sequence regarded with the block size `L^{m₁}` back to the sequence itself is the
invariance under the block size, `WalkLocal.retainedLandauOperatorsAt_retainedBaseReblock_iff`
and `WalkLocal.retainedLandauRealAt_retainedBaseReblock_iff`.

## References

* Balaban Core (`Continuum Limit Drafts/BALABAN_CORE.tex`): `thm:landau-operators`,
  `lem:plaquette-fields`, the proof of `thm:unit-lattice` ("The background").
-/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

open Lattices

/-! ### Additions to upstream's API -/

namespace Lattices.SeqDom

/-- The fine lattice model of the truncation of a sequence at its depth `k` is that of the
sequence. -/
theorem toDomSeq_truncate_k (S : SeqDom) : (S.truncate S.k).toDomSeq = S.toDomSeq := by
  refine Blocks.DomSeq.ext rfl rfl rfl ?_ rfl
  funext j
  ext x
  change S.ef x ∈ (if j ≤ S.k then S.Ω j else ∅) ↔ S.ef x ∈ S.Ω j
  split_ifs with h
  · rfl
  · simp [S.Ω_top j (by omega)]

end Lattices.SeqDom

namespace WilsonLoop

/-! ### The constants of `thm:landau-operators` -/

/-- **The constants `δ₁`, `B₁`, `B₁(β)` and `B'₁(ε, β)` of `thm:landau-operators`** (as in
`thm:propagators`), with the signs which the theorem gives them. -/
structure LandauOperatorsConstants where
  /-- The rate `δ₁` of the exponential decay of the kernels. -/
  δ : ℝ
  /-- The constant `B₁` of the bounds. -/
  B : ℝ
  /-- The constants `B₁(β)` of the Hölder bounds. -/
  Bβ : ℝ → ℝ
  /-- The constants `B'₁(ε, β)` of the bounds of the sources with a Hölder norm. -/
  Bmix : ℝ → ℝ → ℝ
  δ_pos : 0 < δ
  B_nonneg : 0 ≤ B
  Bβ_nonneg : ∀ β, 0 ≤ β → β < 1 → 0 ≤ Bβ β
  Bmix_nonneg : ∀ ε β, 0 < ε → ε ≤ 1 → 0 ≤ β → β < 1 → 0 ≤ Bmix ε β

namespace LandauOperatorsConstants

open WalkLocal

variable [NeZero N] {G : GaugeGroup N} (K : LandauOperatorsConstants) (hG : G.LieInput)

/-- **The conclusion of `thm:landau-operators` with the constants `K`** at the pair `(U, J(U))`
of a configuration `U` of the fine lattice of the sequence `S` and its current, with `X = 0`, the
torus as the Dirichlet domain, and the current constant `γ`: upstream's
`RetainedLandauOperatorsAt`. -/
def HoldsAt (S : SeqDom) (U : Config N (SequenceAverages.N0 S)) (γ : ℝ) : Prop :=
  RetainedLandauOperatorsAt (S := S) hG univ U 0 (current (PairConcrete.aC S) hG U) γ K.δ K.B K.Bβ
    K.Bmix

/-- The conclusion of `thm:landau-operators` does not depend on the block size
(`WalkLocal.retainedLandauOperatorsAt_retainedBaseReblock_iff`). -/
theorem holdsAt_retainedBaseReblock_iff (S : SeqDom) {m : ℕ} (hm : m ≤ S.mM)
    (hC : RetainedBaseCells S m) (U : Config N (SequenceAverages.N0 S)) (γ : ℝ) :
    K.HoldsAt hG (retainedBaseReblock S m hm hC) U γ ↔ K.HoldsAt hG S U γ :=
  retainedLandauOperatorsAt_retainedBaseReblock_iff hm hC hG univ U 0 _ γ _ _ _ _


end LandauOperatorsConstants

open RetainedUnit WalkLocal RetainedGauge LandauOperatorsConstants

variable [NeZero N] {G : GaugeGroup N}

/-- **`thm:landau-operators` and its realness at the regular fields, with the block size `M₁`**
(the step "The background" of the proof of `thm:unit-lattice`, with `α` in the place of the Core's
`ε = B₃ ε₁`, and `thm:landau-operators`(iv), "A gauge field"): there are the constants `K` of
`thm:landau-operators`, a block size `L^{m₁}`, a number `a > 0` and a block size `M_c ≥ L`,
depending on `L` and `G` only, such that for every sequence `S` with the scale factor `L` and the
block size `M ≥ M_c` and every regular field `U ∈ 𝔘(α)` of `S` (upstream's `RegularField`) with
`0 ≤ α ≤ a`, `m₁ ≤ m_M`, and for the sequence regarded with the block size `L^{m₁}`
(`retainedBaseReblock`) the conclusion of `thm:landau-operators` holds at `(U, J(U))` with the
current constant `L³ α`, and the Landau operators there preserve `𝔤` (`RetainedLandauRealAt`).

`lem:plaquette-fields` applies to the sequence; the pair is regular on the wide class of the
block size `L^{m₁}` with the constants `(C_pf a, 0)` and `γ = L³ α`, and `thm:landau-operators`
(`WalkLocal.retained_landau_operators`) and the realness of its operators
(`WalkLocal.exists_retainedLandauRealAt_of_regWide`) apply to it. -/
theorem exists_holdsAt_and_retainedLandauRealAt_reblock_of_regularField [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hG : G.LieInput)
    (L : ℕ) :
    ∃ K : LandauOperatorsConstants, ∃ m₁ : ℕ, ∃ a > (0 : ℝ), ∃ Mc ≥ L,
      ∀ S : SeqDom, S.L = L → Mc ≤ S.L ^ S.mM → ∀ (U : Config N (SequenceAverages.N0 S)) {α : ℝ},
        0 ≤ α → α ≤ a → RegularField S hG U α → ∃ hm : m₁ ≤ S.mM,
          K.HoldsAt hG (retainedBaseReblock S m₁ hm (retained_base_cells hm)) U ((L : ℝ) ^ 3 * α) ∧
          RetainedLandauRealAt (S := retainedBaseReblock S m₁ hm (retained_base_cells hm)) hG univ U
            (current (PairConcrete.aC S) hG U) := by
  classical
  by_cases hL : ∃ R₀ : SeqDom, R₀.L = L
  swap
  · refine ⟨⟨1, 0, fun _ ↦ 0, fun _ _ ↦ 0, one_pos, le_rfl, fun _ _ _ ↦ le_rfl,
      fun _ _ _ _ _ _ ↦ le_rfl⟩, 0, 1, one_pos, L, le_rfl, ?_⟩
    intro S hS
    exact absurd ⟨S, hS⟩ hL
  obtain ⟨R₀, hR₀⟩ := hL
  have hL3 : 3 ≤ L := hR₀ ▸ R₀.three_le_L
  -- `thm:landau-operators`
  obtain ⟨M₁, R₁, -, hR₁, ϱb, a₂, δ, B, ha₂, hδ, hB, -, -, -, -, -, -, Bβ, Bmix, hBβ, hLandau⟩ :=
    retained_landau_operators R₀ G G.isClosed_mats hG G.isConnected_carrier (ā₀ := 1) (cPair := 1)
      (c₄ := 1) (cRS := 1) (cDiv := 1) one_pos one_pos one_pos one_pos one_pos
  let K : LandauOperatorsConstants := ⟨δ, B, Bβ, Bmix, hδ, hB,
    fun β h₀ h₁ ↦ (hBβ β 1 h₀ h₁ one_pos le_rfl).1,
    fun ε β hε hε₁ h₀ h₁ ↦ (hBβ β ε h₀ h₁ hε hε₁).2.2⟩
  -- the realness of the operators of `thm:landau-operators`
  obtain ⟨aR, haR, hReal⟩ := exists_retainedLandauRealAt_of_regWide hG L hL3
  -- `lem:plaquette-fields`, with the box grid above `M₁`
  obtain ⟨m₁, R₂, ρ, cBox, BBox, hm₁, hm₂, -, -, hcBox, -, -, hPlaq⟩ :=
    RetainedVariational.retained_plaquette_fields R₀ hG G.isClosed_mats G.isConnected_carrier M₁
  obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, hPlaq⟩ := hPlaq
  rw [hR₀] at hLandau hPlaq hR₁
  set Cpf := RetainedVariational.retainedPlaquetteCoefficient L R₂ BBox
  have hCpf : 1 ≤ Cpf := le_max_left _ _
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  set b : ℝ := (20 * (L : ℝ) + 3 * R₂) * (L : ℝ) ^ m₁ * (L : ℝ) ^ 3
  have hb : 0 < b := by positivity
  have hden : 0 < (L : ℝ) ^ m₁ * Cpf + (L : ℝ) ^ 3 := by positivity
  have hdenR : 0 < (L : ℝ) ^ m₁ * Cpf := by positivity
  set a : ℝ := min (min (a₂ / ((L : ℝ) ^ m₁ * Cpf + (L : ℝ) ^ 3)) (cBox / b))
    (aR / ((L : ℝ) ^ m₁ * Cpf))
  have ha : 0 < a := lt_min (lt_min (div_pos ha₂ hden) (div_pos hcBox hb)) (div_pos haR hdenR)
  refine ⟨K, m₁, a, ha, L + (10 * L ^ m₁ + 1) + (⌈ρ⌉₊ + 6 * L * R₂ * L ^ m₁) + L ^ m₁ * R₁ +
    (⌈ϱb⌉₊ + 4 * L), by omega, ?_⟩
  intro S hS hM U α hα hαa hU
  rw [hS] at hM
  -- the block size `L^{m_M}` is large
  have h10 : 10 * L ^ m₁ < L ^ S.mM := by omega
  have hm : m₁ ≤ S.mM := by
    by_contra! h
    have := Nat.pow_le_pow_right (by omega : 0 < L) h.le
    omega
  refine ⟨hm, ?_⟩
  have hR : 1 ≤ S.R := S.one_le_R
  have hLe : L ^ S.mM ≤ S.R * L ^ S.mM := Nat.le_mul_of_pos_left _ (by omega)
  have hmT : L ^ S.mM ≤ L ^ S.mT := Nat.pow_le_pow_right (by omega) S.mM_le
  -- `lem:plaquette-fields` on the sequence, at the constant `a`
  have hP := hPlaq S hS hm ?_ ?_
  rotate_left
  · rw [hS]
    refine max_le ((Nat.le_ceil ρ).trans ?_) ?_ <;> norm_cast <;> omega
  · rw [hS]
    omega
  set T := retainedBaseReblock S m₁ hm (retained_base_cells hm)
  have hW := (T.toDomSeq_truncate_k ▸ (hP.2.1 _ a ha
    (RetainedVariational.retained_regularField_mono hG _ _ hαa hU)
    ((mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_right _ _)) hb.le).trans
      (mul_div_cancel₀ _ hb.ne').le)).1 T.k le_rfl).of_two_true false
  clear hP hPlaq
  have hTL' : T.L = L := hS
  have hTmM : T.mM = m₁ := retainedBaseReblock_mM ..
  have hTmT : T.mT = S.mT := retainedBaseReblock_mT ..
  have hTR : T.R = S.R * L ^ (S.mM - m₁) := by
    rw [retainedBaseReblock_R, hS]
  have hTRM : T.R * T.L ^ T.mM = S.R * L ^ S.mM := by
    rw [retainedBaseReblock_R_mul_pow_mM, hS]
  have hR₁T : R₁ ≤ T.R := by
    rw [hTR]
    refine le_mul_of_one_le_of_le hR
      (Nat.le_of_mul_le_mul_left ?_ (pow_pos (by omega : 0 < L) m₁))
    rw [← pow_add, Nat.add_sub_cancel' hm]
    omega
  have hJ := retained_critical_reference_current_norm hG _ hU (by rw [hS]; omega)
  -- `thm:landau-operators` on the reblocked sequence, at `(U, J(U))`
  have hHolds : K.HoldsAt hG T U ((L : ℝ) ^ 3 * α) := by
    refine hLandau T hS ?_ hR₁T ?_ ?_ univ (Or.inl rfl) (fun _ _ ↦ Or.inl rfl) _ (Cpf * a)
      (by positivity) hU.1 hW 0 _ 0 _ le_rfl (by positivity) (regCovFieldOn_zero _ _)
      (fun _ _ ↦ GaugeGroup.lie_subset_lieC G.zero_mem_lie)
      (fun i x ↦ GaugeGroup.lie_subset_lieC (current_mem_lie_of_isGField hG (by simp) hU.1 i x))
      (fun i x ↦ (hJ i x).trans_eq (by rw [hS])) ?_
    · rw [hTL', hTmM]
      exact hm₁.trans (Nat.lt_pow_self (by omega : 1 < L)).le
    · rw [hTRM]
      exact (Nat.le_ceil ϱb).trans (by norm_cast; omega)
    · rw [hTL', hTmM, hTmT]
      omega
    · rw [hTL', hTmM, add_zero]
      have h₁ : ((L : ℝ) ^ m₁ * Cpf + (L : ℝ) ^ 3) * a ≤ a₂ :=
        (le_div_iff₀' hden).1 ((min_le_left _ _).trans (min_le_left _ _))
      nlinarith [pow_pos hLpos 3]
  refine ⟨hHolds, ?_⟩
  -- the realness of the operators on the reblocked sequence, at `(U, J(U))`
  have hV := retained_critical_supported_moved_zero (S := T) univ U
  have h := hReal T hTL' (by rw [hTL']; exact hR₁.trans hR₁T)
    (SFBounds.hn_of_mM T (hTmM ▸ hm₂))
    (retained_landau_wide_domain_conditions univ (Or.inl rfl)).1 U (Cpf * a) (by positivity) hU.1
    (retained_landau_regWide_restrict (S := T) univ U _ hW) 0 0 le_rfl (regCovFieldOn_zero _ _) ?_
    (by rw [hV]; exact hU.1) _ (retainedFluctuation_current_hermitian hG U hU.1.gauge) hHolds
  · rwa [hV] at h
  · rw [hTL', hTmM, add_zero, ← mul_assoc]
    exact (le_div_iff₀' hdenR).1 (min_le_right _ _)

/-- **`thm:landau-operators` and its realness at the regular fields** (the step "The background"
of the proof of `thm:unit-lattice`, and `thm:landau-operators`(iv), "A gauge field"): there are the
constants `K` of `thm:landau-operators`, a number `a > 0` and a block size `M_c ≥ L`, depending on
`L` and `G` only, such that for every sequence `S` with the scale factor `L` and the block size
`M ≥ M_c` and every regular field `U ∈ 𝔘(α)` of `S` with `0 ≤ α ≤ a`, the conclusion of
`thm:landau-operators` holds at `(U, J(U))` with the current constant `L³ α`, and the Landau
operators there preserve `𝔤`.

It follows from `exists_holdsAt_and_retainedLandauRealAt_reblock_of_regularField` by the
invariance under the block size (`WalkLocal.retainedLandauOperatorsAt_retainedBaseReblock_iff`,
`WalkLocal.retainedLandauRealAt_retainedBaseReblock_iff`). -/
theorem exists_holdsAt_and_retainedLandauRealAt_of_regularField [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hG : G.LieInput)
    (L : ℕ) :
    ∃ K : LandauOperatorsConstants, ∃ a > (0 : ℝ), ∃ Mc ≥ L,
      ∀ S : SeqDom, S.L = L → Mc ≤ S.L ^ S.mM → ∀ (U : Config N (SequenceAverages.N0 S)) {α : ℝ},
        0 ≤ α → α ≤ a → RegularField S hG U α →
          K.HoldsAt hG S U ((L : ℝ) ^ 3 * α) ∧
          RetainedLandauRealAt hG univ U (current (PairConcrete.aC S) hG U) := by
  obtain ⟨K, _, a, ha, Mc, hMc, h⟩ :=
    exists_holdsAt_and_retainedLandauRealAt_reblock_of_regularField hG L
  refine ⟨K, a, ha, Mc, hMc, fun S hS hM U α hα hαa hU ↦ ?_⟩
  obtain ⟨hm, hK, hR⟩ := h S hS hM U hα hαa hU
  exact ⟨(K.holdsAt_retainedBaseReblock_iff hG _ hm _ _ _).1 hK,
    (retainedLandauRealAt_retainedBaseReblock_iff S hm _ hG _ _ _).1 hR⟩

end WilsonLoop

end CoreLean
