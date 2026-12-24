module

public import CoreLean.UnitFormInverse
public import CoreLean.WalkProductII
public import CoreLean.WalkProdIdx

@[expose] public section

/-! # `lem:unit-form-walks`, (UF6): the composition

BALABAN_CORE.tex, proof of `lem:unit-form-walks`, (i): the operators `1_S𝒞^T_□𝒦_κ𝒞^U_{□'}1_S`, for the linked sequences
of a term `𝒞^T_□`, a term `𝒦_κ` and a term `𝒞^U_{□'}`, with the composed walks, form a family of walk terms
(`lem:walk-calculus`(ii) with `n = 3`), which at every pair as in (i) is an expansion of `Γ_S(𝐔, 0)`.

Here the composition is done by two applications of `lem:walk-expansion-product`(i) (`walk_expansion_product`), the
first to `𝒦 ∘ 𝒞^U` at the rate `δ`, the second to `𝒞^T ∘ (𝒦𝒞^U)` at the rate `δ/2`; the rate of the composed family is
`δ/4` (the core's `lem:walk-calculus`(ii) gives `δ/2`; the statement has `∃δ_U`). The restrictions `1_S` at the two ends
are operators acting bond by bond (`walkFamily_diag` with `k = 1`). -/

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
  {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

/-- **The family of the products of three families** from the data to the data, with the exponent `0`: the products of
the linked triples, with the composed walks, form a family with the rate `δ/4`, which is an expansion of the product of
the three operators wherever the three families are expansions. -/
theorem triple_family [NeZero N] (G : GaugeGroup N) (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {δ BT BM BU : ℝ} (hδ : 0 < δ)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr2 : (S.toContSeq).r1 (1 / 4) (δ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {IT IM IU : Type} {ωT : IT → RWalk hD RW} {bT : IT → ℝ} {KT : IT → Quad S N → (LBond S → Mat) →L[ℂ] (LBond S → Mat)}
    {ωM : IM → RWalk hD RW} {bM : IM → ℝ} {KM : IM → Quad S N → (LBond S → Mat) →L[ℂ] (LBond S → Mat)}
    {ωU : IU → RWalk hD RW} {bU : IU → ℝ} {KU : IU → Quad S N → (LBond S → Mat) →L[ℂ] (LBond S → Mat)}
    (hT : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 BT 0 δ ωT bT KT)
    (hMd : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 BM 0 δ ωM bM KM)
    (hU : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 BU 0 δ ωU bU KU) :
    ∃ b : ProdIdx ωT (prodW ωM ωU) → ℝ,
      (∀ j, ((prodW ωT (prodW ωM ωU)) j).cubes = (ωT j.1.1).cubes ++ ((ωM j.1.2.1.1).cubes ++ (ωU j.1.2.1.2).cubes)) ∧
      IsWalkFamily G (dataKind S) (dataKind S) 𝔔
        ((S.toContSeq).c1 (1 / 4) (δ / 2) * countN2 S.L RW * BT *
          ((S.toContSeq).c1 (1 / 4) δ * countN2 S.L RW * BM * BU)) 0 (δ / 2 / 2) (prodW ωT (prodW ωM ωU)) b
        (fun j Φ => (KT j.1.1 Φ).comp ((KM j.1.2.1.1 Φ).comp (KU j.1.2.1.2 Φ))) ∧
      ∀ (Φ : Quad S N) (Top Mop Uop : (LBond S → Mat) →L[ℂ] (LBond S → Mat)),
        Admissible hD RW 𝔔 Set.univ Φ → IsWalkExpansion KT Φ Top → IsWalkExpansion KM Φ Mop →
        IsWalkExpansion KU Φ Uop →
        IsWalkExpansion (fun (j : ProdIdx ωT (prodW ωM ωU)) Φ' => (KT j.1.1 Φ').comp ((KM j.1.2.1.1 Φ').comp
          (KU j.1.2.1.2 Φ'))) Φ
          (Top.comp (Mop.comp Uop)) := by
  have hRM : S.L ≤ S.R * S.L ^ S.mM := L_le_RM hR
  have hκ := dataKind_isBlockNorm (N := N) S hRM
  obtain ⟨hprod, -⟩ := walk_expansion_product (hD := hD) (RW := RW) G h28 hsep
  have hp0 : 4 * |((0 : ℤ) : ℝ)| * Real.log S.L ≤ δ * ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    simp only [Int.cast_zero, abs_zero, mul_zero, zero_mul]
    positivity
  have hp0' : 4 * |((0 : ℤ) : ℝ)| * Real.log S.L ≤ δ / 2 * ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    simp only [Int.cast_zero, abs_zero, mul_zero, zero_mul]
    positivity
  -- the first product, `𝒦 ∘ 𝒞^U`
  obtain ⟨-, ω₁, hω₁, hfam₁, hexp₁⟩ := hprod (dataKind S) (dataKind S) (dataKind S) hκ hκ hκ 𝔔 BM BU 0 0 δ
    ωM bM KM ωU bU KU hMd hU hδ hr1 hp0
  simp only [Int.natAbs_zero, pow_zero, mul_one, add_zero] at hfam₁
  -- the second product, `𝒞^T ∘ (𝒦𝒞^U)`, at the rate `δ/2`
  have hT2 := hT.mono_rate (dataKind_blk_nonneg S) (half_le_self hδ.le)
  obtain ⟨-, ω₂, hω₂, hfam₂, hexp₂⟩ := hprod (dataKind S) (dataKind S) (dataKind S) hκ hκ hκ 𝔔 BT _ 0 0 (δ / 2)
    ωT bT KT ω₁ _ _ hT2 hfam₁ (by positivity) hr2 hp0'
  simp only [Int.natAbs_zero, pow_zero, mul_one, add_zero] at hfam₂
  obtain rfl : ω₁ = prodW ωM ωU := funext fun q => RWalk.ext_cubes (hω₁ q)
  obtain rfl : ω₂ = prodW ωT (prodW ωM ωU) := funext fun q => RWalk.ext_cubes (hω₂ q)
  exact ⟨_, fun j => rfl, hfam₂,
    fun Φ Top Mop Uop hΦ hTe hMe hUe => hexp₂ Φ Top (Mop.comp Uop) hΦ hTe (hexp₁ Φ Mop Uop hΦ hMe hUe)⟩

end WalkFamilies
end CoreLean

end
