module

public import CoreLean.PB1
public import CoreLean.US2a

@[expose] public section

/-! # `lem:unit-second-entry`, US2b: the family of the projection `𝒫`

BALABAN_CORE.tex, proof of `lem:unit-second-entry`, "The projection": the terms `𝒮_□ = h²_□` (fields to sources,
`p = 1`) and the products of the terms `D_𝐔h²_□` of `lem:local-units`(ii) (fields to sources, `p = 0`) with the family of
`A ↦ λ_A` of `lem:vertex-walks`(i) (`p = 1`), with the sign `-`, form a family from fields to sources with the exponent
`1`, which is an expansion of `𝒫 : A ↦ A - D_𝐔λ_A`, since `Σ_□h²_□ = 1`. Here for given families: `pcal_family` gives the
union of the family of `𝒮_□` and of the negated products (`prod_family`, `neg_of_blockNorm`, `sum`) and its expansion
of `S - DΛ` whenever the factors expand `S`, `D`, `Λ`. The family of `λ` of `vw_i_perS` has its outputs measured with the
Laplacian (`fieldLapKind`); its block norm dominates the field norm (`IsWalkFamily.lap_out`).
* `fieldKind_le_lap`, `IsWalkFamily.lap_out`, `pcal_family`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

omit [NeZero N] in
/-- **The field norm is at most the field norm with the Laplacian.** -/
lemma fieldKind_le_lap (β : ℝ) (U : Config N (SequenceAverages.N0 S)) (u : Fine → Mat) (y : WalkLocal.Bp S) :
    (fieldKind (N := N) (S := S) β).blk U u y ≤ (fieldLapKind (N := N) (S := S) β).blk U u y := by
  show WalkLocal.retainedBlockNorm U β (.field 1) (fun _ => u) y ≤ WalkLocal.retainedBlockNorm U β (.field 1)
    (fun _ => u) y + SequenceAverages.a0 S * WalkLocal.aB S y *
      supSet (fun _ : Unit => Lap (PairConcrete.aC S) U u) (blockOf y : Set Fine)
  refine le_add_of_nonneg_right (mul_nonneg (mul_nonneg (SequenceAverages.a0_pos S).le ?_) (supSet_nonneg _ _))
  unfold WalkLocal.aB
  positivity

omit [NeZero N] in
/-- **A family into fields with the Laplacian is a family into fields.** -/
theorem IsWalkFamily.lap_out {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] {κ₁ : ObjKind (S := S) E₁}
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {β B : ℝ} {p : ℤ} {δ : ℝ} {I : Type*}
    {ω : I → RWalk hD RW} {b : I → ℝ} {K : I → Quad S N → E₁ →L[ℂ] (Fine → Mat)}
    (h : IsWalkFamily G κ₁ (fieldLapKind β) 𝔔 B p δ ω b K) :
    IsWalkFamily G κ₁ (fieldKind β) 𝔔 B p δ ω b K := by
  refine ⟨h.b_nonneg, h.reads_last, fun ι Φ hΦ f y hy => ?_, fun ι Φ hΦ f y hy =>
    (fieldKind_le_lap β _ _ y).trans (h.bound ι Φ hΦ f y hy), h.local_quad, h.holo, h.covariant, h.majorant⟩
  refine le_antisymm ?_ ((fieldKind_isBlockNorm β).nonneg _ _ _)
  rw [← h.vanishes_first ι Φ hΦ f y hy]
  exact fieldKind_le_lap β _ _ y

/-- **The family of `𝒫 = S - DΛ`** (`lem:unit-second-entry`, "The projection"): the union of a family `(𝒮_ι)` from
fields to sources with the exponent `1` and the negated products of a family `(𝒟_ι)` from scalar fields to sources
(`p = 0`) and a family `(Λ_ι)` from fields to scalar fields with the Laplacian (`p = 1`); at every admissible quadruple at
which the factors are expansions of `S`, `D`, `Λ`, the union is an expansion of `S - DΛ`. -/
theorem pcal_family {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} (β : ℝ)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {δ : ℝ} (hδ : 0 < δ) (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ RM)
    (hlog : 8 * Real.log S.L ≤ δ * RM) {BD BL BS : ℝ} {ID IL IS : Type}
    {ωD : ID → RWalk hD RW} {bD : ID → ℝ} {KD : ID → Quad S N → (Fine → Mat) →L[ℂ] F1}
    {ωL : IL → RWalk hD RW} {bL : IL → ℝ} {KL : IL → Quad S N → F1 →L[ℂ] (Fine → Mat)}
    {ωS : IS → RWalk hD RW} {bS : IS → ℝ} {KS : IS → Quad S N → F1 →L[ℂ] F1}
    (hDf : IsWalkFamily G (fieldKind β) sourceKind1 𝔔 BD 0 δ ωD bD KD)
    (hLf : IsWalkFamily G (fieldKind1 β) (fieldLapKind β) 𝔔 BL 1 δ ωL bL KL)
    (hSf : IsWalkFamily G (fieldKind1 β) sourceKind1 𝔔 BS 1 (δ / 2) ωS bS KS) :
    ∃ b : IS ⊕ ProdIdx ωD ωL → ℝ,
      IsWalkFamily G (fieldKind1 β) sourceKind1 𝔔
        (BS + (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) * countN2 S.L RW * BD * BL) 1 (δ / 2) (Sum.elim ωS (prodW ωD ωL)) b (Sum.elim KS (fun (x : ProdIdx ωD ωL) (Φ : Quad S N) => -((KD x.1.1 Φ).comp (KL x.1.2 Φ)))) ∧
      ∀ Φ, Admissible hD RW 𝔔 Set.univ Φ → ∀ (Sop : F1 →L[ℂ] F1) (Dop : (Fine → Mat) →L[ℂ] F1)
        (Lop : F1 →L[ℂ] (Fine → Mat)), IsWalkExpansion KS Φ Sop → IsWalkExpansion KD Φ Dop →
        IsWalkExpansion KL Φ Lop → IsWalkExpansion (Sum.elim KS (fun (x : ProdIdx ωD ωL) (Φ : Quad S N) => -((KD x.1.1 Φ).comp (KL x.1.2 Φ)))) Φ (Sop - Dop.comp Lop) := by
  have sk1 := sourceKind1_isBlockNorm (N := N) (S := S)
  have fk := fieldKind_isBlockNorm (N := N) (S := S) β
  have fk1 := fieldKind1_isBlockNorm (N := N) (S := S) β
  have hl0 : 0 ≤ Real.log S.L := Real.log_nonneg (by exact_mod_cast S.Lpos)
  have hp' : 4 * |((1 : ℤ) : ℝ)| * Real.log S.L ≤ δ * RM := by
    simp only [Int.cast_one, abs_one, mul_one]
    linarith
  have hL' := hLf.lap_out
  have f1 := prod_family hsep hDf hL' fk1 fk hδ hr1 hp'
  have hact : ∀ u (g : F1), (sourceKind1 (N := N) (S := S)).act u (-g) =
      -(sourceKind1 (N := N) (S := S)).act u g := fun u g => by
    funext μ x
    show Ad (u x) (-(g μ x)) = -(Ad (u x) (g μ x))
    simp [Ad]
  have f2 := IsWalkFamily.neg_of_blockNorm sk1 hact f1
  have f3 := hSf.sum (f2.congr_params rfl (by norm_num) rfl)
  refine ⟨_, f3.congr_params (by simp only [Int.natAbs_one, pow_one]) rfl rfl, fun Φ hΦ Sop Dop Lop eS eD eL => ?_⟩
  have eP := prod_expansion hsep hDf hL' fk1 fk sk1 hδ hr1 hp' Φ Dop Lop hΦ eD eL
  have eN : IsWalkExpansion (fun (x : {q : ID × IL // (ωD q.1).Linked (ωL q.2)}) Φ =>
      -((KD x.1.1 Φ).comp (KL x.1.2 Φ))) Φ (-(Dop.comp Lop)) := fun f => by
    simpa using (eP f).neg
  have e := eS.sum eN
  rw [← sub_eq_add_neg] at e
  exact e

end WalkFamilies
end CoreLean

end
