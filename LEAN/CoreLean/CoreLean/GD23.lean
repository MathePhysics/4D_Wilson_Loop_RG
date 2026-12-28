module

public import CoreLean.GD22
public import CoreLean.WalkProdIdx
public import CoreLean.WalkEnds0

@[expose] public section

/-! # `lem:g-walks`: the family of `G` from the families of `G_0` and `πR_Gπ`

BALABAN_CORE.tex, proof of `lem:g-walks` (l. 9984–9988): "the series `Σ_{n≥1}(πR_Gπ)^n` is a family by
`lem:walk-expansion-product`(ii); `G = G_0 + G_0Σ_{n≥1}(πR_Gπ)^n`". With a family of `πR_Gπ` with the constants
`(θ, 0, δ)` and `c₁(½, δ/2)N''θ ≤ ½`, `lem:walk-expansion-product`(ii) gives the family of `Σ_{n≥1}(πR_Gπ)^n` with
`(2θ, 0, δ/2)` and, at an admissible configuration, a two-sided inverse `S` of `I - πR_Gπ` whose expansion is `S - I`;
part (i) gives the product of the family of `G_0` (the terms `h_□G_□h_□`, from `1`-forms to fields, exponent `1`) with it;
the union with the family of `G_0` is an expansion of `G_0 + G_0(S - I) = G_0S`, which is `G` (`vector_cinv_of_inverse`).
* `gwChainIdx`, `gwChainW`, `gwChainK`, `gwGW`, `gwGK`, `gw_G_family`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SmallFieldDecay CompressedInverse WalkIdentities
open scoped Classical

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]
variable {G : GaugeGroup N} (hG : G.LieInput)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "cl" => LinearMap.toContinuousLinearMap
local notation "DD" => S.ef ⁻¹' ΩD

/-- The chains of linked indices of the family of `R` (the indices of the series `Σ_{n ≥ 1} R^n`). -/
abbrev gwChainIdx {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ} {IR : Type}
    (ωR : IR → RWalk hD RW) : Type :=
  {l : List IR // l ≠ [] ∧ l.IsChain fun ι ι' => (ωR ι).Linked (ωR ι')}

/-- The walk of a chain of the family of `R`. -/
abbrev gwChainW {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ} {IR : Type}
    (ωR : IR → RWalk hD RW) (j : gwChainIdx ωR) : RWalk hD RW :=
  chainRW ωR j.1 j.2.1 j.2.2

/-- The term of a chain of the family of `R`: `R_{ι₁}⋯R_{ι_n}`. -/
abbrev gwChainK {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ} {IR : Type}
    {ωR : IR → RWalk hD RW} (KR : IR → Quad S N → Forms →L[ℂ] Forms) (j : gwChainIdx ωR) (Φ : Quad S N) :
    Forms →L[ℂ] Forms :=
  j.1.foldr (fun ι T => (KR ι Φ).comp T) (ContinuousLinearMap.id ℂ Forms)

/-- **The walks of the family of `G`**: those of `G₀` and of the products of `G₀` with the chains of `R`. -/
abbrev gwGW {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ} {I0 IR : Type}
    (ω0 : I0 → RWalk hD RW) (ωR : IR → RWalk hD RW) : I0 ⊕ ProdIdx ω0 (gwChainW ωR) → RWalk hD RW :=
  Sum.elim ω0 (prodW ω0 (gwChainW ωR))

/-- **The terms of the family of `G`**: `G₀` and `G₀R_{ι₁}⋯R_{ι_n}`. -/
abbrev gwGK {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ} {I0 IR : Type}
    {ω0 : I0 → RWalk hD RW} {ωR : IR → RWalk hD RW} (K0 : I0 → Quad S N → Forms →L[ℂ] Forms)
    (KR : IR → Quad S N → Forms →L[ℂ] Forms) : I0 ⊕ ProdIdx ω0 (gwChainW ωR) → Quad S N → Forms →L[ℂ] Forms :=
  Sum.elim K0 (prodK K0 (gwChainK KR))

/-- **The family of `G`** from a family of `G_0` (fields, exponent `1`) and a family of `πR_Gπ` (exponent `0`). -/
theorem gw_G_family {RW : ℕ} (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {P : Quad S N → Prop} (β : ℝ)
    {θ δ B0 : ℝ} (hδ : 0 < δ)
    (hr1 : (S.toContSeq).r1 (1 / 4) (δ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr2 : (S.toContSeq).r1 (1 / 2) (δ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hsmall : (S.toContSeq).c1 (1 / 2) (δ / 2) * countN2 S.L RW * θ ≤ 1 / 2)
    (hP : ∀ Φ, P Φ → Admissible hD RW 𝔔 Set.univ Φ)
    (hM2 : 2 ≤ S.mM) (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (hRMT : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    (hK : ∀ Φ, P Φ → ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piF1 hG (scalarCubeDir hM hR hme heM hD q)) (vectorCubeOp hM hR hme heM hD hG Φ.U q)))
    {IR : Type} {ωR : IR → RWalk hD RW} {KR : IR → Quad S N → Forms →L[ℂ] Forms}
    (hRf : HasFamE G sourceKind1 sourceKind1 𝔔 θ 0 δ P ωR KR (fun Φ => cl ((piF1 hG DD *
      WalkIdentities.RG (Asop S hG Φ.U) (Asop S hG Φ.U - DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'))
      (vectorCubeProjectionPart hM hR hme heM hD hG Φ.U) (fun q => HL (hWDir S hM hR hD q))
      (vectorCubeGreen hM hR hme heM hD hG Φ.U)) * piF1 hG DD)))
    {I0 : Type} {ω0 : I0 → RWalk hD RW} {b0 : I0 → ℝ} {K0 : I0 → Quad S N → Forms →L[ℂ] Forms}
    (h0 : IsWalkFamily G (sourceKind1 (N := N) (S := S)) (fieldKind1 β) 𝔔 B0 1 δ ω0 b0 K0)
    (hx0 : ∀ Φ, P Φ → IsWalkExpansion K0 Φ (cl (WalkIdentities.G0 (fun q => HL (hWDir S hM hR hD q))
      (vectorCubeGreen hM hR hme heM hD hG Φ.U))))
    (h0r : ∀ ι, (ω0 ι).first.2 = 0) (h0L : LieValued G K0)
    (h0V : ∀ ι Φ f μ x, x ∉ enl (ω0 ι).first.1 0 → K0 ι Φ f μ x = 0) :
    ∃ b : I0 ⊕ ProdIdx ω0 (gwChainW ωR) → ℝ,
      (∀ ι, (gwGW ω0 ωR ι).first.2 = 0) ∧ LieValued G (gwGK (ω0 := ω0) (ωR := ωR) K0 KR) ∧
      (∀ i Φ f μ x, x ∉ enl (gwGW ω0 ωR i).first.1 0 → gwGK (ω0 := ω0) (ωR := ωR) K0 KR i Φ f μ x = 0) ∧
      IsWalkFamily G (sourceKind1 (N := N) (S := S)) (fieldKind1 β) 𝔔
        (B0 + (S.toContSeq).c1 (1 / 4) (δ / 2) * (S.L : ℝ) ^ (0 : ℤ).natAbs * countN2 S.L RW * B0 * (2 * θ)) 1
        (δ / 2 / 2) (gwGW ω0 ωR) b (gwGK K0 KR) ∧
      ∀ Φ, P Φ → IsWalkExpansion (gwGK (ω0 := ω0) (ωR := ωR) K0 KR) Φ (cl (GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'))) := by
  obtain ⟨bR, hRfam, hRx⟩ := hRf
  obtain ⟨hwi, hwii⟩ := walk_expansion_product (hD := hD) (RW := RW) G h28 hsep
  obtain ⟨ωS, hSc, hSfam, hSexp⟩ := hwii (sourceKind1 (N := N) (S := S)) sourceKind1_isBlockNorm 𝔔 θ δ ωR bR KR
    hRfam hδ hr2 hsmall
  -- the walks of the series are the walks of the chains
  obtain rfl : ωS = gwChainW ωR := funext fun j => RWalk.ext_cubes (hSc j)
  have h0' := h0.mono_rate src1_nonneg (show δ / 2 ≤ δ by linarith)
  obtain ⟨-, ωP, hPc, hPfam, hPexp⟩ := hwi (sourceKind1 (N := N) (S := S)) sourceKind1 (fieldKind1 β)
    sourceKind1_isBlockNorm sourceKind1_isBlockNorm (fieldKind1_isBlockNorm β) 𝔔 B0 (2 * θ) 1 0 (δ / 2) ω0 b0 K0
    (gwChainW ωR) _ _ h0' hSfam (by positivity) hr1 (by simp only [Int.cast_zero, abs_zero, mul_zero, zero_mul]; positivity)
  -- the walks of the products are the composed walks
  obtain rfl : ωP = prodW ω0 (gwChainW ωR) := funext fun q => RWalk.ext_cubes (hPc q)
  have h0'' := (h0.mono_rate src1_nonneg (show δ / 2 / 2 ≤ δ by linarith)).congr_params rfl
    (show (1 : ℤ) = 1 + 0 by norm_num) rfl
  refine ⟨_, ?_, fun i Φ f μ x => by
      rcases i with ι | q
      exacts [h0L ι Φ f μ x, h0L q.1.1 Φ _ μ x],
    fun i Φ f μ x hx => by
      rcases i with ι | q
      · exact h0V ι Φ f μ x hx
      · have hf : (prodW ω0 (gwChainW ωR) q).first = (ω0 q.1.1).first := by
          unfold RWalk.first
          simp only [hPc q]
          exact List.head_append_of_ne_nil (ω0 q.1.1).ne
        exact h0V q.1.1 Φ _ μ x (by rw [← hf]; exact hx),
    (h0''.sum hPfam).congr_params rfl (by norm_num) rfl, fun Φ hΦ => ?_⟩
  · rintro (ι | q)
    · exact h0r ι
    · have hf : (prodW ω0 (gwChainW ωR) q).first = (ω0 q.1.1).first := by
        unfold RWalk.first
        simp only [hPc q]
        exact List.head_append_of_ne_nil (ω0 q.1.1).ne
      exact (congrArg Prod.snd hf).trans (h0r _)
  have hadm := hP Φ hΦ
  obtain ⟨Inv, hInv1, -, hInvx⟩ := hSexp Φ _ hadm (hRx Φ hΦ)
  have hsum := (hx0 Φ hΦ).sum (hPexp Φ _ _ hadm (hx0 Φ hΦ) hInvx)
  -- `G = G_0S`
  have hS : (1 - (piF1 hG DD * WalkIdentities.RG (Asop S hG Φ.U) (Asop S hG Φ.U - DeltaAD S hG (fun _ => True)
      (fun W => LogM (W : Mat)) Φ.U 1 DD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'))
      (vectorCubeProjectionPart hM hR hme heM hD hG Φ.U) (fun q => HL (hWDir S hM hR hD q))
      (vectorCubeGreen hM hR hme heM hD hG Φ.U)) * piF1 hG DD) * Inv.toLinearMap = 1 := by
    refine LinearMap.ext fun J => ?_
    have := congrArg (fun T : Forms →L[ℂ] Forms => T J) hInv1
    simpa using this
  obtain ⟨-, hG0⟩ := vector_cinv_of_inverse hM hR hme heM hD hG Φ.U hM2 hRMS hn hRMT (hK Φ hΦ) _ hS
  have hGsD : GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') =
      WalkIdentities.G0 (fun q => HL (hWDir S hM hR hD q)) (vectorCubeGreen hM hR hme heM hD hG Φ.U) *
        Inv.toLinearMap := hG0
  rw [hGsD]
  convert hsum using 1
  refine ContinuousLinearMap.ext fun J => ?_
  simp

end WalkFamilies
end CoreLean

end
