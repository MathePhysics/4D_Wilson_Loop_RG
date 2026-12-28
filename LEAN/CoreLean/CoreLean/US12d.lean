module

public import CoreLean.AveragingCut
public import CoreLean.US11e

@[expose] public section

/-! # `lem:unit-second-entry`, US12d: part (i) on one sequence

BALABAN_CORE.tex, proof of `lem:unit-second-entry`, (i): from the families of `GΔ'_π`, `G𝒫^T`, `Δ^{(2)}` on sources,
`𝒫`, `G` and `𝔰 ↦ Gf_𝔰` (the last ending with the radius `0`), `use_i_last` gives the invertibility of
`Δ_𝖺 - Δ'_π - Δ^{(2)}_π` and the families `O`, `O'` of `G₁ - G` and `𝔰 ↦ (G₁ - G)f_𝔰`; their unions with the families of
`G` and `𝔰 ↦ Gf_𝔰` (`IsWalkFamily.sum`) expand `G₁ = G + (G₁ - G)` and `𝔰 ↦ G₁f_𝔰`.
* `use_i_perS`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SFBounds CompressedInverse

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} {ΩD : Set (Tor (ellT S.L S.mT))} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "E3" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "DD" => S.ef ⁻¹' ΩD

/-- **Part (i) on one sequence** with the families of `G` and `𝔰 ↦ Gf_𝔰` given. -/
theorem use_i_perS {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {P : Quad S N → Prop}
    (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (β : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hr : ∀ k : ℕ, k ≤ 3 → (S.toContSeq).r1 (1 / 4) (δ / 2 ^ k) ≤ RM ∧ (S.toContSeq).r1 (1 / 2) (δ / 2 ^ k) ≤ RM ∧
      8 * Real.log S.L ≤ δ / 2 ^ k * RM)
    (hP : ∀ Φ, P Φ → Admissible hD RW 𝔔 Set.univ Φ)
    (hK : ∀ Φ, P Φ → IsUnit (ckern (piF1 hG DD) (DeltaAD S hG (fun _ => True) logM Φ.U 1 DD (PairConcrete.aC_ne S))))
    {θR BGP BD2 BP BG BF : ℝ} {Rop Agp Apc : Quad S N → F1 →L[ℂ] F1}
    {IRf : Type} {ωRf : IRf → RWalk hD RW} {KRf : IRf → Quad S N → _}
    (hRf : FamE hD RW G 𝔔 (fieldKind1 β) (fieldKind1 β) θR 0 δ P ωRf KRf
      (fun Φ => Rop Φ))
    (hRop : ∀ Φ, P Φ → ∀ A, piF1 hG DD A = A → Rop Φ A = gvD hG ΩD Φ (deltaPiD hG DD Φ A))
    {IGP : Type} {ωGP : IGP → RWalk hD RW} {KGP : IGP → Quad S N → _}
    (hGP : FamE hD RW G 𝔔 sourceKind1 (fieldKind1 β) BGP 1 δ P ωGP KGP
      (fun Φ => Agp Φ))
    {ID2 : Type} {ωD2 : ID2 → RWalk hD RW} {KD2 : ID2 → Quad S N → _}
    (hD2 : FamE hD RW G 𝔔 sourceKind1 sourceKind1 BD2 (-2) δ P ωD2 KD2
      (fun Φ => LinearMap.toContinuousLinearMap (delta2D hG DD Φ)))
    {IPc : Type} {ωPc : IPc → RWalk hD RW} {KPc : IPc → Quad S N → _}
    (hPc : FamE hD RW G 𝔔 (fieldKind1 β) sourceKind1 BP 1 δ P ωPc KPc
      (fun Φ => Apc Φ))
    (hprod : ∀ Φ, P Φ → ∀ A, Agp Φ (delta2D hG DD Φ (Apc Φ A)) =
      gvD hG ΩD Φ (pcalTD hG DD Φ (delta2D hG DD Φ (pcalD hG DD Φ A))))
    {IW IW' : Type} {ωW : IW → RWalk hD RW} {bW : IW → ℝ} {KW : IW → Quad S N → F1 →L[ℂ] F1}
    {ωW' : IW' → RWalk hD RW} {bW' : IW' → ℝ} {KW' : IW' → Quad S N → E3 →L[ℂ] F1}
    (hW : IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 BG 1 δ ωW bW KW)
    (eW : ∀ Φ, P Φ → IsWalkExpansion KW Φ (LinearMap.toContinuousLinearMap (gvD hG ΩD Φ)))
    (hW' : IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 BF 1 δ ωW' bW' KW') (hW'l : ∀ i, (ωW' i).last.2 = 0)
    (eW' : ∀ Φ, P Φ → IsWalkExpansion KW' Φ (LinearMap.toContinuousLinearMap (gvD hG ΩD Φ ∘ₗ fSource Φ.U))) :
    let c := fun (α : ℝ) (k : ℕ) => (S.toContSeq).c1 α (δ / 2 ^ k)
    let θ₁ := θR + c (1 / 4) 1 * S.L * countN2 S.L RW * ((c (1 / 4) 0 * S.L ^ 2 * countN2 S.L RW * BGP * BD2) * BP)
    -- the families: `ℛ^{(1)}`, its chains, their products with `G` and `𝔰 ↦ Gf_𝔰`
    let ωR1 := Sum.elim ωRf (prodW (prodW ωGP ωD2) ωPc)
    let KR1 := Sum.elim KRf (prodK (ω := prodW ωGP ωD2) (ω' := ωPc) (prodK (ω := ωGP) (ω' := ωD2) KGP KD2) KPc)
    let ωO := prodW (serW ωR1) ωW
    let KO := prodK (ω := serW ωR1) (ω' := ωW) (serK (ω := ωR1) KR1) KW
    let ωO' := prodW (serW ωR1) ωW'
    let KO' := prodK (ω := serW ωR1) (ω' := ωW') (serK (ω := ωR1) KR1) KW'
    c (1 / 2) 3 * countN2 S.L RW * θ₁ ≤ 1 / 2 →
    ∃ (bO : ProdIdx (serW ωR1) ωW → ℝ) (bO' : ProdIdx (serW ωR1) ωW' → ℝ),
      IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 (c (1 / 4) 3 * S.L * countN2 S.L RW * (2 * θ₁) * BG) 1 (δ / 16)
        ωO bO KO ∧
      IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 (c (1 / 4) 3 * S.L * countN2 S.L RW * (2 * θ₁) * BF) 1 (δ / 16)
        ωO' bO' KO' ∧ (∀ i, (ωO' i).last.2 = 0) ∧
      (∃ b : IW ⊕ ProdIdx (serW ωR1) ωW → ℝ, IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔
        (BG + c (1 / 4) 3 * S.L * countN2 S.L RW * (2 * θ₁) * BG) 1 (δ / 16) (Sum.elim ωW ωO) b (Sum.elim KW KO)) ∧
      (∃ b : IW' ⊕ ProdIdx (serW ωR1) ωW' → ℝ, IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔
        (BF + c (1 / 4) 3 * S.L * countN2 S.L RW * (2 * θ₁) * BF) 1 (δ / 16) (Sum.elim ωW' ωO') b
        (Sum.elim KW' KO')) ∧
      ∀ Φ, P Φ →
        IsUnit (ckern (piF1 hG DD) (DeltaAD S hG (fun _ => True) logM Φ.U 1 DD (PairConcrete.aC_ne S) -
          deltaPiD hG DD Φ - pcalTD hG DD Φ ∘ₗ delta2D hG DD Φ ∘ₗ pcalD hG DD Φ)) ∧
        IsWalkExpansion (Sum.elim KW KO) Φ (LinearMap.toContinuousLinearMap (g1D hG DD Φ)) ∧
        IsWalkExpansion (Sum.elim KW' KO') Φ (LinearMap.toContinuousLinearMap (g1D hG DD Φ ∘ₗ fSource Φ.U)) ∧
        IsWalkExpansion KO Φ (LinearMap.toContinuousLinearMap (g1D hG DD Φ - gvD hG ΩD Φ)) ∧
        IsWalkExpansion KO' Φ (LinearMap.toContinuousLinearMap ((g1D hG DD Φ - gvD hG ΩD Φ) ∘ₗ fSource Φ.U)) := by
  intro c θ₁ ωR1 KR1 ωO KO ωO' KO' hθ
  have sk1 := sourceKind1_isBlockNorm (N := N) (S := S)
  have dk := divKind_isBlockNorm (N := N) (S := S) β
  have h16 : δ / 16 ≤ δ := by linarith
  have hi := use_i_last hG h28 hsep β hδ hr hP hK hRf hRop hGP hD2 hPc hprod ⟨_, hW, eW⟩ ⟨_, hW', eW'⟩ hW'l hθ
  obtain ⟨hU, hOx, hOx'⟩ := hi
  obtain ⟨bO, hO, eO⟩ := hOx
  obtain ⟨⟨bO', hO', eO'⟩, hO'l⟩ := hOx'
  refine ⟨bO, bO', hO, hO', hO'l, ⟨_, (hW.mono_rate sk1.nonneg h16).sum hO⟩,
    ⟨_, (hW'.mono_rate dk.nonneg h16).sum hO'⟩, fun Φ hΦ => ⟨hU Φ hΦ, ?_, ?_, eO Φ hΦ, eO' Φ hΦ⟩⟩
  · refine IsWalkExpansion.of_eq ((eW Φ hΦ).sum (eO Φ hΦ)) (ContinuousLinearMap.ext fun A => ?_)
    simp only [ContinuousLinearMap.add_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.sub_apply]
    abel
  · refine IsWalkExpansion.of_eq ((eW' Φ hΦ).sum (eO' Φ hΦ)) (ContinuousLinearMap.ext fun A => ?_)
    simp only [ContinuousLinearMap.add_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
      LinearMap.sub_apply]
    abel

end WalkFamilies
end CoreLean

end
