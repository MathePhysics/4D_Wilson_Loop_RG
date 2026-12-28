module

public import CoreLean.US15a
public import CoreLean.US15c

@[expose] public section

/-! # `lem:unit-second-entry`, US15d1: part (i) on the local domains of the statement

BALABAN_CORE.tex, `lem:unit-second-entry`(i): the families of `use_i_fams` on a family `𝔔_X` of local domains, moved to
`𝔔 ⊆ 𝔔_X` and to a rate `δ_I ≤ δ_u/16`, with the constants `C_Iγ` and `C_I` (the conditions on `C_I` as hypotheses);
and the families of `G₁ - G` and of `𝔰 ↦ G₁f_𝔰` (ending with the radius `0`) that part (ii) takes.
* `use_i_target`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SFBounds
  CompressedInverse WalkIdentities PairConcrete SmallFieldBlocks SmallFieldDecay
open Classical

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} {ΩD : Set (Tor (ellT S.L S.mT))} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "F0" => Fine → Mat
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "E3" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "DD" => S.ef ⁻¹' ΩD
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

/-- **Part (i) on the local domains of the statement.** -/
theorem use_i_target {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}
    {𝔔X : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {PX : Quad S N → Prop}
    (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (β : ℝ) {δu : ℝ} (hδu : 0 < δu)
    (hr : ∀ k : ℕ, k ≤ 3 → (S.toContSeq).r1 (1 / 4) (δu / 2 ^ k) ≤ RM ∧ (S.toContSeq).r1 (1 / 2) (δu / 2 ^ k) ≤ RM ∧
      8 * Real.log S.L ≤ δu / 2 ^ k * RM)
    (hr2 : (S.toContSeq).r1 (1 / 4) (2 * δu) ≤ RM) (hlog2 : 8 * Real.log S.L ≤ 2 * δu * RM)
    (hr32 : ∀ k : ℕ, k ≤ 4 → (S.toContSeq).r1 (1 / 4) (32 * δu / 2 ^ k) ≤ RM ∧
      8 * Real.log S.L ≤ 32 * δu / 2 ^ k * RM)
    (hP : ∀ Φ, PX Φ → Admissible hD RW 𝔔X Set.univ Φ)
    (hK : ∀ Φ, PX Φ → IsUnit (ckern (piF1 hG DD) (DeltaAD S hG (fun _ => True) logM Φ.U 1 DD (aC_ne S))))
    (hcfg : ∀ Φ, PX Φ → (∀ μ x, Φ.U μ x ∈ G.complexified) ∧
      (∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S Φ.U y x ∈ G.complexified) ∧
      IsUnit (CompressedInverse.ckern (piD (S.ef ⁻¹' ΩD)) (DeltaS S.toDomSeq Φ.U (Wf S Φ.U))))
    (h2 : ∀ Φ, PX Φ → ∀ c ∈ BlockFormDirichlet.retainedLayerBonds S (S.ef '' (S.ef ⁻¹' ΩD)),
      ContDiffAt ℂ 2 (remMap S (fun _ => True) logM Φ.U c) 0)
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    {θR BD2 BD BL Bt BP BC BG BF : ℝ} {Rop : Quad S N → F1 →L[ℂ] F1}
    -- `GΔ'_π` and `Δ^{(2)}` at `δ_u`
    {IRf : Type} {ωRf : IRf → RWalk hD RW} {KRf : IRf → Quad S N → _}
    (hRf : FamE hD RW G 𝔔X (fieldKind1 β) (fieldKind1 β) θR 0 δu PX ωRf KRf
      (fun Φ => Rop Φ))
    (hRop : ∀ Φ, PX Φ → ∀ A, piF1 hG DD A = A → Rop Φ A = gvD hG ΩD Φ (deltaPiD hG DD Φ A))
    {ID2 : Type} {ωD2 : ID2 → RWalk hD RW} {KD2 : ID2 → Quad S N → _}
    (hD2 : FamE hD RW G 𝔔X sourceKind1 sourceKind1 BD2 (-2) δu PX ωD2 KD2
      (fun Φ => LinearMap.toContinuousLinearMap (delta2D hG DD Φ)))
    -- `D_𝐔h²_□` and `λ` at `2δ_u`
    {ID IL : Type} {ωD : ID → RWalk hD RW} {bD : ID → ℝ} {KD : ID → Quad S N → F0 →L[ℂ] F1}
    {ωL : IL → RWalk hD RW} {bL : IL → ℝ} {KL : IL → Quad S N → F1 →L[ℂ] F0}
    (hDf : IsWalkFamily G (fieldKind β) sourceKind1 𝔔X BD 0 (2 * δu) ωD bD KD)
    (eD : ∀ Φ, PX Φ → IsWalkExpansion KD Φ
      ((LinearMap.toContinuousLinearMap (D0L (aC S) Φ.U)).comp (sigD0 N hD)))
    (hLf : IsWalkFamily G (fieldKind1 β) (fieldLapKind β) 𝔔X BL 1 (2 * δu) ωL bL KL)
    (eL : ∀ Φ, PX Φ → IsWalkExpansion KL Φ (LinearMap.toContinuousLinearMap (lamD hG DD Φ)))
    -- the scalar walks (ii), `PX`, `𝒞_□` at `32δ_u`
    {IT IP : Type} {ωT : IT → RWalk hD RW} (W : IT → Config N (SequenceAverages.N0 S) → Module.End ℂ F0)
    {b3 : Fin 4 → IT → ℝ}
    (hT3 : ∀ μ, IsWalkFamily G sourceKind (divKind β) 𝔔X Bt 0 (32 * δu) ωT (b3 μ)
      (fun j Φ => embC (LinearMap.toContinuousLinearMap (aC S • W j Φ.U * DbwL S Φ.U μ))))
    (eT3 : ∀ μ Φ, PX Φ → IsWalkExpansion
      (fun j Φ => embC (LinearMap.toContinuousLinearMap (aC S • W j Φ.U * DbwL S Φ.U μ))) Φ
      (embC (LinearMap.toContinuousLinearMap (aC S • Gp' S.toDomSeq Φ.U (Wf S Φ.U) DD * DbwL S Φ.U μ))))
    {ωP : IP → RWalk hD RW} {bP : IP → ℝ} {KP : IP → Quad S N → F0 →L[ℂ] F0}
    (hPf : IsWalkFamily G sourceKind (fieldKind β) 𝔔X BP (-1) (32 * δu) ωP bP KP)
    (eP : ∀ Φ, PX Φ → IsWalkExpansion KP Φ (LinearMap.toContinuousLinearMap (PsD S hG (fun _ => True) logM Φ.U 1 DD)))
    {bC : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → ℝ}
    (hCf : IsWalkFamily G (fieldKind β) (divKind β) 𝔔X BC 0 (32 * δu) (walkZ hD RW) bC
      (fun q _ => LinearMap.toContinuousLinearMap (CopL hD q.1)))
    -- `G` and `𝔰 ↦ Gf_𝔰` at `2δ_u`
    {IW IW' : Type} {ωW : IW → RWalk hD RW} {bW : IW → ℝ} {KW : IW → Quad S N → F1 →L[ℂ] F1}
    {ωW' : IW' → RWalk hD RW} {bW' : IW' → ℝ} {KW' : IW' → Quad S N → E3 →L[ℂ] F1}
    (hW : IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔X BG 1 (2 * δu) ωW bW KW)
    (eW : ∀ Φ, PX Φ → IsWalkExpansion KW Φ (LinearMap.toContinuousLinearMap (gvD hG ΩD Φ)))
    (hW' : IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔X BF 1 (2 * δu) ωW' bW' KW') (hW'l : ∀ i, (ωW' i).last.2 = 0)
    (eW' : ∀ Φ, PX Φ → IsWalkExpansion KW' Φ (LinearMap.toContinuousLinearMap (gvD hG ΩD Φ ∘ₗ fSource Φ.U)))
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} (h𝔔X : ∀ q r Φ, Φ ∈ 𝔔 q r → Φ ∈ 𝔔X q r)
    {P : Quad S N → Prop} (hPP : ∀ Φ, P Φ → PX Φ) {CI γ δI : ℝ} (hδI : δI ≤ δu / 16) :
    let BGP := gptB S N RW (32 * δu) Bt BP BC BG BF
    let BPc := 1 + (S.toContSeq).c1 (1 / 4) (2 * δu) * (S.L : ℝ) * countN2 S.L RW * BD * BL
    let θ₁ := useTheta S RW δu θR BGP BD2 BPc
    let BO := (S.toContSeq).c1 (1 / 4) (δu / 2 ^ 3) * S.L * countN2 S.L RW * (2 * θ₁) * BG
    let BO' := (S.toContSeq).c1 (1 / 4) (δu / 2 ^ 3) * S.L * countN2 S.L RW * (2 * θ₁) * BF
    -- the families: `G𝒫^T`, `𝒫`, `ℛ^{(1)}`, its chains, their products with `G` and `𝔰 ↦ Gf_𝔰`
    let ωGP := gptW hD ωT ωP ωW ωW'
    let KGP := gptK hG hD (ωT := ωT) (ωP := ωP) (ωF := ωW') W KP KW KW'
    let ωPc := Sum.elim (walkZ hD RW) (prodW ωD ωL)
    let KPc := Sum.elim (fun (q : DCube hD) (_ : Quad S N) => hmul1L (h2D hD q.1))
      (fun (x : ProdIdx ωD ωL) (Φ : Quad S N) => -((KD x.1.1 Φ).comp (KL x.1.2 Φ)))
    let ωR1 := Sum.elim ωRf (prodW (prodW ωGP ωD2) ωPc)
    let KR1 := Sum.elim KRf (prodK (ω := prodW ωGP ωD2) (ω' := ωPc) (prodK (ω := ωGP) (ω' := ωD2) KGP KD2) KPc)
    let ωO := prodW (serW ωR1) ωW
    let KO := prodK (ω := serW ωR1) (ω' := ωW) (serK (ω := ωR1) KR1) KW
    let ωO' := prodW (serW ωR1) ωW'
    let KO' := prodK (ω := serW ωR1) (ω' := ωW') (serK (ω := ωR1) KR1) KW'
    (S.toContSeq).c1 (1 / 2) (δu / 2 ^ 3) * countN2 S.L RW * θ₁ ≤ 1 / 2 →
    BO ≤ CI * γ → BO' ≤ CI * γ → BG + BO ≤ CI → BF + BO' ≤ CI →
    (∃ (bO : ProdIdx (serW ωR1) ωW → ℝ) (bO' : ProdIdx (serW ωR1) ωW' → ℝ),
      IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 (CI * γ) 1 δI ωO bO KO ∧
      IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 (CI * γ) 1 δI ωO' bO' KO' ∧
      (∃ b : IW ⊕ ProdIdx (serW ωR1) ωW → ℝ, IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 CI 1 δI (Sum.elim ωW ωO) b
        (Sum.elim KW KO)) ∧
      (∃ b : IW' ⊕ ProdIdx (serW ωR1) ωW' → ℝ, IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 CI 1 δI (Sum.elim ωW' ωO') b
        (Sum.elim KW' KO')) ∧
      ∀ Φ, P Φ →
        IsUnit (ckern (piF1 hG DD) (DeltaAD S hG (fun _ => True) logM Φ.U 1 DD (aC_ne S) -
          deltaPiD hG DD Φ - pcalTD hG DD Φ ∘ₗ delta2D hG DD Φ ∘ₗ pcalD hG DD Φ)) ∧
        IsWalkExpansion KW Φ (LinearMap.toContinuousLinearMap (gvD hG ΩD Φ)) ∧
        IsWalkExpansion KW' Φ (LinearMap.toContinuousLinearMap (gvD hG ΩD Φ ∘ₗ fSource Φ.U)) ∧
        IsWalkExpansion KO Φ (LinearMap.toContinuousLinearMap (g1D hG DD Φ - gvD hG ΩD Φ)) ∧
        IsWalkExpansion KO' Φ (LinearMap.toContinuousLinearMap ((g1D hG DD Φ - gvD hG ΩD Φ) ∘ₗ fSource Φ.U))) ∧
    FamE hD RW G 𝔔 sourceKind1 (fieldKind1 β) BO 1 (δu / 16) P ωO KO
      (fun Φ => LinearMap.toContinuousLinearMap (g1D hG DD Φ - gvD hG ΩD Φ)) ∧
    FamE hD RW G 𝔔 (divKind β) (fieldKind1 β) (BF + BO') 1 (δu / 16) P (Sum.elim ωW' ωO') (Sum.elim KW' KO')
      (fun Φ => LinearMap.toContinuousLinearMap (g1D hG DD Φ ∘ₗ fSource Φ.U)) ∧
    ∀ i, (Sum.elim ωW' ωO' i).last.2 = 0 := by
  intro BGP BPc θ₁ BO BO' ωGP KGP ωPc KPc ωR1 KR1 ωO KO ωO' KO' hθ h1 hOγ h3 h4
  have sk1 := sourceKind1_isBlockNorm (N := N) (S := S)
  have dk := divKind_isBlockNorm (N := N) (S := S) β
  have hθ' : (S.toContSeq).c1 (1 / 2) (δu / 2 ^ 3) * countN2 S.L RW * θ₁ ≤ 1 / 2 := hθ
  obtain ⟨bO, bO', hO, hO', hO'l, ⟨b1, hU1⟩, ⟨b2, hU2⟩, hx⟩ :=
    use_i_fams hG h28 hsep β hδu hr hr2 hlog2 hr32 hP hK hcfg h2 hn hRf hRop hD2 hDf eD hLf eL W hT3 eT3 hPf eP hCf hW eW hW'
      hW'l eW' hθ'
  have r1 : δI ≤ δu / 16 := hδI
  refine ⟨⟨bO, bO',
    ((hO.mono_dom h𝔔X).mono_rate sk1.nonneg r1).mono_const h1,
    ((hO'.mono_dom h𝔔X).mono_rate dk.nonneg r1).mono_const hOγ,
    ⟨b1, ((hU1.mono_dom h𝔔X).mono_rate sk1.nonneg r1).mono_const h3⟩,
    ⟨b2, ((hU2.mono_dom h𝔔X).mono_rate dk.nonneg r1).mono_const h4⟩,
    fun Φ hΦ => ⟨(hx Φ (hPP Φ hΦ)).1, eW Φ (hPP Φ hΦ), eW' Φ (hPP Φ hΦ), (hx Φ (hPP Φ hΦ)).2.2.2.1,
      (hx Φ (hPP Φ hΦ)).2.2.2.2⟩⟩,
    ⟨_, hO.mono_dom h𝔔X, fun Φ hΦ => (hx Φ (hPP Φ hΦ)).2.2.2.1⟩,
    ⟨_, hU2.mono_dom h𝔔X, fun Φ hΦ => (hx Φ (hPP Φ hΦ)).2.2.1⟩, fun i => ?_⟩
  rcases i with i | i
  · exact hW'l i
  · exact hO'l i

end WalkFamilies
end CoreLean

end
