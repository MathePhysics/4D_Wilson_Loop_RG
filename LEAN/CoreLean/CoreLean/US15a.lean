module

public import CoreLean.US12c
public import CoreLean.US12d
public import CoreLean.US13
public import CoreLean.DeltaTwoDomain

@[expose] public section

/-! # `lem:unit-second-entry`, US15a: part (i) on one sequence from the families of the earlier lemmata

BALABAN_CORE.tex, proof of `lem:unit-second-entry`, (i), on one walk sequence, at a common rate `δ_u`: the family of `𝒫`
(`pcal_perS`, from `D_𝐔h²_□` of `lem:local-units`(ii) and `λ` of `lem:vertex-walks`(i) at `2δ_u`), that of `G𝒫^T`
(`gpt_perS`, from the walks of `lem:scalar-walk-expansion`(ii), `P` of `lem:projection-walks` and `𝒞_□` at `32δ_u`, and
the families of `G` and `𝔰 ↦ Gf_𝔰` at `2δ_u`), with the families of `GΔ'_π` (`lem:landau-walks`(i)) and of `Δ^{(2)}` on
sources (`delta_src_fam`) at `δ_u`, give (i) (`use_i_perS`).
* `use_i_fams`. -/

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

/-- **The constant of `G𝒫^T`** (`gpt_perS` at the rate `δ`). -/
def gptB (S : SeqDom) (N RW : ℕ) (δ Bt BP BC BG BF : ℝ) : ℝ :=
  BG + (S.toContSeq).c1 (1 / 4) (δ / 16) * countN2 S.L RW * BF *
    (4 * ((S.toContSeq).c1 (1 / 4) (δ / 2 ^ 0) * countN2 S.L RW * Bt * (‖(1 : ℂ)‖ * Real.sqrt N * 1)) +
      (S.toContSeq).c1 (1 / 4) (δ / 2 ^ 3) * countN2 S.L RW * BC *
        (((S.toContSeq).c1 (1 / 4) (δ / 2 ^ 2) * countN2 S.L RW * S.L) * BP *
          ((S.toContSeq).c1 (1 / 4) (δ / 2 ^ 1) * countN2 S.L RW * 1 *
            (4 * ((S.toContSeq).c1 (1 / 4) (δ / 2 ^ 0) * countN2 S.L RW * Bt * (‖(1 : ℂ)‖ * Real.sqrt N * 1))))))

/-- **The constant `θ₁` of (i)** at the rate `δ_u`. -/
def useTheta (S : SeqDom) (RW : ℕ) (δu θR BGP BD2 BP : ℝ) : ℝ :=
  θR + (S.toContSeq).c1 (1 / 4) (δu / 2 ^ 1) * S.L * countN2 S.L RW *
    (((S.toContSeq).c1 (1 / 4) (δu / 2 ^ 0) * S.L ^ 2 * countN2 S.L RW * BGP * BD2) * BP)

/-- **(i) on one sequence** from the families of the earlier lemmata at a common rate. -/
theorem use_i_fams {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {P : Quad S N → Prop}
    (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (β : ℝ) {δu : ℝ} (hδu : 0 < δu)
    (hr : ∀ k : ℕ, k ≤ 3 → (S.toContSeq).r1 (1 / 4) (δu / 2 ^ k) ≤ RM ∧ (S.toContSeq).r1 (1 / 2) (δu / 2 ^ k) ≤ RM ∧
      8 * Real.log S.L ≤ δu / 2 ^ k * RM)
    (hr2 : (S.toContSeq).r1 (1 / 4) (2 * δu) ≤ RM) (hlog2 : 8 * Real.log S.L ≤ 2 * δu * RM)
    (hr32 : ∀ k : ℕ, k ≤ 4 → (S.toContSeq).r1 (1 / 4) (32 * δu / 2 ^ k) ≤ RM ∧
      8 * Real.log S.L ≤ 32 * δu / 2 ^ k * RM)
    (hP : ∀ Φ, P Φ → Admissible hD RW 𝔔 Set.univ Φ)
    (hK : ∀ Φ, P Φ → IsUnit (ckern (piF1 hG DD) (DeltaAD S hG (fun _ => True) logM Φ.U 1 DD (aC_ne S))))
    (hcfg : ∀ Φ, P Φ → (∀ μ x, Φ.U μ x ∈ G.complexified) ∧
      (∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S Φ.U y x ∈ G.complexified) ∧
      IsUnit (CompressedInverse.ckern (piD (S.ef ⁻¹' ΩD)) (DeltaS S.toDomSeq Φ.U (Wf S Φ.U))))
    (h2 : ∀ Φ, P Φ → ∀ c ∈ BlockFormDirichlet.retainedLayerBonds S (S.ef '' (S.ef ⁻¹' ΩD)),
      ContDiffAt ℂ 2 (remMap S (fun _ => True) logM Φ.U c) 0)
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    {θR BD2 BD BL Bt BP BC BG BF : ℝ} {Rop : Quad S N → F1 →L[ℂ] F1}
    -- `GΔ'_π` and `Δ^{(2)}` at `δ_u`
    {IRf : Type} {ωRf : IRf → RWalk hD RW} {KRf : IRf → Quad S N → _}
    (hRf : FamE hD RW G 𝔔 (fieldKind1 β) (fieldKind1 β) θR 0 δu P ωRf KRf
      (fun Φ => Rop Φ))
    (hRop : ∀ Φ, P Φ → ∀ A, piF1 hG DD A = A → Rop Φ A = gvD hG ΩD Φ (deltaPiD hG DD Φ A))
    {ID2 : Type} {ωD2 : ID2 → RWalk hD RW} {KD2 : ID2 → Quad S N → _}
    (hD2 : FamE hD RW G 𝔔 sourceKind1 sourceKind1 BD2 (-2) δu P ωD2 KD2
      (fun Φ => LinearMap.toContinuousLinearMap (delta2D hG DD Φ)))
    -- `D_𝐔h²_□` and `λ` at `2δ_u`
    {ID IL : Type} {ωD : ID → RWalk hD RW} {bD : ID → ℝ} {KD : ID → Quad S N → F0 →L[ℂ] F1}
    {ωL : IL → RWalk hD RW} {bL : IL → ℝ} {KL : IL → Quad S N → F1 →L[ℂ] F0}
    (hDf : IsWalkFamily G (fieldKind β) sourceKind1 𝔔 BD 0 (2 * δu) ωD bD KD)
    (eD : ∀ Φ, P Φ → IsWalkExpansion KD Φ
      ((LinearMap.toContinuousLinearMap (D0L (aC S) Φ.U)).comp (sigD0 N hD)))
    (hLf : IsWalkFamily G (fieldKind1 β) (fieldLapKind β) 𝔔 BL 1 (2 * δu) ωL bL KL)
    (eL : ∀ Φ, P Φ → IsWalkExpansion KL Φ (LinearMap.toContinuousLinearMap (lamD hG DD Φ)))
    -- the scalar walks (ii), `P`, `𝒞_□` at `32δ_u`
    {IT IP : Type} {ωT : IT → RWalk hD RW} (W : IT → Config N (SequenceAverages.N0 S) → Module.End ℂ F0)
    {b3 : Fin 4 → IT → ℝ}
    (hT3 : ∀ μ, IsWalkFamily G sourceKind (divKind β) 𝔔 Bt 0 (32 * δu) ωT (b3 μ)
      (fun j Φ => embC (LinearMap.toContinuousLinearMap (aC S • W j Φ.U * DbwL S Φ.U μ))))
    (eT3 : ∀ μ Φ, P Φ → IsWalkExpansion
      (fun j Φ => embC (LinearMap.toContinuousLinearMap (aC S • W j Φ.U * DbwL S Φ.U μ))) Φ
      (embC (LinearMap.toContinuousLinearMap (aC S • Gp' S.toDomSeq Φ.U (Wf S Φ.U) DD * DbwL S Φ.U μ))))
    {ωP : IP → RWalk hD RW} {bP : IP → ℝ} {KP : IP → Quad S N → F0 →L[ℂ] F0}
    (hPf : IsWalkFamily G sourceKind (fieldKind β) 𝔔 BP (-1) (32 * δu) ωP bP KP)
    (eP : ∀ Φ, P Φ → IsWalkExpansion KP Φ (LinearMap.toContinuousLinearMap (PsD S hG (fun _ => True) logM Φ.U 1 DD)))
    {bC : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → ℝ}
    (hCf : IsWalkFamily G (fieldKind β) (divKind β) 𝔔 BC 0 (32 * δu) (walkZ hD RW) bC
      (fun q _ => LinearMap.toContinuousLinearMap (CopL hD q.1)))
    -- `G` and `𝔰 ↦ Gf_𝔰` at `2δ_u`
    {IW IW' : Type} {ωW : IW → RWalk hD RW} {bW : IW → ℝ} {KW : IW → Quad S N → F1 →L[ℂ] F1}
    {ωW' : IW' → RWalk hD RW} {bW' : IW' → ℝ} {KW' : IW' → Quad S N → E3 →L[ℂ] F1}
    (hW : IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 BG 1 (2 * δu) ωW bW KW)
    (eW : ∀ Φ, P Φ → IsWalkExpansion KW Φ (LinearMap.toContinuousLinearMap (gvD hG ΩD Φ)))
    (hW' : IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 BF 1 (2 * δu) ωW' bW' KW') (hW'l : ∀ i, (ωW' i).last.2 = 0)
    (eW' : ∀ Φ, P Φ → IsWalkExpansion KW' Φ (LinearMap.toContinuousLinearMap (gvD hG ΩD Φ ∘ₗ fSource Φ.U))) :
    let BGP := gptB S N RW (32 * δu) Bt BP BC BG BF
    let BPc := 1 + (S.toContSeq).c1 (1 / 4) (2 * δu) * (S.L : ℝ) * countN2 S.L RW * BD * BL
    let θ₁ := useTheta S RW δu θR BGP BD2 BPc
    let c := fun (α : ℝ) (k : ℕ) => (S.toContSeq).c1 α (δu / 2 ^ k)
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
    c (1 / 2) 3 * countN2 S.L RW * θ₁ ≤ 1 / 2 →
    ∃ (bO : ProdIdx (serW ωR1) ωW → ℝ) (bO' : ProdIdx (serW ωR1) ωW' → ℝ),
      IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 (c (1 / 4) 3 * S.L * countN2 S.L RW * (2 * θ₁) * BG) 1 (δu / 16)
        ωO bO KO ∧
      IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 (c (1 / 4) 3 * S.L * countN2 S.L RW * (2 * θ₁) * BF) 1 (δu / 16)
        ωO' bO' KO' ∧ (∀ i, (ωO' i).last.2 = 0) ∧
      (∃ b : IW ⊕ ProdIdx (serW ωR1) ωW → ℝ, IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔
        (BG + c (1 / 4) 3 * S.L * countN2 S.L RW * (2 * θ₁) * BG) 1 (δu / 16) (Sum.elim ωW ωO) b (Sum.elim KW KO)) ∧
      (∃ b : IW' ⊕ ProdIdx (serW ωR1) ωW' → ℝ, IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔
        (BF + c (1 / 4) 3 * S.L * countN2 S.L RW * (2 * θ₁) * BF) 1 (δu / 16) (Sum.elim ωW' ωO') b
        (Sum.elim KW' KO')) ∧
      ∀ Φ, P Φ →
        IsUnit (ckern (piF1 hG DD) (DeltaAD S hG (fun _ => True) logM Φ.U 1 DD (aC_ne S) -
          deltaPiD hG DD Φ - pcalTD hG DD Φ ∘ₗ delta2D hG DD Φ ∘ₗ pcalD hG DD Φ)) ∧
        IsWalkExpansion (Sum.elim KW KO) Φ (LinearMap.toContinuousLinearMap (g1D hG DD Φ)) ∧
        IsWalkExpansion (Sum.elim KW' KO') Φ (LinearMap.toContinuousLinearMap (g1D hG DD Φ ∘ₗ fSource Φ.U)) ∧
        IsWalkExpansion KO Φ (LinearMap.toContinuousLinearMap (g1D hG DD Φ - gvD hG ΩD Φ)) ∧
        IsWalkExpansion KO' Φ (LinearMap.toContinuousLinearMap ((g1D hG DD Φ - gvD hG ΩD Φ) ∘ₗ fSource Φ.U)) := by
  intro BGP BPc θ₁ c ωGP KGP ωPc KPc ωR1 KR1 ωO KO ωO' KO' hθ
  have sk1 := sourceKind1_isBlockNorm (N := N) (S := S)
  have dk := divKind_isBlockNorm (N := N) (S := S) β
  have fk1 := fieldKind1_isBlockNorm (N := N) (S := S) β
  -- `𝒫` at `2δ_u`, read at `δ_u`
  have hPc := (pcal_perS hG β hsep (by positivity : 0 < 2 * δu) hr2 hlog2 hP hDf eD hLf eL).congr rfl rfl
    (show 2 * δu / 2 = δu by ring) fun _ _ => rfl
  -- `G𝒫^T` at `32δ_u`, read at `δ_u`
  have e16 : 32 * δu / 16 = 2 * δu := by ring
  have hGx : FamE hD RW G 𝔔 sourceKind1 (fieldKind1 β) BG 1 (32 * δu / 16) P ωW KW
      (fun Φ => LinearMap.toContinuousLinearMap (gvD hG ΩD Φ)) := by
    rw [e16]; exact ⟨_, hW, eW⟩
  have hFx : FamE hD RW G 𝔔 (divKind β) (fieldKind1 β) BF 1 (32 * δu / 16) P ωW' KW'
      (fun Φ => LinearMap.toContinuousLinearMap (gvD hG ΩD Φ ∘ₗ fSource Φ.U)) := by
    rw [e16]; exact ⟨_, hW', eW'⟩
  have hGP := (gpt_perS hG β hsep (by positivity : 0 < 32 * δu) hr32 hP W hT3 eT3 hPf eP hCf
    hGx hFx).congr rfl rfl
    (show 32 * δu / 16 / 2 = δu by ring) fun _ _ => rfl
  have hδ2 : δu ≤ 2 * δu := by linarith
  -- `Δ^{(2)}` reads a form on the bonds of `Ω_D` only, and its values vanish off them
  have hRM : 2 * S.L ≤ S.R * S.L ^ S.mM :=
    (by omega : 2 * S.L ≤ S.R).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hprod : ∀ Φ, P Φ → ∀ A, gptOp hG hD Φ (delta2D hG DD Φ (pcalW hG hD Φ A)) =
      gvD hG ΩD Φ (pcalTD hG DD Φ (delta2D hG DD Φ (pcalD hG DD Φ A))) := fun Φ hΦ A => by
    have hc := delta2D_cut hG Fact.out hRM hn Φ (h2 Φ hΦ)
    have e : retainedDirichletBondCut ΩD (pcalW hG hD Φ A) = retainedDirichletBondCut ΩD (pcalD hG DD Φ A) := by
      funext μ
      exact Set.indicator_congr fun x hx => pcalW_eq hG hD Φ A μ hx.1
    rw [← (hc (pcalW hG hD Φ A)).1, e, (hc _).1]
    refine gptOp_eq hG hD Φ (hcfg Φ hΦ).1 (hcfg Φ hΦ).2.1 (hcfg Φ hΦ).2.2 fun μ x hx => ?_
    rw [← (hc (pcalD hG DD Φ A)).2]
    refine Set.indicator_of_notMem ?_ _
    intro h
    exact hx h.1
  exact use_i_perS hG h28 hsep β hδu hr hP hK hRf hRop hGP hD2 hPc hprod (hW.mono_rate sk1.nonneg hδ2) eW
    (hW'.mono_rate dk.nonneg hδ2) hW'l eW' hθ

end WalkFamilies
end CoreLean

end
