module

public import CoreLean.US1
public import CoreLean.US15d1
public import CoreLean.US15e1

@[expose] public section

/-! # `lem:unit-second-entry`, US15e3: part (i) on one walk sequence

BALABAN_CORE.tex, `lem:unit-second-entry`(i), on one walk sequence `T`: `use_i_target` with `𝔔_X = QXT`, the quadruples
of `thm:walks` on `𝔔_X` and on `𝔔_{ΓX} = QGamXT ⊆ QXT`, and the rates from `LargeFor` at `32δ_u` (`lf_at`).
* `lf_at`, `gptB_nonneg`, `useTheta_nonneg`, `use_i_X`. -/

open scoped Matrix.Norms.L2Operator


noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge SmallFieldBlocks

open scoped Classical
open PairConcrete

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {S : SeqDom} {n : ℕ}

local notation "Fm" => Form1 N (nn (hS S) S.mT S.k n)
local notation "Dat" => (LBond (oldSeq S n) → Mat)
local notation "Cc" => {c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) // c ∈ cO S n}

variable (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "T" => walkSeq S n mw hmw hC
local notation "E3" => (Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) ×
  Form1 N (SequenceAverages.N0 T))

open SmallFieldDecay

omit [NeZero N] in
/-- The numbers of `LargeFor` at `δ/2^k`. -/
lemma lf_at {W : SeqDom} {δ : ℝ} (h : LargeFor (S := W) δ) (k : ℕ) (hk : k ≤ 20) {x : ℝ} (hx : x = δ / 2 ^ k) :
    (W.toContSeq).r1 (1 / 4) x ≤ ((W.R * W.L ^ W.mM : ℕ) : ℝ) ∧ (W.toContSeq).r1 (1 / 2) x ≤ ((W.R * W.L ^ W.mM : ℕ) : ℝ) ∧
      16 * Real.log W.L ≤ x * ((W.R * W.L ^ W.mM : ℕ) : ℝ) := hx ▸ h k hk

omit [NeZero N] in
lemma gptB_nonneg (W : SeqDom) (N RW : ℕ) {δ Bt BP BC BG BF : ℝ} (hBt : 0 ≤ Bt) (hBP : 0 ≤ BP) (hBC : 0 ≤ BC)
    (hBG : 0 ≤ BG) (hBF : 0 ≤ BF) : 0 ≤ gptB W N RW δ Bt BP BC BG BF := by
  unfold gptB
  have := c1_nonneg (S := W) (1 / 4) (δ / 16)
  have := c1_nonneg (S := W) (1 / 4) (δ / 2 ^ 0)
  have := c1_nonneg (S := W) (1 / 4) (δ / 2 ^ 1)
  have := c1_nonneg (S := W) (1 / 4) (δ / 2 ^ 2)
  have := c1_nonneg (S := W) (1 / 4) (δ / 2 ^ 3)
  have : 0 ≤ countN2 W.L RW := by unfold countN2; positivity
  positivity

lemma useTheta_nonneg (W : SeqDom) (RW : ℕ) {δu θR BGP BD2 BP : ℝ} (hθR : 0 ≤ θR) (hBGP : 0 ≤ BGP) (hBD2 : 0 ≤ BD2)
    (hBP : 0 ≤ BP) : 0 ≤ useTheta W RW δu θR BGP BD2 BP := by
  unfold useTheta
  have := c1_nonneg (S := W) (1 / 4) (δu / 2 ^ 1)
  have := c1_nonneg (S := W) (1 / 4) (δu / 2 ^ 0)
  have : 0 ≤ countN2 W.L RW := by unfold countN2; positivity
  positivity

/-- **Part (i) on one walk sequence** from the families on `𝔔_X` at the rates `δ_u`, `2δ_u`, `32δ_u`. -/
theorem use_i_X {G : GaugeGroup N} (hG : G.LieInput) {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R}
    {ΩD : Set (Tor (ellT (T).L (T).mT))} (hD : GridDirichlet T hM hR ΩD) [Fact (S.IsWide ΩD)] {RW RX : ℕ} (h28 : 28 ≤ (T).L)
    (hsep : 27 * ((20 + 2 * RW) * (T).L) ≤ (T).R) (β : ℝ) {ccube cE γ aw cGam cGam' : ℝ} (hRW0 : RW ≠ 0) (hRWX : RW ≠ RX)
    {δu : ℝ} (hδu : 0 < δu) (hLu : LargeFor (S := T) (32 * δu))
    (hKu : ∀ Φ : Quad T N, WalkConfig G T ΩD aw Φ.U →
      IsUnit (ckern (piF1 hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' ΩD)) (DeltaAD T hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' ΩD) (aC_ne T))))
    (hcfg : ∀ Φ : Quad T N, WalkConfig G T ΩD aw Φ.U → (∀ μ x, Φ.U μ x ∈ G.complexified) ∧
      (∀ y ∈ detB (T).toDomSeq, ∀ x ∈ Blk (T).toDomSeq (((T).toDomSeq).sc y) y, Wf T Φ.U y x ∈ G.complexified) ∧
      IsUnit (CompressedInverse.ckern (piD ((T).ef ⁻¹' ΩD)) (DeltaS (T).toDomSeq Φ.U (Wf T Φ.U))))
    -- the averages are twice differentiable at the bonds of `Ω_D`
    (hS2 : ∀ Φ : Quad T N, Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ Φ → ∀ c ∈ retainedLayerBonds T ΩD,
      ContDiffAt ℂ 2 (remMap T (fun _ => True) (fun W => LogM (W : Mat)) Φ.U c) 0)
    (hn : ∀ l, 4 * hS T + 4 ≤ MultiscaleAverages.nn (hS T) (T).mT (T).k l)
    {θR BD2 BD BL Bt BPP BC BG BF : ℝ}
    {ID2 : Type} {ωD2 : ID2 → RWalk hD RW} {KD2 : ID2 → Quad T N → _}
    (hD2 : FamE hD RW G (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) sourceKind1 sourceKind1 BD2 (-2) δu (fun Φ : Quad T N => Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ Φ ∧ WalkConfig G T ΩD aw Φ.U ∧ (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ ∀ x, Φ.ψ x ∈ G.lieC) ωD2 KD2
      (fun Φ => LinearMap.toContinuousLinearMap (delta2D hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' ΩD) Φ)))
    {IR : Type} {ωR : IR → RWalk hD RW} {bR : IR → ℝ} {KR : IR → Quad T N → Form1 N (SequenceAverages.N0 T) →L[ℂ] Form1 N (SequenceAverages.N0 T)}
    (hRfam : IsWalkFamily G (fieldKind1 β) (fieldKind1 β) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) θR 0 δu ωR bR KR)
    (eRfam : ∀ Φ : Quad T N, Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ Φ → WalkConfig G T ΩD aw Φ.U → (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) → (∀ x, Φ.ψ x ∈ G.lieC) → ∃ Rop : Form1 N (SequenceAverages.N0 T) →L[ℂ] Form1 N (SequenceAverages.N0 T), IsWalkExpansion KR Φ Rop ∧
      ∀ A, piF1 hG ((T).ef ⁻¹' ΩD) A = A → Rop A = gvD hG ΩD Φ (deltaPiD hG ((T).ef ⁻¹' ΩD) Φ A))
    {ID IL : Type} {ωDf : ID → RWalk hD RW} {bDf : ID → ℝ} {KDf : ID → Quad T N → (Site (SequenceAverages.N0 T) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 T)}
    {ωL : IL → RWalk hD RW} {bL : IL → ℝ} {KL : IL → Quad T N → Form1 N (SequenceAverages.N0 T) →L[ℂ] (Site (SequenceAverages.N0 T) → Mat)}
    (hDfam : IsWalkFamily G (fieldKind β) sourceKind1 (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) BD 0 (2 * δu) ωDf bDf KDf)
    (eDfam : ∀ Φ : Quad T N, Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ Φ → WalkConfig G T ΩD aw Φ.U → (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) → (∀ x, Φ.ψ x ∈ G.lieC) → IsWalkExpansion KDf Φ ((LinearMap.toContinuousLinearMap (D0L (aC T) Φ.U)).comp (sigD0 N hD)))
    (hLfam : IsWalkFamily G (fieldKind1 β) (fieldLapKind β) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) BL 1 (2 * δu) ωL bL KL)
    (eLfam : ∀ Φ : Quad T N, Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ Φ → WalkConfig G T ΩD aw Φ.U → (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) → (∀ x, Φ.ψ x ∈ G.lieC) → IsWalkExpansion KL Φ (LinearMap.toContinuousLinearMap (lamD hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' ΩD) Φ)))
    {IT IPP : Type} {ωT3 : IT → RWalk hD RW} (W3 : IT → Config N (SequenceAverages.N0 T) → Module.End ℂ (Site (SequenceAverages.N0 T) → Mat))
    {b3 : Fin 4 → IT → ℝ}
    (hT3 : ∀ μ, IsWalkFamily G sourceKind (divKind β) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Bt 0 (32 * δu) ωT3 (b3 μ)
      (fun j Φ => embC (LinearMap.toContinuousLinearMap (aC T • W3 j Φ.U * DbwL T Φ.U μ))))
    (eT3 : ∀ μ (Φ : Quad T N), Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ Φ → WalkConfig G T ΩD aw Φ.U → (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) → (∀ x, Φ.ψ x ∈ G.lieC) → IsWalkExpansion
      (fun j Φ => embC (LinearMap.toContinuousLinearMap (aC T • W3 j Φ.U * DbwL T Φ.U μ))) Φ
      (embC (LinearMap.toContinuousLinearMap (aC T • Gp' (T).toDomSeq Φ.U (Wf T Φ.U) (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' ΩD) * DbwL T Φ.U μ))))
    {ωPP : IPP → RWalk hD RW} {bPP : IPP → ℝ} {KPP : IPP → Quad T N → (Site (SequenceAverages.N0 T) → Mat) →L[ℂ] (Site (SequenceAverages.N0 T) → Mat)}
    (hPPf : IsWalkFamily G sourceKind (fieldKind β) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) BPP (-1) (32 * δu) ωPP bPP KPP)
    (ePP : ∀ Φ : Quad T N, Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ Φ → WalkConfig G T ΩD aw Φ.U → (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) → (∀ x, Φ.ψ x ∈ G.lieC) → IsWalkExpansion KPP Φ
      (LinearMap.toContinuousLinearMap (PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' ΩD))))
    {bCf : {q : Cube T hM hR // (toDomainsDirichlet T hM hR hD).InD q} → ℝ}
    (hCfam : IsWalkFamily G (fieldKind β) (divKind β) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) BC 0 (32 * δu) (walkZ hD RW) bCf
      (fun q _ => LinearMap.toContinuousLinearMap (CopL hD q.1)))
    {IG : Type} {ωG : IG → RWalk hD RW} {bG : IG → ℝ} {KG : IG → Quad T N → Form1 N (SequenceAverages.N0 T) →L[ℂ] Form1 N (SequenceAverages.N0 T)}
    (hGX : IsWalkFamily G sourceKind1 (fieldKind1 β) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) BG 1 (2 * δu) ωG bG KG)
    (eGX : ∀ Φ, (fun Φ : Quad T N => Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ Φ ∧ WalkConfig G T ΩD aw Φ.U ∧ (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ ∀ x, Φ.ψ x ∈ G.lieC) Φ → IsWalkExpansion KG Φ (LinearMap.toContinuousLinearMap (gvD hG ΩD Φ)))
    {IGW : Type} {ωGW : IGW → RWalk hD RW} {bGW : IGW → ℝ} {KGW : IGW → Quad T N → E3 →L[ℂ] Form1 N (SequenceAverages.N0 T)}
    (hGWf : IsWalkFamily G (divKind β) (fieldKind1 β) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) BF 1 (2 * δu) ωGW bGW KGW)
    (hGWl : ∀ i, (ωGW i).last.2 = 0)
    (eGW : ∀ Φ : Quad T N, Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ Φ → WalkConfig G T ΩD aw Φ.U → (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) → (∀ x, Φ.ψ x ∈ G.lieC) → IsWalkExpansion KGW Φ
      (LinearMap.toContinuousLinearMap (gvD hG ΩD Φ ∘ₗ fSource Φ.U)))
    {CI δI : ℝ} (hδI1 : δI ≤ δu / 16) :
    let N2 := countN2 (T).L RW
    let BGP := gptB T N RW (32 * δu) Bt BPP BC BG BF
    let BPc := 1 + ((T).toContSeq).c1 (1 / 4) (2 * δu) * ((T).L : ℝ) * N2 * BD * BL
    let θ₁ := useTheta T RW δu θR BGP BD2 BPc
    let BO := ((T).toContSeq).c1 (1 / 4) (δu / 2 ^ 3) * (T).L * N2 * (2 * θ₁) * BG
    let BO' := ((T).toContSeq).c1 (1 / 4) (δu / 2 ^ 3) * (T).L * N2 * (2 * θ₁) * BF
    let good := fun Φ : Quad T N => Admissible hD RW (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) Set.univ Φ ∧ WalkConfig G T ΩD aw Φ.U ∧
      (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ ∀ x, Φ.ψ x ∈ G.lieC
    -- the families: `G𝒫^T`, `𝒫`, `ℛ^{(1)}`, its chains, their products with `G` and `𝔰 ↦ Gf_𝔰`
    let ωGP := gptW hD ωT3 ωPP ωG ωGW
    let KGP := gptK hG hD (ωT := ωT3) (ωP := ωPP) (ωF := ωGW) W3 KPP KG KGW
    let ωPc := Sum.elim (walkZ hD RW) (prodW ωDf ωL)
    let KPc := Sum.elim (fun (q : DCube hD) (_ : Quad T N) => hmul1L (h2D hD q.1))
      (fun (x : ProdIdx ωDf ωL) (Φ : Quad T N) => -((KDf x.1.1 Φ).comp (KL x.1.2 Φ)))
    let ωR1 := Sum.elim ωR (prodW (prodW ωGP ωD2) ωPc)
    let KR1 := Sum.elim KR (prodK (ω := prodW ωGP ωD2) (ω' := ωPc) (prodK (ω := ωGP) (ω' := ωD2) KGP KD2) KPc)
    let ωO := prodW (serW ωR1) ωG
    let KO := prodK (ω := serW ωR1) (ω' := ωG) (serK (ω := ωR1) KR1) KG
    let ωO' := prodW (serW ωR1) ωGW
    let KO' := prodK (ω := serW ωR1) (ω' := ωGW) (serK (ω := ωR1) KR1) KGW
    ((T).toContSeq).c1 (1 / 2) (δu / 2 ^ 3) * N2 * θ₁ ≤ 1 / 2 →
    BO ≤ CI * γ → BO' ≤ CI * γ → BG + BO ≤ CI → BF + BO' ≤ CI →
    (∃ (bO : ProdIdx (serW ωR1) ωG → ℝ) (bO' : ProdIdx (serW ωR1) ωGW → ℝ),
      IsWalkFamily G sourceKind1 (fieldKind1 β) (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) (CI * γ) 1 δI ωO bO KO ∧
      IsWalkFamily G (divKind β) (fieldKind1 β) (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) (CI * γ) 1 δI ωO' bO' KO' ∧
      (∃ b : IG ⊕ ProdIdx (serW ωR1) ωG → ℝ, IsWalkFamily G sourceKind1 (fieldKind1 β) (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) CI 1 δI (Sum.elim ωG ωO) b
        (Sum.elim KG KO)) ∧
      (∃ b : IGW ⊕ ProdIdx (serW ωR1) ωGW → ℝ, IsWalkFamily G (divKind β) (fieldKind1 β) (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) CI 1 δI (Sum.elim ωGW ωO') b
        (Sum.elim KGW KO')) ∧
      ∀ Φ, good Φ →
        IsUnit (ckern (piF1 hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' ΩD)) (DeltaAD T hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' ΩD) (aC_ne T) -
          deltaPiD hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' ΩD) Φ - pcalTD hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' ΩD) Φ ∘ₗ delta2D hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' ΩD) Φ ∘ₗ pcalD hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' ΩD) Φ)) ∧
        IsWalkExpansion KG Φ (LinearMap.toContinuousLinearMap (gvD hG ΩD Φ)) ∧
        IsWalkExpansion KGW Φ (LinearMap.toContinuousLinearMap (gvD hG ΩD Φ ∘ₗ fSource Φ.U)) ∧
        IsWalkExpansion KO Φ (LinearMap.toContinuousLinearMap (g1D hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' ΩD) Φ - gvD hG ΩD Φ)) ∧
        IsWalkExpansion KO' Φ (LinearMap.toContinuousLinearMap ((g1D hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' ΩD) Φ - gvD hG ΩD Φ) ∘ₗ fSource Φ.U))) ∧
    FamE hD RW G (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) sourceKind1 (fieldKind1 β) BO 1 (δu / 16) good ωO KO
      (fun Φ => LinearMap.toContinuousLinearMap (g1D hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' ΩD) Φ - gvD hG ΩD Φ)) ∧
    FamE hD RW G (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) (divKind β) (fieldKind1 β) (BF + BO') 1 (δu / 16) good
      (Sum.elim ωGW ωO') (Sum.elim KGW KO')
      (fun Φ => LinearMap.toContinuousLinearMap (g1D hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' ΩD) Φ ∘ₗ fSource Φ.U)) ∧
    ∀ i, (Sum.elim ωGW ωO' i).last.2 = 0 := by
  intro N2 BGP BPc θ₁ BO BO' good ωGP KGP ωPc KPc ωR1 KR1 ωO KO ωO' KO' hθu h1 h2 h3 h4
  have hLog : 0 ≤ Real.log ((T).L : ℝ) := Real.log_nonneg (by exact_mod_cast (T).Lpos)
  have hru : ∀ k : ℕ, k ≤ 3 → ((T).toContSeq).r1 (1 / 4) (δu / 2 ^ k) ≤ (((T).R * (T).L ^ (T).mM : ℕ) : ℝ) ∧
      ((T).toContSeq).r1 (1 / 2) (δu / 2 ^ k) ≤ (((T).R * (T).L ^ (T).mM : ℕ) : ℝ) ∧ 8 * Real.log (T).L ≤ δu / 2 ^ k * (((T).R * (T).L ^ (T).mM : ℕ) : ℝ) := fun k hk => by
    obtain ⟨a, b, c⟩ := lf_at hLu (k + 5) (by omega) (show δu / 2 ^ k = 32 * δu / 2 ^ (k + 5) by rw [pow_add]; ring)
    exact ⟨a, b, by linarith⟩
  have hr2u := lf_at hLu 4 (by norm_num) (show 2 * δu = 32 * δu / 2 ^ 4 by ring)
  have hr32 : ∀ k : ℕ, k ≤ 4 → ((T).toContSeq).r1 (1 / 4) (32 * δu / 2 ^ k) ≤ (((T).R * (T).L ^ (T).mM : ℕ) : ℝ) ∧
      8 * Real.log (T).L ≤ 32 * δu / 2 ^ k * (((T).R * (T).L ^ (T).mM : ℕ) : ℝ) := fun k hk => by
    obtain ⟨a, -, c⟩ := lf_at hLu k (by omega) rfl
    exact ⟨a, by linarith⟩
  have sXG : ∀ q r Φ, Φ ∈ (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) q r → Φ ∈ (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) q r := fun q r Φ h => qGamXT_sub_qXT hRW0 hRWX q r h
  -- the operator of the family of `GΔ'_π`
  classical
  have hRex : ∀ Φ : Quad T N, ∃ Rop : Form1 N (SequenceAverages.N0 T) →L[ℂ] Form1 N (SequenceAverages.N0 T),
      (Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ Φ ∧ WalkConfig G T ΩD aw Φ.U ∧
        (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ ∀ x, Φ.ψ x ∈ G.lieC) → IsWalkExpansion KR Φ Rop ∧
      ∀ A, piF1 hG ((T).ef ⁻¹' ΩD) A = A → Rop A = gvD hG ΩD Φ (deltaPiD hG ((T).ef ⁻¹' ΩD) Φ A) := fun Φ => by
    by_cases h : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ Φ ∧
        WalkConfig G T ΩD aw Φ.U ∧ (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ ∀ x, Φ.ψ x ∈ G.lieC
    · obtain ⟨Rop, h1, h2⟩ := eRfam Φ h.1 h.2.1 h.2.2.1 h.2.2.2
      exact ⟨Rop, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose Rop hRop using hRex
  exact use_i_target hG h28 hsep β hδu hru hr2u.1 (by linarith [hr2u.2.2]) hr32
    (PX := (fun Φ : Quad T N => Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ Φ ∧ WalkConfig G T ΩD aw Φ.U ∧ (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ ∀ x, Φ.ψ x ∈ G.lieC)) (fun Φ h => h.1) (fun Φ h => hKu Φ h.2.1) (fun Φ h => hcfg Φ h.2.1)
    (fun Φ h c hc' => hS2 Φ h.1 c ⟨Set.image_preimage_subset _ _ hc'.1, Set.image_preimage_subset _ _ hc'.2⟩) hn
    ⟨_, hRfam, fun Φ h => (hRop Φ h).1⟩ (fun Φ h => (hRop Φ h).2) hD2
    hDfam (fun Φ h => eDfam Φ h.1 h.2.1 h.2.2.1 h.2.2.2) hLfam (fun Φ h => eLfam Φ h.1 h.2.1 h.2.2.1 h.2.2.2)
    W3 hT3 (fun μ Φ h => eT3 μ Φ h.1 h.2.1 h.2.2.1 h.2.2.2) hPPf (fun Φ h => ePP Φ h.1 h.2.1 h.2.2.1 h.2.2.2) hCfam
    hGX eGX hGWf hGWl (fun Φ h => eGW Φ h.1 h.2.1 h.2.2.1 h.2.2.2) sXG (P := good)
    (fun Φ h => ⟨h.1.of_sub sXG, h.2.1, h.2.2.1, h.2.2.2⟩) hδI1 hθu h1 h2 h3 h4

end WalkFamilies
end CoreLean

end
