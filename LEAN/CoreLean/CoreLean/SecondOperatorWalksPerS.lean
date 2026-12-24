module

public import CoreLean.SecondOperatorWalksStatementT

@[expose] public section

/-! # `cor:landau-block-inverse` and `lem:second-operator-walks` on one sequence from the families of the earlier lemmata

BALABAN_CORE.tex, `cor:landau-block-inverse` (l. 10363) and `lem:second-operator-walks` (l. 10439), on one sequence of
the torus, from the inputs of `mw_perS3` (the families as the earlier lemmata give them) together with the family of
`lem:divergence-walks`, the invertibility of `Δ_𝖺` at the configurations of `WalkConfig`, and the two smallness
conditions of `lem:second-operator-walks` (linear in `γ`): the families are moved to `𝔔_X` and to the common rates as in
`mw_perS3`, the family of `Δ^{(2)}` is that of `lem:minimiser-walks`(iv) (`mw_perS3`), and then
`block_inverse_general_perS` and `sow_perS`.
* `sow_lbi_perS3`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators
  CompressedInverse ConcretePairing SFBounds

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **`cor:landau-block-inverse` and `lem:second-operator-walks` on one sequence** (see the module documentation). -/
theorem sow_lbi_perS3 {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM}
    {hR : 12 * S.L ≤ S.R} {RW : ℕ} (hRW2 : 2 ≤ RW) (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    (hLT : 10 < S.L ^ S.mT) (hM3 : 3 ≤ S.mM) (hRM : 64 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))) (RX : ℕ) (hRXW : RX ≤ RW)
    {β ccube cE cEB γ γb δ₀ θΓ aw aw₁ aw₂ Cπ Clf Bw Kπ Cinv CQ KC2 cC2 cq cw₁ cv cL Cent δsf δL δ₁ : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hγ : 0 ≤ γ) (hδ₀ : 0 < δ₀) (hδ1 : δ₀ ≤ 1) (hθΓ : 0 < θΓ) (hθδ : θΓ ≤ 2 * δ₀)
    (hCπ : 0 ≤ Cπ) (hClf : 0 ≤ Clf) (hBw : 0 ≤ Bw) (hKπ : 0 ≤ Kπ) (hCent : 0 < Cent)
    (hCinv : 8 * Cent * (1 + (S.toContSeq).c1 (1 / 4) (θΓ / 4)) ≤ Cinv)
    (hKC2 : 0 ≤ KC2) (hCQ : KC2 * cse S ≤ CQ)
    (hC2 : C2Small G S cC2 KC2) (hQG : QGood1Small G S cq) (hFr : FrameProviderD G hD ccube)
    (hcEB : cE ≤ cEB) (hcE2 : cE ≤ cC2) (hcEq : cE ≤ cq)
    (hc1 : ccube ≤ cw₁) (hc2 : ccube ≤ cv) (hc3 : ccube ≤ cL) (ha1 : aw ≤ aw₁) (ha2 : aw ≤ aw₂)
    (hδL : δ₀ ≤ δL) (hδQ : δ₀ ≤ δ₁) (hδG : δ₀ / 4 ≤ δsf / 2 ^ 17)
    (hr1 : (S.toContSeq).r1 (1 / 4) (δ₀ / 2 ^ 18) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr2 : (S.toContSeq).r1 (1 / 4) (δ₀ / 2 ^ 18 / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlog : 4 * Real.log S.L ≤ δ₀ / 2 ^ 18 / 2 * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hLD : LargeFor (S := S) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4))) (hLΓ : LargeFor (S := S) θΓ)
    (hL0 : LargeFor (S := S) δ₀)
    (hBr4 : (S.toContSeq).r1 (1 / 4) (δ₀ / 4) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hBr8 : (S.toContSeq).r1 (1 / 4) (δ₀ / 8) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hBlog : 4 * Real.log S.L ≤ δ₀ / 8 * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hpar : ∀ k : ℕ, k ≤ 3 →
      (S.toContSeq).r1 (1 / 4) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 2 ^ k) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) ∧
      (S.toContSeq).r1 (1 / 2) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 2 ^ k) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) ∧
      8 * Real.log S.L ≤ min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 2 ^ k * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hsmall : (S.toContSeq).c1 (1 / 2) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 4) * countN2 S.L RW *
      ((S.toContSeq).c1 (1 / 4) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4)) * (S.L : ℝ) ^ 2 * countN2 S.L RW * Cinv *
        ((S.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 18 / 2) * (S.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 18) * S.L *
          countN2 S.L RW ^ 2 * Clf ^ 2 * (Kπ * γ))) ≤ 1 / 2)
    (hQlie : ∀ Φ : Quad S N, WalkConfig G S Set.univ aw Φ.U → ∀ (x : Form1 N (SequenceAverages.N0 S)) (c : LBond S),
      Qseq S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U (piF1 hG (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) x) c
        ∈ G.lieC)
    -- `lem:local-units`(ii): `Qh²` and `Q^*h̄²`
    {bQ bQs : DCube hD → ℝ}
    {KQ : DCube hD → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] (LBond S → Mat)}
    {KQs : DCube hD → Quad S N → (LBond S → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 S)}
    (hQf : IsWalkFamily G (fieldKind1 β) (dataKind S) (Qu (hM := hM) (hR := hR) (N := N) G cL) Clf 1 (δ₁ / 4)
      (walkZ hD RW) bQ KQ)
    (hQU : ∀ q (Φ Φ' : Quad S N), Φ.U = Φ'.U → KQ q Φ = KQ q Φ')
    (eQ : ∀ Φ : Quad S N, Admissible hD RW (Qu (hM := hM) (hR := hR) (N := N) G cL) Set.univ Φ →
      IsWalkExpansion KQ Φ (LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U)))
    (hQsf : IsWalkFamily G (dataKind S) sourceKind1 (Qu (hM := hM) (hR := hR) (N := N) G cL) Clf 0 (δ₁ / 4)
      (walkZ hD RW) bQs KQs)
    (hQsU : ∀ q (Φ Φ' : Quad S N), Φ.U = Φ'.U → KQs q Φ = KQs q Φ')
    (eQs : ∀ Φ : Quad S N, Admissible hD RW (Qu (hM := hM) (hR := hR) (N := N) G cL) Set.univ Φ →
      IsWalkExpansion KQs Φ (LinearMap.toContinuousLinearMap
        (QseqStar S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U)))
    -- `thm:walk-structure` at `R_W = 2`: `G`
    {IG : Type} {ωG : IG → RWalk hD 2} {bG : IG → ℝ}
    {KG : IG → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S)}
    (hGf : IsWalkFamily G sourceKind1 (fieldKind1 β) (Qw (hM := hM) (hR := hR) (N := N) G cw₁) (2 * Bw) 1
      (δsf / 2 ^ 17) ωG bG KG)
    (eG : ∀ Φ : Quad S N, Admissible hD 2 (Qw (hM := hM) (hR := hR) (N := N) G cw₁) Set.univ Φ →
      WalkConfig G S Set.univ aw₁ Φ.U →
      IsWalkExpansion KG Φ (LinearMap.toContinuousLinearMap (SFBounds.GsD S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) Φ.U 1 (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT))))
        (PairConcrete.aC_ne S))))
    -- `lem:landau-walks`(ii): `G_π`, `G_π − G`, `𝔰 ↦ G_πf_𝔰`
    {IP IPd IW : Type} {ωP : IP → RWalk hD RW} {bP : IP → ℝ}
    {KP : IP → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S)}
    {ωPd : IPd → RWalk hD RW} {bPd : IPd → ℝ}
    {KPd : IPd → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S)}
    {ωW : IW → RWalk hD RW} {bW : IW → ℝ}
    {KW : IW → Quad S N → (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)) →L[ℂ] Form1 N (SequenceAverages.N0 S)}
    (hPf : IsWalkFamily G sourceKind1 (fieldKind1 β) (QvT (hM := hM) (hR := hR) (N := N) G cv γ β) Cπ 1
      (δL / 2 ^ 18) ωP bP KP)
    (hPdf : IsWalkFamily G sourceKind1 (fieldKind1 β) (QvT (hM := hM) (hR := hR) (N := N) G cv γ β) (Kπ * γ) 1
      (δL / 2 ^ 18) ωPd bPd KPd)
    (hWl : ∀ i, (ωW i).last.2 = 0)
    (hWf : IsWalkFamily G (divKind β) (fieldKind1 β) (QvT (hM := hM) (hR := hR) (N := N) G cv γ β) Cπ 1
      (δL / 2 ^ 18) ωW bW KW)
    (eP : ∀ Φ : Quad S N, Admissible hD RW (QvT (hM := hM) (hR := hR) (N := N) G cv γ β) Set.univ Φ →
      WalkConfig G S Set.univ aw₂ Φ.U → (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) → (∀ x, Φ.ψ x ∈ G.lieC) →
      IsWalkExpansion KP Φ (LinearMap.toContinuousLinearMap
        (gpiD hG (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) Φ)))
    (ePd : ∀ Φ : Quad S N, Admissible hD RW (QvT (hM := hM) (hR := hR) (N := N) G cv γ β) Set.univ Φ →
      WalkConfig G S Set.univ aw₂ Φ.U → (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) → (∀ x, Φ.ψ x ∈ G.lieC) →
      IsWalkExpansion KPd Φ (LinearMap.toContinuousLinearMap
        (gpiD hG (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) Φ -
          SFBounds.GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1
            (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) (PairConcrete.aC_ne S))))
    (eW : ∀ Φ : Quad S N, Admissible hD RW (QvT (hM := hM) (hR := hR) (N := N) G cv γ β) Set.univ Φ →
      WalkConfig G S Set.univ aw₂ Φ.U → (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) → (∀ x, Φ.ψ x ∈ G.lieC) →
      IsWalkExpansion KW Φ (LinearMap.toContinuousLinearMap
        (gpiD hG (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) Φ ∘ₗ fSource Φ.U)))
    -- `lem:block-inverse-walks` (BIW4) as a function of the family of `Y`
    (hB : ∀ (CY : ℝ) {I : Type} (ωY : I → RWalk hD RW) (bY : I → ℝ)
      (KY : I → Quad S N → (LBond S → Mat) →L[ℂ] (LBond S → Mat)), 0 ≤ CY →
      IsWalkFamily G (dataKind S) (dataKind S) (Qu (hM := hM) (hR := hR) (N := N) G ccube) CY 2 (δ₀ / 16) ωY bY KY →
      (∀ ι, ∀ c ∈ (ωY ι).cubes, c.2 ≤ 2) → (∀ ι (Φ Φ' : Quad S N), Φ.U = Φ'.U → KY ι Φ = KY ι Φ') →
      (∀ Φ : Quad S N, Admissible hD RW (Qu (hM := hM) (hR := hR) (N := N) G ccube) Set.univ Φ →
        WalkConfig G S Set.univ aw Φ.U →
        IsWalkExpansion KY Φ (yop S hG (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) Φ.U)) →
      4 * (S.toContSeq).c1 (1 / 2) (δ₀ / 16 / 2) * (Real.sqrt N * ((S.L : ℝ) ^ 7 * (countND RW * CY *
        Real.exp (-(8 * (δ₀ / 16) * (S.L : ℝ) ^ S.mM))))) ≤ γb / 8 →
      (S.toContSeq).c1 (1 / 2) (θΓ / 4) * countN2 S.L RW *
        (8 * (S.toContSeq).c1 (1 / 4) θΓ * (S.L : ℝ) ^ (2 : ℤ).natAbs * countN2 S.L RW * (8 * Cent) *
          (CY + (1 + Real.sqrt N) * γb * (S.L : ℝ) ^ 2) * (Cpu S.L * (S.L : ℝ) ^ 2) * S.L *
          ((δ₀ / 16 * (S.L : ℝ) ^ S.mM)⁻¹ + Real.exp (-(8 * (δ₀ / 16) * (S.L : ℝ) ^ S.mM)))) ≤ 1 / 2 →
      ∃ b : biIdx hD hRXW ωY → ℝ,
        (∀ j, ∀ c ∈ ((biPW hD hRXW ωY) j).cubes, c.2 ≤ 2 ∨ c.2 = RX) ∧ (∀ j (Φ Φ' : Quad S N), Φ.U = Φ'.U → (biPK hG hD hRXW γb KY ωY) j Φ = (biPK hG hD hRXW γb KY ωY) j Φ') ∧
        (∀ j Φ (f : LBond S → Mat) (c : LBond S), cm c ∉ enl ((biPW hD hRXW ωY) j).first.1 0 → (biPK hG hD hRXW γb KY ωY) j Φ f c = 0) ∧
        (∀ j Φ (f f' : LBond S → Mat), (∀ c : LBond S, cm c ∈ enl ((biPW hD hRXW ωY) j).last.1 0 → f c = f' c) →
          (biPK hG hD hRXW γb KY ωY) j Φ f = (biPK hG hD hRXW γb KY ωY) j Φ f') ∧
        (∀ j, ((biPW hD hRXW ωY) j).first.2 = RX) ∧
        IsWalkFamily G (dataKind S) (dataKind S) (QY (hM := hM) (hR := hR) (N := N) G ccube cEB RX)
          (8 * Cent * (1 + (S.toContSeq).c1 (1 / 4) (θΓ / 4))) (-2) (θΓ / 8) (biPW hD hRXW ωY) b (biPK hG hD hRXW γb KY ωY) ∧
        ∀ Φ, Admissible hD RW (QY (hM := hM) (hR := hR) (N := N) G ccube cEB RX) Set.univ Φ →
          WalkConfig G S Set.univ aw Φ.U → ∃ Inv : (LBond S → Mat) →L[ℂ] (LBond S → Mat),
            (yop S hG (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) Φ.U + zsum hG γb hD).comp Inv =
              ContinuousLinearMap.id ℂ _ ∧
            Inv.comp (yop S hG (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) Φ.U + zsum hG γb hD) =
              ContinuousLinearMap.id ℂ _ ∧ IsWalkExpansion (biPK hG hD hRXW γb KY ωY) Φ Inv)
    -- the conditions of BIW4 for the constant of the family of `Y`
    (hBs : 4 * (S.toContSeq).c1 (1 / 2) (δ₀ / 16 / 2) * (Real.sqrt N * ((S.L : ℝ) ^ 7 * (countND RW *
      ((S.toContSeq).c1 (1 / 4) (δ₀ / 8) * (S.toContSeq).c1 (1 / 4) (δ₀ / 4) * S.L * countN2 S.L RW ^ 2 *
        Clf ^ 2 * (2 * Bw)) * Real.exp (-(8 * (δ₀ / 16) * (S.L : ℝ) ^ S.mM))))) ≤ γb / 8)
    (hBp : (S.toContSeq).c1 (1 / 2) (θΓ / 4) * countN2 S.L RW *
      (8 * (S.toContSeq).c1 (1 / 4) θΓ * (S.L : ℝ) ^ (2 : ℤ).natAbs * countN2 S.L RW * (8 * Cent) *
        (((S.toContSeq).c1 (1 / 4) (δ₀ / 8) * (S.toContSeq).c1 (1 / 4) (δ₀ / 4) * S.L * countN2 S.L RW ^ 2 *
          Clf ^ 2 * (2 * Bw)) + (1 + Real.sqrt N) * γb * (S.L : ℝ) ^ 2) * (Cpu S.L * (S.L : ℝ) ^ 2) * S.L *
        ((δ₀ / 16 * (S.L : ℝ) ^ S.mM)⁻¹ + Real.exp (-(8 * (δ₀ / 16) * (S.L : ℝ) ^ S.mM)))) ≤ 1 / 2)
    -- the extra inputs: the local domains, `Δ_𝖺` invertible, `𝔰 ↦ Gf_𝔰`, and the smallness of `lem:second-operator-walks`
    (hcEc : cE ≤ ccube) (hc256 : ccube ≤ 1 / 256)
    (hKG : ∀ Φ : Quad S N, WalkConfig G S Set.univ aw Φ.U → IsUnit (ckern (piF1 hG (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))))
      (DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT))))
        (PairConcrete.aC_ne S))))
    {cu au δv CG : ℝ} (hcu : ccube ≤ cu) (hau : aw ≤ au) (hδv : min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 2 ^ 6 ≤ δv)
    {IV : Type} {ωV : IV → RWalk hD RW} {bV : IV → ℝ}
    {KV : IV → Quad S N → (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)) →L[ℂ] Form1 N (SequenceAverages.N0 S)}
    (hVf : IsWalkFamily G (divKind β) (fieldKind1 β) (Qu (hM := hM) (hR := hR) (N := N) G cu) CG 1 δv ωV bV KV)
    (eV : ∀ Φ : Quad S N, Admissible hD RW (Qu (hM := hM) (hR := hR) (N := N) G cu) Set.univ Φ →
      WalkConfig G S Set.univ au Φ.U → IsWalkExpansion KV Φ (LinearMap.toContinuousLinearMap
        (GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT))))
          (PairConcrete.aC_ne S) ∘ₗ fSource Φ.U)))
    (hsmall1 : let δD := min (θΓ / 8) (δ₀ / 2 ^ 18 / 4)
      let c1 := fun (α δ : ℝ) => (S.toContSeq).c1 α δ
      let N2 := countN2 S.L RW
      let CXinv := Cinv * (1 + c1 (1 / 4) (δD / 4))
      let CT' := c1 (1 / 4) (δD / 2 ^ 3) * c1 (1 / 4) (δ₀ / 2 ^ 18) * (S.L : ℝ) ^ 3 * N2 ^ 2 * CXinv * Clf * Cπ
      let CΔ' := 160 * N * CQ * (S.L : ℝ) ^ 9 * c1 (1 / 2) (δD / 2 ^ 5) * Real.exp (18 * (S.L : ℝ) ^ 2)
      c1 (1 / 2) (δD / 2 ^ 6 / 2 / 2) * N2 *
        (c1 (1 / 4) (δD / 2 ^ 6) * (S.L : ℝ) ^ ((-1 : ℤ).natAbs) * N2 * (2 * Bw) * (CΔ' * CT' * γ)) ≤ 1 / 2)
    (hsmall2 : let δD := min (θΓ / 8) (δ₀ / 2 ^ 18 / 4)
      let c1 := fun (α δ : ℝ) => (S.toContSeq).c1 α δ
      let N2 := countN2 S.L RW
      let CXinv := Cinv * (1 + c1 (1 / 4) (δD / 4))
      let CT' := c1 (1 / 4) (δD / 2 ^ 3) * c1 (1 / 4) (δ₀ / 2 ^ 18) * (S.L : ℝ) ^ 3 * N2 ^ 2 * CXinv * Clf * Cπ
      let CΔ' := 160 * N * CQ * (S.L : ℝ) ^ 9 * c1 (1 / 2) (δD / 2 ^ 5) * Real.exp (18 * (S.L : ℝ) ^ 2)
      c1 (1 / 2) (min (θΓ / 8) (δD / 2 ^ 9 * 2 ^ 18 / 2 ^ 18 / 4) / 4) * N2 *
        (c1 (1 / 4) (min (θΓ / 8) (δD / 2 ^ 9 * 2 ^ 18 / 2 ^ 18 / 4)) * (S.L : ℝ) ^ 2 * N2 * Cinv *
          (c1 (1 / 4) (δD / 2 ^ 9 * 2 ^ 18 / 2 ^ 18 / 2) * c1 (1 / 4) (δD / 2 ^ 9 * 2 ^ 18 / 2 ^ 18) * S.L * N2 ^ 2 *
            Clf ^ 2 * (c1 (1 / 4) (δD / 2 ^ 6 / 2 / 2) * (S.L : ℝ) ^ ((1 : ℤ).natAbs) * N2 *
              (2 * (c1 (1 / 4) (δD / 2 ^ 6) * (S.L : ℝ) ^ ((-1 : ℤ).natAbs) * N2 * (2 * Bw) * (CΔ' * CT' * γ))) *
                (2 * Bw)))) ≤ 1 / 2)
    (hGr0 : ∀ ι, (ωG ι).first.2 = 0) (hPr : ∀ ι, (ωP ι).first.2 = 0) (hVr : ∀ ι, (ωV ι).first.2 = 0)
    (hVl : ∀ ι, (ωV ι).last.2 = 0)
    (hVfac : ∃ V' : IV → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S),
      (∀ ι Φ, KV ι Φ = (V' ι Φ).comp (LinearMap.toContinuousLinearMap (fSource Φ.U))) ∧
      (∀ ι Φ (Ω : Set (Site (SequenceAverages.N0 S))),
          (∀ μ x, x ∈ enl (ωV ι).last.1 0 → x ∈ bondsOf Ω μ) → (V' ι Φ).comp (LinearMap.toContinuousLinearMap (piF1 hG Ω)) = V' ι Φ))
    (hGL : LieValued G KG) (hPL : LieValued G KP) (hVL : LieValued G KV)
    (hGV : (∀ ι Φ f μ x, x ∉ enl (ωG ι).first.1 0 → KG ι Φ f μ x = 0)) (hPV : (∀ ι Φ f μ x, x ∉ enl (ωP ι).first.1 0 → KP ι Φ f μ x = 0))
    (hVV : (∀ ι Φ f μ x, x ∉ enl (ωV ι).first.1 0 → KV ι Φ f μ x = 0)) :
    -- the families of `G` (radii at most `R_W`, at the reset quadruples), of `Y`, `Y⁻¹`, `(QG_πQ^* + 𝒵)^{-1}`, and of
    -- `lem:minimiser-walks`(iii)
    let ωGr := fun ι => (ωG ι).lift hRW2
    let KGr := fun (ι : IG) (Φ : Quad S N) => KG ι Φ.reset
    let ωYB := tripleWalk (walkZ hD RW) ωGr (walkZ hD RW)
    let ωY := biPW hD hRXW ωYB
    let KY := biPK hG hD hRXW γb (fun (t : TripleIdx (walkZ hD RW) ωGr (walkZ hD RW)) (Φ : Quad S N) =>
      (KQ t.1.1 Φ).comp ((KGr t.1.2.1 Φ).comp (KQs t.1.2.2 Φ))) ωYB
    let ωM := Sum.elim ωY (pbJPW ωY (trip3W (walkZ hD RW) ωPd (walkZ hD RW)))
    let KM := pbK (ωY := ωY) (ωZ := trip3W (walkZ hD RW) ωPd (walkZ hD RW)) KY
      (lbKZ (ωQ := (walkZ hD RW)) (ωP := ωPd) (ωQs := (walkZ hD RW)) KQ KPd KQs)
    let ωTm := trip3W ωM (walkZ hD RW) ωW
    let KTm := fun (t : Trip3 ωM (walkZ hD RW) ωW) (Φ : Quad S N) => (KM t.1.1 Φ).comp ((KQ t.1.2.1 Φ).comp (KW t.1.2.2 Φ))
    SOWConclusion G hG hD RW RX β γ ccube cE aw δ₀ θΓ γb CQ Cπ Kπ Clf Cinv (2 * Bw) CG ωGr KGr
      (fun t => (ωTm t).double) (fun t Φ => deltaTerm (ωTm t) (KTm t) Φ) KQ KQs ωY KY ωV KV ωP KP ωPd KPd := by
  intro ωGr' KGr' ωYB' ωY' KY' ωM' KM' ωTm' KTm'
  -- the local domains: `𝔔_X ⊆ 𝔔_Y ⊆ 𝔔_u(c_cube) ⊆ 𝔔_u(c_L), 𝔔_w(c_w)`, `𝔔_X ⊆ 𝔔^γ_v(c_v)`, `𝔔_Y(c_E) ⊆ 𝔔_Y(c_E^B)`
  have sXY : ∀ q r Φ, Φ ∈ QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q r →
      Φ ∈ QY (hM := hM) (hR := hR) (N := N) G ccube cE RX q r := fun q r Φ h => qXT_sub_qY q r h
  have sYu : ∀ q r Φ, Φ ∈ QY (hM := hM) (hR := hR) (N := N) G ccube cE RX q r →
      Φ ∈ Qu (hM := hM) (hR := hR) (N := N) G ccube q r := fun q r Φ h => qY_sub_qu q r h
  have suL : ∀ q r Φ, Φ ∈ Qu (hM := hM) (hR := hR) (N := N) G ccube q r →
      Φ ∈ Qu (hM := hM) (hR := hR) (N := N) G cL q r := fun q r Φ h => Qu_mono' G hc3 q r h
  have suw : ∀ q r Φ, Φ ∈ Qu (hM := hM) (hR := hR) (N := N) G ccube q r →
      Φ ∈ Qw (hM := hM) (hR := hR) (N := N) G cw₁ q r := fun q r Φ h => Qu_sub_Qw G hc1 q r h
  have sXv : ∀ q r Φ, Φ ∈ QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q r →
      Φ ∈ QvT (hM := hM) (hR := hR) (N := N) G cv γ β q r := fun q r Φ h =>
    QvT_mono G hc2 γ β q r (qXT_sub_qvT q r h)
  have sYB : ∀ q r Φ, Φ ∈ QY (hM := hM) (hR := hR) (N := N) G ccube cE RX q r →
      Φ ∈ QY (hM := hM) (hR := hR) (N := N) G ccube cEB RX q r := fun q r Φ h => QY_mono_cE G hcEB RX q r h
  have sXL : ∀ q r Φ, Φ ∈ QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q r →
      Φ ∈ Qu (hM := hM) (hR := hR) (N := N) G cL q r := fun q r Φ h => suL q r Φ (sYu q r Φ (sXY q r Φ h))
  have sYL : ∀ q r Φ, Φ ∈ QY (hM := hM) (hR := hR) (N := N) G ccube cE RX q r →
      Φ ∈ Qu (hM := hM) (hR := hR) (N := N) G cL q r := fun q r Φ h => suL q r Φ (sYu q r Φ h)
  have fk1 := fieldKind1_isBlockNorm (N := N) (S := S) β
  have sk1 := sourceKind1_isBlockNorm (N := N) (S := S)
  have dk := dataKind_isBlockNorm (N := N) S (L_le_RM hR)
  have dvk := divKind_isBlockNorm (N := N) (S := S) β
  have h0 : (0 : Mat) ∈ G.lieC := (GaugeGroup.mem_lieCSubmodule hG).1 (zero_mem _)
  have hδ4 : δ₀ / 4 ≤ δ₁ / 4 := div_le_div_of_nonneg_right hδQ (by norm_num)
  have hδ18 : δ₀ / 2 ^ 18 ≤ δL / 2 ^ 18 := div_le_div_of_nonneg_right hδL (by positivity)
  -- the factors of `Y` on `𝔔_u(c_cube)` at the rate `δ₀/4`; `G` with the radii at most `R_W`, at the reset quadruples
  have hQu := (hQf.mono_dom suL).mono_rate fk1.nonneg hδ4
  have hQsu := (hQsf.mono_dom suL).mono_rate dk.nonneg hδ4
  have hGu := (((hGf.reset (Qw_reset G cw₁) h0).lift hRW2).mono_dom suw).mono_rate sk1.nonneg hδG
  -- the reset quadruples of `𝔔_u(c_cube)` are admissible for `𝔔_w(c_w)` with the radii at most `2`
  have hadmG : ∀ Φ : Quad S N, Admissible hD RW (Qu (hM := hM) (hR := hR) (N := N) G ccube) Set.univ Φ →
      Admissible hD 2 (Qw (hM := hM) (hR := hR) (N := N) G cw₁) Set.univ Φ.reset := fun Φ hΦ =>
    Admissible.down hRW2 (fun q r hq hr hX => Qw_reset G cw₁ q r Φ (suw q r Φ (hΦ q r hq hr hX)))
  -- `lem:block-walks`(i): the family of `Y`
  obtain ⟨bY, hYf⟩ := block_walks_family (hD := hD) hsep hδ₀ hBr4 hBr8 hBlog hQu hGu hQsu
  have hradY : ∀ t, ∀ c ∈ (tripleWalk (walkZ hD RW) (fun ι => (ωG ι).lift hRW2) (walkZ hD RW) t).cubes,
      c.2 ≤ 2 := by
    intro t c hc
    rw [tripleWalk_cubes] at hc
    rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · rw [walkZ_cubes, List.mem_singleton] at hc
        rw [hc]
        exact Nat.zero_le _
      · exact lift_radius hRW2 ωG _ c hc
    · rw [walkZ_cubes, List.mem_singleton] at hc
      rw [hc]
      exact Nat.zero_le _
  have hc1a := c1_nonneg (S := S) (1 / 4) (δ₀ / 8)
  have hc1b := c1_nonneg (S := S) (1 / 4) (δ₀ / 4)
  have hN2 : 0 ≤ countN2 S.L RW := by unfold countN2; positivity
  have hCY0 : 0 ≤ (S.toContSeq).c1 (1 / 4) (δ₀ / 8) * (S.toContSeq).c1 (1 / 4) (δ₀ / 4) * S.L *
      countN2 S.L RW ^ 2 * Clf ^ 2 * (2 * Bw) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc1a hc1b) (by positivity)) (by positivity))
      (by positivity)) (by linarith only [hBw])
  obtain ⟨bT, -, hindK, hsuppK, hreadK, hfirstK, hKf, hInv⟩ := hB _ _ bY _ hCY0 hYf hradY
    (fun t Φ Φ' h => by
      show (KQ t.1.1 Φ).comp ((KG t.1.2.1 Φ.reset).comp (KQs t.1.2.2 Φ)) =
        (KQ t.1.1 Φ').comp ((KG t.1.2.1 Φ'.reset).comp (KQs t.1.2.2 Φ'))
      rw [hQU _ _ _ h, reset_U KG _ _ _ h, hQsU _ _ _ h])
    (fun Φ hΦ hWC => IsWalkExpansion.of_eq (block_walks_expansion (hD := hD) hsep hδ₀ hBr4 hBr8 hBlog hQu hGu hQsu
      Φ _ _ _ hΦ (eQ Φ (hΦ.of_sub suL)) (IsWalkExpansion.reset (eG Φ.reset (hadmG Φ hΦ) (walkConfig_mono ha1 hWC)))
      (eQs Φ (hΦ.of_sub suL))) (ContinuousLinearMap.ext fun _ => rfl))
    hBs hBp
  let J := biIdx hD hRXW (tripleWalk (walkZ hD RW) (fun ι => (ωG ι).lift hRW2) (walkZ hD RW))
  let ωT := biPW hD hRXW (tripleWalk (walkZ hD RW) (fun ι => (ωG ι).lift hRW2) (walkZ hD RW))
  let KT := biPK hG hD hRXW γb (fun t Φ => (KQ t.1.1 Φ).comp ((KG t.1.2.1 Φ.reset).comp (KQs t.1.2.2 Φ)))
    (tripleWalk (walkZ hD RW) (fun ι => (ωG ι).lift hRW2) (walkZ hD RW))
  have hc1c := c1_nonneg (S := S) (1 / 4) (θΓ / 4)
  have hCinv0 : 0 ≤ Cinv := le_trans (mul_nonneg (by positivity) (by linarith only [hc1c])) hCinv
  -- `lem:minimiser-walks`(iv): the family of `Δ^{(2)}`
  have hMW := mw_perS3 hG hRW2 h28 hsep hLT hM3 hRM hn hD RX hRXW hβ0 hβ1 hγ hδ₀ hδ1 hθΓ hθδ hCπ hClf hBw hKπ hCent
    hCinv hKC2 hCQ hC2 hQG hFr hcEB hcE2 hcEq hc1 hc2 hc3 ha1 ha2 hδL hδQ hδG hr1 hr2 hlog hLD hLΓ hL0 hBr4 hBr8
    hBlog hpar hsmall hQlie hQf hQU eQ hQsf hQsU eQs hGf eG hPf hPdf hWl hWf eP ePd eW
    (fun CY {I} ωY bY KY h1 h2 h3 h4 h5 h6 h7 => by
      obtain ⟨b, r1, r2, r3, -, r5, r6, r7⟩ := hB CY ωY bY KY h1 h2 h3 h4 h5 h6 h7
      exact ⟨b, r1, r2, r3, r5, r6, r7⟩) hBs hBp
  obtain ⟨-, -, ⟨bT', -, -, -, -, ⟨bΔ, hΔf⟩, -, eΔ⟩, -⟩ := hMW
  -- the inclusions of the local domains
  have sXu : ∀ q r Φ, Φ ∈ QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q r →
      Φ ∈ Qu (hM := hM) (hR := hR) (N := N) G ccube q r := fun q r Φ h => sYu q r Φ (sXY q r Φ h)
  have sXB : ∀ q r Φ, Φ ∈ QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q r →
      Φ ∈ QY (hM := hM) (hR := hR) (N := N) G ccube cEB RX q r := fun q r Φ h => sYB q r Φ (sXY q r Φ h)
  have sXcu : ∀ q r Φ, Φ ∈ QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q r →
      Φ ∈ Qu (hM := hM) (hR := hR) (N := N) G cu q r := fun q r Φ h => Qu_mono' G hcu q r (sXu q r Φ h)
  -- the rates
  have hδD0 : 0 < min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) := lt_min (by positivity) (by positivity)
  have hδD20 : min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) ≤ δ₀ / 2 ^ 20 := by
    have : δ₀ / 2 ^ 18 / 4 = δ₀ / 2 ^ 20 := by ring
    rw [← this]; exact min_le_right _ _
  have hδ6 : min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 2 ^ 6 ≤ δ₀ / 4 := by
    have h1 : δ₀ / 2 ^ 20 / 2 ^ 6 ≤ δ₀ / 4 := by
      rw [div_div]; exact div_le_div_of_nonneg_left hδ₀.le (by norm_num) (by norm_num)
    linarith only [h1, div_le_div_of_nonneg_right hδD20 (show (0 : ℝ) ≤ 2 ^ 6 by norm_num)]
  have hδQ' : min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 2 ^ 9 * 2 ^ 18 / 4 ≤ δ₀ / 4 := by
    rw [show min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 2 ^ 9 * 2 ^ 18 / 4 = min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) * 2 ^ 7 by ring]
    have h1 : δ₀ / 2 ^ 20 * 2 ^ 7 ≤ δ₀ / 4 := by
      rw [show δ₀ / 2 ^ 20 * 2 ^ 7 = δ₀ / 2 ^ 13 by ring]
      exact div_le_div_of_nonneg_left hδ₀.le (by norm_num) (by norm_num)
    linarith only [h1, mul_le_mul_of_nonneg_right hδD20 (show (0 : ℝ) ≤ 2 ^ 7 by norm_num)]
  -- `cor:landau-block-inverse` on the sequence: `block_inverse_general_perS` with `X = Δ_𝖺 - Δ_π` (`F = G_π`)
  obtain ⟨⟨bZ, hZf, hZx⟩, ⟨bI, hIf, hIr, hIx⟩⟩ := block_inverse_general_perS hG
    (fun Φ => SFBounds.DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1
      (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) (PairConcrete.aC_ne S) -
      deltaPiD hG (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) Φ) h28 hsep hD β hδ₀ hr1 hr2 hlog
    (𝔔 := QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (𝔔Y := QY (hM := hM) (hR := hR) (N := N) G ccube cE RX)
    (fun q r Φ h => qXT_reset q r Φ h)
    (good := fun Φ : Quad S N => Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ Φ ∧
      WalkConfig G S Set.univ aw Φ.U ∧ (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ ∀ x, Φ.ψ x ∈ G.lieC)
    (fun Φ hg => hg.1) (fun Φ hg => hQlie Φ hg.2.1) hCinv0 hθΓ
    (hQu.mono_dom sXu) ((hPdf.mono_dom sXv).mono_rate sk1.nonneg hδ18) (hQsu.mono_dom sXu)
    (fun Φ hg => eQ Φ (hg.1.of_sub sXL))
    (fun Φ hg => ePd Φ (hg.1.of_sub sXv) (walkConfig_mono ha2 hg.2.1) hg.2.2.1 hg.2.2.2)
    (fun Φ hg => eQs Φ (hg.1.of_sub sXL))
    ((hKf.mono_dom sYB).mono_const hCinv) hindK hreadK (fun Φ hg => hInv Φ (hg.1.of_sub sXB) hg.2.1) hpar hsmall
  let ωI := Sum.elim ωT (pbJPW ωT (trip3W (walkZ hD RW) ωPd (walkZ hD RW)))
  let KI := pbK (ωY := ωT) (ωZ := trip3W (walkZ hD RW) ωPd (walkZ hD RW)) KT
    (lbKZ (ωQ := (walkZ hD RW)) (ωP := ωPd) (ωQs := (walkZ hD RW)) KQ KPd KQs)
  -- `lem:second-operator-walks` on the sequence
  have hSOW := sow_perS hG h28 hsep hD β
    (𝔔 := QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (𝔔Y := QY (hM := hM) (hR := hR) (N := N) G ccube cE RX)
    (fun q r Φ h => qXT_reset q r Φ h)
    (good := fun Φ : Quad S N => Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ Φ ∧
      WalkConfig G S Set.univ aw Φ.U ∧ (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ ∀ x, Φ.ψ x ∈ G.lieC)
    (fun Φ hg => hg.1) (fun Φ hg => hQlie Φ hg.2.1) (fun Φ hg => hKG Φ hg.2.1)
    (δD := min (θΓ / 8) (δ₀ / 2 ^ 18 / 4)) (γb := γb) hδD0 hθΓ (min_le_left _ _) hLD hCinv0
    ((hGu.mono_dom sXu).mono_rate sk1.nonneg hδ6)
    (fun Φ hg => IsWalkExpansion.reset (eG Φ.reset (hadmG Φ (hg.1.of_sub sXu)) (walkConfig_mono ha1 hg.2.1)))
    hΔf eΔ
    ((hQu.mono_dom sXu).mono_rate fk1.nonneg hδQ') (fun Φ hg => eQ Φ (hg.1.of_sub sXL))
    ((hQsu.mono_dom sXu).mono_rate dk.nonneg hδQ') (fun Φ hg => eQs Φ (hg.1.of_sub sXL))
    ((hKf.mono_dom sYB).mono_const hCinv) hindK hreadK (fun Φ hg => hInv Φ (hg.1.of_sub sXB) hg.2.1)
    ((hVf.mono_dom sXcu).mono_rate dvk.nonneg hδv)
    (fun Φ hg => eV Φ (hg.1.of_sub sXcu) (walkConfig_mono hau hg.2.1))
    (fun ι => hGr0 ι) hVr hVl
    (let ⟨V', hV', hVa⟩ := hVfac; ⟨fun ι Φ => V' ι Φ, fun ι Φ => hV' ι Φ, hVa⟩) (fun ι Φ => hGL ι Φ.reset) hVL
    (fun ι Φ f μ x hx => hGV ι Φ.reset f μ x hx) hVV hsmall1 hsmall2
  obtain ⟨hunit, hA, hB', hZc, hIc, hF, hDv, hEv, hHv⟩ := hSOW
  -- `lem:minimiser-walks`(i): `H = G_πQ^*h̄²·(QG_πQ^*)^{-1}`; the first cubes are those of `G_π`, the last ones those
  -- of the inverse
  obtain ⟨⟨bH, hHf⟩, hxH⟩ := minimiser_walks_i h28 hsep β hδ₀ hθΓ hLD
    ((hPf.mono_dom sXv).mono_rate sk1.nonneg hδ18) (hQsu.mono_dom sXu) hIf
  let ωH := trip3W ωP (walkZ hD RW) ωI
  have hcH : ∀ t, (ωH t).cubes = (ωP t.1.1).cubes ++ ((walkZ hD RW) t.1.2.1).cubes ++ (ωI t.1.2.2).cubes :=
    fun t => (List.append_assoc _ _ _).symm
  have hHr : ∀ t, (ωH t).first.2 = 0 := fun t => by
    have e : (ωH t).first = (ωP t.1.1).first := by
      unfold RWalk.first
      simp only [hcH t, List.append_assoc]
      exact List.head_append_of_ne_nil (ωP _).ne
    rw [e]
    exact hPr _
  have hHf1 : ∀ t, (ωH t).first = (ωP t.1.1).first := fun t => by
    unfold RWalk.first
    simp only [hcH t, List.append_assoc]
    exact List.head_append_of_ne_nil (ωP _).ne
  -- `lem:minimiser-walks`(ii): `H₀ = GQ^*h̄²·Y⁻¹`, on `𝔔_Y`, the terms depending on `𝐔` only
  obtain ⟨⟨bH0, hH0f⟩, hU0, hxH0⟩ := minimiser_walks_ii h28 hsep β hθΓ hθδ hLΓ (hGu.mono_dom sYu)
    (hQsu.mono_dom sYu) ((hKf.mono_dom sYB).mono_const hCinv) (fun ι Φ Φ' h => reset_U KG ι Φ Φ' h)
    (fun ι Φ Φ' h => hQsU ι Φ Φ' h) hindK
  let ωH0 := trip3W (fun ι => (ωG ι).lift hRW2) (walkZ hD RW) ωT
  have hcH0 : ∀ t, (ωH0 t).cubes = ((fun ι => (ωG ι).lift hRW2) t.1.1).cubes ++ ((walkZ hD RW) t.1.2.1).cubes ++ (ωT t.1.2.2).cubes :=
    fun t => (List.append_assoc _ _ _).symm
  have hH0r : ∀ t, (ωH0 t).first.2 = 0 := fun t => by
    have e : (ωH0 t).first = ((ωG t.1.1).lift hRW2).first := by
      unfold RWalk.first
      simp only [hcH0 t, List.append_assoc]
      exact List.head_append_of_ne_nil ((ωG _).lift hRW2).ne
    rw [e]
    exact hGr0 _
  have hH0f1 : ∀ t, (ωH0 t).first = ((ωG t.1.1).lift hRW2).first := fun t => by
    unfold RWalk.first
    simp only [hcH0 t, List.append_assoc]
    exact List.head_append_of_ne_nil ((ωG _).lift hRW2).ne
  unfold SOWConclusion
  refine ⟨qXT_localDomains hG (hcEc.trans hc256) hcEc hc256 RX γ β, ⟨bZ, hZf, hZx⟩,
    ⟨bI, hIf, hIr, hIx⟩, hunit, hA, hB', hZc, hIc, hF, hDv, hEv, hHv, ?_, ?_⟩
  · exact ⟨bH, hHr, fun j Φ f f' hff => by
        rw [rw_last_app (hcH j)] at hff
        change (KP _ Φ) ((KQs _ Φ) ((KI _ Φ) f)) = (KP _ Φ) ((KQs _ Φ) ((KI _ Φ) f'))
        rw [hIr _ Φ f f' hff],
      fun j Φ _ μ x => hPL j.1.1 Φ _ μ x,
      fun j Φ _ μ x hx => hPV j.1.1 Φ _ μ x (by rw [← hHf1 j]; exact hx), hHf, fun Φ hg => by
        obtain ⟨Inv, h1, h2, hInvx, -⟩ := hIx Φ hg
        have hsplit := qgq_split_gen hG (fun Φ => SFBounds.DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1
          (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) (PairConcrete.aC_ne S) -
          deltaPiD hG (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) Φ) γb hD Φ
        rw [hsplit] at h1 h2
        have e2 := hpiD_eq_inv hG γb hD (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) Φ (hQlie Φ hg.2.1) Inv h1 h2
        exact IsWalkExpansion.of_eq (hxH Φ _ _ _ hg.1
          (eP Φ (hg.1.of_sub sXv) (walkConfig_mono ha2 hg.2.1) hg.2.2.1 hg.2.2.2) (eQs Φ (hg.1.of_sub sXL)) hInvx)
          e2.symm⟩
  · exact ⟨bH0, hH0r, fun j Φ f f' hff => by
        rw [rw_last_app (hcH0 j)] at hff
        change (KG _ Φ.reset) ((KQs _ Φ) ((KT _ Φ) f)) = (KG _ Φ.reset) ((KQs _ Φ) ((KT _ Φ) f'))
        rw [hreadK _ Φ f f' hff],
      fun j Φ _ μ x => hGL j.1.1 Φ.reset _ μ x,
      fun j Φ _ μ x hx => hGV j.1.1 Φ.reset _ μ x (by rw [hH0f1 j] at hx; exact hx), hH0f.mono_dom sXY, hU0, fun Φ hg => by
        obtain ⟨YI, h1, h2, hYIx⟩ := hInv Φ (hg.1.of_sub sXB) hg.2.1
        exact ⟨YI, h1, h2, hxH0 Φ _ _ _ (hg.1.of_sub sXY)
          (IsWalkExpansion.reset (eG Φ.reset (hadmG Φ (hg.1.of_sub sXu)) (walkConfig_mono ha1 hg.2.1)))
          (eQs Φ (hg.1.of_sub sXL)) hYIx⟩⟩

end WalkFamilies
end CoreLean

end
