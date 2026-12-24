module

public import CoreLean.US15b

@[expose] public section

/-! # `lem:unit-second-entry`, US15c: `G₁` of the Dirichlet problem at the quadruples of `thm:walks`

BALABAN_CORE.tex, proof of `lem:unit-second-entry`: at the quadruples of `thm:walks` the shifted block form
`QG_πQ^* + Σ𝒵` is invertible (`landau_block_inverse_ii_supp`, from the inputs of `minimiser_walks_perS2`), so the two
definitions of `H`, of `Δ^{(2)}` and of `G₁` agree (`hpiD_eq_dirichletHpi`, `delta2D_eq_dirichlet`,
`dirichletG1_eq_g1D`).
* `g1_eq_perS`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators
  CompressedInverse ConcretePairing

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **`dirichletG1 = g1D`** at the quadruples of `thm:walks`, from the inputs of `minimiser_walks_perS2`. -/
theorem g1_eq_perS {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM}
    {hR : 12 * S.L ≤ S.R} {RW : ℕ} (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    (hLT : 10 < S.L ^ S.mT) (hM3 : 3 ≤ S.mM) (hRM : 64 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))) (RX : ℕ)
    {β ccube cE γ γb δ₀ θΓ aw Cπ Clf Cinv Bw' CQ θπ KC2 cC2 cq : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hγ : 0 ≤ γ) (hδ₀ : 0 < δ₀) (hδ1 : δ₀ ≤ 1) (hθΓ : 0 < θΓ) (hθδ : θΓ ≤ 2 * δ₀)
    (hCπ : 0 ≤ Cπ) (hClf : 0 ≤ Clf) (hCinv : 0 ≤ Cinv) (hKC2 : 0 ≤ KC2) (hCQ : KC2 * cse S ≤ CQ)
    (hC2 : C2Small G S cC2 KC2) (hQG : QGood1Small G S cq) (hFr : FrameProviderD G hD ccube)
    (hcE2 : cE ≤ cC2) (hcEq : cE ≤ cq)
    (hr1 : (S.toContSeq).r1 (1 / 4) (δ₀ / 2 ^ 18) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr2 : (S.toContSeq).r1 (1 / 4) (δ₀ / 2 ^ 18 / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlog : 4 * Real.log S.L ≤ δ₀ / 2 ^ 18 / 2 * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hLD : LargeFor (S := S) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4))) (hLΓ : LargeFor (S := S) θΓ)
    (hL0 : LargeFor (S := S) δ₀)
    (h𝔔 : ∀ q r Φ, Φ ∈ QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q r →
      Quad.ofPair Φ.U 0 ∈ QY (hM := hM) (hR := hR) (N := N) G ccube cE RX q r)
    (hQY : ∀ q r Φ, Φ ∈ QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q r →
      Φ ∈ QY (hM := hM) (hR := hR) (N := N) G ccube cE RX q r)
    (hQlie : ∀ Φ : Quad S N, Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ Φ →
      WalkConfig G S Set.univ aw Φ.U → ∀ (x : Form1 N (SequenceAverages.N0 S)) (c : LBond S),
      Qseq S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U (piF1 hG (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) x) c
        ∈ G.lieC)
    {IQ IPd IQs IY IP IW IG IQsY : Type}
    {ωQ : IQ → RWalk hD RW} {bQ : IQ → ℝ}
    {KQ : IQ → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] (LBond S → Mat)}
    {ωPd : IPd → RWalk hD RW} {bPd : IPd → ℝ}
    {KPd : IPd → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S)}
    {ωQs : IQs → RWalk hD RW} {bQs : IQs → ℝ}
    {KQs : IQs → Quad S N → (LBond S → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 S)}
    {ωY : IY → RWalk hD RW} {bY : IY → ℝ} {KY : IY → Quad S N → (LBond S → Mat) →L[ℂ] (LBond S → Mat)}
    {ωP : IP → RWalk hD RW} {bP : IP → ℝ}
    {KP : IP → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S)}
    {ωW : IW → RWalk hD RW} {bW : IW → ℝ}
    {KW : IW → Quad S N → (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)) →L[ℂ] Form1 N (SequenceAverages.N0 S)}
    {ωG : IG → RWalk hD RW} {bG : IG → ℝ}
    {KG : IG → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S)}
    {ωQsY : IQsY → RWalk hD RW} {bQsY : IQsY → ℝ}
    {KQsY : IQsY → Quad S N → (LBond S → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 S)}
    (hQ : IsWalkFamily G (fieldKind1 β) (dataKind S) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      Clf 1 (δ₀ / 4) ωQ bQ KQ)
    (hPd : IsWalkFamily G sourceKind1 (fieldKind1 β) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      θπ 1 (δ₀ / 2 ^ 18) ωPd bPd KPd)
    (hQs : IsWalkFamily G (dataKind S) sourceKind1 (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      Clf 0 (δ₀ / 4) ωQs bQs KQs)
    (hY : IsWalkFamily G (dataKind S) (dataKind S) (QY (hM := hM) (hR := hR) (N := N) G ccube cE RX)
      Cinv (-2) (θΓ / 8) ωY bY KY)
    (hYU : ∀ κ (Φ Φ' : Quad S N), Φ.U = Φ'.U → KY κ Φ = KY κ Φ')
    (hYs : ∀ κ Φ f (c : LBond S), cm c ∉ enl (ωY κ).first.1 0 → KY κ Φ f c = 0)
    (hYr : ∀ κ, (ωY κ).first.2 = 0 ∨ (ωY κ).first.2 = RX)
    (hP : IsWalkFamily G sourceKind1 (fieldKind1 β) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      Cπ 1 (δ₀ / 2 ^ 18) ωP bP KP)
    (hW : IsWalkFamily G (divKind β) (fieldKind1 β) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      Cπ 1 (δ₀ / 2 ^ 18) ωW bW KW)
    (hWl : ∀ i, (ωW i).last.2 = 0)
    (hGf : IsWalkFamily G sourceKind1 (fieldKind1 β) (QY (hM := hM) (hR := hR) (N := N) G ccube cE RX)
      Bw' 1 (δ₀ / 4) ωG bG KG)
    (hGU : ∀ ι (Φ Φ' : Quad S N), Φ.U = Φ'.U → KG ι Φ = KG ι Φ')
    (hQsY : IsWalkFamily G (dataKind S) sourceKind1 (QY (hM := hM) (hR := hR) (N := N) G ccube cE RX)
      Clf 0 (δ₀ / 4) ωQsY bQsY KQsY)
    (hQsYU : ∀ ι (Φ Φ' : Quad S N), Φ.U = Φ'.U → KQsY ι Φ = KQsY ι Φ')
    (hpar : ∀ k : ℕ, k ≤ 3 →
      (S.toContSeq).r1 (1 / 4) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 2 ^ k) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) ∧
      (S.toContSeq).r1 (1 / 2) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 2 ^ k) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) ∧
      8 * Real.log S.L ≤ min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 2 ^ k * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hsmall : (S.toContSeq).c1 (1 / 2) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 4) * countN2 S.L RW *
      ((S.toContSeq).c1 (1 / 4) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4)) * (S.L : ℝ) ^ 2 * countN2 S.L RW * Cinv *
        ((S.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 18 / 2) * (S.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 18) * S.L *
          countN2 S.L RW ^ 2 * Clf ^ 2 * θπ)) ≤ 1 / 2)
    (eQ : ∀ Φ : Quad S N, Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ Φ →
      WalkConfig G S Set.univ aw Φ.U →
      IsWalkExpansion KQ Φ (LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U)))
    (eQs : ∀ Φ : Quad S N, Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ Φ →
      WalkConfig G S Set.univ aw Φ.U →
      IsWalkExpansion KQs Φ (LinearMap.toContinuousLinearMap
        (QseqStar S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U)))
    (ePd : ∀ Φ : Quad S N, Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ Φ →
      WalkConfig G S Set.univ aw Φ.U → (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) → (∀ x, Φ.ψ x ∈ G.lieC) →
      IsWalkExpansion KPd Φ (LinearMap.toContinuousLinearMap
        (gpiD hG (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) Φ -
          SFBounds.GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1
            (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) (PairConcrete.aC_ne S))))
    (eP : ∀ Φ : Quad S N, Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ Φ →
      WalkConfig G S Set.univ aw Φ.U → (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) → (∀ x, Φ.ψ x ∈ G.lieC) →
      IsWalkExpansion KP Φ (LinearMap.toContinuousLinearMap
        (gpiD hG (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) Φ)))
    (eW : ∀ Φ : Quad S N, Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ Φ →
      WalkConfig G S Set.univ aw Φ.U → (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) → (∀ x, Φ.ψ x ∈ G.lieC) →
      IsWalkExpansion KW Φ (LinearMap.toContinuousLinearMap
        (gpiD hG (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) Φ ∘ₗ fSource Φ.U)))
    (eY : ∀ Φ : Quad S N, Admissible hD RW (QY (hM := hM) (hR := hR) (N := N) G ccube cE RX) Set.univ Φ →
      WalkConfig G S Set.univ aw Φ.U → ∃ YI : (LBond S → Mat) →L[ℂ] (LBond S → Mat),
        (yop S hG (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) Φ.U + zsum hG γb hD).comp YI =
          ContinuousLinearMap.id ℂ _ ∧
        YI.comp (yop S hG (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) Φ.U + zsum hG γb hD) =
          ContinuousLinearMap.id ℂ _ ∧ IsWalkExpansion KY Φ YI)
    (eG : ∀ Φ : Quad S N, Admissible hD RW (QY (hM := hM) (hR := hR) (N := N) G ccube cE RX) Set.univ Φ →
      WalkConfig G S Set.univ aw Φ.U →
      IsWalkExpansion KG Φ (LinearMap.toContinuousLinearMap (SFBounds.GsD S hG (fun _ => True)
        (fun W => LogM (W : Mat)) Φ.U 1 (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) (PairConcrete.aC_ne S))))
    (eQsY : ∀ Φ : Quad S N, Admissible hD RW (QY (hM := hM) (hR := hR) (N := N) G ccube cE RX) Set.univ Φ →
      WalkConfig G S Set.univ aw Φ.U →
      IsWalkExpansion KQsY Φ (LinearMap.toContinuousLinearMap
        (QseqStar S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U))) :
  let 𝔔 := QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β
  let D := S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))
  let good := fun Φ : Quad S N => Admissible hD RW 𝔔 Set.univ Φ ∧ WalkConfig G S Set.univ aw Φ.U ∧
    (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ ∀ x, Φ.ψ x ∈ G.lieC
  ∀ Φ, good Φ → dirichletG1 hG Set.univ Φ.U Φ.J = g1D hG D Φ := by
  intro 𝔔 D good
  let 𝔔Y := QY (hM := hM) (hR := hR) (N := N) G ccube cE RX
  have hgood : ∀ Φ, good Φ → Admissible hD RW 𝔔 Set.univ Φ := fun Φ h => h.1
  have hadmY : ∀ Φ, Admissible hD RW 𝔔 Set.univ Φ → Admissible hD RW 𝔔Y Set.univ Φ :=
    fun Φ h q r hq hr hX => hQY q r Φ (h q r hq hr hX)
  -- `cor:landau-block-inverse`(ii) with the supports and the first radii
  obtain ⟨-, bM, hMf, hMs, hMr, hMx⟩ := landau_block_inverse_ii_supp hG h28 hsep hD β hδ₀ hr1 hr2 hlog
    h𝔔 (good := good) hgood (fun Φ hg => hQlie Φ hg.1 hg.2.1) hCinv hθΓ hQ hPd hQs
    (fun Φ hg => eQ Φ hg.1 hg.2.1) (fun Φ hg => ePd Φ hg.1 hg.2.1 hg.2.2.1 hg.2.2.2)
    (fun Φ hg => eQs Φ hg.1 hg.2.1) hY hYU (fun Φ hg => eY Φ (hadmY Φ hg.1) hg.2.1) hpar hsmall hYs hYr
  set JM := IY ⊕ pbJP ωY (trip3W ωQ ωPd ωQs) with hJMdef
  set ωM : JM → RWalk hD RW := Sum.elim ωY (pbJPW ωY (trip3W ωQ ωPd ωQs)) with hωMdef
  set KM := pbK (ωY := ωY) (ωZ := trip3W ωQ ωPd ωQs) KY (lbKZ (ωQ := ωQ) (ωP := ωPd) (ωQs := ωQs) KQ KPd KQs)
    with hKMdef
  intro Φ hg
  obtain ⟨Inv, h1, h2, -, -⟩ := hMx Φ hg
  have hsplit := qgq_split hG γb hD Φ
  rw [hsplit] at h1 h2
  exact dirichletG1_eq_g1D hG Φ (delta2D_eq_dirichlet hG Φ
    (hpiD_eq_dirichletHpi hG γb hD Φ (hQlie Φ hg.1 hg.2.1) Inv h1 h2))

end WalkFamilies
end CoreLean

end
