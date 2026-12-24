module

public import CoreLean.MW4b2c0

@[expose] public section

/-! # `lem:minimiser-walks` on one sequence at the actual operators

BALABAN_CORE.tex, `lem:minimiser-walks` (l. 10384–10452) and its proof, on one sequence of the torus: the clauses of
`MinimiserWalksStatementX` from the families of the lemmata the proof uses (`cor:landau-block-inverse` through
`landau_block_inverse_ii_supp`, the families of `G_π` and of `𝔰 ↦ G_πf_𝔰` of `lem:landau-walks`, of `Qh²`, `Q^*h̄²` of
`lem:local-units`(ii), of `G` of `thm:walk-structure`, of `Y⁻¹` of `lem:block-inverse-walks`(iv)): (i)–(iii) by
`minimiser_walks_i/ii/iii`, (iv) by `minimiser_walks_iv_perS`, the actual operators by `hpiD_eq_inv`, `tOp_eq_inv`,
`delta2D_eq`, the constant by `cDelta_le`, and the transpose identity by `minimiser_transpose`.
* `minimiser_walks_perS`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators
  CompressedInverse ConcretePairing

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- An expansion of an operator is an expansion of an equal operator. -/
lemma IsWalkExpansion.of_eq {S : SeqDom} {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] {I : Type*} {K : I → Quad S N → E₁ →L[ℂ] E₂} {Φ : Quad S N}
    {A B : E₁ →L[ℂ] E₂} (h : IsWalkExpansion K Φ A) (e : A = B) : IsWalkExpansion K Φ B := e ▸ h

open Classical in
/-- **`lem:minimiser-walks` on one sequence** at the actual operators (see the module documentation). -/
theorem minimiser_walks_perS {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM}
    {hR : 12 * S.L ≤ S.R} {RW : ℕ} (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    (hLT : 10 < S.L ^ S.mT) (hM3 : 3 ≤ S.mM) (hRM : 64 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))) (RX : ℕ)
    {β ccube cE γ γb δ₀ θΓ aw Cπ Clf Cinv Bw' CQ θπ KC2 cC2 cq : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hγ : 0 ≤ γ) (hδ₀ : 0 < δ₀) (hδ1 : δ₀ ≤ 1) (hθΓ : 0 < θΓ) (hθδ : θΓ ≤ 2 * δ₀)
    (hCπ : 0 ≤ Cπ) (hClf : 0 ≤ Clf) (hCinv : 0 ≤ Cinv) (hKC2 : 0 ≤ KC2) (hCQ : KC2 * cse S ≤ CQ)
    (hC2 : C2Small G S cC2 KC2) (hQG : QGood1Small G S cq) (hFr : FrameProvider G S hM hR ccube)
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
  let 𝔔Y := QY (hM := hM) (hR := hR) (N := N) G ccube cE RX
  let D := S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))
  let E := LBond S → Mat
  let F1 := Form1 N (SequenceAverages.N0 S)
  let E3 := Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
  let δπ := δ₀ / 2 ^ 18
  let δD := min (θΓ / 8) (δπ / 4)
  let c1 := fun (α δ : ℝ) => (S.toContSeq).c1 α δ
  let N2 := countN2 S.L RW
  let CXinv := Cinv * (1 + c1 (1 / 4) (δD / 4))
  let CH := c1 (1 / 4) (δD / 2 ^ 4) * c1 (1 / 4) (δD / 2 ^ 3) * (S.L : ℝ) ^ 4 * N2 ^ 2 * Cπ * Clf * CXinv
  let CH0 := c1 (1 / 4) (θΓ / 2 ^ 4) * c1 (1 / 4) (θΓ / 2 ^ 3) * (S.L : ℝ) ^ 4 * N2 ^ 2 * Bw' * Clf * Cinv
  let CT' := c1 (1 / 4) (δD / 2 ^ 3) * c1 (1 / 4) δπ * (S.L : ℝ) ^ 3 * N2 ^ 2 * CXinv * Clf * Cπ
  let CΔ' := 160 * N * CQ * (S.L : ℝ) ^ 9 * c1 (1 / 2) (δD / 2 ^ 5) * Real.exp (18 * (S.L : ℝ) ^ 2)
  let Qa := fun Φ : Quad S N => Qseq S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U
  let Qsa := fun Φ : Quad S N => QseqStar S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U
  let Gv := fun Φ : Quad S N => SFBounds.GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 D
    (PairConcrete.aC_ne S)
  let good := fun Φ : Quad S N => Admissible hD RW 𝔔 Set.univ Φ ∧ WalkConfig G S Set.univ aw Φ.U ∧
    (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ ∀ x, Φ.ψ x ∈ G.lieC
  let goodY := fun Φ : Quad S N => Admissible hD RW 𝔔Y Set.univ Φ ∧ WalkConfig G S Set.univ aw Φ.U
  -- the family of `(QG_πQ^* + 𝒵)^{-1}` and the families of (i), (ii), (iii)
  let ωM := Sum.elim ωY (pbJPW ωY (trip3W ωQ ωPd ωQs))
  let KM := pbK (ωY := ωY) (ωZ := trip3W ωQ ωPd ωQs) KY (lbKZ (ωQ := ωQ) (ωP := ωPd) (ωQs := ωQs) KQ KPd KQs)
  let KH := fun (t : Trip3 ωP ωQs ωM) (Φ : Quad S N) => (KP t.1.1 Φ).comp ((KQs t.1.2.1 Φ).comp (KM t.1.2.2 Φ))
  let KH0 := fun (t : Trip3 ωG ωQsY ωY) (Φ : Quad S N) =>
    (KG t.1.1 Φ).comp ((KQsY t.1.2.1 Φ).comp (KY t.1.2.2 Φ))
  let ωT := trip3W ωM ωQ ωW
  let KT := fun (t : Trip3 ωM ωQ ωW) (Φ : Quad S N) => (KM t.1.1 Φ).comp ((KQ t.1.2.1 Φ).comp (KW t.1.2.2 Φ))
  -- (i)
  (∃ bH : Trip3 ωP ωQs ωM → ℝ,
    IsWalkFamily G (dataKind S) (fieldKind1 β) 𝔔 CH (-1) (δD / 2 ^ 5) (trip3W ωP ωQs ωM) bH KH ∧
    ∀ Φ, good Φ → IsWalkExpansion KH Φ (LinearMap.toContinuousLinearMap (hpiD hG D Φ))) ∧
  -- (ii)
  (∃ bH0 : Trip3 ωG ωQsY ωY → ℝ,
    IsWalkFamily G (dataKind S) (fieldKind1 β) 𝔔Y CH0 (-1) (θΓ / 2 ^ 5) (trip3W ωG ωQsY ωY) bH0 KH0 ∧
    (∀ ι (Φ Φ' : Quad S N), Φ.U = Φ'.U → KH0 ι Φ = KH0 ι Φ') ∧
    ∀ Φ, goodY Φ → ∃ Inv : E →L[ℂ] E,
      (yop S hG D Φ.U + zsum hG γb hD).comp Inv = ContinuousLinearMap.id ℂ E ∧
      Inv.comp (yop S hG D Φ.U + zsum hG γb hD) = ContinuousLinearMap.id ℂ E ∧
      IsWalkExpansion KH0 Φ ((LinearMap.toContinuousLinearMap (Gv Φ)).comp
        ((LinearMap.toContinuousLinearMap (Qsa Φ)).comp Inv))) ∧
  -- (iii) and (iv)
  (∃ bT : Trip3 ωM ωQ ωW → ℝ,
    IsWalkFamily G (divKind β) (dataKind S) 𝔔 CT' 0 (δD / 2 ^ 4) ωT bT KT ∧
    (∀ t Φ s (c : LBond S), cm c ∉ enl (ωT t).first.1 0 → KT t Φ s c = 0) ∧
    (∀ Φ, good Φ → IsWalkExpansion KT Φ (LinearMap.toContinuousLinearMap
      (cinv (piFun hG (LBond S)) (Qa Φ ∘ₗ gpiD hG D Φ ∘ₗ Qsa Φ) ∘ₗ Qa Φ ∘ₗ gpiD hG D Φ ∘ₗ fSource Φ.U))) ∧
    (∀ t, (ωT t).double.cubes = doubledCubes (ωT t).cubes) ∧
    (∃ bΔ : Trip3 ωM ωQ ωW → ℝ, IsWalkFamily G (fieldKind1 β) sourceKind1 𝔔 (CΔ' * CT' * γ) (-1) (δD / 2 ^ 6)
      (fun t => (ωT t).double) bΔ (fun t Φ => deltaTerm (ωT t) (KT t) Φ)) ∧
    (∀ t Φ, Admissible hD RW 𝔔 (ωT t).X Φ →
      deltaTerm (ωT t) (KT t) Φ = LinearMap.toContinuousLinearMap (delta2w Φ.U (KT t Φ (Φ.K, Φ.ψ, Φ.p)))) ∧
    ∀ Φ, good Φ → IsWalkExpansion (fun t Φ => deltaTerm (ωT t) (KT t) Φ) Φ
      (LinearMap.toContinuousLinearMap (delta2D hG D Φ))) ∧
  -- the transpose identity
  ∀ (Φ : Quad S N) (ν : E) (A : F1),
    dataFunctional ν (cinv (piFun hG (LBond S)) (Qa Φ ∘ₗ gpiD hG D Φ ∘ₗ Qsa Φ) (Qa Φ (gpiD hG D Φ A))) =
      2 * pairForm1 (PairConcrete.aC S) (hpiD hG D Φ ν) A
  := by
  intro 𝔔 𝔔Y D E F1 E3 δπ δD c1 N2 CXinv CH CH0 CT' CΔ' Qa Qsa Gv good goodY ωM KM KH KH0 ωT KT
  have hgood : ∀ Φ, good Φ → Admissible hD RW 𝔔 Set.univ Φ := fun Φ h => h.1
  have hadmY : ∀ Φ, Admissible hD RW 𝔔 Set.univ Φ → Admissible hD RW 𝔔Y Set.univ Φ :=
    fun Φ h q r hq hr hX => hQY q r Φ (h q r hq hr hX)
  have hδD : 0 < δD := lt_min (by positivity) (by positivity)
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hRMp : (0 : ℝ) < ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by linarith
  -- `cor:landau-block-inverse`(ii) with the supports and the first radii
  obtain ⟨-, bM, hMf, hMs, hMr, hMx⟩ := landau_block_inverse_ii_supp hG h28 hsep hD β hδ₀ hr1 hr2 hlog
    h𝔔 (good := good) hgood (fun Φ hg => hQlie Φ hg.1 hg.2.1) hCinv hθΓ hQ hPd hQs
    (fun Φ hg => eQ Φ hg.1 hg.2.1) (fun Φ hg => ePd Φ hg.1 hg.2.1 hg.2.2.1 hg.2.2.2)
    (fun Φ hg => eQs Φ hg.1 hg.2.1) hY hYU (fun Φ hg => eY Φ (hadmY Φ hg.1) hg.2.1) hpar hsmall hYs hYr
  -- (i)
  obtain ⟨⟨bH, hH⟩, hxH⟩ := minimiser_walks_i h28 hsep β hδ₀ hθΓ hLD hP hQs hMf
  -- (ii)
  obtain ⟨⟨bH0, hH0⟩, hU0, hxH0⟩ := minimiser_walks_ii h28 hsep β hθΓ hθδ hLΓ hGf hQsY hY hGU hQsYU hYU
  -- (iii)
  obtain ⟨⟨bT, hfT⟩, hvT, hxT⟩ := minimiser_walks_iii h28 hsep β hδ₀ hθΓ hLD hL0 hMf hQ hW hMs
  have hcT : ∀ t, (ωT t).cubes = (ωM t.1.1).cubes ++ (ωQ t.1.2.1).cubes ++ (ωW t.1.2.2).cubes :=
    fun t => (trip3W_cubes ωM ωQ ωW t).trans (List.append_assoc _ _ _).symm
  -- the expansion of (iii) at the actual operator
  have expT : ∀ Φ, good Φ → IsWalkExpansion (fun (t : Trip3 ωM ωQ ωW) (Φ : Quad S N) => (KM t.1.1 Φ).comp ((KQ t.1.2.1 Φ).comp (KW t.1.2.2 Φ))) Φ
      (LinearMap.toContinuousLinearMap (cinv (piFun hG (LBond S)) (Qa Φ ∘ₗ gpiD hG D Φ ∘ₗ Qsa Φ) ∘ₗ Qa Φ ∘ₗ
        gpiD hG D Φ ∘ₗ fSource Φ.U)) := fun Φ hg => by
    obtain ⟨Inv, h1, h2, hInvx, -⟩ := hMx Φ hg
    have hsplit := qgq_split hG γb hD Φ
    rw [hsplit] at h1 h2
    have hx := hxT Φ Inv _ _ hg.1 hInvx (eQ Φ hg.1 hg.2.1) (eW Φ hg.1 hg.2.1 hg.2.2.1 hg.2.2.2)
    have e1 := tOp_eq_inv hG γb hD (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) Φ (hQlie Φ hg.1 hg.2.1) Inv h1 h2
    exact IsWalkExpansion.of_eq hx (Eq.trans (ContinuousLinearMap.ext fun _ => rfl) e1.symm)
  -- (iv)
  have hδT : 0 < δD / 2 ^ 4 := by positivity
  have hδT1 : δD / 2 ^ 4 ≤ 1 := by
    have : δD ≤ θΓ / 8 := min_le_left _ _
    linarith
  have hk : 3 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ δD / 2 ^ 4 / 4 := by
    have h6 : 16 * Real.log S.L ≤ δD / 2 ^ 6 * ((S.R * S.L ^ S.mM : ℕ) : ℝ) := (hLD 6 (by norm_num)).2.2
    have hlogL : 0 ≤ Real.log S.L := Real.log_nonneg hL1
    have key : 3 * Real.log S.L ≤ δD / 2 ^ 6 * ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by linarith
    calc 3 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))
        = (3 * Real.log S.L) / ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by ring
      _ ≤ δD / 2 ^ 6 := (div_le_iff₀ hRMp).2 key
      _ = δD / 2 ^ 4 / 4 := by ring
  have hr1' : (S.toContSeq).r1 (1 / 4) (δD / 2 ^ 4) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := (hLD 4 (by norm_num)).1
  have hlastT : ∀ t, (ωT t).last.2 = 0 := fun t => by
    rw [CoreLean.WalkFamilies.rw_last_app (hcT t)]
    exact hWl _
  have hfirstT : ∀ t, (ωT t).first.2 = 0 ∨ (ωT t).first.2 = RX := fun t => by
    rw [CoreLean.WalkFamilies.rw_first_app (show (ωT t).cubes = (ωM t.1.1).cubes ++ ((ωQ t.1.2.1).cubes ++
      (ωW t.1.2.2).cubes) by rw [hcT t, List.append_assoc])]
    exact hMr _
  obtain ⟨hcub, ⟨bΔ, hΔ⟩, hcore, hexp⟩ := minimiser_walks_iv_perS hD hLT hM3 hRM hn hKC2 hC2 hQG hcE2 hcEq hFr
    hβ0 hβ1 hγ hδT hδT1 hk hr1' hfT hvT hlastT hfirstT
  -- the constant of (iv)
  have hc1a : 0 ≤ (S.toContSeq).c1 (1 / 4) (δD / 2 ^ 3) := c1_nonneg (S := S) _ _
  have hc1b : 0 ≤ (S.toContSeq).c1 (1 / 4) δπ := c1_nonneg (S := S) _ _
  have hc1c : 0 ≤ (S.toContSeq).c1 (1 / 4) (δD / 4) := c1_nonneg (S := S) _ _
  have hc1d : 0 ≤ (S.toContSeq).c1 (1 / 2) (δD / 2 ^ 5) := c1_nonneg (S := S) _ _
  have hCX : 0 ≤ CXinv := mul_nonneg hCinv (by linarith)
  have hCT : 0 ≤ CT' := by
    have h1 : 0 ≤ (S.toContSeq).c1 (1 / 4) (δD / 2 ^ 3) * (S.toContSeq).c1 (1 / 4) δπ * (S.L : ℝ) ^ 3 * N2 ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg hc1a hc1b) (by positivity)) (by positivity)
    exact mul_nonneg (mul_nonneg (mul_nonneg h1 hCX) hClf) hCπ
  have hΔle : 48 * N * KC2 * cse S * (S.L : ℝ) ^ 6 * (S.toContSeq).c1 (1 / 4) (δD / 2 ^ 4) *
      Real.exp ((2 * (2 + 16 * (S.L : ℝ)) + (4 + 16 * (S.L : ℝ))) / 4) ≤ CΔ' := by
    refine (cDelta_le S N hKC2 (δD := δD)).trans ?_
    have hE := (Real.exp_pos (18 * (S.L : ℝ) ^ 2)).le
    have hP : 0 ≤ (S.L : ℝ) ^ 9 * (S.toContSeq).c1 (1 / 2) (δD / 2 ^ 5) * Real.exp (18 * (S.L : ℝ) ^ 2) :=
      mul_nonneg (mul_nonneg (by positivity) hc1d) hE
    calc 160 * N * (KC2 * cse S) * (S.L : ℝ) ^ 9 * (S.toContSeq).c1 (1 / 2) (δD / 2 ^ 5) *
          Real.exp (18 * (S.L : ℝ) ^ 2)
        = (160 * N) * (KC2 * cse S) * ((S.L : ℝ) ^ 9 * (S.toContSeq).c1 (1 / 2) (δD / 2 ^ 5) *
          Real.exp (18 * (S.L : ℝ) ^ 2)) := by ring
      _ ≤ (160 * N) * CQ * ((S.L : ℝ) ^ 9 * (S.toContSeq).c1 (1 / 2) (δD / 2 ^ 5) *
          Real.exp (18 * (S.L : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCQ (by positivity)) hP
      _ = CΔ' := by simp only [CΔ', c1]; ring
  have hΔ' := (hΔ.mono_const (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hΔle hCT) hγ)).congr_params
    rfl rfl (show δD / 2 ^ 4 / 4 = δD / 2 ^ 6 by ring)
  refine ⟨⟨bH, hH, fun Φ hg => ?_⟩, ⟨bH0, hH0, hU0, fun Φ hg => ?_⟩,
    ⟨bT, hfT, hvT, expT, hcub, ⟨bΔ, hΔ'⟩, hcore, fun Φ hg => ?_⟩, fun Φ ν A => minimiser_transpose hG D Φ ν A⟩
  · -- (i): `H = G_πQ^*Inv`
    obtain ⟨Inv, h1, h2, hInvx, -⟩ := hMx Φ hg
    have hsplit := qgq_split hG γb hD Φ
    rw [hsplit] at h1 h2
    have e2 := hpiD_eq_inv hG γb hD (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) Φ (hQlie Φ hg.1 hg.2.1) Inv h1 h2
    exact IsWalkExpansion.of_eq (hxH Φ _ _ _ hg.1 (eP Φ hg.1 hg.2.1 hg.2.2.1 hg.2.2.2) (eQs Φ hg.1 hg.2.1) hInvx)
      e2.symm
  · -- (ii)
    obtain ⟨YI, h1, h2, hYIx⟩ := eY Φ hg.1 hg.2
    exact ⟨YI, h1, h2, hxH0 Φ _ _ _ hg.1 (eG Φ hg.1 hg.2) (eQsY Φ hg.1 hg.2) hYIx⟩
  · -- (iv): the expansion of `Δ^{(2)}`
    have hx := hexp Φ _ hg.1 (expT Φ hg)
    have e : (LinearMap.toContinuousLinearMap (cinv (piFun hG (LBond S)) (Qa Φ ∘ₗ gpiD hG D Φ ∘ₗ Qsa Φ) ∘ₗ Qa Φ ∘ₗ
        gpiD hG D Φ ∘ₗ fSource Φ.U)) (Φ.K, Φ.ψ, Φ.p) =
        cinv (piFun hG (LBond S)) (Qa Φ ∘ₗ gpiD hG D Φ ∘ₗ Qsa Φ) (Qa Φ (gpiD hG D Φ Φ.J)) := by
      show cinv (piFun hG (LBond S)) (Qa Φ ∘ₗ gpiD hG D Φ ∘ₗ Qsa Φ)
          (Qa Φ (gpiD hG D Φ (fSource Φ.U (Φ.K, Φ.ψ, Φ.p)))) = _
      rw [fSource_second]
    rw [delta2D_eq hG D Φ, ← e]
    exact hx

end WalkFamilies
end CoreLean

end
