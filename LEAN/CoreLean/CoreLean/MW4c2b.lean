module

public import CoreLean.MW4c2a

@[expose] public section

/-! # `lem:minimiser-walks` on one sequence from the families of the earlier lemmata

BALABAN_CORE.tex, `lem:minimiser-walks` (l. 10384) and its proof, on one sequence of the torus, from the families as
the earlier lemmata give them: `Qh²`, `Q^*h̄²` of `lem:local-units`(ii) on `𝔔_u(c_L)` (walks of one cube with the radius
`0`); `G` of `thm:walk-structure` taken with `R_W = 2` on `𝔔_w(c_w)` (walks with the radii at most `2`); `G_π`,
`G_π − G`, `𝔰 ↦ G_πf_𝔰` of `lem:landau-walks` on `𝔔^γ_v(c_v)`; and `lem:block-inverse-walks` (BIW4) as a function of the
family of `Y = QGQ^*`. The family of `G` is read with the radii at most `R_W` (`IsWalkFamily.lift`) and at the reset
quadruples (`IsWalkFamily.reset`, terms depending on `𝐔` only); the family of `Y` is that of `lem:block-walks`(i)
(`block_walks_family`, `block_walks_expansion`), with the radii at most `2`; all the families are moved to the local
domains `𝔔_X ⊆ 𝔔_Y ⊆ 𝔔_u(c_cube) ⊆ 𝔔_u(c_L), 𝔔_w(c_w)` and `𝔔_X ⊆ 𝔔^γ_v(c_cube) ⊆ 𝔔^γ_v(c_v)` (`IsWalkFamily.mono_dom`) and
to the common rates (`IsWalkFamily.mono_rate`); then `minimiser_walks_perS2`.
* `mw_perS3`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators
  CompressedInverse ConcretePairing

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **The body of `lem:minimiser-walks` on one sequence**, with the families of its inputs (`Qh²_□`, `Q^*h̄²_□`, `G`,
`𝒫`, `𝒫 − G`, `𝔰 ↦ G_πf_𝔰`) as parameters and the families of `Y`, `(Y + 𝒵)^{-1}`, (i)–(iv) explicit. -/
def MWBody {G : GaugeGroup N} (hG : G.LieInput) (β : ℝ) {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM}
    {hR : 12 * S.L ≤ S.R} (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))) {RW : ℕ}
    (hRW2 : 2 ≤ RW) (RX : ℕ) (hRXW : RX ≤ RW) (aw ccube cE δ₀ θΓ γb CQ Cπ Clf Cinv Bw' γ : ℝ)
    (KQ : DCube hD → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] (LBond S → Mat))
    (KQs : DCube hD → Quad S N → (LBond S → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 S))
    {IG IP IPd IW : Type} (ωG : IG → RWalk hD 2) (KG : IG → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S))
    (ωP : IP → RWalk hD RW) (KP : IP → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S))
    (ωPd : IPd → RWalk hD RW) (KPd : IPd → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S))
    (ωW : IW → RWalk hD RW) (KW : IW → Quad S N → (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) →L[ℂ] Form1 N (SequenceAverages.N0 S)) : Prop :=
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
  -- the families of `Y`, of `(Y + 𝒵)^{-1}`, of `(QG_πQ^* + 𝒵)^{-1}`, and of (i), (ii), (iii)
  let ωGr := fun ι => (ωG ι).lift hRW2
  let KGr := fun (ι : IG) (Φ : Quad S N) => KG ι Φ.reset
  let ωYB := tripleWalk (walkZ hD RW) ωGr (walkZ hD RW)
  let ωY := biPW hD hRXW ωYB
  let KY := biPK hG hD hRXW γb (fun (t : TripleIdx (walkZ hD RW) ωGr (walkZ hD RW)) (Φ : Quad S N) =>
    (KQ t.1.1 Φ).comp ((KGr t.1.2.1 Φ).comp (KQs t.1.2.2 Φ))) ωYB
  let ωM := Sum.elim ωY (pbJPW ωY (trip3W (walkZ hD RW) ωPd (walkZ hD RW)))
  let KM := pbK (ωY := ωY) (ωZ := trip3W (walkZ hD RW) ωPd (walkZ hD RW)) KY
    (lbKZ (ωQ := (walkZ hD RW)) (ωP := ωPd) (ωQs := (walkZ hD RW)) KQ KPd KQs)
  let KH := fun (t : Trip3 ωP (walkZ hD RW) ωM) (Φ : Quad S N) => (KP t.1.1 Φ).comp ((KQs t.1.2.1 Φ).comp (KM t.1.2.2 Φ))
  let KH0 := fun (t : Trip3 ωGr (walkZ hD RW) ωY) (Φ : Quad S N) =>
    (KGr t.1.1 Φ).comp ((KQs t.1.2.1 Φ).comp (KY t.1.2.2 Φ))
  let ωT := trip3W ωM (walkZ hD RW) ωW
  let KT := fun (t : Trip3 ωM (walkZ hD RW) ωW) (Φ : Quad S N) => (KM t.1.1 Φ).comp ((KQ t.1.2.1 Φ).comp (KW t.1.2.2 Φ))
  -- (i)
  (∃ bH : Trip3 ωP (walkZ hD RW) ωM → ℝ,
    IsWalkFamily G (dataKind S) (fieldKind1 β) 𝔔 CH (-1) (δD / 2 ^ 5) (trip3W ωP (walkZ hD RW) ωM) bH KH ∧
    ∀ Φ, good Φ → IsWalkExpansion KH Φ (LinearMap.toContinuousLinearMap (hpiD hG D Φ))) ∧
  -- (ii)
  (∃ bH0 : Trip3 ωGr (walkZ hD RW) ωY → ℝ,
    IsWalkFamily G (dataKind S) (fieldKind1 β) 𝔔Y CH0 (-1) (θΓ / 2 ^ 5) (trip3W ωGr (walkZ hD RW) ωY) bH0 KH0 ∧
    (∀ ι (Φ Φ' : Quad S N), Φ.U = Φ'.U → KH0 ι Φ = KH0 ι Φ') ∧
    ∀ Φ, goodY Φ → ∃ Inv : E →L[ℂ] E,
      (yop S hG D Φ.U + zsum hG γb hD).comp Inv = ContinuousLinearMap.id ℂ E ∧
      Inv.comp (yop S hG D Φ.U + zsum hG γb hD) = ContinuousLinearMap.id ℂ E ∧
      IsWalkExpansion KH0 Φ ((LinearMap.toContinuousLinearMap (Gv Φ)).comp
        ((LinearMap.toContinuousLinearMap (Qsa Φ)).comp Inv))) ∧
  -- (iii) and (iv)
  (∃ bT : Trip3 ωM (walkZ hD RW) ωW → ℝ,
    IsWalkFamily G (divKind β) (dataKind S) 𝔔 CT' 0 (δD / 2 ^ 4) ωT bT KT ∧
    (∀ t Φ s (c : LBond S), cm c ∉ enl (ωT t).first.1 0 → KT t Φ s c = 0) ∧
    (∀ Φ, good Φ → IsWalkExpansion KT Φ (LinearMap.toContinuousLinearMap
      (cinv (piFun hG (LBond S)) (Qa Φ ∘ₗ gpiD hG D Φ ∘ₗ Qsa Φ) ∘ₗ Qa Φ ∘ₗ gpiD hG D Φ ∘ₗ fSource Φ.U))) ∧
    (∀ t, (ωT t).double.cubes = doubledCubes (ωT t).cubes) ∧
    (∃ bΔ : Trip3 ωM (walkZ hD RW) ωW → ℝ, IsWalkFamily G (fieldKind1 β) sourceKind1 𝔔 (CΔ' * CT' * γ) (-1) (δD / 2 ^ 6)
      (fun t => (ωT t).double) bΔ (fun t Φ => deltaTerm (ωT t) (KT t) Φ)) ∧
    (∀ t Φ, Admissible hD RW 𝔔 (ωT t).X Φ →
      deltaTerm (ωT t) (KT t) Φ = LinearMap.toContinuousLinearMap (delta2w Φ.U (KT t Φ (Φ.K, Φ.ψ, Φ.p)))) ∧
    ∀ Φ, good Φ → IsWalkExpansion (fun t Φ => deltaTerm (ωT t) (KT t) Φ) Φ
      (LinearMap.toContinuousLinearMap (delta2D hG D Φ))) ∧
  -- the transpose identity
  ∀ (Φ : Quad S N) (ν : E) (A : F1),
    dataFunctional ν (cinv (piFun hG (LBond S)) (Qa Φ ∘ₗ gpiD hG D Φ ∘ₗ Qsa Φ) (Qa Φ (gpiD hG D Φ A))) =
      2 * pairForm1 (PairConcrete.aC S) (hpiD hG D Φ ν) A

open Classical in
/-- **`lem:minimiser-walks` on one sequence from the families of the earlier lemmata** (see the module
documentation). -/
theorem mw_perS3 {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM}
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
        ((δ₀ / 16 * (S.L : ℝ) ^ S.mM)⁻¹ + Real.exp (-(8 * (δ₀ / 16) * (S.L : ℝ) ^ S.mM)))) ≤ 1 / 2) :
    MWBody hG β hD hRW2 RX hRXW aw ccube cE δ₀ θΓ γb CQ Cπ Clf Cinv (2 * Bw) γ KQ KQs ωG KG ωP KP ωPd KPd ωW KW
  := by
  delta MWBody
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
      (by positivity)) (by linarith)
  obtain ⟨bT, -, hindK, hsuppK, hfirstK, hKf, hInv⟩ := hB _ _ bY _ hCY0 hYf hradY
    (fun t Φ Φ' h => by
      show (KQ t.1.1 Φ).comp ((KG t.1.2.1 Φ.reset).comp (KQs t.1.2.2 Φ)) =
        (KQ t.1.1 Φ').comp ((KG t.1.2.1 Φ'.reset).comp (KQs t.1.2.2 Φ'))
      rw [hQU _ _ _ h, reset_U KG _ _ _ h, hQsU _ _ _ h])
    (fun Φ hΦ hWC => IsWalkExpansion.of_eq (block_walks_expansion (hD := hD) hsep hδ₀ hBr4 hBr8 hBlog hQu hGu hQsu
      Φ _ _ _ hΦ (eQ Φ (hΦ.of_sub suL)) (IsWalkExpansion.reset (eG Φ.reset (hadmG Φ hΦ) (walkConfig_mono ha1 hWC)))
      (eQs Φ (hΦ.of_sub suL))) (ContinuousLinearMap.ext fun _ => rfl))
    hBs hBp
  set J := biIdx hD hRXW (tripleWalk (walkZ hD RW) (fun ι => (ωG ι).lift hRW2) (walkZ hD RW)) with hJdef
  set ωT := biPW hD hRXW (tripleWalk (walkZ hD RW) (fun ι => (ωG ι).lift hRW2) (walkZ hD RW)) with hωTdef
  set KT := biPK hG hD hRXW γb (fun t Φ => (KQ t.1.1 Φ).comp ((KG t.1.2.1 Φ.reset).comp (KQs t.1.2.2 Φ)))
    (tripleWalk (walkZ hD RW) (fun ι => (ωG ι).lift hRW2) (walkZ hD RW)) with hKTdef
  -- `lem:minimiser-walks` on the sequence
  have hc1c := c1_nonneg (S := S) (1 / 4) (θΓ / 4)
  have hCinv0 : 0 ≤ Cinv := le_trans (mul_nonneg (by positivity) (by linarith)) hCinv
  exact minimiser_walks_perS2 hG h28 hsep hLT hM3 hRM hn hD RX hβ0 hβ1 hγ hδ₀ hδ1 hθΓ hθδ hCπ hClf hCinv0 hKC2 hCQ
    hC2 hQG hFr hcE2 hcEq hr1 hr2 hlog hLD hLΓ hL0 (fun q r Φ h => qXT_reset q r Φ h)
    (fun q r Φ h => qXT_sub_qY q r h) (fun Φ _ hWC => hQlie Φ hWC)
    (hQu.mono_dom (fun q r Φ h => sYu q r Φ (sXY q r Φ h)))
    ((hPdf.mono_dom sXv).mono_rate sk1.nonneg hδ18)
    (hQsu.mono_dom (fun q r Φ h => sYu q r Φ (sXY q r Φ h)))
    ((hKf.mono_dom sYB).mono_const hCinv) hindK hsuppK (fun κ => Or.inr (hfirstK κ))
    ((hPf.mono_dom sXv).mono_rate sk1.nonneg hδ18)
    ((hWf.mono_dom sXv).mono_rate dvk.nonneg hδ18) hWl
    (hGu.mono_dom sYu) (reset_U KG) (hQsu.mono_dom sYu) hQsU hpar hsmall
    (fun Φ hΦ _ => eQ Φ (hΦ.of_sub sXL)) (fun Φ hΦ _ => eQs Φ (hΦ.of_sub sXL))
    (fun Φ hΦ hWC hK hψ => ePd Φ (hΦ.of_sub sXv) (walkConfig_mono ha2 hWC) hK hψ)
    (fun Φ hΦ hWC hK hψ => eP Φ (hΦ.of_sub sXv) (walkConfig_mono ha2 hWC) hK hψ)
    (fun Φ hΦ hWC hK hψ => eW Φ (hΦ.of_sub sXv) (walkConfig_mono ha2 hWC) hK hψ)
    (fun Φ hΦ hWC => hInv Φ (hΦ.of_sub sYB) hWC)
    (fun Φ hΦ hWC => IsWalkExpansion.reset (eG Φ.reset (hadmG Φ (hΦ.of_sub sYu)) (walkConfig_mono ha1 hWC)))
    (fun Φ hΦ _ => eQs Φ (hΦ.of_sub sYL))

end WalkFamilies
end CoreLean

end
