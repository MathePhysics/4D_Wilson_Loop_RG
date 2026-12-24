module

public import CoreLean.US15d2

@[expose] public section

/-! # `lem:unit-second-entry`, US15e1: the inputs from `lem:minimiser-walks` on one walk sequence

BALABAN_CORE.tex, proof of `lem:unit-second-entry`, on one walk sequence `T`: from the inputs of `lem:minimiser-walks`
as `mw_perS3` gathers them, the family of `Δ^{(2)}` on sources (`delta_src_fam`), `G₁` of the Dirichlet problem at the
quadruples of `thm:walks` (`g1_eq_perS`), the families of `Q`, `Q^*`, `G` on `𝔔_u(c_cube)` at the rate `δ₀/4` with
their expansions, and the family of `(Y + Σ𝒵)^{-1}` of `lem:block-inverse-walks` with its supports and first radii.
* `use_mw_X`. -/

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

open Classical in
open Classical in
/-- **The families of `lem:minimiser-walks`(iv), of `G` and of `Y⁻¹` on a walk sequence**, with their walks and terms
explicit: the family of `Δ^{(2)}` on sources (the doubled walks of `𝒯`), the factors `Qh²`, `Q^*h̄²`, the family of
`G` with the radii lifted to `R_W` at the reset quadruples, and the family of `(Y + 𝒵)^{-1}` (`use_mw_X`). -/
def USEX {G : GaugeGroup N} (hG : G.LieInput) {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R}
    (hD : GridDirichlet T hM hR (Set.univ : Set (Tor (ellT (T).L (T).mT)))) {RW RX : ℕ} (hRW2 : 2 ≤ RW)
    (hRXW : RX ≤ RW) (β ccube cE γ γb δ₀ θΓ aw Clf Bw Cinv Cπ KC2 : ℝ) (bQ bQs : DCube hD → ℝ)
    (KQ : DCube hD → Quad T N → Form1 N (SequenceAverages.N0 T) →L[ℂ] (LBond T → Mat))
    (KQs : DCube hD → Quad T N → (LBond T → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 T))
    {IG IPd IW : Type} (ωG : IG → RWalk hD 2) (KG : IG → Quad T N → Form1 N (SequenceAverages.N0 T) →L[ℂ] Form1 N (SequenceAverages.N0 T))
    (ωPd : IPd → RWalk hD RW) (KPd : IPd → Quad T N → Form1 N (SequenceAverages.N0 T) →L[ℂ] Form1 N (SequenceAverages.N0 T))
    (ωW : IW → RWalk hD RW) (KW : IW → Quad T N → (Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) × Form1 N (SequenceAverages.N0 T)) →L[ℂ] Form1 N (SequenceAverages.N0 T)) : Prop :=
    let δD := min (θΓ / 8) (δ₀ / 2 ^ 18 / 4)
    let N2 := countN2 (T).L RW
    let CXinv₀ := Cinv * (1 + ((T).toContSeq).c1 (1 / 4) (δD / 4))
    let CT₀ := ((T).toContSeq).c1 (1 / 4) (δD / 2 ^ 3) * ((T).toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 18) * ((T).L : ℝ) ^ 3 * N2 ^ 2 * CXinv₀ * Clf * Cπ
    let CΔs := 48 * N * KC2 * cse T * ((T).L : ℝ) ^ 6 * ((T).toContSeq).c1 (1 / 4) (δD / 2 ^ 4) *
      Real.exp ((2 * (2 + 16 * ((T).L : ℝ)) + (4 + 16 * ((T).L : ℝ))) / 4)
    -- the families of `G` (lifted, at the reset quadruples), of `Y⁻¹`, `(QG_πQ^* + 𝒵)^{-1}`, `𝒯`, and `Δ^{(2)}`
    let ωGr := fun ι => (ωG ι).lift hRW2
    let KGr := fun (ι : IG) (Φ : Quad T N) => KG ι Φ.reset
    let ωYB := tripleWalk (walkZ hD RW) ωGr (walkZ hD RW)
    let ωY := biPW hD hRXW ωYB
    let KY := biPK hG hD hRXW γb (fun (t : TripleIdx (walkZ hD RW) ωGr (walkZ hD RW)) (Φ : Quad T N) =>
      (KQ t.1.1 Φ).comp ((KGr t.1.2.1 Φ).comp (KQs t.1.2.2 Φ))) ωYB
    let ωM := Sum.elim ωY (pbJPW ωY (trip3W (walkZ hD RW) ωPd (walkZ hD RW)))
    let KM := pbK (ωY := ωY) (ωZ := trip3W (walkZ hD RW) ωPd (walkZ hD RW)) KY
      (lbKZ (ωQ := (walkZ hD RW)) (ωP := ωPd) (ωQs := (walkZ hD RW)) KQ KPd KQs)
    let ωTm := trip3W ωM (walkZ hD RW) ωW
    let KTm := fun (t : Trip3 ωM (walkZ hD RW) ωW) (Φ : Quad T N) => (KM t.1.1 Φ).comp ((KQ t.1.2.1 Φ).comp (KW t.1.2.2 Φ))
    FamE hD RW G (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) sourceKind1 sourceKind1 (CΔs * CT₀ * γ) (-2) (δD / 2 ^ 4 / 4) (fun Φ : Quad T N => Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ Φ ∧ WalkConfig G T Set.univ aw Φ.U ∧ (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ ∀ x, Φ.ψ x ∈ G.lieC) (fun t => (ωTm t).double)
      (fun t Φ => deltaTerm (ωTm t) (KTm t) Φ)
      (fun Φ => LinearMap.toContinuousLinearMap (delta2D hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) Φ)) ∧
    (∀ Φ, (fun Φ : Quad T N => Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ Φ ∧ WalkConfig G T Set.univ aw Φ.U ∧ (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ ∀ x, Φ.ψ x ∈ G.lieC) Φ → dirichletG1 hG Set.univ Φ.U Φ.J = g1D hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) Φ) ∧
    (∀ Φ : Quad T N, Admissible hD RW (Qu (hM := hM) (hR := hR) (N := N) G ccube) Set.univ Φ →
      IsWalkExpansion KQ Φ (LinearMap.toContinuousLinearMap (Qseq T (fun _ => True) (fun W => LogM (W : Mat)) Φ.U))) ∧
    IsWalkFamily G (fieldKind1 β) (dataKind T) (Qu (hM := hM) (hR := hR) (N := N) G ccube) Clf 1 (δ₀ / 4)
      (walkZ hD RW) bQ KQ ∧
    (∀ Φ : Quad T N, Admissible hD RW (Qu (hM := hM) (hR := hR) (N := N) G ccube) Set.univ Φ →
      IsWalkExpansion KQs Φ (LinearMap.toContinuousLinearMap
        (QseqStar T (fun _ => True) (fun W => LogM (W : Mat)) Φ.U))) ∧
    IsWalkFamily G (dataKind T) sourceKind1 (Qu (hM := hM) (hR := hR) (N := N) G ccube) Clf 0 (δ₀ / 4)
      (walkZ hD RW) bQs KQs ∧
    (∃ bGu : IG → ℝ,
      IsWalkFamily G sourceKind1 (fieldKind1 β) (Qu (hM := hM) (hR := hR) (N := N) G ccube) (2 * Bw) 1 (δ₀ / 4)
        ωGr bGu KGr ∧
      ∀ Φ : Quad T N, Admissible hD RW (Qu (hM := hM) (hR := hR) (N := N) G ccube) Set.univ Φ →
        WalkConfig G T Set.univ aw Φ.U → IsWalkExpansion KGr Φ (LinearMap.toContinuousLinearMap (gvD hG Φ))) ∧
    ∃ bY : biIdx hD hRXW ωYB → ℝ,
      (∀ j (Φ Φ' : Quad T N), Φ.U = Φ'.U → KY j Φ = KY j Φ') ∧
      (∀ j Φ (f : LBond T → Mat) (c : LBond T), cm c ∉ enl (ωY j).first.1 0 → KY j Φ f c = 0) ∧
      (∀ j, (ωY j).first.2 = RX) ∧
      IsWalkFamily G (dataKind T) (dataKind T) (QY (hM := hM) (hR := hR) (N := N) G ccube cE RX) Cinv (-2) (θΓ / 8)
        ωY bY KY ∧
      ∀ Φ, Admissible hD RW (QY (hM := hM) (hR := hR) (N := N) G ccube cE RX) Set.univ Φ →
        WalkConfig G T Set.univ aw Φ.U → ∃ Inv : (LBond T → Mat) →L[ℂ] (LBond T → Mat),
          (yop T hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) Φ.U + zsum hG γb hD).comp Inv = ContinuousLinearMap.id ℂ _ ∧
          Inv.comp (yop T hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) Φ.U + zsum hG γb hD) = ContinuousLinearMap.id ℂ _ ∧ IsWalkExpansion KY Φ Inv

/-- **The inputs from `lem:minimiser-walks`** on one walk sequence. -/
theorem use_mw_X {G : GaugeGroup N} (hG : G.LieInput) {hM : 12 ≤ (T).L ^ (T).mM}
    {hR : 12 * (T).L ≤ (T).R} {RW : ℕ} (hRW2 : 2 ≤ RW) (h28 : 28 ≤ (T).L) (hsep : 27 * ((20 + 2 * RW) * (T).L) ≤ (T).R)
    (hLT : 10 < (T).L ^ (T).mT) (hM3 : 3 ≤ (T).mM) (hRM : 64 * ((T).L : ℝ) ≤ (((T).R * (T).L ^ (T).mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS (T) + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS (T)) (T).mT (T).k l)
    (hD : GridDirichlet (T) hM hR (Set.univ : Set (Tor (ellT (T).L (T).mT)))) (RX : ℕ) (hRXW : RX ≤ RW)
    {β ccube cE cEB γ γb δ₀ θΓ aw aw₁ aw₂ Cπ Clf Bw Kπ Cinv CQ KC2 cC2 cq cw₁ cv cL Cent δsf δL δ₁ : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hγ : 0 ≤ γ) (hδ₀ : 0 < δ₀) (hδ1 : δ₀ ≤ 1) (hθΓ : 0 < θΓ) (hθδ : θΓ ≤ 2 * δ₀)
    (hCπ : 0 ≤ Cπ) (hClf : 0 ≤ Clf) (hBw : 0 ≤ Bw) (hKπ : 0 ≤ Kπ) (hCent : 0 < Cent)
    (hCinv : 8 * Cent * (1 + ((T).toContSeq).c1 (1 / 4) (θΓ / 4)) ≤ Cinv)
    (hKC2 : 0 ≤ KC2) (hCQ : KC2 * cse (T) ≤ CQ)
    (hC2 : C2Small G (T) cC2 KC2) (hQG : QGood1Small G (T) cq) (hFr : FrameProviderD G hD ccube)
    (hcEB : cE ≤ cEB) (hcE2 : cE ≤ cC2) (hcEq : cE ≤ cq)
    (hc1 : ccube ≤ cw₁) (hc2 : ccube ≤ cv) (hc3 : ccube ≤ cL) (ha1 : aw ≤ aw₁) (ha2 : aw ≤ aw₂)
    (hδL : δ₀ ≤ δL) (hδQ : δ₀ ≤ δ₁) (hδG : δ₀ / 4 ≤ δsf / 2 ^ 17)
    (hr1 : ((T).toContSeq).r1 (1 / 4) (δ₀ / 2 ^ 18) ≤ (((T).R * (T).L ^ (T).mM : ℕ) : ℝ))
    (hr2 : ((T).toContSeq).r1 (1 / 4) (δ₀ / 2 ^ 18 / 2) ≤ (((T).R * (T).L ^ (T).mM : ℕ) : ℝ))
    (hlog : 4 * Real.log (T).L ≤ δ₀ / 2 ^ 18 / 2 * (((T).R * (T).L ^ (T).mM : ℕ) : ℝ))
    (hLD : LargeFor (S := T) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4))) (hLΓ : LargeFor (S := T) θΓ)
    (hL0 : LargeFor (S := T) δ₀)
    (hBr4 : ((T).toContSeq).r1 (1 / 4) (δ₀ / 4) ≤ (((T).R * (T).L ^ (T).mM : ℕ) : ℝ))
    (hBr8 : ((T).toContSeq).r1 (1 / 4) (δ₀ / 8) ≤ (((T).R * (T).L ^ (T).mM : ℕ) : ℝ))
    (hBlog : 4 * Real.log (T).L ≤ δ₀ / 8 * (((T).R * (T).L ^ (T).mM : ℕ) : ℝ))
    (hpar : ∀ k : ℕ, k ≤ 3 →
      ((T).toContSeq).r1 (1 / 4) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 2 ^ k) ≤ (((T).R * (T).L ^ (T).mM : ℕ) : ℝ) ∧
      ((T).toContSeq).r1 (1 / 2) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 2 ^ k) ≤ (((T).R * (T).L ^ (T).mM : ℕ) : ℝ) ∧
      8 * Real.log (T).L ≤ min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 2 ^ k * (((T).R * (T).L ^ (T).mM : ℕ) : ℝ))
    (hsmall : ((T).toContSeq).c1 (1 / 2) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 4) * countN2 (T).L RW *
      (((T).toContSeq).c1 (1 / 4) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4)) * ((T).L : ℝ) ^ 2 * countN2 (T).L RW * Cinv *
        (((T).toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 18 / 2) * ((T).toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 18) * (T).L *
          countN2 (T).L RW ^ 2 * Clf ^ 2 * (Kπ * γ))) ≤ 1 / 2)
    (hQlie : ∀ Φ : Quad (T) N, WalkConfig G (T) Set.univ aw Φ.U → ∀ (x : Form1 N (SequenceAverages.N0 (T))) (c : LBond (T)),
      Qseq (T) (fun _ => True) (fun W => LogM (W : Mat)) Φ.U (piF1 hG ((T).ef ⁻¹' (Set.univ : Set (Tor (ellT (T).L (T).mT)))) x) c
        ∈ G.lieC)
    -- `lem:local-units`(ii): `Qh²` and `Q^*h̄²`
    {bQ bQs : DCube hD → ℝ}
    {KQ : DCube hD → Quad (T) N → Form1 N (SequenceAverages.N0 (T)) →L[ℂ] (LBond (T) → Mat)}
    {KQs : DCube hD → Quad (T) N → (LBond (T) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (T))}
    (hQf : IsWalkFamily G (fieldKind1 β) (dataKind (T)) (Qu (hM := hM) (hR := hR) (N := N) G cL) Clf 1 (δ₁ / 4)
      (walkZ hD RW) bQ KQ)
    (hQU : ∀ q (Φ Φ' : Quad (T) N), Φ.U = Φ'.U → KQ q Φ = KQ q Φ')
    (eQ : ∀ Φ : Quad (T) N, Admissible hD RW (Qu (hM := hM) (hR := hR) (N := N) G cL) Set.univ Φ →
      IsWalkExpansion KQ Φ (LinearMap.toContinuousLinearMap (Qseq (T) (fun _ => True) (fun W => LogM (W : Mat)) Φ.U)))
    (hQsf : IsWalkFamily G (dataKind (T)) sourceKind1 (Qu (hM := hM) (hR := hR) (N := N) G cL) Clf 0 (δ₁ / 4)
      (walkZ hD RW) bQs KQs)
    (hQsU : ∀ q (Φ Φ' : Quad (T) N), Φ.U = Φ'.U → KQs q Φ = KQs q Φ')
    (eQs : ∀ Φ : Quad (T) N, Admissible hD RW (Qu (hM := hM) (hR := hR) (N := N) G cL) Set.univ Φ →
      IsWalkExpansion KQs Φ (LinearMap.toContinuousLinearMap
        (QseqStar (T) (fun _ => True) (fun W => LogM (W : Mat)) Φ.U)))
    -- `thm:walk-structure` at `R_W = 2`: `G`
    {IG : Type} {ωG : IG → RWalk hD 2} {bG : IG → ℝ}
    {KG : IG → Quad (T) N → Form1 N (SequenceAverages.N0 (T)) →L[ℂ] Form1 N (SequenceAverages.N0 (T))}
    (hGf : IsWalkFamily G sourceKind1 (fieldKind1 β) (Qw (hM := hM) (hR := hR) (N := N) G cw₁) (2 * Bw) 1
      (δsf / 2 ^ 17) ωG bG KG)
    (eG : ∀ Φ : Quad (T) N, Admissible hD 2 (Qw (hM := hM) (hR := hR) (N := N) G cw₁) Set.univ Φ →
      WalkConfig G (T) Set.univ aw₁ Φ.U →
      IsWalkExpansion KG Φ (LinearMap.toContinuousLinearMap (SFBounds.GsD (T) hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) Φ.U 1 ((T).ef ⁻¹' (Set.univ : Set (Tor (ellT (T).L (T).mT))))
        (PairConcrete.aC_ne (T)))))
    -- `lem:landau-walks`(ii): `G_π`, `G_π − G`, `𝔰 ↦ G_πf_𝔰`
    {IP IPd IW : Type} {ωP : IP → RWalk hD RW} {bP : IP → ℝ}
    {KP : IP → Quad (T) N → Form1 N (SequenceAverages.N0 (T)) →L[ℂ] Form1 N (SequenceAverages.N0 (T))}
    {ωPd : IPd → RWalk hD RW} {bPd : IPd → ℝ}
    {KPd : IPd → Quad (T) N → Form1 N (SequenceAverages.N0 (T)) →L[ℂ] Form1 N (SequenceAverages.N0 (T))}
    {ωW : IW → RWalk hD RW} {bW : IW → ℝ}
    {KW : IW → Quad (T) N → (Form2 N (SequenceAverages.N0 (T)) × Form0 N (SequenceAverages.N0 (T)) ×
      Form1 N (SequenceAverages.N0 (T))) →L[ℂ] Form1 N (SequenceAverages.N0 (T))}
    (hPf : IsWalkFamily G sourceKind1 (fieldKind1 β) (QvT (hM := hM) (hR := hR) (N := N) G cv γ β) Cπ 1
      (δL / 2 ^ 18) ωP bP KP)
    (hPdf : IsWalkFamily G sourceKind1 (fieldKind1 β) (QvT (hM := hM) (hR := hR) (N := N) G cv γ β) (Kπ * γ) 1
      (δL / 2 ^ 18) ωPd bPd KPd)
    (hWl : ∀ i, (ωW i).last.2 = 0)
    (hWf : IsWalkFamily G (divKind β) (fieldKind1 β) (QvT (hM := hM) (hR := hR) (N := N) G cv γ β) Cπ 1
      (δL / 2 ^ 18) ωW bW KW)
    (eP : ∀ Φ : Quad (T) N, Admissible hD RW (QvT (hM := hM) (hR := hR) (N := N) G cv γ β) Set.univ Φ →
      WalkConfig G (T) Set.univ aw₂ Φ.U → (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) → (∀ x, Φ.ψ x ∈ G.lieC) →
      IsWalkExpansion KP Φ (LinearMap.toContinuousLinearMap
        (gpiD hG ((T).ef ⁻¹' (Set.univ : Set (Tor (ellT (T).L (T).mT)))) Φ)))
    (ePd : ∀ Φ : Quad (T) N, Admissible hD RW (QvT (hM := hM) (hR := hR) (N := N) G cv γ β) Set.univ Φ →
      WalkConfig G (T) Set.univ aw₂ Φ.U → (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) → (∀ x, Φ.ψ x ∈ G.lieC) →
      IsWalkExpansion KPd Φ (LinearMap.toContinuousLinearMap
        (gpiD hG ((T).ef ⁻¹' (Set.univ : Set (Tor (ellT (T).L (T).mT)))) Φ -
          SFBounds.GsD (T) hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1
            ((T).ef ⁻¹' (Set.univ : Set (Tor (ellT (T).L (T).mT)))) (PairConcrete.aC_ne (T)))))
    (eW : ∀ Φ : Quad (T) N, Admissible hD RW (QvT (hM := hM) (hR := hR) (N := N) G cv γ β) Set.univ Φ →
      WalkConfig G (T) Set.univ aw₂ Φ.U → (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) → (∀ x, Φ.ψ x ∈ G.lieC) →
      IsWalkExpansion KW Φ (LinearMap.toContinuousLinearMap
        (gpiD hG ((T).ef ⁻¹' (Set.univ : Set (Tor (ellT (T).L (T).mT)))) Φ ∘ₗ fSource Φ.U)))
    -- `lem:block-inverse-walks` (BIW4) as a function of the family of `Y`
    (hB : ∀ (CY : ℝ) {I : Type} (ωY : I → RWalk hD RW) (bY : I → ℝ)
      (KY : I → Quad (T) N → (LBond (T) → Mat) →L[ℂ] (LBond (T) → Mat)), 0 ≤ CY →
      IsWalkFamily G (dataKind (T)) (dataKind (T)) (Qu (hM := hM) (hR := hR) (N := N) G ccube) CY 2 (δ₀ / 16) ωY bY KY →
      (∀ ι, ∀ c ∈ (ωY ι).cubes, c.2 ≤ 2) → (∀ ι (Φ Φ' : Quad (T) N), Φ.U = Φ'.U → KY ι Φ = KY ι Φ') →
      (∀ Φ : Quad (T) N, Admissible hD RW (Qu (hM := hM) (hR := hR) (N := N) G ccube) Set.univ Φ →
        WalkConfig G (T) Set.univ aw Φ.U →
        IsWalkExpansion KY Φ (yop (T) hG ((T).ef ⁻¹' (Set.univ : Set (Tor (ellT (T).L (T).mT)))) Φ.U)) →
      4 * ((T).toContSeq).c1 (1 / 2) (δ₀ / 16 / 2) * (Real.sqrt N * (((T).L : ℝ) ^ 7 * (countND RW * CY *
        Real.exp (-(8 * (δ₀ / 16) * ((T).L : ℝ) ^ (T).mM))))) ≤ γb / 8 →
      ((T).toContSeq).c1 (1 / 2) (θΓ / 4) * countN2 (T).L RW *
        (8 * ((T).toContSeq).c1 (1 / 4) θΓ * ((T).L : ℝ) ^ (2 : ℤ).natAbs * countN2 (T).L RW * (8 * Cent) *
          (CY + (1 + Real.sqrt N) * γb * ((T).L : ℝ) ^ 2) * (Cpu (T).L * ((T).L : ℝ) ^ 2) * (T).L *
          ((δ₀ / 16 * ((T).L : ℝ) ^ (T).mM)⁻¹ + Real.exp (-(8 * (δ₀ / 16) * ((T).L : ℝ) ^ (T).mM)))) ≤ 1 / 2 →
      ∃ b : biIdx hD hRXW ωY → ℝ,
        (∀ j, ∀ c ∈ ((biPW hD hRXW ωY) j).cubes, c.2 ≤ 2 ∨ c.2 = RX) ∧ (∀ j (Φ Φ' : Quad (T) N), Φ.U = Φ'.U → (biPK hG hD hRXW γb KY ωY) j Φ = (biPK hG hD hRXW γb KY ωY) j Φ') ∧
        (∀ j Φ (f : LBond (T) → Mat) (c : LBond (T)), cm c ∉ enl ((biPW hD hRXW ωY) j).first.1 0 → (biPK hG hD hRXW γb KY ωY) j Φ f c = 0) ∧
        (∀ j, ((biPW hD hRXW ωY) j).first.2 = RX) ∧
        IsWalkFamily G (dataKind (T)) (dataKind (T)) (QY (hM := hM) (hR := hR) (N := N) G ccube cEB RX)
          (8 * Cent * (1 + ((T).toContSeq).c1 (1 / 4) (θΓ / 4))) (-2) (θΓ / 8) (biPW hD hRXW ωY) b (biPK hG hD hRXW γb KY ωY) ∧
        ∀ Φ, Admissible hD RW (QY (hM := hM) (hR := hR) (N := N) G ccube cEB RX) Set.univ Φ →
          WalkConfig G (T) Set.univ aw Φ.U → ∃ Inv : (LBond (T) → Mat) →L[ℂ] (LBond (T) → Mat),
            (yop (T) hG ((T).ef ⁻¹' (Set.univ : Set (Tor (ellT (T).L (T).mT)))) Φ.U + zsum hG γb hD).comp Inv =
              ContinuousLinearMap.id ℂ _ ∧
            Inv.comp (yop (T) hG ((T).ef ⁻¹' (Set.univ : Set (Tor (ellT (T).L (T).mT)))) Φ.U + zsum hG γb hD) =
              ContinuousLinearMap.id ℂ _ ∧ IsWalkExpansion (biPK hG hD hRXW γb KY ωY) Φ Inv)
    -- the conditions of BIW4 for the constant of the family of `Y`
    (hBs : 4 * ((T).toContSeq).c1 (1 / 2) (δ₀ / 16 / 2) * (Real.sqrt N * (((T).L : ℝ) ^ 7 * (countND RW *
      (((T).toContSeq).c1 (1 / 4) (δ₀ / 8) * ((T).toContSeq).c1 (1 / 4) (δ₀ / 4) * (T).L * countN2 (T).L RW ^ 2 *
        Clf ^ 2 * (2 * Bw)) * Real.exp (-(8 * (δ₀ / 16) * ((T).L : ℝ) ^ (T).mM))))) ≤ γb / 8)
    (hBp : ((T).toContSeq).c1 (1 / 2) (θΓ / 4) * countN2 (T).L RW *
      (8 * ((T).toContSeq).c1 (1 / 4) θΓ * ((T).L : ℝ) ^ (2 : ℤ).natAbs * countN2 (T).L RW * (8 * Cent) *
        ((((T).toContSeq).c1 (1 / 4) (δ₀ / 8) * ((T).toContSeq).c1 (1 / 4) (δ₀ / 4) * (T).L * countN2 (T).L RW ^ 2 *
          Clf ^ 2 * (2 * Bw)) + (1 + Real.sqrt N) * γb * ((T).L : ℝ) ^ 2) * (Cpu (T).L * ((T).L : ℝ) ^ 2) * (T).L *
        ((δ₀ / 16 * ((T).L : ℝ) ^ (T).mM)⁻¹ + Real.exp (-(8 * (δ₀ / 16) * ((T).L : ℝ) ^ (T).mM)))) ≤ 1 / 2) :
    USEX mw hmw hC hG hD hRW2 hRXW β ccube cE γ γb δ₀ θΓ aw Clf Bw Cinv Cπ KC2 bQ bQs KQ KQs ωG KG ωPd KPd ωW KW
 := by
  delta USEX
  intro δD N2 CXinv₀ CT₀ CΔs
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
  have fk1 := fieldKind1_isBlockNorm (N := N) (S := T) β
  have sk1 := sourceKind1_isBlockNorm (N := N) (S := T)
  have dk := dataKind_isBlockNorm (N := N) (T) (L_le_RM hR)
  have dvk := divKind_isBlockNorm (N := N) (S := T) β
  have h0 : (0 : Mat) ∈ G.lieC := (GaugeGroup.mem_lieCSubmodule hG).1 (zero_mem _)
  have hδ4 : δ₀ / 4 ≤ δ₁ / 4 := div_le_div_of_nonneg_right hδQ (by norm_num)
  have hδ18 : δ₀ / 2 ^ 18 ≤ δL / 2 ^ 18 := div_le_div_of_nonneg_right hδL (by positivity)
  -- the factors of `Y` on `𝔔_u(c_cube)` at the rate `δ₀/4`; `G` with the radii at most `R_W`, at the reset quadruples
  have hQu := (hQf.mono_dom suL).mono_rate fk1.nonneg hδ4
  have hQsu := (hQsf.mono_dom suL).mono_rate dk.nonneg hδ4
  have hGu := (((hGf.reset (Qw_reset G cw₁) h0).lift hRW2).mono_dom suw).mono_rate sk1.nonneg hδG
  -- the reset quadruples of `𝔔_u(c_cube)` are admissible for `𝔔_w(c_w)` with the radii at most `2`
  have hadmG : ∀ Φ : Quad (T) N, Admissible hD RW (Qu (hM := hM) (hR := hR) (N := N) G ccube) Set.univ Φ →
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
  have hc1a := c1_nonneg (S := T) (1 / 4) (δ₀ / 8)
  have hc1b := c1_nonneg (S := T) (1 / 4) (δ₀ / 4)
  have hN2 : 0 ≤ countN2 (T).L RW := by unfold countN2; positivity
  have hCY0 : 0 ≤ ((T).toContSeq).c1 (1 / 4) (δ₀ / 8) * ((T).toContSeq).c1 (1 / 4) (δ₀ / 4) * (T).L *
      countN2 (T).L RW ^ 2 * Clf ^ 2 * (2 * Bw) :=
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
  let J := biIdx hD hRXW (tripleWalk (walkZ hD RW) (fun ι => (ωG ι).lift hRW2) (walkZ hD RW))
  let ωT := biPW hD hRXW (tripleWalk (walkZ hD RW) (fun ι => (ωG ι).lift hRW2) (walkZ hD RW))
  let KT := biPK hG hD hRXW γb (fun t Φ => (KQ t.1.1 Φ).comp ((KG t.1.2.1 Φ.reset).comp (KQs t.1.2.2 Φ)))
    (tripleWalk (walkZ hD RW) (fun ι => (ωG ι).lift hRW2) (walkZ hD RW))
  -- `lem:minimiser-walks` on the sequence
  have hc1c := c1_nonneg (S := T) (1 / 4) (θΓ / 4)
  have hCinv0 : 0 ≤ Cinv := le_trans (mul_nonneg (by positivity) (by linarith)) hCinv
  have hD2 := delta_src_fam hG h28 hsep hLT hM3 hRM hn hD RX hβ0 hβ1 hγ hδ₀ hδ1 hθΓ hθδ hCπ hClf hCinv0 hKC2 hCQ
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
  have hd : ∀ Φ, (fun Φ : Quad T N => Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ Φ ∧ WalkConfig G T Set.univ aw Φ.U ∧ (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ ∀ x, Φ.ψ x ∈ G.lieC) Φ → dirichletG1 hG Set.univ Φ.U Φ.J = g1D hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) Φ := g1_eq_perS hG h28 hsep hLT hM3 hRM hn hD RX hβ0 hβ1 hγ hδ₀ hδ1 hθΓ hθδ hCπ hClf hCinv0 hKC2 hCQ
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
  intro ωGr₀ KGr₀ ωYB₀ ωY₀ KY₀ ωM₀ KM₀ ωTm₀ KTm₀
  exact ⟨hD2, hd, fun Φ hΦ => eQ Φ (hΦ.of_sub suL), hQu, fun Φ hΦ => eQs Φ (hΦ.of_sub suL), hQsu,
    ⟨_, hGu, fun Φ hΦ hWC => IsWalkExpansion.reset (eG Φ.reset (hadmG Φ hΦ) (walkConfig_mono ha1 hWC))⟩,
    bT, hindK, hsuppK, hfirstK, (hKf.mono_dom sYB).mono_const hCinv,
    fun Φ hΦ hWC => hInv Φ (hΦ.of_sub sYB) hWC⟩

end WalkFamilies
end CoreLean

end
