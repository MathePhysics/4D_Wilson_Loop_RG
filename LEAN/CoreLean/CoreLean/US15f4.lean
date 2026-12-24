module

public import CoreLean.US15f3

@[expose] public section

/-! # `lem:unit-second-entry`, US15f4: the statement on one walk sequence from the earlier lemmata

BALABAN_CORE.tex, `lem:unit-second-entry`, on one walk sequence `T`: the inputs of `lem:minimiser-walks` (as `mw_perS3`
takes them) at the thresholds `c⁰_cube`, `c⁰_E`, `a⁰_w` (`use_mw_X`, moved to `c_cube`, `c_E`, `a_w` by `hX_mono`), the
families of `GΔ'_π` (`lem:landau-walks`(i)), `D_𝐔h²_□` (`lem:local-units`(ii)), `λ` (`lem:vertex-walks`(i)), the
transposed scalar walks (`lem:scalar-walk-expansion`(ii)), `P` (`lem:projection-walks`), `𝒞_□` and `𝔰 ↦ Gf_𝔰`
(`lem:divergence-walks`) on their local domains, moved to `𝔔_X` and the rates `δ_u`, `2δ_u`, `32δ_u`, `lem:vector-unit`,
the configurations of `thm:walks`, the unit-map inputs and the one-cube families of `𝒞^T_□`, `𝒞^U_□`, give the body of the
statement under `γ ≤ 1`, `γY ≤ ½`, `C_I ≥ X_O + X_O' + 2B_w + B_F + Ĉ` (`use_perS_T`, `usenum_of`).
* `use_seq`. -/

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

open SmallFieldDecay

open Classical in
/-- **`lem:unit-second-entry` on one walk sequence** from the earlier lemmata. -/
theorem use_seq {G : GaugeGroup N} (hG : G.LieInput) {hM : 12 ≤ (T).L ^ (T).mM}
    {hR : 12 * (T).L ≤ (T).R} {RW : ℕ} (hRW2 : 2 ≤ RW) (h28 : 28 ≤ (T).L) (hsep : 27 * ((20 + 2 * RW) * (T).L) ≤ (T).R)
    (hLT : 10 < (T).L ^ (T).mT) (hM3 : 3 ≤ (T).mM) (hRM : 64 * ((T).L : ℝ) ≤ (((T).R * (T).L ^ (T).mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS (T) + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS (T)) (T).mT (T).k l)
    (hD : GridDirichlet (T) hM hR (Set.univ : Set (Tor (ellT (T).L (T).mT)))) (RX : ℕ) (hRXW : RX ≤ RW)
    {β cc₀ cE₀ cEB γ γb δ₀ θΓ aw₀ aw₁ aw₂ Cπ Clf Bw Kπ Cinv CQ KC2 cC2 cq cw₁ cv cL Cent δsf δL δ₁ : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hγ : 0 ≤ γ) (hδ₀ : 0 < δ₀) (hδ1 : δ₀ ≤ 1) (hθΓ : 0 < θΓ) (hθδ : θΓ ≤ 2 * δ₀)
    (hCπ : 0 ≤ Cπ) (hClf : 0 ≤ Clf) (hBw : 0 ≤ Bw) (hKπ : 0 ≤ Kπ) (hCent : 0 < Cent)
    (hCinv : 8 * Cent * (1 + ((T).toContSeq).c1 (1 / 4) (θΓ / 4)) ≤ Cinv)
    (hKC2 : 0 ≤ KC2) (hCQ : KC2 * cse (T) ≤ CQ)
    (hC2 : C2Small G (T) cC2 KC2) (hQG : QGood1Small G (T) cq) (hFr : FrameProviderD G hD cc₀)
    (hcEB : cE₀ ≤ cEB) (hcE2 : cE₀ ≤ cC2) (hcEq : cE₀ ≤ cq)
    (hc1 : cc₀ ≤ cw₁) (hc2 : cc₀ ≤ cv) (hc3 : cc₀ ≤ cL) (ha1 : aw₀ ≤ aw₁) (ha2 : aw₀ ≤ aw₂)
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
    (hQlie : ∀ Φ : Quad (T) N, WalkConfig G (T) Set.univ aw₀ Φ.U → ∀ (x : Form1 N (SequenceAverages.N0 (T))) (c : LBond (T)),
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
      IsWalkFamily G (dataKind (T)) (dataKind (T)) (Qu (hM := hM) (hR := hR) (N := N) G cc₀) CY 2 (δ₀ / 16) ωY bY KY →
      (∀ ι, ∀ c ∈ (ωY ι).cubes, c.2 ≤ 2) → (∀ ι (Φ Φ' : Quad (T) N), Φ.U = Φ'.U → KY ι Φ = KY ι Φ') →
      (∀ Φ : Quad (T) N, Admissible hD RW (Qu (hM := hM) (hR := hR) (N := N) G cc₀) Set.univ Φ →
        WalkConfig G (T) Set.univ aw₀ Φ.U →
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
        IsWalkFamily G (dataKind (T)) (dataKind (T)) (QY (hM := hM) (hR := hR) (N := N) G cc₀ cEB RX)
          (8 * Cent * (1 + ((T).toContSeq).c1 (1 / 4) (θΓ / 4))) (-2) (θΓ / 8) (biPW hD hRXW ωY) b (biPK hG hD hRXW γb KY ωY) ∧
        ∀ Φ, Admissible hD RW (QY (hM := hM) (hR := hR) (N := N) G cc₀ cEB RX) Set.univ Φ →
          WalkConfig G (T) Set.univ aw₀ Φ.U → ∃ Inv : (LBond (T) → Mat) →L[ℂ] (LBond (T) → Mat),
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
        ((δ₀ / 16 * ((T).L : ℝ) ^ (T).mM)⁻¹ + Real.exp (-(8 * (δ₀ / 16) * ((T).L : ℝ) ^ (T).mM)))) ≤ 1 / 2)
    -- the constants of the statement and the old sequence
    {ccube cE cGam cGam' aw : ℝ} (hc : ccube ≤ cc₀) (hcE : cE ≤ cE₀) (haw : aw ≤ aw₀) (hγ1 : γ ≤ 1)
    (hnk : n < S.k) (hR2 : 2 * S.L ≤ (T).R) (hRMw : 2 * (S.L : ℝ) ≤ (((T).R * S.L ^ mw : ℕ) : ℝ))
    (hML : S.L ^ 3 ≤ S.L ^ mw) (hRL : 16 * (T).L ≤ (T).R) (hRMT : 2 * ((T).L : ℝ) ≤ (((T).R * (T).L ^ (T).mM : ℕ) : ℝ))
    (hRW0 : RW ≠ 0) (hRWX : RW ≠ RX)
    {δu : ℝ} (hδu : 0 < δu) (hLu : LargeFor (S := T) (32 * δu))
    (hδuD : δu ≤ min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 2 ^ 4 / 4) (hδuG : 2 * δu ≤ δ₀ / 4)
    -- `lem:vector-unit` and the configurations of `thm:walks`
    {awU awg : ℝ} (hawU : aw ≤ awU) (hawg : aw ≤ awg)
    (hKu : ∀ Φ : Quad T N, WalkConfig G T Set.univ awU Φ.U →
      IsUnit (ckern (piF1 hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))))) (DeltaAD T hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) (aC_ne T))))
    (hcfg : ∀ Φ : Quad T N, WalkConfig G T Set.univ awg Φ.U → (∀ μ x, Φ.U μ x ∈ G.complexified) ∧
      (∀ y ∈ detB (T).toDomSeq, ∀ x ∈ Blk (T).toDomSeq (((T).toDomSeq).sc y) y, Wf T Φ.U y x ∈ G.complexified) ∧
      IsUnit (DeltaC T Φ.U))
    -- `lem:landau-walks`(i): `GΔ'_π` on `𝔔^γ_v(c_v)`
    {Kθ : ℝ} (hKθ : 0 ≤ Kθ) (hcv' : ccube ≤ cv) (haL : aw ≤ aw₂) (hδuL : δu ≤ δL / 2 ^ 16)
    {IR : Type} {ωR : IR → RWalk hD RW} {bR : IR → ℝ} {KR : IR → Quad T N → Form1 N (SequenceAverages.N0 T) →L[ℂ] Form1 N (SequenceAverages.N0 T)}
    (hRraw : IsWalkFamily G (fieldKind1 β) (fieldKind1 β) (QvT (hM := hM) (hR := hR) (N := N) G cv γ β) (Kθ * γ) 0
      (δL / 2 ^ 16) ωR bR KR)
    (eRraw : ∀ Φ : Quad T N, Admissible hD RW (QvT (hM := hM) (hR := hR) (N := N) G cv γ β) Set.univ Φ ∧
      WalkConfig G T Set.univ aw₂ Φ.U ∧ (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ (∀ x, Φ.ψ x ∈ G.lieC) →
      IsWalkExpansion KR Φ (LinearMap.toContinuousLinearMap (gvD hG Φ ∘ₗ deltaPiD hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) Φ)))
    -- `lem:local-units`(ii): `D_𝐔h²_□` on `𝔔_u(c_L)`
    {BD : ℝ} (hBD : 0 ≤ BD) (hδuD1 : 2 * δu ≤ δ₁ / 4) {bD : DCube hD → ℝ}
    {KD : DCube hD → Quad T N → (Site (SequenceAverages.N0 T) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 T)}
    (hDraw : IsWalkFamily G (fieldKind β) sourceKind1 (Qu (hM := hM) (hR := hR) (N := N) G cL) BD 0 (δ₁ / 4)
      (walkZ hD RW) bD KD)
    (eDraw : ∀ Φ : Quad T N, Admissible hD RW (Qu (hM := hM) (hR := hR) (N := N) G cL) Set.univ Φ →
      IsWalkExpansionOn (fieldKind β) (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) KD Φ (LinearMap.toContinuousLinearMap (D0L (aC T) Φ.U)))
    -- `lem:vertex-walks`(i): `λ` on `𝔔^γ_v(c_V)`
    {cV awV δv BL : ℝ} (hBL : 0 ≤ BL) (hcV : ccube ≤ cV) (hawV : aw ≤ awV) (hδuV : 2 * δu ≤ δv)
    {IL : Type} {ωL : IL → RWalk hD RW} {bL : IL → ℝ} {KL : IL → Quad T N → Form1 N (SequenceAverages.N0 T) →L[ℂ] (Site (SequenceAverages.N0 T) → Mat)}
    (hLraw : IsWalkFamily G (fieldKind1 β) (fieldLapKind β) (QvT (hM := hM) (hR := hR) (N := N) G cV γ β) BL 1 δv
      ωL bL KL)
    (eLraw : ∀ Φ : Quad T N, Admissible hD RW (QvT (hM := hM) (hR := hR) (N := N) G cV γ β) Set.univ Φ ∧
      WalkConfig G T Set.univ awV Φ.U ∧ (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ (∀ x, Φ.ψ x ∈ G.lieC) →
      IsWalkExpansion KL Φ (LinearMap.toContinuousLinearMap (lamD hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) Φ)))
    -- `lem:scalar-walk-expansion`(ii): the transposed scalar walks on `𝔔_w(c_s)`
    {cs aws δs Bt : ℝ} (hBt : 0 ≤ Bt) (hcs : ccube ≤ cs) (haws : aw ≤ aws) (hδus : 32 * δu ≤ δs)
    {IT : Type} {ωT3 : IT → RWalk hD RW} (W3 : IT → Config N (SequenceAverages.N0 T) → Module.End ℂ (Site (SequenceAverages.N0 T) → Mat))
    {b3 : Fin 4 → IT → ℝ}
    (hT3raw : ∀ μ, IsWalkFamily G sourceKind (divKind β) (Qw (hM := hM) (hR := hR) (N := N) G cs) Bt 0 δs ωT3
      (b3 μ) (fun j Φ => embC (LinearMap.toContinuousLinearMap (aC T • W3 j Φ.U * DbwL T Φ.U μ))))
    (eT3raw : ∀ μ (Φ : Quad T N), Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cs) Set.univ Φ ∧
      WalkConfig G T Set.univ aws Φ.U → IsWalkExpansion
        (fun j Φ => embC (LinearMap.toContinuousLinearMap (aC T • W3 j Φ.U * DbwL T Φ.U μ))) Φ
        (embC (LinearMap.toContinuousLinearMap (aC T • Gp' (T).toDomSeq Φ.U (Wf T Φ.U) (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) * DbwL T Φ.U μ))))
    -- `lem:projection-walks`: `P` on `𝔔_u(c_P)`
    {cP awP δP BPP : ℝ} (hBPP : 0 ≤ BPP) (hcP : ccube ≤ cP) (hawP : aw ≤ awP) (hδuP : 32 * δu ≤ δP)
    {IPP : Type} {ωPP : IPP → RWalk hD RW} {bPP : IPP → ℝ} {KPP : IPP → Quad T N → (Site (SequenceAverages.N0 T) → Mat) →L[ℂ] (Site (SequenceAverages.N0 T) → Mat)}
    (hPraw : IsWalkFamily G sourceKind (fieldKind β) (Qu (hM := hM) (hR := hR) (N := N) G cP) BPP (-1) δP ωPP bPP KPP)
    (ePraw : ∀ Φ : Quad T N, Admissible hD RW (Qu (hM := hM) (hR := hR) (N := N) G cP) Set.univ Φ ∧
      WalkConfig G T Set.univ awP Φ.U →
      IsWalkExpansion KPP Φ (LinearMap.toContinuousLinearMap (PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))))))
    -- `𝒞_□` on `𝔔^γ_v(c_C)` at the rate `32δ_u`
    {cCc BC : ℝ} (hBC : 0 ≤ BC) (hcC : ccube ≤ cCc) {bCf : DCube hD → ℝ}
    (hCraw : IsWalkFamily G (fieldKind β) (divKind β) (QvT (hM := hM) (hR := hR) (N := N) G cCc γ β) BC 0 (32 * δu)
      (walkZ hD RW) bCf (fun q _ => LinearMap.toContinuousLinearMap (CopL hD q.1)))
    -- `lem:divergence-walks`: `𝔰 ↦ Gf_𝔰` on `𝔔_u(c_D)`
    {cDd awD δd BF : ℝ} (hBF : 0 ≤ BF) (hcD : ccube ≤ cDd) (hawD : aw ≤ awD) (hδud : 2 * δu ≤ δd)
    {IGW : Type} {ωGW : IGW → RWalk hD RW} {bGW : IGW → ℝ} {KGW : IGW → Quad T N → E3 →L[ℂ] Form1 N (SequenceAverages.N0 T)}
    (hGWl : ∀ i, (ωGW i).last.2 = 0)
    (hGWraw : IsWalkFamily G (divKind β) (fieldKind1 β) (Qu (hM := hM) (hR := hR) (N := N) G cDd) BF 1 δd ωGW bGW KGW)
    (eGWraw : ∀ Φ : Quad T N, Admissible hD RW (Qu (hM := hM) (hR := hR) (N := N) G cDd) Set.univ Φ ∧
      WalkConfig G T Set.univ awD Φ.U →
      IsWalkExpansion KGW Φ (LinearMap.toContinuousLinearMap (gvD hG Φ ∘ₗ fSource Φ.U)))
    -- (ii): the rates, the unit maps and the one-cube families on `𝔔_{ΓX}`
    (hLD' : LargeFor (S := T) (min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4))) (hL0' : LargeFor (S := T) (2 ^ 14 * δu))
    {Cq K : ℝ} (hCq : 0 ≤ Cq) (hK : 0 ≤ K)
    (hUω : ∀ ω : RWalk hD RW,
      (∀ Φ, Admissible hD RW (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) ω.X Φ → ∀ c : Cc,
        LayerBump.initialFine (oldSeq S n) (lbc hnk c) ∈ enl (S := T) ω.first.1 0 →
        ‖qinvV S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n) c.1‖ ≤ Cq ∧
        ∀ B B' : Fm, ‖Ct2bil (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n) B B'
          (RetainedUnit.cm (hS S) S.mT S.k n c.1) c.1.1 (hS S)‖ ≤
          K * normC (RetainedUnit.cm (hS S) S.mT S.k n c.1) (hS S) c.1.1 B *
            normC (RetainedUnit.cm (hS S) S.mT S.k n c.1) (hS S) c.1.1 B') ∧
      (∀ (U : Config N (SequenceAverages.N0 T))
        (v : Form1 N (SequenceAverages.N0 T) × Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) ×
          Form1 N (SequenceAverages.N0 T)) {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
        (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 T) × Form2 N (SequenceAverages.N0 T) ×
          Form0 N (SequenceAverages.N0 T) × Form1 N (SequenceAverages.N0 T))),
        Admissible hD RW (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) ω.X (Quad.move U v) → ∀ c : Cc,
        LayerBump.initialFine (oldSeq S n) (lbc hnk c) ∈ enl (S := T) ω.first.1 0 →
        AnalyticAt ℂ (fun w => qinvV S n (RetainedUnit.Vq (hS S) S.mT S.k (Quad.move U (v + φ w)).U n) c.1) 0 ∧
        ∀ B X : Fm, AnalyticAt ℂ (fun w => Ct2bil (RetainedUnit.Vq (hS S) S.mT S.k (Quad.move U (v + φ w)).U n)
          B X (RetainedUnit.cm (hS S) S.mT S.k n c.1) c.1.1 (hS S)) 0))
    {ωTc ωUc : DCube hD → RWalk hD RW} {BTc BUc : ℝ} (hBTc : 0 ≤ BTc) (hBUc : 0 ≤ BUc)
    (hTc : IsWalkFamily G (dataKind T) (dataKind T) (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) BTc 0 (min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4) / 2 ^ 4 / 4)
      ωTc (fun _ => BTc) (fun q Φ => (hMul (hsq hD q.1)).comp (chatT S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n))))
    (hUc : IsWalkFamily G (dataKind T) (dataKind T) (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) BUc 0 (min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4) / 2 ^ 4 / 4)
      ωUc (fun _ => BUc) (fun q Φ => (hMul (hsq hD q.1)).comp (chat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n))))
    (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) (hSb : Sb ⊆ bStarO S n)
    -- (iii)
    {rM γr CinvU θU : ℝ} (hγr : 0 < γr) (hCinvU : 0 ≤ CinvU) (hθU : 0 < θU)
    (hL3 : LargeFor (S := T) (min (min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4) / 2 ^ 4 / 4 / 2 / 2) (θU / 8)))
    -- the numbers
    {CI δI : ℝ} (hδI1 : δI ≤ δu / 16)
    (hδI2 : δI ≤ min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4) / 2 ^ 4 / 4 / 2 / 2)
    (hδI3 : δI ≤ min (min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4) / 2 ^ 4 / 4 / 2 / 2) (θU / 8) / 2 / 2 / 2) :
    let Θ := useΘ T N RW δ₀ θΓ Cinv Clf Cπ KC2 Bw δu Kθ BD BL Bt BPP BC BF
    let XO := useXO T RW δu Θ (2 * Bw)
    let XO' := useXO T RW δu Θ BF
    let Ĉ := useĈ T N RW θΓ Cinv Clf δu XO XO' BF Cq K BTc BUc
    γ * useY T RW θΓ Cinv Clf δu Θ XO Ĉ θU CinvU ≤ 1 / 2 → XO + XO' + 2 * Bw + BF + Ĉ ≤ CI →
    USEBody mw hmw hC hG hD RW RX ccube cE cGam cGam' γ β aw rM γr CinvU θU CI δI Sb hRW2 hRXW γb KQ KQs ωG KG
      ωPd KPd ωW KW ωR KR (walkZ hD RW) KD ωL KL ωT3 W3 ωPP KPP ωGW KGW ωTc ωUc := by
  intro Θ XO XO' Ĉ hY hCI
  have hCinv0 : 0 ≤ Cinv := le_trans (by have := c1_nonneg (S := T) (1 / 4) (θΓ / 4); positivity) hCinv
  have hX₀ := use_mw_X mw hmw hC hG hRW2 h28 hsep hLT hM3 hRM hn hD RX hRXW hβ0 hβ1 hγ hδ₀ hδ1 hθΓ hθδ hCπ hClf hBw hKπ
    hCent hCinv hKC2 hCQ hC2 hQG hFr hcEB hcE2 hcEq hc1 hc2 hc3 ha1 ha2 hδL hδQ hδG hr1 hr2 hlog hLD hLΓ hL0 hBr4
    hBr8 hBlog hpar hsmall hQlie hQf hQU eQ hQsf hQsU eQs hGf eG hPf hPdf hWl hWf eP ePd eW hB hBs hBp
  have hX := hX_mono mw hmw hC hG hD β (ccube := ccube) (cE := cE) (aw := aw) hc hcE haw hX₀
  have sXu : ∀ q r Φ, Φ ∈ QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q r →
      Φ ∈ Qu (hM := hM) (hR := hR) (N := N) G ccube q r := fun q r _ h => qY_sub_qu q r (qXT_sub_qY q r h)
  have sXv : ∀ q r Φ, Φ ∈ QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q r →
      Φ ∈ QvT (hM := hM) (hR := hR) (N := N) G cv γ β q r := fun q r _ h => QvT_mono G hcv' γ β q r (qXT_sub_qvT q r h)
  have sXV : ∀ q r Φ, Φ ∈ QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q r →
      Φ ∈ QvT (hM := hM) (hR := hR) (N := N) G cV γ β q r := fun q r _ h => QvT_mono G hcV γ β q r (qXT_sub_qvT q r h)
  have sXC : ∀ q r Φ, Φ ∈ QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q r →
      Φ ∈ QvT (hM := hM) (hR := hR) (N := N) G cCc γ β q r := fun q r _ h =>
    QvT_mono G hcC γ β q r (qXT_sub_qvT q r h)
  have sXL : ∀ q r Φ, Φ ∈ QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q r →
      Φ ∈ Qu (hM := hM) (hR := hR) (N := N) G cL q r := fun q r Φ h => Qu_mono' G (hc.trans hc3) q r (sXu q r Φ h)
  have sXP : ∀ q r Φ, Φ ∈ QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q r →
      Φ ∈ Qu (hM := hM) (hR := hR) (N := N) G cP q r := fun q r Φ h => Qu_mono' G hcP q r (sXu q r Φ h)
  have sXD : ∀ q r Φ, Φ ∈ QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q r →
      Φ ∈ Qu (hM := hM) (hR := hR) (N := N) G cDd q r := fun q r Φ h => Qu_mono' G hcD q r (sXu q r Φ h)
  have sXw : ∀ q r Φ, Φ ∈ QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q r →
      Φ ∈ Qw (hM := hM) (hR := hR) (N := N) G cs q r := fun q r Φ h => Qu_sub_Qw G hcs q r (sXu q r Φ h)
  have fk1 := fieldKind1_isBlockNorm (N := N) (S := T) β
  have fk := fieldKind_isBlockNorm (N := N) (S := T) β
  have sk := sourceKind_isBlockNorm (N := N) (S := T)
  have dvk := divKind_isBlockNorm (N := N) (S := T) β
  exact use_perS_T mw hmw hC hG hD h28 hsep hLT hM3 hn β hβ0 hβ1 hγ hδ₀ hδ1 hθΓ hθδ hClf hBw hCinv0 hCπ hKC2
    (hFr.mono hc) (fun Φ hW x c => hQlie Φ (walkConfig_mono haw hW) x c) hX
    hnk hR2 hRMw hML hRL hRMT hRW0 hRWX hδu hLu hδuD hδuG
    (fun Φ hW => hKu Φ (walkConfig_mono hawU hW)) (fun Φ hW => hcfg Φ (walkConfig_mono hawg hW))
    (mul_nonneg hKθ hγ) hBD hBL hBt hBPP hBC hBF
    ((hRraw.mono_dom sXv).mono_rate fk1.nonneg hδuL)
    (fun Φ h1 h2 h3 h4 => eRraw Φ ⟨h1.of_sub sXv, walkConfig_mono haL h2, h3, h4⟩)
    ((hDraw.mono_dom sXL).mono_rate fk.nonneg hδuD1)
    (fun Φ h1 _ _ _ => expOn_univ (field_rest_univ β) (eDraw Φ (h1.of_sub sXL)))
    ((hLraw.mono_dom sXV).mono_rate fk1.nonneg hδuV)
    (fun Φ h1 h2 h3 h4 => eLraw Φ ⟨h1.of_sub sXV, walkConfig_mono hawV h2, h3, h4⟩)
    W3 (fun μ => ((hT3raw μ).mono_dom sXw).mono_rate sk.nonneg hδus)
    (fun μ Φ h1 h2 _ _ => eT3raw μ Φ ⟨h1.of_sub sXw, walkConfig_mono haws h2⟩)
    ((hPraw.mono_dom sXP).mono_rate sk.nonneg hδuP)
    (fun Φ h1 h2 _ _ => ePraw Φ ⟨h1.of_sub sXP, walkConfig_mono hawP h2⟩)
    (hCraw.mono_dom sXC)
    ((hGWraw.mono_dom sXD).mono_rate dvk.nonneg hδud) hGWl
    (fun Φ h1 h2 _ _ => eGWraw Φ ⟨h1.of_sub sXD, walkConfig_mono hawD h2⟩)
    hLD' hL0' hCq hK hUω hBTc hBUc hTc hUc Sb hSb (rM := rM) hγr hCinvU hθU hL3 hδI1 hδI2 hδI3
    (usenum_of mw hmw hC hCinv0 hClf hCπ hKC2 hBw hKθ hBD hBL hBt hBPP hBC hBF hCq hK hBTc hBUc hCinvU hγ hγ1 hY hCI)

end WalkFamilies
end CoreLean

end
