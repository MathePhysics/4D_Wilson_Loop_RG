module

public import CoreLean.US15e3

@[expose] public section

/-! # `lem:unit-second-entry`, US15e4: parts (ii) and (iii) on one walk sequence, rates from `LargeFor`

BALABAN_CORE.tex, `lem:unit-second-entry`(ii), (iii), on one walk sequence: `use_ii_iii_target` with its conditions on
`r₁` and `log L` read from `LargeFor` at `δ_D = min(θ_Γ/8, δ₀/2^{20})`, at `δ₀` and at `δ₃` (`lf_at`).
* `use_ii_X`. -/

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

/-- **Parts (ii) and (iii) on one walk sequence**, the rates from `LargeFor`. -/
theorem use_ii_X {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R}
    (hD : GridDirichlet T hM hR (Set.univ : Set (Tor (ellT (T).L (T).mT)))) {RW : ℕ}
    (hn : n < S.k) (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (hR2 : 2 * S.L ≤ (T).R) (hRM : 2 * (S.L : ℝ) ≤ (((T).R * S.L ^ mw : ℕ) : ℝ)) (hML : S.L ^ 3 ≤ S.L ^ mw)
    (hRL : 16 * (T).L ≤ (T).R) (hRM1 : (T).L ≤ (T).R * (T).L ^ (T).mM) (hM3 : 3 ≤ (T).mM)
    (hLT : 10 < (T).L ^ (T).mT) {G : GaugeGroup N} (hG : G.LieInput) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {ccube cE γ : ℝ} {RX : ℕ} (hγ : 0 ≤ γ)
    (hFrame : FrameProviderD G hD ccube)
    {𝔔 𝔔Y : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)}
    (h𝔔X : ∀ q, 𝔔 q 0 ⊆ QXT (hM := hM) (hR := hR) G ccube cE RX γ β q 0)
    (h𝔔Y : ∀ q r Φ, Φ ∈ 𝔔 q r → Quad.ofPair Φ.U 0 ∈ 𝔔Y q r)
    (h28 : 28 ≤ (T).L) (hsep : 27 * ((20 + 2 * RW) * (T).L) ≤ (T).R)
    (hRMT : 2 * ((T).L : ℝ) ≤ (((T).R * (T).L ^ (T).mM : ℕ) : ℝ))
    {P : Quad T N → Prop} (hP : ∀ Φ, P Φ → Admissible hD RW 𝔔 Set.univ Φ)
    (hQlie : ∀ Φ, P Φ → ∀ (x : Form1 N (SequenceAverages.N0 T)) (c : LBond T),
      Qseq T (fun _ => True) (fun W => LogM (W : Mat)) Φ.U (piF1 hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹'
        (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) x) c ∈ G.lieC)
    (hd : ∀ Φ, P Φ → dirichletG1 hG Set.univ Φ.U Φ.J = g1D hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹'
      (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) Φ)
    {δ₀ θΓ Cinv γb Clf θF Cπ : ℝ} (hδ₀ : 0 < δ₀) (hθΓ : 0 < θΓ) (hCinv : 0 ≤ Cinv) (hClf : 0 ≤ Clf)
    (hθF : 0 ≤ θF) (hCπ : 0 ≤ Cπ)
    (hLD : LargeFor (S := T) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4))) (hL0 : LargeFor (S := T) δ₀)
    
    
    (hsmall : ((T).toContSeq).c1 (1 / 2) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 4) * countN2 (T).L RW *
      (((T).toContSeq).c1 (1 / 4) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4)) * ((T).L : ℝ) ^ 2 * countN2 (T).L RW * Cinv *
        (((T).toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 18 / 2) * ((T).L : ℝ) ^ (1 : ℤ).natAbs * countN2 (T).L RW * Clf *
          (((T).toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 18) * ((T).L : ℝ) ^ (0 : ℤ).natAbs * countN2 (T).L RW * θF * Clf))) ≤
        1 / 2)
    {IQf : Type} {ωQf : IQf → RWalk hD RW} {KQf : IQf → Quad T N → _}
    (hQf : FamE hD RW G 𝔔 (fieldKind1 β) (dataKind T) Clf 1 (δ₀ / 4) P ωQf KQf
      (fun Φ => LinearMap.toContinuousLinearMap (Qseq T (fun _ => True) (fun W => LogM (W : Mat)) Φ.U)))
    {IFf : Type} {ωFf : IFf → RWalk hD RW} {KFf : IFf → Quad T N → _}
    (hFf : FamE hD RW G 𝔔 sourceKind1 (fieldKind1 β) θF 1 (δ₀ / 2 ^ 18) P ωFf KFf
      (fun Φ => LinearMap.toContinuousLinearMap (g1D hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹'
        (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) Φ -
        GsD T hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹'
        (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) (aC_ne T))))
    {IQsf : Type} {ωQsf : IQsf → RWalk hD RW} {KQsf : IQsf → Quad T N → _}
    (hQsf : FamE hD RW G 𝔔 (dataKind T) sourceKind1 Clf 0 (δ₀ / 4) P ωQsf KQsf
      (fun Φ => LinearMap.toContinuousLinearMap (QseqStar T (fun _ => True) (fun W => LogM (W : Mat)) Φ.U)))
    {IW : Type} {ωW : IW → RWalk hD RW} {KW : IW → Quad T N → _}
    (hW : FamE hD RW G 𝔔 (divKind β) (fieldKind1 β) Cπ 1 (δ₀ / 2 ^ 18) P ωW KW
      (fun Φ => LinearMap.toContinuousLinearMap (g1D hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹'
        (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) Φ ∘ₗ fSource Φ.U)))
    (hWl : ∀ i, (ωW i).last.2 = 0)
    {IY : Type} {ωY : IY → RWalk hD RW} {bY : IY → ℝ} {KY : IY → Quad T N → (LBond T → Mat) →L[ℂ] (LBond T → Mat)}
    (hY : IsWalkFamily G (dataKind T) (dataKind T) 𝔔Y Cinv (-2) (θΓ / 8) ωY bY KY)
    (hYU : ∀ κ (Φ Φ' : Quad T N), Φ.U = Φ'.U → KY κ Φ = KY κ Φ')
    (eY : ∀ Φ, P Φ → ∃ YI : (LBond T → Mat) →L[ℂ] (LBond T → Mat),
      (yop T hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹'
        (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) Φ.U +
        zsum hG γb hD).comp YI = ContinuousLinearMap.id ℂ _ ∧
      YI.comp (yop T hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹'
        (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) Φ.U +
        zsum hG γb hD) = ContinuousLinearMap.id ℂ _ ∧ IsWalkExpansion KY Φ YI)
    (hYs : ∀ κ Φ f (c : LBond T), cm c ∉ enl (ωY κ).first.1 0 → KY κ Φ f c = 0)
    (hYr : ∀ κ, (ωY κ).first.2 = 0 ∨ (ωY κ).first.2 = RX)
    {Cq K : ℝ} (hCq : 0 ≤ Cq) (hK : 0 ≤ K)
    (hUω : ∀ ω : RWalk hD RW,
      (∀ Φ, Admissible hD RW 𝔔 ω.X Φ → ∀ c : Cc,
        LayerBump.initialFine (oldSeq S n) (lbc hn c) ∈ enl (S := T) ω.first.1 0 →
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
        Admissible hD RW 𝔔 ω.X (Quad.move U v) → ∀ c : Cc,
        LayerBump.initialFine (oldSeq S n) (lbc hn c) ∈ enl (S := T) ω.first.1 0 →
        AnalyticAt ℂ (fun w => qinvV S n (RetainedUnit.Vq (hS S) S.mT S.k (Quad.move U (v + φ w)).U n) c.1) 0 ∧
        ∀ B X : Fm, AnalyticAt ℂ (fun w => Ct2bil (RetainedUnit.Vq (hS S) S.mT S.k (Quad.move U (v + φ w)).U n)
          B X (RetainedUnit.cm (hS S) S.mT S.k n c.1) c.1.1 (hS S)) 0))
    
    
    
    {ωTc ωUc : DCube hD → RWalk hD RW} {BTc BUc : ℝ} (hBTc : 0 ≤ BTc) (hBUc : 0 ≤ BUc)
    (hTc : IsWalkFamily G (dataKind T) (dataKind T) 𝔔 BTc 0 (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 2 ^ 4 / 4) ωTc
      (fun _ => BTc) (fun q Φ => (hMul (hsq hD q.1)).comp (chatT S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n))))
    (hUc : IsWalkFamily G (dataKind T) (dataKind T) 𝔔 BUc 0 (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 2 ^ 4 / 4) ωUc
      (fun _ => BUc) (fun q Φ => (hMul (hsq hD q.1)).comp (chat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n))))
    (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) (hSb : Sb ⊆ bStarO S n)
    
    
    
    {aw : ℝ} {rM : ℝ} {𝔔' : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)}
    (h𝔔' : ∀ q r Φ, Φ ∈ 𝔔 q r → Φ ∈ 𝔔' q r)
    (hPw : ∀ Φ, P Φ → WalkConfig G T Set.univ aw Φ.U)
    {γr CinvU θU : ℝ} (hγr : 0 < γr) (hCinvU : 0 ≤ CinvU) (hθU : 0 < θU)
    {J₀ : Type} (ω₀ : J₀ → RWalk hD RW) (b₀ : J₀ → ℝ) (K₀ : ℝ → J₀ → Quad T N → Dat →L[ℂ] Dat)
    (hK₀ : ∀ x ∈ Set.Icc (0 : ℝ) γr, IsWalkFamily G (dataKind T) (dataKind T) 𝔔' CinvU 0 (θU / 8) ω₀ b₀ (K₀ x))
    (hc₀ : ∀ j Φ, ContinuousOn (fun x => K₀ x j Φ) (Set.Icc 0 γr))
    (hI₀ : ∀ Φ, Admissible hD RW 𝔔' Set.univ Φ → WalkConfig G T Set.univ aw Φ.U →
      ∀ σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n,
      (σ.Vref = RetainedUnit.Vq (hS S) S.mT S.k Φ.U n ∧ (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) ∧
        (∀ b, b ∈ σ.bset ↔ b ∈ bOext S n)) →
      ∀ x ∈ Set.Icc (0 : ℝ) γr, ∃ Inv : Dat →L[ℂ] Dat, Inv = (restrS S n Sb).comp (Inv.comp (restrS S n Sb)) ∧
        (∀ μ : Dat, (∀ c, μ c ∈ G.lieC) → (∀ c, Inv μ c ∈ G.lieC) ∧
          ((x : ℂ) • restrS (N := N) S n Sb + GammaS hG S n Set.univ Φ.U 0 σ Sb) (Inv μ) = restrS S n Sb μ ∧
          Inv (((x : ℂ) • restrS (N := N) S n Sb + GammaS hG S n Set.univ Φ.U 0 σ Sb) μ) = restrS S n Sb μ) ∧
        IsWalkExpansion (K₀ x) Φ Inv)
    
    
    {CI δI : ℝ} (hδI2 : δI ≤ (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 2 ^ 4) / 4 / 2 / 2) (hδI3 : δI ≤ (min ((min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 2 ^ 4) / 4 / 2 / 2) (θU / 8)) / 2 / 2 / 2)
    (hθΓ1 : θΓ ≤ 2)
    (hL3 : LargeFor (S := T) (min (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 2 ^ 4 / 4 / 2 / 2) (θU / 8))) :
    let δD := min (θΓ / 8) (δ₀ / 2 ^ 18 / 4)
    let N2 := countN2 (T).L RW
    let θZ := ((T).toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 18 / 2) * ((T).L : ℝ) ^ (1 : ℤ).natAbs * N2 * Clf *
      (((T).toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 18) * ((T).L : ℝ) ^ (0 : ℤ).natAbs * N2 * θF * Clf)
    let θZY := ((T).toContSeq).c1 (1 / 4) δD * ((T).L : ℝ) ^ 2 * N2 * Cinv * θZ
    let BI := ((T).toContSeq).c1 (1 / 4) (δD / 4) * ((T).L : ℝ) ^ (0 : ℤ).natAbs * N2 * Cinv * (2 * θZY)
    let CXinv := Cinv * (1 + ((T).toContSeq).c1 (1 / 4) (δD / 4))
    let CT' := ((T).toContSeq).c1 (1 / 4) (δD / 2 ^ 3) * ((T).toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 18) * ((T).L : ℝ) ^ 3 * N2 ^ 2 * CXinv * Clf * Cπ
    let δT := δD / 2 ^ 4
    let E0 := Real.exp ((2 * (12 * ((T).L : ℝ) ^ 4) + 12 * ((T).L : ℝ) ^ 4) / 4)
    let Cj := N * (16 * (Cq * K * (cse T * γ * ((T).L : ℝ) ^ 12 * ((T).toContSeq).c1 (1 / 4) δT * E0)))
    let C := (2 + Real.sqrt N) * 1 *
      (((T).toContSeq).c1 (1 / 4) (δT / 4 / 2) * N2 * BTc *
        (((T).toContSeq).c1 (1 / 4) (δT / 4) * N2 * ((S.L : ℝ) ^ 2 * (2 + Real.sqrt N) * BI + Cj * CT') * BUc))
    let δ3 := min (δT / 4 / 2 / 2) (θU / 8)
    C ≤ CI * γ → countND RW * C * (4 * ((T).toContSeq).c1 (1 / 2) (2 * (δT / 4 / 2 / 2))) ≤ 1 / 2 →
    ((T).toContSeq).c1 (1 / 2) (δ3 / 2 / 2) * N2 * (((T).toContSeq).c1 (1 / 4) δ3 * ((T).L : ℝ) ^ (0 : ℤ).natAbs * N2 * C * CinvU) ≤ 1 / 2 →
    ((T).toContSeq).c1 (1 / 4) (δ3 / 2 / 2) * ((T).L : ℝ) ^ (0 : ℤ).natAbs * N2 * CinvU *
      (2 * (((T).toContSeq).c1 (1 / 4) δ3 * ((T).L : ℝ) ^ (0 : ℤ).natAbs * N2 * C * CinvU)) ≤ CinvU →
    let goodσ := fun (Φ : Quad T N) (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) =>
      σ.Vref = RetainedUnit.Vq (hS S) S.mT S.k Φ.U n ∧ (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) ∧
        (∀ b, b ∈ σ.bset ↔ b ∈ bOext S n)
    -- the families: `𝒵`, `(Y + 𝒵)^{-1}`, `𝒯^{(1)}`, the family of (ii), and the family of (iii)
    let ωZ := prodW ωQf (prodW ωFf ωQsf)
    let KZ := prodK (ω := ωQf) (ω' := prodW ωFf ωQsf) KQf (prodK (ω := ωFf) (ω' := ωQsf) KFf KQsf)
    let ω₁ := Sum.elim ωY (pbJPW ωY ωZ)
    let K₁ := pbK (ωY := ωY) (ωZ := ωZ) KY KZ
    let ωTT := trip3W ω₁ ωQf ωW
    let KTT := fun (t : Trip3 ω₁ ωQf ωW) (Φ : Quad T N) => (K₁ t.1.1 Φ).comp ((KQf t.1.2.1 Φ).comp (KW t.1.2.2 Φ))
    let I := ProdIdx ωTc (prodW (Sum.elim (pbJPW ωY ωZ) (fun t => (ωTT t).double)) ωUc)
    let ω := prodW ωTc (prodW (Sum.elim (pbJPW ωY ωZ) (fun t => (ωTT t).double)) ωUc)
    let fT := fun ι : I => ι.1.1
    let fM := fun ι : I => ι.1.2.1.1
    let fU := fun ι : I => ι.1.2.1.2
    let Kf : I → Quad T N → Dat →L[ℂ] Dat := (fun (ι : I) (Φ' : Quad (walkSeq S n mw hmw hC) N) => ((restrS S n Sb).comp (projD hG (walkSeq S n mw hmw hC))).comp
        ((((hMul (hsq hD (fT ι).1)).comp (chatT S n (RetainedUnit.Vq (hS S) S.mT S.k Φ'.U n))).comp
          ((Sum.elim (fun (j : _) (Φ'' : Quad (walkSeq S n mw hmw hC) N) =>
              ((((sp S.L S.k n) ^ 2 : ℝ) : ℂ) • restrS S n (bO S n)).comp
                ((K₁ (Sum.inr j) Φ'').comp ((projD hG (walkSeq S n mw hmw hC)).comp (restrS S n (bO S n))))) (fun t Φ => jTerm mw hmw hC (ωTT t) (KTT t) Φ) (fM ι) Φ').comp
            ((hMul (hsq hD (fU ι).1)).comp (chat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ'.U n))))).comp
          (restrS S n Sb)))
    let ωS := serW (prodW ω ω₀)
    let Kx := fun x : ℝ => Sum.elim (K₀ x) (prodK (ω := ω₀) (ω' := ωS) (K₀ x)
      (serK (ω := prodW ω ω₀) (prodK (ω := ω) (ω' := ω₀) (fun ι Φ => -Kf ι Φ) (K₀ x))))
    (∃ b : I → ℝ,
      IsWalkFamily G (dataKind T) (dataKind T) 𝔔 (CI * γ) 0 δI ω b Kf ∧
      (∀ ι Φ, (restrS S n Sb).comp (Kf ι Φ) = Kf ι Φ ∧ (Kf ι Φ).comp (restrS S n Sb) = Kf ι Φ) ∧
      (∀ ι Φ, PresLie G (Kf ι Φ)) ∧
      ∀ Φ, P Φ → ∀ σ, goodσ Φ σ →
        IsWalkExpansion Kf Φ (GammaS hG S n Set.univ Φ.U Φ.J σ Sb - GammaS hG S n Set.univ Φ.U 0 σ Sb) ∧
        ‖GammaS hG S n Set.univ Φ.U Φ.J σ Sb - GammaS hG S n Set.univ Φ.U 0 σ Sb‖ ≤ 1 / 2) ∧
    ∃ b : J₀ ⊕ ProdIdx ω₀ ωS → ℝ,
      (∀ x ∈ Set.Icc (0 : ℝ) γr, IsWalkFamily G (dataKind T) (dataKind T) 𝔔 (2 * CinvU) 0 δI
        (Sum.elim ω₀ (prodW ω₀ ωS)) b (Kx x)) ∧
      (∀ j Φ, ContinuousOn (fun x => Kx x j Φ) (Set.Icc 0 γr)) ∧
      ((∀ x ∈ Set.Icc (0 : ℝ) γr, ∀ j Φ, PresLie G (K₀ x j Φ)) →
        ∀ x ∈ Set.Icc (0 : ℝ) γr, ∀ j Φ, PresLie G (Kx x j Φ)) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) γr, ∀ Φ, P Φ → ∀ σ, goodσ Φ σ → ∃ Inv : Dat →L[ℂ] Dat,
        Inv = (restrS S n Sb).comp (Inv.comp (restrS S n Sb)) ∧
        (∀ μ : Dat, (∀ c, μ c ∈ G.lieC) → (∀ c, Inv μ c ∈ G.lieC) ∧
          ((x : ℂ) • restrS (N := N) S n Sb + GammaS hG S n Set.univ Φ.U Φ.J σ Sb) (Inv μ) = restrS S n Sb μ ∧
          Inv (((x : ℂ) • restrS (N := N) S n Sb + GammaS hG S n Set.univ Φ.U Φ.J σ Sb) μ) = restrS S n Sb μ) ∧
        IsWalkExpansion (Kx x) Φ Inv := by
  intro δD N2 θZ θZY BI CXinv CT' δT E0 Cj C δ3 hCI hhalf hθ3 hsm3 goodσ ωZ KZ ω₁ K₁ ωTT KTT I ω fT fM fU Kf ωS Kx
  have hLog : 0 ≤ Real.log ((T).L : ℝ) := Real.log_nonneg (by exact_mod_cast (T).Lpos)
  have hr0' : ∀ k : ℕ, k ≤ 1 → ((T).toContSeq).r1 (1 / 4) (δ₀ / 2 ^ 18 / 2 ^ k) ≤ (((T).R * (T).L ^ (T).mM : ℕ) : ℝ) ∧
      8 * Real.log (T).L ≤ δ₀ / 2 ^ 18 / 2 ^ k * (((T).R * (T).L ^ (T).mM : ℕ) : ℝ) := fun k hk => by
    obtain ⟨a, -, c⟩ := lf_at hL0 (18 + k) (by omega) (show δ₀ / 2 ^ 18 / 2 ^ k = δ₀ / 2 ^ (18 + k) by
      rw [pow_add]; ring)
    exact ⟨a, by linarith⟩
  have hpar' : ∀ k : ℕ, k ≤ 3 → ((T).toContSeq).r1 (1 / 4) (δD / 2 ^ k) ≤ (((T).R * (T).L ^ (T).mM : ℕ) : ℝ) ∧
      ((T).toContSeq).r1 (1 / 2) (δD / 2 ^ k) ≤ (((T).R * (T).L ^ (T).mM : ℕ) : ℝ) ∧ 8 * Real.log (T).L ≤ δD / 2 ^ k * (((T).R * (T).L ^ (T).mM : ℕ) : ℝ) := fun k hk => by
    obtain ⟨a, b, c⟩ := lf_at hLD k (by omega) (x := δD / 2 ^ k) rfl
    exact ⟨a, b, by linarith⟩
  have hδD1 : δD / 2 ^ 4 ≤ 1 := by
    have h8 : δD ≤ θΓ / 8 := min_le_left _ _
    linarith
  have hRMp : (0 : ℝ) < (((T).R * (T).L ^ (T).mM : ℕ) : ℝ) := by
    have : (0 : ℝ) < (T).L := by exact_mod_cast (T).Lpos
    linarith
  have hk6 := lf_at hLD 6 (by norm_num) (show δD / 2 ^ 4 / 4 = δD / 2 ^ 6 by ring)
  have hk : 3 * (Real.log (T).L / (((T).R * (T).L ^ (T).mM : ℕ) : ℝ)) ≤ δD / 2 ^ 4 / 4 := by
    rw [mul_div_assoc', div_le_iff₀ hRMp]
    linarith [hk6.2.2]
  have hk7 := lf_at hLD 7 (by norm_num) (show δD / 2 ^ 4 / 4 / 2 = δD / 2 ^ 7 by ring)
  have hk4 := lf_at hLD 4 (by norm_num) rfl
  have hk7' := lf_at hLD 7 (by norm_num) (show 2 * (δD / 2 ^ 4 / 4 / 2 / 2) = δD / 2 ^ 7 by ring)
  have h30 := lf_at hL3 0 (by norm_num) (show δ3 = δ3 / 2 ^ 0 by ring)
  have h32 := lf_at hL3 2 (by norm_num) (show δ3 / 2 / 2 = δ3 / 2 ^ 2 by ring)
  exact use_ii_iii_target mw hmw hC hD hn hlev hR2 hRM hML hRL hRM1 hM3 hLT hG β hβ0 hβ1 hγ hFrame h𝔔X h𝔔Y h28 hsep
    hRMT hP hQlie hd hδ₀ hθΓ hCinv hClf hθF hCπ hLD hL0 hr0' hpar' hsmall hQf hFf hQsf hW hWl hY hYU eY hYs hYr hCq hK hUω
    hδD1 hk hk4.1 hBTc hBUc hTc hUc Sb hSb hk6.1 hk7.1 hk7'.2.1 h𝔔' hPw hγr hCinvU hθU ω₀ b₀ K₀ hK₀ hc₀ hI₀
    h30.1 h32.2.1 h32.1 hδI2 hδI3 hCI hhalf hθ3 hsm3

end WalkFamilies
end CoreLean

end
