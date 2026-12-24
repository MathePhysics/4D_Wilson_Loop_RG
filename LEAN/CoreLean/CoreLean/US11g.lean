module

public import CoreLean.US11e

@[expose] public section

/-! # `lem:unit-second-entry`, US11g: part (ii) on one sequence, from the families of its factors

BALABAN_CORE.tex, proof of `lem:unit-second-entry`, (ii), assembled: the terms of the current `𝒥_κ` of a family
`(𝒯^{(1)}_κ)` of the transpose of `H₁` (`jterm_family_T`, `jTerm_expansion`), a family of
`(QG₁Q^*)^{-1} - Y^{-1}`, and the families of `𝒞^T_□`, `𝒞^U_□` give the family of `Γ_S(𝐔, 𝐉) - Γ_S(𝐔, 0)`, its
expansion, and its norm (`second_ii_core`).
* `second_ii_from`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge SmallFieldBlocks

open scoped Classical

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

/-- **Part (ii) on one sequence** from the families of its factors. -/
theorem second_ii_from {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R}
    {hD : GridDirichlet T hM hR (Set.univ : Set (Tor (ellT (T).L (T).mT)))} {RW : ℕ}
    (hn : n < S.k) (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (hR2 : 2 * S.L ≤ (T).R) (hRM : 2 * (S.L : ℝ) ≤ (((T).R * S.L ^ mw : ℕ) : ℝ)) (hML : S.L ^ 3 ≤ S.L ^ mw)
    (hRL : 16 * (T).L ≤ (T).R) (hRM1 : (T).L ≤ (T).R * (T).L ^ (T).mM) (hM3 : 3 ≤ (T).mM)
    (hLT : 10 < (T).L ^ (T).mT)
    {G : GaugeGroup N} {𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)} (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {ccube cE γ : ℝ} {RX : ℕ} (hγ : 0 ≤ γ)
    (hFrame : FrameProviderD G hD ccube)
    (h𝔔X : ∀ q, 𝔔 q 0 ⊆ QXT (hM := hM) (hR := hR) G ccube cE RX γ β q 0)
    {J : Type} {ωT : J → RWalk hD RW} {bT : J → ℝ} {KT : J → Quad T N → E3 →L[ℂ] Dat} {CT' δT Cq K : ℝ}
    (hfT : IsWalkFamily G (divKind β) (dataKind T) 𝔔 CT' 0 δT ωT bT KT) (hlast : ∀ t, (ωT t).last.2 = 0)
    (hvanT : ∀ t Φ s (c : LBond (oldSeq S n)), LayerBump.initialFine (oldSeq S n) c ∉ enl (S := T) (ωT t).first.1 0 →
      KT t Φ s c = 0)
    (hCq : 0 ≤ Cq) (hK : 0 ≤ K) (hδ : 0 < δT) (hδ1 : δT ≤ 1)
    (hk : 3 * (Real.log (T).L / (((T).R * (T).L ^ (T).mM : ℕ) : ℝ)) ≤ δT / 4)
    (hr : ((T).toContSeq).r1 (1 / 4) δT ≤ (((T).R * (T).L ^ (T).mM : ℕ) : ℝ))
    (hU : ∀ t Φ, Admissible hD RW 𝔔 (ωT t).X Φ → ∀ c : Cc,
      LayerBump.initialFine (oldSeq S n) (lbc hn c) ∈ enl (S := T) (ωT t).first.1 0 →
      ‖qinvV S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n) c.1‖ ≤ Cq ∧
      ∀ B B' : Fm, ‖Ct2bil (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n) B B'
        (RetainedUnit.cm (hS S) S.mT S.k n c.1) c.1.1 (hS S)‖ ≤
        K * normC (RetainedUnit.cm (hS S) S.mT S.k n c.1) (hS S) c.1.1 B *
          normC (RetainedUnit.cm (hS S) S.mT S.k n c.1) (hS S) c.1.1 B')
    (hholo : ∀ t (U : Config N (SequenceAverages.N0 T))
      (v : Form1 N (SequenceAverages.N0 T) × Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) ×
        Form1 N (SequenceAverages.N0 T)) {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
      (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 T) × Form2 N (SequenceAverages.N0 T) ×
        Form0 N (SequenceAverages.N0 T) × Form1 N (SequenceAverages.N0 T))),
      (∀ w, LieCQuad G (v + φ w)) → Admissible hD RW 𝔔 (ωT t).X (Quad.move U v) →
      ∀ c : Cc, LayerBump.initialFine (oldSeq S n) (lbc hn c) ∈ enl (S := T) (ωT t).first.1 0 →
        AnalyticAt ℂ (fun w => qinvV S n (RetainedUnit.Vq (hS S) S.mT S.k (Quad.move U (v + φ w)).U n) c.1) 0 ∧
        ∀ B X : Fm, AnalyticAt ℂ (fun w => Ct2bil (RetainedUnit.Vq (hS S) S.mT S.k (Quad.move U (v + φ w)).U n)
          B X (RetainedUnit.cm (hS S) S.mT S.k n c.1) c.1.1 (hS S)) 0) 
    (hCT : 0 ≤ CT') (hG : G.LieInput) (h28 : 28 ≤ (T).L) (hsep : 27 * ((20 + 2 * RW) * (T).L) ≤ (T).R)
    (hRMT : 2 * ((T).L : ℝ) ≤ (((T).R * (T).L ^ (T).mM : ℕ) : ℝ))
    (P : Quad T N → Prop) (hP : ∀ Φ, P Φ → Admissible hD RW 𝔔 Set.univ Φ)
    {ωTc ωUc : DCube hD → RWalk hD RW} {BTc BUc : ℝ} (hBTc : 0 ≤ BTc) (hBUc : 0 ≤ BUc)
    (hTc : IsWalkFamily G (dataKind T) (dataKind T) 𝔔 BTc 0 (δT / 4) ωTc (fun _ => BTc)
      (fun q Φ => (hMul (hsq hD q.1)).comp (chatT S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n))))
    (hUc : IsWalkFamily G (dataKind T) (dataKind T) 𝔔 BUc 0 (δT / 4) ωUc (fun _ => BUc)
      (fun q Φ => (hMul (hsq hD q.1)).comp (chat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n))))
    {ID : Type} {ωD : ID → RWalk hD RW} {bD : ID → ℝ} {KD : ID → Quad T N → Dat →L[ℂ] Dat} {BI : ℝ} (hBI : 0 ≤ BI)
    (hDf : IsWalkFamily G (dataKind T) (dataKind T) 𝔔 BI (-2) (δT / 4) ωD bD KD)
    (m : ℝ) (Inv₁ Inv₀ : Quad T N → (LBond T → Mat) →L[ℂ] (LBond T → Mat))
    (hd : ∀ Φ, P Φ → dirichletG1 hG Set.univ Φ.U Φ.J = g1D hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) Φ)
    (hQl : ∀ Φ, P Φ → ∀ (x : Form1 N (SequenceAverages.N0 T)) (c : LBond T),
      Qseq T (fun _ => True) (fun W => LogM (W : Mat)) Φ.U (piF1 hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) x) c ∈ G.lieC)
    (h₁ : ∀ Φ, P Φ → (Inv₁ Φ).comp (LinearMap.toContinuousLinearMap (Qseq T (fun _ => True)
      (fun W => LogM (W : Mat)) Φ.U ∘ₗ g1D hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) Φ ∘ₗ QseqStar T (fun _ => True) (fun W => LogM (W : Mat)) Φ.U) +
      zsum hG m hD) = ContinuousLinearMap.id ℂ _)
    (h₀ : ∀ Φ, P Φ → (Inv₀ Φ).comp (yop T hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) Φ.U + zsum hG m hD) = ContinuousLinearMap.id ℂ _)
    (hc : ∀ Φ, P Φ → cinv (piFun hG (LBond T)) (Qseq T (fun _ => True) (fun W => LogM (W : Mat)) Φ.U ∘ₗ
      g1D hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) Φ ∘ₗ QseqStar T (fun _ => True) (fun W => LogM (W : Mat)) Φ.U) =
        ((Inv₁ Φ : (LBond T → Mat) →L[ℂ] (LBond T → Mat)) : (LBond T → Mat) →ₗ[ℂ] (LBond T → Mat)) *
          piFun hG (LBond T))
    (hIe : ∀ Φ, P Φ → IsWalkExpansion KD Φ (Inv₁ Φ - Inv₀ Φ))
    (hTe : ∀ Φ, P Φ → HasSum (fun t => KT t Φ (Φ.K, Φ.ψ, Φ.p))
      (Inv₁ Φ (Qseq T (fun _ => True) (fun W => LogM (W : Mat)) Φ.U (g1D hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) Φ Φ.J))))
    (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) (hSb : Sb ⊆ bStarO S n)
    (hr1 : ((T).toContSeq).r1 (1 / 4) (δT / 4) ≤ (((T).R * (T).L ^ (T).mM : ℕ) : ℝ))
    (hr2 : ((T).toContSeq).r1 (1 / 4) (δT / 4 / 2) ≤ (((T).R * (T).L ^ (T).mM : ℕ) : ℝ))
    (hr3 : ((T).toContSeq).r1 (1 / 2) (2 * (δT / 4 / 2 / 2)) ≤ (((T).R * (T).L ^ (T).mM : ℕ) : ℝ)) :
    let E0 := Real.exp ((2 * (12 * ((T).L : ℝ) ^ 4) + 12 * ((T).L : ℝ) ^ 4) / 4)
    let Cj := N * (16 * (Cq * K * (cse T * γ * ((T).L : ℝ) ^ 12 * ((T).toContSeq).c1 (1 / 4) δT * E0)))
    let C := (2 + Real.sqrt N) * 1 *
      (((T).toContSeq).c1 (1 / 4) (δT / 4 / 2) * countN2 (T).L RW * BTc *
        (((T).toContSeq).c1 (1 / 4) (δT / 4) * countN2 (T).L RW *
          ((S.L : ℝ) ^ 2 * (2 + Real.sqrt N) * BI + Cj * CT') * BUc))
    -- the family: the products `1_Sπ·𝒞^T_□·𝒦_ι·𝒞^U_□'·1_S`, `𝒦` the family of `Inv₁ - Inv₀` and the terms `𝒥_t`
    let I := ProdIdx ωTc (prodW (Sum.elim ωD (fun t => (ωT t).double)) ωUc)
    let ω := prodW ωTc (prodW (Sum.elim ωD (fun t => (ωT t).double)) ωUc)
    let fT := fun ι : I => ι.1.1
    let fM := fun ι : I => ι.1.2.1.1
    let fU := fun ι : I => ι.1.2.1.2
    let Kf : I → Quad T N → Dat →L[ℂ] Dat := (fun (ι : I) (Φ' : Quad (walkSeq S n mw hmw hC) N) => ((restrS S n Sb).comp (projD hG (walkSeq S n mw hmw hC))).comp
        ((((hMul (hsq hD (fT ι).1)).comp (chatT S n (RetainedUnit.Vq (hS S) S.mT S.k Φ'.U n))).comp
          ((Sum.elim (fun (j : _) (Φ'' : Quad (walkSeq S n mw hmw hC) N) =>
              ((((sp S.L S.k n) ^ 2 : ℝ) : ℂ) • restrS S n (bO S n)).comp
                ((KD j Φ'').comp ((projD hG (walkSeq S n mw hmw hC)).comp (restrS S n (bO S n))))) (fun t Φ => jTerm mw hmw hC (ωT t) (KT t) Φ) (fM ι) Φ').comp
            ((hMul (hsq hD (fU ι).1)).comp (chat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ'.U n))))).comp
          (restrS S n Sb)))
    ∃ b : I → ℝ,
      IsWalkFamily G (dataKind T) (dataKind T) 𝔔 C 0 (δT / 4 / 2 / 2) ω b Kf ∧
      (∀ ι Φ, (restrS S n Sb).comp (Kf ι Φ) = Kf ι Φ ∧ (Kf ι Φ).comp (restrS S n Sb) = Kf ι Φ) ∧
      (∀ ι Φ, PresLie G (Kf ι Φ)) ∧
      ∀ Φ, P Φ → ∀ {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n),
        σ.Vref = RetainedUnit.Vq (hS S) S.mT S.k Φ.U n → σ.cset = Finset.univ.filter (· ∈ cO S n) →
        (∀ b ∈ bStarO S n, b ∈ σ.bStar) →
        IsWalkExpansion Kf Φ (GammaS hG S n (Set.univ : Set (Tor (ellT S.L S.mT))) Φ.U Φ.J σ Sb -
          GammaS hG S n (Set.univ : Set (Tor (ellT S.L S.mT))) Φ.U 0 σ Sb) ∧
        ‖GammaS hG S n (Set.univ : Set (Tor (ellT S.L S.mT))) Φ.U Φ.J σ Sb -
          GammaS hG S n (Set.univ : Set (Tor (ellT S.L S.mT))) Φ.U 0 σ Sb‖ ≤
          countND RW * C * (4 * ((T).toContSeq).c1 (1 / 2) (2 * (δT / 4 / 2 / 2))) := by
  intro E0 Cj C I ω fT fM fU Kf
  have jfam := jterm_family_T mw hmw hC hn hlev hR2 hRM hML hRL hRM1 hM3 hLT β hβ0 hβ1 hγ hFrame h𝔔X hfT hlast
    hvanT hCq hK hδ hδ1 hk hr hU hholo
  have hJe : ∀ Φ, P Φ → IsWalkExpansion (fun t Φ => jTerm mw hmw hC (ωT t) (KT t) Φ) Φ
      (jop S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n)
        (Inv₁ Φ (Qseq T (fun _ => True) (fun W => LogM (W : Mat)) Φ.U (g1D hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) Φ Φ.J)))) :=
    fun Φ hΦ ν => jTerm_expansion mw hmw hC β hfT (fun t => (hP Φ hΦ).mono (Set.subset_univ _)) (hTe Φ hΦ) ν
  have hc1 := c1_pos T (α := 1 / 4) (δ := δT) (by norm_num) hδ
  have hcse := cse_nonneg T
  have hCj : 0 ≤ Cj * CT' := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num)
    (mul_nonneg (mul_nonneg hCq hK) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hcse hγ) (by positivity))
      hc1.le) (Real.exp_pos _).le)))) hCT
  exact second_ii_core hG S hn mw hmw hC hD h28 hsep hRMT hRM1 (by linarith) hr1 hr2 Sb (ωK := ωTc) hTc hUc hDf jfam
    hBTc hBUc hBI hCj hr3 hSb m P hP Inv₁ Inv₀ hd hQl h₁ h₀ hc hIe hJe

end WalkFamilies
end CoreLean

end
