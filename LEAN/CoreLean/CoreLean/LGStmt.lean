module

public import CoreLean.LGAsm
public import CoreLean.SRStmt
public import CoreLean.USE2

@[expose] public section

/-! # `lem:logarithm-walks` on one walk sequence

`log_walks_perS`: in the setting of `square_root_walks_perS` (the families of `lem:unit-form-walks`(i) and
`lem:unit-second-entry`(ii), (iii) on one walk sequence, with the conditions of the core), there is a family with the
constants `(C_log, 0, ⅛δ_I)`, `C_log = 2γ_rC^U_inv + γ_r^{-1}C'_log`,
`C'_log = 2C_U + 2(1 + 2C_U)c₁(¼, ¼δ_I)N''θ_J`, whose outputs vanish off `S` and which reads its inputs on `S`, and at
every quadruple of the statement at which `Γ_S(𝐔, 𝐉)` is symmetric and positive definite on the `𝔤`-valued functions
on `S` it is an expansion of `log(Γ_S(𝐔, 𝐉)/γ_r)`: an operator `Lg = 1_S Lg 1_S` which preserves these functions and
is `log(λ/γ_r)` on every eigenvector with eigenvalue `λ > 0` (`log_core`).
-/

open scoped Matrix.Norms.L2Operator
open MeasureTheory Set

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge SmallFieldBlocks
  PairConcrete SmallFieldDecay

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **`lem:logarithm-walks`** (core l. 10914) on one walk sequence (see the module documentation). -/
theorem log_walks_perS {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {n mw' : ℕ}
    {hmw : mw' ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw'}
    {hM : 12 ≤ (walkSeq S n mw' hmw hC).L ^ (walkSeq S n mw' hmw hC).mM}
    {hR : 12 * (walkSeq S n mw' hmw hC).L ≤ (walkSeq S n mw' hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw' hmw hC).L (walkSeq S n mw' hmw hC).mT))} {hD : GridDirichlet (walkSeq S n mw' hmw hC) hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}
    (h28 : 28 ≤ (walkSeq S n mw' hmw hC).L)
    (hsep : 27 * ((20 + 2 * RW) * (walkSeq S n mw' hmw hC).L) ≤ (walkSeq S n mw' hmw hC).R)
    (hRM : (walkSeq S n mw' hmw hC).L ≤ (walkSeq S n mw' hmw hC).R * (walkSeq S n mw' hmw hC).L ^
      (walkSeq S n mw' hmw hC).mM)
    (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) (hSb : ∀ b ∈ Sb, levelPoint S n b.2 ∈ ΩD) {rM : ℝ}
    {𝔔X : DomFamily (S := walkSeq S n mw' hmw hC) (hM := hM) (hR := hR) (N := N)} (hloc : IsLocalDomains G 𝔔X)
    (good : Quad (walkSeq S n mw' hmw hC) N → Prop)
    (hgood : ∀ Φ, good Φ → Admissible hD RW 𝔔X Set.univ Φ)
    (goodσ : Quad (walkSeq S n mw' hmw hC) N → CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n → Prop)
    {CU δU CIγ δI γr CinvU : ℝ} (hCU : 0 ≤ CU) (hCI : 0 ≤ CIγ) (hδI : 0 < δI) (hIU : δI ≤ δU / 2) (hγ : 1 ≤ γr)
    (hγr : 2 * ((walkSeq S n mw' hmw hC).toContSeq).c1 (1 / 2) (δU / 2) *
      countN2 (walkSeq S n mw' hmw hC).L RW * CU ≤ γr)
    (hθ : ((walkSeq S n mw' hmw hC).toContSeq).c1 (1 / 2) (δI / 4) * countN2 (walkSeq S n mw' hmw hC).L RW *
      (((walkSeq S n mw' hmw hC).toContSeq).c1 (1 / 4) δI * countN2 (walkSeq S n mw' hmw hC).L RW * CIγ *
        (1 + 2 * CU)) ≤ 1 / 2)
    (hr : ((walkSeq S n mw' hmw hC).toContSeq).r1 (1 / 4) (δI / 4) ≤
      (((walkSeq S n mw' hmw hC).R * (walkSeq S n mw' hmw hC).L ^ (walkSeq S n mw' hmw hC).mM : ℕ) : ℝ))
    -- the family of `lem:unit-form-walks`(i)
    {I : Type} {ω : I → RWalk hD RW} {b : I → ℝ}
    {K : I → Quad (walkSeq S n mw' hmw hC) N → (LBond (walkSeq S n mw' hmw hC) → Mat) →L[ℂ]
      (LBond (walkSeq S n mw' hmw hC) → Mat)}
    (hK : IsWalkFamily G (dataKind (walkSeq S n mw' hmw hC)) (dataKind (walkSeq S n mw' hmw hC)) 𝔔X CU 0 δU ω b K)
    (hKS : ∀ ι Φ, (restrS S n Sb).comp (K ι Φ) = K ι Φ ∧ (K ι Φ).comp (restrS S n Sb) = K ι Φ)
    (hKe : ∀ Φ, good Φ → ∀ σ, goodσ Φ σ → IsWalkExpansion K Φ (GammaS hG S n ΩD Φ.U 0 σ Sb))
    -- the family of `lem:unit-second-entry`(ii)
    {I' : Type} {ω' : I' → RWalk hD RW} {b' : I' → ℝ}
    {K' : I' → Quad (walkSeq S n mw' hmw hC) N → (LBond (walkSeq S n mw' hmw hC) → Mat) →L[ℂ]
      (LBond (walkSeq S n mw' hmw hC) → Mat)}
    (hK' : IsWalkFamily G (dataKind (walkSeq S n mw' hmw hC)) (dataKind (walkSeq S n mw' hmw hC)) 𝔔X CIγ 0 δI ω' b'
      K')
    (hK'S : ∀ ι Φ, (restrS S n Sb).comp (K' ι Φ) = K' ι Φ ∧ (K' ι Φ).comp (restrS S n Sb) = K' ι Φ)
    (hK'e : ∀ Φ, good Φ → ∀ σ, goodσ Φ σ →
      IsWalkExpansion K' Φ (GammaS hG S n ΩD Φ.U Φ.J σ Sb - GammaS hG S n ΩD Φ.U 0 σ Sb))
    -- the family of `lem:unit-second-entry`(iii)
    {J₁ : Type} {ω₁ : J₁ → RWalk hD RW} {b₁ : J₁ → ℝ}
    {K₁ : ℝ → J₁ → Quad (walkSeq S n mw' hmw hC) N → (LBond (walkSeq S n mw' hmw hC) → Mat) →L[ℂ]
      (LBond (walkSeq S n mw' hmw hC) → Mat)}
    (hK₁ : ∀ x ∈ Icc (0 : ℝ) γr, IsWalkFamily G (dataKind (walkSeq S n mw' hmw hC))
      (dataKind (walkSeq S n mw' hmw hC)) 𝔔X (2 * CinvU) 0 δI ω₁ b₁ (K₁ x))
    (hc₁ : ∀ j Φ, ContinuousOn (fun x => K₁ x j Φ) (Icc 0 γr))
    (hK₁e : ∀ x ∈ Icc (0 : ℝ) γr, ∀ Φ, good Φ → ∀ σ, goodσ Φ σ →
      ∃ Inv : (LBond (walkSeq S n mw' hmw hC) → Mat) →L[ℂ] (LBond (walkSeq S n mw' hmw hC) → Mat),
        Inv = (restrS S n Sb).comp (Inv.comp (restrS S n Sb)) ∧
        (∀ μ : LBond (walkSeq S n mw' hmw hC) → Mat, (∀ c, μ c ∈ G.lieC) → (∀ c, Inv μ c ∈ G.lieC) ∧
          ((x : ℂ) • restrS (N := N) S n Sb + GammaS hG S n ΩD Φ.U Φ.J σ Sb :
            (LBond (oldSeq S n) → Mat) →L[ℂ] (LBond (oldSeq S n) → Mat)) (Inv μ) = restrS S n Sb μ ∧
          Inv (((x : ℂ) • restrS (N := N) S n Sb + GammaS hG S n ΩD Φ.U Φ.J σ Sb :
            (LBond (oldSeq S n) → Mat) →L[ℂ] (LBond (oldSeq S n) → Mat)) μ) = restrS S n Sb μ) ∧
        IsWalkExpansion (K₁ x) Φ Inv)
    -- the terms of the three families are operators of data
    (hKl : ∀ ι Φ, PresLie G (K ι Φ)) (hK'l : ∀ ι Φ, PresLie G (K' ι Φ))
    (hK₁l : ∀ x ∈ Icc (0 : ℝ) γr, ∀ j Φ, PresLie G (K₁ x j Φ)) :
    let ωS := Sum.elim ω₁ (lgL hD ω ω')
    let Klog := fun (l : J₁ ⊕ lgIdx hD ω ω') (Φ : Quad (walkSeq S n mw' hmw hC) N) => (restrBonds (sBondSet S n Sb)).comp
      ((Sum.elim (fun j Φ => -∫ x in Ioc 0 γr, K₁ x j Φ)
        (fun l Φ => -((((1 : ℝ) / lgE hD ω ω' l : ℝ) : ℂ) • lgT0 hD (sBondSet S n Sb) ω K ω' K' (1 / γr) l Φ)) l Φ).comp
        (restrBonds (sBondSet S n Sb)))
    ∃ bS : J₁ ⊕ lgIdx hD ω ω' → ℝ,
      IsWalkFamily G (dataKind (walkSeq S n mw' hmw hC)) (dataKind (walkSeq S n mw' hmw hC)) 𝔔X
        (2 * γr * CinvU + γr⁻¹ * (2 * CU + 2 * (1 + 2 * CU) *
          ((walkSeq S n mw' hmw hC).toContSeq).c1 (1 / 4) (δI / 4) * countN2 (walkSeq S n mw' hmw hC).L RW *
          (((walkSeq S n mw' hmw hC).toContSeq).c1 (1 / 4) δI * countN2 (walkSeq S n mw' hmw hC).L RW * CIγ *
            (1 + 2 * CU)))) 0 (δI / 8) ωS bS Klog ∧
      (∀ l Φ, PresLie G (Klog l Φ)) ∧
      (∀ l Φ, (restrS S n Sb).comp (Klog l Φ) = Klog l Φ ∧ (Klog l Φ).comp (restrS S n Sb) = Klog l Φ) ∧
      ∀ Φ, good Φ → ∀ σ, goodσ Φ σ →
        (∀ μ ∈ realOn hG (sBondSet S n Sb), ∀ c, GammaS hG S n ΩD Φ.U Φ.J σ Sb μ c ∈ G.lie) →
        (∀ μ ∈ realOn hG (sBondSet S n Sb), ∀ ν ∈ realOn hG (sBondSet S n Sb),
          formB (GammaS hG S n ΩD Φ.U Φ.J σ Sb μ) ν = formB μ (GammaS hG S n ΩD Φ.U Φ.J σ Sb ν)) →
        (∀ μ ∈ realOn hG (sBondSet S n Sb), μ ≠ 0 → 0 < formB (GammaS hG S n ΩD Φ.U Φ.J σ Sb μ) μ) →
        ∃ Lg : (LBond (walkSeq S n mw' hmw hC) → Mat) →L[ℂ] (LBond (walkSeq S n mw' hmw hC) → Mat),
          Lg = (restrS S n Sb).comp (Lg.comp (restrS S n Sb)) ∧ IsWalkExpansion Klog Φ Lg ∧
          (∀ μ ∈ realOn hG (sBondSet S n Sb), Lg μ ∈ realOn hG (sBondSet S n Sb)) ∧
          ∀ v ∈ realOn hG (sBondSet S n Sb), ∀ l : ℝ, 0 < l →
            GammaS hG S n ΩD Φ.U Φ.J σ Sb v = (l : ℂ) • v →
            Lg v = ((Real.log (l / γr) : ℝ) : ℂ) • v := by
  intro ωSx Klogx
  have hRS := restrS_eq (N := N) S n Sb
  have hSD : ∀ c ∈ sBondSet S n Sb, (walkSeq S n mw' hmw hC).ef (cm c) ∈ ΩD := fun c hc => by
    obtain ⟨b, hb, h⟩ := hc
    have h1 : (walkSeq S n mw' hmw hC).ef (cm c) = c.1.2.1 := BlockFormDirichlet.LayerBump.ef_initialFine _ c
    rw [h1, ← congrArg (fun p => p.2.1) h]
    exact hSb b hb
  simp only [hRS] at hKS hK'S hK₁e ⊢
  obtain ⟨bS, hfam, hKsql, hKsqS, hexp⟩ := log_core hG h28 hsep hRM hloc hCU hCI hδI hIU hγ hγr hθ hr
    (sBondSet S n Sb) hSD hK hK' hK₁ hc₁ hKl hK'l hK₁l
  refine ⟨bS, hfam, hKsql, hKsqS, fun Φ hΦ σ hσ hreal hsymm hpos => ?_⟩
  obtain ⟨h0l, h0r⟩ := restr_of_expansion _ _ (fun ι => hKS ι Φ) (hKe Φ hΦ σ hσ)
  obtain ⟨hJl, hJr⟩ := restr_of_expansion _ _ (fun ι => hK'S ι Φ) (hK'e Φ hΦ σ hσ)
  exact hexp Φ (hgood Φ hΦ) _ _ h0l h0r (comp_of_sub h0l hJl) (comp_of_sub' h0r hJr)
    (fun ν c => gammaS_mem_lieC hG S n ΩD Φ.U 0 σ Sb ν c)
    (fun ν c => gammaS_mem_lieC hG S n ΩD Φ.U Φ.J σ Sb ν c)
    (hKe Φ hΦ σ hσ) (hK'e Φ hΦ σ hσ) (fun x hx => hK₁e x hx Φ hΦ σ hσ) hreal hsymm hpos

end WalkFamilies
end CoreLean

end
