module

public import CoreLean.SRAsm
public import CoreLean.USE2

@[expose] public section

/-! # `lem:square-root-walks` on one walk sequence

`square_root_walks_perS`: in the setting of `lem:unit-second-entry` on one walk sequence `T`, with the family of
`lem:unit-form-walks`(i) of `Γ_S(𝐔, 0)` (constants `(C_U, 0, δ_U)`), the family of `lem:unit-second-entry`(ii) of
`Γ_S(𝐔, 𝐉) - Γ_S(𝐔, 0)` (constants `(C_Iγ, 0, δ_I)`), and the family of `lem:unit-second-entry`(iii) of
`(x + Γ_S(𝐔, 𝐉))^{-1}`, `x ∈ [0, γ_r]` (constants `(2C^U_inv, 0, δ_I)`), each with its terms reading and writing on
`S` and expanding its operator at the quadruples of the statement (`good`, `goodσ`), and under the conditions
`2c₁(½, ½δ_U)N''C_U ≤ γ_r` (the second number in the definition of `γ_r`), `c₁(½, ¼δ_I)N''θ_J ≤ ½`,
`27M ≥ r₁(¼, ¼δ_I)`, `δ_I ≤ ½δ_U`, `γ_r ≥ 1`: there is a family with `(C_{1/2}, 0, ⅛δ_I)` whose outputs vanish off
`S` and which reads its inputs on `S`, and at every such quadruple at which `Γ_S(𝐔, 𝐉)` is symmetric and positive
definite on the `𝔤`-valued functions on `S` it is an expansion of `Γ_S(𝐔, 𝐉)^{-1/2}` there (`square_root_core`).
The relations `1_SΓ = Γ = Γ1_S` follow from those of the terms, and `Γ_S` takes values in `𝔤^c` (`gammaS_mem_lieC`).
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

omit [NeZero N] in
lemma comp_of_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {R A B : E →L[ℂ] E}
    (h1 : R.comp A = A) (h2 : R.comp (B - A) = B - A) : R.comp B = B := by
  rw [ContinuousLinearMap.comp_sub, h1, sub_left_inj] at h2
  exact h2

omit [NeZero N] in
lemma comp_of_sub' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {R A B : E →L[ℂ] E}
    (h1 : A.comp R = A) (h2 : (B - A).comp R = B - A) : B.comp R = B := by
  rw [ContinuousLinearMap.sub_comp, h1, sub_left_inj] at h2
  exact h2

open Classical in
/-- **`lem:square-root-walks`** (core l. 10880) on one walk sequence (see the module documentation). -/
theorem square_root_walks_perS {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {n mw' : ℕ}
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
        IsWalkExpansion (K₁ x) Φ Inv) :
    let ωS := Sum.elim ω₁ (lfW hD ω ω')
    let Ksq := fun (l : J₁ ⊕ lfIdx hD ω ω') (Φ : Quad (walkSeq S n mw' hmw hC) N) => (restrBonds (sBondSet S n Sb)).comp
      ((Sum.elim (fun j Φ => ∫ x in Ioc 0 γr, ((sqWeight x : ℝ) : ℂ) • K₁ x j Φ)
        (fun j Φ => ∫ x in Ioc 0 (1 / γr), ((sqWeight x : ℝ) : ℂ) •
          lfK hD (sBondSet S n Sb) ω K ω' K' x j Φ) l Φ).comp (restrBonds (sBondSet S n Sb)))
    ∃ bS : J₁ ⊕ lfIdx hD ω ω' → ℝ,
      IsWalkFamily G (dataKind (walkSeq S n mw' hmw hC)) (dataKind (walkSeq S n mw' hmw hC)) 𝔔X
        (4 / Real.pi * γr ^ (1 / 2 : ℝ) * CinvU + 2 / Real.pi * γr ^ (-(1 / 2 : ℝ)) *
          ((1 + 2 * CU) * (1 + 2 * ((walkSeq S n mw' hmw hC).toContSeq).c1 (1 / 4) (δI / 4) *
            countN2 (walkSeq S n mw' hmw hC).L RW *
            (((walkSeq S n mw' hmw hC).toContSeq).c1 (1 / 4) δI * countN2 (walkSeq S n mw' hmw hC).L RW * CIγ *
              (1 + 2 * CU))))) 0 (δI / 8) ωS bS Ksq ∧
      (∀ l Φ, (restrS S n Sb).comp (Ksq l Φ) = Ksq l Φ ∧ (Ksq l Φ).comp (restrS S n Sb) = Ksq l Φ) ∧
      ∀ Φ, good Φ → ∀ σ, goodσ Φ σ →
        (∀ μ ∈ realOn hG (sBondSet S n Sb), ∀ c, GammaS hG S n ΩD Φ.U Φ.J σ Sb μ c ∈ G.lie) →
        (∀ μ ∈ realOn hG (sBondSet S n Sb), ∀ ν ∈ realOn hG (sBondSet S n Sb),
          formB (GammaS hG S n ΩD Φ.U Φ.J σ Sb μ) ν = formB μ (GammaS hG S n ΩD Φ.U Φ.J σ Sb ν)) →
        (∀ μ ∈ realOn hG (sBondSet S n Sb), μ ≠ 0 → 0 < formB (GammaS hG S n ΩD Φ.U Φ.J σ Sb μ) μ) →
        ∃ Sq : (LBond (walkSeq S n mw' hmw hC) → Mat) →L[ℂ] (LBond (walkSeq S n mw' hmw hC) → Mat),
          Sq = (restrS S n Sb).comp (Sq.comp (restrS S n Sb)) ∧ IsWalkExpansion Ksq Φ Sq ∧
          ∀ μ ∈ realOn hG (sBondSet S n Sb), Sq μ ∈ realOn hG (sBondSet S n Sb) ∧
            Sq (Sq (GammaS hG S n ΩD Φ.U Φ.J σ Sb μ)) = μ ∧
            Sq (GammaS hG S n ΩD Φ.U Φ.J σ Sb μ) = GammaS hG S n ΩD Φ.U Φ.J σ Sb (Sq μ) ∧
            (∀ ν ∈ realOn hG (sBondSet S n Sb), formB (Sq μ) ν = formB μ (Sq ν)) ∧
            (μ ≠ 0 → 0 < formB (Sq μ) μ) := by
  intro ωSx Ksqx
  have hRS := restrS_eq (N := N) S n Sb
  have hSD : ∀ c ∈ sBondSet S n Sb, (walkSeq S n mw' hmw hC).ef (cm c) ∈ ΩD := fun c hc => by
    obtain ⟨b, hb, h⟩ := hc
    have h1 : (walkSeq S n mw' hmw hC).ef (cm c) = c.1.2.1 := BlockFormDirichlet.LayerBump.ef_initialFine _ c
    rw [h1, ← congrArg (fun p => p.2.1) h]
    exact hSb b hb
  simp only [hRS] at hKS hK'S hK₁e ⊢
  obtain ⟨bS, hfam, hKsqS, hexp⟩ := square_root_core hG h28 hsep hRM hloc hCU hCI hδI hIU hγ hγr hθ hr
    (sBondSet S n Sb) hSD hK hK' hK₁ hc₁
  refine ⟨bS, hfam, hKsqS, fun Φ hΦ σ hσ hreal hsymm hpos => ?_⟩
  obtain ⟨h0l, h0r⟩ := restr_of_expansion _ _ (fun ι => hKS ι Φ) (hKe Φ hΦ σ hσ)
  obtain ⟨hJl, hJr⟩ := restr_of_expansion _ _ (fun ι => hK'S ι Φ) (hK'e Φ hΦ σ hσ)
  exact hexp Φ (hgood Φ hΦ) _ _ h0l h0r (comp_of_sub h0l hJl) (comp_of_sub' h0r hJr)
    (fun ν c => gammaS_mem_lieC hG S n ΩD Φ.U 0 σ Sb ν c)
    (fun ν c => gammaS_mem_lieC hG S n ΩD Φ.U Φ.J σ Sb ν c)
    (hKe Φ hΦ σ hσ) (hK'e Φ hΦ σ hσ) (fun x hx => hK₁e x hx Φ hΦ σ hσ) hreal hsymm hpos

end WalkFamilies
end CoreLean

end
