import CoreLean.P3V1

/-! # `thm:unit-lattice`(v), P3V2: (a) and (b) from the families of the lemmata

On one sequence: the family of `Γ_S(𝐔, 0)` of `lem:unit-form-walks` (on `𝔔_Γ ⊇ 𝔔_{ΓX}`, `(C_U, 0, δ_U)`) and the family
of `Γ_S(𝐔, 𝐉) − Γ_S(𝐔, 0)` of `lem:unit-second-entry`(ii) (`(C_I γ, 0, δ_I)`) together form a family of `Γ_S(𝐔, 𝐉)`
(`IsWalkFamily.sum`, `IsWalkExpansion.sum`); (b) is `lem:unit-second-entry`(iii). Both are moved to a common constant
`B` and rate `δ`.
* `ulv_combine`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **(a) and (b) of `thm:unit-lattice`(v) on one sequence.** -/
theorem ulv_combine {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) (n mw' : ℕ) (hmw : mw' ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw')
    {hM : 12 ≤ (walkSeq S n mw' hmw hC).L ^ (walkSeq S n mw' hmw hC).mM}
    {hR : 12 * (walkSeq S n mw' hmw hC).L ≤ (walkSeq S n mw' hmw hC).R}
    (hD : GridDirichlet (walkSeq S n mw' hmw hC) hM hR
      (Set.univ : Set (Tor (ellT (walkSeq S n mw' hmw hC).L (walkSeq S n mw' hmw hC).mT))))
    (RW : ℕ) (rM aw : ℝ) (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)))
    (𝔔 𝔔F : DomFamily (S := walkSeq S n mw' hmw hC) (hM := hM) (hR := hR) (N := N))
    (hsub : ∀ q r Φ, Φ ∈ 𝔔 q r → Φ ∈ 𝔔F q r)
    {B δ CU δU CD δI CK γr : ℝ} (hCU : 0 ≤ CU) (hCD : 0 ≤ CD) (hB1 : CU + CD ≤ B) (hB2 : CK ≤ B)
    (hδ1 : δ ≤ δU) (hδ2 : δ ≤ δI)
    {IF : Type} {ωF : IF → RWalk hD RW} {bF : IF → ℝ} {KF : IF → Quad (walkSeq S n mw' hmw hC) N →
      (LBond (walkSeq S n mw' hmw hC) → Mat) →L[ℂ] (LBond (walkSeq S n mw' hmw hC) → Mat)}
    (hfamF : IsWalkFamily G (dataKind (walkSeq S n mw' hmw hC)) (dataKind (walkSeq S n mw' hmw hC)) 𝔔F CU 0 δU
      ωF bF KF)
    (hexpF : ∀ Φ : Quad (walkSeq S n mw' hmw hC) N, Admissible hD RW 𝔔F Set.univ Φ →
      WalkConfig G (walkSeq S n mw' hmw hC) Set.univ aw Φ.U →
      (∃ σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n, σ.Vref = Vq (hS S) S.mT S.k Φ.U n ∧
        (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) ∧ (∀ b, b ∈ σ.bset ↔ b ∈ bOext S n)) ∧
      ∀ σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n, (σ.Vref = Vq (hS S) S.mT S.k Φ.U n ∧
        (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) ∧ (∀ b, b ∈ σ.bset ↔ b ∈ bOext S n)) →
        IsWalkExpansion KF Φ (GammaS hG S n Set.univ Φ.U 0 σ Sb))
    {ID : Type} {ωD : ID → RWalk hD RW} {bD : ID → ℝ} {KD : ID → Quad (walkSeq S n mw' hmw hC) N →
      (LBond (walkSeq S n mw' hmw hC) → Mat) →L[ℂ] (LBond (walkSeq S n mw' hmw hC) → Mat)}
    (hfamD : IsWalkFamily G (dataKind (walkSeq S n mw' hmw hC)) (dataKind (walkSeq S n mw' hmw hC)) 𝔔 CD 0 δI
      ωD bD KD)
    (hexpD : ∀ Φ : Quad (walkSeq S n mw' hmw hC) N, (Admissible hD RW 𝔔 Set.univ Φ ∧
      WalkConfig G (walkSeq S n mw' hmw hC) Set.univ aw Φ.U ∧
      (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ ∀ x, Φ.ψ x ∈ G.lieC) →
      ∀ σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n, (σ.Vref = Vq (hS S) S.mT S.k Φ.U n ∧
        (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) ∧ (∀ b, b ∈ σ.bset ↔ b ∈ bOext S n)) →
        IsWalkExpansion KD Φ (GammaS hG S n Set.univ Φ.U Φ.J σ Sb - GammaS hG S n Set.univ Φ.U 0 σ Sb))
    {IK : Type} {ωK : IK → RWalk hD RW} {bK : IK → ℝ} {K : ℝ → IK → Quad (walkSeq S n mw' hmw hC) N →
      (LBond (walkSeq S n mw' hmw hC) → Mat) →L[ℂ] (LBond (walkSeq S n mw' hmw hC) → Mat)}
    (hfamK : ∀ x ∈ Set.Icc (0 : ℝ) γr, IsWalkFamily G (dataKind (walkSeq S n mw' hmw hC))
      (dataKind (walkSeq S n mw' hmw hC)) 𝔔 CK 0 δI ωK bK (K x))
    (hcontK : ∀ ι Φ, ContinuousOn (fun x => K x ι Φ) (Set.Icc 0 γr))
    (hInvK : ∀ x ∈ Set.Icc (0 : ℝ) γr, ∀ Φ : Quad (walkSeq S n mw' hmw hC) N,
      (Admissible hD RW 𝔔 Set.univ Φ ∧ WalkConfig G (walkSeq S n mw' hmw hC) Set.univ aw Φ.U ∧
        (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ ∀ x, Φ.ψ x ∈ G.lieC) →
      ∀ σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n, (σ.Vref = Vq (hS S) S.mT S.k Φ.U n ∧
        (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) ∧ (∀ b, b ∈ σ.bset ↔ b ∈ bOext S n)) →
        ∃ Inv : (LBond (walkSeq S n mw' hmw hC) → Mat) →L[ℂ] (LBond (walkSeq S n mw' hmw hC) → Mat),
          Inv = (restrS (N := N) S n Sb).comp (Inv.comp (restrS (N := N) S n Sb)) ∧
          (∀ μ : LBond (walkSeq S n mw' hmw hC) → Mat, (∀ c, μ c ∈ G.lieC) → (∀ c, Inv μ c ∈ G.lieC) ∧
            ((x : ℂ) • restrS (N := N) S n Sb + GammaS hG S n Set.univ Φ.U Φ.J σ Sb) (Inv μ) =
              restrS (N := N) S n Sb μ ∧
            Inv (((x : ℂ) • restrS (N := N) S n Sb + GammaS hG S n Set.univ Φ.U Φ.J σ Sb) μ) =
              restrS (N := N) S n Sb μ) ∧
          IsWalkExpansion (K x) Φ Inv) :
    (∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ)
        (K : I → Quad (walkSeq S n mw' hmw hC) N → (LBond (walkSeq S n mw' hmw hC) → Mat) →L[ℂ]
          (LBond (walkSeq S n mw' hmw hC) → Mat)),
      IsWalkFamily G (dataKind (walkSeq S n mw' hmw hC)) (dataKind (walkSeq S n mw' hmw hC)) 𝔔 B 0 δ ω b K ∧
      ∀ Φ : Quad (walkSeq S n mw' hmw hC) N, (Admissible hD RW 𝔔 Set.univ Φ ∧
        WalkConfig G (walkSeq S n mw' hmw hC) Set.univ aw Φ.U ∧
        (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ ∀ x, Φ.ψ x ∈ G.lieC) →
        (∃ σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n, σ.Vref = Vq (hS S) S.mT S.k Φ.U n ∧
          (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) ∧ (∀ b, b ∈ σ.bset ↔ b ∈ bOext S n)) ∧
        ∀ σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n, (σ.Vref = Vq (hS S) S.mT S.k Φ.U n ∧
          (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) ∧ (∀ b, b ∈ σ.bset ↔ b ∈ bOext S n)) →
          IsWalkExpansion K Φ (GammaS hG S n Set.univ Φ.U Φ.J σ Sb)) ∧
    (∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ)
        (K : ℝ → I → Quad (walkSeq S n mw' hmw hC) N → (LBond (walkSeq S n mw' hmw hC) → Mat) →L[ℂ]
          (LBond (walkSeq S n mw' hmw hC) → Mat)),
      (∀ x ∈ Set.Icc (0 : ℝ) γr, IsWalkFamily G (dataKind (walkSeq S n mw' hmw hC))
        (dataKind (walkSeq S n mw' hmw hC)) 𝔔 B 0 δ ω b (K x)) ∧
      (∀ ι Φ, ContinuousOn (fun x => K x ι Φ) (Set.Icc 0 γr)) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) γr, ∀ Φ : Quad (walkSeq S n mw' hmw hC) N,
        (Admissible hD RW 𝔔 Set.univ Φ ∧ WalkConfig G (walkSeq S n mw' hmw hC) Set.univ aw Φ.U ∧
          (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ ∀ x, Φ.ψ x ∈ G.lieC) →
        ∀ σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n, (σ.Vref = Vq (hS S) S.mT S.k Φ.U n ∧
          (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) ∧ (∀ b, b ∈ σ.bset ↔ b ∈ bOext S n)) →
          ∃ Inv : (LBond (walkSeq S n mw' hmw hC) → Mat) →L[ℂ] (LBond (walkSeq S n mw' hmw hC) → Mat),
            Inv = (restrS (N := N) S n Sb).comp (Inv.comp (restrS (N := N) S n Sb)) ∧
            (∀ μ : LBond (walkSeq S n mw' hmw hC) → Mat, (∀ c, μ c ∈ G.lieC) → (∀ c, Inv μ c ∈ G.lieC) ∧
              ((x : ℂ) • restrS (N := N) S n Sb + GammaS hG S n Set.univ Φ.U Φ.J σ Sb) (Inv μ) =
                restrS (N := N) S n Sb μ ∧
              Inv (((x : ℂ) • restrS (N := N) S n Sb + GammaS hG S n Set.univ Φ.U Φ.J σ Sb) μ) =
                restrS (N := N) S n Sb μ) ∧
            IsWalkExpansion (K x) Φ Inv) := by
  have dk := dataKind_isBlockNorm (N := N) (walkSeq S n mw' hmw hC) (L_le_RM hR)
  have hF' := ((hfamF.mono_dom hsub).mono_rate dk.nonneg hδ1)
  have hD' := hfamD.mono_rate dk.nonneg hδ2
  refine ⟨⟨_, _, _, _, ((hF'.sum hD').mono_const hB1), fun Φ hgood => ⟨(hexpF Φ (hgood.1.of_sub hsub) hgood.2.1).1,
    fun σ hσ => ?_⟩⟩, ⟨IK, ωK, bK, K, fun x hx => ((hfamK x hx).mono_rate dk.nonneg hδ2).mono_const hB2, hcontK,
    hInvK⟩⟩
  have h := IsWalkExpansion.sum ((hexpF Φ (hgood.1.of_sub hsub) hgood.2.1).2 σ hσ) (hexpD Φ hgood σ hσ)
  exact IsWalkExpansion.of_eq h (by abel)

end WalkFamilies
end CoreLean

end
