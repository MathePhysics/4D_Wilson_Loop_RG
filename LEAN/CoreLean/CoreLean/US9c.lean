module

public import CoreLean.US9b
public import CoreLean.UnitInverseFinB
public import CoreLean.PresLieBase

@[expose] public section

/-! # `lem:unit-second-entry`, US9c: part (ii) on one sequence

BALABAN_CORE.tex, proof of `lem:unit-second-entry`, (ii): the products of the families of `𝒞^T_□` and `𝒞^U_□` with the
union of the family of `a_n²1_{𝖻(𝒪)}((QG₁Q^*)^{-1} - Y^{-1})π1_{𝖻(𝒪)}` and of the terms of the current, with the
restrictions `1_S`, form a family `(C, 0, δ/4)`, which at a good quadruple is an expansion of
`Γ_S(𝐔, 𝐉) - Γ_S(𝐔, 0)` (`gammaJ_family`, `gammaS_diff_T`); "its entries are at most ... and the test of Schur gives a
norm of at most `4√N N_𝒟 Cγ c_1(½, 2δ_I)`" (`gammaS_norm_le`, `sbond_row`).
* `second_ii_core`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge

open scoped Classical

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

/-- **An operator followed by `π` and `1_S` is an operator of data**: its values lie in `𝔤^c`. -/
lemma presLie_restrS_projD (S : SeqDom) (n : ℕ) (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)))
    (T : (LBond (walkSeq S n mw hmw hC) → Mat) →L[ℂ] (LBond (walkSeq S n mw hmw hC) → Mat)) :
    PresLie G (((restrS S n Sb).comp (projD hG (walkSeq S n mw hmw hC))).comp T) := fun f _ c => by
  show restrS S n Sb (projD hG (walkSeq S n mw hmw hC) (T f)) c ∈ G.lieC
  rw [restrS_eq]
  erw [restr_apply]
  split_ifs
  · exact proj_mem hG _
  · exact (G.lieCSubmodule hG).zero_mem

/-- **Part (ii) on one sequence**: the family of `Γ_S(𝐔, 𝐉) - Γ_S(𝐔, 0)`, its restrictions, its expansion, and the
test of Schur. -/
theorem second_ii_core (S : SeqDom) {n : ℕ} (hn : n < S.k) (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR
      (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) {RW : ℕ}
    (h28 : 28 ≤ (walkSeq S n mw hmw hC).L)
    (hsep : 27 * ((20 + 2 * RW) * (walkSeq S n mw hmw hC).L) ≤ (walkSeq S n mw hmw hC).R)
    (hRMT : 2 * ((walkSeq S n mw hmw hC).L : ℝ) ≤
      (((walkSeq S n mw hmw hC).R * (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM : ℕ) : ℝ))
    (hRM1 : (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R *
      (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM)
    {𝔔 : DomFamily (S := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) (N := N)} {δ BT BJ BU BI : ℝ} (hδ : 0 < δ)
    (hr1 : ((walkSeq S n mw hmw hC).toContSeq).r1 (1 / 4) δ ≤
      (((walkSeq S n mw hmw hC).R * (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM : ℕ) : ℝ))
    (hr2 : ((walkSeq S n mw hmw hC).toContSeq).r1 (1 / 4) (δ / 2) ≤
      (((walkSeq S n mw hmw hC).R * (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM : ℕ) : ℝ))
    (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) {ωT ωK ωU : DCube hD → RWalk hD RW}
    (hT : IsWalkFamily G (dataKind (walkSeq S n mw hmw hC)) (dataKind (walkSeq S n mw hmw hC)) 𝔔 BT 0 δ ωT
      (fun _ => BT) (fun q Φ => (hMul (hsq hD q.1)).comp (chatT S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n))))
    (hU : IsWalkFamily G (dataKind (walkSeq S n mw hmw hC)) (dataKind (walkSeq S n mw hmw hC)) 𝔔 BU 0 δ ωU
      (fun _ => BU) (fun q Φ => (hMul (hsq hD q.1)).comp (chat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n))))
    {J : Type} {ωI : J → RWalk hD RW} {bI : J → ℝ}
    {KI : J → Quad (walkSeq S n mw hmw hC) N →
      (LBond (walkSeq S n mw hmw hC) → Mat) →L[ℂ] (LBond (walkSeq S n mw hmw hC) → Mat)}
    (hI : IsWalkFamily G (dataKind (walkSeq S n mw hmw hC)) (dataKind (walkSeq S n mw hmw hC)) 𝔔 BI (-2) δ ωI bI KI)
    {IJ : Type} {ωJ : IJ → RWalk hD RW} {bJ : IJ → ℝ}
    {KJ : IJ → Quad (walkSeq S n mw hmw hC) N →
      (LBond (walkSeq S n mw hmw hC) → Mat) →L[ℂ] (LBond (walkSeq S n mw hmw hC) → Mat)}
    (hJ : IsWalkFamily G (dataKind (walkSeq S n mw hmw hC)) (dataKind (walkSeq S n mw hmw hC)) 𝔔 BJ 0 δ ωJ bJ KJ) 
    (hBT : 0 ≤ BT) (hBU : 0 ≤ BU) (hBI : 0 ≤ BI) (hBJ : 0 ≤ BJ) (hr3 : ((walkSeq S n mw hmw hC).toContSeq).r1 (1 / 2) (2 * (δ / 2 / 2)) ≤
      (((walkSeq S n mw hmw hC).R * (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM : ℕ) : ℝ))
    (hSb : Sb ⊆ bStarO S n) (m : ℝ) (P : Quad (walkSeq S n mw hmw hC) N → Prop)
    (hP : ∀ Φ, P Φ → Admissible hD RW 𝔔 Set.univ Φ)
    (Inv₁ Inv₀ : Quad (walkSeq S n mw hmw hC) N → (LBond (walkSeq S n mw hmw hC) → Mat) →L[ℂ] (LBond (walkSeq S n mw hmw hC) → Mat))
    (hd : ∀ Φ, P Φ → dirichletG1 hG Set.univ Φ.U Φ.J = g1D hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) Φ)
    (hQ : ∀ Φ, P Φ → ∀ (x : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))) (c : LBond (walkSeq S n mw hmw hC)),
      Qseq (walkSeq S n mw hmw hC) (fun _ => True) logM Φ.U (piF1 hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) x) c ∈ G.lieC)
    (h₁ : ∀ Φ, P Φ → (Inv₁ Φ).comp (LinearMap.toContinuousLinearMap (Qseq (walkSeq S n mw hmw hC) (fun _ => True) logM Φ.U ∘ₗ
      g1D hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) Φ ∘ₗ QseqStar (walkSeq S n mw hmw hC) (fun _ => True) logM Φ.U) + zsum hG m hD) = ContinuousLinearMap.id ℂ _)
    (h₀ : ∀ Φ, P Φ → (Inv₀ Φ).comp (yop (walkSeq S n mw hmw hC) hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) Φ.U + zsum hG m hD) = ContinuousLinearMap.id ℂ _)
    (hc : ∀ Φ, P Φ → cinv (piFun hG (LBond (walkSeq S n mw hmw hC))) (Qseq (walkSeq S n mw hmw hC) (fun _ => True) logM Φ.U ∘ₗ g1D hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) Φ ∘ₗ
      QseqStar (walkSeq S n mw hmw hC) (fun _ => True) logM Φ.U) =
        ((Inv₁ Φ : (LBond (walkSeq S n mw hmw hC) → Mat) →L[ℂ] (LBond (walkSeq S n mw hmw hC) → Mat)) : (LBond (walkSeq S n mw hmw hC) → Mat) →ₗ[ℂ] (LBond (walkSeq S n mw hmw hC) → Mat)) *
          piFun hG (LBond (walkSeq S n mw hmw hC)))
    (hIe : ∀ Φ, P Φ → IsWalkExpansion KI Φ (Inv₁ Φ - Inv₀ Φ))
    (hJe : ∀ Φ, P Φ → IsWalkExpansion KJ Φ (jop S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n)
      (Inv₁ Φ (Qseq (walkSeq S n mw hmw hC) (fun _ => True) logM Φ.U (g1D hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) Φ Φ.J))))) :
    let C := (2 + Real.sqrt N) * 1 *
      (((walkSeq S n mw hmw hC).toContSeq).c1 (1 / 4) (δ / 2) * countN2 (walkSeq S n mw hmw hC).L RW * BT *
        (((walkSeq S n mw hmw hC).toContSeq).c1 (1 / 4) δ * countN2 (walkSeq S n mw hmw hC).L RW *
          ((S.L : ℝ) ^ 2 * (2 + Real.sqrt N) * BI + BJ) * BU))
    -- the family: the products `1_Sπ·𝒞^T_□·𝒦_ι·𝒞^U_□'·1_S` along the linked triples
    let I := ProdIdx ωT (prodW (Sum.elim ωI ωJ) ωU)
    let ω := prodW ωT (prodW (Sum.elim ωI ωJ) ωU)
    let fT := fun ι : I => ι.1.1
    let fM := fun ι : I => ι.1.2.1.1
    let fU := fun ι : I => ι.1.2.1.2
    let Kf : I → Quad (walkSeq S n mw hmw hC) N → (LBond (walkSeq S n mw hmw hC) → Mat) →L[ℂ]
        (LBond (walkSeq S n mw hmw hC) → Mat) := (fun (ι : I) (Φ' : Quad (walkSeq S n mw hmw hC) N) => ((restrS S n Sb).comp (projD hG (walkSeq S n mw hmw hC))).comp
        ((((hMul (hsq hD (fT ι).1)).comp (chatT S n (RetainedUnit.Vq (hS S) S.mT S.k Φ'.U n))).comp
          ((Sum.elim (fun (j : _) (Φ'' : Quad (walkSeq S n mw hmw hC) N) =>
              ((((sp S.L S.k n) ^ 2 : ℝ) : ℂ) • restrS S n (bO S n)).comp
                ((KI j Φ'').comp ((projD hG (walkSeq S n mw hmw hC)).comp (restrS S n (bO S n))))) KJ (fM ι) Φ').comp
            ((hMul (hsq hD (fU ι).1)).comp (chat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ'.U n))))).comp
          (restrS S n Sb)))
    ∃ b : I → ℝ,
      IsWalkFamily G (dataKind (walkSeq S n mw hmw hC)) (dataKind (walkSeq S n mw hmw hC)) 𝔔 C 0 (δ / 2 / 2) ω b Kf ∧
      (∀ ι Φ, (restrS S n Sb).comp (Kf ι Φ) = Kf ι Φ ∧ (Kf ι Φ).comp (restrS S n Sb) = Kf ι Φ) ∧
      (∀ ι Φ, PresLie G (Kf ι Φ)) ∧
      ∀ Φ, P Φ → ∀ {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n),
        σ.Vref = RetainedUnit.Vq (hS S) S.mT S.k Φ.U n → σ.cset = Finset.univ.filter (· ∈ cO S n) →
        (∀ b ∈ bStarO S n, b ∈ σ.bStar) →
        IsWalkExpansion Kf Φ (GammaS hG S n (Set.univ : Set (Tor (ellT S.L S.mT))) Φ.U Φ.J σ Sb -
          GammaS hG S n (Set.univ : Set (Tor (ellT S.L S.mT))) Φ.U 0 σ Sb) ∧
        ‖GammaS hG S n (Set.univ : Set (Tor (ellT S.L S.mT))) Φ.U Φ.J σ Sb -
          GammaS hG S n (Set.univ : Set (Tor (ellT S.L S.mT))) Φ.U 0 σ Sb‖ ≤
          countND RW * C * (4 * ((walkSeq S n mw hmw hC).toContSeq).c1 (1 / 2) (2 * (δ / 2 / 2))) := by
  intro C I ω fT fM fU Kf
  obtain ⟨b, -, hfam, hexp⟩ :=
    gammaJ_family hG S hn mw hmw hC hD h28 hsep hRMT hRM1 hδ hr1 hr2 Sb (ωK := ωT) hT hU hI hJ
  have keyL : ∀ (P B : (LBond (oldSeq S n) → Mat) →L[ℂ] (LBond (oldSeq S n) → Mat)),
      (restrS (N := N) S n Sb).comp (((restrS S n Sb).comp P).comp B) = ((restrS S n Sb).comp P).comp B :=
    fun P B => by rw [← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc, restrS_idem]
  have keyR : ∀ (A M : (LBond (oldSeq S n) → Mat) →L[ℂ] (LBond (oldSeq S n) → Mat)),
      (A.comp (M.comp (restrS (N := N) S n Sb))).comp (restrS S n Sb) = A.comp (M.comp (restrS S n Sb)) :=
    fun A M => by simp only [ContinuousLinearMap.comp_assoc, restrS_idem]
  have hKS : ∀ ι Φ', (restrS (N := N) S n Sb).comp (Kf ι Φ') = Kf ι Φ' ∧
      (Kf ι Φ').comp (restrS (N := N) S n Sb) = Kf ι Φ' := fun ι Φ' => ⟨keyL _ _, keyR _ _⟩
  refine ⟨_, hfam, hKS, fun ι Φ' => presLie_restrS_projD hG S n mw hmw hC Sb _,
    fun Φ hΦ rM σ hV hcs hbs => ?_⟩
  have hD' := gammaS_diff_T hG mw hmw hC hn m hD Φ (hd Φ hΦ) (hQ Φ hΦ) (Inv₁ Φ) (Inv₀ Φ) (h₁ Φ hΦ) (h₀ Φ hΦ)
    (hc Φ hΦ) σ hV hcs hbs hSb
  have he : IsWalkExpansion Kf Φ (GammaS hG S n (Set.univ : Set (Tor (ellT S.L S.mT))) Φ.U Φ.J σ Sb - GammaS hG S n (Set.univ : Set (Tor (ellT S.L S.mT))) Φ.U 0 σ Sb) := by
    rw [hD']
    exact hexp Φ (hP Φ hΦ) _ _ (hIe Φ hΦ) (hJe Φ hΦ)
  refine ⟨he, ?_⟩
  have hΓl' : (restrS (N := N) S n Sb).comp (GammaS hG S n (Set.univ : Set (Tor (ellT S.L S.mT))) Φ.U Φ.J σ Sb - GammaS hG S n (Set.univ : Set (Tor (ellT S.L S.mT))) Φ.U 0 σ Sb) = (GammaS hG S n (Set.univ : Set (Tor (ellT S.L S.mT))) Φ.U Φ.J σ Sb - GammaS hG S n (Set.univ : Set (Tor (ellT S.L S.mT))) Φ.U 0 σ Sb) := by
    refine ContinuousLinearMap.ext fun f => ?_
    have h1 := (he f).mapL (restrS (N := N) S n Sb)
    have e : (fun ι => restrS (N := N) S n Sb (Kf ι Φ f)) = fun ι => Kf ι Φ f :=
      funext fun ι => DFunLike.congr_fun (hKS ι Φ).1 f
    rw [e] at h1
    exact h1.unique (he f)
  have hΓr' : (GammaS hG S n (Set.univ : Set (Tor (ellT S.L S.mT))) Φ.U Φ.J σ Sb - GammaS hG S n (Set.univ : Set (Tor (ellT S.L S.mT))) Φ.U 0 σ Sb).comp (restrS (N := N) S n Sb) = (GammaS hG S n (Set.univ : Set (Tor (ellT S.L S.mT))) Φ.U Φ.J σ Sb - GammaS hG S n (Set.univ : Set (Tor (ellT S.L S.mT))) Φ.U 0 σ Sb) := by
    refine ContinuousLinearMap.ext fun f => ?_
    have h1 := he (restrS (N := N) S n Sb f)
    have e : (fun ι => Kf ι Φ (restrS (N := N) S n Sb f)) = fun ι => Kf ι Φ f :=
      funext fun ι => DFunLike.congr_fun (hKS ι Φ).2 f
    rw [e] at h1
    exact h1.unique (he f)
  rw [restrS_eq] at hΓl' hΓr'
  have hc14 := c1_pos (walkSeq S n mw hmw hC) (α := 1 / 4) (δ := δ / 2) (by norm_num) (by positivity)
  have hc14' := c1_pos (walkSeq S n mw hmw hC) (α := 1 / 4) (δ := δ) (by norm_num) hδ
  have hN2 : 0 ≤ countN2 (walkSeq S n mw hmw hC).L RW := by unfold countN2; positivity
  have hC0 : 0 ≤ C := by positivity
  exact gammaS_norm_le hsep hC0 (by positivity) hfam Φ (hP Φ hΦ) (GammaS hG S n (Set.univ : Set (Tor (ellT S.L S.mT))) Φ.U Φ.J σ Sb - GammaS hG S n (Set.univ : Set (Tor (ellT S.L S.mT))) Φ.U 0 σ Sb) he
    (sBondSet S n Sb) hΓl' hΓr'
    (Crow := 4 * ((walkSeq S n mw hmw hC).toContSeq).c1 (1 / 2) (2 * (δ / 2 / 2)))
    (by have := c1_pos (walkSeq S n mw hmw hC) (α := 1 / 2) (δ := 2 * (δ / 2 / 2)) (by norm_num) (by positivity); positivity)
    (fun c hc => sbond_row S n (walkSeq S n mw hmw hC) rfl hRM1 (sBondSet S n Sb)
      (fun c hc => by obtain ⟨b, -, hbc⟩ := hc; rw [← hbc]) (by positivity) hr3 c hc)


end WalkFamilies
end CoreLean

end
