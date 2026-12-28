module

public import CoreLean.UnitFormGammaFamily
public import CoreLean.WalkEnds0

@[expose] public section

/-! # `lem:unit-second-entry`, US9a: the family of `Γ_S(𝐔, 𝐉) - Γ_S(𝐔, 0)` as a triple product

BALABAN_CORE.tex, proof of `lem:unit-second-entry`, (ii): "`Γ_S(𝐔, 𝐉) - Γ_S(𝐔, 0) = 1_SC^TδK C1_S` with
`δK := a_n²1_{𝖻(𝒪)}((QG₁Q^*)^{-1} - Y^{-1})1_{𝖻(𝒪)} + 𝒥` ... The union of the families of the last two steps is a family
of `δK` with the exponent `0` and a constant `Cγ`, and its products with the families of `𝒞^T_□` and `𝒞^U_□` of the
proof of Lemma `unit-form-walks`, with the restrictions `1_S`, form by Lemma `walk-calculus`(ii) a family with the
exponent `0` and a constant `Cγ`". As `gamma_family`, with the middle factor the union of
`a_n²1_{𝖻(𝒪)}𝒳_κπ1_{𝖻(𝒪)}` (`inv_layer_family`, `(𝒳_κ)` a family of exponent `-2`) and a family `(𝒥_κ)` of exponent
`0`; at an admissible quadruple at which `(𝒳_κ)` and `(𝒥_κ)` expand `X` and `J`, the products expand
`1_Sπ ∘ Ĉ^T(a_n²1_{𝖻(𝒪)}Xπ1_{𝖻(𝒪)} + J)Ĉ ∘ 1_S`.
* `gammaJ_family`. -/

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

/-- **The family of `Γ_S(𝐔, 𝐉) - Γ_S(𝐔, 0)`** in the form `1_Sπ ∘ 𝒞^T_□(a_n²1_{𝖻(𝒪)}𝒳_κπ1_{𝖻(𝒪)} ∪ 𝒥_κ)𝒞^U_□ ∘ 1_S`. -/
theorem gammaJ_family (S : SeqDom) {n : ℕ} (hn : n < S.k) (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD)
    [Fact (S.IsWide ΩD)] {RW : ℕ}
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
    -- the bonds of `𝖻(𝒪)` start in `Ω_D`
    (hbO : StepInDomain S n ΩD)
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
    (hJ : IsWalkFamily G (dataKind (walkSeq S n mw hmw hC)) (dataKind (walkSeq S n mw hmw hC)) 𝔔 BJ 0 δ ωJ bJ KJ) :
    let KM := Sum.elim (fun (j : J) (Φ : Quad (walkSeq S n mw hmw hC) N) =>
        ((((sp S.L S.k n) ^ 2 : ℝ) : ℂ) • restrS S n (bO S n)).comp
          ((KI j Φ).comp ((projD hG (walkSeq S n mw hmw hC)).comp (restrS S n (bO S n)))))
      KJ
    let C := (2 + Real.sqrt N) * 1 *
      (((walkSeq S n mw hmw hC).toContSeq).c1 (1 / 4) (δ / 2) * countN2 (walkSeq S n mw hmw hC).L RW * BT *
        (((walkSeq S n mw hmw hC).toContSeq).c1 (1 / 4) δ * countN2 (walkSeq S n mw hmw hC).L RW *
          ((S.L : ℝ) ^ 2 * (2 + Real.sqrt N) * BI + BJ) * BU))
    -- the family: the products `𝒞^T_□·𝒦_ι·𝒞^U_□'` along the linked triples
    let I := ProdIdx ωT (prodW (Sum.elim ωI ωJ) ωU)
    let ω := prodW ωT (prodW (Sum.elim ωI ωJ) ωU)
    let fT := fun ι : I => ι.1.1
    let fM := fun ι : I => ι.1.2.1.1
    let fU := fun ι : I => ι.1.2.1.2
    ∃ b : I → ℝ,
      (∀ ι, (ω ι).cubes = (ωT (fT ι)).cubes ++ ((Sum.elim ωI ωJ (fM ι)).cubes ++ (ωU (fU ι)).cubes)) ∧
      IsWalkFamily G (dataKind (walkSeq S n mw hmw hC)) (dataKind (walkSeq S n mw hmw hC)) 𝔔 C 0 (δ / 2 / 2) ω b
        (fun ι Φ => ((restrS S n Sb).comp (projD hG (walkSeq S n mw hmw hC))).comp
          ((((hMul (hsq hD (fT ι).1)).comp (chatT S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n))).comp
            ((KM (fM ι) Φ).comp ((hMul (hsq hD (fU ι).1)).comp
              (chat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n))))).comp (restrS S n Sb))) ∧
      ∀ (Φ : Quad (walkSeq S n mw hmw hC) N), Admissible hD RW 𝔔 Set.univ Φ →
        ∀ Xop Jop : (LBond (walkSeq S n mw hmw hC) → Mat) →L[ℂ] (LBond (walkSeq S n mw hmw hC) → Mat),
        IsWalkExpansion KI Φ Xop → IsWalkExpansion KJ Φ Jop →
        IsWalkExpansion
          (fun (ι : I) (Φ' : Quad (walkSeq S n mw hmw hC) N) =>
            ((restrS S n Sb).comp (projD hG (walkSeq S n mw hmw hC))).comp
            ((((hMul (hsq hD (fT ι).1)).comp (chatT S n (RetainedUnit.Vq (hS S) S.mT S.k Φ'.U n))).comp
              ((KM (fM ι) Φ').comp ((hMul (hsq hD (fU ι).1)).comp
                (chat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ'.U n))))).comp (restrS S n Sb)))
          Φ (((restrS S n Sb).comp (projD hG (walkSeq S n mw hmw hC))).comp
            (((chatT S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n)).comp
              (((show (LBond (walkSeq S n mw hmw hC) → Mat) →L[ℂ] (LBond (walkSeq S n mw hmw hC) → Mat) from
                  (((((sp S.L S.k n) ^ 2 : ℝ) : ℂ) • restrS S n (bO S n)).comp
                  (Xop.comp ((projD hG (walkSeq S n mw hmw hC)).comp (restrS S n (bO S n)))))) + Jop).comp
                (chat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n)))).comp (restrS S n Sb))) := by
  intro KM C I ω fT fM fU
  have hIn := inv_layer_family hG S mw hmw hC hRMT hRM1 hI
  have hMid := hIn.sumElim hJ
  obtain ⟨b, hcub, hfam, hexp⟩ := triple_family G h28 hsep hδ hr1 hr2 hT hMid hU
  have hpi : (0 : ℝ) ≤ 2 + Real.sqrt N := by positivity
  have hp0 : piProj hG (0 : Mat) = 0 := by simpa using proj_smul hG 0 (0 : Mat)
  have restrS_apply' : ∀ (f : LBond (walkSeq S n mw hmw hC) → Mat) (c : LBond (walkSeq S n mw hmw hC)),
      restrS S n Sb f c = if ∃ b ∈ Sb,
        ((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.1 then f c else 0 :=
    fun f c => WalkFamilies.restrS_apply (S := S) (n := n) Sb f c
  have hdiag := walkFamily_diag hfam ((restrS S n Sb).comp (projD hG (walkSeq S n mw hmw hC))) (restrS S n Sb)
    hpi zero_le_one 0 ?_ ?_ ?_ ?_ ?_
  · refine ⟨_, hcub, hdiag, ?_⟩
    intro Φ hΦ Xop Jop hXe hJe
    -- a bond of the layers with the base point outside `Ω_D` carries no bond of `𝖻(𝒪)`
    have hoff : ∀ c : LBond (walkSeq S n mw hmw hC), (walkSeq S n mw hmw hC).ef (WalkFamilies.cm c) ∉ ΩD → ¬ FromBO S n c := by
      rintro c hc' ⟨b, hb, hbc⟩
      refine hc' ?_
      have e : (walkSeq S n mw hmw hC).ef (WalkFamilies.cm c) = c.1.2.1 := LayerBump.ef_initialFine _ c
      rw [e, ← congrArg (fun p => p.2.1) hbc]
      exact (hbO b hb).1
    have hTe := hsq_expansion hD (fun Φ' : Quad (walkSeq S n mw hmw hC) N =>
      chatT S n (RetainedUnit.Vq (hS S) S.mT S.k Φ'.U n)) Φ fun f c hc' => chatT_of_not hn _ f (hoff c hc')
    have hUe := hsq_expansion hD (fun Φ' : Quad (walkSeq S n mw hmw hC) N =>
      chat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ'.U n)) Φ fun f c hc' => liftFL_of_not (hoff c hc') _
    have hIe := walkExpansion_diag hXe ((((sp S.L S.k n) ^ 2 : ℝ) : ℂ) • restrS S n (bO S n))
      ((projD hG (walkSeq S n mw hmw hC)).comp (restrS S n (bO S n)))
    have h3 := hexp Φ _ _ _ hΦ hTe (IsWalkExpansion.sum hIe hJe) hUe
    have h4 := walkExpansion_diag h3 ((restrS S n Sb).comp (projD hG (walkSeq S n mw hmw hC))) (restrS S n Sb)
    exact h4
  · -- the left factor `1_Sπ`: `‖πX‖ ≤ (2 + √N)‖X‖`
    intro g c
    rw [zpow_zero, mul_one]
    show ‖restrS S n Sb (projD hG (walkSeq S n mw hmw hC) g) c‖ ≤ _
    rw [restrS_apply']
    split_ifs
    · exact norm_piProj_le hG (g c)
    · rw [norm_zero]
      positivity
  · -- the right factor `1_S`
    intro f c
    show ‖restrS S n Sb f c‖ ≤ 1 * ‖f c‖
    rw [restrS_apply', one_mul]
    split_ifs
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _
  · intro X f
    funext c
    show restrS S n Sb ((dataKind (walkSeq S n mw hmw hC)).rest X f) c =
      if LayerBump.initialFine (walkSeq S n mw hmw hC) c ∈ X then restrS S n Sb f c else 0
    rw [restrS_apply', restrS_apply']
    show (if _ then (if LayerBump.initialFine (walkSeq S n mw hmw hC) c ∈ X then f c else 0) else 0) = _
    split_ifs <;> rfl
  · intro u hu g
    funext c
    show restrS S n Sb (projD hG (walkSeq S n mw hmw hC) ((dataKind (walkSeq S n mw hmw hC)).act u g)) c =
      Ad (u (LayerBump.initialFine (walkSeq S n mw hmw hC) c))
        (restrS S n Sb (projD hG (walkSeq S n mw hmw hC) g) c)
    rw [restrS_apply', restrS_apply']
    split_ifs
    · exact piProj_Ad hG (hu _) _
    · simp [Ad]
  · intro u hu f
    funext c
    show restrS S n Sb ((dataKind (walkSeq S n mw hmw hC)).act u f) c =
      Ad (u (LayerBump.initialFine (walkSeq S n mw hmw hC) c)) (restrS S n Sb f c)
    rw [restrS_apply', restrS_apply']
    split_ifs
    · rfl
    · simp [Ad]


end WalkFamilies
end CoreLean

end
