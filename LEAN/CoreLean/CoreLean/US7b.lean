module

public import CoreLean.US7a

@[expose] public section

/-! # `lem:unit-second-entry`, US7b: the family of `(QFQ^*)^{-1}` with the supports and the first radii

BALABAN_CORE.tex, proof of `lem:unit-second-entry`, "The inverse of the block form" and "The transpose of `H₁` on the
second entry": `landau_block_inverse_ii_supp` (LB3) for the compressed inverse `F = cinv π X` of any `X` in place of
`G_π`, with a family of `Q(F - G)Q^*` (exponent `2`) as the input: `lem:perturbed-block-inverse` gives a family of the
two-sided inverse `Inv` of `Y + Σ𝒵 + Q(F - G)Q^* = QFQ^* + Σ𝒵` (`qfq_split`) whose terms vanish at the bonds `c` with
`c₋ ∉ □̃⁰` of the first cube `□` of their walks and whose first radius is that of a term of the family of `Y^{-1}`
(`pb_supp`); and the compressed inverse is `Inv∘π` (`cinv_eq_shifted`). With `F = G₁` this is the family of
`(QG₁Q^*)^{-1}` from which the family `(𝒯^{(1)}_κ)` of `𝔰 ↦ (QG₁Q^*)^{-1}QG₁f_𝔰` is formed by `minimiser_walks_iii`.
* `block_inverse_supp_X`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators
  CompressedInverse ConcretePairing

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {RW : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "E" => LBond S → Mat
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "DD" => S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "lgM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Mat)

open Classical in
/-- **The family of `(QFQ^*)^{-1}`, `F = cinv π X`, with the supports and the first radii of its terms**, on one
sequence, from a family of `Q(F - G)Q^*`. -/
theorem block_inverse_supp_X (hG : G.LieInput) (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))) {γb : ℝ}
    {𝔔 𝔔Y : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
    (h𝔔 : ∀ q r Φ, Φ ∈ 𝔔 q r → Quad.ofPair Φ.U 0 ∈ 𝔔Y q r)
    {good : Quad S N → Prop} (hgood : ∀ Φ, good Φ → Admissible hD RW 𝔔 Set.univ Φ)
    (hQlie : ∀ Φ, good Φ → ∀ (x : F1) (c : LBond S), Qseq S (fun _ => True) lgM Φ.U (piF1 hG DD x) c ∈ G.lieC)
    (X : Quad S N → Module.End ℂ F1) {Cinv θΓ θZ δZ : ℝ} (hCinv : 0 ≤ Cinv) (hθΓ : 0 < θΓ) (hδZ : 0 < δZ)
    {IZ IY : Type} {ωZ : IZ → RWalk hD RW} {bZ : IZ → ℝ} {KZ : IZ → Quad S N → E →L[ℂ] E}
    {ωY : IY → RWalk hD RW} {bY : IY → ℝ} {KY : IY → Quad S N → E →L[ℂ] E}
    (hZ : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 θZ 2 δZ ωZ bZ KZ)
    (eZ : ∀ Φ, good Φ → IsWalkExpansion KZ Φ
      ((LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) lgM Φ.U)).comp
        ((LinearMap.toContinuousLinearMap
          (cinv (piF1 hG DD) (X Φ) - SFBounds.GsD S hG (fun _ => True) lgM Φ.U 1 DD (PairConcrete.aC_ne S))).comp
          (LinearMap.toContinuousLinearMap (QseqStar S (fun _ => True) lgM Φ.U)))))
    (hY : IsWalkFamily G (dataKind S) (dataKind S) 𝔔Y Cinv (-2) (θΓ / 8) ωY bY KY)
    (hYU : ∀ κ (Φ Φ' : Quad S N), Φ.U = Φ'.U → KY κ Φ = KY κ Φ')
    (eY : ∀ Φ, good Φ → ∃ YI : E →L[ℂ] E, (yop S hG DD Φ.U + zsum hG γb hD).comp YI = ContinuousLinearMap.id ℂ E ∧
      YI.comp (yop S hG DD Φ.U + zsum hG γb hD) = ContinuousLinearMap.id ℂ E ∧ IsWalkExpansion KY Φ YI)
    (hpar : ∀ k : ℕ, k ≤ 3 →
      (S.toContSeq).r1 (1 / 4) (min (θΓ / 8) δZ / 2 ^ k) ≤ RM ∧
      (S.toContSeq).r1 (1 / 2) (min (θΓ / 8) δZ / 2 ^ k) ≤ RM ∧
      8 * Real.log S.L ≤ min (θΓ / 8) δZ / 2 ^ k * RM)
    (hsmall : (S.toContSeq).c1 (1 / 2) (min (θΓ / 8) δZ / 4) * countN2 S.L RW *
      ((S.toContSeq).c1 (1 / 4) (min (θΓ / 8) δZ) * (S.L : ℝ) ^ 2 * countN2 S.L RW * Cinv * θZ) ≤ 1 / 2)
    {RX : ℕ} (hYs : ∀ κ Φ f (c : LBond S), cm c ∉ enl (ωY κ).first.1 0 → KY κ Φ f c = 0)
    (hYr : ∀ κ, (ωY κ).first.2 = 0 ∨ (ωY κ).first.2 = RX) :
    let δD := min (θΓ / 8) δZ
    ∃ b : IY ⊕ pbJP ωY ωZ → ℝ,
      IsWalkFamily G (dataKind S) (dataKind S) 𝔔 (Cinv * (1 + (S.toContSeq).c1 (1 / 4) (δD / 4))) (-2) (δD / 8)
        (Sum.elim ωY (pbJPW ωY ωZ)) b (pbK (ωY := ωY) (ωZ := ωZ) KY KZ) ∧
      (∀ j Φ f (c : LBond S), cm c ∉ enl ((Sum.elim ωY (pbJPW ωY ωZ)) j).first.1 0 → (pbK (ωY := ωY) (ωZ := ωZ) KY KZ) j Φ f c = 0) ∧
      (∀ j, ((Sum.elim ωY (pbJPW ωY ωZ)) j).first.2 = 0 ∨ ((Sum.elim ωY (pbJPW ωY ωZ)) j).first.2 = RX) ∧
      ∀ Φ, good Φ → ∃ Inv : E →L[ℂ] E,
        (LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) lgM Φ.U ∘ₗ cinv (piF1 hG DD) (X Φ) ∘ₗ
          QseqStar S (fun _ => True) lgM Φ.U) + zsum hG γb hD).comp Inv = ContinuousLinearMap.id ℂ E ∧
        Inv.comp (LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) lgM Φ.U ∘ₗ cinv (piF1 hG DD) (X Φ) ∘ₗ
          QseqStar S (fun _ => True) lgM Φ.U) + zsum hG γb hD) = ContinuousLinearMap.id ℂ E ∧
        IsWalkExpansion (pbK (ωY := ωY) (ωZ := ωZ) KY KZ) Φ Inv ∧
        cinv (piFun hG (LBond S)) (Qseq S (fun _ => True) lgM Φ.U ∘ₗ cinv (piF1 hG DD) (X Φ) ∘ₗ
          QseqStar S (fun _ => True) lgM Φ.U) = (Inv : E →ₗ[ℂ] E) * piFun hG (LBond S) := by
  intro δD
  obtain ⟨⟨b', hfam⟩, hx⟩ := perturbed_block_inverse_T (hD := hD) (RW := RW) (G := G) h28 hsep 𝔔 𝔔Y h𝔔
    Cinv θΓ θZ δZ hCinv hθΓ hδZ hpar hsmall ωY bY KY ωZ bZ KZ hY hYU hZ
  set ω' := Sum.elim ωY (pbJPW ωY ωZ) with hω'def
  have hc' : ∀ i, (ω' i).cubes = Sum.elim (fun κ => (ωY κ).cubes)
      (fun w => (ωY w.1.1).cubes ++ (w.1.2.map fun t => (ωZ t.1.1).cubes ++ (ωY t.1.2).cubes).flatten) i := by
    rintro (κ | w) <;> rfl
  have hfirst : ∀ i, (ω' i).first.2 = 0 ∨ (ω' i).first.2 = RX := by
    rintro (κ | w)
    · have h : (ω' (Sum.inl κ)).first = (ωY κ).first := by
        unfold RWalk.first
        simp only [hc' (Sum.inl κ), Sum.elim_inl]
      rw [h]; exact hYr κ
    · rw [CoreLean.WalkFamilies.rw_first_app (hc' (Sum.inr w))]; exact hYr _
  refine ⟨b', hfam, pb_supp hYs (fun w => hc' (Sum.inr w)) (fun κ => hc' (Sum.inl κ)), hfirst,
    fun Φ hg => ?_⟩
  obtain ⟨YI, hYI1, hYI2, hYIx⟩ := eY Φ hg
  obtain ⟨Inv, h1, h2, hInvx⟩ := hx Φ (yop S hG DD Φ.U + zsum hG γb hD) YI _ (hgood Φ hg) hYI1 hYI2 hYIx (eZ Φ hg)
  have hsplit := qfq_split hG γb hD Φ.U (cinv (piF1 hG DD) (X Φ))
  rw [hsplit] at h1 h2
  exact ⟨Inv, h1, h2, hInvx, cinv_eq_shifted hG γb hD Φ.U DD _ (hQlie Φ hg) Inv h1 h2⟩

end WalkFamilies
end CoreLean

end
