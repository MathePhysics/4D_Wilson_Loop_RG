module

public import CoreLean.AveragingCut
public import CoreLean.LB1
public import CoreLean.LB2
public import CoreLean.MW1
public import CoreLean.MW4b1

@[expose] public section

/-! # `cor:landau-block-inverse`(ii) with the supports and the first radii of the terms

BALABAN_CORE.tex, proof of `lem:minimiser-walks`(iii) (l. 10427): "the first factor of every term of the family of
`(QG_πQ^*)^{-1}` is an operator `h̄_□Γ_□h̄_□`, with the first cube `□` of the walk, whose output vanishes at the bonds `c` with
`h_□(c₋) = 0`". `cor:landau-block-inverse`(ii) with the explicit family of `perturbed_block_inverse_T`: every term is a term of
the family of `Y⁻¹` or such a term followed by a product, and its walk starts with the walk of that term (`pb_supp`); so
the outputs vanish off `□̃⁰` of the first cube, and the first radius is that of the walk of the `Y⁻¹`-term (`0` or `R_X`).
* `landau_block_inverse_ii_supp`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators
  CompressedInverse ConcretePairing

variable {N : ℕ} [NeZero N] {S : SeqDom} {ΩD : Set (Tor (ellT S.L S.mT))} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {RW : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "E" => LBond S → Mat
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "DD" => S.ef ⁻¹' ΩD
local notation "lgM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Mat)

open Classical in
/-- **`cor:landau-block-inverse`(ii) with the supports and the first radii of the terms**, on one sequence. -/
theorem landau_block_inverse_ii_supp (hG : G.LieInput) (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (β' : ℝ) {δ₀ γb : ℝ} (hδ₀ : 0 < δ₀)
    (hr1 : (S.toContSeq).r1 (1 / 4) (δ₀ / 2 ^ 18) ≤ RM) (hr2 : (S.toContSeq).r1 (1 / 4) (δ₀ / 2 ^ 18 / 2) ≤ RM)
    (hlog : 4 * Real.log S.L ≤ δ₀ / 2 ^ 18 / 2 * RM)
    {𝔔 𝔔Y : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
    (h𝔔 : ∀ q r Φ, Φ ∈ 𝔔 q r → Quad.ofPair Φ.U 0 ∈ 𝔔Y q r)
    {good : Quad S N → Prop} (hgood : ∀ Φ, good Φ → Admissible hD RW 𝔔 Set.univ Φ)
    (hQlie : ∀ Φ, good Φ → ∀ (x : F1) (c : LBond S), Qseq S (fun _ => True) lgM Φ.U (piF1 hG DD x) c ∈ G.lieC)
    {Clf θπ Cinv θΓ : ℝ} (hCinv : 0 ≤ Cinv) (hθΓ : 0 < θΓ) {IQ IP IQs IY : Type}
    {ωQ : IQ → RWalk hD RW} {bQ : IQ → ℝ} {KQ : IQ → Quad S N → F1 →L[ℂ] E}
    {ωP : IP → RWalk hD RW} {bP : IP → ℝ} {KP : IP → Quad S N → F1 →L[ℂ] F1}
    {ωQs : IQs → RWalk hD RW} {bQs : IQs → ℝ} {KQs : IQs → Quad S N → E →L[ℂ] F1}
    {ωY : IY → RWalk hD RW} {bY : IY → ℝ} {KY : IY → Quad S N → E →L[ℂ] E}
    (hQ : IsWalkFamily G (fieldKind1 β') (dataKind S) 𝔔 Clf 1 (δ₀ / 4) ωQ bQ KQ)
    (hP : IsWalkFamily G sourceKind1 (fieldKind1 β') 𝔔 θπ 1 (δ₀ / 2 ^ 18) ωP bP KP)
    (hQs : IsWalkFamily G (dataKind S) sourceKind1 𝔔 Clf 0 (δ₀ / 4) ωQs bQs KQs)
    (eQ : ∀ Φ, good Φ → IsWalkExpansion KQ Φ ((LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) lgM Φ.U)).comp (sigF1 N hD)))
    (eP : ∀ Φ, good Φ → IsWalkExpansion KP Φ (LinearMap.toContinuousLinearMap (gpiD hG DD Φ -
      SFBounds.GsD S hG (fun _ => True) lgM Φ.U 1 DD (PairConcrete.aC_ne S))))
    (eQs : ∀ Φ, good Φ → IsWalkExpansion KQs Φ
      ((LinearMap.toContinuousLinearMap (QseqStar S (fun _ => True) lgM Φ.U)).comp (sigDat N hD)))
    (hY : IsWalkFamily G (dataKind S) (dataKind S) 𝔔Y Cinv (-2) (θΓ / 8) ωY bY KY)
    (hYU : ∀ κ (Φ Φ' : Quad S N), Φ.U = Φ'.U → KY κ Φ = KY κ Φ')
    (eY : ∀ Φ, good Φ → ∃ YI : E →L[ℂ] E, IsInvOn (BlockFormDirichlet.retainedLayerBonds S ΩD) (yop S hG DD Φ.U + zsum hG γb hD) YI ∧ IsWalkExpansion KY Φ YI)
    (hpar : ∀ k : ℕ, k ≤ 3 →
      (S.toContSeq).r1 (1 / 4) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 2 ^ k) ≤ RM ∧
      (S.toContSeq).r1 (1 / 2) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 2 ^ k) ≤ RM ∧
      8 * Real.log S.L ≤ min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 2 ^ k * RM)
    (hsmall : (S.toContSeq).c1 (1 / 2) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 4) * countN2 S.L RW *
      ((S.toContSeq).c1 (1 / 4) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4)) * (S.L : ℝ) ^ 2 * countN2 S.L RW * Cinv *
        ((S.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 18 / 2) * (S.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 18) * S.L *
          countN2 S.L RW ^ 2 * Clf ^ 2 * θπ)) ≤ 1 / 2)
    {RX : ℕ} (hYs : ∀ κ Φ f (c : LBond S), cm c ∉ enl (ωY κ).first.1 0 → KY κ Φ f c = 0)
    (hYr : ∀ κ, (ωY κ).first.2 = 0 ∨ (ωY κ).first.2 = RX) :
    let δπ := δ₀ / 2 ^ 18
    let δD := min (θΓ / 8) (δπ / 4)
    let θZ := (S.toContSeq).c1 (1 / 4) (δπ / 2) * (S.toContSeq).c1 (1 / 4) δπ * S.L * countN2 S.L RW ^ 2 *
      Clf ^ 2 * θπ
    let Zop := fun Φ : Quad S N => (LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) lgM Φ.U)).comp
      ((LinearMap.toContinuousLinearMap (gpiD hG DD Φ -
        SFBounds.GsD S hG (fun _ => True) lgM Φ.U 1 DD (PairConcrete.aC_ne S))).comp
        (LinearMap.toContinuousLinearMap (QseqStar S (fun _ => True) lgM Φ.U)))
    -- (i)
    (∃ b : Trip3 ωQ ωP ωQs → ℝ,
      IsWalkFamily G (dataKind S) (dataKind S) 𝔔 θZ 2 (δπ / 4) (trip3W ωQ ωP ωQs) b (lbKZ (ωQ := ωQ) (ωP := ωP) (ωQs := ωQs) KQ KP KQs) ∧
      ∀ Φ, good Φ → IsWalkExpansion (lbKZ (ωQ := ωQ) (ωP := ωP) (ωQs := ωQs) KQ KP KQs) Φ (Zop Φ)) ∧
    -- (ii)
    ∃ b : IY ⊕ pbJP ωY (trip3W ωQ ωP ωQs) → ℝ,
      IsWalkFamily G (dataKind S) (dataKind S) 𝔔 (Cinv * (1 + (S.toContSeq).c1 (1 / 4) (δD / 4))) (-2) (δD / 8)
        (Sum.elim ωY (pbJPW ωY (trip3W ωQ ωP ωQs))) b (pbK (ωY := ωY) (ωZ := (trip3W ωQ ωP ωQs)) KY (lbKZ (ωQ := ωQ) (ωP := ωP) (ωQs := ωQs) KQ KP KQs)) ∧
      (∀ j Φ f (c : LBond S), cm c ∉ enl ((Sum.elim ωY (pbJPW ωY (trip3W ωQ ωP ωQs))) j).first.1 0 → (pbK (ωY := ωY) (ωZ := (trip3W ωQ ωP ωQs)) KY (lbKZ (ωQ := ωQ) (ωP := ωP) (ωQs := ωQs) KQ KP KQs)) j Φ f c = 0) ∧
      (∀ j, ((Sum.elim ωY (pbJPW ωY (trip3W ωQ ωP ωQs))) j).first.2 = 0 ∨ ((Sum.elim ωY (pbJPW ωY (trip3W ωQ ωP ωQs))) j).first.2 = RX) ∧
      ∀ Φ, good Φ → ∃ Inv : E →L[ℂ] E,
        IsInvOn (BlockFormDirichlet.retainedLayerBonds S ΩD) (yop S hG DD Φ.U + zsum hG γb hD + Zop Φ) Inv ∧
        IsWalkExpansion (pbK (ωY := ωY) (ωZ := (trip3W ωQ ωP ωQs)) KY (lbKZ (ωQ := ωQ) (ωP := ωP) (ωQs := ωQs) KQ KP KQs)) Φ Inv ∧
        cinv (BlockFormDirichlet.piRet hG S ΩD) (Qseq S (fun _ => True) lgM Φ.U ∘ₗ gpiD hG DD Φ ∘ₗ
          QseqStar S (fun _ => True) lgM Φ.U) = (Inv : E →ₗ[ℂ] E) * BlockFormDirichlet.piRet hG S ΩD := by
  intro δπ δD θZ Zop
  obtain ⟨⟨bZ, hZ⟩, hxZ⟩ := lb_Z h28 hsep β' hδ₀ hr1 hr2 hlog hQ hP hQs
  have hxZop : ∀ Φ, good Φ →
      IsWalkExpansion (lbKZ (ωQ := ωQ) (ωP := ωP) (ωQs := ωQs) KQ KP KQs) Φ (Zop Φ) := fun Φ hg =>
    (hxZ Φ _ _ _ (hgood Φ hg) (eQ Φ hg) (eP Φ hg) (eQs Φ hg)).of_eq
      (qgq_sig hG hD _ (gpiD hG DD Φ - SFBounds.GsD S hG (fun _ => True) lgM Φ.U 1 DD (PairConcrete.aC_ne S))
        (cinv_sub_piF1_supp hG _ _) Φ.U)
  set ωZ := trip3W ωQ ωP ωQs with hωZdef
  refine ⟨⟨bZ, hZ, hxZop⟩, ?_⟩
  obtain ⟨⟨b', hfam⟩, hx⟩ := perturbed_block_inverse_T (hD := hD) (RW := RW) (G := G) h28 hsep 𝔔 𝔔Y h𝔔 Cinv θΓ θZ (δπ / 4)
    hCinv hθΓ (by positivity) hpar hsmall ωY bY KY ωZ bZ _ hY hYU hZ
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
  obtain ⟨YI, hYI, hYIx⟩ := eY Φ hg
  obtain ⟨Inv, hInv, hInvx⟩ := hx (BlockFormDirichlet.retainedLayerBonds S ΩD) Φ (yop S hG DD Φ.U + zsum hG γb hD) YI (Zop Φ) (hgood Φ hg) hYI hYIx
    (hxZop Φ hg)
  refine ⟨Inv, hInv, hInvx, ?_⟩
  have hsplit := qgq_split hG γb hD Φ
  rw [hsplit] at hInv
  exact cinv_eq_shifted hG γb hD Φ.U DD _ (hQlie Φ hg) Inv hInv

end WalkFamilies
end CoreLean

end
