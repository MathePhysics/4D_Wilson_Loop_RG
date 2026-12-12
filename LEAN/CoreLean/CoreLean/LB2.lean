import CoreLean.LB1

/-! # `cor:landau-block-inverse` at the actual operators, on one sequence

BALABAN_CORE.tex, `cor:landau-block-inverse` (l. 10363–10377), on the torus, for one sequence: given families on `𝔔`
of `Qh²`, `G_π - G`, `Q^*h̄²` with the constants of `lem:local-units`(ii) and `lem:landau-walks`(ii), expansions of the
actual `Q`, `G_π - G`, `Q^*` at the quadruples of a predicate `good` (admissible for `𝔔`), and the family of `Y⁻¹` of
`lem:block-inverse-walks`(iv) on `𝔔_Y` (two-sided inverse of the shifted `Y + Σ𝒵`, terms depending on `𝐔` only):
(i) the products `Qh²·(G_π - G)·Q^*h̄²` form a family with `(θ_Z, 2, δ_π/4)`, an expansion of `Q(G_π - G)Q^*` (`lb_Z`);
(ii) under the conditions of `lem:perturbed-block-inverse` with `δ' = δ_π/4`, the family of that lemma
(`perturbed_block_inverse_T`) is, at every good quadruple, an expansion of a two-sided inverse `Inv` of
`Y + Σ𝒵 + Q(G_π - G)Q^* = QG_πQ^* + Σ𝒵`, and `(QG_πQ^*)^{-1} = cinv π (QG_πQ^*) = Inv∘π` (`cinv_eq_shifted`): the
proof of the core (`QG_πQ^* = Y + Q(G_π - G)Q^*`).
* `qgq_split`, `landau_block_inverse_perS`. -/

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

/-- `Y + Σ𝒵 + Q(G_π - G)Q^* = QG_πQ^* + Σ𝒵`. -/
lemma qgq_split (hG : G.LieInput) (m : ℝ) (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))
    (Φ : Quad S N) :
    yop S hG DD Φ.U + zsum hG m hD +
        (LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) lgM Φ.U)).comp
          ((LinearMap.toContinuousLinearMap (gpiD hG DD Φ -
            SFBounds.GsD S hG (fun _ => True) lgM Φ.U 1 DD (PairConcrete.aC_ne S))).comp
            (LinearMap.toContinuousLinearMap (QseqStar S (fun _ => True) lgM Φ.U))) =
      LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) lgM Φ.U ∘ₗ gpiD hG DD Φ ∘ₗ
        QseqStar S (fun _ => True) lgM Φ.U) + zsum hG m hD := by
  have key : ∀ a b c : E, a + c + (b - a) = b + c := fun a b c => by abel
  refine ContinuousLinearMap.ext fun x => ?_
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, yop_apply]
  have e2 : ((LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) lgM Φ.U)).comp
      ((LinearMap.toContinuousLinearMap (gpiD hG DD Φ -
        SFBounds.GsD S hG (fun _ => True) lgM Φ.U 1 DD (PairConcrete.aC_ne S))).comp
        (LinearMap.toContinuousLinearMap (QseqStar S (fun _ => True) lgM Φ.U)))) x =
      Qseq S (fun _ => True) lgM Φ.U (gpiD hG DD Φ (QseqStar S (fun _ => True) lgM Φ.U x)) -
        Qseq S (fun _ => True) lgM Φ.U (SFBounds.GsD S hG (fun _ => True) lgM Φ.U 1 DD (PairConcrete.aC_ne S)
          (QseqStar S (fun _ => True) lgM Φ.U x)) := by
    show Qseq S (fun _ => True) lgM Φ.U ((gpiD hG DD Φ -
      SFBounds.GsD S hG (fun _ => True) lgM Φ.U 1 DD (PairConcrete.aC_ne S)) (QseqStar S (fun _ => True) lgM Φ.U x)) = _
    rw [LinearMap.sub_apply, map_sub]
  rw [e2]
  exact key _ _ _

open Classical in
/-- **`cor:landau-block-inverse`** on one sequence, at the actual operators (see the module documentation). -/
theorem landau_block_inverse_perS (hG : G.LieInput) (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))) (β' : ℝ) {δ₀ γb : ℝ} (hδ₀ : 0 < δ₀)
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
    (eQ : ∀ Φ, good Φ → IsWalkExpansion KQ Φ (LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) lgM Φ.U)))
    (eP : ∀ Φ, good Φ → IsWalkExpansion KP Φ (LinearMap.toContinuousLinearMap (gpiD hG DD Φ -
      SFBounds.GsD S hG (fun _ => True) lgM Φ.U 1 DD (PairConcrete.aC_ne S))))
    (eQs : ∀ Φ, good Φ → IsWalkExpansion KQs Φ
      (LinearMap.toContinuousLinearMap (QseqStar S (fun _ => True) lgM Φ.U)))
    (hY : IsWalkFamily G (dataKind S) (dataKind S) 𝔔Y Cinv (-2) (θΓ / 8) ωY bY KY)
    (hYU : ∀ κ (Φ Φ' : Quad S N), Φ.U = Φ'.U → KY κ Φ = KY κ Φ')
    (eY : ∀ Φ, good Φ → ∃ YI : E →L[ℂ] E, (yop S hG DD Φ.U + zsum hG γb hD).comp YI = ContinuousLinearMap.id ℂ E ∧
      YI.comp (yop S hG DD Φ.U + zsum hG γb hD) = ContinuousLinearMap.id ℂ E ∧ IsWalkExpansion KY Φ YI)
    (hpar : ∀ k : ℕ, k ≤ 3 →
      (S.toContSeq).r1 (1 / 4) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 2 ^ k) ≤ RM ∧
      (S.toContSeq).r1 (1 / 2) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 2 ^ k) ≤ RM ∧
      8 * Real.log S.L ≤ min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 2 ^ k * RM)
    (hsmall : (S.toContSeq).c1 (1 / 2) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 4) * countN2 S.L RW *
      ((S.toContSeq).c1 (1 / 4) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4)) * (S.L : ℝ) ^ 2 * countN2 S.L RW * Cinv *
        ((S.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 18 / 2) * (S.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 18) * S.L *
          countN2 S.L RW ^ 2 * Clf ^ 2 * θπ)) ≤ 1 / 2) :
    let δπ := δ₀ / 2 ^ 18
    let δD := min (θΓ / 8) (δπ / 4)
    let θZ := (S.toContSeq).c1 (1 / 4) (δπ / 2) * (S.toContSeq).c1 (1 / 4) δπ * S.L * countN2 S.L RW ^ 2 *
      Clf ^ 2 * θπ
    let Zop := fun Φ : Quad S N => (LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) lgM Φ.U)).comp
      ((LinearMap.toContinuousLinearMap (gpiD hG DD Φ -
        SFBounds.GsD S hG (fun _ => True) lgM Φ.U 1 DD (PairConcrete.aC_ne S))).comp
        (LinearMap.toContinuousLinearMap (QseqStar S (fun _ => True) lgM Φ.U)))
    -- (i)
    (∃ (J : Type) (ω : J → RWalk hD RW) (b : J → ℝ) (K : J → Quad S N → E →L[ℂ] E),
      IsWalkFamily G (dataKind S) (dataKind S) 𝔔 θZ 2 (δπ / 4) ω b K ∧
      ∀ Φ, good Φ → IsWalkExpansion K Φ (Zop Φ)) ∧
    -- (ii)
    ∃ (J : Type) (ω : J → RWalk hD RW) (b : J → ℝ) (K : J → Quad S N → E →L[ℂ] E),
      IsWalkFamily G (dataKind S) (dataKind S) 𝔔 (Cinv * (1 + (S.toContSeq).c1 (1 / 4) (δD / 4))) (-2) (δD / 8)
        ω b K ∧
      ∀ Φ, good Φ → ∃ Inv : E →L[ℂ] E,
        (yop S hG DD Φ.U + zsum hG γb hD + Zop Φ).comp Inv = ContinuousLinearMap.id ℂ E ∧
        Inv.comp (yop S hG DD Φ.U + zsum hG γb hD + Zop Φ) = ContinuousLinearMap.id ℂ E ∧
        IsWalkExpansion K Φ Inv ∧
        cinv (piFun hG (LBond S)) (Qseq S (fun _ => True) lgM Φ.U ∘ₗ gpiD hG DD Φ ∘ₗ
          QseqStar S (fun _ => True) lgM Φ.U) = (Inv : E →ₗ[ℂ] E) * piFun hG (LBond S) := by
  intro δπ δD θZ Zop
  obtain ⟨ωZ, -, ⟨bZ, hZ⟩, hxZ⟩ := lb_Z h28 hsep β' hδ₀ hr1 hr2 hlog hQ hP hQs
  refine ⟨⟨_, ωZ, bZ, _, hZ, fun Φ hg => hxZ Φ _ _ _ (hgood Φ hg) (eQ Φ hg) (eP Φ hg) (eQs Φ hg)⟩, ?_⟩
  obtain ⟨ω', -, ⟨b', hfam⟩, hx⟩ := perturbed_block_inverse_T (hD := hD) (RW := RW) (G := G) h28 hsep 𝔔 𝔔Y h𝔔 Cinv θΓ θZ (δπ / 4)
    hCinv hθΓ (by positivity) hpar hsmall ωY bY KY ωZ bZ _ hY hYU hZ
  refine ⟨_, ω', b', _, hfam, fun Φ hg => ?_⟩
  obtain ⟨YI, hYI1, hYI2, hYIx⟩ := eY Φ hg
  obtain ⟨Inv, h1, h2, hInvx⟩ := hx Φ (yop S hG DD Φ.U + zsum hG γb hD) YI (Zop Φ) (hgood Φ hg) hYI1 hYI2 hYIx
    (hxZ Φ _ _ _ (hgood Φ hg) (eQ Φ hg) (eP Φ hg) (eQs Φ hg))
  refine ⟨Inv, h1, h2, hInvx, ?_⟩
  have hsplit := qgq_split hG γb hD Φ
  rw [hsplit] at h1 h2
  exact cinv_eq_shifted hG γb hD Φ.U DD _ (hQlie Φ hg) Inv h1 h2

end WalkFamilies
end CoreLean

end
