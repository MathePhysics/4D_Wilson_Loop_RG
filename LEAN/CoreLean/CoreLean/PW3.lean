module

public import CoreLean.PW2

@[expose] public section

/-! # `lem:projection-walks` for one sequence

BALABAN_CORE.tex, proof of `lem:projection-walks` (l. 10075–10079), for one sequence on the torus: the family of `G'`
(`lem:scalar-walk-expansion`, of `G_a`, composed with `π` on the right, `G' = G_aπ`), the family of `C`
(`lem:scalar-block-inverse-walks`, followed by `P_𝐁`, `famC_src`), and the families of `Q'h²`, `Q'^*h²`, `D_𝐔h²`,
`D^*_𝐔h²` of `lem:local-units`(ii) (`Q'h²` into sources, since `Q'` takes values on `𝐁`; `Q'^*h²` from sources) are
families on `𝔔_u(c_u) = 𝔔_w(c_u)` at one rate `δ`, and `pw_products` gives the families of `P` and `D_𝐔PD^*_𝐔`; at the
quadruples where the factors are expansions and `P = (G_aπ)Q'^*CQ'(G_aπ)` (`PsD_eq_good`) these are expansions of `P`
and of `D_𝐔PD^*_𝐔`.
* `expOn_univ`, `pw_seq`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SmallFieldBlocks
  SmallFieldDecay SFBounds CompressedInverse WalkIdentities ConcretePairing

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM}
  {hR : 12 * S.L ≤ S.R} {hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))} {RW : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "DD" => S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "cl" => LinearMap.toContinuousLinearMap

omit [NeZero N] in
/-- An expansion on the inputs supported in `Ω_D = 𝕋` is an expansion. -/
lemma expOn_univ {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] {κ : ObjKind (N := N) (S := S) E₁} (hκ : ∀ f, κ.rest DD f = f) {I : Type*}
    {K : I → Quad S N → E₁ →L[ℂ] E₂} {Φ : Quad S N} {Kop : E₁ →L[ℂ] E₂}
    (h : IsWalkExpansionOn κ DD K Φ Kop) : IsWalkExpansion K Φ Kop := fun f => h f (hκ f)

omit [NeZero N] in
lemma field_rest_univ (β : ℝ) (f : Fine → Mat) : (fieldKind (N := N) (S := S) β).rest DD f = f := by
  funext x; simp [fieldKind]

omit [NeZero N] in
lemma field1_rest_univ (β : ℝ) (f : F1) : (fieldKind1 (N := N) (S := S) β).rest DD f = f := by
  funext μ x; simp [fieldKind1]

omit [NeZero N] in
lemma pt_rest_univ (f : Fine → Mat) : (pointDataKind (N := N) (S := S)).rest DD f = f := by
  funext x; simp [pointDataKind]

/-- **`lem:projection-walks` for one sequence.** -/
theorem pw_seq (β : ℝ) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {cu δ : ℝ} (hδ : 0 < δ)
    (hr : ∀ k : ℕ, k ≤ 5 → (S.toContSeq).r1 (1 / 4) (δ / 2 ^ k) ≤ RM ∧ 8 * Real.log S.L ≤ δ / 2 ^ k * RM)
    (P : Quad S N → Prop) (hPa : ∀ Φ, P Φ → Admissible hD RW (Qu (hM := hM) (hR := hR) (N := N) G cu) Set.univ Φ)
    (hPg : ∀ Φ, P Φ → (∀ μ x, Φ.U μ x ∈ G.complexified) ∧
      (∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S Φ.U y x ∈ G.complexified) ∧
      IsUnit (DeltaC S Φ.U))
    {BG cwG δG : ℝ} {IG : Type} {ωG : IG → RWalk hD RW} {bG : IG → ℝ}
    {KG : IG → Quad S N → (Fine → Mat) →L[ℂ] (Fine → Mat)}
    (hG0 : IsWalkFamily G sourceKind (fieldKind β) (Qw (hM := hM) (hR := hR) (N := N) G cwG) BG 1 δG ωG bG KG)
    (hcG : cu ≤ cwG) (hδG : δ ≤ δG) (hxG : ∀ Φ, P Φ → IsWalkExpansion KG Φ (cl (Gaop Φ.U)))
    {BC cwC δC : ℝ} {IC : Type} {ωC : IC → RWalk hD RW} {bC : IC → ℝ}
    {KC : IC → Quad S N → (Fine → Mat) →L[ℂ] (Fine → Mat)}
    (hC0 : IsWalkFamily G pointDataKind pointDataKind (Qw (hM := hM) (hR := hR) (N := N) G cwC) BC (-4) δC ωC bC KC)
    (hcC : cu ≤ cwC) (hδC : δ ≤ δC) (hxC : ∀ Φ, P Φ → IsWalkExpansion KC Φ (cl (blockSiteInverse hG S DD Φ.U)))
    {ccube Clf : ℝ} (hcL : cu ≤ ccube) {bD bDs bQ bQs : DCube hD → ℝ}
    (hDf : IsWalkFamily G (fieldKind β) sourceKind1 (Qu (hM := hM) (hR := hR) (N := N) G ccube) Clf 0 δ
      (walkZ hD RW) bD (fun q Φ => cl (D0L (PairConcrete.aC S) Φ.U ∘ₗ hmulL (fun x => hWDir S hM hR hD q.1 x ^ 2))))
    (hxD : ∀ Φ, Admissible hD RW (Qu (hM := hM) (hR := hR) (N := N) G ccube) Set.univ Φ →
      IsWalkExpansionOn (fieldKind β) DD
        (fun (q : DCube hD) Φ => cl (D0L (PairConcrete.aC S) Φ.U ∘ₗ hmulL (fun x => hWDir S hM hR hD q.1 x ^ 2))) Φ
        (cl (D0L (PairConcrete.aC S) Φ.U)))
    (hDsf : IsWalkFamily G (fieldKind1 β) sourceKind (Qu (hM := hM) (hR := hR) (N := N) G ccube) Clf 0 δ
      (walkZ hD RW) bDs (fun q Φ => cl (Ds1L (PairConcrete.aC S) Φ.U ∘ₗ HL (fun x => hWDir S hM hR hD q.1 x ^ 2))))
    (hxDs : ∀ Φ, Admissible hD RW (Qu (hM := hM) (hR := hR) (N := N) G ccube) Set.univ Φ →
      IsWalkExpansionOn (fieldKind1 β) DD
        (fun (q : DCube hD) Φ => cl (Ds1L (PairConcrete.aC S) Φ.U ∘ₗ HL (fun x => hWDir S hM hR hD q.1 x ^ 2))) Φ
        (cl (Ds1L (PairConcrete.aC S) Φ.U)))
    (hQf : IsWalkFamily G (fieldKind β) pointDataKind (Qu (hM := hM) (hR := hR) (N := N) G ccube) Clf 1 δ
      (walkZ hD RW) bQ (fun q Φ => cl (Qd S Φ.U * hmulL (fun x => hWDir S hM hR hD q.1 x ^ 2))))
    (hxQ : ∀ Φ, Admissible hD RW (Qu (hM := hM) (hR := hR) (N := N) G ccube) Set.univ Φ →
      IsWalkExpansionOn (fieldKind β) DD
        (fun (q : DCube hD) Φ => cl (Qd S Φ.U * hmulL (fun x => hWDir S hM hR hD q.1 x ^ 2))) Φ (cl (Qd S Φ.U)))
    (hQsf : IsWalkFamily G pointDataKind sourceKind (Qu (hM := hM) (hR := hR) (N := N) G ccube) Clf 0 δ
      (walkZ hD RW) bQs (fun q Φ => cl (Qsd S Φ.U * hmulL (fun x => hWDir S hM hR hD q.1 x ^ 2))))
    (hxQs : ∀ Φ, Admissible hD RW (Qu (hM := hM) (hR := hR) (N := N) G ccube) Set.univ Φ →
      IsWalkExpansionOn pointDataKind DD
        (fun (q : DCube hD) Φ => cl (Qsd S Φ.U * hmulL (fun x => hWDir S hM hR hD q.1 x ^ 2))) Φ
        (cl (Qsd S Φ.U))) :
    let c := fun k : ℕ => (S.toContSeq).c1 (1 / 4) (δ / 2 ^ k) * countN2 S.L RW
    let CP := c 3 * (S.L : ℝ) ^ 2 * (Real.sqrt N * BG) * (c 2 * (S.L : ℝ) ^ 2 * Clf * (c 1 * (S.L : ℝ) ^ 2 * BC *
      (c 0 * (S.L : ℝ) * Clf * (Real.sqrt N * BG))))
    let CDPD := c 5 * (S.L : ℝ) * Clf * (c 4 * CP * Clf)
    (∃ b : ProdIdx ωG (prodW (walkZ hD RW) (prodW ωC (prodW (walkZ hD RW) ωG))) → ℝ,
      IsWalkFamily G sourceKind (fieldKind β) (Qu (hM := hM) (hR := hR) (N := N) G cu) CP (-1) (δ / 2 ^ 4)
        (pwPW ωG ωC) b (pwPK hG KG KC) ∧
      ∀ Φ, P Φ → IsWalkExpansion (pwPK hG (ωG := ωG) (ωC := ωC) KG KC) Φ
        (cl (PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD))) ∧
    ∃ b : ProdIdx (walkZ hD RW) (prodW (pwPW ωG ωC) (walkZ hD RW)) → ℝ,
      IsWalkFamily G (fieldKind1 β) sourceKind1 (Qu (hM := hM) (hR := hR) (N := N) G cu) CDPD (-1) (δ / 2 ^ 6)
        (pwDW ωG ωC) b (pwDK hG KG KC) ∧
      ∀ Φ, P Φ → IsWalkExpansion (pwDK hG (ωG := ωG) (ωC := ωC) KG KC) Φ (cl (D0L (PairConcrete.aC S) Φ.U ∘ₗ
        PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD ∘ₗ Ds1L (PairConcrete.aC S) Φ.U)) := by
  intro c CP CDPD
  -- the factors on `𝔔_w(c_u)`
  have fG := ((hG0.mono (Qw_mono G hcG)).mono_rate sourceKind_nonneg hδG).comp_right (piL hG S)
    (Real.sqrt_nonneg _) (pi_blk hG) (pi_rest hG) (pi_act hG)
  have fQ := (hQf.mono (Qw_mono G hcL)).src_out (fun q Φ f x hx => by
    show Qd S Φ.U _ x = 0
    exact Qd_vanish Φ.U _ hx)
  have fC := famC_src hC0 hcC hδC
  have fQs := (hQsf.mono (Qw_mono G hcL)).src_in
  have fD := hDf.mono (Qw_mono G hcL)
  have fDs := hDsf.mono (Qw_mono G hcL)
  obtain ⟨⟨b1, h1, x1⟩, b2, h2, x2⟩ :=
    pw_products (𝔔 := Qw (hM := hM) (hR := hR) (N := N) G cu) β hsep hδ hr fG fQ fC fQs fD fDs
  have hadmL : ∀ Φ, P Φ → Admissible hD RW (Qu (hM := hM) (hR := hR) (N := N) G ccube) Set.univ Φ :=
    fun Φ hΦ => admissible_Qw_mono hcL (hPa Φ hΦ)
  have hop : ∀ Φ, P Φ → cl (PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD) =
      ((cl (Gaop Φ.U)).comp (piL hG S)).comp ((cl (Qsd S Φ.U)).comp ((cl (blockSiteInverse hG S DD Φ.U)).comp
        ((cl (Qd S Φ.U)).comp ((cl (Gaop Φ.U)).comp (piL hG S))))) := fun Φ hΦ => by
    obtain ⟨hUc, hWS, hΔ⟩ := hPg Φ hΦ
    refine ContinuousLinearMap.ext fun v => ?_
    rw [LinearMap.coe_toContinuousLinearMap', PsD_eq_good hG Φ.U hUc hWS hΔ]
    rfl
  refine ⟨⟨b1, h1, fun Φ hΦ => ?_⟩, b2, h2, fun Φ hΦ => ?_⟩
  · rw [hop Φ hΦ]
    exact x1 Φ (hPa Φ hΦ) _ _ _ _ ((hxG Φ hΦ).comp_right (piL hG S))
      (expOn_univ (field_rest_univ β) (hxQ Φ (hadmL Φ hΦ))) (expC_src hG (hxC Φ hΦ))
      (expOn_univ pt_rest_univ (hxQs Φ (hadmL Φ hΦ)))
  · have e : cl (D0L (PairConcrete.aC S) Φ.U ∘ₗ PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD ∘ₗ
        Ds1L (PairConcrete.aC S) Φ.U) = (cl (D0L (PairConcrete.aC S) Φ.U)).comp
          ((cl (PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD)).comp
            (cl (Ds1L (PairConcrete.aC S) Φ.U))) := by
      ext v; rfl
    rw [e, hop Φ hΦ]
    exact x2 Φ (hPa Φ hΦ) _ _ _ _ _ _ ((hxG Φ hΦ).comp_right (piL hG S))
      (expOn_univ (field_rest_univ β) (hxQ Φ (hadmL Φ hΦ))) (expC_src hG (hxC Φ hΦ))
      (expOn_univ pt_rest_univ (hxQs Φ (hadmL Φ hΦ))) (expOn_univ (field_rest_univ β) (hxD Φ (hadmL Φ hΦ)))
      (expOn_univ (field1_rest_univ β) (hxDs Φ (hadmL Φ hΦ)))

end WalkFamilies
end CoreLean

end
