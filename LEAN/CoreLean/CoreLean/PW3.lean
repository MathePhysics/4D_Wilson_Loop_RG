module

public import CoreLean.AveragingCut
public import CoreLean.SBW64
public import CoreLean.PW1
public import CoreLean.PW2

@[expose] public section

/-! # `lem:projection-walks` for one sequence

BALABAN_CORE.tex, proof of `lem:projection-walks` (l. 10075–10079), for one sequence on a wide Dirichlet domain `Ω_D`: the family of `G'`
(`lem:scalar-walk-expansion`, of `G_a`, composed with `π` on the right, `G' = G_aπ`), the family of `C`
(`lem:scalar-block-inverse-walks`, followed by `P_𝐁`, `famC_src`), and the families of `Q'h²`, `Q'^*h²`, `D_𝐔h²`,
`D^*_𝐔h²` of `lem:local-units`(ii) (`Q'h²` into sources, since `Q'` takes values on `𝐁`; `Q'^*h²` from sources) are
families on `𝔔_u(c_u) = 𝔔_w(c_u)` at one rate `δ`, and `pw_products` gives the families of `P` and `D_𝐔PD^*_𝐔`; at the
quadruples where the factors are expansions and `P = (G_aπ)Q'^*CQ'(G_aπ)` (`PsD_eq_good`) these are expansions of `P`
and of `D_𝐔PD^*_𝐔`.
* `gaop_piL_off`, `gaop_piL_cut`, `blockSiteInverse_off_domain`, `pw_seq`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SmallFieldBlocks
  SmallFieldDecay SFBounds CompressedInverse WalkIdentities ConcretePairing

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM}
  {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "DD" => S.ef ⁻¹' ΩD
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "cl" => LinearMap.toContinuousLinearMap

/-- `G_aπ` has its values in the functions on `Ω_D`. -/
lemma gaop_piL_off (U : Config N (SequenceAverages.N0 S)) (f : Fine → Mat) {x : Fine} (hx : S.ef x ∉ ΩD) :
    ((cl (Gaop ΩD U)).comp (piL hG S)) f x = 0 := by
  show (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2) • Gp' S.toDomSeq U (Wf S U) DD (piL hG S f) x = 0
  rw [Gp'_supp S U DD _ (show x ∉ DD from hx), smul_zero]

/-- `G_aπ` reads the values of a function on `Ω_D` only. -/
lemma gaop_piL_cut (U : Config N (SequenceAverages.N0 S)) (f : Fine → Mat) :
    ((cl (Gaop ΩD U)).comp (piL hG S)) ((DD).indicator f) = ((cl (Gaop ΩD U)).comp (piL hG S)) f := by
  have h : piL hG S ((DD).indicator f) = piD DD (piL hG S f) := by
    classical
    funext x
    rw [piL_apply, piD_apply]
    by_cases hx : x ∈ DD
    · rw [Set.indicator_of_mem hx, if_pos hx, piL_apply]
    · rw [Set.indicator_of_notMem hx, if_neg hx, show piProj hG (0 : Mat) = 0 by simpa using proj_smul hG 0 (0 : Mat)]
  show (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2) • cinv (piD DD) (DeltaS S.toDomSeq U (Wf S U)) (piL hG S ((DD).indicator f)) =
    (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2) • cinv (piD DD) (DeltaS S.toDomSeq U (Wf S U)) (piL hG S f)
  rw [h, cinv_P (piD_idem DD)]

/-- **The block inverse has its values at the points of `𝐁` whose blocks lie in `Ω_D`.** -/
lemma blockSiteInverse_off_domain (U : Config N (SequenceAverages.N0 S)) (f : Fine → Mat) {x : Fine}
    (hx : S.ef x ∉ ΩD) : blockSiteInverse hG S DD U f x = 0 := by
  rw [← blockSiteCorner_inverse hG S DD U]
  show blockSiteCorner hG S DD (blockSiteInverse hG S DD U f) x = 0
  rw [blockSiteCorner_apply]
  refine if_neg fun h => hx ?_
  obtain ⟨hB, hsub⟩ := (mem_BD S).1 h
  obtain ⟨z, -, hz⟩ := Finset.mem_image.1 hB
  exact hsub x (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
    have : bc S.toDomSeq x = x := by
      rw [← hz]
      funext ν
      exact (Blocks.eq_cen1 S.toDomSeq.L_odd (S.toDomSeq.dvd_N (S.toDomSeq.sc_le _)) (inLat_bc (S := S.toDomSeq) z ν)
        (by rw [sub_self, Blocks.cd_zero]; exact Nat.zero_le _)).symm
    exact this⟩)

/-- **`lem:projection-walks` for one sequence.** -/
theorem pw_seq (β : ℝ) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {cu δ : ℝ} (hδ : 0 < δ)
    (hr : ∀ k : ℕ, k ≤ 5 → (S.toContSeq).r1 (1 / 4) (δ / 2 ^ k) ≤ RM ∧ 8 * Real.log S.L ≤ δ / 2 ^ k * RM)
    (P : Quad S N → Prop) (hPa : ∀ Φ, P Φ → Admissible hD RW (Qu (hM := hM) (hR := hR) (N := N) G cu) Set.univ Φ)
    (hPg : ∀ Φ, P Φ → (∀ μ x, Φ.U μ x ∈ G.complexified) ∧
      (∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S Φ.U y x ∈ G.complexified) ∧
      IsUnit (CompressedInverse.ckern (piD (S.ef ⁻¹' ΩD)) (DeltaS S.toDomSeq Φ.U (Wf S Φ.U))))
    {BG cwG δG : ℝ} {IG : Type} {ωG : IG → RWalk hD RW} {bG : IG → ℝ}
    {KG : IG → Quad S N → (Fine → Mat) →L[ℂ] (Fine → Mat)}
    (hG0 : IsWalkFamily G sourceKind (fieldKind β) (Qw (hM := hM) (hR := hR) (N := N) G cwG) BG 1 δG ωG bG KG)
    (hcG : cu ≤ cwG) (hδG : δ ≤ δG) (hxG : ∀ Φ, P Φ → IsWalkExpansion KG Φ (cl (Gaop ΩD Φ.U)))
    {BC cwC δC : ℝ} {IC : Type} {ωC : IC → RWalk hD RW} {bC : IC → ℝ}
    {KC : IC → Quad S N → (Fine → Mat) →L[ℂ] (Fine → Mat)}
    (hC0 : IsWalkFamily G pointDataKind pointDataKind (Qw (hM := hM) (hR := hR) (N := N) G cwC) BC (-4) δC ωC bC KC)
    (hcC : cu ≤ cwC) (hδC : δ ≤ δC) (hxC : ∀ Φ, P Φ → IsWalkExpansion KC Φ (cl (blockSiteInverse hG S DD Φ.U)))
    {ccube Clf : ℝ} (hcL : cu ≤ ccube) (hcu : cu ≤ 1 / 4) {bD bQ bQs : DCube hD → ℝ}
    (hDf : IsWalkFamily G (fieldKind β) sourceKind1 (Qu (hM := hM) (hR := hR) (N := N) G ccube) Clf 0 δ
      (walkZ hD RW) bD (fun q Φ => cl (D0L (PairConcrete.aC S) Φ.U ∘ₗ hmulL (fun x => hWDir S hM hR hD q.1 x ^ 2))))
    (hQf : IsWalkFamily G (fieldKind β) pointDataKind (Qu (hM := hM) (hR := hR) (N := N) G ccube) Clf 1 δ
      (walkZ hD RW) bQ (fun q Φ => cl (Qd S Φ.U * hmulL (fun x => hWDir S hM hR hD q.1 x ^ 2))))
    (hQsf : IsWalkFamily G pointDataKind sourceKind (Qu (hM := hM) (hR := hR) (N := N) G ccube) Clf 0 δ
      (walkZ hD RW) bQs (fun q Φ => cl (Qsd S Φ.U * hmulL (fun x => hWDir S hM hR hD q.1 x ^ 2)))) :
    let c := fun k : ℕ => (S.toContSeq).c1 (1 / 4) (δ / 2 ^ k) * countN2 S.L RW
    let CP := c 3 * (S.L : ℝ) ^ 2 * (Real.sqrt N * BG) * (c 2 * (S.L : ℝ) ^ 2 * Clf * (c 1 * (S.L : ℝ) ^ 2 * BC *
      (c 0 * (S.L : ℝ) * Clf * (Real.sqrt N * BG))))
    let CDPD := c 5 * (S.L : ℝ) * Clf * (c 4 * CP * (Real.exp (δ * (4 * S.L * (S.L + 2))) * 8))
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
  have fDs := cutDs_family hD RW (G := G) hcu β hδ.le (walkZ hD RW) fun _ => rfl
  obtain ⟨⟨b1, h1, x1⟩, b2, h2, x2⟩ :=
    pw_products (𝔔 := Qw (hM := hM) (hR := hR) (N := N) G cu) β hsep hδ hr fG fQ fC fQs fD fDs
  have hop : ∀ Φ, P Φ → cl (PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD) =
      ((cl (Gaop ΩD Φ.U)).comp (piL hG S)).comp ((cl (Qsd S Φ.U)).comp ((cl (blockSiteInverse hG S DD Φ.U)).comp
        ((cl (Qd S Φ.U)).comp ((cl (Gaop ΩD Φ.U)).comp (piL hG S))))) := fun Φ hΦ => by
    obtain ⟨hUc, hWS, hΔ⟩ := hPg Φ hΦ
    refine ContinuousLinearMap.ext fun v => ?_
    rw [LinearMap.coe_toContinuousLinearMap', PsD_eq_good hG Φ.U hUc hWS hΔ]
    rfl
  -- the cut-offs between the factors disappear
  have hq : ∀ U : Config N (SequenceAverages.N0 S), ((cl (Qd S U)).comp (sigD0 N hD)).comp
      ((cl (Gaop ΩD U)).comp (piL hG S)) = (cl (Qd S U)).comp ((cl (Gaop ΩD U)).comp (piL hG S)) := fun U =>
    ContinuousLinearMap.ext fun f => by
      change Qd S U (sigD0 N hD (((cl (Gaop ΩD U)).comp (piL hG S)) f)) = Qd S U (((cl (Gaop ΩD U)).comp (piL hG S)) f)
      rw [sigD0_absorb hD fun _ hx => gaop_piL_off hG U f hx]
  have hqs : ∀ (U : Config N (SequenceAverages.N0 S)) (Y : (Fine → Mat) →L[ℂ] (Fine → Mat)),
      ((cl (Qsd S U)).comp (sigD0 N hD)).comp ((cl (blockSiteInverse hG S DD U)).comp Y) =
        (cl (Qsd S U)).comp ((cl (blockSiteInverse hG S DD U)).comp Y) := fun U Y =>
    ContinuousLinearMap.ext fun f => by
      change Qsd S U (sigD0 N hD (blockSiteInverse hG S DD U (Y f))) = Qsd S U (blockSiteInverse hG S DD U (Y f))
      rw [sigD0_absorb hD fun _ hx => blockSiteInverse_off_domain hG U (Y f) hx]
  refine ⟨⟨b1, h1, fun Φ hΦ => ?_⟩, b2, h2, fun Φ hΦ => ?_⟩
  · have x := x1 Φ (hPa Φ hΦ) _ _ _ _ ((hxG Φ hΦ).comp_right (piL hG S)) (exp_sigD0 hD (fun Φ => Qd S Φ.U) Φ)
      (expC_src hG (hxC Φ hΦ)) (exp_sigD0 hD (fun Φ => Qsd S Φ.U) Φ)
    rw [hq, hqs] at x
    rw [hop Φ hΦ]
    exact x
  · have x := x2 Φ (hPa Φ hΦ) _ _ _ _ _ _ ((hxG Φ hΦ).comp_right (piL hG S)) (exp_sigD0 hD (fun Φ => Qd S Φ.U) Φ)
      (expC_src hG (hxC Φ hΦ)) (exp_sigD0 hD (fun Φ => Qsd S Φ.U) Φ)
      (exp_sigD0 hD (fun Φ => D0L (PairConcrete.aC S) Φ.U) Φ) (exp_cutDs hD Φ)
    rw [hq, hqs, ← hop Φ hΦ] at x
    have hP : ∀ A : F1, cl (PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD) (cutDsOp N hD Φ.U A) =
        cl (PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD) (Ds1L (PairConcrete.aC S) Φ.U A) := fun A => by
      rw [hop Φ hΦ, cutDsOp_apply hD]
      have key := gaop_piL_cut (ΩD := ΩD) hG Φ.U (Ds1L (PairConcrete.aC S) Φ.U A)
      simp only [ContinuousLinearMap.comp_apply] at key ⊢
      rw [key]
    have hPs : ∀ (g : Fine → Mat) (x : Fine), S.ef x ∉ ΩD →
        cl (PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD) g x = 0 := fun g x hx => by
      rw [hop Φ hΦ]
      exact gaop_piL_off hG Φ.U _ hx
    refine x.of_eq (ContinuousLinearMap.ext fun A => ?_)
    show D0L (PairConcrete.aC S) Φ.U (sigD0 N hD (cl (PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD)
      (cutDsOp N hD Φ.U A))) = D0L (PairConcrete.aC S) Φ.U (PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD
        (Ds1L (PairConcrete.aC S) Φ.U A))
    rw [sigD0_absorb hD fun z hz => hPs _ z hz, hP A]
    rfl

end WalkFamilies
end CoreLean

end
