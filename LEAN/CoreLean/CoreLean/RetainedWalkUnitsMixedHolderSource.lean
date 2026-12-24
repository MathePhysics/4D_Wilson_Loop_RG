module

public import CoreLean.RetainedWalkUnitsMixedHolder

@[expose] public section

/-! Principal and translated-source terms of the mixed Hölder bound. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge SmallFieldBlocks SequenceAverages Transports SFBounds SequenceOperators PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ} [NeZero N]
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "J" => Form0 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
set_option quotPrecheck false in
local notation "block[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1

set_option maxHeartbeats 4200000 in
-- Only the translated correction is split into neighbouring source blocks.
/-- The two differentiated source terms of the mixed Hölder estimate. -/
theorem retained_walk_unit_mixed_holder_sources {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {q : (toScales S hM hR).Idx} (hq : (toDomains S hM hR).InD q)
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (hGeo : RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD)
    {U V W : Cfg} {δ Ch c_sf β β₀ ε B₀ Bβ Bε₀ Bεβ : ℝ}
    (hδ : 0 ≤ δ) (hCh : 1 ≤ Ch) (hβ : 0 ≤ β) (hβ₀ : β ≤ β₀)
    (hε : 0 ≤ ε) (hβε : β + ε ≤ 1) (hBβ : 0 ≤ Bβ) (hBεβ : 0 ≤ Bεβ)
    (hLeibniz : RetainedWalkCubeLeibniz U q.1 (cubeC hM hR (q := q)))
    (hTransport : RetainedWalkCubeTransport U V q.1 (cubeC hM hR (q := q)) c_sf)
    (hUc : ∀ i z, U i z ∈ G.complexified)
    (y p : Bp S) (hy : y.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
    (hp : p.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
    (hNear : RetainedWalkCubeNeighbourhood q.1 (cubeC hM hR (q := q)) δ Ch y p)
    (hNearP : RetainedWalkCubeNeighbourhood q.1 (cubeC hM hR (q := q)) δ Ch p p)
    (h : Fine → ℝ) (hProducts : RetainedWalkCubeProducts U V q.1 h Ch y p)
    (hFirst : ∀ b i z, ‖walkCubeCutoffDifference b i h z‖ ≤ Ch / sM S q.1)
    (ζ : Fine → ℝ) (hζ : ∀ z ∉ walkCubeEnlargedBlock y, ζ z = 0)
    (f : J) (hfLie : ∀ z, f z ∈ G.lieC) (hf : ∀ z ∉ walkCubeEnlargedBlock p, f z = 0)
    (hfDom : ∀ z ∉ S.ef ⁻¹' ΩD, f z = 0) (b d : Bool) (κ i : Fin 4) :
    let T := cubeT hM hR hq hme heM
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
    let D := T.ef ⁻¹' Ω
    (∀ κ z, z ∈ nearD T D → U κ z = W κ z) →
    CubeSmallFieldOperatorAgreement (S := T) hG D U W →
    ScalarPhysicalPropagatorClaims (S := T) hG Ω V W δ β₀ ε B₀ Bβ Bε₀ Bεβ →
    let K : Module.End ℂ J := Gp T hG (fun _ => True) logM U 1 D
    let v₁ := K (signedDiff (T := S) d (aC S) U i (hmulL h f))
    let v₂ := K (-walkUnitSourceCorrection U h d i f)
    let R := Real.exp (-(δ * dB S y p))
    let E := Real.exp (34 * (S.L : ℝ) * δ) * R
    let n := 3 * (8 * (S.L : ℝ) + 2)^4
    let Z := ‖ζ‖ + walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ
    let H := walkUnitHolder U p (β + ε) f
    walkUnitHolder U y β (hmulL ζ (signedDiff (T := S) b (aC S) U κ v₁)) ≤ 36 * Ch * Bεβ * R * Z * H ∧
    walkUnitHolder U y β (hmulL ζ (signedDiff (T := S) b (aC S) U κ v₂)) ≤
      12 * n * Ch * Bβ * E * Z * ‖f‖ := by
  classical
  intro T Ω D hUW hOps hBounds K v₁ v₂ R E n Z H
  let g : J := hmulL h f
  let correction : J := -walkUnitSourceCorrection U h d i f
  let Q : Module.End ℂ J := hmulL ζ * physicalScalarDifference S U b κ * K
  let a := a0 S * aB S y
  let m := Ch / sM S q.1
  have ha : 0 ≤ a := mul_nonneg (a0_pos S).le (aB_pos S y).le
  have hβ₁ : β ≤ 1 := by linarith only [hε, hβε]
  have hInput := retained_walk_unit_cutoff_input_size hProducts (add_nonneg hβ hε) hβε f hf
  have hgSupp (z : Fine) (hz : z ∉ walkCubeEnlargedBlock p) : g z = 0 := by
    change (h z : ℂ) • f z = 0
    rw [hf z hz, smul_zero]
  have hgDom (z : Fine) (hz : z ∉ D) : g z = 0 := by
    by_cases hz' : z ∈ walkCubeEnlargedBlock p
    · have hd : Blocks.dinf z p.1 < S.L ^ S.toDomSeq.sc p.1 := hz'
      have hq' := walkCube_near_region hNearP p hp
        (show Blocks.dinf z p.1 ≤ 4 * S.L ^ S.toDomSeq.sc p.1 by omega)
      have hz₃ := tcube_mono S q.1 (cubeC hM hR (q := q)) (by decide : 1 ≤ 3) hq'
      have hzΩ : z ∉ S.ef ⁻¹' ΩD := fun h => hz ((hGeo.clipped z hz₃).mpr h)
      change (h z : ℂ) • f z = 0
      rw [hfDom z hzΩ, smul_zero]
    · exact hgSupp z hz'
  have hgLie (z : Fine) : g z ∈ G.lieC := (G.lieCSubmodule hG).smul_mem _ (hfLie z)
  have hF := (retained_walk_unit_FD_holder_principal hG hM hR hme heM hq hGeo hδ hβ hβ₁ hβ₀
    hBβ hBεβ hTransport y p hy hp ζ hζ g (norm_nonneg g) hgLie hgSupp (norm_le_pi_norm g)
    b d i κ hgDom hUW hOps hBounds).2 hβε _ holderNorm_nonneg le_rfl
  have hZ : 0 ≤ Z := add_nonneg (norm_nonneg _) holderNorm_nonneg
  constructor
  · refine hF.trans ?_
    have hL := mul_le_mul_of_nonneg_left hInput (by positivity : 0 ≤ Z)
    exact (mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 6 * (Bεβ * R))).trans_eq (by dsimp only [Z, H]; ring)
  · have hm : 0 ≤ m := div_nonneg (zero_le_one.trans hCh) (sM_pos (S := S) q.1).le
    have hRoom : m * a ≤ Ch := hNear.2.2.2.2.2
    have hCorr (z : Fine) := retained_walk_unit_source_correction hp hNearP hLeibniz h d i f
      (hFirst d i) hf z
    have hCorrSupp (z : Fine) (hz : S.L ^ S.toDomSeq.sc p.1 < Blocks.dinf z p.1) : correction z = 0 := by
      simp only [correction, Pi.neg_apply, (hCorr z).1 hz, neg_zero]
    have hCorrVal (z : Fine) : ‖correction z‖ ≤ 2 * m * ‖f‖ := by
      simpa only [correction, Pi.neg_apply, norm_neg] using (hCorr z).2
    have hCorrLie (z : Fine) : correction z ∈ G.lieC := by
      have hU : U.val ⟨z, i, d⟩ ∈ G.complexified := by
        cases d
        · exact G.complexified.inv_mem (hUc i (z - unit _ i))
        · exact hUc i z
      refine (G.lieCSubmodule hG).neg_mem ((G.lieCSubmodule hG).smul_mem _ ?_)
      exact GaugeGroup.Ad_mem_lieC hG hU (hfLie (walkCubeShift d i z))
    let S' := walkCubeNearBlocks p
    let fBlock (r : Bp S) : J := Set.indicator (↑block[r] : Set Fine) correction
    have hSum : ∑ r ∈ S', fBlock r = correction := retained_walk_unit_source_blocks p correction hCorrSupp
    have hQ (u : J) : Q u = hmulL ζ (signedDiff (T := S) b (aC S) U κ (K u)) := by
      change hmulL ζ (physicalScalarDifference S U b κ (K u)) = _
      exact congrArg (fun w : J => hmulL ζ w) (physicalScalarDifference_apply (S := S) U b κ (K u))
    have hCard : (S'.card : ℝ) ≤ n := by dsimp only [S', n]; exact_mod_cast (hNear.1 p hp).2.1
    let B := 12 * Ch * Bβ * E * Z * ‖f‖
    have hEach (r : Bp S) (hr : r ∈ S') : walkUnitHolder U y β (Q (fBlock r)) ≤ B := by
      have hrSelf := mem_blk_bc S r.1
      rw [bc_of_detB S r.2] at hrSelf
      have hr₁ := ((hNear.1 p hp).2.2 r hr).2 hrSelf
      have hr₃ := tcube_mono S q.1 _ (by decide : 1 ≤ 3) hr₁
      have hZero : (0 : Mat) ∈ G.lieC := (G.lieCSubmodule hG).zero_mem
      have hrLie (z : Fine) : fBlock r z ∈ G.lieC := by
        simp only [fBlock, Set.indicator_apply]
        split
        · exact hCorrLie z
        · exact hZero
      have hrVal (z : Fine) : ‖fBlock r z‖ ≤ 2 * m * ‖f‖ := by
        simp only [fBlock, Set.indicator_apply]
        split
        · exact hCorrVal z
        · simp only [norm_zero]; positivity
      have hrSupp (z : Fine) (hz : z ∉ walkCubeEnlargedBlock r) : fBlock r z = 0 := by
        apply Set.indicator_of_notMem _ _
        intro hz'
        have hHalf := Blocks.two_half_add_one S.L_odd (S.toDomSeq.sc r.1)
        have hDist := dinf_le_half S hz'
        exact hz (show Blocks.dinf z r.1 < S.L ^ S.toDomSeq.sc r.1 by omega)
      have hBound := retained_walk_unit_DF_holder_principal hG hM hR hme heM hq hGeo
        hδ hβ hβ₁ hβ₀ hBβ hTransport y r hy hr₃ ζ hζ (fBlock r)
        (by positivity : 0 ≤ 2 * m * ‖f‖) hrLie hrSupp hrVal b κ hUW hOps hBounds
      have hySelf : Blocks.dinf y.1 y.1 ≤ 4 * S.L ^ S.toDomSeq.sc y.1 := by rw [dinf_self'' S]; omega
      have hE := (hNear.2.1 y.1 hySelf r hr).1
      rw [bc_of_detB S y.2] at hE
      have hRoom : m * a ≤ Ch := hNear.2.2.2.2.2
      rw [hQ]
      refine hBound.trans ?_
      calc
        _ = Real.exp (-(δ * dB S y r)) * ((m * a) * (12 * Bβ * Z * ‖f‖)) := by dsimp only [Z, a]; ring
        _ ≤ E * (Ch * (12 * Bβ * Z * ‖f‖)) := mul_le_mul hE
          (mul_le_mul_of_nonneg_right hRoom (by positivity)) (by positivity) (by dsimp only [E, R]; positivity)
        _ = _ := by dsimp only [B]; ring
    change walkUnitHolder U y β (hmulL ζ (signedDiff (T := S) b (aC S) U κ (K correction))) ≤ _
    rw [← hQ correction]
    calc
      _ = walkUnitHolder U y β (∑ r ∈ S', Q (fBlock r)) := by rw [← map_sum, hSum]
      _ ≤ ∑ r ∈ S', walkUnitHolder U y β (Q (fBlock r)) := walkUnitHolder_sum_le U y β _ _
      _ ≤ ∑ _r ∈ S', B := Finset.sum_le_sum hEach
      _ = (S'.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ n * B := mul_le_mul_of_nonneg_right hCard (by dsimp only [B, E]; positivity)
      _ = _ := by dsimp only [B]; ring

end

end CoreLean.WalkLocal
