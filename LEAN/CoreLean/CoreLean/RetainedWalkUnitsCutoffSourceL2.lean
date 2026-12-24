module

public import CoreLean.RetainedWalkUnitsBlockSourceL2

@[expose] public section

/-! The localized scalar response to a signed cutoff source. -/
namespace CoreLean.WalkLocal

open Lattices WalkBridge SmallFieldBlocks SequenceAverages SFBounds SequenceOperators PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "J" => Form0 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
set_option quotPrecheck false in
local notation "block[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1

set_option maxHeartbeats 1500000 in
private theorem retained_walk_unit_correction_block_l2 [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {q : (toScales S hM hR).Idx} {hq : (toDomains S hM hR).InD q}
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (hGeo : RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD)
    {U V W : Cfg} {δ β ε B₀ Bβ Bε₀ Bεβ : ℝ} (hδ : 0 ≤ δ) (hB₀ : 0 ≤ B₀)
    (y w : Bp S) (hy : y.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 3)
    (hw : w.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 3)
    (g : Fine → ℝ) (μ : J) (hμLie : ∀ z, μ z ∈ G.lieC)
    {B : ℝ} (hμ : physicalScalarBlockL2 w μ ≤ B) (b : Bool) (κ : Fin 4) :
    let T := cubeT hM hR hq hme heM
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
    let D := T.ef ⁻¹' Ω
    (∀ i z, z ∈ nearD T D → U i z = W i z) →
    CubeSmallFieldOperatorAgreement (S := T) hG D U W →
    ScalarPhysicalPropagatorClaims (S := T) hG Ω V W δ β ε B₀ Bβ Bε₀ Bεβ →
    let K : Module.End ℂ J := Gp T hG (fun _ => True) logM U 1 D
    let μw : J := Set.indicator (↑block[w] : Set Fine) μ
    let a := a0 S * aB S y
    let A := B₀ * (‖g‖ * B)
    physicalScalarBlockL2 y (hmulL g (K μw)) ≤ (A * a^2) * Real.exp (-(δ * dB S y w)) ∧
      physicalScalarBlockL2 y (hmulL g (physicalScalarDifference S U b κ (K μw))) ≤
        (A * a) * Real.exp (-(δ * dB S y w)) := by
  intro T Ω D hUW hOps hBounds K μw a A
  have ha : 0 ≤ a := mul_nonneg (a0_pos S).le (aB_pos S y).le
  have hwL : physicalScalarBlockL2 w μw = physicalScalarBlockL2 w μ := by
    unfold physicalScalarBlockL2 nrm2
    exact congrArg (fun x : ℝ => (a0 S)^2 * Real.sqrt x)
      (Finset.sum_congr rfl fun z hz => congrArg hs2 (Set.indicator_of_mem hz μ))
  have hwLie (z : Fine) : μw z ∈ G.lieC := by
    simp only [μw, Set.indicator_apply]
    split
    · exact hμLie z
    · exact (G.lieCSubmodule hG).zero_mem
  have hwSupp (z : Fine) (hz : z ∉ block[w]) : μw z = 0 := Set.indicator_of_notMem hz μ
  have H := retained_walk_unit_local_block_output_l2 hG hM hR hme heM hGeo hδ hB₀
    y w hy hw g μw hwLie hwSupp b b κ κ hUW hOps hBounds
  have hFactor : B₀ * Real.exp (-(δ * dB S y w)) * (‖g‖ * physicalScalarBlockL2 w μw) ≤
      A * Real.exp (-(δ * dB S y w)) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hwL.trans_le hμ) (norm_nonneg _))
      (mul_nonneg hB₀ (Real.exp_pos _).le)).trans_eq (by dsimp only [A]; ac_rfl)
  have h₀ : physicalScalarBlockL2 y (hmulL g (K μw)) ≤
      (B₀ * Real.exp (-(δ * dB S y w)) * (‖g‖ * physicalScalarBlockL2 w μw)) * a^2 := H.1
  have h₁ : physicalScalarBlockL2 y (hmulL g (signedDiff (T := S) b (aC S) U κ (K μw))) ≤
      (B₀ * Real.exp (-(δ * dB S y w)) * (‖g‖ * physicalScalarBlockL2 w μw)) * a := H.2.1
  rw [physicalScalarDifference_apply]
  exact ⟨h₀.trans ((mul_le_mul_of_nonneg_right hFactor (sq_nonneg a)).trans_eq (by ac_rfl)),
    h₁.trans ((mul_le_mul_of_nonneg_right hFactor ha).trans_eq (by ac_rfl))⟩

set_option maxHeartbeats 5100000 in
/-- The signed cutoff source uses the local divergence bound and one counted
block sum for its translated correction. -/
theorem retained_walk_unit_cutoff_source_blockL2 [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {q : (toScales S hM hR).Idx} {hq : (toDomains S hM hR).InD q}
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (hGeo : RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD)
    {U V W : Cfg} {δ β ε Ch B₀ Bβ Bε₀ Bεβ : ℝ} (hδ : 0 ≤ δ) (hB₀ : 0 ≤ B₀) (hCh : 1 ≤ Ch)
    (hUc : ∀ i z, U i z ∈ G.complexified)
    (y p : Bp S) (hy : y.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
    (hp : p.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
    (hNear : RetainedWalkCubeNeighbourhood q.1 (cubeC hM hR (q := q)) δ Ch y p)
    (hNearP : RetainedWalkCubeNeighbourhood q.1 (cubeC hM hR (q := q)) δ Ch p p)
    (hLeib : RetainedWalkCubeLeibniz U q.1 (cubeC hM hR (q := q)))
    (h : Fine → ℝ) (hh : ∀ z, |h z| ≤ 1)
    (hFirst : ∀ b κ z, ‖walkCubeCutoffDifference b κ h z‖ ≤ Ch / sM S q.1)
    (g : Fine → ℝ) (f : J) (hfLie : ∀ z, f z ∈ G.lieC)
    (hf : ∀ z, z ∉ block[p] → f z = 0) (hfDom : ∀ z ∉ S.ef ⁻¹' ΩD, f z = 0)
    (b d : Bool) (κ ν : Fin 4) :
    let T := cubeT hM hR hq hme heM
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
    let D := T.ef ⁻¹' Ω
    (∀ i z, z ∈ nearD T D → U i z = W i z) →
    CubeSmallFieldOperatorAgreement (S := T) hG D U W →
    ScalarPhysicalPropagatorClaims (S := T) hG Ω V W δ β ε B₀ Bβ Bε₀ Bεβ →
    let a := a0 S * aB S y
    let Nc := 3 * (8 * (S.L : ℝ) + 2)^4
    let E := Real.exp (34 * (S.L : ℝ) * δ)
    let C := (1 + 2 * Nc * Ch * E) * B₀ * Real.exp (-(δ * dB S y p)) * (‖g‖ * physicalScalarBlockL2 p f)
    let v : J := Gp T hG (fun _ => True) logM U 1 D (hmulL h (signedDiff (T := S) d (aC S) U ν f))
    let M := physicalScalarBlockL2 y ∘ hmulL g
    M v ≤ C * a ∧ M (signedDiff (T := S) b (aC S) U κ v) ≤ C := by
  intro T Ω D hUW hOps hBounds a Nc E C v M
  let c := cubeC hM hR (q := q)
  let m := Ch / sM S q.1
  let R := Real.exp (-(δ * dB S y p))
  let K : Module.End ℂ J := Gp T hG (fun _ => True) logM U 1 D
  let D₁ := physicalScalarDifference S U b κ
  let f₀ := hmulL h f
  let μ := walkUnitSourceCorrection U h d ν f
  let v₀ := K (signedDiff (T := S) d (aC S) U ν f₀)
  have hSelf (w : Bp S) : w.1 ∈ block[w] := by
    have hmem := mem_blk_bc S w.1
    rw [bc_of_detB S w.2] at hmem
    exact hmem
  have hpNear : p ∈ walkCubeNearBlocks p := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, p.1, hSelf p, by rw [dinf_self'' S]; omega⟩
  have hClip (w : Bp S) (hw : w ∈ walkCubeNearBlocks p) :
      (↑block[w] : Set Fine) ⊆ tcube S q.1 c 3 :=
    (((hNearP.1 p hp).2.2 w hw).2).trans (tcube_mono S q.1 c (by decide : 1 ≤ 3))
  have hy₃ := tcube_mono S q.1 c (by decide : 0 ≤ 3) hy
  have hf₀Lie (z : Fine) : f₀ z ∈ G.lieC := (G.lieCSubmodule hG).smul_mem _ (hfLie z)
  have hf₀ (z : Fine) (hz : z ∉ block[p]) : f₀ z = 0 := by
    change (h z : ℂ) • f z = 0
    rw [hf z hz, smul_zero]
  have hf₀D (z : Fine) (hz : z ∉ D) : f₀ z = 0 := by
    by_cases hzp : z ∈ block[p]
    · have hz' : z ∉ S.ef ⁻¹' ΩD := fun hz' => hz ((hGeo.clipped z (hClip p hpNear hzp)).mpr hz')
      change (h z : ℂ) • f z = 0
      rw [hfDom z hz', smul_zero]
    · exact hf₀ z hzp
  have hfWide (z : Fine) (hz : z ∉ walkCubeEnlargedBlock p) : f z = 0 := by
    apply hf z
    intro hz'
    have hd := dinf_le_half S hz'
    have hHalf := Blocks.two_half_add_one S.L_odd (S.toDomSeq.sc p.1)
    exact hz (show Blocks.dinf z p.1 < S.L ^ S.toDomSeq.sc p.1 by omega)
  have hμSupp (z : Fine) (hz : S.L ^ S.toDomSeq.sc p.1 < Blocks.dinf z p.1) : μ z = 0 :=
    (retained_walk_unit_source_correction hp hNearP hLeib h d ν f (hFirst d ν) hfWide z).1 hz
  have hμLie (z : Fine) : μ z ∈ G.lieC := by
    have hB : U.val ⟨z, ν, d⟩ ∈ G.complexified := by
      cases d
      · exact G.complexified.inv_mem (hUc ν (z - unit _ ν))
      · exact hUc ν z
    exact (G.lieCSubmodule hG).smul_mem _
      (GaugeGroup.Ad_mem_lieC hG hB (hfLie (walkCubeShift d ν z)))
  have hf₀L := (retained_walk_unit_blockL2_mul p h f zero_le_one (fun z _ => hh z)).trans_eq (one_mul _)
  have hDirect := retained_walk_unit_local_block_source_l2 hG hM hR hme heM hGeo hδ hB₀
    y p hy₃ (hClip p hpNear (hSelf p)) g f₀ hf₀Lie hf₀ b d κ ν hf₀D hUW hOps hBounds
  let Q := B₀ * R * (‖g‖ * physicalScalarBlockL2 p f)
  have hNf := retained_walk_unit_blockL2_nonneg p f
  have hQ : 0 ≤ Q := mul_nonneg (mul_nonneg hB₀ (Real.exp_pos _).le) (mul_nonneg (norm_nonneg _) hNf)
  have ha : 0 ≤ a := mul_nonneg (a0_pos S).le (aB_pos S y).le
  have hm : 0 ≤ m := div_nonneg (zero_le_one.trans hCh) (sM_pos (S := S) q.1).le
  have hDecay : 0 ≤ R := (Real.exp_pos _).le
  have hRoom : m * a ≤ Ch := hNear.2.2.2.2.2
  have hCore : B₀ * R * (‖g‖ * physicalScalarBlockL2 p f₀) ≤ Q :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf₀L (norm_nonneg _)) (mul_nonneg hB₀ hDecay)
  have hPhys (u : J) : D₁ u = signedDiff (T := S) b (aC S) U κ u := physicalScalarDifference_apply U b κ u
  have hDirectV : physicalScalarBlockL2 y (hmulL g v₀) ≤ Q * a :=
    hDirect.1.trans (mul_le_mul_of_nonneg_right hCore ha)
  have hDirectD : physicalScalarBlockL2 y (hmulL g (D₁ v₀)) ≤ Q := by
    rw [hPhys]
    exact hDirect.2.trans hCore
  let B := 2 * m * physicalScalarBlockL2 p f
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (by norm_num) hm) hNf
  have hμ (w : Bp S) (_ : w ∈ walkCubeNearBlocks p) : physicalScalarBlockL2 w μ ≤ B :=
    retained_walk_unit_blockL2_correction hp hNearP hLeib h d ν f hf (hFirst d ν) w
  let A := B₀ * (‖g‖ * B)
  have hA : 0 ≤ A := mul_nonneg hB₀ (mul_nonneg (norm_nonneg _) hB)
  let K₀ : Module.End ℂ J := hmulL g * K
  let K₁ : Module.End ℂ J := hmulL g * D₁ * K
  have hBlock (w : Bp S) (hw : w ∈ walkCubeNearBlocks p) :=
    retained_walk_unit_correction_block_l2 (S := S) (N := N) hG hM hR hme heM (hq := hq) hGeo
      (U := U) (V := V) (W := W) hδ hB₀ y w hy₃ (hClip w hw (hSelf w)) g μ hμLie (hμ w hw)
      b κ hUW hOps hBounds
  have hCorr := retained_walk_unit_blockL2_paired_sum (S := S) (N := N) (j := q.1) (c := c)
    (δ := δ) (Ch := Ch) (A := A) (a := a) hA ha y p hp hNear μ hμSupp K₀ K₁ hBlock

  have hn : 0 ≤ Nc := by dsimp only [Nc]; positivity
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hCoeff : 0 ≤ 2 * Nc * E * Q := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hn) hE) hQ
  have hCorrectionV' : physicalScalarBlockL2 y (hmulL g (K μ)) ≤ (2 * Nc * Ch * E) * (Q * a) := by
    refine hCorr.1.trans ?_
    have H := mul_le_mul_of_nonneg_right hRoom (mul_nonneg hCoeff ha)
    exact (show Nc * E * ((B₀ * (‖g‖ * B)) * R) * a^2 = (m * a) * ((2 * Nc * E * Q) * a) by
      dsimp only [B, Q]; ring).trans_le (H.trans_eq (by ac_rfl))
  have hCorrectionD' : physicalScalarBlockL2 y (hmulL g (D₁ (K μ))) ≤ (2 * Nc * Ch * E) * Q := by
    refine hCorr.2.trans ?_
    have H := mul_le_mul_of_nonneg_right hRoom hCoeff
    exact (show Nc * E * ((B₀ * (‖g‖ * B)) * R) * a = (m * a) * (2 * Nc * E * Q) by
      dsimp only [B, Q]; ring).trans_le (H.trans_eq (by ac_rfl))
  have hSplit : v = v₀ - K μ := by
    change K (hmulL h (signedDiff (T := S) d (aC S) U ν f)) = _
    rw [retained_walk_unit_source_split hLeib h d ν f, map_sub]
  have hv₀ : hmulL g v = hmulL g v₀ - hmulL g (K μ) :=
    (congrArg (hmulL g) hSplit).trans (map_sub (hmulL g) v₀ (K μ))
  let Z := hmulL g * D₁
  have hv₁ : hmulL g (signedDiff (T := S) b (aC S) U κ v) =
      hmulL g (D₁ v₀) - hmulL g (D₁ (K μ)) :=
    (congrArg (hmulL g) (hPhys v).symm).trans ((congrArg Z hSplit).trans (map_sub Z v₀ (K μ)))
  change physicalScalarBlockL2 y (hmulL g v) ≤ C * a ∧
    physicalScalarBlockL2 y (hmulL g (signedDiff (T := S) b (aC S) U κ v)) ≤ C
  rw [hv₀, hv₁]
  exact ⟨(retained_walk_unit_blockL2_sub y _ _).trans
      ((add_le_add hDirectV hCorrectionV').trans_eq (by dsimp only [C, Q]; ring)),
    (retained_walk_unit_blockL2_sub y _ _).trans
      ((add_le_add hDirectD hCorrectionD').trans_eq (by dsimp only [C, Q]; ring))⟩

end

end CoreLean.WalkLocal
