module

public import CoreLean.RetainedVectorCommutator
public import CoreLean.RetainedWalkUnitsPointwise

@[expose] public section

/-! The signed input source of the localized vector Green factor. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge SequenceAverages SequenceOperators PairConcrete SFBounds SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "spacing[" y "]" => (a0 S * aB S y)
set_option quotPrecheck false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1

/-- Moving a signed difference across the input cutoff on every component
gives the two vector sources for the same local inverse. -/
theorem retained_vector_walk_unit_source_split [NeZero N]
    {U : Config N (SequenceAverages.N0 S)} {j : ℕ} {c : Tor (ellT S.L S.mT)}
    (hLeib : RetainedWalkCubeLeibniz U j c)
    (h : Fine → ℝ) (b : Bool) (i : Fin 4) (A : Forms) :
    HL h (vectorSignedDiff b (aC S) U i A) =
      vectorSignedDiff b (aC S) U i (HL h A) -
        fun κ => walkUnitSourceCorrection U h b i (A κ) := by
  funext κ x
  change (h x : ℂ) • vectorSignedDiff (T := S) b (aC S) U i A κ x =
      vectorSignedDiff (T := S) b (aC S) U i (HL h A) κ x -
        walkUnitSourceCorrection U h b i (A κ) x
  rw [vectorSignedDiff_apply, vectorSignedDiff_apply]
  exact congrFun (retained_walk_unit_source_split hLeib h b i (A κ)) x

/-- A single directional source is a divergence family concentrated at
that direction. -/
theorem retained_vector_signed_source_one [NeZero N] (U : Config N (SequenceAverages.N0 S))
    (b : Bool) (κ : Fin 4) (A : Forms) :
    physicalVectorDivergence b (aC S) U (fun ν => if ν = κ then A else 0) =
      vectorSignedDiff b (aC S) U κ A := by
  classical
  rw [physicalVectorDivergence_eq_sum, Finset.sum_eq_single κ]
  · simp only [ite_true]
  · intro ν _ hne
    rw [ite_eq_right hne]
    exact map_zero _
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- The counted block decomposition applies to the source correction
componentwise before passing through the vector operator. -/
theorem retained_vector_walk_unit_source_sum {j : ℕ} {c : Tor (ellT S.L S.mT)}
    {δ Ch C : ℝ} (hC : 0 ≤ C) (y p : Bp S) (hp : p.1 ∈ tcube S j c 0)
    (hNear : RetainedWalkCubeNeighbourhood j c δ Ch y p)
    (J : Forms)
    (hJ : ∀ i z, S.L ^ S.toDomSeq.sc p.1 < Blocks.dinf z p.1 → J i z = 0)
    (G : Module.End ℂ Forms) (μ : Fin 4) (x : Fine)
    (hBlock : ∀ w ∈ walkCubeNearBlocks p,
      ‖G (fun i => Set.indicator (↑block[w] : Set Fine) (J i)) μ x‖ ≤
        C * Real.exp (-(δ * dB S y w))) :
    ‖G J μ x‖ ≤ (3 * (8 * (S.L : ℝ) + 2)^4) * Real.exp (34 * (S.L : ℝ) * δ) *
      C * Real.exp (-(δ * dB S y p)) := by
  have hSplit : ∑ w ∈ walkCubeNearBlocks p,
      (fun i => Set.indicator (↑block[w] : Set Fine) (J i) : Forms) = J := by
    funext i
    rw [Finset.sum_apply]
    exact retained_walk_unit_source_blocks p (J i) (hJ i)
  have hSelf : Blocks.dinf y.1 y.1 ≤ 4 * S.L ^ S.toDomSeq.sc y.1 := by
    rw [dinf_self'']; omega
  let R := Real.exp (34 * (S.L : ℝ) * δ) * Real.exp (-(δ * dB S y p))
  have hDecay (w : Bp S) (hw : w ∈ walkCubeNearBlocks p) :
      Real.exp (-(δ * dB S y w)) ≤ R := by
    have H := (hNear.2.1 y.1 hSelf w hw).1
    rwa [bc_of_detB S y.2] at H
  have hCard : ((walkCubeNearBlocks p).card : ℝ) ≤ 3 * (8 * (S.L : ℝ) + 2)^4 := by
    exact_mod_cast (hNear.1 p hp).2.1
  calc
    ‖G J μ x‖ = ‖∑ w ∈ walkCubeNearBlocks p, G (fun i =>
        Set.indicator (↑block[w] : Set Fine) (J i)) μ x‖ := by
      rw [← Finset.sum_apply, ← Finset.sum_apply, ← map_sum, hSplit]
    _ ≤ ∑ w ∈ walkCubeNearBlocks p, ‖G (fun i => Set.indicator (↑block[w] : Set Fine) (J i)) μ x‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _w ∈ walkCubeNearBlocks p, C * R := Finset.sum_le_sum fun w hw =>
      (hBlock w hw).trans (mul_le_mul_of_nonneg_left (hDecay w hw) hC)
    _ = ((walkCubeNearBlocks p).card : ℝ) * (C * R) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * (8 * (S.L : ℝ) + 2)^4) * (C * R) := by
      apply mul_le_mul_of_nonneg_right hCard
      dsimp only [R]
      positivity
    _ = _ := by dsimp only [R]; ring

/-- The signed vector difference in the ambient and local transport frames
agrees on every component of a retained source. -/
theorem retained_vector_signedDiff_frame [NeZero N] {D : Set Fine}
    {U W : Config N (SequenceAverages.N0 S)} (b : Bool) (κ : Fin 4)
    (hUW : ∀ ν z, z ∈ nearD S D → U ν z = W ν z)
    (A : Forms) (hA : VecUnits.SuppIn D A) :
    vectorSignedDiff b (aC S) U κ A = vectorSignedDiff b (aC S) W κ A := by
  funext μ z
  rw [vectorSignedDiff_apply, vectorSignedDiff_apply]
  exact congrFun (signedDiff_frame_eq (T := S) b (aC S) κ hUW (A μ) (hA μ)) z

set_option maxHeartbeats 5500000 in
/-- The input derivative of the physical vector factor, with the operator
and signed source compared in the local transport frame. -/
theorem retained_vector_factor_FD_pointwise [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    {q : (toScales S hM hR).Idx} (hqD : (toDomainsDirichlet S hM hR hD).InD q)
    (U₀ U W : Config N (SequenceAverages.N0 S)) {δ β ε Ch B₀ Bβ B'₀ B'β : ℝ}
    (hδ : 0 ≤ δ) (hB₀ : 0 ≤ B₀) (hCh : 1 ≤ Ch) :
    let hq := inD_of_inDdir S hM hR hD hqD
    let T := cubeT hM hR hq hme heM
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
    let D := T.ef ⁻¹' Ω
    let h := hWDir S hM hR hD q
    let c := cubeC hM hR (q := q)
    let m := Ch / sM S q.1
    let Glocal : Module.End ℂ Forms := GsD T hG (fun _ => True) logM U 1 D (aC_ne T)
    let C := 1 + 2 * (3 * (8 * (S.L : ℝ) + 2)^4) * Ch * Real.exp (34 * (S.L : ℝ) * δ)
    RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD →
    RetainedWalkCubeLeibniz U q.1 c →
    (∀ b κ x, ‖walkCubeCutoffDifference b κ h x‖ ≤ m) →
    (∀ ν z, z ∈ nearD T D → U ν z = W ν z) →
    CubeSmallFieldOperatorAgreement (S := T) hG D U W →
    VectorPhysicalPropagatorClaims (S := T) hG Ω U₀ W δ β ε B₀ Bβ B'₀ B'β →
    ∀ y p : Bp S, y.1 ∈ tcube S q.1 c 0 → p.1 ∈ tcube S q.1 c 0 →
      RetainedWalkCubeNeighbourhood q.1 c δ Ch y p →
      RetainedWalkCubeNeighbourhood q.1 c δ Ch p p →
      ∀ (ι : Type) [Fintype ι] (Λ : ι → Forms),
      retainedVectorUnitSource (G := G) (S.ef ⁻¹' ΩD) (↑block[p] : Set Fine) Λ →
      ∀ (b : Bool) (κ : Fin 4) (i : ι) (μ : Fin 4) (x : Fine), x ∈ block[y] →
      ‖HL h (Glocal (HL h (vectorSignedDiff b (aC S) U κ (Λ i)))) μ x‖ ≤
        C * B₀ * spacing[y] * Real.exp (-(δ * dB S y p)) * ‖Λ‖ := by
  classical
  intro hq T Ω D h c m Glocal C hGeo hLeib hFirst hUW hOp hPhys y p hy hp hNear hNearP
    ι _ Λ hSrc b κ i μ x hx
  let a := spacing[y]
  let R := Real.exp (-(δ * dB S y p))
  let E := Real.exp (34 * (S.L : ℝ) * δ)
  let Nc := 3 * (8 * (S.L : ℝ) + 2)^4
  let J : Forms := HL h (Λ i)
  let g : Forms := fun ν => walkUnitSourceCorrection U h b κ (Λ i ν)
  let K : Module.End ℂ Forms := GsD T hG (fun _ => True) logM W 1 D (aC_ne T)
  have hK : Glocal = K := hOp.vector
  have hSrcB := (hSrc i).2
  have hSrcD (ν : Fin 4) (z : Fine) (hz : z ∉ S.ef ⁻¹' ΩD) : Λ i ν z = 0 :=
    (hSrc i).1.2 ν z (fun hz' => hz hz'.1)
  have hm : 0 ≤ m := div_nonneg (zero_le_one.trans hCh) (sM_pos (S := S) q.1).le
  have ha : 0 ≤ a := mul_nonneg (a0_pos S).le (aB_pos S y).le
  have hRoom : m * a ≤ Ch := hNear.2.2.2.2.2
  have hCut (z : Fine) : |h z| ≤ 1 := by
    have H := (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S z)
    exact (abs_of_nonneg H.1).trans_le H.2
  have hVal (v : Forms) (ν : Fin 4) (z : Fine) : ‖HL h v ν z‖ ≤ ‖v ν z‖ := by
    change ‖(h z : ℂ) • v ν z‖ ≤ _
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (hCut z) (norm_nonneg _)).trans_eq (one_mul _)
  have hΛ (ν : Fin 4) : ‖Λ i ν‖ ≤ ‖Λ‖ := (norm_le_pi_norm _ ν).trans (norm_le_pi_norm _ i)
  have hEnlarged (ν : Fin 4) (z : Fine) (hz : z ∉ walkCubeEnlargedBlock p) : Λ i ν z = 0 := by
    apply hSrcB ν z
    intro hz'
    have hd := dinf_le_half S hz'
    have hHalf := Blocks.two_half_add_one S.L_odd (S.toDomSeq.sc p.1)
    exact hz (show Blocks.dinf z p.1 < S.L ^ S.toDomSeq.sc p.1 by omega)
  have gBounds (ν : Fin 4) (z : Fine) := retained_walk_unit_source_correction hp hNearP
    hLeib h b κ (Λ i ν) (hFirst b κ) (hEnlarged ν) z
  have hg : ‖g‖ ≤ 2 * m * ‖Λ‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro ν
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro z
    exact (gBounds ν z).2.trans (mul_le_mul_of_nonneg_left (hΛ ν) (by positivity))
  have hmono := tcube_mono S q.1 c (by decide : 0 ≤ 3)
  obtain ⟨yT, hTy, hTyScale, hTyBlk⟩ := retained_walk_unit_local_block hGeo y (hmono hy)
  obtain ⟨pT, hTp, _, hTpBlk⟩ := retained_walk_unit_local_block hGeo p (hmono hp)
  have hTySp : a0 T * aB T yT = a := congrArg (a0 S * ·) hTyScale
  have hxT : x ∈ Blk T.toDomSeq (T.toDomSeq.sc yT.1) yT.1 := hTyBlk ▸ hx
  have hSelf (w : Bp S) : w.1 ∈ block[w] := by
    have hmem := mem_blk_bc S w.1
    rwa [bc_of_detB S w.2] at hmem
  have hClip (w : Bp S) (hw : w ∈ walkCubeNearBlocks p) :
      (↑block[w] : Set Fine) ⊆ tcube S q.1 c 3 :=
    (((hNearP.1 p hp).2.2 w hw).2).trans (tcube_mono S q.1 c (by decide : 1 ≤ 3))
  have hpNear : p ∈ walkCubeNearBlocks p := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, p.1, hSelf p, by rw [dinf_self'' S]; omega⟩
  have hCompare (w : Bp S) (wT : Bp T) (hwT : wT.1 = w.1) :
      Real.exp (-(δ * dB T yT wT)) ≤ Real.exp (-(δ * dB S y w)) := by
    apply Real.exp_le_exp.mpr
    change -(δ * T.dF yT.1 wT.1) ≤ -(δ * S.dF y.1 w.1)
    rw [hTy, hwT]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (hGeo.distance y.1 w.1) hδ)
  have hDirect : ‖Glocal (vectorSignedDiff b (aC S) U κ J) μ x‖ ≤ B₀ * a * (R * ‖Λ‖) := by
    have hJblock (ν : Fin 4) (z : Fine) (hz : z ∉ block[p]) : J ν z = 0 := by
      change (h z : ℂ) • Λ i ν z = 0
      rw [hSrcB ν z hz, smul_zero]
    have hJdom : VecUnits.SuppIn D J := by
      intro ν z hz
      by_cases hzp : z ∈ block[p]
      · have hz' : z ∉ S.ef ⁻¹' ΩD := fun hz' => hz ((hGeo.clipped z (hClip p hpNear hzp)).mpr hz')
        change (h z : ℂ) • Λ i ν z = 0
        rw [hSrcD ν z hz', smul_zero]
      · exact hJblock ν z hzp
    let Js : Fin 4 → Forms := fun ν => if ν = κ then J else 0
    have hJsB (ν : Fin 4) : VecUnits.SuppIn
        (↑(Blk T.toDomSeq (T.toDomSeq.sc pT.1) pT.1) : Set (Site (SequenceAverages.N0 T))) (Js ν) := by
      intro μ' z hz
      have hzp : z ∉ block[p] := hTpBlk ▸ hz
      by_cases hν : ν = κ
      · simpa only [Js, ite_eq_left hν] using hJblock μ' z hzp
      · rw [show Js ν = 0 from ite_eq_right hν]
        rfl
    have hJsV (ν μ' : Fin 4) (z : Fine) : ‖Js ν μ' z‖ ≤ ‖Λ‖ := by
      by_cases hν : ν = κ
      · simpa only [Js, ite_eq_left hν] using
          (hVal (Λ i) μ' z).trans ((norm_le_pi_norm _ z).trans (hΛ μ'))
      · simpa only [Js, ite_eq_right hν, Pi.zero_apply, norm_zero] using norm_nonneg Λ
    have hDirect := (hPhys.sourcePointwise yT pT x hxT b b μ κ Js ‖Λ‖ (norm_nonneg _) hJsV).1 hJsB
    change ‖K (physicalVectorDivergence (S := S) b (aC S) W Js) μ x‖ ≤
      (B₀ * Real.exp (-(δ * dB T yT pT))) * ((a0 T * aB T yT) * ‖Λ‖) at hDirect
    rw [show physicalVectorDivergence (S := S) b (aC S) W Js = vectorSignedDiff b (aC S) W κ J from
      retained_vector_signed_source_one W b κ J, hTySp] at hDirect
    have hFrame : vectorSignedDiff (T := S) b (aC S) U κ J =
        vectorSignedDiff (T := S) b (aC S) W κ J :=
      retained_vector_signedDiff_frame (S := T) b κ hUW J hJdom
    rw [hK, hFrame]
    calc
      _ ≤ (B₀ * Real.exp (-(δ * dB T yT pT))) * (a * ‖Λ‖) := hDirect
      _ ≤ (B₀ * R) * (a * ‖Λ‖) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hCompare p pT hTp) hB₀) (by positivity)
      _ = _ := by ring
  have hBlock (w : Bp S) (hw : w ∈ walkCubeNearBlocks p) :
      ‖Glocal (fun ν => Set.indicator (↑block[w] : Set Fine) (g ν)) μ x‖ ≤
        B₀ * a^2 * ‖g‖ * Real.exp (-(δ * dB S y w)) := by
    obtain ⟨wT, hTw, _, hTwBlk⟩ := retained_walk_unit_local_block hGeo w (hClip w hw (hSelf w))
    let v : Forms := fun ν => Set.indicator (↑block[w] : Set Fine) (g ν)
    have hVb : VecUnits.SuppIn
        (↑(Blk T.toDomSeq (T.toDomSeq.sc wT.1) wT.1) : Set (Site (SequenceAverages.N0 T))) v := by
      intro ν z hz
      rw [hTwBlk] at hz
      exact Set.indicator_of_notMem hz _
    have hV (ν : Fin 4) (z : Fine) : ‖v ν z‖ ≤ ‖g‖ := by
      simp only [v, Set.indicator_apply]
      split
      · exact (norm_le_pi_norm _ z).trans (norm_le_pi_norm _ ν)
      · simp
    have H := (hPhys.pointwise yT wT x hxT b μ κ v ‖g‖ (norm_nonneg _) hV hVb).1
    change ‖K v μ x‖ ≤ (B₀ * Real.exp (-(δ * dB T yT wT))) * ((a0 T * aB T yT)^2 * ‖g‖) at H
    rw [hTySp] at H
    change ‖Glocal v μ x‖ ≤ _
    rw [hK]
    calc
      _ ≤ (B₀ * Real.exp (-(δ * dB T yT wT))) * (a^2 * ‖g‖) := H
      _ ≤ (B₀ * Real.exp (-(δ * dB S y w))) * (a^2 * ‖g‖) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hCompare w wT hTw) hB₀) (by positivity)
      _ = _ := by ring
  have hSum := retained_vector_walk_unit_source_sum (C := B₀ * a^2 * ‖g‖) (by positivity)
    y p hp hNear g (fun ν z => (gBounds ν z).1) Glocal μ x hBlock
  have hErr : ‖Glocal g μ x‖ ≤ 2 * Nc * B₀ * m * a^2 * E * (R * ‖Λ‖) := by
    calc
      _ ≤ Nc * E * (B₀ * a^2 * ‖g‖) * R := hSum
      _ ≤ Nc * E * (B₀ * a^2 * (2 * m * ‖Λ‖)) * R := by gcongr
      _ = _ := by ring
  refine (hVal _ μ x).trans ?_
  have hSplit : HL h (vectorSignedDiff b (aC S) U κ (Λ i)) = vectorSignedDiff b (aC S) U κ J - g :=
    retained_vector_walk_unit_source_split hLeib h b κ (Λ i)
  rw [hSplit, map_sub, Pi.sub_apply, Pi.sub_apply]
  refine (norm_sub_le _ _).trans (le_trans (vec_units_i_FD hRoom ha hB₀ (by dsimp only [R]; positivity)
    (by dsimp only [Nc]; positivity) (by dsimp only [E]; positivity) hDirect hErr) ?_)
  change (1 + 2 * Nc * Ch * E) * B₀ * a * (R * ‖Λ‖) ≤ (1 + 2 * Nc * Ch * E) * B₀ * a * R * ‖Λ‖
  exact le_of_eq (by ring)

end

end CoreLean.WalkLocal
