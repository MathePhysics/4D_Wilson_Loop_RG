module

public import CoreLean.RetainedVectorCommutatorFactorSource
public import CoreLean.RetainedWalkUnitsHolder

@[expose] public section

/-! The physical first-gradient Hölder estimate at the retained vector inverse. -/
namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge SequenceAverages SequenceOperators PairConcrete SFBounds SmallFieldBlocks Transports
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ} [NeZero N]
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
set_option quotPrecheck false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1

/-- Transport the scalar cutoff data to the copied block of the local
sequence, with the same two norms. -/
theorem retained_vector_local_holder_cutoff
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {q : (toScales S hM hR).Idx} (hq : (toDomains S hM hR).InD q)
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (hGeo : RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD)
    (y : Bp S) (hy : y.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 3)
    (β : ℝ) (ζ : Fine → ℝ) (hζ : ∀ z ∉ walkCubeEnlargedBlock y, ζ z = 0) :
    let T := cubeT hM hR hq hme heM
    ∃ yT : Bp T, yT.1 = y.1 ∧ aB T yT = aB S y ∧
      BlockHolderCutoff T yT β ζ ‖ζ‖ (walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ) := by
  intro T
  obtain ⟨yT, hyT, hyScale, _⟩ := retained_walk_unit_local_block hGeo y hy
  have hSc : T.toDomSeq.sc yT.1 = S.toDomSeq.sc y.1 := hyT ▸ hGeo.scale y.1 hy
  have hCut := retained_walk_unit_holder_cutoff y β ζ hζ
  refine ⟨yT, hyT, hyScale, ?_, hCut.norm_le, ?_⟩
  · intro z hz
    rw [hSc, hyT] at hz
    exact hCut.supported z hz
  · intro z z' hz
    rw [hSc] at hz
    rw [hyScale]
    exact hCut.modulus z z' hz

set_option maxHeartbeats 2600000 in
/-- The principal first-gradient term in the output Holder estimate has
the same coefficient as the physical local kernel, up to the conversion
from the reference norm. -/
theorem retained_vector_factor_DF_holder_principal {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {q : (toScales S hM hR).Idx} (hq : (toDomains S hM hR).InD q)
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (hGeo : RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD)
    {U V W : Config N (SequenceAverages.N0 S)} {c_sf δ β β₀ ε B₀ Bβ B'₀ B'β : ℝ}
    (hδ : 0 ≤ δ) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hβ₀ : β ≤ β₀) (hBβ : 0 ≤ Bβ)
    (hTransport : RetainedWalkCubeTransport U V q.1 (cubeC hM hR (q := q)) c_sf)
    (y p : Bp S) (hy : y.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
    (hp : p.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 3)
    (ζ : Fine → ℝ) (hζ : ∀ z ∉ walkCubeEnlargedBlock y, ζ z = 0)
    (J : Forms) {A : ℝ} (hA : 0 ≤ A) (hJ : VecUnits.SuppIn (walkCubeEnlargedBlock p) J)
    (hJV : ∀ μ z, ‖J μ z‖ ≤ A) (b : Bool) (κ μ : Fin 4) :
    let T := cubeT hM hR hq hme heM
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
    let D := T.ef ⁻¹' Ω
    (∀ ν z, z ∈ nearD T D → U ν z = W ν z) →
    CubeSmallFieldOperatorAgreement (S := T) hG D U W →
    VectorPhysicalPropagatorClaims (S := T) hG Ω V W δ β₀ ε B₀ Bβ B'₀ B'β →
    let K : Module.End ℂ Forms := GsD T hG (fun _ => True) logM U 1 D (aC_ne T)
    walkUnitHolder U y β (hmulL ζ (vectorSignedDiff b (aC S) U κ (K J) μ)) ≤
      6 * (Bβ * Real.exp (-(δ * dB S y p))) *
        ((a0 S * aB S y) * ((‖ζ‖ + walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ) * A)) := by
  intro T Ω D hUW hOp hPhys K
  let K' : Module.End ℂ Forms := GsD T hG (fun _ => True) logM W 1 D (aC_ne T)
  let c := cubeC hM hR (q := q)
  have hBox := tcube_mono S q.1 c (by decide : 0 ≤ 3)
  obtain ⟨yT, hyT, hyScale, hCut⟩ := retained_vector_local_holder_cutoff hM hR hme heM hq hGeo y (hBox hy) β ζ hζ
  obtain ⟨pT, hpT, hpScale, _⟩ := retained_walk_unit_local_block hGeo p hp
  let Z₀ := ‖ζ‖
  let Zβ := walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ
  have hZ₀ : 0 ≤ Z₀ := norm_nonneg _
  have hZβ : 0 ≤ Zβ := holderNorm_nonneg
  have hJt (i : Fin 4) (z : Fine) (hz : aB T pT ≤ (Blocks.dinf z pT.1 : ℝ)) : J i z = 0 := by
    rw [hpT, hpScale] at hz
    apply hJ i z
    unfold aB at hz
    exact not_lt_of_ge (by exact_mod_cast hz)
  have h := hPhys.outputHolder yT pT β hβ hβ₀ ζ Z₀ Zβ hZ₀ hZβ hCut b μ κ J A hA hJt hJV
  let v : Forms := K' J
  have hSupp : VecUnits.SuppIn D v := fun i z hz => GsD_out hG T W 1 D (aC_ne T) J i hz
  have hFrame : vectorSignedDiff (T := S) b (aC S) U κ (K J) = vectorSignedDiff (T := S) b (aC S) W κ v := by
    have hEq : K = K' := hOp.vector
    rw [hEq]
    exact retained_vector_signedDiff_frame (S := T) b κ hUW v hSupp
  rw [hFrame]
  let g := hmulL ζ (vectorSignedDiff (T := S) b (aC S) W κ v μ)
  have hg (z : Fine) (hz : z ∉ walkCubeEnlargedBlock y) : g z = 0 := by
    change (ζ z : ℂ) • vectorSignedDiff (T := S) b (aC S) W κ v μ z = 0
    rw [hζ z hz, Complex.ofReal_zero, zero_smul]
  let a := a0 S * aB S y
  have ha : a0 T * aB T yT = a := congrArg (a0 S * ·) hyScale
  let H := (Bβ * Real.exp (-(δ * dB T yT pT))) * (a * ((Z₀ + Zβ) * A))
  have hGlob := h.2
  rw [ha] at hGlob
  have hSup : ‖g‖ ≤ H := by
    have hLoc := h.1
    rw [ha] at hLoc
    exact (le_add_of_nonneg_left (holderNorm_nonneg (U := W))).trans hLoc
  have hMain := retained_walk_unit_holder_of_cutoff hTransport y hy hβ hβ₁ g hg hGlob hSup
  have hDist : dB S y p ≤ dB T yT pT := by
    change S.dF y.1 p.1 ≤ T.dF yT.1 pT.1
    rw [hyT, hpT]
    exact hGeo.distance _ _
  have hExp := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hDist hδ))
  have hA' : 0 ≤ a * ((Z₀ + Zβ) * A) :=
    mul_nonneg (mul_nonneg (a0_pos S).le (aB_pos S y).le) (mul_nonneg (add_nonneg hZ₀ hZβ) hA)
  exact hMain.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp hBβ) hA') (by norm_num)).trans_eq (by ring))

set_option maxHeartbeats 2400000 in
/-- The local value and first signed gradient throughout an output
neighbourhood, for a source on a single nearby input block. -/
theorem retained_vector_green_near_block {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {q : (toScales S hM hR).Idx} (hq : (toDomains S hM hR).InD q)
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (hGeo : RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD)
    {U V W : Config N (SequenceAverages.N0 S)} {δ Ch β ε B₀ Bβ B'₀ B'β : ℝ} (hδ : 0 ≤ δ) (hB₀ : 0 ≤ B₀)
    (y p : Bp S) (hy : y.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
    (hp : p.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
    (hNear : RetainedWalkCubeNeighbourhood q.1 (cubeC hM hR (q := q)) δ Ch y p)
    (r : Bp S) (hr : r ∈ walkCubeNearBlocks p)
    (J : Forms) {A : ℝ} (hA : 0 ≤ A) (hJ : VecUnits.SuppIn (↑block[r] : Set Fine) J)
    (hJV : ∀ μ z, ‖J μ z‖ ≤ A) :
    let T := cubeT hM hR hq hme heM
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
    let D := T.ef ⁻¹' Ω
    (∀ κ z, z ∈ nearD T D → U κ z = W κ z) →
    CubeSmallFieldOperatorAgreement (S := T) hG D U W →
    VectorPhysicalPropagatorClaims (S := T) hG Ω V W δ β ε B₀ Bβ B'₀ B'β →
    let K : Module.End ℂ Forms := GsD T hG (fun _ => True) logM U 1 D (aC_ne T)
    let a := a0 S * aB S y
    let E := Real.exp (34 * S.L * δ) * Real.exp (-(δ * dB S y p))
    ∀ z : Fine, Blocks.dinf z y.1 ≤ 4 * S.L ^ S.toDomSeq.sc y.1 → ∀ μ : Fin 4,
      ‖K J μ z‖ ≤ B₀ * ((S.L : ℝ) * a)^2 * E * A ∧
      ∀ b κ, ‖vectorSignedDiff (T := S) b (aC S) U κ (K J) μ z‖ ≤ B₀ * ((S.L : ℝ) * a) * E * A := by
  classical
  intro T Ω D hUW hOp hPhys K a E z hz μ
  let c := cubeC hM hR (q := q)
  let zB : Bp S := ⟨bc S.toDomSeq z, bc_mem_detB S z⟩
  have hzB : z ∈ block[zB] := mem_blk_bc S z
  have hzNear : zB ∈ walkCubeNearBlocks y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hzB, hz⟩
  have hCore (s : Bp S) (hs : s.1 ∈ tcube S q.1 c 0) (w : Bp S) (hw : w ∈ walkCubeNearBlocks s) :
      w.1 ∈ tcube S q.1 c 3 := by
    have hSelf := mem_blk_bc S w.1
    rw [bc_of_detB S w.2] at hSelf
    exact tcube_mono S q.1 c (by decide : 1 ≤ 3) (((hNear.1 s hs).2.2 w hw).2 hSelf)
  obtain ⟨zT, hzT, hzScale, hzBlk⟩ := retained_walk_unit_local_block hGeo zB (hCore y hy zB hzNear)
  obtain ⟨pT, hpT, _, hpBlk⟩ := retained_walk_unit_local_block hGeo r (hCore p hp r hr)
  have hzMem : z ∈ Blk T.toDomSeq (T.toDomSeq.sc zT.1) zT.1 := hzBlk ▸ hzB
  have hJt : VecUnits.SuppIn (↑(Blk T.toDomSeq (T.toDomSeq.sc pT.1) pT.1) : Set (Site (SequenceAverages.N0 T))) J :=
    fun i x hx => hJ i x (hpBlk ▸ hx)
  let K' : Module.End ℂ Forms := GsD T hG (fun _ => True) logM W 1 D (aC_ne T)
  have hK : K = K' := hOp.vector
  have hSupp : VecUnits.SuppIn D (K' J) := fun i x hx => GsD_out hG T W 1 D (aC_ne T) J i hx
  have hDist : dB S zB r ≤ dB T zT pT := by
    change S.dF zB.1 r.1 ≤ T.dF zT.1 pT.1
    rw [hzT, hpT]
    exact hGeo.distance _ _
  have hDecay : Real.exp (-(δ * dB T zT pT)) ≤ E :=
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hDist hδ))).trans (hNear.2.1 z hz r hr).1
  have ha : a0 T * aB T zT ≤ S.L * a := by
    rw [hzScale]
    have h := mul_le_mul_of_nonneg_left ((hNear.1 y hy).2.2 zB hzNear).1 (a0_pos S).le
    convert h using 1; unfold a; ring
  have ha₀ : 0 ≤ a0 T * aB T zT := mul_nonneg (a0_pos T).le (aB_pos T zT).le
  have hAE : 0 ≤ B₀ * E := mul_nonneg hB₀ (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  rw [hK]
  constructor
  · have H := (hPhys.pointwise zT pT z hzMem true μ μ J A hA hJV hJt).1
    change ‖K' J μ z‖ ≤ (B₀ * Real.exp (-(δ * dB T zT pT))) * ((a0 T * aB T zT)^2 * A) at H
    have hScale := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha₀ ha 2) hA
    exact H.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hDecay hB₀) hScale (by positivity) hAE).trans_eq (by ring))
  · intro b κ
    have hFrame : vectorSignedDiff (T := S) b (aC S) U κ (K' J) = vectorSignedDiff (T := S) b (aC S) W κ (K' J) :=
      retained_vector_signedDiff_frame (S := T) b κ hUW (K' J) hSupp
    have H := (hPhys.pointwise zT pT z hzMem b μ κ J A hA hJV hJt).2.1
    change ‖vectorSignedDiff (T := S) b (aC S) W κ (K' J) μ z‖ ≤
      (B₀ * Real.exp (-(δ * dB T zT pT))) * ((a0 T * aB T zT) * A) at H
    rw [hFrame]
    have hScale := mul_le_mul_of_nonneg_right ha hA
    exact H.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hDecay hB₀) hScale (by positivity) hAE).trans_eq (by ring))

end

end CoreLean.WalkLocal
