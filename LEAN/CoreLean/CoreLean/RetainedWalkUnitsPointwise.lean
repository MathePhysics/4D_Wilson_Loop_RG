module

public import CoreLean.RetainedWalkCube
public import CoreLean.RetainedWalkCubeLocal
public import CoreLean.PropagatorsCorPhysicalAssembly
public import CoreLean.VecWalkUnits

@[expose] public section

/-! Pointwise estimates for the local scalar walk factors. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge SmallFieldBlocks SFBounds SequenceAverages SequenceOperators PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ} [NeZero N]
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "J" => Form0 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
set_option quotPrecheck false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1

omit [NeZero N] in
/-- Convert the partition Lipschitz estimate into the physical signed first
difference at either orientation of a fine bond. -/
theorem retained_walk_unit_cutoff_first
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (q : (toScales S hM hR).Idx) {Ch : ℝ} (hCh : 0 ≤ Ch)
    (hLip : ∀ x x' : Fin 4 → ℝ,
      |(toDomainsDirichlet S hM hR hD).hpu q x - (toDomainsDirichlet S hM hR hD).hpu q x'| ≤
        Ch * PartitionUnity.dT (toScales S hM hR).hℓ x x' / (toScales S hM hR).s q.1)
    (b : Bool) (i : Fin 4) (z : Fine) :
    ‖walkCubeCutoffDifference b i (hWDir S hM hR hD q) z‖ ≤ Ch / sM S q.1 := by
  let z' := walkCubeShift (S := S) b i z
  have hd : Blocks.dinf z' z ≤ 1 := by
    cases b
    · exact dinf_sub_unit z i
    · exact dinf_add_unit z i
  have hd' : (Blocks.dinf z' z : ℝ) ≤ 1 := by exact_mod_cast hd
  have hη := a0_pos S
  have hSize := sM_pos (S := S) q.1
  have h := hLip (lift S z') (lift S z)
  rw [dT_lift] at h
  change |hWDir S hM hR hD q z' - hWDir S hM hR hD q z| ≤
    Ch * ((Blocks.dinf z' z : ℝ) * a0 S) / sM S q.1 at h
  have h' := h.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd' hη.le) hCh) hSize.le)
  unfold walkCubeCutoffDifference
  change ‖(aC S)⁻¹ * ((hWDir S hM hR hD q z' : ℂ) - (hWDir S hM hR hD q z : ℂ))‖ ≤ _
  rw [norm_mul, norm_inv, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hη.le, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left h' (inv_nonneg.mpr hη.le)).trans_eq ?_
  field_simp

omit [NeZero N] in
/-- A determining block with its original centre and site set in the local sequence. -/
theorem retained_walk_unit_local_block
    {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
    {e m' : ℕ} {hme : m' + 1 ≤ e} {heM : e + 1 ≤ S.mM}
    {q : (toScales S hM hR).Idx} {hq : (toDomains S hM hR).InD q}
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (hGeo : RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD)
    (y : Bp S) (hy : y.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 3) :
    let T := cubeT hM hR hq hme heM
    ∃ p : Bp T, p.1 = y.1 ∧ aB T p = aB S y ∧
      Blk T.toDomSeq (T.toDomSeq.sc p.1) p.1 = block[y] := by
  intro T
  have hb := (hGeo.block y.1 hy).trans (bc_of_detB S y.2)
  let p : Bp T := ⟨y.1, hb ▸ bc_mem_detB T y.1⟩
  refine ⟨p, rfl, ?_, ?_⟩
  · show (T.L : ℝ)^(T.toDomSeq.sc y.1) = (S.L : ℝ)^(S.toDomSeq.sc y.1)
    rw [hGeo.scale y.1 hy]
  · have hs := hGeo.blockSites y.1 hy
    dsimp only at hs
    rw [hb, bc_of_detB S y.2] at hs
    exact hs

/-- The source introduced when the cutoff is passed through a signed difference. -/
def walkUnitSourceCorrection (U : Cfg) (h : Fine → ℝ) (b : Bool) (i : Fin 4) (f : J) : J :=
  fun z => walkCubeCutoffDifference b i h z • walkCubeShiftTransport U b i f z

omit [NeZero N] in
/-- Split the cutoff source before applying any of the local Green operators. -/
theorem retained_walk_unit_source_split {U : Cfg} {j : ℕ} {c : Tor (ellT S.L S.mT)}
    (hLeibniz : RetainedWalkCubeLeibniz U j c) (h : Fine → ℝ) (b : Bool) (i : Fin 4) (f : J) :
    hmulL h (signedDiff (T := S) b (aC S) U i f) =
      signedDiff (T := S) b (aC S) U i (hmulL h f) - walkUnitSourceCorrection U h b i f := by
  funext z
  exact (hLeibniz b i z h f).2.1

omit [NeZero N] in
/-- The source correction is contained in the one-bond enlargement of
the input support and has the sharp transport factor two. -/
theorem retained_walk_unit_source_correction {U : Cfg} {j : ℕ} {c : Tor (ellT S.L S.mT)}
    {δ Ch m : ℝ} {p : Bp S}
    (hp : p.1 ∈ tcube S j c 0)
    (hNear : RetainedWalkCubeNeighbourhood j c δ Ch p p)
    (hLeibniz : RetainedWalkCubeLeibniz U j c) (h : Fine → ℝ) (b : Bool) (i : Fin 4) (f : J)
    (hFirst : ∀ z, ‖walkCubeCutoffDifference b i h z‖ ≤ m)
    (hf : ∀ z ∉ walkCubeEnlargedBlock p, f z = 0) (z : Fine) :
    (S.L ^ S.toDomSeq.sc p.1 < Blocks.dinf z p.1 → walkUnitSourceCorrection U h b i f z = 0) ∧
    ‖walkUnitSourceCorrection U h b i f z‖ ≤ 2 * m * ‖f‖ := by
  let z' := walkCubeShift (S := S) b i z
  have hm : 0 ≤ m := (norm_nonneg _).trans (hFirst z)
  by_cases hz : z' ∈ walkCubeEnlargedBlock p
  · have hd₁ : Blocks.dinf z' z ≤ 1 := by
      cases b
      · exact dinf_sub_unit z i
      · exact dinf_add_unit z i
    have hd₂ : Blocks.dinf z' p.1 < S.L ^ S.toDomSeq.sc p.1 := hz
    have hd₃ := Blocks.dinf_triangle z z' p.1
    rw [Blocks.dinf_comm z z'] at hd₃
    have hdist : Blocks.dinf z p.1 ≤ S.L ^ S.toDomSeq.sc p.1 := by omega
    refine ⟨fun hn => (not_lt_of_ge hdist hn).elim, ?_⟩
    have hzCube := walkCube_near_region hNear p hp (hdist.trans (by omega))
    have hT := ((hLeibniz b i z h f).2.2 hzCube).1
    have hT' := hT.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm f z') (by norm_num))
    rw [walkUnitSourceCorrection, norm_smul]
    exact (mul_le_mul (hFirst z) hT' (norm_nonneg _) hm).trans_eq (by ring)
  · have h0 : f z' = 0 := hf z' hz
    simp only [walkUnitSourceCorrection, walkCubeShiftTransport, ← show z' = walkCubeShift b i z from rfl,
      h0, Ad, mul_zero, zero_mul, smul_zero, norm_zero]
    exact ⟨fun _ => trivial, by positivity⟩

omit [NeZero N] in
/-- A source from the signed shift splits over the counted neighbouring blocks. -/
theorem retained_walk_unit_source_blocks (p : Bp S) (f : J)
    (hf : ∀ z, S.L ^ S.toDomSeq.sc p.1 < Blocks.dinf z p.1 → f z = 0) :
    ∑ w ∈ walkCubeNearBlocks p, Set.indicator (↑block[w] : Set Fine) f = f := by
  classical
  funext z
  rw [Finset.sum_apply]
  by_cases hz : Blocks.dinf z p.1 ≤ S.L ^ S.toDomSeq.sc p.1
  · let y : Bp S := ⟨bc S.toDomSeq z, bc_mem_detB S z⟩
    have hz' : z ∈ block[y] := mem_blk_bc S z
    have hy : y ∈ walkCubeNearBlocks p := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, z, hz', hz.trans (by omega)⟩
    rw [Finset.sum_eq_single y, Set.indicator_of_mem hz']
    · intro w _ hne
      exact Set.indicator_of_notMem (fun hw => hne (Subtype.ext ((bc_of_mem_blk S.toDomSeq w.2 hw).symm))) f
    · exact fun hn => (hn hy).elim
  · have hfz := hf z (Nat.lt_of_not_ge hz)
    simp [Set.indicator_apply, hfz]

omit [NeZero N] in
/-- Sum the local Green estimates for a source supported in the
one-bond enlargement of its input block. -/
theorem retained_walk_unit_source_sum {j : ℕ} {c : Tor (ellT S.L S.mT)}
    {δ Ch A : ℝ} (hA : 0 ≤ A) (y p : Bp S)
    (hp : p.1 ∈ tcube S j c 0)
    (hNear : RetainedWalkCubeNeighbourhood j c δ Ch y p)
    (f : J) (hf : ∀ z, S.L ^ S.toDomSeq.sc p.1 < Blocks.dinf z p.1 → f z = 0)
    (G : Module.End ℂ J) (x : Fine)
    (hBlock : ∀ w ∈ walkCubeNearBlocks p,
      ‖G (Set.indicator (↑block[w] : Set Fine) f) x‖ ≤ A * Real.exp (-(δ * dB S y w))) :
    ‖G f x‖ ≤ (3 * (8 * (S.L : ℝ) + 2)^4) * Real.exp (34 * (S.L : ℝ) * δ) *
      A * Real.exp (-(δ * dB S y p)) := by
  have hSelf : Blocks.dinf y.1 y.1 ≤ 4 * S.L ^ S.toDomSeq.sc y.1 := by
    rw [dinf_self'' S]
    omega
  let R := Real.exp (34 * (S.L : ℝ) * δ) * Real.exp (-(δ * dB S y p))
  have hDecay (w : Bp S) (hw : w ∈ walkCubeNearBlocks p) :
      Real.exp (-(δ * dB S y w)) ≤ R := by
    have hd := (hNear.2.1 y.1 hSelf w hw).1
    rw [bc_of_detB S y.2] at hd
    exact hd
  have hCard : ((walkCubeNearBlocks p).card : ℝ) ≤ 3 * (8 * (S.L : ℝ) + 2)^4 := by
    exact_mod_cast (hNear.1 p hp).2.1
  calc
    ‖G f x‖ = ‖∑ w ∈ walkCubeNearBlocks p, G (Set.indicator (↑block[w] : Set Fine) f) x‖ := by
      rw [← Finset.sum_apply, ← map_sum, retained_walk_unit_source_blocks p f hf]
    _ ≤ ∑ w ∈ walkCubeNearBlocks p, ‖G (Set.indicator (↑block[w] : Set Fine) f) x‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _w ∈ walkCubeNearBlocks p, A * R := by
      exact Finset.sum_le_sum fun w hw => (hBlock w hw).trans (mul_le_mul_of_nonneg_left (hDecay w hw) hA)
    _ = ((walkCubeNearBlocks p).card : ℝ) * (A * R) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * (8 * (S.L : ℝ) + 2)^4) * (A * R) :=
      mul_le_mul_of_nonneg_right hCard (mul_nonneg hA (by dsimp only [R]; positivity))
    _ = _ := by dsimp only [R]; ring

set_option maxHeartbeats 2100000 in
-- Keep the coefficients and block transports of the same local Green operator.
/-- The output difference of the localized scalar Green operator with
the coefficient (2C_h) prior to the common walk-unit constant. -/
theorem retained_walk_unit_DF_pointwise {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {q : (toScales S hM hR).Idx} (hq : (toDomains S hM hR).InD q)
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (hGeo : RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD)
    {U V W : Cfg} {δ Ch β ε B₀ Bβ Bε₀ Bεβ : ℝ}
    (hδ : 0 ≤ δ) (hCh : 1 ≤ Ch) (hB₀ : 0 ≤ B₀)
    (hLeibniz : RetainedWalkCubeLeibniz U q.1 (cubeC hM hR (q := q)))
    (y p : Bp S) (hy : y.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
    (hp : p.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0) (x : Fine) (hx : x ∈ block[y])
    (h : Fine → ℝ) (hh : ∀ z, |h z| ≤ 1)
    (hFirst : ∀ b i z, ‖walkCubeCutoffDifference b i h z‖ ≤ Ch / sM S q.1)
    (hRoom : (Ch / sM S q.1) * (a0 S * aB S y) ≤ Ch)
    (f : J) (hfLie : ∀ z, f z ∈ G.lieC) (hfBlock : ∀ z, z ∉ block[p] → f z = 0)
    (b : Bool) (i : Fin 4) :
    let T := cubeT hM hR hq hme heM
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
    let D := T.ef ⁻¹' Ω
    (∀ κ z, z ∈ nearD T D → U κ z = W κ z) →
    CubeSmallFieldOperatorAgreement (S := T) hG D U W →
    ScalarPhysicalPropagatorClaims (S := T) hG Ω V W δ β ε B₀ Bβ Bε₀ Bεβ →
    let F : J := hmulL h (Gp T hG (fun _ => True) logM U 1 D (hmulL h f))
    ‖signedDiff (T := S) b (aC S) U i F x‖ ≤
      2 * Ch * B₀ * (a0 S * aB S y) * (Real.exp (-(δ * dB S y p)) * ‖f‖) := by
  intro T Ω D hUW hOps hBounds F
  let g : J := hmulL h f
  let v : J := Gp T hG (fun _ => True) logM U 1 D g
  let w : J := Gp T hG (fun _ => True) logM W 1 D g
  have hvw : v = w := congrArg (fun K : Module.End ℂ J => K g) hOps.scalar
  have hgLie (z : Fine) : g z ∈ G.lieC := (G.lieCSubmodule hG).smul_mem _ (hfLie z)
  have hgVal (z : Fine) : ‖g z‖ ≤ ‖f‖ := by
    change ‖(h z : ℂ) • f z‖ ≤ ‖f‖
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact ((mul_le_mul_of_nonneg_right (hh z) (norm_nonneg _)).trans_eq (one_mul _)).trans
      (norm_le_pi_norm f z)
  let c := cubeC hM hR (q := q)
  have hBox := tcube_mono S q.1 c (by decide : 0 ≤ 3)
  obtain ⟨yT, hyT, hyScale, hyBlock⟩ := retained_walk_unit_local_block hGeo y (hBox hy)
  obtain ⟨pT, hpT, _, hpBlock⟩ := retained_walk_unit_local_block hGeo p (hBox hp)
  have hSupp (z : Fine) (hz : z ∉ Blk T.toDomSeq (T.toDomSeq.sc pT.1) pT.1) : g z = 0 := by
    rw [hpBlock] at hz
    change (h z : ℂ) • f z = 0
    rw [hfBlock z hz, smul_zero]
  have hxT : x ∈ Blk T.toDomSeq (T.toDomSeq.sc yT.1) yT.1 := hyBlock ▸ hx
  have hwB := hBounds.pointwise yT pT x hxT g ‖f‖ (norm_nonneg _) hgLie hSupp hgVal
  have hwS : ∀ z, z ∉ D → w z = 0 := by
    intro z hz
    have hw := congrFun (Gp_supp T hG W 1 D (fun _ => True) logM g).1 z
    simpa only [piF0, LinearMap.coe_mk, AddHom.coe_mk, Set.indicator_of_notMem hz] using hw.symm
  have hSpan : a0 T * aB T yT = a0 S * aB S y := by rw [hyScale]
  have hDist : dB S y p ≤ dB T yT pT := by
    change S.dF y.1 p.1 ≤ T.dF yT.1 pT.1
    rw [hyT, hpT]
    exact hGeo.distance _ _
  let Q := Real.exp (-(δ * dB S y p))
  have hDecay : Real.exp (-(δ * dB T yT pT)) ≤ Q :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hDist hδ))
  let a := a0 S * aB S y
  have ha : 0 ≤ a := mul_nonneg (a0_pos S).le (aB_pos S y).le
  have hv : ‖v x‖ ≤ B₀ * a^2 * (Q * ‖f‖) := by
    rw [hvw]
    calc
      _ ≤ (B₀ * Real.exp (-(δ * dB T yT pT))) * (a^2 * ‖f‖) := by simpa only [hSpan] using hwB.1
      _ ≤ (B₀ * Q) * (a^2 * ‖f‖) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDecay hB₀) (by positivity)
      _ = _ := by ring
  have hvD : ‖signedDiff (T := S) b (aC S) U i v x‖ ≤ B₀ * a * (Q * ‖f‖) := by
    have hDiff : signedDiff (T := S) b (aC S) U i w x = signedDiff (T := S) b (aC S) W i w x :=
      congrFun (signedDiff_frame_eq (T := T) b (aC S) i hUW w hwS) x
    rw [hvw, hDiff]
    calc
      _ ≤ (B₀ * Real.exp (-(δ * dB T yT pT))) * (a * ‖f‖) := by
        have hPw := hwB.2.1 b i
        change ‖physicalScalarDifference T W b i w x‖ ≤
          (B₀ * Real.exp (-(δ * dB T yT pT))) * ((a0 T * aB T yT) * ‖f‖) at hPw
        have hSigned : physicalScalarDifference T W b i w x = signedDiff (T := S) b (aC S) W i w x :=
          congrFun (physicalScalarDifference_apply (S := T) W b i w) x
        rw [hSpan, hSigned] at hPw
        exact hPw
      _ ≤ (B₀ * Q) * (a * ‖f‖) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDecay hB₀) (by positivity)
      _ = _ := by ring
  have ht : ‖signedDiff (T := S) b (aC S) U i F x‖ ≤
      |h (walkCubeShift b i x)| * ‖signedDiff (T := S) b (aC S) U i v x‖ +
        ‖walkCubeCutoffDifference b i h x‖ * ‖v x‖ := by
    change ‖signedDiff (T := S) b (aC S) U i (hmulL h v) x‖ ≤ _
    rw [(hLeibniz b i x h v).1]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hQ : 0 ≤ Q * ‖f‖ := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  let dh := ‖walkCubeCutoffDifference b i h x‖
  have hAbs : |dh| = dh := abs_of_nonneg (norm_nonneg _)
  have hFirst' : |dh| ≤ Ch / sM S q.1 := hAbs.trans_le (hFirst b i x)
  exact vec_units_i_DF (hh _) hFirst' hRoom hCh ha hB₀ hQ
    hvD hv (by simpa only [hAbs] using ht) (norm_nonneg _) (norm_nonneg _)

omit [NeZero N] in
set_option maxHeartbeats 1000000 in
-- The translated input is split over the neighbouring blocks only once.
/-- The pointwise input difference of the scalar walk factor, from the
local signed source and value bounds at the same Green operator. -/
theorem retained_walk_unit_FD_pointwise {U : Cfg} {j : ℕ} {c : Tor (ellT S.L S.mT)}
    {δ Ch B₀ : ℝ} (hCh : 1 ≤ Ch) (hB₀ : 0 ≤ B₀) (y p : Bp S) (x : Fine)
    (hp : p.1 ∈ tcube S j c 0) (hNear : RetainedWalkCubeNeighbourhood j c δ Ch y p)
    (hNearP : RetainedWalkCubeNeighbourhood j c δ Ch p p)
    (hLeibniz : RetainedWalkCubeLeibniz U j c)
    (G : Module.End ℂ J) (h : Fine → ℝ) (hh : ∀ z, |h z| ≤ 1)
    (hFirst : ∀ b i z, ‖walkCubeCutoffDifference b i h z‖ ≤ Ch / sM S j)
    (f : J) (hf : ∀ z ∉ walkCubeEnlargedBlock p, f z = 0) (b : Bool) (i : Fin 4) :
    let a := a0 S * aB S y
    let D := signedDiff (T := S) b (aC S) U i
    let R := Real.exp (-(δ * dB S y p))
    let E := Real.exp (34 * (S.L : ℝ) * δ)
    let n := 3 * (8 * (S.L : ℝ) + 2)^4
    let g := walkUnitSourceCorrection U h b i f
    ‖G (D (hmulL h f)) x‖ ≤ B₀ * a * (R * ‖f‖) →
    (∀ w ∈ walkCubeNearBlocks p,
      ‖G (Set.indicator (↑block[w] : Set Fine) g) x‖ ≤
        B₀ * a^2 * ‖g‖ * Real.exp (-(δ * dB S y w))) →
    ‖hmulL h (G (hmulL h (D f))) x‖ ≤ (1 + 2 * n * Ch * E) * B₀ * a * (R * ‖f‖) := by
  intro a D R E n g hDirect hBlock
  let m := Ch / sM S j
  have hm : 0 ≤ m := div_nonneg (zero_le_one.trans hCh) (sM_pos (S := S) j).le
  have ha : 0 ≤ a := mul_nonneg (a0_pos S).le (aB_pos S y).le
  have hR : 0 ≤ R := (Real.exp_pos _).le
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hn : 0 ≤ n := by dsimp only [n]; positivity
  have hRoom : m * a ≤ Ch := hNear.2.2.2.2.2
  have hSupport (z : Fine) (hz : S.L ^ S.toDomSeq.sc p.1 < Blocks.dinf z p.1) : g z = 0 :=
    (retained_walk_unit_source_correction hp hNearP hLeibniz h b i f (hFirst b i) hf z).1 hz
  have hg : ‖g‖ ≤ 2 * m * ‖f‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro z
    exact (retained_walk_unit_source_correction hp hNearP hLeibniz h b i f (hFirst b i) hf z).2
  have hSum := retained_walk_unit_source_sum (mul_nonneg (mul_nonneg hB₀ (sq_nonneg a)) (norm_nonneg g))
    y p hp hNear g hSupport G x hBlock
  have hError : ‖G g x‖ ≤ 2 * n * B₀ * m * a^2 * E * (R * ‖f‖) := by
    calc
      _ ≤ n * E * (B₀ * a^2 * ‖g‖) * R := hSum
      _ ≤ n * E * (B₀ * a^2 * (2 * m * ‖f‖)) * R :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hg (by positivity)) (mul_nonneg hn hE)) hR
      _ = _ := by ring
  have hSize := vec_units_i_FD hRoom ha hB₀ (mul_nonneg hR (norm_nonneg f)) hn hE hDirect hError
  have hVal (v : J) : ‖hmulL h v x‖ ≤ ‖v x‖ := by
    change ‖(h x : ℂ) • v x‖ ≤ ‖v x‖
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (hh x) (norm_nonneg _)).trans_eq (one_mul _)
  have hSplit : hmulL h (D f) = D (hmulL h f) - g := retained_walk_unit_source_split hLeibniz h b i f
  apply (hVal _).trans
  rw [hSplit, map_sub, Pi.sub_apply]
  exact (norm_sub_le _ _).trans hSize

omit [NeZero N] in
/-- A source with a single signed difference is one component of the
physical scalar divergence, with no factor for the other directions. -/
theorem physical_scalar_divergence_single (U : Cfg) (b : Bool) (i : Fin 4) (f : J) :
    physicalScalarDivergence S U b (Pi.single i f) = signedDiff (T := S) b (aC S) U i f := by
  classical
  unfold physicalScalarDivergence
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, physicalScalarDifference_apply (S := S) U b i f]
    rfl
  · intro k _ hk
    rw [Pi.single_eq_of_ne hk, map_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

omit [NeZero N] in
/-- The exact local pointwise estimate for one signed source direction. -/
theorem retained_walk_unit_signed_source {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {V U : Cfg} {δ β ε B₀ Bβ Bε₀ Bεβ : ℝ}
    (hBounds : ScalarPhysicalPropagatorClaims hG ΩD V U δ β ε B₀ Bβ Bε₀ Bεβ)
    (y p : Bp S) (x : Fine) (hx : x ∈ block[y])
    (f : J) {A : ℝ} (hA : 0 ≤ A)
    (hfLie : ∀ z, f z ∈ G.lieC) (hfBlock : ∀ z, z ∉ block[p] → f z = 0)
    (hfVal : ∀ z, ‖f z‖ ≤ A) (b : Bool) (i : Fin 4) :
    ‖Gp S hG (fun _ => True) logM U 1 (S.ef ⁻¹' ΩD) (signedDiff (T := S) b (aC S) U i f) x‖ ≤
      (B₀ * Real.exp (-(δ * dB S y p))) * (a0 S * aB S y * A) := by
  classical
  let g : Fin 4 → J := Pi.single i f
  have hZero : (0 : Mat) ∈ G.lieC := (G.lieCSubmodule hG).zero_mem
  have hgLie (k : Fin 4) (z : Fine) : g k z ∈ G.lieC := by
    by_cases hk : k = i
    · subst k
      simpa only [g, Pi.single_eq_same] using hfLie z
    · simpa only [g, Pi.single_eq_of_ne hk, Pi.zero_apply] using hZero
  have hgVal (k : Fin 4) (z : Fine) : ‖g k z‖ ≤ A := by
    by_cases hk : k = i
    · subst k
      simpa only [g, Pi.single_eq_same] using hfVal z
    · simpa only [g, Pi.single_eq_of_ne hk, Pi.zero_apply, norm_zero] using hA
  have hgBlock (k : Fin 4) (z : Fine) (hz : z ∉ block[p]) : g k z = 0 := by
    by_cases hk : k = i
    · subst k
      simpa only [g, Pi.single_eq_same] using hfBlock z hz
    · simp only [g, Pi.single_eq_of_ne hk, Pi.zero_apply]
  have h := (hBounds.sourcePointwise y p x hx b b i g A hA hgLie hgVal).1 hgBlock
  change ‖Gp S hG (fun _ => True) logM U 1 (S.ef ⁻¹' ΩD) (physicalScalarDivergence S U b g) x‖ ≤ _ at h
  rw [show physicalScalarDivergence S U b g = _ from physical_scalar_divergence_single U b i f] at h
  exact h

set_option maxHeartbeats 2400000 in
-- Transfer the same source bounds from the local sequence to the ambient blocks.
/-- The signed input difference of the physical local scalar walk factor. -/
theorem retained_walk_unit_FD_local_pointwise {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {q : (toScales S hM hR).Idx} (hq : (toDomains S hM hR).InD q)
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (hGeo : RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD)
    {U V W : Cfg} {δ Ch β ε B₀ Bβ Bε₀ Bεβ : ℝ}
    (hδ : 0 ≤ δ) (hCh : 1 ≤ Ch) (hB₀ : 0 ≤ B₀)
    (hLeibniz : RetainedWalkCubeLeibniz U q.1 (cubeC hM hR (q := q)))
    (hUc : ∀ i z, U i z ∈ G.complexified)
    (y p : Bp S) (hy : y.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
    (hp : p.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0) (x : Fine) (hx : x ∈ block[y])
    (hNear : RetainedWalkCubeNeighbourhood q.1 (cubeC hM hR (q := q)) δ Ch y p)
    (hNearP : RetainedWalkCubeNeighbourhood q.1 (cubeC hM hR (q := q)) δ Ch p p)
    (h : Fine → ℝ) (hh : ∀ z, |h z| ≤ 1)
    (hFirst : ∀ b i z, ‖walkCubeCutoffDifference b i h z‖ ≤ Ch / sM S q.1)
    (f : J) (hfLie : ∀ z, f z ∈ G.lieC)
    (hfDom : ∀ z ∉ S.ef ⁻¹' ΩD, f z = 0)
    (hfBlock : ∀ z, z ∉ block[p] → f z = 0)
    (b : Bool) (i : Fin 4) :
    let T := cubeT hM hR hq hme heM
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
    let D := T.ef ⁻¹' Ω
    (∀ κ z, z ∈ nearD T D → U κ z = W κ z) →
    CubeSmallFieldOperatorAgreement (S := T) hG D U W →
    ScalarPhysicalPropagatorClaims (S := T) hG Ω V W δ β ε B₀ Bβ Bε₀ Bεβ →
    let K : Module.End ℂ J := Gp T hG (fun _ => True) logM U 1 D
    let a := a0 S * aB S y
    let R := Real.exp (-(δ * dB S y p))
    let E := Real.exp (34 * (S.L : ℝ) * δ)
    let n := 3 * (8 * (S.L : ℝ) + 2)^4
    ‖hmulL h (K (hmulL h (signedDiff (T := S) b (aC S) U i f))) x‖ ≤
      (1 + 2 * n * Ch * E) * B₀ * a * (R * ‖f‖) := by
  classical
  intro T Ω D hUW hOps hBounds K a R E n
  let c := cubeC hM hR (q := q)
  let K' : Module.End ℂ J := Gp T hG (fun _ => True) logM W 1 D
  have hK : K = K' := hOps.scalar
  let g : J := hmulL h f
  let correction : J := walkUnitSourceCorrection U h b i f
  have hSelf (w : Bp S) : w.1 ∈ block[w] := by
    have hmem := mem_blk_bc S w.1
    rw [bc_of_detB S w.2] at hmem
    exact hmem
  have hpNear : p ∈ walkCubeNearBlocks p := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, p.1, hSelf p, by rw [dinf_self'' S]; omega⟩
  have hClip (w : Bp S) (hw : w ∈ walkCubeNearBlocks p) :
      (↑block[w] : Set Fine) ⊆ tcube S q.1 c 3 :=
    (((hNearP.1 p hp).2.2 w hw).2).trans (tcube_mono S q.1 c (by decide : 1 ≤ 3))
  have hfEnlarged (z : Fine) (hz : z ∉ walkCubeEnlargedBlock p) : f z = 0 := by
    apply hfBlock
    intro hz'
    have h := dinf_le_half S hz'
    have hHalf := Blocks.two_half_add_one S.L_odd (S.toDomSeq.sc p.1)
    exact hz (show Blocks.dinf z p.1 < S.L ^ S.toDomSeq.sc p.1 by omega)
  have hgBlock (z : Fine) (hz : z ∉ block[p]) : g z = 0 := by
    change (h z : ℂ) • f z = 0
    rw [hfBlock z hz, smul_zero]
  have hgDom (z : Fine) (hz : z ∉ D) : g z = 0 := by
    by_cases hz' : z ∈ block[p]
    · have hz'' : z ∉ S.ef ⁻¹' ΩD := fun hz'' => hz ((hGeo.clipped z (hClip p hpNear hz')).mpr hz'')
      change (h z : ℂ) • f z = 0
      rw [hfDom z hz'', smul_zero]
    · exact hgBlock z hz'
  have hgLie (z : Fine) : g z ∈ G.lieC := (G.lieCSubmodule hG).smul_mem _ (hfLie z)
  have hgVal (z : Fine) : ‖g z‖ ≤ ‖f‖ := by
    change ‖(h z : ℂ) • f z‖ ≤ ‖f‖
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact ((mul_le_mul_of_nonneg_right (hh z) (norm_nonneg _)).trans_eq (one_mul _)).trans
      (norm_le_pi_norm f z)
  have hCorrectionLie (z : Fine) : correction z ∈ G.lieC := by
    have hB : U.val ⟨z, i, b⟩ ∈ G.complexified := by
      cases b
      · exact G.complexified.inv_mem (hUc i (z - unit _ i))
      · exact hUc i z
    exact (G.lieCSubmodule hG).smul_mem _
      (GaugeGroup.Ad_mem_lieC hG hB (hfLie (walkCubeShift b i z)))
  obtain ⟨yT, hyT, hyScale, hyBlock⟩ := retained_walk_unit_local_block hGeo y
    (tcube_mono S q.1 c (by decide : 0 ≤ 3) hy)
  have hxT : x ∈ Blk T.toDomSeq (T.toDomSeq.sc yT.1) yT.1 := hyBlock ▸ hx
  have ha : a0 T * aB T yT = a := by rw [hyScale]
  have hCompare (w : Bp S) (wT : Bp T) (hwT : wT.1 = w.1) :
      Real.exp (-(δ * dB T yT wT)) ≤ Real.exp (-(δ * dB S y w)) := by
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    apply mul_le_mul_of_nonneg_left _ hδ
    change S.dF y.1 w.1 ≤ T.dF yT.1 wT.1
    rw [hyT, hwT]
    exact hGeo.distance _ _
  refine retained_walk_unit_FD_pointwise hCh hB₀ y p x hp hNear hNearP hLeibniz
    K h hh hFirst f hfEnlarged b i ?_ ?_
  · obtain ⟨pT, hpT, _, hpBlock⟩ := retained_walk_unit_local_block hGeo p (hClip p hpNear (hSelf p))
    have hgBlock' (z : Fine) (hz : z ∉ Blk T.toDomSeq (T.toDomSeq.sc pT.1) pT.1) : g z = 0 :=
      hgBlock z (by rwa [hpBlock] at hz)
    have h' := retained_walk_unit_signed_source hG hBounds yT pT x hxT g (norm_nonneg f)
      hgLie hgBlock' hgVal b i
    have hFrame : signedDiff (T := S) b (aC S) U i g =
        signedDiff (T := T) b (aC T) W i g :=
      signedDiff_frame_eq (T := T) b (aC T) i hUW g hgDom
    change ‖K (signedDiff (T := S) b (aC S) U i g) x‖ ≤ B₀ * a * (R * ‖f‖)
    rw [hK, hFrame]
    rw [ha] at h'
    refine h'.trans ?_
    calc
      _ ≤ (B₀ * R) * (a * ‖f‖) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hCompare p pT hpT) hB₀)
        (mul_nonneg (mul_nonneg (a0_pos S).le (aB_pos S y).le) (norm_nonneg f))
      _ = _ := by ring
  · intro w hw
    obtain ⟨wT, hwT, _, hwBlock⟩ := retained_walk_unit_local_block hGeo w (hClip w hw (hSelf w))
    let v : J := Set.indicator (↑block[w] : Set Fine) correction
    have hvLie (z : Fine) : v z ∈ G.lieC := by
      simp only [v, Set.indicator_apply]
      split
      · exact hCorrectionLie z
      · exact (G.lieCSubmodule hG).zero_mem
    have hvSupp (z : Fine) (hz : z ∉ Blk T.toDomSeq (T.toDomSeq.sc wT.1) wT.1) : v z = 0 := by
      rw [hwBlock] at hz
      exact Set.indicator_of_notMem hz _
    have hvVal (z : Fine) : ‖v z‖ ≤ ‖correction‖ := by
      simp only [v, Set.indicator_apply]
      split
      · exact norm_le_pi_norm correction z
      · simp
    have h' := (hBounds.pointwise yT wT x hxT v ‖correction‖ (norm_nonneg _) hvLie hvSupp hvVal).1
    change ‖K v x‖ ≤ B₀ * a^2 * ‖correction‖ * Real.exp (-(δ * dB S y w))
    rw [hK]
    rw [ha] at h'
    refine h'.trans ?_
    calc
      _ ≤ (B₀ * Real.exp (-(δ * dB S y w))) * (a^2 * ‖correction‖) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hCompare w wT hwT) hB₀) (by positivity)
      _ = _ := by ring

omit [NeZero N] in
/-- The cutoff Laplacian estimate from its physical commutator identity.
The eight first-difference terms fit the manuscript's coefficient twelve. -/
theorem retained_walk_unit_Lap_pointwise (U : Cfg) (h : Fine → ℝ) (v : J) (x : Fine)
    {m a Ch B₀ R A L E Mi : ℝ}
    (hm : 0 ≤ m) (ha : 0 ≤ a) (hCh : 0 ≤ Ch) (hB₀ : 0 ≤ B₀) (hRA : 0 ≤ R * A)
    (hL : 0 ≤ L) (hE : 0 ≤ E) (hMi : 0 ≤ Mi) (hRoom : m * a ≤ Ch) (hRoom₂ : Mi * a^2 ≤ 1)
    (hh : |h x| ≤ 1)
    (hFirst : ∀ b i, ‖walkCubeCutoffDifference b i h x‖ ≤ m)
    (hSecond : v x ≠ 0 → ‖WalkCommutators.lapF (aC S) (fun z => (h z : ℂ)) x‖ ≤ 4 * Ch * Mi)
    (hLap : ‖Lap (aC S) U v x‖ ≤ B₀ * (R * A))
    (hD : ∀ b i, ‖signedDiff (T := S) b (aC S) U i v x‖ ≤ L * a * E * B₀ * (R * A))
    (hV : ‖v x‖ ≤ B₀ * a^2 * (R * A)) :
    ‖Lap (aC S) U (hmulL h v) x‖ ≤ (1 + 4 * Ch + 12 * Ch * L * E) * B₀ * (R * A) := by
  let hC : Fine → ℂ := fun z => h z
  let d (b : Bool) (i : Fin 4) := walkCubeCutoffDifference b i h x
  let D (b : Bool) (i : Fin 4) := signedDiff (T := S) b (aC S) U i v x
  let Y := ∑ i : Fin 4, (d true i • D true i + d false i • D false i)
  let Z := WalkCommutators.lapF (aC S) hC x • v x
  have he : (h x : ℂ) • Lap (aC S) U v x - Lap (aC S) U (hmulL h v) x = Y - Z :=
    WalkCommutators.comm_lap_scalar (aC S) U hC v x
  have he' : Lap (aC S) U (hmulL h v) x = (h x : ℂ) • Lap (aC S) U v x - (Y - Z) := by
    calc
      _ = (h x : ℂ) • Lap (aC S) U v x -
          ((h x : ℂ) • Lap (aC S) U v x - Lap (aC S) U (hmulL h v) x) := by abel
      _ = _ := by rw [he]
  let C := m * (L * a * E * B₀ * (R * A))
  have hTerm (b : Bool) (i : Fin 4) : ‖d b i • D b i‖ ≤ C := by
    rw [norm_smul]
    exact mul_le_mul (hFirst b i) (hD b i) (norm_nonneg _) hm
  have hY : ‖Y‖ ≤ 8 * C := by
    calc
      _ ≤ ∑ i : Fin 4, ‖d true i • D true i + d false i • D false i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin 4, (C + C) := Finset.sum_le_sum fun i _ =>
        (norm_add_le _ _).trans (add_le_add (hTerm true i) (hTerm false i))
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat]; ring
  have hZ : ‖Z‖ ≤ (4 * Ch * Mi) * (B₀ * a^2 * (R * A)) := by
    by_cases hv : v x = 0
    · simp only [Z, hv, smul_zero, norm_zero]
      positivity
    · dsimp only [Z]
      rw [norm_smul]
      exact mul_le_mul (hSecond hv) hV (norm_nonneg _) (by positivity)
  have hComm : ‖Y - Z‖ ≤ (12 * m * L * a * E + 4 * Ch * Mi * a^2) * B₀ * (R * A) := by
    refine (norm_sub_le _ _).trans ((add_le_add hY hZ).trans ?_)
    dsimp only [C]
    nlinarith only [mul_nonneg hm (show 0 ≤ L * a * E * B₀ * (R * A) by positivity)]
  have hOne : ‖(h x : ℂ) • Lap (aC S) U v x‖ ≤ B₀ * (R * A) := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact ((mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans_eq (one_mul _)).trans hLap
  rw [he']
  exact (norm_sub_le _ _).trans (vec_units_i_Lap hRoom ha hB₀ hRA hL hE hCh hRoom₂ hMi hOne hComm)

omit [NeZero N] in
/-- The physical covariant Laplacian is a multiple of the sum of its
one-bond differences. -/
theorem walk_unit_lap_eq_signed (a : ℂ) (U : Cfg) (v : J) (x : Fine) :
    Lap a U v x =
      -(a⁻¹ • ∑ i : Fin 4, (signedDiff (T := S) true a U i v x + signedDiff (T := S) false a U i v x)) := by
  rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
  unfold Lap
  apply Finset.sum_congr rfl
  intro i _
  change Dbw a U i (Dfw a U i v) x = -(a⁻¹ • (Dfw a U i v x + Dbw a U i v x))
  have he : Ad (U i (x - unit _ i))⁻¹ (Ad (U i (x - unit _ i)) (v x)) = v x := by
    rw [← Ad_mul, inv_mul_cancel, Ad_one]
  simp only [Dbw, Dfw, Config.val, Bool.false_eq_true, ite_false, sub_add_cancel, Ad_smul, Ad_sub, he]
  module

omit [NeZero N] in
/-- Collar agreement also preserves the covariant Laplacian of a
scalar form supported in the domain. -/
theorem retained_walk_unit_lap_frame {D : Set Fine} {U W : Cfg} (a : ℂ)
    (hUW : ∀ i x, x ∈ nearD S D → U i x = W i x)
    (v : J) (hv : ∀ x ∉ D, v x = 0) (x : Fine) :
    Lap a U v x = Lap a W v x := by
  have hSum :
      (∑ i : Fin 4, (signedDiff (T := S) true a U i v x + signedDiff (T := S) false a U i v x)) =
      ∑ i : Fin 4, (signedDiff (T := S) true a W i v x + signedDiff (T := S) false a W i v x) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [signedDiff_frame_eq (T := S) true a i hUW v hv,
      signedDiff_frame_eq (T := S) false a i hUW v hv]
  rw [walk_unit_lap_eq_signed a U v x, walk_unit_lap_eq_signed a W v x, hSum]

set_option maxHeartbeats 2300000 in
-- Transfer the value, gradient and Laplacian from the same local operator.
/-- The Laplacian of the physical localized scalar Green operator. -/
theorem retained_walk_unit_Lap_local_pointwise {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {q : (toScales S hM hR).Idx} (hq : (toDomains S hM hR).InD q)
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (hGeo : RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD)
    {U V W : Cfg} {δ Ch β ε B₀ Bβ Bε₀ Bεβ : ℝ}
    (hδ : 0 ≤ δ) (hCh : 0 ≤ Ch) (hB₀ : 0 ≤ B₀)
    (y p : Bp S) (hy : y.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
    (hp : p.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0) (x : Fine) (hx : x ∈ block[y])
    (hNear : RetainedWalkCubeNeighbourhood q.1 (cubeC hM hR (q := q)) δ Ch y p)
    (h : Fine → ℝ) (hh : ∀ z, |h z| ≤ 1)
    (hFirst : ∀ b i z, ‖walkCubeCutoffDifference b i h z‖ ≤ Ch / sM S q.1)
    (hSecond : S.ef x ∈ ΩD →
      ‖WalkCommutators.lapF (aC S) (fun z => (h z : ℂ)) x‖ ≤ 4 * Ch / (sM S q.1)^2)
    (f : J) (hfLie : ∀ z, f z ∈ G.lieC) (hfBlock : ∀ z, z ∉ block[p] → f z = 0) :
    let T := cubeT hM hR hq hme heM
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
    let D := T.ef ⁻¹' Ω
    (∀ κ z, z ∈ nearD T D → U κ z = W κ z) →
    CubeSmallFieldOperatorAgreement (S := T) hG D U W →
    ScalarPhysicalPropagatorClaims (S := T) hG Ω V W δ β ε B₀ Bβ Bε₀ Bεβ →
    let F : J := hmulL h (Gp T hG (fun _ => True) logM U 1 D (hmulL h f))
    ‖Lap (aC S) U F x‖ ≤ (1 + 4 * Ch + 12 * Ch * S.L * Real.exp (34 * S.L * δ)) * B₀ *
      (Real.exp (-(δ * dB S y p)) * ‖f‖) := by
  intro T Ω D hUW hOps hBounds F
  let g : J := hmulL h f
  let w : J := Gp T hG (fun _ => True) logM W 1 D g
  have hF : F = hmulL h w := by
    change hmulL h (Gp T hG (fun _ => True) logM U 1 D g) = _
    rw [hOps.scalar]
  have hgLie (z : Fine) : g z ∈ G.lieC := (G.lieCSubmodule hG).smul_mem _ (hfLie z)
  have hgVal (z : Fine) : ‖g z‖ ≤ ‖f‖ := by
    change ‖(h z : ℂ) • f z‖ ≤ ‖f‖
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact ((mul_le_mul_of_nonneg_right (hh z) (norm_nonneg _)).trans_eq (one_mul _)).trans
      (norm_le_pi_norm f z)
  let c := cubeC hM hR (q := q)
  have hBox := tcube_mono S q.1 c (by decide : 0 ≤ 3)
  obtain ⟨yT, hyT, hyScale, hyBlock⟩ := retained_walk_unit_local_block hGeo y (hBox hy)
  obtain ⟨pT, hpT, _, hpBlock⟩ := retained_walk_unit_local_block hGeo p (hBox hp)
  have hSupp (z : Fine) (hz : z ∉ Blk T.toDomSeq (T.toDomSeq.sc pT.1) pT.1) : g z = 0 := by
    rw [hpBlock] at hz
    change (h z : ℂ) • f z = 0
    rw [hfBlock z hz, smul_zero]
  have hxT : x ∈ Blk T.toDomSeq (T.toDomSeq.sc yT.1) yT.1 := hyBlock ▸ hx
  have hwS : ∀ z, z ∉ D → w z = 0 := by
    intro z hz
    have hw := congrFun (Gp_supp T hG W 1 D (fun _ => True) logM g).1 z
    simpa only [piF0, LinearMap.coe_mk, AddHom.coe_mk, Set.indicator_of_notMem hz] using hw.symm
  let a := a0 S * aB S y
  let M := sM S q.1
  let R := Real.exp (-(δ * dB S y p))
  let E := Real.exp (34 * (S.L : ℝ) * δ)
  have ha : 0 ≤ a := mul_nonneg (a0_pos S).le (aB_pos S y).le
  have hMpos : 0 < M := sM_pos (S := S) q.1
  have hm : 0 ≤ Ch / M := div_nonneg hCh hMpos.le
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hE : 1 ≤ E := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by positivity)
  have hRA : 0 ≤ R * ‖f‖ := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hRoom : (Ch / M) * a ≤ Ch := hNear.2.2.2.2.2
  have hM₁ : 1 ≤ S.mM := by
    by_contra! h
    have hzero : S.mM = 0 := by omega
    simp [hzero] at hM
  have hScale : (S.L : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by
    exact_mod_cast (show S.L ≤ S.L^S.mM from by
      simpa only [pow_one] using Nat.pow_le_pow_right S.Lpos hM₁)
  have haM : a ≤ M := hNear.2.2.2.1.trans
    (mul_le_mul_of_nonneg_right hScale (Lattices.sp_pos S.Lpos q.1).le)
  have hRoom₂ : (M⁻¹)^2 * a^2 ≤ 1 := by
    rw [← mul_pow]
    apply (pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr hMpos.le) ha)
      (show M⁻¹ * a ≤ 1 by rw [← div_eq_inv_mul, div_le_one hMpos]; exact haM) 2).trans_eq
    exact one_pow 2
  have hSpan : a0 T * aB T yT = a := by rw [hyScale]
  have hMon : Real.exp (-(δ * dB T yT pT)) ≤ R := by
    apply Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hδ))
    change S.dF y.1 p.1 ≤ T.dF yT.1 pT.1
    rw [hyT, hpT]
    exact hGeo.distance _ _
  obtain ⟨hValue, hGradient, hLap⟩ :=
    hBounds.pointwise yT pT x hxT g ‖f‖ (norm_nonneg _) hgLie hSupp hgVal
  rw [hSpan] at hValue
  have hV : ‖w x‖ ≤ B₀ * a^2 * (R * ‖f‖) :=
    hValue.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hMon hB₀) (by positivity)).trans_eq (by ring))
  have hLap' : ‖Lap (aC S) U w x‖ ≤ B₀ * (R * ‖f‖) := by
    have hFrame : Lap (aC S) U w x = Lap (aC T) W w x :=
      retained_walk_unit_lap_frame (S := T) (aC T) hUW w hwS x
    rw [hFrame]
    exact hLap.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hMon hB₀) (norm_nonneg f)).trans_eq (by ring))
  have hD (b : Bool) (i : Fin 4) :
      ‖signedDiff (T := S) b (aC S) U i w x‖ ≤ (S.L : ℝ) * a * E * B₀ * (R * ‖f‖) := by
    have hFrame : signedDiff (T := S) b (aC S) U i w x =
        physicalScalarDifference T W b i w x :=
      (congrFun (signedDiff_frame_eq (T := T) b (aC T) i hUW w hwS) x).trans
        (congrFun (physicalScalarDifference_apply (S := T) W b i w) x).symm
    rw [hFrame]
    have hG := hGradient b i
    rw [hSpan] at hG
    calc
      _ ≤ (B₀ * R) * (a * ‖f‖) := hG.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hMon hB₀) (mul_nonneg ha (norm_nonneg f)))
      _ ≤ (S.L * E) * ((B₀ * R) * (a * ‖f‖)) :=
        le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hL hE)
      _ = _ := by ring
  have hSecond' (hz : w x ≠ 0) :
      ‖WalkCommutators.lapF (aC S) (fun z => (h z : ℂ)) x‖ ≤ 4 * Ch * (M⁻¹)^2 := by
    have hxD : x ∈ D := not_not.mp (fun hxD => hz (hwS x hxD))
    have hx' : S.ef x ∈ ΩD := hxD.1
    exact (hSecond hx').trans_eq (by rw [div_eq_mul_inv, inv_pow])
  rw [hF]
  exact retained_walk_unit_Lap_pointwise U h w x hm ha hCh hB₀ hRA
    (zero_le_one.trans hL) (zero_le_one.trans hE) (sq_nonneg _) hRoom hRoom₂
    (hh x) (fun b i => hFirst b i x) hSecond' hLap' hD hV

set_option maxHeartbeats 2300000 in
-- Apply the three estimates at one fixed local frame and one pair of blocks.
/-- The three pointwise bounds in clause (i) with the common manuscript
constant, at the physical local inverse. -/
theorem retained_walk_units_pointwise_local {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {q : (toScales S hM hR).Idx} (hq : (toDomains S hM hR).InD q)
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (hGeo : RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD)
    {U V W : Cfg} {δ Ch β ε B₀ Bβ Bε₀ Bεβ : ℝ}
    (hδ : 0 ≤ δ) (hCh : 1 ≤ Ch) (hB₀ : 0 ≤ B₀)
    (hLeibniz : RetainedWalkCubeLeibniz U q.1 (cubeC hM hR (q := q)))
    (hUc : ∀ i z, U i z ∈ G.complexified)
    (y p : Bp S) (hy : y.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
    (hp : p.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0) (x : Fine) (hx : x ∈ block[y])
    (hNear : RetainedWalkCubeNeighbourhood q.1 (cubeC hM hR (q := q)) δ Ch y p)
    (hNearP : RetainedWalkCubeNeighbourhood q.1 (cubeC hM hR (q := q)) δ Ch p p)
    (h : Fine → ℝ) (hh : ∀ z, |h z| ≤ 1)
    (hFirst : ∀ b i z, ‖walkCubeCutoffDifference b i h z‖ ≤ Ch / sM S q.1)
    (hSecond : S.ef x ∈ ΩD →
      ‖WalkCommutators.lapF (aC S) (fun z => (h z : ℂ)) x‖ ≤ 4 * Ch / (sM S q.1)^2)
    (f : J) (hfLie : ∀ z, f z ∈ G.lieC)
    (hfDom : ∀ z ∉ S.ef ⁻¹' ΩD, f z = 0)
    (hfBlock : ∀ z, z ∉ block[p] → f z = 0) (b : Bool) (i : Fin 4) :
    let T := cubeT hM hR hq hme heM
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
    let D := T.ef ⁻¹' Ω
    (∀ κ z, z ∈ nearD T D → U κ z = W κ z) →
    CubeSmallFieldOperatorAgreement (S := T) hG D U W →
    ScalarPhysicalPropagatorClaims (S := T) hG Ω V W δ β ε B₀ Bβ Bε₀ Bεβ →
    let F (w : J) : J := hmulL h (Gp T hG (fun _ => True) logM U 1 D (hmulL h w))
    let Cn := 2^10 * (N : ℝ) * (3 * (8 * (S.L : ℝ) + 2)^4) * Ch^2 * (S.L : ℝ)^6 *
      Real.exp (34 * (S.L : ℝ) * δ)
    let A := Real.exp (-(δ * dB S y p)) * ‖f‖
    let a := a0 S * aB S y
    ‖signedDiff (T := S) b (aC S) U i (F f) x‖ ≤ Cn * B₀ * a * A ∧
    ‖F (signedDiff (T := S) b (aC S) U i f) x‖ ≤ Cn * B₀ * a * A ∧
    ‖Lap (aC S) U (F f) x‖ ≤ Cn * B₀ * A := by
  intro T Ω D hUW hOps hBounds F Cn A a
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hCount : (1 : ℝ) ≤ 3 * (8 * (S.L : ℝ) + 2)^4 := by
    have h := one_le_pow₀ (show 1 ≤ 8 * (S.L : ℝ) + 2 by linarith) (n := 4)
    linarith
  have hE : 1 ≤ Real.exp (34 * (S.L : ℝ) * δ) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by positivity)
  have hCn := consts_le_Cn hN hCount hCh hL hE
  have hRoom := hNear.2.2.2.2.2
  have hDF := retained_walk_unit_DF_pointwise hG hM hR hme heM hq hGeo hδ hCh hB₀
    hLeibniz y p hy hp x hx h hh hFirst hRoom f hfLie hfBlock b i hUW hOps hBounds
  have hFD := retained_walk_unit_FD_local_pointwise hG hM hR hme heM hq hGeo hδ hCh hB₀
    hLeibniz hUc y p hy hp x hx hNear hNearP h hh hFirst f hfLie hfDom hfBlock b i hUW hOps hBounds
  have hLap := retained_walk_unit_Lap_local_pointwise hG hM hR hme heM hq hGeo hδ (zero_le_one.trans hCh) hB₀
    y p hy hp x hx hNear h hh hFirst hSecond f hfLie hfBlock hUW hOps hBounds
  have hA : 0 ≤ A := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have ha : 0 ≤ a := mul_nonneg (a0_pos S).le (aB_pos S y).le
  have hScale {C : ℝ} (hC : C ≤ Cn) : C * B₀ * a * A ≤ Cn * B₀ * a * A :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hB₀) ha) hA
  exact ⟨hDF.trans (hScale hCn.1), hFD.trans (hScale hCn.2.1),
    hLap.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCn.2.2.1 hB₀) hA)⟩

end

end CoreLean.WalkLocal
