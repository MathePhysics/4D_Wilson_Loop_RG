module

public import CoreLean.RetainedWalkUnits
public import CoreLean.RetainedWalkCubeFirstDifferences
public import CoreLean.RetainedWalkUnitsPointwise

@[expose] public section

/-! Transfer and product estimates in the Hölder norm of a walk factor. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge SmallFieldBlocks SequenceAverages Transports SFBounds SequenceOperators PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "J" => Form0 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

/-- Convert a supported global cutoff estimate at the reference field to
the physical block norm. -/
theorem retained_walk_unit_holder_convert {U V : Cfg} {j : ℕ} {c : Tor (ellT S.L S.mT)}
    {c_sf : ℝ} (hTransport : RetainedWalkCubeTransport U V j c c_sf)
    (y : Bp S) (hy : y.1 ∈ tcube S j c 0) {β : ℝ} (hβ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (g : J) (hg : ∀ z ∉ walkCubeEnlargedBlock y, g z = 0) :
    walkUnitHolder U y β g ≤ (a0 S * aB S y)^β *
      holderNorm S.L S.k V β (fun (_ : Unit) => g) + 5 * ‖g‖ := by
  have h := (hTransport.2 y hy β hβ hβ₁ (fun (_ : Unit) => g) (fun _ => hg)).1
  have hn : ‖fun (_ : Unit) => g‖ = ‖g‖ := pi_norm_const _
  rw [hn] at h
  unfold walkUnitHolder
  linarith only [h]

/-- The Hölder seminorm of the cutoff product, together with its
supremum norm, has the coefficient four. -/
theorem retained_walk_unit_holder_from_differences {U : Cfg}
    {ΩD : Set (Tor (ellT S.L S.mT))} {j : ℕ} {c : Tor (ellT S.L S.mT)}
    (hDiff : RetainedWalkCubeFirstDifferences U ΩD j c)
    (y : Bp S) (hy : y.1 ∈ tcube S j c 0) {β : ℝ} (hβ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (ζ : Fine → ℝ) (f : J) {t : ℝ} (ht : 0 ≤ t)
    (hζ : ∀ z ∉ walkCubeEnlargedBlock y, ζ z = 0)
    (hf : ∀ z ∉ S.ef ⁻¹' ΩD, f z = 0)
    (hVal : ∀ z, Blocks.dinf z y.1 ≤ 2 * S.L ^ S.toDomSeq.sc y.1 → ‖f z‖ ≤ t)
    (hD : 1 ≤ S.toDomSeq.sc y.1 → ∀ (b : Bool) i z,
      Blocks.dinf z y.1 ≤ 2 * S.L ^ S.toDomSeq.sc y.1 →
      (a0 S * aB S y) * ‖signedDiff (T := S) b (a0 S : ℂ) U i f z‖ ≤ t) :
    walkUnitHolder U y β (hmulL ζ f) ≤
      4 * (walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ + ‖ζ‖) * t := by
  have hH := hDiff y hy β hβ hβ₁ ζ f t ht hζ hf hVal hD
  have hSup : ‖hmulL ζ f‖ ≤ ‖ζ‖ * t := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) ht)).mpr
    intro z
    change ‖(ζ z : ℂ) • f z‖ ≤ ‖ζ‖ * t
    by_cases hz : z ∈ walkCubeEnlargedBlock y
    · have hz' : Blocks.dinf z y.1 < S.L ^ S.toDomSeq.sc y.1 := hz
      rw [norm_smul, Complex.norm_real]
      exact mul_le_mul (norm_le_pi_norm ζ z) (hVal z (by omega)) (norm_nonneg _) (norm_nonneg _)
    · rw [hζ z hz, Complex.ofReal_zero, zero_smul, norm_zero]
      positivity
  have hζH : 0 ≤ walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ := holderNorm_nonneg
  unfold walkUnitHolder
  nlinarith only [hH, hSup, mul_nonneg hζH ht]

/-- The exact cutoff data from its support, supremum and Hölder norm. -/
theorem retained_walk_unit_holder_cutoff (y : Bp S) (β : ℝ) (ζ : Fine → ℝ)
    (hζ : ∀ z ∉ walkCubeEnlargedBlock y, ζ z = 0) :
    BlockHolderCutoff S y β ζ ‖ζ‖ (walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ) := by
  refine ⟨fun z hz => hζ z (not_lt_of_ge hz), ?_, ?_⟩
  · intro z
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm ζ z
  · intro z z' hzz'
    exact walkCubeCutoffHolder_modulus (S.toDomSeq.sc y.1) β ζ z z' hzz'

/-- A local cutoff bound supplies both the global reference seminorm and
the value norm. Together they give the factor six after conversion. -/
theorem retained_walk_unit_holder_of_cutoff {U V : Cfg} {j : ℕ} {c : Tor (ellT S.L S.mT)}
    {c_sf : ℝ} (hTransport : RetainedWalkCubeTransport U V j c c_sf)
    (y : Bp S) (hy : y.1 ∈ tcube S j c 0) {β H : ℝ} (hβ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (g : J) (hg : ∀ z ∉ walkCubeEnlargedBlock y, g z = 0)
    (hGlob : holderNorm S.L S.k V β (fun (_ : Unit) => g) ≤ (a0 S * aB S y)^(-β) * H)
    (hSup : ‖g‖ ≤ H) :
    walkUnitHolder U y β g ≤ 6 * H := by
  let a := a0 S * aB S y
  have ha : 0 < a := mul_pos (a0_pos S) (aB_pos S y)
  have h := retained_walk_unit_holder_convert hTransport y hy hβ hβ₁ g hg
  have hWeighted := mul_le_mul_of_nonneg_left hGlob (Real.rpow_nonneg ha.le β)
  have hId : a^β * (a^(-β) * H) = H := by
    rw [← mul_assoc, ← Real.rpow_add ha, add_neg_cancel, Real.rpow_zero, one_mul]
  change _ ≤ a^β * (a^(-β) * H) at hWeighted
  rw [hId] at hWeighted
  exact h.trans ((add_le_add hWeighted (mul_le_mul_of_nonneg_left hSup (by norm_num))).trans_eq (by ring))

/-- The input conversion for a cutoff form in the reference Hölder norm. -/
theorem retained_walk_unit_cutoff_input_size {U V : Cfg} {j : ℕ} {h : Fine → ℝ} {Ch : ℝ}
    {y p : Bp S} (hProducts : RetainedWalkCubeProducts U V j h Ch y p)
    {β : ℝ} (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (f : J)
    (hf : ∀ z ∉ walkCubeEnlargedBlock p, f z = 0) :
    holderNorm S.L (S.toDomSeq.sc p.1) V β (fun (_ : Unit) => hmulL h f) + ‖hmulL h f‖ ≤
      6 * Ch * walkUnitHolder U p β f := by
  have hBounds := (hProducts.2.2 β hβ hβ₁).2 (fun (_ : Unit) => f) (fun _ _ => hf _)
  have hInput := hBounds.1.trans hBounds.2
  have hng : ‖fun (_ : Unit) => hmulL h f‖ = ‖hmulL h f‖ := pi_norm_const _
  have hnf : ‖fun (_ : Unit) => f‖ = ‖f‖ := pi_norm_const f
  change holderNorm S.L (S.toDomSeq.sc p.1) V β (fun (_ : Unit) => hmulL h f) +
      ‖fun (_ : Unit) => hmulL h f‖ ≤
      6 * Ch * (holderNorm S.L (S.toDomSeq.sc p.1) U β (fun (_ : Unit) => f) + ‖fun (_ : Unit) => f‖)
    at hInput
  rw [hng, hnf] at hInput
  exact hInput

/-- The sum of two terms in the walk-factor Hölder norm. -/
theorem walkUnitHolder_add_le (U : Cfg) (y : Bp S) (β : ℝ) (f g : J) :
    walkUnitHolder U y β (f + g) ≤ walkUnitHolder U y β f + walkUnitHolder U y β g := by
  unfold walkUnitHolder
  have hH : holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) => f + g) ≤
      holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) => f) +
      holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) => g) :=
    holderNorm_add_le' (L := S.L) (k := S.toDomSeq.sc y.1) (U := U) (β := β) f g
  linarith only [hH, norm_add_le f g]

/-- Apply the first-difference cutoff estimate to a product. The second
cutoff difference is needed only where the form has a nonzero value. -/
theorem retained_walk_unit_holder_product_error {U : Cfg}
    {ΩD : Set (Tor (ellT S.L S.mT))} {j : ℕ} {c : Tor (ellT S.L S.mT)}
    (hDiff : RetainedWalkCubeFirstDifferences U ΩD j c)
    (hLeibniz : RetainedWalkCubeLeibniz U j c)
    (y : Bp S) (hy : y.1 ∈ tcube S j c 0) {β : ℝ} (hβ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (ζ φ : Fine → ℝ) (v : J) {m C F D t : ℝ}
    (hm : 0 ≤ m) (hC : 0 ≤ C) (ht : 0 ≤ t)
    (hζ : ∀ z ∉ walkCubeEnlargedBlock y, ζ z = 0)
    (hv : ∀ z ∉ S.ef ⁻¹' ΩD, v z = 0)
    (hφ : ∀ z, |φ z| ≤ m)
    (hφD : ∀ b i z, v z ≠ 0 → ‖walkCubeCutoffDifference b i φ z‖ ≤ C)
    (hVal : ∀ z, Blocks.dinf z y.1 ≤ 2 * S.L ^ S.toDomSeq.sc y.1 → ‖v z‖ ≤ F)
    (hD : 1 ≤ S.toDomSeq.sc y.1 → ∀ (b : Bool) i z,
      Blocks.dinf z y.1 ≤ 2 * S.L ^ S.toDomSeq.sc y.1 →
      (a0 S * aB S y) * ‖signedDiff (T := S) b (a0 S : ℂ) U i v z‖ ≤ D)
    (hSmall₀ : m * F ≤ t) (hSmall₁ : m * D + (a0 S * aB S y) * C * F ≤ t) :
    walkUnitHolder U y β (hmulL ζ (hmulL φ v)) ≤
      4 * (walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ + ‖ζ‖) * t := by
  apply retained_walk_unit_holder_from_differences hDiff y hy hβ hβ₁ ζ (hmulL φ v) ht hζ
  · intro z hz
    change (φ z : ℂ) • v z = 0
    rw [hv z hz, smul_zero]
  · intro z hz
    change ‖(φ z : ℂ) • v z‖ ≤ t
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul (hφ z) (hVal z hz) (norm_nonneg _) hm).trans hSmall₀
  · intro hi b i z hz
    let a := a0 S * aB S y
    have ha : 0 ≤ a := mul_nonneg (a0_pos S).le (aB_pos S y).le
    rw [(hLeibniz b i z φ v).1]
    have hFirst : ‖(φ (walkCubeShift b i z) : ℂ) • signedDiff (T := S) b (a0 S : ℂ) U i v z‖ ≤
        m * ‖signedDiff (T := S) b (a0 S : ℂ) U i v z‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hφ _) (norm_nonneg _)
    have hSecond : ‖walkCubeCutoffDifference b i φ z • v z‖ ≤ C * F := by
      by_cases h0 : v z = 0
      · rw [h0, smul_zero, norm_zero]
        exact mul_nonneg hC ((norm_nonneg _).trans (hVal z hz))
      · rw [norm_smul]
        exact mul_le_mul (hφD b i z h0) (hVal z hz) (norm_nonneg _) hC
    calc
      _ ≤ a * (m * ‖signedDiff (T := S) b (a0 S : ℂ) U i v z‖ + C * F) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hFirst hSecond)) ha
      _ = m * (a * ‖signedDiff (T := S) b (a0 S : ℂ) U i v z‖) + a * C * F := by ring
      _ ≤ t := (add_le_add (mul_le_mul_of_nonneg_left (hD hi b i z hz) hm) le_rfl).trans hSmall₁

set_option maxHeartbeats 2500000 in
-- The local propagator and the ambient frame use the same supported output.
/-- Principal output term of the Hölder estimate, with any supported real
cutoff. Both Hölder bounds come from the same local scalar inverse. -/
theorem retained_walk_unit_DF_holder_principal [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {q : (toScales S hM hR).Idx} (hq : (toDomains S hM hR).InD q)
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (hGeo : RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD)
    {U V W : Cfg} {c_sf δ β β₀ ε B₀ Bβ Bε₀ Bεβ : ℝ}
    (hδ : 0 ≤ δ) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hβ₀ : β ≤ β₀) (hBβ : 0 ≤ Bβ)
    (hTransport : RetainedWalkCubeTransport U V q.1 (cubeC hM hR (q := q)) c_sf)
    (y p : Bp S) (hy : y.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
    (hp : p.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 3)
    (ζ : Fine → ℝ) (hζ : ∀ z ∉ walkCubeEnlargedBlock y, ζ z = 0)
    (f : J) {A : ℝ} (hA : 0 ≤ A) (hfLie : ∀ z, f z ∈ G.lieC)
    (hf : ∀ z ∉ walkCubeEnlargedBlock p, f z = 0) (hfVal : ∀ x, ‖f x‖ ≤ A)
    (b : Bool) (i : Fin 4) :
    let T := cubeT hM hR hq hme heM
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
    let D := T.ef ⁻¹' Ω
    (∀ κ z, z ∈ nearD T D → U κ z = W κ z) →
    CubeSmallFieldOperatorAgreement (S := T) hG D U W →
    ScalarPhysicalPropagatorClaims (S := T) hG Ω V W δ β₀ ε B₀ Bβ Bε₀ Bεβ →
    let K : Module.End ℂ J := Gp T hG (fun _ => True) logM U 1 D
    walkUnitHolder U y β (hmulL ζ (signedDiff (T := S) b (aC S) U i (K f))) ≤
      6 * (Bβ * Real.exp (-(δ * dB S y p))) *
        ((a0 S * aB S y) * ((‖ζ‖ + walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ) * A)) := by
  intro T Ω D hUW hOps hBounds K
  let K' : Module.End ℂ J := Gp T hG (fun _ => True) logM W 1 D
  let c := cubeC hM hR (q := q)
  have hBox := tcube_mono S q.1 c (by decide : 0 ≤ 3)
  obtain ⟨yT, hyT, hyScale, _⟩ := retained_walk_unit_local_block hGeo y (hBox hy)
  obtain ⟨pT, hpT, hpScale, _⟩ := retained_walk_unit_local_block hGeo p hp
  have hySc : T.toDomSeq.sc yT.1 = S.toDomSeq.sc y.1 := hyT ▸ hGeo.scale y.1 (hBox hy)
  let Z₀ := ‖ζ‖
  let Zβ := walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ
  have hZ₀ : 0 ≤ Z₀ := norm_nonneg _
  have hZβ : 0 ≤ Zβ := holderNorm_nonneg
  have hCut := retained_walk_unit_holder_cutoff y β ζ hζ
  have hCut' : BlockHolderCutoff T yT β ζ Z₀ Zβ := by
    refine ⟨?_, hCut.norm_le, ?_⟩
    · intro z hz
      rw [hySc, hyT] at hz
      exact hCut.supported z hz
    · intro z z' hz
      rw [hySc] at hz
      rw [hyScale]
      exact hCut.modulus z z' hz
  have hfSupp (z : Fine) (hz : aB T pT ≤ (Blocks.dinf z pT.1 : ℝ)) : f z = 0 := by
    rw [hpT, hpScale] at hz
    apply hf
    show ¬Blocks.dinf z p.1 < S.L ^ S.toDomSeq.sc p.1
    unfold aB at hz
    exact not_lt_of_ge (by exact_mod_cast hz)
  have h := hBounds.outputHolder yT pT β hβ hβ₀ ζ Z₀ Zβ hZ₀ hZβ hCut'
    b i f A hA hfLie hfSupp hfVal
  let v : J := K' f
  have hvSupp : ∀ z, z ∉ D → v z = 0 := by
    intro z hz
    have hv : piF0 hG D v = v := (Gp_supp T hG W 1 D (fun _ => True) logM f).1
    have hvz : D.indicator (fun z => piProj hG (v z)) z = v z := congrFun hv z
    rw [Set.indicator_of_notMem hz] at hvz
    exact hvz.symm
  have hD : signedDiff (T := S) b (aC S) U i (K f) = physicalScalarDifference T W b i v := by
    have hK : K = K' := hOps.scalar
    rw [hK]
    exact (signedDiff_frame_eq (T := T) b (aC T) i hUW v hvSupp).trans
      (physicalScalarDifference_apply (S := T) W b i v).symm
  rw [hD]
  let g : J := hmulL ζ (physicalScalarDifference T W b i v)
  have hgSupp : ∀ z ∉ walkCubeEnlargedBlock y, g z = 0 := by
    intro z hz
    change (ζ z : ℂ) • physicalScalarDifference T W b i v z = 0
    rw [hζ z hz, Complex.ofReal_zero, zero_smul]
  let a := a0 S * aB S y
  have ha : a0 T * aB T yT = a := by rw [hyScale]
  let H := (Bβ * Real.exp (-(δ * dB T yT pT))) * (a * ((Z₀ + Zβ) * A))
  have hGlob := h.2
  rw [ha] at hGlob
  have hSup : ‖g‖ ≤ H := by
    have hLoc := h.1
    rw [ha] at hLoc
    exact (le_add_of_nonneg_left (holderNorm_nonneg (U := W))).trans hLoc
  have hMain := retained_walk_unit_holder_of_cutoff hTransport y hy hβ hβ₁ g hgSupp hGlob hSup
  have hDist : dB S y p ≤ dB T yT pT := by
    change S.dF y.1 p.1 ≤ T.dF yT.1 pT.1
    rw [hyT, hpT]
    exact hGeo.distance _ _
  have hExp := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hDist hδ))
  have hA' : 0 ≤ a * ((Z₀ + Zβ) * A) :=
    mul_nonneg (mul_nonneg (a0_pos S).le (aB_pos S y).le) (mul_nonneg (add_nonneg hZ₀ hZβ) hA)
  exact hMain.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp hBβ) hA') (by norm_num)).trans_eq (by ring))

set_option maxHeartbeats 2800000 in
-- The output block can change with the site in the cutoff neighbourhood.
/-- Values and signed first differences of a local Green response on the
four-spacing neighbourhood of an ambient determining site, for a source
on any block meeting the four-spacing input neighbourhood. -/
theorem retained_walk_unit_green_near_block [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {q : (toScales S hM hR).Idx} (hq : (toDomains S hM hR).InD q)
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (hGeo : RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD)
    {U V W : Cfg} {δ Ch β ε B₀ Bβ Bε₀ Bεβ : ℝ} (hδ : 0 ≤ δ) (hB₀ : 0 ≤ B₀)
    (y p : Bp S) (hy : y.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
    (hp : p.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
    (hNear : RetainedWalkCubeNeighbourhood q.1 (cubeC hM hR (q := q)) δ Ch y p)
    (r : Bp S) (hr : r ∈ walkCubeNearBlocks p)
    (f : J) {A : ℝ} (hA : 0 ≤ A) (hfLie : ∀ z, f z ∈ G.lieC)
    (hfBlock : ∀ z, z ∉ Blk S.toDomSeq (S.toDomSeq.sc r.1) r.1 → f z = 0)
    (hfVal : ∀ z, ‖f z‖ ≤ A) :
    let T := cubeT hM hR hq hme heM
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
    let D := T.ef ⁻¹' Ω
    (∀ κ z, z ∈ nearD T D → U κ z = W κ z) →
    CubeSmallFieldOperatorAgreement (S := T) hG D U W →
    ScalarPhysicalPropagatorClaims (S := T) hG Ω V W δ β ε B₀ Bβ Bε₀ Bεβ →
    let v : J := Gp T hG (fun _ => True) logM U 1 D f
    let a := a0 S * aB S y
    let E := Real.exp (34 * S.L * δ) * Real.exp (-(δ * dB S y p))
    ∀ z : Fine, Blocks.dinf z y.1 ≤ 4 * S.L ^ S.toDomSeq.sc y.1 →
      ‖v z‖ ≤ B₀ * ((S.L : ℝ) * a)^2 * E * A ∧
      ∀ b i, ‖signedDiff (T := S) b (aC S) U i v z‖ ≤ B₀ * ((S.L : ℝ) * a) * E * A := by
  classical
  intro T Ω D hUW hOps hBounds v a E z hz
  let c := cubeC hM hR (q := q)
  let zB : Bp S := ⟨bc S.toDomSeq z, bc_mem_detB S z⟩
  have hzBlock : z ∈ Blk S.toDomSeq (S.toDomSeq.sc zB.1) zB.1 := mem_blk_bc S z
  have hzNear : zB ∈ walkCubeNearBlocks y := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, z, hzBlock, hz⟩
  have hrSelf := mem_blk_bc S r.1
  rw [bc_of_detB S r.2] at hrSelf
  have hrCore := ((hNear.1 p hp).2.2 r hr).2 hrSelf
  have hzSelf := mem_blk_bc S zB.1
  rw [bc_of_detB S zB.2] at hzSelf
  have hzCore := ((hNear.1 y hy).2.2 zB hzNear).2 hzSelf
  obtain ⟨zT, hzT, hzScale, hzBlk⟩ := retained_walk_unit_local_block hGeo zB
    (tcube_mono S q.1 c (by decide : 1 ≤ 3) hzCore)
  obtain ⟨pT, hpT, _, hpBlk⟩ := retained_walk_unit_local_block hGeo r
    (tcube_mono S q.1 c (by decide : 1 ≤ 3) hrCore)
  have hzMem : z ∈ Blk T.toDomSeq (T.toDomSeq.sc zT.1) zT.1 := hzBlk ▸ hzBlock
  have hfSupp (s : Fine) (hs : s ∉ Blk T.toDomSeq (T.toDomSeq.sc pT.1) pT.1) : f s = 0 :=
    hfBlock s (by rwa [hpBlk] at hs)
  let w : J := Gp T hG (fun _ => True) logM W 1 D f
  have hvw : v = w := congrArg (fun K : Module.End ℂ J => K f) hOps.scalar
  have hwSupp : ∀ s, s ∉ D → w s = 0 := by
    intro s hs
    have hw : piF0 hG D w = w := (Gp_supp T hG W 1 D (fun _ => True) logM f).1
    have hws : D.indicator (fun s => piProj hG (w s)) s = w s := congrFun hw s
    rw [Set.indicator_of_notMem hs] at hws
    exact hws.symm
  have hDist : dB S zB r ≤ dB T zT pT := by
    change S.dF zB.1 r.1 ≤ T.dF zT.1 pT.1
    rw [hzT, hpT]
    exact hGeo.distance _ _
  obtain ⟨hE, hScale⟩ := hNear.2.1 z hz r hr
  have hDecay : Real.exp (-(δ * dB T zT pT)) ≤ E :=
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hDist hδ))).trans hE
  have ha : a0 T * aB T zT ≤ S.L * a := by
    rw [hzScale]
    have h := mul_le_mul_of_nonneg_left ((hNear.1 y hy).2.2 zB hzNear).1 (a0_pos S).le
    convert h using 1; unfold a; ring
  have ha₀ : 0 ≤ a0 T * aB T zT := mul_nonneg (a0_pos T).le (aB_pos T zT).le
  have hAE : 0 ≤ B₀ * E := mul_nonneg hB₀ (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  obtain ⟨hV, hD, _⟩ := hBounds.pointwise zT pT z hzMem f A hA hfLie hfSupp hfVal
  rw [hvw]
  refine ⟨?_, ?_⟩
  · refine hV.trans ?_
    have hScaleA := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha₀ ha 2) hA
    calc
      _ ≤ (B₀ * E) * (((S.L : ℝ) * a)^2 * A) := mul_le_mul
        (mul_le_mul_of_nonneg_left hDecay hB₀) hScaleA (by positivity) hAE
      _ = _ := by ring
  · intro b i
    have hFrame : signedDiff (T := S) b (aC S) U i w z = physicalScalarDifference T W b i w z :=
      (congrFun (signedDiff_frame_eq (T := T) b (aC T) i hUW w hwSupp) z).trans
        (congrFun (physicalScalarDifference_apply (S := T) W b i w) z).symm
    rw [hFrame]
    refine (hD b i).trans ?_
    calc
      _ ≤ (B₀ * E) * (((S.L : ℝ) * a) * A) := mul_le_mul
        (mul_le_mul_of_nonneg_left hDecay hB₀) (mul_le_mul_of_nonneg_right ha hA)
        (mul_nonneg ha₀ hA) hAE
      _ = _ := by ring

/-- The input block itself belongs to the counted neighbourhood. -/
theorem retained_walk_unit_near_self (p : Bp S) : p ∈ walkCubeNearBlocks p := by
  have hSelf := mem_blk_bc S p.1
  rw [bc_of_detB S p.2] at hSelf
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1, hSelf, by rw [dinf_self'' S]; omega⟩

/-- The real scalar version of the signed difference of a real cutoff. -/
def walkUnitRealCutoffDifference (b : Bool) (i : Fin 4) (h : Fine → ℝ) (z : Fine) : ℝ :=
  (h (walkCubeShift (S := S) b i z) - h z) / a0 S

theorem walkUnitRealCutoffDifference_cast (b : Bool) (i : Fin 4) (h : Fine → ℝ) (z : Fine) :
    (walkUnitRealCutoffDifference b i h z : ℂ) = walkCubeCutoffDifference b i h z := by
  change (((h (walkCubeShift (S := S) b i z) - h z) / a0 S : ℝ) : ℂ) =
    (aC S)⁻¹ * ((h (walkCubeShift b i z) : ℂ) - (h z : ℂ))
  push_cast
  ring

set_option maxHeartbeats 3500000 in
-- Use the block estimate for the principal term and first differences for the cutoff error.
/-- The output-difference Hölder estimate in clause (ii). -/
theorem retained_walk_unit_DF_holder_local [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {q : (toScales S hM hR).Idx} (hq : (toDomains S hM hR).InD q)
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (hGeo : RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD)
    {U V W : Cfg} {c_sf δ Ch β β₀ ε B₀ Bβ Bε₀ Bεβ : ℝ}
    (hδ : 0 ≤ δ) (hCh : 1 ≤ Ch) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hβ₀ : β ≤ β₀)
    (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ)
    (hTransport : RetainedWalkCubeTransport U V q.1 (cubeC hM hR (q := q)) c_sf)
    (hLeibniz : RetainedWalkCubeLeibniz U q.1 (cubeC hM hR (q := q)))
    (hDiff : RetainedWalkCubeFirstDifferences U ΩD q.1 (cubeC hM hR (q := q)))
    (y p : Bp S) (hy : y.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
    (hp : p.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
    (hNear : RetainedWalkCubeNeighbourhood q.1 (cubeC hM hR (q := q)) δ Ch y p)
    (h : Fine → ℝ) (hh : ∀ z, |h z| ≤ 1) (hProducts : RetainedWalkCubeProducts U V q.1 h Ch y p)
    (hFirst : ∀ b i z, ‖walkCubeCutoffDifference b i h z‖ ≤ Ch / sM S q.1)
    (hSecond : ∀ b i b' i' z, S.ef z ∈ ΩD →
      ‖walkCubeCutoffDifference b' i' (walkUnitRealCutoffDifference b i h) z‖ ≤ Ch / (sM S q.1)^2)
    (ζ : Fine → ℝ) (hζ : ∀ z ∉ walkCubeEnlargedBlock y, ζ z = 0)
    (f : J) (hfLie : ∀ z, f z ∈ G.lieC)
    (hfBlock : ∀ z, z ∉ Blk S.toDomSeq (S.toDomSeq.sc p.1) p.1 → f z = 0)
    (b : Bool) (i : Fin 4) :
    let T := cubeT hM hR hq hme heM
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
    let D := T.ef ⁻¹' Ω
    (∀ κ z, z ∈ nearD T D → U κ z = W κ z) →
    CubeSmallFieldOperatorAgreement (S := T) hG D U W →
    ScalarPhysicalPropagatorClaims (S := T) hG Ω V W δ β₀ ε B₀ Bβ Bε₀ Bεβ →
    let v : J := Gp T hG (fun _ => True) logM U 1 D (hmulL h f)
    let a := a0 S * aB S y
    let R := Real.exp (-(δ * dB S y p))
    let E := Real.exp (34 * (S.L : ℝ) * δ)
    let Cn := 2^10 * (N : ℝ) * (3 * (8 * (S.L : ℝ) + 2)^4) * Ch^2 * (S.L : ℝ)^6 * E
    let Z := walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ + ‖ζ‖
    walkUnitHolder U y β (hmulL ζ (signedDiff (T := S) b (aC S) U i (hmulL h v))) ≤
      Cn * (B₀ + Bβ) * a * Z * (R * ‖f‖) := by
  intro T Ω D hUW hOps hBounds v a R E Cn Z
  let g : J := hmulL h f
  let φ := walkUnitRealCutoffDifference b i h
  let step := if b then unit (SequenceAverages.N0 S) i else -unit (SequenceAverages.N0 S) i
  let ζ₁ : Fine → ℝ := fun z => ζ z * h (z + step)
  let f₁ : J := hmulL ζ₁ (signedDiff (T := S) b (aC S) U i v)
  let f₂ : J := hmulL ζ (hmulL φ v)
  have hζ₁ (z : Fine) (hz : z ∉ walkCubeEnlargedBlock y) : ζ₁ z = 0 := by
    simp only [ζ₁, hζ z hz, zero_mul]
  have hgLie (z : Fine) : g z ∈ G.lieC := (G.lieCSubmodule hG).smul_mem _ (hfLie z)
  have hgBlock (z : Fine) (hz : z ∉ Blk S.toDomSeq (S.toDomSeq.sc p.1) p.1) : g z = 0 := by
    change (h z : ℂ) • f z = 0
    rw [hfBlock z hz, smul_zero]
  have hgWide (z : Fine) (hz : z ∉ walkCubeEnlargedBlock p) : g z = 0 := by
    apply hgBlock
    intro hz'
    have h := dinf_le_half S hz'
    have hHalf := Blocks.two_half_add_one S.L_odd (S.toDomSeq.sc p.1)
    exact hz (show Blocks.dinf z p.1 < S.L ^ S.toDomSeq.sc p.1 by omega)
  have hgVal (z : Fine) : ‖g z‖ ≤ ‖f‖ := by
    change ‖(h z : ℂ) • f z‖ ≤ ‖f‖
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact ((mul_le_mul_of_nonneg_right (hh z) (norm_nonneg _)).trans_eq (one_mul _)).trans
      (norm_le_pi_norm f z)
  have hv (z : Fine) (hz : z ∉ S.ef ⁻¹' ΩD) : v z = 0 := by
    let zT : Site (SequenceAverages.N0 T) := z
    have hdz : zT ∉ D := fun hz' => hz hz'.1
    have hw : piF0 hG D v = v := (Gp_supp T hG U 1 D (fun _ => True) logM g).1
    let P : Site (SequenceAverages.N0 T) → Mat := fun s => piProj hG (v s)
    have hvz : D.indicator P zT = v z := congrFun hw zT
    exact hvz.symm.trans (Set.indicator_of_notMem hdz P)
  have ha : 0 ≤ a := mul_nonneg (a0_pos S).le (aB_pos S y).le
  have hR₀ : 0 ≤ R := (Real.exp_pos _).le
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hE : 1 ≤ E := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by positivity)
  have hZ : 0 ≤ Z := add_nonneg holderNorm_nonneg (norm_nonneg _)
  have hPrincipal := retained_walk_unit_DF_holder_principal hG hM hR hme heM hq hGeo
    hδ hβ hβ₁ hβ₀ hBβ hTransport y p hy
    (tcube_mono S q.1 (cubeC hM hR (q := q)) (by decide : 0 ≤ 3) hp)
    ζ₁ hζ₁ g (norm_nonneg f) hgLie hgWide hgVal b i
    hUW hOps hBounds
  have hProd := ((hProducts.2.2 β hβ hβ₁).1 ζ step hζ)
  change _ ≤ (1 + Ch) * Z at hProd
  have h1 : walkUnitHolder U y β f₁ ≤ 6 * (1 + Ch) * Bβ * a * Z * (R * ‖f‖) := by
    have hProd' : ‖ζ₁‖ + walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ₁ ≤ (1 + Ch) * Z := by
      rw [add_comm]
      exact hProd
    calc
      _ ≤ 6 * (Bβ * R) * (a * ((‖ζ₁‖ + walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ₁) * ‖f‖)) :=
        hPrincipal
      _ ≤ 6 * (Bβ * R) * (a * (((1 + Ch) * Z) * ‖f‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hProd' (norm_nonneg f)) ha) (by positivity)
      _ = _ := by ring
  let M := sM S q.1
  let m := Ch / M
  let C := Ch / M^2
  let P := B₀ * E * (R * ‖f‖)
  let F := (S.L * a)^2 * P
  let D' := a * (S.L * a) * P
  let t := 2 * Ch * (S.L : ℝ)^2 * a * P
  have hMpos : 0 < M := sM_pos (S := S) q.1
  have hm : 0 ≤ m := div_nonneg (zero_le_one.trans hCh) hMpos.le
  have hC : 0 ≤ C := div_nonneg (zero_le_one.trans hCh) (sq_nonneg _)
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have hRoom : m * a ≤ Ch := hNear.2.2.2.2.2
  have haM : a ≤ M := by
    have h' : Ch * a ≤ Ch * M := by
      have hm' := hRoom
      dsimp only [m] at hm'
      rwa [div_mul_eq_mul_div, div_le_iff₀ hMpos] at hm'
    exact le_of_mul_le_mul_left h' (zero_lt_one.trans_le hCh)
  have hSq : (a / M)^2 ≤ 1 := by
    refine (pow_le_pow_left₀ (div_nonneg ha hMpos.le) ((div_le_one hMpos).mpr haM) 2).trans_eq ?_
    exact one_pow 2
  have hφ (z : Fine) : |φ z| ≤ m := by
    have h' := hFirst b i z
    rwa [← walkUnitRealCutoffDifference_cast, Complex.norm_real, Real.norm_eq_abs] at h'
  have hφD (b' : Bool) (i' : Fin 4) (z : Fine) (hz : v z ≠ 0) :
      ‖walkCubeCutoffDifference b' i' φ z‖ ≤ C :=
    hSecond b i b' i' z (not_not.mp (fun hz' => hz (hv z hz')))
  have hVal (z : Fine) (hz : Blocks.dinf z y.1 ≤ 2 * S.L ^ S.toDomSeq.sc y.1) : ‖v z‖ ≤ F := by
    have h' := (retained_walk_unit_green_near_block hG hM hR hme heM hq hGeo hδ hB₀ y p hy hp hNear
      p (retained_walk_unit_near_self p) g (norm_nonneg f) hgLie hgBlock hgVal hUW hOps hBounds z
      (hz.trans (by omega))).1
    exact h'.trans_eq (by dsimp only [F, P]; ring)
  have hGrad (b' : Bool) (i' : Fin 4) (z : Fine)
      (hz : Blocks.dinf z y.1 ≤ 2 * S.L ^ S.toDomSeq.sc y.1) :
      a * ‖signedDiff (T := S) b' (aC S) U i' v z‖ ≤ D' := by
    have h' := (retained_walk_unit_green_near_block hG hM hR hme heM hq hGeo hδ hB₀ y p hy hp hNear
      p (retained_walk_unit_near_self p) g (norm_nonneg f) hgLie hgBlock hgVal hUW hOps hBounds z
      (hz.trans (by omega))).2 b' i'
    exact (mul_le_mul_of_nonneg_left h' ha).trans_eq (by dsimp only [D', P]; ring)
  let J₀ := Ch * (S.L : ℝ)^2 * a * P
  have hJ₀ : 0 ≤ J₀ := by dsimp only [J₀]; positivity
  have hMF : m * F ≤ J₀ := by
    calc
      _ = (m * a) * ((S.L : ℝ)^2 * a * P) := by dsimp only [F]; ring
      _ ≤ Ch * ((S.L : ℝ)^2 * a * P) := mul_le_mul_of_nonneg_right hRoom (by positivity)
      _ = _ := by dsimp only [J₀]; ring
  have hMD : m * D' ≤ J₀ := by
    calc
      _ = (m * a) * (S.L * a * P) := by dsimp only [D']; ring
      _ ≤ Ch * (S.L * a * P) := mul_le_mul_of_nonneg_right hRoom (by positivity)
      _ ≤ Ch * ((S.L : ℝ)^2 * a * P) := by
        have hL₂ : (S.L : ℝ) ≤ (S.L : ℝ)^2 := by nlinarith only [hL, sq_nonneg ((S.L : ℝ) - 1)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL₂ ha) hP) (zero_le_one.trans hCh)
      _ = _ := by dsimp only [J₀]; ring
  have hCF : a * C * F ≤ J₀ := by
    calc
      _ = (a / M)^2 * J₀ := by dsimp only [C, F, J₀]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hSq hJ₀).trans_eq (one_mul _)
  have h0 : m * F ≤ t := hMF.trans (by dsimp only [J₀, t] at hJ₀ ⊢; linarith)
  have h1' : m * D' + a * C * F ≤ t :=
    (add_le_add hMD hCF).trans_eq (by dsimp only [J₀, t]; ring)
  have h2 : walkUnitHolder U y β f₂ ≤ 8 * Ch * (S.L : ℝ)^2 * E * B₀ * a * Z * (R * ‖f‖) := by
    have h' := retained_walk_unit_holder_product_error hDiff hLeibniz y hy hβ hβ₁ ζ φ v hm hC ht
      hζ hv hφ hφD hVal (fun _ => hGrad) h0 h1'
    exact h'.trans_eq (by dsimp only [t, P, Z]; ring)
  have hSplit : hmulL ζ (signedDiff (T := S) b (aC S) U i (hmulL h v)) = f₁ + f₂ := by
    funext z
    change (ζ z : ℂ) • signedDiff (T := S) b (aC S) U i (hmulL h v) z =
      (ζ₁ z : ℂ) • signedDiff (T := S) b (aC S) U i v z + (ζ z : ℂ) • ((φ z : ℂ) • v z)
    rw [(hLeibniz b i z h v).1, ← walkUnitRealCutoffDifference_cast, smul_add]
    have hStep : walkCubeShift (S := S) b i z = z + step := by cases b <;> simp [step, walkCubeShift, sub_eq_add_neg]
    rw [hStep, smul_smul]
    exact congrArg (fun c : ℂ => c • signedDiff (T := S) b (aC S) U i v z +
      (ζ z : ℂ) • ((φ z : ℂ) • v z)) (Complex.ofReal_mul _ _).symm
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hCount : (1 : ℝ) ≤ 3 * (8 * (S.L : ℝ) + 2)^4 := by
    have h := one_le_pow₀ (show 1 ≤ 8 * (S.L : ℝ) + 2 by linarith) (n := 4)
    linarith
  have hCn := consts_le_Cn hN hCount hCh hL hE
  let B := 1 + Ch + 5 * S.L * E + 8 * Ch * (S.L : ℝ)^2 * E
  have hMain : 6 * (1 + Ch) ≤ B := by
    have h1 := one_le_mul_of_one_le_of_one_le hL hE
    have h2 := le_mul_of_one_le_right (zero_le_one.trans hCh)
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL (n := 2)) hE)
    dsimp only [B]
    nlinarith only [h1, h2, hCh]
  have hErr : 8 * Ch * (S.L : ℝ)^2 * E ≤ B := by
    dsimp only [B]
    linarith only [hCh, mul_nonneg (Nat.cast_nonneg S.L) (zero_le_one.trans hE)]
  have hCn' : B ≤ Cn := hCn.2.2.2.1
  have hCoeff₁ := mul_le_mul_of_nonneg_right (hMain.trans hCn') hBβ
  have hCoeff₂ := mul_le_mul_of_nonneg_right (hErr.trans hCn') hB₀
  have hCoeff := mul_le_mul_of_nonneg_right (add_le_add hCoeff₁ hCoeff₂)
    (mul_nonneg (mul_nonneg ha hZ) (mul_nonneg hR₀ (norm_nonneg f)))
  rw [hSplit]
  refine (walkUnitHolder_add_le U y β f₁ f₂).trans ((add_le_add h1 h2).trans ?_)
  linarith only [hCoeff]

/-- Use the physical source and mixed Hölder profiles for a single
signed scalar source, with its own Hölder input bound. -/
theorem retained_walk_unit_signed_source_holder {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {V U : Cfg} {δ β β₀ ε B₀ Bβ Bε₀ Bεβ : ℝ}
    (hBounds : ScalarPhysicalPropagatorClaims hG ΩD V U δ β₀ ε B₀ Bβ Bε₀ Bεβ)
    (y p : Bp S) (hβ : 0 ≤ β) (hβ₀ : β ≤ β₀)
    (ζ : Fine → ℝ) {Z₀ Zβ : ℝ} (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ)
    (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ)
    (f : J) {A : ℝ} (hA : 0 ≤ A) (hfLie : ∀ z, f z ∈ G.lieC)
    (hfSupp : ∀ z, aB S p ≤ (Blocks.dinf z p.1 : ℝ) → f z = 0)
    (hfVal : ∀ z, ‖f z‖ ≤ A) (b d : Bool) (i κ : Fin 4) :
    let F := Gp S hG (fun _ => True) logM U 1 (S.ef ⁻¹' ΩD)
    let v := F (signedDiff (T := S) d (aC S) U i f)
    let R := Real.exp (-(δ * dB S y p))
    ScalarCutoffHolderBound V U y β (hmulL ζ v)
      ((Bβ * R) * (a0 S * aB S y * ((Z₀ + Zβ) * A))) ∧
    (β + ε ≤ 1 → ∀ H : ℝ, 0 ≤ H →
      holderNorm S.L (S.toDomSeq.sc p.1) V (β + ε) (fun (_ : Unit) => f) ≤ H →
      ScalarCutoffHolderBound V U y β (hmulL ζ (physicalScalarDifference S U b κ v))
        ((Bεβ * R) * ((Z₀ + Zβ) * (H + A)))) := by
  classical
  intro F v R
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
  have hgSupp (k : Fin 4) (z : Fine) (hz : aB S p ≤ (Blocks.dinf z p.1 : ℝ)) : g k z = 0 := by
    by_cases hk : k = i
    · subst k
      simpa only [g, Pi.single_eq_same] using hfSupp z hz
    · simp only [g, Pi.single_eq_of_ne hk, Pi.zero_apply]
  have hD : physicalScalarDivergence S U d g = signedDiff (T := S) d (aC S) U i f :=
    physical_scalar_divergence_single U d i f
  obtain ⟨h, hMixed⟩ := hBounds.sourceHolder y p β hβ hβ₀ ζ Z₀ Zβ hZ₀ hZβ hζ
    b d κ g A hA hgLie hgSupp hgVal
  refine ⟨?_, ?_⟩
  · change ScalarCutoffHolderBound V U y β (fun z => (ζ z : ℂ) • v z) _
    simpa only [hD, v, F, R] using h
  · intro hβε H hH hF
    have hgHolder (k : Fin 4) :
        holderNorm S.L (S.toDomSeq.sc p.1) V (β + ε) (fun (_ : Unit) => g k) ≤ H := by
      by_cases hk : k = i
      · subst k
        simpa only [g, Pi.single_eq_same] using hF
      · have hg0 : g k = 0 := by simp only [g, Pi.single_eq_of_ne hk]
        rw [hg0]
        refine (holderNorm_le_iff hH).mpr fun _ z z' γ _ _ _ => ?_
        simpa only [Pi.zero_apply, Ad, mul_zero, zero_mul, sub_self, norm_zero, mul_zero] using hH
    change ScalarCutoffHolderBound V U y β (fun z => (ζ z : ℂ) • physicalScalarDifference S U b κ v z) _
    simpa only [hD, v, F, R] using hMixed hβε H hH hgHolder

set_option maxHeartbeats 3200000 in
-- Apply the same scalar Green profile to each physical source block.
/-- Local value and gradient estimates for the correction source spread
over the (N_c) input blocks. -/
theorem retained_walk_unit_green_near_sum [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {q : (toScales S hM hR).Idx} (hq : (toDomains S hM hR).InD q)
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (hGeo : RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD)
    {U V W : Cfg} {δ Ch β ε B₀ Bβ Bε₀ Bεβ : ℝ} (hδ : 0 ≤ δ) (hB₀ : 0 ≤ B₀)
    (y p : Bp S) (hy : y.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
    (hp : p.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
    (hNear : RetainedWalkCubeNeighbourhood q.1 (cubeC hM hR (q := q)) δ Ch y p)
    (f : J) {A : ℝ} (hA : 0 ≤ A) (hfLie : ∀ z, f z ∈ G.lieC)
    (hf : ∀ z, S.L ^ S.toDomSeq.sc p.1 < Blocks.dinf z p.1 → f z = 0)
    (hfVal : ∀ z, ‖f z‖ ≤ A) :
    let T := cubeT hM hR hq hme heM
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
    let D := T.ef ⁻¹' Ω
    (∀ κ z, z ∈ nearD T D → U κ z = W κ z) →
    CubeSmallFieldOperatorAgreement (S := T) hG D U W →
    ScalarPhysicalPropagatorClaims (S := T) hG Ω V W δ β ε B₀ Bβ Bε₀ Bεβ →
    let v : J := Gp T hG (fun _ => True) logM U 1 D f
    let a := a0 S * aB S y
    let E := Real.exp (34 * S.L * δ) * Real.exp (-(δ * dB S y p))
    let Nc := 3 * (8 * (S.L : ℝ) + 2)^4
    ∀ z : Fine, Blocks.dinf z y.1 ≤ 4 * S.L ^ S.toDomSeq.sc y.1 →
      ‖v z‖ ≤ Nc * B₀ * ((S.L : ℝ) * a)^2 * E * A ∧
      ∀ b i, ‖signedDiff (T := S) b (aC S) U i v z‖ ≤ Nc * B₀ * ((S.L : ℝ) * a) * E * A := by
  classical
  intro T Ω D hUW hOps hBounds v a E Nc z hz
  let K : Module.End ℂ J := Gp T hG (fun _ => True) logM U 1 D
  let vBlock (r : Bp S) : J := Set.indicator
    (↑(Blk S.toDomSeq (S.toDomSeq.sc r.1) r.1) : Set Fine) f
  let blocks := walkCubeNearBlocks p
  have hCard : (blocks.card : ℝ) ≤ Nc := by
    dsimp only [blocks, Nc]
    exact_mod_cast (hNear.1 p hp).2.1
  have hSplit : ∑ r ∈ blocks, vBlock r = f := retained_walk_unit_source_blocks p f hf
  have hEach (r : Bp S) (hr : r ∈ blocks) :
      ‖K (vBlock r) z‖ ≤ B₀ * ((S.L : ℝ) * a)^2 * E * A ∧
      ∀ b i, ‖signedDiff (T := S) b (aC S) U i (K (vBlock r)) z‖ ≤
        B₀ * ((S.L : ℝ) * a) * E * A := by
    have hR₀ : (0 : Mat) ∈ G.lieC := (G.lieCSubmodule hG).zero_mem
    have hrLie (x : Fine) : vBlock r x ∈ G.lieC := by
      simp only [vBlock, Set.indicator_apply]
      split
      · exact hfLie x
      · exact hR₀
    have hrSupp (x : Fine) (hx : x ∉ Blk S.toDomSeq (S.toDomSeq.sc r.1) r.1) : vBlock r x = 0 :=
      Set.indicator_of_notMem hx _
    have hrVal (x : Fine) : ‖vBlock r x‖ ≤ A := by
      simp only [vBlock, Set.indicator_apply]
      split
      · exact hfVal x
      · simpa only [norm_zero] using hA
    exact retained_walk_unit_green_near_block hG hM hR hme heM hq hGeo hδ hB₀ y p hy hp hNear
      r hr (vBlock r) hA hrLie hrSupp hrVal hUW hOps hBounds z hz
  have hSum (P : Module.End ℂ J) (B : ℝ) (hB : 0 ≤ B)
      (hP : ∀ r ∈ blocks, ‖P (vBlock r) z‖ ≤ B) : ‖P f z‖ ≤ Nc * B := by
    calc
      _ = ‖∑ r ∈ blocks, P (vBlock r) z‖ := by rw [← Finset.sum_apply, ← map_sum, hSplit]
      _ ≤ ∑ r ∈ blocks, ‖P (vBlock r) z‖ := norm_sum_le _ _
      _ ≤ ∑ _r ∈ blocks, B := Finset.sum_le_sum hP
      _ = (blocks.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCard hB
  have ha : 0 ≤ a := mul_nonneg (a0_pos S).le (aB_pos S y).le
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  constructor
  · exact (hSum K _ (by positivity) (fun r hr => (hEach r hr).1)).trans_eq (by ring)
  · intro b i
    let P := physicalScalarDifference S U b i * K
    have hP (g : J) : P g z = signedDiff (T := S) b (aC S) U i (K g) z := by
      change physicalScalarDifference S U b i (K g) z = _
      exact congrFun (physicalScalarDifference_apply (S := S) U b i (K g)) z
    change ‖signedDiff (T := S) b (aC S) U i (K f) z‖ ≤ _
    rw [← hP f]
    refine (hSum P (B₀ * ((S.L : ℝ) * a) * E * A) (by positivity) (fun r hr => ?_)).trans_eq (by ring)
    rw [hP]
    exact (hEach r hr).2 b i

set_option maxHeartbeats 3500000 in
-- Match both block scales before using the source and mixed cutoff bounds.
/-- Principal terms in the input and mixed-difference Hölder estimates.
The source and the output stencil use the physical frame of the same
local scalar inverse. -/
theorem retained_walk_unit_FD_holder_principal [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {q : (toScales S hM hR).Idx} (hq : (toDomains S hM hR).InD q)
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (hGeo : RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD)
    {U V W : Cfg} {c_sf δ β β₀ ε B₀ Bβ Bε₀ Bεβ : ℝ}
    (hδ : 0 ≤ δ) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hβ₀ : β ≤ β₀)
    (hBβ : 0 ≤ Bβ) (hBεβ : 0 ≤ Bεβ)
    (hTransport : RetainedWalkCubeTransport U V q.1 (cubeC hM hR (q := q)) c_sf)
    (y p : Bp S) (hy : y.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
    (hp : p.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
    (ζ : Fine → ℝ) (hζ : ∀ z ∉ walkCubeEnlargedBlock y, ζ z = 0)
    (f : J) {A : ℝ} (hA : 0 ≤ A) (hfLie : ∀ z, f z ∈ G.lieC)
    (hf : ∀ z ∉ walkCubeEnlargedBlock p, f z = 0) (hfVal : ∀ x, ‖f x‖ ≤ A)
    (b d : Bool) (i κ : Fin 4) :
    let T := cubeT hM hR hq hme heM
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
    let D := T.ef ⁻¹' Ω
    (∀ z, z ∉ D → f z = 0) →
    (∀ μ z, z ∈ nearD T D → U μ z = W μ z) →
    CubeSmallFieldOperatorAgreement (S := T) hG D U W →
    ScalarPhysicalPropagatorClaims (S := T) hG Ω V W δ β₀ ε B₀ Bβ Bε₀ Bεβ →
    let K : Module.End ℂ J := Gp T hG (fun _ => True) logM U 1 D
    let v := K (signedDiff (T := S) d (aC S) U i f)
    let a := a0 S * aB S y
    let R := Real.exp (-(δ * dB S y p))
    let Z := ‖ζ‖ + walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ
    walkUnitHolder U y β (hmulL ζ v) ≤ 6 * (Bβ * R) * (a * (Z * A)) ∧
    (β + ε ≤ 1 → ∀ H : ℝ, 0 ≤ H →
      holderNorm S.L (S.toDomSeq.sc p.1) V (β + ε) (fun (_ : Unit) => f) ≤ H →
      walkUnitHolder U y β (hmulL ζ (signedDiff (T := S) b (aC S) U κ v)) ≤
        6 * (Bεβ * R) * (Z * (H + A))) := by
  intro T Ω D hfDom hUW hOps hBounds K v a R Z
  let c := cubeC hM hR (q := q)
  have hBox := tcube_mono S q.1 c (by decide : 0 ≤ 3)
  obtain ⟨yT, hyT, hyScale, _⟩ := retained_walk_unit_local_block hGeo y (hBox hy)
  obtain ⟨pT, hpT, hpScale, _⟩ := retained_walk_unit_local_block hGeo p (hBox hp)
  have hySc : T.toDomSeq.sc yT.1 = S.toDomSeq.sc y.1 := hyT ▸ hGeo.scale y.1 (hBox hy)
  have hpSc : T.toDomSeq.sc pT.1 = S.toDomSeq.sc p.1 := hpT ▸ hGeo.scale p.1 (hBox hp)
  let Z₀ := ‖ζ‖
  let Zβ := walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ
  have hZ₀ : 0 ≤ Z₀ := norm_nonneg _
  have hZβ : 0 ≤ Zβ := holderNorm_nonneg
  have hCut := retained_walk_unit_holder_cutoff y β ζ hζ
  have hCutT : BlockHolderCutoff T yT β ζ Z₀ Zβ := by
    refine ⟨?_, hCut.norm_le, ?_⟩
    · intro z hz
      rw [hySc, hyT] at hz
      exact hCut.supported z hz
    · intro z z' hz
      rw [hySc] at hz
      rw [hyScale]
      exact hCut.modulus z z' hz
  have hfSupp (z : Fine) (hz : aB T pT ≤ (Blocks.dinf z pT.1 : ℝ)) : f z = 0 := by
    rw [hpT, hpScale] at hz
    apply hf
    show ¬Blocks.dinf z p.1 < S.L ^ S.toDomSeq.sc p.1
    unfold aB at hz
    exact not_lt_of_ge (by exact_mod_cast hz)
  let g : J := signedDiff (T := T) d (aC T) W i f
  let w : J := Gp T hG (fun _ => True) logM W 1 D g
  have hv : v = w := by
    change K (signedDiff (T := S) d (aC S) U i f) = _
    have hFrame : signedDiff (T := S) d (aC S) U i f = g :=
      signedDiff_frame_eq (T := T) d (aC T) i hUW f hfDom
    rw [hFrame]
    exact congrArg (fun M : Module.End ℂ J => M g) hOps.scalar
  have hwSupp (z : Fine) (hz : z ∉ D) : w z = 0 := by
    let zT : Site (SequenceAverages.N0 T) := z
    have hW : piF0 hG D w = w := (Gp_supp T hG W 1 D (fun _ => True) logM g).1
    let P : Site (SequenceAverages.N0 T) → Mat := fun s => piProj hG (w s)
    have hwz : D.indicator P zT = w z := congrFun hW zT
    exact hwz.symm.trans (Set.indicator_of_notMem hz P)
  have hLocal := retained_walk_unit_signed_source_holder hG hBounds yT pT hβ hβ₀ ζ
    hZ₀ hZβ hCutT f hA hfLie hfSupp hfVal b d i κ
  have hSpan : a0 T * aB T yT = a := by rw [hyScale]
  have hLift (u : J) {H : ℝ}
      (hLoc : ScalarCutoffHolderBound (S := T) V W yT β (hmulL ζ u) H) :
      walkUnitHolder U y β (hmulL ζ u) ≤ 6 * H := by
    have hgSupp (z : Fine) (hz : z ∉ walkCubeEnlargedBlock y) : hmulL ζ u z = 0 := by
      change (ζ z : ℂ) • u z = 0
      rw [hζ z hz, Complex.ofReal_zero, zero_smul]
    have hGlob := hLoc.2
    rw [hSpan] at hGlob
    have hSup := (le_add_of_nonneg_left (holderNorm_nonneg (U := W))).trans hLoc.1
    exact retained_walk_unit_holder_of_cutoff hTransport y hy hβ hβ₁ (hmulL ζ u) hgSupp hGlob hSup
  have hDist : dB S y p ≤ dB T yT pT := by
    change S.dF y.1 p.1 ≤ T.dF yT.1 pT.1
    rw [hyT, hpT]
    exact hGeo.distance _ _
  have hExp : Real.exp (-(δ * dB T yT pT)) ≤ R :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hDist hδ))
  have ha : 0 ≤ a := mul_nonneg (a0_pos S).le (aB_pos S y).le
  have hZ : 0 ≤ Z := add_nonneg hZ₀ hZβ
  rw [hv]
  constructor
  · have hMain := hLift w hLocal.1
    rw [hSpan] at hMain
    have hCoeff := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp hBβ)
      (mul_nonneg ha (mul_nonneg hZ hA))
    exact hMain.trans ((mul_le_mul_of_nonneg_left hCoeff (by norm_num)).trans_eq (by ring))
  · intro hβε H hH hF
    have hF' : holderNorm T.L (T.toDomSeq.sc pT.1) V (β + ε) (fun (_ : Unit) => f) ≤ H := by
      rw [hpSc]
      exact hF
    have hFrame : signedDiff (T := S) b (aC S) U κ w = physicalScalarDifference T W b κ w :=
      (signedDiff_frame_eq (T := T) b (aC T) κ hUW w hwSupp).trans
        (physicalScalarDifference_apply (S := T) W b κ w).symm
    rw [hFrame]
    have hMain := hLift (physicalScalarDifference T W b κ w) (hLocal.2 hβε H hH hF')
    have hCoeff := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp hBεβ)
      (mul_nonneg hZ (add_nonneg hH hA))
    exact hMain.trans ((mul_le_mul_of_nonneg_left hCoeff (by norm_num)).trans_eq (by ring))

end

end CoreLean.WalkLocal
