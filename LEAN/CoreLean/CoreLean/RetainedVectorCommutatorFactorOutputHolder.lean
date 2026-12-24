module

public import CoreLean.RetainedVectorCommutatorFactorHolder
public import CoreLean.RetainedVectorCommutatorFactorL2

@[expose] public section

/-! The output-difference Hölder bound for families of physical vector factors. -/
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

omit [NeZero N] in
private theorem outputHolder_constant (hN : 1 ≤ N) {δ Ch : ℝ} (hδ : 0 ≤ δ) (hCh : 1 ≤ Ch) :
    24 * Ch * (S.L : ℝ)^2 * Real.exp (34 * S.L * δ) ≤ retainedVectorUnitConstant S.L N Ch δ := by
  let E := Real.exp (34 * (S.L : ℝ) * δ)
  let Nc := 3 * (8 * (S.L : ℝ) + 2)^4
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNc' : (1 : ℝ) ≤ 8 * (S.L : ℝ) + 2 := by linarith
  have hNc : 1 ≤ Nc := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hNc')
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  have hExtra : 1 ≤ N * Nc * Ch * (S.L : ℝ)^4 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hN' hNc) hCh) (one_le_pow₀ hL)
  have hPos : 0 ≤ Ch * (S.L : ℝ)^2 * E := by positivity
  calc
    _ = 24 * (Ch * (S.L : ℝ)^2 * E) := by dsimp only [E]; ring
    _ ≤ (2^10 * (N * Nc * Ch * (S.L : ℝ)^4)) * (Ch * (S.L : ℝ)^2 * E) :=
      mul_le_mul_of_nonneg_right (by linarith only [hExtra]) hPos
    _ = _ := by unfold retainedVectorUnitConstant; dsimp only [E, Nc]; ring

set_option maxHeartbeats 4300000 in
/-- The first output difference from a single nearby source block. This
coefficient is also used when the input cutoff produces several sources. -/
theorem retained_vector_factor_DF_holder_near_source {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {q : (toScales S hM hR).Idx} (hq : (toDomains S hM hR).InD q)
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (hGeo : RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD)
    {U V W : Config N (SequenceAverages.N0 S)} {c_sf δ Ch β β₀ ε B₀ Bβ B'₀ B'β : ℝ}
    (hδ : 0 ≤ δ) (hCh : 1 ≤ Ch) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hβ₀ : β ≤ β₀)
    (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) :
    let T := cubeT hM hR hq hme heM
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
    let D := T.ef ⁻¹' Ω
    let c := cubeC hM hR (q := q)
    let K : Module.End ℂ Forms := GsD T hG (fun _ => True) logM U 1 D (aC_ne T)
    (∀ ν z, z ∈ nearD T D → U ν z = W ν z) →
    CubeSmallFieldOperatorAgreement (S := T) hG D U W →
    VectorPhysicalPropagatorClaims (S := T) hG Ω V W δ β₀ ε B₀ Bβ B'₀ B'β →
    RetainedWalkCubeTransport U V q.1 c c_sf →
    RetainedWalkCubeLeibniz U q.1 c →
    RetainedWalkCubeFirstDifferences U ΩD q.1 c →
    ∀ h : Fine → ℝ,
    (∀ b κ z, ‖walkCubeCutoffDifference b κ h z‖ ≤ Ch / sM S q.1) →
    (∀ b d κ ν z, S.ef z ∈ ΩD →
      ‖walkCubeCutoffDifference b κ (walkUnitRealCutoffDifference d ν h) z‖ ≤ Ch / (sM S q.1)^2) →
    ∀ y p : Bp S, y.1 ∈ tcube S q.1 c 0 → p.1 ∈ tcube S q.1 c 0 →
      RetainedWalkCubeNeighbourhood q.1 c δ Ch y p → RetainedWalkCubeProducts U V q.1 h Ch y p →
      ∀ r : Bp S, r ∈ walkCubeNearBlocks p →
      ∀ ζ : Fine → ℝ, (∀ z ∉ walkCubeEnlargedBlock y, ζ z = 0) →
      ∀ (ι : Type) [Fintype ι] (Λ : ι → Forms),
      (∀ i, VecUnits.SuppIn (↑block[r] : Set Fine) (Λ i)) → ∀ (b : Bool) (κ : Fin 4),
      let F : Module.End ℂ Forms := HL (N := N) h * K
      retainedVectorUnitHolder U β y (fun i => HL ζ (vectorSignedDiff b (aC S) U κ (F (Λ i)))) ≤
        (24 * Ch * (S.L : ℝ)^2 * Real.exp (34 * S.L * δ)) * (B₀ + Bβ) * (a0 S * aB S y) *
          (walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ + ‖ζ‖) * Real.exp (-(δ * dB S y p)) * ‖Λ‖ := by
  intro T Ω D c K hUW hOp hPhys hTransport hLeib hDiff h hFirst hSecond y p hy hp hNear hProd r hr ζ hζ ι _ Λ hΛ b κ F
  let a := a0 S * aB S y
  let Q := Real.exp (-(δ * dB S y p))
  let E := Real.exp (34 * (S.L : ℝ) * δ)
  let Z := walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ + ‖ζ‖
  let M := sM S q.1
  let m := Ch / M
  let m₂ := Ch / M^2
  let P := B₀ * E * Q * ‖Λ‖
  let B := 12 * Ch * (S.L : ℝ)^2 * E
  let C := B * (B₀ + Bβ) * a * Z * Q * ‖Λ‖
  let φ := walkUnitRealCutoffDifference b κ h
  let step := if b then unit (SequenceAverages.N0 S) κ else -unit (SequenceAverages.N0 S) κ
  let ζ₁ z := ζ z * h (z + step)
  have ha : 0 ≤ a := mul_nonneg (a0_pos S).le (aB_pos S y).le
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL₂ : 1 ≤ (S.L : ℝ)^2 := one_le_pow₀ hL
  have hZ : 0 ≤ Z := add_nonneg holderNorm_nonneg (norm_nonneg _)
  have hMpos : 0 < M := sM_pos (S := S) q.1
  have hCh₀ := zero_le_one.trans hCh
  have hm : 0 ≤ m := div_nonneg hCh₀ hMpos.le
  have hm₂ : 0 ≤ m₂ := div_nonneg hCh₀ (sq_nonneg _)
  have hP : 0 ≤ P := by dsimp only [P, E, Q]; positivity
  have hB : 0 ≤ B := by dsimp only [B, E]; positivity
  have hC : 0 ≤ C := by dsimp only [C, Q]; positivity
  have hRoom : m * a ≤ Ch := hNear.2.2.2.2.2
  have haM : a ≤ M := by
    have H : (Ch / M) * a ≤ Ch := hRoom
    rw [div_mul_eq_mul_div, div_le_iff₀ hMpos] at H
    exact le_of_mul_le_mul_left H (zero_lt_one.trans_le hCh)
  have hRoom₂ : m₂ * a^2 ≤ Ch := by
    have H := pow_le_pow_left₀ (div_nonneg ha hMpos.le) ((div_le_one hMpos).mpr haM) 2
    calc
      _ = Ch * (a / M)^2 := by dsimp only [m₂]; ring
      _ ≤ Ch * 1^2 := mul_le_mul_of_nonneg_left H hCh₀
      _ = Ch := by ring
  have hζ₁ (z : Fine) (hz : z ∉ walkCubeEnlargedBlock y) : ζ₁ z = 0 := by simp only [ζ₁, hζ z hz, zero_mul]
  have hZ₁ : ‖ζ₁‖ + walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ₁ ≤ (1 + Ch) * Z := by
    rw [add_comm]
    exact (hProd.2.2 β hβ hβ₁).1 ζ step hζ
  have hφ (z : Fine) : |φ z| ≤ m := by
    have H := hFirst b κ z
    rwa [← walkUnitRealCutoffDifference_cast, Complex.norm_real, Real.norm_eq_abs] at H
  have hrSelf : r.1 ∈ block[r] := by
    have H := mem_blk_bc S r.1
    rwa [bc_of_detB S r.2] at H
  have hr3 : r.1 ∈ tcube S q.1 c 3 :=
    tcube_mono S q.1 c (by decide : 1 ≤ 3) (((hNear.1 p hp).2.2 r hr).2 hrSelf)
  have hySelf : Blocks.dinf y.1 y.1 ≤ 4 * S.L ^ S.toDomSeq.sc y.1 := by rw [dinf_self'']; omega
  have hDecay : Real.exp (-(δ * dB S y r)) ≤ E * Q := by
    have H := (hNear.2.1 y.1 hySelf r hr).1
    rwa [bc_of_detB S y.2] at H
  let Out : ι → Forms := fun i => HL ζ (vectorSignedDiff b (aC S) U κ (F (Λ i)))
  have hOut (i : ι) (μ : Fin 4) : walkUnitHolder U y β (Out i μ) ≤ C := by
    let J : Forms := Λ i
    let v : Forms := K J
    let f₁ := hmulL ζ₁ (signedDiff (T := S) b (aC S) U κ (v μ))
    let f₂ := hmulL ζ (hmulL φ (v μ))
    have hJ : VecUnits.SuppIn (↑block[r] : Set Fine) J := hΛ i
    have hJwide : VecUnits.SuppIn (walkCubeEnlargedBlock r) J := by
      intro μ' z hz
      apply hJ μ' z
      intro hz'
      have hd := dinf_le_half S hz'
      have hHalf := Blocks.two_half_add_one S.L_odd (S.toDomSeq.sc r.1)
      exact hz (show Blocks.dinf z r.1 < S.L ^ S.toDomSeq.sc r.1 by omega)
    have hJV (i' : Fin 4) (z : Fine) : ‖J i' z‖ ≤ ‖Λ‖ :=
      (norm_le_pi_norm (Λ i i') z).trans ((norm_le_pi_norm (Λ i) i').trans (norm_le_pi_norm Λ i))
    have hMain := retained_vector_factor_DF_holder_principal hG hM hR hme heM hq hGeo hδ hβ hβ₁ hβ₀ hBβ
      hTransport y r hy hr3 ζ₁ hζ₁ J (norm_nonneg Λ) hJwide hJV b κ μ hUW hOp hPhys
    have h₁ : walkUnitHolder U y β f₁ ≤ (6 * (1 + Ch) * E) * Bβ * a * Z * Q * ‖Λ‖ := by
      change walkUnitHolder U y β (hmulL ζ₁ (signedDiff (T := S) b (aC S) U κ (v μ))) ≤ _
      have hvD : (vectorSignedDiff (T := S) b (aC S) U κ v) μ = signedDiff b (aC S) U κ (v μ) :=
        funext (vectorSignedDiff_apply b (aC S) U κ v μ)
      change walkUnitHolder U y β (hmulL ζ₁ ((vectorSignedDiff (T := S) b (aC S) U κ v) μ)) ≤ _ at hMain
      rw [hvD] at hMain
      refine hMain.trans ?_
      have hZ₁₀ : 0 ≤ ‖ζ₁‖ + walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ₁ :=
        add_nonneg (norm_nonneg _) holderNorm_nonneg
      calc
        _ ≤ 6 * (Bβ * (E * Q)) * (a * (((1 + Ch) * Z) * ‖Λ‖)) := by
          have hSize := mul_nonneg ha (mul_nonneg hZ₁₀ (norm_nonneg Λ))
          gcongr
        _ = _ := by ring
    have hv (z : Fine) (hz : z ∉ S.ef ⁻¹' ΩD) : v μ z = 0 :=
      GsD_out hG T U 1 D (aC_ne T) J μ (fun hz' => hz hz'.1)
    have hφD (d : Bool) (ν : Fin 4) (z : Fine) (hz : v μ z ≠ 0) :
        ‖walkCubeCutoffDifference d ν φ z‖ ≤ m₂ :=
      hSecond d b ν κ z (not_not.mp (fun hz' => hz (hv z hz')))
    let F' := (S.L * a)^2 * P
    let D' := a * (S.L * a) * P
    let t := 2 * Ch * (S.L : ℝ)^2 * a * P
    have ht : 0 ≤ t := by dsimp only [t]; positivity
    have hNearV (z : Fine) (hz : Blocks.dinf z y.1 ≤ 2 * S.L ^ S.toDomSeq.sc y.1) :=
      retained_vector_green_near_block hG hM hR hme heM hq hGeo hδ hB₀ y p hy hp hNear
        r hr J (norm_nonneg Λ) hJ hJV hUW hOp hPhys z (hz.trans (by omega)) μ
    have hVal (z : Fine) (hz : Blocks.dinf z y.1 ≤ 2 * S.L ^ S.toDomSeq.sc y.1) : ‖v μ z‖ ≤ F' :=
      (hNearV z hz).1.trans_eq (by dsimp only [F', P, Q, E]; ring)
    have hDeriv (d : Bool) (ν : Fin 4) (z : Fine) (hz : Blocks.dinf z y.1 ≤ 2 * S.L ^ S.toDomSeq.sc y.1) :
        a * ‖signedDiff (T := S) d (aC S) U ν (v μ) z‖ ≤ D' := by
      have H := (hNearV z hz).2 d ν
      change ‖vectorSignedDiff (T := S) d (aC S) U ν v μ z‖ ≤ _ at H
      rw [vectorSignedDiff_apply] at H
      exact (mul_le_mul_of_nonneg_left H ha).trans_eq (by dsimp only [D', P, Q, E]; ring)
    let X := Ch * (S.L : ℝ)^2 * a * P
    have h₀' : m * F' ≤ X := by
      calc
        _ = (m * a) * ((S.L : ℝ)^2 * a * P) := by dsimp only [F']; ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right hRoom (by positivity)).trans_eq (by dsimp only [X]; ring)
    have hL' : (S.L : ℝ) ≤ (S.L : ℝ)^2 := le_self_pow₀ hL (by omega)
    have h₁' : m * D' ≤ X := by
      calc
        _ = (m * a) * (S.L * a * P) := by dsimp only [D']; ring
        _ ≤ Ch * (S.L * a * P) := mul_le_mul_of_nonneg_right hRoom (by positivity)
        _ = (Ch * S.L) * (a * P) := by ring
        _ ≤ (Ch * (S.L : ℝ)^2) * (a * P) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL' hCh₀) (mul_nonneg ha hP)
        _ = X := by dsimp only [X]; ring
    have h₂' : a * m₂ * F' ≤ X := by
      calc
        _ = (m₂ * a^2) * ((S.L : ℝ)^2 * a * P) := by dsimp only [F']; ring
        _ ≤ X := (mul_le_mul_of_nonneg_right hRoom₂ (by positivity)).trans_eq (by dsimp only [X]; ring)
    have h₂ : walkUnitHolder U y β f₂ ≤ 8 * Ch * (S.L : ℝ)^2 * E * B₀ * a * Z * Q * ‖Λ‖ := by
      have hX : 0 ≤ X := by dsimp only [X]; positivity
      have htX : 2 * X = t := by dsimp only [t, X]; ring
      have hSmall₀ : m * F' ≤ t := h₀'.trans ((show X ≤ 2 * X by linarith).trans_eq htX)
      have hSmall₁ : m * D' + a * m₂ * F' ≤ t :=
        (add_le_add h₁' h₂').trans_eq (by dsimp only [X, t]; ring)
      have H := retained_walk_unit_holder_product_error hDiff hLeib y hy hβ hβ₁ ζ φ (v μ) hm hm₂ ht
        hζ hv hφ hφD hVal (fun _ => hDeriv) hSmall₀ hSmall₁
      exact H.trans_eq (by dsimp only [t, P, Z]; ring)
    have hSplit : Out i μ = f₁ + f₂ := by
      have H := retained_vector_signed_output_product hLeib ζ h v b κ
      have hs (z : Fine) : walkCubeShift (S := S) b κ z = z + step := by
        cases b <;> simp [step, walkCubeShift, sub_eq_add_neg]
      rw [show (fun z => ζ z * h (walkCubeShift b κ z)) = ζ₁ from
        funext (fun z => congrArg (fun x => ζ z * h x) (hs z))] at H
      have H' := congrFun H μ
      change Out i μ = (HL ζ₁ (vectorSignedDiff (T := S) b (aC S) U κ v)) μ +
        (HL (fun z => ζ z * φ z) v) μ at H'
      have hProd₂ : HL (fun z => ζ z * φ z) v = HL ζ (HL φ v) := (VecUnits.HL_mul ζ φ v).symm
      rw [hProd₂] at H'
      have hvD : (vectorSignedDiff (T := S) b (aC S) U κ v) μ = signedDiff b (aC S) U κ (v μ) :=
        funext (vectorSignedDiff_apply b (aC S) U κ v μ)
      change Out i μ = hmulL ζ₁ ((vectorSignedDiff (T := S) b (aC S) U κ v) μ) + f₂ at H'
      rwa [hvD] at H'
    rw [hSplit]
    refine (walkUnitHolder_add_le U y β f₁ f₂).trans ((add_le_add h₁ h₂).trans ?_)
    have hC₁ : 6 * (1 + Ch) * E ≤ B := by
      have H : 12 * Ch ≤ 12 * Ch * (S.L : ℝ)^2 :=
        le_mul_of_one_le_right (by positivity) hL₂
      exact mul_le_mul_of_nonneg_right (le_trans (by linarith only [hCh]) H) (zero_le_one.trans hE)
    have hC₂ : 8 * Ch * (S.L : ℝ)^2 * E ≤ B := by
      dsimp only [B]
      gcongr
      norm_num
    calc
      _ ≤ B * Bβ * a * Z * Q * ‖Λ‖ + B * B₀ * a * Z * Q * ‖Λ‖ := by gcongr
      _ = C := by dsimp only [C]; ring
  have hHolder (i : ι) (μ : Fin 4) :
      holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) => Out i μ) ≤ C :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (hOut i μ)
  have hVal (i : ι) (μ : Fin 4) (z : Fine) : ‖Out i μ z‖ ≤ C :=
    (norm_le_pi_norm _ z).trans ((le_add_of_nonneg_left holderNorm_nonneg).trans (hOut i μ))
  refine (retained_vector_unitHolder_family U β y Out hC hC hHolder hVal).trans ?_
  change C + C ≤ (24 * Ch * (S.L : ℝ)^2 * E) * (B₀ + Bβ) * a * Z * Q * ‖Λ‖
  exact le_of_eq (by dsimp only [C, B]; ring)

set_option maxHeartbeats 1600000 in
/-- The first output difference of the localized vector factor in the
family block Hölder norm, with the common manuscript coefficient. -/
theorem retained_vector_factor_DF_holder {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {q : (toScales S hM hR).Idx} (hq : (toDomains S hM hR).InD q)
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (hGeo : RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD)
    {U V W : Config N (SequenceAverages.N0 S)} {c_sf δ Ch β β₀ ε B₀ Bβ B'₀ B'β : ℝ}
    (hδ : 0 ≤ δ) (hCh : 1 ≤ Ch) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hβ₀ : β ≤ β₀)
    (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) :
    let T := cubeT hM hR hq hme heM
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
    let D := T.ef ⁻¹' Ω
    let c := cubeC hM hR (q := q)
    let K : Module.End ℂ Forms := GsD T hG (fun _ => True) logM U 1 D (aC_ne T)
    (∀ ν z, z ∈ nearD T D → U ν z = W ν z) →
    CubeSmallFieldOperatorAgreement (S := T) hG D U W →
    VectorPhysicalPropagatorClaims (S := T) hG Ω V W δ β₀ ε B₀ Bβ B'₀ B'β →
    RetainedWalkCubeTransport U V q.1 c c_sf →
    RetainedWalkCubeLeibniz U q.1 c →
    RetainedWalkCubeFirstDifferences U ΩD q.1 c →
    ∀ h : Fine → ℝ, (∀ z, |h z| ≤ 1) →
    (∀ b κ z, ‖walkCubeCutoffDifference b κ h z‖ ≤ Ch / sM S q.1) →
    (∀ b d κ ν z, S.ef z ∈ ΩD →
      ‖walkCubeCutoffDifference b κ (walkUnitRealCutoffDifference d ν h) z‖ ≤ Ch / (sM S q.1)^2) →
    ∀ y p : Bp S, y.1 ∈ tcube S q.1 c 0 → p.1 ∈ tcube S q.1 c 0 →
      RetainedWalkCubeNeighbourhood q.1 c δ Ch y p → RetainedWalkCubeProducts U V q.1 h Ch y p →
      ∀ ζ : Fine → ℝ, (∀ z ∉ walkCubeEnlargedBlock y, ζ z = 0) →
      ∀ (ι : Type) [Fintype ι] (Λ : ι → Forms),
      (∀ i, VecUnits.SuppIn (↑block[p] : Set Fine) (Λ i)) → ∀ (b : Bool) (κ : Fin 4),
      let F : Module.End ℂ Forms := HL (N := N) h * K * HL h
      retainedVectorUnitHolder U β y (fun i => HL ζ (vectorSignedDiff b (aC S) U κ (F (Λ i)))) ≤
        retainedVectorUnitConstant S.L N Ch δ * (B₀ + Bβ) * (a0 S * aB S y) *
          (walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ + ‖ζ‖) * Real.exp (-(δ * dB S y p)) * ‖Λ‖ := by
  intro T Ω D c K hUW hOp hPhys hTransport hLeib hDiff h hh hFirst hSecond y p hy hp hNear hProd ζ hζ ι _ Λ hΛ b κ F
  let J : ι → Forms := fun i => HL h (Λ i)
  have hJ (i : ι) : VecUnits.SuppIn (↑block[p] : Set Fine) (J i) := VecUnits.HL_supp h (hΛ i)
  have hJn : ‖J‖ ≤ ‖Λ‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg Λ)).2
    intro i
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg Λ)).2
    intro μ
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg Λ)).2
    intro z
    change ‖(h z : ℂ) • Λ i μ z‖ ≤ ‖Λ‖
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hBound := (norm_le_pi_norm (Λ i μ) z).trans ((norm_le_pi_norm (Λ i) μ).trans (norm_le_pi_norm Λ i))
    exact (mul_le_mul (hh z) hBound (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have H := retained_vector_factor_DF_holder_near_source hG hM hR hme heM hq hGeo hδ hCh hβ hβ₁ hβ₀ hB₀ hBβ
    hUW hOp hPhys hTransport hLeib hDiff h hFirst hSecond y p hy hp hNear hProd p (retained_walk_unit_near_self p)
    ζ hζ ι J hJ b κ
  have hCn := outputHolder_constant (S := S) (N := N) (NeZero.pos N) hδ hCh
  have hCn₀ : 0 ≤ retainedVectorUnitConstant S.L N Ch δ :=
    (by positivity : 0 ≤ 24 * Ch * (S.L : ℝ)^2 * Real.exp (34 * S.L * δ)).trans hCn
  have hZ : 0 ≤ walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ + ‖ζ‖ :=
    add_nonneg holderNorm_nonneg (norm_nonneg _)
  have ha : 0 ≤ a0 S * aB S y := mul_nonneg (a0_pos S).le (aB_pos S y).le
  exact H.trans (by gcongr)

end

end CoreLean.WalkLocal
