module

public import CoreLean.RetainedLandauSteps
public import CoreLean.WilsonLoop.Core.BackgroundFieldNorm
public import CoreLean.WilsonLoop.Core.CurrentLocality
public import CoreLean.WilsonLoop.Core.HolderCurvatureGreen
public import CoreLean.WilsonLoop.Core.SummationNumbers

/-!
# The Landau gauge with a source in divergence form

## Main definitions and statements

* `holderLandauSource` is the lower order term `p` in `deltaA_eq_Ds2_curv_add`.
* `landauValueNorm_holderLandauSource_le` separates the term linear in the gradient of `A`.
* `landauFieldNorm_le_of_divergence_source` absorbs this term on a Dirichlet domain.
* `exists_holderLandauAprioriAt` gives the two first-order bounds of `HolderLandauAprioriAt`
  uniformly in the sequence of domains and hence on all its truncations.

## Implementation notes

In (i') of `S-lem:holder-landau` we use `K = F(W)` and keep `-J(U₀)` in `p`. Regularity
bounds this current, so no Hölder estimate on the background is needed. The compressed
inverse recovers only the projection of `A`. We estimate the exterior field and its source
by the relative averages as in the retained proof of `C-prop:landau-steps`(i).

## References

* Supplement, `S-lem:holder-landau`, proof of (i'), `S-eq:holder-curvature`.
* Core, `C-prop:landau-steps`(i), `C-eq:current-expansion`, `C-lem:divergence-sources`(ii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete WalkLocal
  WalkBridge SFBounds BlockFormDirichlet CompressedInverse RetainedGauge SmallFieldBlocks

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logUnit" => (fun W : Matˣ ↦ LogM (W : Mat))
local notation "moved[" U "," A "]" => AverageHolo.moveC U (aC S • A)

/-- The value source of (i') in `S-lem:holder-landau`, with the background current
left in the source when the divergence is taken on the whole curvature of `W`. -/
def holderLandauSource (hG : G.LieInput) (U : Cfg) (A : Forms) : Forms :=
  current (aC S) hG moved[U,A] - Ds2 (aC S) U (curv (aC S) hG moved[U,A]) -
    current (aC S) hG U - currentRemainder (aC S) hG U A + hessOp' (aC S) hG U A +
    constraintOp S (fun _ ↦ True) logUnit U 1 A

/-- The source identity of `S-lem:holder-landau` (i') with `K = F(W)`, by
`C-eq:current-expansion` and the vanishing of the gauge-fixing term. -/
theorem deltaA_eq_Ds2_curv_add (hG : G.LieInput) {ΩD : Set (Tor (ellT S.L S.mT))}
    {U : Cfg} {A : Forms} (hGauge : InLandauGauge S hG ΩD U A) :
    DeltaAD S hG (fun _ ↦ True) logUnit U 1 (S.ef ⁻¹' ΩD) (aC_ne S) A =
      Ds2 (aC S) U (curv (aC S) hG moved[U,A]) + holderLandauSource hG U A := by
  unfold InLandauGauge at hGauge
  simp only [DeltaAD, LinearMap.add_apply, LinearMap.comp_apply, Ds1L_apply, hGauge,
    map_zero, add_zero, Complex.ofReal_one]
  change Ds2 (aC S) U (D1 (aC S) U A) + hessOp' (aC S) hG U A +
    constraintOp S (fun _ ↦ True) logUnit U 1 A = _
  rw [holderLandauSource, ← expMul_eq_moveC, current_expMul]
  abel

omit [NeZero N] in
/-- The change of divergence on the curvature in `S-lem:holder-landau` (i'), in units
of the previous layer. Only the supremum part of `S-eq:holder-curvature` is used. -/
theorem norm_Ds2_sub_Ds2_curv_le (hG : G.LieInput) {U : Cfg} (hU : LatticeKappa.IsGField G U)
    {A : Forms} {α₀ α₂ : ℝ} (hα₀ : 0 ≤ α₀) (hα₂ : 0 ≤ α₂) (hSmall : α₂ ≤ 1 / 32)
    {j : ℕ} (hj : j ≤ S.k) {μ : Fin 4} {x : Fine}
    (hint : RetainedSmallField.IsInteriorBond S (S.ef ⁻¹' S.Ω j) μ x)
    (hVal : ∀ κ y, S.ef y ∈ S.Ω j → ‖A κ y‖ ≤ α₂ / sp S.L S.k j)
    (hF : ∀ κ ν y, vectorBlockSpacing S y ^ 2 * ‖curv (aC S) hG moved[U,A] κ ν y‖ ≤ α₀) :
    ‖Ds2 (aC S) moved[U,A] (curv (aC S) hG moved[U,A]) μ x -
      Ds2 (aC S) U (curv (aC S) hG moved[U,A]) μ x‖ ≤
        24 * α₀ * α₂ / sp S.L S.k j ^ 3 := by
  let s := sp S.L S.k j
  have hs : 0 < s := Lattices.sp_pos S.Lpos _
  have ha := a0_pos S
  have hn : ‖aC S‖ = a0 S := by
    rw [aC, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have has : a0 S ≤ s := by
    simpa only [s, a0, sp, pow_zero, one_mul] using S.sp_mono (Nat.zero_le j)
  have hε : a0 S * (α₂ / s) ≤ 1 / 32 := by
    rw [← mul_div_assoc, mul_comm]
    exact ((div_le_iff₀ hs).2 (mul_le_mul_of_nonneg_left has hα₂)).trans hSmall
  have hK (ν : Fin 4) (hν : ν ≠ μ) :
      ‖curv (aC S) hG moved[U,A] ν μ (x - unit _ ν)‖ ≤ α₀ / s ^ 2 := by
    rw [le_div_iff₀ (pow_pos hs 2), mul_comm]
    have hle : s ≤ vectorBlockSpacing S (x - unit _ ν) :=
      regional_spacing_le hj (hint.2 ν hν).2.1
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hle 2)
      (norm_nonneg _)).trans (hF _ _ _)
  -- Specialise the interior estimate to zero scalar and value sources.
  have h := WalkFamilies.norm_p''_le G (S := S) (Z := S.Ω j) hU (aC S • A) hε
    (fun κ y hy _ ↦ by
      rw [Pi.smul_apply, Pi.smul_apply, norm_smul, hn]
      exact mul_le_mul_of_nonneg_left (hVal κ y hy) ha.le)
    (curv (aC S) hG moved[U,A]) 0 0 hint (by positivity : 0 ≤ α₀ / s ^ 2) hK
    (by simp : ‖(0 : Form0 N (SequenceAverages.N0 S)) (x + unit _ μ)‖ ≤ 0) (aC S)
  simp only [D0, Dfw, Pi.zero_apply, Ad, mul_zero, zero_mul, sub_zero, smul_zero,
    zero_add, add_zero, norm_zero, hn] at h
  rw [norm_sub_rev]
  refine h.trans_eq ?_
  change _ = 24 * α₀ * α₂ / s ^ 3
  field_simp
  ring

/-- The cutoff of `C-lem:current-expansion` allows `C-eq:adjoint-lipschitz`. -/
private theorem current_cutoff_le : 1 / (48 * √N) ≤ (1 : ℝ) / 32 := by
  have hN : (1 : ℝ) ≤ √N := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.pos N)
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hN])

/-- On a current stencil in `Ω j`, the terms of `p` other than the constraint have the
same bound as the two currents and the lower Hessian in `C-prop:landau-steps`(i). -/
private theorem norm_holderLandauSource_le (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) {U : Cfg} {A : Forms}
    (hA : ∀ μ x, A μ x ∈ G.lieC) {α₀ α₂ d : ℝ} (hα₀ : 0 ≤ α₀) (hα₂ : 0 ≤ α₂) (hd : 0 ≤ d)
    (hSmall₀ : α₀ ≤ 1 / (48 * √N)) (hSmall₂ : α₂ ≤ 1 / (48 * √N))
    (hU : RegularField S hG U α₀)
    (hF : ∀ κ ν y, vectorBlockSpacing S y ^ 2 * ‖curv (aC S) hG moved[U,A] κ ν y‖ ≤ α₀)
    {j : ℕ} (hj : j ≤ S.k) {μ : Fin 4} {x : Fine}
    (hlocal : ∀ ν, ∀ y ∈ ({x, x - unit _ ν} : Finset Fine),
      LatticePaths.PlaqIn (S.ef ⁻¹' S.Ω j) ν μ y)
    (hVal : ∀ κ y, S.ef y ∈ S.Ω j → ‖A κ y‖ ≤ α₂ / sp S.L S.k j)
    (hDiff : ∀ κ ν y, S.ef y ∈ S.Ω j →
      ‖Dfw (aC S) U κ (A ν) y‖ ≤ d / sp S.L S.k j ^ 2) :
    ‖holderLandauSource hG U A μ x‖ ≤
      (2 * α₀ + 512 * N * (3 * α₂ * d + 3 * α₂ * α₀ + α₂ ^ 3) +
        252 * ((N : ℝ) * √N) * α₀ * α₂) / sp S.L S.k j ^ 3 +
      ‖constraintOp S (fun _ ↦ True) logUnit U 1 A μ x‖ := by
  have hs := Lattices.sp_pos (k := S.k) S.Lpos j
  have ha : a0 S ≤ sp S.L S.k j := by
    simpa only [sp, pow_zero, one_mul] using S.sp_mono (Nat.zero_le j)
  have h32 := hSmall₂.trans current_cutoff_le
  have hx := hlocal μ x (Finset.mem_insert_self _ _)
  have hint : RetainedSmallField.IsInteriorBond S (S.ef ⁻¹' S.Ω j) μ x :=
    ⟨⟨hx.1, hx.2.1⟩, fun ν _ ↦
      ⟨(hlocal ν x (Finset.mem_insert_self _ _)).swap,
        (hlocal ν _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).swap⟩⟩
  have hDiv := (norm_Ds2_sub_Ds2_curv_le hG hU.1 hα₀ hα₂ h32 hj hint hVal hF).trans
    (div_le_div_of_nonneg_right (show 24 * α₀ * α₂ ≤ α₀ by
      linarith only [mul_le_mul_of_nonneg_left h32 hα₀, hα₀]) (pow_pos hs 3).le)
  have hJ := (hU.2 j hj).2 μ x hx.1 hx.2.1
  have hR := current_remainder_on_stencil hG hGc hconn U A (S.ef ⁻¹' S.Ω j) x μ hA ha
    hα₀ hα₂ hd hSmall₀ hSmall₂ hU.1 hlocal (hU.2 j hj).1 hVal hDiff
  have hH := (gauge_curvature_terms_on_stencil hG U A (S.ef ⁻¹' S.Ω j) x μ ha
    hα₀ hSmall₀ hU.1 hlocal (hU.2 j hj).1 hVal).1
  simp only [holderLandauSource, Pi.add_apply, Pi.sub_apply, currentRemainder, expMul_eq_moveC]
  refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hDiv hJ)) hR))
    hH).trans_eq ?_)
  ring

/-- The order `-3` estimate for `p` in `S-lem:holder-landau` (i'). The change of divergence
costs at most one current bound, so `C-eq:landau-source` applies with the same coefficients. -/
theorem landauValueNorm_holderLandauSource_le (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    {U : Cfg} {A : Forms} (hA : ∀ μ x, A μ x ∈ G.lieC)
    {α₀ α₁ α₂ C_Q C_R : ℝ} (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hSmall₀ : α₀ ≤ 1 / (48 * √N)) (hSmall₂ : α₂ ≤ 1 / (48 * √N)) (hC_R : 0 ≤ C_R)
    (hU : RegularField S hG U α₀)
    (hF : ∀ κ ν y, vectorBlockSpacing S y ^ 2 * ‖curv (aC S) hG moved[U,A] κ ν y‖ ≤ α₀)
    (hVal : ∀ j ≤ S.k, ∀ μ x, S.ef x ∈ S.Ω j → sp S.L S.k j * ‖A μ x‖ ≤ α₂)
    (hLocal : RetainedAverageLocalBounds S U C_Q)
    (hAvg : ∀ c : LBond S, c.ac * ‖relativeAverage S U A c‖ ≤ 480 * S.L * α₁)
    (hRem : ∀ c : LBond S, ‖RemainderLink.Cseq S (fun _ ↦ True) logUnit U c A‖ ≤ C_R * α₂ ^ 2)
    (hQuad : (aprioriSourceCoefficients S N C_Q C_R).2 * (α₀ + α₂) * α₂ ≤ α₀ + α₁) :
    landauValueNorm (fun _ ↦ 1) (-3) (holderLandauSource hG U A) ≤
      (S.L : ℝ) ^ 3 * (aprioriSourceCoefficients S N C_Q C_R).1 * (α₀ + α₁) +
        ((S.L : ℝ) ^ 3 * (512 * N) * (3 * α₂)) *
          landauValueNorm (S := S) (fun _ ↦ 1) (-2)
            (fun i : Fin 4 × Fin 4 ↦ Dfw (aC S) U i.1 (A i.2)) := by
  let d := landauValueNorm (S := S) (fun _ ↦ 1) (-2) (fun i : Fin 4 × Fin 4 ↦
    Dfw (aC S) U i.1 (A i.2))
  have hd : 0 ≤ d := landauValueNorm_nonneg _ (fun _ ↦ zero_le_one) _ _
  have h₁ : α₂ ≤ 1 := (hSmall₂.trans current_cutoff_le).trans (by norm_num)
  have hQ := constraintOp_order_three U A hLocal (by exact_mod_cast hRM)
    (by positivity : 0 ≤ 480 * S.L * α₁ + C_R * α₂ ^ 2) fun c ↦
      (linear_average_le_of_relative U A c).trans (add_le_add (hAvg c) (hRem c))
  refine le_trans ?_ (apriori_source_balance (d := d) hα₀ hα₁ hα₂ h₁ hLocal.nonneg hC_R hQuad)
  apply landauValueNorm_le
  intro μ x
  simp only [landauSiteWeight, one_mul, neg_neg, Real.rpow_ofNat]
  let j := S.toDomSeq.sc x
  let s := sp S.L S.k (j - 1)
  have hs : 0 < s := Lattices.sp_pos S.Lpos _
  have hj : j ≤ S.k := S.toDomSeq.sc_le x
  have hj' := (Nat.sub_le j 1).trans hj
  have hScale : vectorBlockSpacing S x ≤ S.L * s := by
    have h := S.sp_mono (show j ≤ j - 1 + 1 by omega)
    rw [SeqDom.sp_succ] at h
    simpa only [s, vectorBlockSpacing, j, sp, mul_comm] using h
  have hP := norm_holderLandauSource_le hG hGc hconn hA hα₀ hα₂ hd hSmall₀ hSmall₂ hU hF
    hj' (μ := μ) (x := x) (fun ν _ hy ↦
      current_stencil_in_previous_domain hRM hj (S.ef_mem_sc x) μ ν hy)
    (fun κ y hy ↦ (le_div_iff₀ hs).2 (by rw [mul_comm]; exact hVal _ hj' κ y hy))
    (fun κ ν y hy ↦ by
      rw [le_div_iff₀ (pow_pos hs 2), mul_comm]
      refine (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hs.le (regional_spacing_le hj' hy) 2) (norm_nonneg _)).trans ?_
      exact vectorBlockSpacing_pow_mul_norm_le_landauValueNorm (S := S) 2
        (fun i : Fin 4 × Fin 4 ↦ Dfw (aC S) U i.1 (A i.2)) (κ, ν) y)
  let K := 2 * α₀ + 512 * N * (3 * α₂ * d + 3 * α₂ * α₀ + α₂ ^ 3) +
    252 * ((N : ℝ) * √N) * α₀ * α₂
  have ha := vectorBlockSpacing_pos S x
  refine (mul_le_mul_of_nonneg_left hP (pow_pos ha 3).le).trans ?_
  rw [mul_add]
  have hK : vectorBlockSpacing S x ^ 3 * (K / s ^ 3) ≤ S.L ^ 3 * K := by
    have : 0 ≤ K := by unfold K; positivity
    calc _ ≤ (S.L * s) ^ 3 * (K / s ^ 3) := by gcongr
      _ = _ := by field_simp
  refine (add_le_add hK (hQ μ x)).trans_eq ?_
  unfold K
  ring

/-- Absorption in `S-lem:holder-landau` (i') for a source `D*K + p`. The exterior field
and its source have bounds `F` and `E`, and the response to the divergence has bound `H`. -/
theorem landauFieldNorm_le_of_divergence_source (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U : Cfg} {r B M t H E F : ℝ}
    (hGreen : RetainedGlobalGreenClaims hG ΩD U r B)
    (hInv : RetainedPropagatorInvertible hG ΩD U)
    (hr : 0 ≤ r) (hB : 0 ≤ B) (hsmall : B * t ≤ 1 / 4)
    {A p : Forms} {K : Form2 N (SequenceAverages.N0 S)}
    (heq : DeltaAD S hG (fun _ ↦ True) logUnit U 1 (S.ef ⁻¹' ΩD) (aC_ne S) A =
      Ds2 (aC S) U K + p)
    (hDiv : landauFieldNorm U (fun _ ↦ 1)
      (GsD S hG (fun _ ↦ True) logUnit U 1 (S.ef ⁻¹' ΩD) (aC_ne S) (Ds2 (aC S) U K)) ≤ H)
    (hp : landauValueNorm (fun _ ↦ 1) (-3) p ≤ M + t * landauFieldNorm U (fun _ ↦ 1) A)
    (hExt : landauFieldNorm U (fun _ ↦ 1) (A - piF1 hG (S.ef ⁻¹' ΩD) A) ≤ F)
    (hSrc : landauValueNorm (fun _ ↦ 1) (-3)
      (DeltaAD S hG (fun _ ↦ True) logUnit U 1 (S.ef ⁻¹' ΩD) (aC_ne S)
        (A - piF1 hG (S.ef ⁻¹' ΩD) A)) ≤ E) :
    landauFieldNorm U (fun _ ↦ 1) A ≤ 2 * (H + B * (M + E) + F) := by
  let Δ := DeltaAD S hG (fun _ ↦ True) logUnit U 1 (S.ef ⁻¹' ΩD) (aC_ne S)
  let J := GsD S hG (fun _ ↦ True) logUnit U 1 (S.ef ⁻¹' ΩD) (aC_ne S)
  let Z := A - piF1 hG (S.ef ⁻¹' ΩD) A
  let w : Bp S → ℝ := fun _ ↦ 1
  have hLeft := cinv_T_P (T := Δ) (piF1_idem hG (S.ef ⁻¹' ΩD)) hInv.2.2 A
  have hSplit : A = J (Ds2 (aC S) U K) + J p - J (Δ Z) + Z := by
    rw [← map_add, ← heq]
    change A = J (Δ A) - J (Δ (A - piF1 hG (S.ef ⁻¹' ΩD) A)) + Z
    rw [map_sub, map_sub, sub_sub_cancel]
    change J (Δ _) = _ at hLeft
    rw [hLeft]
    unfold Z
    abel
  have hJ := retained_pair_green_field_norm hG hGreen w
    (retainedLinearisingWeight_one _ (by positivity))
  have hBound : landauFieldNorm U w A ≤
      H + B * (M + t * landauFieldNorm U w A) + B * E + F := by
    conv_lhs => rw [hSplit]
    refine (landauFieldNorm_add_le U w (fun _ ↦ zero_le_one) _ _).trans
      (add_le_add ?_ hExt)
    refine (landauFieldNorm_sub_le U w (fun _ ↦ zero_le_one) _ _).trans
      (add_le_add ?_ ((hJ _).trans (mul_le_mul_of_nonneg_left hSrc hB)))
    exact (landauFieldNorm_add_le U w (fun _ ↦ zero_le_one) _ _).trans
      (add_le_add hDiv ((hJ _).trans (mul_le_mul_of_nonneg_left hp hB)))
  have hn := landauFieldNorm_nonneg U w (fun _ ↦ zero_le_one) A
  change landauFieldNorm U w A ≤ _
  linarith only [hn, hBound, mul_le_mul_of_nonneg_right hsmall hn]

/-- The ambient first-order bound in (i') of `S-lem:holder-landau`, given the Green
estimates at the background. The cutoff includes `32 L α₂ ≤ 1` for the transport comparison. -/
theorem landauFieldNorm_le_of_holderCurvature (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (hRM' : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {ΩD : Set (Tor (ellT S.L S.mT))} (hWide : S.IsWide ΩD)
    {U : Cfg} {A : Forms} (hA : ∀ μ x, A μ x ∈ G.lieC)
    {α₀ α₁ α₂ C_Q C_R c₂ β r B D : ℝ} (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hSmall₀ : α₀ ≤ min 1 (1 / (48 * √N))) (hSmall₂ : α₂ ≤ aprioriCutoff S.L N B c₂)
    (hT : 32 * S.L * α₂ ≤ 1) (hC_R : 0 ≤ C_R) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hr : 0 ≤ r) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hU : RegularField S hG U α₀) (hF : HolderCurvature S hG moved[U,A] β α₀)
    (hGauge : InLandauGauge S hG ΩD U A)
    (hVal : ∀ j ≤ S.k, ∀ μ x, S.ef x ∈ S.Ω j → sp S.L S.k j * ‖A μ x‖ ≤ α₂)
    (hLocal : RetainedAverageLocalBounds S U C_Q)
    (hAvg : ∀ c : LBond S, c.ac * ‖relativeAverage S U A c‖ ≤ 480 * S.L * α₁)
    (hRem : α₂ ≤ c₂ → ∀ c : LBond S,
      ‖RemainderLink.Cseq S (fun _ ↦ True) logUnit U c A‖ ≤ C_R * α₂ ^ 2)
    (hQuad : (aprioriSourceCoefficients S N C_Q C_R).2 * (α₀ + α₂) * α₂ ≤ α₀ + α₁)
    (hInv : RetainedPropagatorInvertible hG ΩD U)
    (hGreen : RetainedGlobalGreenClaims hG ΩD U r B)
    (hDiv : ∀ K : Form2 N (SequenceAverages.N0 S), landauFieldNorm U (fun _ ↦ 1)
      (GsD S hG (fun _ ↦ True) logUnit U 1 (S.ef ⁻¹' ΩD) (aC_ne S) (Ds2 (aC S) U K)) ≤
        D * landauLocalHolderNorm U (fun _ ↦ 1) β (-2) (fun i : Fin 4 × Fin 4 ↦ K i.1 i.2)) :
    landauFieldNorm U (fun _ ↦ 1) A ≤
      (6 * D * S.L ^ 3 + aprioriAmbientCoefficient S.L N B C_Q) * (α₀ + α₁) := by
  have hSmall := hSmall₀.trans (min_le_right _ _)
  obtain ⟨hChart, hCurrent, hAbs⟩ := (le_min_iff.mp hSmall₂).imp_right le_min_iff.mp
  have h₁ := (le_div_iff₀ (by positivity :
    0 < 4 * (B * (S.L : ℝ) ^ 3 * (512 * N) * 3) + 1)).1 hAbs
  have hAbsorb : B * ((S.L : ℝ) ^ 3 * (512 * N) * (3 * α₂)) ≤ 1 / 4 := by
    linarith only [h₁, hα₂]
  have hp := landauValueNorm_holderLandauSource_le hG hGc hconn hRM hA hα₀ hα₁ hα₂
    hSmall (hCurrent.trans (min_le_right _ _)) hC_R hU (fun κ ν ↦ hF.norm_le (κ, ν))
    hVal hLocal hAvg (hRem hChart) hQuad
  have hAx (μ : Fin 4) (x : Fine) : vectorBlockSpacing S x * ‖A μ x‖ ≤ α₂ := by
    simpa only [vectorBlockSpacing, sp, mul_comm] using
      hVal _ (S.toDomSeq.sc_le x) μ x (S.ef_mem_sc x)
  have hK := HolderCurvature.landauLocalHolderNorm_le hF hU.1 (by omega) hβ hβ₁ hAx hT
  have hDivergence := (hDiv (curv (aC S) hG moved[U,A])).trans
    (mul_le_mul_of_nonneg_left (hK.trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hα₁) (by positivity))) hD)
  have hExt := gauge_exterior_field_norm hG hWide U hU.1 A hA
    (by positivity : 0 ≤ 480 * S.L * (α₀ + α₁))
    (fun c ↦ (hAvg c).trans (by gcongr; exact le_add_of_nonneg_left hα₀))
  have hSrc := gauge_exterior_source_bound hG hWide (retainedFluctuation_wideDom_of_isWide hWide)
    hRM hRM' (AverageHolo.carrier_le_complexified G hGc hconn) U A hA hα₀
    (hSmall₀.trans (min_le_left _ _)) hSmall (by positivity) hr hU hLocal hGreen hExt
  refine (landauFieldNorm_le_of_divergence_source hG hGreen hInv hr hB hAbsorb
    (deltaA_eq_Ds2_curv_add hG hGauge) hDivergence
    (hp.trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (le_max_right _ _) (by positivity)) _)) hExt hSrc).trans_eq ?_
  dsimp only [aprioriSourceCoefficients, aprioriAmbientCoefficient]
  ring

/-- The a priori step (i') of `S-lem:holder-landau`. In `RetainedLandauAprioriAt`
replace regularity of the moved field by its plaquette and Hölder bounds, and retain
the two first-order conclusions of `S-eq:holder-landau`. -/
def HolderLandauAprioriAt (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
    (β α₀ cₐ Cₐ B₂ : ℝ) : Prop :=
  ∀ (A : Form1 N (SequenceAverages.N0 S)) (α₁ α₂ : ℝ),
    0 ≤ α₁ → 0 ≤ α₂ → α₁ ≤ cₐ → α₂ ≤ cₐ →
    (∀ μ x, A μ x ∈ G.lie) →
    (PlaquetteRegular S G (AverageHolo.moveC U (aC S • A)) α₀ ∧
      HolderCurvature S hG (AverageHolo.moveC U (aC S • A)) β α₀) →
    InLandauGauge S hG ΩD U A →
    (∀ j ≤ S.k, ∀ μ x, S.ef x ∈ S.Ω j → sp S.L S.k j * ‖A μ x‖ ≤ α₂) →
    (∀ c : LBond S, c.ac * ‖relativeAverage S U A c‖ ≤ 480 * S.L * α₁) →
    Cₐ * (α₀ + α₂) * α₂ ≤ α₀ + α₁ →
    ∀ j ≤ S.k, ∀ μ x, S.ef x ∈ S.Ω j →
      sp S.L S.k j * ‖A μ x‖ ≤ B₂ * (α₀ + α₁) ∧
      ∀ ν : Fin 4, sp S.L S.k j ^ 2 * ‖Dfw (aC S) U ν (A μ) x‖ ≤ B₂ * (α₀ + α₁)

/-- Uniform constants for (i') of `S-lem:holder-landau`. Only the final bound depends on
the exponent. The cutoff ensures `32 L α₂ ≤ 1` where the source uses `16 L α₂ ≤ 1`. -/
theorem exists_holderLandauAprioriAt (R : SeqDom) (G : GaugeGroup N)
    (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) :
    ∃ mW : ℕ, ∃ r cₐ Cₐ : ℝ, 2 ≤ mW ∧ 0 < r ∧ 0 < cₐ ∧ 0 ≤ Cₐ ∧
    ∀ β : ℝ, 0 < β → β < 1 → ∃ B₂ : ℝ, 0 ≤ B₂ ∧
    ∀ S : SeqDom, S.L = R.L → mW ≤ S.mM → 21 * S.L ≤ S.R →
      10 * S.L ^ S.mM < S.L ^ S.mT →
      S.toContSeq.r1 (1 / 2) (r / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      32 * Real.log S.L / r ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)), S.IsWide ΩD →
      (∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), GridDirichlet S hM hR ΩD) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
      RegularField S hG U α₀ → S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
      ((S.L : ℝ) ^ S.mM + 1) * α₀ ≤ cₐ →
      HolderLandauAprioriAt S hG ΩD U β α₀ cₐ Cₐ B₂ := by
  obtain ⟨mG, rG, aG, B, _, _, hmG, hrG, haG, hB, -, -, hGreen⟩ :=
    retained_landau_reference_steps R G hG hGc hconn
  obtain ⟨mD, rD, aD, hrD, haD, hDiv⟩ :=
    exists_landauFieldNorm_green_divergence_le R G hG hGc hconn
  obtain ⟨c₀, c₂, C_R, hc₀, hc₂, hC_R, hLayer⟩ :=
    gauge_apriori_layer_data G hGc hconn (hS R) (one_le_hS R R.three_le_L)
  let r := min rG rD
  have hr : 0 < r := lt_min hrG hrD
  let cₐ := min (min aG aD) (min c₀
    (min (aprioriCutoff R.L N B c₂) (1 / (32 * R.L))))
  have hL : (0 : ℝ) < R.L := by exact_mod_cast R.Lpos
  have hc : 0 < cₐ := lt_min (lt_min haG haD)
    (lt_min hc₀ (lt_min (aprioriCutoff_pos _ hB hc₂) (by positivity)))
  refine ⟨max mG mD, r, cₐ, (aprioriSourceCoefficients R N 2 C_R).2,
    hmG.trans (le_max_left _ _), hr, hc, ?_, fun β hβ hβ₁ ↦ ?_⟩
  · dsimp only [aprioriSourceCoefficients]
    positivity
  obtain ⟨D, hD, hDiv⟩ := hDiv β hβ hβ₁
  refine ⟨6 * D * R.L ^ 3 + aprioriAmbientCoefficient R.L N B 2, ?_, ?_⟩
  · unfold aprioriAmbientCoefficient exteriorSourceCoefficient
    positivity
  intro S hSL hmM hR hTor hSum hLog ΩD hWide hGrid U α₀ hα₀ hU hReg hSize
  obtain ⟨hmG', hmD'⟩ := max_le_iff.mp hmM
  have hm₂ := hmG.trans hmG'
  have hWide' := retainedFluctuation_wideDom_of_isWide hWide
  -- The two Green estimates may have different rates.
  have hSum' {δ : ℝ} (hδ : r ≤ δ) :
      S.toContSeq.r1 (1 / 2) (δ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
    (S.toContSeq.r1_anti_of_mul_le (by positivity) (by gcongr)).trans hSum
  have hLog' {δ : ℝ} (hδ : r ≤ δ) :
      32 * Real.log S.L / δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
    (div_le_div_of_nonneg_left (mul_nonneg (by norm_num)
      (Real.log_nonneg (by exact_mod_cast S.Lpos))) hr hδ).trans hLog
  have hM := (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hα₀).trans hSize
  simp only [cₐ, le_min_iff] at hM
  obtain ⟨⟨hMG, hMD⟩, hM₀, hCut, -⟩ := hM
  obtain ⟨hInv, hGlobal, -⟩ := hGreen S hSL hmG' hR hTor (hSum' (min_le_left _ _))
    (hLog' (min_le_left _ _)) ΩD hWide' hGrid U α₀ hα₀ hU.1 hReg hMG
  have hDivergence := hDiv S hSL hmD' hR hTor (hSum' (min_le_right _ _))
    (hLog' (min_le_right _ _)) ΩD hWide' hGrid U α₀ hα₀ hU.plaquetteRegular hReg hMD
    _ (retainedLinearisingWeight_one _ (by positivity))
  obtain ⟨hLocal, hRem⟩ := hLayer S (by rw [hS, hS, hSL]) hR (hn_of_mM S hm₂)
    ΩD hWide' U α₀ hα₀ hU.1 hReg hM₀
  have hRM : 4 * S.L ≤ S.R * S.L ^ S.mM :=
    (show 4 * S.L ≤ S.R by omega).trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
  have hRM' : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_le_mul (show 8 ≤ S.R by have := S.Lpos; omega)
      (Nat.pow_le_pow_right S.Lpos hm₂))
  have hSmall := (le_mul_of_one_le_left hα₀
    (one_le_pow₀ (by exact_mod_cast S.Lpos))).trans hCut
  intro A α₁ α₂ hα₁ hα₂ _ hSize₂ hA hMoved hGauge hVal hAvg hQuad j hj μ x hx
  simp only [cₐ, le_min_iff, ← hSL] at hSize₂
  obtain ⟨-, -, hCurrent, hTransport⟩ := hSize₂
  have hT := (le_div_iff₀ (by have := S.Lpos; positivity)).mp hTransport
  have h := landauFieldNorm_le_of_holderCurvature hG hGc hconn hRM hRM' hWide
    (fun i y ↦ GaugeGroup.lie_subset_lieC (hA i y)) hα₀ hα₁ hα₂
    (hSmall.trans ((min_le_right _ _).trans (min_le_left _ _))) hCurrent
    (by rwa [mul_comm]) hC_R hβ.le hβ₁.le hrG.le hB hD hU hMoved.2 hGauge hVal
    hLocal hAvg (fun hc₂ ↦ hRem A α₂ hα₂ hc₂ hVal) hQuad hInv hGlobal hDivergence
  obtain ⟨hv, hd⟩ := gauge_field_norm_pointwise U A h μ x
  have hs := regional_spacing_le hj hx
  rw [← hSL]
  exact ⟨(mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans hv, fun ν ↦
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Lattices.sp_pos S.Lpos _).le hs 2)
      (norm_nonneg _)).trans (hd ν)⟩

end CoreLean.WilsonLoop
