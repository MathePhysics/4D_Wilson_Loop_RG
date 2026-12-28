module

public import CoreLean.GV1
public import CoreLean.SBW20

@[expose] public section

/-! # `lem:g-walks`: the block bound of `ρ₁ = χ₁X_□(1 − χ₁)C_□χ` at a configuration with the frame data

BALABAN_CORE.tex, proof of `lem:projection-difference`(ii) and of `lem:g-walks`, "terms of one cube" (l. 9968): `ρ₁` has
the block bound `(…e^{-½δM/L³}, 0, ¼δ)`. In the identity of `R_G` (`gwTerms`) `X_□` is the block kernel of the local
sequence on the retained data (`blockSiteOp`, `blockDirichletLocalOp`) and `C_□` the local block inverse
(`blockDirichletLocalInv`). The block bound `(K_l, 4, (7/16)δ_sf,0)` of `X_□` in the local sequence is that of the proof
of `Ecomm_BB` (`Xl_BB`: the clipped kernel of `G'_□`, `block_site_kernel_bound`); `rho1X_BB` gives the bound of `ρ₁`
from `□` to `□̃¹`, with the rate `θ_C/4`, under the smallness `4log L/(L^e) ≤ θ_C/8` of the spacing of the local
sequence; `gwRho1_HB_of_BB` writes it as a block bound in `□̃⁴`.
* `xlConst`, `Xl_BB`, `gwRho1`, `gwRho1_apply`, `rho1Const`, `gwRho1_HB_of_BB`, `gwRho1_HB_frame`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SmallFieldBlocks
  SmallFieldDecay SFBounds SFBox CompressedInverse BlockCalc

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)

omit [NeZero N] in
/-- **The number of the block bound of `X_□`** in the local sequence: `4N c L²B_l²`, `c = c₁(1, θ_C/8)`,
`B_l = a₀²√N max(0, C_val)`. -/
def xlConst (S : SeqDom) (N : ℕ) : ℝ :=
  4 * Real.sqrt N ^ 2 * (S.toContSeq).c1 1 (dirichletBlockRate S N) * (S.L : ℝ) ^ 2 *
    (SequenceAverages.a0 S ^ 2 * Real.sqrt N * max 0 (scalarValueCoeff S N (dsf0 S))) ^ 2

omit [NeZero N] in
lemma xlConst_nonneg (S : SeqDom) (N : ℕ) : 0 ≤ xlConst S N := by
  unfold xlConst
  have : 0 ≤ (S.toContSeq).c1 1 (dirichletBlockRate S N) := by unfold Summation.ContSeq.c1; positivity
  positivity

open scoped Classical in
include hme heM in
/-- **The block bound `(K_l, 4, (7/16)δ_sf,0)` of `X_□` in the local sequence** at a configuration with the clipped
frame, the unit of the local operator, and the commutation of `π` (the first part of the proof of `Ecomm_BB`). -/
theorem Xl_BB (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR)
    (hq : (toDomainsDirichlet S hM hR hD).InD q) {α : ℝ}
    (hlRM : (S.toContSeq).r1 1 (dirichletBlockRate S N) ≤ ((S.L ^ e : ℕ) : ℝ))
    (hframe : Nonempty (ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q) U α (dsf0 S)))
    (hK : IsUnit (ckern (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U))))
    (hWT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y, ∀ Z : Mat,
        ‖Ad (Wf T U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf T U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hcommT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ f, piF0 hG Set.univ (DeltaS T.toDomSeq U (Wf T U) f) = DeltaS T.toDomSeq U (Wf T U) (piF0 hG Set.univ f)) :
    BB (aB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) (dB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
      (blockSiteOp hG (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (scalarCubeDir (S := S) hM hR hme heM hD q) U)
      (nrmD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) (nrmD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
      Finset.univ Finset.univ (xlConst S N) 4 (7 / 16 * dsf0 S) := by
  classical
  dsimp only at hWT hcommT
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let C : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
  let δ := dsf0 S
  let θ := thetaC S N
  let η := dirichletBlockRate S N
  let c := (S.toContSeq).c1 1 η
  let A := SequenceAverages.a0 S
  let Bl := A ^ 2 * Real.sqrt N * max 0 (scalarValueCoeff S N δ)
  let Kl := 4 * Real.sqrt N ^ 2 * c * (S.L : ℝ) ^ 2 * Bl ^ 2
  let K := Real.sqrt N * KcC S N
  have hθ : 0 < θ := thetaC_pos S N
  have hη : 0 < η := div_pos hθ (by norm_num)
  have hδ : 0 < δ := dsf0_pos S
  have hθδ : θ ≤ 1 / 64 * δ := by
    show thetaC S N ≤ 1 / 64 * dsf0 S
    unfold thetaC
    exact min_le_left _ _
  have hηθ : η = θ / 8 := rfl
  have hc : 0 ≤ c := by dsimp [c, Summation.ContSeq.c1]; positivity
  have hK0 : 0 ≤ K := mul_nonneg (Real.sqrt_nonneg _) (KcC_nonneg S N)
  have hBl : 0 ≤ Bl := by dsimp only [Bl]; positivity
  have hKl : 0 ≤ Kl := by dsimp only [Kl]; positivity
  have hTRM : (T.toContSeq).r1 1 η ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    have hm : T.R * T.L ^ T.mM = S.L ^ e := by
      change S.L ^ (e - m') * S.L ^ m' = S.L ^ e
      rw [← pow_add]
      congr 1
      omega
    rw [hm, r1_cubeT hM hR hqt hme heM]
    exact hlRM
  have hTε := CoreLean.WalkLocal.spacing_of_r1 T hη hTRM
  have hTc : (T.toContSeq).c1 1 η = c := c1_cubeT hM hR hqt hme heM _ _
  have hθ₃ : min (7 / 16 * δ / 2) θ = θ := min_eq_right (by linarith)
  have hsmallT : 4 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ θ / 4 := by
    linarith only [hTε, hηθ]
  have hFT := clipped_block_scalar_green_kernel hG T U C hframe.some hcommT hK
  have haT : SequenceAverages.a0 T = A := rfl
  have hvT : scalarValueCoeff T N (dsf0 S) = scalarValueCoeff S N (dsf0 S) :=
    CoreLean.WalkLocal.scalarValueCoeff_cubeT hM hR hqt hme heM N _
  have hXl' := block_site_kernel_bound hG T C U
    (Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C) hWT
    (B := Bl) (ρ := 7 / 8 * δ) (c := c) hBl (by positivity) hc
    (fun f y => by
      have h := hFT f y
      dsimp only at h
      simpa only [Bl, δ, haT, hvT] using h)
    (by linarith only [hTε, hθδ, hηθ, hδ])
    (fun y => (CoreLean.WalkLocal.block_sum_of_rate_le T hη (by linarith only [hθδ, hηθ, hδ]) hTRM y).trans_eq hTc)
  have hXl : BB (aB T) (dB T) (blockSiteOp hG T C U) (nrmD T) (nrmD T)
      Finset.univ Finset.univ Kl 4 (7 / 16 * δ) := by
    have hb : (2 * Real.sqrt N * (c * (T.L : ℝ) ^ 2 * (Bl * Bl) * 2)) * Real.sqrt N = Kl := by
      simp only [Kl, T, L_cubeT]
      ring
    rw [hb, show (1 - 1 / 2 : ℝ) * (7 / 8 * δ) = 7 / 16 * δ by ring] at hXl'
    exact hXl'
  have hKe : Kl = xlConst S N := by simp only [Kl, xlConst, c, Bl, A, η, δ]
  rw [← hKe]
  exact hXl

/-- **`ρ₁ = χ₁X_□(1 − χ₁)C_□χ`**, a map of data. -/
def gwRho1 (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR) : Op :=
  chiq hM hR q * blockDirichletLocalOp hM hR hme heM hD hG U q * hmulL (fun z => 1 - chiC hM hR (q := q) z) *
    blockDirichletLocalInv hM hR hme heM hD hG U q * hmulL (inC hM hR (q := q))

lemma gwRho1_apply (U : Config N (SequenceAverages.N0 S)) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (f : Fine → Mat) :
    gwRho1 hG hM hR hme heM hD U q f = hmul (chiC hM hR (q := q))
      (blockSiteOp hG (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q) U
        (hmul (fun z => 1 - chiC hM hR (q := q) z)
          (CqX hM hR (inD_of_inDdir S hM hR hD hq) hme heM (scalarCubeDir (S := S) hM hR hme heM hD q) hG U (hmul (inC hM hR (q := q)) f)))) := by
  have hL : blockDirichletLocalInv hM hR hme heM hD hG U q =
      blockSiteInverse hG (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q) U := by
    unfold blockDirichletLocalInv; exact dite_eq_left hq
  have hX : blockDirichletLocalOp hM hR hme heM hD hG U q =
      blockSiteOp hG (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q) U := by
    unfold blockDirichletLocalOp; exact dite_eq_left hq
  unfold gwRho1
  rw [Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, hL, hX]
  rfl

omit [NeZero N] in
/-- **The constant of the block bound of `ρ₁`**: `c L⁴ K_l √N K_C e^{-(θ_C/2)M/L³}`, `c = c₁(1, θ_C/8)`. -/
def rho1Const (S : SeqDom) (N : ℕ) : ℝ :=
  (S.toContSeq).c1 1 (dirichletBlockRate S N) * (S.L : ℝ) ^ 4 *
    (xlConst S N * (Real.sqrt N * KcC S N * Real.exp (-(thetaC S N / 2 * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3)))))

omit [NeZero N] in
lemma rho1Const_nonneg (S : SeqDom) (N : ℕ) : 0 ≤ rho1Const S N := by
  unfold rho1Const
  have h1 : 0 ≤ (S.toContSeq).c1 1 (dirichletBlockRate S N) := by unfold Summation.ContSeq.c1; positivity
  have h2 := xlConst_nonneg S N
  have h3 := KcC_nonneg S N
  positivity

open scoped Classical in
/-- **The block bound of `ρ₁` in `□̃⁴`** from its bound from `□` to `□̃¹`. -/
theorem gwRho1_HB_of_BB (U : Config N (SequenceAverages.N0 S)) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) {b θ : ℝ} (hb : 0 ≤ b)
    (hBB : BB (aB S) (dB S)
      (fun f => hmul (chiC hM hR (q := q)) (blockSiteOp hG (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q) U
        (hmul (fun z => 1 - chiC hM hR (q := q) z)
          (CqX hM hR (inD_of_inDdir S hM hR hD hq) hme heM (scalarCubeDir (S := S) hM hR hme heM hD q) hG U (hmul (inC hM hR (q := q)) f)))))
      (nrmD S) (nrmD S) (chF hM hR (q := q)) (inF hM hR (q := q)) b 0 θ) :
    HasBlockBound (pointDataKind (N := N) (S := S)) pointDataKind U (gwRho1 hG hM hR hme heM hD U q) (enl q 4)
      b 0 θ := by
  refine ⟨fun f => ?_, fun f y hy => ?_, fun f y hy => ?_⟩
  · -- `ρ₁` reads the data on `□ ⊆ □̃⁴`
    have h : hmulL (inC hM hR (q := q)) f =
        hmulL (inC hM hR (q := q)) ((pointDataKind (N := N) (S := S)).rest (enl q 4) f) := by
      funext z
      change ((inC hM hR (q := q) z : ℝ) : ℂ) • f z =
        ((inC hM hR (q := q) z : ℝ) : ℂ) • (if z ∈ enl q 4 then f z else 0)
      by_cases h0 : inC hM hR (q := q) z = 0
      · rw [h0]; simp
      · rw [if_pos (inC_mem_enl4 h0)]
    show (chiq hM hR q * blockDirichletLocalOp hM hR hme heM hD hG U q *
        hmulL (fun z => 1 - chiC hM hR (q := q) z) * blockDirichletLocalInv hM hR hme heM hD hG U q : Op)
        (hmulL (inC hM hR (q := q)) f) =
      (chiq hM hR q * blockDirichletLocalOp hM hR hme heM hD hG U q *
        hmulL (fun z => 1 - chiC hM hR (q := q) z) * blockDirichletLocalInv hM hR hme heM hD hG U q : Op)
        (hmulL (inC hM hR (q := q)) ((pointDataKind (N := N) (S := S)).rest (enl q 4) f))
    rw [h]
  · -- `ρ₁` vanishes where `χ₁` does, in particular outside `□̃⁴`
    change ‖gwRho1 hG hM hR hme heM hD U q f y.1‖ = 0
    have h0 : chiC hM hR (q := q) y.1 = 0 := by
      by_contra h
      exact hy (chi_mem_enl4 h)
    rw [gwRho1_apply hG hM hR hme heM hD U hq]
    simp [hmul, h0]
  · change ‖gwRho1 hG hM hR hme heM hD U q f y.1‖ ≤ b * WalkLocal.vectorBlockSpacing S y.1 ^ (0 : ℤ) *
      ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ enl q 4), Real.exp (-(θ * S.dF y.1 y'.1)) * ‖f y'.1‖
    rw [gwRho1_apply hG hM hR hme heM hD U hq, zpow_zero, mul_one]
    have hS0 : 0 ≤ ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ enl q 4),
        Real.exp (-(θ * S.dF y.1 y'.1)) * ‖f y'.1‖ :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    by_cases hyo : y ∈ chF hM hR (q := q)
    · have h1 := (hBB f y).2 hyo
      change ‖_‖ ≤ b * aB S y ^ (0 : ℤ) * ∑ z ∈ inF hM hR (q := q), Real.exp (-(θ * dB S y z)) * ‖f z.1‖ at h1
      rw [zpow_zero, mul_one] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hb)
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        inC_mem_enl4 (Finset.mem_filter.1 hz).2⟩) fun z _ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    · have h0 := (hBB f y).1 hyo
      change ‖_‖ = 0 at h0
      rw [h0]
      exact mul_nonneg hb hS0

end WalkFamilies
end CoreLean

end
