import CoreLean.WalkVectorDirichletOneSidedHolderUniform
import CoreLean.WalkDirichletWideHolderTransport
import CoreLean.WalkVectorDirichletWideKernel

/-! Uniform one-sided Hölder kernels on the canonical wide-field extension. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SFLocal SequenceOperators
  VecUnits Transports CompressedInverse WalkBridge PartitionUnity SFBox SFBox.SeqDomBox
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
private theorem clipped_signed_gradient_holder_mono {T : SeqDom} {U : Config N (SequenceAverages.N0 T)}
    {P : Module.End ℂ (Form1 N (SequenceAverages.N0 T))} {d : Bool}
    {β ρ C B : ℝ} (hCB : C ≤ B) (hK : ClippedVectorSignedGradientHolderKernel T U P d β ρ C) :
    ClippedVectorSignedGradientHolderKernel T U P d β ρ B := by
  intro y p hy i ν J m hm hJ hJm ζ Z₀ Zβ F hZ₀ hZβ hζ hF
  have hs := mul_nonneg (SequenceAverages.a0_pos T).le (aB_pos T y).le
  have he := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCB (add_nonneg hZ₀ hZβ)) hs)
      (Real.exp_pos (-(ρ * T.dF y.1 p.1))).le) hm
  exact (hK y p hy i ν J m hm hJ hJm ζ Z₀ Zβ F hZ₀ hZβ hζ hF).trans (add_le_add he le_rfl)

omit [NeZero N] in
private theorem clipped_signed_source_holder_mono {T : SeqDom} {U : Config N (SequenceAverages.N0 T)}
    {P : Module.End ℂ (Form1 N (SequenceAverages.N0 T))} {d : Bool}
    {β ρ C B : ℝ} (hCB : C ≤ B) (hK : ClippedVectorSignedSourceHolderKernel T U P d β ρ C) :
    ClippedVectorSignedSourceHolderKernel T U P d β ρ B := by
  intro y p hy i ν J m hm hJ hJm ζ Z₀ Zβ F hZ₀ hZβ hζ hF
  have hs := mul_nonneg (SequenceAverages.a0_pos T).le (aB_pos T y).le
  have he := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCB (add_nonneg hZ₀ hZβ)) hs)
      (Real.exp_pos (-(ρ * T.dF y.1 p.1))).le) hm
  exact (hK y p hy i ν J m hm hJ hJm ζ Z₀ Zβ F hZ₀ hZβ hζ hF).trans (add_le_add he le_rfl)

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 4200 in
set_option maxHeartbeats 3500000 in
-- The one-sided kernels and path transports are evaluated on the same field.
/-- The wide-field extension satisfies both one-sided Hölder rows for
both signs, uniformly on each compact interior exponent interval. -/
theorem retained_vector_walk_one_sided_holder_uniform_of_boundary
    (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ a_w : ℝ, 0 < a_w ∧
      ∀ βlo βhi : ℝ, 0 < βlo → βhi < 1 → ∃ B : ℝ, 0 ≤ B ∧
      ∀ S : SeqDom, S.L = L →
        ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
          {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
          10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → 21 * L ≤ S.L ^ (e - m') →
          21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
          ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
          WideDom S (S.ef ⁻¹' ΩD) →
          ∀ (U₀ : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
            LatticeKappa.IsGField G U₀ →
            (S.toDomSeq).RegWide G S.mM U₀ α₀ (dirichletRegularSites S ΩD) →
            ∀ (A : Form1 N (SequenceAverages.N0 S)),
              (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) →
              ∀ α₁ : ℝ, 0 ≤ α₁ →
              RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U₀ A α₁ →
              ∀ U : Config N (SequenceAverages.N0 S),
              (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U μ x = expU (Complex.I • A μ x) * U₀ μ x) →
              (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ a_w →
              ∃ V : Config N (SequenceAverages.N0 S),
                V = (fun μ x => expU (Complex.I • truncD S (S.ef ⁻¹' ΩD) A μ x) * U₀ μ x) ∧
                (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U μ x = V μ x) ∧
                (∀ μ x, V μ x ∈ G.complexified) ∧
                (∀ μ x Z, ‖Ad (V μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (V μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖) ∧
                (∀ y : Bp S, VectorBlockTransports S V y 2) ∧
                ∀ q, ∀ hq : (toDomainsDirichlet S hM hR hD).InD q,
                  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
                  (∀ y : Bp T, VectorBlockTransports T V y 2) ∧
                  ∀ (d : Bool) (β : ℝ), βlo ≤ β → β ≤ βhi →
                    let P := vectorCubeGreen hM hR hme heM hD hG V q
                    ClippedVectorSignedGradientHolderKernel T V P d β (7 / 8 * dsf1 T N) B ∧
                    ClippedVectorSignedSourceHolderKernel T V P d β (7 / 8 * dsf1 T N) B := by
  classical
  have hGrad (d : Bool) := clipped_cube_vector_signed_gradient_holder_uniform d G hGc hG hconn L hL
  have hSrc (d : Bool) := clipped_cube_vector_signed_source_holder_uniform d G hGc hG hconn L hL
  choose mG hmG aG haG hGK using hGrad
  choose mS _ aS haS hSK using hSrc
  let m (d : Bool) := max (mG d) (mS d)
  let a (d : Bool) := min (aG d) (aS d)
  let m₀ := (Finset.univ : Finset Bool).sup m
  have hm₀ (d : Bool) : m d ≤ m₀ := Finset.le_sup (f := m) (Finset.mem_univ d)
  let levels := (Finset.univ : Finset Bool).image a
  have hLevels (d : Bool) : a d ∈ levels :=
    Finset.mem_image_of_mem a (Finset.mem_univ d)
  have hLevelsNe : levels.Nonempty := ⟨a false, hLevels _⟩
  let A₀ := levels.min' hLevelsNe
  have hA₀ : 0 < A₀ := by
    obtain ⟨d, _, hs⟩ := Finset.mem_image.mp (Finset.min'_mem levels hLevelsNe)
    change 0 < levels.min' hLevelsNe
    rw [← hs]
    exact lt_min (haG d) (haS d)
  have hA (d : Bool) : A₀ ≤ a d := Finset.min'_le levels _ (hLevels d)
  let l := (L : ℝ)
  let D := 20 * l ^ 3
  have hl : 0 < l := by dsimp only [l]; exact_mod_cast (show 0 < L by omega)
  have hD : 0 < D := by dsimp only [D]; positivity
  let aw := min ((1 / 32) / D) (A₀ / (18 * l ^ 2 * D))
  have haw : 0 < aw := lt_min (by positivity) (by positivity)
  refine ⟨m₀, (hmG false).trans ((le_max_left _ _).trans (hm₀ false)), aw, haw, ?_⟩
  intro βlo βhi hlo hhi
  have hCoefsG (d : Bool) := hGK d βlo βhi hlo hhi
  have hCoefsS (d : Bool) := hSK d βlo βhi hlo hhi
  choose CG hCG hMixedG using hCoefsG
  choose CS hCS hMixedS using hCoefsS
  let C (d : Bool) := max (CG d) (CS d)
  let B := ∑ d : Bool, C d
  have hC (d : Bool) : 0 ≤ C d := (hCG d).trans (le_max_left _ _)
  have hB : 0 ≤ B := Finset.sum_nonneg (fun d _ => hC d)
  have hCB (d : Bool) : C d ≤ B :=
    Finset.single_le_sum (fun t _ => hC t) (Finset.mem_univ d)
  refine ⟨B, hB, ?_⟩
  intro S hSL hM hR e m' hme heM hTor he hm' hRe hRM ΩD hDiri hW
    U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hAreg U hU hSmall
  have hSmall' : (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤
      min ((1 / 32) / (20 * (S.L : ℝ) ^ 3))
        (A₀ / (18 * (S.L : ℝ) ^ 2 * (20 * (S.L : ℝ) ^ 3))) := by
    simpa only [aw, D, l, hSL] using hSmall
  obtain ⟨V, hCanonical, hAgree, hGroup, hAd, hβ₀, hβ₁, hβ, hαA, hCube⟩ :=
    retained_vector_walk_frame_of_boundary G hGc hconn hM hR hTor hRM hDiri hW U₀ hU₀
      hα₀ hα₁ hA₀ hreg A hAc hAreg U hU hSmall'
  have hS : (0 : ℝ) < S.L := by rw [hSL]; exact hl
  have hS₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hM₁ : 1 ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ hS₁
  have hRS : 3 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    refine le_trans ?_ hRM
    nlinarith only [mul_nonneg hS.le (sub_nonneg.mpr hM₁), hS]
  have hα₁small : α₁ ≤ (1 / 32) / (20 * (S.L : ℝ) ^ 3) :=
    (le_add_of_nonneg_left (by positivity : 0 ≤ (S.L : ℝ) ^ S.mM * α₀)).trans
      (hSmall'.trans (min_le_left _ _))
  have hC₁ : (S.L : ℝ) ≤ 20 * (S.L : ℝ) ^ 3 := by
    have hPow : (S.L : ℝ) ≤ (S.L : ℝ) ^ 3 := by
      simpa only [pow_one] using pow_le_pow_right₀ hS₁ (show 1 ≤ (3 : ℕ) by norm_num)
    linarith only [hPow, hS]
  have hαPath : 32 * (S.L : ℝ) * α₁ ≤ 1 := by
    have h1 := (le_div_iff₀ (by positivity : 0 < 20 * (S.L : ℝ) ^ 3)).mp hα₁small
    have h2 := mul_le_mul_of_nonneg_right hC₁ hα₁
    linarith only [h1, h2]
  have hPath := retained_walk_transports_truncD G hM hR hme heM hDiri hW hRS
    (by simpa only [hSL] using hRe) U₀ hU₀ A hα₁ hαPath hAreg
  dsimp only at hPath
  rw [← hCanonical] at hPath
  refine ⟨V, hCanonical, hAgree, hGroup, hAd, hPath.1, ?_⟩
  intro q hq
  refine ⟨hPath.2 q hq, ?_⟩
  intro d β hβlo hβhi
  let T := cubeT hM hR (inD_of_inDdir S hM hR hDiri hq) hme heM
  let P := vectorCubeGreen hM hR hme heM hDiri hG V q
  let x₀ := 20 * (S.L : ℝ) ^ (S.mM + 3) * α₀
  let x₁ := (S.L : ℝ) ^ 2 * α₁
  have hSmallSign : 18 * (S.L : ℝ) ^ 2 * (x₀ + x₁) ≤ a d := hαA.trans (hA d)
  have hRawG := hMixedG d S hSL hM hR hme heM he
    ((le_max_left _ _).trans ((hm₀ d).trans hm')) hRe
    hDiri hW V V (fun _ _ _ => rfl) x₀ x₁ hβ₀ hβ₁ hβ
    (hSmallSign.trans (min_le_left _ _)) q hq (hCube q hq) β hβlo hβhi
  have hRawS := hMixedS d S hSL hM hR hme heM he
    ((le_max_right _ _).trans ((hm₀ d).trans hm')) hRe
    hDiri hW V V (fun _ _ _ => rfl) x₀ x₁ hβ₀ hβ₁ hβ
    (hSmallSign.trans (min_le_right _ _)) q hq (hCube q hq) β hβlo hβhi
  change ClippedVectorSignedGradientHolderKernel T V P d β (7 / 8 * dsf1 T N) B ∧
    ClippedVectorSignedSourceHolderKernel T V P d β (7 / 8 * dsf1 T N) B
  dsimp only [P]
  rw [vectorCubeGreen_active hM hR hme heM hDiri hG V q hq]
  constructor
  · exact clipped_signed_gradient_holder_mono ((le_max_left _ _).trans (hCB d)) hRawG
  · exact clipped_signed_source_holder_mono ((le_max_right _ _).trans (hCB d)) hRawS

end WalkLocal
end CoreLean
