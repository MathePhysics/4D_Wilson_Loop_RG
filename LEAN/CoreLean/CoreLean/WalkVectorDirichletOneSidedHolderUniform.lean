import CoreLean.WalkVectorDirichletOneSidedHolderConstants

/-! One-sided local Hölder estimates with uniform coefficients. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SFLocal SequenceOperators
  VecUnits Transports CompressedInverse WalkBridge PartitionUnity SFBox SFBox.SeqDomBox
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 4200 in
set_option maxHeartbeats 1500000 in
-- Compare the expanded Green coefficient with its value at zero.
private theorem clipped_green_coefficient_bounded (S : SeqDom)
    (N : ℕ) [NeZero N] (KoW CW Koₜ Cₜ a : ℝ) (ha : 0 < a) :
    ∃ a' C : ℝ, 0 < a' ∧ a' ≤ a ∧ ∀ α : ℝ, 0 ≤ α → α ≤ a' →
      |clippedVectorGreenCoefficient S N KoW CW Koₜ Cₜ α| ≤ C := by
  let cs := clippedVectorGreenCoefficient S N KoW CW Koₜ Cₜ
  let C := |cs 0| + 1
  have hCont : ContinuousAt (fun t : ℝ => |cs t|) 0 :=
    (clippedVectorGreenCoefficient_continuousAt (N := N) S KoW CW Koₜ Cₜ).abs
  have hC : |cs 0| < C := by dsimp only [C]; linarith
  obtain ⟨r, hr, hBall⟩ := Metric.eventually_nhds_iff.1
    (hCont.eventually_lt continuousAt_const hC)
  let a' := min a (r / 2)
  refine ⟨a', C, lt_min ha (by positivity), min_le_left _ _, ?_⟩
  intro α hα hα'
  have hs : α < r := lt_of_le_of_lt (hα'.trans (min_le_right _ _)) (by linarith only [hr])
  have hd : dist α 0 < r := by rwa [Real.dist_eq, sub_zero, abs_of_nonneg hα]
  exact (hBall hd).le

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 4200 in
set_option maxHeartbeats 2600000 in
-- Transfer the coefficient bound from the reference sequence to the clip.
/-- Uniform signed gradient Hölder bounds on each compact interior exponent
interval, with one smallness threshold for all such intervals. -/
theorem clipped_cube_vector_signed_gradient_holder_uniform (d : Bool) (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L)
    :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ a : ℝ, 0 < a ∧
      ∀ βlo βhi : ℝ, 0 < βlo → βhi < 1 → ∃ B : ℝ, 0 ≤ B ∧
      ∀ S : SeqDom, S.L = L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM), 2 ≤ e → m₀ ≤ m' →
        21 * L ≤ S.L ^ (e - m') →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
          WideDom S (S.ef ⁻¹' ΩD) →
          ∀ (U V : Config N (SequenceAverages.N0 S)),
            (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U μ x = V μ x) →
          ∀ (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ →
            α₀ + α₁ ≤ 1 / 32 → 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁) ≤ a →
            ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q),
              SmallOn G S q.1 (tcube S q.1 (cubeC (S := S) hM hR (q := q)) 5) V α₀ α₁ →
              let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
              let D := scalarCubeDir (S := S) hM hR hme heM hD q
              let P := GsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
                (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne')
              ∀ β : ℝ, βlo ≤ β → β ≤ βhi →
                ClippedVectorSignedGradientHolderKernel T U P d β (7 / 8 * dsf1 T N) B := by
  by_cases hex : ∃ S₀ : SeqDom, S₀.L = L
  swap
  · exact ⟨2, le_rfl, 1, one_pos, fun _ _ _ _ =>
      ⟨0, le_rfl, fun S hS => (hex ⟨S, hS⟩).elim⟩⟩
  obtain ⟨S₀, hS₀⟩ := hex
  obtain ⟨m₀, hm₀, a, KoW, CW, Koₜ, Cₜ, ha, hKernel⟩ :=
    clipped_cube_vector_signed_holder_kernel_all_exponents d G hGc hG hconn L hL
  obtain ⟨a', C, ha', ha'a, hCs⟩ :=
    clipped_green_coefficient_bounded S₀ N KoW CW Koₜ Cₜ a ha
  refine ⟨m₀, hm₀, a', ha', ?_⟩
  intro βlo βhi hlo hhi
  obtain ⟨B, hB, hC⟩ :=
    exists_one_sided_holder_coefficient_bound d d S₀ N (dsf1 S₀ N) a' C βlo βhi hlo hhi
  refine ⟨B, hB, ?_⟩
  intro S hSL hM hR e m' hme heM he hm hRe ΩD hD hW U V hUV α₀ α₁ hα₀ hα₁ hα hαa q hq hCube
  dsimp only
  intro β hβlo hβhi
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let α := 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁)
  let cs (T : SeqDom) := clippedVectorGreenCoefficient T N KoW CW Koₜ Cₜ α
  have hα₀' : 0 ≤ α := by dsimp only [α]; positivity
  have hTS : T.L = S₀.L := hSL.trans hS₀.symm
  have hCsEq : cs T = cs S₀ := clippedVectorGreenCoefficient_congr hTS N KoW CW Koₜ Cₜ α
  have hCoeff : clippedGradientHolderCoefficient d T N (dsf1 T N) (cs T) α β ≤ B := by
    rw [clipped_gradient_holder_coefficient_congr hTS, dsf1_congr hTS N, hCsEq]
    exact (hC α (cs S₀) β hα₀' hαa (hCs α hα₀' hαa) hβlo hβhi).1
  have hRaw := hKernel S hSL hM hR hme heM he hm hRe hD hW U V hUV α₀ α₁ hα₀ hα₁ hα
    (hαa.trans ha'a) q hq hCube β (hlo.trans_le hβlo) (hβhi.trans_lt hhi)
  intro y p hy i ν J m hmJ hJ hJn ζ Z₀ Zβ F hZ₀ hZβ hζ hF
  have h := hRaw y p hy i ν J m hmJ hJ hJn ζ Z₀ Zβ F hZ₀ hZβ hζ hF
  have hs : 0 ≤ (SequenceAverages.a0 T * aB T y) := mul_nonneg (SequenceAverages.a0_pos T).le (aB_pos T y).le
  have he := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeff (add_nonneg hZ₀ hZβ)) hs)
      (Real.exp_pos (-(7 / 8 * dsf1 T N * T.dF y.1 p.1))).le) hmJ
  exact h.trans (add_le_add he le_rfl)

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 4200 in
set_option maxHeartbeats 2600000 in
-- Transfer the coefficient bound from the reference sequence to the clip.
/-- Uniform signed source Hölder bounds on each compact interior exponent
interval, with one smallness threshold for all such intervals. -/
theorem clipped_cube_vector_signed_source_holder_uniform (d : Bool) (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L)
    :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ a : ℝ, 0 < a ∧
      ∀ βlo βhi : ℝ, 0 < βlo → βhi < 1 → ∃ B : ℝ, 0 ≤ B ∧
      ∀ S : SeqDom, S.L = L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM), 2 ≤ e → m₀ ≤ m' →
        21 * L ≤ S.L ^ (e - m') →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
          WideDom S (S.ef ⁻¹' ΩD) →
          ∀ (U V : Config N (SequenceAverages.N0 S)),
            (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U μ x = V μ x) →
          ∀ (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ →
            α₀ + α₁ ≤ 1 / 32 → 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁) ≤ a →
            ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q),
              SmallOn G S q.1 (tcube S q.1 (cubeC (S := S) hM hR (q := q)) 5) V α₀ α₁ →
              let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
              let D := scalarCubeDir (S := S) hM hR hme heM hD q
              let P := GsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
                (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne')
              ∀ β : ℝ, βlo ≤ β → β ≤ βhi →
                ClippedVectorSignedSourceHolderKernel T U P d β (7 / 8 * dsf1 T N) B := by
  by_cases hex : ∃ S₀ : SeqDom, S₀.L = L
  swap
  · exact ⟨2, le_rfl, 1, one_pos, fun _ _ _ _ =>
      ⟨0, le_rfl, fun S hS => (hex ⟨S, hS⟩).elim⟩⟩
  obtain ⟨S₀, hS₀⟩ := hex
  obtain ⟨m₀, hm₀, a, KoW, CW, Koₜ, Cₜ, ha, hKernel⟩ :=
    clipped_cube_vector_signed_source_holder_kernel_all_exponents d G hGc hG hconn L hL
  obtain ⟨a', C, ha', ha'a, hCs⟩ :=
    clipped_green_coefficient_bounded S₀ N KoW CW Koₜ Cₜ a ha
  refine ⟨m₀, hm₀, a', ha', ?_⟩
  intro βlo βhi hlo hhi
  obtain ⟨B, hB, hC⟩ :=
    exists_one_sided_holder_coefficient_bound d d S₀ N (dsf1 S₀ N) a' C βlo βhi hlo hhi
  refine ⟨B, hB, ?_⟩
  intro S hSL hM hR e m' hme heM he hm hRe ΩD hD hW U V hUV α₀ α₁ hα₀ hα₁ hα hαa q hq hCube
  dsimp only
  intro β hβlo hβhi
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let α := 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁)
  let cs (T : SeqDom) := clippedVectorGreenCoefficient T N KoW CW Koₜ Cₜ α
  have hα₀' : 0 ≤ α := by dsimp only [α]; positivity
  have hTS : T.L = S₀.L := hSL.trans hS₀.symm
  have hCsEq : cs T = cs S₀ := clippedVectorGreenCoefficient_congr hTS N KoW CW Koₜ Cₜ α
  have hCoeff : clippedSourceHolderCoefficient d T N (dsf1 T N) (cs T) β ≤ B := by
    rw [clipped_source_holder_coefficient_congr hTS, dsf1_congr hTS N, hCsEq]
    exact (hC α (cs S₀) β hα₀' hαa (hCs α hα₀' hαa) hβlo hβhi).2
  have hRaw := hKernel S hSL hM hR hme heM he hm hRe hD hW U V hUV α₀ α₁ hα₀ hα₁ hα
    (hαa.trans ha'a) q hq hCube β (hlo.trans_le hβlo) (hβhi.trans_lt hhi)
  intro y p hy i ν J m hmJ hJ hJn ζ Z₀ Zβ F hZ₀ hZβ hζ hF
  have h := hRaw y p hy i ν J m hmJ hJ hJn ζ Z₀ Zβ F hZ₀ hZβ hζ hF
  have hs : 0 ≤ (SequenceAverages.a0 T * aB T y) := mul_nonneg (SequenceAverages.a0_pos T).le (aB_pos T y).le
  have he := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeff (add_nonneg hZ₀ hZβ)) hs)
      (Real.exp_pos (-(7 / 8 * dsf1 T N * T.dF y.1 p.1))).le) hmJ
  exact h.trans (add_le_add he le_rfl)

end WalkLocal
end CoreLean
