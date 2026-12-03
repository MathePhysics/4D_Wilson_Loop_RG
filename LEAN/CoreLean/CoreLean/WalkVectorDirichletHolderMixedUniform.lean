import CoreLean.WalkVectorDirichletMixedHolderConstants

/-! Uniform mixed Hölder estimates for regular clipped cube kernels. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SFLocal SequenceOperators
  VecUnits Transports CompressedInverse WalkBridge PartitionUnity SFBox SFBox.SeqDomBox
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
theorem clipped_mixed_holder_kernel_mono {T : SeqDom}
    {U : Config N (SequenceAverages.N0 T)}
    {P : Module.End ℂ (Form1 N (SequenceAverages.N0 T))} {b d : Bool}
    {β ρ C B : ℝ} (hCB : C ≤ B) (hK : ClippedVectorMixedHolderKernel T U P b d β ρ C) :
    ClippedVectorMixedHolderKernel T U P b d β ρ B := by
  intro y p i κ ν J m H hm hH hSupp hJ hJh ζ Z₀ Zβ hZ₀ hZβ hζ
  obtain ⟨h, hSup⟩ := hK y p i κ ν J m H hm hH hSupp hJ hJh ζ Z₀ Zβ hZ₀ hZβ hζ
  have he := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCB (add_nonneg hZ₀ hZβ))
      (Real.exp_pos (-(ρ * dB T y p))).le) (add_nonneg hH hm)
  exact ⟨fun hy => (h hy).trans he, fun x => (hSup x).trans he⟩

noncomputable def clippedVectorGreenCoefficient (T : SeqDom) (N : ℕ)
    (KoW CW Koₜ Cₜ t : ℝ) : ℝ :=
  CsV T N (dsf0 T) t (cDec T N (dsf0 T) t (etaW T N KoW CW t) Cₜ Koₜ (dsf1 T N))

set_option maxRecDepth 4200 in
set_option maxHeartbeats 2100000 in
-- The expanded conjugation and averaging constants are needed only at zero.
theorem clippedVectorGreenCoefficient_continuousAt (T : SeqDom)
    (KoW CW Koₜ Cₜ : ℝ) : ContinuousAt (clippedVectorGreenCoefficient T N KoW CW Koₜ Cₜ) 0 := by
  let denom (t : ℝ) := cDec T N (dsf0 T) t (etaW T N KoW CW t) Cₜ Koₜ (dsf1 T N)
  have hD₀ : 0 < denom 0 := by
    have ht := Tsf_pos T
    have he := Econj_zero_le T N Cₜ Koₜ
    dsimp only [denom, cDec]
    rw [etaW_zero]
    unfold Tsf at he ht
    linarith only [he, ht]
  have hD : Continuous denom := by
    dsimp only [denom, cDec]
    exact continuous_const.sub (Econj_cont T N _ _ continuous_id
      (etaW_cont T N KoW CW) (epsQ_cont T N Cₜ Koₜ _))
  have hI := hD.continuousAt.inv₀ hD₀.ne'
  have hPg : Continuous (fun t : ℝ => ScalarHyp.CPg T N (dsf0 T) t) := by
    unfold ScalarHyp.CPg Cg
    fun_prop
  change ContinuousAt (fun t : ℝ => CsV T N (dsf0 T) t (denom t)) 0
  unfold CsV
  exact ((continuousAt_const.mul hI).add continuousAt_const).add
    (continuousAt_const.mul hPg.continuousAt)

theorem clippedVectorGreenCoefficient_congr {S T : SeqDom} (h : T.L = S.L)
    (N : ℕ) (KoW CW Koₜ Cₜ t : ℝ) :
    clippedVectorGreenCoefficient T N KoW CW Koₜ Cₜ t = clippedVectorGreenCoefficient S N KoW CW Koₜ Cₜ t := by
  simp only [clippedVectorGreenCoefficient, CsV, cDec, Econj, etaW, epsQ, Kcomp, KDL, KPL,
    ScalarHyp.CPd, ScalarHyp.CPdA, ScalarHyp.CPdB1, ScalarHyp.CPdB2,
    ScalarHyp.CPdB3, ScalarHyp.CPdB4,
    CTd, CD, CPvU, ScalarHyp.CPg, CPk, Cg, Cd, Cv, C2, CTh, CF, Ksf, Ksfb, Csc, dsf0_congr h,
    dsf1_congr h N, c1_congr h, thetaB_congr h, h]

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 4200 in
set_option maxHeartbeats 3400000 in
-- The compact bound is transferred between the reference and clipped sequences.
/-- One clipped-cube size and smallness threshold works for every
interior exponent. The coefficient is uniform on any compact
subinterval of the interior exponent range. -/
theorem clipped_cube_vector_mixed_holder_kernel_uniform (b d : Bool)
    (G : GaugeGroup N) (hGc : IsClosed G.mats)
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
              (2 * T.L ^ T.k < SequenceAverages.N0 T) →
              ∀ β : ℝ, βlo ≤ β → β ≤ βhi →
                ClippedVectorMixedHolderKernel T U P b d β (7 / 8 * dsf1 T N) B := by
  by_cases hex : ∃ S₀ : SeqDom, S₀.L = L
  swap
  · exact ⟨2, le_rfl, 1, one_pos, fun _ _ _ _ =>
      ⟨0, le_rfl, fun S hS => (hex ⟨S, hS⟩).elim⟩⟩
  obtain ⟨S₀, hS₀⟩ := hex
  obtain ⟨m₀, hm₀, a, KoW, CW, Koₜ, Cₜ, ha, hKernel⟩ :=
    clipped_cube_vector_mixed_holder_kernel_all_exponents b d G hGc hG hconn L hL
  let cs (T : SeqDom) := clippedVectorGreenCoefficient T N KoW CW Koₜ Cₜ
  let C := |cs S₀ 0| + 1
  have hCont : ContinuousAt (fun t : ℝ => |cs S₀ t|) 0 :=
    (clippedVectorGreenCoefficient_continuousAt (N := N) S₀ KoW CW Koₜ Cₜ).abs
  have hC : |cs S₀ 0| < C := by dsimp only [C]; linarith
  obtain ⟨r, hr, hBall⟩ := Metric.eventually_nhds_iff.1
    (hCont.eventually_lt continuousAt_const hC)
  let a' := min a (r / 2)
  have ha' : 0 < a' := lt_min ha (by positivity)
  refine ⟨m₀, hm₀, a', ha', ?_⟩
  intro βlo βhi hlo hhi
  obtain ⟨B, hB, hBound⟩ :=
    exists_mixed_holder_coefficient_bound b d S₀ N (dsf1 S₀ N) a' C βlo βhi hlo hhi
  refine ⟨B, hB, ?_⟩
  intro S hSL hM hR e m' hme heM he hm hRe ΩD hD hW U V hUV α₀ α₁ hα₀ hα₁ hα hαa q hq hCube
  dsimp only
  intro hSize β hβlo hβhi
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let α := 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁)
  have hα₀' : 0 ≤ α := by dsimp only [α]; positivity
  have hα' : α ≤ a := hαa.trans (min_le_left _ _)
  have hαr : α < r := lt_of_le_of_lt (hαa.trans (min_le_right _ _)) (by linarith only [hr])
  have hd : dist α 0 < r := by rwa [Real.dist_eq, sub_zero, abs_of_nonneg hα₀']
  have hCs : |cs S₀ α| ≤ C := (hBall hd).le
  have hTS : T.L = S₀.L := hSL.trans hS₀.symm
  have hCsEq : cs T α = cs S₀ α :=
    clippedVectorGreenCoefficient_congr hTS N KoW CW Koₜ Cₜ α
  have hRaw := hKernel S hSL hM hR hme heM he hm hRe hD hW U V hUV α₀ α₁ hα₀ hα₁ hα hα'
    q hq hCube hSize β (hlo.trans_le hβlo) (hβhi.trans_lt hhi)
  have hCoeff := hBound α (cs S₀ α) β hα₀' hαa hCs hβlo hβhi
  have hEq :
      2 * |mixedOutputHolderCoefficient b T α *
        (Real.sqrt N * K2g T (dsf1 T N) (cs T α)
          (864 * Real.sqrt 8 * N * (T.L : ℝ) ^ 8) α β)| *
        mixedSourceHolderCoefficient d T (dsf1 T N) α 2 (1 + 12 * T.L * α + 2) =
      2 * |mixedOutputHolderCoefficient b S₀ α *
        (Real.sqrt N * K2g S₀ (dsf1 S₀ N) (cs S₀ α)
          (864 * Real.sqrt 8 * N * (S₀.L : ℝ) ^ 8) α β)| *
        mixedSourceHolderCoefficient d S₀ (dsf1 S₀ N) α 2 (1 + 12 * S₀.L * α + 2) := by
    simp only [mixedOutputHolderCoefficient, mixedSourceHolderCoefficient, NW, Lw,
      K2g, CTh, C2, CF, hCsEq, dsf1_congr hTS N, c1_congr hTS, hTS]
  exact clipped_mixed_holder_kernel_mono (hEq.trans_le hCoeff) hRaw.2

end WalkLocal
end CoreLean
