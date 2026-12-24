module

public import CoreLean.NearDerivIIIOrbit
public import CoreLean.RealPoints
public import CoreLean.ChartLog

@[expose] public section

/-! # `prop:near-derivatives`(iii): the complex gauge transformations

Proof of `prop:near-derivatives`(iii): "For `g` so close to `id` that `V^g` is in the set for all `V` of a smaller polydisc,
both sides are holomorphic in `V` there and agree at the real data; so they agree for all `V` of that polydisc, by Lemma
`lem:real-points`(i) in the variable `B` of `V = e^{iB}`. Hence `𝐄̃` is a holomorphic function on a neighbourhood of the
trivial configuration of the graph […], invariant under the gauge transformations of the vertices."

The gauge transformation `e^{iλ}` of the vertices acts on the data `B` by
`T_λB(c) = i⁻¹log(e^{iλ(c₋)}e^{iB(c)}e^{−iλ(c₊)})` (`TvB`), with the ends `c₋`, `c₊` of the bond `c` of the layers
(`gaugeLayerData`). For `𝔤^c`-valued `λ`, `B` of norms at most `s`, `1536s ⩽ 1`, the product `e^{iλ(c₋)}e^{iB(c)}e^{−iλ(c₊)}`
is `e^{iZ}` with `Z ∈ 𝔤^c`, `‖Z‖ ⩽ 6s` (`exists_exp_prod_lieC`), and `log e^{iZ} = iZ` (`LogM_exp_I_mem`), so that
`T_λB(c) = Z` (`TvB_mem`). The identity theorem on the real points is used for functions of the `𝔤^c`-valued fields
(`real_points_lieC`): such a function, composed with a projection onto `𝔤^c`, is holomorphic on the preimage of its domain,
an open convex set of matrix-valued fields, whose `𝔤^c`-valued points are those of the domain, so that
`RealPoints.real_points_i` applies; the norm of the projection does not enter.
* `bondMinus`, `bondPlus`, `TvB`, `TvB_mem`, `liftL`, `projL`, `projL_liftL`, `norm_liftL`, `real_points_lieC`. -/

open Set Filter Metric
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The first end `c₋` of a bond of the layers. -/
def bondMinus (T : SeqDom) (c : LBond T) : Site (SequenceAverages.N0 T) := crd T 0 c.val.2.1

/-- The second end `c₊` of a bond of the layers. -/
def bondPlus (T : SeqDom) (c : LBond T) : Site (SequenceAverages.N0 T) :=
  crd T 0 (T.bend c.scale c.val.2.1 c.val.2.2)

/-- **`T_λB(c) = i⁻¹log(e^{iλ(c₋)}e^{iB(c)}e^{−iλ(c₊)})`.** -/
def TvB (T : SeqDom) (lam : Site (SequenceAverages.N0 T) → Mat) (B : LBond T → Mat) (c : LBond T) : Mat :=
  (Complex.I)⁻¹ • LogM (NormedSpace.exp (Complex.I • lam (bondMinus T c)) * NormedSpace.exp (Complex.I • B c) *
    NormedSpace.exp (-(Complex.I • lam (bondPlus T c))))

omit [NeZero N] in
/-- **`T_λB ∈ 𝔤^c`** with `‖T_λB‖ ⩽ 6s`, and `e^{iT_λB(c)} = e^{iλ(c₋)}e^{iB(c)}e^{−iλ(c₊)}`. -/
theorem TvB_mem (hG : G.LieInput) (T : SeqDom) {lam : Site (SequenceAverages.N0 T) → Mat} {B : LBond T → Mat}
    (hl : ∀ x, lam x ∈ G.lieC) (hB : ∀ c, B c ∈ G.lieC) {s : ℝ} (hs0 : 0 ≤ s) (hls : ‖lam‖ ≤ s) (hBs : ‖B‖ ≤ s)
    (h1536 : 1536 * s ≤ 1) (c : LBond T) :
    TvB T lam B c ∈ G.lieC ∧ ‖TvB T lam B c‖ ≤ 6 * s ∧
      NormedSpace.exp (Complex.I • TvB T lam B c) =
        NormedSpace.exp (Complex.I • lam (bondMinus T c)) * NormedSpace.exp (Complex.I • B c) *
          NormedSpace.exp (-(Complex.I • lam (bondPlus T c))) := by
  have hm : ∀ x, ‖lam x‖ ≤ s := fun x => (norm_le_pi_norm lam x).trans hls
  have hb : ‖B c‖ ≤ s := (norm_le_pi_norm B c).trans hBs
  set l : List Mat := [lam (bondMinus T c), B c, -lam (bondPlus T c)] with hl_def
  have hlN : ∀ Y ∈ l, ‖Y‖ ≤ s := by
    intro Y hY
    simp only [hl_def, List.mem_cons, List.not_mem_nil, or_false] at hY
    rcases hY with rfl | rfl | rfl
    · exact hm _
    · exact hb
    · rw [norm_neg]; exact hm _
  have hlC : ∀ Y ∈ l, Y ∈ G.lieC := by
    intro Y hY
    simp only [hl_def, List.mem_cons, List.not_mem_nil, or_false] at hY
    rcases hY with rfl | rfl | rfl
    · exact hl _
    · exact hB c
    · exact (G.lieCSubmodule hG).neg_mem (hl _)
  obtain ⟨Z, hZC, hZe, hZn⟩ := AverageHolo.exists_exp_prod_lieC hG l hs0 hlN hlC
    (by simp only [hl_def, List.length_cons, List.length_nil]; push_cast; linarith only [h1536])
  simp only [hl_def, List.length_cons, List.length_nil] at hZn
  push_cast at hZn
  have hZv : NormedSpace.exp (Complex.I • Z) = NormedSpace.exp (Complex.I • lam (bondMinus T c)) *
      NormedSpace.exp (Complex.I • B c) * NormedSpace.exp (-(Complex.I • lam (bondPlus T c))) := by
    have h := congrArg (fun u : Matˣ => (u : Mat)) hZe
    simp only [hl_def, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Units.val_mul,
      expU_val, smul_neg] at h
    rw [h, mul_assoc]
  have hZlog : ‖Z‖ < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith only [hZn, h1536, this]
  have hT : TvB T lam B c = Z := by
    unfold TvB
    rw [← hZv, (LogM_exp_I_mem hZC hZlog).1, smul_smul, inv_mul_cancel₀ Complex.I_ne_zero, one_smul]
  rw [hT]
  exact ⟨hZC, by linarith only [hZn], hZv⟩

section RealPointsLieC

variable {ι : Type*} [Fintype ι]

/-- The inclusion of the `𝔤^c`-valued fields. -/
def liftL (hG : G.LieInput) : (ι → G.lieCSubmodule hG) →L[ℂ] (ι → Mat) :=
  ContinuousLinearMap.pi fun i => (G.lieCSubmodule hG).subtypeL.comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => G.lieCSubmodule hG) i)

/-- The projection `P` of the fields onto the `𝔤^c`-valued fields. -/
def projL (hG : G.LieInput) : (ι → Mat) →L[ℂ] (ι → G.lieCSubmodule hG) :=
  ContinuousLinearMap.pi fun i => (lieCProj hG).comp (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => Mat) i)

omit [NeZero N] [Fintype ι] in
theorem projL_liftL (hG : G.LieInput) (Z : ι → G.lieCSubmodule hG) : projL hG (liftL hG Z) = Z :=
  funext fun i => Subtype.ext (lieCProj_coe hG (Z i).2)

omit [NeZero N] [Fintype ι] in
theorem liftL_projL (hG : G.LieInput) {Z : ι → Mat} (hZ : ∀ i, Z i ∈ G.lieC) : liftL hG (projL hG Z) = Z :=
  funext fun i => lieCProj_coe hG (hZ i)

omit [NeZero N] in
theorem norm_liftL (hG : G.LieInput) (Z : ι → G.lieCSubmodule hG) : ‖liftL hG Z‖ = ‖Z‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm Z i)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_)
  have h := norm_le_pi_norm (liftL hG Z) i
  exact h

omit [NeZero N] in
/-- **`lem:real-points`(i) for functions of the `𝔤^c`-valued fields**: a function holomorphic on an open convex set `D` of
`𝔤^c`-valued fields which vanishes on a nonempty set `V` of real fields, relatively open among the real fields, vanishes
on `D`. -/
theorem real_points_lieC (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    {D V : Set (ι → G.lieCSubmodule hG)} (hD : IsOpen D) (hDc : Convex ℝ D) (hVD : V ⊆ D)
    (hVr : ∀ Z ∈ V, ∀ i, (Z i : Mat) ∈ G.lie)
    (hVo : ∀ Z₀ ∈ V, ∃ ε > 0, ∀ Z : ι → G.lieCSubmodule hG, (∀ i, (Z i : Mat) ∈ G.lie) → ‖Z - Z₀‖ < ε → Z ∈ V)
    (hVne : V.Nonempty) {F : (ι → G.lieCSubmodule hG) → W} (hF : DifferentiableOn ℂ F D)
    (h0 : ∀ Z ∈ V, F Z = 0) : ∀ Z ∈ D, F Z = 0 := by
  have hD' : IsOpen (projL hG ⁻¹' D) := hD.preimage (projL hG).continuous
  have hDc' : Convex ℝ (projL hG ⁻¹' D) :=
    hDc.linear_preimage (((projL (ι := ι) hG).toLinearMap).restrictScalars ℝ)
  have hVD' : liftL hG '' V ⊆ projL hG ⁻¹' D := by
    rintro _ ⟨Z, hZ, rfl⟩
    show projL hG (liftL hG Z) ∈ D
    rw [projL_liftL]; exact hVD hZ
  have hVr' : ∀ Z ∈ liftL hG '' V, ∀ i, Z i ∈ G.lie := by
    rintro _ ⟨Z, hZ, rfl⟩ i
    exact hVr Z hZ i
  have hVo' : ∀ Z₀ ∈ liftL hG '' V, ∃ ε > 0, ∀ Z : ι → Mat, (∀ i, Z i ∈ G.lie) → ‖Z - Z₀‖ < ε →
      Z ∈ liftL hG '' V := by
    rintro _ ⟨Z₀, hZ₀, rfl⟩
    obtain ⟨ε, hε, hεV⟩ := hVo Z₀ hZ₀
    refine ⟨ε, hε, fun Z hZ hZn => ?_⟩
    have hZC : ∀ i, Z i ∈ G.lieC := fun i => G.lie_subset_lieC (hZ i)
    refine ⟨projL hG Z, hεV _ (fun i => ?_) ?_, liftL_projL hG hZC⟩
    · show (lieCProj hG (Z i) : Mat) ∈ G.lie
      rw [lieCProj_coe hG (hZC i)]; exact hZ i
    · rw [← norm_liftL hG, map_sub, liftL_projL hG hZC]; exact hZn
  have hF' : DifferentiableOn ℂ (F ∘ projL hG) (projL hG ⁻¹' D) :=
    hF.comp (projL hG).differentiableOn (fun Z hZ => hZ)
  have h0' : ∀ Z ∈ liftL hG '' V, (F ∘ projL hG) Z = 0 := by
    rintro _ ⟨Z, hZ, rfl⟩
    show F (projL hG (liftL hG Z)) = 0
    rw [projL_liftL]; exact h0 Z hZ
  intro Z hZ
  have hZD : liftL hG Z ∈ projL hG ⁻¹' D := by show projL hG (liftL hG Z) ∈ D; rw [projL_liftL]; exact hZ
  have h := RealPoints.real_points_i G hGc hD' hDc' hVD' hVr' hVo' (hVne.image _) hF' h0' (liftL hG Z) hZD
    (fun i => (Z i).2)
  simpa [Function.comp, projL_liftL] using h

end RealPointsLieC

section ComplexCore

variable (hG : G.LieInput) (T : SeqDom)
include hG

omit [NeZero N] in
/-- The product `e^{iλ(c₋)}e^{iB(c)}e^{−iλ(c₊)}` is within `1` of `id` for small `𝔤^c`-valued `λ`, `B`. -/
theorem TvB_prod_near {lam : Site (SequenceAverages.N0 T) → Mat} {B : LBond T → Mat} (hl : ∀ x, lam x ∈ G.lieC)
    (hB : ∀ c, B c ∈ G.lieC) {s : ℝ} (hs0 : 0 ≤ s) (hls : ‖lam‖ ≤ s) (hBs : ‖B‖ ≤ s) (h1536 : 1536 * s ≤ 1)
    (c : LBond T) :
    ‖NormedSpace.exp (Complex.I • lam (bondMinus T c)) * NormedSpace.exp (Complex.I • B c) *
      NormedSpace.exp (-(Complex.I • lam (bondPlus T c))) - 1‖ < 1 := by
  obtain ⟨-, hn, he⟩ := TvB_mem hG T hl hB hs0 hls hBs h1536 c
  rw [← he]
  refine (BakerCampbellHausdorff.norm_exp_sub_one_le ℂ (Complex.I • TvB T lam B c)).trans_lt ?_
  rw [norm_smul, Complex.norm_I, one_mul]
  have h6 : ‖TvB T lam B c‖ ≤ 1 / 256 := by linarith only [hn, h1536]
  have := Real.exp_le_exp.2 h6
  have h2 : Real.exp (1 / 256) < 2 := by
    have hl2 := Real.log_two_gt_d9
    calc Real.exp (1 / 256) < Real.exp (Real.log 2) := Real.exp_lt_exp.2 (by linarith only [hl2])
      _ = 2 := Real.exp_log (by norm_num)
  linarith only [this, h2]

/-- **`B ↦ P T_λB` is holomorphic** at the small `𝔤^c`-valued data, for small `𝔤^c`-valued `λ`. -/
theorem TvB_analytic_B (hGc : IsClosed G.mats) {lam : Site (SequenceAverages.N0 T) → Mat} (hl : ∀ x, lam x ∈ G.lieC)
    {s : ℝ} (hs0 : 0 ≤ s) (hls : ‖lam‖ ≤ s) (h1536 : 1536 * s ≤ 1) (B : LBond T → G.lieCSubmodule hG)
    (hBs : ‖B‖ ≤ s) :
    AnalyticAt ℂ (fun B' : LBond T → G.lieCSubmodule hG => projL hG (TvB T lam (dataL hG T B'))) B := by
  have hLog := (Logarithm.logarithm G hGc).1.1
  refine ((projL (ι := LBond T) hG).analyticAt _).comp ?_
  refine analyticAt_pi_iff.2 fun c => ?_
  have hev : AnalyticAt ℂ (fun B' : LBond T → G.lieCSubmodule hG => dataL hG T B' c) B :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond T => Mat) c).comp (dataL hG T)).analyticAt B
  have hprod : AnalyticAt ℂ (fun B' : LBond T → G.lieCSubmodule hG =>
      NormedSpace.exp (Complex.I • lam (bondMinus T c)) * NormedSpace.exp (Complex.I • dataL hG T B' c) *
        NormedSpace.exp (-(Complex.I • lam (bondPlus T c)))) B :=
    (analyticAt_const.mul ((NormedSpace.exp_analytic _).comp (hev.const_smul (c := Complex.I)))).mul
      analyticAt_const
  have hnear := TvB_prod_near hG T (B := dataL hG T B) hl (fun c => (B c).2) hs0 hls
    ((norm_dataL hG T B).le.trans hBs) h1536 c
  exact ((AnalyticAt.comp (g := LogM) (f := fun B' : LBond T → G.lieCSubmodule hG =>
      NormedSpace.exp (Complex.I • lam (bondMinus T c)) * NormedSpace.exp (Complex.I • dataL hG T B' c) *
        NormedSpace.exp (-(Complex.I • lam (bondPlus T c)))) (hLog _ hnear) hprod).const_smul (c := (Complex.I)⁻¹))

/-- **`λ ↦ P T_λB` is holomorphic** at the small `𝔤^c`-valued `λ`, for small `𝔤^c`-valued data. -/
theorem TvB_analytic_lam (hGc : IsClosed G.mats) {B : LBond T → Mat} (hB : ∀ c, B c ∈ G.lieC) {s : ℝ}
    (hs0 : 0 ≤ s) (hBs : ‖B‖ ≤ s) (h1536 : 1536 * s ≤ 1) (lam : Site (SequenceAverages.N0 T) → G.lieCSubmodule hG)
    (hls : ‖lam‖ ≤ s) :
    AnalyticAt ℂ (fun l : Site (SequenceAverages.N0 T) → G.lieCSubmodule hG => projL hG (TvB T (liftL hG l) B)) lam := by
  have hLog := (Logarithm.logarithm G hGc).1.1
  refine ((projL (ι := LBond T) hG).analyticAt _).comp ?_
  refine analyticAt_pi_iff.2 fun c => ?_
  have hev : ∀ x, AnalyticAt ℂ (fun l : Site (SequenceAverages.N0 T) → G.lieCSubmodule hG => liftL hG l x) lam :=
    fun x => ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site (SequenceAverages.N0 T) => Mat) x).comp
      (liftL hG)).analyticAt lam
  have hprod : AnalyticAt ℂ (fun l : Site (SequenceAverages.N0 T) → G.lieCSubmodule hG =>
      NormedSpace.exp (Complex.I • liftL hG l (bondMinus T c)) * NormedSpace.exp (Complex.I • B c) *
        NormedSpace.exp (-(Complex.I • liftL hG l (bondPlus T c)))) lam :=
    (((NormedSpace.exp_analytic _).comp ((hev _).const_smul (c := Complex.I))).mul analyticAt_const).mul
      ((NormedSpace.exp_analytic _).comp ((hev _).const_smul (c := Complex.I)).neg)
  have hnear := TvB_prod_near hG T (lam := liftL hG lam) (fun x => (lam x).2) hB hs0
    ((norm_liftL hG lam).le.trans hls) hBs h1536 c
  exact ((AnalyticAt.comp (g := LogM) (f := fun l : Site (SequenceAverages.N0 T) → G.lieCSubmodule hG =>
      NormedSpace.exp (Complex.I • liftL hG l (bondMinus T c)) * NormedSpace.exp (Complex.I • B c) *
        NormedSpace.exp (-(Complex.I • liftL hG l (bondPlus T c)))) (hLog _ hnear) hprod).const_smul
    (c := (Complex.I)⁻¹))

omit [NeZero N] in
theorem norm_projL_TvB {lam : Site (SequenceAverages.N0 T) → Mat} {B : LBond T → Mat} (hl : ∀ x, lam x ∈ G.lieC)
    (hB : ∀ c, B c ∈ G.lieC) {s : ℝ} (hs0 : 0 ≤ s) (hls : ‖lam‖ ≤ s) (hBs : ‖B‖ ≤ s) (h1536 : 1536 * s ≤ 1) :
    ‖projL hG (TvB T lam B)‖ ≤ 6 * s := by
  have hm : ∀ c, TvB T lam B c ∈ G.lieC := fun c => (TvB_mem hG T hl hB hs0 hls hBs h1536 c).1
  rw [← norm_liftL hG, liftL_projL hG hm]
  exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => (TvB_mem hG T hl hB hs0 hls hBs h1536 c).2.1

/-- **The complex gauge invariance from the real one** (see the module documentation): a function `Ẽ` of the
`𝔤^c`-valued data, holomorphic on the ball of radius `ρ`, with `Ẽ(PT_λB) = Ẽ(B)` for real `λ`, `B` of norms less than `s`,
has `Ẽ(PT_λB) = Ẽ(B)` for all `𝔤^c`-valued `λ`, `B` of norms less than `s`, if `1536s ⩽ 1` and `6s < ρ`. -/
theorem complex_inv_core (hGc : IsClosed G.mats) (Et : (LBond T → G.lieCSubmodule hG) → ℂ) {ρ s : ℝ} (hs0 : 0 < s)
    (h1536 : 1536 * s ≤ 1) (hsρ : 6 * s < ρ) (hAn : ∀ B, ‖B‖ < ρ → AnalyticAt ℂ Et B)
    (hR : ∀ lam : Site (SequenceAverages.N0 T) → Mat, (∀ x, lam x ∈ G.lie) → ‖lam‖ < s →
      ∀ B : LBond T → G.lieCSubmodule hG, (∀ c, (B c : Mat) ∈ G.lie) → ‖B‖ < s →
        Et (projL hG (TvB T lam (dataL hG T B))) = Et B) :
    ∀ lam : Site (SequenceAverages.N0 T) → G.lieCSubmodule hG, ‖lam‖ < s →
      ∀ B : LBond T → G.lieCSubmodule hG, ‖B‖ < s → Et (projL hG (TvB T (liftL hG lam) (dataL hG T B))) = Et B := by
  have hρs : s < ρ := by linarith only [hsρ, hs0]
  -- complex data, real `λ`
  have hC1 : ∀ lam : Site (SequenceAverages.N0 T) → Mat, (∀ x, lam x ∈ G.lie) → ‖lam‖ < s →
      ∀ B : LBond T → G.lieCSubmodule hG, ‖B‖ < s → Et (projL hG (TvB T lam (dataL hG T B))) = Et B := by
    intro lam hl hls
    have hlC : ∀ x, lam x ∈ G.lieC := fun x => G.lie_subset_lieC (hl x)
    have key := real_points_lieC G hGc hG (D := ball 0 s)
      (V := {B | (∀ c, (B c : Mat) ∈ G.lie) ∧ ‖B‖ < s}) isOpen_ball (convex_ball 0 s)
      (fun B hB => mem_ball_zero_iff.2 hB.2) (fun B hB => hB.1)
      (fun B₀ hB₀ => ⟨s - ‖B₀‖, by linarith only [hB₀.2], fun B hB hBn => ⟨hB, by
        have := norm_le_insert' B B₀
        linarith only [this, hBn]⟩⟩)
      ⟨0, fun c => G.zero_mem_lie, by rw [norm_zero]; exact hs0⟩
      (F := fun B => Et (projL hG (TvB T lam (dataL hG T B))) - Et B)
      (fun B hB => by
        rw [mem_ball_zero_iff] at hB
        refine (((hAn _ ?_).comp (TvB_analytic_B hG T hGc hlC hs0.le hls.le h1536 B hB.le)).sub
          (hAn B (hB.trans hρs))).differentiableAt.differentiableWithinAt
        exact (norm_projL_TvB hG T hlC (fun c => (B c).2) hs0.le hls.le ((norm_dataL hG T B).le.trans hB.le)
          h1536).trans_lt hsρ)
      (fun B hB => by rw [sub_eq_zero]; exact hR lam hl hls B hB.1 hB.2)
    intro B hB
    exact sub_eq_zero.1 (key B (mem_ball_zero_iff.2 hB))
  -- complex `λ`
  intro lam hls B hB
  have hBC : ∀ c, dataL hG T B c ∈ G.lieC := fun c => by rw [dataL_apply]; exact (B c).2
  have hBs : ‖dataL hG T B‖ ≤ s := (norm_dataL hG T B).le.trans hB.le
  have key := real_points_lieC (ι := Site (SequenceAverages.N0 T)) G hGc hG
    (D := ball (0 : Site (SequenceAverages.N0 T) → G.lieCSubmodule hG) s)
    (V := {l : Site (SequenceAverages.N0 T) → G.lieCSubmodule hG | (∀ x, (l x : Mat) ∈ G.lie) ∧ ‖l‖ < s})
    isOpen_ball (convex_ball _ s)
    (fun l hl => mem_ball_zero_iff.2 hl.2) (fun l hl => hl.1)
    (fun l₀ hl₀ => ⟨s - ‖l₀‖, by linarith only [hl₀.2], fun l hl hln => ⟨hl, by
      have := norm_le_insert' l l₀
      linarith only [this, hln]⟩⟩)
    ⟨0, fun x => G.zero_mem_lie, by rw [norm_zero]; exact hs0⟩
    (F := fun l => Et (projL hG (TvB T (liftL hG l) (dataL hG T B))) - Et B)
    (fun l hl => by
      rw [mem_ball_zero_iff] at hl
      refine (((hAn _ ?_).comp (TvB_analytic_lam hG T hGc hBC hs0.le hBs h1536 l hl.le)).sub
        analyticAt_const).differentiableAt.differentiableWithinAt
      exact (norm_projL_TvB hG T (fun x => (l x).2) hBC hs0.le ((norm_liftL hG l).le.trans hl.le) hBs
        h1536).trans_lt hsρ)
    (fun l hl => by
      rw [sub_eq_zero]
      exact hC1 (liftL hG l) hl.1 ((norm_liftL hG l).le.trans_lt hl.2) B hB)
  exact sub_eq_zero.1 (key lam (mem_ball_zero_iff.2 hls))

end ComplexCore

end RetainedSmallField
end CoreLean

end
