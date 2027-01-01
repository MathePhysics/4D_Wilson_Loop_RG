module

public import CoreLean.BlockFormBumpAssembly
public import CoreLean.LAIVReal
public import CoreLean.ParamFinalE
public import CoreLean.RetainedPotentialGradientReal
public import CoreLean.RetainedTripleSetCubicLocality
public import CoreLean.RetainedVariationalMinimum
public import CoreLean.WilsonLoop.Core.RealLinearisingStep
public import CoreLean.WilsonLoop.Core.WalkOperatorsReal
public import CoreLean.WilsonLoop.Lattice.GFieldLie

/-!
# The solution of a triple is real at a regular gauge field

Core, `prop:triple-set` and `prop:parameter-field`, "real": let the configuration be a gauge field with real averages, let the current be hermitian, and let the operators of the triple be real. Then the potential has real values at the forms with values in `𝔤`, so its gradient and the quadratic operator map these forms to themselves, and the fixed point, as the limit of the contraction from `0`, has values in `𝔤`; so has the solution `ℋ(ν; f)` for data `ν` and a form `f` with values in `𝔤`.

* `WalkLocal.tripleSetPotential_im`: the potential is real.
* `WalkLocal.tripleSetGradient_mem_lie`, `WalkLocal.tripleSetQuadratic_mem_lie`: its gradient and the quadratic operator.
* `WalkLocal.tripleFcan_mem_lie`: **the fixed point is real**.
* `WalkLocal.tripleSolCan_mem_lie`: **the solution is real**.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete ConcretePairing SFBounds Filter Topology

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput} {Z : Set (Tor (ellT S.L S.mT))}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The Hessian pairs the forms with values in `𝔤` to real numbers. -/
private theorem hess_pair_im (hG : G.LieInput) {V : Config N (SequenceAverages.N0 S)} (hV : LatticeKappa.IsGField G V) {X Y : Form1 N (SequenceAverages.N0 S)}
    (hX : ∀ μ x, X μ x ∈ G.lie) (hY : ∀ μ x, Y μ x ∈ G.lie) : (pairForm1 (aC S) X (hessLin (aC S) hG (aC_ne S) V Y)).im = 0 := by
  have hSym : pairForm1 (aC S) X (hessLin (aC S) hG (aC_ne S) V Y) = pairForm1 (aC S) Y (hessLin (aC S) hG (aC_ne S) V X) := by
    simp only [pairForm1_apply]
    exact pair1_hessOp_symm (aC S) hG (aC_ne S) V (fun μ x ↦ GaugeGroup.lie_subset_lieC (hX μ x)) (fun μ x ↦ GaugeGroup.lie_subset_lieC (hY μ x))
  have hd : ∀ A : Form1 N (SequenceAverages.N0 S), (∀ μ x, A μ x ∈ G.lie) → (pairForm1 (aC S) A (hessLin (aC S) hG (aC_ne S) V A)).im = 0 := fun A hA ↦
    (congrArg Complex.im (pairForm1_symm (aC S) A (hessLin (aC S) hG (aC_ne S) V A))).trans (BlockFormDirichlet.LayerBump.retained_hessian_diagonal_real S hG V hV A hA)
  have h := hd (X + Y) (fun μ x ↦ hG.add_mem _ (hX μ x) _ (hY μ x))
  simp only [map_add, LinearMap.add_apply, Complex.add_im, hd X hX, hd Y hY, ← hSym, zero_add, add_zero] at h
  linarith only [h]

omit [NeZero N] in
/-- The lift of a real triple is real. -/
theorem tripleSetLift_mem_lie {op : RetainedTripleSetOperators (S := S) hG Z} (hop : WalkFamilies.AreTripleOpsReal (S := S) hG op)
    {ν : retainedTripleSetRows (S := S) Z → Matrix (Fin N) (Fin N) ℂ} (hν : ∀ c, ν c ∈ G.lie) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    retainedTripleSetLift hG Z op ν μ x ∈ G.lie := by
  have h : piFun hG (retainedTripleSetRows (S := S) Z) ν = ν := funext fun c ↦ RelativeAverage.piProj_self hG (GaugeGroup.lie_subset_lieC (hν c))
  change (op.H (piFun hG (retainedTripleSetRows (S := S) Z) ν)).val μ x ∈ G.lie
  rw [h]
  exact hop.H ν hν μ x

omit [NeZero N] in
/-- The compression onto the forms of a set maps the forms with values in `𝔤` to themselves. -/
theorem retainedTripleCompress_mem_lie (hG : G.LieInput) (Z : Set (Tor (ellT S.L S.mT))) {A : Form1 N (SequenceAverages.N0 S)} (hA : ∀ μ x, A μ x ∈ G.lie) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) : (retainedTripleCompress (S := S) hG Z A).val μ x ∈ G.lie :=
  (piF1_mem_realForms (S := S) hG Z hA).2 μ x

/-- **The potential is real** at a form with values in `𝔤` at which the linearising step is real. -/
theorem tripleSetPotential_im {V : Config N (SequenceAverages.N0 S)} (hV : HasRealAverages (S := S) G Z V) {J : Form1 N (SequenceAverages.N0 S)} (hJ : ∀ μ x, (J μ x).conjTranspose = J μ x)
    {op : RetainedTripleSetOperators (S := S) hG Z} (hop : WalkFamilies.AreTripleOpsReal (S := S) hG op)
    (D : Form1 N (SequenceAverages.N0 S) → (retainedTripleSetRows (S := S) Z → Matrix (Fin N) (Fin N) ℂ)) {A : Form1 N (SequenceAverages.N0 S)} (hA : ∀ μ x, A μ x ∈ G.lie)
    (hD : ∀ c, D A c ∈ G.lie) : (retainedTripleSetPotential hG Z V J op D A).im = 0 := by
  obtain ⟨v, hv⟩ : ∃ v, v = retainedTripleSetLift hG Z op (D A) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = retainedTripleSetLift hG Z op (D A - retainedTripleSetQuadratic Z V A A) := ⟨_, rfl⟩
  have hvR : ∀ μ x, v μ x ∈ G.lie := fun μ x ↦ hv ▸ tripleSetLift_mem_lie hop hD μ x
  have hwR : ∀ μ x, w μ x ∈ G.lie := fun μ x ↦ hw ▸ tripleSetLift_mem_lie hop (fun c ↦ (GaugeGroup.lieSubmodule hG).sub_mem (hD c) (hV.second A A hA hA c)) μ x
  have hTR : ∀ μ x, (A - v) μ x ∈ G.lie := fun μ x ↦ (GaugeGroup.lieSubmodule hG).sub_mem (hA μ x) (hvR μ x)
  have imHalf : ∀ z : ℂ, ((1 / 2 : ℂ) * z).im = (1 / 2 : ℝ) * z.im := fun z ↦ by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.im_ofReal_mul]
  have hV₀ : (V0 (aC S) hG V (A - v)).im = 0 := by
    change (action (expMul (aC S) (A - v) V) - action V - pairForm1 (aC S) (A - v) (current (aC S) hG V) -
      (1 / 2 : ℂ) * pairForm1 (aC S) (A - v) (hessLin (aC S) hG (aC_ne S) V (A - v))).im = 0
    rw [Complex.sub_im, Complex.sub_im, Complex.sub_im, RetainedVariational.action_im_zero_of_real S G (hV.gaugeField.expMul (a0 S) hTR),
      RetainedVariational.action_im_zero_of_real S G hV.gaugeField,
      retained_pair_hermitian_im (A - v) (current (aC S) hG V) (fun μ x ↦ (hTR μ x).1) (fun μ x ↦ (current_mem_lie hG (a0 S) hV.gaugeField μ x).1), imHalf,
      hess_pair_im hG hV.gaugeField hTR hTR]
    ring
  change (-pairForm1 (aC S) (retainedTripleSetLift hG Z op (D A - retainedTripleSetQuadratic Z V A A)) J -
    pairForm1 (aC S) A (hessLin (aC S) hG (aC_ne S) V (retainedTripleSetLift hG Z op (D A))) +
    (1 / 2 : ℂ) * pairForm1 (aC S) (retainedTripleSetLift hG Z op (D A)) (hessLin (aC S) hG (aC_ne S) V (retainedTripleSetLift hG Z op (D A))) +
    V0 (aC S) hG V (A - retainedTripleSetLift hG Z op (D A))).im = 0
  rw [← hv, ← hw, Complex.add_im, Complex.add_im, Complex.sub_im, Complex.neg_im, retained_pair_hermitian_im w J (fun μ x ↦ (hwR μ x).1) hJ, hess_pair_im hG hV.gaugeField hA hvR, imHalf,
    hess_pair_im hG hV.gaugeField hvR hvR, hV₀]
  ring

/-- **The quadratic operator is real**: its compression maps the forms with values in `𝔤` to themselves. -/
theorem tripleSetQuadratic_mem_lie {V : Config N (SequenceAverages.N0 S)} (hV : HasRealAverages (S := S) G Z V) {J : Form1 N (SequenceAverages.N0 S)}
    (hJ : ∀ μ x, (J μ x).conjTranspose = J μ x) {op : RetainedTripleSetOperators (S := S) hG Z} (hop : WalkFamilies.AreTripleOpsReal (S := S) hG op)
    {A : Form1 N (SequenceAverages.N0 S)} (hA : ∀ μ x, A μ x ∈ G.lie) :
    ∀ μ x, (retainedTripleCompress hG Z (retainedTripleSetQuadraticOperator hG Z V J op A)).val μ x ∈ G.lie := by
  refine lie_of_pair_real S hG (fun μ x ↦ retainedTripleFineSpace_mem_lie hG Z _ μ x) fun K hK ↦ ?_
  have hK' := retainedTripleCompress_mem_lie (S := S) hG Z hK
  obtain ⟨B, hB⟩ : ∃ B, B = (retainedTripleCompress (S := S) hG Z K).val := ⟨_, rfl⟩
  rw [← hB] at hK'
  have hmove : pairForm1 (aC S) (retainedTripleCompress hG Z (retainedTripleSetQuadraticOperator hG Z V J op A)).val K = pairForm1 (aC S) (retainedTripleSetQuadraticOperator hG Z V J op A) B := by
    rw [hB]
    exact CriticalSequence.piF1_symm hG (S.ef ⁻¹' Z) (aC S) (retainedTripleSetQuadraticOperator hG Z V J op A) K
  change (pairForm1 (aC S) (retainedTripleCompress hG Z (retainedTripleSetQuadraticOperator hG Z V J op A)).val K).im = 0
  have hpair : pairForm1 (aC S) (retainedTripleSetQuadraticOperator hG Z V J op A) B =
      (2 : ℂ)⁻¹ * (2 * pairForm1 (aC S) (retainedTripleSetLift hG Z op (retainedTripleSetQuadratic Z V A B)) J +
        2 * pairForm1 (aC S) (retainedTripleSetLift hG Z op (retainedTripleSetQuadratic Z V B A)) J) := by
    change pairForm1 (aC S) (symOp (pairForm1 (aC S)) (pairForm1_nondegenerate (a0_pos S)) _ A) B = _
    rw [symOp_spec]
    rfl
  have hreal : ∀ X Y : Form1 N (SequenceAverages.N0 S), (∀ μ x, X μ x ∈ G.lie) → (∀ μ x, Y μ x ∈ G.lie) →
      (pairForm1 (aC S) (retainedTripleSetLift hG Z op (retainedTripleSetQuadratic Z V X Y)) J).im = 0 := fun X Y hX hY ↦
    retained_pair_hermitian_im _ J (fun μ x ↦ (tripleSetLift_mem_lie hop (fun c ↦ hV.second X Y hX hY c) μ x).1) hJ
  rw [hmove, hpair, ← mul_add, inv_mul_cancel_left₀ two_ne_zero, Complex.add_im, hreal A B hA hK', hreal B A hK' hA, add_zero]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {q₀ : E} {V : E → Config N (SequenceAverages.N0 S)}
  {s : E → Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)} {op : E → RetainedTripleSetOperators (S := S) hG Z}
  {β B θ γ c₄ κ κ' a₅ C₇ : ℝ} {D : E × retainedTripleFineSpace (S := S) hG Z → (retainedTripleSetRows (S := S) Z → Matrix (Fin N) (Fin N) ℂ)}

/-- **The gradient of the potential is real** on the ball `‖X‖ < a₃`. -/
theorem tripleSetGradient_mem_lie (hFP : RetainedTripleSetFixedPointsAtD hG Z q₀ V s op β B θ γ c₄ κ κ' a₅ C₇ D) (hV : HasRealAverages (S := S) G Z (V q₀))
    (hop : WalkFamilies.AreTripleOpsReal (S := S) hG (op q₀)) {J : Form1 N (SequenceAverages.N0 S)} (hJ : ∀ μ x, (J μ x).conjTranspose = J μ x) {X : retainedTripleFineSpace (S := S) hG Z}
    (hX : landauValueNorm (S := S) (fun _ ↦ 1) (-1) X.val < retainedLinearisingRadius S.L c₄ κ κ' B) (hreal : ∀ μ x, X.val μ x ∈ G.lie) :
    ∀ μ x, (retainedTripleSetGradient hG Z (V q₀) J (op q₀)
      (fun Y ↦ tripleDcan hG Z (V q₀) (op q₀) (retainedLinearisingRadius S.L c₄ κ κ' B) (retainedTripleCompress hG Z Y)) X).val μ x ∈ G.lie := by
  have ha₃ : 0 < retainedLinearisingRadius S.L c₄ κ κ' B := lt_of_le_of_lt (by rw [← retainedLinearisingFineScale_norm]; exact norm_nonneg _) hX
  obtain ⟨Dc, hDc⟩ : ∃ Dc : Form1 N (SequenceAverages.N0 S) → (retainedTripleSetRows (S := S) Z → Matrix (Fin N) (Fin N) ℂ),
    Dc = fun Y ↦ tripleDcan hG Z (V q₀) (op q₀) (retainedLinearisingRadius S.L c₄ κ κ' B) (retainedTripleCompress hG Z Y) := ⟨_, rfl⟩
  rw [← hDc]
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : lieForms (n := SequenceAverages.N0 S) hG, A₀ = ⟨X.val, retainedTripleFineSpace_mem_lie hG Z X⟩ := ⟨_, rfl⟩
  have hproj : retainedLieProjection hG X.val = A₀ := by
    rw [hA₀]
    refine Subtype.ext (funext fun μ ↦ funext fun x ↦ ?_)
    change piF1 hG (Set.univ : Set (Site (SequenceAverages.N0 S))) X.val μ x = X.val μ x
    rw [piF1_univ_apply S]
    exact RelativeAverage.piProj_self hG (GaugeGroup.lie_subset_lieC (hreal μ x))
  have hval : A₀.val = X.val := by rw [hA₀]
  have hcomp : retainedTripleCompress hG Z A₀.val = X := by rw [hval, retainedTripleCompress_self]
  have hDan : AnalyticAt ℂ Dc A₀.val := by
    have h₁ : AnalyticAt ℂ D (q₀, X) := by
      have h := hFP
      unfold RetainedTripleSetFixedPointsAtD RetainedTripleFixedPointsForAtD at h
      exact (h.1 X hX.le).1
    have h₂ : AnalyticAt ℂ (fun Y : Form1 N (SequenceAverages.N0 S) ↦ (q₀, retainedTripleCompress (S := S) hG Z Y)) A₀.val :=
      analyticAt_const.prod ((LinearMap.toContinuousLinearMap (retainedTripleCompress (S := S) hG Z)).analyticAt A₀.val)
    have h₃ : AnalyticAt ℂ (fun Y : Form1 N (SequenceAverages.N0 S) ↦ D (q₀, retainedTripleCompress (S := S) hG Z Y)) A₀.val :=
      h₁.comp_of_eq (g := D) (f := fun Y : Form1 N (SequenceAverages.N0 S) ↦ (q₀, retainedTripleCompress (S := S) hG Z Y)) h₂ (by rw [hcomp])
    rw [hDc]
    exact h₃.congr (tripleDcan_germ_base hFP (by rw [hcomp]; exact hX))
  have hpot := retainedTripleSet_potential_analytic hG Z (V q₀) J (op q₀) Dc A₀ hDan
  refine retainedTripleCompress_mem_lie (S := S) hG Z ?_
  rw [hproj]
  refine retainedPotentialGradient_real_of_lines hG hpot fun K hK ↦ ?_
  have hcont : Continuous fun t : ℝ ↦ landauValueNorm (S := S) (fun _ ↦ 1) (-1) (retainedTripleCompress (S := S) hG Z (A₀ + (t : ℂ) • K).val).val := by
    have h₁ : Continuous fun t : ℝ ↦ (A₀ + (t : ℂ) • K).val := continuous_subtype_val.comp (continuous_const.add (Complex.continuous_ofReal.smul continuous_const))
    exact ((continuous_landauValueNorm (S := S) (fun _ ↦ 1) (-1)).comp (continuous_retainedTripleCompress (S := S) (hG := hG) (Z := Z))).comp h₁
  have hev : ∀ᶠ t : ℝ in 𝓝 0, landauValueNorm (S := S) (fun _ ↦ 1) (-1) (retainedTripleCompress (S := S) hG Z (A₀ + (t : ℂ) • K).val).val < retainedLinearisingRadius S.L c₄ κ κ' B :=
    hcont.continuousAt.eventually_lt continuousAt_const (by rw [Complex.ofReal_zero, zero_smul, add_zero, hcomp]; exact hX)
  refine hev.mono fun t ht ↦ ?_
  have hW : ∀ μ x, (A₀ + (t : ℂ) • K).val μ x ∈ G.lie := fun μ x ↦ by
    have h₁ : A₀.val μ x ∈ G.lie := by rw [hval]; exact hreal μ x
    exact hG.add_mem _ h₁ _ (G.smul_mem_lie (hK μ x) t)
  refine tripleSetPotential_im hV hJ hop Dc hW fun c ↦ ?_
  rw [hDc]
  exact tripleDcan_mem_lie hFP ha₃ hV hop ht.le (retainedTripleCompress_mem_lie (S := S) hG Z hW) c

/-- **The fixed point is real** for real data. -/
theorem tripleFcan_mem_lie (hFP : RetainedTripleSetFixedPointsAtD hG Z q₀ V s op β B θ γ c₄ κ κ' a₅ C₇ D) (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ retainedLinearisingRadius S.L c₄ κ κ' B)
    (hV : HasRealAverages (S := S) G Z (V q₀)) (hop : WalkFamilies.AreTripleOpsReal (S := S) hG (op q₀))
    (hJ : ∀ μ x, (retainedTripleSource (V q₀) (s q₀) μ x).conjTranspose = retainedTripleSource (V q₀) (s q₀) μ x) {Abar f : retainedTripleFineSpace (S := S) hG Z}
    (hAbar : landauFieldNorm (V q₀) (fun _ ↦ 1) Abar.val ≤ a₅) (hf : landauFieldNorm (V q₀) (fun _ ↦ 1) f.val ≤ a₅ / 4) (hAbarR : ∀ μ x, Abar.val μ x ∈ G.lie)
    (hfR : ∀ μ x, f.val μ x ∈ G.lie) :
    (∀ μ x, (tripleFcan hG Z (V q₀) (s q₀) (op q₀) (retainedLinearisingRadius S.L c₄ κ κ' B) a₅ Abar f).val μ x ∈ G.lie) ∧
      landauFieldNorm (V q₀) (fun _ ↦ 1) (tripleFcan hG Z (V q₀) (s q₀) (op q₀) (retainedLinearisingRadius S.L c₄ κ κ' B) a₅ Abar f).val ≤ a₅ := by
  have hsum : ∀ A : retainedTripleFineSpace (S := S) hG Z, landauFieldNorm (V q₀) (fun _ ↦ 1) A.val ≤ a₅ →
      landauValueNorm (S := S) (fun _ ↦ 1) (-1) (A + Abar).val < retainedLinearisingRadius S.L c₄ κ κ' B := fun A hA ↦ by
    have h₁ := u_le_landauFieldNorm (V q₀) (A.val + Abar.val)
    have h₂ := landauFieldNorm_add_le (V q₀) (fun _ ↦ 1) (fun _ ↦ zero_le_one) A.val Abar.val
    have h₃ : landauValueNorm (S := S) (fun _ ↦ 1) (-1) (A.val + Abar.val) < retainedLinearisingRadius S.L c₄ κ κ' B := by linarith only [h₁, h₂, hA, hAbar, h4, ha₅]
    exact h₃
  obtain ⟨T, hT⟩ : ∃ T : retainedTripleFineSpace (S := S) hG Z → retainedTripleFineSpace (S := S) hG Z,
    T = tripleFixedMapCan hG Z (V q₀) (s q₀) (op q₀) (retainedLinearisingRadius S.L c₄ κ κ' B) Abar f := ⟨_, rfl⟩
  have hconv : ∀ A : retainedTripleFineSpace (S := S) hG Z, landauFieldNorm (V q₀) (fun _ ↦ 1) A.val ≤ a₅ →
      -f + (op q₀).green (retainedTripleCompress hG Z (retainedTripleSetQuadraticOperator hG Z (V q₀) (retainedTripleSource (V q₀) (s q₀)) (op q₀) Abar.val)) -
        (op q₀).green (retainedTripleSetGradient hG Z (V q₀) (retainedTripleSource (V q₀) (s q₀)) (op q₀) (fun X ↦ D (q₀, retainedTripleCompress hG Z X)) (A + Abar)) = T A := fun A hA ↦ by
    rw [hT]
    exact tripleFixedMapCan_eq_of_germ (tripleDcan_germ_base hFP (by rw [retainedTripleCompress_self]; exact hsum A hA))
  have hFP' := hFP
  unfold RetainedTripleSetFixedPointsAtD RetainedTripleFixedPointsForAtD at hFP'
  obtain ⟨-, g, -, F, hF, -⟩ := hFP'
  obtain ⟨hball, hcontr, hFb, hFfix, -⟩ := hF Abar f hAbar hf
  have hball' : ∀ A : retainedTripleFineSpace (S := S) hG Z, landauFieldNorm (V q₀) (fun _ ↦ 1) A.val ≤ a₅ → landauFieldNorm (V q₀) (fun _ ↦ 1) (T A).val ≤ a₅ := fun A hA ↦ by
    rw [← hconv A hA]
    exact hball A hA
  have hfix' : T (F (q₀, Abar, f)) = F (q₀, Abar, f) := (hconv _ hFb).symm.trans hFfix
  have hcontr' : ∀ A : retainedTripleFineSpace (S := S) hG Z, landauFieldNorm (V q₀) (fun _ ↦ 1) A.val ≤ a₅ →
      landauFieldNorm (V q₀) (fun _ ↦ 1) (T A - F (q₀, Abar, f)).val ≤ 1 / 2 * landauFieldNorm (V q₀) (fun _ ↦ 1) (A - F (q₀, Abar, f)).val := fun A hA ↦ by
    have h := hcontr A (F (q₀, Abar, f)) hA hFb
    beta_reduce at h
    rw [hconv A hA, hconv _ hFb, hfix'] at h
    exact h
  have hcan : tripleFcan hG Z (V q₀) (s q₀) (op q₀) (retainedLinearisingRadius S.L c₄ κ κ' B) a₅ Abar f = F (q₀, Abar, f) :=
    tripleFcan_eq_of hFP ha₅ h4 hAbar hf (F (q₀, Abar, f)) hFb (by rw [hT] at hfix'; exact hfix')
  have hTR : ∀ A : retainedTripleFineSpace (S := S) hG Z, landauFieldNorm (V q₀) (fun _ ↦ 1) A.val ≤ a₅ → (∀ μ x, A.val μ x ∈ G.lie) → ∀ μ x, (T A).val μ x ∈ G.lie := fun A hA hAR μ x ↦ by
    have h₁ := hop.green _ (tripleSetQuadratic_mem_lie hV hJ hop hAbarR) μ x
    have h₂ := hop.green _ (tripleSetGradient_mem_lie hFP hV hop hJ (X := A + Abar) (hsum A hA) (fun μ x ↦ hG.add_mem _ (hAR μ x) _ (hAbarR μ x))) μ x
    rw [hT]
    exact (GaugeGroup.lieSubmodule hG).sub_mem (hG.add_mem _ (G.neg_mem_lie (hfR μ x)) _ h₁) h₂
  rw [hcan]
  refine ⟨?_, hFb⟩
  obtain ⟨C, hC, hctl⟩ := landauFieldNorm_controls (S := S) (V q₀) (fun _ ↦ 1) (fun _ ↦ one_pos)
  have hK : IsClosed {A : retainedTripleFineSpace (S := S) hG Z | ∀ μ x, A.val μ x ∈ G.lie} := by
    have hev : ∀ μ x, Continuous fun A : retainedTripleFineSpace (S := S) hG Z ↦ A.val μ x := fun μ x ↦ by
      have h : Continuous fun A : Form1 N (SequenceAverages.N0 S) ↦ A μ x := (continuous_apply x).comp (continuous_apply μ)
      exact h.comp continuous_subtype_val
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun μ ↦ isClosed_iInter fun x ↦ hG.isClosed_lie.preimage (hev μ x)
  refine mem_of_halving (K := {A : retainedTripleFineSpace (S := S) hG Z | ∀ μ x, A.val μ x ∈ G.lie}) hK (T := T) (x := F (q₀, Abar, f))
    (q := fun A ↦ landauFieldNorm (V q₀) (fun _ ↦ 1) A.val) (C := C) hC (fun A ↦ hctl A.val)
    (P := fun A ↦ (∀ μ x, A.val μ x ∈ G.lie) ∧ landauFieldNorm (V q₀) (fun _ ↦ 1) A.val ≤ a₅) ⟨fun _ _ ↦ G.zero_mem_lie, ?_⟩
    (fun A hA ↦ ⟨⟨hTR A hA.2 hA.1, hball' A hA.2⟩, hcontr' A hA.2⟩) (fun A hA ↦ hA.1)
  exact (WalkFamilies.landauFieldNorm_zero' (S := S) (V q₀)).le.trans ha₅.le

/-- **The solution is real** for data and a form with values in `𝔤` (Core, `prop:triple-set`, "real"). -/
theorem tripleSolCan_mem_lie (hFP : RetainedTripleSetFixedPointsAtD hG Z q₀ V s op β B θ γ c₄ κ κ' a₅ C₇ D) (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ retainedLinearisingRadius S.L c₄ κ κ' B)
    (hV : HasRealAverages (S := S) G Z (V q₀)) (hop : WalkFamilies.AreTripleOpsReal (S := S) hG (op q₀))
    (hJ : ∀ μ x, (retainedTripleSource (V q₀) (s q₀) μ x).conjTranspose = retainedTripleSource (V q₀) (s q₀) μ x)
    {ν : retainedTripleSetRows (S := S) Z → Matrix (Fin N) (Fin N) ℂ} {f : retainedTripleFineSpace (S := S) hG Z} (hν : landauFieldNorm (V q₀) (fun _ ↦ 1) ((op q₀).H₀ ν).val ≤ a₅)
    (hf : landauFieldNorm (V q₀) (fun _ ↦ 1) f.val ≤ a₅ / 4) (hνR : ∀ c, ν c ∈ G.lie) (hfR : ∀ μ x, f.val μ x ∈ G.lie) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    (tripleSolCan hG Z (V q₀) (s q₀) (op q₀) (retainedLinearisingRadius S.L c₄ κ κ' B) a₅ ν f).val μ x ∈ G.lie := by
  have hBR := hop.H₀ ν hνR
  obtain ⟨hFR, hFb⟩ := tripleFcan_mem_lie hFP ha₅ h4 hV hop hJ hν hf hBR hfR
  obtain ⟨A, hA⟩ : ∃ A, A = tripleFcan hG Z (V q₀) (s q₀) (op q₀) (retainedLinearisingRadius S.L c₄ κ κ' B) a₅ ((op q₀).H₀ ν) f + (op q₀).H₀ ν := ⟨_, rfl⟩
  have hAR : ∀ μ x, A.val μ x ∈ G.lie := fun μ x ↦ by rw [hA]; exact hG.add_mem _ (hFR μ x) _ (hBR μ x)
  have hAu : landauValueNorm (S := S) (fun _ ↦ 1) (-1) A.val ≤ retainedLinearisingRadius S.L c₄ κ κ' B := by
    have h₁ := u_le_landauFieldNorm (V q₀) A.val
    have h₂ : landauFieldNorm (V q₀) (fun _ ↦ 1) A.val ≤ a₅ + a₅ := by
      rw [hA]
      exact (landauFieldNorm_add_le (V q₀) (fun _ ↦ 1) (fun _ ↦ zero_le_one) _ _).trans (add_le_add hFb hν)
    linarith only [h₁, h₂, h4, ha₅]
  have hD := tripleDcan_mem_lie hFP (by linarith only [h4, ha₅]) hV hop hAu hAR
  unfold tripleSolCan
  dsimp only
  rw [← hA, retainedTripleCompress_self]
  exact (GaugeGroup.lieSubmodule hG).sub_mem (hAR μ x) (hop.H _ hD μ x)

end CoreLean.WalkLocal

end

end
