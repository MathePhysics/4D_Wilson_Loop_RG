import CoreLean.PairQuadraticProbeLevels
import CoreLean.PropagatorsCorWideAverages

/-! Joint analyticity of the layer remainder and its quadratic coefficient. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages
  RelativeAverage RegularAverages LocalLevels PairConcrete SFAnalytic
  SFBounds BlockFormDirichlet.LayerBump
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

section Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {h m k : ℕ}

open scoped Classical in
set_option maxHeartbeats 3100000 in
-- At each level use the analytic family restricted to the next averaging box.
/-- The layer recursion is jointly analytic at a zero probe when its
background links are analytic and its averaging cone has good logarithms. -/
theorem Bseq_joint_analyticAt (U : E → Config N (nn h m k 0)) {p₀ : E}
    (hU : ∀ i x, AnalyticAt ℂ (fun p => (U p i x : Mat)) p₀)
    (hn : ∀ l, 4 * h + 4 ≤ nn h m k l) :
    ∀ j ≤ k, ∀ i x, SFCov.QGood1 h m k (U p₀) j i x →
      AnalyticAt ℂ (fun q : E × Form1 N (nn h m k 0) =>
        Bseq h m k (fun _ => True) logM (U q.1) q.2 j i x) (p₀, 0)
  | 0, _ => fun i x _ => by
      let hEval : (Form1 N (nn h m k 0)) →L[ℂ] Mat :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site (nn h m k 0) => Mat) x).comp
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Site (nn h m k 0) → Mat) i)
      change AnalyticAt ℂ (fun q : E × Form1 N (nn h m k 0) => q.2 i x) (p₀, 0)
      exact (hEval.comp (ContinuousLinearMap.snd ℂ E (Form1 N (nn h m k 0)))).analyticAt (p₀, 0)
  | j + 1, hj => fun i x hGood => by
      obtain ⟨hg, hg', hl, hrec⟩ := hGood
      have h42 : 4 * h + 2 ≤ nn h m k j := (by omega : 4 * h + 2 ≤ 4 * h + 4).trans (hn j)
      let V (p : E) := Mpow h m k (fun _ => True) logM (U p) j
      let y := up h m k j x
      let W (p : E) := boxCfg h (V p) y i
      let B (q : E × Form1 N (nn h m k 0)) :=
        restrictF (Bseq h m k (fun _ => True) logM (U q.1) q.2 j) (InBoxB y h i)
      have he (q : E × Form1 N (nn h m k 0)) :
          Bseq h m k (fun _ => True) logM (U q.1) q.2 (j + 1) i x =
            relLog (W q.1) (B q) y i h := by
        change relLog (V q.1) (Bseq h m k (fun _ => True) logM (U q.1) q.2 j) y i h = _
        rw [relLog_restrict h42]
        exact congrFun (relLog_fun_local h42 (boxCfg_eq h (V q.1) y i)) _
      have hW : ∀ ν z, AnalyticAt ℂ (fun p => (W p ν z : Mat)) p₀ :=
        boxCfg_analyticAt h V y i fun ν z hz => Mpow_analyticAt U hU hn j (by omega) ν z (hrec ν z hz)
      have hbg : GoodAt (W p₀) y h := (goodAt_local h42
        fun ν z hz hz' => boxCfg_eq h (V p₀) y i ν z (Or.inl hz) (Or.inl hz')).1 hg
      have hbg' : GoodAt (W p₀) (cPlus y i h) h :=
        (goodAt_local h42 fun ν z hz hz' =>
          boxCfg_eq h (V p₀) y i ν z (Or.inr (bp_of_bm_plus h42 hz))
            (Or.inr (bp_of_bm_plus h42 hz'))).1 hg'
      have hbl : LoopsGood (W p₀) y i h := (loopsGood_local h42 (boxCfg_eq h (V p₀) y i)).1 hl
      have hB : AnalyticAt ℂ B (p₀, 0) := by
        refine analyticAt_pi_iff.2 fun ν => analyticAt_pi_iff.2 fun z => ?_
        simp only [B, restrictF]
        split_ifs with hz
        · exact Bseq_joint_analyticAt U hU hn j (by omega) ν z (hrec ν z hz)
        · exact analyticAt_const
      have hB₀ : B (p₀, 0) = 0 := by
        rw [show B (p₀, 0) = restrictF
          (Bseq h m k (fun _ => True) logM (U p₀) 0 j) (InBoxB y h i) from rfl,
          RemainderLink.Bseq_zero]
        funext ν z
        simp [restrictF]
      exact ((relLog_pair_analyticAt W hW hbg hbg' hbl).comp_of_eq
        (analyticAt_fst.prod hB) (by simp only [hB₀])).congr
        (Filter.Eventually.of_forall fun q => (he q).symm)

variable {S : SeqDom}
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

/-- The physical layer remainder is jointly analytic in the background
and the probe at every good layer chart. -/
theorem remMap_joint_analyticAt (U : E → Config N (SequenceAverages.N0 S)) {p₀ : E}
    (hU : ∀ i x, AnalyticAt ℂ (fun p => (U p i x : Mat)) p₀)
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (c : LBond S)
    (hGood : SFCov.QGood1 (hS S) S.mT S.k (U p₀) c.scale c.1.2.2
      (crd S c.scale c.1.2.1)) :
    AnalyticAt ℂ (fun q : E × Forms =>
      remMap S (fun _ => True) logM (U q.1) c q.2) (p₀, 0) := by
  have h := Bseq_joint_analyticAt U hU hn c.scale c.property.1 c.1.2.2 _ hGood
  exact h.comp_of_eq (analyticAt_fst.prod (analyticAt_snd.fun_const_smul (c := aC S)))
    (by simp)

/-- Taking a derivative in the second argument preserves joint holomorphy. -/
theorem partial_fderiv_joint_analyticAt {F H : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup H] [NormedSpace ℂ H]
    [CompleteSpace H] {f : E × F → H} {p₀ : E} {b₀ : F} (hf : AnalyticAt ℂ f (p₀, b₀)) :
    AnalyticAt ℂ (fun q : E × F => fderiv ℂ (fun b => f (q.1, b)) q.2) (p₀, b₀) := by
  let I := ContinuousLinearMap.inr ℂ E F
  have h := (((ContinuousLinearMap.compL ℂ F (E × F) H).flip I).analyticAt _).comp_of_eq hf.fderiv rfl
  refine h.congr ?_
  filter_upwards [hf.eventually_analyticAt] with q hq
  have h1 : HasFDerivAt (fun b : F => (q.1, b)) I q.2 := by
    simpa [I] using (I.hasFDerivAt (x := q.2)).const_add (q.1, (0 : F))
  exact ((hq.differentiableAt.hasFDerivAt.comp q.2 h1).fderiv).symm

/-- Taking the two probe derivatives preserves analyticity in the
background. -/
theorem C2_background_analyticAt (U : E → Config N (SequenceAverages.N0 S)) {p₀ : E}
    (hU : ∀ i x, AnalyticAt ℂ (fun p => (U p i x : Mat)) p₀)
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (c : LBond S)
    (hGood : SFCov.QGood1 (hS S) S.mT S.k (U p₀) c.scale c.1.2.2
      (crd S c.scale c.1.2.1)) (A B : Forms) :
    AnalyticAt ℂ (fun p => C2 S (fun _ => True) logM (U p) A B c) p₀ := by
  let f (q : E × Forms) := remMap S (fun _ => True) logM (U q.1) c q.2
  have hf : AnalyticAt ℂ f (p₀, 0) := remMap_joint_analyticAt U hU hn c hGood
  let D (q : E × Forms) := fderiv ℂ (fun b => f (q.1, b)) q.2
  have hD : AnalyticAt ℂ D (p₀, 0) := partial_fderiv_joint_analyticAt hf
  have h2 := analyticAt_partial_fderiv D hD
  have hA := clm_apply_analyticAt h2 (analyticAt_const (v := A))
  have hB := clm_apply_analyticAt hA (analyticAt_const (v := B))
  exact hB.fun_const_smul

end Family

/-- The actual quadratic coefficient on the wide background field. -/
theorem C2_background_analyticAt_of_wide_regular (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → 21 * S.L ≤ S.R →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))}, WideDom S (S.ef ⁻¹' ΩD) →
      ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
        LatticeKappa.IsGField G U →
        S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
      ∀ (X : Form1 N (SequenceAverages.N0 S)) (α₁ : ℝ), 0 ≤ α₁ →
        RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α₁ →
        (S.L : ℝ)^S.mM * α₀ + α₁ ≤ a →
      let V (p : Form1 N (SequenceAverages.N0 S)) := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) p)
      ∀ (A B : Form1 N (SequenceAverages.N0 S)) (c : LBond S),
        AnalyticAt ℂ (fun p => C2 S (fun _ => True) logM (V p) A B c) X := by
  obtain ⟨a, ha, hGood⟩ := Qseq_analyticAt_and_good_of_wide_regular G hGc L hL
  refine ⟨a, ha, ?_⟩
  intro S hSL hR hn ΩD hWide U α₀ hα₀ hU hReg X α₁ hα₁ hX hSmall V A B c
  exact C2_background_analyticAt V (truncated_moveC_analyticAt S (S.ef ⁻¹' ΩD) U X)
    hn c ((hGood S hSL hR hn hWide U α₀ hα₀ hU hReg X α₁ hα₁ hX hSmall).1 c) A B

end

end CoreLean.WalkLocal
