module

public import CoreLean.LocalLevels
public import CoreLean.QLie
public import CoreLean.RetainedLandauOperatorsRealQuadratic
public import CoreLean.RetainedLandauOperatorsRealRays
public import CoreLean.RetainedTripleSetStatement
public import CoreLean.WilsonLoop.GaugeGroup.LieSubspace
public import CoreLean.WilsonLoop.GaugeGroup.Logarithm

/-!
# The averages of the layers are real near a real gauge field

Core, `lem:real-walk-families` and `prop:parameter-field`, "real": near a gauge field `V` the logarithmic averages `A ↦ B^{(j)}(c)` of `e^{ia₀A}V` at the rows `c` of a set are holomorphic at `0`, with the linear part `a_c(QA)(c)`, and they map the real multiples near `0` of a form with values in `𝔤` to `𝔤`, if the cone conditions hold at these rows. So their remainder maps every small form with values in `𝔤` to `𝔤`.

* `WalkLocal.HasRealAverages`: these properties at a gauge field, for the rows of a set.
* `WalkLocal.hasRealAverages_of_QGoodLie`: **they hold under the cone conditions at the rows of the set**.
* `WalkLocal.mem_lie_of_line`: reality along a line, by analytic continuation.
* `WalkLocal.HasRealAverages.eventually_remainder_mem_lie`: **the remainder is real near `0`**.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete SFBounds MultiscaleAverages RelativeAverage LocalLevels BlockHolonomies BlockFormDirichlet Filter Topology

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

/-- **The averages of the rows of a set are holomorphic and real near a gauge field** `V`. -/
structure HasRealAverages (G : GaugeGroup N) (Z : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) : Prop where
  /-- The configuration is a gauge field. -/
  gaugeField : LatticeKappa.IsGField G V
  /-- The logarithmic averages are holomorphic at `0`. -/
  analytic : ∀ c : retainedTripleSetRows (S := S) Z, AnalyticAt ℂ (remMap S (fun _ ↦ True) (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) V c.val) 0
  /-- Their remainders have derivative `0` at `0`. -/
  deriv : ∀ c : retainedTripleSetRows (S := S) Z, HasFDerivAt (RemainderLink.Cseq S (fun _ ↦ True) (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) V c.val) (0 : Form1 N (SequenceAverages.N0 S) →L[ℂ] Matrix (Fin N) (Fin N) ℂ) 0
  /-- The linear averages are real. -/
  linear : ∀ A : Form1 N (SequenceAverages.N0 S), (∀ μ x, A μ x ∈ G.lie) → ∀ c : retainedTripleSetRows (S := S) Z, Qseq S (fun _ ↦ True) (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) V A c.val ∈ G.lie
  /-- The logarithmic averages are real near `0` on every real line. -/
  ray : ∀ (c : retainedTripleSetRows (S := S) Z) (A : Form1 N (SequenceAverages.N0 S)), (∀ μ x, A μ x ∈ G.lie) →
    ∀ᶠ t : ℝ in 𝓝 0, remMap S (fun _ ↦ True) (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) V c.val ((t : ℂ) • A) ∈ G.lie
  /-- The quadratic averages are real. -/
  second : ∀ A B : Form1 N (SequenceAverages.N0 S), (∀ μ x, A μ x ∈ G.lie) → (∀ μ x, B μ x ∈ G.lie) →
    ∀ c : retainedTripleSetRows (S := S) Z, C2 S (fun _ ↦ True) (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) V A B c.val ∈ G.lie

omit [NeZero N] in
/-- A logarithmic average is holomorphic at `0`, with the linear average as its derivative, under the cone condition at its bond. -/
theorem remMap_at_zero_of_QGood1 (V : Config N (SequenceAverages.N0 S)) (c : LBond S) (hgood : SFCov.QGood1 (hS S) S.mT S.k V c.scale c.1.2.2 (crd S c.scale c.1.2.1)) :
    AnalyticAt ℂ (remMap S (fun _ ↦ True) (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) V c) 0 ∧
      HasFDerivAt (remMap S (fun _ ↦ True) (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) V c) (RemainderLink.Lseq S (fun _ ↦ True) (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) V c) 0 := by
  obtain ⟨R, hR⟩ : ∃ R : ∀ l, Set (Fin 4 × Site (nn (hS S) S.mT S.k l)), R = fun l ↦ {p | SFCov.QGood1 (hS S) S.mT S.k V l p.1 p.2} := ⟨_, rfl⟩
  have hclosed : ConeClosed (hS S) S.mT S.k R c.scale := by
    rw [hR]
    exact fun _ _ _ _ hy ρ z h₁ h₂ ↦ hy.2.2.2 ρ z ⟨h₁, h₂⟩
  have hlocal : ∀ l < c.scale, ∀ μ y, (μ, y) ∈ R (l + 1) →
      AnAt (Mpow (hS S) S.mT S.k (fun _ ↦ True) (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) V l) (up (hS S) S.mT S.k l y) μ (hS S) := by
    rw [hR]
    exact fun _ _ _ _ hy ↦ RelativeAverage.relLog_analyticAt hy.1 hy.2.1 hy.2.2.1
  have htop : (c.1.2.2, crd S c.scale c.1.2.1) ∈ R c.scale := by rw [hR]; exact hgood
  have hB : AnalyticAt ℂ (fun A : Form1 N (SequenceAverages.N0 S) ↦ Bseq (hS S) S.mT S.k (fun _ ↦ True) (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) V A c.scale c.1.2.2 (crd S c.scale c.1.2.1)) 0 :=
    Bseq_comp_analyticAt (hS S) S.mT S.k (fun _ ↦ True) (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) V R c.scale c.property.1 hclosed hlocal c.scale le_rfl c.1.2.2 (crd S c.scale c.1.2.1) htop
  have hscale : AnalyticAt ℂ (fun A : Form1 N (SequenceAverages.N0 S) ↦ aC S • A) 0 := analyticAt_id.fun_const_smul
  have hBD := Bseq_comp_hasFDerivAt (hS S) S.mT S.k (fun _ ↦ True) (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) V R c.scale c.property.1 hclosed hlocal c.scale le_rfl c.1.2.2 (crd S c.scale c.1.2.1) htop
  have hSD : HasFDerivAt (fun A : Form1 N (SequenceAverages.N0 S) ↦ aC S • A) (aC S • ContinuousLinearMap.id ℂ (Form1 N (SequenceAverages.N0 S))) 0 := (aC S • ContinuousLinearMap.id ℂ (Form1 N (SequenceAverages.N0 S))).hasFDerivAt
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = (((((2 * hS S + 1 : ℕ) : ℂ)) ^ c.scale • (LinearMap.proj (crd S c.scale c.1.2.1) ∘ₗ LinearMap.proj c.1.2.2 ∘ₗ
      Qcomp (hS S) S.mT S.k (fun _ ↦ True) (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) V c.scale)).toContinuousLinearMap : Form1 N (SequenceAverages.N0 S) →L[ℂ] Matrix (Fin N) (Fin N) ℂ) := ⟨_, rfl⟩
  have hBD' : HasFDerivAt (fun A : Form1 N (SequenceAverages.N0 S) ↦ Bseq (hS S) S.mT S.k (fun _ ↦ True) (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) V A c.scale c.1.2.2 (crd S c.scale c.1.2.1))
      Λ (aC S • (0 : Form1 N (SequenceAverages.N0 S))) := by
    rw [smul_zero, hΛ]
    exact hBD
  refine ⟨hB.comp_of_eq hscale (smul_zero _), (hBD'.comp 0 hSD).congr_fderiv ?_⟩
  rw [hΛ]
  refine ContinuousLinearMap.ext fun A ↦ ?_
  change ((((2 * hS S + 1 : ℕ) : ℂ)) ^ c.scale • Qcomp (hS S) S.mT S.k (fun _ ↦ True) (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) V c.scale (aC S • A)) c.1.2.2 (crd S c.scale c.1.2.1) =
    (c.ac : ℂ) • Qcomp (hS S) S.mT S.k (fun _ ↦ True) (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) V c.scale A c.1.2.2 (crd S c.scale c.1.2.1)
  rw [map_smul, smul_smul, Pi.smul_apply, Pi.smul_apply, RemainderLink.ac_eq]
  rfl

/-- **A gauge field has real averages on the rows of a set** if the two cone conditions hold at these rows: the analytic one and the real one. -/
theorem hasRealAverages_of_QGoodLie [CompactSpace G.carrier] (hG : G.LieInput) (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) {Z : Set (Tor (ellT S.L S.mT))} {V : Config N (SequenceAverages.N0 S)}
    (hV : LatticeKappa.IsGField G V) (hgood : ∀ c : retainedTripleSetRows (S := S) Z, SFCov.QGood1 (hS S) S.mT S.k V c.val.scale c.val.1.2.2 (crd S c.val.scale c.val.1.2.1))
    (hlie : ∀ c : retainedTripleSetRows (S := S) Z, QLie.QGoodLie G (hS S) S.mT S.k V c.val.scale c.val.1.2.2 (crd S c.val.scale c.val.1.2.1)) : HasRealAverages (S := S) G Z V where
  gaugeField := hV
  analytic c := (remMap_at_zero_of_QGood1 V c.val (hgood c)).1
  deriv c := by
    have h := (remMap_at_zero_of_QGood1 V c.val (hgood c)).2.fun_sub (RemainderLink.Lseq S (fun _ ↦ True) (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) V c.val).hasFDerivAt
    rw [sub_self] at h
    exact h
  linear A hA c := QLie.Qcomp_mem_lie hG G.isClosed_mats V hA c.val.scale c.val.property.1 c.val.1.2.2 (crd S c.val.scale c.val.1.2.1) (hlie c)
  ray c := retained_landau_remMap_lie_real_ray hG G.isClosed_mats V c.val hn (hgood c) (hlie c)
  second A B hA hB c := retained_landau_C2_mem_lie_of_real_rays hG G.isClosed_mats V c.val (remMap_at_zero_of_QGood1 V c.val (hgood c)).1
    (retained_landau_remMap_lie_real_ray hG G.isClosed_mats V c.val hn (hgood c) (hlie c)) A B hA hB

omit [NeZero N] in
/-- **Reality along a line**: a holomorphic function with values in `𝔤` at the real multiples near `0` of a point `A` has its value at `A` in `𝔤`, if it is holomorphic on the segment from `0` to `A`. -/
theorem mem_lie_of_line (hG : G.LieInput) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : E → Matrix (Fin N) (Fin N) ℂ} {A : E}
    (hg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → AnalyticAt ℂ g ((t : ℂ) • A)) (h₀ : ∀ᶠ t : ℝ in 𝓝 0, g ((t : ℂ) • A) ∈ G.lie) : g A ∈ G.lie := by
  by_contra hn
  have hn' : g A ∉ GaugeGroup.lieSubmodule hG := hn
  obtain ⟨f, hf, hP⟩ := Submodule.exists_le_ker_of_notMem hn'
  have ha : AnalyticOnNhd ℝ (fun t : ℝ ↦ f.toContinuousLinearMap (g ((t : ℂ) • A))) (Set.Icc 0 1) := fun t ht ↦ by
    have hline : AnalyticAt ℂ (fun z : ℂ ↦ z • A) (t : ℂ) := analyticAt_id.smul analyticAt_const
    have hz : AnalyticAt ℂ (fun z : ℂ ↦ g (z • A)) (t : ℂ) := (hg t ht.1 ht.2).comp_of_eq hline rfl
    have hr : AnalyticAt ℝ (fun t : ℝ ↦ g ((t : ℂ) • A)) t := hz.restrictScalars.comp (Complex.ofRealCLM.analyticAt t)
    exact (f.toContinuousLinearMap.analyticAt _).comp hr
  have h := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_Icc (0 : ℝ) 1).isPreconnected (Set.left_mem_Icc.2 zero_le_one)
    (h₀.mono fun t ht ↦ hP ht) (Set.right_mem_Icc.2 zero_le_one)
  have h' : f (g (((1 : ℝ) : ℂ) • A)) = 0 := h
  rw [Complex.ofReal_one, one_smul] at h'
  exact hf h'

omit [NeZero N] in
/-- **The remainder is real near `0`**: it maps every small form with values in `𝔤` to `𝔤`. -/
theorem HasRealAverages.eventually_remainder_mem_lie (hG : G.LieInput) {V : Config N (SequenceAverages.N0 S)} {Z : Set (Tor (ellT S.L S.mT))} (hV : HasRealAverages (S := S) G Z V) (c : retainedTripleSetRows (S := S) Z) :
    ∀ᶠ A : Form1 N (SequenceAverages.N0 S) in 𝓝 0, (∀ μ x, A μ x ∈ G.lie) →
      RemainderLink.Cseq S (fun _ ↦ True) (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) V c.val A ∈ G.lie := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hV.analytic c).eventually_analyticAt
  refine Metric.eventually_nhds_iff_ball.2 ⟨r, hr, fun A hA hreal ↦ ?_⟩
  have hrem : remMap S (fun _ ↦ True) (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) V c.val A ∈ G.lie := by
    refine mem_lie_of_line hG (fun t h₀ h₁ ↦ hball _ ?_) (hV.ray c A hreal)
    rw [mem_ball_zero_iff] at hA ⊢
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h₀]
    exact (mul_le_of_le_one_left (norm_nonneg A) h₁).trans_lt hA
  have hlin : RemainderLink.Lseq S (fun _ ↦ True) (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) V c.val A ∈ G.lie := by
    rw [RemainderLink.Lseq_apply]
    exact G.smul_mem_lie (hV.linear A hreal c) c.val.ac
  exact (GaugeGroup.lieSubmodule hG).sub_mem hrem hlin

end CoreLean.WalkLocal

end

end
