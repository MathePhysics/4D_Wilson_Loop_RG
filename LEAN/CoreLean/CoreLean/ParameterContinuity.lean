module

public import CoreLean.CauchyBanach
public import CoreLean.RealPoints
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Topology.UniformSpace.Ascoli

@[expose] public section

/-! `lem:parameter-continuity` of `BALABAN_CORE.tex`. Compactness in the pointwise topology,
equicontinuity, and the identity theorem give compact convergence. Cauchy's estimate gives
compact convergence of the iterated derivatives. -/

open Filter Metric Set Topology

namespace CoreLean
namespace ParameterContinuity

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

private theorem norm_fderiv_le_at_center {f : X → Y} {x : X} {r M : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball x r)) (hb : ∀ y ∈ ball x r, ‖f y‖ ≤ M) :
    ‖fderiv ℂ f x‖ ≤ 2 * M / r := by
  have hmove (z : X) (hz : z ∈ ball (0 : X) r) : x + z ∈ ball x r := by
    simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hz
  have ha : DifferentiableOn ℂ (fun z : X => x + z) (ball 0 r) :=
    ((differentiable_const x).add differentiable_id).differentiableOn
  have hh := CauchyBanach.norm_fderiv_le hr (hf.comp ha hmove) (fun z hz => hb _ (hmove z hz))
    (X := 0) (by simpa using div_nonneg hr.le (by norm_num : (0 : ℝ) ≤ 2))
  have hfx := (hf x (mem_ball_self hr)).differentiableAt (ball_mem_nhds x hr)
  have he : fderiv ℂ (fun z : X => f (x + z)) 0 = fderiv ℂ f x := by
    have htranslate : HasFDerivAt (fun z : X => x + z) (ContinuousLinearMap.id ℂ X) 0 :=
      (hasFDerivAt_id (0 : X)).const_add x
    have hf' : HasFDerivAt f (fderiv ℂ f x) (x + 0) := by simpa using hfx.hasFDerivAt
    simpa only [ContinuousLinearMap.comp_id, Function.comp_def] using (hf'.comp 0 htranslate).fderiv
  simpa only [Function.comp_def, he] using hh

private theorem cauchy_fderiv_on_ball {I : Type*} {l : Filter I} {F : I → X → Y}
    {f : X → Y} {D : Set X} (hD : IsOpen D) (hF : ∀ i, DifferentiableOn ℂ (F i) D)
    {x : X} {r : ℝ} (hr : 0 < r) (hball : closedBall x (2 * r) ⊆ D)
    (h : TendstoUniformlyOn F f l (closedBall x (2 * r))) :
    UniformCauchySeqOn (fun i => fderiv ℂ (F i)) l (ball x r) := by
  intro s hs
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_uniformity_dist.mp hs
  have hδ : 0 < ε * r / 8 := by positivity
  have he := (Metric.tendstoUniformlyOn_iff.mp h) _ hδ
  filter_upwards [he.prod_mk he] with ij hij
  intro y hy
  have hsub : ball y r ⊆ closedBall x (2 * r) := by
    intro z hz
    rw [mem_ball] at hz hy
    exact mem_closedBall.2 ((dist_triangle z y x).trans (by linarith))
  have hyD : y ∈ D := hball (hsub (mem_ball_self hr))
  have hb z (hz : z ∈ ball y r) : ‖F ij.1 z - F ij.2 z‖ ≤ 2 * (ε * r / 8) := by
    rw [← dist_eq_norm]
    have h₁ := hij.1 z (hsub hz)
    have h₂ := hij.2 z (hsub hz)
    rw [dist_comm (f z)] at h₁ h₂
    linarith [dist_triangle_right (F ij.1 z) (F ij.2 z) (f z)]
  have hder := norm_fderiv_le_at_center hr
    (((hF ij.1).sub (hF ij.2)).mono (hsub.trans hball)) hb
  have hd i := (hF i).differentiableAt (hD.mem_nhds hyD)
  rw [fderiv_sub (hd ij.1) (hd ij.2), ← dist_eq_norm] at hder
  apply hεs
  change dist (fderiv ℂ (F ij.1) y) (fderiv ℂ (F ij.2) y) < ε
  apply hder.trans_lt
  rw [div_lt_iff₀ hr]
  nlinarith [mul_pos hε hr]

private theorem locallyUniform_fderiv [ProperSpace X] [CompleteSpace Y]
    {I : Type*} {l : Filter I} [l.NeBot] {F : I → X → Y} {f : X → Y} {D : Set X}
    (hD : IsOpen D) (hF : ∀ i, DifferentiableOn ℂ (F i) D)
    (h : TendstoLocallyUniformlyOn F f l D) :
    DifferentiableOn ℂ f D ∧
      TendstoLocallyUniformlyOn (fun i => fderiv ℂ (F i)) (fderiv ℂ f) l D := by
  classical
  have hlocal : ∀ x ∈ D, ∃ r > 0, (∀ y ∈ ball x r, DifferentiableAt ℂ f y) ∧
      TendstoUniformlyOn (fun i => fderiv ℂ (F i)) (fderiv ℂ f) l (ball x r) := by
    intro x hx
    obtain ⟨R, hR, hRD⟩ := Metric.isOpen_iff.mp hD x hx
    let r := R / 3
    have hr : 0 < r := by positivity
    have hball : closedBall x (2 * r) ⊆ D :=
      (closedBall_subset_ball (show 2 * r < R by dsimp [r]; linarith)).trans hRD
    have hh := (tendstoLocallyUniformlyOn_iff_forall_isCompact hD).mp h _
      hball (isCompact_closedBall x (2 * r))
    have hc := cauchy_fderiv_on_ball hD hF hr hball hh
    have hs : ball x r ⊆ D := (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by linarith : r ≤ 2 * r))).trans hball
    have hp : ∀ y : ball x r, ∃ g, Tendsto (fun i => fderiv ℂ (F i) y.val) l (𝓝 g) :=
      fun y => cauchy_map_iff_exists_tendsto.mp (hc.cauchy_map y.property)
    choose g hg using hp
    let g' (y : X) := if hy : y ∈ ball x r then g ⟨y, hy⟩ else 0
    have ht : TendstoUniformlyOn (fun i => fderiv ℂ (F i)) g' l (ball x r) :=
      hc.tendstoUniformlyOn_of_tendsto fun y hy => by simpa only [g', dite_eq_left hy] using hg ⟨y, hy⟩
    have hd y (hy : y ∈ ball x r) : HasFDerivAt f (g' y) y :=
      hasFDerivAt_of_tendstoUniformlyOn isOpen_ball ht
        (fun i z hz => ((hF i).differentiableAt (hD.mem_nhds (hs hz))).hasFDerivAt)
        (fun z hz => h.tendsto_at (hs hz)) hy
    exact ⟨r, hr, fun y hy => (hd y hy).differentiableAt,
      ht.congr_right fun y hy => (hd y hy).fderiv.symm⟩
  refine ⟨?_, tendstoLocallyUniformlyOn_of_forall_exists_nhds ?_⟩
  · intro x hx
    obtain ⟨r, hr, hd, _⟩ := hlocal x hx
    exact (hd x (mem_ball_self hr)).differentiableWithinAt
  · intro x hx
    obtain ⟨r, hr, _, ht⟩ := hlocal x hx
    exact ⟨ball x r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr), ht⟩

private theorem locallyUniform_iteratedFDeriv [ProperSpace X] [CompleteSpace Y]
    {I : Type*} {l : Filter I} [l.NeBot] {F : I → X → Y} {f : X → Y} {D : Set X}
    (hD : IsOpen D) (hF : ∀ i, AnalyticOnNhd ℂ (F i) D)
    (h : TendstoLocallyUniformlyOn F f l D) (m : ℕ) :
    TendstoLocallyUniformlyOn (fun i => iteratedFDeriv ℂ m (F i)) (iteratedFDeriv ℂ m f) l D := by
  induction m with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp]
    exact (continuousMultilinearCurryFin0 ℂ X Y).symm.isometry.uniformContinuous
      |>.comp_tendstoLocallyUniformlyOn h
  | succ m ih =>
    have hd i : DifferentiableOn ℂ (iteratedFDeriv ℂ m (F i)) D :=
      ((hF i).iteratedFDeriv m).differentiableOn
    have h' := (locallyUniform_fderiv hD hd ih).2
    simp only [iteratedFDeriv_succ_eq_comp_left]
    exact (continuousMultilinearCurryLeftEquiv ℂ (fun _ : Fin (m + 1) => X) Y).symm.isometry.uniformContinuous
      |>.comp_tendstoLocallyUniformlyOn h'

private theorem equicontinuous_restrict {P : Type*} {F : P → X → Y} {D : Set X}
    (hD : IsOpen D) (hF : ∀ p, DifferentiableOn ℂ (F p) D) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ p z, z ∈ D → ‖F p z‖ ≤ K) :
    Equicontinuous (fun p (z : D) => F p z.val) := by
  intro x
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  obtain ⟨R, hR, hRD⟩ := Metric.isOpen_iff.mp hD x.val x.property
  let r := R / 2
  have hr : 0 < r := by positivity
  let δ := min r (ε / (2 * K / r + 1))
  have hδ : 0 < δ := lt_min hr (by positivity)
  refine ⟨δ, hδ, fun z hz p => ?_⟩
  change dist z.val x.val < δ at hz
  have hsub : ball x.val r ⊆ D := (ball_subset_ball (by dsimp [r]; linarith : r ≤ R)).trans hRD
  have hball (y : X) (hy : y ∈ ball x.val r) : ball y r ⊆ D := by
    intro w hw
    apply hRD
    rw [mem_ball] at hw hy ⊢
    exact (dist_triangle w y x.val).trans_lt (by dsimp [r] at *; linarith)
  have hder y (hy : y ∈ ball x.val r) : ‖fderiv ℂ (F p) y‖ ≤ 2 * K / r :=
    norm_fderiv_le_at_center hr ((hF p).mono (hball y hy)) fun w hw => hbound p w (hball y hy hw)
  have hdiff (y : X) (hy : y ∈ ball x.val r) :=
    (hF p).differentiableAt (hD.mem_nhds (hsub hy))
  have hzr : z.val ∈ ball x.val r := hz.trans_le (min_le_left _ _)
  have hh := (convex_ball x.val r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ)
    hdiff hder hzr (mem_ball_self hr)
  change dist (F p x.val) (F p z.val) < ε
  rw [dist_eq_norm]
  refine hh.trans_lt ?_
  rw [← dist_eq_norm, dist_comm x.val z.val]
  have hd : dist z.val x.val < ε / (2 * K / r + 1) := hz.trans_le (min_le_right _ _)
  calc
    2 * K / r * dist z.val x.val ≤ (2 * K / r + 1) * dist z.val x.val := by
      gcongr
      linarith
    _ < ε := by
      have hpos : 0 < 2 * K / r + 1 := by positivity
      simpa only [mul_comm] using (lt_div_iff₀ hpos).mp hd

omit [NormedSpace ℂ X] [NormedSpace ℂ Y] in
private theorem locallyUniform_of_pointwise [ProperSpace X] {I : Type*} {l : Filter I}
    {F : I → X → Y} {f : X → Y} {D : Set X} (hD : IsOpen D)
    (he : Equicontinuous (fun i (z : D) => F i z.val))
    (hf : Tendsto (fun i (z : D) => F i z.val) l (𝓝 (fun z : D => f z.val))) :
    TendstoLocallyUniformlyOn F f l D := by
  let S : Set (Set D) := {s | IsCompact s}
  have hcover : ⋃₀ S = univ := eq_univ_iff_forall.mpr fun x =>
    mem_sUnion_of_mem (mem_singleton x) isCompact_singleton
  have he' : ∀ s ∈ S, EquicontinuousOn (fun i (z : D) => F i z.val) s :=
    fun s _ => he.equicontinuousOn s
  have ht := (EquicontinuousOn.tendsto_uniformOnFun_iff_pi (𝔖 := S)
    (fun _ hs => hs) hcover he' l (fun z : D => f z.val)).mpr hf
  rw [UniformOnFun.tendsto_iff_tendstoUniformlyOn] at ht
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hD]
  intro s hsD hs
  let sD : Set D := Subtype.val ⁻¹' s
  have hIm : Subtype.val '' sD = s := by
    ext z
    exact ⟨fun ⟨_, h, heq⟩ => heq ▸ h, fun hz => ⟨⟨z, hsD hz⟩, hz, rfl⟩⟩
  have hsc : IsCompact sD :=
    Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr (hIm ▸ hs)
  specialize ht sD hsc
  rw [Metric.tendstoUniformlyOn_iff] at ht ⊢
  intro ε hε
  filter_upwards [ht ε hε] with i hi
  exact fun z hz => hi ⟨z, hsD hz⟩ hz

/-- A uniformly bounded holomorphic family that is continuous on a uniqueness set is continuous
in the compact-open topology, with the same conclusion for all Fréchet derivatives. -/
theorem parameter_continuity_of_identity [ProperSpace X] [ProperSpace Y]
    {P : Type*} [TopologicalSpace P] {F : P → X → Y} {D V : Set X} (hD : IsOpen D)
    (hVD : V ⊆ D) (hF : ∀ p, AnalyticOnNhd ℂ (F p) D) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ p, ∀ z ∈ D, ‖F p z‖ ≤ K)
    (hunique : ∀ {g : X → Y}, DifferentiableOn ℂ g D → (∀ z ∈ V, g z = 0) → ∀ z ∈ D, g z = 0)
    (hreal : ∀ z ∈ V, Continuous (F · z)) (m : ℕ) :
    (∀ p, TendstoLocallyUniformlyOn (fun q => iteratedFDeriv ℂ m (F q))
      (iteratedFDeriv ℂ m (F p)) (𝓝 p) D) ∧
      Continuous (fun q : P × D => iteratedFDeriv ℂ m (F q.1) q.2.val) := by
  classical
  have hdF (p : P) : DifferentiableOn ℂ (F p) D := (hF p).differentiableOn
  have he := equicontinuous_restrict hD hdF hK hbound
  have hloc p : TendstoLocallyUniformlyOn F (F p) (𝓝 p) D := by
    apply locallyUniform_of_pointwise hD he
    have hc : IsCompact (univ.pi fun _ : D => closedBall (0 : Y) K) :=
      isCompact_univ_pi fun _ => isCompact_closedBall 0 K
    apply hc.tendsto_nhds_of_unique_mapClusterPt
      (Eventually.of_forall fun q z _ => by simpa [mem_closedBall, dist_zero_right] using hbound q z z.property)
    intro g _ hg
    obtain ⟨u, hup, hug⟩ := mapClusterPt_iff_ultrafilter.mp hg
    let g' (z : X) := if hz : z ∈ D then g ⟨z, hz⟩ else 0
    have heq : (fun z : D => g' z.val) = g := by
      funext z
      exact dite_eq_left z.property
    have hconv : TendstoLocallyUniformlyOn F g' (u : Filter P) D :=
      locallyUniform_of_pointwise hD he (heq.symm ▸ hug)
    have hd := (locallyUniform_fderiv hD hdF hconv).1
    have hz z (hzV : z ∈ V) : g' z = F p z :=
      tendsto_nhds_unique (hconv.tendsto_at (hVD hzV))
        ((hreal z hzV).continuousAt.tendsto.mono_left hup)
    funext z
    have hz' := hunique (hd.sub (hdF p)) (fun w hw => sub_eq_zero.mpr (hz w hw)) z z.property
    exact (congrFun heq z).symm.trans (sub_eq_zero.mp hz')
  have hm p := locallyUniform_iteratedFDeriv hD hF (hloc p) m
  refine ⟨hm, ?_⟩
  let B (p : P) : C(D, X [×m]→L[ℂ] Y) :=
    ⟨fun z => iteratedFDeriv ℂ m (F p) z.val,
      continuousOn_iff_continuous_domRestrict.mp ((hF p).iteratedFDeriv m).continuousOn⟩
  have hB : Continuous B := by
    apply continuous_iff_continuousAt.mpr
    intro p
    apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
    intro s hs
    have ht := (tendstoLocallyUniformlyOn_iff_forall_isCompact hD).mp (hm p)
      (Subtype.val '' s) (image_subset_iff.mpr fun z _ => z.property) (hs.image continuous_subtype_val)
    exact ht.comp Subtype.val |>.mono (fun _ hz => mem_image_of_mem _ hz)
  have : LocallyCompactSpace D := hD.locallyCompactSpace
  exact continuous_eval.comp ((hB.comp continuous_fst).prodMk continuous_snd)

section GaugeFields

open scoped Matrix.Norms.L2Operator

variable {N : ℕ} {ι : Type*} [Fintype ι]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- Fields with values in the complexified Lie algebra, with the inherited norm. -/
abbrev LieField (G : GaugeGroup N) (hG : IsClosed G.mats) :=
  Submodule.pi (R := ℂ) (Set.univ : Set ι)
    (fun _ => G.lieCSubmodule (GaugeGroup.lieInput_of_isClosed hG))

private noncomputable def fieldProjection (G : GaugeGroup N) (hG : IsClosed G.mats) :
    (ι → Mat) →L[ℂ] LieField (ι := ι) G hG :=
  let hLI := GaugeGroup.lieInput_of_isClosed hG
  (ContinuousLinearMap.piMap (fun _ : ι => RelativeAverage.piL hLI)).codRestrict _
    (fun z => Submodule.mem_pi.mpr fun i _ => (GaugeGroup.mem_lieCSubmodule hLI).mpr (proj_mem hLI (z i)))

omit [Fintype ι] in
private theorem fieldProjection_fixed (G : GaugeGroup N) (hG : IsClosed G.mats)
    (z : LieField (ι := ι) G hG) : fieldProjection G hG z.val = z := by
  apply Subtype.ext
  funext i
  have hz := Submodule.mem_pi.mp z.property i (mem_univ i)
  exact RelativeAverage.piProj_self _ ((GaugeGroup.mem_lieCSubmodule _).mp hz)

/-- **`lem:parameter-continuity`** on a convex open domain of complexified Lie-algebra fields.
The relatively open real subset is expressed by the existence of a relative ball at each point. -/
theorem parameter_continuity [FiniteDimensional ℂ Y] {P : Type*} [TopologicalSpace P]
    (G : GaugeGroup N) (hG : IsClosed G.mats)
    {D V : Set (LieField (ι := ι) G hG)} (hD : IsOpen D) (hDc : Convex ℝ D) (hVD : V ⊆ D)
    (hVr : ∀ z ∈ V, ∀ i, z.val i ∈ G.lie) (hVne : V.Nonempty)
    (hVo : ∀ z ∈ V, ∃ ε > 0, ∀ w : LieField (ι := ι) G hG,
      (∀ i, w.val i ∈ G.lie) → ‖w - z‖ < ε → w ∈ V)
    {F : P → LieField (ι := ι) G hG → Y} (hF : ∀ p, AnalyticOnNhd ℂ (F p) D)
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ p, ∀ z ∈ D, ‖F p z‖ ≤ K)
    (hreal : ∀ z ∈ V, Continuous (F · z)) (m : ℕ) :
    (∀ p, TendstoLocallyUniformlyOn (fun q => iteratedFDeriv ℂ m (F q))
        (iteratedFDeriv ℂ m (F p)) (𝓝 p) D) ∧
      Continuous (fun q : P × D => iteratedFDeriv ℂ m (F q.1) q.2.val) := by
  have : ProperSpace Y := FiniteDimensional.proper ℂ Y
  have : ProperSpace (LieField (ι := ι) G hG) := FiniteDimensional.proper ℂ _
  apply parameter_continuity_of_identity hD hVD hF hK hbound _ hreal m
  intro f hf hzero z hz
  let p := fieldProjection (ι := ι) G hG
  let D' := p ⁻¹' D
  let V' := Subtype.val '' V
  have hD' : IsOpen D' := hD.preimage p.continuous
  have hDc' : Convex ℝ D' := hDc.linear_preimage (p.restrictScalars ℝ).toLinearMap
  have hVD' : V' ⊆ D' := by
    rintro _ ⟨w, hw, rfl⟩
    show p w.val ∈ D
    rw [fieldProjection_fixed]
    exact hVD hw
  have hVr' : ∀ w ∈ V', ∀ i, w i ∈ G.lie := by
    rintro _ ⟨w, hw, rfl⟩
    exact hVr w hw
  have hVo' : ∀ w ∈ V', ∃ ε > 0, ∀ v : ι → Mat,
      (∀ i, v i ∈ G.lie) → ‖v - w‖ < ε → v ∈ V' := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨ε, hε, hball⟩ := hVo w hw
    refine ⟨ε, hε, fun v hv hn => ?_⟩
    let v' : LieField (ι := ι) G hG := ⟨v, Submodule.mem_pi.mpr fun i _ =>
      (GaugeGroup.mem_lieCSubmodule _).mpr (GaugeGroup.lie_subset_lieC (hv i))⟩
    exact ⟨v', hball v' hv hn, rfl⟩
  have hf' : DifferentiableOn ℂ (f ∘ p) D' :=
    hf.comp p.differentiable.differentiableOn (fun _ hx => hx)
  have hzero' : ∀ w ∈ V', (f ∘ p) w = 0 := by
    rintro _ ⟨w, hw, rfl⟩
    simpa only [Function.comp_def, p, fieldProjection_fixed] using hzero w hw
  have hz' : z.val ∈ D' := by
    show p z.val ∈ D
    rwa [fieldProjection_fixed]
  have hzc i : z.val i ∈ G.lieC :=
    (GaugeGroup.mem_lieCSubmodule _).mp (Submodule.mem_pi.mp z.property i (mem_univ i))
  have h := RealPoints.real_points_i G hG hD' hDc' hVD' hVr' hVo' (hVne.image Subtype.val)
    hf' hzero' z.val hz' hzc
  simpa only [Function.comp_def, p, fieldProjection_fixed] using h

end GaugeFields

end ParameterContinuity
end CoreLean
