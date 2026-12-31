module

public import CoreLean.WilsonLoop.Core.CentredMinimiserHolomorphic
public import CoreLean.WilsonLoop.Core.CentredMinimiserOffSupport
public import CoreLean.WilsonLoop.Core.CentredMinimiserPolydisc
public import CoreLean.WilsonLoop.Core.ExplicitOpen

/-!
# The minimiser as a holomorphic function of all parameters of its data

Core, `def:chain-pair`(ii), `thm:background-field`: the minimiser about a centre is holomorphic in any number of parameters together, if the data are, and it has values in `G^c` if the data have.

* `GaugeGroup.IsMoveOn.eventually`: a move of real data is one with any larger bound for the data near it.
* `MinimiserConstants.IsMinimalOrbit.exists_joint_centredMinimiser`: the minimiser.
* `mem_submodule_of_eventually`: an analytic function on an interval with values in a real subspace near one point has them on the interval.
* `eventually_mem_carrier_of_lines`: a family which is real near zero on each line of parameters is real near zero uniformly.
-/

@[expose] public section

open Set Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open ParamExp SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **A move of real data is one with any larger bound for the data near it.** -/
theorem _root_.CoreLean.GaugeGroup.IsMoveOn.eventually {n : ℕ} {T : Finset (Fin 4 × Site n)} {E : Type*} [TopologicalSpace E] {e₀ : E} {V₀ : Config N n} {V : E → Config N n} {η η' : ℝ} (hη : η < η') (hη' : η ≤ 1 / 1024)
    (h₀ : ∀ b ∈ T, V₀ b.1 b.2 ∈ G.carrier) (h : G.IsMoveOn T V₀ η (V e₀)) (hc : ∀ b ∈ T, ContinuousAt (fun e ↦ (V e b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) e₀) (hV : ∀ b ∈ T, ∀ᶠ e in 𝓝 e₀, V e b.1 b.2 ∈ G.complexified) :
    ∀ᶠ e in 𝓝 e₀, G.IsMoveOn T V₀ η' (V e) := by
  have key : ∀ᶠ e in 𝓝 e₀, ∀ b ∈ T, ∃ A ∈ G.lieC, ‖A‖ ≤ η' ∧ V e b.1 b.2 = expU (Complex.I • A) * V₀ b.1 b.2 := by
    refine (Filter.eventually_all_finset T).2 fun b hb ↦ ?_
    obtain ⟨A₀, hA₀, hn, he⟩ := h b hb
    obtain ⟨e₁, c₁, h₁⟩ := eventually_logForm (G := G) (T := E) (a₀ := e₀) (V := fun e ↦ V e b.1 b.2) (U := V₀ b.1 b.2) (A₀ := A₀) (a := 1) one_ne_zero (h₀ b hb) (hc b hb) (hV b hb) (by rw [he, mul_one]) (by rwa [one_smul]) (by rw [one_smul]; exact hn.trans hη')
    have h₂ := c₁.norm.eventually_lt_const (u := η') (by beta_reduce; rw [e₁]; exact hn.trans_lt hη)
    filter_upwards [h₁, h₂] with e ⟨k₁, k₂⟩ k₃
    refine ⟨_, (GaugeGroup.lieCSubmodule G.lieInput_of_compactSpace).smul_mem (1 / (Complex.I * 1)) k₂, k₃.le, ?_⟩
    have e₂ : expU (Complex.I • ((1 / (Complex.I * 1)) • LogM ((V e b.1 b.2 * (V₀ b.1 b.2)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ))) = V e b.1 b.2 * (V₀ b.1 b.2)⁻¹ := by
      refine Units.ext ?_
      rw [expU_val, smul_smul, mul_one, mul_one_div_cancel Complex.I_ne_zero, one_smul, exp_LogM k₁]
    rw [e₂, inv_mul_cancel_right]
  exact key

variable {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- **The minimiser is holomorphic in all parameters of its data together** (Core, `def:chain-pair`(ii), `thm:background-field`): there are `c > 0` and `ϱ`, depending on the numbers of the minimisers only, with the following property. The centre `Z` is the minimiser
of data which are regular with the constant `ε ≤ c`, and the data `V(e)` are a move of them of the size `η < ε` at `e₀`, holomorphic at `e₀` and with values in `G^c` near `e₀`. Then the minimiser at `V(e)` is holomorphic at `e₀` on all bonds, and it has values in `G^c` near `e₀`. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_joint_centredMinimiser [ConnectedSpace G.carrier] (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd) :
    ∃ c ϱ : ℝ, 0 < c ∧ ∀ {S : Scales}, 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}, K.Fits D → ϱ ≤ ((R * S.L ^ e : ℕ) : ℝ) → L * K.R₂ * K.M₁ ≤ S.L ^ e → 27 ≤ R →
      ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂) {ε : ℝ}, 0 ≤ ε → ε ≤ c → ∀ {V₀ : Data G S} {Z : MinimiserCentre G S}, IsRegularData hr D W.sites V₀ ε → D.IsCentreAt hr hG W.sites K.a₀v K.a₁v Kd ε V₀ Z →
      ∀ {η : ℝ}, 0 ≤ η → η < ε → ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {V : E → ComplexData N S} {e₀ : E},
      (∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites) (V₀.toComplex i) η (V e₀ i)) →
      (∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi ∩ S.bondsWithin i hi W.sites, AnalyticAt ℂ (fun e ↦ (V e i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) e₀ ∧ ∀ᶠ e in 𝓝 e₀, V e i b.1 b.2 ∈ G.complexified) →
      (∀ μ x, AnalyticAt ℂ (fun e ↦ (D.centredMinimiser hG W.sites Z (V e) μ x : Matrix (Fin N) (Fin N) ℂ)) e₀) ∧ ∀ᶠ e in 𝓝 e₀, ∀ μ x, D.centredMinimiser hG W.sites Z (V e) μ x ∈ G.complexified ∧
        ((μ, x) ∉ bondsIn W.sites → D.centredMinimiser hG W.sites Z (V e) μ x = Z.field μ x) := by
  obtain ⟨c, C, ϱ, hc, -, H⟩ := hS.exists_isMinimiserPolydisc hK
  refine ⟨min c (1 / 1024), ϱ, by positivity, ?_⟩
  intro S hmT e he R _ D hD hϱ hM hR heM₁ W ε hε hεc V₀ Z hV₀ hZ η hη hηε E _ _ V e₀ hm hV
  have hε₁ : ε ≤ 1 / 1024 := hεc.trans (min_le_right _ _)
  have hεd : ε ≤ Kd.Cd * ε := le_mul_of_one_le_left hε Kd.one_le_Cd
  have hdisc : D.IsMinimiserPolydisc hr hG W.sites K.a₀v K.a₁v Z ε (C * ε) (C * ε) := H hmT hD hϱ hM hR W hε (hεc.trans (min_le_left _ _)) hV₀ hZ hε hεd
  have hcol : D.HasCollar W.sites := (hK.minimiserHyp hD W).hasCollar
  have hdat := hZ.data_eq
  subst hdat
  have hmv : ∀ᶠ e in 𝓝 e₀, ∀ i ∈ Iic S.k, ∀ hi : i ≤ S.k, G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites) (Z.data.toComplex i) ε (V e i) := by
    refine (eventually_all_finite (finite_Iic S.k)).2 fun i hi ↦ eventually_all.2 fun hi ↦ ?_
    exact GaugeGroup.IsMoveOn.eventually (G := G) (T := D.layerBonds i hi ∩ S.bondsWithin i hi W.sites) (V₀ := Z.data.toComplex i) (V := fun e ↦ V e i) (η := η) (η' := ε) hηε (by linarith only [hηε, hε₁]) (fun b _ ↦ (Z.data i b.1 b.2).2) (hm i hi)
      (fun b hb ↦ (hV i hi b hb).1.continuousAt) fun b hb ↦ (hV i hi b hb).2
  have hdef : D.IsCentredMinimiserDefined hG W.sites K.a₀v Z (V e₀) := hdisc.defined fun i hi ↦ hmv.self_of_nhds i hi hi
  refine ⟨fun μ x ↦ ?_, ?_⟩
  · by_cases hb : (μ, x) ∈ bondsIn W.sites
    · refine DomainSeq.IsComplexAxialMinimiserDefined.analyticAt (V := fun e ↦ (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W.sites) (V e) Z.data.toComplex).toLayer D) hdef hdisc.Ω_one_subset (fun c ↦ ?_) hb
      by_cases hW : ((c.1.2.2, D.lbondSite c) : Fin 4 × Site (S.cellNum c.scale)) ∈ S.bondsWithin c.scale c.2.1 W.sites
      · refine (hV c.scale c.2.1 (c.1.2.2, D.lbondSite c) (Finset.mem_inter.2 ⟨D.mem_layerBonds_lbondSite c, hW⟩)).1.congr (.of_forall fun e ↦ ?_)
        exact congrArg Units.val (ComplexData.piecewise_apply_of_mem (B := fun i hi ↦ S.bondsWithin i hi W.sites) c.2.1 hW).symm
      · refine (analyticAt_const (v := (Z.data.toLayer D c : Matrix (Fin N) (Fin N) ℂ))).congr (.of_forall fun e ↦ ?_)
        have e₁ : (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W.sites) (V e) Z.data.toComplex).toLayer D c = Z.data.toLayer D c := ComplexData.piecewise_apply_of_notMem (B := fun i hi ↦ S.bondsWithin i hi W.sites) c.2.1 hW
        exact congrArg Units.val e₁.symm
    · refine (analyticAt_const (v := ((Z.field μ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ))).congr ?_
      filter_upwards [hmv] with e he
      exact congrArg Units.val ((hdisc.defined fun i hi ↦ he i hi hi).apply_of_notMem_bondsIn hcol hb).symm
  · filter_upwards [hmv] with e he μ x
    have he' := fun i (hi : i ≤ S.k) ↦ he i hi hi
    refine ⟨?_, fun hb ↦ (hdisc.defined he').apply_of_notMem_bondsIn hcol hb⟩
    by_cases hb : (μ, x) ∈ bondsIn W.sites
    · obtain ⟨A, w, hA⟩ := hdisc.move he'
      rw [hA.eq_gauge_moveC (μ, x) hb]
      exact mul_mem (mul_mem (hA.gauge_mem_complexified x) (mul_mem (expU_mem_complexified hG ((GaugeGroup.lieCSubmodule hG).smul_mem _ (hA.mem_lieC μ x))) (G.carrier_le_complexified (Z.field μ x).2))) (inv_mem (hA.gauge_mem_complexified _))
    · rw [(hdisc.defined he').apply_of_notMem_bondsIn hcol hb]
      exact G.carrier_le_complexified (Z.field μ x).2

/-! ### Reality along lines -/

/-- **An analytic function on an interval with values in a real subspace near a point** has values in it on the interval. -/
theorem mem_submodule_of_eventually {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (P : Submodule ℝ F) {φ : ℝ → F} {δ : ℝ} (hφ : AnalyticOnNhd ℝ φ (Ioo (-δ) δ)) (h : ∀ᶠ x in 𝓝 0, φ x ∈ P) :
    ∀ x ∈ Ioo (-δ) δ, φ x ∈ P := by
  intro x hx
  by_contra hn
  obtain ⟨f, hf, hP⟩ := Submodule.exists_le_ker_of_notMem hn
  have hδ : 0 < δ := by linarith only [hx.1, hx.2]
  have ha : AnalyticOnNhd ℝ (fun x ↦ f.toContinuousLinearMap (φ x)) (Ioo (-δ) δ) := fun x hx ↦ (f.toContinuousLinearMap.analyticAt _).comp (hφ x hx)
  have h0 := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo (show (0 : ℝ) ∈ Ioo (-δ) δ from ⟨neg_neg_iff_pos.2 hδ, hδ⟩) (h.mono fun x hx ↦ hP hx)
  exact hf (h0 hx)

/-- **Reality near zero, uniformly in the parameters**: the function `g` is holomorphic at `p₀`, the lines `l(s, ·)` depend continuously on `s` and are analytic in the real variable, and `g(l(s, x))` is in `G` for `x` near zero, at each `s` near `s₀`. Then it is in `G` for all `(s, x)` near `(s₀, 0)`. -/
theorem eventually_mem_carrier_of_lines {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace E'] {g : E → (Matrix (Fin N) (Fin N) ℂ)ˣ} {l : E' × ℝ → E} {s₀ : E'} (hl : Continuous l) (hla : ∀ s x, AnalyticAt ℝ (fun x ↦ l (s, x)) x)
    (hg : AnalyticAt ℂ (fun e ↦ (g e : Matrix (Fin N) (Fin N) ℂ)) (l (s₀, 0))) (h : ∀ᶠ s in 𝓝 s₀, ∀ᶠ x : ℝ in 𝓝 0, g (l (s, x)) ∈ G.carrier) : ∀ᶠ q : E' × ℝ in 𝓝 (s₀, 0), g (l q) ∈ G.carrier := by
  have hG : G.LieInput := G.lieInput_of_compactSpace
  obtain ⟨r, hr⟩ := G.exists_isLogRadius
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, g₀ = g (l (s₀, 0)) := ⟨_, rfl⟩
  have hm₀ : g₀ ∈ G.carrier := hg₀ ▸ h.self_of_nhds.self_of_nhds
  -- the logarithm near the point
  obtain ⟨φ, hφ⟩ : ∃ φ : E → Matrix (Fin N) (Fin N) ℂ, ∀ e, φ e = (1 / Complex.I) • LogM ((g e * g₀⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) := ⟨_, fun _ ↦ rfl⟩
  have hq : AnalyticAt ℂ (fun e ↦ ((g e * g₀⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) (l (s₀, 0)) := hg.mul analyticAt_const
  have hn₀ : ‖((g (l (s₀, 0)) * g₀⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ = 0 := by rw [← hg₀, mul_inv_cancel, Units.val_one, sub_self, norm_zero]
  have hnear : ∀ᶠ e in 𝓝 (l (s₀, 0)), AnalyticAt ℂ φ e ∧ ‖((g e * g₀⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < min r 1 := by
    have h₁ : ∀ᶠ e in 𝓝 (l (s₀, 0)), ‖((g e * g₀⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < min r 1 := (hq.continuousAt.sub continuousAt_const).norm.eventually_lt_const (by change ‖((g (l (s₀, 0)) * g₀⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < min r 1; rw [hn₀]; exact lt_min hr.pos one_pos)
    filter_upwards [hq.eventually_analyticAt, h₁] with e k₁ k₂
    refine ⟨?_, k₂⟩
    rw [funext hφ]
    exact ((analyticOnNhd_LogM _ (k₂.trans_le (min_le_right _ _))).comp_of_eq k₁ rfl).fun_const_smul
  -- one interval for all lines near the given one
  have h₂ := (hl.tendsto (s₀, 0)).eventually hnear
  rw [nhds_prod_eq] at h₂
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 h₂
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hpb
  have hI : ∀ᶠ x : ℝ in 𝓝 0, x ∈ Ioo (-δ) δ := Ioo_mem_nhds (neg_neg_iff_pos.2 hδ) hδ
  rw [nhds_prod_eq]
  refine eventually_prod_iff.2 ⟨_, hpa.and h, _, hI, fun {s} hs {x} hx ↦ ?_⟩
  have hin (x : ℝ) (hx : x ∈ Ioo (-δ) δ) := hab hs.1 (hball (show dist x 0 < δ by rw [Real.dist_0_eq_abs]; exact abs_lt.2 hx))
  have hP : ∀ x ∈ Ioo (-δ) δ, φ (l (s, x)) ∈ G.lieSubmodule hG := by
    refine mem_submodule_of_eventually (G.lieSubmodule hG) (fun x hx ↦ ?_) ?_
    · exact ((hin x hx).1.restrictScalars (𝕜 := ℝ)).comp_of_eq (hla s x) rfl
    · filter_upwards [hs.2, hI] with x k₁ k₂
      rw [hφ]
      exact hr.smul_logM_mem_lie (G.carrier.mul_mem k₁ (G.carrier.inv_mem hm₀)) ((hin x k₂).2.trans_le (min_le_left _ _)).le
  have e : g (l (s, x)) = expU (Complex.I • φ (l (s, x))) * g₀ := by
    refine Units.ext ?_
    rw [Units.val_mul, expU_val, hφ, smul_smul, mul_one_div_cancel Complex.I_ne_zero, one_smul, exp_LogM ((hin x hx).2.trans_le (min_le_right _ _)), Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
  rw [e]
  exact G.carrier.mul_mem (GaugeGroup.expU_I_smul_mem (hP x hx)) hm₀

end CoreLean.WilsonLoop

end
