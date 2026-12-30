module

public import CoreLean.WilsonLoop.Core.OuterWeightChain
public import CoreLean.WilsonLoop.Core.ThirdConfigRegular

/-!
# The weights of the outer variables at the third configuration of the body

Core (`BALABAN_CORE.tex`), the proof of `prop:lumped-real`, "The parts of `𝖥_X`", for the kernels (K5): "`c₁` satisfies `eq:plaquette-regular` there with `2B₃a_⋆`, so by `lem:component-weight`(i) each kernel in (K5) is at least `γ₀/2`". Hence
the weights `e^{-½ ∑_j ⟨A'_j, 𝔨(c₁) A'_j⟩}` of the outer variables of a small and old component are at most a Gaussian weight of these variables.

* `StepFrame.HasOuterFormLower`: the lower bound of the forms of the steps of a frame at a regular gauge field.
* `MinimiserConstants.exists_hasOuterFormLower`: it holds for large blocks and a small constant of regularity.
* `StepFrame.OuterWeightChain.exp_le_outerGauss_of_isWilsonTailAt`: the bound of the weights at `c₁`, with the last step.
-/

@[expose] public section

open Finset

open scoped Classical ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid Label CoreTerm DensityTerm.ComponentForm Lattices SeqDom MultiscaleAverages WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The lower bound of the forms of the steps of a frame** (Core, `lem:component-weight`(i)) with the number `γ₀`, at every gauge field which is regular with a constant `α ≤ α₀` on the neighbourhood of the component. -/
def StepFrame.HasOuterFormLower {C : CubeSystem} (Φ : StepFrame C G) (K : StepConsts G) (γ₀ α₀ : ℝ) : Prop :=
  ∀ {i : ℕ} {u : FormedTerm C G i} {hk : i < C.k} {Dc : DensityCouplings N C} {p : u.1.label.StepTermIndex hk} (d : Φ.StepTermData hk K Dc u p) {V : GField G C.size} {α : ℝ}, 0 < α → α ≤ α₀ → ∀ Y : Finset (C.pi (i + 1) (stepLabel d.T p.region p.R p.newΛ).ord_le).Idx,
    SupportField.restrict (compZone d.T p.region p.R p.newΛ (d.m + 2) Y) V ∈ regularFields (stepLabel d.T p.region p.R p.newΛ).toDomainSeq (compZone d.T p.region p.R p.newΛ (d.m + 2) Y) Φ.c.hG α →
    ∀ y, 1 / 2 * γ₀ * outerMass d.T p.region p.R p.newΛ Y (stepTermAout y) ≤ d.outerFormAt Y V y

/-- **The lower bound holds for large blocks** and a small constant of regularity (Core, `lem:component-weight`(i)). The numbers are chosen in the order `γ₀`, `𝔫_F`, `m_w`, `M_c`, `M`, `γ`, `α₀`. -/
theorem MinimiserConstants.exists_hasOuterFormLower [ConnectedSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL28 : 28 ≤ L) (hLo : Odd L) (R₀ : SeqDom)
    (hR₀ : R₀.L = L) {rM : ℝ} (hrM : 0 < rM) :
    ∃ γ₀ > 0, ∀ F : ActNums, 0 ≤ F.γr → 0 < F.aw → 0 < F.cGam' → F.cGam' ≤ F.cGam → F.cGam ≤ F.cE → F.cE ≤ F.ccube → F.ccube ≤ 1 / 48 → 0 < F.β → F.β < 1 →
    ∃ mw₁ : ℕ, ∀ mw : ℕ, mw₁ ≤ mw → ∀ CD : ℝ, ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG → ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ e₀ : ℕ, ∀ e : ℕ, e₀ ≤ e → ∀ γ : ℝ, 0 < γ → ∃ α₀ > 0,
    ∀ {C : CubeSystem} (hCL : C.L = L) (Φ : StepFrame C G), (⟨Φ.c.r, Φ.c.minimiser⟩ : Σ r, MinimiserConstants G r C.L) = ⟨r, hCL ▸ K⟩ → Φ.c.eMc = eMc → C.eM = e →
    ∀ Kc : StepConsts G, Kc.𝔫.rM = rM → Kc.𝔫.F = F → Kc.𝔫.mw = mw → Kc.𝔫.γ = γ → Kc.𝔫.CD = CD → Φ.HasOuterFormLower Kc γ₀ α₀ := by
  obtain ⟨γ₀, hγ₀, H⟩ := MinimiserConstants.exists_compWeightFormAt_lower hr hG hGc hconn L hL28 hLo R₀ hR₀ hrM
  refine ⟨γ₀, hγ₀, fun F hγr haw hc0 hc1 hc2 hc3 hc48 hβ hβ1 ↦ ?_⟩
  obtain ⟨mw₁, H⟩ := H F hγr haw hc0 hc1 hc2 hc3 hc48 hβ hβ1
  refine ⟨mw₁, fun mw hmw₁ CD K hK ↦ ?_⟩
  obtain ⟨eMc₀, H⟩ := H mw hmw₁ CD K hK
  refine ⟨eMc₀, fun eMc heMc ↦ ?_⟩
  obtain ⟨e₀, H⟩ := H eMc heMc
  refine ⟨e₀, fun e he γ hγ ↦ ?_⟩
  obtain ⟨α₀, hα₀, H⟩ := H e he γ hγ
  refine ⟨α₀, hα₀, ?_⟩
  intro C hCL Φ hΦK hMc heM Kc h1 h2 h3 h4 h5 i u hk Dc p d V α hα hαc Y hV y
  subst hCL
  obtain ⟨hrc, hKc⟩ := Sigma.mk.inj_iff.1 hΦK
  subst hrc
  obtain rfl := eq_of_heq hKc
  subst hMc
  have hw := d.isWide
  have hK𝔫 : d.𝒲.𝔫 = Kc.𝔫 := congrArg StepConsts.𝔫 d.consts_eq
  rw [← hK𝔫] at h1 h2 h3 h4 h5
  subst h1 h2 h3 h4 h5
  have hm := d.two_mul_m_le
  exact H (T := d.T) heM d.T.usesMeanTransports d.𝒲.wide d.A₀ Φ.c.hr.pos (fun W hW hW' ↦ Φ.c.hr.smul_logM_mem_lie hW hW')
    (d.𝒲.rM_eq.trans (congrArg (fun q : ℕ ↦ Φ.c.r / (16 * (q : ℝ))) (SequenceAverages.L_eq (S := (refStep d.T p.region p.R p.newΛ).seqDom)))).le d.innerSet_subset d.isRegionStep.newΛ_eq d.isRegionStep.Λ_sub_shrink d.one_le_m (by omega) hα hαc hV (stepTermAout y)

namespace StepFrame

variable {C : CubeSystem} {Φ : StepFrame C G} {K : StepConsts G} {hL : 28 ≤ C.L} {h : ℕ} {t₀ : FormedTerm C G h} {j : ℕ} {t : FormedTerm C G j}

/-- **The weights of the outer variables at the third configuration of the body are at most a Gaussian weight** (Core, the proof of `prop:lumped-real`, the kernels (K5)): let `X` be a small and old component of the term which a step forms, `c₁` the third configuration
of its body, and `2B₃a ≤ α₀`. Then `e^{-½ ∑_{h ≤ i ≤ j} ⟨A'_i, 𝔨(c₁) A'_i⟩} ≤ exp(-(γ/8) ∑_i ∑_b tr A'_i(b)²)` for `0 ≤ γ ≤ 2γ₀`. -/
theorem OuterWeightChain.exp_le_outerGauss_of_isWilsonTailAt {hk : j < C.k} {Dc : DensityCouplings N C} {p : t.1.label.StepTermIndex hk} (d : Φ.StepTermData hk K Dc t p) (c : ℝ) {P : OperationParams}
    {𝒳 : Finset (Finset (C.pi (j + 1) (d.formed c).1.label.ord_le).Idx)} {h𝒳 : (d.formed c).1.label.AreSmallOld P 𝒳} {𝔟 : BoundaryParams C G} {K' : MinimiserConstants G 𝔟.r C.L} (h𝔟 : 𝔟.IsOfMinimiser K') (hK' : K'.IsMinimalOrbit 𝔟.hr 𝔟.hG)
    {X : Finset (C.pi (j + 1) (d.formed c).1.label.ord_le).Idx} {a b s : ℝ} {F c₁ c₃ c₀ U₀ Uₙ : GField G C.size} {V₁ V₀ : Data G C.toScales} {V : GField G (C.cellNum (j + 1))} {body full box free : Config N C.size}
    (ht : h𝒳.IsWilsonTailAt hL 𝔟 X a b s F c₁ c₃ c₀ U₀ Uₙ V₁ V₀ V body full box free) (ha : 0 < a) (haa : 2 * a ≤ 𝔟.a₁v) (hh : P.oldOrder (j + 1) ≤ h)
    {q : GField G C.size → t.1.Field → ℝ} (hc : Φ.OuterWeightChain hL K (d.formed c).1.label X t₀ t q) {γ γ₀ α₀ : ℝ} (hγ : 0 ≤ γ) (hγγ : γ ≤ 2 * γ₀) (hlow : Φ.HasOuterFormLower K γ₀ α₀) (hα : K'.B₃ * (2 * a) ≤ α₀)
    (y : t.1.stepTermField Φ.c t.2 d.T p.region p.R p.newΛ) :
    ENNReal.ofReal (Real.exp (-(1 / 2) * (q c₁ (oldPoint t.2 p.region (stepTermFibre y) (stepTermVout y)) + d.outerFormAt X c₁ y))) ≤ (d.formed c).1.label.outerGauss X γ h (j + 1) ((d.formed c).1.fluct y) := by
  have hX := h𝒳 X ht.mem
  have hXm : X ∈ (d.formed c).1.label.largeComponents := hX.mem_largeComponents
  have hα0 : 0 < K'.B₃ * (2 * a) := mul_pos K'.B₃_pos (by linarith only [ha])
  have hY : (C.pi (j + 1) (d.formed c).1.label.ord_le).unionSites X = (d.formed c).1.label.Z (j + 1) ∩ (C.pi (j + 1) (d.formed c).1.label.ord_le).unionSites X := (inter_eq_right.2 (Label.unionSites_subset_Z_of_mem_largeComponents hXm)).symm
  -- the steps before the last one: the neighbourhood lies in `X`
  have h1 := hc.exp_le_outerGauss j.le_succ (Label.ExtendsIn.of_step (hLR := d.T.hLR) (.refl _ _)) hγ hγγ (V := c₁) (fun {i u hk' Dc' p'} d' Y hhi hij hext hY' ↦ by
    have hm := d'.two_mul_m_le
    have hij' : i < j + 1 := hij.trans j.lt_succ_self
    exact hlow d' hα0 hα Y.1 (ht.restrict_mem_regularFields_compZone h𝔟 hK' ha.le haa (hh.trans hhi) hij' hext (by omega) Y.2 hY' ((hX.compZone_subset (hh.trans hhi) hij' (by omega) Y.2 hY').2 (Nat.succ_lt_succ hij))))
    (oldPoint t.2 p.region (stepTermFibre y) (stepTermVout y))
  rw [UntreatedChain.outerGauss_oldPoint d c y] at h1
  -- the last step: its label is that of the component
  have hm := d.two_mul_m_le
  have h2 := d.exp_outerFormAt_le c j.lt_succ_self ⟨X, hXm⟩ hY hγ hγγ y (hlow d hα0 hα X (ht.restrict_mem_regularFields_compZone h𝔟 hK' ha.le haa (hh.trans hc.le) j.lt_succ_self (.refl _ univ) (by omega) hXm hY (subset_univ _)) y)
  rw [Label.outerGauss_succ hc.le j.lt_succ_self, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact mul_le_mul' h1 h2

end StepFrame

end CoreLean.WilsonLoop

end
