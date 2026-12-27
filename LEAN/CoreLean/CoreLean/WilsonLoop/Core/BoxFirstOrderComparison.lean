module

public import CoreLean.WilsonLoop.Core.BoxActionCriticalLabel
public import CoreLean.WilsonLoop.Core.BoxFluctuationAction
public import CoreLean.WilsonLoop.Core.LastStagePair
public import CoreLean.WilsonLoop.Core.RegularDataPerturbation

/-!
# The first order in the fluctuation field at two bases of the last stage

Let `X` be a small and old component, `h` its old order, and `(V₁, U₁)`, `(V₂, U₂)` two bases of the
background field of the last sequence `{Ω^X_i}` on `X`, whose data agree on the bonds of the layers
with no end in `W_h^{∼1}`.  For a field `B'` on `𝐁_0` and the weight `ζ = ζ_X(1 - ζ₁)`, the first
orders `d/dt A(ζ, e^{ia₀tK_i}U_i)|_{t=0}` differ by a multiple of `e^{-⅛ δ₂ M R_h}` (Core, the proof
of `prop:wilson-terms`, step (5b), "The comparison on `Y`"): at the base `U_0` of the proposition
and at the background `U^♮_0` of the box.

## Main statements

In the namespace `CoreLean.WilsonLoop`:

* `DomainSeq.IsSupportBackgroundBase.norm_plaquetteActionOn_minimiser_sub_fderiv_le`: the action of
  the minimiser at moved data to the first order.
* `HasSupportMovedMinimiser.exists_norm_action_expMul_sub_fderiv_le`: the same at a base of the last
  stage, for every weight.
* `HasSupportMovedMinimiser.exists_norm_fderiv_boxShellAction_sub_le`: the comparison of the first
  orders at two bases.
* `HasSupportMovedMinimiser.exists_norm_fderiv_boxShellAction_reference_sub_le`: the comparison at
  the base of the proposition and at the background of the box.

## Implementation notes

* The proof is a difference quotient.  For a real `t` the configurations `U_i(tB')` are minimal for
  the data `e^{itB'}V_i`, which agree off `W_h^{∼1}`, so `Core/LastStagePair.lean` bounds the
  difference of their actions by a multiple of `ε² e^{-¼ δ₂ M R_h}`, uniformly for `|t|‖B'‖ ≤ ε`.
  The second order is at most a multiple of `t²‖B'‖²`, and `t‖B'‖ = ε e^{-⅛ δ₂ M R_h}` gives the
  bound.  The Core writes the first orders as sums over the boundary bonds of `Y` and compares the
  boundary averages.

## References

* Core, `prop:wilson-terms` (step (5b) of the proof), `thm:background-field`(iii),
  `lem:two-minimisers`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator Topology

namespace CoreLean.WilsonLoop

open GaugeGroup SequenceIndex RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The difference of two first orders from the values** at `0` and at `t`: if `B_i` is
`A_i + tT_i` up to `d`, and `A₁`, `A₂` as well as `B₁`, `B₂` differ by at most `c`, then
`t|T₁ - T₂| ≤ 2c + 2d`. -/
private theorem mul_norm_sub_le_of_expansions {t c d : ℝ} (ht : 0 ≤ t) {A₁ A₂ B₁ B₂ T₁ T₂ : ℂ}
    (hA : ‖A₂ - A₁‖ ≤ c) (hB : ‖B₂ - B₁‖ ≤ c) (h₁ : ‖B₁ - A₁ - t * T₁‖ ≤ d)
    (h₂ : ‖B₂ - A₂ - t * T₂‖ ≤ d) : t * ‖T₁ - T₂‖ ≤ 2 * c + 2 * d := by
  have e : (t : ℂ) * (T₁ - T₂) =
      A₂ - A₁ - (B₂ - B₁) - (B₁ - A₁ - t * T₁) + (B₂ - A₂ - t * T₂) := by ring
  calc t * ‖T₁ - T₂‖ = ‖(t : ℂ) * (T₁ - T₂)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
    _ ≤ c + c + d + d := by
        rw [e]
        exact norm_add_le_of_le (norm_sub_le_of_le (norm_sub_le_of_le hA hB) h₁) h₂
    _ = _ := by ring

/-! ### The action of the minimiser to the first order -/

section FirstOrder

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
  {hG : G.LieInput} {W : Finset (Site S.size)} {a₀v r B₆ : ℝ} {V₀ : Data G S}
  {U₀ : GField G S.size}

/-- The part `K` of the first order is homogeneous in the rows. -/
theorem DomainSeq.supportBackgroundDeriv_smul (c : ℂ) (B : LBond D.toSeqDom → Mat) :
    D.supportBackgroundDeriv hG W V₀ U₀ r B₆ (c • B) =
      c • D.supportBackgroundDeriv hG W V₀ U₀ r B₆ B := by
  rw [supportBackgroundDeriv, map_smul]
  exact (Form1.castₗ (N := N) D.size_eq_N0.symm).map_smul c _

/-- **The part `K` of the first order does not depend on the radius and the bound** of the polydisc
of the base, at real rows: the background fields agree near `0`
(`IsSupportBackgroundBase.supportBackgroundField_eq`). -/
theorem DomainSeq.IsSupportBackgroundBase.supportBackgroundDeriv_eq {r' B₆' : ℝ}
    (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ r B₆)
    (h' : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ r' B₆') (hr : 0 < r) (hr' : 0 < r')
    {B : LBond D.toSeqDom → Mat} (hB : ∀ c, B c ∈ G.lie) :
    D.supportBackgroundDeriv hG W V₀ U₀ r B₆ B = D.supportBackgroundDeriv hG W V₀ U₀ r' B₆' B := by
  have hd {ρ b : ℝ} (hρ : 0 < ρ) (H : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ b) :
      HasDerivAt (fun t : ℝ ↦ D.supportBackgroundField hG W V₀ U₀ ρ b (t • B))
        (fderiv ℂ (D.supportBackgroundField hG W V₀ U₀ ρ b) 0 B) 0 := by
    have hf := (H.isLandauFamilyOn_supportBackgroundField.analyticOnNhd 0
      (zero_mem_rowPolydiscC hρ.le)).differentiableAt.hasFDerivAt.restrictScalars ℝ
    have hl : HasDerivAt (fun t : ℝ ↦ t • B) B 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const B
    exact HasFDerivAt.comp_hasDerivAt_of_eq 0 hf hl (zero_smul ℝ B).symm
  have hev {ρ : ℝ} (hρ : 0 < ρ) :
      ∀ᶠ t : ℝ in 𝓝 0, t • B ∈ rowPolydisc G (LBond D.toSeqDom) ρ := by
    have hc : ContinuousAt (fun t : ℝ ↦ ‖t • B‖) 0 := by fun_prop
    filter_upwards [hc.eventually_lt continuousAt_const (by simpa using hρ)] with t ht
    exact ⟨fun c ↦ G.smul_mem_lie (hB c) t, ht.le⟩
  have := (hd hr h).unique ((hd hr' h').congr_of_eventuallyEq
    (by filter_upwards [hev hr, hev hr'] with t h₁ h₂ using h.supportBackgroundField_eq h' h₁ h₂))
  rw [supportBackgroundDeriv, supportBackgroundDeriv, this]

/-- **The quadratic form of a form at a plaquette** (Core, `eq:hessian-form`): `a₀²|(D_U A)(p)|` is
at most `2ρ (a₀/a)²` for a form with `a²‖∇_U A‖ ≤ ρ` at `p`. -/
theorem IsPlaquetteFormBound.sq_mul_hs_D1_le {m : ℕ} {U : Config N m} {A : Form1 N m}
    {η a ρ : ℝ} {μ ν : Fin 4} {x : Site m} (ha : 0 < a)
    (h : IsPlaquetteFormBound U A η a ρ μ ν x) :
    η ^ 2 * hs (D1 (η : ℂ) U A μ ν x) ≤ 2 * ρ * (η / a) ^ 2 := by
  have h₁ : a ^ 2 * hs (D1 (η : ℂ) U A μ ν x) ≤ 2 * ρ := by
    refine (mul_le_mul_of_nonneg_left ((hs_le_opNorm (NeZero.pos N) _).trans
      (norm_sub_le _ _)) (sq_nonneg a)).trans ?_
    linarith [h.dfst, h.dsnd]
  calc η ^ 2 * hs (D1 (η : ℂ) U A μ ν x)
      = a ^ 2 * hs (D1 (η : ℂ) U A μ ν x) * (η / a) ^ 2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)

/-- **The action of the minimiser at moved data to the first order** (Core, `prop:wilson-terms`,
steps (3)--(5)): in the setting of
`DomainSeq.IsSupportBackgroundBase.norm_plaquetteActionOn_minimiser_sub_le`, whose bound is that of
the second order, the quadratic term is at most `2ρ² Σ_p |ζ(p)| (a₀/a_{j(p)})⁴`. -/
theorem DomainSeq.IsSupportBackgroundBase.norm_plaquetteActionOn_minimiser_sub_fderiv_le
    (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ r B₆)
    {V : LBond D.toSeqDom → Matˣ} {B : LBond D.toSeqDom → Mat}
    (hV : WilsonLoop.layerRows V (V₀.toLayer D) = B) (hB : ∀ c, B c ∈ G.lie) {δ ρ α : ℝ}
    (hBδ : ‖B‖ ≤ δ) (hδr : δ < r) (hB₆ : 0 ≤ B₆) (hρ : 0 < ρ) (hδρ : B₆ * δ ≤ ρ)
    (hρs : ρ ≤ 1 / 1024)
    (hα : 0 ≤ α) (hαs : Real.sqrt N * α ≤ 1 / 512) {W' : Finset (Site S.size)}
    {ζ : Site S.size × Fin 4 × Fin 4 → ℝ}
    (hP : ∀ p ∈ plaquettesIn W', ζ p ≠ 0 →
      (plaqDev U₀ p : ℝ) ≤ α * (S.spacing 0 / S.spacing (D.plaqMinLayer p)) ^ 2) :
    ‖plaquetteActionOn W' ζ (D.complexAxialMinimiser hG W V₀ U₀ r B₆ V) -
        plaquetteActionOn W' ζ U₀.toConfig -
        fderiv ℂ (fun X ↦ plaquetteActionOn W' ζ (expMul ((S.spacing 0 : ℝ) : ℂ) X U₀.toConfig)) 0
          (D.supportBackgroundDeriv hG W V₀ U₀ r B₆ B)‖ ≤
      (2 * (512 * ρ) ^ 3 + 8 * ρ ^ 2 * α + 4 * B₆ * δ ^ 2 * α / r + 8 * ρ * B₆ * δ ^ 2 / r +
        2 * ρ ^ 2) *
        ∑ p ∈ plaquettesIn W', |ζ p| * (S.spacing 0 / S.spacing (D.plaqMinLayer p)) ^ 4 := by
  have hr : 0 < r := ((norm_nonneg B).trans hBδ).trans_lt hδr
  have key := h.norm_plaquetteActionOn_minimiser_sub_le hV hB hBδ hδr hB₆ hρ hδρ hρs hα hαs hP
  have hq (p : Site S.size × Fin 4 × Fin 4) := ((h.isPlaquetteFormBound_supportBackgroundDeriv hr
    (fun c ↦ GaugeGroup.lie_subset_lieC (hB c)) p).mono
      ((mul_le_mul_of_nonneg_left hBδ hB₆).trans hδρ)).sq_mul_hs_D1_le (S.spacing_pos _)
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add key ?_).trans_eq (add_mul _ _ _).symm)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos one_half_pos, mul_sum]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) one_half_pos.le).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun p _ ↦ ?_
  rw [abs_mul (ζ p), abs_sq]
  have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg (sq_nonneg _) (hs_nonneg _)) (hq p) 2) (abs_nonneg (ζ p))
  linarith

end FirstOrder

/-! ### The first orders at two bases of the last stage -/

namespace Label.IsSmallOld

variable [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {a : ℝ}
  {W : Data G C.toScales} {r : ℝ} {L eMc : ℕ} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **The actions of a minimal configuration and of the one in the axial gauge agree** (Core,
`thm:minimiser`(i′), `lem:action`(ii)), for regular data of the last stage and every weight. -/
theorem plaquetteActionOn_eq_localMinimiser (hS : 𝔫.MinimiserSetting K hr hG eMc) (ha : a ≤ K.a₁v)
    (hW : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth)
      ((C.pi n ℓ.ord_le).unionSites X) W a)
    {U : SupportField G ((C.pi n ℓ.ord_le).unionSites X)}
    (hU : IsMinimal 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth) ((C.pi n ℓ.ord_le).unionSites X)
      𝔫.cubeTest.hG 𝔫.cubeTest.a₀v W U) {F : Config N C.size}
    (hF : ∀ b (hb : b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X)), (U ⟨b, hb⟩ : Matˣ) = F b.1 b.2)
    (ζ : Site C.size × Fin 4 × Fin 4 → ℝ) :
    plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) ζ F =
      plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) ζ
        ((hX.localMinimiser hL 𝔫 P.depth W).extend 1).toConfig := by
  obtain ⟨u, hu⟩ := exists_gauge_eq_localMinimiser hS ha hW hU
  refine (plaquetteActionOn_eq_of_eqOnBondsIn_gauge (u := fun x ↦ (u x : Matˣ)) fun b hb ↦ ?_).symm
  rw [GField.toConfig_apply, SupportField.extend_of_mem 1 _ hb, hu, Config.gauge, ← hF b hb]
  rfl

/-- **The action of the minimal configuration for moved data at a base** (Core,
`eq:moved-minimiser`, `lem:action`(ii)): let `(V, U)` be a base of the background field on `X` with
the radius `ρ`, and `β` a field on the bonds with values in `𝔤` and `‖β‖ ≤ s ≤ min {ρ, ¼}` on the
layers, such that `e^{iβ}V` is regular.  Then the rows of `e^{iβ}V` against `V` are those of `β`,
and the moved configuration at the base has the action of the minimal configuration for `e^{iβ}V`.
-/
theorem plaquetteActionOn_localMinimiser_expMul (hS : 𝔫.MinimiserSetting K hr hG eMc)
    (ha : a ≤ K.a₁v) {V : Data G C.toScales} {U : GField G C.size} {ρ B₆ s : ℝ}
    (hbase : (hX.stageLocalSeq hL 𝔫 P.depth).IsSupportBackgroundBase 𝔫.cubeTest.hG
      ((C.pi n ℓ.ord_le).unionSites X) 𝔫.cubeTest.a₀v V U ρ B₆)
    {β : ∀ i, Fin 4 × Site (C.cellNum i) → LieSpace 𝔫.cubeTest.hG}
    (hβ : ‖(hX.stageLocalSeq hL 𝔫 P.depth).lieRows 𝔫.cubeTest.hG β‖ ≤ s) (hsρ : s ≤ ρ)
    (hs₄ : s ≤ 1 / 4)
    (hreg : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth)
      ((C.pi n ℓ.ord_le).unionSites X) (Data.expMul 𝔫.cubeTest.hG β V) a)
    (ζ : Site C.size × Fin 4 × Fin 4 → ℝ) :
    WilsonLoop.layerRows ((Data.expMul 𝔫.cubeTest.hG β V).toLayer (hX.stageLocalSeq hL 𝔫 P.depth))
        (V.toLayer (hX.stageLocalSeq hL 𝔫 P.depth)) =
      (hX.stageLocalSeq hL 𝔫 P.depth).lieRows 𝔫.cubeTest.hG β ∧
    plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) ζ
        ((hX.stageLocalSeq hL 𝔫 P.depth).complexAxialMinimiser 𝔫.cubeTest.hG
          ((C.pi n ℓ.ord_le).unionSites X) V U ρ B₆
          ((Data.expMul 𝔫.cubeTest.hG β V).toLayer (hX.stageLocalSeq hL 𝔫 P.depth))) =
      plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) ζ
        ((hX.localMinimiser hL 𝔫 P.depth (Data.expMul 𝔫.cubeTest.hG β V)).extend 1).toConfig := by
  have H := hS.minimiserHyp_stageLocalSeq hX hL P.depth
  set D := hX.stageLocalSeq hL 𝔫 P.depth with hD
  have hlay : (Data.expMul 𝔫.cubeTest.hG β V).toLayer D =
      retainedBackgroundMovedData (V.toLayer D) (D.lieRows 𝔫.cubeTest.hG β) := by
    rw [DomainSeq.toLayer_expMul]
  have hrow : WilsonLoop.layerRows ((Data.expMul 𝔫.cubeTest.hG β V).toLayer D) (V.toLayer D) =
      D.lieRows 𝔫.cubeTest.hG β := by
    rw [hlay, DomainSeq.layerRows_retainedBackgroundMovedData]
    linarith [Real.log_two_gt_d9]
  obtain ⟨U', hU', hU'val, -⟩ := hbase.exists_isMinimal_complexAxialMinimiser 𝔫.cubeTest.hr
    (V := Data.expMul 𝔫.cubeTest.hG β V) H.two_mul_L_le H.a₀v_nonneg H.a₀v_le H.hasCollar
    (by
      rw [← DomainSeq.layerRows_toLayer, hrow]
      exact ⟨DomainSeq.lieRows_mem_lie _, hβ.trans hsρ⟩)
    fun c ↦ by
      have hc := (norm_le_pi_norm (D.lieRows 𝔫.cubeTest.hG β) c).trans hβ
      rw [hlay, retainedBackgroundMovedData, mul_inv_cancel_right]
      linarith [norm_expU_I_smul_sub_one_le_two_mul (hc.trans (by linarith))]
  exact ⟨hrow, plaquetteActionOn_eq_localMinimiser hS ha hreg hU' hU'val ζ⟩

end Label.IsSmallOld

variable [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers} {eMc : ℕ}
  {Q : LocalisedBackgroundConstants}

/-- **The first order of the action at one base of the last stage** (Core, the proof of
`prop:wilson-terms`, steps (3)--(5)).  Let `K` and `Kd` be numbers of `thm:minimiser` and
`lem:support-moved-minimiser`.  There are `ε₀ > 0`, `C_r ≥ 1` and `C₁ ≥ 0`, which depend on none of
`M`, the lattice, the label and the fields, with the following property.  Let the data `V` on the
bonds of `{Ω^X_i}` be regular on `X` with the constant `ε ≤ ε₀`, let `U` be minimal on `X` for them,
and let `β` be a field on the bonds with values in `𝔤` and `‖β‖ ≤ s < ε`.  Then the data `e^{iβ}V`
are regular with the constant `C_r ε`; and for every weight `ζ` the field `U` has the action of the
minimal configuration for `V` in the axial gauge, and that for `e^{iβ}V` has the action
`A(ζ, U) + d/dt A(ζ, e^{ia₀tK}U)|_{t=0}` up to `C₁ s² Σ_p |ζ(p)| (a₀/a_{j(p)})⁴`, where `K` is the
part of the first order in `β` at the base, with the radius `C_d ε`. -/
theorem HasSupportMovedMinimiser.exists_norm_action_expMul_sub_fderiv_le
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) :
    ∃ ε₀ Cr C₁ : ℝ, 0 < ε₀ ∧ 1 ≤ Cr ∧ 0 ≤ C₁ ∧
      ∀ (C : CubeSystem) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G),
      𝔫.MinimiserSetting K hr hG eMc →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
        (hX : ℓ.IsSmallOld P.toOperationParams X),
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ (V : Data G C.toScales) (U : GField G C.size),
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth)
        ((C.pi n ℓ.ord_le).unionSites X) V ε →
      IsMinimal 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth) ((C.pi n ℓ.ord_le).unionSites X)
        𝔫.cubeTest.hG 𝔫.cubeTest.a₀v V (SupportField.restrict _ U) →
      ∀ (β : ∀ i, Fin 4 × Site (C.cellNum i) → LieSpace 𝔫.cubeTest.hG) (s : ℝ), 0 < s → s < ε →
      (∀ i b, ‖LieSpace.val (β i b)‖ ≤ s) →
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth)
        ((C.pi n ℓ.ord_le).unionSites X) (Data.expMul 𝔫.cubeTest.hG β V) (Cr * ε) ∧
      ∀ ζ : Site C.size × Fin 4 × Fin 4 → ℝ,
      plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) ζ U.toConfig =
        plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) ζ
          ((hX.localMinimiser hL 𝔫 P.depth V).extend 1).toConfig ∧
      ‖plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) ζ ((hX.localMinimiser hL 𝔫 P.depth
            (Data.expMul 𝔫.cubeTest.hG β V)).extend 1).toConfig -
          plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) ζ U.toConfig -
          fderiv ℂ (fun A ↦ plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) ζ
            (expMul ((C.spacing 0 : ℝ) : ℂ) A U.toConfig)) 0
            ((hX.stageLocalSeq hL 𝔫 P.depth).supportBackgroundDeriv 𝔫.cubeTest.hG
              ((C.pi n ℓ.ord_le).unionSites X) V U (Kd.Cd * ε) Kd.B₆
              ((hX.stageLocalSeq hL 𝔫 P.depth).lieRows 𝔫.cubeTest.hG β))‖ ≤
        C₁ * s ^ 2 * ∑ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), |ζ p| *
          (C.spacing 0 / C.spacing ((hX.stageLocalSeq hL 𝔫 P.depth).plaqMinLayer p)) ^ 4 := by
  obtain ⟨c₁, Cr, hc₁, hCr, hdata⟩ := exists_isRegularData_expMul hr hG L
  have hB₃ := K.B₃_pos
  have hB₆ := Kd.B₆_nonneg
  have hCd := Kd.one_le_Cd
  have hCd' : 0 < Kd.Cd' := by linarith [Kd.one_add_four_mul_Cd_le]
  have hCr₀ : 0 < Cr := by linarith
  have ha₁ := K.a₁v_pos
  set b := Kd.B₆ + 1 with hb
  have hb₀ : 0 < b := by positivity
  -- the constant of the second order, and the smallness of `ε`
  set C₁ := 262162 * b ^ 2 + 4 * b * K.B₃ with hC₁
  have hC₁₀ : 0 ≤ C₁ := by positivity
  have ev (c : ℝ) {x : ℝ} (hx : 0 < x) := eventually_const_mul_le_nhdsGT_zero c hx
  obtain ⟨ε₀, hε₀, h₁, h₂, h₄, h₅, h₆, h₇, h₈⟩ :=
    ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).and <|
      (ev 1 hc₁).and <| (ev Cr ha₁).and <|
      (ev Kd.Cd' ha₁).and <| (ev b (by norm_num : (0 : ℝ) < 1 / 1024)).and <|
      (ev (Real.sqrt N * K.B₃) (by norm_num : (0 : ℝ) < 1 / 512)).and <|
      (ev K.B₃ one_pos).and (ev 1 (by norm_num : (0 : ℝ) < 1 / 4))).exists
  refine ⟨ε₀, Cr, C₁, hε₀, by linarith, hC₁₀, ?_⟩
  intro C hL 𝔫 h𝔫 n ℓ P X hX ε hε hεε₀ V U hV hU β s hs₁ hsε hβ
  have mono {c x : ℝ} (hc : 0 ≤ c) (h : c * ε₀ ≤ x) : c * ε ≤ x :=
    (mul_le_mul_of_nonneg_left hεε₀ hc).trans h
  replace h₁ := mono zero_le_one h₁
  replace h₂ := mono hCr₀.le h₂
  replace h₄ := mono hCd'.le h₄
  replace h₅ := mono hb₀.le h₅
  replace h₆ := mono (by positivity) h₆
  replace h₇ := mono hB₃.le h₇
  replace h₈ := mono zero_le_one h₈
  rw [one_mul] at h₁ h₈
  have hεCr : ε ≤ Cr * ε := le_mul_of_one_le_left hε.le (by linarith)
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  have H := h𝔫.minimiserHyp_stageLocalSeq hX hL P.depth
  set D := hX.stageLocalSeq hL 𝔫 P.depth with hD
  set Z := (C.pi n ℓ.ord_le).unionSites X with hZ
  have hβn : ‖D.lieRows 𝔫.cubeTest.hG β‖ ≤ s := (pi_norm_le_iff_of_nonneg hs₁.le).2 fun c ↦ hβ _ _
  have hreg : IsRegularData 𝔫.cubeTest.hr D Z (Data.expMul 𝔫.cubeTest.hG β V) (Cr * ε) :=
    hdata rfl D H.two_mul_L_le (h𝔫.stageSupport hX hL P.depth) (by linarith [K.two_le_eM₁])
      (by have := K.twentyOne_mul_le_R₂; omega) hε.le h₁ hV β fun i _ b _ _ _ ↦
        (hβ i b).trans hsε.le
  have hbase : D.IsSupportBackgroundBase 𝔫.cubeTest.hG Z 𝔫.cubeTest.a₀v V U (Kd.Cd * ε)
      Kd.B₆ := hS.isSupportBackgroundBase_of_isMinimal hMc h𝔫 h𝔫.eMc_eq.ge le_rfl
    (h𝔫.stageSupport hX hL P.depth) hε.le h₄ hV hU
  refine ⟨hreg, fun ζ ↦ ⟨Label.IsSmallOld.plaquetteActionOn_eq_localMinimiser h𝔫
    (hεCr.trans h₂) hV hU (fun _ _ ↦ rfl) ζ, ?_⟩⟩
  -- the plaquettes of the base
  have hP (p) (hp : p ∈ plaquettesIn Z) (_ : ζ p ≠ 0) : (plaqDev U p : ℝ) ≤
      K.B₃ * ε * (C.spacing 0 / C.spacing (D.plaqMinLayer p)) ^ 2 := by
    obtain ⟨u, hu⟩ :=
      Label.IsSmallOld.exists_gauge_eq_localMinimiser h𝔫 (hεCr.trans h₂) hV hU
    have hmem := (Label.IsSmallOld.localMinimiser_mem_regularFields_inter_fieldsWithData h𝔫 hX
      hL hε.le (hεCr.trans h₂) hV).1
    rw [hu, gauge_mem_regularFields_iff] at hmem
    have : (plaqDev ((SupportField.restrict Z U).extend U) p : ℝ) ≤ _ :=
      MinimiserConstants.plaqDev_extend_le_of_le_sc (Z := h𝔫.stageSupport hX hL P.depth)
      (by positivity) hmem hp (fun z hz ↦ D.plaqMinLayer_le_sc hz) U
    rwa [SupportField.extend_restrict] at this
  have hsr : s < Kd.Cd * ε := hsε.trans_le (le_mul_of_one_le_left hε.le hCd)
  obtain ⟨hrow, hact⟩ := Label.IsSmallOld.plaquetteActionOn_localMinimiser_expMul h𝔫 h₂
    hbase hβn hsr.le (hsε.le.trans h₈) hreg ζ
  have hexp := hbase.norm_plaquetteActionOn_minimiser_sub_fderiv_le hrow
    (fun c ↦ DomainSeq.lieRows_mem_lie (hG := 𝔫.cubeTest.hG) β c)
    hβn hsr hB₆ (ρ := b * s) (α := K.B₃ * ε) (by positivity)
    (mul_le_mul_of_nonneg_right (by linarith) hs₁.le)
    ((mul_le_mul_of_nonneg_left hsε.le hb₀.le).trans h₅) (by positivity)
    (by rw [← mul_assoc]; exact h₆) hP
  rw [hact] at hexp
  refine hexp.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ ↦ by positivity))
  -- the constant of the second order
  have hbs : b * s ≤ 1 / 1024 := (mul_le_mul_of_nonneg_left hsε.le hb₀.le).trans h₅
  have hB₆b : Kd.B₆ ≤ b := by linarith
  have hr₀ : 0 < Kd.Cd * ε := by positivity
  have e₁ : 2 * (512 * (b * s)) ^ 3 ≤ 262144 * b ^ 2 * s ^ 2 := by
    have := mul_le_mul_of_nonneg_left hbs (by positivity : 0 ≤ 2 * 512 ^ 3 * (b * s) ^ 2)
    linarith
  have e₂ : 8 * (b * s) ^ 2 * (K.B₃ * ε) ≤ 8 * b ^ 2 * s ^ 2 := by
    have := mul_le_mul_of_nonneg_left h₇ (by positivity : 0 ≤ 8 * (b * s) ^ 2)
    linarith
  have e₃ : 4 * Kd.B₆ * s ^ 2 * (K.B₃ * ε) / (Kd.Cd * ε) ≤ 4 * b * K.B₃ * s ^ 2 := by
    rw [div_le_iff₀ hr₀]
    calc 4 * Kd.B₆ * s ^ 2 * (K.B₃ * ε) ≤ 4 * b * s ^ 2 * (K.B₃ * (Kd.Cd * ε)) := by
          gcongr
          exact le_mul_of_one_le_left hε.le hCd
      _ = _ := by ring
  have e₄ : 8 * (b * s) * Kd.B₆ * s ^ 2 / (Kd.Cd * ε) ≤ 8 * b ^ 2 * s ^ 2 := by
    rw [div_le_iff₀ hr₀]
    calc 8 * (b * s) * Kd.B₆ * s ^ 2 ≤ 8 * (b * (Kd.Cd * ε)) * b * s ^ 2 := by gcongr
      _ = _ := by ring
  rw [hC₁]
  linarith

/-- **The comparison of the first orders on `Y`** (Core, the proof of `prop:wilson-terms`, step
(5b)).  Let `K` and `Kd` be numbers of `thm:minimiser` and `lem:support-moved-minimiser`, and let
`lem:two-minimisers`(ii) hold with the numbers `Q`.  There are `ε₀ > 0` and `C₀ ≥ 0`, which depend
on none of `M`, the lattice, the label and the fields, with the following property.  Let `V₁`, `V₂`
be data on the bonds of `{Ω^X_i}` which are regular on `X` with the constant `ε ≤ ε₀` and agree on
the bonds of the layers with no end in `W_h^{∼1}`, and let `U₁`, `U₂` be minimal on `X` for them.
Then for `B'` on `𝐁_0` with values in `𝔤` and `‖B'‖ ≤ δ`, the parts `K₁`, `K₂` of the first order
in `B'` at the two bases, with the radius `C_d ε`, and the weight `ζ = ζ_X(1 - ζ₁)`,

`|d/dt A(ζ, e^{ia₀tK₁}U₁)|_{t=0} - d/dt A(ζ, e^{ia₀tK₂}U₂)|_{t=0}| ≤
  C₀ (M R_{h+1})⁴ N ε δ e^{-⅛ δ₂ M R_h}`. -/
theorem HasSupportMovedMinimiser.exists_norm_fderiv_boxShellAction_sub_le
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    (hQ : K.TwoMinimisersComparison hr hG eMc Kd Q) :
    ∃ ε₀ C₀ : ℝ, 0 < ε₀ ∧ 0 ≤ C₀ ∧
      ∀ (C : CubeSystem) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G),
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
        (hX : ℓ.IsSmallOld P.toOperationParams X),
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ (V₁ V₂ : Data G C.toScales) (U₁ U₂ : GField G C.size),
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth)
        ((C.pi n ℓ.ord_le).unionSites X) V₁ ε →
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth)
        ((C.pi n ℓ.ord_le).unionSites X) V₂ ε →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ hX.stageDataBonds hL 𝔫 P.depth i hi,
        b ∉ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) → V₂ i b.1 b.2 = V₁ i b.1 b.2) →
      IsMinimal 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth) ((C.pi n ℓ.ord_le).unionSites X)
        𝔫.cubeTest.hG 𝔫.cubeTest.a₀v V₁ (SupportField.restrict _ U₁) →
      IsMinimal 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth) ((C.pi n ℓ.ord_le).unionSites X)
        𝔫.cubeTest.hG 𝔫.cubeTest.a₀v V₂ (SupportField.restrict _ U₂) →
      ∀ (B' : ∀ i, Fin 4 × Site (C.cellNum i) → Mat) (δ : ℝ), 0 ≤ δ →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, B' i b ∈ G.lie ∧ ‖B' i b‖ ≤ δ) →
      ‖fderiv ℂ (fun A ↦ plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X)
            (ℓ.boxShellActionWeight P.toOperationParams X)
            (expMul ((C.spacing 0 : ℝ) : ℂ) A U₁.toConfig)) 0
            ((hX.stageLocalSeq hL 𝔫 P.depth).supportBackgroundDeriv 𝔫.cubeTest.hG
              ((C.pi n ℓ.ord_le).unionSites X) V₁ U₁ (Kd.Cd * ε) Kd.B₆ (hX.boxFieldRows hL 𝔫 B')) -
          fderiv ℂ (fun A ↦ plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X)
            (ℓ.boxShellActionWeight P.toOperationParams X)
            (expMul ((C.spacing 0 : ℝ) : ℂ) A U₂.toConfig)) 0
            ((hX.stageLocalSeq hL 𝔫 P.depth).supportBackgroundDeriv 𝔫.cubeTest.hG
              ((C.pi n ℓ.ord_le).unionSites X) V₂ U₂ (Kd.Cd * ε) Kd.B₆ (hX.boxFieldRows hL 𝔫 B'))‖ ≤
        C₀ * (C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.depth * ε * δ *
          Real.exp (-(Q.δ₂ / 8 * (C.M * C.R (P.oldOrder n)))) := by
  obtain ⟨Cs, cs, hs⟩ := exists_isAxialStraightConstants hr hG
  obtain ⟨c₁, Cr, C₁, hc₁, hCr, hC₁₀, Hbase⟩ := hS.exists_norm_action_expMul_sub_fderiv_le hMc
  obtain ⟨a₀, s₀, ha₀, hs₀, hsmall⟩ := K.exists_forall_isLastStageSmall hs Kd Q eMc
  have hB₃ := K.B₃_pos
  have hCs : 0 < Cs := zero_lt_one.trans_le hs.one_le
  have hCc := Q.Cc_nonneg
  have hδ₂ := Q.δ₂_pos
  have hCr₀ : 0 < Cr := by linarith
  have ev (c : ℝ) {x : ℝ} (hx : 0 < x) := eventually_const_mul_le_nhdsGT_zero c hx
  obtain ⟨ε₀, hε₀, h₁, h₂, h₃⟩ :=
    ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).and <|
      (ev 1 hc₁).and <| (ev (Cr / 2) ha₀).and <| ev (Cs * (K.B₃ * Cr) / 2) hs₀).exists
  refine ⟨ε₀, (80 * Q.Cc * Cs * (K.B₃ * Cr) ^ 2 + 2 * C₁) * (12 * (100 * (L : ℝ) ^ 2) ^ 4), hε₀,
    by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX ε hε hεε₀ V₁ V₂ U₁ U₂ hV₁ hV₂ hV hU₁ hU₂ B' δ hδ hB'
  have mono {c x : ℝ} (hc : 0 ≤ c) (h : c * ε₀ ≤ x) : c * ε ≤ x :=
    (mul_le_mul_of_nonneg_left hεε₀ hc).trans h
  replace h₁ := mono zero_le_one h₁
  replace h₂ := mono (by positivity) h₂
  replace h₃ := mono (by positivity) h₃
  rw [one_mul] at h₁
  have hεCr : ε ≤ Cr * ε := le_mul_of_one_le_left hε.le (by linarith)
  have hsm : K.IsLastStageSmall Kd Q eMc Cs cs (K.B₃ * (Cr * ε)) (K.B₃ * (Cr * ε)) (Cr * ε) 0
      (Cs * (K.B₃ * (Cr * ε)) / 2) := by
    have := hsmall (a := Cr / 2 * ε) (α := K.B₃ * (Cr * ε)) (δ := 0)
      (ϑ := Cs * (K.B₃ * (Cr * ε)) / 2) (by positivity) h₂ (by linarith) hs₀.le (by linarith)
    rwa [show 2 * K.B₃ * (Cr / 2 * ε) = K.B₃ * (Cr * ε) by ring,
      show 2 * (Cr / 2 * ε) = Cr * ε by ring] at this
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  have H := h𝔫.minimiserHyp_stageLocalSeq hX hL P.depth
  set D := hX.stageLocalSeq hL 𝔫 P.depth with hD
  set Z := (C.pi n ℓ.ord_le).unionSites X with hZ
  set ζ := ℓ.boxShellActionWeight P.toOperationParams X
  set β := hX.boxLieField hL 𝔫.cubeTest.hG B' with hβ
  set x : ℝ := C.M * C.R (P.oldOrder n) with hx
  have hx₀ : 0 < x :=
    mul_pos (Nat.cast_pos.2 (pow_pos C.L_pos _)) (Nat.cast_pos.2 (pow_pos C.L_pos _))
  set S := 12 * P.depth * (100 * (C.L ^ 2 * C.M * C.R (P.oldOrder n + 1)) : ℝ) ^ 4 with hS'
  have hS₀ : 0 ≤ S := by positivity
  have hrows : D.lieRows 𝔫.cubeTest.hG β = hX.boxFieldRows hL 𝔫 B' :=
    hX.lieRows_boxLieField hL 𝔫 fun i hi b hb ↦ (hB' i hi b hb).1
  have hβδ (i b) : ‖LieSpace.val (β i b)‖ ≤ δ := hX.norm_val_boxLieField_le hL hδ hB' i b
  have hβn : ‖D.lieRows 𝔫.cubeTest.hG β‖ ≤ δ := (pi_norm_le_iff_of_nonneg hδ).2 fun c ↦ hβδ _ _
  rw [← hrows]
  -- the first orders vanish for `δ = 0`
  rcases hδ.eq_or_lt with rfl | hδ₀
  · have h₀ : D.lieRows 𝔫.cubeTest.hG β = (0 : ℂ) • D.lieRows 𝔫.cubeTest.hG β := by
      rw [zero_smul]
      exact norm_le_zero_iff.1 hβn
    rw [h₀, DomainSeq.supportBackgroundDeriv_smul, DomainSeq.supportBackgroundDeriv_smul,
      zero_smul, zero_smul, map_zero, map_zero, sub_self, norm_zero, mul_zero, zero_mul]
  -- the size of `tB'`
  set s := ε * Real.exp (-(Q.δ₂ / 8 * x)) with hs'
  have hs₁ : 0 < s := by positivity
  have hsε : s < ε := mul_lt_of_lt_one_right hε (by
    rw [← Real.exp_zero, Real.exp_lt_exp, neg_lt_zero]
    positivity)
  set t := s / δ with ht
  have ht₀ : 0 < t := by positivity
  have htδ : t * δ = s := div_mul_cancel₀ _ hδ₀.ne'
  have htrows : D.lieRows 𝔫.cubeTest.hG (t • β) = (t : ℂ) • D.lieRows 𝔫.cubeTest.hG β := by
    rw [map_smul, Complex.coe_smul]
  -- one base
  have key (V : Data G C.toScales) (U : GField G C.size) (hV : IsRegularData 𝔫.cubeTest.hr D Z V ε)
      (hU : IsMinimal 𝔫.cubeTest.hr D Z 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v V
        (SupportField.restrict _ U)) :
      IsRegularData 𝔫.cubeTest.hr D Z (Data.expMul 𝔫.cubeTest.hG (t • β) V) (Cr * ε) ∧
      plaquetteActionOn Z ζ U.toConfig = plaquetteActionOn Z ζ
        ((hX.localMinimiser hL 𝔫 P.depth V).extend 1).toConfig ∧
      ‖plaquetteActionOn Z ζ ((hX.localMinimiser hL 𝔫 P.depth
            (Data.expMul 𝔫.cubeTest.hG (t • β) V)).extend 1).toConfig -
          plaquetteActionOn Z ζ U.toConfig -
          t * fderiv ℂ (fun A ↦ plaquetteActionOn Z ζ
            (expMul ((C.spacing 0 : ℝ) : ℂ) A U.toConfig)) 0
            (D.supportBackgroundDeriv 𝔫.cubeTest.hG Z V U (Kd.Cd * ε) Kd.B₆
              (D.lieRows 𝔫.cubeTest.hG β))‖ ≤ C₁ * s ^ 2 * S := by
    obtain ⟨hreg, hexp⟩ := Hbase C hL 𝔫 h𝔫 n ℓ P X hX ε hε h₁ V U hV hU (t • β) s hs₁ hsε
      fun i b ↦ by
        rw [Pi.smul_apply, Pi.smul_apply, map_smul, norm_smul, Real.norm_of_nonneg ht₀.le, ← htδ]
        exact mul_le_mul_of_nonneg_left (hβδ i b) ht₀.le
    refine ⟨hreg, (hexp ζ).1, ?_⟩
    have := (hexp ζ).2
    rw [htrows, DomainSeq.supportBackgroundDeriv_smul, map_smul, smul_eq_mul] at this
    exact this.trans (mul_le_mul_of_nonneg_left (hX.sum_boxShellActionWeight_mul_le hL 𝔫 Z)
      (by positivity))
  obtain ⟨hreg₁, hact₁, hexp₁⟩ := key V₁ U₁ hV₁ hU₁
  obtain ⟨hreg₂, hact₂, hexp₂⟩ := key V₂ U₂ hV₂ hU₂
  -- the comparison of the configurations, at `tB'` and at `0`
  have hpair {W₁ W₂ : Data G C.toScales} (hW₁ : IsRegularData 𝔫.cubeTest.hr D Z W₁ (Cr * ε))
      (hW₂ : IsRegularData 𝔫.cubeTest.hr D Z W₂ (Cr * ε))
      (hW : ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.stageDataBonds hL 𝔫 P.depth i hi,
        b ∉ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) → W₂ i b.1 b.2 = W₁ i b.1 b.2) :=
    Label.IsSmallOld.IsLastStagePair.norm_action_boxShellActionWeight_sub_le
      (F₁ := (hX.localMinimiser hL 𝔫 P.depth W₁).extend 1)
      (F₂ := (hX.localMinimiser hL 𝔫 P.depth W₂).extend 1)
      ⟨by positivity, hW₁, hW₂, hW, SupportField.restrict_extend _ _,
        SupportField.restrict_extend _ _⟩ h𝔫 h𝔱 hQ hs hsm
  have hd₀ := hpair (hV₁.mono hεCr) (hV₂.mono hεCr) hV
  have hd₁ := hpair hreg₁ hreg₂ fun i hi b hb hbW ↦ by
    rw [Data.expMul_apply, Data.expMul_apply, hV i hi b hb hbW]
  rw [← hact₁, ← hact₂] at hd₀
  set T₁ := fderiv ℂ (fun A ↦ plaquetteActionOn Z ζ
    (expMul ((C.spacing 0 : ℝ) : ℂ) A U₁.toConfig)) 0
    (D.supportBackgroundDeriv 𝔫.cubeTest.hG Z V₁ U₁ (Kd.Cd * ε) Kd.B₆ (D.lieRows 𝔫.cubeTest.hG β))
  set T₂ := fderiv ℂ (fun A ↦ plaquetteActionOn Z ζ
    (expMul ((C.spacing 0 : ℝ) : ℂ) A U₂.toConfig)) 0
    (D.supportBackgroundDeriv 𝔫.cubeTest.hG Z V₂ U₂ (Kd.Cd * ε) Kd.B₆ (D.lieRows 𝔫.cubeTest.hG β))
  -- the difference quotient
  have hs₂ : s ^ 2 = ε ^ 2 * Real.exp (-(Q.δ₂ / 4 * x)) := by
    rw [hs', mul_pow, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  have hE : 40 * Q.Cc * Cs * (K.B₃ * (Cr * ε)) ^ 2 * Real.exp (-(Q.δ₂ / 4 * x)) * S =
      40 * Q.Cc * Cs * (K.B₃ * Cr) ^ 2 * s ^ 2 * S := by
    rw [hs₂]
    ring
  rw [hE] at hd₀ hd₁
  have hquot : t * ‖T₁ - T₂‖ ≤ (80 * Q.Cc * Cs * (K.B₃ * Cr) ^ 2 + 2 * C₁) * s ^ 2 * S := by
    refine (mul_norm_sub_le_of_expansions ht₀.le hd₀ hd₁ hexp₁ hexp₂).trans_eq ?_
    ring
  refine le_of_mul_le_mul_left (hquot.trans_eq ?_) ht₀
  have hfin : (80 * Q.Cc * Cs * (K.B₃ * Cr) ^ 2 + 2 * C₁) * s ^ 2 * S =
      (80 * Q.Cc * Cs * (K.B₃ * Cr) ^ 2 + 2 * C₁) * (t * δ) *
        (ε * Real.exp (-(Q.δ₂ / 8 * x))) * S := by
    rw [htδ, ← hs']
    ring
  rw [hfin, hS']
  ring

/-- **The background of the box is minimal for the last sequence** (Core, the proof of
`prop:wilson-terms`, step (5b), "The weight at `U^♮_0`"; `prop:comparison`(i)): a reference field
of the last stage is minimal on `X` for its averages and `{Ω^X_i}`. -/
theorem Label.IsSmallOld.LastStageFields.isMinimal_averages {C : CubeSystem} {n : ℕ}
    {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {α δ ϑ : ℝ}
    {B' : ∀ i, Fin 4 × Site (C.cellNum i) → Mat} {W : Data G C.toScales} {U₀ : GField G C.size}
    (h : hX.LastStageFields hL 𝔫 α δ ϑ B' W U₀) (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc)
    (hα : (C.L : ℝ) ^ 2 * α ≤ regAvgSmallConst G 𝔫.cubeTest.r C.L)
    (hα₁ : 2 * ((C.L : ℝ) ^ 2 * α) ≤ K.a₁v) :
    IsMinimal 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth) ((C.pi n ℓ.ord_le).unionSites X)
      𝔫.cubeTest.hG 𝔫.cubeTest.a₀v (Data.averages 𝔫.cubeTest.hr U₀)
      (SupportField.restrict _ U₀) :=
  have H := h𝔫.minimiserHyp_freeSeq ℓ.ord_le (CubeGrid.isUnion_unionSites X)
  have H' := h𝔫.minimiserHyp_stageLocalSeq hX hL P.depth
  have hΩ := hX.stageLocalSeq_depth_Ω_subset_freeSeq_Ω hL 𝔫
  H'.minimalOrbit.isMinimal_of_isCritical H'.two_mul_L_le H'.containsLayerBlocks
    (by have := h.α_nonneg; positivity) (hα₁.trans h𝔫.a₁v_eq.ge)
    (h.isRegularData_averages_of_Ω_subset H'.two_mul_L_le H'.hasCollar Subset.rfl hΩ hα)
    (h.isCritical.restrict_averages_of_Ω_subset hΩ H.two_mul_L_le H'.two_mul_L_le H.hasCollar
      H'.hasCollar Subset.rfl)

/-- **The comparison of the first orders at the base of the Wilson terms and at the background of
the box** (Core, the proof of `prop:wilson-terms`, step (5b), "The comparison on `Y`").  In the
setting of `HasSupportMovedMinimiser.exists_norm_fderiv_boxShellAction_sub_le`, with a smaller `ε₀`
and the same `C₀`: let `U^♮_0 ∈ 𝔘_X(α)` be a reference field (`LastStageReference`) for the data
`W₀` of the last stage with `0` in the place of `B'`, let `W₀` be regular with the constant `ε`,
`2L²α ≤ ε ≤ ε₀`, and let `U₀` continue the minimal configuration for `W₀`.  Then the first orders at
`(W₀, U₀)` and at `U^♮_0` with its averages differ by at most
`C₀ (M R_{h+1})⁴ N ε δ e^{-⅛ δ₂ M R_h}`, for `B'` on `𝐁_0` with `‖B'‖ ≤ δ`. -/
theorem HasSupportMovedMinimiser.exists_norm_fderiv_boxShellAction_reference_sub_le
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    (hQ : K.TwoMinimisersComparison hr hG eMc Kd Q) :
    ∃ ε₀ C₀ : ℝ, 0 < ε₀ ∧ 0 ≤ C₀ ∧
      ∀ (C : CubeSystem) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G),
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
        (hX : ℓ.IsSmallOld P.toOperationParams X),
      ∀ ε α ϑ : ℝ, 0 < ε → ε ≤ ε₀ → 2 * ((C.L : ℝ) ^ 2 * α) ≤ ε →
      ∀ (W₀ : Data G C.toScales) (U' U₀ : GField G C.size),
      hX.LastStageReference hL 𝔫 α ε 0 ϑ (fun _ _ ↦ 0) W₀ U' →
      SupportField.restrict _ U₀ = hX.localMinimiser hL 𝔫 P.depth W₀ →
      ∀ (B' : ∀ i, Fin 4 × Site (C.cellNum i) → Mat) (δ : ℝ), 0 ≤ δ →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, B' i b ∈ G.lie ∧ ‖B' i b‖ ≤ δ) →
      ‖fderiv ℂ (fun A ↦ plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X)
            (ℓ.boxShellActionWeight P.toOperationParams X)
            (expMul ((C.spacing 0 : ℝ) : ℂ) A U₀.toConfig)) 0
            ((hX.stageLocalSeq hL 𝔫 P.depth).supportBackgroundDeriv 𝔫.cubeTest.hG
              ((C.pi n ℓ.ord_le).unionSites X) W₀ U₀ (Kd.Cd * ε) Kd.B₆ (hX.boxFieldRows hL 𝔫 B')) -
          fderiv ℂ (fun A ↦ plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X)
            (ℓ.boxShellActionWeight P.toOperationParams X)
            (expMul ((C.spacing 0 : ℝ) : ℂ) A U'.toConfig)) 0
            ((hX.stageLocalSeq hL 𝔫 P.depth).supportBackgroundDeriv 𝔫.cubeTest.hG
              ((C.pi n ℓ.ord_le).unionSites X) (Data.averages 𝔫.cubeTest.hr U') U' (Kd.Cd * ε)
              Kd.B₆ (hX.boxFieldRows hL 𝔫 B'))‖ ≤
        C₀ * (C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.depth * ε * δ *
          Real.exp (-(Q.δ₂ / 8 * (C.M * C.R (P.oldOrder n)))) := by
  obtain ⟨ε₀, C₀, hε₀, hC₀, H⟩ := hS.exists_norm_fderiv_boxShellAction_sub_le hMc hQ
  refine ⟨min ε₀ (min (2 * regAvgSmallConst G r L) K.a₁v), C₀, lt_min hε₀ (lt_min
    (mul_pos two_pos (regAvgSmallConst_pos G hr.pos K.L_pos)) K.a₁v_pos), hC₀, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX ε α ϑ hε hεε₀ hαε W₀ U' U₀ h hU₀
  obtain ⟨hε₁, hε₂, hε₃⟩ := by simpa only [le_min_iff] using hεε₀
  have hα : (C.L : ℝ) ^ 2 * α ≤ regAvgSmallConst G 𝔫.cubeTest.r C.L := by
    rw [h𝔫.r_eq, h𝔫.L_eq] at *
    linarith
  have H₀ := h𝔫.minimiserHyp_stageLocalSeq hX hL P.depth
  refine H C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX ε hε hε₁ W₀ _ U₀ U' h.isRegularData
    ((h.isRegularData_averages_of_Ω_subset H₀.two_mul_L_le H₀.hasCollar Subset.rfl
      (hX.stageLocalSeq_depth_Ω_subset_freeSeq_Ω hL 𝔫) hα).mono hαε) (fun i hi b hb hbW ↦ ?_)
    (hU₀ ▸ H₀.minimalOrbit.isMinimal_of_isCritical H₀.two_mul_L_le H₀.containsLayerBlocks hε.le
      (hε₃.trans h𝔫.a₁v_eq.ge) h.isRegularData
      (Label.IsSmallOld.isCritical_localMinimiser h𝔫 hε₃ h.isRegularData).1)
    (h.isMinimal_averages h𝔫 hα (hαε.trans hε₃))
  by_cases hbB : b ∈ hX.boxBonds hL i hi
  · refine Subtype.ext ((h.eq_expU_mul i hi b hb hbB).trans ?_).symm
    rw [smul_zero, expU_zero, one_mul]
  · exact (h.eq_averages i hi b hb hbB hbW).symm

end CoreLean.WilsonLoop
