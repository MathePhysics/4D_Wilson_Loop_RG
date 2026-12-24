module

public import CoreLean.LADirectHolo

@[expose] public section

/-! # The constituents of the first kind are holomorphic in the pair and in the field

`cor:direct-terms`(i): "`𝖪_𝔠` is holomorphic in the pair and in `𝓗`", and the proof of `prop:localised-action`, "(ii):
holomorphy": the constituents of the first kind are formed at the restrictions of a pair which depends holomorphically on
a parameter. `directTerm_family_differentiableAt` and `KDirect_family_analyticAt` are `directTerm_differentiableAt` and
`KDirect_analyticAt` along a family `qf` of pairs with differentiable coordinates (`pairCoords`), jointly in the
parameter and the field: the holomorphy of `DirectTermsI` is stated for families of pairs.
* `directTerm_family_differentiableAt`, `KDirect_family_analyticAt`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The integrand of the constituents of the first kind is jointly holomorphic in `(w, 𝓗, t)`** along a family
of pairs `qf`, for `|t| < c` once the
bounds of `cor:direct-terms`(i) hold at `h/c` (`direct_terms_i` at `c𝓗` and `t/c`, `directTerm_smul`, in the coordinates
of a basis of `Form1 × ℂ`). -/
theorem directTerm_family_differentiableAt {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {a₆ c₁₅ : ℝ}
    (hDT : DirectTermsI G hG R₀ P₀ a₆ c₁₅) {S : SeqDom} (Q : PairSetting hG S) (hSL : S.L = R₀.L)
    (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM)
    {j : ℕ} (hj : j ≤ S.k) {α₀ α₁ : ℝ} (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hα₀a : α₀ ≤ a₆) (hα₁a : α₁ ≤ a₆)
    {E₀ κ : ℝ} (T : RegularTerms Q j α₀ α₁ E₀ κ) {X : Set (Tor (ellT S.L S.mT))} (hX : IsLocDomain S j X)
    {z : Tor (ellT S.L S.mT)} (hz : z ∈ S.TL j ∩ X) {h c : ℝ} (hh : 0 < h) (hc : 0 ≤ c)
    (hhα : h ≤ c₁₅ * min α₀ α₁ / 3) {ζ : Site (SequenceAverages.N0 S) → ℝ} (hζ : ZetaBounds S X j c ζ)
    {Wp : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [FiniteDimensional ℂ Wp]
    (qf : Wp → PairOn (N := N) S X)
    (hN : 2 * (S.L ^ j + 2) < SequenceAverages.N0 S)
    {cs : ℝ} (hcs : 0 < cs) {W : Set (Wp × Form1 N (SequenceAverages.N0 S))} (hW : IsOpen W)
    (hqf : ∀ p ∈ W, DifferentiableAt ℂ (fun w => pairCoords S (qf w)) p.1)
    (hWF : ∀ p ∈ W, ∃ (U : SupportedConfig S (fineSet S X) N) (A' : XBonds S X → Matrix (Fin N) (Fin N) ℂ),
      PairSpaceRep Q j X (α₀ / 2) (α₁ / 2) (α₀ / 2) (qf p.1) U A' ∧
      FieldBounds S X j (supportedConfigValue S (fineSet S X) U) Q.βd (h / cs) (formProj hG p.2))
    {H' : (Wp × Form1 N (SequenceAverages.N0 S))} (hH' : H' ∈ W) {t' : ℂ} (ht' : ‖t'‖ < cs) :
    DifferentiableAt ℂ (fun p : (Wp × Form1 N (SequenceAverages.N0 S)) × ℂ =>
      directTerm S hG T.E z (qf p.1.1) (restrictH X (formProj hG p.1.2)) ζ p.2) (H', t') := by
  obtain ⟨-, hholo⟩ := hDT S Q hSL hSame hϱ hM hj hα₀ hα₁ hα₀a hα₁a T hX hz hh hc hhα hζ
  obtain ⟨e⟩ : Nonempty (((Wp × Form1 N (SequenceAverages.N0 S)) × ℂ) ≃L[ℂ]
      (Fin (Module.finrank ℂ ((Wp × Form1 N (SequenceAverages.N0 S)) × ℂ)) → ℂ)) :=
    ⟨(Module.finBasis ℂ _).equivFun.toContinuousLinearEquiv⟩
  -- the open set of the parameters
  have hOo : IsOpen (e.symm ⁻¹' (W ×ˢ Metric.ball (0 : ℂ) cs)) :=
    (hW.prod Metric.isOpen_ball).preimage e.symm.continuous
  have hcc : e (H', t') ∈ e.symm ⁻¹' (W ×ˢ Metric.ball (0 : ℂ) cs) := by
    show e.symm (e (H', t')) ∈ W ×ˢ Metric.ball (0 : ℂ) cs
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact ⟨hH', by rwa [Metric.mem_ball, dist_zero_right]⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hOo _ hcc
  have hpoly : polydisc (e (H', t')) (fun _ => r) ⊆ e.symm ⁻¹' (W ×ˢ Metric.ball (0 : ℂ) cs) := fun w hw =>
    hball (by
      rw [Metric.mem_ball, dist_pi_lt_iff hr]
      intro i; rw [dist_eq_norm]; exact hw i)
  -- the families
  have hcs' : (cs : ℂ) ≠ 0 := by exact_mod_cast hcs.ne'
  have hHf : DifferentiableOn ℂ (fun w => (cs : ℂ) • restrictHL S X (formProj hG (e.symm w).1.2))
      (polydisc (e (H', t')) fun _ => r) := by
    have h0 : Differentiable ℂ (fun w => restrictHL S X (formProj hG (e.symm w).1.2)) :=
      (restrictHL S X).differentiable.comp ((formProj hG).differentiable.comp
        ((differentiable_snd.comp differentiable_fst).comp e.symm.differentiable))
    exact (h0.const_smul (cs : ℂ)).differentiableOn
  have htf : DifferentiableOn ℂ (fun w => (e.symm w).2 / cs) (polydisc (e (H', t')) fun _ => r) := by
    have h1 : Differentiable ℂ (fun w => (e.symm w).2) := differentiable_snd.comp e.symm.differentiable
    have e1 : (fun w => (e.symm w).2 / (cs : ℂ)) = fun w => (cs : ℂ)⁻¹ • (e.symm w).2 :=
      funext fun w => by rw [smul_eq_mul, div_eq_inv_mul]
    rw [e1]
    exact (h1.const_smul ((cs : ℂ)⁻¹)).differentiableOn
  have hd := hholo (e (H', t')) (fun _ => r) (fun w => qf (e.symm w).1.1)
    (fun w => (cs : ℂ) • restrictHL S X (formProj hG (e.symm w).1.2)) (fun w => (e.symm w).2 / cs)
    (fun w hw => (DifferentiableAt.comp (g := fun v => pairCoords S (qf v)) (f := fun w => (e.symm w).1.1) w
      (hqf _ (hpoly hw).1)
      (((differentiable_fst.comp differentiable_fst).comp e.symm.differentiable) w)).differentiableWithinAt) hHf htf
    (fun w hw => by
      obtain ⟨hW1, hW2⟩ := hpoly hw
      obtain ⟨U, A', hq, hF⟩ := hWF _ hW1
      have hFr : FieldBounds S X j (supportedConfigValue S (fineSet S X) U) Q.βd (h / cs)
          (restrictH X (formProj hG (e.symm w).1.2)) := hF.congr hN fun μ x hx => (restrictH_eq _ hx).symm
      have hFs := hFr.smul (s := (cs : ℂ)) (ρ := cs) (by rw [Complex.norm_real, Real.norm_of_nonneg hcs.le])
      rw [mul_div_cancel₀ h hcs.ne'] at hFs
      refine ⟨⟨U, A', hq, by rw [restrictHL_apply]; exact hFs⟩, fun μ x => ?_, ?_⟩
      · rw [restrictHL_apply]
        exact (G.lieCSubmodule hG).smul_mem _ (restrictH_lie hG (formProj_mem hG _) μ x)
      · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hcs.le, div_le_one hcs]
        rw [Metric.mem_ball, dist_zero_right] at hW2
        exact hW2.le)
  -- the scaling
  have hval : ∀ w, directTerm S hG T.E z (qf (e.symm w).1.1) ((cs : ℂ) • restrictHL S X (formProj hG (e.symm w).1.2)) ζ
      ((e.symm w).2 / cs) = (cs : ℂ) * directTerm S hG T.E z (qf (e.symm w).1.1) (restrictH X (formProj hG (e.symm w).1.2)) ζ
        (e.symm w).2 := fun w => by
    rw [restrictHL_apply]
    exact directTerm_smul S hG T.E z (qf (e.symm w).1.1) _ ζ _ hcs'
  have hda : DifferentiableAt ℂ (fun w => directTerm S hG T.E z (qf (e.symm w).1.1) ((cs : ℂ) • restrictHL S X
      (formProj hG (e.symm w).1.2)) ζ ((e.symm w).2 / cs)) (e (H', t')) :=
    hd.differentiableAt ((isOpen_polydisc _ _).mem_nhds fun i => by simp [hr])
  have he1 : (fun w => directTerm S hG T.E z (qf (e.symm w).1.1) (restrictH X (formProj hG (e.symm w).1.2)) ζ (e.symm w).2) =
      fun w => (cs : ℂ)⁻¹ * directTerm S hG T.E z (qf (e.symm w).1.1) ((cs : ℂ) • restrictHL S X (formProj hG (e.symm w).1.2)) ζ
        ((e.symm w).2 / cs) := funext fun w => by
    rw [hval, ← mul_assoc, inv_mul_cancel₀ hcs', one_mul]
  have hda' : DifferentiableAt ℂ
      (fun w => directTerm S hG T.E z (qf (e.symm w).1.1) (restrictH X (formProj hG (e.symm w).1.2)) ζ (e.symm w).2) (e (H', t')) := by
    rw [he1]; exact hda.const_mul _
  have h2 := hda'.comp (H', t') e.differentiableAt
  have he2 : ((fun w => directTerm S hG T.E z (qf (e.symm w).1.1) (restrictH X (formProj hG (e.symm w).1.2)) ζ (e.symm w).2) ∘ e) =
      fun p : (Wp × Form1 N (SequenceAverages.N0 S)) × ℂ => directTerm S hG T.E z (qf p.1.1) (restrictH X (formProj hG p.1.2)) ζ p.2 :=
    funext fun p => by simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
  rw [he2] at h2
  exact h2

/-- **The constituent of the first kind is analytic jointly in the parameter of a family of pairs and in the
field**, near a field with room
in the bounds (`directTerm_differentiableAt`; the integrand is jointly analytic on `W × {|t| < c}`, hence `C¹`, and
`intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv` differentiates under the integral). -/
theorem KDirect_family_analyticAt {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {a₆ c₁₅ : ℝ}
    (hDT : DirectTermsI G hG R₀ P₀ a₆ c₁₅) {S : SeqDom} (Q : PairSetting hG S) (hSL : S.L = R₀.L)
    (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM)
    {j : ℕ} (hj : j ≤ S.k) {α₀ α₁ : ℝ} (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hα₀a : α₀ ≤ a₆) (hα₁a : α₁ ≤ a₆)
    {E₀ κ : ℝ} (T : RegularTerms Q j α₀ α₁ E₀ κ) {X : Set (Tor (ellT S.L S.mT))} (hX : IsLocDomain S j X)
    {z : Tor (ellT S.L S.mT)} (hz : z ∈ S.TL j ∩ X) {h c : ℝ} (hh : 0 < h) (hc : 0 ≤ c)
    (hhα : h ≤ c₁₅ * min α₀ α₁ / 3) {n : ℕ} (i : GIdx S n) (hζ : ZetaBounds S X j c (zetaSite i))
    {Wp : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [FiniteDimensional ℂ Wp]
    (qf : Wp → PairOn (N := N) S X)
    (hN : 2 * (S.L ^ j + 2) < SequenceAverages.N0 S)
    {cs : ℝ} (hcs : 1 < cs) {W : Set (Wp × Form1 N (SequenceAverages.N0 S))} (hW : IsOpen W)
    (hqf : ∀ p ∈ W, DifferentiableAt ℂ (fun w => pairCoords S (qf w)) p.1)
    (hWF : ∀ p ∈ W, ∃ (U : SupportedConfig S (fineSet S X) N) (A' : XBonds S X → Matrix (Fin N) (Fin N) ℂ),
      PairSpaceRep Q j X (α₀ / 2) (α₁ / 2) (α₀ / 2) (qf p.1) U A' ∧
      FieldBounds S X j (supportedConfigValue S (fineSet S X) U) Q.βd (h / cs) (formProj hG p.2))
    {H₀ : (Wp × Form1 N (SequenceAverages.N0 S))} (hH₀ : H₀ ∈ W) :
    AnalyticAt ℂ (fun p : (Wp × Form1 N (SequenceAverages.N0 S)) => KDirect (n := n) hG T.E z i (qf p.1) (formProj hG p.2)) H₀ := by
  have hcs0 : 0 < cs := by linarith
  set Ψ : (Wp × Form1 N (SequenceAverages.N0 S)) × ℂ → ℂ :=
    fun p => directTerm S hG T.E z (qf p.1.1) (restrictH X (formProj hG p.1.2)) (zetaSite i) p.2 with hΨ
  have hΨd : ∀ p ∈ W ×ˢ Metric.ball (0 : ℂ) cs, DifferentiableAt ℂ Ψ p := fun p hp => by
    obtain ⟨h1, h2⟩ := hp
    rw [Metric.mem_ball, dist_zero_right] at h2
    exact directTerm_family_differentiableAt hDT Q hSL hSame hϱ hM hj hα₀ hα₁ hα₀a hα₁a T hX hz hh hc hhα hζ qf hN
      hcs0 hW hqf hWF h1 h2
  have hO : IsOpen (W ×ˢ Metric.ball (0 : ℂ) cs) := hW.prod Metric.isOpen_ball
  have hΨa : AnalyticOnNhd ℂ Ψ (W ×ˢ Metric.ball (0 : ℂ) cs) :=
    HoloOsgood.analyticOnNhd_of_differentiableOn hO fun p hp => (hΨd p hp).differentiableWithinAt
  have hmem : ∀ H ∈ W, ∀ t ∈ Set.uIcc (0 : ℝ) 1, ((H, (t : ℂ)) : (Wp × Form1 N (SequenceAverages.N0 S)) × ℂ) ∈
      W ×ˢ Metric.ball (0 : ℂ) cs := fun H hH t ht => by
    refine ⟨hH, ?_⟩
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [abs_of_nonneg ht.1]; linarith [ht.2]
  refine HoloOsgood.analyticAt_of_eventually_differentiableAt ?_
  filter_upwards [hW.mem_nhds hH₀] with H' hH'
  -- differentiation under the integral
  have hF₁ : ContinuousOn (Function.uncurry fun (H : (Wp × Form1 N (SequenceAverages.N0 S))) (t : ℝ) => Ψ (H, (t : ℂ)))
      (W ×ˢ Set.uIcc (0 : ℝ) 1) := fun x hx => by
    have hc := (hΨd _ (hmem x.1 hx.1 x.2 hx.2)).continuousAt
    have hcont : Continuous (fun y : (Wp × Form1 N (SequenceAverages.N0 S)) × ℝ =>
        ((y.1, (y.2 : ℂ)) : (Wp × Form1 N (SequenceAverages.N0 S)) × ℂ)) :=
      continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd)
    exact (ContinuousAt.comp (g := Ψ) (f := fun y : (Wp × Form1 N (SequenceAverages.N0 S)) × ℝ =>
      ((y.1, (y.2 : ℂ)) : (Wp × Form1 N (SequenceAverages.N0 S)) × ℂ)) hc hcont.continuousAt).continuousWithinAt
  have hF₂ : ∀ t ∈ Set.uIcc (0 : ℝ) 1, DifferentiableOn ℂ (fun H => Ψ (H, (t : ℂ))) W := fun t ht H hH =>
    (DifferentiableAt.comp (g := Ψ) (f := fun y : (Wp × Form1 N (SequenceAverages.N0 S)) => (y, (t : ℂ))) H
      (hΨd _ (hmem H hH t ht)) (differentiableAt_id.prodMk (differentiableAt_const _))).differentiableWithinAt
  have hF₃ : ContinuousOn (fun x : (Wp × Form1 N (SequenceAverages.N0 S)) × ℝ =>
      fderiv ℂ (fun y => Ψ (y, (x.2 : ℂ))) x.1) (W ×ˢ Set.uIcc (0 : ℝ) 1) := by
    have hfd : ContinuousOn (fun p => fderiv ℂ Ψ p) (W ×ˢ Metric.ball (0 : ℂ) cs) :=
      (hΨa.fderiv).continuousOn
    have e : ∀ x ∈ W ×ˢ Set.uIcc (0 : ℝ) 1, fderiv ℂ (fun y => Ψ (y, (x.2 : ℂ))) x.1 =
        (fderiv ℂ Ψ (x.1, (x.2 : ℂ))).comp (ContinuousLinearMap.inl ℂ _ ℂ) := fun x hx => by
      have h1 := (hΨd _ (hmem x.1 hx.1 x.2 hx.2)).hasFDerivAt
      have h2 : HasFDerivAt (fun y : (Wp × Form1 N (SequenceAverages.N0 S)) => (y, (x.2 : ℂ)))
          (ContinuousLinearMap.inl ℂ _ ℂ) x.1 := hasFDerivAt_prodMk_left (𝕜 := ℂ) x.1 (x.2 : ℂ)
      exact (h1.comp x.1 h2).fderiv
    have hcont : Continuous (fun y : (Wp × Form1 N (SequenceAverages.N0 S)) × ℝ =>
        ((y.1, (y.2 : ℂ)) : (Wp × Form1 N (SequenceAverages.N0 S)) × ℂ)) :=
      continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd)
    have hc1 : ContinuousOn (fun x : (Wp × Form1 N (SequenceAverages.N0 S)) × ℝ => fderiv ℂ Ψ (x.1, (x.2 : ℂ)))
        (W ×ˢ Set.uIcc (0 : ℝ) 1) :=
      ContinuousOn.comp (g := fun p => fderiv ℂ Ψ p) (f := fun y : (Wp × Form1 N (SequenceAverages.N0 S)) × ℝ =>
        ((y.1, (y.2 : ℂ)) : (Wp × Form1 N (SequenceAverages.N0 S)) × ℂ)) hfd hcont.continuousOn
        fun x hx => hmem x.1 hx.1 x.2 hx.2
    refine ContinuousOn.congr ?_ e
    exact hc1.clm_comp continuousOn_const
  have hD := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (μ := MeasureTheory.volume)
    (hW.mem_nhds hH') hF₁ hF₂ hF₃
  exact hD.differentiableAt

end RetainedSmallField
end CoreLean
