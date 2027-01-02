module

public import CoreLean.WilsonLoop.Core.LevelRegularFamily
public import CoreLean.WilsonLoop.Core.RegularTermsPolarisation

/-!
# Polarisation kernels with a bound linear in the size of the terms

In [WL] `prop:coefficients`(i) the fluctuation part of `eq:beta-split` has a bound that
decreases with the fluctuation threshold. To estimate its moment
(`eq:polarisation-coefficient`), the kernel estimate must retain that factor.

* `RegularTermsPresentation.isExpDecay_polarisationKernel` gives the decay of Core
  `prop:polarisation`(i) at the explicit constants of the polarisation property.
* `exists_linear_kernel_bound` chooses the prefactor and rate before the term bound.
* `ZeroCouplingSetting.exists_linear_kernel_bound_level` applies this estimate to all
  levels of the chain with a single choice of radii.

## Implementation notes

The lattice coordinates are in units of the level. The factor `N` converts the matrix
trace used by `polForm` to the normalised trace of [WL]. The estimate
`exists_polarisationKernel_bounds` also gives the moments, but chooses its constant
after `E`. Here `polC9_eq_mul` separates `E` from the decay constant before passing to
the levels. The radius restriction needed for the presentation is independent of `E`.
-/

public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Lattices RetainedSmallField Polarisation GaugeGroup

/-- The constant in Core `prop:polarisation`(i) with the term bound factored out.
In `Cover.polC9` the bound `E` is included, while the source writes `C₉ E` explicitly. -/
theorem polC9_eq_mul (a₆ C₂₀ δ Ct a b E M : ℝ) :
    Cover.polC9 a₆ C₂₀ δ Ct a b E M = Cover.polC9 a₆ C₂₀ δ Ct a b 1 M * E := by
  simp only [Cover.polC9, mul_one, mul_assoc]

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- Core `prop:polarisation`(i) for a function given by regular terms. At the constants
of `PolarisationProperty` the prefactor is `N` times `polC9`, which includes the bound
`E` of the terms. The distance is the sup norm of the centred coordinates. -/
theorem RegularTermsPresentation.isExpDecay_polarisationKernel
    {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {m₀ j c : ℕ} [NeZero c]
    {a b E κ a₆ C₂₀ δ Ct : ℝ} {f : (Fin 4 × Site c → LieSpace hG) → ℝ}
    (r : RegularTermsPresentation hG R₀ P₀ m₀ a b E κ j f)
    (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hsimple : G.IsSimple) (hP₀ : P₀.Good)
    (hpol : Cover.PolarisationProperty G hG R₀ P₀ a₆ C₂₀ δ Ct) (hδ : 0 ≤ δ)
    (ha : 0 < a) (hb : 0 < b) (hE : 0 < E) (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ)
    (μ ν : Fin 4) :
    IsExpDecay (N * Cover.polC9 a₆ C₂₀ δ Ct a b E ((R₀.L : ℝ) ^ m₀))
      (min δ ((R₀.L : ℝ) ^ m₀)⁻¹ / 4) fun x ↦ ‖polarisationKernel f μ ν x‖ := by
  obtain ⟨P, hP, -, hdec, -⟩ := hpol r.S r.Q r.L_eq r.sameNumbers r.ϱ_le r.blockSize_le
    r.βd_le r.one_le r.le_k r.chart ha hb hE hκ r.terms.toOldFamily
  have hΦ := r.contDiffAt_polPhi hGc hconn hP₀ ha hb
  refine isExpDecay_of_forall_le (by positivity) fun x i ↦ ?_
  rw [abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs,
    r.polarisationKernel_eq hsimple hΦ P hP, abs_mul, Nat.abs_cast, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) (Nat.cast_nonneg N)
  have hx := polK_decay r.S r.Q r.le_k P (by positivity) hdec μ ν
    (Site.cast r.nn_eq.symm x) i
  simpa only [nc, Site.valMinAbs_cast_apply, r.L_eq, r.mM_eq, Cover.polC9] using hx

variable [CompactSpace G.carrier] {L : ℕ}

/-- Core `prop:polarisation`(i) at its rate threshold `κ₁`, as used in [WL] `prop:coefficients`(i).
For fixed block data and radii, the same positive `A` and `δ` work for every positive term bound
`E` and every presentation. -/
theorem exists_linear_kernel_bound [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (R₀ : SeqDom) (P₀ : DerivedConstants G.lieInput_of_compactSpace R₀.L)
    (hP₀ : P₀.Good) (m₀ : ℕ) {a b κ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∀ {E : ℝ}, 0 < E → ∀ {j c : ℕ} [NeZero c]
      {f : (Fin 4 × Site c → LieSpace G.lieInput_of_compactSpace) → ℝ},
      RegularTermsPresentation G.lieInput_of_compactSpace R₀ P₀ m₀ a b E κ j f →
      ∀ μ ν : Fin 4, IsExpDecay (A * E) δ fun x ↦ ‖polarisationKernel f μ ν x‖ := by
  obtain ⟨a₆, C₂₀, δ, Ct, -, -, hδ, -, hpol⟩ :=
    Cover.prop_polarisation_property G G.lieInput_of_compactSpace G.isClosed_mats
      G.isConnected_carrier R₀ P₀ hP₀ (hsimple.simpleLie _)
  let M := (R₀.L : ℝ) ^ m₀
  have hM : 0 < M := pow_pos (Nat.cast_pos.mpr R₀.Lpos) m₀
  let C := N * Cover.polC9 a₆ C₂₀ δ Ct a b 1 M
  refine ⟨1 + |C|, min δ M⁻¹ / 4, by positivity, by positivity, ?_⟩
  intro E hE j c _ f r μ ν
  have hdec := r.isExpDecay_polarisationKernel G.isClosed_mats G.isConnected_carrier hsimple
    hP₀ hpol hδ.le ha hb hE hκ μ ν
  refine hdec.mono ?_ le_rfl
  rw [polC9_eq_mul, ← mul_assoc]
  have hC : C ≤ 1 + |C| := (le_abs_self C).trans (le_add_of_nonneg_left zero_le_one)
  exact mul_le_mul_of_nonneg_right hC hE.le

/-- The kernel estimate for [WL] `prop:coefficients`(i) on every torus of the chain.
For any regular terms giving `f` near zero up to a constant (`IsFamilyOf`), the kernel
decays with prefactor `A * E`. Only the radii of `α` are used, so the bound `E` can
vary with the step as in Core `thm:fluctuation-integral`(iii) and `eq:step-family`. -/
theorem ZeroCouplingSetting.exists_linear_kernel_bound_level [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) (hL : Odd L) (K : RegularFamilyNumbers G L)
    (P : ZeroCouplingSetting G L) (hM : K.A.blockThreshold ≤ L ^ P.e)
    (α : RegularFamilyConstants) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∀ {E : ℝ}, 0 < E → ∀ {n m : ℕ} {j : Fin (n + 1)}
      {f : (Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) →
        LieSpace G.lieInput_of_compactSpace) → ℝ}
      (T : RegularTerms (P.levelPairSetting K.A hM n m j j.is_le) (j + 1) α.α₀ α.α₁ E K.κ)
      {z : ℂ}, IsFamilyOf f T.E z →
        ∀ μ ν : Fin 4, IsExpDecay (A * E) δ fun x ↦ ‖polarisationKernel f μ ν x‖ := by
  obtain ⟨a, ha, hc⟩ := exists_eventually_currentPair_levelPairSetting_mem hL K.isAdmissible
  obtain ⟨A, δ, hA, hδ, hbound⟩ := exists_linear_kernel_bound hsimple
    (refSeqDom L hL K.A.three_le_L) K.P₀ K.isAdmissible.good P.e
    (lt_min α.α₀_pos ha) (lt_min α.α₁_pos ha) (le_polarisationKappa.trans K.le_κ)
  refine ⟨A, δ, hA, hδ, ?_⟩
  intro E hE n m j f T z hf
  exact hbound hE (P.familyPairSettingPresentation hL K.isAdmissible hM
    (hc P hM α.α₀_pos α.α₁_pos) T z hf)

end CoreLean.WilsonLoop
