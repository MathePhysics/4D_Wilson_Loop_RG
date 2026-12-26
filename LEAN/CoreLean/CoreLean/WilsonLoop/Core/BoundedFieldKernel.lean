module

public import CoreLean.WilsonLoop.Core.TorusFourierLimit
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Maps of the fields with a summable kernel have a bounded symbol

Let `T` be maps from the fields of the top lattice to those of a finer one which commute with the
translations.  If their kernels, with the weight `1 + |y|` of the distance to the bond `y` of the
top lattice, are summable with a bound which depends neither on the torus nor on the number of the
points of a cell, then the symbol of `T` is bounded in the norm of the supremum on the cell, with
its first derivative in the momentum (Supplement `S-prop:current-terms`(d)): the symbol at a
momentum `p` of a torus is `Σ_y e^{ip·y} T(x, y)`, and the momenta of the large tori are dense.

## Main statements

* `isBoundedFieldMap_of_sum_single_le`: the bounded symbol, given a continuous periodic one.

## References

* Supplement `S-prop:current-terms`(d), `S-sec:symbols` ("Symbols").
-/

@[expose] public section

open Filter Representation AddAction
open scoped Real

noncomputable section

namespace CoreLean.WilsonLoop

open scoped LinearMap.ModuleTopology Topology

attribute [local instance] AddAction.prodSnd

/-- **A Lipschitz bound passes from the momenta of growing tori to every pair of points.** -/
theorem norm_sub_le_of_eventually_torusMomenta {ι α F : Type*} [Fintype ι] {l : Filter α} [l.NeBot]
    {K : α → ℕ} [∀ a, NeZero (K a)] (hK : Tendsto K l atTop) [NormedAddCommGroup F]
    {f : EuclideanSpace ℝ ι → F} (hf : Continuous f) {M : ℝ}
    (h : ∀ᶠ a in l, ∀ p ∈ torusMomenta ι (K a), ∀ p' ∈ torusMomenta ι (K a),
      ‖f p - f p'‖ ≤ M * ‖p - p'‖) (x x' : EuclideanSpace ℝ ι) : ‖f x - f x'‖ ≤ M * ‖x - x'‖ := by
  have key (x : EuclideanSpace ℝ ι) : ∃ y : α → EuclideanSpace ℝ ι,
      (∀ a, y a ∈ torusMomenta ι (K a)) ∧ Tendsto y l (𝓝 x) := by
    choose y hy hx using fun a ↦ exists_mem_torusMomenta_norm_sub_le (N := K a) x
    refine ⟨y, hy, tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun a ↦ (norm_sub_rev _ _).trans_le (hx a)) ?_)⟩
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat π).comp hK).mul_const
      (√(Fintype.card ι : ℝ))
  obtain ⟨y, hy, hx⟩ := key x
  obtain ⟨y', hy', hx'⟩ := key x'
  refine le_of_tendsto_of_tendsto (((hf.tendsto x).comp hx).sub ((hf.tendsto x').comp hx')).norm
    ((hx.sub hx').norm.const_mul M) ?_
  filter_upwards [h] with a ha
  exact ha _ (hy a) _ (hy' a)

/-- The phases are Lipschitz in the momentum: `|e^{ip·m} - e^{ip'·m}| ≤ 2 |m| |p - p'|`. -/
theorem norm_intPhase_sub_le (p p' : EuclideanSpace ℝ (Fin 4)) (m : Fin 4 → ℤ) :
    ‖intPhase p m - intPhase p' m‖ ≤ 2 * ‖m‖ * ‖p - p'‖ := by
  have hm (i : Fin 4) : |(m i : ℝ)| ≤ ‖m‖ := by
    simpa [Int.norm_eq_abs] using norm_le_pi_norm m i
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fun p ↦ intPhase p m)
    (fun p _ ↦ (hasFDerivAt_intPhase p m).differentiableAt)
    (fun p _ ↦ norm_fderiv_intPhase_le p (norm_nonneg _) hm) (Set.mem_univ _) (Set.mem_univ _)

section Kernel

variable {D E E₁ V V₁ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [AddCommGroup V₁]
  [Module ℂ V₁] {e : RealForm E V} {e₁ : RealForm E₁ V₁}

theorem _root_.RealForm.norm_reHom_le (e : RealForm E V) (v : V) :
    ‖e.reHom v‖ ≤ ‖e.toWithInner v‖ :=
  le_of_sq_le_sq (by rw [e.norm_toWithInner_sq]; exact le_add_of_nonneg_right (sq_nonneg _))
    (norm_nonneg _)

theorem _root_.RealForm.norm_imHom_le (e : RealForm E V) (v : V) :
    ‖e.imHom v‖ ≤ ‖e.toWithInner v‖ :=
  le_of_sq_le_sq (by rw [e.norm_toWithInner_sq]; exact le_add_of_nonneg_left (sq_nonneg _))
    (norm_nonneg _)

variable {K : ℕ} {Y : Type*} {T : (Fin 4 × Site K → E) →L[ℝ] (Y → E₁)}

/-- The complex extension of a map of the fields at a field on one bond. -/
theorem norm_toWithInner_extendHom_single_le (b : Fin 4 × Site K) (v : V) (y : Y) :
    ‖e₁.toWithInner ((RealForm.pi fun _ : Fin 4 × Site K ↦ e).extendHom
        (RealForm.pi fun _ : Y ↦ e₁) T.toLinearMap (Pi.single b v) y)‖ ≤
      ‖T (Pi.single b (e.reHom v)) y‖ + ‖T (Pi.single b (e.imHom v)) y‖ := by
  have hs (X : E) : Pi.single b (e.incl X) =
      (RealForm.pi fun _ : Fin 4 × Site K ↦ e).incl (Pi.single b X) := funext fun b' ↦ by
    rw [RealForm.pi_incl_apply]
    rcases eq_or_ne b' b with rfl | h
    · simp
    · simp [h]
  have h : Pi.single b v = (RealForm.pi fun _ : Fin 4 × Site K ↦ e).incl (Pi.single b (e.reHom v)) +
      Complex.I • (RealForm.pi fun _ : Fin 4 × Site K ↦ e).incl (Pi.single b (e.imHom v)) := by
    rw [← hs, ← hs, ← Pi.single_smul, ← Pi.single_add, e.incl_reHom_add_I_smul_incl_imHom]
  rw [h, map_add, map_smul, RealForm.extendHom_incl, RealForm.extendHom_incl, Pi.add_apply,
    Pi.smul_apply, map_add, map_smul, RealForm.pi_incl_apply, RealForm.pi_incl_apply]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul, Complex.norm_I, one_mul, e₁.norm_toWithInner_incl, e₁.norm_toWithInner_incl]
  rfl

variable [NeZero K] [AddAction (Site K) Y] {c : FundamentalChart (Site K) D Y}

/-- **The value of a map at a Bloch wave as a sum over the bonds of the top lattice.** -/
theorem blochFibre_extendHom_apply_eq_sum (q : Site K) (u : Fin 4 × Unit → V) (d : D) :
    blochFibre ((FundamentalChart.self (Site K)).prodSnd (Fin 4)) c (planeWave q)
        ((RealForm.pi fun _ : Fin 4 × Site K ↦ e).extendHom (RealForm.pi fun _ : Y ↦ e₁)
          T.toLinearMap) u d =
      ∑ b : Fin 4 × Site K, intPhase (torusMomentum q) (fun i ↦ (b.2 i).valMinAbs) •
        (RealForm.pi fun _ : Fin 4 × Site K ↦ e).extendHom (RealForm.pi fun _ : Y ↦ e₁)
          T.toLinearMap (Pi.single b (u (b.1, ()))) (c.equiv (0, d)) := by
  have h (b : Fin 4 × Site K) : blochWave ((FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (planeWave q) u b =
        intPhase (torusMomentum q) (fun i ↦ (b.2 i).valMinAbs) • u (b.1, ()) := by
    rw [intPhase, ← planeWave_intCast_eq_exp_torusMomentum]
    simp only [ZMod.coe_valMinAbs]
    exact blochWave_apply_equiv ((FundamentalChart.self (Site K)).prodSnd (Fin 4)) (planeWave q) u
      b.2 (b.1, ())
  rw [blochFibre_apply, blochRestrict_apply, ← Finset.univ_sum_single (blochWave _ _ _), map_sum,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [h, Pi.single_smul, map_smul, Pi.smul_apply]

end Kernel

/-- **A map of the fields with a kernel summable with the weight `1 + |y|` is bounded in the norm of
the supremum**, with the first derivative of its symbol in the momentum (Supplement
`S-prop:current-terms`(d)).  The bound `C` of the sums over the bonds of the top lattice at the
points of one cell may not depend on the torus; the bound of the symbol is `4 C`. -/
theorem isBoundedFieldMap_of_sum_single_le {D E E₁ V V₁ : Type*} [Fintype D] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [AddCommGroup V₁] [Module ℂ V₁] {e : RealForm E V}
    {e₁ : RealForm E₁ V₁}
    {α : Type*} {l : Filter α} [l.NeBot] {K : α → ℕ} [∀ a, NeZero (K a)] (hK : Tendsto K l atTop)
    {Y : α → Type*} [∀ a, AddAction (Site (K a)) (Y a)]
    {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
    {T : ∀ a, (Fin 4 × Site (K a) → E) →L[ℝ] (Y a → E₁)}
    (hT : ∀ a, (translation ℝ E (Site (K a)) (Fin 4 × Site (K a))).IsIntertwiningMap
      (translation ℝ E₁ (Site (K a)) (Y a)) (T a).toLinearMap)
    {t : EuclideanSpace ℝ (Fin 4) → (Fin 4 × Unit → V) →ₗ[ℂ] (D → V₁)}
    (ht : HasFibreSymbol l (fun a ↦ (FundamentalChart.self (Site (K a))).prodSnd (Fin 4)) c
      (fun a ↦ (RealForm.pi fun _ : Fin 4 × Site (K a) ↦ e).extendHom
        (RealForm.pi fun _ : Y a ↦ e₁) (T a).toLinearMap) t)
    (htp : MomentumPeriodic t) (htc : Continuous t) [FiniteDimensional ℝ E₁] {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ᶠ a in l, ∀ (B : Fin 4 × Site (K a) → E) (d : D),
      ∑ b, (1 + ‖fun i ↦ (b.2 i).valMinAbs‖) * ‖T a (Pi.single b (B b)) ((c a).equiv (0, d))‖ ≤
        C * ‖B‖) : IsBoundedFieldMap l c e e₁ T (4 * C) := by
  have := e₁.finiteDimensional_complex
  have : FiniteDimensional ℂ e₁.WithInner := e₁.toWithInner.finiteDimensional
  have := FiniteDimensional.proper ℂ e₁.WithInner
  have hcont (u : Fin 4 × Unit → V) (d : D) : Continuous fun p ↦ e₁.toWithInner (t p u d) :=
    (IsModuleTopology.continuous_of_linearMap
      (e₁.toWithInner.toLinearMap ∘ₗ (LinearMap.proj d : (D → V₁) →ₗ[ℂ] V₁) ∘ₗ
        LinearMap.applyₗ u)).comp htc
  -- the symbol at the momenta of the tori
  have key (u : Fin 4 × Unit → V) (hu : ∀ d, ‖e.toWithInner (u d)‖ ≤ 1) (d : D) :
      ∀ᶠ a in l, ∃ g : Fin 4 × Site (K a) → e₁.WithInner,
        (∀ p ∈ torusMomenta (Fin 4) (K a), e₁.toWithInner (t p u d) =
          ∑ b, intPhase p (fun i ↦ (b.2 i).valMinAbs) • g b) ∧
        ∑ b, (1 + ‖fun i ↦ (b.2 i).valMinAbs‖) * ‖g b‖ ≤ 2 * C := by
    filter_upwards [ht, hC] with a ha hCa
    refine ⟨fun b ↦ e₁.toWithInner ((RealForm.pi fun _ : Fin 4 × Site (K a) ↦ e).extendHom
      (RealForm.pi fun _ : Y a ↦ e₁) (T a).toLinearMap (Pi.single b (u (b.1, ())))
        ((c a).equiv (0, d))), fun p hp ↦ ?_, ?_⟩
    · obtain ⟨q, hq⟩ := exists_sub_torusMomentum_mem_cubicLattice hp
      rw [← add_sub_cancel (torusMomentum q) p, htp _ hq, ← ha q,
        blochFibre_extendHom_apply_eq_sum, map_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [map_smul, intPhase_add_of_mem_cubicLattice _ hq]
    · have h (B : Fin 4 × Site (K a) → E) (hB : ∀ b, ‖B b‖ ≤ 1) := (hCa B d).trans
        (mul_le_of_le_one_right hC0 ((pi_norm_le_iff_of_nonneg zero_le_one).2 hB))
      have h1 := add_le_add (h (fun b ↦ e.reHom (u (b.1, ()))) fun b ↦ (e.norm_reHom_le _).trans
        (hu _)) (h (fun b ↦ e.imHom (u (b.1, ()))) fun b ↦ (e.norm_imHom_le _).trans (hu _))
      rw [← Finset.sum_add_distrib, ← two_mul] at h1
      refine (Finset.sum_le_sum fun b _ ↦ ?_).trans h1
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_toWithInner_extendHom_single_le b _ _) (by positivity)
  have htd (u : Fin 4 × Unit → V) : Differentiable ℝ fun p d ↦ e₁.toWithInner (t p u d) := by
    -- after a scaling the values of `u` have norm at most `1`
    set r : ℝ := 1 + ∑ d, ‖e.toWithInner (u d)‖
    have hr : 0 < r := by positivity
    have h1 (d) : ‖e.toWithInner (((r⁻¹ : ℝ) : ℂ) • u d)‖ ≤ 1 := by
      rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        inv_mul_le_one₀ hr]
      exact (Finset.single_le_sum (f := fun d ↦ ‖e.toWithInner (u d)‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ d)).trans (le_add_of_nonneg_left zero_le_one)
    refine differentiable_pi.2 fun d ↦ ?_
    convert (differentiable_of_eventually_torusMomenta hK (hcont _ d) (key _ h1 d)).const_smul
      (r : ℂ) using 2 with p
    rw [Pi.smul_apply, show (fun d ↦ ((r⁻¹ : ℝ) : ℂ) • u d) = ((r⁻¹ : ℝ) : ℂ) • u from rfl,
      map_smul, Pi.smul_apply, map_smul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne',
      Complex.ofReal_one, one_smul]
  refine ⟨t, ⟨htp, htc, htd, fun u hu p ↦ ?_, fun u hu p ↦ ?_⟩, hT, ht⟩
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun d ↦ ?_
    refine mem_closedBall_zero_iff.1 (mem_of_eventually_mem_torusMomenta hK
      (hcont u d) (C := Metric.closedBall 0 (4 * C))
        Metric.isClosed_closedBall ?_ p)
    filter_upwards [key u hu d] with a ⟨g, hg, hgs⟩ p hp
    rw [mem_closedBall_zero_iff, hg p hp]
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)).trans
      (hgs.trans (by linarith))
    rw [norm_smul, norm_intPhase]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _)
  · refine norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (C := ⟨4 * C, mul_nonneg zero_le_four hC0⟩)
      (LipschitzWith.of_dist_le_mul fun p p' ↦ ?_)
    rw [dist_eq_norm, dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg zero_le_four hC0)
      (norm_nonneg _))).2 fun d ↦ ?_
    refine norm_sub_le_of_eventually_torusMomenta hK (hcont u d) ?_ p p'
    filter_upwards [key u hu d] with a ⟨g, hg, hgs⟩ p hp p' hp'
    beta_reduce
    rw [hg p hp, hg p' hp', ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ b : Fin 4 × Site (K a), 2 * ‖p - p'‖ *
          ((1 + ‖fun i ↦ (b.2 i).valMinAbs‖) * ‖g b‖) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ by
            rw [← sub_smul, norm_smul]
            refine (mul_le_mul_of_nonneg_right (norm_intPhase_sub_le p p' _)
              (norm_nonneg _)).trans ?_
            have h1 := mul_nonneg (norm_nonneg (p - p')) (norm_nonneg (g b))
            nlinarith)
      _ ≤ 2 * ‖p - p'‖ * (2 * C) := by
          rw [← Finset.mul_sum]
          gcongr
      _ = 4 * C * ‖p - p'‖ := by ring

end CoreLean.WilsonLoop
