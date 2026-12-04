import CoreLean.RetainedKernelInverseStatement

/-! The normalised real lower bound and the physical inverse entries. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex BlockFormDirichlet Matrix
open scoped InnerProductSpace Classical

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "EN" => EuclideanSpace ℂ (Fin N × Fin N)
local notation "RM[" S "]" => ((SeqDom.R S * SeqDom.L S ^ SeqDom.mM S : ℕ) : ℝ)

private structure KernelDeterminingPoint (S : SeqDom) where
  site : Bp S

private instance (S : SeqDom) : PseudoMetricSpace (KernelDeterminingPoint S) where
  dist c p := dB S c.site p.site
  dist_self c := S.dF_self c.site.val
  dist_comm c p := S.dF_comm c.site.val p.site.val
  dist_triangle c p q := S.dF_triangle c.site.val p.site.val q.site.val

@[simp] theorem retainedKernelEntry_apply {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ (L2 ι V)) (c p : ι) (u : V) :
    retainedKernelEntry T c p u = (T (single p u)).ofLp c := rfl

/-- The entry norm is the induced norm for the normalised
Hilbert–Schmidt norms on the two physical matrix values. -/
theorem retainedKernel_norm_le_iff_hs {G : GaugeGroup N} (hG : G.LieInput)
    (T : lieCE hG →L[ℂ] lieCE hG) {C : ℝ} (hC : 0 ≤ C) :
    ‖T‖ ≤ C ↔ ∀ u, hs (retainedKernelValue (T u)) ≤ C * hs (retainedKernelValue u) := by
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  have hNorm (u : lieCE hG) : ‖u‖ = Real.sqrt N * hs (retainedKernelValue u) := by
    have hflat : (u : EN) = flat (retainedKernelValue u) :=
      (LinearEquiv.apply_symm_apply flat _).symm
    change ‖(u : EN)‖ = _
    rw [hflat, norm_flat]
  constructor
  · intro h u
    have hb : ‖T u‖ ≤ C * ‖u‖ :=
      (T.le_opNorm u).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    rw [hNorm (T u), hNorm u, mul_left_comm C] at hb
    exact le_of_mul_le_mul_left hb hN
  · intro h
    apply T.opNorm_le_bound hC
    intro u
    rw [hNorm (T u), hNorm u, mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (h u) hN.le

set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 650000 in
-- The factor N cancels from the squared norm and the real trace pairing.
/-- A lower bound in the normalised physical trace pairing gives the
complex coercivity used by the inverse theorem. -/
theorem retainedKernel_coercive {ι : Type*} [Fintype ι] [DecidableEq ι] {G : GaugeGroup N} (hG : G.LieInput)
    (T₀ : ι → ι → (lieCE hG →L[ℂ] lieCE hG)) {γ : ℝ}
    (hReal : ∀ μ : L2 ι (lieCE hG), (∀ c, μ.ofLp c ∈ lieW hG) →
      ∀ c, (kerApply T₀ μ).ofLp c ∈ lieW hG)
    (hPos : ∀ μ : L2 ι (lieCE hG), (∀ c, μ.ofLp c ∈ lieW hG) →
      γ * (∑ c, hs2 (retainedKernelValue (μ.ofLp c))) ≤
        (∑ c, ntr (retainedKernelValue (μ.ofLp c) * retainedKernelValue ((kerApply T₀ μ).ofLp c))).re) :
    ∀ μ : L2 ι (lieCE hG), γ * ‖μ‖ ^ 2 ≤ RCLike.re (inner ℂ μ (kerApply T₀ μ)) := by
  apply coercive_lie hG T₀ hReal
  intro μ hμ
  have hflat (u : lieCE hG) : (u : EN) = flat (retainedKernelValue u) :=
    (LinearEquiv.apply_symm_apply flat _).symm
  have hNorm : ‖μ‖ ^ 2 = (N : ℝ) * ∑ c, hs2 (retainedKernelValue (μ.ofLp c)) := by
    rw [norm_sq_L2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    change ‖(μ.ofLp c : EN)‖ ^ 2 = _
    rw [hflat, norm_flat, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hs_sq]
  have hInner : inner ℂ μ (kerApply T₀ μ) =
      (N : ℂ) * ∑ c, ntr (retainedKernelValue (μ.ofLp c) * retainedKernelValue ((kerApply T₀ μ).ofLp c)) := by
    rw [PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hH : (retainedKernelValue (μ.ofLp c))ᴴ = retainedKernelValue (μ.ofLp c) := (hμ c).1
    rw [Submodule.coe_inner, hflat, hflat, inner_flat_ntr, hH]
  rw [hNorm, hInner]
  change γ * ((N : ℝ) * _) ≤ Complex.re ((N : ℂ) * _)
  rw [show (N : ℂ) = ((N : ℝ) : ℂ) by norm_cast, Complex.re_ofReal_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hPos μ hμ) (Nat.cast_nonneg N)

set_option maxHeartbeats 2200000 in
-- Use the abstract operator estimate on a point-source column.
private theorem retainedKernel_inverse_entries {ι B V : Type*} [Fintype ι] [DecidableEq ι]
    [PseudoMetricSpace B] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (f : ι → B) {δ κ γ θ₀ C : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) (hγ : 0 < γ)
    (hθ₀ : 0 < θ₀) (hC : 0 < C)
    (hRows : ∀ c, ∑ p, Real.exp (-(δ / 4) * dist (f c) (f p)) ≤ C)
    (T₀ T₁ : ι → ι → (V →L[ℂ] V))
    (hEntry : ∀ c p, ‖T₀ c p‖ ≤ κ * Real.exp (-δ * dist (f c) (f p)))
    (hPos : ∀ μ : L2 ι V, γ * ‖μ‖ ^ 2 ≤ RCLike.re (inner ℂ μ (kerApply T₀ μ)))
    (hSmall : ∀ (y : B) (θ : ℝ), 0 ≤ θ → θ ≤ θ₀ →
      OpBound (conjKer θ (fun c => dist (f c) y) T₁) (γ / 4)) :
    let T := kerLin (T₀ + T₁)
    let θ := min θ₀ (min (δ / 2) (γ * δ / (6 * κ * C)))
    IsUnit T ∧ ∀ c p, ‖retainedKernelEntry (Ring.inverse T) c p‖ ≤
      2 / γ * Real.exp (-(θ * dist (f c) (f p))) := by
  intro T θ
  obtain ⟨hBij, hInv⟩ := kernel_inverse (ι := ι) (V := V) (B := B)
    (δ := δ) (κ := κ) (γ := γ) (θ0 := θ₀) (K := C)
    f hδ hκ hγ hθ₀ hC hRows T₀ T₁ hEntry hPos hSmall
  have hUnit : IsUnit T := (Module.End.isUnit_iff _).mpr hBij
  refine ⟨hUnit, fun c p => ?_⟩
  have hCoeff : 0 ≤ 2 / γ * Real.exp (-(θ * dist (f c) (f p))) := by positivity
  apply (retainedKernelEntry (Ring.inverse T) c p).opNorm_le_bound hCoeff
  intro w
  let u := Ring.inverse T (single p w)
  have hu : kerApply (T₀ + T₁) u = single p w :=
    LinearMap.congr_fun (Ring.mul_inverse_cancel T hUnit) (single p w)
  simpa only [retainedKernelEntry_apply, neg_mul] using hInv c p u w hu

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3800000 in
set_option synthInstance.maxHeartbeats 650000 in
/-- The exact physical rate follows from the four-times-c₁ row sum for the index set. -/
theorem retained_kernel_inverse_of_rows {G : GaugeGroup N} (hG : G.LieInput)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (firstEnd : ι → Bp S)
    (hRows : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → S.toContSeq.r1 (1 / 2) (δ / 2) ≤ RM[S] →
      ∀ c, ∑ p, Real.exp (-(δ / 4 * dB S (firstEnd c) (firstEnd p))) ≤
        4 * S.toContSeq.c1 (1 / 2) (δ / 2)) :
    RetainedKernelInverseOn hG firstEnd := by
  intro δ κ γ θ₀ hδ hδ₁ hκ hγ hγ₁ hθ₀ hRM T₀ T₁ hEntry hReal hSym hPos hSmall
  have hPos' := retainedKernel_coercive (ι := ι) hG T₀ hReal hPos
  letI normV : NormedAddCommGroup (lieCE hG) := (lieCE hG).normedAddCommGroup
  letI innerV : InnerProductSpace ℂ (lieCE hG) := Submodule.innerProductSpace (lieCE hG)
  letI finiteV : FiniteDimensional ℂ (lieCE hG) := inferInstance
  let C := S.toContSeq.c1 (1 / 2) (δ / 2)
  let f (c : ι) : KernelDeterminingPoint S := ⟨firstEnd c⟩
  have hd (c p : KernelDeterminingPoint S) : dist c p = dB S c.site p.site := rfl
  have hC : 0 < 4 * C := mul_pos (by norm_num)
    (zero_lt_one.trans_le (S.toContSeq.one_le_c1 (by norm_num) (by positivity)))
  have hRows' (c : ι) : (∑ p, Real.exp (-(δ / 4) * dist (f c) (f p))) ≤ 4 * C := by
    simpa only [hd, f, neg_mul, C] using hRows δ hδ hδ₁ hRM c
  have hEntry' (c p : ι) : ‖T₀ c p‖ ≤ κ * Real.exp (-δ * dist (f c) (f p)) := by
    simpa only [hd, f, neg_mul] using hEntry c p
  have hSmall' (y : KernelDeterminingPoint S) (θ : ℝ) (hθ : 0 ≤ θ) (hθ₀ : θ ≤ θ₀) :
      OpBound (V := lieCE hG) (conjKer (V := lieCE hG) θ (fun c => dist (f c) y) T₁)
        (γ / 4) := by
    simpa only [hd, f] using hSmall y.site θ hθ hθ₀
  have hInv := @retainedKernel_inverse_entries ι (KernelDeterminingPoint S) (lieCE hG)
    inferInstance inferInstance inferInstance normV innerV finiteV f δ κ γ θ₀ (4 * C)
    hδ (zero_lt_one.trans_le hκ) hγ hθ₀ hC hRows' T₀ T₁ hEntry' hPos' hSmall'
  have hDen : 6 * κ * (4 * C) = 24 * κ * S.toContSeq.c1 (1 / 2) (δ / 2) := by dsimp only [C]; ring
  intro T θ
  refine ⟨hInv.1, fun c p => ?_⟩
  simpa only [hd, f, hDen, θ] using hInv.2 c p

end

end CoreLean.WalkLocal
