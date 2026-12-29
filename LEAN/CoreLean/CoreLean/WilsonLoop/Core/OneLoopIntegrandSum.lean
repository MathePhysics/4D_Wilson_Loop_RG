module

public import CoreLean.WilsonLoop.Core.InfiniteVolume
public import CoreLean.WilsonLoop.Core.OneLoopLipschitz

/-!
# Sums of one-loop integrands and products with regular factors

The integrands of the one-loop integrals of the Balaban supplement are sums of products of
singular and regular factors, each term with its own degrees `a` at `q` and `b` at `q + p`
(`S-prop:current-terms`, step (d): "every integrand has degrees `(a, b)` at `(q, q + p)` with
`a + b ≤ 2`"; `S-lem:one-loop-lipschitz`: "for a sum of `n` such functions, with `(a, b)` varying,
the bounds hold with `n C_I` in place of `C_I`").  This file names the class of such sums and
gives it the bounds of `S-lem:one-loop-lipschitz` and the hypotheses of `S-lem:infinite-volume`.

## Main definitions

* `CoreLean.WilsonLoop.IsOneLoopIntegrandSum D M f`: `f` is a finite sum of one-loop integrands
  (`IsOneLoopIntegrand`) of degrees `a, b ≥ 0` with `a + b ≤ D`, whose constants add up to at
  most `M`.
* `CoreLean.WilsonLoop.IsOneLoopRegularFactor K r`: a regular factor `r(q, p)`, bounded by `K` with
  its `p`-derivative.

## Main statements

For `h : IsOneLoopIntegrandSum D M f`:

* `IsOneLoopIntegrandSum.add`, `.finsetSum`, `.mono`, `.mono_degree`, `.of_isOneLoopIntegrand`:
  the class is closed under sums, and monotone in the constant and the degree.
* `IsOneLoopIntegrandSum.map`: an additive operation which acts on one-loop integrands, keeping
  the degrees and multiplying the constants by `k ≥ 0`, acts on sums; its instances are `.neg`,
  `.sub`, `.const_smul` and `.clm_comp` (from `IsOneLoopIntegrand.neg`, `.const_smul`,
  `.clm_comp`).
* `IsOneLoopIntegrandSum.norm_integral_le`, `.norm_integral_sub_integral_le`: **the bounds of
  `S-lem:one-loop-lipschitz` for a sum**, `|I(p)| ≤ C_I M` for all `p` and
  `|I(p) - I(0)| ≤ C_I M |p|` for `|p| ≤ π`, when `D ≤ d - 2`; and the same for the normalised
  integrals `∫ f(q, p) dq / (2π)^d` (`norm_infiniteVolumeIntegral_le`,
  `norm_infiniteVolumeIntegral_sub_le`).
* `IsOneLoopIntegrandSum.norm_le_add`: `|f(q, p)| ≤ R^D M (d(q)^{-D} + d(q + p)^{-D})`,
  `R = π √d`.
* `IsOneLoopIntegrandSum.isInfiniteVolumeIntegrand`: a sum which is jointly continuous off its
  singular points is an integrand of `S-lem:infinite-volume` with the singular points `{0, -p}` and
  the degree `D`.
* `IsOneLoopIntegrand.bilinear`, `IsOneLoopIntegrandSum.bilinear`: the product `B(r, f)` with a
  regular factor, for a continuous bilinear `B`, keeps the degrees, with the constant `2 ‖B‖ K M`;
  constants are regular factors (`IsOneLoopRegularFactor.const`).
* `IsOneLoopIntegrand.bilinear₂`, `IsOneLoopIntegrandSum.bilinear₂`: the product `B(r, f)` of two
  one-loop integrands, or of two sums; the degrees add, with the constant `2 ‖B‖ M M'`.

## Implementation notes

* The class is an inductive predicate: the sums built from `0` by adding one integrand at a time.
  The constant of the empty sum may be any `M ≥ 0`, so that the class is monotone in `M`
  (`mono`).
* The joint continuity which `S-lem:infinite-volume` asks is a hypothesis on the sum, not on its
  terms: the bounds of `S-lem:one-loop-lipschitz` do not use it.

## References

* Balaban supplement, `lem:one-loop-lipschitz`, `lem:infinite-volume`, `prop:current-terms`
  (step (d) of its proof).
-/

@[expose] public section

open Set MeasureTheory EuclideanSpace Function
open scoped Real

noncomputable section

namespace CoreLean.WilsonLoop

variable {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Linear operations on one-loop integrands -/

section Operations

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {a b M : ℝ}
  {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → F}

/-- **A continuous linear map of a one-loop integrand** is a one-loop integrand of the same degrees,
with the constant `‖L‖ M`. -/
theorem IsOneLoopIntegrand.clm_comp (L : F →L[ℝ] G) (h : IsOneLoopIntegrand a b M f) :
    IsOneLoopIntegrand a b (‖L‖ * M) fun q p ↦ L (f q p) where
  aestronglyMeasurable p := L.continuous.comp_aestronglyMeasurable (h.aestronglyMeasurable p)
  differentiableAt q hq p h₀ h₁ := L.differentiableAt.comp p (h.differentiableAt q hq p h₀ h₁)
  norm_le q hq p h₀ h₁ := by
    rw [mul_assoc, mul_assoc]
    refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [← mul_assoc]
    exact h.norm_le q hq p h₀ h₁
  norm_fderiv_le q hq p h₀ h₁ := by
    have e : fderiv ℝ (fun p ↦ L (f q p)) p = L.comp (fderiv ℝ (f q) p) :=
      (L.hasFDerivAt.comp p (h.differentiableAt q hq p h₀ h₁).hasFDerivAt).fderiv
    rw [e, mul_assoc, mul_assoc, mul_assoc]
    refine (L.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [← mul_assoc, ← mul_assoc]
    exact h.norm_fderiv_le q hq p h₀ h₁

/-- **A constant multiple of a one-loop integrand** is a one-loop integrand of the same degrees,
with the constant `‖c‖ M`. -/
theorem IsOneLoopIntegrand.const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (c : 𝕜) (h : IsOneLoopIntegrand a b M f) :
    IsOneLoopIntegrand a b (‖c‖ * M) (c • f) where
  aestronglyMeasurable p := (h.aestronglyMeasurable p).const_smul c
  differentiableAt q hq p h₀ h₁ := (h.differentiableAt q hq p h₀ h₁).const_smul c
  norm_le q hq p h₀ h₁ := by
    calc ‖(c • f) q p‖ = ‖c‖ * ‖f q p‖ := by simp [norm_smul]
      _ ≤ ‖c‖ * (M * momentumDist q ^ (-a) * momentumDist (q + p) ^ (-b)) := by
        gcongr
        exact h.norm_le q hq p h₀ h₁
      _ = _ := by ring
  norm_fderiv_le q hq p h₀ h₁ := by
    have e : fderiv ℝ ((c • f) q) p = c • fderiv ℝ (f q) p :=
      fderiv_const_smul (h.differentiableAt q hq p h₀ h₁) c
    rw [e, mul_assoc, mul_assoc, mul_assoc]
    refine (norm_smul_le c _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [← mul_assoc, ← mul_assoc]
    exact h.norm_fderiv_le q hq p h₀ h₁

/-- **The negative of a one-loop integrand** is a one-loop integrand of the same degrees and the
same constant. -/
theorem IsOneLoopIntegrand.neg (h : IsOneLoopIntegrand a b M f) :
    IsOneLoopIntegrand a b M (-f) where
  aestronglyMeasurable p := (h.aestronglyMeasurable p).neg
  differentiableAt q hq p h₀ h₁ := (h.differentiableAt q hq p h₀ h₁).neg
  norm_le q hq p h₀ h₁ := by simpa using h.norm_le q hq p h₀ h₁
  norm_fderiv_le q hq p h₀ h₁ := by
    have e : fderiv ℝ ((-f) q) p = -fderiv ℝ (f q) p := fderiv_neg (f := f q)
    rw [e, norm_neg]
    exact h.norm_fderiv_le q hq p h₀ h₁

end Operations

/-- **A sum of one-loop integrands of total degree at most `D`** (Balaban supplement,
`lem:one-loop-lipschitz`, "a sum of `n` such functions, with `(a, b)` varying", and
`prop:current-terms`, step (d)): `f = Σ_i f_i` with `f_i` a one-loop integrand of the degrees
`a_i, b_i ≥ 0`, `a_i + b_i ≤ D`, and the constant `M_i` (`IsOneLoopIntegrand`), where
`Σ_i M_i ≤ M`. -/
inductive IsOneLoopIntegrandSum (D : ℝ) :
    ℝ → (EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → F) → Prop
  /-- The empty sum, with any constant `M ≥ 0`. -/
  | zero {M : ℝ} (hM : 0 ≤ M) : IsOneLoopIntegrandSum D M 0
  /-- Adding one integrand of the degrees `a, b ≥ 0` with `a + b ≤ D` and the constant `M'`. -/
  | add_integrand {M a b M' : ℝ} {f g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → F}
      (hf : IsOneLoopIntegrandSum D M f) (hg : IsOneLoopIntegrand a b M' g) (ha : 0 ≤ a)
      (hb : 0 ≤ b) (hab : a + b ≤ D) : IsOneLoopIntegrandSum D (M + M') (f + g)

namespace IsOneLoopIntegrandSum

variable {D M M' : ℝ} {f g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → F}

/-- A one-loop integrand of the degrees `a, b ≥ 0` with `a + b ≤ D` is a sum of one term. -/
theorem of_isOneLoopIntegrand {a b : ℝ} (h : IsOneLoopIntegrand a b M f) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b ≤ D) : IsOneLoopIntegrandSum D M f := by
  simpa using (zero le_rfl).add_integrand h ha hb hab

/-- The constant of a sum is nonnegative. -/
theorem nonneg [Nonempty ι] (h : IsOneLoopIntegrandSum D M f) : 0 ≤ M := by
  induction h with
  | zero hM => exact hM
  | add_integrand _ hg _ _ _ ih => exact add_nonneg ih hg.nonneg

/-- **A sum is a sum of every larger constant.** -/
theorem mono (h : IsOneLoopIntegrandSum D M f) (hM : M ≤ M') : IsOneLoopIntegrandSum D M' f := by
  induction h generalizing M' with
  | zero hM₀ => exact zero (hM₀.trans hM)
  | @add_integrand M a b M'' f g _ hg ha hb hab ih =>
    simpa using (ih (M' := M' - M'') (by linarith)).add_integrand hg ha hb hab

/-- **A sum of total degree `D` has every larger total degree.** -/
theorem mono_degree {D' : ℝ} (h : IsOneLoopIntegrandSum D M f) (hD : D ≤ D') :
    IsOneLoopIntegrandSum D' M f := by
  induction h with
  | zero hM => exact zero hM
  | add_integrand _ hg ha hb hab ih => exact ih.add_integrand hg ha hb (hab.trans hD)

/-- **The sum of two sums**, with the sum of the constants. -/
theorem add (hf : IsOneLoopIntegrandSum D M f) (hg : IsOneLoopIntegrandSum D M' g) :
    IsOneLoopIntegrandSum D (M + M') (f + g) := by
  induction hg with
  | zero hM => simpa using hf.mono (le_add_of_nonneg_right hM)
  | @add_integrand M' a b M'' g g' _ hg' ha hb hab ih =>
    simpa only [add_assoc] using ih.add_integrand hg' ha hb hab

/-- **A sum is integrable on the Brillouin zone** when `D < d`
(`IsOneLoopIntegrand.integrableOn`). -/
theorem integrableOn (h : IsOneLoopIntegrandSum D M f) (hD : D < Fintype.card ι)
    (p : EuclideanSpace ℝ ι) : IntegrableOn (fun q ↦ f q p) (cube ι π) := by
  induction h with
  | zero _ => exact integrableOn_zero
  | add_integrand _ hg ha hb hab ih => exact ih.add (hg.integrableOn ha hb (hab.trans_lt hD) p)

/-- **`S-lem:one-loop-lipschitz` for a sum, the uniform bound**: for a sum of one-loop integrands
of total degree at most `D ≤ d - 2` with the constant `M`, `|I(p)| ≤ C_I M` for all `p`
(`IsOneLoopIntegrand.norm_integral_le`). -/
theorem norm_integral_le (h : IsOneLoopIntegrandSum D M f) (hD : D ≤ Fintype.card ι - 2)
    (p : EuclideanSpace ℝ ι) : ‖∫ q in cube ι π, f q p‖ ≤ oneLoopConst ι * M := by
  induction h with
  | zero hM => simpa using mul_nonneg oneLoopConst_nonneg hM
  | add_integrand hf hg ha hb hab ih =>
    have hD' : _ < (Fintype.card ι : ℝ) := hD.trans_lt (by linarith)
    simp only [Pi.add_apply]
    rw [integral_add (hf.integrableOn hD' p) (hg.integrableOn ha hb (hab.trans_lt hD') p),
      mul_add]
    exact (norm_add_le _ _).trans (add_le_add ih (hg.norm_integral_le ha hb (hab.trans hD) p))

/-- **`S-lem:one-loop-lipschitz` for a sum, the Lipschitz bound**: for a sum of one-loop
integrands of total degree at most `D ≤ d - 2` with the constant `M`,
`|I(p) - I(0)| ≤ C_I M |p|` for `|p| ≤ π` (`IsOneLoopIntegrand.norm_integral_sub_integral_le`). -/
theorem norm_integral_sub_integral_le (h : IsOneLoopIntegrandSum D M f)
    (hD : D ≤ Fintype.card ι - 2) {p : EuclideanSpace ℝ ι} (hp : ‖p‖ ≤ π) :
    ‖(∫ q in cube ι π, f q p) - ∫ q in cube ι π, f q 0‖ ≤ oneLoopConst ι * M * ‖p‖ := by
  induction h with
  | zero hM => simpa using mul_nonneg (mul_nonneg oneLoopConst_nonneg hM) (norm_nonneg p)
  | add_integrand hf hg ha hb hab ih =>
    have hD' : _ < (Fintype.card ι : ℝ) := hD.trans_lt (by linarith)
    simp only [Pi.add_apply]
    rw [integral_add (hf.integrableOn hD' p) (hg.integrableOn ha hb (hab.trans_lt hD') p),
      integral_add (hf.integrableOn hD' 0) (hg.integrableOn ha hb (hab.trans_lt hD') 0),
      add_sub_add_comm, mul_add, add_mul]
    exact (norm_add_le _ _).trans
      (add_le_add ih (hg.norm_integral_sub_integral_le ha hb (hab.trans hD) hp))

/-- **The uniform bound for the normalised integral**:
`|∫ f(q, p) dq / (2π)^d| ≤ (2π)^{-d} C_I M` (`norm_integral_le`). -/
theorem norm_infiniteVolumeIntegral_le (h : IsOneLoopIntegrandSum D M f)
    (hD : D ≤ Fintype.card ι - 2) (p : EuclideanSpace ℝ ι) :
    ‖infiniteVolumeIntegral f p‖ ≤ ((2 * π) ^ Fintype.card ι)⁻¹ * (oneLoopConst ι * M) := by
  rw [infiniteVolumeIntegral, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (h.norm_integral_le hD p) (by positivity)

/-- **The Lipschitz bound for the normalised integral**:
`|I(p) - I(0)| ≤ (2π)^{-d} C_I M |p|` for `|p| ≤ π`, with `I(p) = ∫ f(q, p) dq / (2π)^d`
(`norm_integral_sub_integral_le`). -/
theorem norm_infiniteVolumeIntegral_sub_le (h : IsOneLoopIntegrandSum D M f)
    (hD : D ≤ Fintype.card ι - 2) {p : EuclideanSpace ℝ ι} (hp : ‖p‖ ≤ π) :
    ‖infiniteVolumeIntegral f p - infiniteVolumeIntegral f 0‖ ≤
      ((2 * π) ^ Fintype.card ι)⁻¹ * (oneLoopConst ι * M * ‖p‖) := by
  rw [infiniteVolumeIntegral, infiniteVolumeIntegral, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (h.norm_integral_sub_integral_le hD hp) (by positivity)

/-- **`|f(q, p)| ≤ R^D M (d(q)^{-D} + d(q + p)^{-D})`**, `R = π √d`: every term has the singular
points `q ≡ 0` and `q ≡ -p`, of the degree `a + b ≤ D` each (`IsOneLoopIntegrand.norm_le_add`),
raised to `D` (`rpow_neg_momentumDist_le_mul_rpow_neg`). -/
theorem norm_le_add (h : IsOneLoopIntegrandSum D M f) {q p : EuclideanSpace ℝ ι}
    (hq : q ∈ cube ι π) (hq₀ : 0 < momentumDist q) (hqp : 0 < momentumDist (q + p)) :
    ‖f q p‖ ≤ (π * √(Fintype.card ι)) ^ D * M *
      (momentumDist q ^ (-D) + momentumDist (q + p) ^ (-D)) := by
  have := nonempty_of_momentumDist_pos hq₀
  set R := π * √(Fintype.card ι)
  have hR : 1 ≤ R := by
    have : (1 : ℝ) ≤ √(Fintype.card ι) :=
      Real.one_le_sqrt.2 (by exact_mod_cast Fintype.card_pos)
    nlinarith [Real.two_le_pi]
  -- a singularity of degree `s ∈ [0, D]` is at most `R^D` times one of degree `D`
  have hraise {x : EuclideanSpace ℝ ι} (hx : 0 < momentumDist x) {s : ℝ} (hs : 0 ≤ s)
      (hsD : s ≤ D) : momentumDist x ^ (-s) ≤ R ^ D * momentumDist x ^ (-D) :=
    (rpow_neg_momentumDist_le_mul_rpow_neg hx hsD).trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hR (by linarith)) (Real.rpow_nonneg hx.le _))
  induction h with
  | zero hM =>
    simp only [Pi.zero_apply, norm_zero]
    have := Real.rpow_nonneg (zero_le_one.trans hR) D
    positivity
  | @add_integrand M a b M' f g hf hg ha hb hab ih =>
    have hab₀ : 0 ≤ a + b := add_nonneg ha hb
    have hg' := hg.norm_le_add ha hb hq hq₀ hqp
    have h₁ := hraise hq₀ hab₀ hab
    have h₂ := hraise hqp hab₀ hab
    calc ‖(f + g) q p‖ ≤ ‖f q p‖ + ‖g q p‖ := norm_add_le _ _
      _ ≤ R ^ D * M * (momentumDist q ^ (-D) + momentumDist (q + p) ^ (-D)) +
          M' * (R ^ D * momentumDist q ^ (-D) + R ^ D * momentumDist (q + p) ^ (-D)) :=
        add_le_add ih (hg'.trans (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hg.nonneg))
      _ = R ^ D * (M + M') * (momentumDist q ^ (-D) + momentumDist (q + p) ^ (-D)) := by ring

/-- **A sum of one-loop integrands which is jointly continuous off its singular points is an
integrand of `S-lem:infinite-volume`**, with the singular points `{0, -p}` and the degree `D ≥ 0`
(`norm_le_add`, `IsInfiniteVolumeIntegrand.of_pair`).  The joint continuity is the hypothesis of
`lem:infinite-volume` which the bounds of `lem:one-loop-lipschitz` do not contain ("the symbols to
which the lemma is applied are products of the singular and the regular factors, which are
jointly continuous away from the singular points"). -/
theorem isInfiniteVolumeIntegrand (h : IsOneLoopIntegrandSum D M f)
    (hc : ContinuousOn (uncurry f)
      {x | 0 < momentumDist x.1 ∧ 0 < momentumDist (x.1 + x.2) ∧ 0 < momentumDist x.2}) :
    IsInfiniteVolumeIntegrand {0, 1} D f :=
  .of_pair hc fun _ _ _ ↦ ⟨_, fun _ _ _ hq hq₀ hqp ↦ h.norm_le_add hq hq₀ hqp⟩

/-! #### Operations which act term by term -/

section Map

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **An additive operation which maps one-loop integrands to one-loop integrands of the same
degrees, multiplying the constants by `k ≥ 0`, maps sums to sums**, with the constant `k M`.  The
operations of this section (`neg`, `const_smul`, `clm_comp`, `IsOneLoopIntegrandSum.bilinear`) are
its instances. -/
theorem map {k : ℝ} (hk : 0 ≤ k)
    (Φ : (EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → F) →+
      (EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → G))
    (hΦ : ∀ {a b M' : ℝ} {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → F},
      IsOneLoopIntegrand a b M' g → IsOneLoopIntegrand a b (k * M') (Φ g))
    (h : IsOneLoopIntegrandSum D M f) : IsOneLoopIntegrandSum D (k * M) (Φ f) := by
  induction h with
  | zero hM => simpa using zero (ι := ι) (F := G) (D := D) (mul_nonneg hk hM)
  | add_integrand _ hg ha hb hab ih =>
    rw [map_add, mul_add]
    exact ih.add_integrand (hΦ hg) ha hb hab

/-- **The negative of a sum** is a sum of the same constant. -/
theorem neg (h : IsOneLoopIntegrandSum D M f) : IsOneLoopIntegrandSum D M (-f) := by
  simpa using h.map zero_le_one (-AddMonoidHom.id _) fun hg ↦ by simpa using hg.neg

/-- **The difference of two sums**, with the sum of the constants. -/
theorem sub (hf : IsOneLoopIntegrandSum D M f) (hg : IsOneLoopIntegrandSum D M' g) :
    IsOneLoopIntegrandSum D (M + M') (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- **A constant multiple of a sum**, with the constant `‖c‖ M`. -/
theorem const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] (c : 𝕜)
    (h : IsOneLoopIntegrandSum D M f) : IsOneLoopIntegrandSum D (‖c‖ * M) (c • f) :=
  h.map (norm_nonneg c) (AddMonoidHom.mk' (c • ·) (smul_add c)) fun hg ↦ hg.const_smul c

/-- **A continuous linear map of a sum**, with the constant `‖L‖ M`. -/
theorem clm_comp (L : F →L[ℝ] G) (h : IsOneLoopIntegrandSum D M f) :
    IsOneLoopIntegrandSum D (‖L‖ * M) fun q p ↦ L (f q p) :=
  h.map (norm_nonneg L)
    (AddMonoidHom.mk' (fun (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → F) q p ↦ L (g q p))
      fun g g' ↦ by funext q p; simp)
    fun hg ↦ hg.clm_comp L

end Map

/-- **A finite sum of sums**, with the sum of the constants; in particular a sum of `n` one-loop
integrands of the constant `M'` is a sum of the constant `n M'` ("for a sum of `n` such functions,
with `(a, b)` varying, the bounds hold with `n C_I` in place of `C_I`"). -/
theorem finsetSum {κ : Type*} (s : Finset κ) {M : κ → ℝ}
    {f : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → F}
    (h : ∀ i ∈ s, IsOneLoopIntegrandSum D (M i) (f i)) :
    IsOneLoopIntegrandSum D (∑ i ∈ s, M i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (ι := ι) (F := F) (D := D) le_rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

end IsOneLoopIntegrandSum

/-! ### Products with regular factors -/

/-- **A regular factor of a one-loop integrand** (Balaban supplement, `S-sec:symbols`, "Bloch
norms": "a regular factor is one whose symbol is bounded with a bounded `q`-derivative, uniformly in
`k`"), read as a function `r(q, p)` of the loop momentum and the external momentum, as it enters an
integrand (`s(q)`, `s(q + p)` or `s(p)` for a symbol `s`): for `q` in the Brillouin zone and `p`
with `d(q) > 0` and `d(q + p) > 0`, `r(q, ·)` is differentiable at `p`, `‖r(q, p)‖ ≤ K` and
`‖∂_p r(q, p)‖ ≤ K`; and `q ↦ r(q, p)` is almost everywhere strongly measurable on the zone. -/
structure IsOneLoopRegularFactor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : ℝ)
    (r : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E) : Prop where
  /-- `q ↦ r(q, p)` is almost everywhere strongly measurable on the Brillouin zone. -/
  aestronglyMeasurable : ∀ p, AEStronglyMeasurable (fun q ↦ r q p) (volume.restrict (cube ι π))
  /-- `r(q, ·)` is differentiable where `d(q) > 0` and `d(q + p) > 0`. -/
  differentiableAt : ∀ q ∈ cube ι π, ∀ p, 0 < momentumDist q → 0 < momentumDist (q + p) →
    DifferentiableAt ℝ (r q) p
  /-- `‖r(q, p)‖ ≤ K`. -/
  norm_le : ∀ q ∈ cube ι π, ∀ p, 0 < momentumDist q → 0 < momentumDist (q + p) → ‖r q p‖ ≤ K
  /-- `‖∂_p r(q, p)‖ ≤ K`. -/
  norm_fderiv_le : ∀ q ∈ cube ι π, ∀ p, 0 < momentumDist q → 0 < momentumDist (q + p) →
    ‖fderiv ℝ (r q) p‖ ≤ K

namespace IsOneLoopRegularFactor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : ℝ}
  {r : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}

/-- The constant of a regular factor is nonnegative. -/
theorem nonneg [Nonempty ι] (hr : IsOneLoopRegularFactor K r) : 0 ≤ K := by
  obtain ⟨q, hq, hq₀⟩ := exists_mem_cube_momentumDist_pos (ι := ι)
  exact (norm_nonneg _).trans (hr.norm_le q hq 0 hq₀ (by rwa [add_zero]))

/-- **A constant is a regular factor**, of the constant `‖x‖`. -/
theorem const (x : E) : IsOneLoopRegularFactor ‖x‖ fun (_ _ : EuclideanSpace ℝ ι) ↦ x where
  aestronglyMeasurable _ := aestronglyMeasurable_const
  differentiableAt _ _ _ _ _ := differentiableAt_const x
  norm_le _ _ _ _ _ := le_rfl
  norm_fderiv_le _ _ _ _ _ := by simp

end IsOneLoopRegularFactor

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- **A regular factor is a one-loop integrand of the degrees `(0, 0)`.** -/
theorem IsOneLoopRegularFactor.isOneLoopIntegrand {K : ℝ}
    {r : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E} (hr : IsOneLoopRegularFactor K r) :
    IsOneLoopIntegrand 0 0 K r where
  aestronglyMeasurable := hr.aestronglyMeasurable
  differentiableAt := hr.differentiableAt
  norm_le q hq p h₀ h₁ := by simpa using hr.norm_le q hq p h₀ h₁
  norm_fderiv_le q hq p h₀ h₁ := by
    have h := hr.norm_fderiv_le q hq p h₀ h₁
    have hK : 0 ≤ K := (norm_nonneg _).trans h
    simpa using h.trans (le_mul_of_one_le_right hK (le_add_of_nonneg_right (inv_nonneg.2 h₁.le)))

/-- **The product of two one-loop integrands is a one-loop integrand, and the degrees add**
(Balaban supplement, `prop:current-terms`, step (d): the integrands are products of the symbols of
their factors, whose degrees are counted): for a continuous bilinear map `B`, `B(r(q, p), f(q, p))`
has the constant `2 ‖B‖ M M'`. -/
theorem IsOneLoopIntegrand.bilinear₂ {a b M a' b' M' : ℝ}
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → F}
    {r : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E} (B : E →L[ℝ] F →L[ℝ] G)
    (hr : IsOneLoopIntegrand a b M r) (h : IsOneLoopIntegrand a' b' M' f) :
    IsOneLoopIntegrand (a + a') (b + b') (2 * ‖B‖ * M * M') fun q p ↦ B (r q p) (f q p) where
  aestronglyMeasurable p :=
    B.continuous₂.comp_aestronglyMeasurable ((hr.aestronglyMeasurable p).prodMk
      (h.aestronglyMeasurable p))
  differentiableAt q hq p h₀ h₁ :=
    (B.hasFDerivAt_of_bilinear (hr.differentiableAt q hq p h₀ h₁).hasFDerivAt
      (h.differentiableAt q hq p h₀ h₁).hasFDerivAt).differentiableAt
  norm_le q hq p h₀ h₁ := by
    have := nonempty_of_momentumDist_pos h₀
    have hM := hr.nonneg
    have hM' := h.nonneg
    have hr₀ := hr.norm_le q hq p h₀ h₁
    have hf₀ := h.norm_le q hq p h₀ h₁
    rw [neg_add, neg_add, Real.rpow_add h₀, Real.rpow_add h₁]
    set x := momentumDist q ^ (-a)
    set y := momentumDist (q + p) ^ (-b)
    set x' := momentumDist q ^ (-a')
    set y' := momentumDist (q + p) ^ (-b')
    have hw : 0 ≤ ‖B‖ * (M * x * y) * (M' * x' * y') := by positivity
    calc ‖B (r q p) (f q p)‖ ≤ ‖B‖ * ‖r q p‖ * ‖f q p‖ := B.le_opNorm₂ _ _
      _ ≤ ‖B‖ * (M * x * y) * (M' * x' * y') := by gcongr
      _ ≤ 2 * (‖B‖ * (M * x * y) * (M' * x' * y')) := by linarith
      _ = _ := by ring
  norm_fderiv_le q hq p h₀ h₁ := by
    have := nonempty_of_momentumDist_pos h₀
    have hM := hr.nonneg
    have hM' := h.nonneg
    have hr₀ := hr.norm_le q hq p h₀ h₁
    have hr₁ := hr.norm_fderiv_le q hq p h₀ h₁
    have hf₀ := h.norm_le q hq p h₀ h₁
    have hf₁ := h.norm_fderiv_le q hq p h₀ h₁
    rw [neg_add, neg_add, Real.rpow_add h₀, Real.rpow_add h₁]
    set x := momentumDist q ^ (-a)
    set y := momentumDist (q + p) ^ (-b)
    set x' := momentumDist q ^ (-a')
    set y' := momentumDist (q + p) ^ (-b')
    set δ := 1 + (momentumDist (q + p))⁻¹
    rw [B.fderiv_of_bilinear (hr.differentiableAt q hq p h₀ h₁) (h.differentiableAt q hq p h₀ h₁)]
    have e₁ := (B.precompR (EuclideanSpace ℝ ι)).le_opNorm₂ (r q p) (fderiv ℝ (f q) p)
    have e₂ := (B.precompL (EuclideanSpace ℝ ι)).le_opNorm₂ (fderiv ℝ (r q) p) (f q p)
    calc _ ≤ ‖B.precompR (EuclideanSpace ℝ ι) (r q p) (fderiv ℝ (f q) p)‖ +
          ‖B.precompL (EuclideanSpace ℝ ι) (fderiv ℝ (r q) p) (f q p)‖ := norm_add_le _ _
      _ ≤ ‖B‖ * (M * x * y) * (M' * x' * y' * δ) + ‖B‖ * (M * x * y * δ) * (M' * x' * y') := by
        refine add_le_add (e₁.trans ?_) (e₂.trans ?_)
        · exact mul_le_mul (mul_le_mul (B.norm_precompR_le (Eₗ := EuclideanSpace ℝ ι)) hr₀
            (norm_nonneg _) (norm_nonneg _)) hf₁ (norm_nonneg _) (by positivity)
        · exact mul_le_mul (mul_le_mul (B.norm_precompL_le (Eₗ := EuclideanSpace ℝ ι)) hr₁
            (norm_nonneg _) (norm_nonneg _)) hf₀ (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans hr₁))
      _ = _ := by ring

/-- **The product of a one-loop integrand with a regular factor is a one-loop integrand of the
same degrees** (Balaban supplement, `prop:current-terms`, step (d): "every integrand has degrees
`(a, b)` at `(q, q + p)` …, and its `p`-derivative raises `b` by at most one or falls on a regular
factor"): for a continuous bilinear map `B` (a product of matrices, a pairing, a trace of a
product), `B(r(q, p), f(q, p))` has the degrees `(a, b)` and the constant `2 ‖B‖ K M`. -/
theorem IsOneLoopIntegrand.bilinear {a b M K : ℝ} {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → F}
    {r : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E} (B : E →L[ℝ] F →L[ℝ] G)
    (hr : IsOneLoopRegularFactor K r) (h : IsOneLoopIntegrand a b M f) :
    IsOneLoopIntegrand a b (2 * ‖B‖ * K * M) fun q p ↦ B (r q p) (f q p) := by
  simpa only [zero_add] using hr.isOneLoopIntegrand.bilinear₂ B h

/-- **The product of a sum of one-loop integrands with a regular factor**
(`IsOneLoopIntegrand.bilinear` term by term, `IsOneLoopIntegrandSum.map`): for a continuous
bilinear map `B` and a regular factor `r` of the constant `K`, `B(r, f)` is a sum of the same total
degree with the constant `2 ‖B‖ K M`. -/
theorem IsOneLoopIntegrandSum.bilinear [Nonempty ι] {D M K : ℝ}
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → F}
    {r : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E} (B : E →L[ℝ] F →L[ℝ] G)
    (hr : IsOneLoopRegularFactor K r) (h : IsOneLoopIntegrandSum D M f) :
    IsOneLoopIntegrandSum D (2 * ‖B‖ * K * M) fun q p ↦ B (r q p) (f q p) :=
  h.map (by have := hr.nonneg; positivity)
    (AddMonoidHom.mk'
      (fun (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → F) q p ↦ B (r q p) (g q p))
      fun g g' ↦ by funext q p; simp)
    fun hg ↦ hg.bilinear B hr

/-- **The product of two sums of one-loop integrands** (`IsOneLoopIntegrand.bilinear₂` term by
term): the total degrees add, with the constant `2 ‖B‖ M M'`. -/
theorem IsOneLoopIntegrandSum.bilinear₂ [Nonempty ι] {D M D' M' : ℝ}
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → F}
    {r : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E} (B : E →L[ℝ] F →L[ℝ] G)
    (hr : IsOneLoopIntegrandSum D M r) (h : IsOneLoopIntegrandSum D' M' f) :
    IsOneLoopIntegrandSum (D + D') (2 * ‖B‖ * M * M') fun q p ↦ B (r q p) (f q p) := by
  induction hr with
  | @zero M hM =>
    have hM' := h.nonneg
    simp only [Pi.zero_apply, map_zero, _root_.zero_apply]
    exact zero (by positivity)
  | @add_integrand M a b M₁ r r₁ hr hr₁ ha hb hab ih =>
    have h₁ : IsOneLoopIntegrandSum (D + D') (2 * ‖B‖ * M₁ * M') fun q p ↦ B (r₁ q p) (f q p) := by
      clear ih hr
      have hM₁ := hr₁.nonneg
      induction h with
      | @zero M' hM' =>
        simp only [Pi.zero_apply, map_zero]
        exact zero (by positivity)
      | @add_integrand M' a' b' M'' f f' _ hf ha' hb' hab' ih =>
        have h := ih.add_integrand (hr₁.bilinear₂ B hf) (add_nonneg ha ha') (add_nonneg hb hb')
          (by linarith)
        convert h using 1
        · ring
        · funext q p
          simp
    convert ih.add h₁ using 1
    · ring
    · funext q p
      simp

end CoreLean.WilsonLoop
