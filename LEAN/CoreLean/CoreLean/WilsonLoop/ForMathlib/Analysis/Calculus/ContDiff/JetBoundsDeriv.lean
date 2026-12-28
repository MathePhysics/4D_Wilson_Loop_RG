module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.ContDiff.JetBounds
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.ContDiff.VanishingOrder
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Jet bounds of derivatives, inverses, reparametrisations and functions vanishing at a point

The calculus of the jet bounds `IsBigOJet` ("a derivative costs one factor `κ`") beyond the sums
and the bilinear maps of `JetBounds.lean`:

* the derivative of a family with jet bounds of order `n + 1` has jet bounds of order `n`, with
  the weight `u κ`, and conversely;
* the inverse of a family of scalars with the weight `u`, bounded below by `u`, has jet bounds with
  the weight `u⁻¹`, by induction on the order from `D(g⁻¹) = -g⁻² Dg`;
* jet bounds pass to the reparametrisations `y ↦ f (c + L y)` by affine maps with a fixed linear
  part;
* a function of class `C^n` which vanishes to the order `d` at `x₀` has jet bounds with the weight
  `r ^ d` and the cost `r⁻¹` along points at a distance `O(r)` from `x₀`, for a bounded `r ≠ 0`:
  the symbols of the lattice operators near a zero momentum.

## Main statements

* `IsBigOJet.zero`: the zero family has the jet bounds of every weight.
* `IsBigOJet.fderiv`, `IsBigOJet.of_fderiv`: the jet bounds of the derivative.
* `IsBigOJet.inv`: the jet bounds of the inverse of a family of scalars.
* `IsBigOJet.compL`: composites of families of continuous linear maps multiply the weights.
* `ContinuousLinearMap.iteratedFDeriv_comp_right_of_contDiffAt`: the iterated derivatives of
  `f ∘ g`, `g` continuous linear, for `f` of class `C^n` at the point;
  `ContDiffAt.norm_iteratedFDeriv_comp_add_clm_le`, `IsBigOJet.comp_add_clm`: affine
  reparametrisations.
* `ContDiff.isBigOJet_of_vanishesToOrder`: the jet bounds of a function vanishing to the
  order `d` at a point (`VanishesToOrder`); `ContDiff.isBigOJet_comp_add_clm`: along affine
  reparametrisations.
* `Asymptotics.IsBigO.pow_tsub_isBigO_pow_mul_inv_pow`: `r ^ (d - i) = O(r ^ d r⁻ⁱ)` for bounded
  `r`.

## References

* Supplement `S-prop:bare-polarisation`, Steps 2 and 3: the degrees of the symbols, and "a
  derivative in `ξ` costs at most one factor `a⁻¹`".
-/

@[expose] public section

open Filter Asymptotics Set Metric
open scoped Topology

section General

variable {𝕜 α E E' F G H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedAddCommGroup H]
  [NormedSpace 𝕜 H]

/-- **The iterated derivatives of a composite with a continuous linear map on the right**, for a
function of class `C^n` at the point: the local form of Mathlib's
`ContinuousLinearMap.iteratedFDeriv_comp_right`, which assumes `ContDiff`. -/
theorem ContinuousLinearMap.iteratedFDeriv_comp_right_of_contDiffAt (g : E' →L[𝕜] E) {f : E → F}
    {x : E'} {n : WithTop ℕ∞} (hf : ContDiffAt 𝕜 n f (g x)) {i : ℕ} (hi : i ≤ n) :
    iteratedFDeriv 𝕜 i (f ∘ g) x =
      (iteratedFDeriv 𝕜 i f (g x)).compContinuousLinearMap fun _ ↦ g := by
  obtain ⟨t, hts, ht, hxt⟩ := _root_.mem_nhds_iff.1 ((hf.of_le hi).eventually (by simp))
  have h := g.iteratedFDerivWithin_comp_right (f := f)
    (fun w hw ↦ (hts hw).contDiffWithinAt) ht.uniqueDiffOn (ht.preimage g.continuous).uniqueDiffOn
    hxt le_rfl
  rwa [iteratedFDerivWithin_of_isOpen _ (ht.preimage g.continuous) hxt,
    iteratedFDerivWithin_of_isOpen _ ht hxt] at h

/-- **The derivatives of an affine reparametrisation**: for `f` of class `C^j` at `c + L y`,
`‖D^j (z ↦ f (c + L z))(y)‖ ≤ ‖L‖ ^ j ‖D^j f(c + L y)‖`
(`ContinuousLinearMap.iteratedFDeriv_comp_right_of_contDiffAt`, with a translation). -/
theorem ContDiffAt.norm_iteratedFDeriv_comp_add_clm_le {f : E → F} {c : E} (L : E' →L[𝕜] E)
    {y : E'} {j : ℕ} (hf : ContDiffAt 𝕜 j f (c + L y)) :
    ‖iteratedFDeriv 𝕜 j (fun z ↦ f (c + L z)) y‖ ≤ ‖L‖ ^ j * ‖iteratedFDeriv 𝕜 j f (c + L y)‖ := by
  have hg : ContDiffAt 𝕜 j (fun w ↦ f (c + w)) (L y) :=
    hf.comp (L y) (contDiffAt_const.add contDiffAt_id)
  rw [show (fun z ↦ f (c + L z)) = (fun w ↦ f (c + w)) ∘ L from rfl,
    L.iteratedFDeriv_comp_right_of_contDiffAt hg le_rfl, iteratedFDeriv_comp_add_left]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]

namespace IsBigOJet

variable {n : ℕ} {l : Filter α} {f : α → E → F} {x : α → E} {u v κ : α → ℝ}

/-- **The zero family** has the jet bounds of every weight. -/
theorem zero : IsBigOJet 𝕜 n l (fun _ _ ↦ (0 : F)) x u κ :=
  ⟨Eventually.of_forall fun _ ↦ contDiffAt_const, fun j _ ↦ by
    simpa [iteratedFDeriv_fun_zero] using isBigO_zero _ _⟩

/-- **The derivative** of a family with jet bounds of order `n + 1` has jet bounds of order `n`,
with the weight `u κ`. -/
theorem fderiv (h : IsBigOJet 𝕜 (n + 1) l f x u κ) :
    IsBigOJet 𝕜 n l (fun a ↦ fderiv 𝕜 (f a)) x (u * κ) κ := by
  refine ⟨h.eventually_contDiffAt.mono fun a ha ↦ ha.fderiv_right (by norm_cast), fun j hj ↦ ?_⟩
  exact isBigO_norm_left.1 (((h.isBigO (j + 1) (by omega)).norm_left).congr
    (fun a ↦ norm_iteratedFDeriv_fderiv.symm) fun a ↦ by simp only [Pi.mul_apply]; ring)

/-- **Jet bounds from those of the derivative**: a family of class `C^{n+1}` whose values are
`O(u)` and whose derivative has jet bounds of order `n` with the weight `u κ` has jet bounds of
order `n + 1` with the weight `u`. -/
theorem of_fderiv (hc : ∀ᶠ a in l, ContDiffAt 𝕜 (n + 1 : ℕ) (f a) (x a))
    (h₀ : (fun a ↦ f a (x a)) =O[l] u)
    (h : IsBigOJet 𝕜 n l (fun a ↦ _root_.fderiv 𝕜 (f a)) x (u * κ) κ) :
    IsBigOJet 𝕜 (n + 1) l f x u κ := by
  refine ⟨hc, fun j hj ↦ ?_⟩
  rcases j with _ | j
  · exact isBigO_norm_left.1 (h₀.norm_left.congr (fun a ↦ norm_iteratedFDeriv_zero.symm)
      fun a ↦ by simp)
  · exact isBigO_norm_left.1 (((h.isBigO j (by omega)).norm_left).congr
      (fun a ↦ norm_iteratedFDeriv_fderiv) fun a ↦ by simp only [Pi.mul_apply]; ring)

/-- **Composites of families of continuous linear maps multiply the weights** (Leibniz's rule,
`IsBigOJet.bilinear`), the maps being linear over an algebra `𝕜'` over the field `𝕜` of the
derivatives. -/
theorem compL {𝕜' : Type*} [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜'] {U V W : Type*}
    [NormedAddCommGroup U] [NormedSpace 𝕜' U] [NormedAddCommGroup V] [NormedSpace 𝕜' V]
    [NormedAddCommGroup W] [NormedSpace 𝕜' W] [NormedSpace 𝕜 U] [NormedSpace 𝕜 V]
    [NormedSpace 𝕜 W] [IsScalarTower 𝕜 𝕜' U] [IsScalarTower 𝕜 𝕜' V] [IsScalarTower 𝕜 𝕜' W]
    {A : α → E → V →L[𝕜'] W} {B : α → E → U →L[𝕜'] V}
    (hA : IsBigOJet 𝕜 n l A x u κ) (hB : IsBigOJet 𝕜 n l B x v κ) :
    IsBigOJet 𝕜 n l (fun a y ↦ (A a y).comp (B a y)) x (u * v) κ :=
  hA.bilinear ((ContinuousLinearMap.compL 𝕜' U V W).bilinearRestrictScalars 𝕜) hB

/-- **Affine reparametrisations**: jet bounds at the points `c a + L (x a)` pass to the families
`y ↦ f a (c a + L y)` at the points `x a`, for a fixed continuous linear map `L`. -/
theorem comp_add_clm {c : α → E} {x : α → E'} (L : E' →L[𝕜] E)
    (hf : IsBigOJet 𝕜 n l f (fun a ↦ c a + L (x a)) u κ) :
    IsBigOJet 𝕜 n l (fun a y ↦ f a (c a + L y)) x u κ := by
  refine ⟨hf.eventually_contDiffAt.mono fun a ha ↦
    ha.comp (x a) (contDiffAt_const.add L.contDiff.contDiffAt), fun j hj ↦ ?_⟩
  refine (IsBigO.of_norm_eventuallyLE ?_).trans ((hf.isBigO j hj).norm_left.const_mul_left
    (‖L‖ ^ j))
  filter_upwards [hf.eventually_contDiffAt] with a ha
  exact (ha.of_le (by exact_mod_cast hj)).norm_iteratedFDeriv_comp_add_clm_le L

variable {𝕜' : Type*} [NormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']

/-- **The inverse of a family of scalars**: if `g` has jet bounds with the weight `u` and is
bounded below by `u` at the points, `g⁻¹ = O(u⁻¹)`, then `g⁻¹` has jet bounds with the weight
`u⁻¹` and the same cost: by induction on the order, from `D(g⁻¹) = -g⁻¹ g⁻¹ Dg`. -/
theorem inv {g : α → E → 𝕜'} (hg : IsBigOJet 𝕜 n l g x u κ)
    (h₀ : ∀ᶠ a in l, g a (x a) ≠ 0) (hinv : (fun a ↦ (g a (x a))⁻¹) =O[l] fun a ↦ (u a)⁻¹) :
    IsBigOJet 𝕜 n l (fun a y ↦ (g a y)⁻¹) x (fun a ↦ (u a)⁻¹) κ := by
  have hc {m : ℕ} (hm : IsBigOJet 𝕜 m l g x u κ) :
      ∀ᶠ a in l, ContDiffAt 𝕜 m (fun y ↦ (g a y)⁻¹) (x a) :=
    (hm.eventually_contDiffAt.and h₀).mono fun a ha ↦ ha.1.inv ha.2
  induction n with
  | zero =>
    refine ⟨hc hg, fun j hj ↦ ?_⟩
    obtain rfl : j = 0 := by omega
    exact isBigO_norm_left.1 (hinv.norm_left.congr
      (fun a ↦ (norm_iteratedFDeriv_zero (f := fun y ↦ (g a y)⁻¹)).symm) fun a ↦ by simp)
  | succ n ih =>
    have hi := ih (hg.of_le n.le_succ)
    refine of_fderiv (hc hg) hinv ?_
    -- the weight `u` does not vanish, eventually
    have hu : ∀ᶠ a in l, u a ≠ 0 := by
      obtain ⟨C, hC⟩ := hg.isBigO_apply.bound
      filter_upwards [hC, h₀] with a ha ha₀ hua
      rw [hua, norm_zero, mul_zero] at ha
      exact ha₀ (norm_le_zero_iff.1 ha)
    -- the derivative of the inverse is `-(g⁻¹ g⁻¹) • Dg`
    refine ((((hi.bilinear (ContinuousLinearMap.mul 𝕜 𝕜') hi).bilinear
      (ContinuousLinearMap.lsmul 𝕜 𝕜') hg.fderiv).neg.congr ?_)).trans_isBigO
        (EventuallyEq.isBigO (hu.mono fun a ha ↦ ?_))
    · filter_upwards [hg.eventually_contDiffAt, h₀] with a ha ha₀
      have hne : ∀ᶠ y in 𝓝 (x a), g a y ≠ 0 := ha.continuousAt.eventually_ne ha₀
      have hd : ∀ᶠ y in 𝓝 (x a), DifferentiableAt 𝕜 (g a) y :=
        (ha.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
      filter_upwards [hne, hd] with y hy hdy
      rw [show (fun y ↦ (g a y)⁻¹) = Inv.inv ∘ g a from rfl,
        ((hasFDerivAt_inv' hy).comp y hdy.hasFDerivAt).fderiv]
      ext w
      simp only [ContinuousLinearMap.lsmul_apply, ContinuousLinearMap.mul_apply',
        _root_.neg_apply, _root_.smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.mulLeftRight_apply, smul_eq_mul]
      ring
    · simp only [Pi.mul_apply]
      field_simp

end IsBigOJet

end General

section Real

variable {α E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {l : Filter α}

/-- **The powers of a bounded function**: `r ^ (d - i) = O(r ^ d r⁻ⁱ)` along `l` for `r = O(1)`
which does not vanish, the subtraction being that of `ℕ`: for `i > d` the right side is bounded
below. -/
theorem Asymptotics.IsBigO.pow_tsub_isBigO_pow_mul_inv_pow {r : α → ℝ}
    (hr : r =O[l] fun _ ↦ (1 : ℝ)) (hr₀ : ∀ᶠ a in l, r a ≠ 0) (d i : ℕ) :
    (fun a ↦ r a ^ (d - i)) =O[l] fun a ↦ r a ^ d * (r a)⁻¹ ^ i := by
  have h := (isBigO_refl (fun a ↦ r a ^ d * (r a)⁻¹ ^ i) l).mul (hr.pow (i - d))
  simp only [one_pow, mul_one] at h
  refine (EventuallyEq.isBigO (hr₀.mono fun a ha ↦ ?_)).trans h
  have e : d - i + i = d + (i - d) := by omega
  rw [mul_right_comm, ← pow_add, ← e, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ ha, one_pow,
    mul_one]

/-- **The jet bounds of a function vanishing to the order `d` at a point**: if `f` is of class
`C^m`, `m ≥ n, d`, and vanishes to the order `d` at `x₀` (`VanishesToOrder`), then along points
`q` at a distance `O(r)` from `x₀`, for a bounded `r ≠ 0`, `f` has the jet bounds of order `n`
with the weight `r ^ d` and the cost `r⁻¹`: `‖D^j f(q)‖ ≤ C r^{d-j}`.

For `j ≤ d` this is the mean value theorem (`exists_norm_iteratedFDeriv_le_mul_norm_sub_pow`); for
`j > d` the derivatives are bounded on the bounded sets and `r^{d-j}` is bounded below. -/
theorem ContDiff.isBigOJet_of_vanishesToOrder [ProperSpace E] {f : E → F}
    {m : WithTop ℕ∞} {n d : ℕ} {x₀ : E} (hf : ContDiff ℝ m f) (hn : n ≤ m) (hd : d ≤ m)
    (h₀ : VanishesToOrder ℝ f x₀ d) {q : α → E} {r : α → ℝ}
    (hq : (fun a ↦ q a - x₀) =O[l] r) (hr : r =O[l] fun _ ↦ (1 : ℝ))
    (hr₀ : ∀ᶠ a in l, r a ≠ 0) :
    IsBigOJet ℝ n l (fun _ ↦ f) q (fun a ↦ r a ^ d) fun a ↦ (r a)⁻¹ := by
  obtain ⟨R, hR⟩ := (hq.trans hr).bound
  have hball : ∀ᶠ a in l, q a ∈ closedBall x₀ R := hR.mono fun a ha ↦ by
    simpa [dist_eq_norm] using ha
  obtain ⟨M, hM⟩ := exists_norm_iteratedFDeriv_le_mul_norm_sub_pow (hf.of_le hd) h₀ R
  refine ⟨Eventually.of_forall fun a ↦ (hf.of_le hn).contDiffAt, fun j hj ↦ ?_⟩
  -- the derivative of order `j` is `O(‖q - x₀‖ ^ (d - j))`
  have hj' : (fun a ↦ iteratedFDeriv ℝ j f (q a)) =O[l] fun a ↦ ‖q a - x₀‖ ^ (d - j) := by
    rcases le_or_gt j d with hjd | hjd
    · exact IsBigO.of_bound M (hball.mono fun a ha ↦ by
        simpa only [norm_pow, norm_norm] using hM j hjd (q a) ha)
    · obtain ⟨M', hM'⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn
        (hf.continuous_iteratedFDeriv (m := j) (le_trans (by exact_mod_cast hj) hn)).continuousOn
      exact IsBigO.of_bound M' (hball.mono fun a ha ↦ by
        simpa [Nat.sub_eq_zero_of_le hjd.le] using hM' (q a) ha)
  refine (hj'.trans ((hq.norm_left.pow (d - j)))).trans ?_
  exact hr.pow_tsub_isBigO_pow_mul_inv_pow hr₀ d j

/-- **The jet bounds of a function vanishing to the order `d` at `0`, along affine
reparametrisations**: for bounded `x' ≠ 0`, `x = O(x')` and `c = O(x')`, the families
`p ↦ f (c + L p)` have at the points `x` the jet bounds with the weight `‖x'‖ ^ d` and the cost
`‖x'‖⁻¹` (`ContDiff.isBigOJet_of_vanishesToOrder`, `IsBigOJet.comp_add_clm`): the form
of the bounds of a symbol at the momenta `p' + kp` on the outer region `|p| ≲ |p'|`. -/
theorem ContDiff.isBigOJet_comp_add_clm {P P' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup P'] [ProperSpace E] {f : E → F} {m : WithTop ℕ∞} {n d : ℕ}
    (hf : ContDiff ℝ m f) (hn : n ≤ m) (hd : d ≤ m) (h₀ : VanishesToOrder ℝ f 0 d)
    {x' : α → P'} {x : α → P} (hx' : x' =O[l] fun _ ↦ (1 : ℝ)) (hx'₀ : ∀ᶠ a in l, x' a ≠ 0)
    (hx : x =O[l] x') {c : α → E} (hc : c =O[l] x') (L : P →L[ℝ] E) :
    IsBigOJet ℝ n l (fun a p ↦ f (c a + L p)) x (fun a ↦ ‖x' a‖ ^ d) fun a ↦ ‖x' a‖⁻¹ :=
  (hf.isBigOJet_of_vanishesToOrder hn hd h₀
    (by simpa only [sub_zero] using (hc.add ((L.isBigO_comp x l).trans hx)).norm_right)
    hx'.norm_left (hx'₀.mono fun _ ha ↦ norm_ne_zero_iff.2 ha)).comp_add_clm L

end Real
