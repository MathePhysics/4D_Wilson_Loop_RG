module

public import CoreLean.WilsonLoop.Core.TorusStep

/-!
# Finitely many omitted momenta do not change the limits of the means

Supplement `S-lem:infinite-volume`, proof: "the point `p ∈ 2πℚ^4` is fixed along the sequence, so
`ℤp` consists of a fixed number `m_0` of points, which apart from `0` and `-p` are not singular,
and their omission changes the Riemann sum by at most `C_p m_0 N^{-4}`"; and
`S-prop:one-loop-window`, Step 2: "besides `ℤ(p₀ + l)` these sums omit a set of points which does
not depend on `m`".  The means `N^{-#ι} Σ_{p'} f(p')` over the momenta of the tori of growing side
`N` do not see the values of `f` at a fixed finite set of momenta: a sum of `f` over labels whose
momenta lie in a fixed finite set `F` is a combination of the finitely many values of `f` on `F`,
with coefficients `0` or `1` (`sum_torusMomentum_eq_sum_ite`), so that `N^{-#ι}` times it tends to
`0` (`tendsto_inv_pow_smul_sum_torusMomentum`).  In particular the means off two sets of omitted
momenta whose symmetric difference meets the Brillouin zone in finitely many points have the same
limits (`tendsto_torusMean_sub_torusMean`).

Only the values of `f` at the points of `F` enter, so no bound of `f` near its singular points is
needed here: the points of `F` are fixed, and the function is evaluated at them.  What the source
asks of the omitted points, that they avoid the singular points, is what makes the function of the
momenta agree with the integrand of the torus there (`IsTorusSymbolOf`).

## Main statements

* `CoreLean.WilsonLoop.sum_torusMomentum_eq_sum_ite`: a sum over labels whose momenta lie in a
  finite set `F` as a combination of the values on `F`.
* `CoreLean.WilsonLoop.tendsto_inv_pow_smul_sum_torusMomentum`: `N^{-#ι}` times such a sum tends
  to `0` as `N → ∞`, the momenta staying in one finite set.
* `CoreLean.WilsonLoop.tendsto_torusMean_sub_torusMean`: means off two sets of omitted momenta
  whose symmetric difference meets the Brillouin zone in a finite set differ by terms which tend
  to `0`.
* `CoreLean.WilsonLoop.tendsto_inv_pow_smul_sum_of_norm_le`,
  `tendsto_inv_pow_smul_sum_of_mem_torusMomenta_of_norm_le`: the same for functions which change
  with the torus, bounded at each of the fixed momenta.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-lem:infinite-volume` (proof),
  `S-prop:one-loop-window` (Step 2).
-/

@[expose] public section

open Filter Finset EuclideanSpace
open scoped Topology Real

namespace CoreLean.WilsonLoop

variable {ι E : Type*} [Fintype ι]

/-- **A sum over labels whose momenta lie in a finite set `F` is a combination of the values on
`F`**: `Σ_{r ∈ D} f(p_r) = Σ_{y ∈ F} [y ∈ p(D)] f(y)`, the momenta of distinct labels being
distinct (`torusMomentum_injective`). -/
theorem sum_torusMomentum_eq_sum_ite [AddCommMonoid E] {N : ℕ} [NeZero N]
    (D : Finset (ι → ZMod N)) {F : Finset (EuclideanSpace ℝ ι)}
    (hD : ∀ r ∈ D, torusMomentum r ∈ F) (f : EuclideanSpace ℝ ι → E) :
    ∑ r ∈ D, f (torusMomentum r) =
      ∑ y ∈ F, if y ∈ D.image torusMomentum then f y else 0 := by
  classical
  rw [sum_ite_mem, inter_eq_right.2 fun y hy ↦ ?_,
    sum_image fun r _ r' _ h ↦ torusMomentum_injective h]
  obtain ⟨r, hr, rfl⟩ := mem_image.1 hy
  exact hD r hr

/-- **`N^{-#ι} → 0` as the side `N` of the tori grows.** -/
theorem tendsto_inv_natCast_pow_card [Nonempty ι] {α : Type*} {l : Filter α} {N : α → ℕ+}
    (hN : Tendsto N l atTop) :
    Tendsto (fun a ↦ (((N a : ℕ) : ℝ) ^ Fintype.card ι)⁻¹) l (𝓝 0) :=
  tendsto_inv_atTop_zero.comp <| (tendsto_pow_atTop Fintype.card_ne_zero).comp <|
    tendsto_natCast_atTop_atTop.comp (tendsto_PNat_val_atTop_atTop.comp hN)

variable {𝕜 : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]

/-- **Finitely many fixed momenta do not contribute to the limits of the means** (Supplement
`S-lem:infinite-volume`, proof: the omission of a fixed number of points "changes the Riemann sum
by at most `C_p m_0 N^{-4}`"): as the side `N` of the tori grows, if the momenta of the labels of
the sets `D` eventually lie in one finite set `F`, then `N^{-#ι} Σ_{r ∈ D} f(p_r) → 0`, for every
function `f` of the momenta with values in a topological vector space. -/
theorem tendsto_inv_pow_smul_sum_torusMomentum [Nonempty ι] {α : Type*} {l : Filter α}
    {N : α → ℕ+} (hN : Tendsto N l atTop) (D : ∀ a, Finset (ι → ZMod (N a)))
    {F : Set (EuclideanSpace ℝ ι)} (hF : F.Finite)
    (hD : ∀ᶠ a in l, ∀ r ∈ D a, torusMomentum r ∈ F) (f : EuclideanSpace ℝ ι → E) :
    Tendsto (fun a ↦ (((N a : ℕ) : 𝕜) ^ Fintype.card ι)⁻¹ • ∑ r ∈ D a, f (torusMomentum r)) l
      (𝓝 0) := by
  classical
  obtain ⟨F, rfl⟩ := hF.exists_finset_coe
  have hr := tendsto_inv_natCast_pow_card (ι := ι) hN
  have hcoef (y : EuclideanSpace ℝ ι) : Tendsto (fun a ↦ (((N a : ℕ) : 𝕜) ^ Fintype.card ι)⁻¹ *
      if y ∈ (D a).image torusMomentum then 1 else 0) l (𝓝 0) := by
    refine squeeze_zero_norm (fun a ↦ ?_) hr
    rw [norm_mul, norm_inv, norm_pow, RCLike.norm_natCast]
    refine mul_le_of_le_one_right (by positivity) ?_
    split_ifs <;> simp
  have hlim := tendsto_finsetSum F fun y _ ↦ (hcoef y).smul_const (f y)
  simp only [zero_smul, sum_const_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hD] with a ha
  rw [sum_torusMomentum_eq_sum_ite (D a) (fun r hr ↦ by simpa using ha r hr) f, smul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  split_ifs <;> simp

omit [Fintype ι] in
/-- **A lattice meets a cube in finitely many points**: the lattice `2aℤ^ι` is discrete and closed
and the cube is bounded. -/
theorem finite_cubicLattice_inter_cube [Finite ι] (a b : ℝ) :
    ((cubicLattice ι a : Set (EuclideanSpace ℝ ι)) ∩ cube ι b).Finite := by
  have := Fintype.ofFinite ι
  rw [Set.inter_comm]
  exact Metric.finite_isBounded_inter_isClosed
    (SetLike.isDiscrete_iff_discreteTopology.2 inferInstance) isCompact_cube.isBounded
    isClosed_cubicLattice

/-- **Omitted momenta on a fixed lattice do not contribute to the limits of the means**: as the
side `N` of the tori grows, if the momenta of the labels of the sets `D` eventually lie in the
momenta `(2π/N₀)ℤ^ι` of one torus, then `N^{-#ι} Σ_{r ∈ D} f(p_r) → 0`
(`tendsto_inv_pow_smul_sum_torusMomentum`, the momenta of the labels lying in `[-π, π]^ι`). -/
theorem tendsto_inv_pow_smul_sum_torusMomentum_of_mem_torusMomenta [Nonempty ι] {α : Type*}
    {l : Filter α} {N : α → ℕ+} (hN : Tendsto N l atTop) (D : ∀ a, Finset (ι → ZMod (N a)))
    {N₀ : ℕ} (hD : ∀ᶠ a in l, ∀ r ∈ D a, torusMomentum r ∈ torusMomenta ι N₀)
    (f : EuclideanSpace ℝ ι → E) :
    Tendsto (fun a ↦ (((N a : ℕ) : 𝕜) ^ Fintype.card ι)⁻¹ • ∑ r ∈ D a, f (torusMomentum r)) l
      (𝓝 0) :=
  tendsto_inv_pow_smul_sum_torusMomentum hN D (finite_cubicLattice_inter_cube _ π)
    (hD.mono fun _ ha r hr ↦ ⟨ha r hr, torusMomentum_mem_cube r⟩) f

/-- **Means off two sets of omitted momenta which differ by finitely many momenta have the same
limits** (Supplement `S-prop:one-loop-window`, Step 2: "these sums omit a set of points which does
not depend on `m`"; `S-lem:infinite-volume`, proof): if the symmetric difference of `S` and `S'`
meets the Brillouin zone `[-π, π]^ι` in a finite set, then
`torusMean S f N - torusMean S' f N → 0` as `N → ∞`. -/
theorem tendsto_torusMean_sub_torusMean [DecidableEq ι] [Nonempty ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S S' : Set (EuclideanSpace ℝ ι)}
    (hSS' : (symmDiff S S' ∩ cube ι π).Finite) (f : EuclideanSpace ℝ ι → E) {α : Type*}
    {l : Filter α} {N : α → ℕ+} (hN : Tendsto N l atTop) :
    Tendsto (fun a ↦ torusMean S f (N a) - torusMean S' f (N a)) l (𝓝 0) := by
  classical
  set g := Sᶜ.indicator f - S'ᶜ.indicator f
  have hg (y : EuclideanSpace ℝ ι) (hy : g y ≠ 0) : y ∈ symmDiff S S' := by
    by_contra h
    rw [Set.mem_symmDiff, not_or, not_and_not_right, not_and_not_right] at h
    by_cases hS : y ∈ S
    · simp [g, hS, h.1 hS] at hy
    · simp [g, hS, mt h.2 hS] at hy
  refine (tendsto_inv_pow_smul_sum_torusMomentum (𝕜 := ℝ) hN
    (fun a ↦ univ.filter fun r ↦ torusMomentum r ∈ symmDiff S S') hSS'
    (.of_forall fun a r hr ↦ ⟨(mem_filter.1 hr).2, torusMomentum_mem_cube r⟩) g).congr
    fun a ↦ ?_
  rw [torusMean, torusMean, ← smul_sub, ← sum_sub_distrib,
    sum_filter_of_ne fun r _ hr ↦ hg _ hr]
  rfl

/-- **Finitely many fixed momenta, at which the functions stay bounded, do not contribute to the
limits of the means** (Supplement `S-prop:one-loop-window`, Step 2: the omitted points "avoid the
singular points of the integrands of the level, where these integrands are therefore bounded";
`S-lem:infinite-volume`, proof: the omission "changes the Riemann sum by at most
`C_p m_0 N^{-4}`"): as the side `N` of the tori grows, if the momenta of the labels of the sets `D`
eventually lie in one finite set `S`, and at each point `y` of `S` the functions `g` are eventually
bounded at the labels of `D` of momentum `y`, then `N^{-#ι} Σ_{r ∈ D} g(r) → 0`.  Unlike in
`tendsto_inv_pow_smul_sum_torusMomentum`, the functions may change with the torus. -/
theorem tendsto_inv_pow_smul_sum_of_norm_le [Nonempty ι] {V : Type*} [SeminormedAddCommGroup V]
    [NormedSpace 𝕜 V] {α : Type*} {l : Filter α} {N : α → ℕ+} (hN : Tendsto N l atTop)
    (D : ∀ a, Finset (ι → ZMod (N a))) {S : Set (EuclideanSpace ℝ ι)} (hS : S.Finite)
    (hD : ∀ᶠ a in l, ∀ r ∈ D a, torusMomentum r ∈ S) (g : ∀ a, (ι → ZMod (N a)) → V)
    (hg : ∀ y ∈ S, ∃ C, ∀ᶠ a in l, ∀ r ∈ D a, torusMomentum r = y → ‖g a r‖ ≤ C) :
    Tendsto (fun a ↦ (((N a : ℕ) : 𝕜) ^ Fintype.card ι)⁻¹ • ∑ r ∈ D a, g a r) l (𝓝 0) := by
  classical
  obtain ⟨S, rfl⟩ := hS.exists_finset_coe
  choose! C hC using hg
  have hCa : ∀ᶠ a in l, ∀ y ∈ S, ∀ r ∈ D a, torusMomentum r = y → ‖g a r‖ ≤ C y :=
    (eventually_all_finset S).2 hC
  have hlim := (tendsto_inv_natCast_pow_card (ι := ι) hN).mul_const (∑ y ∈ S, |C y|)
  rw [zero_mul] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hD, hCa] with a ha hCa
  rw [norm_smul, norm_inv, norm_pow, RCLike.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ‖∑ r ∈ D a, g a r‖ ≤ ∑ r ∈ D a, |C (torusMomentum r)| :=
        (norm_sum_le _ _).trans (sum_le_sum fun r hr ↦
          (hCa _ (ha r hr) r hr rfl).trans (le_abs_self _))
    _ = ∑ y ∈ (D a).image torusMomentum, |C y| :=
        (sum_image (f := fun y ↦ |C y|) fun r _ r' _ h ↦ torusMomentum_injective h).symm
    _ ≤ ∑ y ∈ S, |C y| :=
        sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun r hr ↦ ha r hr)
          fun _ _ _ ↦ abs_nonneg _

/-- **Momenta on a fixed lattice, at which the functions stay bounded, do not contribute to the
limits of the means**: as the side `N` of the tori grows, if the momenta of the labels of the sets
`D` eventually lie in the momenta `(2π/N₀)ℤ^ι` of one torus, and at each momentum `y` the functions
`g` are eventually bounded at the labels of `D` of momentum `y`, then `N^{-#ι} Σ_{r ∈ D} g(r) → 0`
(`tendsto_inv_pow_smul_sum_of_norm_le`, the momenta of the labels lying in `[-π, π]^ι`). -/
theorem tendsto_inv_pow_smul_sum_of_mem_torusMomenta_of_norm_le [Nonempty ι] {V : Type*}
    [SeminormedAddCommGroup V] [NormedSpace 𝕜 V] {α : Type*} {l : Filter α} {N : α → ℕ+}
    (hN : Tendsto N l atTop) (D : ∀ a, Finset (ι → ZMod (N a))) {N₀ : ℕ}
    (hD : ∀ᶠ a in l, ∀ r ∈ D a, torusMomentum r ∈ torusMomenta ι N₀)
    (g : ∀ a, (ι → ZMod (N a)) → V)
    (hg : ∀ y, ∃ C, ∀ᶠ a in l, ∀ r ∈ D a, torusMomentum r = y → ‖g a r‖ ≤ C) :
    Tendsto (fun a ↦ (((N a : ℕ) : 𝕜) ^ Fintype.card ι)⁻¹ • ∑ r ∈ D a, g a r) l (𝓝 0) :=
  tendsto_inv_pow_smul_sum_of_norm_le hN D (finite_cubicLattice_inter_cube _ π)
    (hD.mono fun _ ha r hr ↦ ⟨ha r hr, torusMomentum_mem_cube r⟩) g fun y _ ↦ hg y

end CoreLean.WilsonLoop
