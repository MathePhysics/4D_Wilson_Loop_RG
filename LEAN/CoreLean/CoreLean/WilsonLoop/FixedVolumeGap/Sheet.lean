module

public import CoreLean.WilsonLoop.FixedVolumeGap.Flux
public import CoreLean.WilsonLoop.GaugeGroup.Trace

/-!
# The sheet over a small neighbourhood of `1`, and flux cocycles away from the marks

The topological half of [FV] §4 `lem:correction` (upstream's `drafts/FINITE_VOLUME_MASS_GAP.tex`,
fv:244–260): for small thresholds `δ` the projection `π : G̃ → G` is injective on the sheet `V_δ`
over `{s < δ}`, so that `V_δ` meets each fibre `γ V_δ` of `Γ` at most once; hence two flux cocycles
of a field for one lift agree on every plaquette farther than the range `D` from the marks.

The plaquette weight controls the distance to `1`: for a unitary `U`,
`|U_ij - δ_ij|² ≤ 2 (N - Re Tr U) = 2N s(U)` (`Matrix.norm_sub_one_apply_sq_le`), so that the sets
`{s < δ}` shrink into every neighbourhood of `1` in `G` (`GaugeGroup.exists_wilsonTerm_lt_subset`);
taking one inside an evenly covered neighbourhood of `1`, the sheet `V_δ`, a connected subset of
its preimage, lies in one sheet of the trivialisation.

## Main statements

* `Matrix.norm_sub_one_apply_sq_le`: the entries of `U - 1` for a unitary `U`.
* `CoreLean.GaugeGroup.exists_wilsonTerm_lt_subset`: `{s < δ₀}` lies in a given neighbourhood of
  `1` for small `δ₀`.
* `CoreLean.GaugeGroup.UniversalCover.exists_injOn_sheet`: `π` is injective on `V_δ` for small `δ`.
* `CoreLean.GaugeGroup.UniversalCover.exists_isFluxCocycle_eq`: two flux cocycles of a field for
  one lift agree on the plaquettes farther than `D` from the marks, for small `δ`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The entries of `U - 1` for a unitary matrix**: `|U_ij - δ_ij|² ≤ 2 (#n - Re Tr U)`.  The
row `i` of `U` is a unit vector, at distance `2 - 2 Re U_ii` from `e_i`, and
`1 - Re U_ii ≤ Σ_l (1 - Re U_ll)`, each term being nonnegative. -/
theorem norm_sub_one_apply_sq_le {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) (i j : n) :
    ‖U i j - (1 : Matrix n n ℂ) i j‖ ^ 2 ≤ 2 * (Fintype.card n - (trace U).re) := by
  have hle (l : n) : (U l l).re ≤ 1 :=
    (Complex.re_le_norm _).trans (entry_norm_bound_of_unitary hU l l)
  -- the row `i` is a unit vector
  have hrow : ∑ l, ‖U i l‖ ^ 2 = 1 := by
    have h : (U * Uᴴ) i i = (∑ l, ‖U i l‖ ^ 2 : ℝ) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ← starRingEnd_apply,
        RCLike.mul_conj]
      norm_cast
    have h₁ : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hU
    rw [h₁, one_apply_eq] at h
    exact_mod_cast h.symm
  have hii : 1 - (U i i).re ≤ Fintype.card n - (trace U).re := by
    rw [trace, Complex.re_sum, ← Finset.card_univ, Finset.card_eq_sum_ones, Nat.cast_sum,
      Nat.cast_one, ← Finset.sum_sub_distrib]
    exact Finset.single_le_sum (f := fun l ↦ (1 : ℝ) - (U l l).re)
      (fun l _ ↦ sub_nonneg.2 (hle l)) (Finset.mem_univ i)
  have hsq (l : n) : ‖U i l‖ ^ 2 ≤ 1 :=
    (Finset.single_le_sum (f := fun l ↦ ‖U i l‖ ^ 2) (fun _ _ ↦ by positivity)
      (Finset.mem_univ l)).trans_eq hrow
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hii zero_le_two)
  by_cases hij : i = j
  · subst hij
    rw [one_apply_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_one,
      map_one, mul_one, Complex.normSq_eq_norm_sq]
    linarith [hsq i]
  · rw [one_apply_ne hij, sub_zero]
    have h₂ : ‖U i j‖ ^ 2 + ‖U i i‖ ^ 2 ≤ 1 :=
      calc ‖U i j‖ ^ 2 + ‖U i i‖ ^ 2 = ∑ l ∈ {j, i}, ‖U i l‖ ^ 2 :=
            (Finset.sum_pair (f := fun l ↦ ‖U i l‖ ^ 2) (Ne.symm hij)).symm
        _ ≤ ∑ l, ‖U i l‖ ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ ↦ by positivity
        _ = 1 := hrow
    have h₃ : (U i i).re ^ 2 ≤ ‖U i i‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      nlinarith [sq_nonneg (U i i).im]
    have hre : -1 ≤ (U i i).re := by
      have := (Complex.abs_re_le_norm (U i i)).trans (entry_norm_bound_of_unitary hU i i)
      exact (abs_le.1 this).1
    nlinarith [hle i]

end Matrix

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The plaquette weight is nonnegative: `Re tr V ≤ 1`. -/
theorem wilsonTerm_nonneg {G : GaugeGroup N} (g : G.carrier) : 0 ≤ wilsonTerm g :=
  sub_nonneg.2 (GaugeGroup.re_ntr_le_one g)

/-- **The entries of `V - 1` are controlled by the plaquette weight**: `|V_ij - δ_ij|² ≤ 2N s(V)`
(`Matrix.norm_sub_one_apply_sq_le`). -/
theorem norm_sub_one_apply_sq_le_wilsonTerm {G : GaugeGroup N} (g : G.carrier) (i j : Fin N) :
    ‖((g : GLN) : Mat) i j - (1 : Mat) i j‖ ^ 2 ≤ 2 * N * wilsonTerm g := by
  refine (Matrix.norm_sub_one_apply_sq_le (G.unitary g g.2) i j).trans_eq ?_
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos i).ne'
  have hre (z : ℂ) : ((N : ℂ)⁻¹ * z).re = (N : ℝ)⁻¹ * z.re := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  rw [wilsonTerm, ntr, hre, Fintype.card_fin]
  field_simp

end WilsonLoop

namespace GaugeGroup

open WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The inverse of an element of `G` is its adjoint. -/
theorem coe_inv_eq_conjTranspose (g : G.carrier) :
    (((g⁻¹ : G.carrier) : GLN) : Mat) = Matrix.conjTranspose ((g : GLN) : Mat) := by
  have h : ((g : GLN) : Mat) * Matrix.conjTranspose ((g : GLN) : Mat) = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.mul_star_self_of_mem (G.unitary g g.2)
  rw [Subgroup.coe_inv]
  exact (Units.eq_inv_of_mul_eq_one_left h).symm

/-- **The plaquette weight is invariant under inversion**: `s(V⁻¹) = s(V)`. -/
@[simp]
theorem wilsonTerm_inv (g : G.carrier) : wilsonTerm g⁻¹ = wilsonTerm g := by
  simp only [wilsonTerm, ntr, coe_inv_eq_conjTranspose, Matrix.trace_conjTranspose]
  simp [Complex.mul_re]

/-- The entries of `V` tend to those of `1` as the plaquette weight tends to `0`. -/
private theorem tendsto_coe_comap_wilsonTerm :
    Tendsto (fun g : G.carrier ↦ ((g : GLN) : Mat)) (comap wilsonTerm (𝓝 0)) (𝓝 1) := by
  refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hs : Tendsto (fun g : G.carrier ↦ √(2 * N * wilsonTerm g)) (comap wilsonTerm (𝓝 0))
      (𝓝 0) := by
    simpa using ((tendsto_comap : Tendsto (wilsonTerm (G := G)) (comap wilsonTerm (𝓝 0))
      (𝓝 0)).const_mul (2 * N : ℝ)).sqrt
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun g ↦ ?_) hs
  exact Real.le_sqrt_of_sq_le (norm_sub_one_apply_sq_le_wilsonTerm g i j)

/-- **The plaquette weight tends to `0` only at `1`**: along `s → 0`, `V → 1` in `G`. -/
theorem tendsto_comap_wilsonTerm :
    Tendsto (fun g : G.carrier ↦ g) (comap wilsonTerm (𝓝 0)) (𝓝 1) := by
  rw [tendsto_subtype_rng, Units.isEmbedding_embedProduct.isInducing.tendsto_nhds_iff]
  refine Tendsto.prodMk_nhds tendsto_coe_comap_wilsonTerm ?_
  refine MulOpposite.continuous_op.continuousAt.tendsto.comp ?_
  have h : Tendsto (fun g : G.carrier ↦ g⁻¹) (comap wilsonTerm (𝓝 0))
      (comap wilsonTerm (𝓝 0)) := by
    rw [tendsto_comap_iff]
    simpa [Function.comp_def] using tendsto_comap
  exact tendsto_coe_comap_wilsonTerm.comp h

/-- **The sets `{s < δ₀}` shrink into every neighbourhood of `1`.** -/
theorem exists_wilsonTerm_lt_subset {U : Set G.carrier} (hU : U ∈ 𝓝 1) :
    ∃ δ₀ > 0, {g | wilsonTerm g < δ₀} ⊆ U := by
  obtain ⟨t, ht, htU⟩ := mem_comap.1 (tendsto_comap_wilsonTerm hU)
  obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.1 ht
  refine ⟨ε, hε, fun g hg ↦ htU (hεt ?_)⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (wilsonTerm_nonneg g)]
  exact hg

namespace UniversalCover

variable (c : G.UniversalCover)

/-- The sheet `V_δ` lies over `{s < δ}`. -/
theorem sheet_subset (δ : ℝ) : c.sheet δ ⊆ c.proj ⁻¹' {g | wilsonTerm g < δ} :=
  connectedComponentIn_subset _ _

/-- **`π` is injective on the sheet `V_δ` for small `δ`** ([FV] §4, fv:226: "for small `δ` the
set `{s < δ}` is evenly covered"): `{s < δ}` lies in an evenly covered neighbourhood of `1`, and
the connected set `V_δ` in one sheet of its trivialisation. -/
theorem exists_injOn_sheet : ∃ δ₀ > 0, ∀ δ ≤ δ₀, Set.InjOn c.proj (c.sheet δ) := by
  have hc := c.isCoveringMap_proj 1
  have : Nonempty (c.proj ⁻¹' {1}) := ⟨⟨1, map_one c.proj⟩⟩
  have := hc.discreteTopology_fiber
  set t := hc.toTrivialization
  obtain ⟨δ₀, hδ₀, hsub⟩ := exists_wilsonTerm_lt_subset
    (t.open_baseSet.mem_nhds hc.mem_toTrivialization_baseSet)
  refine ⟨δ₀, hδ₀, fun δ hδ ↦ ?_⟩
  have hsrc : c.sheet δ ⊆ t.source := fun h hh ↦ by
    rw [t.mem_source]
    exact hsub ((c.sheet_subset δ hh).trans_le hδ)
  have hconst {h h'} (hh : h ∈ c.sheet δ) (hh' : h' ∈ c.sheet δ) : (t h).2 = (t h').2 :=
    isPreconnected_connectedComponentIn.constant
      (continuous_snd.comp_continuousOn (t.continuousOn_toFun.mono hsrc)) hh hh'
  intro h hh h' hh' heq
  exact t.injOn (hsrc hh) (hsrc hh') (Prod.ext
    ((t.coe_fst (hsrc hh)).trans (heq.trans (t.coe_fst (hsrc hh')).symm)) (hconst hh hh'))

/-- **The translates `γ V_δ` are disjoint for small `δ`**: an element lies in at most one of
them. -/
theorem exists_eq_of_mem_sheet :
    ∃ δ₀ > 0, ∀ δ ≤ δ₀, ∀ (a b : c.Γ) (g : c.cover.carrier),
      (c.ι a)⁻¹ * g ∈ c.sheet δ → (c.ι b)⁻¹ * g ∈ c.sheet δ → a = b := by
  obtain ⟨δ₀, hδ₀, h⟩ := c.exists_injOn_sheet
  refine ⟨δ₀, hδ₀, fun δ hδ a b g ha hb ↦ ?_⟩
  have := h δ hδ ha hb (by simp)
  rwa [mul_left_inj, inv_inj, ι_inj] at this

/-- **Two flux cocycles of a field for one lift agree away from the marks** ([FV] §4,
`lem:correction`, fv:244–260, the first step: "away from the marks `w = z`"): for small `δ`, on
every plaquette `p_{μν}(x)`, `μ < ν`, whose base point is farther than `D` from all marks. -/
theorem exists_isFluxCocycle_eq :
    ∃ δ₀ > 0, ∀ δ ≤ δ₀, ∀ (D : ℕ) {d : ℕ} {n : Fin d → ℕ} (U : TorusField G n)
      (Ũ : TorusField c.cover n) (w w' : TorusCochain c.Γ n), c.IsFluxCocycle δ D U Ũ w →
      c.IsFluxCocycle δ D U Ũ w' → ∀ μ ν x, μ < ν → ¬ U.IsNearMark δ D x →
        w {μ, ν} x = w' {μ, ν} x := by
  obtain ⟨δ₀, hδ₀, h⟩ := c.exists_eq_of_mem_sheet
  exact ⟨δ₀, hδ₀, fun δ hδ D d n U Ũ w w' hw hw' μ ν x hμν hx ↦
    h δ hδ _ _ _ (hw.2 μ ν x hμν hx) (hw'.2 μ ν x hμν hx)⟩

end UniversalCover

end GaugeGroup

end CoreLean
