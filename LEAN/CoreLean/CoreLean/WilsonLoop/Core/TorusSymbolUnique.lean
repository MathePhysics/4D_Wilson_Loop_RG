module

public import CoreLean.WilsonLoop.Core.InfiniteVolumeIntegrand
public import CoreLean.WilsonLoop.Core.TorusSymbol
public import CoreLean.WilsonLoop.ForMathlib.Algebra.Group.Subgroup.ZMultiplesPi
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.ContDiff.Weak

/-!
# A symbol of a family on the tori is unique off its singular points

Supplement `S-sec:symbols`, "Symbols": a quantity given on each torus by a family `g_K(q', q)`
is read as one function `𝓜(p', p)` of the momenta ("whose symbols do not depend on `K`"), to which
`S-lem:infinite-volume` applies. That reading needs the symbol to be determined by the family:
the pairs of momenta `(p_{q'}, p_q)` of the labels, `q ≠ 0` and `q' ∉ ℤq`, of the tori of large
side are dense modulo `2π`, so the periodicity and the continuity determine a symbol off its
singular points from the values of the family (`IsTorusSymbolOf.eqOn`). With at least two
directions the condition `q' ∉ ℤq` removes no neighbourhood: of `q'`, `q' + e_i`, `q' + e_j`
(`i ≠ j`) one is not a multiple of `q` (`Pi.exists_add_notMem_zmultiples`), and momenta
`2πw_K/K` at bounded distance in the labels tend to their limit
(`tendsto_toLp_two_pi_mul_div_of_tendsto`).

Consequently the hypotheses of `S-lem:infinite-volume` on a symbol are properties of the family:
two symbols of one family are infinite-volume integrands together
(`IsTorusSymbolOf.isInfiniteVolumeIntegrand_iff`), and a symbol computed by the rules of the
symbols can stand for any other.

## Main statements

* `IsTorusSymbolAlong.mapsTo_torusSymbolRegularSet`: a symbol satisfies off its singular points
  the closed conditions satisfied by its family.
* `IsTorusSymbolAlong.eqOn`, `IsTorusSymbolOf.eqOn`: two symbols of one family agree off the union
  of their singular sets;
  `IsTorusSymbolOf.eqOn_symbolZero`: for symbols independent of the external momentum, off
  `p' ≡ 0`.
* `IsTorusSymbolOf.dense_regularSet`, `IsTorusSymbolAlong.eq_of_continuous`: the regular set is
  dense, so two symbols of one family which are continuous everywhere are equal;
  `IsTorusSymbolAlong.eq_of_weaklyContDiff`: the same for weakly continuous symbols.
* `IsTorusSymbolOf.isInfiniteVolumeIntegrand_iff`: two symbols of one family are infinite-volume
  integrands together.

## References

* Supplement `S-sec:symbols` ("Symbols"), `S-lem:infinite-volume`.
-/

@[expose] public section

open Filter Function Topology
open scoped Real

namespace CoreLean.WilsonLoop

variable {ι : Type*} [Fintype ι]

/-! ### The closed conditions satisfied by the families -/

/-- The regular set `{(p', p) | p ≢ 0, p' ≢ -kp for k ∈ S}` of the symbols is open. -/
theorem isOpen_torusSymbolRegularSet (S : Finset ℤ) :
    IsOpen (torusSymbolRegularSet S : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) := by
  simp only [torusSymbolRegularSet, Set.ofPred_and, Set.ofPred_forall]
  exact (isOpen_lt continuous_const (continuous_momentumDist.comp continuous_snd)).inter
    (isOpen_biInter_finset fun k _ ↦ isOpen_lt continuous_const
      (continuous_momentumDist.comp (continuous_fst.add (continuous_snd.const_smul k))))

namespace IsTorusSymbolAlong

variable {α E : Type*} [TopologicalSpace E] {l : Filter α} {K : α → ℕ} {S S' : Finset ℤ}
  {g : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → E}
  {M M' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}

/-- A symbol takes the same value at momenta that agree modulo `2π ℤ^ι`. -/
theorem apply_eq_of_sub_mem (h : IsTorusSymbolAlong l K S g M) {p' p r' r : EuclideanSpace ℝ ι}
    (hp' : p' - r' ∈ EuclideanSpace.cubicLattice ι π)
    (hp : p - r ∈ EuclideanSpace.cubicLattice ι π) : M p' p = M r' r := by
  calc M p' p = M (r' + (p' - r')) (r + (p - r)) := by rw [add_sub_cancel, add_sub_cancel]
    _ = M r' r := by rw [h.periodic_left _ hp', h.periodic_right _ hp]

/-- **A symbol satisfies the closed conditions satisfied by its family** (Supplement
`S-sec:symbols`, "Symbols": the symbol is read off the family): if the sides of the tori tend to
infinity and, eventually along the tori, the values `g_a(q', q)` of the family at the labels
`q ≠ 0`, `q' ∉ ℤq` lie in a closed set `C`, then so do the values of a symbol `M` of the family
off its singular points, if there are at least two directions.

The momenta `x_a = 2π v_a / K_a` and `x'_a = 2π w_a / K_a`, with `v_a` the nearest integer vector
to `K_a p / 2π` and `w_a` that to `K_a p' / 2π` shifted by `0`, `e_i` or `e_j` so that its label
is not a multiple of that of `v_a` (`Pi.exists_add_notMem_zmultiples`), tend to `p` and `p'`
(`tendsto_toLp_two_pi_mul_div_of_tendsto`); modulo `2π` they are the momenta of labels of the
torus of side `K_a`, at which the symbol is the family, and the symbol is continuous at
`(p', p)`. -/
theorem mapsTo_torusSymbolRegularSet [Nontrivial ι] [l.NeBot] (h : IsTorusSymbolAlong l K S g M)
    (hK : Tendsto K l atTop) {C : Set E} (hC : IsClosed C)
    (hg : ∀ᶠ a in l, ∀ q : ι → ZMod (K a), q ≠ 0 → ∀ q' ∉ AddSubgroup.zmultiples q,
      g a q' q ∈ C) :
    Set.MapsTo (uncurry M) (torusSymbolRegularSet S) C := by
  rintro ⟨p', p⟩ ⟨hp, hk⟩
  -- the labels of the momenta near `p` and `p'`
  set v : α → ι → ℤ := fun a i ↦ round (K a * p i / (2 * π))
  have hδ (a : α) : ∃ δ : ι → ℤ, (∀ i, |δ i| ≤ 1) ∧ (1 < K a →
      (fun i ↦ ((round (K a * p' i / (2 * π)) + δ i : ℤ) : ZMod (K a))) ∉
        AddSubgroup.zmultiples fun i ↦ (v a i : ZMod (K a))) := by
    by_cases hK : 1 < K a
    · have : Fact (1 < K a) := ⟨hK⟩
      obtain ⟨δ, hδ, hq⟩ := Pi.exists_add_notMem_zmultiples (fun i ↦ (v a i : ZMod (K a)))
        fun i ↦ (round (K a * p' i / (2 * π)) : ZMod (K a))
      exact ⟨δ, hδ, fun _ ↦ by simpa only [Int.cast_add, Pi.add_def] using hq⟩
    · exact ⟨0, by simp, fun h ↦ absurd h hK⟩
  choose δ hδ hq using hδ
  set w : α → ι → ℤ := fun a i ↦ round (K a * p' i / (2 * π)) + δ a i
  set x : α → EuclideanSpace ℝ ι := fun a ↦ WithLp.toLp 2 fun i ↦ 2 * π * v a i / K a
  set x' : α → EuclideanSpace ℝ ι := fun a ↦ WithLp.toLp 2 fun i ↦ 2 * π * w a i / K a
  have hx : Tendsto x l (𝓝 p) :=
    tendsto_toLp_two_pi_mul_div_of_tendsto hK (C := 1 / 2) fun a i ↦ by
      rw [abs_sub_comm]; exact abs_sub_round _
  have hx' : Tendsto x' l (𝓝 p') :=
    tendsto_toLp_two_pi_mul_div_of_tendsto hK (C := 1 / 2 + 1) fun a i ↦ by
      have h₁ := abs_sub_round (K a * p' i / (2 * π))
      have h₂ : |(δ a i : ℝ)| ≤ 1 := by exact_mod_cast hδ a i
      rw [abs_sub_comm] at h₁
      calc |((round (K a * p' i / (2 * π)) + δ a i : ℤ) : ℝ) - K a * p' i / (2 * π)|
          = |((round (K a * p' i / (2 * π)) : ℝ) - K a * p' i / (2 * π)) + δ a i| := by
            push_cast; ring_nf
        _ ≤ 1 / 2 + 1 := (abs_add_le _ _).trans (add_le_add h₁ h₂)
  have hcont : Tendsto (fun a ↦ uncurry M (x' a, x a)) l (𝓝 (uncurry M (p', p))) :=
    ((h.continuousOn.continuousAt ((isOpen_torusSymbolRegularSet S).mem_nhds
      ⟨hp, hk⟩)).tendsto).comp (hx'.prodMk_nhds hx)
  -- at the momenta of the labels the symbol is the family
  have hpos : ∀ᶠ a in l, 0 < momentumDist (x a) :=
    ((continuous_momentumDist.tendsto p).comp hx).eventually (lt_mem_nhds hp)
  refine hC.mem_of_tendsto hcont ?_
  filter_upwards [h.eventually_apply_torusMomentum, hg, hpos, hK.eventually_gt_atTop 1]
    with a hM hga ha hK1
  have : NeZero (K a) := ⟨by omega⟩
  set q : ι → ZMod (K a) := fun i ↦ (v a i : ZMod (K a))
  set q' : ι → ZMod (K a) := fun i ↦ (w a i : ZMod (K a))
  have hlat : x a - torusMomentum q ∈ EuclideanSpace.cubicLattice ι π :=
    toLp_sub_torusMomentum_mem_cubicLattice fun _ ↦ rfl
  have hlat' : x' a - torusMomentum q' ∈ EuclideanSpace.cubicLattice ι π :=
    toLp_sub_torusMomentum_mem_cubicLattice fun _ ↦ rfl
  have hq0 : q ≠ 0 := by
    rw [← momentumDist_torusMomentum_pos_iff, ← momentumDist_add_of_mem hlat, sub_add_cancel]
    exact ha
  simp only [uncurry_apply_pair]
  rw [h.apply_eq_of_sub_mem hlat' hlat, hM q q' ⟨hq0, hq a hK1⟩]
  exact hga q hq0 q' (hq a hK1)

/-- **A symbol of a family is unique off its singular points** (Supplement `S-sec:symbols`,
"Symbols": the symbol "does not depend on `K`" and is read off the family): if the sides of the
tori tend to infinity, two symbols `M`, `M'` of one family, with singular points `p' ≡ -kp` for
`k ∈ S` and `k ∈ S'`, agree where `p ≢ 0` and `p' ≢ -kp` for `k ∈ S ∪ S'`, if there are at least
two directions: the pair `(M, M')` is a symbol of the pair `(g, g)`, whose values lie on the
diagonal, a closed set (`mapsTo_torusSymbolRegularSet`). -/
theorem eqOn [Nontrivial ι] [l.NeBot] [T2Space E] (h : IsTorusSymbolAlong l K S g M)
    (h' : IsTorusSymbolAlong l K S' g M') (hK : Tendsto K l atTop) :
    Set.EqOn (uncurry M) (uncurry M') (torusSymbolRegularSet (S ∪ S')) := fun _ hx ↦
  ((h.mono Finset.subset_union_left).map₂ (h'.mono Finset.subset_union_right)
    (φ := Prod.mk) continuous_id).mapsTo_torusSymbolRegularSet hK isClosed_diagonal
    (Eventually.of_forall fun _ _ _ _ _ ↦ rfl) hx

end IsTorusSymbolAlong

/-! ### Uniqueness of the symbols -/

namespace IsTorusSymbolOf

variable {E : Type*} [TopologicalSpace E] {S S' : Finset ℤ}
  {g : ∀ K : ℕ+, (ι → ZMod K) → (ι → ZMod K) → E}
  {M M' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}

/-- **A symbol of a family is unique off its singular points** (Supplement `S-sec:symbols`,
"Symbols"): two symbols `M`, `M'` of one family on the tori, with singular points `p' ≡ -kp` for
`k ∈ S` and `k ∈ S'`, agree where `p ≢ 0` and `p' ≢ -kp` for `k ∈ S ∪ S'`, if there are at least
two directions (`IsTorusSymbolAlong.eqOn`). -/
theorem eqOn [Nontrivial ι] [T2Space E] (h : IsTorusSymbolOf S g M) (h' : IsTorusSymbolOf S' g M') :
    Set.EqOn (uncurry M) (uncurry M') (torusSymbolRegularSet (S ∪ S')) :=
  IsTorusSymbolAlong.eqOn h h' tendsto_PNat_val_atTop_atTop

/-- **A symbol at `0` is unique off `p' ≡ 0`**: two symbols of one family that do not depend on
the external momentum, with the singular points `p' ≡ 0` (`S = {0}`, the propagators and the
symbols at `b = 0` of the vertex families), agree where `p' ≢ 0` (`IsTorusSymbolOf.eqOn`, at any
`p ≢ 0`). -/
theorem eqOn_symbolZero [Nontrivial ι] [T2Space E] {f f' : EuclideanSpace ℝ ι → E}
    (h : IsTorusSymbolOf {0} g fun p' _ ↦ f p') (h' : IsTorusSymbolOf {0} g fun p' _ ↦ f' p') :
    Set.EqOn f f' {p' | 0 < momentumDist p'} := by
  intro p' hp'
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  -- the external momentum `p = (π, …, π)` is `≢ 0`
  have hp : 0 < momentumDist (WithLp.toLp 2 fun _ : ι ↦ π) :=
    momentumDist_toLp_pos_iff.2 fun h ↦ Real.Angle.pi_ne_zero (congrFun h i)
  exact h.eqOn h' (x := (p', WithLp.toLp 2 fun _ ↦ π))
    ⟨hp, by simpa using hp'⟩

/-- **The regular set of the symbols is dense**: for almost every `p` (`p ≢ 0`) and then almost
every `p'` (`p' ≢ -kp` for `k ∈ S`) the pair `(p', p)` is regular (`ae_momentumDist_add_pos`,
`ae_momentumDist_add_zsmul_pos`), and a set of full measure is dense. -/
theorem dense_regularSet [Nonempty ι] (S : Finset ℤ) :
    Dense (torusSymbolRegularSet S : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) := by
  refine MeasureTheory.Measure.dense_of_ae (μ := MeasureTheory.volume) ?_
  rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.ae_prod_iff_ae_ae
    (isOpen_torusSymbolRegularSet S).measurableSet, MeasureTheory.Measure.ae_ae_comm
    (p := fun p' p ↦ 0 < momentumDist p ∧ ∀ k ∈ S, 0 < momentumDist (p' + k • p))
    (isOpen_torusSymbolRegularSet S).measurableSet]
  filter_upwards [ae_momentumDist_add_pos (0 : EuclideanSpace ℝ ι)] with p hp
  filter_upwards [ae_momentumDist_add_zsmul_pos S p] with p' hp'
  exact ⟨by simpa using hp, hp'⟩

end IsTorusSymbolOf

namespace IsTorusSymbolAlong

variable {E : Type*} [TopologicalSpace E] {S S' : Finset ℤ}
  {g : ∀ K : ℕ+, (ι → ZMod K) → (ι → ZMod K) → E}
  {M M' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}

/-- **A symbol of a family which is continuous everywhere is unique**: two symbols of one family,
continuous at every pair of momenta, agree off their singular points (`IsTorusSymbolOf.eqOn`), a
dense set (`IsTorusSymbolOf.dense_regularSet`), hence everywhere.  This is the case of the
trigonometric polynomials, the symbols of the local operators and of their vertices. -/
theorem eq_of_continuous [Nontrivial ι] [T2Space E] (h : IsTorusSymbolOf S g M)
    (h' : IsTorusSymbolOf S' g M') (hM : Continuous (uncurry M)) (hM' : Continuous (uncurry M')) :
    M = M' :=
  funext fun p' ↦ funext fun p ↦ congrFun (Continuous.ext_on
    (IsTorusSymbolOf.dense_regularSet (ι := ι) (S ∪ S')) hM hM' (h.eqOn h')) (p', p)

/-- **A symbol of a family which is weakly continuous everywhere is unique**, with values in a
complex vector space with its module topology: the linear forms of two such symbols are continuous
symbols of the linear forms of the family (`IsTorusSymbolAlong.map`), hence equal
(`IsTorusSymbolAlong.eq_of_continuous`), and the linear forms separate the points.  This is the
form in which the symbols of the vertices, operators on a cell, are smooth
(`VertexSymbols.IsContDiff`). -/
theorem eq_of_weaklyContDiff [Nontrivial ι] {F : Type*} [AddCommGroup F] [Module ℂ F]
    [TopologicalSpace F] [IsModuleTopology ℂ F] {g : ∀ K : ℕ+, (ι → ZMod K) → (ι → ZMod K) → F}
    {M M' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → F} (h : IsTorusSymbolOf S g M)
    (h' : IsTorusSymbolOf S' g M') (hM : WeaklyContDiff ℂ 0 (uncurry M))
    (hM' : WeaklyContDiff ℂ 0 (uncurry M')) : M = M' := by
  funext p' p
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ ↦ ?_
  have hφ : Continuous φ := IsModuleTopology.continuous_of_linearMap φ
  have hφM := (h.map hφ).eq_of_continuous (h'.map hφ) (hM φ).continuous (hM' φ).continuous
  rw [map_sub, congrFun (congrFun hφM p') p, sub_self]

end IsTorusSymbolAlong

/-! ### The hypotheses of `S-lem:infinite-volume` are properties of the family -/

variable {E : Type*} [NormedAddCommGroup E] {K : Finset ℤ} {s : ℝ}
  {M N : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}

/-- **Two symbols of one family are infinite-volume integrands together** (Supplement
`S-sec:symbols`, "Symbols", and `S-lem:infinite-volume`): with singular sets in `K` and at least
two directions, they agree off the singular points of `K` (`IsTorusSymbolOf.eqOn`), which is all
that `IsInfiniteVolumeIntegrand K s` sees (`IsInfiniteVolumeIntegrand.congr`). So the bounds of
`S-lem:infinite-volume` may be proved on any symbol of the family, such as the one computed by the
rules of the symbols. -/
theorem IsTorusSymbolOf.isInfiniteVolumeIntegrand_iff [Nontrivial ι] {S S' : Finset ℤ}
    {g : ∀ K : ℕ+, (ι → ZMod K) → (ι → ZMod K) → E} (h : IsTorusSymbolOf S g M)
    (h' : IsTorusSymbolOf S' g N) (hS : S ⊆ K) (hS' : S' ⊆ K) :
    IsInfiniteVolumeIntegrand K s M ↔ IsInfiniteVolumeIntegrand K s N := by
  have hMN : Set.EqOn (uncurry M) (uncurry N)
      {x | 0 < momentumDist x.2 ∧ ∀ k ∈ K, 0 < momentumDist (x.1 + k • x.2)} :=
    fun x hx ↦ h.eqOn h' ⟨hx.1, fun k hk ↦ hx.2 k (Finset.union_subset hS hS' hk)⟩
  exact ⟨fun hM ↦ hM.congr hMN, fun hN ↦ hN.congr hMN.symm⟩

end CoreLean.WilsonLoop
