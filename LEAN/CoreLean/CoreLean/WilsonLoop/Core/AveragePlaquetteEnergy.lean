module

public import CoreLean.WilsonLoop.Core.AveragePlaquettes
public import CoreLean.WilsonLoop.Core.ScalesPlaquetteFactor
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SquareSums

/-!
# The energy of the plaquettes of the averages

The square sum `Σ_{p'} |M(X)(∂p') - 1|²` of the plaquettes of the average of a regular field over
a set of plaquettes of the coarse lattice is at most the square sum of the plaquettes of `X` over
the plaquettes of the fine lattice in their boxes, up to an error of the order of the quadratic
term of `eq:averaged-plaquette`: in `ℓ²`, with `d(X)(z) = |X(∂p_{μν}(z)) - 1|`,
`‖d(M(X))‖_{ℓ²(Y)} ≤ ‖d(X)‖_{ℓ²(Z)} + |Y|^{1/2} C₀ L⁴ α²`.
This is the step of the proof of `lem:coarse-plaquette-action` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`): the middle bound of `eq:averaged-plaquette`
(`plaqDev_blockAverage_le_mean`), the Cauchy–Schwarz inequality for the mean over the `L⁶` fine
plaquettes of the translates `p'_x`, `x ∈ B(Ly)`, and the count of the translates which contain a
given fine plaquette: for each of the `L²` positions of a fine plaquette in a translate, the
translates of distinct coarse plaquettes at distinct points of the blocks are distinct, since the
blocks `B(Ly)` partition the fine lattice.

## Main definitions

* `CoreLean.WilsonLoop.Scales.plaqSitesIn`: the plaquettes of `T^{(l)}` of an orientation whose
  corners are centres in a set of fine sites.

## Main statements

* `CoreLean.WilsonLoop.eq_of_ofs_scaleSite_eq`, `CoreLean.WilsonLoop.ofs_scaleSite_offP_injective`:
  the blocks `B(Ly)` of the points `y` of the coarse lattice are disjoint.
* `CoreLean.WilsonLoop.plaqIn_boxR_ofs_offP`: the plaquettes of the translates of a coarse
  plaquette lie in its box `Δ(p')`.
* `CoreLean.WilsonLoop.sqrt_sum_sq_plaqDev_blockAverage_le`: the step for one average.
* `CoreLean.WilsonLoop.sum_filter_plaqCorners_le_sum_plaquettesIn`: the plaquettes of one
  orientation among the positive plaquettes.
* `CoreLean.WilsonLoop.Scales.plaqSitesIn_mono`: `plaqSitesIn` is monotone in the set.
* `CoreLean.WilsonLoop.Scales.card_plaqSitesIn_unionSites_le`: a union of `m` cells of `T^{(j)}`
  holds at most `m L^{4(j-l)}` plaquettes of `T^{(l)}` of an orientation;
  `CoreLean.WilsonLoop.Scales.sqrt_card_plaqSitesIn_unionSites_le`: for `m ≤ 4`, the square root
  of the count is at most `2 L^{2(j-l)}`.
* `CoreLean.WilsonLoop.Scales.sqrt_sum_sq_plaqDev_fieldAverage_succ_le`: the step from the order
  `l` to the order `l + 1`, over the plaquettes of an orientation whose corners are centres in a
  union of cells.
* `CoreLean.WilsonLoop.Scales.sqrt_sum_sq_plaqDev_fieldAverage_le_add`: the induction over the
  orders, from the fine plaquettes to the plaquettes of `M^l(V)`, `l ≤ j`.

## Implementation notes

* The middle bound of `eq:averaged-plaquette` is upstream's
  (`CoreLean.BlockPaths.regular_averages_i_G`, through `plaqDev_blockAverage_le_mean`); the
  general square-sum bounds are in `CoreLean.WilsonLoop.ForMathlib.Analysis.SquareSums`.
* Upstream proves the same Cauchy–Schwarz count for the circulations of the line averages over
  the whole torus (`CoreLean.RetainedUnitForm.energy_tstep`) inside its proof; here the bound
  is over the plaquettes whose corners are centres in a union of cells, with the error of the
  nonlinear average.

## References

* Core, `lem:coarse-plaquette-action` and its proof, `prop:regular-averages`(i),
  `eq:averaged-plaquette`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-! ### The blocks of the coarse lattice -/

section Blocks

open LatticePaths BlockPaths RegularAverages

variable {n : ℕ} [NeZero n]

/-- **The blocks `B(Ly)` of the points of the coarse lattice are disjoint**: for `L = 2h + 1`,
`Ly + d = Ly' + d'` with `d, d' ∈ [-h, h]⁴` forces `y = y'` and `d = d'`.  (Upstream's
`CoreLean.RetainedGaugeFixing.ofs_up_inj` is the same statement for its tower of lattices.) -/
theorem eq_of_ofs_scaleSite_eq {h : ℕ} [NeZero ((2 * h + 1) * n)] {y y' : Site n}
    {d d' : Fin 4 → ℤ} (hd : AxialReference.InM h d) (hd' : AxialReference.InM h d')
    (e : ofs (scaleSite (2 * h + 1) y) d = ofs (scaleSite (2 * h + 1) y') d') :
    y = y' ∧ d = d' := by
  have key : ∀ (z : Site n) (v : Fin 4 → ℤ), AxialReference.InM h v → ∀ σ,
      blockIdx (2 * h + 1) n (ofs (scaleSite (2 * h + 1) z) v σ) = z σ := fun z v hv σ ↦
    blockIdx_blockCtr_add_intCast rfl ⟨h, rfl⟩ (z σ) (by have := hv σ; omega)
  have hy : y = y' := funext fun σ ↦ by rw [← key y d hd σ, e, key y' d' hd' σ]
  subst hy
  refine ⟨rfl, funext fun σ ↦ ?_⟩
  have eσ : ((d σ : ℤ) : ZMod ((2 * h + 1) * n)) = ((d' σ : ℤ) : ZMod ((2 * h + 1) * n)) :=
    add_left_cancel (congrFun e σ)
  obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 eσ
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  have hn' : (2 * h + 1 : ℤ) ≤ ((2 * h + 1) * n : ℕ) := by
    push_cast
    nlinarith [(Nat.one_le_cast (α := ℤ)).2 hn]
  have h1 := hd σ
  have h2 := hd' σ
  have hc0 : c = 0 := by
    rcases lt_trichotomy c 0 with hc0 | hc0 | hc0
    · nlinarith
    · exact hc0
    · nlinarith
  rw [hc0, mul_zero, sub_eq_zero] at hc
  exact hc.symm

/-- The points `Ly + x` of the blocks, `y` a point of the coarse lattice and `x ∈ [-h, h]⁴`, are
distinct. -/
theorem ofs_scaleSite_offP_injective (h : ℕ) [NeZero ((2 * h + 1) * n)] :
    Function.Injective fun q : Site n × Pts h ↦ ofs (scaleSite (2 * h + 1) q.1) (offP h q.2) :=
  fun q q' e ↦ by
    obtain ⟨hy, hx⟩ := eq_of_ofs_scaleSite_eq (offP_inM h q.2) (offP_inM h q'.2) e
    exact Prod.ext hy (offP_inj h hx)

/-- The `L²` fine plaquettes `p_{μν}(x + a e_μ + b e_ν)`, `0 ≤ a, b < L`, of the translate `p'_x`
of a coarse plaquette `p' = p_{μν}(y)`, `x ∈ B(y₀)`, `y₀ = Ly`, lie in the box `Δ(p')`. -/
theorem plaqIn_boxR_ofs_offP {h : ℕ} (y₀ : Site n) {μ ν : Fin 4} (hμν : μ ≠ ν) (x : Pts h)
    {a b : ℕ} (ha : a < 2 * h + 1) (hb : b < 2 * h + 1) :
    PlaqIn (boxR y₀ (loD h) (hiD h μ ν)) μ ν (ofs y₀ (offP h x) + a • unit n μ + b • unit n ν) := by
  rw [← ofs_sq y₀ (offP h x) μ ν a b]
  have hw : ∀ s t : ℤ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
      LatticePaths.InBox (loD h) (hiD h μ ν)
        (offP h x + Pi.single μ (a : ℤ) + Pi.single ν (b : ℤ) + Pi.single μ s + Pi.single ν t) :=
    fun s t h1 h2 h3 h4 ↦ sq_inD rfl hμν (offP_inM h x) ha hb h1 h2 h3 h4
  exact ⟨⟨_, hw 0 0 le_rfl zero_le_one le_rfl zero_le_one, by simp⟩,
    ⟨_, hw 1 0 zero_le_one le_rfl le_rfl zero_le_one, by simp [ofs1]⟩,
    ⟨_, hw 0 1 le_rfl zero_le_one zero_le_one le_rfl, by simp [ofs1]⟩,
    ⟨_, hw 1 1 zero_le_one le_rfl zero_le_one le_rfl, by rw [ofs1, ofs1]⟩⟩

end Blocks

/-! ### One average -/

section Step

open LatticePaths BlockPaths RegularAverages

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ}
  (hr : G.IsLogRadius r) {n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The energy of the plaquettes of one average** (Core, the step of the proof of
`lem:coarse-plaquette-action`): for an odd `L`, let `Y` be a set of points of the coarse lattice
and `Z` a set of fine sites such that, for `y ∈ Y`, the plaquettes of a gauge field `X` of the
fine lattice in the box `Δ(p')` of `p' = p_{μν}(y)` are at most `α` in the
Hilbert–Schmidt norm, with `α L² ≤ c_*` and `√N · 4L² α ≤ r_G`, and the fine plaquettes
`p_{μν}(z)` in `Δ(p')` have `z ∈ Z`.  Then, with `d(X)(z) = |X(∂p_{μν}(z)) - 1|`,
`‖d(M(X))‖_{ℓ²(Y)} ≤ ‖d(X)‖_{ℓ²(Z)} + |Y|^{1/2} C₀ L⁴ α²`, `C₀ = 2²⁷ N`: the middle bound
of `eq:averaged-plaquette` (`plaqDev_blockAverage_le_mean`), the Cauchy–Schwarz inequality for
the mean over the `L⁶` fine plaquettes of the translates of `p'`, and each fine plaquette lies in
the translates of at most `L²` pairs `(p', x)`
(`sum_sq_sum_le_of_injOn`, `ofs_scaleSite_offP_injective`). -/
theorem sqrt_sum_sq_plaqDev_blockAverage_le {L : ℕ} [NeZero (L * n)] (hL : Odd L)
    (hn : 2 * L + 2 ≤ L * n) (X : GField G (L * n)) {α : ℝ} (hα : 0 ≤ α)
    (hc : α * (L : ℝ) ^ 2 ≤ regAvgConst G) (hsmall : Real.sqrt N * (4 * (L : ℝ) ^ 2 * α) ≤ r)
    {μ ν : Fin 4} {Y : Finset (Site n)} {Z : Finset (Site (L * n))}
    (hP : ∀ y ∈ Y, ∀ μ' ν' z,
      PlaqIn (boxR (scaleSite L y) (loD (L / 2)) (hiD (L / 2) μ ν)) μ' ν' z →
        hs (((plaq X.toConfig μ' ν' z : GLN) : Mat) - 1) ≤ α)
    (hZ : ∀ y ∈ Y, ∀ z, PlaqIn (boxR (scaleSite L y) (loD (L / 2)) (hiD (L / 2) μ ν)) μ ν z →
      z ∈ Z) :
    √(∑ y ∈ Y, (plaqDev (blockAverage G hr L X) (y, μ, ν) : ℝ) ^ 2) ≤
      √(∑ z ∈ Z, (plaqDev X (z, μ, ν) : ℝ) ^ 2) +
        √(#Y : ℝ) * (2 ^ 27 * N * (L : ℝ) ^ 4 * α ^ 2) := by
  rcases eq_or_ne μ ν with rfl | hμν
  · simp only [coe_plaqDev, LatticePaths.plaq_self, Units.val_one, sub_self,
      CoreLean.SupportCont.hs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sum_const_zero, Real.sqrt_zero]
    positivity
  obtain ⟨h, rfl⟩ := hL
  have hh : (2 * h + 1) / 2 = h := by omega
  set F : Site ((2 * h + 1) * n) → ℝ := fun z ↦ (plaqDev X (z, μ, ν) : ℝ)
  set e : Site n → Pts h → ℕ × ℕ → Site ((2 * h + 1) * n) := fun y x c ↦
    ofs (scaleSite (2 * h + 1) y) (offP h x) + c.1 • unit _ μ + c.2 • unit _ ν
  have hmean : ∀ y ∈ Y, (plaqDev (blockAverage G hr (2 * h + 1) X) (y, μ, ν) : ℝ) ≤
      (((2 * h + 1 : ℕ) : ℝ) ^ 4)⁻¹ * ∑ x ∈ (univ : Finset (Pts h)),
        ∑ c ∈ range (2 * h + 1) ×ˢ range (2 * h + 1), F (e y x c) +
        2 ^ 27 * N * ((2 * h + 1 : ℕ) : ℝ) ^ 4 * α ^ 2 := fun y hy ↦ by
    have H := plaqDev_blockAverage_le_mean hr ⟨h, rfl⟩ hn X hα hc hsmall y μ ν (hP y hy)
    rw [hh] at H
    simpa only [F, e, sum_product] using H
  rw [hh] at hZ
  refine (Real.sqrt_sum_sq_le_of_le_add (by positivity) (fun _ _ ↦ NNReal.coe_nonneg _) hmean).trans
    (add_le_add_left (Real.sqrt_le_sqrt ?_) _)
  have hinj : ∀ c ∈ range (2 * h + 1) ×ˢ range (2 * h + 1),
      Set.InjOn (fun q : Site n × Pts h ↦ e q.1 q.2 c) ↑(Y ×ˢ (univ : Finset (Pts h))) :=
    fun c _ ↦ ((add_left_injective _).comp ((add_left_injective _).comp
      (ofs_scaleSite_offP_injective h))).injOn
  have hu : ∀ y ∈ Y, ∀ x ∈ (univ : Finset (Pts h)),
      ∀ c ∈ range (2 * h + 1) ×ˢ range (2 * h + 1), e y x c ∈ Z :=
    fun y hy x _ c hc ↦ hZ y hy _ (plaqIn_boxR_ofs_offP _ hμν x
      (mem_range.1 (mem_product.1 hc).1) (mem_range.1 (mem_product.1 hc).2))
  have H := Finset.sum_sq_sum_le_of_injOn e hinj hu F
  simp only [card_univ, Fintype.card_pi, Fintype.card_fin, prod_const, card_product, card_range]
    at H
  calc ∑ y ∈ Y, ((((2 * h + 1 : ℕ) : ℝ) ^ 4)⁻¹ * ∑ x ∈ (univ : Finset (Pts h)),
        ∑ c ∈ range (2 * h + 1) ×ˢ range (2 * h + 1), F (e y x c)) ^ 2
      = ((((2 * h + 1 : ℕ) : ℝ) ^ 4) ^ 2)⁻¹ * ∑ y ∈ Y,
          (∑ x ∈ (univ : Finset (Pts h)),
            ∑ c ∈ range (2 * h + 1) ×ˢ range (2 * h + 1), F (e y x c)) ^ 2 := by
        rw [mul_sum]
        exact sum_congr rfl fun y _ ↦ by rw [mul_pow, inv_pow]
    _ ≤ ((((2 * h + 1 : ℕ) : ℝ) ^ 4) ^ 2)⁻¹ *
          ((((2 * h + 1) ^ 4 * ((2 * h + 1) * (2 * h + 1)) * ((2 * h + 1) * (2 * h + 1)) : ℕ) :
            ℝ) * ∑ z ∈ Z, F z ^ 2) :=
        mul_le_mul_of_nonneg_left H (by positivity)
    _ = ∑ z ∈ Z, F z ^ 2 := by
        push_cast
        field_simp

end Step

/-! ### The plaquettes of an orientation -/

section Orientation

variable {N : ℕ} {G : GaugeGroup N} {n : ℕ} [NeZero n]

/-- **The plaquettes of one orientation among the positive plaquettes**: for `μ ≠ ν` and `f ≥ 0`,
the sum of `f(|V(∂p_{μν}(x)) - 1|)` over the plaquettes `p_{μν}(x)` with corners in `D` is at most
the sum over the positive plaquettes with corners in `D` (`plaquettesIn`): `p_{μν}(x)` is either
positive or the reversed `p_{νμ}(x)`, which has the same corners and the same deviation
(`plaqDev_swap`). -/
theorem sum_filter_plaqCorners_le_sum_plaquettesIn (V : GField G n) (D : Finset (Site n))
    {μ ν : Fin 4} (hμν : μ ≠ ν) (f : NNReal → ℝ) (hf : ∀ t, 0 ≤ f t) :
    ∑ x ∈ univ.filter (fun x ↦ plaqCorners x μ ν ⊆ D), f (plaqDev V (x, μ, ν)) ≤
      ∑ p ∈ plaquettesIn D, f (plaqDev V p) := by
  rcases hμν.lt_or_gt with h | h
  · refine sum_le_sum_of_injOn (fun x ↦ (x, μ, ν)) (fun x _ y _ e ↦ congrArg Prod.fst e)
      (fun p hp ↦ ?_) (fun _ _ ↦ le_rfl) fun _ _ _ ↦ hf _
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
    exact mem_plaquettesIn.2 ⟨h, (mem_filter.1 hx).2⟩
  · refine sum_le_sum_of_injOn (fun x ↦ (x, ν, μ)) (fun x _ y _ e ↦ congrArg Prod.fst e)
      (fun p hp ↦ ?_) (fun x _ ↦ by rw [plaqDev_swap]) fun _ _ _ ↦ hf _
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
    exact mem_plaquettesIn.2 ⟨h, plaqCorners_comm x ν μ ▸ (mem_filter.1 hx).2⟩

end Orientation

/-! ### The orders of the scales -/

section Scales

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ}
  (S : Scales) (hr : G.IsLogRadius r)

/-- **The plaquettes of an orientation with corners in a set**: the points `y` of `T^{(l)}` whose
plaquette `p_{μν}(y)` has its four corners, read as fine sites (their centres), in the set `W` of
fine sites. -/
def Scales.plaqSitesIn (l : ℕ) (hl : l ≤ S.k) (W : Finset (Site S.size)) (μ ν : Fin 4) :
    Finset (Site (S.cellNum l)) :=
  univ.filter fun y ↦ DomainSeq.plaqCornerSites l hl (y, μ, ν) ⊆ W

variable {S}

@[simp]
theorem Scales.mem_plaqSitesIn {l : ℕ} {hl : l ≤ S.k} {W : Finset (Site S.size)} {μ ν : Fin 4}
    {y : Site (S.cellNum l)} :
    y ∈ S.plaqSitesIn l hl W μ ν ↔ DomainSeq.plaqCornerSites l hl (y, μ, ν) ⊆ W := by
  simp [Scales.plaqSitesIn]

/-- The plaquettes with corners in a set are plaquettes with corners in every larger set. -/
theorem Scales.plaqSitesIn_mono {l : ℕ} {hl : l ≤ S.k} {W W' : Finset (Site S.size)}
    (h : W ⊆ W') (μ ν : Fin 4) : S.plaqSitesIn l hl W μ ν ⊆ S.plaqSitesIn l hl W' μ ν :=
  fun _ hy ↦ Scales.mem_plaqSitesIn.2 ((Scales.mem_plaqSitesIn.1 hy).trans h)

/-- The plaquettes of `T^{(0)}` of an orientation with corners in `W` are the fine plaquettes of
that orientation with corners in `W`, with the coordinates read on `T^{(0)}`. -/
theorem Scales.plaqSitesIn_zero (W : Finset (Site S.size)) (μ ν : Fin 4) :
    S.plaqSitesIn 0 (Nat.zero_le _) W μ ν =
      (univ.filter fun x ↦ plaqCorners x μ ν ⊆ W).map (Site.castEquiv S.cellNum_zero.symm) := by
  ext y
  obtain ⟨x, rfl⟩ := (Site.castEquiv S.cellNum_zero.symm).surjective y
  rw [mem_map_equiv, Equiv.symm_apply_apply, Site.castEquiv_apply, Scales.mem_plaqSitesIn,
    S.plaqCornerSites_zero_cast (Nat.zero_le _), mem_filter, and_iff_right (mem_univ _)]

omit [NeZero N] in
/-- **The order `0`**: a sum over the plaquettes of `M⁰(V)` of an orientation with corners in `W`
is the sum over the fine plaquettes of `V` of that orientation with corners in `W`. -/
theorem Scales.sum_plaqSitesIn_zero {β : Type*} [AddCommMonoid β] (W : Finset (Site S.size))
    (V : GField G S.size) (μ ν : Fin 4) (f : NNReal → β) :
    ∑ y ∈ S.plaqSitesIn 0 (Nat.zero_le _) W μ ν,
        f (plaqDev (fieldAverage S hr 0 (Nat.zero_le _) V) (y, μ, ν)) =
      ∑ x ∈ univ.filter (fun x ↦ plaqCorners x μ ν ⊆ W), f (plaqDev V (x, μ, ν)) := by
  rw [S.plaqSitesIn_zero, sum_map]
  refine sum_congr rfl fun x _ ↦ congrArg f ?_
  change plaqDev (V.cast S.cellNum_zero.symm) _ = _
  rw [Equiv.coe_toEmbedding, Site.castEquiv_apply, plaqDev_cast]
  congr 2
  funext σ
  rw [Site.val_cast_apply, ZMod.natCast_zmod_val]

/-- **A union of `m` cells of `T^{(j)}` holds at most `m L^{4(j - l)}` plaquettes of `T^{(l)}` of
an orientation**, `l ≤ j`: their first corners are points of `T^{(l)}` in the union
(`CubeGrid.card_pointsIn_unionSites`). -/
theorem Scales.card_plaqSitesIn_unionSites_le {j : ℕ} (hj : j ≤ S.k)
    (X : Finset (S.cells j hj).Idx) {l : ℕ} (hlj : l ≤ j) (μ ν : Fin 4) :
    #(S.plaqSitesIn l (by omega) ((S.cells j hj).unionSites X) μ ν) ≤
      #X * (S.L ^ (j - l)) ^ 4 := by
  have hdvd : (S.cells l (by omega)).side ∣ (S.cells j hj).side := pow_dvd_pow S.L hlj
  calc #(S.plaqSitesIn l (by omega) ((S.cells j hj).unionSites X) μ ν)
      ≤ #((S.cells l (by omega)).pointsIn ((S.cells j hj).unionSites X)) :=
        card_le_card fun y hy ↦ CubeGrid.mem_pointsIn.2 (Scales.mem_plaqSitesIn.1 hy (by
          simp [DomainSeq.plaqCornerSites]))
    _ = #X * (S.L ^ (j - l)) ^ 4 := by
        rw [CubeGrid.card_pointsIn_unionSites hdvd, Scales.cells_side, Scales.cells_side,
          Nat.pow_div hlj S.L_pos]

/-- **A union of at most four cells of `T^{(j)}`** (the cells of the corners of a plaquette)
holds at most `(2 L^{2(j - l)})²` plaquettes of `T^{(l)}` of an orientation, `l ≤ j`
(`Scales.card_plaqSitesIn_unionSites_le`). -/
theorem Scales.sqrt_card_plaqSitesIn_unionSites_le {j : ℕ} (hj : j ≤ S.k)
    {X : Finset (S.cells j hj).Idx} (hX : #X ≤ 4) {l : ℕ} (hlj : l ≤ j) (μ ν : Fin 4) :
    √(#(S.plaqSitesIn l (by omega) ((S.cells j hj).unionSites X) μ ν) : ℝ) ≤
      2 * ((S.L : ℝ) ^ 2) ^ (j - l) := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc (#(S.plaqSitesIn l (by omega) ((S.cells j hj).unionSites X) μ ν) : ℝ)
      ≤ (#X * (S.L ^ (j - l)) ^ 4 : ℕ) := by
        exact_mod_cast S.card_plaqSitesIn_unionSites_le hj X hlj μ ν
    _ ≤ (4 * (S.L ^ (j - l)) ^ 4 : ℕ) := by gcongr
    _ = (2 * ((S.L : ℝ) ^ 2) ^ (j - l)) ^ 2 := by push_cast; ring

/-- **The energy of the plaquettes from the order `l` to the order `l + 1`** (Core, the step of
the proof of `lem:coarse-plaquette-action`): let `W` be a union of cells of `T^{(j)}`,
`l + 1 ≤ j`, and let the plaquettes of `M^l(V)` whose corners are centres in `W` be at most
`β ≥ 0`, with `β L² ≤ c_*` and `√N · 4L² β ≤ r_G`.  Then, over the plaquettes of an orientation
`(μ, ν)` whose corners are centres in `W` (`Scales.plaqSitesIn`), with
`d_l(y) = |M^l(V)(∂p_{μν}(y)) - 1|`,
`‖d_{l+1}‖_{ℓ²} ≤ ‖d_l‖_{ℓ²} + |plaqSitesIn (l + 1)|^{1/2} C₀ L⁴ β²`, `C₀ = 2²⁷ N`. -/
theorem Scales.sqrt_sum_sq_plaqDev_fieldAverage_succ_le {W : Finset (Site S.size)} {j : ℕ}
    (hj : j ≤ S.k) (hW : (S.cells j hj).IsUnion W) {l : ℕ} (hlj : l + 1 ≤ j)
    {V : GField G S.size} {β : ℝ} (hβ : 0 ≤ β) (hc : β * (S.L : ℝ) ^ 2 ≤ regAvgConst G)
    (hsmall : Real.sqrt N * (4 * (S.L : ℝ) ^ 2 * β) ≤ r)
    (hP : ∀ p : Site (S.cellNum l) × Fin 4 × Fin 4,
      DomainSeq.plaqCornerSites l (by omega) p ⊆ W →
        (plaqDev (fieldAverage S hr l (by omega) V) p : ℝ) ≤ β)
    (μ ν : Fin 4) :
    √(∑ y ∈ S.plaqSitesIn (l + 1) (by omega) W μ ν,
        (plaqDev (fieldAverage S hr (l + 1) (by omega) V) (y, μ, ν) : ℝ) ^ 2) ≤
      √(∑ y ∈ S.plaqSitesIn l (by omega) W μ ν,
          (plaqDev (fieldAverage S hr l (by omega) V) (y, μ, ν) : ℝ) ^ 2) +
        √(#(S.plaqSitesIn (l + 1) (by omega) W μ ν) : ℝ) *
          (2 ^ 27 * N * (S.L : ℝ) ^ 4 * β ^ 2) := by
  rcases eq_or_ne μ ν with rfl | hμν
  · simp only [coe_plaqDev, LatticePaths.plaq_self, Units.val_one, sub_self,
      CoreLean.SupportCont.hs_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero,
      Real.sqrt_zero]
    positivity
  have h2 : S.L * S.cellNum (l + 1) = S.cellNum l := S.L_mul_cellNum_succ (by omega)
  rw [fieldAverage_succ]
  refine (sqrt_sum_sq_plaqDev_blockAverage_le hr S.odd_L (S.two_mul_L_add_two_le (by omega)) _
    hβ hc hsmall (Z := (S.plaqSitesIn l (by omega) W μ ν).map (Site.castEquiv h2.symm))
    (fun y hy ↦ S.hs_plaq_cast_le_of_plaqIn_boxR hj hW hlj hP hμν
      (Scales.mem_plaqSitesIn.1 hy))
    (fun y hy z hz ↦ by
      rw [mem_map_equiv, Site.castEquiv_symm, Site.castEquiv_apply, Scales.mem_plaqSitesIn,
        Site.cast_eq_natCast_val]
      exact S.plaqCornerSites_subset_of_plaqIn_boxR hj hW hlj hμν (Scales.mem_plaqSitesIn.1 hy)
        hz)).trans_eq ?_
  rw [sum_map]
  refine congrArg (√· + _) (sum_congr rfl fun y _ ↦ ?_)
  rw [Equiv.coe_toEmbedding, Site.castEquiv_apply, plaqDev_cast, ← Site.cast_eq_natCast_val h2,
    Site.cast_cast_symm]

/-- **The energy of the plaquettes of the averages up to the order `j`** (Core, the induction of
the proof of `lem:coarse-plaquette-action`): let `W` be a union of cells of `T^{(j)}` and let the
plaquettes of a fine field `V` with corners in `W` be at most `ε ≥ 0`, with `ε L^{2j} ≤ c₂`.  Then
the plaquettes of `M^i(V)` there are at most `2ε L^{2i}` (`prop:regular-averages`(ii)), and if
`c i` bounds the error `|plaqSitesIn (i + 1)|^{1/2} C₀ L⁴ (2ε L^{2i})²` of the step from `i` to
`i + 1` (`Scales.sqrt_sum_sq_plaqDev_fieldAverage_succ_le`), then for `l ≤ j`, over the plaquettes
of an orientation `(μ, ν)` whose corners are centres in `W`,
`‖d_l‖_{ℓ²} ≤ ‖d_0‖_{ℓ²} + Σ_{i < l} c i`, where `d_l(y) = |M^l(V)(∂p_{μν}(y)) - 1|` and `d_0` is
read on the fine plaquettes with corners in `W`. -/
theorem Scales.sqrt_sum_sq_plaqDev_fieldAverage_le_add {W : Finset (Site S.size)} {j : ℕ}
    (hj : j ≤ S.k) (hW : (S.cells j hj).IsUnion W) {V : GField G S.size} {ε : ℝ} (hε : 0 ≤ ε)
    (hεj : ε * ((S.L : ℝ) ^ 2) ^ j ≤ regAvgSmallConst G r S.L)
    (hV : ∀ x ν ρ, plaqCorners x ν ρ ⊆ W → (plaqDev V (x, ν, ρ) : ℝ) ≤ ε) (μ ν : Fin 4)
    {c : ℕ → ℝ}
    (hc : ∀ i (hi : i + 1 ≤ j), √(#(S.plaqSitesIn (i + 1) (by omega) W μ ν) : ℝ) *
      (2 ^ 27 * N * (S.L : ℝ) ^ 4 * (2 * (ε * ((S.L : ℝ) ^ 2) ^ i)) ^ 2) ≤ c i) :
    ∀ l (hl : l ≤ j),
      √(∑ y ∈ S.plaqSitesIn l (by omega) W μ ν,
          (plaqDev (fieldAverage S hr l (by omega) V) (y, μ, ν) : ℝ) ^ 2) ≤
        √(∑ x ∈ univ.filter (fun x ↦ plaqCorners x μ ν ⊆ W), (plaqDev V (x, μ, ν) : ℝ) ^ 2) +
          ∑ i ∈ range l, c i := by
  intro l hl
  induction l with
  | zero =>
    rw [S.sum_plaqSitesIn_zero hr W V μ ν fun t ↦ (t : ℝ) ^ 2, range_zero, sum_empty, add_zero]
  | succ l ih =>
    have ih := ih (by omega)
    have hL1 : (1 : ℝ) ≤ (S.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast S.L_pos)
    have hεl : ε * ((S.L : ℝ) ^ 2) ^ (l + 1) ≤ regAvgSmallConst G r S.L :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 hl) hε).trans hεj
    have hεl' : ε * ((S.L : ℝ) ^ 2) ^ l ≤ regAvgSmallConst G r S.L :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by omega : l ≤ j)) hε).trans hεj
    have hP : ∀ p : Site (S.cellNum l) × Fin 4 × Fin 4,
        DomainSeq.plaqCornerSites l (by omega) p ⊆ W →
          (plaqDev (fieldAverage S hr l (by omega) V) p : ℝ) ≤ 2 * (ε * ((S.L : ℝ) ^ 2) ^ l) :=
      plaqDev_fieldAverage_le_two_mul_of_le S hr hj hW (n := l) (by omega) (by positivity) hεl'
        (fun x ν ρ hx ↦ by
          rw [mul_right_comm, S.mul_spacing_zero_div_sq_mul_pow]
          exact hV x ν ρ hx) le_rfl
    have hstep := S.sqrt_sum_sq_plaqDev_fieldAverage_succ_le hr hj hW (l := l) hl
      (by positivity)
      (by
        calc 2 * (ε * ((S.L : ℝ) ^ 2) ^ l) * (S.L : ℝ) ^ 2 =
            2 * (ε * ((S.L : ℝ) ^ 2) ^ (l + 1)) := by ring
          _ ≤ 2 * regAvgSmallConst G r S.L := by gcongr
          _ ≤ regAvgConst G := two_mul_regAvgSmallConst_le G)
      (sqrt_mul_two_mul_le_of_le_regAvgSmallConst S.L_pos hεl') hP μ ν
    rw [sum_range_succ, ← add_assoc]
    exact hstep.trans (add_le_add ih (hc l hl))

end Scales

end WilsonLoop

end CoreLean
