module

public import CoreLean.WilsonLoop.Core.LinearSize
public import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.Round

/-!
# The linear size under the contraction of `l` layers — `lem:contracted-geometry`(iii)

For a union `Z` of cubes of the fine grid `g` (side `a`) and the coarser grid `coarse g h n'`
(side `La`, `L = 2h + 1`), `Z'_l` is the smallest union of coarse cubes which contains `Z^{∼l}`,
the image `(Z^{∼l}).image K` of the `l`-fold enlargement under the parent map `K`.  The Core's
`lem:contracted-geometry`(iii) (`Continuum Limit Drafts/BALABAN_CORE.tex`) bounds its linear size:
for `2l < L` and a connected `Z`,

* `L d'(Z'_l) ≤ (1 + 324 l / L) d(Z) + 162 l`, and
* `L d'(Z'_l; D'_l) ≤ (1 + 486 l / L) d(Z; D)` for every nonempty union `D ⊆ Z` of cubes.

Upstream's `CoreLean.Contracted.Grid.contracted_iii` is the second inequality for `l = 1`.  This
file proves both for every `l`, on upstream's grids of the torus.

## Main statements

* `CoreLean.WilsonLoop.Cubes.near_iff_exists_int`: cubes within distance `r` differ by an integer
  vector of entries at most `r`.
* `CoreLean.Contracted.Grid.touch_iff_near_one`,
  `CoreLean.Contracted.Grid.enlargeIter_eq_tilde_iterate`,
  `CoreLean.Contracted.Grid.image_K_enlargeIter_succ`: upstream's `Touch` is `Cubes.Near 1`,
  `Z^{∼l}` is upstream's `l`-fold `tilde`, and `Z'_{l+1}` is upstream's `prime` of `Z^{∼l}`, so
  that `Z'_1 = Z'`.
* `CoreLean.Contracted.Grid.dist_centre_le_of_near`,
  `CoreLean.Contracted.Grid.near_of_dist_centre_lt`, `CoreLean.Contracted.Grid.touch_K_of_near`:
  distances of cubes, and fine cubes within distance `L` have touching coarse cubes.
* The three properties of the Core's proof:
  `CoreLean.Contracted.Grid.far_of_forall_not_touch_K` (a coarse cube which touches no cube of
  `D'_l` is far from `D`), `CoreLean.Contracted.Grid.isPreconnected_union_cubes_image_K` (`D'_l`
  is joined to `D` inside `D'_l`), and `CoreLean.Contracted.Grid.exists_seg_near`,
  `CoreLean.Contracted.Grid.IsLayerPath`,
  `CoreLean.Contracted.Grid.exists_isLayerPath_of_mem_image_K` (the paths of length `≤ 2la` from
  a cube of `Z` to each cube of `Z'_l`).
* `CoreLean.Contracted.Grid.card_filter_dist_le`: the `81`-cube count.
* `CoreLean.Contracted.Grid.count_mass_add`: upstream's `CoreLean.Contracted.Grid.count_mass`
  without a far set, with one additional ball.
* `CoreLean.Contracted.sum_lenOut_image_le`: the cost of a family of paths.
* `CoreLean.Contracted.Grid.le_mul_d_add`: a bound for every admissible family bounds the
  linear size.
* `CoreLean.Contracted.Grid.contracted_iii_iterate_absolute`,
  `CoreLean.Contracted.Grid.contracted_iii_iterate`: the two inequalities;
  `CoreLean.Contracted.Grid.contracted_iii_iterate'`: the relative one with `324`.
* `CoreLean.Contracted.Grid.dist_le_sum_eu`: two points of a connected union of segments have a
  distance of at most the sum of the lengths.
* `CoreLean.Contracted.Grid.le_a_mul_d_of_forall_le_dist`: the linear size of a connected union
  bounds the distance of two of its cubes.

## Implementation notes

The Core covers each strand of an admissible set by a closed walk cut into arcs of length `Ls`,
and counts the cubes `Q` whose added path starts on an arc.  As in upstream's proofs of (iii) and
(v), the arcs are replaced by a measure argument (`CoreLean.Contracted.Grid.count_mass`): at most
`81` of the balls of radius `La/2` about the starting points `x_Q` contain a given point, and the
part of the admissible set in each such ball has length at least `La/2`.  Without `D`, the balls
about the points within `La/2` of one point of the set are counted directly; this is the Core's
additional arc.  The path of the third property is one segment, of length at most `2la`, in the
place of the Core's `m ≤ l` segments.  The relative count gives `324` in the place of the Core's
`486`.

The statements hold for `l = 0` as well; the Core states them for `1 ≤ l`.

## References

* Core, `lem:contracted-geometry`(iii) and its proof; `lem:cube-count`.
-/

@[expose] public section

open Set Real MeasureTheory

noncomputable section

namespace CoreLean

open Blocks

/-! ### Cubes within distance `r` as integer offsets -/

namespace WilsonLoop.Cubes

variable {m : ℕ} [NeZero m] {r : ℕ} {c c' : Fin 4 → ZMod m}

/-- **Cubes within distance `r`** differ by an integer vector whose entries are at most `r` in
absolute value. -/
theorem near_iff_exists_int :
    Near r c c' ↔ ∃ δ : Fin 4 → ℤ, (∀ μ, |δ μ| ≤ r) ∧ c' = c + fun μ ↦ (δ μ : ZMod m) := by
  rw [near_iff']
  constructor
  · intro h
    refine ⟨fun μ ↦ (c' μ - c μ).valMinAbs, fun μ ↦ ?_, funext fun μ ↦ ?_⟩
    · rw [Int.abs_eq_natAbs]
      exact_mod_cast h μ
    · simp [ZMod.coe_valMinAbs]
  · rintro ⟨δ, hδ, rfl⟩ μ
    simp only [Pi.add_apply, add_sub_cancel_left]
    refine (cd_intCast_le _).trans ?_
    have := hδ μ
    rw [Int.abs_eq_natAbs] at this
    exact_mod_cast this

end WilsonLoop.Cubes

namespace Contracted

/-- **The cost of a family of paths**: segments `σ i`, `i ∈ I`, of Euclidean length at most `b`
have total length at most `#I · b` outside any set. -/
theorem sum_lenOut_image_le {s : ℝ} {N : ℕ} {ι : Type*} [DecidableEq Seg] (I : Finset ι)
    (σ : ι → Seg) (F : Set (Torus s N)) {b : ℝ} (hσ : ∀ i ∈ I, eu (σ i).2 ≤ b) :
    ∑ τ ∈ I.image σ, lenOut s N F τ ≤ I.card * b := by
  refine (Finset.sum_image_le_of_nonneg fun τ _ ↦ lenOut_nonneg F τ).trans ?_
  refine (Finset.sum_le_sum fun i hi ↦ (lenOut_le_eu F _).trans (hσ i hi)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]

end Contracted

namespace Contracted.Grid

open WilsonLoop

variable {g : Grid}

/-! ### `X^{∼l}` on upstream's grids -/

/-- Upstream's `Touch` is `Cubes.Touch`: the cubes are within distance `1`. -/
theorem touch_iff_near_one {c c' : g.Idx} : Touch c c' ↔ Cubes.Near 1 c c' :=
  (Cubes.touch_iff_grid_touch (m := g.n)).symm

/-- On the cubes of a grid of `CoreLean`, `Cubes.enlarge` is upstream's `tilde`. -/
theorem enlarge_eq_tilde (X : Finset g.Idx) : Cubes.enlarge X = tilde X :=
  Cubes.enlarge_eq_tilde (m := g.n) X

/-- `X^{∼l}` is the `l`-fold `tilde`. -/
theorem enlargeIter_eq_tilde_iterate (l : ℕ) (X : Finset g.Idx) :
    Cubes.enlargeIter l X = (tilde (g := g))^[l] X := by
  induction l with
  | zero => rfl
  | succ l ih => rw [Cubes.enlargeIter_succ, ih, enlarge_eq_tilde, Function.iterate_succ_apply']

/-! ### Distances of cubes within distance `r` -/

/-- The centres of cubes within distance `r` are within `ra`.  For `r = 1` it is upstream's
`dist_centre_le_of_touch` (`touch_iff_near_one`). -/
theorem dist_centre_le_of_near {r : ℕ} {c c' : g.Idx} (h : Cubes.Near r c c') :
    dist (g.centre c) (g.centre c') ≤ r * g.a := by
  obtain ⟨δ, hδ, rfl⟩ := Cubes.near_iff_exists_int.1 h
  rw [centre_add_int, centre, dist_comm]
  refine (dist_proj_le _ _).trans ?_
  rw [dist_eq_norm, add_sub_cancel_left]
  refine norm_le_of_coord (by have := g.ha; positivity) fun ν ↦ ?_
  rw [abs_mul, abs_of_pos g.ha, mul_comm]
  have : |(δ ν : ℝ)| ≤ r := by exact_mod_cast hδ ν
  exact mul_le_mul_of_nonneg_right this g.ha.le

/-- Cubes whose centres are at a distance `< (r + 1) a` are within distance `r`.  For `r = 1` it
is upstream's `touch_of_dist_lt` (`touch_iff_near_one`). -/
theorem near_of_dist_centre_lt {r : ℕ} {c c' : g.Idx}
    (h : dist (g.centre c) (g.centre c') < (r + 1) * g.a) : Cubes.Near r c c' :=
  Cubes.near_iff'.2 fun ν ↦ by
    obtain ⟨j, hj, e⟩ := coord_close (g := g) (u := c' ν) (w := c ν)
      ((dist_le_pi_dist _ _ ν).trans_lt h)
    rw [e]
    refine (cd_intCast_le j).trans ?_
    have : |j| < r + 1 := by exact_mod_cast hj
    rw [Int.abs_eq_natAbs] at this
    omega

/-- A point within `(l + 1/2) a` of the centre of a cube `c` in every coordinate lies in a cube
within distance `l` of `c`. -/
theorem exists_near_proj_mem_cube {l : ℕ} {c : g.Idx} {z : Fin 4 → ℝ}
    (hz : ∀ ν, |z ν - g.lift c ν| ≤ (l + 1 / 2) * g.a) :
    ∃ c', Cubes.Near l c c' ∧ proj g.s g.N z ∈ g.cube c' := by
  have ha := g.ha
  have := fun ν ↦ exists_int_abs_le_and_abs_sub_le_half (x := (z ν - g.lift c ν) / g.a) (l := l) (by
    rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]; exact hz ν)
  choose k hk hzk using this
  refine ⟨c + fun ν ↦ (k ν : ZMod g.n), Cubes.near_iff_exists_int.2 ⟨k, hk, rfl⟩, ?_⟩
  rw [cube, centre_add_int]
  refine proj_mem_closedBall (norm_le_of_coord (by positivity) fun ν ↦ ?_)
  have h := hzk ν
  rw [show (z ν - g.lift c ν) / g.a - k ν = (z ν - (g.lift c ν + g.a * k ν)) / g.a by
    field_simp; ring, abs_div, abs_of_pos ha, div_le_iff₀ ha] at h
  simp only [Pi.sub_apply, Pi.add_apply]
  linarith

/-- **The path of the third property** (Core, the proof of `lem:contracted-geometry`(iii)): a point
`x` of a cube `q` is joined to a point of a cube `q'` within distance `l` of `q` by a segment of
Euclidean length at most `2la` which lies in the cubes within distance `l` of `q`.  (The Core's
path has `m ≤ l` segments, one in each cube of a chain from `q` to `q'`.) -/
theorem exists_seg_near {l : ℕ} {q q' : g.Idx} (hqq' : Cubes.Near l q q') {x : g.T}
    (hx : x ∈ g.cube q) :
    ∃ σ : Seg, x ∈ segSet g.s g.N σ ∧ (segSet g.s g.N σ ∩ g.cube q').Nonempty ∧
      segSet g.s g.N σ ⊆ g.cubes (Cubes.enlargeIter l {q}) ∧ eu σ.2 ≤ 2 * l * g.a := by
  have ha := g.ha
  obtain ⟨δ, hδ, rfl⟩ := Cubes.near_iff_exists_int.1 hqq'
  obtain ⟨x', rfl, hx'⟩ := lift_of_mem_cube hx
  have hx'ν : ∀ ν, |x' ν - g.lift q ν| ≤ g.a / 2 := fun ν ↦ by
    simpa using (norm_le_pi_norm (x' - g.lift q) ν).trans hx'
  -- `y'` is the point of `q'` nearest to `x'`, coordinate by coordinate
  set e : Fin 4 → ℝ := fun ν ↦ g.a * δ ν
  set y' : Fin 4 → ℝ := fun ν ↦
    max (g.lift q ν + e ν - g.a / 2) (min (g.lift q ν + e ν + g.a / 2) (x' ν))
  have he : ∀ ν, |e ν| ≤ l * g.a := fun ν ↦ by
    have : |(δ ν : ℝ)| ≤ l := by exact_mod_cast hδ ν
    simp only [e, abs_mul, abs_of_pos ha]
    nlinarith
  have hy'q' : ∀ ν, |y' ν - (g.lift q ν + e ν)| ≤ g.a / 2 := fun ν ↦ by
    have := le_max_left (g.lift q ν + e ν - g.a / 2) (min (g.lift q ν + e ν + g.a / 2) (x' ν))
    have := max_le (by linarith) (min_le_left _ (x' ν)) (c := g.lift q ν + e ν + g.a / 2)
      (a := g.lift q ν + e ν - g.a / 2)
    rw [abs_le]; constructor <;> linarith
  have hy'x' : ∀ ν, |y' ν - x' ν| ≤ l * g.a := fun ν ↦ by
    have h1 := abs_le.1 (hx'ν ν)
    have h2 := neg_abs_le (e ν)
    have h3 := le_abs_self (e ν)
    have hlo : x' ν - |e ν| ≤ y' ν := (le_min (by linarith) (by linarith)).trans (le_max_right _ _)
    have hhi : y' ν ≤ x' ν + |e ν| := max_le (by linarith) ((min_le_right _ _).trans (by linarith))
    exact (abs_le.2 ⟨by linarith, by linarith⟩).trans (he ν)
  refine ⟨(x', y' - x'), start_mem_segSet _, ⟨proj g.s g.N y', end_mem_segSet _ _, ?_⟩, ?_, ?_⟩
  · rw [cube, centre_add_int]
    exact proj_mem_closedBall (norm_le_of_coord (by positivity) hy'q')
  · rintro _ ⟨θ, ⟨h0, h1⟩, rfl⟩
    obtain ⟨c', hc', hz⟩ := exists_near_proj_mem_cube (l := l) (c := q)
      (z := x' + θ • (y' - x')) fun ν ↦ by
        have hx₁ : |x' ν - g.lift q ν| ≤ (l + 1 / 2) * g.a := (hx'ν ν).trans (by nlinarith)
        have hy₁ : |y' ν - g.lift q ν| ≤ (l + 1 / 2) * g.a := by
          calc |y' ν - g.lift q ν| ≤ |y' ν - (g.lift q ν + e ν)| + |e ν| := by
                simpa using abs_sub_le (y' ν) (g.lift q ν + e ν) (g.lift q ν)
            _ ≤ (l + 1 / 2) * g.a := by linarith [hy'q' ν, he ν]
        have := convex_coord hx₁ hy₁ h0 h1
        convert this using 2
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
    exact mem_iUnion₂.2 ⟨c', Cubes.mem_enlargeIter.2 ⟨q, Finset.mem_singleton_self q, hc'⟩, hz⟩
  · refine eu_le_of_sq (by positivity) ?_
    simp only [Pi.sub_apply]
    rw [Fin.sum_univ_four]
    nlinarith [sq_le_of_abs (hy'x' 0), sq_le_of_abs (hy'x' 1), sq_le_of_abs (hy'x' 2),
      sq_le_of_abs (hy'x' 3)]

/-! ### Counting -/

/-- **The `81`-cube count** (Core, the proof of `lem:contracted-geometry`(iii): an arc lies within
`Ls` of at most `81` cubes; `lem:cube-count`): if the point `x c` attached to each cube `c ∈ I`
lies within `ρ` of its centre, and `r + ρ < 3a/2`, at most `81` of the balls of radius `r` about
the points `x c` contain a given point. -/
theorem card_filter_dist_le {I : Finset g.Idx} {x : g.Idx → g.T} {ρ r : ℝ}
    (hx : ∀ c ∈ I, dist (x c) (g.centre c) ≤ ρ) (hR : r + ρ < 3 * g.a / 2) (p : g.T) :
    (I.filter fun c ↦ dist p (x c) ≤ r).card ≤ 81 := by
  refine (Finset.card_le_card fun c hc ↦ ?_).trans (card_near_le (g := g) p hR)
  rw [Finset.mem_filter] at hc ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  calc dist (g.centre c) p ≤ dist (x c) (g.centre c) + dist p (x c) := by
        rw [dist_comm (x c), dist_comm p]; exact dist_triangle _ _ _
    _ ≤ r + ρ := by linarith [hx c hc.1, hc.2]

/-- **Counting the points of a connected family, without a far set**: if the union `G` of a
family of segments is preconnected, the points `x i ∈ G`, `i ∈ I`, satisfy
`#I · r ≤ m (r + |G|)` when at most `m` of the balls of radius `r` about them contain a given
point.  Upstream's `count_mass` counts the points at a distance `> r` from a closed set `F` which
`G` reaches; here there is no such set, at the cost of the additional `m r`: the balls about the
points within `r` of one of them are counted directly (the Core's additional arc, in the proof of
`lem:contracted-geometry`(iii)), the others by `count_mass` with `F` that point. -/
theorem count_mass_add {S : Finset Seg}
    (hconn : IsPreconnected (⋃ σ ∈ S, segSet g.s g.N σ)) {ι : Type*} (I : Finset ι) (x : ι → g.T)
    (hx : ∀ i ∈ I, x i ∈ ⋃ σ ∈ S, segSet g.s g.N σ) {r : ℝ} (hr : 0 ≤ r) {m : ℕ}
    (hm : ∀ p : g.T, (I.filter fun i ↦ dist p (x i) ≤ r).card ≤ m) :
    (I.card : ℝ) * r ≤ m * (r + ∑ σ ∈ S, lenOut g.s g.N ∅ σ) := by
  classical
  have hsum : 0 ≤ ∑ σ ∈ S, lenOut g.s g.N ∅ σ := Finset.sum_nonneg fun σ _ ↦ lenOut_nonneg _ σ
  rcases I.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    positivity
  set x₀ := x i₀
  set near := I.filter fun i ↦ dist x₀ (x i) ≤ r
  set far := I.filter fun i ↦ ¬ dist x₀ (x i) ≤ r
  have hnear : (near.card : ℝ) ≤ m := by exact_mod_cast hm x₀
  have hconn' : IsPreconnected ((⋃ σ ∈ S, segSet g.s g.N σ) ∪ {x₀}) := by
    rwa [union_singleton, insert_eq_of_mem (hx i₀ hi₀)]
  have hfar := count_mass isClosed_singleton (singleton_nonempty x₀) hconn' far x
    (fun i hi ↦ hx i (Finset.mem_filter.1 hi).1) hr
    (fun i hi z hz ↦ by rw [mem_singleton_iff.1 hz]; exact not_le.1 (Finset.mem_filter.1 hi).2)
    (m := m) fun p ↦ (Finset.card_le_card (Finset.filter_subset_filter _
      (Finset.filter_subset _ I))).trans (hm p)
  have hout : ∑ σ ∈ S, lenOut g.s g.N {x₀} σ ≤ ∑ σ ∈ S, lenOut g.s g.N ∅ σ :=
    Finset.sum_le_sum fun σ _ ↦ lenOut_anti (empty_subset _) σ
  have hcard : (I.card : ℝ) = near.card + far.card := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not _).symm
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  rw [hcard, add_mul, mul_add]
  nlinarith

/-- **Passing to the infimum** in `eq:contracted-size`: a bound `B a ≤ A · cost(S) + C a` for
every admissible family `S`, `A ≥ 0`, gives `B ≤ A · d(X; D) + C`. -/
theorem le_mul_d_add {X D : Finset g.Idx} (hne : ∃ S, g.Adm X D S) {A B C : ℝ}
    (hA : 0 ≤ A) (h : ∀ S, g.Adm X D S → B * g.a ≤ A * g.cost D S + C * g.a) :
    B ≤ A * g.d X D + C := by
  refine le_of_mul_le_mul_right ?_ g.ha
  rcases hA.eq_or_lt with rfl | hA
  · obtain ⟨S, hS⟩ := hne
    linarith [h S hS]
  · have := le_a_mul_d hne (B := (B - C) * g.a / A) fun S hS ↦ by
      rw [div_le_iff₀' hA]; linarith [h S hS]
    rw [div_le_iff₀' hA] at this
    linarith

/-! ### The coarser grid -/

variable {h n' : ℕ} {hn : g.n = (2 * h + 1) * n'}

/-- **`Z'_{l+1}` is upstream's `prime` of `Z^{∼l}`**; in particular `Z'_1 = Z'`. -/
theorem image_K_enlargeIter_succ (l : ℕ) (X : Finset g.Idx) :
    (Cubes.enlargeIter (l + 1) X).image (K hn) = prime hn (Cubes.enlargeIter l X) := by
  rw [Cubes.enlargeIter_succ, enlarge_eq_tilde, prime]

/-- The cubes of a union lie in the coarse cubes which contain them (the sibling of
`cubes_subset_prime`). -/
theorem cubes_subset_cubes_image_K (Y : Finset g.Idx) :
    g.cubes Y ⊆ (coarse g h n' hn).cubes (Y.image (K hn)) := fun x hx ↦ by
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hx
  exact mem_iUnion₂.2 ⟨K hn c, Finset.mem_image_of_mem _ hc, cube_subset_coarse c hxc⟩

/-- The cubes of `X^{∼l}` lie in `Y'_l` for `X ⊆ Y`. -/
theorem cubes_enlargeIter_subset_cubes_image_K {X Y : Finset g.Idx} (hXY : X ⊆ Y) (l : ℕ) :
    g.cubes (Cubes.enlargeIter l X) ⊆
      (coarse g h n' hn).cubes ((Cubes.enlargeIter l Y).image (K hn)) :=
  (cubes_mono (Cubes.enlargeIter_mono hXY l)).trans (cubes_subset_cubes_image_K _)

/-- `Y ⊆ Y'_l`. -/
theorem cubes_subset_cubes_image_K_enlargeIter (l : ℕ) (Y : Finset g.Idx) :
    g.cubes Y ⊆ (coarse g h n' hn).cubes ((Cubes.enlargeIter l Y).image (K hn)) :=
  (cubes_mono (Cubes.subset_enlargeIter l Y)).trans (cubes_subset_cubes_image_K _)

/-- **Fine cubes within distance `L = 2h + 1` lie in coarse cubes which touch.** -/
theorem touch_K_of_near {c c' : g.Idx} (hcc' : Cubes.Near (2 * h + 1) c c') :
    Touch (K hn c) (K hn c') := by
  obtain ⟨δ, hδ, rfl⟩ := Cubes.near_iff_exists_int.1 hcc'
  intro ν
  set v : ℤ := ((c ν).val : ℤ)
  have hv : (v : ZMod g.n) = c ν := by simp [v]
  have hK1 : K hn c ν = ((Kz h v : ℤ) : ZMod n') := K_int hv
  have hK2 : K hn (c + fun μ ↦ (δ μ : ZMod g.n)) ν = ((Kz h (v + δ ν) : ℤ) : ZMod n') :=
    K_int (by push_cast; rw [hv]; rfl)
  have hclose := abs_le.1 (Kz_close (h := h) v (δ ν) (by exact_mod_cast hδ ν))
  rw [hK2, hK1, ← Int.cast_sub]
  rcases (by omega : Kz h (v + δ ν) - Kz h v = -1 ∨ Kz h (v + δ ν) - Kz h v = 0 ∨
    Kz h (v + δ ν) - Kz h v = 1) with e | e | e <;> rw [e] <;> simp

/-- The points of a fine cube `q` are within `La/2 + la` of the centre of the coarse cube of a
fine cube within distance `l` of `q` (the sibling of `dist_coarse_centre_le`). -/
theorem dist_coarse_centre_le_of_near {l : ℕ} {q c : g.Idx} (hqc : Cubes.Near l q c) {x : g.T}
    (hx : x ∈ g.cube q) :
    dist x ((coarse g h n' hn).centre (K hn c)) ≤ ((2 * h + 1 : ℕ) : ℝ) * g.a / 2 + l * g.a := by
  have h1 := Metric.mem_closedBall.1 hx
  have h2 := dist_centre_le_of_near hqc
  have h3 := centre_close (hn := hn) c
  calc dist x ((coarse g h n' hn).centre (K hn c))
      ≤ dist x (g.centre q) + dist (g.centre q) (g.centre c) +
        dist (g.centre c) ((coarse g h n' hn).centre (K hn c)) := dist_triangle4 _ _ _ _
    _ ≤ g.a / 2 + l * g.a + h * g.a := by linarith
    _ = ((2 * h + 1 : ℕ) : ℝ) * g.a / 2 + l * g.a := by push_cast; ring

/-- **The first property** (Core, the proof of `lem:contracted-geometry`(iii)): if the coarse cube
of a fine cube `c` within distance `l` of a fine cube `q` touches no cube of `D'_l`, the points
of `q` are at a distance of at least `La` from `D` (the sibling of `far_of_not_touch_prime`). -/
theorem far_of_forall_not_touch_K {l : ℕ} {D : Finset g.Idx} {q c : g.Idx}
    (hqc : Cubes.Near l q c)
    (hQ : ∀ C ∈ (Cubes.enlargeIter l D).image (K hn), ¬ Touch C (K hn c)) {x z : g.T}
    (hx : x ∈ g.cube q) (hz : z ∈ g.cubes D) :
    ((2 * h + 1 : ℕ) : ℝ) * g.a ≤ dist x z := by
  by_contra! hlt
  obtain ⟨d, hd, hzd⟩ := mem_iUnion₂.1 hz
  have hdc : Cubes.Near (l + (2 * h + 1)) d c := near_of_dist_centre_lt <| by
    have h1 := Metric.mem_closedBall.1 hzd
    have h2 := Metric.mem_closedBall.1 hx
    have h3 := dist_centre_le_of_near hqc
    have h4 := dist_triangle4 (g.centre d) z x (g.centre q)
    have h5 := dist_triangle (g.centre d) (g.centre q) (g.centre c)
    rw [dist_comm] at h1
    rw [dist_comm z x] at h4
    push_cast at hlt ⊢
    linarith
  obtain ⟨d', hdd', hd'c⟩ := hdc.exists_mid
  exact hQ _ (Finset.mem_image_of_mem _ (Cubes.mem_enlargeIter.2 ⟨d, hd, hdd'⟩))
    (touch_K_of_near hd'c)

/-- **The second property** (Core, the proof of `lem:contracted-geometry`(iii)): every point of
`D'_l` is joined to `D` inside `D'_l`, by its coarse cube and the cubes within distance `l` of a
cube of `D`.  So a set `A` which is connected together with `D` is connected together with
`D'_l`. -/
theorem isPreconnected_union_cubes_image_K {l : ℕ} {D : Finset g.Idx} {A : Set g.T}
    (hA : IsPreconnected (A ∪ g.cubes D)) :
    IsPreconnected (A ∪ (coarse g h n' hn).cubes ((Cubes.enlargeIter l D).image (K hn))) := by
  classical
  set gc := coarse g h n' hn
  have hdata : ∀ e ∈ Cubes.enlargeIter l D, ∃ d ∈ D, Cubes.Near l d e := fun e he ↦
    Cubes.mem_enlargeIter.1 he
  choose! dF hdD hdF using hdata
  set B : g.Idx → Set g.T := fun e ↦ gc.cube (K hn e) ∪ g.cubes (Cubes.enlargeIter l {dF e})
  have hsub : ∀ e ∈ Cubes.enlargeIter l D, g.cubes (Cubes.enlargeIter l {dF e}) ⊆
      gc.cubes ((Cubes.enlargeIter l D).image (K hn)) := fun e he ↦
    cubes_enlargeIter_subset_cubes_image_K (Finset.singleton_subset_iff.2 (hdD e he)) l
  have hD : g.cubes D ⊆ gc.cubes ((Cubes.enlargeIter l D).image (K hn)) :=
    cubes_subset_cubes_image_K_enlargeIter l D
  have hhub := isPreconnected_hub hA (Cubes.enlargeIter l D) B (fun e he ↦ by
      refine (isPreconnected_cube _).union (g.centre e) (cube_subset_coarse e (centre_mem_cube e))
        (cube_subset_cubes (Cubes.mem_enlargeIter.2 ⟨dF e, Finset.mem_singleton_self _,
          hdF e he⟩) (centre_mem_cube e)) ?_
      exact Conn.isPreconnected (g := g) ((Cubes.isConn_singleton (dF e)).enlargeIter l))
    fun e he ↦ ⟨g.centre (dF e), Or.inr (cube_subset_cubes
      (Cubes.subset_enlargeIter l _ (Finset.mem_singleton_self _)) (centre_mem_cube _)),
      Or.inr (cube_subset_cubes (hdD e he) (centre_mem_cube _))⟩
  convert hhub using 1
  refine Subset.antisymm (union_subset (subset_union_left.trans subset_union_left) fun x hx ↦ ?_)
    (union_subset (union_subset (subset_union_left) (hD.trans subset_union_right)) ?_)
  · obtain ⟨Q, hQ, hxQ⟩ := mem_iUnion₂.1 hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hQ
    exact Or.inr (mem_iUnion₂.2 ⟨e, he, Or.inl hxQ⟩)
  · refine iUnion₂_subset fun e he ↦ union_subset ?_ ((hsub e he).trans subset_union_right)
    exact (cube_subset_cubes (Finset.mem_image_of_mem _ he)).trans subset_union_right

/-- **The path of the third property to a cube `Q` of `Z'_l`** (Core, the proof of
`lem:contracted-geometry`(iii)): `x` is a point of a fine cube `q`, the coarse cube of a fine
cube `c` within distance `l` of `q` is `Q`, and `σ` is a segment of Euclidean length at most
`2la` in `Z'_l` which joins `x` to a point of `Q`. -/
structure IsLayerPath (hn : g.n = (2 * h + 1) * n') (l : ℕ) (Z : Finset g.Idx)
    (Q : (coarse g h n' hn).Idx) (q c : g.Idx) (x : g.T) (σ : Seg) : Prop where
  /-- The cube `c` is within distance `l` of `q`. -/
  near : Cubes.Near l q c
  /-- The coarse cube of `c` is `Q`. -/
  K_eq : K hn c = Q
  /-- The point `x` lies in `q`. -/
  mem_cube : x ∈ g.cube q
  /-- The point `x` lies on the segment. -/
  mem_segSet : x ∈ segSet g.s g.N σ
  /-- The segment meets `Q`. -/
  inter_cube : (segSet g.s g.N σ ∩ (coarse g h n' hn).cube Q).Nonempty
  /-- The segment lies in `Z'_l`. -/
  subset_cubes :
    segSet g.s g.N σ ⊆ (coarse g h n' hn).cubes ((Cubes.enlargeIter l Z).image (K hn))
  /-- The Euclidean length of the segment is at most `2la`. -/
  eu_le : eu σ.2 ≤ 2 * l * g.a

namespace IsLayerPath

variable {l : ℕ} {Z : Finset g.Idx} {Q : (coarse g h n' hn).Idx} {q c : g.Idx} {x : g.T}
  {σ : Seg}

/-- The point `x` of a path to `Q` is within `La/2 + la` of the centre of `Q`. -/
theorem dist_centre_le (hP : IsLayerPath hn l Z Q q c x σ) :
    dist x ((coarse g h n' hn).centre Q) ≤ ((2 * h + 1 : ℕ) : ℝ) * g.a / 2 + l * g.a := by
  obtain ⟨hqc, rfl, hxq, -⟩ := hP
  exact dist_coarse_centre_le_of_near hqc hxq

/-- **The first property** for a path to `Q`: if `Q` touches no cube of `D'_l`, the point `x` is
at a distance of at least `La` from `D`. -/
theorem le_dist_of_forall_not_touch (hP : IsLayerPath hn l Z Q q c x σ) {D : Finset g.Idx}
    (hQ : ∀ C ∈ (Cubes.enlargeIter l D).image (K hn), ¬ Touch C Q) {z : g.T}
    (hz : z ∈ g.cubes D) : ((2 * h + 1 : ℕ) : ℝ) * g.a ≤ dist x z := by
  obtain ⟨hqc, rfl, hxq, -⟩ := hP
  exact far_of_forall_not_touch_K hqc hQ hxq hz

end IsLayerPath

/-- **The paths of the third property** for an admissible family: for a cube `Q` of `Z'_l` there
are a cube `q ∈ Z`, a point `x` of the family in `q`, and a path from `x` to `Q`. -/
theorem exists_isLayerPath_of_mem_image_K {l : ℕ} {Z : Finset g.Idx} {S : Finset Seg}
    (hS : ∀ c ∈ Z, ∃ σ ∈ S, (segSet g.s g.N σ ∩ g.cube c).Nonempty) {Q : (coarse g h n' hn).Idx}
    (hQ : Q ∈ (Cubes.enlargeIter l Z).image (K hn)) :
    ∃ (q c : g.Idx) (x : g.T) (σ : Seg), x ∈ ⋃ σ ∈ S, segSet g.s g.N σ ∧
      IsLayerPath hn l Z Q q c x σ := by
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hQ
  obtain ⟨q, hq, hqc⟩ := Cubes.mem_enlargeIter.1 hc
  obtain ⟨σ₀, hσ₀, x, hxσ₀, hxq⟩ := hS q hq
  obtain ⟨σ, hxσ, ⟨y, hyσ, hyc⟩, hσl, hσ⟩ := exists_seg_near hqc hxq
  exact ⟨q, c, x, σ, mem_iUnion₂.2 ⟨σ₀, hσ₀, hxσ₀⟩, hqc, rfl, hxq, hxσ,
    ⟨y, hyσ, cube_subset_coarse c hyc⟩,
    hσl.trans (cubes_enlargeIter_subset_cubes_image_K (Finset.singleton_subset_iff.2 hq) l), hσ⟩

/-! ### (iii) for `l` layers -/

/-- **`lem:contracted-geometry`(iii) for `l` layers, the absolute form**: for `2l < L = 2h + 1`
and a connected union `Z` of fine cubes, `Z'_l`, the union of the coarse cubes which contain a
cube of `Z^{∼l}`, satisfies `L d'(Z'_l) ≤ (1 + 324 l / L) d(Z) + 162 l`.  The Core states it for
`1 ≤ l`; it holds for `l = 0` as well. -/
theorem contracted_iii_iterate_absolute {l : ℕ} (hlL : 2 * l < 2 * h + 1) {Z : Finset g.Idx}
    (hZ : g.Conn Z) :
    ((2 * h + 1 : ℕ) : ℝ) * (coarse g h n' hn).d ((Cubes.enlargeIter l Z).image (K hn)) ∅ ≤
      (1 + 324 * l / ((2 * h + 1 : ℕ) : ℝ)) * g.d Z ∅ + 162 * l := by
  classical
  have ha := g.ha
  set L : ℝ := ((2 * h + 1 : ℕ) : ℝ) with hLdef
  have hL0 : 0 < L := by positivity
  have hlL' : 2 * (l : ℝ) < L := by rw [hLdef]; exact_mod_cast hlL
  set gc := coarse g h n' hn
  have hgca : gc.a = L * g.a := rfl
  set Z' := (Cubes.enlargeIter l Z).image (K hn) with hZ'
  -- the bound for one admissible family
  refine le_mul_d_add (exists_adm hZ (Finset.empty_subset _)) (by positivity) fun S hS ↦ ?_
  set G := ⋃ σ ∈ S, segSet g.s g.N σ
  have hG : IsPreconnected G := by simpa [cubes_empty] using hS.2.2
  have hpath := fun Q ↦ exists_isLayerPath_of_mem_image_K (hn := hn) (l := l) hS.2.1 (Q := Q)
  choose! qF cF xF σF hxG hP using hpath
  set S' := S ∪ Z'.image σF
  have hAdm : gc.Adm Z' ∅ S' := by
    refine ⟨fun σ hσ ↦ ?_, fun Q hQ ↦ ?_, ?_⟩
    · rcases Finset.mem_union.1 hσ with hσ | hσ
      · exact (hS.1 σ hσ).trans (cubes_subset_cubes_image_K_enlargeIter l Z)
      · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hσ
        exact (hP Q hQ).subset_cubes
    · exact ⟨σF Q, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hQ),
        (hP Q hQ).inter_cube⟩
    · rw [cubes_empty, union_empty, Finset.set_biUnion_union, Finset.set_biUnion_finset_image]
      exact isPreconnected_hub hG Z' _ (fun Q _ ↦ isPreconnected_segSet' _)
        fun Q hQ ↦ ⟨xF Q, (hP Q hQ).mem_segSet, hxG Q hQ⟩
  -- the number of the cubes of `Z'`
  have hcount : (Z'.card : ℝ) * (L * g.a / 2) ≤ (81 : ℕ) * (L * g.a / 2 + g.cost ∅ S) := by
    rw [cost, cubes_empty]
    refine count_mass_add hG Z' xF hxG (by positivity)
      (card_filter_dist_le (g := gc) (ρ := L * g.a / 2 + l * g.a)
        (fun Q hQ ↦ (hP Q hQ).dist_centre_le) ?_)
    rw [hgca]
    nlinarith
  -- the cost
  have hcost : gc.cost ∅ S' ≤ g.cost ∅ S + Z'.card * (2 * l * g.a) := by
    simp only [cost, cubes_empty]
    exact (sum_union_le' _ _ fun σ ↦ lenOut_nonneg _ σ).trans
      (add_le_add le_rfl (sum_lenOut_image_le Z' σF ∅ fun Q hQ ↦ (hP Q hQ).eu_le))
  have hpaths : Z'.card * (2 * l * g.a) ≤ 324 * l / L * g.cost ∅ S + 162 * l * g.a := by
    rw [div_mul_eq_mul_div, ← sub_le_iff_le_add, le_div_iff₀ hL0]
    push_cast at hcount
    nlinarith
  have hd := a_mul_d_le hAdm
  rw [hgca] at hd
  linarith

/-- **`lem:contracted-geometry`(iii) for `l` layers, the relative form, with `324`**: for
`2l < L = 2h + 1`, a connected union `Z` of fine cubes and a nonempty union `D ⊆ Z` of cubes,
`L d'(Z'_l; D'_l) ≤ (1 + 324 l / L) d(Z; D)`.  The constant `324` is the count which the measure
argument gives; the Core's constant is `486`, and `contracted_iii_iterate` derives the Core's
form from this one.  The Core states it for `1 ≤ l`; it holds for `l = 0` as well. -/
theorem contracted_iii_iterate' {l : ℕ} (hlL : 2 * l < 2 * h + 1) {Z D : Finset g.Idx}
    (hZ : g.Conn Z) (hDZ : D ⊆ Z) (hD : D.Nonempty) :
    ((2 * h + 1 : ℕ) : ℝ) * (coarse g h n' hn).d ((Cubes.enlargeIter l Z).image (K hn))
        ((Cubes.enlargeIter l D).image (K hn)) ≤
      (1 + 324 * l / ((2 * h + 1 : ℕ) : ℝ)) * g.d Z D := by
  classical
  have ha := g.ha
  set L : ℝ := ((2 * h + 1 : ℕ) : ℝ) with hLdef
  have hL0 : 0 < L := by positivity
  have hlL' : 2 * (l : ℝ) < L := by rw [hLdef]; exact_mod_cast hlL
  set gc := coarse g h n' hn
  have hgca : gc.a = L * g.a := rfl
  set Z' := (Cubes.enlargeIter l Z).image (K hn) with hZ'
  set D' := (Cubes.enlargeIter l D).image (K hn) with hD'
  have hDD' : g.cubes D ⊆ gc.cubes D' := cubes_subset_cubes_image_K_enlargeIter l D
  -- the bound for one admissible family
  refine (le_mul_d_add (C := 0) (exists_adm hZ hDZ) (by positivity) fun S hS ↦ ?_).trans_eq
    (add_zero _)
  set G := ⋃ σ ∈ S, segSet g.s g.N σ
  have hpath := fun Q ↦ exists_isLayerPath_of_mem_image_K (hn := hn) (l := l) hS.2.1 (Q := Q)
  choose! qF cF xF σF hxG hP using hpath
  -- the cubes of `Z'` which touch `D'`, with a common point, and the others
  set near : gc.Idx → Prop := fun Q ↦ ∃ C ∈ D', Touch C Q
  set Zn := Z'.filter near
  set Zf := Z'.filter fun Q ↦ ¬ near Q
  have hZf : Zf ⊆ Z' := Finset.filter_subset _ _
  have hpn : ∀ Q, near Q → ∃ p : g.T, p ∈ gc.cube Q ∧ p ∈ gc.cubes D' := fun Q hQ ↦ by
    obtain ⟨C, hC, hCQ⟩ := hQ
    obtain ⟨p, hp1, hp2⟩ := touch_inter hCQ
    exact ⟨p, hp2, mem_iUnion₂.2 ⟨C, hC, hp1⟩⟩
  choose! pF hpQ hpD using hpn
  have hpt : ∀ Q, segSet gc.s gc.N (g.ptOf (pF Q)) = {pF Q} := fun Q ↦ segSet_ptOf (pF Q)
  set S' := S ∪ Zn.image (fun Q ↦ g.ptOf (pF Q)) ∪ Zf.image σF
  have hAdm : gc.Adm Z' D' S' := by
    refine ⟨fun σ hσ ↦ ?_, fun Q hQ ↦ ?_, ?_⟩
    · rcases Finset.mem_union.1 hσ with hσ | hσ
      · rcases Finset.mem_union.1 hσ with hσ | hσ
        · exact (hS.1 σ hσ).trans (cubes_subset_cubes_image_K_enlargeIter l Z)
        · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hσ
          rw [hpt, singleton_subset_iff]
          exact mem_iUnion₂.2 ⟨Q, (Finset.mem_filter.1 hQ).1, hpQ Q (Finset.mem_filter.1 hQ).2⟩
      · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hσ
        exact (hP Q (hZf hQ)).subset_cubes
    · by_cases hn' : near Q
      · refine ⟨g.ptOf (pF Q), Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hQ, hn'⟩))), pF Q, ?_, hpQ Q hn'⟩
        rw [hpt]
        rfl
      · exact ⟨σF Q, Finset.mem_union_right _ (Finset.mem_image_of_mem _
          (Finset.mem_filter.2 ⟨hQ, hn'⟩)), (hP Q hQ).inter_cube⟩
    · have h1 : IsPreconnected (G ∪ gc.cubes D') := isPreconnected_union_cubes_image_K hS.2.2
      have h2 := isPreconnected_hub h1 Zf (fun Q ↦ segSet g.s g.N (σF Q))
        (fun Q _ ↦ isPreconnected_segSet' _) fun Q hQ ↦
          ⟨xF Q, (hP Q (hZf hQ)).mem_segSet, Or.inl (hxG Q (hZf hQ))⟩
      have hP' : (⋃ Q ∈ Zn, segSet gc.s gc.N (g.ptOf (pF Q))) ⊆ gc.cubes D' :=
        iUnion₂_subset fun Q hQ ↦ by
          rw [hpt, singleton_subset_iff]
          exact hpD Q (Finset.mem_filter.1 hQ).2
      convert h2 using 1
      rw [Finset.set_biUnion_union, Finset.set_biUnion_union, Finset.set_biUnion_finset_image,
        Finset.set_biUnion_finset_image]
      ext y
      constructor
      · rintro (((hy | hy) | hy) | hy)
        exacts [Or.inl (Or.inl hy), Or.inl (Or.inr (hP' hy)), Or.inr hy, Or.inl (Or.inr hy)]
      · rintro ((hy | hy) | hy)
        exacts [Or.inl (Or.inl (Or.inl hy)), Or.inr hy, Or.inl (Or.inr hy)]
  -- the number of the cubes far from `D'`
  have hcount : (Zf.card : ℝ) * (L * g.a / 2) ≤ (81 : ℕ) * g.cost D S := by
    refine count_mass (isClosed_cubes D)
      ⟨g.centre hD.choose, mem_iUnion₂.2 ⟨_, hD.choose_spec, centre_mem_cube _⟩⟩ hS.2.2 Zf xF
      (fun Q hQ ↦ hxG Q (hZf hQ)) (by positivity) (fun Q hQ z hz ↦ ?_)
      (card_filter_dist_le (g := gc) (ρ := L * g.a / 2 + l * g.a)
        (fun Q hQ ↦ (hP Q (hZf hQ)).dist_centre_le) ?_)
    · have := (hP Q (hZf hQ)).le_dist_of_forall_not_touch
        (fun C hC hCt ↦ (Finset.mem_filter.1 hQ).2 ⟨C, hC, hCt⟩) hz
      rw [← hLdef] at this
      rw [dist_comm]
      linarith [mul_pos hL0 ha]
    · rw [hgca]
      nlinarith
  -- the cost
  have hl0 : ∀ σ, 0 ≤ lenOut g.s g.N (gc.cubes D') σ := fun σ ↦ lenOut_nonneg _ σ
  have hcost : gc.cost D' S' ≤ g.cost D S + Zf.card * (2 * l * g.a) := by
    have h1 : ∑ σ ∈ S, lenOut g.s g.N (gc.cubes D') σ ≤ g.cost D S :=
      Finset.sum_le_sum fun σ _ ↦ lenOut_anti hDD' σ
    have h2 : ∑ σ ∈ Zn.image (fun Q ↦ g.ptOf (pF Q)), lenOut g.s g.N (gc.cubes D') σ = 0 :=
      Finset.sum_eq_zero fun σ hσ ↦ by
        obtain ⟨Q, -, rfl⟩ := Finset.mem_image.1 hσ
        exact lenOut_ptOf _ _
    have h3 : ∑ σ ∈ Zf.image σF, lenOut g.s g.N (gc.cubes D') σ ≤ Zf.card * (2 * l * g.a) :=
      sum_lenOut_image_le Zf σF _ fun Q hQ ↦ (hP Q (hZf hQ)).eu_le
    refine (sum_union_le' _ _ hl0).trans ?_
    linarith [sum_union_le' S (Zn.image fun Q ↦ g.ptOf (pF Q)) hl0]
  have hpaths : Zf.card * (2 * l * g.a) ≤ 324 * l / L * g.cost D S := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hL0]
    push_cast at hcount
    nlinarith
  have hd := a_mul_d_le hAdm
  rw [hgca] at hd
  linarith

/-- **`lem:contracted-geometry`(iii) for `l` layers, the relative form**: for `2l < L = 2h + 1`,
a connected union `Z` of fine cubes and a nonempty union `D ⊆ Z` of cubes,
`L d'(Z'_l; D'_l) ≤ (1 + 486 l / L) d(Z; D)`.  For `l = 1` it is upstream's `contracted_iii`
(`image_K_enlargeIter_succ`).  The Core states it for `1 ≤ l`; it holds for `l = 0` as well. -/
theorem contracted_iii_iterate {l : ℕ} (hlL : 2 * l < 2 * h + 1) {Z D : Finset g.Idx}
    (hZ : g.Conn Z) (hDZ : D ⊆ Z) (hD : D.Nonempty) :
    ((2 * h + 1 : ℕ) : ℝ) * (coarse g h n' hn).d ((Cubes.enlargeIter l Z).image (K hn))
        ((Cubes.enlargeIter l D).image (K hn)) ≤
      (1 + 486 * l / ((2 * h + 1 : ℕ) : ℝ)) * g.d Z D := by
  refine (contracted_iii_iterate' hlL hZ hDZ hD).trans (mul_le_mul_of_nonneg_right ?_
    (d_nonneg Z D))
  gcongr
  norm_num

/-! ### The linear size and the distance of two cubes -/

/-- **Two points of a connected union of segments of the torus have a distance of at most the sum
of the lengths** (upstream's `exists_tour`, a closed walk of twice the length). -/
theorem dist_le_sum_eu {S : Finset Seg} (hS : IsPreconnected (⋃ σ ∈ S, segSet g.s g.N σ))
    {x y : g.T} (hx : x ∈ ⋃ σ ∈ S, segSet g.s g.N σ) (hy : y ∈ ⋃ σ ∈ S, segSet g.s g.N σ) :
    dist x y ≤ ∑ σ ∈ S, eu σ.2 := by
  simp only [segSet_eq] at hS hx hy
  obtain ⟨σ₀, hσ₀, -⟩ := Set.mem_iUnion₂.1 hx
  obtain ⟨Γ, hΓ⟩ := exists_tour S (segCurve g.s g.N) ⟨σ₀, hσ₀⟩ hS
  have h := hΓ.dist_le hx hy
  rw [mul_div_cancel_left₀ _ two_ne_zero] at h
  exact h.trans (Finset.sum_le_sum fun σ _ ↦ norm_le_eu σ.2)

/-- **The linear size bounds the distance of two cubes**: if the points of two cubes of a connected
union `X` have distances of at least `δ`, then `δ ≤ a d(X)`. -/
theorem le_a_mul_d_of_forall_le_dist {X : Finset g.Idx}
    (hX : ((wallGraph (ZMod g.n)).induce (X : Set g.Idx)).Connected) {c c' : g.Idx} (hc : c ∈ X)
    (hc' : c' ∈ X) {δ : ℝ} (h : ∀ x ∈ g.cube c, ∀ y ∈ g.cube c', δ ≤ dist x y) :
    δ ≤ g.a * g.d X ∅ := by
  refine le_a_mul_d (exists_adm hX (Finset.empty_subset X)) fun S hS ↦ ?_
  obtain ⟨-, hmeet, hconn⟩ := hS
  have hempty : g.cubes ∅ = ∅ := by simp [Grid.cubes]
  rw [hempty, Set.union_empty] at hconn
  obtain ⟨σ, hσ, x, hxσ, hx⟩ := hmeet c hc
  obtain ⟨σ', hσ', y, hyσ, hy⟩ := hmeet c' hc'
  refine (h x hx y hy).trans ((dist_le_sum_eu hconn (Set.mem_biUnion hσ hxσ)
    (Set.mem_biUnion hσ' hyσ)).trans_eq ?_)
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [lenOut, hempty, Set.mem_empty_iff_false, not_false_eq_true, and_true]
  rw [Set.ofPred_mem_eq, Real.volume_Icc]
  simp

end Contracted.Grid

end CoreLean
