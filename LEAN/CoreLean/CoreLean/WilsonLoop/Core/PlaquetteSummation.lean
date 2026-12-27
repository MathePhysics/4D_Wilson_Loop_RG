module

public import CoreLean.WilsonLoop.Core.BlockWeightedAction
public import CoreLean.WilsonLoop.Core.LabelDataOrdersAction
public import CoreLean.WilsonLoop.Core.SequenceSpacingDistance

/-!
# Sums over the plaquettes with the weighted distance to a set of points

`lem:summation` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) bounds sums over the
determining set `𝐁` of a sequence of domains.  In the units of the layers a sum over the sites or
the plaquettes of the torus is such a sum: the block of a point of `𝐁` of the layer `j` has
`(a_j/a₀)⁴` sites.

## Main statements

In the namespace `CoreLean.WilsonLoop.DomainSeq`:

* `sum_comp_bc_mul`: `∑_x f(y(x)) (a₀/a_{j(x)})⁴ = ∑_{y ∈ 𝐁} f(y)`, `y(x)` the point of `𝐁` whose
  block contains `x`.
* `centre_mem_detB`: the centre of a cell of `T^{(i)}` of a scale at most `i` is a point of `𝐁`.
* `scaledSiteCount_filter_bc_mem`: the number of the points of a subset of `𝐁` from the count of the
  sites.
* `sum_abs_mul_exp_mul_plaqMinLayer_le`: the sum of `e^{-δ d(p)} (a₀/a_{j(p)})⁴` over the
  plaquettes, for the weighted distance `d(p)` of `p` to a finite subset `E` of `𝐁`.

## References

* Core, `lem:summation`, `eq:summation`, `def:distance`, `prop:wilson-terms` (step (5b)).
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open Blocks SmallFieldBlocks

/-- **Each site is a corner of at most `24` positive plaquettes**: a sum over the corners of a set
of positive plaquettes of a nonnegative function of the sites. -/
theorem sum_sum_plaqCorners_le {n : ℕ} [NeZero n] {Q : Finset (Site n × Fin 4 × Fin 4)}
    (hQ : ∀ p ∈ Q, p.2.1 < p.2.2) {f : Site n → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ p ∈ Q, ∑ z ∈ plaqCorners p.1 p.2.1 p.2.2, f z ≤ 24 * ∑ x, f x := by
  classical
  have h₁ (x : Site n) (μ ν : Fin 4) : ∑ z ∈ plaqCorners x μ ν, f z ≤
      f x + f (x + unit n μ) + f (x + unit n ν) + f (x + (unit n μ + unit n ν)) := by
    have h (a : Site n) (s : Finset (Site n)) : ∑ z ∈ insert a s, f z ≤ f a + ∑ z ∈ s, f z := by
      by_cases ha : a ∈ s
      · rw [insert_eq_of_mem ha]
        exact le_add_of_nonneg_left (hf a)
      · rw [sum_insert ha]
    rw [plaqCorners, add_assoc x]
    refine (h _ _).trans ?_
    have h₃ := (h (x + unit n μ) {x + unit n ν, x + (unit n μ + unit n ν)}).trans
      (add_le_add_right (h _ _) _)
    rw [sum_singleton] at h₃
    linarith
  have h₂ (v : Site n) : ∑ x, f (x + v) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight v) f
  calc _ ≤ ∑ p ∈ univ.filter fun p : Site n × Fin 4 × Fin 4 ↦ p.2.1 < p.2.2,
        ∑ z ∈ plaqCorners p.1 p.2.1 p.2.2, f z :=
        sum_le_sum_of_subset_of_nonneg (fun p hp ↦ mem_filter.2 ⟨mem_univ p, hQ p hp⟩)
          fun _ _ _ ↦ sum_nonneg fun z _ ↦ hf z
    _ = ∑ q : Fin 4 × Fin 4 with q.1 < q.2, ∑ x, ∑ z ∈ plaqCorners x q.1 q.2, f z := by
        rw [sum_filter, Fintype.sum_prod_type, sum_comm]
        simp only [sum_filter]
        refine sum_congr rfl fun q _ ↦ ?_
        split_ifs <;> simp
    _ ≤ ∑ q : Fin 4 × Fin 4 with q.1 < q.2, 4 * ∑ x, f x := sum_le_sum fun q _ ↦ by
        refine (sum_le_sum fun x _ ↦ h₁ x q.1 q.2).trans_eq ?_
        rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, h₂, h₂, h₂]
        ring
    _ = _ := by
        rw [sum_const, show #{q : Fin 4 × Fin 4 | q.1 < q.2} = 6 by decide, nsmul_eq_mul]
        ring

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R)

/-- **A sum over `𝐁` as a sum over the sites** (Core, `def:determining-set`): the block of the point
`y` of `𝐁` of the layer `j` has `(a_j/a₀)⁴` sites. -/
theorem sum_comp_bc_mul (f : Site S.size → ℝ) :
    ∑ x, f (bc D.toDomSeq x) * (S.spacing 0 / S.spacing (D.toDomSeq.sc x)) ^ 4 =
      ∑ y ∈ detB D.toDomSeq, f y := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := bc D.toDomSeq) (t := detB D.toDomSeq)
    fun x _ ↦ mem_image_of_mem _ (mem_univ x)]
  refine sum_congr rfl fun y hy ↦ ?_
  have h : univ.filter (fun x ↦ bc D.toDomSeq x = y) = Blk D.toDomSeq (D.toDomSeq.sc y) y :=
    ext fun x ↦ by rw [mem_filter, D.mem_Blk_iff hy, and_iff_right (mem_univ x)]
  rw [sum_congr rfl fun x hx ↦ by
    rw [(mem_filter.1 hx).2, D.sc_eq_of_bc_eq (mem_filter.1 hx).2], sum_const, h, nsmul_eq_mul,
    mul_left_comm, D.card_Blk_mul_spacing_div_pow hy, mul_one]

/-- **The points of a subset of `𝐁`, counted by the sites of their blocks.** -/
theorem scaledSiteCount_filter_bc_mem {E : Finset (Site S.size)} (hE : E ⊆ detB D.toDomSeq) :
    D.scaledSiteCount {x | bc D.toDomSeq x ∈ E} = #E := by
  classical
  have h := D.sum_comp_bc_mul fun y ↦ if y ∈ E then 1 else 0
  rw [sum_boole, filter_mem_eq_inter, inter_eq_right.2 hE] at h
  rw [scaledSiteCount_eq_sum, sum_filter, ← h]
  exact sum_congr rfl fun x _ ↦ by split_ifs <;> simp

/-- **The centre of a cell of `T^{(i)}` whose scale is at most `i` is a point of `𝐁`** (Core,
`def:determining-set`), as the centre lies in every lattice `T^{(j)}`, `j ≤ i`. -/
theorem centre_mem_detB {i : ℕ} {hi : i ≤ S.k} {y : Site (S.cellNum i)}
    (hy : D.toDomSeq.sc ((S.cells i hi).centre y) ≤ i) :
    (S.cells i hi).centre y ∈ detB D.toDomSeq := by
  rw [mem_detB_iff_inLat]
  have h : InLat S.L i ((S.cells i hi).centre y) :=
    CubeGrid.inLat_centre (g := S.cells i hi) rfl y
  intro ν
  obtain ⟨m, hm⟩ := h ν
  obtain ⟨c, hc⟩ := Nat.pow_dvd_pow S.L hy
  exact ⟨c * m, by rw [hm, hc, D.toDomSeq_L]; push_cast; ring⟩

variable [NeZero R]

/-- **The unit of the layer of a plaquette against that of a corner**: the indices of the layers of
two corners differ by at most one, by separation (Core, `eq:separation`). -/
theorem spacing_div_plaqMinLayer_pow_le {p : Site S.size × Fin 4 × Fin 4} (hp : p.2.1 ≠ p.2.2)
    {z : Site S.size} (hz : z ∈ plaqCorners p.1 p.2.1 p.2.2) :
    (S.spacing 0 / S.spacing (D.plaqMinLayer p)) ^ 4 ≤
      (S.L : ℝ) ^ 4 * (S.spacing 0 / S.spacing (D.toDomSeq.sc z)) ^ 4 := by
  have hRM : 1 ≤ D.toDomSeq.RM := by
    rw [toDomSeq_RM]
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (NeZero.ne R) (pow_pos S.L_pos _).ne')
  obtain ⟨y, hy, hpy⟩ := exists_mem_eq_inf' ⟨p.1, mem_plaqCorners_self ..⟩ D.toDomSeq.sc
    (s := plaqCorners p.1 p.2.1 p.2.2)
  have h := S.spacing_monotone (D.toDomSeq.sc_le_succ_of_mem_plaqCorners hRM hp hy hz)
  rw [plaqMinLayer, hpy, ← mul_pow]
  refine pow_le_pow_left₀ (div_nonneg (S.spacing_pos _).le (S.spacing_pos _).le) ?_ 4
  rw [S.spacing_succ] at h
  rw [mul_div_assoc', div_le_div_iff₀ (S.spacing_pos _) (S.spacing_pos _)]
  nlinarith [S.spacing_pos 0]

/-- **The sum over the plaquettes far from a set of points of `𝐁`** (Core, `lem:summation`,
`prop:wilson-terms`, step (5b)). -/
theorem sum_abs_mul_exp_mul_plaqMinLayer_le {δ D₀ : ℝ} (hδ : 0 < δ)
    (hr : summationR1 S.L (1 / 2) δ ≤ R * (S.L : ℝ) ^ e)
    {Q : Finset (Site S.size × Fin 4 × Fin 4)} (hQ : ∀ p ∈ Q, p.2.1 < p.2.2)
    {w : Site S.size × Fin 4 × Fin 4 → ℝ} (hw : ∀ p ∈ Q, |w p| ≤ 1) {E : Finset (Site S.size)}
    (hE : E ⊆ detB D.toDomSeq) {d : Site S.size × Fin 4 × Fin 4 → ℝ}
    (hd : ∀ p ∈ Q, w p ≠ 0 → ∃ z ∈ plaqCorners p.1 p.2.1 p.2.2, ∃ y ∈ E,
      D.siteDist (bc D.toDomSeq z) y ≤ d p) (hD : ∀ p ∈ Q, w p ≠ 0 → D₀ ≤ d p) :
    ∑ p ∈ Q, |w p| * Real.exp (-(δ * d p)) *
        (S.spacing 0 / S.spacing (D.plaqMinLayer p)) ^ 4 ≤
      24 * (S.L : ℝ) ^ 4 * #E * summationC1 S.L (1 / 2) δ * Real.exp (-(δ / 2 * D₀)) := by
  classical
  set f : Site S.size → ℝ := fun z ↦
    (∑ y ∈ E, Real.exp (-(1 / 2 * δ * D.siteDist y (bc D.toDomSeq z)))) *
      (S.spacing 0 / S.spacing (D.toDomSeq.sc z)) ^ 4 with hf
  have hs (i : ℕ) : 0 ≤ S.spacing 0 / S.spacing i :=
    div_nonneg (S.spacing_pos _).le (S.spacing_pos _).le
  have hf₀ (z) : 0 ≤ f z := mul_nonneg (sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
    (pow_nonneg (hs _) _)
  have key : ∀ p ∈ Q, |w p| * Real.exp (-(δ * d p)) *
      (S.spacing 0 / S.spacing (D.plaqMinLayer p)) ^ 4 ≤
        Real.exp (-(δ / 2 * D₀)) * (S.L : ℝ) ^ 4 *
          ∑ z ∈ plaqCorners p.1 p.2.1 p.2.2, f z := fun p hp ↦ by
    by_cases hwp : w p = 0
    · rw [hwp, abs_zero, zero_mul, zero_mul]
      exact mul_nonneg (by positivity) (sum_nonneg fun z _ ↦ hf₀ z)
    obtain ⟨z, hz, y, hy, hzy⟩ := hd p hp hwp
    have hexp : Real.exp (-(δ * d p)) ≤ Real.exp (-(δ / 2 * D₀)) *
        ∑ y ∈ E, Real.exp (-(1 / 2 * δ * D.siteDist y (bc D.toDomSeq z))) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (single_le_sum
        (f := fun y ↦ Real.exp (-(1 / 2 * δ * D.siteDist y (bc D.toDomSeq z))))
        (fun _ _ ↦ (Real.exp_pos _).le) hy) (Real.exp_pos _).le)
      rw [← Real.exp_add, D.siteDist_comm y]
      exact Real.exp_le_exp.2 (by nlinarith [hD p hp hwp])
    have hsp := D.spacing_div_plaqMinLayer_pow_le (hQ p hp).ne hz
    calc _ ≤ 1 * (Real.exp (-(δ / 2 * D₀)) *
          ∑ y ∈ E, Real.exp (-(1 / 2 * δ * D.siteDist y (bc D.toDomSeq z)))) *
            ((S.L : ℝ) ^ 4 * (S.spacing 0 / S.spacing (D.toDomSeq.sc z)) ^ 4) := by
          gcongr
          exact hw p hp
      _ = Real.exp (-(δ / 2 * D₀)) * (S.L : ℝ) ^ 4 * f z := by rw [hf]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (single_le_sum (fun z _ ↦ hf₀ z) hz) (by positivity)
  calc _ ≤ ∑ p ∈ Q, Real.exp (-(δ / 2 * D₀)) * (S.L : ℝ) ^ 4 *
        ∑ z ∈ plaqCorners p.1 p.2.1 p.2.2, f z := sum_le_sum key
    _ ≤ Real.exp (-(δ / 2 * D₀)) * (S.L : ℝ) ^ 4 * (24 * ∑ x, f x) := by
        rw [← mul_sum]
        gcongr
        exact sum_sum_plaqCorners_le hQ hf₀
    _ = Real.exp (-(δ / 2 * D₀)) * (S.L : ℝ) ^ 4 * (24 * ∑ y ∈ E, ∑ x ∈ detB D.toDomSeq,
          Real.exp (-(1 / 2 * δ * D.siteDist y x))) := by
        rw [D.sum_comp_bc_mul fun x ↦ ∑ y ∈ E, Real.exp (-(1 / 2 * δ * D.siteDist y x)), sum_comm]
    _ ≤ Real.exp (-(δ / 2 * D₀)) * (S.L : ℝ) ^ 4 * (24 * ∑ _y ∈ E, summationC1 S.L (1 / 2) δ) := by
        gcongr with y hy
        exact D.sum_exp_siteDist_le one_half_pos hδ hr (hE hy)
    _ = _ := by
        rw [sum_const, nsmul_eq_mul]
        ring

end DomainSeq

end CoreLean.WilsonLoop
