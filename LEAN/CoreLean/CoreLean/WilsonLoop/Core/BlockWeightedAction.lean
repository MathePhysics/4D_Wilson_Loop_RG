module

public import CoreLean.WilsonLoop.Core.OldRegionAction
public import CoreLean.WilsonLoop.Core.SequenceSpacingDistance
public import CoreLean.WilsonLoop.Core.SmallerSupport

/-!
# The action under a move, block by block, and sums over the blocks of a sequence

The blocks `Δ(y)`, `y ∈ 𝐁`, of a sequence of domains (upstream's `SmallFieldBlocks.Blk`, the
cells of the layers) partition the torus.  When a move `e^{ia₀𝓗}` of a configuration is small in
the units of the layer of each block, `a_j ‖𝓗‖ + a_j² ‖∇𝓗‖ ≤ h(y)` on `Δ(y)`, and the plaquettes
of the configuration are at most `α (a₀/a_j)²` there, `lem:weighted-action` bounds the change of
the action of the plaquettes based in the blocks of a set `Y ⊆ 𝐁` by
`360 ∑_{y ∈ Y} h(y) (√𝗇 α + 20 h(y))`: a block of the scale `j` has `(a_j/a₀)⁴` sites, which the
factor `(a₀/a_j)⁴` of the lemma cancels.  The bounds `h(y)` of the Core are sums of exponentials
of the weighted distance to a set of points of `𝐁` (Core, `thm:background-field`(iv)), and
`eq:summation` bounds their sums.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.norm_weightedAction_expMul_sub_le_blocks`: the change of the action
  of the plaquettes based in the blocks of `Y ⊆ 𝐁` under a move.
* `CoreLean.WilsonLoop.DomainSeq.sum_exp_neg_siteDist_centre_le`: at a point of `𝐁`,
  `∑_{b ∈ B} e^{-δ d(y, b₋)} ≤ 4 c₁(½, δ)` for a set `B` of bonds of `T^{(n)}` whose first ends are
  points of `𝐁`.
* `CoreLean.WilsonLoop.DomainSeq.sum_sum_exp_neg_siteDist_le`: the sum over points of `𝐁` at the
  weighted distance at least `ρ` from points `z_i ∈ 𝐁`:
  `∑_y ∑_i e^{-δ d(y, z_i)} ≤ #I c₁(½, δ) e^{-½δρ}`.

## References

* Core, `lem:weighted-action`, `thm:background-field`(iv), `eq:summation`, the proof of
  `lem:deviation-test-action` ("The plaquettes outside `N`").
-/

@[expose] public section

open Finset CoreLean.SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R)

/-! ### The blocks of a sequence -/

/-- **A site lies in the block of `y ∈ 𝐁` if and only if `y` is its block centre.** -/
theorem mem_Blk_iff {y x : Site S.size} (hy : y ∈ detB D.toDomSeq) :
    x ∈ Blk D.toDomSeq (D.toDomSeq.sc y) y ↔ bc D.toDomSeq x = y := by
  obtain ⟨x', -, rfl⟩ := mem_image.1 hy
  rw [fiber_eq D.toDomSeq x' x, Blk, mem_filter]
  simp

/-- The block centre of a site has the scale of the site. -/
theorem sc_eq_of_bc_eq {y x : Site S.size} (h : bc D.toDomSeq x = y) :
    D.toDomSeq.sc x = D.toDomSeq.sc y := by
  rw [← h, sc_bc]

/-- **A block of the scale `j` has `(a_j/a₀)⁴` sites**: `#Δ(y) (a₀/a_j)⁴ = 1`. -/
theorem card_Blk_mul_spacing_div_pow {y : Site S.size} (hy : y ∈ detB D.toDomSeq) :
    (#(Blk D.toDomSeq (D.toDomSeq.sc y) y) : ℝ) *
      (S.spacing 0 / S.spacing (D.toDomSeq.sc y)) ^ 4 = 1 := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  have hsp : S.spacing 0 / S.spacing (D.toDomSeq.sc y) = ((S.L : ℝ) ^ D.toDomSeq.sc y)⁻¹ := by
    rw [Scales.spacing_div_spacing]
    simp
  rw [card_Blk _ hy, hsp, toDomSeq_L]
  push_cast
  field_simp
  ring

variable {N : ℕ} {G : GaugeGroup N}

/-- **The change of the action of the plaquettes based in a union of blocks under a move** (Core,
`lem:weighted-action` with the weight `1` and the function `1` in the place of its cut-off,
integrated over `[0, 1]`, on each block `Δ(y)` with the spacing of its scale; the proof of
`lem:deviation-test-action`, "The plaquettes outside `N`").  Let `Y` be a set of points of `𝐁`.
If the plaquettes of the gauge field `U` based in `Δ(y)` are at most `α (a₀/a_j)²`, `j` the scale
of `y`, and `a_j ‖𝓗‖ + a_j² ‖∇_U 𝓗‖ ≤ h(y)` on `Δ(y)`, with `√𝗇 α ≤ 1/512` and `2 h(y) ≤ 1/512`,
then the action of the plaquettes based in the blocks of `Y` changes under `e^{ia₀𝓗}` by at most
`360 ∑_{y ∈ Y} h(y) (√𝗇 α + 20 h(y))`. -/
theorem norm_weightedAction_expMul_sub_le_blocks [NeZero N] {U : Config N S.size}
    (hU : LatticeKappa.IsGField G U) {Y : Finset (Site S.size)} (hY : Y ⊆ detB D.toDomSeq)
    {H : Form1 N S.size} {α : ℝ} {h : Site S.size → ℝ} (hα : 0 ≤ α)
    (hsm : Real.sqrt N * α ≤ 1 / 512) (hh : ∀ y ∈ Y, 0 ≤ h y)
    (hhs : ∀ y ∈ Y, 2 * h y ≤ 1 / 512)
    (hP : ∀ x, bc D.toDomSeq x ∈ Y → ∀ μ ν, μ ≠ ν →
      hs (((plaq U μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
        α * (S.spacing 0 / S.spacing (D.toDomSeq.sc x)) ^ 2)
    (hH : ∀ x, bc D.toDomSeq x ∈ Y → ∀ μ ν,
      S.spacing (D.toDomSeq.sc x) * ‖H μ x‖ +
        S.spacing (D.toDomSeq.sc x) ^ 2 * ‖Dfw (S.spacing 0 : ℂ) U ν (H μ) x‖ ≤
        h (bc D.toDomSeq x)) :
    ‖weightedAction (((univ.filter fun x ↦ bc D.toDomSeq x ∈ Y : Finset (Site S.size)) :
          Set (Site S.size)).indicator 1) (expMul (S.spacing 0 : ℂ) H U) -
      weightedAction (((univ.filter fun x ↦ bc D.toDomSeq x ∈ Y : Finset (Site S.size)) :
          Set (Site S.size)).indicator 1) U‖ ≤
      360 * ∑ y ∈ Y, h y * (Real.sqrt N * α + 20 * h y) := by
  classical
  set X : Finset (Site S.size) := univ.filter fun x ↦ bc D.toDomSeq x ∈ Y
  have hmem : ∀ y ∈ Y, ∀ x ∈ Blk D.toDomSeq (D.toDomSeq.sc y) y,
      bc D.toDomSeq x = y ∧ D.toDomSeq.sc x = D.toDomSeq.sc y := fun y hy x hx ↦
    ⟨(D.mem_Blk_iff (hY hy)).1 hx, D.sc_eq_of_bc_eq ((D.mem_Blk_iff (hY hy)).1 hx)⟩
  refine (norm_weightedAction_expMul_sub_le_sum hU Y
    (fun y ↦ Blk D.toDomSeq (D.toDomSeq.sc y) y) (fun y hy y' hy' hne ↦ ?_)
    (w₀ := fun _ ↦ 1) (a := fun y ↦ S.spacing (D.toDomSeq.sc y)) (h := h)
    (fun _ _ ↦ zero_le_one) (fun y hy x hx ↦ ?_) (fun x hx ↦ ?_) (S.spacing_pos 0)
    (fun y _ ↦ S.spacing_monotone (Nat.zero_le _)) hh hα hsm hhs
    (fun y hy x hx ↦ ?_) (fun y hy x hx ↦ ?_)).trans_eq ?_
  · refine disjoint_left.2 fun x hx hx' ↦ hne ?_
    rw [← (hmem y hy x hx).1, (hmem y' hy' x hx').1]
  · rw [Set.indicator_of_mem (mem_coe.2 (mem_filter.2 ⟨mem_univ _, (hmem y hy x hx).1 ▸ hy⟩))]
    simp
  · refine Set.indicator_of_notMem (fun hxX ↦ hx ?_) _
    have hb := (mem_filter.1 (mem_coe.1 hxX)).2
    exact mem_biUnion.2 ⟨_, hb, (D.mem_Blk_iff (hY hb)).2 rfl⟩
  · obtain ⟨hb, hsc⟩ := hmem y hy x hx
    rw [← hsc]
    exact hP x (hb ▸ hy)
  · obtain ⟨hb, hsc⟩ := hmem y hy x hx
    intro μ ν
    rw [← hsc, ← hb]
    exact hH x (hb ▸ hy) μ ν
  · rw [mul_sum]
    refine sum_congr rfl fun y hy ↦ ?_
    have := D.card_Blk_mul_spacing_div_pow (hY hy)
    calc _ = 360 * ((#(Blk D.toDomSeq (D.toDomSeq.sc y) y) : ℝ) *
          (S.spacing 0 / S.spacing (D.toDomSeq.sc y)) ^ 4) * h y *
          (Real.sqrt N * α + 20 * h y) := by ring
      _ = _ := by rw [this]; ring

/-! ### Sums over the points of `𝐁` -/

variable [NeZero R]

/-- **The sum of `e^{-δ d(y, b₋)}` over a set of bonds** (Core, the proof of
`lem:deviation-test-action`: `h(y) ≤ 4 B₆ c₁(½, δ₂) b_⋆`): for a set `B` of bonds of `T^{(n)}`
whose first ends are points of `𝐁`, and a point `y` of `𝐁`,
`∑_{b ∈ B} e^{-δ d(y, b₋)} ≤ 4 c₁(½, δ)`: a point is the first end of at most four of the bonds,
`e^{-δ d} ≤ e^{-½ δ d}`, and `eq:summation` applies when `r₁(½, δ) ≤ R M`. -/
theorem sum_exp_neg_siteDist_centre_le {δ : ℝ} (hδ : 0 < δ)
    (hr : summationR1 S.L (1 / 2) δ ≤ R * (S.L : ℝ) ^ e) {n : ℕ} (hn : n ≤ S.k)
    {B : Finset (Fin 4 × Site (S.cellNum n))}
    (hB : ∀ b ∈ B, (S.cells n hn).centre b.2 ∈ detB D.toDomSeq) {y : Site S.size}
    (hy : y ∈ detB D.toDomSeq) :
    ∑ b ∈ B, Real.exp (-(δ * D.siteDist y ((S.cells n hn).centre b.2))) ≤
      4 * summationC1 S.L (1 / 2) δ := by
  classical
  set f : Site S.size → ℝ := fun z ↦ Real.exp (-(1 / 2 * δ * D.siteDist y z))
  have hf : ∀ z, 0 ≤ f z := fun z ↦ (Real.exp_pos _).le
  set c : Site (S.cellNum n) → Site S.size := fun x ↦ (S.cells n hn).centre x
  have hc : Function.Injective c := fun _ _ h ↦ CubeGrid.centre_injective h
  set T := B.image Prod.snd
  have hle : ∀ b ∈ B, Real.exp (-(δ * D.siteDist y ((S.cells n hn).centre b.2))) ≤ f (c b.2) :=
    fun b _ ↦ by
      have := D.siteDist_nonneg y ((S.cells n hn).centre b.2)
      exact Real.exp_le_exp.2 (by nlinarith)
  -- a point is the first end of at most four bonds
  have hfib : ∀ x ∈ T, ∑ b ∈ B with b.2 = x, f (c b.2) ≤ 4 * f (c x) := fun x _ ↦ by
    rw [sum_congr rfl fun b hb ↦ by rw [(mem_filter.1 hb).2], sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hf _)
    · have : B.filter (·.2 = x) ⊆ (univ : Finset (Fin 4)).image fun μ ↦ (μ, x) := fun b hb ↦
        mem_image.2 ⟨b.1, mem_univ _, Prod.ext rfl (mem_filter.1 hb).2.symm⟩
      exact_mod_cast (card_le_card this).trans (card_image_le.trans (by simp))
  calc _ ≤ ∑ b ∈ B, f (c b.2) := sum_le_sum hle
    _ = ∑ x ∈ T, ∑ b ∈ B with b.2 = x, f (c b.2) :=
        (sum_fiberwise_of_maps_to (fun b hb ↦ mem_image_of_mem _ hb) _).symm
    _ ≤ ∑ x ∈ T, 4 * f (c x) := sum_le_sum hfib
    _ = 4 * ∑ z ∈ T.image c, f z := by rw [sum_image fun _ _ _ _ h ↦ hc h, mul_sum]
    _ ≤ 4 * ∑ z ∈ detB D.toDomSeq, f z := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (fun z hz ↦ ?_)
          fun _ _ _ ↦ hf _) zero_le_four
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
        obtain ⟨b, hb, rfl⟩ := mem_image.1 hx
        exact hB b hb
    _ ≤ 4 * summationC1 S.L (1 / 2) δ :=
        mul_le_mul_of_nonneg_left (D.sum_exp_siteDist_le one_half_pos hδ hr hy) zero_le_four

/-- **The sum over the points of `𝐁` far from a set of points** (Core, the proof of
`lem:deviation-test-action`: "by `eq:summation` the sum of `h(y)` over these cells is at most
`B₆ b_⋆ N_𝒪 c₁(½, δ₂) e^{-½δ₂ r_𝖰}`"): if every point of `Y ⊆ 𝐁` lies at the weighted distance
at least `ρ` from the points `z_i ∈ 𝐁`, `i ∈ I`, then
`∑_{y ∈ Y} ∑_{i ∈ I} e^{-δ d(y, z_i)} ≤ #I c₁(½, δ) e^{-½δρ}`: half of the decay gives the factor
`e^{-½δρ}` and the other half the sum of `eq:summation`. -/
theorem sum_sum_exp_neg_siteDist_le {δ ρ : ℝ} (hδ : 0 < δ)
    (hr : summationR1 S.L (1 / 2) δ ≤ R * (S.L : ℝ) ^ e) {Y : Finset (Site S.size)}
    (hY : Y ⊆ detB D.toDomSeq) {ι : Type*} (s : Finset ι) (z : ι → Site S.size)
    (hz : ∀ i ∈ s, z i ∈ detB D.toDomSeq) (hfar : ∀ y ∈ Y, ∀ i ∈ s, ρ ≤ D.siteDist y (z i)) :
    ∑ y ∈ Y, ∑ i ∈ s, Real.exp (-(δ * D.siteDist y (z i))) ≤
      #s * summationC1 S.L (1 / 2) δ * Real.exp (-(δ / 2 * ρ)) := by
  rw [sum_comm, card_eq_sum_ones, Nat.cast_sum, sum_mul, sum_mul]
  refine sum_le_sum fun i hi ↦ ?_
  calc _ ≤ ∑ y ∈ Y, Real.exp (-(δ / 2 * ρ)) * Real.exp (-(1 / 2 * δ * D.siteDist (z i) y)) :=
        sum_le_sum fun y hy ↦ by
          rw [← Real.exp_add, D.siteDist_comm (z i)]
          exact Real.exp_le_exp.2 (by nlinarith [hfar y hy i hi])
    _ ≤ ∑ y ∈ detB D.toDomSeq,
          Real.exp (-(δ / 2 * ρ)) * Real.exp (-(1 / 2 * δ * D.siteDist (z i) y)) :=
        sum_le_sum_of_subset_of_nonneg hY fun _ _ _ ↦ by positivity
    _ ≤ _ := by
        rw [← mul_sum, Nat.cast_one, one_mul, mul_comm]
        gcongr
        exact D.sum_exp_siteDist_le one_half_pos hδ hr (hz i hi)

end DomainSeq

end WilsonLoop

end CoreLean
