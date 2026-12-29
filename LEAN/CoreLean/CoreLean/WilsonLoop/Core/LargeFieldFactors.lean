module

public import CoreLean.WilsonLoop.Core.AveragePlaquetteEnergy
public import CoreLean.WilsonLoop.Core.BlockBondFields
public import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.Ring.GeomSum

/-!
# The large-field factors — the action above a coarse plaquette and two fields on a coarse bond

The large-field factors of a step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, §14.6)
come from the failed tests of the new field: a failed plaquette test gives its factor through the
action of the background, which is not smaller than the action of its averages on the coarser
lattice up to a small error (`lem:coarse-plaquette-action`), and a failed test of the deviation
is read in the coordinates of the fluctuation, which need the two fields compared to agree up to
small errors on every bond of the two blocks of a coarse bond (`lem:block-bond-comparison`).
This file proves these two estimates of the geometry of the averages: the first from the energy
of the plaquettes of the averages (`Core/AveragePlaquetteEnergy.lean`), the second from the bounds
on one field of `Core/BlockBondFields.lean`.

## Main statements

* `CoreLean.WilsonLoop.Scales.half_sq_plaqDev_fieldAverage_sub_le_sum_sq`:
  `lem:coarse-plaquette-action`, `Σ_p |U(∂p) - 1|² ≥ ½ |M^j(U)(∂p') - 1|² - C_A α⁴`.
* `CoreLean.WilsonLoop.exists_norm_mul_inv_sub_one_le_of_stepAverage_eq`:
  `lem:block-bond-comparison`, `‖V(b) V̂(b)⁻¹ - 1‖ ≤ 4η' + 1400 L² η` on the bonds of `B¹(c)`.

## Implementation notes

* `lem:coarse-plaquette-action` is stated for the fields of the fine lattice `T^{(0)}` (the Core's
  `i = 0`, its use in `lem:plaquette-test-action`), as `prop:regular-averages`(ii) is in
  `Core/AveragePlaquettes.lean` (`plaqDev_fieldAverage_le_of_cells`), and for every union `W` of
  cells of `T^{(j)}` which contains the centres of the corners of `p'`: the Core's set of
  plaquettes is the one of the union of the four cells of these corners, and a larger union
  strengthens the hypothesis and enlarges the sum.  The sum is over the positive plaquettes
  `p_{μν}(x)`, `μ < ν` (`plaquettesIn`), each plaquette once.  The restriction to `i = 0` is a
  debt, the same as that of `prop:regular-averages`(ii): the Core states both for the fields of
  every `T^{(i)}`, `i < j`.
* `lem:block-bond-comparison` is stated for the Core's two transport rules (`def:transports`),
  `TransportRule.ax` and `TransportRule.mean`, equivalently the rules `TransportRule.ofRetained t`
  of upstream's names (`TransportRule.eq_ax_or_eq_mean_iff`): the abstract `TransportRule` does
  not say that a transport is a mean of holonomies of paths in the block, which the proof uses.
  It is proved from the two cases of the Core's bound on one field ("A bond" of its proof) of
  `Core/BlockBondFields.lean`, where the case of a bond in one block is proved and the case of a
  bond between the blocks is stated.
  The Core's "`1200 L² η` small enough for the means of `lem:group-mean`" is a number `η₀ > 0`
  which depends only on the group and on the radius `r_G` of its logarithm chosen for the
  averages (`hr`), not on the scales.  The fields are gauge fields on the whole torus
  `T^{(n)}`, read on the bonds of `B¹(c)` (`Scales.bondPts`); the Core's fields on `B¹_c` are their
  restrictions.

## References

* Core, `lem:coarse-plaquette-action`, `lem:block-bond-comparison`, `prop:regular-averages`,
  `def:transports`, `def:average`, `lem:group-mean`, `lem:axial-poincare`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace Scales

variable (S : Scales) (hr : G.IsLogRadius r)

/-- **The action above a coarse plaquette** (Core, `lem:coarse-plaquette-action`, with `i = 0`;
the Core's `i > 0` is a debt, as for `prop:regular-averages`(ii)):
let `j ≤ k`, `p'` a plaquette of `T^{(j)}`, `W` a union of cells of `T^{(j)}` which contains the
centres of the corners of `p'`, and `U` a field of the fine lattice whose plaquettes with corners
in `W` are at most `α (a₀/a_j)²`, with `α ≤ ½ c₂` (`prop:regular-averages`).  Then, with the sum
over the positive plaquettes with corners in `W`, `C₀ = 2²⁷ N` and `C_A = 81 C₀²`,
`Σ_p |U(∂p) - 1|² ≥ ½ |M^j(U)(∂p') - 1|² - C_A α⁴`.

The proof is the Core's: on the union `Δ` of the four cells of the corners of `p'`, the `ℓ²` norms
of the plaquettes of an orientation of `M^l(U)` grow by at most `|plaqSitesIn l| ^ {1/2} C₀ L⁴ α_l²`
from one order to the next (`Scales.sqrt_sum_sq_plaqDev_fieldAverage_le_add`), with at most
`4 L^{4(j-l)}` plaquettes at the order `l` (`Scales.sqrt_card_plaqSitesIn_unionSites_le`); these
errors sum to at most `9 C₀ α²` (`eight_mul_sum_range_pow_succ_le`). -/
theorem half_sq_plaqDev_fieldAverage_sub_le_sum_sq [NeZero N] {j : ℕ} (hj : j ≤ S.k)
    {W : Finset (Site S.size)} (hW : (S.cells j hj).IsUnion W)
    (p' : Site (S.cellNum j) × Fin 4 × Fin 4) (hp' : DomainSeq.plaqCornerSites j hj p' ⊆ W)
    {U : GField G S.size} {α : ℝ} (hα : α ≤ regAvgSmallConst G r S.L / 2)
    (hU : ∀ x ν ρ, plaqCorners x ν ρ ⊆ W →
      (plaqDev U (x, ν, ρ) : ℝ) ≤ α * (S.spacing 0 / S.spacing j) ^ 2) :
    (plaqDev (fieldAverage S hr j hj U) p' : ℝ) ^ 2 / 2 - 81 * (2 ^ 27 * N) ^ 2 * α ^ 4 ≤
      ∑ p ∈ plaquettesIn W, (plaqDev U p : ℝ) ^ 2 := by
  have hsum0 : 0 ≤ ∑ p ∈ plaquettesIn W, (plaqDev U p : ℝ) ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hC₀ : (0 : ℝ) < 2 ^ 27 * N := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
    positivity
  -- A negative `α` is the case `α = 0`, with a larger error.
  wlog hα0 : 0 ≤ α generalizing α
  · have hc₂ := regAvgSmallConst_pos G hr.pos S.L_pos
    have H := this (α := 0) (by linarith) (fun x ν ρ hx ↦ (hU x ν ρ hx).trans
      (by nlinarith [sq_nonneg (S.spacing 0 / S.spacing j)])) le_rfl
    nlinarith [pow_nonneg (sq_nonneg α) 2]
  obtain ⟨y', μ, ν⟩ := p'
  rcases eq_or_ne μ ν with rfl | hμν
  · have h0 : (plaqDev (fieldAverage S hr j hj U) (y', μ, μ) : ℝ) = 0 := by
      simp only [coe_plaqDev, LatticePaths.plaq_self, Units.val_one, sub_self,
        CoreLean.SupportCont.hs_zero]
    rw [h0]
    nlinarith [pow_nonneg (sq_nonneg α) 2]
  -- The union `Δ` of the four cells of `T^{(j)}` of the corners of `p'`, in `W`.
  set g := S.cells j hj
  set X : Finset g.Idx := (DomainSeq.plaqCornerSites j hj (y', μ, ν)).image g.cubeOf with hX
  set Δ := g.unionSites X with hΔ_def
  have hΔW : Δ ⊆ W := fun z hz ↦ by
    obtain ⟨w, hw, hwz⟩ := mem_image.1 (CubeGrid.mem_unionSites.1 hz)
    rw [hW.mem_iff_centre, ← hwz, ← hW.mem_iff_centre]
    exact hp' hw
  have hΔ : g.IsUnion Δ := CubeGrid.isUnion_unionSites X
  have hp'Δ : DomainSeq.plaqCornerSites j hj (y', μ, ν) ⊆ Δ := fun z hz ↦
    CubeGrid.mem_unionSites.2 (mem_image_of_mem _ hz)
  have hcardX : #X ≤ 4 := card_image_le.trans card_le_four
  -- The bound `ε = α (a₀/a_j)²` of the fine plaquettes in `Δ`, with `ε L^{2j} = α`.
  set ε := α * (S.spacing 0 / S.spacing j) ^ 2 with hε_def
  set t : ℝ := (S.L : ℝ) ^ 2 with ht_def
  have hεj : ε * t ^ j = α := S.mul_spacing_zero_div_sq_mul_pow α j
  have hε0 : 0 ≤ ε := by positivity
  have ht : 9 ≤ t := by
    have : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
    nlinarith
  have hc₂ := regAvgSmallConst_pos G hr.pos S.L_pos
  set C₀ : ℝ := 2 ^ 27 * N with hC₀_def
  -- The errors of the steps, `8 C₀ ε² L^{2(j + i + 1)}`.
  have hc : ∀ i (hi : i + 1 ≤ j), √(#(S.plaqSitesIn (i + 1) (by omega) Δ μ ν) : ℝ) *
      (C₀ * (S.L : ℝ) ^ 4 * (2 * (ε * t ^ i)) ^ 2) ≤ 8 * C₀ * ε ^ 2 * t ^ (j + i + 1) := by
    intro i hi
    have hsq := S.sqrt_card_plaqSitesIn_unionSites_le hj hcardX hi μ ν
    calc _ ≤ 2 * t ^ (j - (i + 1)) * (C₀ * (S.L : ℝ) ^ 4 * (2 * (ε * t ^ i)) ^ 2) := by gcongr
      _ = 8 * C₀ * ε ^ 2 * t ^ (j + i + 1) := by
        obtain ⟨m, rfl⟩ : ∃ m, j = i + 1 + m := ⟨j - (i + 1), by omega⟩
        rw [show i + 1 + m - (i + 1) = m by omega,
          show (S.L : ℝ) ^ 4 = t ^ 2 by rw [ht_def]; ring]
        ring
  have hchain := S.sqrt_sum_sq_plaqDev_fieldAverage_le_add hr hj hΔ hε0 (by
      rw [hεj]
      linarith) (fun x ν ρ hx ↦ hU x ν ρ (hx.trans hΔW)) μ ν hc j le_rfl
  -- The sum of the errors is at most `9 C₀ ε² L^{4j} = 9 C₀ α²`.
  have hT0 : 0 ≤ ∑ i ∈ range j, 8 * C₀ * ε ^ 2 * t ^ (j + i + 1) :=
    sum_nonneg fun _ _ ↦ by positivity
  have hT : ∑ i ∈ range j, 8 * C₀ * ε ^ 2 * t ^ (j + i + 1) ≤ 9 * C₀ * α ^ 2 := by
    calc ∑ i ∈ range j, 8 * C₀ * ε ^ 2 * t ^ (j + i + 1)
        = C₀ * ε ^ 2 * t ^ j * (8 * ∑ i ∈ range j, t ^ (i + 1)) := by
          rw [mul_sum, mul_sum]
          exact sum_congr rfl fun i _ ↦ by ring
      _ ≤ C₀ * ε ^ 2 * t ^ j * (9 * t ^ j) :=
          mul_le_mul_of_nonneg_left (eight_mul_sum_range_pow_succ_le ht j) (by positivity)
      _ = 9 * C₀ * α ^ 2 := by rw [← hεj]; ring
  set T := ∑ i ∈ range j, 8 * C₀ * ε ^ 2 * t ^ (j + i + 1)
  -- `|M^j(U)(∂p') - 1|` is one of the terms at the order `j`.
  set d := (plaqDev (fieldAverage S hr j hj U) (y', μ, ν) : ℝ)
  have hd : d ≤ √(∑ y ∈ S.plaqSitesIn j hj Δ μ ν,
      (plaqDev (fieldAverage S hr j hj U) (y, μ, ν) : ℝ) ^ 2) :=
    Real.le_sqrt_of_sq_le (single_le_sum (f := fun y ↦
      (plaqDev (fieldAverage S hr j hj U) (y, μ, ν) : ℝ) ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Scales.mem_plaqSitesIn.2 hp'Δ))
  -- The fine plaquettes of the orientation `(μ, ν)` in `Δ` are positive plaquettes in `W`.
  set s₀ := ∑ x ∈ univ.filter (fun x ↦ plaqCorners x μ ν ⊆ Δ), (plaqDev U (x, μ, ν) : ℝ) ^ 2
  have hs₀ : s₀ ≤ ∑ p ∈ plaquettesIn W, (plaqDev U p : ℝ) ^ 2 :=
    (sum_filter_plaqCorners_le_sum_plaquettesIn U Δ hμν (fun t ↦ (t : ℝ) ^ 2)
      fun _ ↦ sq_nonneg _).trans
      (sum_le_sum_of_subset_of_nonneg (plaquettesIn_mono hΔW) fun _ _ _ ↦ sq_nonneg _)
  have hs₀0 : 0 ≤ s₀ := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hdT : d ≤ √s₀ + T := hd.trans hchain
  have hd0 : 0 ≤ d := NNReal.coe_nonneg _
  have hsq : d ^ 2 ≤ 2 * s₀ + 2 * T ^ 2 := by
    have h1 : d ^ 2 ≤ (√s₀ + T) ^ 2 := pow_le_pow_left₀ hd0 hdT 2
    have h2 : (√s₀) ^ 2 = s₀ := Real.sq_sqrt hs₀0
    nlinarith [sq_nonneg (√s₀ - T)]
  have hT2 : T ^ 2 ≤ 81 * C₀ ^ 2 * α ^ 4 := by
    calc T ^ 2 ≤ (9 * C₀ * α ^ 2) ^ 2 := pow_le_pow_left₀ hT0 hT 2
      _ = 81 * C₀ ^ 2 * α ^ 4 := by ring
  linarith

end Scales

variable (hr : G.IsLogRadius r)

/-- **Two fields with the same average on a coarse bond** (Core, `lem:block-bond-comparison`):
there is a number `η₀ > 0`, which depends only on the group and on the radius `r_G` of its
logarithm (`hr`, which the averages use), with the following property.  Let
`𝔱` be one of the Core's transport rules `ax`, `m` (`def:transports`,
`TransportRule.eq_ax_or_eq_mean_iff`), `c` a bond of `T^{(n+1)}`, and `V`, `V'` (the Core's `V̂`)
gauge fields on `T^{(n)}` with the same average `M(V)(c) = M(V')(c)` on `c`, whose plaquettes in
the two blocks `B¹(c)` are at most `η` in the operator norm and whose transports from the centres
of the two blocks to their points are within `η'` of `1`.  If `1200 L² η ≤ η₀`, then
`‖V(b) V'(b)⁻¹ - 1‖ ≤ 4η' + 1400 L² η` on the bonds `b` of `B¹(c)`.

The proof is the Core's last step: a bond of `B¹(c)` lies in one block or runs from the block of
`c₋` to that of `c₊` (`Scales.parent_add_unit_eq_or_of_mem_bondPts`); each field is within
`2η' + 564 L² η` of `R = 1`, respectively of `R = M(V)(c) = M(V')(c)`, there
(`exists_norm_sub_one_le_of_parent_eq` on the block of the end, which gives `2η' + 420 L² η`,
`exists_norm_sub_stepAverage_le_of_parent_eq`), and
`‖V(b) V'(b)⁻¹ - 1‖ = ‖V(b) - V'(b)‖ ≤ 4η' + 1128 L² η`. -/
theorem exists_norm_mul_inv_sub_one_le_of_stepAverage_eq (hG : G.LieInput) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ (S : Scales) (𝔱 : TransportRule G S),
      (𝔱 = TransportRule.ax G S ∨ 𝔱 = TransportRule.mean S hr hG) →
      ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (c : Fin 4 × Site (S.cellNum (n + 1)))
        (V V' : GField G (S.cellNum n)) (η η' : ℝ), 1200 * (S.L : ℝ) ^ 2 * η ≤ η₀ →
      stepAverage S hr n hn V c.1 c.2 = stepAverage S hr n hn V' c.1 c.2 →
      (∀ p ∈ plaquettesIn (S.bondPts hn c),
        ‖((plaq V.toConfig p.2.1 p.2.2 p.1 : GLN) : Mat) - 1‖ ≤ η) →
      (∀ p ∈ plaquettesIn (S.bondPts hn c),
        ‖((plaq V'.toConfig p.2.1 p.2.2 p.1 : GLN) : Mat) - 1‖ ≤ η) →
      (∀ z ∈ S.bondPts hn c, ‖(((𝔱.transport n hn V z : G.carrier) : GLN) : Mat) - 1‖ ≤ η') →
      (∀ z ∈ S.bondPts hn c, ‖(((𝔱.transport n hn V' z : G.carrier) : GLN) : Mat) - 1‖ ≤ η') →
      ∀ (μ : Fin 4) (x : Site (S.cellNum n)), x ∈ S.bondPts hn c →
        x + unit _ μ ∈ S.bondPts hn c →
        ‖(((V μ x * (V' μ x)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ 4 * η' + 1400 * S.L ^ 2 * η := by
  obtain ⟨η₁, hη₁, H₁⟩ := exists_norm_sub_one_le_of_parent_eq hr hG
  obtain ⟨η₂, hη₂, H₂⟩ := exists_norm_sub_stepAverage_le_of_parent_eq hr hG
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂,
    fun S 𝔱 h𝔱 n hn c V V' η η' hη hM hP hP' hT hT' μ x hx hx' ↦ ?_⟩
  have hη₁' := hη.trans (min_le_left _ _)
  have hη₂' := hη.trans (min_le_right _ _)
  obtain ⟨p, hp⟩ := S.plaquettesIn_blockPts_nonempty hn c.2
  have hη0 : 0 ≤ η :=
    (norm_nonneg _).trans (hP p (plaquettesIn_mono (S.blockPts_subset_bondPts (.inl rfl)) hp))
  -- `‖V(b) V'(b)⁻¹ - 1‖ = ‖V(b) - V'(b)‖`, and both are within `2η' + 564 L² η` of one `R`
  rw [Subgroup.coe_mul, Subgroup.coe_inv,
    LatticeKappa.norm_mul_inv_sub_one'' (G.unitary _ (Subtype.prop _))]
  have key : ∀ R : Mat, ‖(((V μ x : G.carrier) : GLN) : Mat) - R‖ ≤ 2 * η' + 564 * S.L ^ 2 * η →
      ‖(((V' μ x : G.carrier) : GLN) : Mat) - R‖ ≤ 2 * η' + 564 * S.L ^ 2 * η →
      ‖(((V μ x : G.carrier) : GLN) : Mat) - (((V' μ x : G.carrier) : GLN) : Mat)‖ ≤
        4 * η' + 1400 * S.L ^ 2 * η := fun R h h' ↦ by
    rw [← sub_sub_sub_cancel_right _ _ R]
    refine (norm_sub_le _ _).trans ?_
    have : 0 ≤ (S.L : ℝ) ^ 2 * η := by positivity
    linarith
  rcases S.parent_add_unit_eq_or_of_mem_bondPts hn hx hx' with h | ⟨rfl, h₁, h₂⟩
  · -- a bond in the block of an end `y` of `c`
    have hy := S.blockPts_subset_bondPts (hn := hn) (y := CubeGrid.parent (S.cells n (by omega))
      (S.cells (n + 1) hn) x) (Scales.mem_bondPts.1 hx)
    have hL : 0 ≤ (S.L : ℝ) ^ 2 * η := by positivity
    have one : ∀ W : GField G (S.cellNum n),
        (∀ p ∈ plaquettesIn (S.bondPts hn c),
          ‖((plaq W.toConfig p.2.1 p.2.2 p.1 : GLN) : Mat) - 1‖ ≤ η) →
        (∀ z ∈ S.bondPts hn c,
          ‖(((𝔱.transport n hn W z : G.carrier) : GLN) : Mat) - 1‖ ≤ η') →
        ‖(((W μ x : G.carrier) : GLN) : Mat) - 1‖ ≤ 2 * η' + 564 * S.L ^ 2 * η :=
      fun W hWP hWT ↦ (H₁ S 𝔱 h𝔱 n hn _ W η η' hη₁' (fun p hp ↦ hWP p (plaquettesIn_mono hy hp))
        (fun z hz ↦ hWT z (hy hz)) μ x rfl h).trans (by linarith)
    exact key 1 (one V hP hT) (one V' hP' hT')
  · refine key _ (H₂ S 𝔱 h𝔱 n hn c V η η' hη₂' hP hT x h₁ h₂) ?_
    rw [hM]
    exact H₂ S 𝔱 h𝔱 n hn c V' η η' hη₂' hP' hT' x h₁ h₂

end WilsonLoop

end CoreLean
