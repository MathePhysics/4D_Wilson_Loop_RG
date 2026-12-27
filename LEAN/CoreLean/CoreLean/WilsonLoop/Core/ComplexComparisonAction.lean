module

public import CoreLean.WilsonLoop.Core.ComparisonAction
public import CoreLean.WilsonLoop.Core.ComplexComparisonRegion
public import CoreLean.WilsonLoop.Core.LabelDataOrdersAction
public import CoreLean.WilsonLoop.Core.LayerMove
public import CoreLean.WilsonLoop.Core.StepWordExpansion

/-!
# The action along a complex move, layer by layer

Let `U'` be a configuration at complex data which is a move of a gauge field `V`
(`IsComplexComparisonMove`, `prop:comparison`(ii)).  The change of a weighted action from `V` to
`U'` is at most a sum over the base points of the plaquettes of the bounds of `lem:weighted-action`,
where the size of the form of the move, that of the plaquettes of `V` and the unit may all depend on
the point.  By `eq:comparison` the size of the form at a point is given by the growth of the rows
seen from there (`HasComparisonBounds.size_le_of_rowGrowthLE`).

In `prop:wilson-local-complex` this bounds the change of the action on the plaquettes for which the
real configuration has the bounds of the tests, and the term with the coupling `g''⁻² - g_n⁻²`.
`IsMovedConfig.norm_plaquetteActionOn_sub_le` is the version with one size for all the points.

## Main statements

* `CoreLean.WilsonLoop.norm_plaquetteActionOn_expMul_add_sub_le`: the change of a weighted action
  under a change of the form, with bounds which depend on the base points.
* `CoreLean.WilsonLoop.IsFormMove.norm_plaquetteActionOn_sub_le`: the change of the action along a
  move with given sizes of its form at the plaquettes.  Its cases are
  `CoreLean.WilsonLoop.IsComplexComparisonMove.norm_plaquetteActionOn_sub_le`, from the base of a
  complex move of `prop:comparison` to the moved configuration, and
  `CoreLean.WilsonLoop.DomainSeq.IsSmoothLayerMove.norm_plaquetteActionOn_sub_le`, for the moves of
  `lem:wilson-configurations`.
* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.exists_norm_plaquetteActionOn_one_sub_le`:
  Step A at one stage: the change of the action of the plaquettes in a neighbourhood of a region on
  which the complex rows vanish, with no bound for the plaquettes which meet the region.

## References

* Core, `lem:weighted-action`, `cor:moved-plaquette`, `prop:comparison`(ii),
  `prop:wilson-local-complex` (Steps A and B).
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open MovedPlaquette LatticePaths Lattices WalkFamilies SequenceIndex RetainedVariational
  _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N}

/-- The bounds of the form `0`. -/
theorem IsPlaquetteFormBound.zero {n : ℕ} {U : Config N n} {η a ρ : ℝ} (hρ : 0 ≤ ρ) (μ ν : Fin 4)
    (x : Site n) : IsPlaquetteFormBound U 0 η a ρ μ ν x := by
  constructor <;> simp [Dfw, Ad, hρ]

/-- **The change of a weighted action under a change of the form** (Core, `lem:weighted-action`,
with the numbers of the layers): let `U` be a gauge field and `|ζ| ≤ ω_x` a weight on the plaquettes
in `Y` based at `x` which vanishes unless `x` lies in `Q`.  Let the plaquettes `p` of nonzero weight
have `|U(∂p) - 1| ≤ α_x (η/a_x)²` at the base point `x`, and let the forms `A` and `B` have there
the sizes `ρ_x < 1/4096` and `d_x ≤ 2ρ_x` in the unit `a_x ≥ η`.  Then

`|A(ζ, e^{iη(A+B)}U) - A(ζ, e^{iηA}U)| ≤ 252 ∑_{x ∈ Q} ω_x d_x (√𝗇 α_x + 80 ρ_x)(η/a_x)⁴`. -/
theorem norm_plaquetteActionOn_expMul_add_sub_le [NeZero N] {m : ℕ} [NeZero m] {U : Config N m}
    (hU : LatticeKappa.IsGField G U) {Y : Finset (Site m)} {ζ : Site m × Fin 4 × Fin 4 → ℝ}
    {w₀ : Site m → ℝ} (hw₀ : ∀ x, 0 ≤ w₀ x) (hζ : ∀ p ∈ plaquettesIn Y, |ζ p| ≤ w₀ p.1)
    {Q : Finset (Site m)} (hQ : ∀ p ∈ plaquettesIn Y, ζ p ≠ 0 → p.1 ∈ Q) {η : ℝ} (hη : 0 < η)
    {a α ρ d : Site m → ℝ} (ha : ∀ x ∈ Q, η ≤ a x) (hα : ∀ x ∈ Q, 0 ≤ α x)
    (hαs : ∀ x ∈ Q, Real.sqrt N * α x ≤ 1 / 512)
    (hP : ∀ p ∈ plaquettesIn Y, ζ p ≠ 0 →
      hs (((plaq U p.2.1 p.2.2 p.1 : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
        Matrix (Fin N) (Fin N) ℂ) - 1) ≤ α p.1 * (η / a p.1) ^ 2)
    (hρ₀ : ∀ x ∈ Q, 0 ≤ ρ x) (hρ : ∀ x ∈ Q, ρ x < 1 / 4096) (hd₀ : ∀ x ∈ Q, 0 ≤ d x)
    (hd : ∀ x ∈ Q, d x ≤ 2 * ρ x) {A B : Form1 N m}
    (hA : ∀ p ∈ plaquettesIn Y, ζ p ≠ 0 →
      IsPlaquetteFormBound U A η (a p.1) (ρ p.1) p.2.1 p.2.2 p.1)
    (hB : ∀ p ∈ plaquettesIn Y, ζ p ≠ 0 →
      IsPlaquetteFormBound U B η (a p.1) (d p.1) p.2.1 p.2.2 p.1) :
    ‖plaquetteActionOn Y ζ (expMul (η : ℂ) (A + B) U) -
        plaquetteActionOn Y ζ (expMul (η : ℂ) A U)‖ ≤
      252 * ∑ x ∈ Q, w₀ x * (d x * (Real.sqrt N * α x + 80 * ρ x) * (η / a x) ^ 4) := by
  classical
  let M (x : Site m) : ℝ := 42 * (d x * (Real.sqrt N * α x + 80 * ρ x) * (η / a x) ^ 4)
  have hM : ∀ x ∈ Q, 0 ≤ M x := fun x hx ↦ by
    have := hd₀ x hx
    have := hα x hx
    have := hρ₀ x hx
    positivity
  refine (norm_plaquetteActionOn_sub_le_sum (M := fun x ↦ if x ∈ Q then M x else 0)
    (fun x _ ↦ hw₀ x) hζ
    (fun x _ ↦ ?_) fun p hp h0 ↦ ?_).trans ?_
  · split_ifs with hx
    exacts [hM x hx, le_rfl]
  · have hx := hQ p hp h0
    rw [ite_eq_left hx]
    exact (norm_actionTerm_expMul_add_sub_le hU hη (ha _ hx) (hα _ hx) (hP p hp h0) (hαs _ hx)
      (hρ _ hx) (hd _ hx) (hA p hp h0) (hB p hp h0)).trans_eq (by ring)
  · simp only [mul_ite, mul_zero]
    rw [sum_ite, sum_const_zero, add_zero, filter_mem_eq_inter, mul_sum]
    refine (sum_le_sum_of_subset_of_nonneg inter_subset_right fun x hx _ ↦
      mul_nonneg (mul_nonneg (by norm_num) (hw₀ x)) (hM x hx)).trans_eq (sum_congr rfl fun x _ ↦ ?_)
    ring

/-- **The change of the action along a move** (Core, `lem:weighted-action`, `eq:moved-minimiser`):
let `U' = (e^{iηH}V)^w` on the bonds in `W` (`IsFormMove`) for a gauge field `V`, and let
`|ζ| ≤ ω_x` be a weight on the plaquettes in `Y ⊆ W` based at `x` which vanishes unless `x` lies in
`Q`.  Let the plaquettes `p` of nonzero weight have `|V(∂p) - 1| ≤ α_x (η/a_x)²` at the base point
`x`, and let the form have there the size `ρ_x < 1/4096` in the unit `a_x ≥ η`.  Then

`|A(ζ, U') - A(ζ, V)| ≤ 252 ∑_{x ∈ Q} ω_x ρ_x (√𝗇 α_x + 80 ρ_x)(η/a_x)⁴`.

The size of `w` does not matter, as the action is invariant. -/
theorem IsFormMove.norm_plaquetteActionOn_sub_le [NeZero N] {m : ℕ} [NeZero m]
    {W Y : Finset (Site m)} {η : ℝ} {V : GField G m} {H : Form1 N m}
    {w : Site m → (Matrix (Fin N) (Fin N) ℂ)ˣ} {U' : Config N m}
    (h : IsFormMove G W η V.toConfig H w U') (hη : 0 < η) (hYW : Y ⊆ W)
    {ζ : Site m × Fin 4 × Fin 4 → ℝ} {w₀ : Site m → ℝ} (hw₀ : ∀ x, 0 ≤ w₀ x)
    (hζ : ∀ p ∈ plaquettesIn Y, |ζ p| ≤ w₀ p.1) {Q : Finset (Site m)}
    (hQ : ∀ p ∈ plaquettesIn Y, ζ p ≠ 0 → p.1 ∈ Q) {a α ρ : Site m → ℝ} (ha : ∀ x ∈ Q, η ≤ a x)
    (hα : ∀ x ∈ Q, 0 ≤ α x) (hαs : ∀ x ∈ Q, Real.sqrt N * α x ≤ 1 / 512)
    (hP : ∀ p ∈ plaquettesIn Y, ζ p ≠ 0 → (plaqDev V p : ℝ) ≤ α p.1 * (η / a p.1) ^ 2)
    (hρ₀ : ∀ x ∈ Q, 0 ≤ ρ x) (hρ : ∀ x ∈ Q, ρ x < 1 / 4096)
    (hH : ∀ p ∈ plaquettesIn Y, ζ p ≠ 0 →
      IsPlaquetteFormBound V.toConfig H η (a p.1) (ρ p.1) p.2.1 p.2.2 p.1) :
    ‖plaquetteActionOn Y ζ U' - plaquetteActionOn Y ζ V.toConfig‖ ≤
      252 * ∑ x ∈ Q, w₀ x * (ρ x * (Real.sqrt N * α x + 80 * ρ x) * (η / a x) ^ 4) := by
  have he : plaquetteActionOn Y ζ U' =
      plaquetteActionOn Y ζ (expMul (η : ℂ) H V.toConfig) :=
    plaquetteActionOn_eq_of_eqOnBondsIn_gauge (u := w) fun c hc ↦ by
      rw [h.eq_gauge_moveC c (bondsIn_mono hYW hc), RetainedSmallField.SignedPerm.expMul_eq_moveC]
  have key := norm_plaquetteActionOn_expMul_add_sub_le V.isGField_toConfig hw₀ hζ hQ hη ha hα hαs hP
    hρ₀ hρ hρ₀ (fun x hx ↦ by linarith [hρ₀ x hx]) (A := 0) (B := H)
    (fun p hp h0 ↦ .zero (hρ₀ _ (hQ p hp h0)) _ _ _) hH
  rwa [zero_add, RetainedSmallField.expMul_zero', ← he] at key

/-- **The change of the action from the base of a complex move to the moved configuration** (Core,
`prop:wilson-local-complex`, by `prop:comparison`(ii) at complex data and `lem:weighted-action`):
let `U'` be a move of the gauge field `V` on `W` with rows `b` (`IsComplexComparisonMove`), and let
`|ζ| ≤ ω_x` be a weight on the plaquettes in `Y ⊆ W` based at `x` which vanishes unless `x` lies in
`Q`.  Let the plaquettes `p` of nonzero weight have `|V(∂p) - 1| ≤ α_x (a₀/a_i)²` at the base point
`x`, `i` the layer of `x`, and let the form of the move have the size `ρ_x < 1/4096` at the points
`x` of `Q`, in the sense of `eq:comparison`.  Then

`|A(ζ, U') - A(ζ, V)| ≤ 252 ∑_{x ∈ Q} ω_x ρ_x (√𝗇 α_x + 80 ρ_x)(a₀/a_i)⁴`.

For rows of growth `δ/2`, `HasComparisonBounds.size_le_of_rowGrowthLE` gives `ρ_x`. -/
theorem IsComplexComparisonMove.norm_plaquetteActionOn_sub_le [NeZero N] {S : Scales} {e : ℕ}
    {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {W Y : Finset (Site S.size)}
    {V : GField G S.size} {δ C C' : ℝ} {b : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}
    {U' : Config N S.size} {H : Form1 N S.size}
    {w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h : IsComplexComparisonMove D W V δ C C' b U' H w) (hYW : Y ⊆ W)
    {ζ : Site S.size × Fin 4 × Fin 4 → ℝ} {w₀ : Site S.size → ℝ} (hw₀ : ∀ x, 0 ≤ w₀ x)
    (hζ : ∀ p ∈ plaquettesIn Y, |ζ p| ≤ w₀ p.1) {Q : Finset (Site S.size)}
    (hQ : ∀ p ∈ plaquettesIn Y, ζ p ≠ 0 → p.1 ∈ Q) {α ρ : Site S.size → ℝ}
    (hα : ∀ x ∈ Q, 0 ≤ α x) (hαs : ∀ x ∈ Q, Real.sqrt N * α x ≤ 1 / 512)
    (hP : ∀ p ∈ plaquettesIn Y, ζ p ≠ 0 →
      (plaqDev V p : ℝ) ≤ α p.1 * (S.spacing 0 / S.spacing (D.toDomSeq.sc p.1)) ^ 2)
    (hρ : ∀ x ∈ Q, comparisonFieldSize V H (S.spacing (D.toDomSeq.sc x)) x ≤ ρ x)
    (hρs : ∀ x ∈ Q, ρ x < 1 / 4096) :
    ‖plaquetteActionOn Y ζ U' - plaquetteActionOn Y ζ V.toConfig‖ ≤
      252 * ∑ x ∈ Q, w₀ x * (ρ x * (Real.sqrt N * α x + 80 * ρ x) *
        (S.spacing 0 / S.spacing (D.toDomSeq.sc x)) ^ 4) := by
  have hsp (x : Site S.size) := S.spacing_pos (D.toDomSeq.sc x)
  have hle (x : Site S.size) : S.spacing 0 ≤ S.spacing (D.toDomSeq.sc x) :=
    S.spacing_monotone (Nat.zero_le _)
  refine h.toIsFormMove.norm_plaquetteActionOn_sub_le (S.spacing_pos 0) hYW hw₀ hζ hQ
    (a := fun x ↦ S.spacing (D.toDomSeq.sc x)) (fun x _ ↦ hle x) hα hαs hP (fun x hx ↦
      (comparisonFieldSize_nonneg V H (hsp x).le x).trans (hρ x hx)) hρs fun p hp h0 ↦ ?_
  refine .of_norm_add_le V.isGField_toConfig (S.spacing_pos 0) (hle _)
    (le_trans ?_ (hρ _ (hQ p hp h0))) _ _
  have := hsp p.1
  exact le_add_of_nonneg_right (by positivity)

namespace DomainSeq.IsSmoothLayerMove

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R}
  {W Y : Finset (Site S.size)} {V : GField G S.size} {t : Site S.size → ℝ} {H : Form1 N S.size}
  {w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {U' : Config N S.size}

/-- **The form of a smooth move at a plaquette** (Core, `eq:moved-minimiser`): in the unit of the
layer of the base point `x` it has the size `2t(x)`.  The values at the other corners follow from
the first differences at `x`, so that nothing is lost where the layer changes. -/
theorem isPlaquetteFormBound (h : D.IsSmoothLayerMove G W V.toConfig t H w U')
    {p : Site S.size × Fin 4 × Fin 4} (hp : p ∈ plaquettesIn W) :
    IsPlaquetteFormBound V.toConfig H (S.spacing 0) (S.spacing (D.toDomSeq.sc p.1))
      (2 * t p.1) p.2.1 p.2.2 p.1 := by
  obtain ⟨-, hc⟩ := mem_plaquettesIn.1 hp
  have hx := hc (mem_plaqCorners_self _ _ _)
  have hb : (p.2.1, p.1) ∈ bondsIn W ∧ (p.2.2, p.1) ∈ bondsIn W :=
    ⟨mem_bondsIn.2 ⟨hx, hc (by simp [plaqCorners])⟩, mem_bondsIn.2 ⟨hx, hc (by simp [plaqCorners])⟩⟩
  have hsp := S.spacing_pos (D.toDomSeq.sc p.1)
  have hv (σ : Fin 4) : S.spacing (D.toDomSeq.sc p.1) * ‖H σ p.1‖ ≤ t p.1 :=
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun σ ↦ H σ p.1) σ) hsp.le).trans
      (h.mul_norm_form_le hx)
  have ht := h.bound_nonneg hx
  have hs {τ : Fin 4} (hτ : (τ, p.1) ∈ bondsIn W) (σ : Fin 4) :=
    (mul_norm_apply_add_unit_le V.isGField_toConfig H τ σ p.1 (S.spacing_pos 0)
      (S.spacing_monotone (Nat.zero_le (D.toDomSeq.sc p.1)))).trans
        (add_le_add (hv σ) (h.gradient_le τ σ p.1 hτ))
  have h₁ := h.gradient_le p.2.1 p.2.2 p.1 hb.1
  have h₂ := h.gradient_le p.2.2 p.2.1 p.1 hb.2
  exact ⟨by linarith [hv p.2.1], (hs hb.1 _).trans_eq (by ring), (hs hb.2 _).trans_eq (by ring),
    by linarith [hv p.2.2], by linarith, by linarith⟩

/-- **The change of the action along a smooth move** (Core, `lem:wilson-tail-complex`,
`lem:weighted-action`): let `U'` be a smooth move of the gauge field `V` on `W` of the size `t` in
the units of the layers, and let `|ζ| ≤ ω_x` be a weight on the plaquettes in `Y ⊆ W` based at `x`
which vanishes unless `x` lies in `Q`.  Let the plaquettes `p` of nonzero weight have
`|V(∂p) - 1| ≤ α_x (a₀/a_i)²` at the base point `x`, `i` the layer of `x`, and let `t < 1/8192` on
`Q`.  Then

`|A(ζ, U') - A(ζ, V)| ≤ 504 ∑_{x ∈ Q} ω_x t_x (√𝗇 α_x + 160 t_x)(a₀/a_i)⁴`. -/
theorem norm_plaquetteActionOn_sub_le [NeZero N]
    (h : D.IsSmoothLayerMove G W V.toConfig t H w U') (hYW : Y ⊆ W)
    {ζ : Site S.size × Fin 4 × Fin 4 → ℝ} {w₀ : Site S.size → ℝ} (hw₀ : ∀ x, 0 ≤ w₀ x)
    (hζ : ∀ p ∈ plaquettesIn Y, |ζ p| ≤ w₀ p.1) {Q : Finset (Site S.size)}
    (hQ : ∀ p ∈ plaquettesIn Y, ζ p ≠ 0 → p.1 ∈ Q) {α : Site S.size → ℝ}
    (hα : ∀ x ∈ Q, 0 ≤ α x) (hαs : ∀ x ∈ Q, Real.sqrt N * α x ≤ 1 / 512)
    (hP : ∀ p ∈ plaquettesIn Y, ζ p ≠ 0 →
      (plaqDev V p : ℝ) ≤ α p.1 * (S.spacing 0 / S.spacing (D.toDomSeq.sc p.1)) ^ 2)
    (ht₀ : ∀ x ∈ Q, 0 ≤ t x) (ht : ∀ x ∈ Q, t x < 1 / 8192) :
    ‖plaquetteActionOn Y ζ U' - plaquetteActionOn Y ζ V.toConfig‖ ≤
      504 * ∑ x ∈ Q, w₀ x * (t x * (Real.sqrt N * α x + 160 * t x) *
        (S.spacing 0 / S.spacing (D.toDomSeq.sc x)) ^ 4) := by
  refine (h.toIsFormMove.norm_plaquetteActionOn_sub_le (S.spacing_pos 0) hYW hw₀ hζ hQ
    (a := fun x ↦ S.spacing (D.toDomSeq.sc x)) (ρ := fun x ↦ 2 * t x)
    (fun x _ ↦ S.spacing_monotone (Nat.zero_le _)) hα hαs hP
    (fun x hx ↦ by linarith [ht₀ x hx]) (fun x hx ↦ by linarith [ht x hx]) fun p hp _ ↦
      h.isPlaquetteFormBound (plaquettesIn_mono hYW hp)).trans_eq ?_
  rw [mul_sum, mul_sum]
  exact sum_congr rfl fun x _ ↦ by ring

end DomainSeq.IsSmoothLayerMove

/-- The action of the plaquettes with a corner in `I` reads the plaquettes in a neighbourhood of `I`
only. -/
theorem plaquetteActionOn_meetWeight_of_subset {n : ℕ} [NeZero n] {W Y I : Finset (Site n)}
    (hYW : Y ⊆ W) (hIY : siteNbhd I 1 ⊆ Y) (U : Config N n) :
    plaquetteActionOn W (meetWeight (I : Set (Site n))) U =
      plaquetteActionOn Y (meetWeight (I : Set (Site n))) U := by
  refine (sum_subset (plaquettesIn_mono hYW) fun p hp hpY ↦ ?_).symm
  obtain ⟨hlt, -⟩ := mem_plaquettesIn.1 hp
  have h : PlaqIn (I : Set (Site n))ᶜ p.2.1 p.2.2 p.1 := by
    rw [← coe_compl, plaqIn_coe_iff]
    refine fun x hx ↦ mem_compl.2 fun hxI ↦ hpY (mem_plaquettesIn.2 ⟨hlt, ?_⟩)
    exact (plaqCorners_subset_siteNbhd hlt.ne hxI hx).trans hIY
  rw [meetWeight, ite_eq_left h, Complex.ofReal_zero, zero_mul]

open Classical in
/-- **Step A at one stage, for the plaquettes of a neighbourhood** (Core,
`prop:wilson-local-complex`, Step A): there are numbers `δ > 0`, `C ≥ 0`, `ϱ` and `c₀ > 0`,
depending on the numbers `K` of `thm:minimiser` and `Kd` of `thm:background-field` only, with the
following property.  Let `D`, `W`, `a₁ ≤ a ≤ c₀`, `2t + 9s ≤ a₁`, the regular centre `Z`, the data
`V'` and its minimiser `U'` be as in `exists_comparisonFamily`.  Let `I ⊆ Y ⊆ W` be sets of sites,
`I` with sites of the layers `i ≤ j`, `j ≥ 1`, such that the sites outside `I` which lie in `Y` or
within `5 L^{j+1}` lattice steps of `I` belong to the layer `j`, those within `10 L^j` of `I` to `Y`
and those within `5 L^{j+1}` to `W`.  Let

* the plaquettes of `U'` in `Y` with no corner in `I` be at most `ε (a₀/a_j)²`, `ε ≤ c₀`;
* `b` be rows of `𝔤^c`, `‖b‖_∞ ≤ s`, which vanish at the bonds of the layers with a site of `I` in
  their blocks, and which seen from the sites of `Y` outside `I` have the growth `δ` with the number
  `β ≤ c₀`;
* `T` be a set of bonds of the layers such that `‖b(c)‖ ≤ β` for `c ∈ T`, and every bond `c ∉ T`
  with `b(c) ≠ 0` has a distance of at least `d(c) ≥ 0` from the plaquettes with a corner in `I`.

Then the action of the plaquettes in `Y` satisfies

`|A_Y(U^{ax}(e^{ib}V')) - A_Y(U')| ≤ C ((ε + β) β (a₀/a_j)⁴ |Y ∖ I| + β² |T| +
  ∑_{c ∉ T} e^{-δd(c)} ‖b(c)‖)`.

The plaquettes of `U'` with a corner in `I` enter through the constant `a` only. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_norm_plaquetteActionOn_one_sub_le [NeZero N]
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] {r : ℝ} {L : ℕ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
    (hK : K.IsMinimalOrbit hr hG) (Kd : BackgroundFieldNumbers) :
    ∃ δ C ϱ c₀ : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 < c₀ ∧
      ∀ ⦃S : Scales⦄ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R] ⦃D : DomainSeq S e he R⦄,
      K.Fits D → ϱ ≤ ((R * S.L ^ e : ℕ) : ℝ) →
      ∀ ⦃heM₁ : K.eM₁ ≤ S.mT + S.k⦄ (W : D.Support K.eM₁ heM₁ K.R₂) ⦃a a₁ t s : ℝ⦄, a ≤ c₀ →
      a₁ ≤ a → 0 ≤ t → 0 ≤ s → 2 * t + 9 * s ≤ a₁ → ∀ ⦃Z : MinimiserCentre G S⦄,
      D.IsRegularCentre hr hG W.sites K.a₀v K.a₁v Z → IsRegularData hr D W.sites Z.data a →
      Z.radius = Kd.Cd * a₁ → Z.bound = Kd.B₆ →
      ∀ ⦃V' : Data G S⦄, IsRegularData hr D W.sites V' a →
      (∀ c, ‖((V'.toLayer D c * (Z.data.toLayer D c)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
        Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ t) →
      ∀ {U' : SupportField G W.sites},
      U' = axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V' →
      ∀ {j : ℕ}, 1 ≤ j → ∀ {I Y : Finset (Site S.size)}, Y ⊆ W.sites →
      siteNbhd I (10 * S.L ^ j) ⊆ Y → (∀ y ∈ I, D.toDomSeq.sc y ≤ j) →
      (∀ y ∈ siteNbhd I (5 * S.L ^ (j + 1)) \ I, y ∈ W.sites ∧ D.toDomSeq.sc y = j) →
      (∀ y ∈ Y \ I, D.toDomSeq.sc y = j) →
      ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ c₀ → (∀ p ∈ plaquettesIn (Y \ I),
        (plaqDev (U'.extend 1) p : ℝ) ≤ ε * (S.spacing 0 / S.spacing j) ^ 2) →
      ∀ b ∈ rowPolydiscC G (LBond D.toSeqDom) s,
      (∀ c : LBond D.toSeqDom, (∃ x ∈ I, x ∈ S.bondCells c.2.1 (c.1.2.2, D.lbondSite c)) →
        b c = 0) →
      ∀ {β : ℝ}, 0 ≤ β → β ≤ c₀ →
      (∀ x ∈ Y \ I, D.RowGrowthLE b δ β (SmallFieldBlocks.bc D.toDomSeq x)) →
      ∀ {T : Finset (LBond D.toSeqDom)}, (∀ c ∈ T, ‖b c‖ ≤ β) → ∀ {d : LBond D.toSeqDom → ℝ},
      (∀ c, 0 ≤ d c) →
      (∀ p ∈ plaquettesIn W.sites, ¬PlaqIn (I : Set (Site S.size))ᶜ p.2.1 p.2.2 p.1 →
        ∀ c ∉ T, b c ≠ 0 →
          d c ≤ D.siteDist (SmallFieldBlocks.bc D.toDomSeq p.1) (D.lbondCentre c)) →
      ‖plaquetteActionOn Y 1 (D.complexAxialMinimiser hG W.sites Z.data Z.field Z.radius Z.bound
              (retainedBackgroundMovedData (V'.toLayer D) b)) -
          plaquetteActionOn Y 1 (U'.extend 1).toConfig‖ ≤
        C * ((ε + β) * β * (#(Y \ I) * (S.spacing 0 / S.spacing j) ^ 4) + β ^ 2 * #T +
          ∑ c ∈ Tᶜ, Real.exp (-(δ * d c)) * ‖b c‖) := by
  obtain ⟨δ₁, C₁, ϱ₁, c₁, hδ₁, hC₁, hc₁, h₁⟩ :=
    hK.exists_norm_plaquetteActionOn_meetWeight_sub_le Kd
  obtain ⟨δ₂, C₀, C', ϱ₂, c₂, hδ₂, hC₀, -, hc₂, h₂⟩ := hK.exists_isComplexComparisonMove Kd
  obtain ⟨C₂, hC₂e⟩ : ∃ C₂, C₂ = 8 * C₀ * summationC1 L (1 / 2) (δ₂ / 2) := ⟨_, rfl⟩
  have hC₂ : 0 ≤ C₂ := hC₂e ▸ mul_nonneg (by positivity) (summationC1_nonneg _ _ _)
  have hN : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  refine ⟨min δ₁ (δ₂ / 2), C₁ + 252 * C₂ * (Real.sqrt N + 80 * C₂),
    max ϱ₁ (max ϱ₂ (summationR1 L (1 / 2) (δ₂ / 2))),
    min (min c₁ c₂) (min (1 / (512 * (Real.sqrt N + 1))) (1 / (4097 * (C₂ + 1)))),
    by positivity, by positivity, by positivity, ?_⟩
  intro S e he R _ D hD hϱ heM₁ W a a₁ t s hac ha₁a ht hs hts Z hZ hZa hrad hbd V' hV' hdev U' hU' j
    hj I Y hYW hIY hIsc hI hYsc ε hε hεc hP b hb hbI β hβ hβc hgrow T hT d hd hdist
  obtain rfl := hD.L_eq
  simp only [le_min_iff] at hac hεc hβc
  have hϱ' {ϱ₃ : ℝ} (h : ϱ₃ ≤ max ϱ₂ (summationR1 S.L (1 / 2) (δ₂ / 2))) :=
    h.trans ((le_max_right _ _).trans hϱ)
  have hIY' : I ⊆ Y := (subset_siteNbhd _ _).trans hIY
  have hrat : 0 ≤ (S.spacing 0 / S.spacing j) ^ 4 := by positivity
  -- the rows near the region
  let b' : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ := fun c ↦ if c ∈ T then b c else 0
  have hb'T (c) : ‖b' c‖ ≤ if c ∈ T then β else 0 := by
    dsimp only [b']
    split_ifs with hc
    exacts [hT c hc, norm_zero.le]
  have hb'b (c) : ‖b' c‖ ≤ ‖b c‖ := by
    dsimp only [b']
    split_ifs
    exacts [le_rfl, norm_zero.trans_le (norm_nonneg _)]
  have hb'β : ‖b'‖ ≤ β := (pi_norm_le_iff_of_nonneg hβ).2 fun c ↦
    (hb'T c).trans (by split_ifs <;> [exact le_rfl; exact hβ])
  have hb' : b' ∈ rowPolydiscC G (LBond D.toSeqDom) s := by
    refine ⟨fun c ↦ ?_, (pi_norm_le_iff_of_nonneg hs).2 fun c ↦
      (hb'b c).trans ((norm_le_pi_norm b c).trans hb.2)⟩
    dsimp only [b']
    split_ifs
    exacts [hb.1 c, (G.lieCSubmodule hG).zero_mem]
  have hsum : ∑ c, ‖b' c‖ ≤ #T * β := by
    refine (sum_le_sum fun c _ ↦ hb'T c).trans_eq ?_
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  have hsub (c) : ‖b c - b' c‖ ≤ ‖b c‖ := by
    dsimp only [b']
    split_ifs
    · rw [sub_self, norm_zero]
      exact norm_nonneg _
    · rw [sub_zero]
  -- the plaquettes with a corner in the region
  have key₁ := h₁ hD ((le_max_left _ _).trans hϱ) W hac.1.1 ha₁a ht hs hts hZ hZa hrad hbd hV' hdev
    hU' hj I (hIY'.trans hYW) hIsc hI hε ((plaqBoundHS_toConfig_iff (by positivity)).2 fun p hp ↦
      hP p (plaquettesIn_mono (sdiff_subset_sdiff hIY subset_rfl) hp)) b hb b' hb'
    (fun c hc ↦ norm_le_zero_iff.1 ((hb'b c).trans (by rw [hbI c hc, norm_zero])))
    fun p hp hpI c hc ↦ by
      have hcT : c ∉ T := fun h ↦ hc (by simp [b', h])
      exact hdist p hp hpI c hcT fun h ↦ hc (by simp [b', hcT, h])
  have h1Y : siteNbhd I 1 ⊆ Y :=
    (siteNbhd_mono subset_rfl (by have := pow_pos S.L_pos j; omega)).trans hIY
  rw [plaquetteActionOn_meetWeight_of_subset hYW h1Y,
    plaquetteActionOn_meetWeight_of_subset hYW h1Y] at key₁
  -- the other plaquettes
  obtain ⟨H, w, hmove⟩ := h₂ hD (hϱ' (le_max_left _ _)) W hac.1.2 ha₁a ht hs hts hZ hZa hrad
    hbd hV' hdev b hb
  rw [← hU'] at hmove
  have hpI : ∀ p ∈ plaquettesIn Y, (1 - meetWeight (I : Set (Site S.size))) p ≠ 0 →
      p ∈ plaquettesIn (Y \ I) := fun p hp h0 ↦ by
    obtain ⟨hlt, hpY⟩ := mem_plaquettesIn.1 hp
    have h := meetWeight_ne_one_iff.1 fun h ↦ h0 (sub_eq_zero.2 h.symm)
    rw [← coe_compl, plaqIn_coe_iff] at h
    exact mem_plaquettesIn.2 ⟨hlt, fun x hx ↦ mem_sdiff.2 ⟨hpY hx, mem_compl.1 (h hx)⟩⟩
  have hεs : Real.sqrt N * ε ≤ 1 / 512 := by
    have := (le_div_iff₀ (by positivity)).1 hεc.2.1
    linarith
  have hβs : C₂ * β < 1 / 4096 := by
    have := (le_div_iff₀ (by positivity)).1 hβc.2.2
    linarith
  have key₂ := hmove.norm_plaquetteActionOn_sub_le hYW (w₀ := fun _ ↦ 1)
    (fun _ ↦ zero_le_one)
    (ζ := 1 - meetWeight (I : Set (Site S.size))) (fun p _ ↦ by
      obtain ⟨h0, h1⟩ := meetWeight_mem_Icc (I : Set (Site S.size)) p
      rw [Pi.sub_apply, Pi.one_apply, abs_le]
      constructor <;> linarith)
    (Q := Y \ I) (fun p hp h0 ↦ (mem_plaquettesIn.1 (hpI p hp h0)).2 (mem_plaqCorners_self ..))
    (α := fun _ ↦ ε) (ρ := fun _ ↦ C₂ * β) (fun _ _ ↦ hε) (fun _ _ ↦ hεs)
    (fun p hp h0 ↦ by
      have hp' := hpI p hp h0
      rw [hYsc _ ((mem_plaquettesIn.1 hp').2 (mem_plaqCorners_self ..))]
      exact hP p hp')
    (fun x hx ↦ by
      rw [hC₂e]
      refine hmove.size_le_of_rowGrowthLE hδ₂ hC₀ (by have := hD.two_mul_L_le; omega)
        (hϱ' (le_max_right _ _)) hβ fun c ↦ (hgrow x hx c).trans ?_
      have := D.siteDist_nonneg (SmallFieldBlocks.bc D.toDomSeq x)
        ((S.cells c.scale c.2.1).centre (D.lbondSite c))
      gcongr
      exact min_le_right _ _)
    fun _ _ ↦ hβs
  rw [sum_congr rfl fun x hx ↦ by rw [hYsc x hx], sum_const, nsmul_eq_mul] at key₂
  -- together
  set A := (#(Y \ I) : ℝ) * (S.spacing 0 / S.spacing j) ^ 4 with hA
  have hA₀ : 0 ≤ A := by positivity
  have hcard : (#(siteNbhd I (10 * S.L ^ j) \ I) : ℝ) * (S.spacing 0 / S.spacing j) ^ 4 ≤ A := by
    have : (#(siteNbhd I (10 * S.L ^ j) \ I) : ℝ) ≤ #(Y \ I) := by
      exact_mod_cast card_le_card (sdiff_subset_sdiff hIY subset_rfl)
    exact mul_le_mul_of_nonneg_right this hrat
  have hrest : 0 ≤ β ^ 2 * #T + ∑ c ∈ Tᶜ, Real.exp (-(min δ₁ (δ₂ / 2) * d c)) * ‖b c‖ := by
    positivity
  have k₁ : ε * ‖b'‖ * (#(siteNbhd I (10 * S.L ^ j) \ I) * (S.spacing 0 / S.spacing j) ^ 4) +
      ‖b'‖ * ∑ c, ‖b' c‖ + ∑ c, Real.exp (-(δ₁ * d c)) * ‖b c - b' c‖ ≤
      (ε + β) * β * A + (β ^ 2 * #T + ∑ c ∈ Tᶜ, Real.exp (-(min δ₁ (δ₂ / 2) * d c)) * ‖b c‖) := by
    have e₁ : ε * ‖b'‖ * (#(siteNbhd I (10 * S.L ^ j) \ I) * (S.spacing 0 / S.spacing j) ^ 4) ≤
        ε * β * A := by gcongr
    have e₂ : ‖b'‖ * ∑ c, ‖b' c‖ ≤ β * (#T * β) := by gcongr
    have e₃ : ∑ c, Real.exp (-(δ₁ * d c)) * ‖b c - b' c‖ ≤
        ∑ c ∈ Tᶜ, Real.exp (-(min δ₁ (δ₂ / 2) * d c)) * ‖b c‖ := by
      rw [← sum_add_sum_compl T, sum_eq_zero fun c hc ↦ by
        rw [show b' c = b c from ite_eq_left hc, sub_self, norm_zero, mul_zero], zero_add]
      refine sum_le_sum fun c hc ↦ mul_le_mul (Real.exp_le_exp.2 (neg_le_neg
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (hd c)))) (hsub c) (norm_nonneg _)
        (Real.exp_nonneg _)
    have e₄ : 0 ≤ β * β * A := by positivity
    linarith
  have k₂ : C₂ * β * (Real.sqrt N * ε + 80 * (C₂ * β)) ≤
      C₂ * (Real.sqrt N + 80 * C₂) * ((ε + β) * β) := by
    have : 0 ≤ C₂ * β * (Real.sqrt N * β + 80 * C₂ * ε) := by positivity
    linarith
  have hsplit (U : Config N S.size) : plaquetteActionOn Y 1 U =
      plaquetteActionOn Y (1 - meetWeight (I : Set (Site S.size))) U +
        plaquetteActionOn Y (meetWeight (I : Set (Site S.size))) U := by
    rw [plaquetteActionOn_eq_sub Y (1 - meetWeight (I : Set (Site S.size))), sub_sub_cancel,
      sub_add_cancel]
  rw [hsplit, hsplit, add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add key₂ (key₁.trans
    (mul_le_mul_of_nonneg_left k₁ hC₁))).trans ?_)
  have k₃ := mul_le_mul_of_nonneg_right k₂ hA₀
  have k₄ : 0 ≤ 252 * C₂ * (Real.sqrt N + 80 * C₂) * (β ^ 2 * #T +
      ∑ c ∈ Tᶜ, Real.exp (-(min δ₁ (δ₂ / 2) * d c)) * ‖b c‖) := by positivity
  linarith

end CoreLean.WilsonLoop
