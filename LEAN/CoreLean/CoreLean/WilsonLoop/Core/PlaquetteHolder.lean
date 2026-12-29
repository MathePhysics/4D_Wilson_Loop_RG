module

public import CoreLean.RetainedMinimalOrbitHolder
public import CoreLean.RetainedBasePairSetting
public import CoreLean.RetainedLandauBox
public import CoreLean.ExpProducts
public import CoreLean.SolutionHolder
public import CoreLean.SupportContinuation

/-!
# The plaquettes of a regular field at nearby points

A gauge field whose plaquettes and currents are bounded in the units of the layers near a point has
there a gauge `e^{ia₀A}` in which the differences of `A` are Hölder continuous (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:minimiser`(iv), whose proof uses these bounds only).
So its plaquettes at two points at a distance of at most `a_j` differ by at most
`C α ((|x' - x|₁/a_j)^{1/2} + α) (a₀/a_j)²`.  This is the estimate behind `lem:plaquette-ball`.

## Main definitions

* `CoreLean.WilsonLoop.cellBox`: the box of `2n + 1` cells on a side about the cell of a point.

## Main statements

* `CoreLean.WilsonLoop.exists_cover_gauge_holder`: the gauge near a point, with the bounds of `A`
  and the Hölder bound of its differences.
* `CoreLean.WilsonLoop.exists_abs_hs_plaq_sub_le`: the comparison of two plaquettes.

## Implementation notes

* The Core takes a cube in the layer `i` or in the layer `i + 1`, according to the distance of the
  point from `Ω_{i+1}`.  The box gauge (`RetainedBoxGaugeTheorem`) needs bounds in one unit `a_j`
  only, and these hold on `Ω_{j-1}` with the factor `L³` (`retained_base_cover_field_bounds`).  So
  one cube, in the unit of the layer of the point, is enough.

## References

* Core, `thm:minimiser`(iii), (iv), `prop:interior-schauder`, `prop:landau-variants`,
  `cor:exp-products`, `lem:plaquette-ball`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages RetainedGauge WalkLocal RetainedVariational

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The box about a point -/

/-- **The box of `2n + 1` cells on a side** about the cell of `x₀`, for cells of the odd side
`w`. -/
def cellBox (w : ℕ) (x₀ : CoverSite) (n : ℕ) : CoverGridBox where
  firstCell μ := (x₀ μ + (w / 2 : ℕ)) / w - n
  cells _ := 2 * n + 1
  cells_pos _ := Nat.succ_pos _

/-- `|x₀ - wc| ≤ ⌊w/2⌋` for the cell `c` of `x₀`. -/
private theorem cell_bounds {w : ℕ} (hw : Odd w) (t : ℤ) :
    (w : ℤ) * ((t + (w / 2 : ℕ)) / w) - (w / 2 : ℕ) ≤ t ∧
      t ≤ (w : ℤ) * ((t + (w / 2 : ℕ)) / w) + (w / 2 : ℕ) := by
  have hw0 : (0 : ℤ) < w := by exact_mod_cast hw.pos
  have h1 := Int.mul_ediv_self_le (x := t + (w / 2 : ℕ)) hw0.ne'
  have h2 := Int.lt_mul_ediv_self_add (x := t + (w / 2 : ℕ)) hw0
  have h3 : (w : ℤ) = 2 * (w / 2 : ℕ) + 1 := by
    have := Nat.two_mul_div_two_add_one_of_odd hw
    exact_mod_cast this.symm
  constructor <;> linarith only [h1, h2, h3]

/-- The box contains the points within `n` cells of `x₀`. -/
theorem mem_fineSites_cellBox {w : ℕ} (hw : Odd w) {x₀ z : CoverSite} {n : ℕ}
    (h : ∀ μ, |z μ - x₀ μ| ≤ (n * w : ℕ)) : z ∈ (cellBox w x₀ n).fineSites w 0 := by
  intro μ
  obtain ⟨h1, h2⟩ := cell_bounds hw (x₀ μ)
  obtain ⟨h3, h4⟩ := abs_le.1 (h μ)
  simp only [cellBox]
  push_cast at h1 h2 h3 h4 ⊢
  constructor <;> linarith only [h1, h2, h3, h4]

/-- The box lies within `n + 1` cells of `x₀`. -/
theorem abs_sub_le_of_mem_fineSites_cellBox {w : ℕ} (hw : Odd w) {x₀ z : CoverSite} {n m : ℕ}
    (h : z ∈ (cellBox w x₀ n).fineSites w m) (μ : Fin 4) :
    |z μ - x₀ μ| ≤ ((n + 1) * w + m : ℕ) := by
  obtain ⟨h1, h2⟩ := cell_bounds hw (x₀ μ)
  obtain ⟨h3, h4⟩ := h μ
  have h5 : (w : ℤ) = 2 * (w / 2 : ℕ) + 1 := by
    have := Nat.two_mul_div_two_add_one_of_odd hw
    exact_mod_cast this.symm
  simp only [cellBox] at h3 h4
  push_cast at h1 h2 h3 h4 h5 ⊢
  exact abs_le.2 ⟨by linarith only [h1, h2, h3, h5], by linarith only [h1, h2, h4, h5]⟩

theorem abs_coverUnit_le (μ ν : Fin 4) : |coverUnit μ ν| ≤ 1 := by
  rcases eq_or_ne ν μ with rfl | h
  · simp [coverUnit]
  · simp [coverUnit, h]

/-! ### The gauge near a point -/

/-- The forward difference at the trivial configuration, on the covering lattice. -/
theorem dfw_coverStencil (a : ℝ) (A : Fin 4 → CoverSite → Mat) (i ν : Fin 4) (x : CoverSite) :
    Dfw (a : ℂ) (RelativeAverage.oneC : Config N 8) ν (coverStencil A x i) 0 =
      (a : ℂ)⁻¹ • (A i (x + coverUnit ν) - A i x) := by
  simp only [Dfw, RelativeAverage.oneC, Ad_one, zero_add, coverStencil_unit, coverStencil_zero]

/-- **The gauge of a regular field near a point** (Core, `thm:minimiser`(iii), (iv)): let the
plaquettes and the currents of a gauge field `U` on a set `Z` be at most `α ≤ c` in the units of the
layers, and let the points within `(R₁ + 4) L^{m₁ + j}` of `x₀` lie in `Z ∩ Ω_{j-1}`.  Then within
`2 L^{m₁ + j}` of `x₀` the field is `e^{ia₀A}` in a gauge `u` with values in `G`, with `A` in `𝔤`,
`a_j ‖A‖ ≤ Cα`, and the differences of `A` have the Hölder bound with the exponent `1/2` between the
points within `L^{m₁+j}` of `x₀`. -/
theorem exists_cover_gauge_holder [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {L m₁ R₁ : ℕ}
    (hL : 3 ≤ L) (hOdd : Odd L) (hSize : 2 ≤ R₁ * L ^ m₁) (h8 : 8 ≤ L ^ m₁)
    (hBox : RetainedBoxGaugeTheorem hG L m₁ R₁) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (S : SeqDom), S.L = L →
      ∀ (Z : Set (Site (SequenceAverages.N0 S))) (U : Config N (SequenceAverages.N0 S)) (α : ℝ),
      0 ≤ α → α ≤ c → (∀ μ x, U μ x ∈ G.carrier) → RetainedBaseFieldBounds hG Z U α →
      ∀ j ≤ S.k, ∀ x₀ : CoverSite,
      (∀ z : CoverSite, (∀ μ, |z μ - x₀ μ| ≤ ((R₁ + 4) * L ^ (m₁ + j) : ℕ)) →
        reduceCover (SequenceAverages.N0 S) z ∈ Z ∩ S.toDomSeq.Ω (j - 1)) →
      ∃ (u : CoverSite → GLN) (A : Fin 4 → CoverSite → Mat),
        (∀ z : CoverSite, (∀ μ, |z μ - x₀ μ| ≤ (2 * L ^ (m₁ + j) : ℕ)) → u z ∈ G.carrier) ∧
        (∀ i z, A i z ∈ G.lie) ∧
        (∀ i (z : CoverSite), (∀ μ, |z μ - x₀ μ| ≤ (2 * L ^ (m₁ + j) : ℕ)) →
          (∀ μ, |(z + coverUnit i) μ - x₀ μ| ≤ (2 * L ^ (m₁ + j) : ℕ)) →
          (u z)⁻¹ * U i (reduceCover _ z) * u (z + coverUnit i) =
            expU (Complex.I • ((a0 S : ℂ) • A i z))) ∧
        (∀ i (z : CoverSite), (∀ μ, |z μ - x₀ μ| ≤ (2 * L ^ (m₁ + j) : ℕ)) →
          sp S.L S.k j * ‖A i z‖ ≤ C * α) ∧
        ∀ i ν (z z' : CoverSite), (∀ μ, |z μ - x₀ μ| ≤ (L ^ (m₁ + j) : ℕ)) →
          (∀ μ, |z' μ - x₀ μ| ≤ (L ^ (m₁ + j) : ℕ)) →
          a0 S * ∑ μ : Fin 4, (((z μ - z' μ).natAbs : ℕ) : ℝ) ≤ sp S.L S.k j →
          ‖(a0 S : ℂ)⁻¹ • (A i (z' + coverUnit ν) - A i z') -
              (a0 S : ℂ)⁻¹ • (A i (z + coverUnit ν) - A i z)‖ ≤
            InteriorSchauder.CI (1 / 2) * (C * α) / sp S.L S.k j ^ 2 *
              ((a0 S * ∑ μ : Fin 4, (((z μ - z' μ).natAbs : ℕ) : ℝ)) / sp S.L S.k j) ^
                (1 / 2 : ℝ) := by
  obtain ⟨c₅, B₂, hc₅, hB₂, H⟩ := hBox hL hOdd hSize
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  refine ⟨c₅ / ((7 * L ^ m₁ : ℕ) * (L : ℝ) ^ 3), B₂ * (7 * L ^ m₁ : ℕ) * (L : ℝ) ^ 3,
    by positivity, by positivity, ?_⟩
  intro S hSL Z U α hα hαc hU hReg j hj x₀ hnear
  subst hSL
  have hwo : Odd (S.L ^ (m₁ + j)) := S.L_odd.pow
  set w := S.L ^ (m₁ + j) with hw
  set P := (cellBox w x₀ 3).fineSites w 0 with hP
  set Pe := (cellBox w x₀ 3).fineSites w (R₁ * w) with hPe
  have hPPe : P ⊆ Pe := CoverGridBox.fineSites_mono_margin _ w (Nat.zero_le _)
  have hPhys : ∀ z ∈ Pe, reduceCover (SequenceAverages.N0 S) z ∈ Z ∩ S.toDomSeq.Ω (j - 1) :=
    fun z hz ↦ hnear z fun μ ↦ (abs_sub_le_of_mem_fineSites_cellBox hwo hz μ).trans
      (Int.ofNat_le.2 (by ring_nf; exact le_rfl))
  have hLocal := retained_base_cover_field_bounds (S := S) hG hα hReg hj hPhys
  have hβ : 0 ≤ (S.L : ℝ) ^ 3 * α := by positivity
  have hbud : ((7 * S.L ^ m₁ : ℕ) : ℝ) * ((S.L : ℝ) ^ 3 * α) ≤ c₅ := by
    have h := (le_div_iff₀ (by positivity)).1 hαc
    linarith only [h]
  obtain ⟨u, A, hu, hA, hEq, hB⟩ := H S.k j hj (cellBox w x₀ 3) (7 * S.L ^ m₁)
    (fun _ ↦ le_rfl) ⟨0, rfl⟩ (fun i x ↦ U i (reduceCover (SequenceAverages.N0 S) x))
    ((S.L : ℝ) ^ 3 * α) hβ hbud (fun i x _ _ ↦ hU i _) hLocal.1
    (fun i x hx hx' h ↦ hLocal.2 i x hx hx' fun ν hν ↦ ⟨(h ν hν).1.swap, (h ν hν).2.swap⟩)
  have hK : B₂ * ((7 * S.L ^ m₁ : ℕ) : ℝ) * ((S.L : ℝ) ^ 3 * α) =
      B₂ * (7 * S.L ^ m₁ : ℕ) * (S.L : ℝ) ^ 3 * α := by ring
  rw [hK] at hB
  have hP2 : ∀ z : CoverSite, (∀ μ, |z μ - x₀ μ| ≤ (2 * w : ℕ)) → z ∈ P := fun z hz ↦
    mem_fineSites_cellBox hwo fun μ ↦ (hz μ).trans (Int.ofNat_le.2 (by omega))
  refine ⟨u, A, fun z hz ↦ hu z (hPPe (hP2 z hz)), hA,
    fun i z hz hz' ↦ hEq i z (hPPe (hP2 z hz)) (hPPe (hP2 _ hz')),
    fun i z hz ↦ (hB i z (hP2 z hz)).1, ?_⟩
  -- the Hölder bound on the box of three cells
  have h4 : 8 * S.L ^ j ≤ w := by
    rw [hw, pow_add]
    exact Nat.mul_le_mul_right _ h8
  have hQ : ∀ x ∈ (cellBox w x₀ 1).fineSites w 0, ∀ z,
      InteriorSchauder.InQ x (8 * (S.L ^ j : ℕ)) z → z ∈ P := by
    intro x hx z hz
    refine mem_fineSites_cellBox hwo fun μ ↦ ?_
    have h1 := abs_sub_le_of_mem_fineSites_cellBox hwo hx μ
    have h2 := hz μ
    have h3 : |z μ - x₀ μ| ≤ |z μ - x μ| + |x μ - x₀ μ| := abs_sub_le _ _ _
    push_cast at h1 h2 ⊢
    have h5 : (8 : ℤ) * (S.L : ℤ) ^ j ≤ w := by exact_mod_cast h4
    linarith only [h1, h2, h3, h5]
  have hHold := minimalOrbit_cover_holder_of_bounds S (cellBox w x₀ 1) w j A P hQ hB
  intro i ν z z' hz hz' hd
  have h := hHold (1 / 2) (by norm_num) (by norm_num) i ν z z'
    (mem_fineSites_cellBox hwo fun μ ↦ by rw [one_mul]; exact hz μ)
    (mem_fineSites_cellBox hwo fun μ ↦ by rw [one_mul]; exact hz' μ) hd
  rwa [dfw_coverStencil, dfw_coverStencil] at h

/-! ### The plaquettes -/

/-- The plaquette of a field which is `e^{iaA}` in a gauge near it: `U(∂p)` is conjugate to
`e^{iW}` with `W = a²(∂_μA_ν - ∂_νA_μ)` up to an error of the second order (Core,
`cor:exp-products`, the proof of `lem:plaquette-ball`). -/
private theorem exists_plaq_log {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n]
    {U : Config N n} {u : CoverSite → GLN} {A : Fin 4 → CoverSite → Mat} {a t : ℝ} (ha : 0 < a)
    (ht : 4 * t ≤ 1 / 1024) (hA : ∀ i z, A i z ∈ G.lie) (μ ν : Fin 4) (z : CoverSite)
    (hu : u z ∈ G.carrier)
    (h₁ : (u z)⁻¹ * U μ (reduceCover n z) * u (z + coverUnit μ) =
      expU (Complex.I • ((a : ℂ) • A μ z)))
    (h₂ : (u (z + coverUnit μ))⁻¹ * U ν (reduceCover n (z + coverUnit μ)) *
      u (z + coverUnit μ + coverUnit ν) = expU (Complex.I • ((a : ℂ) • A ν (z + coverUnit μ))))
    (h₃ : (u (z + coverUnit ν))⁻¹ * U μ (reduceCover n (z + coverUnit ν)) *
      u (z + coverUnit ν + coverUnit μ) = expU (Complex.I • ((a : ℂ) • A μ (z + coverUnit ν))))
    (h₄ : (u z)⁻¹ * U ν (reduceCover n z) * u (z + coverUnit ν) =
      expU (Complex.I • ((a : ℂ) • A ν z)))
    (b₁ : a * ‖A μ z‖ ≤ t) (b₂ : a * ‖A ν (z + coverUnit μ)‖ ≤ t)
    (b₃ : a * ‖A μ (z + coverUnit ν)‖ ≤ t) (b₄ : a * ‖A ν z‖ ≤ t) :
    ∃ W : Mat, hs ((plaq U μ ν (reduceCover n z) : Mat) - 1) =
        hs (NormedSpace.exp (Complex.I • W) - 1) ∧ ‖W‖ ≤ 1 ∧
      ‖W - ((a : ℂ) ^ 2 • ((a : ℂ)⁻¹ • (A ν (z + coverUnit μ) - A ν z) -
        (a : ℂ)⁻¹ • (A μ (z + coverUnit ν) - A μ z)))‖ ≤ 512 * (4 * t) ^ 2 := by
  have hlie : ∀ i y, (a : ℂ) • A i y ∈ G.lie := fun i y ↦ G.smul_mem_lie (hA i y) a
  have hnorm : ∀ i y, ‖(a : ℂ) • A i y‖ = a * ‖A i y‖ := fun i y ↦ by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
  obtain ⟨W, -, hWe, hWn, hWs⟩ := ExpProducts.exp_products hG
    [(a : ℂ) • A μ z, (a : ℂ) • A ν (z + coverUnit μ), -((a : ℂ) • A μ (z + coverUnit ν)),
      -((a : ℂ) • A ν z)]
    (by
      intro Y hY
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hY
      rcases hY with rfl | rfl | rfl | rfl
      · exact G.lie_subset_lieC (hlie _ _)
      · exact G.lie_subset_lieC (hlie _ _)
      · exact G.lie_subset_lieC (G.neg_mem_lie (hlie _ _))
      · exact G.lie_subset_lieC (G.neg_mem_lie (hlie _ _)))
    (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, norm_neg, hnorm]
      linarith only [ht, b₁, b₂, b₃, b₄])
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
    List.prod_nil, norm_neg, hnorm, mul_one, add_zero, smul_neg] at hWe hWn hWs
  set s := a * ‖A μ z‖ + (a * ‖A ν (z + coverUnit μ)‖ + (a * ‖A μ (z + coverUnit ν)‖ +
    a * ‖A ν z‖)) with hs_def
  have hs0 : 0 ≤ s := by positivity
  have hst : s ≤ 4 * t := by linarith only [b₁, b₂, b₃, b₄, hs_def.le]
  refine ⟨W, ?_, by linarith only [hWn, hst, ht], ?_⟩
  · -- the plaquette is conjugate to the product of the four exponentials
    have e : plaq U μ ν (reduceCover n z) = u z * expU (Complex.I • W) * (u z)⁻¹ := by
      have hc : z + coverUnit ν + coverUnit μ = z + coverUnit μ + coverUnit ν := add_right_comm ..
      rw [hc] at h₃
      rw [hWe, ← expU_inv, ← expU_inv, ← h₁, ← h₂, ← h₃, ← h₄, plaq_eq, reduceCover_step,
        reduceCover_step]
      group
    have e' : (plaq U μ ν (reduceCover n z) : Mat) - 1 =
        Ad (u z) (NormedSpace.exp (Complex.I • W) - 1) := by
      rw [e]
      simp only [Ad, Units.val_mul, mul_sub, sub_mul, mul_one, Units.mul_inv, expU_val]
    rw [e', GaugeGroup.hs_Ad hu]
  · refine (le_of_eq ?_).trans (hWs.trans ?_)
    · congr 1
      have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
      have h : ∀ X : Mat, (a : ℂ) ^ 2 • ((a : ℂ)⁻¹ • X) = (a : ℂ) • X := fun X ↦ by
        rw [smul_smul, pow_two, mul_assoc, mul_inv_cancel₀ ha', mul_one]
      rw [smul_sub, h, h]
      module
    · gcongr

/-- **The plaquettes of a regular field at nearby points** (Core, the proof of
`lem:plaquette-ball`): let the plaquettes and the currents of a gauge field `U` on a set `Z` be at
most `α ≤ c` in the units of the layers, and let the points within `(R₁ + 4) L^{m₁ + j}` of `x₀` lie
in `Z ∩ Ω_{j-1}`.  Then the plaquettes of one orientation at `x₀` and at a point `z` with
`|z - x₀|₁ ≤ a_j` differ by at most `C α ((|z - x₀|₁/a_j)^{1/2} + α) (a₀/a_j)²`. -/
theorem exists_abs_hs_plaq_sub_le [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {L m₁ R₁ : ℕ}
    (hL : 3 ≤ L) (hOdd : Odd L) (hSize : 2 ≤ R₁ * L ^ m₁) (h8 : 8 ≤ L ^ m₁)
    (hBox : RetainedBoxGaugeTheorem hG L m₁ R₁) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (S : SeqDom), S.L = L →
      ∀ (Z : Set (Site (SequenceAverages.N0 S))) (U : Config N (SequenceAverages.N0 S)) (α : ℝ),
      0 ≤ α → α ≤ c → (∀ μ x, U μ x ∈ G.carrier) → RetainedBaseFieldBounds hG Z U α →
      ∀ j ≤ S.k, ∀ x₀ : CoverSite,
      (∀ z : CoverSite, (∀ μ, |z μ - x₀ μ| ≤ ((R₁ + 4) * L ^ (m₁ + j) : ℕ)) →
        reduceCover (SequenceAverages.N0 S) z ∈ Z ∩ S.toDomSeq.Ω (j - 1)) →
      ∀ (μ ν : Fin 4) (z : CoverSite), ∑ i, (z i - x₀ i).natAbs ≤ L ^ j →
        |hs ((plaq U μ ν (reduceCover _ z) : Mat) - 1) -
            hs ((plaq U μ ν (reduceCover _ x₀) : Mat) - 1)| ≤
          C * α * ((((∑ i, (z i - x₀ i).natAbs : ℕ) : ℝ) / (L : ℝ) ^ j) ^ (1 / 2 : ℝ) + α) *
            (a0 S / sp S.L S.k j) ^ 2 := by
  obtain ⟨c, C, hc, hC, H⟩ := exists_cover_gauge_holder hG hL hOdd hSize h8 hBox
  have hCI : 0 ≤ InteriorSchauder.CI (1 / 2) :=
    InteriorSchauder.CI_nonneg (by norm_num) (by norm_num)
  set K := InteriorSchauder.CI (1 / 2) with hK
  refine ⟨min c (1 / (4096 * (C + 1))), 6 * K * C + 49152 * C ^ 2 + 1,
    lt_min hc (by positivity), by positivity, ?_⟩
  intro S hSL Z U α hα hαc hU hReg j hj x₀ hnear μ ν z hz
  obtain ⟨u, A, hu, hA, hEq, hbd, hHold⟩ := H S hSL Z U α hα (hαc.trans (min_le_left _ _)) hU hReg
    j hj x₀ hnear
  have hN : 0 < N := NeZero.pos N
  have h0 := a0_pos S
  have hj0 : 0 < sp S.L S.k j := Lattices.sp_pos S.Lpos j
  have hspj : sp S.L S.k j = (L : ℝ) ^ j * a0 S := by rw [← hSL]; rfl
  have hLj : (1 : ℝ) ≤ (L : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast (show 1 ≤ L by omega))
  have hLjN : 1 ≤ L ^ j := Nat.one_le_pow _ _ (by omega)
  have hwj : 8 * L ^ j ≤ L ^ (m₁ + j) := by
    rw [pow_add]; exact Nat.mul_le_mul_right _ h8
  -- the numbers
  set t := C * α * (a0 S / sp S.L S.k j) with ht
  have hratio : a0 S / sp S.L S.k j ≤ 1 := by
    rw [div_le_one hj0, hspj]; exact le_mul_of_one_le_left h0.le hLj
  have hratio0 : 0 ≤ a0 S / sp S.L S.k j := by positivity
  have ht4 : 4 * t ≤ 1 / 1024 := by
    have h1 := (le_div_iff₀ (by positivity)).1 (hαc.trans (min_le_right _ _))
    have h2 : t ≤ C * α := mul_le_of_le_one_right (by positivity) hratio
    nlinarith only [h1, h2, hα]
  have hsize : ∀ i (y : CoverSite), (∀ κ, |y κ - x₀ κ| ≤ (2 * L ^ (m₁ + j) : ℕ)) →
      a0 S * ‖A i y‖ ≤ t := fun i y hy ↦ by
    have h1 := (le_div_iff₀' hj0).2 (hbd i y hy)
    calc a0 S * ‖A i y‖ ≤ a0 S * (C * α / sp S.L S.k j) := mul_le_mul_of_nonneg_left h1 h0.le
      _ = t := by rw [ht]; ring
  -- the points of the plaquettes
  have hpt : ∀ y : CoverSite, (∀ κ, |y κ - x₀ κ| ≤ (L ^ j : ℕ)) → ∀ e : CoverSite,
      (∀ κ, |e κ| ≤ 2) → ∀ κ, |(y + e) κ - x₀ κ| ≤ (2 * L ^ (m₁ + j) : ℕ) := by
    intro y hy e he κ
    have h1 : |(y + e) κ - x₀ κ| ≤ |y κ - x₀ κ| + |e κ| := by
      rw [Pi.add_apply, add_sub_right_comm]; exact abs_add_le _ _
    have h2 : ((L ^ j + 2 : ℕ) : ℤ) ≤ (2 * L ^ (m₁ + j) : ℕ) := Int.ofNat_le.2 (by omega)
    push_cast at h2 ⊢
    have h3 := hy κ
    push_cast at h3
    linarith only [h1, h2, h3, he κ]
  have hlog : ∀ y : CoverSite, (∀ κ, |y κ - x₀ κ| ≤ (L ^ j : ℕ)) →
      ∃ W : Mat, hs ((plaq U μ ν (reduceCover _ y) : Mat) - 1) =
          hs (NormedSpace.exp (Complex.I • W) - 1) ∧ ‖W‖ ≤ 1 ∧
        ‖W - ((a0 S : ℂ) ^ 2 • ((a0 S : ℂ)⁻¹ • (A ν (y + coverUnit μ) - A ν y) -
          (a0 S : ℂ)⁻¹ • (A μ (y + coverUnit ν) - A μ y)))‖ ≤ 512 * (4 * t) ^ 2 := by
    intro y hy
    have p0 : ∀ κ, |y κ - x₀ κ| ≤ (2 * L ^ (m₁ + j) : ℕ) := fun κ ↦ by
      have h := hpt y hy 0 (fun _ ↦ by simp) κ
      rwa [add_zero] at h
    have p1 : ∀ i κ, |(y + coverUnit i) κ - x₀ κ| ≤ (2 * L ^ (m₁ + j) : ℕ) := fun i ↦
      hpt y hy _ fun κ ↦ (abs_coverUnit_le i κ).trans (by norm_num)
    have p2 : ∀ i i' κ, |(y + coverUnit i + coverUnit i') κ - x₀ κ| ≤
        (2 * L ^ (m₁ + j) : ℕ) := fun i i' ↦ by
      rw [add_assoc]
      refine hpt y hy _ fun κ ↦ (abs_add_le _ _).trans ?_
      linarith only [abs_coverUnit_le i κ, abs_coverUnit_le i' κ]
    exact exists_plaq_log hG h0 ht4 hA μ ν y (hu y p0) (hEq μ y p0 (p1 μ))
      (hEq ν _ (p1 μ) (p2 μ ν)) (hEq μ _ (p1 ν) (p2 ν μ)) (hEq ν y p0 (p1 ν))
      (hsize μ y p0) (hsize ν _ (p1 μ)) (hsize μ _ (p1 ν)) (hsize ν y p0)
  have hzN : ∀ κ, |z κ - x₀ κ| ≤ (L ^ j : ℕ) := fun κ ↦ by
    rw [Int.abs_eq_natAbs]
    exact Int.ofNat_le.2 ((Finset.single_le_sum (f := fun i ↦ (z i - x₀ i).natAbs)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ κ)).trans hz)
  have hxN : ∀ κ, |x₀ κ - x₀ κ| ≤ (L ^ j : ℕ) := fun κ ↦ by
    rw [sub_self, abs_zero]; exact Int.natCast_nonneg _
  obtain ⟨W, hW, hW1, hWs⟩ := hlog z hzN
  obtain ⟨W', hW', hW1', hWs'⟩ := hlog x₀ hxN
  -- the Hölder bound
  set δ : ℝ := (((∑ i, (z i - x₀ i).natAbs : ℕ) : ℝ) / (L : ℝ) ^ j) ^ (1 / 2 : ℝ) with hδ
  have hsum : ∑ κ : Fin 4, (((x₀ κ - z κ).natAbs : ℕ) : ℝ) =
      ((∑ i, (z i - x₀ i).natAbs : ℕ) : ℝ) := by
    push_cast
    exact Finset.sum_congr rfl fun κ _ ↦ by rw [← Int.natAbs_neg, neg_sub]
  have hquot : (a0 S * ∑ κ : Fin 4, (((x₀ κ - z κ).natAbs : ℕ) : ℝ)) / sp S.L S.k j =
      ((∑ i, (z i - x₀ i).natAbs : ℕ) : ℝ) / (L : ℝ) ^ j := by
    rw [hsum, hspj]; field_simp
  have hle : a0 S * ∑ κ : Fin 4, (((x₀ κ - z κ).natAbs : ℕ) : ℝ) ≤ sp S.L S.k j := by
    rw [hsum, hspj, mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hz) h0.le
  have hw1 : ∀ y : CoverSite, (∀ κ, |y κ - x₀ κ| ≤ (L ^ j : ℕ)) →
      ∀ κ, |y κ - x₀ κ| ≤ (L ^ (m₁ + j) : ℕ) := fun y hy κ ↦
    (hy κ).trans (Int.ofNat_le.2 (by omega))
  have hH : ∀ i i', ‖(a0 S : ℂ)⁻¹ • (A i (z + coverUnit i') - A i z) -
      (a0 S : ℂ)⁻¹ • (A i (x₀ + coverUnit i') - A i x₀)‖ ≤
        K * (C * α) / sp S.L S.k j ^ 2 * δ := fun i i' ↦ by
    have h := hHold i i' x₀ z (hw1 x₀ hxN) (hw1 z hzN) hle
    rwa [hquot] at h
  -- the difference of the logarithms
  have hWW : ‖W - W'‖ ≤ 2 * (K * (C * α) * δ) * (a0 S / sp S.L S.k j) ^ 2 +
      2 * (512 * (4 * t) ^ 2) := by
    set F := (a0 S : ℂ)⁻¹ • (A ν (z + coverUnit μ) - A ν z)
    set F' := (a0 S : ℂ)⁻¹ • (A μ (z + coverUnit ν) - A μ z)
    set E := (a0 S : ℂ)⁻¹ • (A ν (x₀ + coverUnit μ) - A ν x₀)
    set E' := (a0 S : ℂ)⁻¹ • (A μ (x₀ + coverUnit ν) - A μ x₀)
    have e : W - W' = (W - (a0 S : ℂ) ^ 2 • (F - F')) - (W' - (a0 S : ℂ) ^ 2 • (E - E')) +
        (a0 S : ℂ) ^ 2 • ((F - E) - (F' - E')) := by module
    have h1 : ‖(a0 S : ℂ) ^ 2 • ((F - E) - (F' - E'))‖ ≤
        a0 S ^ 2 * (2 * (K * (C * α) / sp S.L S.k j ^ 2 * δ)) := by
      rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg h0.le]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (sq_nonneg _)
      linarith only [hH ν μ, hH μ ν]
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) h1).trans ?_)
    have h2 : a0 S ^ 2 * (2 * (K * (C * α) / sp S.L S.k j ^ 2 * δ)) =
        2 * (K * (C * α) * δ) * (a0 S / sp S.L S.k j) ^ 2 := by
      rw [div_pow]; ring
    rw [h2]
    linarith only [hWs, hWs']
  -- the plaquettes
  have hexp : ‖NormedSpace.exp (Complex.I • W) - NormedSpace.exp (Complex.I • W')‖ ≤
      3 * ‖W - W'‖ := by
    have hI : ∀ X : Mat, ‖Complex.I • X‖ = ‖X‖ := fun X ↦ by
      rw [norm_smul, Complex.norm_I, one_mul]
    refine (norm_exp_sub_exp_le norm_one.le (ρ := 1) ((hI _).trans_le hW1)
      ((hI _).trans_le hW1')).trans ?_
    rw [← smul_sub, hI]
    exact mul_le_mul_of_nonneg_right (by linarith only [Real.exp_one_lt_d9]) (norm_nonneg _)
  have htri : ∀ X Y : Mat, |hs X - hs Y| ≤ ‖X - Y‖ := fun X Y ↦ by
    have h1 := hs_add_le (X - Y) Y
    have h2 := hs_add_le (Y - X) X
    rw [sub_add_cancel] at h1 h2
    rw [SupportCont.hs_sub_comm] at h2
    have h3 := hs_le_opNorm hN (X - Y)
    exact abs_le.2 ⟨by linarith only [h2, h3], by linarith only [h1, h3]⟩
  rw [hW, hW']
  refine (htri _ _).trans ?_
  rw [sub_sub_sub_cancel_right]
  refine (hexp.trans (mul_le_mul_of_nonneg_left hWW (by norm_num))).trans ?_
  have hδ0 : 0 ≤ δ := Real.rpow_nonneg (by positivity) _
  have hq : 0 ≤ (a0 S / sp S.L S.k j) ^ 2 := sq_nonneg _
  have e : 3 * (2 * (K * (C * α) * δ) * (a0 S / sp S.L S.k j) ^ 2 + 2 * (512 * (4 * t) ^ 2)) =
      (6 * K * C * α * δ + 49152 * C ^ 2 * α * α) * (a0 S / sp S.L S.k j) ^ 2 := by
    rw [ht]; ring
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ hq
  have h1 : 0 ≤ K * C * α * α := by positivity
  have h2 : 0 ≤ C ^ 2 * α * δ := by positivity
  have h3 : 0 ≤ α * δ := by positivity
  have h4 : 0 ≤ α * α := by positivity
  linarith only [h1, h2, h3, h4]

end CoreLean.WilsonLoop

end

end
