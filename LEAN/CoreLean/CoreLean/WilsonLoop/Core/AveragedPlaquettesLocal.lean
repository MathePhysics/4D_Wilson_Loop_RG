module

public import CoreLean.WilsonLoop.Core.AveragedPlaquettes

/-!
# The plaquettes of the averages on a set

The curvature of the average of a form on the plaquettes in a set of points of the coarse lattice is bounded by the curvature of the form on the plaquettes in the blocks of these
points (Core, `lem:averaged-plaquettes`, in its local form).

* `curvatureEnergyOn_smul_blockLineAverage_le`: one average.
* `Scales.curvatureEnergyOn_smul_levelAverage_le`: the averages of all orders.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open BlockPaths LatticePaths RetainedUnit AxialReference

variable {m n r : ℕ} [NeZero m] [NeZero n] {ι : Site m → Site n} {E : Type*} [NormedAddCommGroup E]

/-- The curvature on a set of plaquettes, summed by planes. -/
theorem curvatureEnergyOn_plaquettesIn_eq (A : Fin 4 × Site n → E) (W : Finset (Site n)) :
    curvatureEnergyOn A (plaquettesIn W) = ∑ π : Fin 4 × Fin 4, ∑ x, if (x, π) ∈ plaquettesIn W then ‖bondCurvature A π.1 π.2 x‖ ^ 2 else 0 := by
  classical
  have h : curvatureEnergyOn A (plaquettesIn W) = ∑ p, if p ∈ plaquettesIn W then ‖bondCurvature A p.2.1 p.2.2 p.1‖ ^ 2 else 0 := by
    rw [sum_ite_mem, univ_inter, curvatureEnergyOn]
  rw [h, Fintype.sum_prod_type_right]

omit [NeZero m] in
/-- A step of at most the side of a block from a point of a block ends in this block or in the next one. -/
theorem IsScaling.exists_ofs_add_smul_unit (hι : IsScaling (2 * r + 1 : ℕ) ι) (y : Site m) {v : Fin 4 → ℤ} (hv : InM r v) (μ : Fin 4) {a : ℕ} (ha : a ≤ 2 * r + 1) :
    ∃ v', InM r v' ∧ (∀ i ≠ μ, v' i = v i) ∧ (ofs (ι y) v + a • unit n μ = ofs (ι y) v' ∨ ofs (ι y) v + a • unit n μ = ofs (ι (y + unit m μ)) v') := by
  have h1 : ofs (ι y) v + a • unit n μ = ofs (ι y) (v + Pi.single μ (a : ℤ)) := by rw [ofs_add_single, natCast_zsmul]
  by_cases h : v μ + a ≤ r
  · refine ⟨v + Pi.single μ (a : ℤ), fun i => ?_, fun i hi => by simp [Pi.single_eq_of_ne hi], .inl h1⟩
    have := hv i
    by_cases hi : i = μ
    · subst hi; simp only [Pi.add_apply, Pi.single_eq_same]; omega
    · simpa [Pi.single_eq_of_ne hi] using this
  · refine ⟨v + Pi.single μ ((a : ℤ) - (2 * r + 1 : ℕ)), fun i => ?_, fun i hi => by simp [Pi.single_eq_of_ne hi], .inr ?_⟩
    · have := hv i
      by_cases hi : i = μ
      · subst hi; simp only [Pi.add_apply, Pi.single_eq_same]; push_cast; omega
      · simpa [Pi.single_eq_of_ne hi] using this
    · rw [h1, hι.apply_add_unit, ofs_add_single, ofs_add_single, sub_smul]
      simp only [ofs]
      abel

variable [NormedSpace ℝ E]

/-- The squares which a plaquette of the average reads lie in the blocks of its corners. -/
theorem IsScaling.mem_plaquettesIn_blocks (hι : IsScaling (2 * r + 1 : ℕ) ι) {D : Finset (Site m)} {W : Finset (Site n)}
    (hW : ∀ y ∈ D, ∀ v, InM r v → ofs (ι y) v ∈ W) {y : Site m} {μ ν : Fin 4} (hy : (y, μ, ν) ∈ plaquettesIn D) (x : Pts r) {a b : ℕ} (ha : a < 2 * r + 1)
    (hb : b < 2 * r + 1) : (ofs (ι y) (offP r x) + a • unit n μ + b • unit n ν, μ, ν) ∈ plaquettesIn W := by
  obtain ⟨hμν, hc⟩ := mem_plaquettesIn.1 hy
  have key : ∀ a' ≤ 2 * r + 1, ∀ b' ≤ 2 * r + 1, ofs (ι y) (offP r x) + a' • unit n μ + b' • unit n ν ∈ W := fun a' ha' b' hb' => by
    obtain ⟨v₁, hv₁, -, h1⟩ := hι.exists_ofs_add_smul_unit y (offP_inM r x) μ ha'
    rcases h1 with h1 | h1
    · obtain ⟨v₂, hv₂, -, h2⟩ := hι.exists_ofs_add_smul_unit y hv₁ ν hb'
      rw [h1]
      rcases h2 with h2 | h2 <;> rw [h2]
      · exact hW _ (hc (by simp [plaqCorners])) _ hv₂
      · exact hW _ (hc (by simp [plaqCorners])) _ hv₂
    · obtain ⟨v₂, hv₂, -, h2⟩ := hι.exists_ofs_add_smul_unit (y + unit m μ) hv₁ ν hb'
      rw [h1]
      rcases h2 with h2 | h2 <;> rw [h2]
      · exact hW _ (hc (by simp [plaqCorners])) _ hv₂
      · exact hW _ (hc (by simp [plaqCorners])) _ hv₂
  generalize ofs (ι y) (offP r x) = z at key
  refine mem_plaquettesIn.2 ⟨hμν, fun c hc => ?_⟩
  simp only [plaqCorners, mem_insert, mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact key a ha.le b hb.le
  · have h := key (a + 1) ha b hb.le
    rwa [succ_nsmul, show z + (a • unit n μ + unit n μ) + b • unit n ν = z + a • unit n μ + b • unit n ν + unit n μ by abel] at h
  · have h := key a ha.le (b + 1) hb
    rwa [succ_nsmul, ← add_assoc] at h
  · have h := key (a + 1) ha (b + 1) hb
    rwa [succ_nsmul, succ_nsmul, show z + (a • unit n μ + unit n μ) + (b • unit n ν + unit n ν) = z + a • unit n μ + b • unit n ν + unit n μ + unit n ν by abel] at h

/-- **The plaquettes of an average on a set** (Core, `lem:averaged-plaquettes`): the plaquettes in `D` read the plaquettes of the form in the blocks of the points of `D`. -/
theorem curvatureEnergyOn_smul_blockLineAverage_le (hι : IsScaling (2 * r + 1 : ℕ) ι) (hsize : (2 * r + 1) * m = n) (A : Fin 4 × Site n → E) {D : Finset (Site m)}
    {W : Finset (Site n)} (hW : ∀ y ∈ D, ∀ v, InM r v → ofs (ι y) v ∈ W) :
    curvatureEnergyOn (((2 * r + 1 : ℕ) : ℝ) • blockLineAverage E r ι A) (plaquettesIn D) ≤ curvatureEnergyOn A (plaquettesIn W) := by
  classical
  rw [curvatureEnergyOn_plaquettesIn_eq, curvatureEnergyOn_plaquettesIn_eq]
  refine sum_le_sum fun π _ => ?_
  obtain ⟨μ, ν⟩ := π
  dsimp only
  obtain ⟨f, hf⟩ : ∃ f : Site n → ℝ, f = fun z => if (z, μ, ν) ∈ plaquettesIn W then ‖bondCurvature A μ ν z‖ ^ 2 else 0 := ⟨_, rfl⟩
  have hf0 : ∀ z, 0 ≤ f z := fun z => by rw [hf]; dsimp only; split_ifs <;> positivity
  have hf1 : ∀ z, (z, μ, ν) ∈ plaquettesIn W → ‖bondCurvature A μ ν z‖ ^ 2 = f z := fun z hz => by rw [hf]; exact (ite_eq_left hz).symm
  rw [show (∑ x, if (x, μ, ν) ∈ plaquettesIn W then ‖bondCurvature A μ ν x‖ ^ 2 else 0) = ∑ x, f x by rw [hf]]
  have h1 : ∀ y, (if (y, μ, ν) ∈ plaquettesIn D then ‖bondCurvature (((2 * r + 1 : ℕ) : ℝ) • blockLineAverage E r ι A) μ ν y‖ ^ 2 else 0) ≤
      (((2 * r + 1 : ℕ) : ℝ) ^ 2)⁻¹ * ∑ x : Pts r, ∑ a ∈ range (2 * r + 1), ∑ b ∈ range (2 * r + 1), f (ofs (ι y) (offP r x) + a • unit n μ + b • unit n ν) := fun y => by
    split_ifs with hy
    · refine (norm_bondCurvature_smul_blockLineAverage_sq_le hι A μ ν y).trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) (by positivity))
      exact sum_congr rfl fun x _ => sum_congr rfl fun a ha => sum_congr rfl fun b hb =>
        hf1 _ (hι.mem_plaquettesIn_blocks hW hy x (mem_range.1 ha) (mem_range.1 hb))
    · exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => hf0 _)
  refine (sum_le_sum fun y _ => h1 y).trans_eq ?_
  clear h1 hf1 hf0 hf
  rw [← mul_sum, ← Fintype.sum_prod_type']
  have count := sum_sum_add_eq_card_nsmul (range (2 * r + 1) ×ˢ range (2 * r + 1)) (fun p ↦ p.1 • unit n μ + p.2 • unit n ν) f
  simp only [sum_product, card_product, card_range, ← add_assoc, ← sq] at count
  rw [(hι.bijective_ofs_offP hsize).sum_comp (fun z ↦ ∑ a ∈ range (2 * r + 1), ∑ b ∈ range (2 * r + 1), f (z + a • unit n μ + b • unit n ν)), count, nsmul_eq_mul,
    Nat.cast_pow, inv_mul_cancel_left₀]
  positivity

/-- **The plaquettes of the averages of all orders on a set** (Core, `lem:averaged-plaquettes`). -/
theorem Scales.curvatureEnergyOn_smul_levelAverage_le (S : Scales) {i : ℕ} (hi : i ≤ S.mT + S.k) (A : Fin 4 × Site S.size → E) {D : Finset (Site (S.cellNum i))}
    {W : Finset (Site S.size)} (hW : ∀ y ∈ D, ∀ v, InM (Blocks.half S.L i) v → ofs (S.levelEmbedding i hi y) v ∈ W) :
    curvatureEnergyOn ((S.L : ℝ) ^ i • S.levelAverage E i hi A) (plaquettesIn D) ≤ curvatureEnergyOn A (plaquettesIn W) := by
  have h := curvatureEnergyOn_smul_blockLineAverage_le (S.isScaling_levelEmbedding hi) (S.nn_half_cellNum hi) A hW
  rw [Blocks.two_half_add_one S.odd_L, Nat.cast_pow] at h
  exact h

end CoreLean.WilsonLoop
