module

public import CoreLean.LP5a
public import CoreLean.WilsonLoop.Core.CoarseAverage
public import CoreLean.WilsonLoop.Core.ComplexAverage
public import CoreLean.WilsonLoop.Core.DataRows
public import CoreLean.WilsonLoop.Core.GridParentCentre
public import CoreLean.WilsonLoop.Core.StraightRows
public import CoreLean.WilsonLoop.Core.TransportedData

/-!
# The data of the configurations of the walks at a complex configuration

Core, `def:component-weight`(iii), (v): the data on the layers formed from the averages `M^{n+1}(𝐔)` and `M^n(𝐔)` of a complex configuration `𝐔`: at a bond which
meets `Ω` the straight value of `M^{n+1}(𝐔)`, with the mean transport of `M^n(𝐔)` at an end outside `Ω`, and at the other bonds the straight value of `M^n(𝐔)`.
At a gauge field it is `transportedData`; at `𝐔 = e^{iX}F` it lies in `G^c`, differs from the data of `F` by a term of the order of `X`, and is holomorphic in `X`
(the proof of `lem:component-weight`(iv), "The configurations of the walks at the pair").
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open MultiscaleAverages RetainedGauge GaugeGroup Lattices LatticePaths AverageHolo

/-- **The straight extension** of a complex configuration relative to the cubes of a grid. -/
def gridExtC {n : ℕ} (g : CubeGrid n) (V : Config N g.num) : Config N n := fun μ x => if g.cubeOf x = g.cubeOf (x + unit n μ) then 1 else V μ (g.cubeOf x)

/-- **The factor of the data at an end `z` of a bond** at a complex configuration `V` of `T^{(n)}`: the mean transport of `V` outside `Ω`, and `1` in `Ω`. -/
def cOuterTransport (S : Scales) (Ω : Finset (Site S.size)) (n : ℕ) (hn : n + 1 ≤ S.k) (V : Config N (S.cellNum n)) (z : Site S.size) : GLN :=
  if z ∈ Ω then 1 else S.meanTrans hn V ((S.cells n (Nat.le_of_succ_le hn)).cubeOf z)

/-- **The data of the configurations of the walks at a complex configuration** (see the module documentation). -/
def cData (S : Scales) (Ω : Finset (Site S.size)) (n : ℕ) (hn : n + 1 ≤ S.k) (V : Config N (nn S.blockRadius S.mT S.k 0)) (i : ℕ) (μ : Fin 4)
    (y : Site (S.cellNum i)) : GLN :=
  if hi : i ≤ n + 1 then
    if (μ, y) ∈ S.bondsMeeting i (hi.trans hn) Ω then
      (cOuterTransport S Ω n hn (S.cAverage (Nat.le_of_succ_le hn) V) ((S.cells i (hi.trans hn)).centre y))⁻¹ * gridExtC (S.cellsOn hi hn) (S.cAverage hn V) μ y *
        cOuterTransport S Ω n hn (S.cAverage (Nat.le_of_succ_le hn) V) ((S.cells i (hi.trans hn)).centre (y + unit _ μ))
    else if hi' : i ≤ n then gridExtC (S.cellsOn hi' (Nat.le_of_succ_le hn)) (S.cAverage (Nat.le_of_succ_le hn) V) μ y else 1
  else 1

/-- The product `a⁻¹bc` at matrices near matrices of norm at most one with inverses of norm at most one. -/
theorem norm_inv_mul_mul_sub_le {a b c a₀ b₀ c₀ : GLN} {ε : ℝ} (hε : ε ≤ 1 / 2) (ha₀ : ‖((a₀⁻¹ : GLN) : Mat)‖ ≤ 1) (hb₀ : ‖(b₀ : Mat)‖ ≤ 1) (hc₀ : ‖(c₀ : Mat)‖ ≤ 1)
    (ha : ‖(a : Mat) - a₀‖ ≤ ε) (hb : ‖(b : Mat) - b₀‖ ≤ ε) (hc : ‖(c : Mat) - c₀‖ ≤ ε) :
    ‖((a⁻¹ * b * c : GLN) : Mat) - (a₀⁻¹ * b₀ * c₀ : GLN)‖ ≤ 10 * ε := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans ha
  -- the inverse
  have h1 : ((a⁻¹ : GLN) : Mat) - ((a₀⁻¹ : GLN) : Mat) = -(((a⁻¹ : GLN) : Mat) * ((a : Mat) - a₀) * ((a₀⁻¹ : GLN) : Mat)) := by
    rw [mul_sub, sub_mul, Units.inv_mul, one_mul, mul_assoc, Units.mul_inv, mul_one]; abel
  have h2 : ‖((a⁻¹ : GLN) : Mat) - ((a₀⁻¹ : GLN) : Mat)‖ ≤ ‖((a⁻¹ : GLN) : Mat)‖ * ε := by
    rw [h1, norm_neg]
    calc _ ≤ ‖((a⁻¹ : GLN) : Mat)‖ * ‖(a : Mat) - a₀‖ * ‖((a₀⁻¹ : GLN) : Mat)‖ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ ‖((a⁻¹ : GLN) : Mat)‖ * ε * 1 := mul_le_mul (mul_le_mul_of_nonneg_left ha (norm_nonneg _)) ha₀ (norm_nonneg _) (by positivity)
      _ = _ := mul_one _
  have h3 : ‖((a⁻¹ : GLN) : Mat)‖ ≤ 2 := by
    have h4 := norm_add_le (((a⁻¹ : GLN) : Mat) - ((a₀⁻¹ : GLN) : Mat)) ((a₀⁻¹ : GLN) : Mat)
    rw [sub_add_cancel] at h4
    have h5 := mul_le_mul_of_nonneg_left hε (norm_nonneg ((a⁻¹ : GLN) : Mat))
    linarith only [h2, h4, h5, ha₀]
  have h4 : ‖((a⁻¹ : GLN) : Mat) - ((a₀⁻¹ : GLN) : Mat)‖ ≤ 2 * ε := h2.trans (mul_le_mul_of_nonneg_right h3 hε0)
  have h5 : ‖(b : Mat)‖ ≤ 3 / 2 := by
    have h6 := norm_add_le ((b : Mat) - b₀) b₀
    rw [sub_add_cancel] at h6
    linarith only [h6, hb, hb₀, hε]
  have h6 : ‖(c : Mat)‖ ≤ 3 / 2 := by
    have h7 := norm_add_le ((c : Mat) - c₀) c₀
    rw [sub_add_cancel] at h7
    linarith only [h7, hc, hc₀, hε]
  have h7 : ((a⁻¹ * b * c : GLN) : Mat) - (a₀⁻¹ * b₀ * c₀ : GLN) = (((a⁻¹ : GLN) : Mat) - ((a₀⁻¹ : GLN) : Mat)) * ((b : Mat) * c) +
      ((a₀⁻¹ : GLN) : Mat) * (((b : Mat) - b₀) * c) + ((a₀⁻¹ : GLN) : Mat) * ((b₀ : Mat) * ((c : Mat) - c₀)) := by
    simp only [Units.val_mul]
    noncomm_ring
  rw [h7]
  have p1 : ‖(((a⁻¹ : GLN) : Mat) - ((a₀⁻¹ : GLN) : Mat)) * ((b : Mat) * c)‖ ≤ 2 * ε * (3 / 2 * (3 / 2)) :=
    (norm_mul_le _ _).trans (mul_le_mul h4 ((norm_mul_le _ _).trans (mul_le_mul h5 h6 (norm_nonneg _) (by norm_num))) (norm_nonneg _) (by positivity))
  have p2 : ‖((a₀⁻¹ : GLN) : Mat) * (((b : Mat) - b₀) * c)‖ ≤ 1 * (ε * (3 / 2)) :=
    (norm_mul_le _ _).trans (mul_le_mul ha₀ ((norm_mul_le _ _).trans (mul_le_mul hb h6 (norm_nonneg _) hε0)) (norm_nonneg _) zero_le_one)
  have p3 : ‖((a₀⁻¹ : GLN) : Mat) * ((b₀ : Mat) * ((c : Mat) - c₀))‖ ≤ 1 * (1 * ε) :=
    (norm_mul_le _ _).trans (mul_le_mul ha₀ ((norm_mul_le _ _).trans (mul_le_mul hb₀ hc (norm_nonneg _) zero_le_one)) (norm_nonneg _) zero_le_one)
  refine ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans ?_
  linarith only [p1, p2, p3, hε0]

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The data at `e^{iX}F`** (see the module documentation). -/
theorem exists_cData_moved [NeZero N] (hG : G.LieInput) (hcx : G.carrier ≤ G.complexified) (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {n : ℕ} (hn : n + 1 ≤ S.k) (Ω : Finset (Site S.size)) {Y : Finset (Site S.size)},
      (∀ hg : 1 + (n + 1) ≤ S.mT + S.k, (S.grid (1 + (n + 1)) hg).IsUnion Y) → ∀ {F : GField G S.size} {a : ℝ}, 0 ≤ a → (S.L : ℝ) ^ 2 * a ≤ c →
      (∀ y ν σ, plaqCorners y ν σ ⊆ Y → (plaqDev F (y, ν, σ) : ℝ) ≤ a * (S.spacing 0 / S.spacing n) ^ 2) →
      ∀ {i : ℕ} (hi : i ≤ n + 1) (μ : Fin 4) (y : Site (S.cellNum i)), (S.cells i (hi.trans hn)).centre y ∈ Y → (S.cells i (hi.trans hn)).centre (y + unit _ μ) ∈ Y →
        (i ≤ n ∨ (μ, y) ∈ S.bondsMeeting i (hi.trans hn) Ω) →
      let D₀ := transportedData S hr (TransportRule.mean S hr hG) Ω n hn (fieldAverage S hr (n + 1) hn F) (fieldAverage S hr n (Nat.le_of_succ_le hn) F) i μ y
      cData S Ω n hn (F.cast S.size_eq_nn).toConfig i μ y = D₀ ∧
      ∀ X : Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat, (∀ ρ z, X ρ z ∈ G.lieC) → ∀ t : ℝ, 0 < t → t ≤ c → ‖X‖ < t * ((S.L : ℝ) ^ (n + 1))⁻¹ →
        cData S Ω n hn (moveC (F.cast S.size_eq_nn).toConfig X) i μ y ∈ G.complexified ∧
        ‖((cData S Ω n hn (moveC (F.cast S.size_eq_nn).toConfig X) i μ y : GLN) : Mat) - (D₀ : GLN)‖ ≤ K * t ∧
        AnalyticAt ℂ (fun X' => ((cData S Ω n hn (moveC (F.cast S.size_eq_nn).toConfig X') i μ y : GLN) : Mat)) X := by
  obtain ⟨c₁, K₁, hc₁, hK₁, H₁⟩ := exists_cAverage_moved (N := N) hG hr L
  obtain ⟨c₂, K₂, hc₂, hK₂, H₂⟩ := exists_meanTrans_moved (N := N) hG hcx hr L
  set K : ℝ := 2 * K₁ + K₂ with hK
  have hK0 : 0 < K := by positivity
  refine ⟨min (min c₁ c₂) (1 / (2 * K)), 10 * K, lt_min (lt_min hc₁ hc₂) (by positivity), by positivity, ?_⟩
  rintro S rfl hmT n hn Ω Y hY F a ha hac hP i hi μ y hy hy' hcase D₀
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have hik : i ≤ S.k := hi.trans hn
  have hL2 : (1 : ℝ) ≤ (S.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast S.L_pos)
  have haL : a ≤ (S.L : ℝ) ^ 2 * a := le_mul_of_one_le_left ha hL2
  have ha₁ := hac.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ha₂ := hac.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hP' : ∀ y ν σ, plaqCorners y ν σ ⊆ Y → (plaqDev F (y, ν, σ) : ℝ) ≤ (S.L : ℝ) ^ 2 * a * (S.spacing 0 / S.spacing (n + 1)) ^ 2 := fun y ν σ h => by
    refine (hP y ν σ h).trans (le_of_eq ?_)
    rw [← S.spacing_zero_div_succ_sq_mul n]; ring
  obtain ⟨b, hb, hb1, hb2⟩ := S.exists_bondCells_of_isUnion hi hn (g := S.grid (1 + (n + 1)) (by omega)) (Scales.grid_side_dvd _ _ (by omega)) (by
      show 3 ≤ S.L ^ (1 + (n + 1)) / S.L ^ (n + 1)
      rw [Nat.pow_div (by omega) S.L_pos, Nat.add_sub_cancel, pow_one]
      exact S.three_le_L) (hY (by omega)) μ y hy hy'
  set F₀ : Config N (nn S.blockRadius S.mT S.k 0) := (F.cast S.size_eq_nn).toConfig with hF₀
  have hone : ‖(1 : Mat)‖ ≤ 1 := opNorm_one_le
  have hun : ∀ g : G.carrier, ‖((g : GLN) : Mat)‖ ≤ 1 := fun g => by
    have h1 := opNorm_unitary_mul _ 1 1 (G.unitary _ g.2) (Submonoid.one_mem _)
    rw [mul_one, mul_one] at h1
    exact h1.trans_le hone
  -- the straight values at an order `j ∈ {n, n + 1}`
  have hstr : ∀ {j : ℕ} (hij : i ≤ j) (hj : j ≤ S.k) {a' : ℝ}, j ≤ n + 1 → 0 ≤ a' → a' ≤ c₁ → (S.cells j hj).IsUnion (S.bondCells hn b) →
      (∀ y ν σ, plaqCorners y ν σ ⊆ Y → (plaqDev F (y, ν, σ) : ℝ) ≤ a' * (S.spacing 0 / S.spacing j) ^ 2) →
      gridExtC (S.cellsOn hij hj) (S.cAverage hj F₀) μ y = gridExt (S.cellsOn hij hj) (fieldAverage S hr j hj F) μ y ∧
      ∀ X : Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat, (∀ ρ z, X ρ z ∈ G.lieC) → ∀ t : ℝ, 0 < t → t ≤ min (min c₁ c₂) (1 / (2 * K)) →
        ‖X‖ < t * ((S.L : ℝ) ^ (n + 1))⁻¹ →
        gridExtC (S.cellsOn hij hj) (S.cAverage hj (moveC F₀ X)) μ y ∈ G.complexified ∧
        ‖((gridExtC (S.cellsOn hij hj) (S.cAverage hj (moveC F₀ X)) μ y : GLN) : Mat) - (gridExt (S.cellsOn hij hj) (fieldAverage S hr j hj F) μ y : GLN)‖ ≤ K * t ∧
        AnalyticAt ℂ (fun X' => ((gridExtC (S.cellsOn hij hj) (S.cAverage hj (moveC F₀ X')) μ y : GLN) : Mat)) X := by
    intro j hij hj a' hjn ha' ha'c hWj hPj
    unfold gridExtC gridExt
    by_cases hcub : (S.cellsOn hij hj).cubeOf y = (S.cellsOn hij hj).cubeOf (y + unit _ μ)
    · simp only [ite_eq_left hcub]
      refine ⟨rfl, fun X _ t ht _ _ => ⟨Subgroup.one_mem _, ?_, analyticAt_const⟩⟩
      refine le_of_eq_of_le ?_ (mul_pos hK0 ht).le
      exact norm_sub_eq_zero_iff.2 rfl
    · simp only [ite_eq_right hcub]
      have hc : ∀ w : Site (S.cellNum i), (S.cells j hj).cubeOf ((S.cells i hik).centre w) = (S.cellsOn hij hj).cubeOf w := fun w =>
        (CubeGrid.cubeOf_centre_eq_parent (S.cells_side_dvd_cells hik hj hij) w).trans
            (S.cubeOf_cellsOn_eq_parent hij hj w).symm
      have hst := ((S.cellsOn hij hj).cubeOf_add_unit y μ).resolve_left fun h => hcub h.symm
      have hsub : S.bondCells hj (μ, (S.cellsOn hij hj).cubeOf y) ⊆ S.bondCells hn b := by
        refine S.bondCells_subset hj hWj ?_ ?_
        · have h1 := (hWj.mem_iff_centre _).1 hb1
          rwa [hc] at h1
        · have h1 := (hWj.mem_iff_centre _).1 hb2
          exact (congrArg (fun t => (S.cells j hj).centre t ∈ S.bondCells hn b) ((hc _).trans hst)).mp h1
      obtain ⟨h1, h2⟩ := H₁ rfl hmT hj (μ, (S.cellsOn hij hj).cubeOf y) (F := F) ha' ha'c fun w ν σ h => hPj w ν σ (h.trans (hsub.trans hb))
      refine ⟨h1, fun X hX t ht htc hXn => ?_⟩
      have hXn' : ‖X‖ < t * ((S.L : ℝ) ^ j)⁻¹ := hXn.trans_le (mul_le_mul_of_nonneg_left
        (inv_anti₀ (pow_pos (by exact_mod_cast S.L_pos) _) (pow_le_pow_right₀ (by exact_mod_cast S.L_pos) hjn)) ht.le)
      obtain ⟨⟨A, hA, h3, h4⟩, h5⟩ := h2 X hX t ht (htc.trans ((min_le_left _ _).trans (min_le_left _ _))) hXn'
      refine ⟨?_, ?_, h5⟩
      · rw [h3]
        exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨A, hA, rfl⟩) (hcx (fieldAverage S hr j hj F μ _).2)
      · rw [h3, Units.val_mul, expU_val]
        have h6 : K * t ≤ 1 / 2 := by
          have h7 := mul_le_mul_of_nonneg_left (htc.trans (min_le_right _ _)) hK0.le
          have h8 : K * (1 / (2 * K)) = 1 / 2 := by field_simp
          exact h7.trans_eq h8
        have h7 : 2 * (K₁ * t) ≤ K * t := by rw [hK, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith only [hK₂]) ht.le
        have h8 : ‖Complex.I • A‖ ≤ K₁ * t := by rw [norm_smul, Complex.norm_I, one_mul]; exact h4
        have h9 := RetainedSmallField.norm_exp_sub_one_le_two (h8.trans (by linarith only [h6, h7, mul_pos hK₁ ht]))
        rw [show NormedSpace.exp (Complex.I • A) * ((fieldAverage S hr j hj F μ ((S.cellsOn hij hj).cubeOf y) : GLN) : Mat) - (fieldAverage S hr j hj F μ ((S.cellsOn hij hj).cubeOf y) : GLN) =
          (NormedSpace.exp (Complex.I • A) - 1) * ((fieldAverage S hr j hj F μ ((S.cellsOn hij hj).cubeOf y) : GLN) : Mat) by rw [sub_mul, one_mul]]
        calc _ ≤ 2 * (K₁ * t) * 1 := (norm_mul_le _ _).trans (mul_le_mul (h9.trans (mul_le_mul_of_nonneg_left h8 zero_le_two)) (hun _) (norm_nonneg _) (by positivity))
          _ ≤ K * t := (mul_one _).trans_le h7
  -- the factors at the ends
  have hout : ∀ z ∈ S.bondCells hn b, cOuterTransport S Ω n hn (S.cAverage hnk F₀) z = outerTransport (TransportRule.mean S hr hG) Ω n hn (fieldAverage S hr n hnk F) z ∧
      ∀ X : Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat, (∀ ρ z, X ρ z ∈ G.lieC) → ∀ t : ℝ, 0 < t → t ≤ min (min c₁ c₂) (1 / (2 * K)) →
        ‖X‖ < t * ((S.L : ℝ) ^ (n + 1))⁻¹ →
        cOuterTransport S Ω n hn (S.cAverage hnk (moveC F₀ X)) z ∈ G.complexified ∧
        ‖((cOuterTransport S Ω n hn (S.cAverage hnk (moveC F₀ X)) z : GLN) : Mat) - (outerTransport (TransportRule.mean S hr hG) Ω n hn (fieldAverage S hr n hnk F) z : GLN)‖ ≤ K * t ∧
        AnalyticAt ℂ (fun X' => ((cOuterTransport S Ω n hn (S.cAverage hnk (moveC F₀ X')) z : GLN) : Mat)) X := by
    intro z hz
    unfold cOuterTransport outerTransport
    by_cases hzΩ : z ∈ Ω
    · simp only [ite_eq_left hzΩ]
      refine ⟨rfl, fun X _ t ht _ _ => ⟨Subgroup.one_mem _, ?_, analyticAt_const⟩⟩
      refine le_of_eq_of_le ?_ (mul_pos hK0 ht).le
      exact norm_sub_eq_zero_iff.2 rfl
    · simp only [ite_eq_right hzΩ]
      have hpar : CubeGrid.parent (S.cells n hnk) (S.cells (n + 1) hn) ((S.cells n hnk).cubeOf z) = (S.cells (n + 1) hn).cubeOf z :=
        CubeGrid.parent_cubeOf (S.cells_side_dvd_cells hnk hn n.le_succ) z
      obtain ⟨h1, h2⟩ := H₂ rfl hmT hn b (F := F) ha (haL.trans ha₂) (fun w ν σ h => hP w ν σ (h.trans hb)) ((S.cells n hnk).cubeOf z)
        (by rw [hpar]; exact Scales.mem_bondCells.1 hz)
      refine ⟨h1, fun X hX t ht htc hXn => ?_⟩
      have hXn' : ‖X‖ < t * ((S.L : ℝ) ^ n)⁻¹ := hXn.trans_le (mul_le_mul_of_nonneg_left
        (inv_anti₀ (pow_pos (by exact_mod_cast S.L_pos) _) (pow_le_pow_right₀ (by exact_mod_cast S.L_pos) n.le_succ)) ht.le)
      obtain ⟨h3, h4, h5⟩ := h2 X hX t ht (htc.trans ((min_le_left _ _).trans (min_le_right _ _))) hXn'
      exact ⟨h3, h4.trans (mul_le_mul_of_nonneg_right (by rw [hK]; linarith only [hK₁]) ht.le), h5⟩
  have hWn : (S.cells n hnk).IsUnion (S.bondCells hn b) := (S.isUnion_bondCells hn b).of_dvd (S.cells_side_dvd_cells hnk hn n.le_succ)
  by_cases hm : (μ, y) ∈ S.bondsMeeting i hik Ω
  · obtain ⟨s1, s2⟩ := hstr hi hn le_rfl (by positivity) ha₁ (S.isUnion_bondCells hn b) hP'
    obtain ⟨p1, p2⟩ := hout _ hb1
    obtain ⟨q1, q2⟩ := hout _ hb2
    have hD : D₀ = (outerTransport (TransportRule.mean S hr hG) Ω n hn (fieldAverage S hr n hnk F) ((S.cells i hik).centre y))⁻¹ *
        gridExt (S.cellsOn hi hn) (fieldAverage S hr (n + 1) hn F) μ y *
        outerTransport (TransportRule.mean S hr hG) Ω n hn (fieldAverage S hr n hnk F) ((S.cells i hik).centre (y + unit _ μ)) := by
      show transportedData S hr _ Ω n hn _ _ i μ y = _
      rw [transportedData_of_mem hik hm, mixedData_of_mem hik hm, (fieldAverage_straightExt S hr hi hn _).1]
    have hcD : ∀ V : Config N (nn S.blockRadius S.mT S.k 0), cData S Ω n hn V i μ y = (cOuterTransport S Ω n hn (S.cAverage hnk V) ((S.cells i hik).centre y))⁻¹ * gridExtC (S.cellsOn hi hn) (S.cAverage hn V) μ y *
        cOuterTransport S Ω n hn (S.cAverage hnk V) ((S.cells i hik).centre (y + unit _ μ)) := fun V => (dite_eq_left hi).trans (ite_eq_left hm)
    refine ⟨?_, fun X hX t ht htc hXn => ?_⟩
    · rw [hcD, hD, s1, p1, q1]; rfl
    obtain ⟨s3, s4, s5⟩ := s2 X hX t ht htc hXn
    obtain ⟨p3, p4, p5⟩ := p2 X hX t ht htc hXn
    obtain ⟨q3, q4, q5⟩ := q2 X hX t ht htc hXn
    have h6 : K * t ≤ 1 / 2 := by
      have h7 := mul_le_mul_of_nonneg_left (htc.trans (min_le_right _ _)) hK0.le
      have h8 : K * (1 / (2 * K)) = 1 / 2 := by field_simp
      exact h7.trans_eq h8
    refine ⟨?_, ?_, ?_⟩
    · rw [hcD]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ p3) s3) q3
    · rw [hcD, hD, mul_assoc 10 K t]
      exact norm_inv_mul_mul_sub_le h6 (hun (outerTransport (TransportRule.mean S hr hG) Ω n hn (fieldAverage S hr n hnk F) ((S.cells i hik).centre y))⁻¹) (hun _) (hun _) p4 s4 q4
    · simp only [hcD, Units.val_mul]
      refine (AnalyticAt.fun_mul ?_ s5).fun_mul q5
      have h7 := (analyticAt_inverse (𝕜 := ℂ) (cOuterTransport S Ω n hn (S.cAverage hnk (moveC F₀ X)) ((S.cells i hik).centre y))).comp_of_eq p5 rfl
      refine h7.congr (Filter.Eventually.of_forall fun X' => ?_)
      exact Ring.inverse_unit _
  · have hin : i ≤ n := hcase.resolve_right hm
    obtain ⟨s1, s2⟩ := hstr hin hnk n.le_succ ha (haL.trans ha₁) hWn hP
    have hD : D₀ = gridExt (S.cellsOn hin hnk) (fieldAverage S hr n hnk F) μ y := by
      show transportedData S hr _ Ω n hn _ _ i μ y = _
      rw [transportedData_of_notMem hik hm, mixedData_of_notMem hik hm, (fieldAverage_straightExt S hr hin hnk _).1]
    have hcD : ∀ V : Config N (nn S.blockRadius S.mT S.k 0), cData S Ω n hn V i μ y = gridExtC (S.cellsOn hin hnk) (S.cAverage hnk V) μ y := fun V =>
      (dite_eq_left hi).trans ((ite_eq_right hm).trans (dite_eq_left hin))
    refine ⟨by rw [hcD, hD, s1], fun X hX t ht htc hXn => ?_⟩
    obtain ⟨s3, s4, s5⟩ := s2 X hX t ht htc hXn
    simp only [hcD, hD]
    exact ⟨s3, s4.trans (mul_le_mul_of_nonneg_right (by linarith only [hK0]) ht.le), s5⟩

end WilsonLoop

end CoreLean

end
