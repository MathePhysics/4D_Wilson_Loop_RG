module

public import CoreLean.RetainedPlaquetteFieldsUniform
public import CoreLean.RetainedUnitLatticeComplex

@[expose] public section

/-! # `thm:unit-lattice`(ii), Decay, with every input discharged

The constants are chosen once and in this order: the coercivity of (i) (`GamR_coercive_final`), the Landau theorem
(`retained_landau_operators`) with both of its kernel bounds through the reblock (`landau_kernels_reblock`), the
plaquette-fields lemma (block exponent `m₁` above the threshold of the Landau theorem), the regional averages, and the
bound of `B̃` at the background (`Btil_bound_step`). At a background regular with `Mα₀ ≤ a`, the entries of the matrix
`Γ_R` of the form on the functions on `𝖻^*(Λ)` decay as `κe^{−θ|b_i − b_j|_∞}` (`GamR_entry_le`), and its inverse — the
covariance of the Gaussian measure `μ_{C^{(n)}(Λ)}` (`gaussU_eq`) — as `(2/γ₀)e^{−θ'|b_i − b_j|_∞}`
(`GamR_inv_decay`). The numbers depend on `L`, `G` and `r_M` only. -/

open scoped Matrix.Norms.L2Operator Matrix


noncomputable section

namespace CoreLean
namespace RetainedUnit

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

open Lattices SequenceAverages SequenceIndex SequenceOperators ConcretePairing PairConcrete WalkLocal CompressedInverse
  MultiscaleAverages

/-- The constant of the entry bound of `GamR_entry_le`, as a function of `h`. -/
def entryK (N : ℕ) (BK cW ε rM θ C : ℝ) (h : ℕ) : ℝ :=
  ((BK * Real.exp (θ * (2 + 4 * (3 * h + 1) : ℕ)) + Real.exp (θ * (4 * (3 * h + 1) : ℕ))) +
    ((64 * N * BK * cW * (16 * Lr h ^ 3 / r0 h rM ^ 2)) * ε * 6 / 2 +
      Fintype.card (BlockPaths.Pts h) * C ^ 2) * Real.exp (θ * (6 * (3 * h + 1) : ℕ))) *
    ((1 + 16 * Lr h ^ 3 / r0 h rM) ^ 2 * N)

/-- The constant of the entry bound of `GamC_entry_le` (the complex entries), as a function of `h`. -/
def entryKC (N : ℕ) (BK cW ε rM θ C : ℝ) (h : ℕ) : ℝ :=
  ((BK * Real.exp (θ * (2 + 4 * (3 * h + 1) : ℕ)) + Real.exp (θ * (4 * (3 * h + 1) : ℕ))) +
    ((64 * BK * ε * cW * (16 * Lr h ^ 3 / r0 h rM ^ 2)) * 6 / 2 +
      Fintype.card (BlockPaths.Pts h) * C ^ 2) * Real.exp (θ * (6 * (3 * h + 1) : ℕ))) *
    ((1 + 16 * Lr h ^ 3 / r0 h rM) ^ 2 * N)

open Classical in
/-- **`thm:unit-lattice`(ii), Decay**: there are `M₁, R₁, ϱ` (the setting's constants) and `γ₀, a, κ, θ, κ_C > 0`,
depending on `L`, `G` and `r_M` only, such that in the setting of a step (as in (i)) at a background regular with
`α₀ > 0`, `Mα₀ ≤ a`, with the real coordinate setting `σ` of the step, for every `Λ`: the kernel of `C^*Δ^{(n)}C` on the
functions on `𝖻^*(Λ)` (the complex matrix `Γ_C`, in the coordinates of an orthonormal basis of `𝔤`) satisfies
`‖Γ_C(i, j)‖ ≤ κ_Ce^{−θ|b_i − b_j|_∞}`, is invertible, and `C^{(n)}(Λ) = Γ_C⁻¹` satisfies
`‖C^{(n)}(Λ)(i, j)‖ ≤ (2/γ₀)e^{−θ_C|b_i − b_j|_∞}`, `θ_C = min(θ/2, γ₀θ/(6κ_CK))`, `K = 4 dim𝔤 (2/(1 − e^{−θ/16}))⁴ + 1`;
the same holds for the real part `Γ_R` (the matrix of the Gaussian measure `gaussU`) with `κ`. -/
theorem unit_lattice_ii_final (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    {rM : ℝ} (hrM : 0 < rM) :
    ∃ (M₁ R₁ : ℕ) (ϱ γ₀ a κ θ κC : ℝ), 0 < γ₀ ∧ 0 < a ∧ 0 < κ ∧ 0 < θ ∧ 0 < κC ∧
    ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → M₁ ≤ S.L ^ S.mM →
      6 * S.L * R₁ * M₁ ≤ S.R * S.L ^ S.mM → ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → S.Ω (n + 2) = ∅ →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)), (oldSeq S n).IsWide ΩD →
      (ΩD = Set.univ ∨ ∃ C : Set (Tor (ellT S.L S.mT)),
        C ⊆ Lattices.Lat (ellT S.L S.mT) (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k 0) ∧
        ΩD = ⋃ c ∈ C, Lattices.cell (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k 0) c) →
      (∀ z, (∃ Y₀ ∈ S.Ω (n + 1), dist z Y₀ ≤ 3 * sp S.L S.k (n + 1)) → z ∈ ΩD) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 < α₀ → RetainedGauge.RegularField S hG U α₀ →
      ((S.L ^ S.mM : ℕ) : ℝ) * α₀ ≤ a →
    ∀ {r : ℝ}, 0 < r →
      (∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r →
        (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie) →
      rM ≤ r / (16 * Lr (hS S)) →
    ∀ (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n), σ.Vref = RetainedGauge.averaged S U n →
      (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) → (∀ b, b ∈ σ.bset ↔ b ∈ bO S n) → σ.IsReal →
    ∀ Λ : Set (Tor (ellT S.L S.mT)),
      (∀ i j, |GamR hG S n ΩD U (current (PairConcrete.aC (oldSeq S n)) hG U) σ Λ i j| ≤
        κ * Real.exp (-(θ * Blocks.dinf i.1.1.2 j.1.1.2))) ∧
      IsUnit (GamR hG S n ΩD U (current (PairConcrete.aC (oldSeq S n)) hG U) σ Λ) ∧
      (∀ i j, |(GamR hG S n ΩD U (current (PairConcrete.aC (oldSeq S n)) hG U) σ Λ)⁻¹ i j| ≤
        2 / γ₀ * Real.exp (-(min (θ / 2) (γ₀ * θ / (6 * κ *
          (4 * Module.finrank ℝ (HS hG) * (2 / (1 - Real.exp (-(θ / 16)))) ^ 4 + 1))) *
            Blocks.dinf i.1.1.2 j.1.1.2))) ∧
      (∀ i j, ‖GamC hG S n ΩD U (current (PairConcrete.aC (oldSeq S n)) hG U) σ Λ i j‖ ≤
        κC * Real.exp (-(θ * Blocks.dinf i.1.1.2 j.1.1.2))) ∧
      IsUnit (GamC hG S n ΩD U (current (PairConcrete.aC (oldSeq S n)) hG U) σ Λ) ∧
      ∀ i j, ‖covU hG S n ΩD U (current (PairConcrete.aC (oldSeq S n)) hG U) σ Λ i j‖ ≤
        2 / γ₀ * Real.exp (-(min (θ / 2) (γ₀ * θ / (6 * κC *
          (4 * Module.finrank ℝ (HS hG) * (2 / (1 - Real.exp (-(θ / 16)))) ^ 4 + 1))) *
            Blocks.dinf i.1.1.2 j.1.1.2)) := by
  -- the coercivity of (i)
  obtain ⟨M₁c, R₁c, ϱc, γ₀, a₉c, hγ₀, ha₉c, hcoer⟩ := GamR_coercive_final hG hGc hconn hN R₀ hrM
  -- the Landau theorem and its kernel bounds through the reblock
  have hL3 : 3 ≤ R₀.L := R₀.three_le_L
  set h := hS R₀ with hhdef
  have hLh : R₀.L = 2 * h + 1 := SequenceAverages.L_eq R₀
  have hh1 : 1 ≤ h := by omega
  obtain ⟨M₁L, R₁L, -, h21L, ϱL, hT⟩ := retained_landau_operators R₀ G hGc hG hconn
    (ā₀ := 1) (cPair := 1) (c₄ := 1) (cRS := 1) (cDiv := 1) one_pos one_pos one_pos one_pos one_pos
  obtain ⟨a₂, δ, BK, ha₂, hδ, hBK, Bβ, hker⟩ := landau_kernels_reblock hG hT
  -- the plaquette fields, the regional averages, the bound of `B̃`
  have hexL : ∃ m, M₁L ≤ R₀.L ^ m := ⟨M₁L, (Nat.lt_pow_self (by omega : 1 < R₀.L)).le⟩
  obtain ⟨m₁, R₁P, ρP, cBox, BBox, hmMin, hm₁2, h21P, hρP, hcBox, hBBox, -, hFields⟩ :=
    RetainedVariational.retained_plaquette_fields R₀ hG hGc hconn (Nat.find hexL)
  obtain ⟨c₅, B₂, a₇, B_H, C₆, a₈, B₅, -, -, -, -, -, -, -, hF⟩ := hFields
  obtain ⟨εP, hεP, hRegP⟩ := RetainedRegionalRegularAverages.retained_regional_plaq_averages G hGc h hh1
  obtain ⟨εR, hεR, hRegR⟩ := RetainedRegionalRegularAverages.retained_regional_regular_averages G hGc h hh1
  obtain ⟨cB, hcB, hBt⟩ := Btil_bound_step hG hGc h hh1
  -- the numbers
  set Lr' : ℝ := (R₀.L : ℝ) with hLr'
  have hLr0 : (0 : ℝ) < Lr' := by rw [hLr']; exact_mod_cast R₀.Lpos
  set Cpf : ℝ := RetainedVariational.retainedPlaquetteCoefficient R₀.L R₁P BBox with hCpf
  have hCpf1 : 1 ≤ Cpf := le_max_left _ _
  set bP : ℝ := (20 * Lr' + 3 * R₁P) * Lr' ^ m₁ * Lr' ^ 3 with hbP
  have hbP0 : 0 < bP := by rw [hbP]; positivity
  set cW : ℝ := Lr' * (R₀.toContSeq).c1 1 (δ / 4) with hcW
  have hcW0 : 0 ≤ cW := by rw [hcW]; unfold Summation.ContSeq.c1; positivity
  set CB : ℝ := 4 * h + 2 ^ 16 * h with hCB
  have hCB0 : 0 ≤ CB := by rw [hCB]; positivity
  have hr0 := r0_pos (h := h) hrM
  set K₁ : ℝ := 1 + 16 * Lr h ^ 3 / r0 h rM with hK₁
  set Kc : ℝ := 64 * N * BK * cW * (16 * Lr h ^ 3 / r0 h rM ^ 2) with hKc
  have hKc0 : 0 ≤ Kc := by rw [hKc]; unfold Lr; positivity
  set θ : ℝ := δ with hθ
  set κ : ℝ := entryK N BK cW (Lr' ^ 3) rM θ CB h with hκ
  have hκ0 : 0 < κ := by
    rw [hκ, entryK, ← hK₁, ← hKc]
    have hK₁1 : 1 ≤ K₁ := by
      rw [hK₁]
      have : 0 ≤ 16 * Lr h ^ 3 / r0 h rM := by unfold Lr; positivity
      linarith
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (NeZero.pos N)
    have : 0 < Real.exp (θ * (4 * (3 * h + 1) : ℕ)) := Real.exp_pos _
    positivity
  have hκC0 : 0 < entryKC N BK cW (Lr' ^ 3) rM θ CB h := by
    unfold entryKC
    have hK₁1 : 1 ≤ 1 + 16 * Lr h ^ 3 / r0 h rM := by
      have : 0 ≤ 16 * Lr h ^ 3 / r0 h rM := by unfold Lr; positivity
      linarith
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (NeZero.pos N)
    have h1 : 0 ≤ 64 * BK * Lr' ^ 3 * cW * (16 * Lr h ^ 3 / r0 h rM ^ 2) := by unfold Lr; positivity
    have : 0 < Real.exp (θ * (4 * (3 * h + 1) : ℕ)) := Real.exp_pos _
    positivity
  set a : ℝ := min (min a₉c (cBox / bP)) (min (a₂ / (Cpf + Lr' ^ 3)) (min εP (min (εR / Lr' ^ 2) (min cB 1))))
    with ha
  have ha0 : 0 < a := by
    rw [ha]
    refine lt_min (lt_min ha₉c (div_pos hcBox hbP0)) (lt_min (div_pos ha₂ (by positivity))
      (lt_min hεP (lt_min (div_pos hεR (by positivity)) (lt_min hcB one_pos))))
  refine ⟨max M₁c (R₀.L ^ (m₁ + 3)), max R₁c (max R₁L R₁P), max ϱc (max ϱL (max ρP (max ((R₀.toContSeq).r1 1 (δ / 4))
      (4 * Real.log R₀.L / δ)))), γ₀, a, κ, θ, entryKC N BK cW (Lr' ^ 3) rM θ CB h, hγ₀, ha0, hκ0, hδ,
      hκC0, ?_⟩
  intro S n hSL hn hMM hRM6 hϱ hΩ2 ΩD hW hcells hΩD U α₀ hα₀ hU hMα r hr hLog hrMG σ hσ hcs hbs hreal Λ
  -- the inputs of the coercivity
  have hM1c : M₁c ≤ S.L ^ S.mM := (le_max_left _ _).trans hMM
  have hRM6c : 6 * S.L * R₁c * M₁c ≤ S.R * S.L ^ S.mM :=
    le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_max_left _ _)) (le_max_left _ _)) hRM6
  have hϱc : ϱc ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := (le_max_left _ _).trans hϱ
  have hαa : ((S.L ^ S.mM : ℕ) : ℝ) * α₀ ≤ a₉c := hMα.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hcoerS := hcoer S n hSL hn hM1c hRM6c hϱc hΩ2 ΩD hW hcells hΩD U α₀ hα₀ hU hαa hr hLog hrMG σ hσ hcs
    hbs hreal Λ
  -- the step: block exponents, separations, sizes
  have hhS : hS S = h := hS_eq_of_L hSL
  have hL3S : 3 ≤ S.L := S.three_le_L
  have hLS : (S.L : ℝ) = Lr' := by rw [hLr']; exact_mod_cast hSL
  have hLpos : 0 < S.L := S.Lpos
  have hMM' : S.L ^ (m₁ + 3) ≤ S.L ^ S.mM := by
    have h1 : R₀.L ^ (m₁ + 3) ≤ S.L ^ S.mM := (le_max_right _ _).trans hMM
    rwa [← hSL] at h1
  have hm₁M3 : m₁ + 3 ≤ S.mM := S.le_mM_of_pow_le hMM'
  have hm₁M : m₁ ≤ S.mM := by omega
  have hmMT : S.mM ≤ S.mT := S.mM_le
  have hmL : Nat.find hexL ≤ m₁ := hmMin
  have hM1S : M₁L ≤ S.L ^ m₁ := by
    rw [hSL]; exact (Nat.find_spec hexL).trans (Nat.pow_le_pow_right R₀.Lpos hmL)
  have hR₁le : max R₁L R₁P ≤ max R₁c (max R₁L R₁P) := le_max_right _ _
  have hMle : R₀.L ^ m₁ ≤ max M₁c (R₀.L ^ (m₁ + 3)) :=
    (Nat.pow_le_pow_right R₀.Lpos (Nat.le_add_right m₁ 3)).trans (le_max_right _ _)
  have hRMm : 6 * S.L * max R₁L R₁P * S.L ^ m₁ ≤ S.R * S.L ^ S.mM := by
    rw [hSL] at hRM6 ⊢
    exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hR₁le) hMle) hRM6
  have hR1pos : 4 ≤ max R₁L R₁P := le_trans (by omega) (le_max_left _ _)
  have hRm : R₁L * S.L ^ m₁ ≤ S.R * S.L ^ S.mM := by
    calc R₁L * S.L ^ m₁ ≤ max R₁L R₁P * S.L ^ m₁ := Nat.mul_le_mul_right _ (le_max_left _ _)
      _ ≤ 6 * S.L * max R₁L R₁P * S.L ^ m₁ :=
          Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))
      _ ≤ _ := hRMm
  have hLm1 : 1 ≤ S.L ^ m₁ := Nat.one_le_pow _ _ hLpos
  have hbig : 6 * S.L * 4 * 1 ≤ 6 * S.L * max R₁L R₁P * S.L ^ m₁ :=
    Nat.mul_le_mul (Nat.mul_le_mul_left (6 * S.L) hR1pos) hLm1
  have hRM24 : 24 * S.L ≤ S.R * S.L ^ S.mM := by
    calc 24 * S.L = 6 * S.L * 4 * 1 := by ring
      _ ≤ 6 * S.L * max R₁L R₁P * S.L ^ m₁ := hbig
      _ ≤ _ := hRMm
  have hRM4 : 4 * S.L ≤ S.R * S.L ^ S.mM := le_trans (by omega) hRM24
  have hRM5n : 5 * S.L ≤ S.R * S.L ^ S.mM := le_trans (by omega) hRM24
  have hRM5 : (5 : ℝ) * S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hRM5n
  have hϱL : ϱL ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hϱ
  have h10' : 10 * S.L ^ m₁ < S.L ^ S.mT := S.ten_mul_pow_lt_pow_mT hMM'
  have hmT1' : 1 ≤ S.mT := S.one_le_mT
  have hn8 : 4 * hS S + 8 ≤ nn (hS S) S.mT S.k n := by
    unfold nn
    rw [← SequenceAverages.L_eq]
    have h2 : S.L ^ 2 ≤ S.L ^ (S.mT + (S.k - n)) := Nat.pow_le_pow_right (by omega) (by omega)
    have hLe := SequenceAverages.L_eq S
    nlinarith only [h2, hLe, hL3S]
  have hh1S : 1 ≤ hS S := by rw [hhS]; exact hh1
  have hmT1 : 1 ≤ S.mT := S.one_le_mT
  -- the reblock
  have hWR := (isWide_reblock (oldSeq S n) m₁ hm₁M (retained_base_cells (S := oldSeq S n) hm₁M) ΩD).2 hW
  have hDR := fun (hM' : 12 ≤ S.L ^ m₁) (hR' : 12 * S.L ≤ (retainedBaseReblock (oldSeq S n) m₁ hm₁M
      (retained_base_cells (S := oldSeq S n) hm₁M)).R) =>
    gridDirichlet_reblock (oldSeq S n) m₁ hm₁M hm₁M le_rfl (retained_base_cells (S := oldSeq S n) hm₁M) hcells hM' hR'
  have hUold := regularField_oldSeq hG S n hU
  -- the numerics of the smallness
  have hM1 : (1 : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ hLpos
  have hα₀a : α₀ ≤ a := le_trans (le_mul_of_one_le_left hα₀.le hM1) hMα
  have hLmα : (S.L : ℝ) ^ m₁ * α₀ ≤ a := by
    have : (S.L : ℝ) ^ m₁ ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by
      push_cast; exact pow_le_pow_right₀ (by exact_mod_cast hLpos) hm₁M
    exact le_trans (mul_le_mul_of_nonneg_right this hα₀.le) hMα
  have hmin : ∀ {x y z : ℝ}, x ≤ min y z → x ≤ y ∧ x ≤ z := fun h' => ⟨h'.trans (min_le_left _ _),
    h'.trans (min_le_right _ _)⟩
  obtain ⟨hA1, hA2⟩ := hmin (le_refl a)
  obtain ⟨-, hA12⟩ := hmin hA1
  obtain ⟨hA21, hA22⟩ := hmin hA2
  obtain ⟨hA221, hA222⟩ := hmin hA22
  obtain ⟨hA2221, hA2222⟩ := hmin hA222
  obtain ⟨hA22221, hA22222⟩ := hmin hA2222
  have hCL0 : 0 < Cpf + Lr' ^ 3 := by positivity
  set α' : ℝ := Cpf * α₀ with hα'
  set γJ : ℝ := (S.L : ℝ) ^ 3 * α₀ with hγJ
  have hα'0 : 0 ≤ α' := by positivity
  have hγJ0 : 0 ≤ γJ := by positivity
  have hsm : (S.L : ℝ) ^ m₁ * α' + γJ ≤ a₂ := by
    have e1 : (S.L : ℝ) ^ m₁ * α' = Cpf * ((S.L : ℝ) ^ m₁ * α₀) := by rw [hα']; ring
    have e2 : γJ ≤ Lr' ^ 3 * a := by rw [hγJ, hLS]; exact mul_le_mul_of_nonneg_left hα₀a (by positivity)
    have e3 : Cpf * ((S.L : ℝ) ^ m₁ * α₀) ≤ Cpf * a := mul_le_mul_of_nonneg_left hLmα (by positivity)
    have e4 := (le_div_iff₀ hCL0).1 hA21
    rw [e1]; linarith only [e2, e3, e4]
  have hbox : bP * α₀ ≤ cBox := by
    have := (le_div_iff₀ hbP0).1 (hα₀a.trans hA12); linarith
  have hαP : α₀ ≤ εP := hα₀a.trans hA221
  have hαR : (S.L : ℝ) ^ 2 * α₀ ≤ εR := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < Lr' ^ 2)).1 (hα₀a.trans hA2221)
    rw [hLS]; linarith
  have hαB : α₀ ≤ cB := hα₀a.trans hA22221
  have hα1 : α₀ ≤ 1 := hα₀a.trans hA22222
  -- the reblock regularity (`lem:plaquette-fields`)
  have hFapp := hF (oldSeq S n) hSL hm₁M (by
      refine max_le (((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hϱ)) ?_
      have : 6 * S.L * R₁P * S.L ^ m₁ ≤ S.R * S.L ^ S.mM :=
        le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_max_right _ _))) hRMm
      have hc : ((6 * S.L * R₁P * S.L ^ m₁ : ℕ) : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hc
      rw [hLS] at hc
      have e : (((oldSeq S n).R * (oldSeq S n).L ^ (oldSeq S n).mM : ℕ) : ℝ) = (S.R : ℝ) * Lr' ^ S.mM := by
        push_cast; rw [← hLS]; rfl
      rw [e]; linarith) h10'
  obtain ⟨-, hFU, -⟩ := hFapp
  have hRW0 := (hFU U α₀ hα₀ hUold hbox).1 _ le_rfl
  have transport : ∀ {R R' : SeqDom} (e : R = R') (V : Config N (SequenceAverages.N0 R)),
      R.toDomSeq.RegWide G m₁ V (Cpf * α₀) Set.univ true →
      R'.toDomSeq.RegWide G m₁ (cast (congrArg (fun F => Config N (SequenceAverages.N0 F)) e) V) (Cpf * α₀)
        Set.univ true := by
    intro R R' e V hV; cases e; exact hV
  have hRW := transport (Lattices.SeqDom.truncate_full (retainedBaseReblock (oldSeq S n) m₁ hm₁M
    (retained_base_cells (S := oldSeq S n) hm₁M))) U hRW0
  have hcU : cast (congrArg (fun F => Config N (SequenceAverages.N0 F))
      (Lattices.SeqDom.truncate_full (retainedBaseReblock (oldSeq S n) m₁ hm₁M
        (retained_base_cells (S := oldSeq S n) hm₁M)))) U = U := cast_eq _ _
  rw [hcU] at hRW
  have hReg : (retainedBaseReblock (oldSeq S n) m₁ hm₁M (retained_base_cells (S := oldSeq S n) hm₁M)).toDomSeq.RegWide
      G m₁ U α' Set.univ := fun j hj c s hc hZ => by
    obtain ⟨u, A, h1, h2, h3, -⟩ := hRW j hj c s hc hZ
    exact ⟨u, A, h1, h2, h3, fun h' => by cases h'⟩
  -- the current
  have hJ := current_lieC_of_G hG (oldSeq S n) hGc hconn hU.1
  have hJγ : ∀ i x, vectorBlockSpacing (oldSeq S n) x ^ 3 * ‖current (aC (oldSeq S n)) hG U i x‖ ≤ γJ :=
    retained_critical_reference_current_norm (S := oldSeq S n) hG U hUold hRM4
  have hJL : ∀ i x, vectorBlockSpacing (oldSeq S n) x ^ 3 * ‖current (aC (oldSeq S n)) hG U i x‖ ≤ Lr' ^ 3 :=
    fun i x => (hJγ i x).trans (by rw [hγJ, hLS]; exact mul_le_of_le_one_right (pow_nonneg hLr0.le 3) hα1)
  -- the two kernel bounds
  obtain ⟨hKL, hKM⟩ := hker (oldSeq S n) m₁ hm₁M hSL hM1S hRm hϱL h10' ΩD hWR hDR U α' γJ hα'0 hγJ0 hU.1 hReg hJ hJγ
    hsm
  -- the summation bound of the current term
  have hRMr : ∀ {t : ℝ}, (R₀.toContSeq).r1 1 t ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      ((oldSeq S n).toContSeq).r1 1 t ≤ (((oldSeq S n).R * (oldSeq S n).L ^ (oldSeq S n).mM : ℕ) : ℝ) :=
    fun ht => by rw [CoreLean.SFBounds.r1_congr (S := oldSeq S n) hSL]; exact ht
  have hRMpos : (0 : ℝ) < ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have : 0 < S.R * S.L ^ S.mM := by omega
    exact_mod_cast this
  have hlogRM : Real.log (oldSeq S n).L / (((oldSeq S n).R * (oldSeq S n).L ^ (oldSeq S n).mM : ℕ) : ℝ) ≤ δ / 4 := by
    have h4 : 4 * Real.log R₀.L / δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans hϱ)))
    show Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ δ / 4
    have hlog : Real.log (S.L : ℝ) = Real.log (R₀.L : ℝ) := by rw [hSL]
    rw [div_le_iff₀ hRMpos, hlog]
    rw [div_le_iff₀ hδ] at h4
    linarith only [h4]
  have hsumW : ∀ q : Bp (oldSeq S n), ∑ y : Bp (oldSeq S n),
      Real.exp (-(δ / 2 * dB (oldSeq S n) y q)) * aB (oldSeq S n) y ≤ cW * aB (oldSeq S n) q := by
    intro q
    have := sum_dB_weighted_le (oldSeq S n) hδ hlogRM (hRMr ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hϱ))))) q
    rw [CoreLean.SFBounds.c1_congr (S := oldSeq S n) hSL] at this
    have e : ((oldSeq S n).L : ℝ) = Lr' := hLS
    rw [e] at this
    exact this
  -- the bound of `B̃` at the background
  have hRegP' : RetainedRegionalRegularAverages.RegionalPlaqAveragesAt G (hS S) εP := by rw [hhS]; exact hRegP
  have hRegR' : RetainedRegionalRegularAverages.RegionalAveragesAt G (hS S) εR := by rw [hhS]; exact hRegR
  have hBtS : ∀ B : Form1 N (nn (hS S) S.mT S.k n), (∀ σ z, (σ, z) ∉ bO S n → B σ z = 0) →
      ∀ w x, ‖Btil σ.Vref (up (hS S) S.mT S.k n w) (hS S) x B‖ ≤
        CB * ‖restP (AxialReference.Bm (up (hS S) S.mT S.k n w) (hS S)) B‖ := by
    intro B hB0 w x
    rw [hσ]
    have := hBt S hhS hRegP' hRegR' hU hα₀.le hαP hαR hRM4 hRM5 hn hn8 hαB B hB0 w x
    have e : (4 * ((hS S : ℕ) : ℝ) + 2 ^ 16 * ((hS S : ℕ) : ℝ)) = CB := by rw [hCB, hhS]
    rw [e] at this
    exact this
  -- the entries
  have hent : ∀ i j, |GamR hG S n ΩD U (current (PairConcrete.aC (oldSeq S n)) hG U) σ Λ i j| ≤
      κ * Real.exp (-(θ * Blocks.dinf i.1.1.2 j.1.1.2)) := by
    intro i j
    have hE := GamR_entry_le hG S n hn ΩD U σ hh1S hmT1 hGc hr hLog hrM hrMG hreal hbs hBK hKL hBK
      (by positivity) hcW0 hKM hJL hsumW hCB0 hBtS Λ hδ.le le_rfl i j
    have e1 : entryK N BK cW (Lr' ^ 3) rM θ CB (hS S) = κ := by rw [hκ, hhS]
    refine hE.trans (le_of_eq ?_)
    rw [← e1, entryK]
  have hcoer' : ∀ x : Idx hG S n σ Λ → ℝ, γ₀ * ∑ i, x i ^ 2 ≤
      x ⬝ᵥ ((GamR hG S n ΩD U (current (PairConcrete.aC (oldSeq S n)) hG U) σ Λ).mulVec x) := hcoerS
  obtain ⟨hUnit, hinv⟩ := GamR_inv_decay hG S n hn.le ΩD U _ σ Λ hγ₀ hκ0 hδ hcoer' hent
  -- the complex entries and `C^{(n)}(Λ)`
  have hentC : ∀ i j, ‖GamC hG S n ΩD U (current (PairConcrete.aC (oldSeq S n)) hG U) σ Λ i j‖ ≤
      entryKC N BK cW (Lr' ^ 3) rM θ CB h * Real.exp (-(θ * Blocks.dinf i.1.1.2 j.1.1.2)) := by
    intro i j
    have hE := GamC_entry_le hG S n hn ΩD U σ hh1S hmT1 hGc hr hLog hrM hrMG hreal hbs hBK hKL hBK
      (by positivity) hcW0 hKM hJL hsumW hCB0 hBtS Λ hδ.le le_rfl i j
    have e1 : entryKC N BK cW (Lr' ^ 3) rM θ CB (hS S) = entryKC N BK cW (Lr' ^ 3) rM θ CB h := by rw [hhS]
    refine hE.trans (le_of_eq ?_)
    rw [← e1, entryKC]
  obtain ⟨hUnitC, hinvC⟩ := covU_decay hG S n hn.le ΩD U _ σ Λ hγ₀ hκC0 hδ hcoer' hentC
  exact ⟨hent, hUnit, hinv, hentC, hUnitC, hinvC⟩

end RetainedUnit
end CoreLean

end
