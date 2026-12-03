import CoreLean.WalkBlockDirichletNorm
import CoreLean.WalkBlockDirichletComm
import CoreLean.WalkBlockInvSum

/-! Uniform constants for the Dirichlet block remainder. -/

namespace CoreLean
namespace WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldDecay SmallFieldBlocks SFBounds SFBox
  CompressedInverse SequenceOperators BlockCalc WalkIdentities
open scoped Matrix.Norms.L2Operator

/-- Use the smallest of the rates needed by the three block terms. -/
noncomputable def dirichletBlockRate (S : SeqDom) (N : ℕ) : ℝ := thetaC S N / 8

private theorem dirichletBlockRate_pos (S : SeqDom) (N : ℕ) :
    0 < dirichletBlockRate S N := div_pos (thetaC_pos S N) (by norm_num)

private theorem thetaC_le_scalar (S : SeqDom) (N : ℕ) :
    thetaC S N ≤ 1 / 64 * dsf0 S := by
  unfold thetaC
  exact min_le_left _ _

private theorem r1_of_rate_le (S : SeqDom) {η a δ : ℝ} (hη : 0 < η) (hr : η ≤ a * δ) :
    (S.toContSeq).r1 a δ ≤ (S.toContSeq).r1 1 η := by
  unfold Summation.ContSeq.r1
  rw [one_mul]
  have hl : (1 : ℝ) ≤ S.toContSeq.L := by exact_mod_cast S.Lpos
  exact max_le_max le_rfl (div_le_div_of_nonneg_left
    (by have := Real.log_nonneg hl; positivity) hη hr)

private theorem block_sum_of_rate_le (S : SeqDom) {η r : ℝ}
    (hη : 0 < η) (hr : η ≤ r)
    (hs : (S.toContSeq).r1 1 η ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (y : Bp S) :
    ∑ z : Bp S, Real.exp (-(r * dB S y z)) ≤ (S.toContSeq).c1 1 η := by
  exact (sum_exp_rate_le _ (fun z => dB_nonneg S y z) hr).trans (sum_dB_le S hη hs y)

private theorem exp_neg_le_inv {t : ℝ} (ht : 0 < t) : Real.exp (-t) ≤ t⁻¹ := by
  rw [Real.exp_neg]
  exact inv_anti₀ ht ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp t))

private theorem spacing_of_r1 (S : SeqDom) {η : ℝ} (hη : 0 < η)
    (hs : (S.toContSeq).r1 1 η ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) :
    4 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ 2 * η := by
  let RM : ℝ := (S.R * S.L ^ S.mM : ℕ)
  have hlog := Real.log_nonneg (by exact_mod_cast S.Lpos : (1 : ℝ) ≤ S.L)
  change max 1 ((16 * Real.log S.L + 4) / (1 * η)) ≤ RM at hs
  have hRM : 0 < RM := lt_of_lt_of_le zero_lt_one (le_max_left _ _ |>.trans hs)
  have hp := (div_le_iff₀ (show 0 < 1 * η by positivity)).mp (le_max_right _ _ |>.trans hs)
  change 4 * (Real.log S.L / RM) ≤ 2 * η
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hRM).mpr
  nlinarith only [hp, hlog, mul_nonneg hη.le hRM.le]

private noncomputable def localScalarConstant (S : SeqDom) (N : ℕ) : ℝ :=
  Real.sqrt N * max 0 (scalarValueCoeff S N (dsf0 S))

private noncomputable def globalScalarConstant (S : SeqDom) (N : ℕ) : ℝ :=
  96 * localScalarConstant S N * (S.toContSeq).c1 (7 / 16) (dsf0 S)

private noncomputable def blockKernelConstant (S : SeqDom) (N : ℕ) (c B : ℝ) : ℝ :=
  4 * (Real.sqrt N) ^ 2 * c * (S.L : ℝ) ^ 2 * B ^ 2

private noncomputable def middleConstant (S : SeqDom) (N : ℕ) (B : ℝ) : ℝ :=
  let δ := dsf0 S
  let Bl := localScalarConstant S N
  let K := B * (Real.sqrt N * 32 * Real.exp (6 * (7 / 16 * δ)))
  2 * Real.sqrt N * (2 * (Real.sqrt N * Real.sqrt N)) *
    (B * (K * Bl * (S.L : ℝ) ^ 2 * (S.toContSeq).c1 (7 / 64) δ) +
      (S.L : ℝ) ^ 4 * (K * Bl ^ 2 * (S.toContSeq).c1 (7 / 16) δ))

/-- The prefactor in the inverse-large-block bound for the block remainder.
The powers of the fine spacing in the Green and inverse kernels cancel. -/
noncomputable def dirichletBlockRemainderKernelConstant (S : SeqDom) (N : ℕ) (C₁ : ℝ) : ℝ :=
  let δ := dsf0 S
  let η := dirichletBlockRate S N
  let c := (S.toContSeq).c1 1 η
  let p := (S.L : ℝ) ^ 3 / η
  let Kg := blockKernelConstant S N c (globalScalarConstant S N)
  let Kl := blockKernelConstant S N c (localScalarConstant S N)
  let K := Real.sqrt N * (2 / xiC N)
  let H := (776 * max C₁ 3 * S.L + 3) * S.L
  let far := p * Kg
  let middle := p * (middleConstant S N (globalScalarConstant S N) * Real.exp (2 * (7 / 32 * δ)))
  let comm := Kl * H * (2 / (7 / 16 * δ)) * Real.sqrt N
  48 * (c * (S.L : ℝ) ^ 4 * K * (far + middle + comm))

/-- The block-kernel prefactor times the distance-summation constant. -/
noncomputable def dirichletBlockRemainderConstant (S : SeqDom) (N : ℕ) (C₁ : ℝ) : ℝ :=
  dirichletBlockRemainderKernelConstant S N C₁ * (S.toContSeq).c1 1 (dirichletBlockRate S N)

private theorem dirichletBlockRate_congr {S T : SeqDom} (h : S.L = T.L) (N : ℕ) :
    dirichletBlockRate S N = dirichletBlockRate T N := by
  have hc (V : SeqDom) : V.toContSeq.L = V.L := rfl
  simp only [dirichletBlockRate, thetaC, dsf0, kappaB, CG2, Cv, SFBounds.C2, CTh, CF,
    Csc, Summation.ContSeq.c1, hc]
  rw [h]

/-- The remainder prefactor depends on the sequence only through the lattice ratio. -/
theorem dirichletBlockRemainderConstant_congr {S T : SeqDom} (h : S.L = T.L) (N : ℕ)
    (C₁ : ℝ) : dirichletBlockRemainderConstant S N C₁ = dirichletBlockRemainderConstant T N C₁ := by
  have hc (V : SeqDom) : V.toContSeq.L = V.L := rfl
  have hη := dirichletBlockRate_congr h N
  simp only [dirichletBlockRemainderConstant, dirichletBlockRemainderKernelConstant, hη, blockKernelConstant, middleConstant,
    globalScalarConstant, localScalarConstant, scalarValueCoeff, Cv, SFBounds.C2, CTh, CF,
    Csc, dsf0, Summation.ContSeq.c1, hc]
  rw [h]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 6000 in
-- The reference sequence serves only to evaluate constants at the fixed ratio.
/-- Choose the block sizes uniformly at fixed lattice ratio and matrix
dimension. Both summation conditions and both remainder smallness
conditions then hold for all sufficiently large blocks. -/
theorem exists_dirichlet_block_sizes_half (L N : ℕ) (hL : 3 ≤ L)
    (a C₁ C₂ : ℝ) (hC₂ : 0 ≤ C₂) :
    ∃ e₀ m_w : ℕ, 3 ≤ m_w ∧ ∀ (S : SeqDom), S.L = L → e₀ ≤ S.mM → m_w ≤ S.mM →
      1 ≤ S.R → ∀ e : ℕ, e₀ ≤ e → ∀ α : ℝ, α ≤ a →
        (S.toContSeq).r1 1 (dirichletBlockRate S N) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) ∧
        (S.toContSeq).r1 1 (dirichletBlockRate S N) ≤ ((S.L ^ e : ℕ) : ℝ) ∧
        48 * (Cw S N (dsf0 S) α C₁ C₂ / (S.L : ℝ) ^ S.mM) *
          (S.toContSeq).c1 (7 / 16) (dsf0 S) ≤ 1 / 2 ∧
        2 * dirichletBlockRemainderConstant S N C₁ < (S.L : ℝ) ^ S.mM := by
  by_cases hex : ∃ S₀ : SeqDom, S₀.L = L
  swap
  · exact ⟨0, 3, le_rfl, fun S hS => (hex ⟨S, hS⟩).elim⟩
  obtain ⟨S₀, hS₀⟩ := hex
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  let r := S₀.toContSeq.r1 1 (dirichletBlockRate S₀ N)
  let k := Cw S₀ N (dsf0 S₀) a C₁ C₂ * S₀.toContSeq.c1 (7 / 16) (dsf0 S₀)
  let b := 2 * dirichletBlockRemainderConstant S₀ N C₁
  obtain ⟨e₀, he₀⟩ := pow_unbounded_of_one_lt r hL1
  obtain ⟨m₀, hm₀⟩ := pow_unbounded_of_one_lt (max (96 * |k|) b) hL1
  refine ⟨e₀, max 3 m₀, le_max_left _ _, ?_⟩
  intro S hS hs hm hR e he α hα
  have hST : S.L = S₀.L := hS.trans hS₀.symm
  have hr : S.toContSeq.r1 1 (dirichletBlockRate S N) = r := by
    rw [dirichletBlockRate_congr hST N]
    have hc (V : SeqDom) : V.toContSeq.L = V.L := rfl
    simp only [r, Summation.ContSeq.r1, hc, hST]
  have hp (i : ℕ) (hi : e₀ ≤ i) : r ≤ (S.L : ℝ) ^ i := by
    rw [hS]
    exact he₀.le.trans (pow_le_pow_right₀ hL1.le hi)
  have hM : (L : ℝ) ^ m₀ ≤ (S.L : ℝ) ^ S.mM := by
    rw [hS]
    exact pow_le_pow_right₀ hL1.le ((le_max_right _ _).trans hm)
  have hM₀ : 0 < (S.L : ℝ) ^ S.mM := by rw [hS]; positivity
  have hR' : (1 : ℝ) ≤ S.R := by exact_mod_cast hR
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hr, Nat.cast_mul, Nat.cast_pow]
    exact (hp _ hs).trans (le_mul_of_one_le_left hM₀.le hR')
  · rw [hr, Nat.cast_pow]
    exact hp e he
  · let c := S.toContSeq.c1 (7 / 16) (dsf0 S)
    have hc : 0 ≤ c := by dsimp [c, Summation.ContSeq.c1]; positivity
    have hk : Cw S N (dsf0 S) α C₁ C₂ * c ≤ |k| := by
      apply (mul_le_mul_of_nonneg_right (Cw_mono S hα C₁ C₂ hC₂) hc).trans
      dsimp only [c, k]
      rw [Cw_c1_congr S S₀ hST]
      exact le_abs_self _
    change 48 * (Cw S N (dsf0 S) α C₁ C₂ / (S.L : ℝ) ^ S.mM) * c ≤ 1 / 2
    rw [show 48 * (Cw S N (dsf0 S) α C₁ C₂ / (S.L : ℝ) ^ S.mM) * c =
      48 * (Cw S N (dsf0 S) α C₁ C₂ * c) / (S.L : ℝ) ^ S.mM by ring]
    apply (div_le_iff₀ hM₀).mpr
    have hb := (le_max_left (96 * |k|) b).trans (hm₀.le.trans hM)
    linarith only [hk, hb]
  · rw [dirichletBlockRemainderConstant_congr hST N]
    change b < (S.L : ℝ) ^ S.mM
    exact (lt_of_le_of_lt (le_max_right (96 * |k|) b) hm₀).trans_le hM

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 6000 in
-- The reference sequence serves only to evaluate constants at the fixed ratio.
/-- Choose the block sizes uniformly at fixed lattice ratio and matrix
dimension. Both summation conditions and both remainder smallness
conditions then hold for all sufficiently large blocks. -/
theorem exists_dirichlet_block_sizes (L N : ℕ) (hL : 3 ≤ L)
    (a C₁ C₂ : ℝ) (hC₂ : 0 ≤ C₂) :
    ∃ e₀ m_w : ℕ, 3 ≤ m_w ∧ ∀ (S : SeqDom), S.L = L → e₀ ≤ S.mM → m_w ≤ S.mM →
      1 ≤ S.R → ∀ e : ℕ, e₀ ≤ e → ∀ α : ℝ, α ≤ a →
        (S.toContSeq).r1 1 (dirichletBlockRate S N) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) ∧
        (S.toContSeq).r1 1 (dirichletBlockRate S N) ≤ ((S.L ^ e : ℕ) : ℝ) ∧
        48 * (Cw S N (dsf0 S) α C₁ C₂ / (S.L : ℝ) ^ S.mM) *
          (S.toContSeq).c1 (7 / 16) (dsf0 S) ≤ 1 / 2 ∧
        dirichletBlockRemainderConstant S N C₁ < (S.L : ℝ) ^ S.mM := by
  obtain ⟨e₀, m_w, hm, h⟩ := exists_dirichlet_block_sizes_half L N hL a C₁ C₂ hC₂
  refine ⟨e₀, m_w, hm, ?_⟩
  intro S hL' heM hmM hR e he α hα
  obtain ⟨hR₁, hR₂, hscalar, hblock⟩ := h S hL' heM hmM hR e he α hα
  have hM : 0 < (S.L : ℝ) ^ S.mM := by rw [hL']; positivity
  have hlt (B M : ℝ) (hm : 0 < M) (hb : 2 * B < M) : B < M := by linarith only [hm, hb]
  exact ⟨hR₁, hR₂, hscalar, hlt _ _ hM hblock⟩

theorem dirichletBlockRemainderKernelConstant_nonneg (S : SeqDom) (N : ℕ) (C₁ : ℝ) :
    0 ≤ dirichletBlockRemainderKernelConstant S N C₁ := by
  have hC3 : 0 ≤ max C₁ (3 : ℝ) := le_max_of_le_right (by norm_num)
  have hs := dsf0_pos S
  have hη := dirichletBlockRate_pos S N
  dsimp only [dirichletBlockRemainderKernelConstant, blockKernelConstant, middleConstant,
    globalScalarConstant, localScalarConstant, Summation.ContSeq.c1, xiC]
  positivity

private theorem scalarValueCoeff_cubeT {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM)
    (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
    (hq : (WalkBridge.toDomains S hM hR).InD q)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM) (N : ℕ) (δ : ℝ) :
    scalarValueCoeff (cubeT hM hR hq hme heM) N δ = scalarValueCoeff S N δ := by
  unfold scalarValueCoeff
  rw [L_cubeT, Csc_cubeT, Cv_cubeT]

private theorem scalar_denominator_bound (S : SeqDom) (N : ℕ) {α C₁ C₂ : ℝ}
    (hhalf : 48 * (Cw S N (dsf0 S) α C₁ C₂ / (S.L : ℝ) ^ S.mM) *
      (S.toContSeq).c1 (7 / 16) (dsf0 S) ≤ 1 / 2) :
    let c := (S.toContSeq).c1 (7 / 16) (dsf0 S)
    let r := 48 * max 0 (Cw S N (dsf0 S) α C₁ C₂ / (S.L : ℝ) ^ S.mM) * c
    0 < 1 - r ∧
      48 * localScalarConstant S N * c / (1 - r) ≤ globalScalarConstant S N := by
  dsimp only
  set c := (S.toContSeq).c1 (7 / 16) (dsf0 S)
  set k := Cw S N (dsf0 S) α C₁ C₂ / (S.L : ℝ) ^ S.mM
  let r := 48 * max 0 k * c
  change 0 < 1 - r ∧ _
  have hc : 0 ≤ c := by dsimp [c, Summation.ContSeq.c1]; positivity
  have hr : r ≤ 1 / 2 := by
    by_cases hk : 0 ≤ k
    · simpa only [r, max_eq_right hk] using hhalf
    · simp [r, max_eq_left (le_of_not_ge hk)]
  have hp : 0 < 1 - r := by linarith
  refine ⟨hp, ?_⟩
  have hl : 0 ≤ localScalarConstant S N := by unfold localScalarConstant; positivity
  unfold globalScalarConstant
  apply (div_le_iff₀ hp).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hr (mul_nonneg hl hc)]

private theorem middle_coeff_uniform {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM)
    (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
    (hq : (WalkBridge.toDomains S hM hR).InD q)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM) (N : ℕ) {α C₁ C₂ : ℝ}
    (hhalf : 48 * (Cw S N (dsf0 S) α C₁ C₂ / (S.L : ℝ) ^ S.mM) *
      (S.toContSeq).c1 (7 / 16) (dsf0 S) ≤ 1 / 2) :
    let A := SequenceAverages.a0 S
    let M := (S.L : ℝ) ^ S.mM
    let δ := dsf0 S
    let η := dirichletBlockRate S N
    blockMiddleCoeff S (cubeT hM hR hq hme heM) N α C₁ C₂ ≤
      A ^ 4 * (middleConstant S N (globalScalarConstant S N) * Real.exp (2 * (7 / 32 * δ))) *
        (((S.L : ℝ) ^ 3 / η) / M) := by
  dsimp only
  let A := SequenceAverages.a0 S
  let M := (S.L : ℝ) ^ S.mM
  let δ := dsf0 S
  let η := dirichletBlockRate S N
  let σ := 7 / 32 * δ
  let c := (S.toContSeq).c1 (7 / 16) δ
  let r := 48 * max 0 (Cw S N δ α C₁ C₂ / M) * c
  let B := 48 * localScalarConstant S N * c / (1 - r)
  obtain ⟨hden, hB⟩ := scalar_denominator_bound S N hhalf
  change 0 < 1 - r at hden
  change B ≤ globalScalarConstant S N at hB
  have hc : 0 ≤ c := by dsimp [c, Summation.ContSeq.c1]; positivity
  have hc' : 0 ≤ (S.toContSeq).c1 (7 / 64) δ := by
    unfold Summation.ContSeq.c1
    positivity
  have hB₀ : 0 ≤ B := by dsimp only [B, localScalarConstant]; positivity
  have hG₀ : 0 ≤ globalScalarConstant S N := hB₀.trans hB
  have hl : 0 ≤ localScalarConstant S N := by unfold localScalarConstant; positivity
  have hA := SequenceAverages.a0_pos S
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hM₀ : 0 < M := pow_pos hL _
  have hη := dirichletBlockRate_pos S N
  have hδ := dsf0_pos S
  have hησ : η ≤ σ := by
    dsimp only [η, σ, dirichletBlockRate, δ]
    linarith only [thetaC_le_scalar S N, hδ]
  have hrate : Real.exp (-(σ * (M / (S.L : ℝ) ^ 3 - 2))) ≤
      Real.exp (2 * σ) * (((S.L : ℝ) ^ 3 / η) / M) := by
    have he : -(σ * (M / (S.L : ℝ) ^ 3 - 2)) = 2 * σ + -(σ * (M / (S.L : ℝ) ^ 3)) := by ring
    rw [he, Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    calc
      _ ≤ Real.exp (-(η * (M / (S.L : ℝ) ^ 3))) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hησ (by positivity)))
      _ ≤ (η * (M / (S.L : ℝ) ^ 3))⁻¹ := exp_neg_le_inv (by positivity)
      _ = _ := by field_simp
  have heq : blockMiddleCoeff S (cubeT hM hR hq hme heM) N α C₁ C₂ =
      A ^ 4 * middleConstant S N B * Real.exp (-(σ * (M / (S.L : ℝ) ^ 3 - 2))) := by
    simp only [blockMiddleCoeff, scalarValueCoeff_cubeT, a0_cubeT, c1_cubeT, middleConstant,
      localScalarConstant, B, c, r, A, M, δ, σ]
    field_simp [hA.ne']
  rw [heq]
  calc
    _ ≤ A ^ 4 * middleConstant S N (globalScalarConstant S N) *
        Real.exp (-(σ * (M / (S.L : ℝ) ^ 3 - 2))) := by
      dsimp only [middleConstant]
      gcongr
    _ ≤ A ^ 4 * middleConstant S N (globalScalarConstant S N) *
        (Real.exp (2 * σ) * (((S.L : ℝ) ^ 3 / η) / M)) := by
      apply mul_le_mul_of_nonneg_left hrate
      dsimp only [middleConstant]
      positivity
    _ = _ := by dsimp only [A, M, σ, δ, η]; ring

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat
local notation "Op" => Module.End ℂ Form

open scoped Classical in
set_option maxHeartbeats 6500000 in
-- Each estimate uses the same summation rate, and physical units cancel.
/-- The actual compressed block remainder has an order-zero kernel
bounded by the uniform prefactor divided by the large-block size. -/
theorem blockDirichlet_remainder_bound_of_size (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {α C1 C2 : ℝ} (hC10 : 0 ≤ C1)
    (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C2 * (|a| * |b|))
    (hRM : (S.toContSeq).r1 1 (dirichletBlockRate S N) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlRM : (S.toContSeq).r1 1 (dirichletBlockRate S N) ≤ ((S.L ^ e : ℕ) : ℝ))
    (hhalf : 48 * (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) *
      (S.toContSeq).c1 (7 / 16) (dsf0 S) ≤ 1 / 2)
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      Nonempty (ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q) U α (dsf0 S)))
    (hKunit : ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piD (scalarCubeDir hM hR hme heM hD q))
        (scalarCubeOp hM hR hme heM hD U q)))
    (hcomm : ∀ f, SequenceOperators.piF0 hG Set.univ (DeltaS S.toDomSeq U (Wf S U) f) =
      DeltaS S.toDomSeq U (Wf S U) (SequenceOperators.piF0 hG Set.univ f))
    (hU : ∀ μ x (Z : Mat), ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWT : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q), let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y, ∀ Z : Mat,
        ‖Ad (Wf T U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf T U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hcommT : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q), let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ f, piF0 hG Set.univ (DeltaS T.toDomSeq U (Wf T U) f) =
        DeltaS T.toDomSeq U (Wf T U) (piF0 hG Set.univ f))
    (hloc : ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let C : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
      ∀ (b b' : SequenceIndex.BPt T) (Z : Mat),
        hs (blockInvD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C
          (Pi.single b' Z) b) ≤ KcC S N * (((S.L : ℝ) ^ (4 * T.toDomSeq.sc (ptOfBP T b))))⁻¹ *
            (Real.exp (-(thetaC S N * T.dF (ptOfBP T b) (ptOfBP T b'))) * hs Z))
 :
    let D := S.ef ⁻¹' ΩD
    let E := blockSiteCorner hG S D
    let X := blockSiteOp hG S D U
    let H : (WalkBridge.toScales S hM hR).Idx → Op := hCDir S hM hR hD
    let L := blockDirichletLocalInv hM hR hme heM hD hG U
    let Y := blockDirichletMixed hM hR hme heM hD hG U
    let Xl := blockDirichletLocalOp hM hR hme heM hD hG U
    BB (aB S) (dB S) (((-∑ q, RCterm' X (Y q) (Xl q) (chiq hM hR q) (H q) (L q)) * E) : Op)
      (nrmD S) (nrmD S) Finset.univ Finset.univ
      (dirichletBlockRemainderKernelConstant S N C1 / (S.L : ℝ) ^ S.mM) 0 (thetaC S N / 2) := by
  classical
  dsimp only
  let A := SequenceAverages.a0 S
  let D := S.ef ⁻¹' ΩD
  let δ := dsf0 S
  let θ := thetaC S N
  let η := dirichletBlockRate S N
  let c := (S.toContSeq).c1 1 η
  let M := (S.L : ℝ) ^ S.mM
  let p := ((S.L : ℝ) ^ 3 / η) / M
  let Bg := A ^ 2 * globalScalarConstant S N
  let Bl := A ^ 2 * localScalarConstant S N
  let Kg := blockKernelConstant S N c Bg
  let Kl := blockKernelConstant S N c Bl
  let K := Real.sqrt N * KcC S N
  let H := (776 * max C1 3 * S.L + 3) * S.L
  let Bm := A ^ 4 * (middleConstant S N (globalScalarConstant S N) * Real.exp (2 * (7 / 32 * δ))) * p
  let bF := c * (S.L : ℝ) ^ 4 * (Kg * K) * p
  let bM := c * (S.L : ℝ) ^ 4 * (Bm * K)
  let bC := c * (S.L : ℝ) ^ 4 * ((Kl * (H / M) * (2 / (7 / 16 * δ))) * K) * Real.sqrt N
  have hA := SequenceAverages.a0_pos S
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hM₀ : 0 < M := pow_pos hL _
  have hθ : 0 < θ := thetaC_pos S N
  have hη : 0 < η := dirichletBlockRate_pos S N
  have hδ : 0 < δ := dsf0_pos S
  have hθδ : θ ≤ 1 / 64 * δ := thetaC_le_scalar S N
  have hηθ : η = θ / 8 := rfl
  have hc : 0 ≤ c := by dsimp [c, Summation.ContSeq.c1]; positivity
  have hc₁ : 0 ≤ (S.toContSeq).c1 (7 / 16) δ := by unfold Summation.ContSeq.c1; positivity
  have hc₂ : 0 ≤ (S.toContSeq).c1 (7 / 64) δ := by unfold Summation.ContSeq.c1; positivity
  have hK : 0 ≤ K := mul_nonneg (Real.sqrt_nonneg _) (KcC_nonneg S N)
  have hBl : 0 ≤ localScalarConstant S N := by unfold localScalarConstant; positivity
  have hBg : 0 ≤ globalScalarConstant S N := by unfold globalScalarConstant; positivity
  have hKg : 0 ≤ Kg := by dsimp only [Kg, blockKernelConstant]; positivity
  have hKl' : 0 ≤ Kl := by dsimp only [Kl, blockKernelConstant]; positivity
  have hp : 0 ≤ p := by dsimp only [p]; positivity
  have hBm : 0 ≤ Bm := by dsimp only [Bm, middleConstant]; positivity
  have hH : 0 ≤ H := by
    dsimp only [H]
    have : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
    positivity
  have hbudget : 48 * (bF + bM + bC) = dirichletBlockRemainderKernelConstant S N C1 / M := by
    have hKg' : Kg = A ^ 4 * blockKernelConstant S N c (globalScalarConstant S N) := by
      dsimp only [Kg, Bg, blockKernelConstant]
      ring
    have hKl'' : Kl = A ^ 4 * blockKernelConstant S N c (localScalarConstant S N) := by
      dsimp only [Kl, Bl, blockKernelConstant]
      ring
    have hscale : A ^ 4 * K = Real.sqrt N * (2 / xiC N) := by
      dsimp only [K, A, KcC]
      calc
        _ = ((SequenceAverages.a0 S) ^ 4 * ((SequenceAverages.a0 S) ^ 4)⁻¹) *
            (Real.sqrt N * (2 / xiC N)) := by ring
        _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ hA.ne'), one_mul]
    calc
      _ = 48 * (c * (S.L : ℝ) ^ 4 * (A ^ 4 * K) *
          ((((S.L : ℝ) ^ 3 / η) * blockKernelConstant S N c (globalScalarConstant S N) +
            ((S.L : ℝ) ^ 3 / η) *
              (middleConstant S N (globalScalarConstant S N) * Real.exp (2 * (7 / 32 * δ))) +
            blockKernelConstant S N c (localScalarConstant S N) * H *
              (2 / (7 / 16 * δ)) * Real.sqrt N) / M)) := by
        dsimp only [bF, bM, bC, Bm, p]
        rw [hKg', hKl'']
        ring
      _ = _ := by
        rw [hscale]
        dsimp only [dirichletBlockRemainderKernelConstant, H, δ, η, c]
        ring
  have hs716 := (r1_of_rate_le S hη (show η ≤ 7 / 16 * δ by linarith)).trans hRM
  have hs764 := (r1_of_rate_le S hη (show η ≤ 7 / 64 * δ by linarith)).trans hRM
  have hsmall := hhalf.trans_lt (by norm_num : (1 / 2 : ℝ) < 1)
  have hε := spacing_of_r1 S hη hRM
  have hεg : 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ 7 / 64 * δ := by
    linarith only [hε, hθδ, hηθ, hδ]
  have hF := block_scalar_green_kernel hG hM hR hme heM hD U hM3 hC10 hC1 hC20 hC2
    hs716 hframe hKunit hsmall hcomm
  let cG := (S.toContSeq).c1 (7 / 16) δ
  let rG := 48 * max 0 (Cw S N δ α C1 C2 / M) * cG
  obtain ⟨_, hcoef⟩ := scalar_denominator_bound S N hhalf
  have hcoef' : A ^ 2 * Real.sqrt N * (48 * max 0 (scalarValueCoeff S N δ) * cG / (1 - rG)) ≤ Bg := by
    calc
      _ = A ^ 2 * (48 * localScalarConstant S N * cG / (1 - rG)) := by
        unfold localScalarConstant
        dsimp only [δ]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcoef (sq_nonneg _)
  let F := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
  have hF' (f : Form) (y : Bp S) :
      nrmB S (F f) y ≤ Bg * (S.L : ℝ) ^ (2 * S.toDomSeq.sc y.1) *
        ∑ z : Bp S, Real.exp (-(7 / 16 * δ * S.dF y.1 z.1)) * nrmB S f z := by
    refine (hF f y).trans ?_
    have hsum₀ : 0 ≤ ∑ z : Bp S, Real.exp (-(7 / 16 * δ * S.dF y.1 z.1)) * nrmB S f z :=
      Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef' (by positivity)) hsum₀
  have h7 : (1 / 2 : ℝ) * (7 / 16 * δ) / 2 = 7 / 64 * δ := by ring
  have hbig := block_site_kernel_bound hG S D U F hWS
    (B := Bg) (ρ := 7 / 16 * δ) (c := c) (by dsimp only [Bg]; positivity) (by positivity) hc hF'
    (by rw [h7]; exact hεg)
    (by rw [h7]; exact block_sum_of_rate_le S hη (by linarith only [hθδ, hηθ, hδ]) hRM)
  have hX : BB (aB S) (dB S) (blockSiteOp hG S D U) (nrmD S) (nrmD S)
      Finset.univ Finset.univ Kg 4 (7 / 32 * δ) := by
    have hb : (2 * Real.sqrt N * (c * (S.L : ℝ) ^ 2 * (Bg * Bg) * 2)) * Real.sqrt N = Kg := by
      unfold Kg blockKernelConstant
      ring
    rw [hb, show (1 - 1 / 2 : ℝ) * (7 / 16 * δ) = 7 / 32 * δ by ring] at hbig
    exact hbig
  rw [← hbudget]
  refine blockDirichlet_remainder_bound_of_terms hM hR hme heM hD hG U hM3
    (by dsimp only [bF]; positivity) (by dsimp only [bM]; positivity) (by dsimp only [bC]; positivity) ?_
  intro q hq
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let C : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
  have hTRM : (T.toContSeq).r1 1 η ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    have hm : T.R * T.L ^ T.mM = S.L ^ e := by
      change S.L ^ (e - m') * S.L ^ m' = S.L ^ e
      rw [← pow_add]
      congr 1
      omega
    rw [hm, r1_cubeT hM hR hqt hme heM]
    exact hlRM
  have hTε := spacing_of_r1 T hη hTRM
  have hT716 := (r1_of_rate_le T hη (show η ≤ 7 / 16 * δ by linarith)).trans hTRM
  have hTc : (T.toContSeq).c1 1 η = c := c1_cubeT hM hR hqt hme heM _ _
  have hθ₁ : min (7 / 32 * δ) θ = θ := min_eq_right (by linarith)
  have hθ₂ : min (7 / 64 * δ) θ = θ := min_eq_right (by linarith)
  have hθ₃ : min (7 / 16 * δ / 2) θ = θ := min_eq_right (by linarith)
  have hsmallS : 4 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ θ / 4 := by
    linarith only [hε, hηθ]
  have hsmallT : 4 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ θ / 4 := by
    linarith only [hTε, hηθ]
  have hsFar := block_sum_of_rate_le S hη (r := θ / 8) (le_of_eq hηθ) hRM
  have hsMid := block_sum_of_rate_le S hη (r := θ / 4) (by linarith) hRM
  have hInv := blockDirichlet_windowed_inv_bound hM hR hme heM hD hG U
    (KcC_nonneg S N) hθ.le hloc q hq
  have hFar := blockDirichlet_far_remainder_bound hG hM hR hme heM hD U q hq
    hKg (by positivity : 0 ≤ 7 / 32 * δ) hK hθ.le hX hInv
    (by rw [hθ₁]; exact hsmallS) (by rw [hθ₁]; exact hsFar)
  have hMid := blockDirichlet_middle_remainder_bound hM hR hme heM hD hG U hM3 hC10 hC1 hC20 hC2
    hs716 hframe hKunit hsmall hcomm q hq hU hWS (hWT q hq) (hcommT q hq)
    (hεg.trans (by linarith)) hs764 hT716 (KcC_nonneg S N) hθ.le hloc
    (by rw [hθ₂]; exact hsmallS) (by rw [hθ₂]; exact hsMid)
  have hKlocal : IsUnit (ckern (piD C) (DeltaS T.toDomSeq U (Wf T U))) := by
    have hop : scalarCubeOp hM hR hme heM hD U q =
        (show Op from DeltaS T.toDomSeq U (Wf T U)) := by
      simp only [scalarCubeOp, dite_eq_left hq]
      rfl
    have key := hKunit q hq
    rw [hop] at key
    exact key
  have hFT := clipped_block_scalar_green_kernel hG T U C (hframe q hq).some (hcommT q hq) hKlocal
  have haT : SequenceAverages.a0 T = A := rfl
  have hvT : scalarValueCoeff T N (dsf0 S) = scalarValueCoeff S N (dsf0 S) :=
    scalarValueCoeff_cubeT hM hR hqt hme heM N _
  have hXl' := block_site_kernel_bound hG T C U
    (Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C) (hWT q hq)
    (B := Bl) (ρ := 7 / 8 * δ) (c := c) (by dsimp only [Bl]; positivity) (by positivity) hc
    (fun f y => by
      have h := hFT f y
      dsimp only at h
      simpa only [Bl, localScalarConstant, δ, haT, hvT, ← mul_assoc] using h)
    (by linarith only [hTε, hθδ, hηθ, hδ])
    (fun y => (block_sum_of_rate_le T hη (by linarith only [hθδ, hηθ, hδ]) hTRM y).trans_eq hTc)
  have hXl : BB (aB T) (dB T) (blockSiteOp hG T C U) (nrmD T) (nrmD T)
      Finset.univ Finset.univ Kl 4 (7 / 16 * δ) := by
    have hb : (2 * Real.sqrt N * (c * (T.L : ℝ) ^ 2 * (Bl * Bl) * 2)) * Real.sqrt N = Kl := by
      simp only [Kl, blockKernelConstant, T, L_cubeT]
      ring
    rw [hb, show (1 - 1 / 2 : ℝ) * (7 / 8 * δ) = 7 / 16 * δ by ring] at hXl'
    exact hXl'
  have hIl := block_site_inverse_bound hG T C U (KcC_nonneg S N) (hloc q hq)
  have hComm := blockDirichlet_comm_remainder_bound hM hR hme heM hD hG U q hq
    hKl' (show 0 < 7 / 16 * δ by positivity) hK hθ.le hC10 hC1 hXl hIl
    (by rw [hθ₃]; exact hsmallT)
    (by
      dsimp only
      rw [hθ₃]
      intro y
      exact (block_sum_of_rate_le T hη (by linarith) hTRM y).trans_eq hTc)
  simp only [hθ₁] at hFar
  simp only [show min (7 / 64 * dsf0 S) θ = θ from hθ₂] at hMid
  simp only [hθ₃] at hComm
  have hpFar : Real.exp (-(θ / 8 * (M / (S.L : ℝ) ^ 3))) ≤ p := by
    refine (exp_neg_le_inv (show 0 < θ / 8 * (M / (S.L : ℝ) ^ 3) by positivity)).trans_eq ?_
    dsimp only [p]
    rw [← hηθ]
    field_simp
  have hFcoeff :
      c * (S.L : ℝ) ^ 4 * (Kg * K) * Real.exp (-(θ / 8 * (M / (S.L : ℝ) ^ 3))) ≤ bF :=
    mul_le_mul_of_nonneg_left hpFar (by positivity)
  have hMcoeff : c * (S.L : ℝ) ^ 4 * (blockMiddleCoeff S T N α C1 C2 * K) ≤ bM :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (middle_coeff_uniform hM hR hqt hme heM N hhalf) hK) (by positivity)
  have hFar' := BB_mono (nrmD_nonneg (N := N) S) (aB_pos S) hFcoeff hFar
  have hMid' := BB_mono (nrmD_nonneg (N := N) S) (aB_pos S) hMcoeff hMid
  refine ⟨?_, ?_, ?_⟩ <;> intro f y
  · exact hFar' f y
  · exact hMid' f y
  · exact hComm f y

open scoped Classical in
set_option maxHeartbeats 6500000 in
-- Each estimate uses the same summation rate, and physical units cancel.
/-- An explicit threshold in the large-block size ensures contraction of
the actual compressed Dirichlet block remainder. -/
theorem blockDirichlet_remainder_contracts_of_size (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {α C1 C2 : ℝ} (hC10 : 0 ≤ C1)
    (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C2 * (|a| * |b|))
    (hRM : (S.toContSeq).r1 1 (dirichletBlockRate S N) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlRM : (S.toContSeq).r1 1 (dirichletBlockRate S N) ≤ ((S.L ^ e : ℕ) : ℝ))
    (hhalf : 48 * (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) *
      (S.toContSeq).c1 (7 / 16) (dsf0 S) ≤ 1 / 2)
    (hsize : dirichletBlockRemainderConstant S N C1 < (S.L : ℝ) ^ S.mM)
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      Nonempty (ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q) U α (dsf0 S)))
    (hKunit : ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piD (scalarCubeDir hM hR hme heM hD q))
        (scalarCubeOp hM hR hme heM hD U q)))
    (hcomm : ∀ f, SequenceOperators.piF0 hG Set.univ (DeltaS S.toDomSeq U (Wf S U) f) =
      DeltaS S.toDomSeq U (Wf S U) (SequenceOperators.piF0 hG Set.univ f))
    (hU : ∀ μ x (Z : Mat), ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWT : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q), let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y, ∀ Z : Mat,
        ‖Ad (Wf T U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf T U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hcommT : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q), let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ f, piF0 hG Set.univ (DeltaS T.toDomSeq U (Wf T U) f) =
        DeltaS T.toDomSeq U (Wf T U) (piF0 hG Set.univ f))
    (hloc : ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let C : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
      ∀ (b b' : SequenceIndex.BPt T) (Z : Mat),
        hs (blockInvD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C
          (Pi.single b' Z) b) ≤ KcC S N * (((S.L : ℝ) ^ (4 * T.toDomSeq.sc (ptOfBP T b))))⁻¹ *
            (Real.exp (-(thetaC S N * T.dF (ptOfBP T b) (ptOfBP T b'))) * hs Z))
    (hKl : ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let C := scalarCubeDir (S := S) hM hR hme heM hD q
      IsUnit (ckern (piB T hG C)
        (Mop (Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C)
          (Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U)
          (QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) U)))) :
    let D := S.ef ⁻¹' ΩD
    let E := blockSiteCorner hG S D
    let X := blockSiteOp hG S D U
    let H : (WalkBridge.toScales S hM hR).Idx → Op := hCDir S hM hR hD
    let L := blockDirichletLocalInv hM hR hme heM hD hG U
    let Y := blockDirichletMixed hM hR hme heM hD hG U
    let Xl := blockDirichletLocalOp hM hR hme heM hD hG U
    ‖LinearMap.toContinuousLinearMap
      ((-∑ q, RCterm' X (Y q) (Xl q) (chiq hM hR q) (H q) (L q)) * E)‖ < 1 := by
  classical
  dsimp only
  have hbb := blockDirichlet_remainder_bound_of_size hM hR hme heM hD hG U hM3 hC10 hC1 hC20 hC2
    hRM hlRM hhalf hframe hKunit hcomm hU hWS hWT hcommT hloc
  let b := dirichletBlockRemainderKernelConstant S N C1 / (S.L : ℝ) ^ S.mM
  let c := (S.toContSeq).c1 1 (dirichletBlockRate S N)
  have hη := dirichletBlockRate_pos S N
  have hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(thetaC S N / 2 * dB S y z)) ≤ c :=
    block_sum_of_rate_le S hη (by unfold dirichletBlockRate; linarith [thetaC_pos S N]) hRM
  have hb : 0 ≤ b := div_nonneg (dirichletBlockRemainderKernelConstant_nonneg S N C1) (by positivity)
  refine (blockDirichlet_remainder_norm_of_bound hM hR hme heM hD hG U hb hsum hKl hbb).trans_lt ?_
  have hM₀ : 0 < (S.L : ℝ) ^ S.mM := pow_pos (by exact_mod_cast S.Lpos) _
  have he : b * c = dirichletBlockRemainderConstant S N C1 / (S.L : ℝ) ^ S.mM := by
    dsimp only [b, c, dirichletBlockRemainderConstant]
    ring
  rw [he, div_lt_one hM₀]
  exact hsize

end WalkLocal
end CoreLean
