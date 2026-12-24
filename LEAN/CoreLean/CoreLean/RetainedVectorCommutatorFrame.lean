module

public import CoreLean.RetainedVectorCommutatorCurvature
public import CoreLean.WalkDirichletRegularity

@[expose] public section

/-! The transport and curvature inputs at regular retained fields. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge SequenceAverages PairConcrete SFBounds
  Transports LatticeKappa WalkCommutators
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ} [NeZero N]
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

omit [NeZero N] in
set_option maxHeartbeats 700000 in
-- Use the layered regularity at level zero for every bond of the product.
/-- The collar-extended field doubles the operator norm at most along any
list of at most three fine bonds. -/
theorem retained_vector_commutator_short_hol (G : GaugeGroup N)
    {D : Set Fine} (hW : WideDom S D) (U₀ : Config N (SequenceAverages.N0 S))
    (hU₀ : IsGField G U₀) (A : Forms) {α : ℝ} (hα₀ : 0 ≤ α) (hα : α ≤ 1 / 32)
    (hA : RegCovFieldOn S (nearD S D) U₀ A α) :
    let U := AverageHolo.moveC U₀ (truncD S D A)
    ∀ γ : List (Bond (SequenceAverages.N0 S)), γ.length ≤ 3 → ∀ Z : Mat,
      ‖Ad (U.hol γ) Z‖ ≤ 2 * ‖Z‖ := by
  intro U γ hγ Z
  let X := truncD S D A
  have hReg := regCovField_truncD G hU₀ hα₀ hW hA
  have hX (ν : Fin 4) (z : Fine) : ‖X ν z‖ ≤ α := by
    have h := hReg.value 0 ν z (Set.mem_univ _) (by simp [S.Ω_zero]) (by simp [S.Ω_zero])
    simpa only [pow_zero, one_mul] using h
  have hUnit (ν : Fin 4) (z : Fine) : (U₀ ν z : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    G.unitary _ (hU₀ ν z)
  have hBond (b : Bond (SequenceAverages.N0 S)) :
      ‖bondA X b‖ ≤ 1 / 32 ∧ 6 * ‖bondA X b‖ ≤ 6 / 32 := by
    have hXb : ‖bondA X b‖ ≤ α := by
      obtain ⟨z, ν, s⟩ := b
      cases s
      · simpa [bondA] using hX ν (z - unit _ ν)
      · simpa [bondA] using hX ν z
    exact ⟨hXb.trans hα, by linarith only [hα, hXb]⟩
  have hUeq : expMul 1 X U₀ = U := by
    funext ν z
    simp only [expMul, mul_one]
    rfl
  have hγ' := hol_bound normLike_opNorm X U₀ hUnit γ (fun b _ => hBond b) Z
  rw [hUeq] at hγ'
  exact hγ'.trans (mul_le_mul_of_nonneg_right
    ((pow_le_pow_right₀ (by norm_num) hγ).trans (by norm_num)) (norm_nonneg Z))

omit [NeZero N] in
/-- Each oriented bond transport in the collar-extended field doubles
the operator norm at most. -/
theorem retained_vector_commutator_links (G : GaugeGroup N)
    {D : Set Fine} (hW : WideDom S D) (U₀ : Config N (SequenceAverages.N0 S))
    (hU₀ : IsGField G U₀) (A : Forms) {α : ℝ} (hα₀ : 0 ≤ α) (hα : α ≤ 1 / 32)
    (hA : RegCovFieldOn S (nearD S D) U₀ A α) :
    let U := AverageHolo.moveC U₀ (truncD S D A)
    ∀ μ x (Z : Mat), ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖ := by
  intro U μ x Z
  have hBound (b : Bond (SequenceAverages.N0 S)) : ‖Ad (U.val b) Z‖ ≤ 2 * ‖Z‖ := by
    have h := retained_vector_commutator_short_hol G hW U₀ hU₀ A hα₀ hα hA [b] (by norm_num) Z
    simpa [Config.hol] using h
  refine ⟨hBound ⟨x, μ, true⟩, ?_⟩
  have h := hBound ⟨x + unit _ μ, μ, false⟩
  simpa [Config.val] using h

omit [NeZero N] in
/-- Sites within three fine spacings of an active stencil lie in the
chart of the walk cube. -/
theorem retained_vector_commutator_chart_sites
    {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : WalkBridge.GridDirichlet S hM hR ΩD)
    {q : (WalkBridge.toScales S hM hR).Idx} (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM)
    {x z : Fine} (hz : z ∈ retainedVectorStencil q.1 x)
    (hActive : hWDir S hM hR hD q z ≠ 0) {w : Fine} (hw : Blocks.dinf w x ≤ 3) :
    w ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 := by
  let c := cubeC hM hR (q := q)
  have hη := a0_pos S
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hs := sM_pos (S := S) q.1
  have hSp : 0 < sp S.L S.k q.1 := Lattices.sp_pos S.Lpos _
  have hMLr : (12 : ℝ) * (S.L : ℝ)^2 ≤ (S.L : ℝ)^S.mM := by exact_mod_cast hML
  have hSz : 2 * S.L * sp S.L S.k q.1 ≤ sM S q.1 := by
    unfold sM
    push_cast
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ((S.L : ℝ) - 1)]) hSp.le
  have hSe : 3 * a0 S ≤ sM S q.1 := by
    have hS₁ : (3 : ℝ) ≤ (S.L : ℝ)^S.mM := by exact_mod_cast (show 3 ≤ S.L ^ S.mM by omega)
    have hSp₀ : a0 S ≤ sp S.L S.k q.1 := by
      exact le_mul_of_one_le_left hη.le (one_le_pow₀ hL)
    exact (mul_le_mul_of_nonneg_left hSp₀ (by norm_num : (0 : ℝ) ≤ 3)).trans
      (by unfold sM; push_cast; exact mul_le_mul_of_nonneg_right hS₁ hSp.le)
  have hD1 : dist (S.ef x) (S.ef z) ≤ 2 * S.L * sp S.L S.k q.1 := by
    rw [dist_comm, dist_eq_norm, norm_emb_sub S.Lpos (N0_eq S)]
    change Blocks.dinf z x ≤ 2 * S.L * S.L ^ (q.1 : ℕ) at hz
    have hZ : (Blocks.dinf z x : ℝ) ≤ 2 * S.L * (S.L : ℝ)^(q.1 : ℕ) := by exact_mod_cast hz
    exact (mul_le_mul_of_nonneg_right hZ hη.le).trans_eq (by rw [sp, mul_assoc])
  have hD2 : dist (S.ef w) (S.ef x) ≤ 3 * a0 S := by
    rw [dist_eq_norm, norm_emb_sub S.Lpos (N0_eq S)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hw) hη.le
  change dist (S.ef w) c ≤ (((5 : ℕ) : ℝ) + 1) * sM S q.1
  rw [Nat.cast_ofNat]
  linarith only [hD1, hD2, hSz, hSe, hs, retained_vector_cutoff_active hD hActive,
    dist_triangle (S.ef w) (S.ef x) c, dist_triangle (S.ef x) (S.ef z) c]

end

end CoreLean.WalkLocal
