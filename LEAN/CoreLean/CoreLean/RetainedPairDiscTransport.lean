module

public import CoreLean.RetainedPairDiscGeometry
public import CoreLean.SFBlockDiff

@[expose] public section

/-! Transport and summation inputs for the theorems used on the pair disc. -/
namespace CoreLean.WalkLocal

open Lattices LatticeKappa LatticePaths SeqDom SequenceAverages PairConcrete SFBounds
  SmallFieldBlocks RegularAverages Transports
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)

/-- A regular relative field on the disc has the exact fine transport
smallness used in the applications. -/
theorem retained_pair_disc_regA (U : Cfg) (X : Forms) (z : ℂ) {cz : ℝ}
    (hReg : RegCovFieldOn S Set.univ U (retainedPairDiscRelative S X z) cz) :
    RegA S.toDomSeq (retainedPairDiscRelative S X z) cz := by
  intro j _ μ x hx hx'
  have H := hReg.value j μ x (Set.mem_univ x) (S.mem_toDomSeq_Ω.1 hx) (S.mem_toDomSeq_Ω.1 hx')
  apply (le_div_iff₀ (pow_pos (show 0 < (S.L : ℝ) from by exact_mod_cast S.Lpos) _)).2
  simpa only [mul_comm] using H

/-- Zero extension in the existing retained operators acts as the
identity on the relative field of a supported disc. -/
theorem retained_pair_disc_relative_truncD_eq (D : Set Fine) (X : Forms)
    (hX : ∀ μ x, x ∉ nearD S D → X μ x = 0) (z : ℂ) :
    truncD S D (retainedPairDiscRelative S X z) = retainedPairDiscRelative S X z := by
  funext μ x
  by_cases hx : x ∈ nearD S D
  · exact truncD_of_mem hx
  · rw [truncD_of_not_mem hx]
    change 0 = aC S • (z • X μ x)
    rw [hX μ x hx, smul_zero, smul_zero]

/-- The physical form obtained from the retained relative field. Its
literal move is the one in the wide propagator and Landau APIs. -/
theorem retained_pair_disc_truncation [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (D : Set Fine) (U : Cfg) (hU : IsGField G U) (Y : Forms) {α : ℝ} (hα : 0 ≤ α)
    (hWide : WideDom S D) (hY : RegCovFieldOn S (nearD S D) U Y α)
    (hYc : ∀ μ x, x ∈ nearD S D → Y μ x ∈ G.lieC) :
    let X : Forms := (aC S)⁻¹ • truncD S D Y
    RegCovFieldOn S Set.univ U (aC S • X) α ∧
    (∀ μ x, X μ x ∈ G.lieC) ∧
    (∀ μ x, x ∉ nearD S D → X μ x = 0) ∧
    ∀ z, retainedPairDiscField S U X z = AverageHolo.moveC U (truncD S D (z • Y)) := by
  intro X
  have hX : aC S • X = truncD S D Y := by
    dsimp only [X]
    rw [smul_smul, mul_inv_cancel₀ (aC_ne S), one_smul]
  refine ⟨hX.symm ▸ regCovField_truncD G hU hα hWide hY, ?_, ?_, ?_⟩
  · intro μ x
    change (aC S)⁻¹ • truncD S D Y μ x ∈ G.lieC
    apply (G.lieCSubmodule hG).smul_mem
    by_cases hx : x ∈ nearD S D
    · rw [truncD_of_mem hx]
      exact hYc μ x hx
    · rw [truncD_of_not_mem hx]
      exact (G.lieCSubmodule hG).zero_mem
  · intro μ x hx
    change (aC S)⁻¹ • truncD S D Y μ x = 0
    rw [truncD_of_not_mem hx, smul_zero]
  · intro z
    change AverageHolo.moveC U (aC S • (z • X)) = _
    rw [smul_comm, hX]
    congr 1
    funext μ x
    by_cases hx : x ∈ nearD S D
    · simp only [Pi.smul_apply, truncD_of_mem hx]
    · simp only [Pi.smul_apply, truncD_of_not_mem hx, smul_zero]

/-- Both transports on each physical fine bond satisfy the factor-two
operator bound needed for the vertex and boundary terms. -/
theorem retained_pair_disc_bond_transport {G : GaugeGroup N} (U : Cfg) (hU : IsGField G U)
    (X : Forms) (z : ℂ) (hRM : S.L ≤ S.R * S.L ^ S.mM) {cz : ℝ}
    (hSmall : 32 * (S.L : ℝ) * cz ≤ 1)
    (hReg : RegCovFieldOn S Set.univ U (retainedPairDiscRelative S X z) cz) :
    ∀ (μ : Fin 4) (x : Fine) (Z : Mat),
      ‖Ad (retainedPairDiscField S U X z μ x) Z‖ ≤ 2 * ‖Z‖ ∧
      ‖Ad (retainedPairDiscField S U X z μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖ := by
  let V := retainedPairDiscField S U X z
  let Y := retainedPairDiscRelative S X z
  have hV : expMul 1 Y U = V := by
    funext μ x
    simp only [expMul, V, retainedPairDiscField, AverageHolo.moveC, mul_one]
    rfl
  have hR : (S.toDomSeq.L : ℝ) ≤ S.toDomSeq.RM := by
    change (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    exact_mod_cast hRM
  intro μ x Z
  let γ : List (Bond (SequenceAverages.N0 S)) := [⟨x, μ, true⟩]
  have hγ : IsPath x γ := by simp [γ, IsPath]
  have hx : x ∈ S.toDomSeq.Ω 0 := (S.mem_toDomSeq_Ω.2 (by rw [S.Ω_zero]; trivial))
  have hh : V.hol γ = V μ x := by simp [γ, Config.hol, Config.val]
  have H (W : Mat) := transports S.toDomSeq normLike_opNorm hR Y U (fun i z => G.unitary _ (hU i z))
    hSmall (retained_pair_disc_regA U X z hReg) (j := 0) (Nat.zero_le _) hx hγ (by simp [γ]) W
  have hPlus := (H Z).1
  rw [hV, hh] at hPlus
  refine ⟨hPlus, ?_⟩
  have hMinus := (H (Ad (V μ x)⁻¹ Z)).2
  have hInv : Ad (V μ x) (Ad (V μ x)⁻¹ Z) = Z := by
    simpa only [inv_inv] using Ad_inv_Ad (V μ x)⁻¹ Z
  rw [hV, hh, hInv] at hMinus
  exact hMinus

/-- The separation of the pair-operators proposition pays for the
Schur sum on the disc whenever its conjugation rate is chosen as in the
manuscript. -/
theorem retained_pair_disc_schur_separation {δ₀ θ : ℝ} (hθ : 0 < θ) (hRate : θ ≤ δ₀ / 16)
    (hRM : S.toContSeq.r1 (1 / 2) (θ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) :
    S.toContSeq.r1 (1 / 2) (δ₀ / 8) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
  (r1_anti S (show 0 < θ / 2 by positivity) (show θ / 2 ≤ δ₀ / 8 by linarith)).trans hRM

/-- The stricter pair-operators summation threshold also supplies the
global Green, Hölder and divergence summation at rate δ₀. -/
theorem retained_pair_disc_global_separation {δ₀ θ : ℝ} (hθ : 0 < θ) (hRate : θ ≤ δ₀ / 16)
    (hRM : S.toContSeq.r1 (1 / 2) (θ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) :
    S.toContSeq.r1 (1 / 2) (δ₀ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
  (r1_anti S (show 0 < θ / 2 by positivity) (show θ / 2 ≤ δ₀ / 2 by linarith)).trans hRM

/-- The quantitative separation of the pair proposition gives the
global Green and Hölder logarithmic threshold. -/
theorem retained_pair_disc_log_separation {δ₀ θ : ℝ} (hθ : 0 < θ) (hRate : θ ≤ δ₀ / 16)
    (hRM : 12 * θ⁻¹ * Real.log S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) :
    32 * Real.log S.L / δ₀ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
  have hδ : 0 < δ₀ := by linarith
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hlog : 0 ≤ Real.log S.L := Real.log_nonneg hL
  refine le_trans ?_ hRM
  have hθδ : 32 * θ ≤ 12 * δ₀ := by linarith
  have H := (div_le_div_iff₀ hδ hθ).2 (show (32 : ℝ) * θ ≤ 12 * δ₀ from hθδ)
  convert mul_le_mul_of_nonneg_right H hlog using 1 <;> ring

end

end CoreLean.WalkLocal
