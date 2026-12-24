module

public import CoreLean.SA2f

@[expose] public section

/-! # `lem:space-admissible`, SA2g: the Hermitean parts and the remainder `p''`

* `mixMat t X = X_R + itX_I` has norm at most `(1 + |t|)‖X‖`, is additive, commutes with the adjoint action of a unitary
  matrix, and maps `𝔤^c` into itself (`mixMat_norm_le`, `mixMat_sub`, `mixMat_zero`, `Ad_mixMat`, `mixMat_mem_lieC`).
* The adjoint actions of a bond of `U` and of `e^{iB}U` differ by at most `6ε` times the norm (`norm_Ad_val_move_sub`),
  so `p'' - p = (D^*_U - D^*_{𝐔})K + (D_U - D_{𝐔})ψ` at an interior bond is at most `4·6ε/a₀` times the values of `K`
  and `6ε/a₀` times the values of `ψ` (`norm_p''_le`).
* The configuration of a pair is `e^{ia₀A'}U` on the whole torus (`pairConfig_eq_moveC`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge PairConcrete
  RetainedSmallField LatticePaths RetainedVariational AverageHolo Matrix Set

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

lemma mixMat_norm_le (t : ℂ) (X : Mat) : ‖mixMat t X‖ ≤ (1 + ‖t‖) * ‖X‖ := by
  have hX : ‖Xᴴ‖ = ‖X‖ := Matrix.l2_opNorm_conjTranspose X
  have h1 : ‖X + Xᴴ‖ ≤ 2 * ‖X‖ := (norm_add_le _ _).trans (by rw [hX]; linarith)
  have h2 : ‖X - Xᴴ‖ ≤ 2 * ‖X‖ := (norm_sub_le _ _).trans (by rw [hX]; linarith)
  have n1 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  have n2 : ‖(1 / (2 * Complex.I) : ℂ)‖ = 1 / 2 := by simp
  have n3 : ‖Complex.I * t‖ = ‖t‖ := by simp
  unfold mixMat
  calc ‖(1 / 2 : ℂ) • (X + Xᴴ) + (Complex.I * t) • ((1 / (2 * Complex.I)) • (X - Xᴴ))‖ ≤
      ‖(1 / 2 : ℂ) • (X + Xᴴ)‖ + ‖(Complex.I * t) • ((1 / (2 * Complex.I)) • (X - Xᴴ))‖ := norm_add_le _ _
    _ = 1 / 2 * ‖X + Xᴴ‖ + ‖t‖ * (1 / 2 * ‖X - Xᴴ‖) := by rw [norm_smul, norm_smul, norm_smul, n1, n2, n3]
    _ ≤ 1 / 2 * (2 * ‖X‖) + ‖t‖ * (1 / 2 * (2 * ‖X‖)) := by gcongr
    _ = (1 + ‖t‖) * ‖X‖ := by ring

lemma mixMat_sub (t : ℂ) (X Y : Mat) : mixMat t X - mixMat t Y = mixMat t (X - Y) := by
  unfold mixMat
  simp only [conjTranspose_sub, smul_add, smul_sub]
  abel

@[simp] lemma mixMat_zero (t : ℂ) : mixMat t (0 : Mat) = 0 := by simp [mixMat]

lemma Ad_mixMat {W : GLN} (hW : (W : Mat) ∈ unitaryGroup (Fin N) ℂ) (t : ℂ) (X : Mat) :
    Ad W (mixMat t X) = mixMat t (Ad W X) := by
  unfold mixMat
  rw [Ad_add, Ad_smul, Ad_smul, Ad_smul, Ad_add, Ad_sub, ← SmallFieldDecay.Ad_conjTranspose hW]

lemma conjTranspose_mem_lieC (G : GaugeGroup N) {X : Mat} (hX : X ∈ G.lieC) : Xᴴ ∈ G.lieC := by
  obtain ⟨A, hA, B, hB, rfl⟩ := hX
  refine ⟨A, hA, -B, G.neg_mem_lie hB, ?_⟩
  rw [conjTranspose_add, conjTranspose_smul, hA.1, hB.1]
  simp

lemma mixMat_mem_lieC (G : GaugeGroup N) (hG : G.LieInput) (t : ℂ) {X : Mat} (hX : X ∈ G.lieC) :
    mixMat t X ∈ G.lieC := by
  have hXh := conjTranspose_mem_lieC G hX
  rw [← GaugeGroup.mem_lieCSubmodule hG] at hX hXh ⊢
  unfold mixMat
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.add_mem _ hX hXh))
    (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.sub_mem _ hX hXh)))

variable {n : ℕ} [NeZero n]

lemma val_mem_G (G : GaugeGroup N) {U : Config N n} (hU : ∀ μ x, U μ x ∈ G.carrier) (t : Bond n) :
    U.val t ∈ G.carrier := by
  unfold Config.val
  split_ifs
  · exact hU _ _
  · exact G.carrier.inv_mem (hU _ _)

/-- **The adjoint actions of a bond of `U` and of `e^{iB}U` differ by at most `6ε` times the norm.** -/
lemma norm_Ad_val_move_sub (G : GaugeGroup N) {U : Config N n} (hU : ∀ μ x, U μ x ∈ G.carrier)
    (B : Fin 4 → Site n → Mat) (t : Bond n) {ε : ℝ} (hY : ‖Yb U B t‖ ≤ ε) (hε : ε ≤ 1 / 32) (w : Mat) :
    ‖Ad (U.val t) w - Ad ((moveC U B).val t) w‖ ≤ 6 * ε * ‖w‖ := by
  rw [val_moveC, Ad_mul, norm_sub_rev]
  refine (norm_Ad_exp_sub_le (hY.trans hε) _).trans ?_
  rw [SmallPlaquettes.norm_Ad_unitary G (val_mem_G G hU t)]
  gcongr

/-- The backward differences of `U` and `e^{iB}U`. -/
lemma norm_Dbw_move_sub (G : GaugeGroup N) (a : ℂ) {U : Config N n} (hU : ∀ μ x, U μ x ∈ G.carrier)
    (B : Fin 4 → Site n → Mat) (ν : Fin 4) (l : Form0 N n) (x : Site n) {ε : ℝ}
    (hY : ‖Yb U B ⟨x, ν, false⟩‖ ≤ ε) (hε : ε ≤ 1 / 32) :
    ‖Dbw a U ν l x - Dbw a (moveC U B) ν l x‖ ≤ ‖a‖⁻¹ * (6 * ε * ‖l (x - unit n ν)‖) := by
  simp only [Dbw]
  rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, norm_inv]
  gcongr
  exact norm_Ad_val_move_sub G hU B _ hY hε _

/-- The forward differences of `U` and `e^{iB}U`. -/
lemma norm_Dfw_move_sub (G : GaugeGroup N) (a : ℂ) {U : Config N n} (hU : ∀ μ x, U μ x ∈ G.carrier)
    (B : Fin 4 → Site n → Mat) (μ : Fin 4) (l : Form0 N n) (x : Site n) {ε : ℝ}
    (hY : ‖Yb U B ⟨x, μ, true⟩‖ ≤ ε) (hε : ε ≤ 1 / 32) :
    ‖Dfw a U μ l x - Dfw a (moveC U B) μ l x‖ ≤ ‖a‖⁻¹ * (6 * ε * ‖l (x + unit n μ)‖) := by
  simp only [Dfw]
  rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, norm_inv]
  gcongr
  exact norm_Ad_val_move_sub G hU B ⟨x, μ, true⟩ hY hε _

/-- **The remainder `p''` at an interior bond.** -/
theorem norm_p''_le (G : GaugeGroup N) {S : SeqDom} {Z : Set (Tor (ellT S.L S.mT))}
    {U : Config N (SequenceAverages.N0 S)} (hU : ∀ μ x, U μ x ∈ G.carrier) (B : Form1 N (SequenceAverages.N0 S))
    {ε : ℝ} (hε : ε ≤ 1 / 32)
    (hB : ∀ μ x, x ∈ fineSet S Z → x + unit _ μ ∈ fineSet S Z → ‖B μ x‖ ≤ ε)
    (K : Form2 N (SequenceAverages.N0 S)) (ψ : Form0 N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S))
    {μ : Fin 4} {x : Site (SequenceAverages.N0 S)} (hint : IsInteriorBond S (fineSet S Z) μ x) {cK cψ : ℝ}
    (hcK : 0 ≤ cK) (hK : ∀ ν, ν ≠ μ → ‖K ν μ (x - unit _ ν)‖ ≤ cK) (hψ : ‖ψ (x + unit _ μ)‖ ≤ cψ) (a : ℂ) :
    ‖p μ x + (Ds2 a U K μ x - Ds2 a (moveC U B) K μ x) + (D0 a U ψ μ x - D0 a (moveC U B) ψ μ x)‖ ≤
      ‖p μ x‖ + 4 * (‖a‖⁻¹ * (6 * ε * cK)) + ‖a‖⁻¹ * (6 * ε * cψ) := by
  have hε0 : 0 ≤ ‖a‖⁻¹ := inv_nonneg.2 (norm_nonneg _)
  have hY1 : ‖Yb U B ⟨x, μ, true⟩‖ ≤ ε := norm_Yb_le G hU B hB _ hint.1.1 hint.1.2
  have h1 : ‖Ds2 a U K μ x - Ds2 a (moveC U B) K μ x‖ ≤ 4 * (‖a‖⁻¹ * (6 * ε * cK)) := by
    simp only [Ds2]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ ν ∈ (Finset.univ : Finset (Fin 4)),
        ‖(if ν ≠ μ then Dbw a U ν (K ν μ) x else 0) - (if ν ≠ μ then Dbw a (moveC U B) ν (K ν μ) x else 0)‖ ≤
          ‖a‖⁻¹ * (6 * ε * cK) := by
      intro ν _
      by_cases hν : ν ≠ μ
      · rw [if_pos hν, if_pos hν]
        have hpl := (hint.2 ν hν).2
        have hY : ‖Yb U B ⟨x, ν, false⟩‖ ≤ ε :=
          norm_Yb_le G hU B hB _ hint.1.1 hpl.1
        refine (norm_Dbw_move_sub G a hU B ν (K ν μ) x hY hε).trans ?_
        have hε' : 0 ≤ ε := (norm_nonneg _).trans hY
        gcongr
        exact hK ν hν
      · rw [if_neg hν, if_neg hν, sub_zero, norm_zero]
        have : 0 ≤ 6 * ε * cK := by
          have hε' : 0 ≤ ε := (norm_nonneg _).trans hY1
          positivity
        positivity
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    simp
  have h2 : ‖D0 a U ψ μ x - D0 a (moveC U B) ψ μ x‖ ≤ ‖a‖⁻¹ * (6 * ε * cψ) := by
    simp only [D0]
    refine (norm_Dfw_move_sub G a hU B μ ψ x hY1 hε).trans ?_
    have hε' : 0 ≤ ε := (norm_nonneg _).trans hY1
    gcongr
  calc ‖p μ x + (Ds2 a U K μ x - Ds2 a (moveC U B) K μ x) + (D0 a U ψ μ x - D0 a (moveC U B) ψ μ x)‖ ≤
      ‖p μ x‖ + ‖Ds2 a U K μ x - Ds2 a (moveC U B) K μ x‖ + ‖D0 a U ψ μ x - D0 a (moveC U B) ψ μ x‖ :=
        (norm_add_le _ _).trans (by linarith [norm_add_le (p μ x) (Ds2 a U K μ x - Ds2 a (moveC U B) K μ x)])
    _ ≤ _ := by linarith

/-- **The configuration of a pair is `e^{ia₀A'}U` on the whole torus.** -/
lemma pairConfig_eq_moveC {S : SeqDom} {Z : Set (Tor (ellT S.L S.mT))} (q : PairOn (N := N) S Z)
    (U : SupportedConfig S (fineSet S Z) N) (A' : XBonds S Z → Mat)
    (hrep : ∀ b, q.1 b = expU ((Complex.I * aC S) • A' b) * U b) :
    pairConfig S q = moveC (supportedConfigValue S (fineSet S Z) U) (aC S • formValue S Z A') := by
  funext μ x
  simp only [moveC, supportedConfigValue, formValue, Pi.smul_apply]
  split_ifs with h
  · rw [hrep, mul_smul]
  · simp

end WalkFamilies
end CoreLean

end
