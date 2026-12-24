module

public import CoreLean.WalkScalarDirichletUniformData
public import CoreLean.WalkScalarDirichletTransposeWalk

@[expose] public section

/-! Scalar pointwise bounds at the common step factor. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat
set_option quotPrecheck false in
local notation "Cube" => (WalkBridge.toScales S hM hR).Idx

/-- The scalar value, signed first difference, Laplacian and reversed
source-difference profiles at a shared step coefficient. -/
def ScalarWalkPlainPointwiseClaims (V : Config N (SequenceAverages.N0 S))
    (C_w B_sf B r : ℝ) : Prop :=
  ∀ (q : Cube) (l : List Cube) (y p : Bp S) (s : Bool) (κ : Fin 4) (f : Form) {A : ℝ},
    0 ≤ A → (∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc p.1) p.1 → f x = 0) → (∀ x, ‖f x‖ ≤ A) →
    ∀ Dω : ℝ, 0 ≤ Dω →
      let H := hCDir (N := N) S hM hR hD
      let G := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
        (scalarCubeOp hM hR hme heM hD V q)
      let Δ := DeltaS S.toDomSeq V (Wf S V)
      let v := WalksG.walkTerm Δ H G q l f
      let P := (C_w / (S.L : ℝ) ^ S.mM) ^ l.length * Real.exp (-(r * Dω)) * A
      (WalksG.IsLow (ptsB hM hR) (dB S) l y p Dω →
        nrmB S v y ≤ B_sf * aB S y ^ (2 : ℕ) * P ∧
        nrmB S (Dd s V κ v) y ≤ B * aB S y * P ∧
        nrmB S (Lap 1 V v) y ≤ B * P) ∧
      (WalksG.IsLow (ptsB hM hR) (dB S) (q :: l).reverse.tail y p Dω →
        nrmB S (scalarDirichletWalkT hM hR hme heM hD V q l (Dd s V κ f)) y ≤ B * aB S y * P)
/-- Choose the pointwise bounds with the same step factor as the other
retained scalar walk estimates. -/
theorem scalar_dirichlet_walk_plain_pointwise (V : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {α C₁ C₂ C_w B_sf B r : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |prof x - prof y| ≤ C₁ * |x - y|)
    (hC₂ : 0 ≤ C₂) (hSecond : ∀ x a b,
      |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (hC_w : 0 < C_w) (hData : RetainedScalarWalkData S hM hR hme heM hD V α)
    (hStepF : Cw S N (dsf0 S) α C₁ C₂ * S.toContSeq.c1 (7 / 16) (dsf0 S) ≤ C_w)
    (hStepT : bSE S S N (dsf0 S) C₁ C₂ * (S.L : ℝ) ^ S.mM * S.toContSeq.c1 (3 / 8) (dsf0 S) ≤ C_w)
    (hValue : max 0 (scalarValueCoeff S N (dsf0 S)) ≤ B_sf)
    (hFirst : Real.sqrt N * Cuw1 S S N (dsf0 S) α C₁ 0 * S.L ≤ B)
    (hLap : scalarWalkLapCoeff S N (dsf0 S) α C₁ C₂ ≤ B) (hr : r ≤ 3 / 8 * dsf0 S) :
    ScalarWalkPlainPointwiseClaims hM hR hme heM hD V C_w B_sf B r := by
  classical
  intro q l y p s κ f A hA hf hfA Dω hDω H G Δ v P
  let M := (S.L : ℝ) ^ S.mM
  let c := S.toContSeq.c1 (3 / 8) (dsf0 S)
  let c₁ := S.toContSeq.c1 (7 / 16) (dsf0 S)
  let BF := C_w / c₁
  let bt := (C_w / c) / M
  let ρ := (7 / 8 * dsf0 S - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) / 2
  let σ := 7 / 8 * dsf0 S / 2
  have hδ := dsf0_pos S
  have hLpos : (0 : ℝ) < S.toContSeq.L := by change (0 : ℝ) < S.L; exact_mod_cast S.Lpos
  have hc : 0 < c := by dsimp only [c, Summation.ContSeq.c1]; positivity
  have hc₁ : 0 < c₁ := by dsimp only [c₁, Summation.ContSeq.c1]; positivity
  have hM₀ : 0 < M := pow_pos hLpos _
  have hBF : 0 < BF := div_pos hC_w hc₁
  have hbt : 0 < bt := div_pos (div_pos hC_w hc) hM₀
  have hCoefF : Cw S N (dsf0 S) α C₁ C₂ ≤ BF := (le_div_iff₀ hc₁).2 hStepF
  have hCoefT : bSE S S N (dsf0 S) C₁ C₂ ≤ bt := (le_div_iff₀ hM₀).2 ((le_div_iff₀ hc).2 hStepT)
  have hStep (c' : ℝ) (hc' : 0 < c') : C_w / c' / M * c' = C_w / M := by field_simp [hc'.ne', hM₀.ne']
  have hStepF' : BF / M * c₁ = C_w / M := hStep c₁ hc₁
  have hStepT' : bt * c = C_w / M := hStep c hc
  have hSum := (r1_716_le S hδ).trans hData.summation_size
  have hε := logL_div_le S hδ hSum
  have hρ : r ≤ ρ := by dsimp only [ρ]; linarith only [hr, hε]
  have hσ : r ≤ σ := by dsimp only [σ]; linarith only [hr, hδ]
  have hFrame q hq := (hData.cubes q hq).2.2
  have hW q hq := (hData.cubes q hq).1
  have hDecay (τ : ℝ) (hτ : r ≤ τ) : Real.exp (-(τ * Dω)) ≤ Real.exp (-(r * Dω)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hτ hDω))
  have hn : 0 ≤ (C_w / M) ^ l.length := pow_nonneg (div_nonneg hC_w.le hM₀.le) _
  have hP (τ : ℝ) (hτ : r ≤ τ) :
      (C_w / M) ^ l.length * Real.exp (-(τ * Dω)) * A ≤ P :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hDecay τ hτ) hn) hA
  have hP₀ (τ : ℝ) : 0 ≤ (C_w / M) ^ l.length * Real.exp (-(τ * Dω)) * A := by positivity
  have hBp : 0 ≤ B_sf := (le_max_left _ _).trans hValue
  have hB : 0 ≤ B := (le_max_left _ _).trans hLap
  have ha := (aB_pos S y).le
  refine ⟨?_, ?_⟩
  · intro hLow
    let Ds (z : Bp S) := if z = p then Dω else 0
    have hLow' (z : Bp S) (_ : z ∈ ptsB hM hR (WalksG.lastCube q l)) :
        WalksG.IsLow (ptsB hM hR) (dB S) l y z (Ds z) := by
      by_cases hz : z = p
      · subst z
        simpa only [Ds, if_pos rfl] using hLow
      · simp only [Ds, if_neg hz]
        exact WalksG.IsLow_nonpos _ _ (fun _ _ => S.dF_nonneg _ _) l y z le_rfl
    have hS : (∑ z ∈ ptsB hM hR (WalksG.lastCube q l),
        Real.exp (-(σ * Ds z)) * nrmB S f z) ≤ Real.exp (-(σ * Dω)) * A := by
      have hzero (z : Bp S) (hz : z ≠ p) : nrmB S f z = 0 := by
        refine le_antisymm (nrmB_le_of le_rfl fun x hx => ?_) (nrmB_nonneg _ _)
        rw [hf x (fun he => hz (Subtype.ext ((bc_of_mem_blk S.toDomSeq z.2 hx).symm.trans
          (bc_of_mem_blk S.toDomSeq p.2 he)))), norm_zero]
      by_cases hp : p ∈ ptsB hM hR (WalksG.lastCube q l)
      · rw [Finset.sum_eq_single_of_mem p hp (fun z _ hz => by rw [hzero z hz, mul_zero])]
        simp only [Ds, if_pos rfl]
        exact mul_le_mul_of_nonneg_left (nrmB_le_of hA fun x _ => hfA x) (Real.exp_pos _).le
      · rw [Finset.sum_eq_zero fun z hz => by rw [hzero z (fun he => hp (he ▸ hz)), mul_zero]]
        positivity
    have hV := scalar_dirichlet_walk_term_block_bound hM hR hme heM hD V hM₃ hC₁ hLip hC₂ hSecond
      (fun q hq => ⟨(hFrame q hq).choose⟩) hBF.le hCoefF hSum q l f y Ds hLow'
    have hD := scalar_dirichlet_walk_first_and_lap_pointwise hM hR hme heM hD V hM₃
      hData.strength_nonneg hC₁ hLip hC₂ hSecond hFrame hW hBF.le hCoefF hSum s κ q l y p f hf hA hfA Dω hLow
    refine ⟨?_, ?_, ?_⟩
    · change nrmB S v y ≤ max 0 (scalarValueCoeff S N (dsf0 S)) *
        (S.L : ℝ) ^ (2 * S.toDomSeq.sc y.1) * (BF / M * c₁) ^ l.length *
          ∑ z ∈ ptsB hM hR (WalksG.lastCube q l), Real.exp (-(σ * Ds z)) * nrmB S f z at hV
      rw [hStepF', Nat.mul_comm 2, pow_mul] at hV
      refine hV.trans ?_
      have hC := mul_le_mul_of_nonneg_right hValue (pow_nonneg ha 2)
      exact (mul_le_mul (mul_le_mul_of_nonneg_right hC hn) (hS.trans (mul_le_mul_of_nonneg_right (hDecay σ hσ) hA))
        (Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _))
        (by positivity)).trans_eq (by dsimp only [P, M]; ring)
    · have h := hD.1
      have hP₁ : 0 ≤ Real.sqrt N * Cuw1 S S N (dsf0 S) α C₁ 0 :=
        mul_nonneg (Real.sqrt_nonneg _) (scalar_walk_first_sup_coeff_nonneg S N 0 hδ.le hData.strength_nonneg hC₁)
      have hB₁ : Real.sqrt N * Cuw1 S S N (dsf0 S) α C₁ 0 ≤ B :=
        (le_mul_of_one_le_right hP₁ (by exact_mod_cast S.Lpos)).trans hFirst
      have hscale : Cuw1 S S N (dsf0 S) α C₁ (S.toDomSeq.sc y.1) =
          Cuw1 S S N (dsf0 S) α C₁ 0 * aB S y := by simp only [Cuw1, aB, pow_zero, mul_one]
      change _ ≤ (Real.sqrt N * Cuw1 S S N (dsf0 S) α C₁ (S.toDomSeq.sc y.1)) *
        ((BF / M * c₁) ^ l.length * Real.exp (-(σ * Dω)) * A) at h
      rw [hStepF', hscale, ← mul_assoc (Real.sqrt N)] at h
      exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_right hB₁ ha) (hP σ hσ) (hP₀ σ) (mul_nonneg hB ha))
    · have h := hD.2
      change _ ≤ scalarWalkLapCoeff S N (dsf0 S) α C₁ C₂ *
        ((BF / M * c₁) ^ l.length * Real.exp (-(σ * Dω)) * A) at h
      rw [hStepF'] at h
      exact h.trans (mul_le_mul hLap (hP σ hσ) (hP₀ σ) hB)
  · intro hLow
    have h := scalar_dirichlet_transpose_walk_source_sup hM hR hme heM hD V hM₃
      hData.strength_nonneg hC₁ hLip hC₂ hSecond hFrame hbt hCoefT hData.summation_size
      s κ q l y p f hf hA hfA Dω hLow
    change _ ≤ Real.sqrt N * Cuw1 S S N (dsf0 S) α C₁ 0 * S.L * aB S y *
      (bt * c) ^ l.length * Real.exp (-(ρ * Dω)) * A at h
    rw [hStepT'] at h
    refine h.trans ((le_of_eq ?_).trans
      (mul_le_mul (mul_le_mul_of_nonneg_right hFirst ha) (hP ρ hρ) (hP₀ ρ) (mul_nonneg hB ha)))
    ring

end CoreLean.WalkLocal
