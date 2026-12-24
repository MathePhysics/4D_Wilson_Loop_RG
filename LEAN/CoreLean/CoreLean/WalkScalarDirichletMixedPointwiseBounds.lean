module

public import CoreLean.WalkScalarDirichletUniformData
public import CoreLean.WalkScalarHolderCatalogue

@[expose] public section

/-! Mixed scalar pointwise bounds with the shared step coefficient. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox
  CompressedInverse Transports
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

/-- The mixed pointwise scalar profile at a common step coefficient and rate. -/
def ScalarWalkMixedPointwiseClaims (U₀ V : Config N (SequenceAverages.N0 S))
    (η C_w K r inputWeight : ℝ) : Prop :=
  ∀ (s : Bool) (κ : Fin 4) (t : Bool) (ν : Fin 4) (q : Cube) (l : List Cube)
    (y p : Bp S) (f : Form) (γ : ℝ) {A B : ℝ}, η ≤ γ → γ ≤ 1 → 0 ≤ A → 0 ≤ B →
    (∀ x, aB S p ≤ (Blocks.dinf x p.1 : ℝ) → f x = 0) → (∀ x, ‖f x‖ ≤ A) →
    holderNorm S.L (S.toDomSeq.sc p.1) U₀ γ (fun (_ : Unit) => f) ≤ B →
    ∀ Dω : ℝ, 0 ≤ Dω → WalksG.IsLow (ptsB hM hR) (dB S) l y p Dω →
      let H := hCDir (N := N) S hM hR hD
      let G := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
        (scalarCubeOp hM hR hme heM hD V q)
      let Δ := DeltaS S.toDomSeq V (Wf S V)
      nrmB S (Dd s V κ (WalksG.walkTerm Δ H G q l (Dd t V ν f))) y ≤
        K * (C_w / (S.L : ℝ) ^ S.mM) ^ l.length * Real.exp (-(r * Dω)) * (B + inputWeight * A)
/-- A uniform mixed pointwise coefficient for every source exponent above
the positive margin, on the retained scalar configuration. -/
theorem exists_scalar_dirichlet_mixed_pointwise_bound (R : SeqDom) (C₁ C₂ C_w : ℝ)
    (hC₁ : 0 ≤ C₁) (hLip : ∀ x y, |prof x - prof y| ≤ C₁ * |x - y|)
    (hC₂ : 0 ≤ C₂) (hSecond : ∀ x a b,
      |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (hC_w : 0 < C_w) (η : ℝ) (hη : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ S : SeqDom, S.L = R.L →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM), 3 ≤ S.mM →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
        (V : Config N (SequenceAverages.N0 S)) (α : ℝ), RetainedScalarWalkData S hM hR hme heM hD V α →
        Cw S N (dsf0 S) α C₁ C₂ * S.toContSeq.c1 (3 / 8) (dsf0 S) ≤ C_w →
        ∀ r : ℝ, r ≤ 3 / 8 * dsf0 S →
          ScalarWalkMixedPointwiseClaims hM hR hme heM hD V V η C_w K r 3 := by
  obtain ⟨_, _, _, hCat⟩ := exists_scalar_walk_holder_catalogue R N C₁ C₂ C_w hC₁ hC₂ hC_w 0 le_rfl zero_lt_one
  obtain ⟨K, hK, hCat'⟩ := hCat η hη
  refine ⟨K, hK, ?_⟩
  intro S hSL hM hR e m' hme heM hM₃ ΩD hD V α hData hStep r hr
  let c := S.toContSeq.c1 (3 / 8) (dsf0 S)
  let B_w := C_w / c
  let M := (S.L : ℝ) ^ S.mM
  let ρ := (7 / 8 * dsf0 S - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) / 2
  have hδ := dsf0_pos S
  have hLpos : (0 : ℝ) < S.toContSeq.L := by change (0 : ℝ) < S.L; exact_mod_cast S.Lpos
  have hc : 0 < c := by dsimp only [c, Summation.ContSeq.c1]; positivity
  have hM₀ : 0 < M := pow_pos hLpos _
  have hB_w : 0 < B_w := div_pos hC_w hc
  have hcoef : Cw S N (dsf0 S) α C₁ C₂ ≤ B_w := (le_div_iff₀ hc).2 hStep
  have hε := logL_div_le S hδ ((r1_716_le S hδ).trans hData.summation_size)
  have hρ : r ≤ ρ := by dsimp only [ρ]; linarith only [hr, hε]
  have hstep : B_w / M * c = C_w / M := by dsimp only [B_w]; field_simp [hc.ne', hM₀.ne']
  unfold ScalarWalkMixedPointwiseClaims
  intro s κ t ν q l y p f γ A B hγ _ hA hB hf hfA hfB Dω hDω₀ hDω H G Δ
  have hSup := scalar_dirichlet_walk_mixed_sup_all_lengths hM hR hme heM hD V hM₃ hData.strength_nonneg
    hC₁ hLip hC₂ hSecond (fun q hq => (hData.cubes q hq).2.2) (fun q hq => (hData.cubes q hq).1)
    hB_w hcoef hData.summation_size (hη.trans_le hγ)
  have h := hSup.2 s κ t ν q l y p f hA hB hf hfA hfB Dω hDω
  have hC := (hCat' S S hSL hSL α (min η (1 / 2)) γ hData.strength_nonneg hData.strength_le le_rfl
    ((min_le_right _ _).trans (le_max_right _ _)) hγ).1
  change _ ≤ scalarMixedPointwiseCoeff S N α γ C₁ C₂ B_w * (B_w / M * c) ^ l.length *
    Real.exp (-(ρ * Dω)) * (B + 3 * A) at h
  rw [hstep] at h
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_right hC (by positivity))
    (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hρ hDω₀)))
    (Real.exp_pos _).le (by positivity)) (by positivity))

end CoreLean.WalkLocal
