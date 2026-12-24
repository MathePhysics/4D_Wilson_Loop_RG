module

public import CoreLean.WalkScalarDirichletHolderAll
public import CoreLean.WalkHolderUniformProfile

@[expose] public section

/-! Mixed scalar local Hölder bounds with a fixed positive exponent margin. -/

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
/-- The same mixed coefficient works for all output exponents below the
upper endpoint when the source exponent exceeds the output exponent by
a fixed positive margin. -/
theorem scalar_dirichlet_walk_mixed_holder_uniform (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {α C₁ C₂ B_w B_tr Γ β₀ η C : ℝ}
    (hα : 0 ≤ α) (hC₁ : 0 ≤ C₁) (hLip : ∀ x y, |prof x - prof y| ≤ C₁ * |x - y|)
    (hC₂ : 0 ≤ C₂) (hSecond : ∀ x a b,
      |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∃ F : ClippedScalarFrame T D U α (dsf0 S), ∀ μ z, z ∈ nearD T D →
        U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (hW : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      WideDom (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q))
    (hWide : WideDom S (S.ef ⁻¹' ΩD)) (hBtr : 1 ≤ B_tr)
    (hU : ∀ (bd : Bond (SequenceAverages.N0 S)) (W : Mat), ‖Ad (U.val bd) W‖ ≤ B_tr * ‖W‖)
    (hΓ : 0 ≤ Γ)
    (hTransport : ∀ (y : Bp S) (x z : Fine) (path : List (Bond (SequenceAverages.N0 S))),
      Blocks.d1 x z ≤ S.L ^ S.toDomSeq.sc y.1 → IsShortest x z path →
      (Blocks.dinf z y.1 : ℝ) < aB S y → ∀ Z : Mat, ‖Ad (U.hol path) Z‖ ≤ Γ * ‖Z‖)
    (hB_w : 0 < B_w) (hcoef : Cw S N (dsf0 S) α C₁ C₂ ≤ B_w)
    (hsum : S.toContSeq.r1 (3 / 8) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hRM : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hSize : ∀ y : Bp S, 2 * S.L ^ S.toDomSeq.sc y.1 < SequenceAverages.N0 S)
    {q : Cube} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hβ₀ : β₀ < 1) (hη : 0 < η) (hC : 0 ≤ C)
    (hPoint : ∀ γ, η ≤ γ → scalarMixedPointwiseCoeff S N α γ C₁ C₂ B_w ≤ C)
    (hCoeff : ∀ β' γ, min η (1 / 2) ≤ β' → β' ≤ max β₀ (min η (1 / 2)) → η ≤ γ →
      scalarMixedHolderWalkCoeff (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) S N
        α β' γ C₁ C₂ B_w B_tr 4 1 ≤ C) :
    ∀ (β : ℝ), 0 ≤ β → β ≤ β₀ →
    ∀ (y : Bp S) (ζ : Fine → ℝ) {Z₀ Zβ : ℝ}, 0 ≤ Z₀ → 0 ≤ Zβ → BlockHolderCutoff S y β ζ Z₀ Zβ →
    ∀ (s : Bool) (κ : Fin 4) (t : Bool) (ν : Fin 4) (l : List Cube) (p : Bp S) (f : Form) {A B : ℝ},
      0 ≤ A → 0 ≤ B → (∀ x, aB S p ≤ (Blocks.dinf x p.1 : ℝ) → f x = 0) →
      (∀ x, ‖f x‖ ≤ A) → holderNorm S.L (S.toDomSeq.sc p.1) U (β + η) (fun (_ : Unit) => f) ≤ B →
      ∀ Dω : ℝ, WalksG.IsLow (ptsB hM hR) (dB S) l y p Dω →
        let H := hCDir (N := N) S hM hR hD
        let G := fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
          (scalarCubeOp hM hR hme heM hD U r)
        let Δ := DeltaS S.toDomSeq U (Wf S U)
        let L := (S.L : ℝ)
        let ρ := (7 / 8 * dsf0 S - Real.log L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) / 2
        let b := B_w / L ^ S.mM * S.toContSeq.c1 (3 / 8) (dsf0 S)
        holderNorm S.L (S.toDomSeq.sc y.1) U β
          (fun (_ : Unit) x => (ζ x : ℂ) • Dd s U κ (WalksG.walkTerm Δ H G q l (Dd t U ν f)) x) ≤
          (4 * L * (Γ + 1) + L + 1) * (Z₀ + Zβ) * Real.exp (2 * ρ * (8 * L + 2)) *
            C * b ^ l.length * Real.exp (-(ρ * Dω)) * (B + 3 * A) := by
  intro β hβ hβb y ζ Z₀ Zβ hZ₀ hZβ hζ s κ t ν l p f A B hA hB hf hfA hfB Dω hDω H G Δ L ρ b
  let β' := max β (min η (1 / 2))
  let γ := β + η
  have hηγ : η ≤ γ := le_add_of_nonneg_left hβ
  have hγ : 0 < γ := hη.trans_le hηγ
  have hβ' : β' < 1 := max_lt (hβb.trans_lt hβ₀) ((min_le_right _ _).trans_lt (by norm_num))
  have hβγ : β' ≤ γ := max_le (le_add_of_nonneg_right hη.le) ((min_le_left _ _).trans hηγ)
  have hβ'₀ : 0 ≤ β' := hβ.trans (le_max_left _ _)
  have hCoeff' := hCoeff β' γ (le_max_right _ _) (max_le_max hβb le_rfl) hηγ
  have hδ := dsf0_pos S
  have hε := logL_div_le S hδ ((r1_716_le S hδ).trans hsum)
  have hρ : 0 ≤ ρ := by dsimp only [ρ, L]; linarith only [hδ, hε]
  have hb : 0 ≤ b := by dsimp only [b, Summation.ContSeq.c1]; positivity
  let v := Dd s U κ (WalksG.walkTerm Δ H G q l (Dd t U ν f))
  let K := C * b ^ l.length * (B + 3 * A)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hH (u : Bp S) (Du : ℝ) (hDu : WalksG.IsLow (ptsB hM hR) (dB S) l u p Du)
      (w : Fine → ℝ) (hw : BlockHolderCutoff S u β' w 1 4) (_ : 1 ≤ S.toDomSeq.sc u.1) :
      holderNorm S.L (S.toDomSeq.sc u.1) U β' (fun (_ : Unit) x => (w x : ℂ) • v x) ≤
        K * aB S u ^ (0 : ℕ) * Real.exp (-(ρ * Du)) := by
    obtain ⟨C', _, hC', hs⟩ := scalar_dirichlet_walk_mixed_holder_all hM hR hme heM hD U hM₃ hC₁ hLip hC₂ hSecond
      hframe hW hWide hBtr hU hB_w hcoef hsum hRM hq u (hSize u) hβ'₀ hβ' hβγ hγ w
      (show 0 ≤ (4 : ℝ) by norm_num) zero_le_one
      (fun x hx => hw.supported x (by exact_mod_cast hx)) hw.norm_le
      (fun x x' hd => by
        rw [abs_sub_comm (w x) (w x')]
        exact hw.modulus x x' (by exact_mod_cast hd))
    have hv := hs s κ t ν l p f hA hB hf hfA hfB Du hDu
    refine hv.trans ?_
    change C' * b ^ l.length * Real.exp (-(ρ * Du)) * (B + 3 * A) ≤ _
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hC'.trans hCoeff') (pow_nonneg hb _))
      (Real.exp_pos _).le) (by positivity)).trans_eq (by simp only [pow_zero, mul_one, K]; ring)
  have hValue (u : Bp S) (Du : ℝ) (hDu : WalksG.IsLow (ptsB hM hR) (dB S) l u p Du) :
      nrmB S v u ≤ K * aB S u ^ (0 : ℕ) * Real.exp (-(ρ * Du)) := by
    have h := scalar_dirichlet_walk_mixed_sup_all_lengths hM hR hme heM hD U hM₃
      hα hC₁ hLip hC₂ hSecond hframe hW hB_w hcoef hsum hγ
    refine (h.2 s κ t ν q l u p f hA hB hf hfA hfB Du hDu).trans ?_
    change scalarMixedPointwiseCoeff S N α γ C₁ C₂ B_w * b ^ l.length *
      Real.exp (-(ρ * Du)) * (B + 3 * A) ≤ _
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hPoint γ hηγ) (pow_nonneg hb _))
      (Real.exp_pos _).le) (by positivity)).trans_eq (by simp only [pow_zero, mul_one, K]; ring)
  have hh := scalar_walk_holder_of_stronger_exponent S (ptsB hM hR) l U y p v 0
    hβ (le_max_left _ _) hβ'.le hK hK hΓ hρ hRM hDω
    (fun x x' path hd hp hx => hTransport y x x' path hd hp hx (v x')) hH hValue ζ hZ₀ hZβ hζ
  refine hh.trans_eq ?_
  simp only [max_self, Nat.mul_zero, pow_zero, one_mul, mul_one]
  dsimp only [K, L]
  ring

end CoreLean.WalkLocal
