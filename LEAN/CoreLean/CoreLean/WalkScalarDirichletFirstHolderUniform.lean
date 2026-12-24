module

public import CoreLean.WalkHolderUniformProfile
public import CoreLean.WalkScalarHolderCoefficientUniform

@[expose] public section

/-! First-output scalar Hölder bounds uniform down to exponent zero. -/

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
/-- With a uniform upper bound for the positive-exponent coefficient, the
first scalar walk derivative has a common local bound at every exponent
in the prescribed closed interval and for every cutoff. -/
theorem scalar_dirichlet_walk_first_holder_uniform (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {α C₁ C₂ B_w B_tr Γ β₀ B : ℝ}
    (hC₁ : 0 ≤ C₁) (hLip : ∀ x y, |prof x - prof y| ≤ C₁ * |x - y|)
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
    (hB_w : 0 ≤ B_w) (hcoef : Cw S N (dsf0 S) α C₁ C₂ ≤ B_w)
    (hsum : S.toContSeq.r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hRM : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hSize : ∀ y : Bp S, 2 * S.L ^ S.toDomSeq.sc y.1 < SequenceAverages.N0 S)
    {q : Cube} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hβ₀ : β₀ < 1) (hB : 0 ≤ B)
    (hCoeff : ∀ γ, 1 / 2 ≤ γ → γ ≤ max β₀ (1 / 2) →
      scalarFirstHolderWalkCoeff (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) S N
        α γ C₁ C₂ B_tr 4 1 ≤ B) :
    ∀ (β : ℝ), 0 ≤ β → β ≤ β₀ →
    ∀ (y : Bp S) (ζ : Fine → ℝ) {Z₀ Zβ : ℝ}, 0 ≤ Z₀ → 0 ≤ Zβ → BlockHolderCutoff S y β ζ Z₀ Zβ →
    ∀ (s : Bool) (κ : Fin 4) (l : List Cube) (p : Bp S) (f : Form) {A : ℝ},
      0 ≤ A → (∀ x, (S.L : ℝ) ^ S.toDomSeq.sc p.1 ≤ (Blocks.dinf x p.1 : ℝ) → f x = 0) →
      (∀ x, ‖f x‖ ≤ A) → ∀ Dω : ℝ, WalksG.IsLow (ptsB hM hR) (dB S) l y p Dω →
        let H := hCDir (N := N) S hM hR hD
        let G := fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
          (scalarCubeOp hM hR hme heM hD U r)
        let Δ := DeltaS S.toDomSeq U (Wf S U)
        let L := (S.L : ℝ)
        let ρ := 7 / 16 * dsf0 S
        let b := B_w / L ^ S.mM * S.toContSeq.c1 (7 / 16) (dsf0 S)
        let C := 16 * (L + 3) ^ 4 * L ^ 4 * (4 * L * (Γ + 1) + L + 1) * L ^ 2 *
          Real.exp (ρ * (16 * L + 4 + (8 * L ^ 2 + 2))) * B
        holderNorm S.L (S.toDomSeq.sc y.1) U β
          (fun (_ : Unit) x => (ζ x : ℂ) • Dd s U κ (WalksG.walkTerm Δ H G q l f) x) ≤
          C * (Z₀ + Zβ) * aB S y * b ^ l.length * Real.exp (-(ρ * Dω)) * A := by
  classical
  intro β hβ hβb y ζ Z₀ Zβ hZ₀ hZβ hζ s κ l p f A hA hf hfA Dω hDω H G Δ L ρ b C
  let β' := max β (1 / 2)
  have hβ' : β' < 1 := max_lt (hβb.trans_lt hβ₀) (by norm_num)
  have hCoeff' := hCoeff β' (le_max_right _ _) (max_le_max hβb le_rfl)
  obtain ⟨F, _⟩ := hframe q hq
  have hα := F.estimate.hα0
  have hδ := dsf0_pos S
  have hρ : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have hb : 0 ≤ b := by dsimp only [b, Summation.ContSeq.c1]; positivity
  let P := Real.sqrt N * Cuw1 S S N (dsf0 S) α C₁ 0
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  have hPB : P ≤ B := ((scalar_first_holder_walk_coeff_controls_factors T S N
    (β := β') (C₂ := C₂) hα hC₁ hBtr).1).trans hCoeff'
  let W := DdL s U κ * WalksG.walkTerm Δ H G q l
  let C₁' := 4 * L * (Γ + 1) + L + 1
  let E := L ^ 2 * Real.exp (2 * ρ * (8 * L + 2))
  let K := C₁' * (Z₀ + Zβ) * E * B * aB S y * b ^ l.length
  have hK : 0 ≤ K := by dsimp only [K, C₁', E, L]; have := (aB_pos S y).le; positivity
  have hBlock (z : Bp S) (Dz : ℝ) (hDz : WalksG.IsLow (ptsB hM hR) (dB S) l y z Dz)
      (g : Form) (A₀ : ℝ) (hA₀ : 0 ≤ A₀)
      (hg : ∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1 → g x = 0)
      (hgA : ∀ x, ‖g x‖ ≤ A₀) :
      holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • W g x) ≤
        K * Real.exp (-(ρ * Dz)) * A₀ := by
    let v := Dd s U κ (WalksG.walkTerm Δ H G q l g)
    let J := B * b ^ l.length * A₀
    have hJ : 0 ≤ J := by dsimp only [J]; positivity
    have hg' (x : Fine) (hx : aB S z ≤ (Blocks.dinf x z.1 : ℝ)) : g x = 0 := by
      refine hg x fun hxB => ?_
      have ht := dinf_le_half S hxB
      have ha : Blocks.half S.L (S.toDomSeq.sc z.1) < S.L ^ S.toDomSeq.sc z.1 := by
        unfold Blocks.half
        have hp := pow_pos S.Lpos (S.toDomSeq.sc z.1)
        omega
      exact (not_lt_of_ge hx) (by unfold aB; exact_mod_cast ht.trans_lt ha)
    have hH (u : Bp S) (Du : ℝ) (hDu : WalksG.IsLow (ptsB hM hR) (dB S) l u z Du)
        (w : Fine → ℝ) (hw : BlockHolderCutoff S u β' w 1 4) (_ : 1 ≤ S.toDomSeq.sc u.1) :
        holderNorm S.L (S.toDomSeq.sc u.1) U β' (fun (_ : Unit) x => (w x : ℂ) • v x) ≤
          J * aB S u ^ (1 : ℕ) * Real.exp (-(ρ * Du)) := by
      have hs := scalar_dirichlet_walk_first_holder_all hM hR hme heM hD U hM₃ hC₁ hLip hC₂ hSecond
        hframe hW hWide hBtr hU hB_w hcoef hsum hRM hq u (hSize u)
        (show 0 ≤ β' from (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (le_max_right _ _)) hβ'
        w (show 0 ≤ (4 : ℝ) by norm_num) zero_le_one
        (fun x hx => hw.supported x (by exact_mod_cast hx)) hw.norm_le
        (fun x x' hd => by
          rw [abs_sub_comm (w x) (w x')]
          exact hw.modulus x x' (by exact_mod_cast hd))
      have hv := hs.2 s κ l z g hA₀ hg' hgA Du hDu
      refine hv.trans ?_
      change scalarFirstHolderWalkCoeff T S N α β' C₁ C₂ B_tr 4 1 * aB S u * b ^ l.length *
        Real.exp (-(ρ * Du)) * A₀ ≤ _
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCoeff' (aB_pos S u).le) (pow_nonneg hb _))
        (Real.exp_pos _).le) hA₀).trans_eq (by simp only [pow_one, J]; ring)
    have hValue (u : Bp S) (Du : ℝ) (hDu : WalksG.IsLow (ptsB hM hR) (dB S) l u z Du) :
        nrmB S v u ≤ J * aB S u ^ (1 : ℕ) * Real.exp (-(ρ * Du)) := by
      have h := (scalar_dirichlet_walk_first_and_lap_pointwise hM hR hme heM hD U hM₃
        hα hC₁ hLip hC₂ hSecond hframe hW hB_w hcoef hsum s κ q l u z g hg hA₀ hgA Du hDu).1
      have hscale : Cuw1 S S N (dsf0 S) α C₁ (S.toDomSeq.sc u.1) =
          Cuw1 S S N (dsf0 S) α C₁ 0 * aB S u := by simp only [Cuw1, aB, pow_zero, mul_one]
      refine h.trans ?_
      rw [hscale]
      change Real.sqrt N * (Cuw1 S S N (dsf0 S) α C₁ 0 * aB S u) *
        (b ^ l.length * Real.exp (-(7 / 8 * dsf0 S / 2 * Du)) * A₀) ≤ _
      rw [show 7 / 8 * dsf0 S / 2 = ρ by dsimp only [ρ]; ring]
      calc
        _ = P * (aB S u * b ^ l.length * Real.exp (-(ρ * Du)) * A₀) := by dsimp only [P]; ring
        _ ≤ B * (aB S u * b ^ l.length * Real.exp (-(ρ * Du)) * A₀) :=
          mul_le_mul_of_nonneg_right hPB (by have := (aB_pos S u).le; positivity)
        _ = _ := by simp only [pow_one, J]; ring
    have hh := scalar_walk_holder_of_stronger_exponent S (ptsB hM hR) l U y z v 1
      hβ (le_max_left _ _) hβ'.le hJ hJ hΓ hρ hRM hDz
      (fun x x' path hd hp hx => hTransport y x x' path hd hp hx (v x')) hH hValue ζ hZ₀ hZβ hζ
    refine hh.trans_eq ?_
    simp only [max_self, pow_one]
    change C₁' * (Z₀ + Zβ) * (E * J * aB S y * Real.exp (-(ρ * Dz))) = _
    dsimp only [J, K]
    ring
  have hh := scalar_holder_of_enlarged_source hM hR U hRM β ζ W (ptsB hM hR) l y p
    hρ hK hDω hBlock f hA hf hfA
  refine hh.trans_eq ?_
  dsimp only [C, K, C₁', E, L]
  rw [show ρ * (16 * (S.L : ℝ) + 4 + (8 * (S.L : ℝ) ^ 2 + 2)) =
    2 * ρ * (8 * S.L + 2) + ρ * (8 * (S.L : ℝ) ^ 2 + 2) by ring, Real.exp_add]
  ring

end CoreLean.WalkLocal
