module

public import CoreLean.WalkHolderUniformProfile
public import CoreLean.WalkScalarDirichletTransposeHolder

@[expose] public section

/-! Uniform smaller-exponent bounds for the transposed scalar walk. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox Transports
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
/-- The transposed source difference obeys a local bound at every smaller
exponent with the same coefficient for the whole closed interval. -/
theorem scalar_dirichlet_walk_transpose_holder_uniform (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {α C₁ C₂ b Γ β₀ B : ℝ} (hα : 0 ≤ α) (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |prof x - prof y| ≤ C₁ * |x - y|) (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∃ F : ClippedScalarFrame T D U α (dsf0 S), ∀ μ z, z ∈ nearD T D →
        U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (hW : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      WideDom (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q))
    (hWide : WideDom S (S.ef ⁻¹' ΩD)) (hΓ : 0 ≤ Γ)
    (hTransport : ∀ (y : Bp S) (x z : Fine) (path : List (Bond (SequenceAverages.N0 S))),
      Blocks.d1 x z ≤ S.L ^ S.toDomSeq.sc y.1 → IsShortest x z path →
      (Blocks.dinf z y.1 : ℝ) < aB S y → ∀ Z : Mat, ‖Ad (U.hol path) Z‖ ≤ Γ * ‖Z‖)
    (hb : 0 < b) (hbE : bSE S S N (dsf0 S) C₁ C₂ ≤ b)
    (hsum : S.toContSeq.r1 (3 / 8) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hRM : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hSize : ∀ y : Bp S, 2 * S.L ^ S.toDomSeq.sc y.1 < SequenceAverages.N0 S)
    (hβ₀ : β₀ < 1) (hB : 0 ≤ B)
    (hPoint : Real.sqrt N * Cuw1 S S N (dsf0 S) α C₁ 0 * S.L ≤ B)
    (hCoeff : ∀ γ, 1 / 2 ≤ γ → γ ≤ max β₀ (1 / 2) →
      scalarTransposeHolderWalkCoeff S N α γ C₁ C₂ b 4 1 ≤ B) :
    ∀ β : ℝ, 0 ≤ β → β ≤ β₀ →
    ∀ (y : Bp S) (ζ : Fine → ℝ) {Z₀ Zβ : ℝ}, 0 ≤ Z₀ → 0 ≤ Zβ → BlockHolderCutoff S y β ζ Z₀ Zβ →
    ∀ (q : Cube) (l : List Cube), (toDomainsDirichlet S hM hR hD).InD q →
      (toDomainsDirichlet S hM hR hD).InD (WalksG.lastCube q l) →
    ∀ (s : Bool) (κ : Fin 4) (p : Bp S) (f : Form) {A : ℝ}, 0 ≤ A →
      (∀ x, aB S p ≤ (Blocks.dinf x p.1 : ℝ) → f x = 0) → (∀ x, ‖f x‖ ≤ A) →
      ∀ Dω : ℝ, WalksG.IsLow (ptsB hM hR) (dB S) (q :: l).reverse.tail y p Dω →
        let L := (S.L : ℝ)
        let ρ := (7 / 8 * dsf0 S - Real.log L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) / 2
        let c := S.toContSeq.c1 (3 / 8) (dsf0 S)
        let C := 16 * (L + 3) ^ 4 * L ^ 4 * (4 * L * (Γ + 1) + L + 1) * L ^ 2 *
          Real.exp (ρ * (16 * L + 4 + (8 * L ^ 2 + 2))) * B
        holderNorm S.L (S.toDomSeq.sc y.1) U β
          (fun (_ : Unit) x => (ζ x : ℂ) • scalarDirichletWalkT hM hR hme heM hD U q l (Dd s U κ f) x) ≤
          C * (Z₀ + Zβ) * aB S y * (b * c) ^ l.length * Real.exp (-(ρ * Dω)) * A := by
  classical
  intro β hβ hβb y ζ Z₀ Zβ hZ₀ hZβ hζ q l hq hLast s κ p f A hA hf hfA Dω hDω L ρ c C
  let β' := max β (1 / 2)
  have hβ' : β' < 1 := max_lt (hβb.trans_lt hβ₀) (by norm_num)
  have hβ'₀ : 0 ≤ β' := hβ.trans (le_max_left _ _)
  have hCoeff' := hCoeff β' (le_max_right _ _) (max_le_max hβb le_rfl)
  have hδ := dsf0_pos S
  have hε := logL_div_le S hδ ((r1_716_le S hδ).trans hsum)
  have hρ : 0 ≤ ρ := by dsimp only [ρ, L]; linarith only [hδ, hε]
  have hc : 0 ≤ c := by dsimp only [c, Summation.ContSeq.c1]; positivity
  let W := scalarDirichletWalkTLinear hM hR hme heM hD U q l * DdL s U κ
  let C₁' := 4 * L * (Γ + 1) + L + 1
  let E := L ^ 2 * Real.exp (2 * ρ * (8 * L + 2))
  let K := C₁' * (Z₀ + Zβ) * E * B * aB S y * (b * c) ^ l.length
  have hK : 0 ≤ K := by dsimp only [K, C₁', E, L]; have := (aB_pos S y).le; positivity
  have hBlock (z : Bp S) (Dz : ℝ)
      (hDz : WalksG.IsLow (ptsB hM hR) (dB S) (q :: l).reverse.tail y z Dz)
      (g : Form) (A₀ : ℝ) (hA₀ : 0 ≤ A₀)
      (hg : ∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1 → g x = 0)
      (hgA : ∀ x, ‖g x‖ ≤ A₀) :
      holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • W g x) ≤
        K * Real.exp (-(ρ * Dz)) * A₀ := by
    let v := scalarDirichletWalkT hM hR hme heM hD U q l (Dd s U κ g)
    let J := B * (b * c) ^ l.length * A₀
    have hJ : 0 ≤ J := by dsimp only [J]; positivity
    have hg' (x : Fine) (hx : aB S z ≤ (Blocks.dinf x z.1 : ℝ)) : g x = 0 := by
      refine hg x fun hxB => ?_
      have ht := dinf_le_half S hxB
      have ha : Blocks.half S.L (S.toDomSeq.sc z.1) < S.L ^ S.toDomSeq.sc z.1 := by
        unfold Blocks.half
        have hp := pow_pos S.Lpos (S.toDomSeq.sc z.1)
        omega
      exact (not_lt_of_ge hx) (by unfold aB; exact_mod_cast ht.trans_lt ha)
    have hH (u : Bp S) (Du : ℝ)
        (hDu : WalksG.IsLow (ptsB hM hR) (dB S) (q :: l).reverse.tail u z Du)
        (w : Fine → ℝ) (hw : BlockHolderCutoff S u β' w 1 4) (_ : 1 ≤ S.toDomSeq.sc u.1) :
        holderNorm S.L (S.toDomSeq.sc u.1) U β' (fun (_ : Unit) x => (w x : ℂ) • v x) ≤
          J * aB S u ^ (1 : ℕ) * Real.exp (-(ρ * Du)) := by
      have hs := scalar_dirichlet_transpose_walk_holder_all hM hR hme heM hD U hM₃ hC₁ hLip hC₂ hSecond
        hframe hW hWide hb hbE hsum hRM q l hq hLast u (hSize u) hβ'₀ hβ'
        w (show 0 ≤ (4 : ℝ) by norm_num) zero_le_one
        (fun x hx => hw.supported x (by exact_mod_cast hx)) hw.norm_le
        (fun x x' hd => by
          rw [abs_sub_comm (w x) (w x')]
          exact hw.modulus x x' (by exact_mod_cast hd))
      have hv := hs.2 s κ z g hA₀ hg' hgA Du hDu
      refine hv.trans ?_
      change scalarTransposeHolderWalkCoeff S N α β' C₁ C₂ b 4 1 * aB S u * (b * c) ^ l.length *
        Real.exp (-(ρ * Du)) * A₀ ≤ _
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCoeff' (aB_pos S u).le) (pow_nonneg (mul_nonneg hb.le hc) _))
        (Real.exp_pos _).le) hA₀).trans_eq (by simp only [pow_one, J]; ring)
    have hValue (u : Bp S) (Du : ℝ)
        (hDu : WalksG.IsLow (ptsB hM hR) (dB S) (q :: l).reverse.tail u z Du) :
        nrmB S v u ≤ J * aB S u ^ (1 : ℕ) * Real.exp (-(ρ * Du)) := by
      refine (scalar_dirichlet_transpose_walk_source_sup hM hR hme heM hD U hM₃
        hα hC₁ hLip hC₂ hSecond hframe hb hbE hsum s κ q l u z g hg hA₀ hgA Du hDu).trans ?_
      change Real.sqrt N * Cuw1 S S N (dsf0 S) α C₁ 0 * S.L * aB S u * (b * c) ^ l.length *
        Real.exp (-(ρ * Du)) * A₀ ≤ _
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hPoint (aB_pos S u).le) (pow_nonneg (mul_nonneg hb.le hc) _))
        (Real.exp_pos _).le) hA₀).trans_eq (by simp only [pow_one, J]; ring)
    have hh := scalar_walk_holder_of_stronger_exponent S (ptsB hM hR) (q :: l).reverse.tail U y z v 1
      hβ (le_max_left _ _) hβ'.le hJ hJ hΓ hρ hRM hDz
      (fun x x' path hd hp hx => hTransport y x x' path hd hp hx (v x')) hH hValue ζ hZ₀ hZβ hζ
    rw [show W g = v from scalar_dirichlet_walkT_linear_apply hM hR hme heM hD U q l (Dd s U κ g)]
    refine hh.trans_eq ?_
    simp only [max_self, pow_one]
    change C₁' * (Z₀ + Zβ) * (E * J * aB S y * Real.exp (-(ρ * Dz))) = _
    dsimp only [J, K]
    ring
  have hh := scalar_holder_of_enlarged_source hM hR U hRM β ζ W (ptsB hM hR) (q :: l).reverse.tail y p
    hρ hK hDω hBlock f hA hf hfA
  rw [show W f = scalarDirichletWalkT hM hR hme heM hD U q l (Dd s U κ f) from
    scalar_dirichlet_walkT_linear_apply hM hR hme heM hD U q l (Dd s U κ f)] at hh
  refine hh.trans_eq ?_
  dsimp only [C, K, C₁', E, L]
  rw [show ρ * (16 * (S.L : ℝ) + 4 + (8 * (S.L : ℝ) ^ 2 + 2)) =
    2 * ρ * (8 * S.L + 2) + ρ * (8 * (S.L : ℝ) ^ 2 + 2) by ring, Real.exp_add]
  ring

end CoreLean.WalkLocal
