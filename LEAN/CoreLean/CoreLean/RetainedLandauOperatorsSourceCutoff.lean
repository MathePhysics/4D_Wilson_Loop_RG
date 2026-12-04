import CoreLean.RetainedLandauOperatorsRoughValueCutoff
import CoreLean.RetainedLandauOperatorsGreenSourcePointwise

/-! Physical output cutoffs at the two kinds of divergence sources. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators PairConcrete SmallFieldBlocks SFBounds Transports
  VecUnits
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Tensor" => Fin 4 → Forms
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "spacing[" p "]" => (a0 S * aB S p)

/-- The change of determining-block spacing is absorbed by a loss of exponential decay. -/
theorem retained_landau_spacing_power (y p : Bp S) (m : ℕ) {ρ δ : ℝ}
    (hSlack : m * (Real.log S.L / RM) ≤ ρ - δ) :
    spacing[p]^m * Real.exp (-(ρ * dB S y p)) ≤
      (S.L : ℝ)^m * spacing[y]^m * Real.exp (-(δ * dB S y p)) := by
  let t := Real.log S.L / RM
  have hRatio : spacing[p] ≤ (S.L : ℝ) * spacing[y] * Real.exp (t * dB S y p) :=
    (mul_le_mul_of_nonneg_left (aB_up S y p) (a0_pos S).le).trans_eq (by dsimp only [t]; ring)
  have hExp : Real.exp ((m * t) * dB S y p) ≤ Real.exp ((ρ - δ) * dB S y p) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hSlack (dB_nonneg S y p))
  have hPow : spacing[p]^m ≤ (S.L : ℝ)^m * spacing[y]^m * Real.exp ((ρ - δ) * dB S y p) := by
    refine (pow_le_pow_left₀ (mul_pos (a0_pos S) (aB_pos S p)).le hRatio m).trans ?_
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
    apply mul_le_mul_of_nonneg_left _
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg S.L) _) (pow_nonneg (mul_pos (a0_pos S) (aB_pos S y)).le _))
    exact (le_of_eq (by congr 1; ring)).trans hExp
  refine (mul_le_mul_of_nonneg_right hPow (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

omit [NeZero N] in
private theorem scalarCutoffHolderBound_add {U V : Config N (SequenceAverages.N0 S)}
    {y : Bp S} {β C E : ℝ} {f g : Fine → Mat}
    (hf : ScalarCutoffHolderBound U V y β f C) (hg : ScalarCutoffHolderBound U V y β g E) :
    ScalarCutoffHolderBound U V y β (fun x => f x + g x) (C + E) := by
  have hAdd : ‖fun x => f x + g x‖ ≤ ‖f‖ + ‖g‖ := norm_add_le f g
  refine ⟨(add_le_add (holderNorm_add_le' f g) hAdd).trans ?_, ?_⟩
  · linarith only [hf.1, hg.1]
  · rw [mul_add]
    exact (holderNorm_add_le' f g).trans (add_le_add hf.2 hg.2)

omit [NeZero N] in
private theorem scalarCutoffHolderBound_increase {U V : Config N (SequenceAverages.N0 S)}
    {y : Bp S} {β M M' : ℝ} {f : Fine → Mat}
    (h : ScalarCutoffHolderBound U V y β f M) (hM : M ≤ M') :
    ScalarCutoffHolderBound U V y β f M' :=
  ⟨h.1.trans hM, h.2.trans (mul_le_mul_of_nonneg_left hM
    (Real.rpow_nonneg (mul_pos (a0_pos S) (aB_pos S y)).le _))⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5500000 in
-- Add the smooth difference in each physical output norm and absorb the input spacing.
/-- The weighted smooth differences give the full divergence-source
output cutoff estimates of a corrected Green inverse. -/
theorem retained_landau_source_cutoff_of_differences {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    (F : Module.End ℂ Forms) {r ρ δ β₀ ε B₀ Bβ B'₀ B'β α C D : ℝ}
    (hProp : VectorPhysicalPropagatorClaims hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hWide : WideDom S (S.ef ⁻¹' ΩD)) (hU : LatticeKappa.IsGField G U) (X : Forms)
    (hα : 0 ≤ α) (hαs : 32 * (S.L : ℝ) * α ≤ 1)
    (hReg : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α)
    (hMove : V = AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X))
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (hρ : 0 ≤ ρ) (hδr : δ ≤ r) (hβ₀ : β₀ ≤ 1)
    (hBβ : 0 ≤ Bβ) (hB'β : 0 ≤ B'β) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hTrans : ∀ y : Bp S, VectorBlockTransports S V y 2)
    (hSlack : 2 * (Real.log S.L / RM) ≤ ρ - δ) :
    let F₀ := GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S)
    (∀ (p : Bp S) (d : Bool) (f : Tensor) (M : ℝ), 0 ≤ M →
      (∀ ν i x, ‖f ν i x‖ ≤ M) → (∀ ν i x, aB S p ≤ (Blocks.dinf x p.1 : ℝ) → f ν i x = 0) →
      let g := physicalVectorDivergence d (aC S) V f
      dirichletWeightedFieldNorm V ρ p (F g - F₀ g) ≤ C * spacing[p]^2 * M) →
    (∀ (p : Bp S) (b d : Bool) (i κ : Fin 4) (f : Tensor) (M β : ℝ), 0 ≤ M →
      (∀ ν j x, ‖f ν j x‖ ≤ M) → (∀ ν j x, aB S p ≤ (Blocks.dinf x p.1 : ℝ) → f ν j x = 0) →
      0 ≤ β → β ≤ β₀ →
      let g := physicalVectorDivergence d (aC S) V f
      ∀ y : Bp S, Real.exp (ρ * dB S y p) * scalarCutoffNorm V y β (determiningCutoff y)
        (vectorSignedDiff b (aC S) V κ (F g - F₀ g) i) ≤ spacing[y]⁻¹ ^ 2 * (D * spacing[p]^2 * M)) →
    let Cval := 24 * ((S.L : ℝ)^3 * Real.exp (ρ * (8 * S.L + 2))) * C * (S.L : ℝ)^2
    let Cgrad := retainedLandauArbitraryCutoffLoss S ρ * D * (S.L : ℝ)^2
    ∀ (y p : Bp S) (β : ℝ), 0 ≤ β → β ≤ β₀ → ∀ (ζ : Fine → ℝ) (Z₀ Zβ : ℝ),
      0 ≤ Z₀ → 0 ≤ Zβ → BlockHolderCutoff S y β ζ Z₀ Zβ →
      ∀ (b d : Bool) (i κ : Fin 4) (f : Tensor) (M : ℝ), 0 ≤ M →
        (∀ ν j z, aB S p ≤ (Blocks.dinf z p.1 : ℝ) → f ν j z = 0) →
        (∀ ν j z, ‖f ν j z‖ ≤ M) →
        let g := F (physicalVectorDivergence d (aC S) V f)
        let cut (v : Forms) := fun x => (ζ x : ℂ) • v i x
        ScalarCutoffHolderBound U V y β (cut g)
          (((Bβ + Cval) * Real.exp (-(δ * dB S y p))) * (spacing[y] * ((Z₀ + Zβ) * M))) ∧
        (β + ε ≤ 1 → ∀ H : ℝ, 0 ≤ H →
          (∀ ν j, holderNorm S.L (S.toDomSeq.sc p.1) U (β + ε) (fun (_ : Unit) z => f ν j z) ≤ H) →
          ScalarCutoffHolderBound U V y β (cut (vectorSignedDiff b (aC S) V κ g))
            (((B'β + Cgrad) * Real.exp (-(δ * dB S y p))) * ((Z₀ + Zβ) * (H + M)))) := by
  intro F₀ hDiff hGrad Cval Cgrad y p β hβ hβmax ζ Z₀ Zβ hZ₀ hZβ hζ b d i κ f M hM hSupp hf g cut
  let q := physicalVectorDivergence d (aC S) V f
  let a := F₀ q
  let e := g - a
  let W := Real.exp (-(δ * dB S y p))
  have hExp : Real.exp (-(r * dB S y p)) ≤ W :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hδr (dB_nonneg S y p)))
  have hs : 0 < spacing[y] := mul_pos (a0_pos S) (aB_pos S y)
  have hZ : 0 ≤ Z₀ + Zβ := add_nonneg hZ₀ hZβ
  have hWeight := retained_landau_spacing_power y p 2 (by simpa only [Nat.cast_ofNat] using hSlack)
  have ha (x : Fine) : cut g x = cut a x + cut e x := by
    change (ζ x : ℂ) • g i x = _
    have hge : g = a + e := by dsimp only [e]; abel
    conv_lhs => rw [hge]
    simp only [cut, Pi.add_apply, smul_add]
  let der := vectorSignedDiff b (aC S) V κ
  have hder (x : Fine) : cut (der g) x = cut (der a) x + cut (der e) x := by
    have hge : g = a + e := by dsimp only [e]; abel
    change (ζ x : ℂ) • der g i x = _
    conv_lhs => rw [hge, map_add]
    simp only [cut, Pi.add_apply, smul_add]
  obtain ⟨hBaseValue, hBaseGradient⟩ := hProp.sourceHolder y p β hβ hβmax ζ Z₀ Zβ hZ₀ hZβ hζ
    b d i κ f M hM hSupp hf
  constructor
  · have hE := retained_landau_value_cutoff_of_weighted_field hWide U V X e hU hα hαs hReg hMove
      hRM hρ hβ (hβmax.trans hβ₀) (by positivity : 0 ≤ C * spacing[p]^2 * M)
      hTrans y p i ζ hZ₀ hZβ hζ (hDiff p d f M hM hf hSupp)
    have hValue : ScalarCutoffHolderBound U V y β (cut e) (Cval * W * (spacing[y] * ((Z₀ + Zβ) * M))) := by
      apply scalarCutoffHolderBound_increase hE
      dsimp only [Cval]
      rw [div_eq_mul_inv, mul_inv, ← Real.exp_neg]
      calc
        _ = (24 * ((S.L : ℝ)^3 * Real.exp (ρ * (8 * S.L + 2))) * C * (Z₀ + Zβ) * M * spacing[y]⁻¹) *
            (spacing[p]^2 * Real.exp (-(ρ * dB S y p))) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hWeight (by positivity)).trans_eq (by
          dsimp only [W]
          field_simp [(a0_pos S).ne', (aB_pos S y).ne'] <;> ring)
    have hBase : ScalarCutoffHolderBound U V y β (cut a) (Bβ * W * (spacing[y] * ((Z₀ + Zβ) * M))) :=
      scalarCutoffHolderBound_increase hBaseValue (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hExp hBβ) (by positivity))
    change ScalarCutoffHolderBound U V y β (cut g) _
    rw [funext ha]
    exact scalarCutoffHolderBound_increase (scalarCutoffHolderBound_add hBase hValue) (le_of_eq (by ring))
  · intro hβε H hH hF
    have hE := retained_landau_scalar_cutoff_of_determining hWide U V X hU hα hαs hReg hMove
      hRM hρ hβ (hβmax.trans hβ₀) (by positivity : 0 ≤ D * spacing[p]^2 * M)
      hTrans y p (der e i) ζ hZ₀ hZβ hζ (hGrad p b d i κ f M β hM hf hSupp hβ hβmax)
    have hGd : ScalarCutoffHolderBound U V y β (cut (der e)) (Cgrad * W * ((Z₀ + Zβ) * M)) := by
      apply scalarCutoffHolderBound_increase hE
      dsimp only [Cgrad]
      have hLoss : 0 ≤ retainedLandauArbitraryCutoffLoss S ρ := by
        dsimp only [retainedLandauArbitraryCutoffLoss]; positivity
      calc
        _ = (retainedLandauArbitraryCutoffLoss S ρ * (Z₀ + Zβ) * spacing[y]⁻¹ ^ 2 * D * M) *
            (spacing[p]^2 * Real.exp (-(ρ * dB S y p))) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hWeight (by positivity)).trans_eq (by
          dsimp only [W]
          field_simp [(a0_pos S).ne', (aB_pos S y).ne'] <;> ring)
    have hCs : 0 ≤ Cgrad := by dsimp only [Cgrad, retainedLandauArbitraryCutoffLoss]; positivity
    have hGd' := scalarCutoffHolderBound_increase hGd
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hH) hZ)
        (mul_nonneg hCs (Real.exp_pos _).le))
    have hBase : ScalarCutoffHolderBound U V y β (cut (der a)) (B'β * W * ((Z₀ + Zβ) * (H + M))) :=
      scalarCutoffHolderBound_increase (hBaseGradient hβε H hH hF) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hExp hB'β) (by positivity))
    change ScalarCutoffHolderBound U V y β (cut (der g)) _
    rw [funext hder]
    exact scalarCutoffHolderBound_increase (scalarCutoffHolderBound_add hBase hGd') (le_of_eq (by ring))

end

end CoreLean.WalkLocal
