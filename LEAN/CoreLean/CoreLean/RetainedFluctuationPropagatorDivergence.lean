import CoreLean.RetainedFluctuationPropagatorBounds

/-! The weighted scalar cutoff estimate for the fluctuation gauge term. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators SmallFieldBlocks SFBounds
  ConcretePairing PairConcrete VecUnits Transports
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "a₀" => a0 S
local notation "spacing[" p "]" => (a₀ * aB S p)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
set_option quotPrecheck false in
local notation "block[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "weight[" ρ "," y "," p "]" => Real.exp (ρ * dB S y p)

/-- The local cutoff norm is subadditive over finite sums of scalar responses. -/
theorem retainedFluctuation_scalarCutoffNorm_sum_le {ι : Type*} (V : Config N (SequenceAverages.N0 S))
    (y : Bp S) (β : ℝ) (ζ : Fine → ℝ) (s : Finset ι) (f : ι → Scalars) :
    scalarCutoffNorm V y β ζ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, scalarCutoffNorm V y β ζ (f i) := by
  let g (i : ι) := hmulL ζ (f i)
  have hg : hmulL ζ (∑ i ∈ s, f i) = ∑ i ∈ s, g i := by rw [map_sum]
  unfold scalarCutoffNorm
  rw [hg]
  change holderNorm S.L (S.toDomSeq.sc y.1) V β (fun (_ : Unit) x => (∑ i ∈ s, g i) x) +
      ‖∑ i ∈ s, g i‖ ≤
    ∑ i ∈ s, (holderNorm S.L (S.toDomSeq.sc y.1) V β (fun (_ : Unit) x => g i x) + ‖g i‖)
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_apply]
  exact add_le_add (holderNorm_sum_le S s g) (norm_sum_le _ _)

private theorem fluctuation_divergence_as_backward_diagonal (V : Config N (SequenceAverages.N0 S))
    (v : Forms) :
    Ds1L (aC S) V v = ∑ i : Fin 4, vectorSignedDiff false (aC S) V i v i := by
  funext x
  simp only [Ds1L_apply, Ds1, Finset.sum_apply, vectorSignedDiff_apply, signedDiff,
    Bool.false_eq_true, ite_false]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4300000 in
-- Bound the diagonal backward sum and apply the order-zero scalar projection.
/-- The cutoff estimate for the supported gauge source of a fine
response. Only cutoff estimates of its backward diagonal derivatives
are needed in addition to the weighted field norm. -/
theorem retainedFluctuation_RDs_cutoff_bound {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
    (hV : ∀ i x, V i x ∈ G.complexified)
    {r ρ β B₀ c C M H : ℝ}
    (hPhys : RetainedProjectionKernelClaims hG V ΩD r B₀)
    (hρ : 0 ≤ ρ) (hρr : ρ ≤ (r / 2) / 8) (hScale : 4 * Real.log S.L ≤ ((r / 2) / 8) * RM)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (hTrans : ∀ p : Bp S, VectorBlockTransports S V p C)
    (hC : 1 ≤ C) (hB₀ : 0 ≤ B₀) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hM : 0 ≤ M)
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r / 2 - 2 * ((r / 2) / 8)) * dB S y p))) ≤ c)
    (base : Bp S) (v : Forms) (hv : piF1 hG (S.ef ⁻¹' ΩD) v = v)
    (hValue : dirichletWeightedFieldNorm V ρ base v ≤ M)
    (hCut : ∀ p : Bp S, ∀ i : Fin 4, weight[ρ,p,base] *
      scalarCutoffNorm V p β (determiningCutoff p) (vectorSignedDiff false (aC S) V i v i) ≤
        spacing[p] ^ (-2 : ℝ) * H) :
    let Ψ := RsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (retainedFluctuationDs hG ΩD V v)
    let B := (S.L : ℝ) ^ (4 : ℝ) * B₀ * c
    let Zβ := 2 ^ 15 * (S.L : ℝ)^2
    let Bcut := (1 + C * Zβ) * (S.L : ℝ)^2 + C^2 * (S.L : ℝ)^3
    ∀ y : Bp S, weight[ρ,y,base] * scalarCutoffNorm V y β (determiningCutoff y) Ψ ≤
      spacing[y] ^ (-2 : ℝ) * (4 * H + Real.exp (ρ * (8 * S.L + 2)) * Bcut * (B * (4 * M))) := by
  intro Ψ B Zβ Bcut y
  let D := S.ef ⁻¹' ΩD
  let g := Ds1L (aC S) V v
  let P := PsD S hG (fun _ => True) logM V 1 D
  let W := weight[ρ,y,base]
  let E := Real.exp (ρ * (8 * S.L + 2))
  have hW : 0 < W := Real.exp_pos _
  have hgP : piF0 hG D g = g := Ds1L_piF1_fixed hG S V hV (aC S) D hv
  have hgLie (x : Fine) : g x ∈ G.lieC := by
    rw [← hgP]
    by_cases hx : x ∈ D
    · simpa [piF0, hx] using proj_mem hG (g x)
    · rw [show piF0 hG D g x = 0 by simp [piF0, hx]]
      exact (GaugeGroup.lieCSubmodule hG).zero_mem
  have he : retainedFluctuationDs hG ΩD V v = g := by
    change piF0 hG D (Ds1L (aC S) V (piF1 hG D v)) = g
    rw [hv, hgP]
  have hSplit : Ψ = g - P g := by
    dsimp only [Ψ]
    rw [he]
    change piF0 hG D g - P g = _
    rw [hgP]
  have hNorm := (dirichletWeightedFieldNorm_le_iff V ρ base v).mp hValue
  have hValueG (p : Bp S) (x : Fine) (hx : x ∈ block[p]) :
      weight[ρ,p,base] * ‖g x‖ ≤ spacing[p] ^ (-2 : ℝ) * (4 * M) := by
    rw [show g = ∑ i : Fin 4, vectorSignedDiff false (aC S) V i v i from
      fluctuation_divergence_as_backward_diagonal V v, Finset.sum_apply]
    have ha : 0 < spacing[p] := mul_pos (a0_pos S) (aB_pos S p)
    have hEach (i : Fin 4) : weight[ρ,p,base] * ‖vectorSignedDiff false (aC S) V i v i x‖ ≤
        spacing[p] ^ (-2 : ℝ) * M := by
      rw [Real.rpow_neg ha.le, Real.rpow_ofNat]
      apply (le_inv_mul_iff₀ (pow_pos ha 2)).2
      calc
        _ = weight[ρ,p,base] * spacing[p]^2 * ‖vectorSignedDiff false (aC S) V i v i x‖ := by ring
        _ ≤ M := hNorm.2 p false i i x hx
    calc
      _ ≤ weight[ρ,p,base] * ∑ i : Fin 4, ‖vectorSignedDiff false (aC S) V i v i x‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le
      _ = ∑ i : Fin 4, weight[ρ,p,base] * ‖vectorSignedDiff false (aC S) V i v i x‖ := by rw [Finset.mul_sum]
      _ ≤ ∑ _ : Fin 4, spacing[p] ^ (-2 : ℝ) * M := Finset.sum_le_sum fun i _ => hEach i
      _ = _ := by simp; ring
  have hDirect : W * scalarCutoffNorm V y β (determiningCutoff y) g ≤
      spacing[y] ^ (-2 : ℝ) * (4 * H) := by
    rw [show g = ∑ i : Fin 4, vectorSignedDiff false (aC S) V i v i from
      fluctuation_divergence_as_backward_diagonal V v]
    calc
      _ ≤ W * ∑ i : Fin 4, scalarCutoffNorm V y β (determiningCutoff y)
          (vectorSignedDiff false (aC S) V i v i) :=
        mul_le_mul_of_nonneg_left (retainedFluctuation_scalarCutoffNorm_sum_le V y β _ _ _) hW.le
      _ = ∑ i : Fin 4, W * scalarCutoffNorm V y β (determiningCutoff y)
          (vectorSignedDiff false (aC S) V i v i) := by rw [Finset.mul_sum]
      _ ≤ ∑ _ : Fin 4, spacing[y] ^ (-2 : ℝ) * H := Finset.sum_le_sum fun i _ => hCut y i
      _ = _ := by simp; ring
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hSum y)
  have hBM : 0 ≤ B * (4 * M) := by dsimp only [B]; positivity
  have hPoint (p : Bp S) (x : Fine) (hx : x ∈ block[p]) :
      weight[ρ,p,base] * ‖P g x‖ ≤ spacing[p] ^ (-2 : ℤ) * (B * (4 * M)) ∧
      ∀ κ, weight[ρ,p,base] * ‖physicalScalarDifference S V true κ (P g) x‖ ≤
        spacing[p] ^ (-3 : ℤ) * (B * (4 * M)) := by
    obtain ⟨hp, hd⟩ := retained_scalar_projection_weighted_pointwise hG hPhys
      hρ hρr hScale (by norm_num : |(-2 : ℝ)| ≤ 4) hB₀ p base x hx (hSum p) g
      (by positivity : 0 ≤ 4 * M) hgLie hValueG
    refine ⟨?_, fun κ => ?_⟩
    · rw [show spacing[p] ^ (-2 : ℝ) = spacing[p] ^ (-2 : ℤ) by rw [← Real.rpow_intCast]; norm_num] at hp
      exact hp.trans_eq (by dsimp only [B]; ring)
    · have h := hd κ
      rw [show (-2 : ℝ) - 1 = (-3 : ℤ) by norm_num, Real.rpow_intCast] at h
      exact h.trans_eq (by dsimp only [B]; ring)
  have hProj : W * scalarCutoffNorm V y β (determiningCutoff y) (P g) ≤
      spacing[y] ^ (-2 : ℝ) * (E * Bcut * (B * (4 * M))) := by
    have h := scalar_cutoff_holder_of_weighted_orders V y base (P g) (determiningCutoff y) hβ hβ₁ hρ
      (Z₀ := 1) (Zβ := Zβ) zero_le_one (by dsimp only [Zβ]; positivity) hC hBM hBM
      (determiningCutoff_holder hRM y hβ hβ₁) hRM hTrans
      (fun p x hx => (hPoint p x hx).1) (fun p κ x hx => (hPoint p x hx).2 κ)
    change scalarCutoffNorm V y β (determiningCutoff y) (P g) ≤
      (E * spacing[y] ^ (-2 : ℤ) / W) *
      ((1 + C * Zβ) * (S.L : ℝ)^2 * (B * (4 * M)) + 1 * C^2 * (S.L : ℝ)^3 * (B * (4 * M))) at h
    refine (mul_le_mul_of_nonneg_left h hW.le).trans_eq ?_
    rw [show spacing[y] ^ (-2 : ℝ) = spacing[y] ^ (-2 : ℤ) by rw [← Real.rpow_intCast]; norm_num]
    dsimp only [Bcut]
    field_simp [hW.ne']
    <;> ring
  rw [hSplit, sub_eq_add_neg]
  let ζ := determiningCutoff y
  have hAdd : scalarCutoffNorm V y β ζ (g + -P g) ≤
      scalarCutoffNorm V y β ζ g + scalarCutoffNorm V y β ζ (-P g) := by
    let terms (i : Fin 2) := if i = 0 then g else -P g
    simpa [terms, Fin.sum_univ_two] using retainedFluctuation_scalarCutoffNorm_sum_le V y β ζ Finset.univ terms
  have hNeg : scalarCutoffNorm V y β ζ (-P g) ≤ scalarCutoffNorm V y β ζ (P g) := by
    let f := hmulL ζ (P g)
    unfold scalarCutoffNorm
    rw [map_neg]
    change holderNorm S.L (S.toDomSeq.sc y.1) V β (fun (_ : Unit) x => -f x) + ‖-f‖ ≤
      holderNorm S.L (S.toDomSeq.sc y.1) V β (fun (_ : Unit) x => f x) + ‖f‖
    have h := holderNorm_const_smul_le V (S.toDomSeq.sc y.1) β (-1 : ℂ) f
    have h' : holderNorm S.L (S.toDomSeq.sc y.1) V β (fun (_ : Unit) x => -f x) ≤
        holderNorm S.L (S.toDomSeq.sc y.1) V β (fun (_ : Unit) x => f x) := by
      simpa only [neg_one_smul, norm_neg, norm_one, one_mul] using h
    rw [norm_neg]
    exact add_le_add h' le_rfl
  have hTriangle := hAdd.trans (add_le_add le_rfl hNeg)
  exact (mul_le_mul_of_nonneg_left hTriangle hW.le).trans (by rw [mul_add]; linarith [hDirect, hProj])

end

end CoreLean.WalkLocal
