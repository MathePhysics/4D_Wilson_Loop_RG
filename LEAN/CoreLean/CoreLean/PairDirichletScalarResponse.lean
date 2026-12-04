import CoreLean.PairDirichletGauge
import CoreLean.PropagatorsCorScalarProjectionWeighted

/-! The supported scalar response to the value and divergence sources of a pair. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SmallFieldBlocks SFBounds SequenceAverages SequenceOperators Transports
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Form" => Fine → Mat
local notation "a₀" => SequenceAverages.a0 S
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "spacing[" y "]" => (a₀ * aB S y)
local notation "weight[" ρ "," y "," p "]" => Real.exp (ρ * dB S y p)
set_option quotPrecheck false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1
local notation "Gp[" hG "," V "," ΩD "]" =>
  Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 (S.ef ⁻¹' ΩD)
local notation "RD[" hG "," V "," ΩD "]" =>
  RsD S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 (S.ef ⁻¹' ΩD)
local notation "PD[" hG "," V "," ΩD "]" =>
  PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 (S.ef ⁻¹' ΩD)

private def scalarHolderSize (V : Config N (SequenceAverages.N0 S)) (y : Bp S) (β : ℝ) (f : Form) : ℝ :=
  holderNorm S.L (S.toDomSeq.sc y.1) V β (fun (_ : Unit) => f) + ‖f‖

/-- Local scalar cutoff norm, consisting of the transported seminorm
and the uniform norm at the same determining block. -/
def scalarCutoffNorm (V : Config N (SequenceAverages.N0 S)) (y : Bp S) (β : ℝ)
    (ζ : Fine → ℝ) (f : Form) : ℝ :=
  scalarHolderSize V y β (hmulL ζ f)

set_option maxHeartbeats 1600000 in
-- Addition of the already-cut fields uses the two established triangle inequalities.
private theorem scalarHolderSize_add_le (V : Config N (SequenceAverages.N0 S)) (y : Bp S)
    (β : ℝ) (u v : Form) :
    scalarHolderSize V y β (u + v) ≤ scalarHolderSize V y β u + scalarHolderSize V y β v := by
  have hv := holderNorm_add_le' (L := S.L) (k := S.toDomSeq.sc y.1) (U := V) (β := β) u v
  unfold scalarHolderSize
  exact (add_le_add hv (norm_add_le u v)).trans_eq (by abel)

private theorem scalarCutoffNorm_add_le (V : Config N (SequenceAverages.N0 S)) (y : Bp S) (β : ℝ)
    (ζ : Fine → ℝ) (f g : Form) :
    scalarCutoffNorm V y β ζ (f + g) ≤ scalarCutoffNorm V y β ζ f + scalarCutoffNorm V y β ζ g := by
  unfold scalarCutoffNorm
  rw [map_add]
  exact scalarHolderSize_add_le V y β _ _

set_option maxHeartbeats 1600000 in
-- Multiplication by minus one preserves both estimates on the already-cut field.
private theorem scalarHolderSize_neg_le (V : Config N (SequenceAverages.N0 S)) (y : Bp S)
    (β : ℝ) (u : Form) : scalarHolderSize V y β (-u) ≤ scalarHolderSize V y β u := by
  have h := holderNorm_const_smul_le V (S.toDomSeq.sc y.1) β (-1 : ℂ) u
  have h' : holderNorm S.L (S.toDomSeq.sc y.1) V β (fun (_ : Unit) x => -u x) ≤
      holderNorm S.L (S.toDomSeq.sc y.1) V β (fun (_ : Unit) => u) := by
    simpa only [neg_one_smul, norm_neg, norm_one, one_mul] using h
  unfold scalarHolderSize
  rw [norm_neg]
  exact add_le_add h' le_rfl

private theorem scalarCutoffNorm_neg_le (V : Config N (SequenceAverages.N0 S)) (y : Bp S) (β : ℝ)
    (ζ : Fine → ℝ) (f : Form) :
    scalarCutoffNorm V y β ζ (-f) ≤ scalarCutoffNorm V y β ζ f := by
  unfold scalarCutoffNorm
  rw [map_neg]
  exact scalarHolderSize_neg_le V y β _

set_option maxHeartbeats 3200000 in
-- Both source responses feed the same supported order-zero projection.
/-- The retained Hölder estimate for the actual Dirichlet scalar
response to a source of order minus four plus the divergence of a
source of order minus three. -/
theorem retained_dirichlet_scalar_response_weighted_holder {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r ρ β β₀ ε B₀ Bβ B'₀ B'β c C Z₀ Zβ M₀ M₁ : ℝ}
    (hProp : PhysicalPropagatorBounds hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hρr : ρ ≤ (r / 2) / 8)
    (hScale : 4 * Real.log S.L ≤ ((r / 2) / 8) * RM)
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r / 2 - 2 * ((r / 2) / 8)) * dB S y p))) ≤ c)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (hTrans : ∀ p : Bp S, VectorBlockTransports S V p C)
    (hC : 1 ≤ C) (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ)
    (hβ : 0 ≤ β) (hβ₀ : β ≤ β₀) (hβ₁ : β ≤ 1) (y base : Bp S) (ζ : Fine → ℝ)
    (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ) (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ)
    (f : Form) (g : Fin 4 → Form) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hf : ∀ x, f x ∈ G.lieC) (hg : ∀ i x, g i x ∈ G.lieC)
    (hfW : ∀ (p : Bp S) x, x ∈ block[p] → weight[ρ,p,base] * ‖f x‖ ≤ spacing[p] ^ (-4 : ℤ) * M₀)
    (hgW : ∀ (p : Bp S) i x, x ∈ block[p] →
      weight[ρ,p,base] * ‖g i x‖ ≤ spacing[p] ^ (-3 : ℤ) * M₁) :
    let B := (S.L : ℝ) ^ (4 : ℝ) * B₀ * c
    let Bcut := (Z₀ + C * Zβ) * (S.L : ℝ)^2 + Z₀ * C^2 * (S.L : ℝ)^3
    let H := (S.L : ℝ) ^ (4 : ℝ) * (Bβ * (Z₀ + Zβ)) * c
    scalarCutoffNorm V y β ζ (RD[hG,V,ΩD] (Gp[hG,V,ΩD] (f + Ds1L (a₀ : ℂ) V g))) ≤
      (spacing[y] ^ (-2 : ℤ) / weight[ρ,y,base]) *
        (Real.exp (ρ * (8 * S.L + 2)) * Bcut * (B * M₀ + B^2 * (M₀ + M₁)) + H * M₁) := by
  intro B Bcut H
  let F := Gp[hG,V,ΩD] f
  let J := Gp[hG,V,ΩD] (Ds1L (a₀ : ℂ) V g)
  let Ψ := F + J
  let P := PD[hG,V,ΩD]
  let W := spacing[y] ^ (-2 : ℤ) / weight[ρ,y,base]
  let EW := Real.exp (ρ * (8 * S.L + 2))
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hSum y)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hρr' : ρ ≤ r / 8 := hρr.trans (by linarith)
  have hScale' : 4 * Real.log S.L ≤ (r / 8) * RM := hScale.trans
    (mul_le_mul_of_nonneg_right (by linarith) S.RMS_pos.le)
  have hSum' (p : Bp S) : (∑ q : Bp S, Real.exp (-((r - 2 * (r / 8)) * dB S p q))) ≤ c := by
    refine (Finset.sum_le_sum fun q _ => ?_).trans (hSum p)
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) (dB_nonneg S p q)))
  have hTwo (x : ℝ) : x ^ (-2 : ℝ) = x ^ (-2 : ℤ) := by
    rw [← Real.rpow_intCast]
    norm_num
  have hThree (x : ℝ) : x ^ (-3 : ℝ) = x ^ (-3 : ℤ) := by
    rw [← Real.rpow_intCast]
    norm_num
  have hFour (x : ℝ) : x ^ (-4 : ℝ) = x ^ (-4 : ℤ) := by
    rw [← Real.rpow_intCast]
    norm_num
  have hPlainWeight (p : Bp S) (x : Fine) (hx : x ∈ block[p]) :
      weight[ρ,p,base] * ‖f x‖ ≤ spacing[p] ^ (-4 : ℝ) * M₀ := by
    rw [hFour]
    exact hfW p x hx
  have hDivWeight (p : Bp S) (i : Fin 4) (x : Fine) (hx : x ∈ block[p]) :
      weight[ρ,p,base] * ‖g i x‖ ≤ spacing[p] ^ (-3 : ℝ) * M₁ := by
    rw [hThree]
    exact hgW p i x hx
  have hPlainPoint (p : Bp S) (x : Fine) (hx : x ∈ block[p]) :
      weight[ρ,p,base] * ‖F x‖ ≤ spacing[p] ^ (-2 : ℤ) * (B * M₀) ∧
      ∀ κ, weight[ρ,p,base] * ‖physicalScalarDifference S V true κ F x‖ ≤
        spacing[p] ^ (-3 : ℤ) * (B * M₀) := by
    obtain ⟨hv, hd⟩ := retained_scalar_plain_weighted_pointwise hG hProp.scalar
      hρ hρr' hScale' (by norm_num : |(-4 : ℝ)| ≤ 4) hB₀ p base x hx (hSum' p) f hM₀ hf hPlainWeight
    rw [show (-4 : ℝ) + 2 = -2 by norm_num, hTwo] at hv
    refine ⟨hv.trans_eq (by dsimp only [B]; ring), fun κ => ?_⟩
    have h := hd true κ
    rw [show (-4 : ℝ) + 1 = -3 by norm_num, hThree] at h
    exact h.trans_eq (by dsimp only [B]; ring)
  have hDivPoint (p : Bp S) (x : Fine) (hx : x ∈ block[p]) :
      weight[ρ,p,base] * ‖J x‖ ≤ spacing[p] ^ (-2 : ℤ) * (B * M₁) := by
    have h := retained_scalar_divergence_weighted_pointwise hG hProp.scalar
      hρ hρr' hScale' (by norm_num : |(-3 : ℝ)| ≤ 4) hB₀ p base x hx (hSum' p) g hM₁ hg hDivWeight
    rw [show (-3 : ℝ) + 1 = -2 by norm_num, hTwo] at h
    exact h.trans_eq (by dsimp only [B]; ring)
  have hDirect : scalarCutoffNorm V y β ζ F ≤ W * (EW * Bcut * (B * M₀)) := by
    have h := scalar_cutoff_holder_of_weighted_orders V y base F ζ hβ hβ₁ hρ hZ₀ hZβ hC
      (mul_nonneg hB hM₀) (mul_nonneg hB hM₀) hζ hRM hTrans
      (fun p x hx => (hPlainPoint p x hx).1) (fun p κ x hx => (hPlainPoint p x hx).2 κ)
    exact h.trans_eq (by dsimp only [W, EW, Bcut]; ring)
  have hDivergence : scalarCutoffNorm V y β ζ J ≤ W * (H * M₁) := by
    have h := (retained_scalar_divergence_weighted_holder hG hProp.scalar hr hρ hρr' hScale'
      (by norm_num : |(-3 : ℝ)| ≤ 4) hBβ hβ hβ₀ y base ζ hZ₀ hZβ hζ (hSum' y) g hM₁ hg hDivWeight).1
    rw [show (-3 : ℝ) + 1 = -2 by norm_num, hTwo] at h
    exact h.trans_eq (by dsimp only [W, H]; ring)
  let d : PairConcrete.Data S N := ⟨fun _ => True, fun T => LogM (T : Mat), V, 0, 1, S.ef ⁻¹' ΩD⟩
  have hΨ : Gp[hG,V,ΩD] (f + Ds1L (a₀ : ℂ) V g) = Ψ :=
    (Gp[hG,V,ΩD]).map_add _ _
  have hRange : piF0 hG d.ΩD Ψ = Ψ := by
    rw [← hΨ]
    exact (Gp_supp S hG d.U d.aa d.ΩD d.inN d.log (f + Ds1L (a₀ : ℂ) V g)).1
  have hLieΨ (x : Fine) : Ψ x ∈ G.lieC := by
    rw [← hRange]
    by_cases hxD : x ∈ d.ΩD
    · simpa [piF0, hxD] using proj_mem hG (Ψ x)
    · rw [show piF0 hG d.ΩD Ψ x = 0 by simp [piF0, hxD]]
      exact (GaugeGroup.lieCSubmodule hG).zero_mem
  have hΨWeight (p : Bp S) (x : Fine) (hx : x ∈ block[p]) :
      weight[ρ,p,base] * ‖Ψ x‖ ≤ spacing[p] ^ (-2 : ℝ) * (B * (M₀ + M₁)) := by
    rw [hTwo]
    change weight[ρ,p,base] * ‖F x + J x‖ ≤ _
    calc
      _ ≤ weight[ρ,p,base] * (‖F x‖ + ‖J x‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le
      _ = weight[ρ,p,base] * ‖F x‖ + weight[ρ,p,base] * ‖J x‖ := by ring
      _ ≤ _ := (add_le_add (hPlainPoint p x hx).1 (hDivPoint p x hx)).trans_eq (by ring)
  have hBΨ : 0 ≤ B * (M₀ + M₁) := mul_nonneg hB (add_nonneg hM₀ hM₁)
  have hProjectedPoint (p : Bp S) (x : Fine) (hx : x ∈ block[p]) :
      weight[ρ,p,base] * ‖P Ψ x‖ ≤ spacing[p] ^ (-2 : ℤ) * (B^2 * (M₀ + M₁)) ∧
      ∀ κ, weight[ρ,p,base] * ‖physicalScalarDifference S V true κ (P Ψ) x‖ ≤
        spacing[p] ^ (-3 : ℤ) * (B^2 * (M₀ + M₁)) := by
    obtain ⟨hv, hd⟩ := retained_scalar_projection_weighted_pointwise hG hProp.projection
      hρ hρr hScale (by norm_num : |(-2 : ℝ)| ≤ 4) hB₀ p base x hx (hSum p) Ψ hBΨ hLieΨ hΨWeight
    rw [hTwo] at hv
    refine ⟨hv.trans_eq (by dsimp only [B]; ring), fun κ => ?_⟩
    have h := hd κ
    rw [show (-2 : ℝ) - 1 = -3 by norm_num, hThree] at h
    exact h.trans_eq (by dsimp only [B]; ring)
  have hProjected : scalarCutoffNorm V y β ζ (P Ψ) ≤ W * (EW * Bcut * (B^2 * (M₀ + M₁))) := by
    have h := scalar_cutoff_holder_of_weighted_orders V y base (P Ψ) ζ hβ hβ₁ hρ hZ₀ hZβ hC
      (by positivity : 0 ≤ B^2 * (M₀ + M₁)) (by positivity) hζ hRM hTrans
      (fun p x hx => (hProjectedPoint p x hx).1) (fun p κ x hx => (hProjectedPoint p x hx).2 κ)
    exact h.trans_eq (by dsimp only [W, EW, Bcut]; ring)
  have hSplit : RD[hG,V,ΩD] Ψ = Ψ - P Ψ := by
    have h := PairConcrete.dirichlet_scalar_response_split S hG d (f + Ds1L (a₀ : ℂ) V g)
    change RD[hG,V,ΩD] (Gp[hG,V,ΩD] (f + Ds1L (a₀ : ℂ) V g)) =
      Gp[hG,V,ΩD] (f + Ds1L (a₀ : ℂ) V g) - P (Gp[hG,V,ΩD] (f + Ds1L (a₀ : ℂ) V g)) at h
    simpa only [hΨ] using h
  rw [hΨ, hSplit, sub_eq_add_neg]
  calc
    _ ≤ scalarCutoffNorm V y β ζ F + scalarCutoffNorm V y β ζ J + scalarCutoffNorm V y β ζ (P Ψ) :=
      (scalarCutoffNorm_add_le V y β ζ Ψ (-P Ψ)).trans
        (add_le_add (scalarCutoffNorm_add_le V y β ζ F J) (scalarCutoffNorm_neg_le V y β ζ (P Ψ)))
    _ ≤ W * (EW * Bcut * (B * M₀)) + W * (H * M₁) + W * (EW * Bcut * (B^2 * (M₀ + M₁))) :=
      add_le_add (add_le_add hDirect hDivergence) hProjected
    _ = _ := by change _ = W * (EW * Bcut * (B * M₀ + B^2 * (M₀ + M₁)) + H * M₁); ring

end

end CoreLean.WalkLocal
