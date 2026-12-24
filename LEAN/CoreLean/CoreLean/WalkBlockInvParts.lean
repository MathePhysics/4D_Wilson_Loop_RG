/-
The block inverse at the walk configuration from the bounds of its parts (BALABAN_CORE.tex, the proof of the
statements of `thm:walks` on the block inverse: the three products of `eq:first-remainder-block` by `lem:composition`,
"its conditions hold by the choices of `M^⋆` and `ϱ_0^⋆`", the count of the cubes, and the series): with one rate
`δ ≤ ρ_X, κ, ρ, θ`, the far part (`RC_far`), the middle part (`RC_mid`), and the commutator (`RC_comm`) are block
bounds at the rate `δ/4` (`RC_term_E`), `R_CE` has the block bound `(48(B₁ + B₂ + B₃)√N, 0, δ/4)` (`RC_E_total`), and
`block_inverse_walk` gives the inverse on the corner with the decay `δ/8`, when `48(B₁ + B₂ + B₃)√N c ≤ ½`; here
`B₁ = cL⁴b_X√NK_c e^{-(δ/8)M/L³}`, `B₂ = cL⁴·√N·2·a₀⁴√N·2K₂·√NK_c` with the constant `K₂` of `domain_diff_iii_sq`,
`B₃ = c_□L⁴b_{X_□}C_hL/M·(2/δ)·√NK_c`, and `c`, `c_□` bound the sums of `e^{-(δ/8)d}` over `𝐁` and over the local
points.

* `sum_exp_rate_le`, `block_inverse_parts`.
-/
module

public import CoreLean.WalkBlockInv

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  CompressedInverse BlockCalc WalkIdentities WalksG

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- A sum of `e^{-rd}` is at most the sum at a smaller rate. -/
lemma sum_exp_rate_le {β : Type*} [Fintype β] (d : β → ℝ) (hd : ∀ z, 0 ≤ d z) {r r₀ : ℝ} (h : r₀ ≤ r) :
    ∑ z, Real.exp (-(r * d z)) ≤ ∑ z, Real.exp (-(r₀ * d z)) :=
  Finset.sum_le_sum fun z _ => Real.exp_le_exp.2 (by nlinarith [hd z])

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
  (heM : e + 1 ≤ S.mM)

open scoped Classical in
/-- **The block inverse at the walk configuration from the bounds of its parts.** -/
theorem block_inverse_parts [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM)
    (hKl : ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (WalkBridge.toDomains S hM hR).InD q),
      IsUnit (ckern (piB (cubeT hM hR hq hme heM) hG (cubeD (S := S) hM hR hq hme heM))
        (Mop (Gp (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
          (cubeD (S := S) hM hR hq hme heM))
          (Qpseq (cubeT hM hR hq hme heM) (fun _ => True) (fun W => LogM (W : Mat)) U)
          (QpseqStar (cubeT hM hR hq hme heM) (fun _ => True) (fun W => LogM (W : Mat)) U))))
    {δ Kc θ bX ρX K2 κ bXq ρ C cS cT : ℝ} (hδ : 0 < δ) (hθ : δ ≤ θ) (hρX : δ ≤ ρX) (hκ : δ ≤ κ) (hρ : δ ≤ ρ)
    (hKc : 0 ≤ Kc) (hbX : 0 ≤ bX) (hK2 : 0 ≤ K2) (hbXq : 0 ≤ bXq) (hC0 : 0 ≤ C)
    (hC : ∀ x y, |prof x - prof y| ≤ C * |x - y|)
    (hloc : ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (WalkBridge.toDomains S hM hR).InD q)
      (b b' : SequenceIndex.BPt (cubeT hM hR hq hme heM)) (Z : Mat),
      hs (blockInvD (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
          (cubeD (S := S) hM hR hq hme heM) (Pi.single b' Z) b) ≤
        Kc * (((S.L : ℝ) ^ (4 * ((cubeT hM hR hq hme heM).toDomSeq).sc (ptOfBP (cubeT hM hR hq hme heM) b))))⁻¹ *
          (Real.exp (-(θ * (cubeT hM hR hq hme heM).dF (ptOfBP (cubeT hM hR hq hme heM) b)
            (ptOfBP (cubeT hM hR hq hme heM) b'))) * hs Z))
    (hX : BB (aB S) (dB S) (XgD S hG U) (nrmD S) (nrmD S) Finset.univ Finset.univ bX (2 + 2) ρX)
    (hπG : ∀ v, piF0 hG Set.univ (Ring.inverse (DeltaC S U) v) = Ring.inverse (DeltaC S U) (piF0 hG Set.univ v))
    (hGpS : ∀ v, Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ v =
      ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 • piF0 hG Set.univ (Ring.inverse (DeltaC S U) v))
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hπGT : ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (WalkBridge.toDomains S hM hR).InD q) v,
      piF0 hG Set.univ (Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U)
        (cubeD (S := S) hM hR hq hme heM) v) =
      Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM)
        (piF0 hG Set.univ v))
    (hGpT : ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (WalkBridge.toDomains S hM hR).InD q) v,
      Gp (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
        (cubeD (S := S) hM hR hq hme heM) v =
      ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 • piF0 hG Set.univ (Gp' (cubeT hM hR hq hme heM).toDomSeq U
        (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) v))
    (hsq : ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (WalkBridge.toDomains S hM hR).InD q)
      (g : Site (SequenceAverages.N0 S) → Mat) (y' : Bp S), hW S hM hR q y'.1 ≠ 0 → ∀ {gs : ℝ}, 0 ≤ gs →
      (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y'.1) y'.1 → g x = 0) → (∀ x, ‖g x‖ ≤ gs) →
      ∀ (y : Bp S) {x : Site (SequenceAverages.N0 S)}, x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y.1) y.1 →
        ‖DqL hM hR hq hme heM U g x‖ ≤ K2 * (S.L : ℝ) ^ (4 * (S.toDomSeq).sc y.1) * Real.exp (-(κ * dB S y y')) * gs)
    (hXq : ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (WalkBridge.toDomains S hM hR).InD q),
      BB (aB (cubeT hM hR hq hme heM)) (dB (cubeT hM hR hq hme heM)) (XqD hM hR hq hme heM hG U)
        (nrmD (cubeT hM hR hq hme heM)) (nrmD (cubeT hM hR hq hme heM)) Finset.univ Finset.univ bXq (2 + 2) ρ)
    (hεS : 4 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ δ / 8)
    (hεT : ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (WalkBridge.toDomains S hM hR).InD q),
      4 * (Real.log (cubeT hM hR hq hme heM).L / (((cubeT hM hR hq hme heM).R *
        (cubeT hM hR hq hme heM).L ^ (cubeT hM hR hq hme heM).mM : ℕ) : ℝ)) ≤ δ / 8)
    (hsumS : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(δ / 8 * dB S y z)) ≤ cS)
    (hsumT : ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (WalkBridge.toDomains S hM hR).InD q)
      (y : Bp (cubeT hM hR hq hme heM)), ∑ z : Bp (cubeT hM hR hq hme heM),
        Real.exp (-(δ / 8 * dB (cubeT hM hR hq hme heM) y z)) ≤ cT)
    (hcT : 0 ≤ cT)
    (hsmall : 48 * ((cS * (S.L : ℝ) ^ 4 * (bX * (Real.sqrt N * Kc)) *
        Real.exp (-(δ / 8 * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3))) +
      cS * (S.L : ℝ) ^ 4 *
        ((Real.sqrt N * 2 * ((SequenceAverages.a0 S) ^ 2 * (SequenceAverages.a0 S) ^ 2 * Real.sqrt N) * (K2 * 2)) *
          (Real.sqrt N * Kc)) +
      cT * (S.L : ℝ) ^ 4 *
        ((bXq * ((776 * max C 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM) * (2 / δ)) * (Real.sqrt N * Kc))) *
      Real.sqrt N) * cS ≤ 1 / 2) :
    IsUnit (Acorner hG U) ∧
      (∀ μ, XgD S hG U (EB hG (Ring.inverse (Acorner hG U) (EB hG μ))) = EB hG μ) ∧
      ∀ μ y, nrmD S (EB hG (Ring.inverse (Acorner hG U) (EB hG μ))) y ≤
        2 * ((48 : ℕ) * (Real.sqrt N * Kc) * Real.sqrt N * aB S y ^ (-4 : ℤ)) *
          (Real.sqrt N * ∑ y', Real.exp (-(δ / 8 * dB S y y')) * nrmD S μ y') := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL0 : (0 : ℝ) < S.L := by linarith
  have hsN := Real.sqrt_nonneg (N : ℝ)
  have ha0 := SequenceAverages.a0_pos S
  have hθ0 : 0 ≤ θ := by linarith
  have hnD : ∀ (v : Site (SequenceAverages.N0 S) → Mat) y, 0 ≤ nrmD S v y := fun v y => nrmD_nonneg _ v y
  have hap : ∀ y, 0 < aB S y ^ ((2 : ℤ) + 2 + -4) := fun y => zpow_pos (aB_pos S y) _
  have h4 : ((-4 : ℤ).natAbs : ℕ) = 4 := rfl
  have h4' : ((4 : ℤ).natAbs : ℕ) = 4 := rfl
  have hcS : 0 ≤ cS := by
    obtain ⟨y0, hy0⟩ := (⟨⟨_, bc_mem_detB S 0⟩⟩ : Nonempty (Bp S))
    exact (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsumS ⟨y0, hy0⟩)
  have hKh : 0 ≤ (776 * max C 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM := by
    have : (0 : ℝ) ≤ max C 3 := le_max_of_le_right (by norm_num)
    positivity
  have hεS0 : 0 ≤ Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) := div_nonneg (Real.log_nonneg hL1) (by positivity)
  set B1 := cS * (S.L : ℝ) ^ 4 * (bX * (Real.sqrt N * Kc)) * Real.exp (-(δ / 8 * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3)))
    with hB1
  set B2 := cS * (S.L : ℝ) ^ 4 *
    ((Real.sqrt N * 2 * ((SequenceAverages.a0 S) ^ 2 * (SequenceAverages.a0 S) ^ 2 * Real.sqrt N) * (K2 * 2)) *
      (Real.sqrt N * Kc)) with hB2
  set B3 := cT * (S.L : ℝ) ^ 4 *
    ((bXq * ((776 * max C 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM) * (2 / δ)) * (Real.sqrt N * Kc)) with hB3
  have hB10 : 0 ≤ B1 := by rw [hB1]; positivity
  have hB20 : 0 ≤ B2 := by rw [hB2]; positivity
  have hB30 : 0 ≤ B3 := by rw [hB3]; have := hδ.le; positivity
  -- the three parts of every term at the rate `δ/4`
  have hterm : ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (WalkBridge.toDomains S hM hR).InD q),
      BB (aB S) (dB S)
        (fun f => (RCterm' (XgD S hG U) (YqD hM hR hq hme heM hG U) (XqD hM hR hq hme heM hG U) (chiq hM hR q)
          (CoreLean.WalkLocal.hq hM hR q) (CqD hM hR hq hme heM hG U) :
            Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) (EB hG f))
        (nrmD S) (nrmD S) Finset.univ (ptsB hM hR q) ((B1 + B2 + B3) * Real.sqrt N) (2 + 2 + -4) (δ / 4) := by
    intro q hq
    have hmX : δ ≤ min ρX θ := le_min hρX hθ
    have hmK : δ ≤ min κ θ := le_min hκ hθ
    have hmR : δ / 2 ≤ min (ρ / 2) θ := le_min (by linarith) (by linarith)
    -- the far part
    have hfar := RC_far hM hR hq hme heM hG U hbX (by linarith) hKc hθ0 hX (hloc q hq)
      (by rw [h4', Nat.cast_ofNat]; linarith)
      (fun y => (sum_exp_rate_le _ (fun z => dB_nonneg S y z) (by linarith)).trans (hsumS y))
    have hfar' := BB_mono hnD (aB_pos S) (b' := B1) (by
      rw [hB1, h4]
      have hM3' : (0 : ℝ) ≤ (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 := by positivity
      have hb : 0 ≤ cS * (S.L : ℝ) ^ 4 * (bX * (Real.sqrt N * Kc)) := by positivity
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hb
      nlinarith) hfar
    -- the middle part
    have hmid := RC_mid hM hR hq hme heM hG U hπG (hπGT q hq) hGpS (hGpT q hq) hWS hK2 (by linarith) hKc hθ0
      (hsq q hq) (hloc q hq) (by rw [h4, Nat.cast_ofNat]; linarith)
      (fun y => (sum_exp_rate_le _ (fun z => dB_nonneg S y z) (by linarith)).trans (hsumS y))
    have hmid' := BB_mono hnD (aB_pos S) (b' := B2) (le_of_eq (by rw [hB2, h4])) hmid
    -- the commutator
    have hcomm := RC_comm hM hR hq hme heM hG U hbXq (by linarith) hC0 hC hKc hθ0 (hXq q hq) (hloc q hq)
      (by rw [h4, Nat.cast_ofNat]; have := hεT q hq; linarith)
      (fun y => (sum_exp_rate_le _ (fun z => dB_nonneg _ y z) (by linarith)).trans (hsumT q hq y))
    have hcomm' := BB_mono hnD (aB_pos S) (b' := B3) (by
      rw [hB3, h4]
      have h2 : 2 / ρ ≤ 2 / δ := div_le_div_of_nonneg_left (by norm_num) hδ hρ
      have : (0 : ℝ) ≤ bXq * ((776 * max C 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM) := by positivity
      show cT * ((S.L : ℝ) ^ 4) * ((bXq * ((776 * max C 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM) * (2 / ρ)) *
        (Real.sqrt N * Kc)) ≤ _
      gcongr) hcomm
    exact RC_term_E hM hR hq hme heM hG U hB10 hB20 hB30
      (by linarith : δ / 4 ≤ (1 - 1 / 2) * min ρX θ) (by linarith : δ / 4 ≤ (1 - 1 / 2) * min κ θ)
      (by linarith : δ / 4 ≤ (1 - 1 / 2) * min (ρ / 2) θ) hfar' hmid' hcomm'
  -- `R_CE`, and the inverse
  have hRE := RC_E_total hM hR hme heM hG U hM3 (by positivity) hterm
  have hmin : min θ (δ / 4) / 2 = δ / 8 := by rw [min_eq_right (by linarith)]; ring
  have hfin := block_inverse_walk hM hR hme heM hG U hM3 hKl hKc (by linarith) (by positivity) (by positivity)
    hloc hRE (fun y => by rw [hmin]; exact hsumS y) hsmall
  rw [hmin] at hfin
  exact hfin

end WalkLocal
end CoreLean

end
