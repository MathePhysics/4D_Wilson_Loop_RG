/-
`thm:walks`(iv) for `𝒟𝒟'G'_ω`, two differences of either kind on the result, in the block `L²` norms
(BALABAN_CORE.tex): the first factor `𝒟𝒟'F` has its values on the blocks of `ptsB2` (`DDF_zero`, `units_iv_DDF`, the
rate `(7/8)δ`), the factors `E` as in `walks_Gp_L2` (at the rate `(7/8)δ`), and `walk_bound_out` applies.

* `InD_of_ptsQ2`;
* `walks_Gp_L2_DDr`: `[𝒟𝒟'G'_ωμ]_y ≤ K_{DDF}(C_*e^{4δ}K_Ec₁)^{|ω|}Σ_{y'}e^{-(7/16)δd(ω, y, y')}[μ]_{y'}`.
-/
module

public import CoreLean.WalkUnitsL2SDD
public import CoreLean.WalksGL

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity WalksG

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

lemma InD_of_ptsQ2 {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
    {y : Site (SequenceAverages.N0 S)} (hy : y ∈ ptsQ2 hM hR (q := q)) : (WalkBridge.toDomains S hM hR).InD q := by
  classical
  obtain ⟨-, -, -, x', -, hne⟩ := Finset.mem_filter.1 hy
  by_contra hq
  apply hne
  simp only [hW, Domains.hpu, if_neg hq]
/-- **`thm:walks`(iv), `𝒟𝒟'G'_ω` in the block `L²` norms**, two differences of either kinds on the result. -/
theorem walks_Gp_L2_DDr [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧
      ∀ (S : SeqDom) (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
        (heM : e + 1 ≤ S.mM), S.L = L → 3 ≤ S.mM → 2 ≤ e → m0 ≤ m' → 21 * L ≤ S.L ^ (e - m') →
        ∀ (U : Config N (SequenceAverages.N0 S)) (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ 1 / 32 →
          18 * (S.L : ℝ) ^ 2 * (α + α₁) ≤ a →
          (∀ (q : (WalkBridge.toScales S hM hR).Idx), (WalkBridge.toDomains S hM hR).InD q →
            SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 5) U α α₁) →
          (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
          ∀ {C1 C2 : ℝ}, 0 ≤ C1 → (∀ x y, |prof x - prof y| ≤ C1 * |x - y|) → 0 ≤ C2 →
            (∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C2 * (|a| * |b|)) →
            ∀ (b : Bool) (ρ : Fin 4) (b' : Bool) (ν : Fin 4) (q₀ : (WalkBridge.toScales S hM hR).Idx)
              (l : List (WalkBridge.toScales S hM hR).Idx)
              (μ : Site (SequenceAverages.N0 S) → Mat) (y : Bp S) (Dω : Bp S → ℝ),
              (∀ y' ∈ ptsB hM hR (lastCube q₀ l), IsLow (ptsB hM hR) (fun y z => S.dF y.1 z.1) l y y' (Dω y')) →
              nrm2 S (Dd b U ρ (Dd b' U ν (walkTerm (DeltaC S U) (fun q => hC (hW S hM hR q))
                  (GC hM hR hme heM U) q₀ l μ))) y ≤
                KDDF S S N (dsf0 S) C1 C2 *
                  (Csc S N * Real.exp (2 * dsf0 S) * Real.exp (2 * dsf0 S) * KE2 S C1 C2 N *
                    (S.toContSeq).c1 (7 / 16) (dsf0 S)) ^ l.length *
                  ∑ y' ∈ ptsB hM hR (lastCube q₀ l), Real.exp (-(7 / 8 * dsf0 S / 2 * Dω y')) * nrm2 S μ y' := by
  obtain ⟨m0, hm0, a, KoW, CW', ha, hcube⟩ := cube_fine_ops_U G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, ?_⟩
  intro S hM hR e m' hme heM hSL hM3 he hm hRe U α α₁ hα hα₁ hsum hsa hsmall hRM C1 C2 hC10 hC1 hC20 hC2
    b ρ b' ν q₀ l μ y Dω hD
  have data := fun (q : (WalkBridge.toScales S hM hR).Idx) (hq : (WalkBridge.toDomains S hM hR).InD q) =>
    hcube S hM hR hme heM (r := 0) hq (by norm_num) he hSL hm hRe U α α₁ hα hα₁ hsum hsa (hsmall q hq)
  have hδ0 := dsf0_pos S
  have hCs : (0 : ℝ) ≤ Csc S N := by unfold Csc; positivity
  have hC3 : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
  have hKE : 0 ≤ KE2 S C1 C2 N := by unfold KE2; positivity
  have hK2 : 0 ≤ K2s S N (dsf0 S) := add_nonneg (K2L_nonneg S N hδ0.le) (K2Lb_nonneg S N hδ0.le)
  have hKD : 0 ≤ KDDF S S N (dsf0 S) C1 C2 := by unfold KDDF; positivity
  have hb : 0 ≤ Csc S N * Real.exp (2 * dsf0 S) * Real.exp (2 * dsf0 S) * KE2 S C1 C2 N := by positivity
  have hd0 : ∀ y z : Bp S, 0 ≤ S.dF y.1 z.1 := fun _ _ => ENNReal.toReal_nonneg
  rw [walkTerm_apply]
  refine walk_bound_out (nrm := nrm2 S) (pts := ptsB hM hR) (d := fun y z => S.dF y.1 z.1) (δ := 7 / 8 * dsf0 S)
    (fun v y => nrm2_nonneg S v y) (fun y z => ENNReal.toReal_nonneg) (by positivity)
    (fun q v => Dd b U ρ (Dd b' U ν (Ffac (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q v)))
    (Efac (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U)) (ptsB2 hM hR) (fun _ => hKD) hb
    (fun q μ' y' => ?_) (fun q μ' y' => ?_) (fun x => hsum_inst S hRM x) q₀ l μ y Dω hD
  · -- the first factor
    refine ⟨fun hy => nrm2_eq_zero S _ y' fun x hx => DDF_zero hM hR hme heM U q μ' hy b ρ b' ν hx, fun hy => ?_⟩
    have hyQ : y'.1 ∈ ptsQ2 hM hR (q := q) := (mem_ptsB2 hM hR).1 hy
    have hq := InD_of_ptsQ2 hM hR hyQ
    obtain ⟨B, u, huG, -, -, -, hGp, H, -, -, hbond⟩ := data q hq
    have hu : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
      fun x => G.unitary _ (huG x)
    have h1 := units_iv_DDF hM hR hme heM hq hM3 U B u hu H hGp hbond hC10 hC1 hC20 hC2 b ρ b' ν hyQ μ' (nuB μ')
      (nuB_nonneg μ') (fun z hz => nuB_ge hM hR μ' z hz)
    rw [sum_nuB hM hR μ' (fun z => Real.exp (-(7 / 8 * dsf0 (cubeLoc hM hR hme heM (r := 0) hq).toSeqDom *
      S.dF y'.1 z)))] at h1
    unfold nrm2
    beta_reduce
    rw [Ffac_eq_FU hM hR hme heM U hq μ']
    exact h1
  · -- the walk factors, at the rate `(7/8)δ`
    refine ⟨fun hy => nrm2_eq_zero S _ y' fun x hx => ?_, fun hy => ?_⟩
    · have h0 := Efac_vanish hM hR hme heM U q μ' hy
      have := norm_le_nrmB (Efac (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q μ') y' hx
      rw [h0] at this
      exact norm_le_zero_iff.1 this
    have hyQ : y'.1 ∈ ptsQ hM hR (q := q) := (mem_ptsB hM hR).1 hy
    have hq := InD_of_ptsQ hM hR hyQ
    obtain ⟨B, u, huG, -, -, -, hGp, H, hDl, hDg, -⟩ := data q hq
    have hu : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
      fun x => G.unitary _ (huG x)
    have h1 := units_iv_E hM hR hq hme heM hM3 U B u hu H hGp hDl hDg hC10 hC1 hC20 hC2 hyQ μ' (nuB μ')
      (nuB_nonneg μ') (fun z hz => nuB_ge hM hR μ' z hz)
    rw [sum_nuB hM hR μ' (fun z => Real.exp (-(dsf0 (cubeLoc hM hR hme heM (r := 0) hq).toSeqDom * S.dF y'.1 z)))] at h1
    have e : ∀ x, Efac (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q μ' x =
        commE S.toDomSeq U (Wf S U) (hW S hM hR q) x
          (Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM)
            (hmul (hW S hM hR q) μ')) := fun x =>
      (Efac_apply hM hR hme heM U q μ' x).trans (congrArg (commE S.toDomSeq U (Wf S U) (hW S hM hR q) x)
        (GC_apply hM hR hme heM U hq (hmul (hW S hM hR q) μ')))
    have h2 : nrm2 S (Efac (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q μ') y' ≤
        Csc S N * Real.exp (2 * dsf0 S) * Real.exp (2 * dsf0 S) * KE2 S C1 C2 N *
          ∑ z ∈ ptsB hM hR q, Real.exp (-(dsf0 S * S.dF y'.1 z.1)) * nrm2 S μ' z := by
      unfold nrm2
      simp only [e]
      exact h1
    refine h2.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) hb)
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (nrm2_nonneg S μ' z)
    have := hd0 y' z
    nlinarith

end WalkLocal
end CoreLean

end
