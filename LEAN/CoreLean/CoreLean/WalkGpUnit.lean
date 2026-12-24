/-
The invertibility of `Δ'_𝖺(𝐔)` from the walk expansion (BALABAN_CORE.tex, `thm:walks`: "`Δ'` is invertible, with the
inverse `G' = G'_0Σ_nR'ⁿ`"): `inverse_unit` is the part of `inverse_kernel` without the kernel of the first factor
(`series` from `‖R'‖ < 1`, `remainder_norm_le`), and `Gp_unit` is `Gp_ker` with the conclusion `IsUnit Δ'_𝖺(𝐔)`. This
is the hypothesis `hΔ` of `X_kernel` and `pi_facts_univ`.

* `inverse_unit`, `Gp_unit`.
-/
module

public import CoreLean.WalkKerC

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalksG

section Unit

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {D : Type*} [Fintype D] {β : Type*} [Fintype β] [DecidableEq β]
  {nrm : V → β → ℝ} {pts : D → Finset β} {d : β → β → ℝ} {δ : ℝ}

/-- **`Δ` is invertible** when the remainder of the walk expansion has a small kernel. -/
theorem inverse_unit (Δ : V →L[ℂ] V) (h G : D → V →L[ℂ] V) (hloc : ∀ q, h q * Δ * G q * h q = h q * h q)
    (hpart : ∑ q, h q * h q = 1) (hn : ∀ v y, 0 ≤ nrm v y)
    (hle : ∀ v y, nrm v y ≤ ‖v‖) (hsup : ∀ v C, 0 ≤ C → (∀ y, nrm v y ≤ C) → ‖v‖ ≤ C)
    (hsub : ∀ (g : D → V) (y : β), nrm (∑ q, g q) y ≤ ∑ q, nrm (g q) y)
    (_hsub2 : ∀ v w y, nrm (v + w) y ≤ nrm v y + nrm w y) (_hneg : ∀ v y, nrm (-v) y = nrm v y)
    (hd : ∀ y y', 0 ≤ d y y') (_hd_tri : ∀ x y z, d x z ≤ d x y + d y z) (_hδ : 0 < δ)
    {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hE : ∀ q, FBound nrm d δ (Efac Δ h G q) (pts q) fun _ => b)
    (hcount : ∀ y, (Finset.univ.filter fun q => y ∈ pts q).card ≤ 48)
    (hsum : ∀ x, ∑ z, Real.exp (-(δ / 2 * d x z)) ≤ c) (hsmall : 48 * b * c ≤ 1 / 2) : IsUnit Δ := by
  have hsumδ : ∀ y, ∑ y', Real.exp (-(δ * d y y')) ≤ c := fun y =>
    (Finset.sum_le_sum fun y' _ => Real.exp_le_exp.mpr (by nlinarith [hd y y'])).trans (hsum y)
  have hR := remainder_norm_le nrm hn hle hsup hsub pts d δ Δ h G hb hE hcount hsumδ hc
  have hR1 : ‖Rp Δ h G‖ < 1 := lt_of_le_of_lt hR (by linarith)
  exact (series Δ h G hloc hpart hR1).1

end Unit

end WalksG

namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds WalkBridge PartitionUnity WalksG

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
/-- **`Δ'_𝖺(𝐔)` is invertible** under the hypotheses of `Gp_ker` (the walk series converges). -/
theorem Gp_unit [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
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
            48 * (Cw S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) C1 C2 / (S.L : ℝ) ^ S.mM) *
              (S.toContSeq).c1 (7 / 16) (dsf0 S) ≤ 1 / 2 →
            IsUnit (DeltaC S U) := by
  obtain ⟨m0, hm0, a, KoW, CW', ha, hcube⟩ := cube_fine_ops G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, ?_⟩
  intro S hM hR e m' hme heM hSL hM3 he hm hRe U α α₁ hα hα₁ hsum hsa hsmall hRM C1 C2 hC10 hC1 hC20 hC2 hsm
  have data := fun (q : (WalkBridge.toScales S hM hR).Idx) (hq : (WalkBridge.toDomains S hM hR).InD q) =>
    hcube S hM hR hme heM (r := 0) hq (by norm_num) he hSL hm hRe U α α₁ hα hα₁ hsum hsa (hsmall q hq)
  have hδ' : 0 < 7 / 8 * dsf0 S := by have := dsf0_pos S; positivity
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hKH := SFLocal.KH_ge (1 / 2 : ℝ) (by norm_num)
  have hKD := SFLocal.KD_ge (1 / 2 : ℝ) (by norm_num) (by norm_num)
  have hCv : 0 ≤ Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) := by
    have := dsf0_pos S
    unfold Cv SFBounds.C2 CTh CF SFLocal.Ksf Csc Summation.ContSeq.c1
    positivity
  have hCg : 0 ≤ Cg S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) := by
    have := dsf0_pos S
    unfold Cg Cd SFBounds.C2 CTh CF SFLocal.Ksf SFLocal.Ksfb Csc Summation.ContSeq.c1
    positivity
  have hC3 : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
  have hb : 0 ≤ Cw S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) C1 C2 / (S.L : ℝ) ^ S.mM := by
    have := dsf0_pos S
    unfold Cw
    positivity
  have hc : 0 ≤ (S.toContSeq).c1 (7 / 16) (dsf0 S) := by
    have := dsf0_pos S
    unfold Summation.ContSeq.c1
    positivity
  exact inverse_unit (nrm := nrmB S) (pts := ptsB hM hR) (d := fun y z => S.dF y.1 z.1)
    (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U)
    (fun q => hloc_inst hM hR hme heM U q fun hq => (data q hq).choose_spec.choose_spec.2.2.2.1)
    (hpart_inst hM hR) (fun v y => nrmB_nonneg v y) (fun v y => nrmB_le v y)
    (fun v C hC h => norm_le_of_nrmB v C hC h) (fun g y => nrmB_sum_le Finset.univ g y)
    (fun v w y => nrmB_add_le v w y) (fun v y => nrmB_neg v y)
    (fun y z => ENNReal.toReal_nonneg) (fun x y z => S.dF_triangle x.1 y.1 z.1) hδ' hb hc
    (fun q μ y => by
      by_cases hq : (WalkBridge.toDomains S hM hR).InD q
      · obtain ⟨B, u, huG, -, -, -, hGp, H, hDl, hDg⟩ := data q hq
        have hu : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
          fun x => G.unitary _ (huG x)
        exact ⟨fun hy => Efac_vanish hM hR hme heM U q μ hy,
          fun hy => Efac_bound hM hR hme heM hM3 U hq B u hu H hGp hDl hDg hC10 hC1 hC20 hC2 μ hy⟩
      · exact ⟨fun hy => Efac_vanish hM hR hme heM U q μ hy,
          fun hy => absurd (InD_of_ptsQ hM hR ((mem_ptsB hM hR).1 hy)) hq⟩)
    (fun y => card_ptsB_le hM hR hM3 y) (hsum_inst S hRM) hsm


end WalkLocal
end CoreLean

end
