/-
`lem:domain-difference`(i) of BALABAN_CORE.tex for `G'` of the fine model: the kernel of `Δ'_𝖺(𝐔)^{-1}` from the walk
expansion (`inverse_kernel` with the data of `walks_Gp`), `B_{G'} = 96·48√N C_v`, rate `(7/16)δ`.

* `nrmB_add_le`, `nrmB_neg`;
* `Gp_ker`.
-/
module

public import CoreLean.WalkTheorem
public import CoreLean.WalksKer

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds WalkBridge PartitionUnity WalksG

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

lemma nrmB_add_le {S : SeqDom} (v w : Site (SequenceAverages.N0 S) → Mat) (y : Bp S) :
    nrmB S (v + w) y ≤ nrmB S v y + nrmB S w y :=
  nrmB_le_of (add_nonneg (nrmB_nonneg _ _) (nrmB_nonneg _ _)) fun x hx =>
    (norm_add_le _ _).trans (add_le_add (norm_le_nrmB v y hx) (norm_le_nrmB w y hx))

lemma nrmB_neg {S : SeqDom} (v : Site (SequenceAverages.N0 S) → Mat) (y : Bp S) :
    nrmB S (-v) y = nrmB S v y := by
  unfold nrmB
  simp only [Pi.neg_apply, nnnorm_neg]
/-- **`lem:domain-difference`(i) for `G'` of the fine model**: the kernel of `Δ'_𝖺(𝐔)^{-1}`,
`[G'μ]_y ≤ 96·48√N C_v a_{j(y)}² Σ_{y'} e^{-(7/16)δ d(y, y')}[μ]_{y'}`, when `48(C_w/L^{m_M})c₁ ≤ ½`. -/
theorem Gp_ker [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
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
            ∀ (μ : Site (SequenceAverages.N0 S) → Mat) (y : Bp S),
              nrmB S (Ring.inverse (DeltaC S U) μ) y ≤
                96 * (48 * (Real.sqrt N * (Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) *
                  (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1)))) *
                  ∑ y' : Bp S, Real.exp (-(7 / 8 * dsf0 S / 2 * S.dF y.1 y'.1)) * nrmB S μ y' := by
  obtain ⟨m0, hm0, a, KoW, CW', ha, hcube⟩ := cube_fine_ops G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, ?_⟩
  intro S hM hR e m' hme heM hSL hM3 he hm hRe U α α₁ hα hα₁ hsum hsa hsmall hRM C1 C2 hC10 hC1 hC20 hC2 hsm μ y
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
  exact inverse_kernel (nrm := nrmB S) (pts := ptsB hM hR) (d := fun y z => S.dF y.1 z.1)
    (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U)
    (fun q => hloc_inst hM hR hme heM U q fun hq => (data q hq).choose_spec.choose_spec.2.2.2.1)
    (hpart_inst hM hR) (fun v y => nrmB_nonneg v y) (fun v y => nrmB_le v y)
    (fun v C hC h => norm_le_of_nrmB v C hC h) (fun g y => nrmB_sum_le Finset.univ g y)
    (fun v w y => nrmB_add_le v w y) (fun v y => nrmB_neg v y)
    (fun y z => ENNReal.toReal_nonneg) (fun x y z => S.dF_triangle x.1 y.1 z.1) hδ'
    (bF := fun y => Real.sqrt N * (Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) *
      (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1)))
    (fun y => mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hCv (by positivity))) hb hc
    (fun q μ y => by
      by_cases hq : (WalkBridge.toDomains S hM hR).InD q
      · obtain ⟨B, u, huG, -, -, -, hGp, H, -, -⟩ := data q hq
        have hu : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
          fun x => G.unitary _ (huG x)
        exact ⟨fun hy => Ffac_vanish hM hR hme heM U q μ hy,
          fun hy => Ffac_bound hM hR hme heM hM3 U hq B u hu H hGp μ hy⟩
      · exact ⟨fun hy => Ffac_vanish hM hR hme heM U q μ hy,
          fun hy => absurd (InD_of_ptsQ hM hR ((mem_ptsB hM hR).1 hy)) hq⟩)
    (fun q μ y => by
      by_cases hq : (WalkBridge.toDomains S hM hR).InD q
      · obtain ⟨B, u, huG, -, -, -, hGp, H, hDl, hDg⟩ := data q hq
        have hu : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
          fun x => G.unitary _ (huG x)
        exact ⟨fun hy => Efac_vanish hM hR hme heM U q μ hy,
          fun hy => Efac_bound hM hR hme heM hM3 U hq B u hu H hGp hDl hDg hC10 hC1 hC20 hC2 μ hy⟩
      · exact ⟨fun hy => Efac_vanish hM hR hme heM U q μ hy,
          fun hy => absurd (InD_of_ptsQ hM hR ((mem_ptsB hM hR).1 hy)) hq⟩)
    (fun y => card_ptsB_le hM hR hM3 y) (hsum_inst S hRM) hsm μ y


end WalkLocal
end CoreLean

end
