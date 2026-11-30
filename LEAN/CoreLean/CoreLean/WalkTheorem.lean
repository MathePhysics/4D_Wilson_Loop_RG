/-
`thm:walks` of BALABAN_CORE.tex for `G'` of the fine model of a sequence of domains with the torus as the Dirichlet
domain: the instance of the abstract walk expansion `walks_G` with the operators `DeltaC`, `hC ∘ hW`, `GC`, the points
of `𝐁`, the seminorms `nrmB`, the distance `d_F`, the rate `(7/8)dsf0`, the first factors bounded by
`√N C_v L^{2j(y)}` and the others by `C_w/L^{m_M}`, under the hypothesis that the configuration is small on every
cube `□̃⁵` (which `lem:walk-small` derives from the regularity on the wide class).

* `Cw`: the constant of the factors;
* `hsum_inst`: `hsum` of `walks_G` (`summation_fine`);
* `walks_Gp`.
-/
import CoreLean.WalkCount

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds WalkBridge PartitionUnity WalksG

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The constant `C_w` of the factors `K'(h_□)G'_□h_□`** (`Kfac_le`). -/
def Cw (S : SeqDom) (N : ℕ) (δ α₁ C1 C2 : ℝ) : ℝ :=
  8 * (776 * max C1 3 * S.L + 3) * S.L * Real.sqrt N * (2 * S.L * Real.exp (7 / 8 * δ * (S.L + 4)) *
      Cg S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁) +
    4 * (1000 * C2 + 6000000 * max C1 3 ^ 2) * S.L ^ 4 * Real.sqrt N * Cv S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) +
    16 * (776 * max C1 3 * S.L + 3) * S.L * N * Real.sqrt N * Cv S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4)

/-- **`hsum` of `walks_G`**: `Σ_{z ∈ 𝐁}e^{-(7/16)dsf0 d_F(x, z)} ≤ c₁(7/16, dsf0)`. -/
lemma hsum_inst (S : SeqDom) (hRM : (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (x : Bp S) :
    ∑ z : Bp S, Real.exp (-(7 / 8 * dsf0 S / 2 * S.dF x.1 z.1)) ≤ (S.toContSeq).c1 (7 / 16) (dsf0 S) := by
  have e : ∀ z : Bp S, Real.exp (-(7 / 8 * dsf0 S / 2 * S.dF x.1 z.1)) =
      Real.exp (-(7 / 16 * dsf0 S * S.dF x.1 z.1)) := fun z => by congr 1; ring
  simp only [e]
  rw [Finset.sum_coe_sort (detB S.toDomSeq) (fun z => Real.exp (-(7 / 16 * dsf0 S * S.dF x.1 z)))]
  exact S.summation_fine (by norm_num) (dsf0_pos S) hRM x.2

set_option maxHeartbeats 12800000 in
/-- **`thm:walks` for `G'` of the fine model**: the walk expansion of `Δ'_𝖺(𝐔)^{-1}` with its bounds, for a configuration
small on every cube `□̃⁵`, `□ ∈ 𝒟`, when `M` is large (`48(C_w/L^{m_M})c₁ < 1`). -/
theorem walks_Gp [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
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
              (S.toContSeq).c1 (7 / 16) (dsf0 S) < 1 →
            IsUnit (DeltaC S U) ∧
              Ring.inverse (DeltaC S U) = ∑' n : ℕ, ∑ q₀, ∑ f : Fin n → (WalkBridge.toScales S hM hR).Idx,
                walkTerm (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q₀ (List.ofFn f) ∧
              ‖Rp (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U)‖ ≤
                48 * (Cw S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) C1 C2 / (S.L : ℝ) ^ S.mM) *
                  (S.toContSeq).c1 (7 / 16) (dsf0 S) ∧
              ∀ (q₀ : (WalkBridge.toScales S hM hR).Idx) (l : List (WalkBridge.toScales S hM hR).Idx)
                (μ : Site (SequenceAverages.N0 S) → Mat) (y : Bp S) (Dω : Bp S → ℝ),
                (∀ y' ∈ ptsB hM hR (lastCube q₀ l), IsLow (ptsB hM hR) (fun y z => S.dF y.1 z.1) l y y' (Dω y')) →
                nrmB S (walkTerm (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q₀ l μ) y ≤
                  Real.sqrt N * (Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) *
                      (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1)) *
                    (Cw S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) C1 C2 / (S.L : ℝ) ^ S.mM *
                      (S.toContSeq).c1 (7 / 16) (dsf0 S)) ^ l.length *
                    ∑ y' ∈ ptsB hM hR (lastCube q₀ l), Real.exp (-(7 / 8 * dsf0 S / 2 * Dω y')) * nrmB S μ y' := by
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
  obtain ⟨h1, h2, h3, h4⟩ := walks_G (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U)
    (fun q => hloc_inst hM hR hme heM U q fun hq => (data q hq).choose_spec.choose_spec.2.2.2.1)
    (hpart_inst hM hR) (nrmB S) (fun v y => nrmB_nonneg v y) (fun v y => nrmB_le v y)
    (fun v C hC h => norm_le_of_nrmB v C hC h) (fun g y => nrmB_sum_le Finset.univ g y) (ptsB hM hR)
    (fun y z => S.dF y.1 z.1) (fun y z => ENNReal.toReal_nonneg) hδ'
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
    (fun y => card_ptsB_le hM hR hM3 y) (hsum_inst S hRM) hsm
  exact ⟨h1, h2, h3, h4⟩

/-- **`C_w` and `c₁` depend on the sequence only through `L`.** -/
lemma Cw_c1_congr (S S' : SeqDom) (h : S.L = S'.L) (α C1 C2 : ℝ) :
    Cw S N (dsf0 S) α C1 C2 * (S.toContSeq).c1 (7 / 16) (dsf0 S) =
      Cw S' N (dsf0 S') α C1 C2 * (S'.toContSeq).c1 (7 / 16) (dsf0 S') := by
  have hc : ∀ T : SeqDom, (T.toContSeq).L = T.L := fun T => rfl
  simp only [Cw, Cg, Cd, Cv, SFBounds.C2, CTh, CF, Csc, dsf0, Summation.ContSeq.c1, hc]
  rw [h]

/-- **The threshold of the block size**: for `L ≥ 3` there is `m_w` with `48(C_w/L^{m_M})c₁ < 1` for `m_M ≥ m_w`. -/
lemma exists_mw (L : ℕ) (hL : 3 ≤ L) (α C1 C2 : ℝ) :
    ∃ mw : ℕ, ∀ S : SeqDom, S.L = L → mw ≤ S.mM →
      48 * (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) * (S.toContSeq).c1 (7 / 16) (dsf0 S) < 1 := by
  by_cases hex : ∃ S₀ : SeqDom, S₀.L = L
  swap
  · exact ⟨0, fun S hS => absurd ⟨S, hS⟩ hex⟩
  obtain ⟨S₀, hS₀⟩ := hex
  set K := |Cw S₀ N (dsf0 S₀) α C1 C2 * (S₀.toContSeq).c1 (7 / 16) (dsf0 S₀)|
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  obtain ⟨mw, hmw⟩ := pow_unbounded_of_one_lt (48 * K + 1) hL1
  refine ⟨mw, fun S hS hm => ?_⟩
  have hK : Cw S N (dsf0 S) α C1 C2 * (S.toContSeq).c1 (7 / 16) (dsf0 S) ≤ K := by
    rw [Cw_c1_congr S S₀ (hS.trans hS₀.symm)]; exact le_abs_self _
  have hP : (L : ℝ) ^ mw ≤ (S.L : ℝ) ^ S.mM := by rw [hS]; exact pow_le_pow_right₀ hL1.le hm
  have hpos : (0 : ℝ) < (S.L : ℝ) ^ S.mM := by rw [hS]; positivity
  have hK0 : 0 ≤ K := abs_nonneg _
  rw [show 48 * (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) * (S.toContSeq).c1 (7 / 16) (dsf0 S) =
    48 * (Cw S N (dsf0 S) α C1 C2 * (S.toContSeq).c1 (7 / 16) (dsf0 S)) / (S.L : ℝ) ^ S.mM by ring]
  rw [div_lt_one hpos]
  linarith

/-- `C_w` is monotone in the constant `α₁` of the field. -/
lemma Cw_mono (S : SeqDom) {α α' : ℝ} (hαα : α ≤ α') (C1 C2 : ℝ) (hC20 : 0 ≤ C2) :
    Cw S N (dsf0 S) α C1 C2 ≤ Cw S N (dsf0 S) α' C1 C2 := by
  have hKH := SFLocal.KH_ge (1 / 2 : ℝ) (by norm_num)
  have hKD := SFLocal.KD_ge (1 / 2 : ℝ) (by norm_num) (by norm_num)
  have hd := dsf0_pos S
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hC3 : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
  have hC2p : 0 ≤ SFBounds.C2 S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) := by
    unfold SFBounds.C2 CTh CF SFLocal.Ksf Csc Summation.ContSeq.c1; positivity
  have hg : Cg S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α ≤ Cg S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α' := by
    unfold Cg
    have hCs : 0 ≤ Csc S N := by unfold Csc; positivity
    have h1 : 0 ≤ 16 * (S.L : ℝ) ^ 5 * Real.exp (2 * dsf0 S) * Csc S N := by positivity
    have h2 : 24 * α * (S.L : ℝ) ^ 2 * SFBounds.C2 S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) ≤
        24 * α' * (S.L : ℝ) ^ 2 * SFBounds.C2 S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) := by
      have := mul_le_mul_of_nonneg_right hαα (by positivity :
        (0 : ℝ) ≤ 24 * (S.L : ℝ) ^ 2 * SFBounds.C2 S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4))
      linarith
    exact mul_le_mul_of_nonneg_left (by linarith) h1
  unfold Cw
  have hk : 0 ≤ 8 * (776 * max C1 3 * S.L + 3) * S.L * Real.sqrt N * (2 * S.L * Real.exp (7 / 8 * dsf0 S * (S.L + 4))) := by
    positivity
  nlinarith [mul_le_mul_of_nonneg_left hg hk]

set_option maxHeartbeats 12800000 in
/-- **`thm:walks`(i)–(iii) for `G'` of the fine model, with the threshold of the block size**: there are `m₀`, `a > 0`,
`m_w`, and constants `C₁`, `C₂` (of the profile of the partition of unity) such that for every sequence with `L`,
`m_M ≥ max(3, m_w)`, and the parameters of the local sequences, and every configuration small on every `□̃⁵` with
`α + α₁ ≤ 1/32`, `18L²(α + α₁) ≤ a`, and `r₁(7/16, dsf0) ≤ RM`, `Δ'_𝖺(𝐔)` is invertible, its inverse is the sum of the
walk terms, and `‖R'‖ ≤ 48(C_w/L^{m_M})c₁ < 1`. -/
theorem walks_Gp_M [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ mw : ℕ, ∃ C1 C2 : ℝ,
      ∀ (S : SeqDom) (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
        (heM : e + 1 ≤ S.mM), S.L = L → 3 ≤ S.mM → mw ≤ S.mM → 2 ≤ e → m0 ≤ m' → 21 * L ≤ S.L ^ (e - m') →
        ∀ (U : Config N (SequenceAverages.N0 S)) (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ 1 / 32 →
          18 * (S.L : ℝ) ^ 2 * (α + α₁) ≤ a →
          (∀ (q : (WalkBridge.toScales S hM hR).Idx), (WalkBridge.toDomains S hM hR).InD q →
            SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 5) U α α₁) →
          (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
            IsUnit (DeltaC S U) ∧
              Ring.inverse (DeltaC S U) = ∑' n : ℕ, ∑ q₀, ∑ f : Fin n → (WalkBridge.toScales S hM hR).Idx,
                walkTerm (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q₀ (List.ofFn f) ∧
              ‖Rp (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U)‖ ≤
                48 * (Cw S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) C1 C2 / (S.L : ℝ) ^ S.mM) *
                  (S.toContSeq).c1 (7 / 16) (dsf0 S) ∧
              48 * (Cw S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) C1 C2 / (S.L : ℝ) ^ S.mM) *
                  (S.toContSeq).c1 (7 / 16) (dsf0 S) < 1 ∧
              ∀ (q₀ : (WalkBridge.toScales S hM hR).Idx) (l : List (WalkBridge.toScales S hM hR).Idx)
                (μ : Site (SequenceAverages.N0 S) → Mat) (y : Bp S) (Dω : Bp S → ℝ),
                (∀ y' ∈ ptsB hM hR (lastCube q₀ l), IsLow (ptsB hM hR) (fun y z => S.dF y.1 z.1) l y y' (Dω y')) →
                nrmB S (walkTerm (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q₀ l μ) y ≤
                  Real.sqrt N * (Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) *
                      (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1)) *
                    (Cw S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) C1 C2 / (S.L : ℝ) ^ S.mM *
                      (S.toContSeq).c1 (7 / 16) (dsf0 S)) ^ l.length *
                    ∑ y' ∈ ptsB hM hR (lastCube q₀ l), Real.exp (-(7 / 8 * dsf0 S / 2 * Dω y')) * nrmB S μ y' := by
  obtain ⟨m0, hm0, a, ha, hT⟩ := walks_Gp G hGc hG hN hconn L hL
  obtain ⟨C1, hC10, hC1⟩ := prof_lip
  obtain ⟨C2, hC20, hC2⟩ := prof_second
  obtain ⟨mw, hmw⟩ := exists_mw (N := N) L hL a C1 C2
  refine ⟨m0, hm0, a, ha, mw, C1, C2, ?_⟩
  intro S hM hR e m' hme heM hSL hM3 hmw' he hm hRe U α α₁ hα hα₁ hsum hsa hsmall hRM
  have hlt := hmw S hSL hmw'
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hpos : (0 : ℝ) < (S.L : ℝ) ^ S.mM := by positivity
  have hc : 0 ≤ (S.toContSeq).c1 (7 / 16) (dsf0 S) := by
    have := dsf0_pos S; unfold Summation.ContSeq.c1; positivity
  have hsm : 48 * (Cw S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) C1 C2 / (S.L : ℝ) ^ S.mM) *
      (S.toContSeq).c1 (7 / 16) (dsf0 S) < 1 := by
    refine lt_of_le_of_lt ?_ hlt
    have hm := Cw_mono (N := N) S hsa C1 C2 hC20
    gcongr
  obtain ⟨h1, h2, h3, h4⟩ := hT S hM hR hme heM hSL hM3 he hm hRe U α α₁ hα hα₁ hsum hsa hsmall hRM hC10 hC1 hC20 hC2 hsm
  exact ⟨h1, h2, h3, hsm, h4⟩

end WalkLocal
end CoreLean

end
