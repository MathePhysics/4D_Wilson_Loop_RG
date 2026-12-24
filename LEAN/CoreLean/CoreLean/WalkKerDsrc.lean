/-
`lem:domain-difference`(i) of BALABAN_CORE.tex for `G'𝒟` on the fine model ("the bound of `G'𝒟` from those of
`G'^T_ω𝒟`, at most `48N'ⁿ` of whose walks of the length `n` have a last cube which contains `x`"): the expansion on the
left `G' = (Σ_nR̃ⁿ)G'_0` (`inverse_kernel_left`), with the transposed factors `E'_□ = h_□G'_□K'(h_□)` (`EpFac_bound`,
the constant `b_{SE}`), the last factors `F_□𝒟` (`FDfac_bound`, `√NC_{uw,1}a_{j(z)}`, compared with `a_{j(y)}` by
`pow_sc_le_dF` at the rate `log L/RM ≤ δ_sf/8`), and the locality on the left `h_□G'_□Δ'_𝖺h_□ = h_□²`, obtained from
the locality on the right (`hloc_inst`) by the symmetries of `Δ'_𝖺`, `h_□`, and `G'_□` for the pairing `P0`
(`DeltaS_symm`, `P0_hmul`, `GC_symm`) and the nondegeneracy of `P0`.

* `hloc_left_of`; `Gp_ker_Dsrc`.
-/
module

public import CoreLean.WalkTransT
public import CoreLean.WalkUnitsL2TT
public import CoreLean.WalksKerLeft
public import CoreLean.WalkKerD

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  WalksG

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The locality on the left from the locality on the right**, for operators symmetric with respect to a
nondegenerate bilinear form. -/
lemma hloc_left_of {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℂ V] (B : LinearMap.BilinForm ℂ V) (hB : B.Nondegenerate) (Δ hq Gq : V →L[ℂ] V)
    (hΔ : ∀ v w, B (Δ v) w = B v (Δ w)) (hh : ∀ v w, B (hq v) w = B v (hq w))
    (hG : ∀ v w, B (Gq v) w = B v (Gq w)) (hloc : hq * Δ * Gq * hq = hq * hq) :
    hq * Gq * Δ * hq = hq * hq := by
  refine ContinuousLinearMap.ext fun v => ?_
  have key : ∀ w, B ((hq * Gq * Δ * hq) v - (hq * hq) v) w = 0 := fun w => by
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    simp only [ContinuousLinearMap.mul_apply]
    rw [hh, hG, hΔ, hh]
    have := congrArg (fun T : V →L[ℂ] V => T w) hloc
    simp only [ContinuousLinearMap.mul_apply] at this
    rw [this, ← hh, ← hh]
  exact sub_eq_zero.1 (hB.1 _ key)

open scoped Classical in
/-- **`lem:domain-difference`(i) for `G'𝒟`**: at the walk configuration,
`[G'𝒟μ]_y ≤ 2·48²L·√NC_{uw,1}a_{j(y)}Σ_ze^{-(7/32)δ_sf d(y, z)}[μ]_z` when `48b_{SE}c₁(7/16, δ_sf) ≤ ½`. -/
theorem Gp_ker_Dsrc [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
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
            48 * bSE S S N (dsf0 S) C1 C2 * (S.toContSeq).c1 (7 / 16) (dsf0 S) ≤ 1 / 2 →
            ∀ (b : Bool) (κ : Fin 4) (μ : Site (SequenceAverages.N0 S) → Mat) (y : Bp S),
              nrmB S (Ring.inverse (DeltaC S U) (Dd b U κ μ)) y ≤
                2 * (48 * 48 * S.L) *
                  (Real.sqrt N * Cuw1 S S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) C1 ((S.toDomSeq).sc y.1)) *
                  ∑ z : Bp S, Real.exp (-(7 / 8 * dsf0 S / 4 * S.dF y.1 z.1)) * nrmB S μ z := by
  obtain ⟨m0, hm0, a, KoW, CW', ha, hcube⟩ := cube_fine_ops_U G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, ?_⟩
  intro S hM hR e m' hme heM hSL hM3 he hm hRe U α α₁ hα hα₁ hsum hsa hsmall hRM C1 C2 hC10 hC1 hC20 hC2 hsmallE
    b κ μ y
  have data := fun (q : (WalkBridge.toScales S hM hR).Idx) (hq : (WalkBridge.toDomains S hM hR).InD q) =>
    hcube S hM hR hme heM (r := 0) hq (by norm_num) he hSL hm hRe U α α₁ hα hα₁ hsum hsa (hsmall q hq)
  have hδ0 := dsf0_pos S
  have hδ' : 0 < 7 / 8 * dsf0 S := by positivity
  have hC3 : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
  have hCs : (0 : ℝ) ≤ Csc S N := by unfold Csc; positivity
  have hc1 : 0 ≤ (S.toContSeq).c1 (1 / 2) (dsf0 S) := by unfold Summation.ContSeq.c1; positivity
  have hKH := SFLocal.KH_ge (1 / 2 : ℝ) (by norm_num)
  have hKD := SFLocal.KD_ge (1 / 2 : ℝ) (by norm_num) (by norm_num)
  have hCv : 0 ≤ Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) := by
    unfold Cv SFBounds.C2 CTh CF SFLocal.Ksf Csc Summation.ContSeq.c1; positivity
  have hCg : 0 ≤ Cg S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) := by
    unfold Cg Cd SFBounds.C2 CTh CF SFLocal.Ksf SFLocal.Ksfb Csc Summation.ContSeq.c1; positivity
  have hC2' : 0 ≤ SFBounds.C2 S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) := by
    unfold SFBounds.C2 CTh CF SFLocal.Ksf; positivity
  have hbSE : 0 ≤ bSE S S N (dsf0 S) C1 C2 := by unfold bSE; positivity
  have hc : 0 ≤ (S.toContSeq).c1 (7 / 16) (dsf0 S) := by unfold Summation.ContSeq.c1; positivity
  have hbL : ∀ z : Bp S, 0 ≤ Real.sqrt N * Cuw1 S S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) C1
      ((S.toDomSeq).sc z.1) := fun z => mul_nonneg (Real.sqrt_nonneg _) (by unfold Cuw1; positivity)
  set ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) with hεdef
  have hRMS := S.RMS_pos
  have hε0 : 0 ≤ ε := div_nonneg (Real.log_nonneg (by exact_mod_cast S.Lpos)) hRMS.le
  have hε8 : ε ≤ dsf0 S / 8 := logL_div_le S hδ0 hRM
  -- the bound of the last factor at `z` by its value at `y`
  have hA : ∀ y z : Bp S, Real.sqrt N * Cuw1 S S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) C1 ((S.toDomSeq).sc z.1) ≤
      (Real.sqrt N * Cuw1 S S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) C1 ((S.toDomSeq).sc y.1) * S.L) *
        Real.exp (ε * S.dF y.1 z.1) := fun y z => by
    have h := (pow_sc_le_dF S y.1 z.1).1
    unfold Cuw1
    set k := Real.sqrt N * ((2 * S.L * Real.exp (7 / 8 * dsf0 S * (S.L + 4)) *
        Cg S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) +
      8 * Real.exp (7 / 8 * dsf0 S * (S.L + 2)) * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4)) +
      2 * ((776 * max C1 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM) * Real.exp (7 / 8 * dsf0 S * (S.L + 2)) *
        Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4))
    have hk : 0 ≤ k := mul_nonneg (Real.sqrt_nonneg _) (by positivity)
    calc Real.sqrt N * (((2 * S.L * Real.exp (7 / 8 * dsf0 S * (S.L + 4)) *
          Cg S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) +
          8 * Real.exp (7 / 8 * dsf0 S * (S.L + 2)) * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4)) +
          2 * ((776 * max C1 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM) * Real.exp (7 / 8 * dsf0 S * (S.L + 2)) *
            Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4)) * (S.L : ℝ) ^ (S.toDomSeq).sc z.1)
        = k * (S.L : ℝ) ^ (S.toDomSeq).sc z.1 := by simp only [k]; ring
      _ ≤ k * (S.L * (S.L : ℝ) ^ (S.toDomSeq).sc y.1 * Real.exp (ε * S.dF y.1 z.1)) :=
          mul_le_mul_of_nonneg_left h hk
      _ = _ := by simp only [k]; ring
  have hEp : ∀ q, FBound (nrmB S) (fun y z => S.dF y.1 z.1) (7 / 8 * dsf0 S)
      (Epfac (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q) (ptsB hM hR q)
      (fun _ => bSE S S N (dsf0 S) C1 C2) := fun q μ' y' => by
    refine ⟨fun hy => Ep_vanish hM hR hme heM U q μ' hy, fun hy => ?_⟩
    have hq := InD_of_ptsQ hM hR ((mem_ptsB hM hR).1 hy)
    obtain ⟨B, u, huG, -, -, -, hGp, H, hDl, hDg, hbond⟩ := data q hq
    have hu : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
      fun x => G.unitary _ (huG x)
    exact EpFac_bound hM hR hme heM hM3 U hq B u hu H hGp hDl hDg hbond hC10 hC1 hC20 hC2 μ' hy
  have hFD : ∀ q, FBound (nrmB S) (fun y z => S.dF y.1 z.1) (7 / 8 * dsf0 S)
      (fun v => Ffac (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q (Dd b U κ v)) (ptsB hM hR q)
      (fun z => Real.sqrt N * Cuw1 S S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) C1 ((S.toDomSeq).sc z.1)) :=
    fun q μ' y' => by
      refine ⟨fun hy => FD_vanish hM hR hme heM U q μ' hy b κ, fun hy => ?_⟩
      have hq := InD_of_ptsQ hM hR ((mem_ptsB hM hR).1 hy)
      obtain ⟨B, u, huG, -, -, -, hGp, H, -, -, hbond⟩ := data q hq
      have hu : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
        fun x => G.unitary _ (huG x)
      exact FDfac_bound hM hR hme heM hM3 U hq B u hu H hGp hbond hC10 hC1 hC20 hC2 μ' hy b κ
  -- the symmetries and the locality on the left
  have hBΔ : ∀ v w : Site (SequenceAverages.N0 S) → Mat, P0 (DeltaC S U v) w = P0 v (DeltaC S U w) :=
    fun v w => DeltaS_symm S.toDomSeq U (Wf S U) v w
  have hBh : ∀ (q : (WalkBridge.toScales S hM hR).Idx) (v w : Site (SequenceAverages.N0 S) → Mat),
      P0 (hC (hW S hM hR q) v) w = P0 v (hC (hW S hM hR q) w) := fun q v w => P0_hmul S _ v w
  have hBG : ∀ (q : (WalkBridge.toScales S hM hR).Idx) (v w : Site (SequenceAverages.N0 S) → Mat),
      P0 (GC hM hR hme heM U q v) w = P0 v (GC hM hR hme heM U q w) := fun q v w => by
    refine GC_symm hM hR hme heM U q (fun hq => ?_) v w
    obtain ⟨B, u, -, -, -, -, hGp, H, -, -, -⟩ := data q hq
    exact ⟨u, _, H.hK, hGp⟩
  have hlocl : ∀ q, hC (hW S hM hR q) * GC hM hR hme heM U q * DeltaC S U * hC (hW S hM hR q) =
      hC (hW S hM hR q) * hC (hW S hM hR q) := fun q =>
    hloc_left_of P0 P0_nondeg _ _ _ hBΔ (hBh q) (hBG q)
      (hloc_inst hM hR hme heM U q fun hq => (data q hq).choose_spec.choose_spec.2.2.2.1)
  -- the difference as a continuous linear map
  set A := LinearMap.toContinuousLinearMap (if b then DfwM U κ else DbwM U κ) with hAd
  have hAe : ∀ v, A v = Dd b U κ v := fun v => by cases b <;> rfl
  have hFA : ∀ q, FBound (nrmB S) (fun y z => S.dF y.1 z.1) (7 / 8 * dsf0 S)
      (fun v => Ffac (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q (A v)) (ptsB hM hR q)
      (fun z => Real.sqrt N * Cuw1 S S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) C1 ((S.toDomSeq).sc z.1)) :=
    fun q => by simp only [hAe]; exact hFD q
  have hratio : ∀ y₁ y₂ : Bp S,
      Real.sqrt N * Cuw1 S S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) C1 ((S.toDomSeq).sc y₂.1) ≤
        S.L * (Real.sqrt N * Cuw1 S S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) C1 ((S.toDomSeq).sc y₁.1)) *
          Real.exp (ε * S.dF y₁.1 y₂.1) := fun y₁ y₂ => (hA y₁ y₂).trans (le_of_eq (by ring))
  have hker := inverse_kernel_left (nrm := nrmB S) (pts := ptsB hM hR) (d := fun y z => S.dF y.1 z.1)
    (DeltaC S U) A (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) hlocl (hpart_inst hM hR)
    (fun v y => nrmB_nonneg v y) (fun v y => nrmB_le v y) (fun v C hC h => norm_le_of_nrmB v C hC h)
    (fun g y => nrmB_sum_le Finset.univ g y) (fun v w y => nrmB_add_le v w y) (fun v y => nrmB_neg v y)
    (fun y z => ENNReal.toReal_nonneg) (fun x y z => S.dF_triangle x.1 y.1 z.1) (fun x y => S.dF_comm x.1 y.1)
    hδ' hbL hbSE hc (by exact_mod_cast S.Lpos) hε0 (by linarith) hFA hEp
    (fun y => card_ptsB_le hM hR hM3 y) (hsum_inst S hRM) hsmallE hratio μ y
  rw [hAe] at hker
  exact hker

end WalkLocal
end CoreLean

end
