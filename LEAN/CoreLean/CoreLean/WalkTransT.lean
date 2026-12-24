/-
`thm:walks`(iv) of BALABAN_CORE.tex for the transposed walk terms with a difference on the argument,
`G'^T_ω𝒟'λ = (-1)^{|ω|}E'_{□_n}(⋯E'_{□₁}(F_{□₀}𝒟'λ))`, `|ω| ≥ 1`, in the block sup norms: the first factor on the side of
the result is `E'_{□_n}`, the middle ones `E'`, the last one `F_{□₀}𝒟'`, whose block bound `√N C_{uw,1}a_{j(z)}` is
compared with `a_{j(y)}` by `a_{j(z)} ≤ La_{j(y)}e^{(log L/RM)d(y, z)}` (`pow_sc_le_dF`), at the cost of the rate
`log L/RM ≤ δ/8` (`walk_bound_lastw`).

* `applyE_append_last`: `E_{q₁}(⋯E_{q_m}(Lst_q μ)) = applyEL E Lst (q₁, …, q_m, q) μ`;
* `lastCube_append`: the last cube of `(q₁, …, q_m, q)` after `q'` is `q`;
* `hsum_inst38`: `Σ_{z ∈ 𝐁} e^{-(3/8)δ_sf d(x, z)} ≤ c₁(3/8, δ_sf)`;
* `walks_GpT_D`: the bound of `[E'_{□_n}(E'_{□_{n-1}}⋯E'_{□₁}(F_{□₀}𝒟'λ))]_y`.
-/
module

public import CoreLean.WalkHolderTE
public import CoreLean.WalkTransS
public import CoreLean.WalkUnitsL2WDD

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WalksG

/-- `E_{q₁}(⋯E_{q_m}(Lst_q μ)) = applyEL E Lst (q₁, …, q_m, q) μ`. -/
lemma applyE_append_last {D V : Type*} (E Lst : D → V → V) (q : D) (μ : V) :
    ∀ (l : List D), applyE E l (Lst q μ) = applyEL E Lst (l ++ [q]) μ
  | [] => rfl
  | [q₁] => rfl
  | q₁ :: q₂ :: l => by
    show E q₁ (applyE E (q₂ :: l) (Lst q μ)) = E q₁ (applyEL E Lst (q₂ :: l ++ [q]) μ)
    rw [applyE_append_last E Lst q μ (q₂ :: l)]

/-- The last cube of `(q₁, …, q_m, q)` after `q'` is `q`. -/
lemma lastCube_append {D : Type*} (q : D) : ∀ (q' : D) (l : List D), lastCube q' (l ++ [q]) = q
  | _, [] => rfl
  | _, q₁ :: l => lastCube_append q q₁ l

end WalksG

namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity WalksG

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **`Σ_{z ∈ 𝐁} e^{-(3/8)δ_sf d(x, z)} ≤ c₁(3/8, δ_sf)`** for `RM ≥ r₁(3/8, δ_sf)`. -/
lemma hsum_inst38 (S : SeqDom) (hRM : (S.toContSeq).r1 (3 / 8) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (x : Bp S) :
    ∑ z : Bp S, Real.exp (-(3 / 8 * dsf0 S * S.dF x.1 z.1)) ≤ (S.toContSeq).c1 (3 / 8) (dsf0 S) := by
  rw [Finset.sum_coe_sort (detB S.toDomSeq) (fun z => Real.exp (-(3 / 8 * dsf0 S * S.dF x.1 z)))]
  exact S.summation_fine (by norm_num) (dsf0_pos S) hRM x.2

/-- `r₁` is antitone in the rate: `r₁(7/16, δ) ≤ r₁(3/8, δ)`. -/
lemma r1_716_le (S : SeqDom) {δ : ℝ} (hδ : 0 < δ) :
    (S.toContSeq).r1 (7 / 16) δ ≤ (S.toContSeq).r1 (3 / 8) δ := by
  unfold Summation.ContSeq.r1
  refine max_le_max le_rfl ?_
  have hlog : 0 ≤ 16 * Real.log (S.toContSeq).L + 4 := by
    have : 0 ≤ Real.log (S.toContSeq).L := Real.log_nonneg (by exact_mod_cast S.Lpos)
    linarith
  exact div_le_div_of_nonneg_left hlog (by positivity) (by nlinarith)
/-- **`thm:walks`(iv) for the transposed walk terms `G'^T_ω𝒟'`, `|ω| ≥ 1`, in the block sup norms.** -/
theorem walks_GpT_D [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧
      ∀ (S : SeqDom) (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
        (heM : e + 1 ≤ S.mM), S.L = L → 3 ≤ S.mM → 2 ≤ e → m0 ≤ m' → 21 * L ≤ S.L ^ (e - m') →
        ∀ (U : Config N (SequenceAverages.N0 S)) (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ 1 / 32 →
          18 * (S.L : ℝ) ^ 2 * (α + α₁) ≤ a →
          (∀ (q : (WalkBridge.toScales S hM hR).Idx), (WalkBridge.toDomains S hM hR).InD q →
            SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 5) U α α₁) →
          (S.toContSeq).r1 (3 / 8) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
          ∀ {C1 C2 : ℝ}, 0 ≤ C1 → (∀ x y, |prof x - prof y| ≤ C1 * |x - y|) → 0 ≤ C2 →
            (∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C2 * (|a| * |b|)) →
            ∀ (b : Bool) (κ : Fin 4) (qn q₀ : (WalkBridge.toScales S hM hR).Idx)
              (r : List (WalkBridge.toScales S hM hR).Idx)
              (μ : Site (SequenceAverages.N0 S) → Mat) (y : Bp S) (Dω : Bp S → ℝ),
              (∀ y' ∈ ptsB hM hR q₀, IsLow (ptsB hM hR) (fun y z => S.dF y.1 z.1) (r ++ [q₀]) y y' (Dω y')) →
              nrmB S (Epfac (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) qn
                  (applyE (Epfac (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U)) r
                    (Ffac (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q₀ (Dd b U κ μ)))) y ≤
                bSE S S N (dsf0 S) C1 C2 *
                  ((Real.sqrt N * Cuw1 S S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) C1 ((S.toDomSeq).sc y.1) *
                      S.L) * bSE S S N (dsf0 S) C1 C2 ^ r.length *
                    (S.toContSeq).c1 (3 / 8) (dsf0 S) ^ (r.length + 1)) *
                  ∑ y' ∈ ptsB hM hR q₀,
                    Real.exp (-((7 / 8 * dsf0 S - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) / 2 * Dω y')) *
                      nrmB S μ y' := by
  obtain ⟨m0, hm0, a, KoW, CW', ha, hcube⟩ := cube_fine_ops_U G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, ?_⟩
  intro S hM hR e m' hme heM hSL hM3 he hm hRe U α α₁ hα hα₁ hsum hsa hsmall hRM' C1 C2 hC10 hC1 hC20 hC2
    b κ qn q₀ r μ y Dω hD
  have data := fun (q : (WalkBridge.toScales S hM hR).Idx) (hq : (WalkBridge.toDomains S hM hR).InD q) =>
    hcube S hM hR hme heM (r := 0) hq (by norm_num) he hSL hm hRe U α α₁ hα hα₁ hsum hsa (hsmall q hq)
  have hδ0 := dsf0_pos S
  have hRM : (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := (r1_716_le S hδ0).trans hRM'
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
  have hbL : ∀ z : Bp S, 0 ≤ Real.sqrt N * Cuw1 S S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) C1
      ((S.toDomSeq).sc z.1) := fun z => mul_nonneg (Real.sqrt_nonneg _) (by unfold Cuw1; positivity)
  set ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) with hεdef
  have hRMS := S.RMS_pos
  have hε0 : 0 ≤ ε := div_nonneg (Real.log_nonneg (by exact_mod_cast S.Lpos)) hRMS.le
  have hε8 : ε ≤ dsf0 S / 8 := logL_div_le S hδ0 hRM
  have hδε : 0 < 7 / 8 * dsf0 S - ε := by linarith
  have hsm : ∀ x : Bp S, ∑ z : Bp S, Real.exp (-((7 / 8 * dsf0 S - ε) / 2 * S.dF x.1 z.1)) ≤
      (S.toContSeq).c1 (3 / 8) (dsf0 S) :=
    fun x => (Finset.sum_le_sum fun z _ => Real.exp_le_exp.2 (by
      have h0 : (0 : ℝ) ≤ S.dF x.1 z.1 := ENNReal.toReal_nonneg
      nlinarith)).trans (hsum_inst38 S hRM' x)
  -- the bound of the last factor at `z` by its value at `y`
  have hA : ∀ z : Bp S, Real.sqrt N * Cuw1 S S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) C1 ((S.toDomSeq).sc z.1) ≤
      (Real.sqrt N * Cuw1 S S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) C1 ((S.toDomSeq).sc y.1) * S.L) *
        Real.exp (ε * S.dF y.1 z.1) := fun z => by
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
  rw [applyE_append_last _ (fun q v => Ffac (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q (Dd b U κ v))
    q₀ μ r]
  have hl : r ++ [q₀] ≠ [] := by simp
  have hlen1 : (r ++ [q₀]).length - 1 = r.length := by simp
  have hlen2 : (r ++ [q₀]).length = r.length + 1 := by simp
  have hlast := lastCube_append q₀ qn r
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
  have hD' : ∀ y' ∈ ptsB hM hR (lastCube qn (r ++ [q₀])),
      IsLow (ptsB hM hR) (fun y z => S.dF y.1 z.1) (r ++ [q₀]) y y' (Dω y') := by
    rw [hlast]; exact hD
  have hW := walk_bound_lastw (nrm := nrmB S) (pts := ptsB hM hR) (d := fun y z => S.dF y.1 z.1)
    (fun v y => nrmB_nonneg v y) (fun y z => ENNReal.toReal_nonneg) (fun y => S.dF_self y.1)
    (fun x y z => S.dF_triangle x.1 y.1 z.1) hε0 hδε
    (Epfac (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U))
    (Epfac (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U))
    (fun q v => Ffac (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q (Dd b U κ v))
    (fun _ => hbSE) hbSE hEp hEp hbL hFD hsm qn (r ++ [q₀]) hl μ y hA Dω hD'
  rw [hlen1, hlen2, hlast] at hW
  exact hW

end WalkLocal
end CoreLean

end
