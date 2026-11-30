/-
`thm:walks`(iv) for `𝒟G'_ω𝒟'`, differences of either kind on the result and on the argument, in the block `L²` norms
(BALABAN_CORE.tex). For `|ω| ≥ 1` the first factor is `𝒟F` (`units_iv_DFb`, the bound `∝ a_{j(y)}`), the middle factors
`E` (`units_iv_E`) and the last factor `E𝒟'` (`units_iv_ED`, the bound `∝ a_{j(z)}^{-1}` at a point `z` of the last cube);
the ratio of the scales is controlled by the distance, `a_{j(z)}^{-1} ≤ La_{j(y)}^{-1}e^{(log L/RM)d(y, z)}`
(`pow_sc_le_dF`, from `lem:distance`(ii)), and `walk_bound_lastw` gives the rate `δ - log L/RM ≥ 7δ/8`. For `|ω| = 0`
the term is the single factor `𝒟F𝒟'` (`units_iv_DFD`).

* `pow_sc_le_dF`: `a_{j(x')}^{±1} ≤ La_{j(x)}^{±1}e^{(log L/RM)d(x, x')}`;
* `applyE_comp_last`: `E_{q₁}⋯E_{q_n}T = applyEL E (E·T)`;
* `walks_Gp_L2_DD`, `walks_Gp_L2_DD0`.
-/
import CoreLean.WalkUnitsL2SW2
import CoreLean.WalksGL

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WalksG

/-- The last factor of `E_{q₁}⋯E_{q_n}` composed with `T`. -/
lemma applyE_comp_last {D V : Type*} (E : D → V → V) (T : V → V) :
    ∀ (l : List D), l ≠ [] → ∀ μ, applyE E l (T μ) = applyEL E (fun q v => E q (T v)) l μ
  | [], h, _ => absurd rfl h
  | [_], _, _ => rfl
  | q :: q' :: l, _, μ => by
    show E q (applyE E (q' :: l) (T μ)) = E q (applyEL E (fun q v => E q (T v)) (q' :: l) μ)
    rw [applyE_comp_last E T (q' :: l) (List.cons_ne_nil _ _) μ]

end WalksG

namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity WalksG

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The scales and the distance**: `a_{j(x')} ≤ La_{j(x)}e^{(log L/RM)d(x, x')}` and the same for the inverses
(`lem:distance`(ii), `|j(x) - j(x')| ≤ 1 + d(x, x')/RM`). -/
lemma pow_sc_le_dF (S : SeqDom) (x x' : Site (SequenceAverages.N0 S)) :
    (S.L : ℝ) ^ (S.toDomSeq).sc x' ≤
        S.L * (S.L : ℝ) ^ (S.toDomSeq).sc x *
          Real.exp (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) * S.dF x x') ∧
      ((S.L : ℝ) ^ (S.toDomSeq).sc x')⁻¹ ≤
        S.L * ((S.L : ℝ) ^ (S.toDomSeq).sc x)⁻¹ *
          Real.exp (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) * S.dF x x') := by
  have h := S.sc_sub_le_dF x x'
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hlog : 0 ≤ Real.log S.L := Real.log_nonneg (by exact_mod_cast S.Lpos)
  have e1 : ∀ n : ℕ, (S.L : ℝ) ^ n = Real.exp (n * Real.log S.L) := fun n => by
    rw [Real.exp_nat_mul, Real.exp_log hL]
  have hab := abs_le.1 h
  set d := S.dF x x'
  set R := ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  constructor
  · have key : ((S.toDomSeq).sc x' : ℝ) * Real.log S.L ≤
        Real.log S.L + (S.toDomSeq).sc x * Real.log S.L + Real.log S.L / R * d := by
      have h1 : ((S.toDomSeq).sc x' : ℝ) ≤ (S.toDomSeq).sc x + 1 + d / R := by linarith [hab.1]
      have h2 := mul_le_mul_of_nonneg_right h1 hlog
      have e : Real.log S.L / R * d = d / R * Real.log S.L := by ring
      rw [e]; linarith
    calc (S.L : ℝ) ^ (S.toDomSeq).sc x' = Real.exp ((S.toDomSeq).sc x' * Real.log S.L) := e1 _
      _ ≤ Real.exp (Real.log S.L + (S.toDomSeq).sc x * Real.log S.L + Real.log S.L / R * d) :=
          Real.exp_le_exp.2 key
      _ = _ := by rw [Real.exp_add, Real.exp_add, Real.exp_log hL, ← e1]
  · have key : -(((S.toDomSeq).sc x' : ℝ) * Real.log S.L) ≤
        Real.log S.L + -(((S.toDomSeq).sc x : ℝ) * Real.log S.L) + Real.log S.L / R * d := by
      have h1 : ((S.toDomSeq).sc x : ℝ) ≤ (S.toDomSeq).sc x' + 1 + d / R := by linarith [hab.2]
      have h2 := mul_le_mul_of_nonneg_right h1 hlog
      have e : Real.log S.L / R * d = d / R * Real.log S.L := by ring
      rw [e]; linarith
    calc ((S.L : ℝ) ^ (S.toDomSeq).sc x')⁻¹ = Real.exp (-((S.toDomSeq).sc x' * Real.log S.L)) := by
          rw [e1, Real.exp_neg]
      _ ≤ Real.exp (Real.log S.L + -(((S.toDomSeq).sc x : ℝ) * Real.log S.L) + Real.log S.L / R * d) :=
          Real.exp_le_exp.2 key
      _ = _ := by rw [Real.exp_add, Real.exp_add, Real.exp_log hL, Real.exp_neg, ← e1]

/-- `log L/RM ≤ δ/8` for `RM ≥ r₁(7/16, δ)`. -/
lemma logL_div_le (S : SeqDom) {δ : ℝ} (hδ : 0 < δ)
    (hRM : (S.toContSeq).r1 (7 / 16) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) :
    Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ δ / 8 := by
  have hRMS := S.RMS_pos
  have hlog : 0 ≤ Real.log S.L := Real.log_nonneg (by exact_mod_cast S.Lpos)
  have hX : (16 * Real.log S.L + 4) / (7 / 16 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
    le_trans (le_max_right _ _) hRM
  rw [div_le_iff₀ hRMS]
  have e : δ / 8 * ((16 * Real.log S.L + 4) / (7 / 16 * δ)) = 2 / 7 * (16 * Real.log S.L + 4) := by
    field_simp; ring
  have := mul_le_mul_of_nonneg_left hX (by positivity : (0 : ℝ) ≤ δ / 8)
  nlinarith

set_option maxHeartbeats 12800000 in
/-- **`thm:walks`(iv), `𝒟G'_ω𝒟'` in the block `L²` norms, `|ω| ≥ 1`**, differences of either kinds. -/
theorem walks_Gp_L2_DD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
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
              (l : List (WalkBridge.toScales S hM hR).Idx), l ≠ [] →
              ∀ (μ : Site (SequenceAverages.N0 S) → Mat) (y : Bp S) (Dω : Bp S → ℝ),
              (∀ y' ∈ ptsB hM hR (lastCube q₀ l), IsLow (ptsB hM hR) (fun y z => S.dF y.1 z.1) l y y' (Dω y')) →
              nrm2 S (Dd b U ρ (walkTerm (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q₀ l
                  (Dd b' U ν μ))) y ≤
                Csc S N * Real.exp (2 * dsf0 S) * Real.exp (2 * dsf0 S) * KDF2b S C1 *
                    (S.L : ℝ) ^ (S.toDomSeq).sc y.1 *
                  (Csc S N * Real.exp (2 * dsf0 S) * Real.exp (dsf0 S * (S.L + 2)) * KED S C1 C2 N *
                      (S.L * ((S.L : ℝ) ^ (S.toDomSeq).sc y.1)⁻¹) *
                    (Csc S N * Real.exp (2 * dsf0 S) * Real.exp (2 * dsf0 S) * KE2 S C1 C2 N) ^ (l.length - 1) *
                    (S.toContSeq).c1 (7 / 16) (dsf0 S) ^ l.length) *
                  ∑ y' ∈ ptsB hM hR (lastCube q₀ l),
                    Real.exp (-((dsf0 S - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) / 2 * Dω y')) *
                      nrm2 S μ y' := by
  obtain ⟨m0, hm0, a, KoW, CW', ha, hcube⟩ := cube_fine_ops_U G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, ?_⟩
  intro S hM hR e m' hme heM hSL hM3 he hm hRe U α α₁ hα hα₁ hsum hsa hsmall hRM C1 C2 hC10 hC1 hC20 hC2
    b ρ b' ν q₀ l hl μ y Dω hD
  have data := fun (q : (WalkBridge.toScales S hM hR).Idx) (hq : (WalkBridge.toDomains S hM hR).InD q) =>
    hcube S hM hR hme heM (r := 0) hq (by norm_num) he hSL hm hRe U α α₁ hα hα₁ hsum hsa (hsmall q hq)
  have hδ0 := dsf0_pos S
  have hCs : (0 : ℝ) ≤ Csc S N := by unfold Csc; positivity
  have hC3 : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
  have hKE : 0 ≤ KE2 S C1 C2 N := by unfold KE2; positivity
  have hKD : 0 ≤ KDF2b S C1 := by unfold KDF2b; positivity
  have hKF : 0 ≤ KFD2 S C1 := by unfold KFD2; positivity
  have hKED : 0 ≤ KED S C1 C2 N := by unfold KED; positivity
  have hb : 0 ≤ Csc S N * Real.exp (2 * dsf0 S) * Real.exp (2 * dsf0 S) * KE2 S C1 C2 N := by positivity
  have hbF : ∀ y : Bp S, 0 ≤ Csc S N * Real.exp (2 * dsf0 S) * Real.exp (2 * dsf0 S) * KDF2b S C1 *
      (S.L : ℝ) ^ (S.toDomSeq).sc y.1 := fun y => by positivity
  have hbL : ∀ y : Bp S, 0 ≤ Csc S N * Real.exp (2 * dsf0 S) * Real.exp (dsf0 S * (S.L + 2)) * KED S C1 C2 N *
      ((S.L : ℝ) ^ (S.toDomSeq).sc y.1)⁻¹ := fun y => by positivity
  set ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) with hεdef
  have hRMS := S.RMS_pos
  have hε0 : 0 ≤ ε := div_nonneg (Real.log_nonneg (by exact_mod_cast S.Lpos)) hRMS.le
  have hε8 : ε ≤ dsf0 S / 8 := logL_div_le S hδ0 hRM
  have hδε : 0 < dsf0 S - ε := by linarith
  have hsm : ∀ x : Bp S, ∑ z : Bp S, Real.exp (-((dsf0 S - ε) / 2 * S.dF x.1 z.1)) ≤
      (S.toContSeq).c1 (7 / 16) (dsf0 S) :=
    fun x => (Finset.sum_le_sum fun z _ => Real.exp_le_exp.2 (by
      have h0 : (0 : ℝ) ≤ S.dF x.1 z.1 := ENNReal.toReal_nonneg
      nlinarith)).trans (hsum_inst S hRM x)
  -- the bound of the last factor at `z` by its value at `y`
  have hA : ∀ z : Bp S, Csc S N * Real.exp (2 * dsf0 S) * Real.exp (dsf0 S * (S.L + 2)) * KED S C1 C2 N *
      ((S.L : ℝ) ^ (S.toDomSeq).sc z.1)⁻¹ ≤
      (Csc S N * Real.exp (2 * dsf0 S) * Real.exp (dsf0 S * (S.L + 2)) * KED S C1 C2 N *
        (S.L * ((S.L : ℝ) ^ (S.toDomSeq).sc y.1)⁻¹)) * Real.exp (ε * S.dF y.1 z.1) := fun z => by
    have h := (pow_sc_le_dF S y.1 z.1).2
    have hk : 0 ≤ Csc S N * Real.exp (2 * dsf0 S) * Real.exp (dsf0 S * (S.L + 2)) * KED S C1 C2 N := by positivity
    calc _ ≤ Csc S N * Real.exp (2 * dsf0 S) * Real.exp (dsf0 S * (S.L + 2)) * KED S C1 C2 N *
          (S.L * ((S.L : ℝ) ^ (S.toDomSeq).sc y.1)⁻¹ * Real.exp (ε * S.dF y.1 z.1)) :=
          mul_le_mul_of_nonneg_left h hk
      _ = _ := by ring
  rw [walkTerm_apply, applyE_comp_last _ _ l hl]
  refine walk_bound_lastw (nrm := nrm2 S) (pts := ptsB hM hR) (d := fun y z => S.dF y.1 z.1)
    (fun v y => nrm2_nonneg S v y) (fun y z => ENNReal.toReal_nonneg) (fun y => S.dF_self y.1)
    (fun x y z => S.dF_triangle x.1 y.1 z.1) hε0 hδε
    (fun q v => Dd b U ρ (Ffac (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q v))
    (Efac (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U))
    (fun q v => Efac (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q (Dd b' U ν v))
    hbF hb (fun q μ' y' => ?_) (fun q μ' y' => ?_) hbL (fun q μ' y' => ?_) hsm q₀ l hl μ y hA Dω hD
  · -- the first factor
    refine ⟨fun hy => nrm2_eq_zero S _ y' fun x hx => ?_, fun hy => ?_⟩
    · have h0 : nrmB S (Dd b U ρ (Ffac (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q μ')) y' = 0 := by
        cases b
        · rw [Dd_false]; exact (DF_vanish hM hR hme heM U q μ' hy ρ).2.1
        · rw [Dd_true]; exact (DF_vanish hM hR hme heM U q μ' hy ρ).1
      have := norm_le_nrmB (Dd b U ρ (Ffac (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q μ')) y' hx
      rw [h0] at this
      exact norm_le_zero_iff.1 this
    have hyQ : y'.1 ∈ ptsQ hM hR (q := q) := (mem_ptsB hM hR).1 hy
    have hq := InD_of_ptsQ hM hR hyQ
    obtain ⟨B, u, huG, -, -, -, hGp, H, -, -, hbond⟩ := data q hq
    have hu : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
      fun x => G.unitary _ (huG x)
    have h1 := units_iv_DFb hM hR hq hme heM hM3 U B u hu H hGp hbond hC10 hC1 b ρ hyQ μ' (nuB μ') (nuB_nonneg μ')
      (fun z hz => nuB_ge hM hR μ' z hz)
    rw [sum_nuB hM hR μ' (fun z => Real.exp (-(dsf0 (cubeLoc hM hR hme heM (r := 0) hq).toSeqDom * S.dF y'.1 z)))] at h1
    unfold nrm2
    beta_reduce
    rw [Ffac_eq_FU hM hR hme heM U hq μ']
    exact h1
  · -- the middle factors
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
    unfold nrm2
    have e : ∀ x, Efac (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q μ' x =
        commE S.toDomSeq U (Wf S U) (hW S hM hR q) x
          (Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM)
            (hmul (hW S hM hR q) μ')) := fun x =>
      (Efac_apply hM hR hme heM U q μ' x).trans (congrArg (commE S.toDomSeq U (Wf S U) (hW S hM hR q) x)
        (GC_apply hM hR hme heM U hq (hmul (hW S hM hR q) μ')))
    simp only [e]
    exact h1
  · -- the last factor
    refine ⟨fun hy => nrm2_eq_zero S _ y' fun x hx => ?_, fun hy => ?_⟩
    · have h0 := Efac_vanish hM hR hme heM U q (Dd b' U ν μ') hy
      have := norm_le_nrmB (Efac (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q
        (Dd b' U ν μ')) y' hx
      rw [h0] at this
      exact norm_le_zero_iff.1 this
    have hyQ : y'.1 ∈ ptsQ hM hR (q := q) := (mem_ptsB hM hR).1 hy
    have hq := InD_of_ptsQ hM hR hyQ
    obtain ⟨B, u, huG, -, -, -, hGp, H, hDl, hDg, hbond⟩ := data q hq
    have hu : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
      fun x => G.unitary _ (huG x)
    have h1 := units_iv_ED hM hR hq hme heM hM3 U B u hu H hGp hDl hDg hbond hC10 hC1 hC20 hC2 b' ν hyQ μ' (nuB μ')
      (nuB_nonneg μ') (fun z hz => nuB_ge hM hR μ' z hz)
    rw [sum_nuB hM hR μ' (fun z => Real.exp (-(dsf0 (cubeLoc hM hR hme heM (r := 0) hq).toSeqDom * S.dF y'.1 z)))] at h1
    unfold nrm2
    have e : ∀ x, Efac (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q (Dd b' U ν μ') x =
        commE S.toDomSeq U (Wf S U) (hW S hM hR q) x
          (Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM)
            (hmul (hW S hM hR q) (Dd b' U ν μ'))) := fun x =>
      (Efac_apply hM hR hme heM U q (Dd b' U ν μ') x).trans (congrArg (commE S.toDomSeq U (Wf S U) (hW S hM hR q) x)
        (GC_apply hM hR hme heM U hq (hmul (hW S hM hR q) (Dd b' U ν μ'))))
    simp only [e]
    exact h1

set_option maxHeartbeats 12800000 in
/-- **`thm:walks`(iv), `𝒟G'_ω𝒟'` in the block `L²` norms, `|ω| = 0`**: the single factor `𝒟F𝒟'`. -/
theorem walks_Gp_L2_DD0 [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧
      ∀ (S : SeqDom) (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
        (heM : e + 1 ≤ S.mM), S.L = L → 3 ≤ S.mM → 2 ≤ e → m0 ≤ m' → 21 * L ≤ S.L ^ (e - m') →
        ∀ (U : Config N (SequenceAverages.N0 S)) (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ 1 / 32 →
          18 * (S.L : ℝ) ^ 2 * (α + α₁) ≤ a →
          (∀ (q : (WalkBridge.toScales S hM hR).Idx), (WalkBridge.toDomains S hM hR).InD q →
            SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 5) U α α₁) →
          ∀ {C1 : ℝ}, 0 ≤ C1 → (∀ x y, |prof x - prof y| ≤ C1 * |x - y|) →
            ∀ (b : Bool) (ρ : Fin 4) (b' : Bool) (ν : Fin 4) (q₀ : (WalkBridge.toScales S hM hR).Idx)
              (μ : Site (SequenceAverages.N0 S) → Mat) (y : Bp S) (Dω : Bp S → ℝ),
              (∀ y' ∈ ptsB hM hR q₀, Dω y' ≤ S.dF y.1 y'.1) →
              nrm2 S (Dd b U ρ (walkTerm (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q₀ []
                  (Dd b' U ν μ))) y ≤
                Csc S N * Real.exp (2 * dsf0 S) * Real.exp (dsf0 S * (S.L + 2)) * KDFD S C1 *
                  ∑ y' ∈ ptsB hM hR q₀, Real.exp (-(dsf0 S / 2 * Dω y')) * nrm2 S μ y' := by
  obtain ⟨m0, hm0, a, KoW, CW', ha, hcube⟩ := cube_fine_ops_U G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, ?_⟩
  intro S hM hR e m' hme heM hSL hM3 he hm hRe U α α₁ hα hα₁ hsum hsa hsmall C1 hC10 hC1 b ρ b' ν q₀ μ y Dω hD
  have data := fun (q : (WalkBridge.toScales S hM hR).Idx) (hq : (WalkBridge.toDomains S hM hR).InD q) =>
    hcube S hM hR hme heM (r := 0) hq (by norm_num) he hSL hm hRe U α α₁ hα hα₁ hsum hsa (hsmall q hq)
  have hδ0 := dsf0_pos S
  have hCs : (0 : ℝ) ≤ Csc S N := by unfold Csc; positivity
  have hC3 : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
  have hKF : 0 ≤ KFD2 S C1 := by unfold KFD2; positivity
  have hKD : 0 ≤ KDFD S C1 := by unfold KDFD; positivity
  have hK : 0 ≤ Csc S N * Real.exp (2 * dsf0 S) * Real.exp (dsf0 S * (S.L + 2)) * KDFD S C1 := by positivity
  rw [walkTerm_apply]
  show nrm2 S (Dd b U ρ (Ffac (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q₀ (Dd b' U ν μ))) y ≤ _
  by_cases hy : y ∈ ptsB hM hR q₀
  · have hyQ : y.1 ∈ ptsQ hM hR (q := q₀) := (mem_ptsB hM hR).1 hy
    have hq := InD_of_ptsQ hM hR hyQ
    obtain ⟨B, u, huG, -, -, -, hGp, H, -, -, hbond⟩ := data q₀ hq
    have hu : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
      fun x => G.unitary _ (huG x)
    have h1 := units_iv_DFD hM hR hq hme heM hM3 U B u hu H hGp hbond hC10 hC1 b ρ b' ν hyQ μ (nuB μ)
      (nuB_nonneg μ) (fun z hz => nuB_ge hM hR μ z hz)
    rw [sum_nuB hM hR μ (fun z => Real.exp (-(dsf0 (cubeLoc hM hR hme heM (r := 0) hq).toSeqDom * S.dF y.1 z)))] at h1
    have e1 : nrm2 S (Dd b U ρ (Ffac (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q₀ (Dd b' U ν μ))) y =
        Real.sqrt (∑ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y.1) y.1,
          hs2 (Dd b U ρ (FU hM hR hq hme heM U (Dd b' U ν μ)) x)) := by
      unfold nrm2
      rw [Ffac_eq_FU hM hR hme heM U hq (Dd b' U ν μ)]
    rw [e1]
    refine h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z hz => ?_) hK)
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (nrm2_nonneg S μ z)
    have h0 : (0 : ℝ) ≤ S.dF y.1 z.1 := ENNReal.toReal_nonneg
    have := hD z hz
    show -(dsf0 S * S.dF y.1 z.1) ≤ -(dsf0 S / 2 * Dω z)
    have h2 := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ dsf0 S / 2)
    nlinarith
  · have h0 : nrmB S (Dd b U ρ (Ffac (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q₀ (Dd b' U ν μ))) y = 0 := by
      cases b
      · rw [Dd_false]; exact (DF_vanish hM hR hme heM U q₀ (Dd b' U ν μ) hy ρ).2.1
      · rw [Dd_true]; exact (DF_vanish hM hR hme heM U q₀ (Dd b' U ν μ) hy ρ).1
    have hz : nrm2 S (Dd b U ρ (Ffac (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q₀ (Dd b' U ν μ))) y = 0 :=
      nrm2_eq_zero S _ y fun x hx => by
        have := norm_le_nrmB (Dd b U ρ (Ffac (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q₀
          (Dd b' U ν μ))) y hx
        rw [h0] at this
        exact norm_le_zero_iff.1 this
    rw [hz]
    exact mul_nonneg hK (Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (nrm2_nonneg S μ z))

end WalkLocal
end CoreLean

end
