/-
`lem:walk-units`(iv) for `gD_{𝐔,ρ}Fλ` on the blocks of the given sequence, and thm:walks(iv) for `D_{𝐔,ρ}G'_ω` in the
block `L²` norms (BALABAN_CORE.tex): the first factor `D∘F` with `L2_DF_fw`, `S_level_L2`, `units_i_gauge`, the factors
`E` as in `walks_Gp_L2`.

* `units_iv_DF`: `‖D_{𝐔,ρ}Fμ‖_{2,Δ(y)} ≤ Σ_z C_*e^{4δ}(3L³ + K₁L^{1-m_M})a_{j(y)}e^{-δd(y, z)}ν_z`;
* `walks_Gp_L2_D`: the bound of `D_{𝐔,ρ}G'_ωμ` in the block `L²` norms.
-/
import CoreLean.WalkUnitsL2T

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity WalksG

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The constant of `D∘F` in the block `L²` norms, without the factor `a_{j(y)}`. -/
def KDF2 (S : SeqDom) (C1 : ℝ) : ℝ := 3 * (S.L : ℝ) ^ 3 + (776 * max C1 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

set_option maxHeartbeats 12800000 in
/-- **`lem:walk-units`(iv), `D_{𝐔,ρ}F` on the blocks of the given sequence.** -/
theorem units_iv_DF [NeZero N] (hM3 : 3 ≤ S.mM) (U : Config N (SequenceAverages.N0 S))
    (B : Fin 4 → Site (SequenceAverages.N0 S) → Mat) (u : Site (SequenceAverages.N0 S) → GLN)
    (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) {α₁ η δ : ℝ}
    (H : ScalarHyp (cubeT hM hR hq hme heM) (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B) α₁
      (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))) η
      (cubeD (S := S) hM hR hq hme heM) δ)
    (hGp : Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) =
      SFCov.AdL0 (cubeT hM hR hq hme heM) u *
        Gp' (cubeT hM hR hq hme heM).toDomSeq (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))
          (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)))
          (cubeD (S := S) hM hR hq hme heM) * SFCov.AdL0 (cubeT hM hR hq hme heM) (fun x => (u x)⁻¹))
    (hbond : ∀ μ z, z ∈ nearD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) →
      U μ z = (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u μ z)
    {C1 : ℝ} (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (ρ : Fin 4)
    {y : Site (SequenceAverages.N0 S)} (hy : y ∈ ptsQ hM hR (q := q))
    (μ : Site (SequenceAverages.N0 S) → Mat) (ν : Site (SequenceAverages.N0 S) → ℝ) (hν0 : ∀ z, 0 ≤ ν z)
    (hν : ∀ z ∈ ptsQ hM hR (q := q),
      Real.sqrt (∑ x' ∈ Blk S.toDomSeq ((S.toDomSeq).sc z) z, hs2 (μ x')) ≤ ν z) :
    Real.sqrt (∑ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, hs2 (Dfw 1 U ρ (FU hM hR hq hme heM U μ) x)) ≤
      ∑ z ∈ ptsQ hM hR (q := q), (Csc (cubeT hM hR hq hme heM) N * Real.exp (2 * δ) * Real.exp (2 * δ) *
          KDF2 S C1 * (S.L : ℝ) ^ (S.toDomSeq).sc y) * (Real.exp (-(δ * S.dF y z)) * ν z) := by
  classical
  set T := cubeT hM hR hq hme heM
  set ΩD := cubeD (S := S) hM hR hq hme heM
  set V := cfgX (truncD T ΩD B)
  set h := hW S hM hR q
  set m1 := mh1 hM hR (q := q) C1
  set FV : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat) := FL T V (Wf T V) ΩD h
  have hδ := H.hδ0
  have hh1 : ∀ z, |h z| ≤ 1 := hW_abs_le hM hR hq
  have hm1 : ∀ z, |h (z + unit _ ρ) - h z| ≤ m1 := fun z => (hW_first hM hR hC10 hC1 q z ρ).1
  have hm10 : 0 ≤ m1 := (abs_nonneg _).trans (hm1 y)
  have hCs : (0 : ℝ) ≤ Csc T N := by unfold Csc; positivity
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast (show 1 ≤ S.L by have := S.three_le_L; omega)
  have hC3 : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
  have hhD : ∀ z, h z ≠ 0 → z ∈ ΩD := fun z hz => hW_mem_cubeD hM hR hq hme heM hz
  have hyS : y ∈ detB S.toDomSeq := (Finset.mem_filter.1 hy).1
  obtain ⟨hyT, hscy⟩ := ptsQ_T hM hR hq hme heM hM3 hy
  have hsy := ptsQ_scale hM hR hq hM3 hy
  have hKD : 0 ≤ KDF2 S C1 := by unfold KDF2; positivity
  have hK : 0 ≤ Csc T N * Real.exp (2 * δ) * Real.exp (2 * δ) * KDF2 S C1 * (S.L : ℝ) ^ (S.toDomSeq).sc y := by
    positivity
  refine S_level_L2 hM hR hq hme heM u hu (DfwM U ρ ∘ₗ FU hM hR hq hme heM U) (DfwM V ρ ∘ₗ FV) hK hδ.le
    (fun μ' x hx => ?_) (fun x _ l l' hll => ?_) (fun z hz l hl => ?_) μ ν hν0 hν
  · -- the gauge transformation
    have hbx : bc S.toDomSeq x = y := bc_of_mem_blk S.toDomSeq hyS hx
    have hxD : x ∈ ΩD := ptsQ_mem_cubeD hM hR hq hme heM hM3 hy hbx
    have := (units_i_gauge (T := T) ΩD U V u hu hGp hbond h hhD hxD μ' ρ).1
    show hs2 (Dfw 1 U ρ (FU hM hR hq hme heM U μ') x) =
      hs2 (Dfw 1 V ρ (FV (SFCov.AdL0 T (fun z => (u z)⁻¹) μ')) x)
    rw [← hs_sq, ← hs_sq]
    exact congrArg (· ^ 2) this
  · -- the locality
    have hm : hmul h l = hmul h l' := by
      funext z
      by_cases hz : h z = 0
      · simp only [hmul, hz, Complex.ofReal_zero, zero_smul]
      · simp only [hmul, hll z ⟨z, by rw [dinf_self'' S z]; omega, hz⟩]
    exact congrArg (fun w => Dfw 1 V ρ (hmul h (Gp' T.toDomSeq V (Wf T V) ΩD w)) x) hm
  · -- the frame bound
    obtain ⟨hzT, hscz⟩ := ptsQ_T hM hR hq hme heM hM3 hz
    have hsz := ptsQ_scale hM hR hq hM3 hz
    have hlT : ∀ x', x' ∉ Blk T.toDomSeq (T.toDomSeq.sc z) z → l x' = 0 := fun x' hx' => by
      rw [hscz] at hx'; exact hl x' hx'
    have hgs : ∀ x, x ∉ Blk T.toDomSeq (T.toDomSeq.sc y) y → indB S.toDomSeq y x = 0 := fun x hx => by
      rw [hscy] at hx; simp only [indB]; exact if_neg hx
    have hgb : ∀ x, |indB S.toDomSeq y x| ≤ 1 := fun x => by simp only [indB]; split_ifs <;> simp
    have hb := L2_DF_fw H h hh1 ρ hm1 hyT hzT (indB S.toDomSeq y) zero_le_one hgs hgb hlT
    rw [hscy, hscz] at hb
    refine le_trans (le_of_eq (congrArg Real.sqrt
      (hmul_indB S.toDomSeq y (Dfw 1 V ρ (FV l))).symm)) (hb.trans ?_)
    set jy := (S.toDomSeq).sc y
    set jz := (S.toDomSeq).sc z
    have hm1z : m1 * (S.L : ℝ) ^ jz ≤ (776 * max C1 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM :=
      mh1_le hM hR q C1 hsz.2
    have hpz : (S.L : ℝ) ^ jz ≤ (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ jy := by
      rw [← pow_add]; exact pow_le_pow_right₀ hL1 (by omega)
    have hpy : (0 : ℝ) ≤ (S.L : ℝ) ^ jy := by positivity
    have hC : (3 * T.L + m1 * (S.L : ℝ) ^ jy) * (S.L : ℝ) ^ jz ≤ KDF2 S C1 * (S.L : ℝ) ^ jy := by
      unfold KDF2
      have h1 : 3 * (S.L : ℝ) * (S.L : ℝ) ^ jz ≤ 3 * (S.L : ℝ) ^ 3 * (S.L : ℝ) ^ jy := by
        have := mul_le_mul_of_nonneg_left hpz (by positivity : (0 : ℝ) ≤ 3 * S.L)
        nlinarith
      have h2 := mul_le_mul_of_nonneg_left hm1z hpy
      show (3 * (S.L : ℝ) + m1 * (S.L : ℝ) ^ jy) * (S.L : ℝ) ^ jz ≤ _
      nlinarith
    have hs0 := Real.sqrt_nonneg (∑ x, hs2 (l x))
    have hX : 0 ≤ Real.exp (2 * δ) * Real.exp (-(δ * T.dF y z)) * 1 * (Csc T N * Real.exp (2 * δ)) *
        Real.sqrt (∑ x, hs2 (l x)) := by positivity
    calc (3 * T.L + m1 * (S.L : ℝ) ^ jy) * (Real.exp (2 * δ) * Real.exp (-(δ * T.dF y z)) * 1) *
          (Csc T N * Real.exp (2 * δ) * ((S.L : ℝ) ^ jz * Real.sqrt (∑ x, hs2 (l x))))
        = ((3 * T.L + m1 * (S.L : ℝ) ^ jy) * (S.L : ℝ) ^ jz) *
            (Real.exp (2 * δ) * Real.exp (-(δ * T.dF y z)) * 1 * (Csc T N * Real.exp (2 * δ)) *
              Real.sqrt (∑ x, hs2 (l x))) := by ring
      _ ≤ (KDF2 S C1 * (S.L : ℝ) ^ jy) *
            (Real.exp (2 * δ) * Real.exp (-(δ * T.dF y z)) * 1 * (Csc T N * Real.exp (2 * δ)) *
              Real.sqrt (∑ x, hs2 (l x))) := mul_le_mul_of_nonneg_right hC hX
      _ = _ := by ring

set_option maxHeartbeats 12800000 in
/-- **`thm:walks`(iv), `D_{𝐔,ρ}G'_ω` in the block `L²` norms**: under the hypotheses of `walks_Gp`,
`[D_{𝐔,ρ}G'_ωμ]_y ≤ C_*e^{4δ}K_{DF}a_{j(y)}(C_*e^{4δ}K_E c₁)^{|ω|}Σ_{y'}e^{-(δ/2)d(ω, y, y')}[μ]_{y'}`. -/
theorem walks_Gp_L2_D [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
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
            ∀ (ρ : Fin 4) (q₀ : (WalkBridge.toScales S hM hR).Idx) (l : List (WalkBridge.toScales S hM hR).Idx)
              (μ : Site (SequenceAverages.N0 S) → Mat) (y : Bp S) (Dω : Bp S → ℝ),
              (∀ y' ∈ ptsB hM hR (lastCube q₀ l), IsLow (ptsB hM hR) (fun y z => S.dF y.1 z.1) l y y' (Dω y')) →
              nrm2 S (Dfw 1 U ρ (walkTerm (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q₀ l μ)) y ≤
                Csc S N * Real.exp (2 * dsf0 S) * Real.exp (2 * dsf0 S) * KDF2 S C1 *
                    (S.L : ℝ) ^ (S.toDomSeq).sc y.1 *
                  (Csc S N * Real.exp (2 * dsf0 S) * Real.exp (2 * dsf0 S) * KE2 S C1 C2 N *
                    (S.toContSeq).c1 (7 / 16) (dsf0 S)) ^ l.length *
                  ∑ y' ∈ ptsB hM hR (lastCube q₀ l), Real.exp (-(dsf0 S / 2 * Dω y')) * nrm2 S μ y' := by
  obtain ⟨m0, hm0, a, KoW, CW', ha, hcube⟩ := cube_fine_ops_U G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, ?_⟩
  intro S hM hR e m' hme heM hSL hM3 he hm hRe U α α₁ hα hα₁ hsum hsa hsmall hRM C1 C2 hC10 hC1 hC20 hC2
    ρ q₀ l μ y Dω hD
  have data := fun (q : (WalkBridge.toScales S hM hR).Idx) (hq : (WalkBridge.toDomains S hM hR).InD q) =>
    hcube S hM hR hme heM (r := 0) hq (by norm_num) he hSL hm hRe U α α₁ hα hα₁ hsum hsa (hsmall q hq)
  have hδ0 := dsf0_pos S
  have hCs : (0 : ℝ) ≤ Csc S N := by unfold Csc; positivity
  have hC3 : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
  have hKE : 0 ≤ KE2 S C1 C2 N := by unfold KE2; positivity
  have hKD : 0 ≤ KDF2 S C1 := by unfold KDF2; positivity
  have hb : 0 ≤ Csc S N * Real.exp (2 * dsf0 S) * Real.exp (2 * dsf0 S) * KE2 S C1 C2 N := by positivity
  have hbF : ∀ y : Bp S, 0 ≤ Csc S N * Real.exp (2 * dsf0 S) * Real.exp (2 * dsf0 S) * KDF2 S C1 *
      (S.L : ℝ) ^ (S.toDomSeq).sc y.1 := fun y => by positivity
  have hsm : ∀ x : Bp S, ∑ z : Bp S, Real.exp (-(dsf0 S / 2 * S.dF x.1 z.1)) ≤ (S.toContSeq).c1 (7 / 16) (dsf0 S) :=
    fun x => (Finset.sum_le_sum fun z _ => Real.exp_le_exp.2 (by
      have h0 : (0 : ℝ) ≤ dsf0 S * S.dF x.1 z.1 := mul_nonneg hδ0.le ENNReal.toReal_nonneg
      linarith)).trans (hsum_inst S hRM x)
  rw [walkTerm_apply]
  refine walk_bound (nrm := nrm2 S) (pts := ptsB hM hR) (d := fun y z => S.dF y.1 z.1)
    (fun v y => nrm2_nonneg S v y) (fun y z => ENNReal.toReal_nonneg) hδ0
    (fun q v => Dfw 1 U ρ (Ffac (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q v))
    (Efac (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U)) hbF hb (fun q μ' y' => ?_)
    (fun q μ' y' => ?_) hsm q₀ l μ y Dω hD
  · -- the first factor
    refine ⟨fun hy => nrm2_eq_zero S _ y' fun x hx => ?_, fun hy => ?_⟩
    · have h0 := (DF_vanish hM hR hme heM U q μ' hy ρ).1
      have := norm_le_nrmB (Dfw 1 U ρ (Ffac (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q μ')) y' hx
      rw [h0] at this
      exact norm_le_zero_iff.1 this
    have hyQ : y'.1 ∈ ptsQ hM hR (q := q) := (mem_ptsB hM hR).1 hy
    have hq := InD_of_ptsQ hM hR hyQ
    obtain ⟨B, u, huG, -, -, -, hGp, H, -, -, hbond⟩ := data q hq
    have hu : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
      fun x => G.unitary _ (huG x)
    have h1 := units_iv_DF hM hR hq hme heM hM3 U B u hu H hGp hbond hC10 hC1 ρ hyQ μ' (nuB μ') (nuB_nonneg μ')
      (fun z hz => nuB_ge hM hR μ' z hz)
    rw [sum_nuB hM hR μ' (fun z => Real.exp (-(dsf0 (cubeLoc hM hR hme heM (r := 0) hq).toSeqDom * S.dF y'.1 z)))] at h1
    unfold nrm2
    beta_reduce
    rw [Ffac_eq_FU hM hR hme heM U hq μ']
    exact h1
  · -- the walk factors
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

end WalkLocal
end CoreLean

end
