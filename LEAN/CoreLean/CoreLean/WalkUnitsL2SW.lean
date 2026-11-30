/-
`lem:walk-units`(iv) for `g𝒟Fλ` and `gF𝒟λ`, differences of either kind, on the blocks of the given sequence
(BALABAN_CORE.tex), from the frame bounds `L2_DF`, `L2_FD_fw`, `L2_FD_bw` by `S_level_L2` and `units_i_gauge`.

* `Dd_congr_at`: the value at `w` depends on the argument at `w`, `w + sh`;
* `KDF2b`, `KFD2`: the constants (the factor `a_{j(y)}` apart);
* `units_iv_DFbw`, `units_iv_DFb`: `‖𝒟Fμ‖_{2,Δ(y)} ≤ Σ_z C_*e^{4δ}K_{DF}a_{j(y)}e^{-δd(y, z)}ν_z`;
* `units_iv_FDfw`, `units_iv_FDbw`, `units_iv_FDb`: `‖F𝒟μ‖_{2,Δ(y)} ≤ Σ_z C_*e^{2δ}e^{δ(L+2)}K_{FD}a_{j(y)}e^{-δd(y, z)}ν_z`.
-/
import CoreLean.WalkUnitsL2G
import CoreLean.WalkUnitsL2ED

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity WalksG

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section DdM

variable {n : ℕ} [NeZero n]

/-- The value of `Dd b U κ l` at `w` depends on `l` at `w` and `w + sh b κ` only. -/
lemma Dd_congr_at (b : Bool) (U : Config N n) (κ : Fin 4) {l l' : Site n → Mat} {w : Site n}
    (h0 : l w = l' w) (h1 : l (w + sh b κ) = l' (w + sh b κ)) : Dd b U κ l w = Dd b U κ l' w := by
  cases b
  · have e : w + sh (n := n) false κ = w - unit n κ := by simp only [sh]; simp [sub_eq_add_neg]
    rw [e] at h1
    rw [Dd_false, Dd_false]
    simp only [Dbw, h0, h1]
  · have e : w + sh (n := n) true κ = w + unit n κ := by simp only [sh]; simp
    rw [e] at h1
    rw [Dd_true, Dd_true]
    simp only [Dfw, h0, h1]

/-- `w + sh b κ` is a neighbour of `w`. -/
lemma dinf_sh_le (b : Bool) (κ : Fin 4) (w : Site n) : Blocks.dinf (w + sh b κ) w ≤ 1 := by
  cases b
  · have e : w + sh (n := n) false κ = w - unit n κ := by simp only [sh]; simp [sub_eq_add_neg]
    rw [e]; exact dinf_sub_unit w κ
  · have e : w + sh (n := n) true κ = w + unit n κ := by simp only [sh]; simp
    rw [e]; exact dinf_add_unit w κ

end DdM

/-- The constant of `𝒟∘F` (either kind) in the block `L²` norms, without the factor `a_{j(y)}`. -/
def KDF2b (S : SeqDom) (C1 : ℝ) : ℝ := 12 * (S.L : ℝ) ^ 3 + (776 * max C1 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM

/-- The constant of `F∘𝒟` (either kind) in the block `L²` norms, without the factor `a_{j(y)}`. -/
def KFD2 (S : SeqDom) (C1 : ℝ) : ℝ := 4 * (1 + (S.L : ℝ) ^ 2 * ((776 * max C1 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM))

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

set_option maxHeartbeats 12800000 in
/-- **`lem:walk-units`(iv), `D^*F` on the blocks of the given sequence.** -/
theorem units_iv_DFbw [NeZero N] (hM3 : 3 ≤ S.mM) (U : Config N (SequenceAverages.N0 S))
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
    Real.sqrt (∑ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, hs2 (Dbw 1 U ρ (FU hM hR hq hme heM U μ) x)) ≤
      ∑ z ∈ ptsQ hM hR (q := q), (Csc (cubeT hM hR hq hme heM) N * Real.exp (2 * δ) * Real.exp (2 * δ) *
          KDF2b S C1 * (S.L : ℝ) ^ (S.toDomSeq).sc y) * (Real.exp (-(δ * S.dF y z)) * ν z) := by
  classical
  set T := cubeT hM hR hq hme heM
  set ΩD := cubeD (S := S) hM hR hq hme heM
  set V := cfgX (truncD T ΩD B)
  set h := hW S hM hR q
  set m1 := mh1 hM hR (q := q) C1
  set FV : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat) := FL T V (Wf T V) ΩD h
  have hδ := H.hδ0
  have hh1 : ∀ z, |h z| ≤ 1 := hW_abs_le hM hR hq
  have hm1 : ∀ μ z, |h (z + unit _ μ) - h z| ≤ m1 ∧ |h (z - unit _ μ) - h z| ≤ m1 := fun μ z =>
    hW_first hM hR hC10 hC1 q z μ
  have hm10 : 0 ≤ m1 := (abs_nonneg _).trans (hm1 0 y).1
  have hCs : (0 : ℝ) ≤ Csc T N := by unfold Csc; positivity
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast (show 1 ≤ S.L by have := S.three_le_L; omega)
  have hC3 : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
  have hhD : ∀ z, h z ≠ 0 → z ∈ ΩD := fun z hz => hW_mem_cubeD hM hR hq hme heM hz
  have hyS : y ∈ detB S.toDomSeq := (Finset.mem_filter.1 hy).1
  obtain ⟨hyT, hscy⟩ := ptsQ_T hM hR hq hme heM hM3 hy
  have hKD : 0 ≤ KDF2b S C1 := by unfold KDF2b; positivity
  have hK : 0 ≤ Csc T N * Real.exp (2 * δ) * Real.exp (2 * δ) * KDF2b S C1 * (S.L : ℝ) ^ (S.toDomSeq).sc y := by
    positivity
  refine S_level_L2 hM hR hq hme heM u hu (DbwM U ρ ∘ₗ FU hM hR hq hme heM U) (DbwM V ρ ∘ₗ FV) hK hδ.le
    (fun μ' x hx => ?_) (fun x _ l l' hll => ?_) (fun z hz l hl => ?_) μ ν hν0 hν
  · -- the gauge transformation
    have hbx : bc S.toDomSeq x = y := bc_of_mem_blk S.toDomSeq hyS hx
    have hxD : x ∈ ΩD := ptsQ_mem_cubeD hM hR hq hme heM hM3 hy hbx
    have hg := units_i_gauge (T := T) ΩD U V u hu hGp hbond h hhD hxD μ' ρ
    show hs2 (DbwM U ρ (FU hM hR hq hme heM U μ') x) =
      hs2 (DbwM V ρ (FV (SFCov.AdL0 T (fun z => (u z)⁻¹) μ')) x)
    rw [← hs_sq, ← hs_sq]
    exact congrArg (· ^ 2) hg.2.1
  · -- the locality
    have hm : hmul h l = hmul h l' := by
      funext z
      by_cases hz : h z = 0
      · simp only [hmul, hz, Complex.ofReal_zero, zero_smul]
      · simp only [hmul, hll z ⟨z, by rw [dinf_self'' S z]; omega, hz⟩]
    show Dbw 1 V ρ (FV l) x = Dbw 1 V ρ (FV l') x
    exact congrArg (fun w => Dbw 1 V ρ (hmul h (Gp' T.toDomSeq V (Wf T V) ΩD w)) x) hm
  · -- the frame bound
    obtain ⟨hzT, hscz⟩ := ptsQ_T hM hR hq hme heM hM3 hz
    have hsz := ptsQ_scale hM hR hq hM3 hz
    have hlT : ∀ x', x' ∉ Blk T.toDomSeq (T.toDomSeq.sc z) z → l x' = 0 := fun x' hx' => by
      rw [hscz] at hx'; exact hl x' hx'
    have hgs : ∀ x, x ∉ Blk T.toDomSeq (T.toDomSeq.sc y) y → indB S.toDomSeq y x = 0 := fun x hx => by
      rw [hscy] at hx; simp only [indB]; exact if_neg hx
    have hgb : ∀ x, |indB S.toDomSeq y x| ≤ 1 := fun x => by simp only [indB]; split_ifs <;> simp
    have hb := L2_DF H h hh1 hm1 false ρ hyT hzT (indB S.toDomSeq y) zero_le_one hgs hgb hlT
    rw [Dd_false] at hb
    rw [hscy, hscz] at hb
    have hsy := ptsQ_scale hM hR hq hM3 hy
    refine le_trans (le_of_eq (congrArg Real.sqrt
      (hmul_indB S.toDomSeq y ((DbwM V ρ ∘ₗ FV) l)).symm)) ?_
    refine hb.trans ?_
    set jy := (S.toDomSeq).sc y
    set jz := (S.toDomSeq).sc z
    have hm1z : m1 * (S.L : ℝ) ^ jz ≤ (776 * max C1 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM :=
      mh1_le hM hR q C1 hsz.2
    have hpz : (S.L : ℝ) ^ jz ≤ (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ jy := by
      rw [← pow_add]; exact pow_le_pow_right₀ hL1 (by omega)
    have hpy : (0 : ℝ) ≤ (S.L : ℝ) ^ jy := by positivity
    have hC : (12 * T.L + m1 * (S.L : ℝ) ^ jy) * (S.L : ℝ) ^ jz ≤ KDF2b S C1 * (S.L : ℝ) ^ jy := by
      unfold KDF2b
      have h1 : 12 * (S.L : ℝ) * (S.L : ℝ) ^ jz ≤ 12 * (S.L : ℝ) ^ 3 * (S.L : ℝ) ^ jy := by
        have := mul_le_mul_of_nonneg_left hpz (by positivity : (0 : ℝ) ≤ 12 * S.L)
        nlinarith
      have h2 := mul_le_mul_of_nonneg_left hm1z hpy
      show (12 * (S.L : ℝ) + m1 * (S.L : ℝ) ^ jy) * (S.L : ℝ) ^ jz ≤ _
      nlinarith
    have hX : 0 ≤ Real.exp (2 * δ) * Real.exp (-(δ * T.dF y z)) * 1 * (Csc T N * Real.exp (2 * δ)) *
        Real.sqrt (∑ x, hs2 (l x)) := by positivity
    calc (12 * T.L + m1 * (S.L : ℝ) ^ jy) * (Real.exp (2 * δ) * Real.exp (-(δ * T.dF y z)) * 1) *
          (Csc T N * Real.exp (2 * δ) * ((S.L : ℝ) ^ jz * Real.sqrt (∑ x, hs2 (l x))))
        = ((12 * T.L + m1 * (S.L : ℝ) ^ jy) * (S.L : ℝ) ^ jz) *
            (Real.exp (2 * δ) * Real.exp (-(δ * T.dF y z)) * 1 * (Csc T N * Real.exp (2 * δ)) *
              Real.sqrt (∑ x, hs2 (l x))) := by ring
      _ ≤ (KDF2b S C1 * (S.L : ℝ) ^ jy) *
            (Real.exp (2 * δ) * Real.exp (-(δ * T.dF y z)) * 1 * (Csc T N * Real.exp (2 * δ)) *
              Real.sqrt (∑ x, hs2 (l x))) := mul_le_mul_of_nonneg_right hC hX
      _ = _ := by ring

set_option maxHeartbeats 12800000 in
/-- **`lem:walk-units`(iv), `FD` on the blocks of the given sequence.** -/
theorem units_iv_FDfw [NeZero N] (hM3 : 3 ≤ S.mM) (U : Config N (SequenceAverages.N0 S))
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
    Real.sqrt (∑ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, hs2 (FU hM hR hq hme heM U (Dfw 1 U ρ μ) x)) ≤
      ∑ z ∈ ptsQ hM hR (q := q), (Csc (cubeT hM hR hq hme heM) N * Real.exp (2 * δ) * Real.exp (δ * (S.L + 2)) *
          KFD2 S C1 * (S.L : ℝ) ^ (S.toDomSeq).sc y) * (Real.exp (-(δ * S.dF y z)) * ν z) := by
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
  have hKF : 0 ≤ KFD2 S C1 := by unfold KFD2; positivity
  have hK : 0 ≤ Csc T N * Real.exp (2 * δ) * Real.exp (δ * (S.L + 2)) * KFD2 S C1 * (S.L : ℝ) ^ (S.toDomSeq).sc y := by
    positivity
  refine S_level_L2 hM hR hq hme heM u hu (FU hM hR hq hme heM U ∘ₗ DfwM U ρ) (FV ∘ₗ DfwM V ρ) hK hδ.le
    (fun μ' x hx => ?_) (fun x _ l l' hll => ?_) (fun z hz l hl => ?_) μ ν hν0 hν
  · -- the gauge transformation
    have hbx : bc S.toDomSeq x = y := bc_of_mem_blk S.toDomSeq hyS hx
    have hxD : x ∈ ΩD := ptsQ_mem_cubeD hM hR hq hme heM hM3 hy hbx
    have hg := units_i_gauge (T := T) ΩD U V u hu hGp hbond h hhD hxD μ' ρ
    show hs2 (FU hM hR hq hme heM U (DfwM U ρ μ') x) =
      hs2 (FV (DfwM V ρ (SFCov.AdL0 T (fun z => (u z)⁻¹) μ')) x)
    rw [← hs_sq, ← hs_sq]
    exact congrArg (· ^ 2) hg.2.2.1
  · -- the locality
    have hm : hmul h (Dfw 1 V ρ l) = hmul h (Dfw 1 V ρ l') := by
      funext z
      by_cases hz : h z = 0
      · simp only [hmul, hz, Complex.ofReal_zero, zero_smul]
      · have h0 : l z = l' z := hll z ⟨z, by rw [dinf_self'' S z]; omega, hz⟩
        have h1 : l (z + sh true ρ) = l' (z + sh true ρ) := hll _ ⟨z, dinf_sh_le true ρ z, hz⟩
        have this : Dfw 1 V ρ l z = Dfw 1 V ρ l' z := Dd_congr_at true V ρ h0 h1
        simp only [hmul]
        exact congrArg (fun M => ((h z : ℝ) : ℂ) • M) this
    show FV (Dfw 1 V ρ l) x = FV (Dfw 1 V ρ l') x
    exact congrArg (fun w => hmul h (Gp' T.toDomSeq V (Wf T V) ΩD w) x) hm
  · -- the frame bound
    obtain ⟨hzT, hscz⟩ := ptsQ_T hM hR hq hme heM hM3 hz
    have hsz := ptsQ_scale hM hR hq hM3 hz
    have hlT : ∀ x', x' ∉ Blk T.toDomSeq (T.toDomSeq.sc z) z → l x' = 0 := fun x' hx' => by
      rw [hscz] at hx'; exact hl x' hx'
    have hgs : ∀ x, x ∉ Blk T.toDomSeq (T.toDomSeq.sc y) y → indB S.toDomSeq y x = 0 := fun x hx => by
      rw [hscy] at hx; simp only [indB]; exact if_neg hx
    have hgb : ∀ x, |indB S.toDomSeq y x| ≤ 1 := fun x => by simp only [indB]; split_ifs <;> simp
    have hb : Real.sqrt (∑ x, hs2 (hmul (indB S.toDomSeq y) (FL T V (Wf T V) ΩD h (Dfw 1 V ρ l)) x)) ≤
        (T.L : ℝ) ^ (T.toDomSeq).sc y * Real.exp (2 * δ) *
          (Real.exp (δ * (T.L + 2)) * Real.exp (-(δ * T.dF y z))) * 1 *
          (4 * Csc T N * ((1 + (T.L : ℝ) ^ 2 * m1 * (T.L : ℝ) ^ (T.toDomSeq).sc z) * Real.sqrt (∑ x, hs2 (l x)))) := by
      exact L2_FD_fw H h hh1 ρ hm1 hyT hzT (indB S.toDomSeq y) zero_le_one hgs hgb hlT
    rw [hscy, hscz] at hb
    refine le_trans (le_of_eq (congrArg Real.sqrt
      (hmul_indB S.toDomSeq y ((FV ∘ₗ DfwM V ρ) l)).symm)) ?_
    refine hb.trans ?_
    set jy := (S.toDomSeq).sc y
    set jz := (S.toDomSeq).sc z
    have hm1z : m1 * (S.L : ℝ) ^ jz ≤ (776 * max C1 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM :=
      mh1_le hM hR q C1 hsz.2
    have hC : 4 * (1 + (S.L : ℝ) ^ 2 * m1 * (S.L : ℝ) ^ jz) ≤ KFD2 S C1 := by
      unfold KFD2
      have := mul_le_mul_of_nonneg_left hm1z (by positivity : (0 : ℝ) ≤ (S.L : ℝ) ^ 2)
      nlinarith
    have hX : 0 ≤ (S.L : ℝ) ^ jy * Real.exp (2 * δ) * (Real.exp (δ * (S.L + 2)) * Real.exp (-(δ * T.dF y z))) *
        Csc T N * Real.sqrt (∑ x, hs2 (l x)) := by positivity
    calc (T.L : ℝ) ^ jy * Real.exp (2 * δ) * (Real.exp (δ * (T.L + 2)) * Real.exp (-(δ * T.dF y z))) * 1 *
          (4 * Csc T N * ((1 + (T.L : ℝ) ^ 2 * m1 * (T.L : ℝ) ^ jz) * Real.sqrt (∑ x, hs2 (l x))))
        = (4 * (1 + (S.L : ℝ) ^ 2 * m1 * (S.L : ℝ) ^ jz)) *
            ((S.L : ℝ) ^ jy * Real.exp (2 * δ) * (Real.exp (δ * (S.L + 2)) * Real.exp (-(δ * T.dF y z))) *
              Csc T N * Real.sqrt (∑ x, hs2 (l x))) := by ring
      _ ≤ KFD2 S C1 * ((S.L : ℝ) ^ jy * Real.exp (2 * δ) * (Real.exp (δ * (S.L + 2)) *
            Real.exp (-(δ * T.dF y z))) * Csc T N * Real.sqrt (∑ x, hs2 (l x))) := mul_le_mul_of_nonneg_right hC hX
      _ = _ := by ring
set_option maxHeartbeats 12800000 in
/-- **`lem:walk-units`(iv), `FD^*` on the blocks of the given sequence.** -/
theorem units_iv_FDbw [NeZero N] (hM3 : 3 ≤ S.mM) (U : Config N (SequenceAverages.N0 S))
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
    Real.sqrt (∑ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, hs2 (FU hM hR hq hme heM U (Dbw 1 U ρ μ) x)) ≤
      ∑ z ∈ ptsQ hM hR (q := q), (Csc (cubeT hM hR hq hme heM) N * Real.exp (2 * δ) * Real.exp (δ * (S.L + 2)) *
          KFD2 S C1 * (S.L : ℝ) ^ (S.toDomSeq).sc y) * (Real.exp (-(δ * S.dF y z)) * ν z) := by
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
  have hKF : 0 ≤ KFD2 S C1 := by unfold KFD2; positivity
  have hK : 0 ≤ Csc T N * Real.exp (2 * δ) * Real.exp (δ * (S.L + 2)) * KFD2 S C1 * (S.L : ℝ) ^ (S.toDomSeq).sc y := by
    positivity
  refine S_level_L2 hM hR hq hme heM u hu (FU hM hR hq hme heM U ∘ₗ DbwM U ρ) (FV ∘ₗ DbwM V ρ) hK hδ.le
    (fun μ' x hx => ?_) (fun x _ l l' hll => ?_) (fun z hz l hl => ?_) μ ν hν0 hν
  · -- the gauge transformation
    have hbx : bc S.toDomSeq x = y := bc_of_mem_blk S.toDomSeq hyS hx
    have hxD : x ∈ ΩD := ptsQ_mem_cubeD hM hR hq hme heM hM3 hy hbx
    have hg := units_i_gauge (T := T) ΩD U V u hu hGp hbond h hhD hxD μ' ρ
    show hs2 (FU hM hR hq hme heM U (DbwM U ρ μ') x) =
      hs2 (FV (DbwM V ρ (SFCov.AdL0 T (fun z => (u z)⁻¹) μ')) x)
    rw [← hs_sq, ← hs_sq]
    exact congrArg (· ^ 2) hg.2.2.2.1
  · -- the locality
    have hm : hmul h (Dbw 1 V ρ l) = hmul h (Dbw 1 V ρ l') := by
      funext z
      by_cases hz : h z = 0
      · simp only [hmul, hz, Complex.ofReal_zero, zero_smul]
      · have h0 : l z = l' z := hll z ⟨z, by rw [dinf_self'' S z]; omega, hz⟩
        have h1 : l (z + sh false ρ) = l' (z + sh false ρ) := hll _ ⟨z, dinf_sh_le false ρ z, hz⟩
        have this : Dbw 1 V ρ l z = Dbw 1 V ρ l' z := Dd_congr_at false V ρ h0 h1
        simp only [hmul]
        exact congrArg (fun M => ((h z : ℝ) : ℂ) • M) this
    show FV (Dbw 1 V ρ l) x = FV (Dbw 1 V ρ l') x
    exact congrArg (fun w => hmul h (Gp' T.toDomSeq V (Wf T V) ΩD w) x) hm
  · -- the frame bound
    obtain ⟨hzT, hscz⟩ := ptsQ_T hM hR hq hme heM hM3 hz
    have hsz := ptsQ_scale hM hR hq hM3 hz
    have hlT : ∀ x', x' ∉ Blk T.toDomSeq (T.toDomSeq.sc z) z → l x' = 0 := fun x' hx' => by
      rw [hscz] at hx'; exact hl x' hx'
    have hgs : ∀ x, x ∉ Blk T.toDomSeq (T.toDomSeq.sc y) y → indB S.toDomSeq y x = 0 := fun x hx => by
      rw [hscy] at hx; simp only [indB]; exact if_neg hx
    have hgb : ∀ x, |indB S.toDomSeq y x| ≤ 1 := fun x => by simp only [indB]; split_ifs <;> simp
    have hb : Real.sqrt (∑ x, hs2 (hmul (indB S.toDomSeq y) (FL T V (Wf T V) ΩD h (Dbw 1 V ρ l)) x)) ≤
        (T.L : ℝ) ^ (T.toDomSeq).sc y * Real.exp (2 * δ) *
          (Real.exp (δ * (T.L + 2)) * Real.exp (-(δ * T.dF y z))) * 1 *
          (4 * Csc T N * ((1 + (T.L : ℝ) ^ 2 * m1 * (T.L : ℝ) ^ (T.toDomSeq).sc z) * Real.sqrt (∑ x, hs2 (l x)))) := by
      exact L2_FD_bw H h hh1 ρ hm1 hyT hzT (indB S.toDomSeq y) zero_le_one hgs hgb hlT
    rw [hscy, hscz] at hb
    refine le_trans (le_of_eq (congrArg Real.sqrt
      (hmul_indB S.toDomSeq y ((FV ∘ₗ DbwM V ρ) l)).symm)) ?_
    refine hb.trans ?_
    set jy := (S.toDomSeq).sc y
    set jz := (S.toDomSeq).sc z
    have hm1z : m1 * (S.L : ℝ) ^ jz ≤ (776 * max C1 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM :=
      mh1_le hM hR q C1 hsz.2
    have hC : 4 * (1 + (S.L : ℝ) ^ 2 * m1 * (S.L : ℝ) ^ jz) ≤ KFD2 S C1 := by
      unfold KFD2
      have := mul_le_mul_of_nonneg_left hm1z (by positivity : (0 : ℝ) ≤ (S.L : ℝ) ^ 2)
      nlinarith
    have hX : 0 ≤ (S.L : ℝ) ^ jy * Real.exp (2 * δ) * (Real.exp (δ * (S.L + 2)) * Real.exp (-(δ * T.dF y z))) *
        Csc T N * Real.sqrt (∑ x, hs2 (l x)) := by positivity
    calc (T.L : ℝ) ^ jy * Real.exp (2 * δ) * (Real.exp (δ * (T.L + 2)) * Real.exp (-(δ * T.dF y z))) * 1 *
          (4 * Csc T N * ((1 + (T.L : ℝ) ^ 2 * m1 * (T.L : ℝ) ^ jz) * Real.sqrt (∑ x, hs2 (l x))))
        = (4 * (1 + (S.L : ℝ) ^ 2 * m1 * (S.L : ℝ) ^ jz)) *
            ((S.L : ℝ) ^ jy * Real.exp (2 * δ) * (Real.exp (δ * (S.L + 2)) * Real.exp (-(δ * T.dF y z))) *
              Csc T N * Real.sqrt (∑ x, hs2 (l x))) := by ring
      _ ≤ KFD2 S C1 * ((S.L : ℝ) ^ jy * Real.exp (2 * δ) * (Real.exp (δ * (S.L + 2)) *
            Real.exp (-(δ * T.dF y z))) * Csc T N * Real.sqrt (∑ x, hs2 (l x))) := mul_le_mul_of_nonneg_right hC hX
      _ = _ := by ring


/-- **`lem:walk-units`(iv), `𝒟F` on the blocks of the given sequence**, either kind. -/
theorem units_iv_DFb [NeZero N] (hM3 : 3 ≤ S.mM) (U : Config N (SequenceAverages.N0 S))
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
    {C1 : ℝ} (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (b : Bool) (ρ : Fin 4)
    {y : Site (SequenceAverages.N0 S)} (hy : y ∈ ptsQ hM hR (q := q))
    (μ : Site (SequenceAverages.N0 S) → Mat) (ν : Site (SequenceAverages.N0 S) → ℝ) (hν0 : ∀ z, 0 ≤ ν z)
    (hν : ∀ z ∈ ptsQ hM hR (q := q),
      Real.sqrt (∑ x' ∈ Blk S.toDomSeq ((S.toDomSeq).sc z) z, hs2 (μ x')) ≤ ν z) :
    Real.sqrt (∑ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, hs2 (Dd b U ρ (FU hM hR hq hme heM U μ) x)) ≤
      ∑ z ∈ ptsQ hM hR (q := q), (Csc (cubeT hM hR hq hme heM) N * Real.exp (2 * δ) * Real.exp (2 * δ) *
          KDF2b S C1 * (S.L : ℝ) ^ (S.toDomSeq).sc y) * (Real.exp (-(δ * S.dF y z)) * ν z) := by
  cases b
  · rw [Dd_false]; exact units_iv_DFbw hM hR hq hme heM hM3 U B u hu H hGp hbond hC10 hC1 ρ hy μ ν hν0 hν
  · rw [Dd_true]
    refine (units_iv_DF hM hR hq hme heM hM3 U B u hu H hGp hbond hC10 hC1 ρ hy μ ν hν0 hν).trans ?_
    refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Real.exp_pos _).le (hν0 z))
    have hCs : (0 : ℝ) ≤ Csc (cubeT hM hR hq hme heM) N := by unfold Csc; positivity
    have hk : KDF2 S C1 ≤ KDF2b S C1 := by
      unfold KDF2 KDF2b; have : (0 : ℝ) ≤ (S.L : ℝ) ^ 3 := by positivity
      linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by positivity)) (by positivity)

/-- **`lem:walk-units`(iv), `F𝒟` on the blocks of the given sequence**, either kind. -/
theorem units_iv_FDb [NeZero N] (hM3 : 3 ≤ S.mM) (U : Config N (SequenceAverages.N0 S))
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
    {C1 : ℝ} (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (b : Bool) (ρ : Fin 4)
    {y : Site (SequenceAverages.N0 S)} (hy : y ∈ ptsQ hM hR (q := q))
    (μ : Site (SequenceAverages.N0 S) → Mat) (ν : Site (SequenceAverages.N0 S) → ℝ) (hν0 : ∀ z, 0 ≤ ν z)
    (hν : ∀ z ∈ ptsQ hM hR (q := q),
      Real.sqrt (∑ x' ∈ Blk S.toDomSeq ((S.toDomSeq).sc z) z, hs2 (μ x')) ≤ ν z) :
    Real.sqrt (∑ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, hs2 (FU hM hR hq hme heM U (Dd b U ρ μ) x)) ≤
      ∑ z ∈ ptsQ hM hR (q := q), (Csc (cubeT hM hR hq hme heM) N * Real.exp (2 * δ) * Real.exp (δ * (S.L + 2)) *
          KFD2 S C1 * (S.L : ℝ) ^ (S.toDomSeq).sc y) * (Real.exp (-(δ * S.dF y z)) * ν z) := by
  cases b
  · rw [Dd_false]; exact units_iv_FDbw hM hR hq hme heM hM3 U B u hu H hGp hbond hC10 hC1 ρ hy μ ν hν0 hν
  · rw [Dd_true]; exact units_iv_FDfw hM hR hq hme heM hM3 U B u hu H hGp hbond hC10 hC1 ρ hy μ ν hν0 hν

end WalkLocal
end CoreLean

end
