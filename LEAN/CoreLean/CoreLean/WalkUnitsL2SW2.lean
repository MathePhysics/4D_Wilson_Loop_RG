/-
`lem:walk-units`(iv) for `g𝒟F𝒟'λ` and `gE𝒟'λ`, differences of either kind, on the blocks of the given sequence
(BALABAN_CORE.tex), from `L2_DFD`, `L2_ED` by `S_level_L2`, the gauge transfer (`FL_gauge`, `E_gauge_hs`) and the
transfer of the differences of either kind (`Dd_gauge_at`, `AdInv_Dd`).

* `DdL`: `Dd b U κ` as a linear map;
* `KDFD`, `KED`: the constants;
* `units_iv_DFD`: `‖𝒟F𝒟'μ‖_{2,Δ(y)} ≤ Σ_z C_*e^{2δ}e^{δ(L+2)}K_{DFD}e^{-δd(y, z)}ν_z`;
* `units_iv_ED`: `‖E𝒟'μ‖_{2,Δ(y)} ≤ Σ_z C_*e^{2δ}e^{δ(L+2)}K_{ED}a_{j(y)}^{-1}e^{-δd(y, z)}ν_z`.
-/
import CoreLean.WalkUnitsL2SW

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity WalksG

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section Gen

variable {n : ℕ} [NeZero n]

/-- `Dd b U κ` as a linear map. -/
def DdL (b : Bool) (U : Config N n) (κ : Fin 4) : Module.End ℂ (Site n → Mat) where
  toFun := Dd b U κ
  map_add' v w := Dd_add b U κ v w
  map_smul' c v := by
    cases b
    · funext x
      simp only [Dd_false, Dbw, Pi.smul_apply, Ad_smul, inv_one, one_smul, RingHom.id_apply, smul_sub]
    · funext x
      simp only [Dd_true, Dfw, Pi.smul_apply, Ad_smul, inv_one, one_smul, RingHom.id_apply, smul_sub]

lemma DdL_apply (b : Bool) (U : Config N n) (κ : Fin 4) (w : Site n → Mat) : DdL b U κ w = Dd b U κ w := rfl

/-- **The transfer of `Dd b · κ` under a gauge transformation** at a site whose two bonds in the direction `κ`
are gauge transformed. -/
lemma Dd_gauge_at (b : Bool) (U V : Config N n) (u : Site n → GLN) (κ : Fin 4) (x : Site n)
    (hb1 : U κ x = V.gauge u κ x) (hb2 : U κ (x - unit n κ) = V.gauge u κ (x - unit n κ)) (w : Site n → Mat) :
    Dd b U κ (fun z => Ad (u z) (w z)) x = Ad (u x) (Dd b V κ w x) := by
  cases b
  · rw [Dd_false, Dd_false]; exact Dbw_gauge_at U V u κ x hb2 w
  · rw [Dd_true, Dd_true]; exact Dfw_gauge_at U V u κ x hb1 w

end Gen

section Transfer2

variable [NeZero N] {T : SeqDom}

lemma AdInv_Dd (b : Bool) (U V : Config N (SequenceAverages.N0 T)) (u : Site (SequenceAverages.N0 T) → GLN)
    (κ : Fin 4) (z : Site (SequenceAverages.N0 T)) (hb1 : U κ z = V.gauge u κ z)
    (hb2 : U κ (z - unit _ κ) = V.gauge u κ (z - unit _ κ)) (lam : Site (SequenceAverages.N0 T) → Mat) :
    Ad (u z)⁻¹ (Dd b U κ lam z) = Dd b V κ (SFCov.AdL0 T (fun x => (u x)⁻¹) lam) z := by
  cases b
  · rw [Dd_false, Dd_false]; exact AdInv_Dbw U V u κ z hb2 lam
  · rw [Dd_true, Dd_true]; exact AdInv_Dfw U V u κ z hb1 lam

set_option maxHeartbeats 3200000 in
/-- **`𝒟F𝒟'` at `𝐔` is `𝒟F𝒟'` at `V` conjugated by `u`** at a site of the Dirichlet domain. -/
theorem gauge_DFD (ΩD : Set (Site (SequenceAverages.N0 T))) (U V : Config N (SequenceAverages.N0 T))
    (u : Site (SequenceAverages.N0 T) → GLN) (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hGp : Gp' T.toDomSeq U (Wf T U) ΩD = SFCov.AdL0 T u * Gp' T.toDomSeq V (Wf T V) ΩD * SFCov.AdL0 T (fun x => (u x)⁻¹))
    (hbond : ∀ μ z, z ∈ nearD T ΩD → U μ z = V.gauge u μ z)
    (h : Site (SequenceAverages.N0 T) → ℝ) (hhD : ∀ z, h z ≠ 0 → z ∈ ΩD) {x : Site (SequenceAverages.N0 T)}
    (hxD : x ∈ ΩD) (lam : Site (SequenceAverages.N0 T) → Mat) (b : Bool) (κ : Fin 4) (b' : Bool) (ν : Fin 4) :
    hs (Dd b U κ (FL T U (Wf T U) ΩD h (Dd b' U ν lam)) x) =
      hs (Dd b V κ (FL T V (Wf T V) ΩD h (Dd b' V ν (SFCov.AdL0 T (fun x => (u x)⁻¹) lam))) x) := by
  have hxN : x ∈ nearD T ΩD := mem_nearD_of_mem hxD
  have hF := FL_gauge ΩD U V u hGp h
  have hh : ∀ f g : Site (SequenceAverages.N0 T) → Mat, (∀ z, h z ≠ 0 → f z = g z) →
      FL T V (Wf T V) ΩD h f = FL T V (Wf T V) ΩD h g := fun f g hfg => by
    rw [FL_apply, FL_apply]
    congr 2
    funext z
    by_cases hz : h z = 0
    · simp only [hmul, hz, Complex.ofReal_zero, zero_smul]
    · simp only [hmul, hfg z hz]
  have hin : FL T V (Wf T V) ΩD h (SFCov.AdL0 T (fun x => (u x)⁻¹) (Dd b' U ν lam)) =
      FL T V (Wf T V) ΩD h (Dd b' V ν (SFCov.AdL0 T (fun x => (u x)⁻¹) lam)) := hh _ _ fun z hz => by
    simp only [SFCov.AdL0_apply]
    exact AdInv_Dd b' U V u ν z (hbond ν z (mem_nearD_of_mem (hhD z hz)))
      (hbond ν _ (mem_nearD_sub (hhD z hz) ν)) lam
  rw [hF, hin, SFCov.AdL0_apply, Dd_gauge_at b U V u κ x (hbond κ x hxN) (hbond κ _ (mem_nearD_sub hxD κ)),
    hs_Ad_unitary (hu x)]

end Transfer2

/-- The constant of `𝒟F𝒟'` in the block `L²` norms. -/
def KDFD (S : SeqDom) (C1 : ℝ) : ℝ :=
  (12 * S.L + (776 * max C1 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM) * KFD2 S C1

/-- The constant of `E𝒟'` in the block `L²` norms, without the factor `a_{j(y)}^{-1}`. -/
def KED (S : SeqDom) (C1 C2 : ℝ) (N : ℕ) : ℝ :=
  ((96 * (S.L : ℝ) ^ 2 * (776 * max C1 3 * S.L + 3) + 4 * (1000 * C2 + 6000000 * max C1 3 ^ 2) * (S.L : ℝ) ^ 4 +
    4 * N * (776 * max C1 3 * S.L + 3) * S.L) / (S.L : ℝ) ^ S.mM) * KFD2 S C1

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

set_option maxHeartbeats 12800000 in
/-- **`lem:walk-units`(iv), `𝒟F𝒟'` on the blocks of the given sequence**, differences of either kinds. -/
theorem units_iv_DFD [NeZero N] (hM3 : 3 ≤ S.mM) (U : Config N (SequenceAverages.N0 S))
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
    {C1 : ℝ} (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|)
    (b : Bool) (ρ : Fin 4) (b' : Bool) (ν : Fin 4)
    {y : Site (SequenceAverages.N0 S)} (hy : y ∈ ptsQ hM hR (q := q))
    (μ : Site (SequenceAverages.N0 S) → Mat) (ν' : Site (SequenceAverages.N0 S) → ℝ) (hν0 : ∀ z, 0 ≤ ν' z)
    (hν : ∀ z ∈ ptsQ hM hR (q := q),
      Real.sqrt (∑ x' ∈ Blk S.toDomSeq ((S.toDomSeq).sc z) z, hs2 (μ x')) ≤ ν' z) :
    Real.sqrt (∑ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y,
        hs2 (Dd b U ρ (FU hM hR hq hme heM U (Dd b' U ν μ)) x)) ≤
      ∑ z ∈ ptsQ hM hR (q := q), (Csc (cubeT hM hR hq hme heM) N * Real.exp (2 * δ) * Real.exp (δ * (S.L + 2)) *
          KDFD S C1) * (Real.exp (-(δ * S.dF y z)) * ν' z) := by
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
  have hsy := ptsQ_scale hM hR hq hM3 hy
  have hKF : 0 ≤ KFD2 S C1 := by unfold KFD2; positivity
  have hKD : 0 ≤ KDFD S C1 := by unfold KDFD; positivity
  have hK : 0 ≤ Csc T N * Real.exp (2 * δ) * Real.exp (δ * (S.L + 2)) * KDFD S C1 := by positivity
  refine S_level_L2 hM hR hq hme heM u hu (DdL b U ρ ∘ₗ FU hM hR hq hme heM U ∘ₗ DdL b' U ν)
    (DdL b V ρ ∘ₗ FV ∘ₗ DdL b' V ν) hK hδ.le
    (fun μ' x hx => ?_) (fun x _ l l' hll => ?_) (fun z hz l hl => ?_) μ ν' hν0 hν
  · -- the gauge transformation
    have hbx : bc S.toDomSeq x = y := bc_of_mem_blk S.toDomSeq hyS hx
    have hxD : x ∈ ΩD := ptsQ_mem_cubeD hM hR hq hme heM hM3 hy hbx
    have hg := gauge_DFD (T := T) ΩD U V u hu hGp hbond h hhD hxD μ' b ρ b' ν
    show hs2 (Dd b U ρ (FU hM hR hq hme heM U (Dd b' U ν μ')) x) =
      hs2 (Dd b V ρ (FV (Dd b' V ν (SFCov.AdL0 T (fun z => (u z)⁻¹) μ'))) x)
    rw [← hs_sq, ← hs_sq]
    exact congrArg (· ^ 2) hg
  · -- the locality
    have hm : hmul h (Dd b' V ν l) = hmul h (Dd b' V ν l') := by
      funext z
      by_cases hz : h z = 0
      · simp only [hmul, hz, Complex.ofReal_zero, zero_smul]
      · have h0 : l z = l' z := hll z ⟨z, by rw [dinf_self'' S z]; omega, hz⟩
        have h1 : l (z + sh b' ν) = l' (z + sh b' ν) := hll _ ⟨z, dinf_sh_le b' ν z, hz⟩
        have this : Dd b' V ν l z = Dd b' V ν l' z := Dd_congr_at b' V ν h0 h1
        simp only [hmul]
        exact congrArg (fun M => ((h z : ℝ) : ℂ) • M) this
    show Dd b V ρ (FV (Dd b' V ν l)) x = Dd b V ρ (FV (Dd b' V ν l')) x
    exact congrArg (fun w => Dd b V ρ (hmul h (Gp' T.toDomSeq V (Wf T V) ΩD w)) x) hm
  · -- the frame bound
    obtain ⟨hzT, hscz⟩ := ptsQ_T hM hR hq hme heM hM3 hz
    have hsz := ptsQ_scale hM hR hq hM3 hz
    have hlT : ∀ x', x' ∉ Blk T.toDomSeq (T.toDomSeq.sc z) z → l x' = 0 := fun x' hx' => by
      rw [hscz] at hx'; exact hl x' hx'
    have hgs : ∀ x, x ∉ Blk T.toDomSeq (T.toDomSeq.sc y) y → indB S.toDomSeq y x = 0 := fun x hx => by
      rw [hscy] at hx; simp only [indB]; exact if_neg hx
    have hgb : ∀ x, |indB S.toDomSeq y x| ≤ 1 := fun x => by simp only [indB]; split_ifs <;> simp
    have hb := L2_DFD H h hh1 hm1 b ρ b' ν hyT hzT (indB S.toDomSeq y) zero_le_one hgs hgb hlT
    rw [hscy, hscz] at hb
    refine le_trans (le_of_eq (congrArg Real.sqrt
      (hmul_indB S.toDomSeq y ((DdL b V ρ ∘ₗ FV ∘ₗ DdL b' V ν) l)).symm)) (hb.trans ?_)
    set jy := (S.toDomSeq).sc y
    set jz := (S.toDomSeq).sc z
    have hm1y : m1 * (S.L : ℝ) ^ jy ≤ (776 * max C1 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM :=
      mh1_le hM hR q C1 hsy.2
    have hm1z : m1 * (S.L : ℝ) ^ jz ≤ (776 * max C1 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM :=
      mh1_le hM hR q C1 hsz.2
    have hC1' : 12 * (S.L : ℝ) + m1 * (S.L : ℝ) ^ jy ≤
        12 * S.L + (776 * max C1 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM := by linarith
    have hC2' : 4 * (1 + m1 * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ jz) ≤ KFD2 S C1 := by
      unfold KFD2
      have := mul_le_mul_of_nonneg_left hm1z (by positivity : (0 : ℝ) ≤ (S.L : ℝ) ^ 2)
      nlinarith
    have hC : (12 * (S.L : ℝ) + m1 * (S.L : ℝ) ^ jy) * (4 * (1 + m1 * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ jz)) ≤
        KDFD S C1 := by
      unfold KDFD
      exact mul_le_mul hC1' hC2' (by positivity) (by positivity)
    have hX : 0 ≤ Real.exp (2 * δ) * (Real.exp (δ * (S.L + 2)) * Real.exp (-(δ * T.dF y z))) *
        Csc T N * Real.sqrt (∑ x, hs2 (l x)) := by positivity
    calc 1 * (Real.exp (2 * δ) * (Real.exp (δ * (T.L + 2)) * Real.exp (-(δ * T.dF y z)))) *
          ((12 * T.L + m1 * (T.L : ℝ) ^ jy) * (4 * Csc T N * (1 + m1 * (T.L : ℝ) ^ 2 * (T.L : ℝ) ^ jz))) *
          Real.sqrt (∑ x, hs2 (l x))
        = ((12 * (S.L : ℝ) + m1 * (S.L : ℝ) ^ jy) * (4 * (1 + m1 * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ jz))) *
            (Real.exp (2 * δ) * (Real.exp (δ * (S.L + 2)) * Real.exp (-(δ * T.dF y z))) *
              Csc T N * Real.sqrt (∑ x, hs2 (l x))) := by ring
      _ ≤ KDFD S C1 * (Real.exp (2 * δ) * (Real.exp (δ * (S.L + 2)) * Real.exp (-(δ * T.dF y z))) *
              Csc T N * Real.sqrt (∑ x, hs2 (l x))) := mul_le_mul_of_nonneg_right hC hX
      _ = _ := by ring

set_option maxHeartbeats 12800000 in
/-- **`lem:walk-units`(iv), `E𝒟'` on the blocks of the given sequence**, either kind. -/
theorem units_iv_ED [NeZero N] (hM3 : 3 ≤ S.mM) (U : Config N (SequenceAverages.N0 S))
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
    (hDl : piD (N := N) (n := SequenceAverages.N0 (cubeT hM hR hq hme heM)) (cubeD (S := S) hM hR hq hme heM) *
        DeltaS (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) =
      piD (N := N) (n := SequenceAverages.N0 (cubeT hM hR hq hme heM)) (cubeD (S := S) hM hR hq hme heM) *
        DeltaS (cubeT hM hR hq hme heM).toDomSeq
          ((cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u)
          (Wf (cubeT hM hR hq hme heM)
            ((cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u)))
    (hDg : DeltaS (cubeT hM hR hq hme heM).toDomSeq
          ((cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u)
          (Wf (cubeT hM hR hq hme heM)
            ((cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u)) *
        SFCov.AdL0 (cubeT hM hR hq hme heM) u =
      SFCov.AdL0 (cubeT hM hR hq hme heM) u *
        DeltaS (cubeT hM hR hq hme heM).toDomSeq
          (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))
          (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))))
    (hbond : ∀ μ z, z ∈ nearD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) →
      U μ z = (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u μ z)
    {C1 C2 : ℝ} (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C2 * (|a| * |b|))
    (b' : Bool) (ν : Fin 4) {y : Site (SequenceAverages.N0 S)} (hy : y ∈ ptsQ hM hR (q := q))
    (μ : Site (SequenceAverages.N0 S) → Mat) (ν' : Site (SequenceAverages.N0 S) → ℝ) (hν0 : ∀ z, 0 ≤ ν' z)
    (hν : ∀ z ∈ ptsQ hM hR (q := q),
      Real.sqrt (∑ x' ∈ Blk S.toDomSeq ((S.toDomSeq).sc z) z, hs2 (μ x')) ≤ ν' z) :
    Real.sqrt (∑ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, hs2 (commE S.toDomSeq U (Wf S U) (hW S hM hR q) x
        (Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM)
          (hmul (hW S hM hR q) (Dd b' U ν μ))))) ≤
      ∑ z ∈ ptsQ hM hR (q := q), (Csc (cubeT hM hR hq hme heM) N * Real.exp (2 * δ) * Real.exp (δ * (S.L + 2)) *
          KED S C1 C2 N * ((S.L : ℝ) ^ (S.toDomSeq).sc y)⁻¹) * (Real.exp (-(δ * S.dF y z)) * ν' z) := by
  classical
  set T := cubeT hM hR hq hme heM
  set D := cubeLoc hM hR hme heM (r := 0) hq
  set ΩD := cubeD (S := S) hM hR hq hme heM
  set V := cfgX (truncD T ΩD B)
  set h := hW S hM hR q
  set m1 := mh1 hM hR (q := q) C1
  set m2 := mh2 hM hR (q := q) C1 C2
  have hδ := H.hδ0
  have hh1 : ∀ z, |h z| ≤ 1 := hW_abs_le hM hR hq
  have hm1 : ∀ μ' z, |h (z + unit _ μ') - h z| ≤ m1 ∧ |h (z - unit _ μ') - h z| ≤ m1 := fun μ' z =>
    hW_first hM hR hC10 hC1 q z μ'
  have hm2 : ∀ μ' z, |h (z + unit _ μ') + h (z - unit _ μ') - 2 * h z| ≤ m2 := fun μ' z =>
    hW_second hM hR hC10 hC1 hC20 hC2 q z μ'
  have hm10 : 0 ≤ m1 := (abs_nonneg _).trans (hm1 0 y).1
  have hm20 : 0 ≤ m2 := (abs_nonneg _).trans (hm2 0 y)
  have hCs : (0 : ℝ) ≤ Csc T N := by unfold Csc; positivity
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast (show 1 ≤ S.L by have := S.three_le_L; omega)
  have hC3 : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
  have hhD : ∀ z, h z ≠ 0 → z ∈ ΩD := fun z hz => hW_mem_cubeD hM hR hq hme heM hz
  obtain ⟨hyT, hscy⟩ := ptsQ_T hM hR hq hme heM hM3 hy
  have hsy := ptsQ_scale hM hR hq hM3 hy
  have hyS : y ∈ detB S.toDomSeq := (Finset.mem_filter.1 hy).1
  set m3 := m1 * (S.L : ℝ) ^ (S.toDomSeq).sc y
  have hm3 : 0 ≤ m3 := by positivity
  have hKF : 0 ≤ KFD2 S C1 := by unfold KFD2; positivity
  have hKE : 0 ≤ KED S C1 C2 N := by unfold KED; positivity
  have hK : 0 ≤ Csc T N * Real.exp (2 * δ) * Real.exp (δ * (S.L + 2)) * KED S C1 C2 N *
      ((S.L : ℝ) ^ (S.toDomSeq).sc y)⁻¹ := by positivity
  set EV : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat) := EL2 T V (Wf T V) ΩD h
  set EU : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat) :=
    ((WalksG.Kp (DeltaC S U) (hC h) * GC hM hR hme heM U q * hC h :
      (Site (SequenceAverages.N0 S) → Mat) →L[ℂ] (Site (SequenceAverages.N0 S) → Mat)) :
        Module.End ℂ (Site (SequenceAverages.N0 S) → Mat))
  have hEU : ∀ μ' x, EU μ' x = commE S.toDomSeq U (Wf S U) h x (Gp' T.toDomSeq U (Wf T U) ΩD (hmul h μ')) := by
    intro μ' x
    have := Efac_apply hM hR hme heM U q μ' x
    rw [GC_apply hM hR hme heM U hq] at this
    exact this
  have key := S_level_L2 hM hR hq hme heM u hu (EU ∘ₗ DdL b' U ν) (EV ∘ₗ DdL b' V ν) hK hδ.le (y := y)
    (fun μ' x hx => ?_) (fun x _ l l' hll => ?_) (fun z hz l hl => ?_) μ ν' hν0 hν
  · refine le_of_eq_of_le ?_ key
    exact congrArg Real.sqrt (Finset.sum_congr rfl fun x _ => (congrArg hs2 (hEU (Dd b' U ν μ) x)).symm)
  · -- the gauge transformation
    have hbx : bc S.toDomSeq x = y := bc_of_mem_blk S.toDomSeq hyS hx
    have hWc := isWalkCube_of_InD hM hR hq
    have hsM := sM_pos (S := S) q.1
    have hsc : (D.toSeqDom).toDomSeq.sc x = S.toDomSeq.sc x :=
      sc_local_eq D fun n => agree hR hme heM (le_refl 0 |>.trans (by norm_num)) hWc x
        ((near_of_ptsQ hM hR hq hM3 hy hbx).trans (by push_cast; linarith)) n
    have hxD : x ∈ ΩD := ptsQ_mem_cubeD hM hR hq hme heM hM3 hy hbx
    show hs2 (EU (Dd b' U ν μ') x) = hs2 (EV (Dd b' V ν (SFCov.AdL0 T (fun z => (u z)⁻¹) μ')) x)
    rw [hEU]
    refine (E_gauge_hs D ΩD U V u hu hGp hDl hDg h hsc hxD (Dd b' U ν μ')).trans ?_
    have hin : hmul h (SFCov.AdL0 D.toSeqDom (fun x => (u x)⁻¹) (Dd b' U ν μ')) =
        hmul h (Dd b' V ν (SFCov.AdL0 T (fun z => (u z)⁻¹) μ')) := by
      funext z
      by_cases hz : h z = 0
      · simp only [hmul, hz, Complex.ofReal_zero, zero_smul]
      · simp only [hmul, SFCov.AdL0_apply]
        exact congrArg (fun M => ((h z : ℝ) : ℂ) • M)
          (AdInv_Dd (T := T) b' U V u ν z (hbond ν z (mem_nearD_of_mem (hhD z hz)))
            (hbond ν _ (mem_nearD_sub (hhD z hz) ν)) μ')
    exact congrArg (fun w => hs2 (commE (D.toSeqDom).toDomSeq V (Wf D.toSeqDom V) h x
      (Gp' (D.toSeqDom).toDomSeq V (Wf D.toSeqDom V) ΩD w))) hin
  · -- the locality
    have hm : hmul h (Dd b' V ν l) = hmul h (Dd b' V ν l') := by
      funext z
      by_cases hz : h z = 0
      · simp only [hmul, hz, Complex.ofReal_zero, zero_smul]
      · have h0 : l z = l' z := hll z ⟨z, by rw [dinf_self'' S z]; omega, hz⟩
        have h1 : l (z + sh b' ν) = l' (z + sh b' ν) := hll _ ⟨z, dinf_sh_le b' ν z, hz⟩
        have this : Dd b' V ν l z = Dd b' V ν l' z := Dd_congr_at b' V ν h0 h1
        simp only [hmul]
        exact congrArg (fun M => ((h z : ℝ) : ℂ) • M) this
    show commE T.toDomSeq V (Wf T V) h x (Gp' T.toDomSeq V (Wf T V) ΩD (hmul h (Dd b' V ν l))) =
      commE T.toDomSeq V (Wf T V) h x (Gp' T.toDomSeq V (Wf T V) ΩD (hmul h (Dd b' V ν l')))
    exact congrArg (fun w => commE T.toDomSeq V (Wf T V) h x (Gp' T.toDomSeq V (Wf T V) ΩD w)) hm
  · -- the frame bound
    obtain ⟨hzT, hscz⟩ := ptsQ_T hM hR hq hme heM hM3 hz
    have hsz := ptsQ_scale hM hR hq hM3 hz
    have hlT : ∀ x', x' ∉ Blk T.toDomSeq (T.toDomSeq.sc z) z → l x' = 0 := fun x' hx' => by
      rw [hscz] at hx'; exact hl x' hx'
    have hgs : ∀ x, x ∉ Blk T.toDomSeq (T.toDomSeq.sc y) y → indB S.toDomSeq y x = 0 := fun x hx => by
      rw [hscy] at hx; simp only [indB]; exact if_neg hx
    have hgb : ∀ x, |indB S.toDomSeq y x| ≤ 1 := fun x => by simp only [indB]; split_ifs <;> simp
    have hh3 : ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y, ∀ x' ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y,
        |h x - h x'| ≤ m3 := fun x hx x' hx' => by
      rw [hscy] at hx hx'
      exact hW_osc hM hR hq hC10 hC1 hyS hx hx'
    have hb := L2_ED H h hh1 hm1 hm2 hm3 b' ν hyT hzT hh3 (indB S.toDomSeq y) zero_le_one hgs hgb hlT
    rw [hscy, hscz] at hb
    refine le_trans (le_of_eq (congrArg Real.sqrt
      (hmul_indB S.toDomSeq y ((EV ∘ₗ DdL b' V ν) l)).symm)) (hb.trans ?_)
    set jy := (S.toDomSeq).sc y
    set jz := (S.toDomSeq).sc z
    have hm1y : m1 * (S.L : ℝ) ^ jy ≤ (776 * max C1 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM :=
      mh1_le hM hR q C1 hsy.2
    have hm1z : m1 * (S.L : ℝ) ^ jz ≤ (776 * max C1 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM :=
      mh1_le hM hR q C1 hsz.2
    have hm2y : m2 * (S.L : ℝ) ^ (2 * jy) ≤ (1000 * C2 + 6000000 * max C1 3 ^ 2) * S.L ^ 4 / (S.L : ℝ) ^ S.mM :=
      mh2_le hM hR q C1 C2 hC20 hsy.2
    have hjy : (S.L : ℝ) ^ jy ≠ 0 := by positivity
    have hjy0 : (0 : ℝ) < (S.L : ℝ) ^ jy := by positivity
    have hA : (4 * (24 * T.L * m1 + m2 * (S.L : ℝ) ^ jy) + 4 * N * ((S.L : ℝ) ^ jy)⁻¹ * m3) ≤
        ((96 * (S.L : ℝ) ^ 2 * (776 * max C1 3 * S.L + 3) +
          4 * (1000 * C2 + 6000000 * max C1 3 ^ 2) * (S.L : ℝ) ^ 4 +
          4 * N * (776 * max C1 3 * S.L + 3) * S.L) / (S.L : ℝ) ^ S.mM) * ((S.L : ℝ) ^ jy)⁻¹ := by
      have e : (4 * (24 * T.L * m1 + m2 * (S.L : ℝ) ^ jy) + 4 * N * ((S.L : ℝ) ^ jy)⁻¹ * m3) =
          (96 * S.L * (m1 * (S.L : ℝ) ^ jy) + 4 * (m2 * (S.L : ℝ) ^ (2 * jy)) +
            4 * N * (m1 * (S.L : ℝ) ^ jy)) * ((S.L : ℝ) ^ jy)⁻¹ := by
        simp only [m3]; rw [two_mul, pow_add]; field_simp; ring
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hjy0.le)
      have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have h1 := mul_le_mul_of_nonneg_left hm1y (by positivity : (0 : ℝ) ≤ 96 * S.L)
      have h2 := mul_le_mul_of_nonneg_left hm2y (by norm_num : (0 : ℝ) ≤ 4)
      have h3 := mul_le_mul_of_nonneg_left hm1y (by positivity : (0 : ℝ) ≤ 4 * N)
      have eK : (96 * (S.L : ℝ) ^ 2 * (776 * max C1 3 * S.L + 3) +
          4 * (1000 * C2 + 6000000 * max C1 3 ^ 2) * (S.L : ℝ) ^ 4 +
          4 * N * (776 * max C1 3 * S.L + 3) * S.L) / (S.L : ℝ) ^ S.mM =
          96 * S.L * ((776 * max C1 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM) +
            4 * ((1000 * C2 + 6000000 * max C1 3 ^ 2) * S.L ^ 4 / (S.L : ℝ) ^ S.mM) +
            4 * N * ((776 * max C1 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM) := by ring
      rw [eK]
      linarith
    have hB : 4 * (1 + m1 * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ jz) ≤ KFD2 S C1 := by
      unfold KFD2
      have := mul_le_mul_of_nonneg_left hm1z (by positivity : (0 : ℝ) ≤ (S.L : ℝ) ^ 2)
      nlinarith
    have hA0 : 0 ≤ 4 * (24 * T.L * m1 + m2 * (S.L : ℝ) ^ jy) + 4 * N * ((S.L : ℝ) ^ jy)⁻¹ * m3 := by positivity
    have hC : (4 * (24 * T.L * m1 + m2 * (S.L : ℝ) ^ jy) + 4 * N * ((S.L : ℝ) ^ jy)⁻¹ * m3) *
        (4 * (1 + m1 * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ jz)) ≤ KED S C1 C2 N * ((S.L : ℝ) ^ jy)⁻¹ := by
      unfold KED
      calc _ ≤ (((96 * (S.L : ℝ) ^ 2 * (776 * max C1 3 * S.L + 3) +
            4 * (1000 * C2 + 6000000 * max C1 3 ^ 2) * (S.L : ℝ) ^ 4 +
            4 * N * (776 * max C1 3 * S.L + 3) * S.L) / (S.L : ℝ) ^ S.mM) * ((S.L : ℝ) ^ jy)⁻¹) * KFD2 S C1 :=
            mul_le_mul hA hB (by positivity) (by positivity)
        _ = _ := by ring
    have hX : 0 ≤ Real.exp (2 * δ) * (Real.exp (δ * (S.L + 2)) * Real.exp (-(δ * T.dF y z))) *
        Csc T N * Real.sqrt (∑ x, hs2 (l x)) := by positivity
    calc (4 * (24 * T.L * m1 + m2 * (S.L : ℝ) ^ jy) + 4 * N * ((S.L : ℝ) ^ jy)⁻¹ * m3) * 1 *
          (Real.exp (2 * δ) * (Real.exp (δ * (T.L + 2)) * Real.exp (-(δ * T.dF y z))) *
            (4 * Csc T N * (1 + m1 * (T.L : ℝ) ^ 2 * (T.L : ℝ) ^ jz)) * Real.sqrt (∑ x, hs2 (l x)))
        = ((4 * (24 * T.L * m1 + m2 * (S.L : ℝ) ^ jy) + 4 * N * ((S.L : ℝ) ^ jy)⁻¹ * m3) *
            (4 * (1 + m1 * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ jz))) *
            (Real.exp (2 * δ) * (Real.exp (δ * (S.L + 2)) * Real.exp (-(δ * T.dF y z))) *
              Csc T N * Real.sqrt (∑ x, hs2 (l x))) := by ring
      _ ≤ (KED S C1 C2 N * ((S.L : ℝ) ^ jy)⁻¹) * (Real.exp (2 * δ) * (Real.exp (δ * (S.L + 2)) *
            Real.exp (-(δ * T.dF y z))) * Csc T N * Real.sqrt (∑ x, hs2 (l x))) := mul_le_mul_of_nonneg_right hC hX
      _ = _ := by ring

end WalkLocal
end CoreLean

end
