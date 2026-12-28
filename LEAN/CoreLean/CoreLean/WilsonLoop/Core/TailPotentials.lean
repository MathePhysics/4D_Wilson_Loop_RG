module

public import CoreLean.LAA2ConsTerm
public import CoreLean.LAConn1
public import CoreLean.WilsonLoop.Core.FinerCubes
public import CoreLean.WilsonLoop.Core.PotentialPairings
public import CoreLean.WilsonLoop.Core.LocalisedMean

@[expose] public section

/-!
# The tail of the mean as potentials

`lem:tail-potentials` (Core, `BALABAN_CORE.tex`) in the setting of `lem:localised-mean`. With the mean `a`, the localised mean `ã`, and `e = a - ã`:

* `ActStep.tailK`, `ActStep.gammaTailK`: the terms of `e`, and the terms `T_ȷ = 1_{in}Γ_{ι'}K_ι` of `Γe`; `tail_family`, `gammaTail_family`,
  `tail_hasSum`, `gammaTail_hasSum`.
* `ActStep.tailPot`, `ActStep.tailOuterPot`: the potentials `𝐕^t(Y; A^{in}, A^{out})` and `𝐍^t(Y; A^{out})`.
* `ActStep.sum_tailPot`, `ActStep.sum_tailOuterPot`: the identities at the background (`eq:tail-potentials`).
* `ActStep.norm_tailPot_le`, `ActStep.norm_tailOuterPot_le`: the bounds (`eq:tail-potentials-bound`, `eq:tail-outer-bound`).
* `ActStep.tailPot_congr`, `_gauge`, `_analyticAt`, `_real`, and the same for `tailOuterPot`.
-/

open Finset
open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField
open CoreLean.WilsonLoop CoreLean.WilsonLoop.Cubes CoreLean.WilsonLoop.CubeGrid

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

namespace ActStep

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) (Sb : Set (Bd S n)) (r : ℝ)

/-- The cubes of `π_n` for the lattice of the walks. -/
abbrev cubes (_ : ActStep hG rM F hj hmw hC ΩD γ CD) : CubeGrid (SequenceAverages.N0 (TT)) := stepGrid S (Nat.le_of_succ_le hj)

/-- The terms of the tail `e = a - ã`. -/
def tailK (ι : ProdIdx (A.ωI Sb) (A.ωΓ (bStarO S n))) (Φ : Quad (TT) N) : (LBond (TT) → Mat) →L[ℂ] (LBond (TT) → Mat) := tailCf r (A.meanω Sb) ι • A.meanK Sb ι Φ

/-- The terms of `ã + e/2`. -/
def headK (ι : ProdIdx (A.ωI Sb) (A.ωΓ (bStarO S n))) (Φ : Quad (TT) N) : (LBond (TT) → Mat) →L[ℂ] (LBond (TT) → Mat) := (1 - 1 / 2 * tailCf r (A.meanω Sb) ι) • A.meanK Sb ι Φ

/-- The walks of the terms of `Γe`. -/
@[reducible] def gammaTailω := prodW (A.ωΓ (bStarO S n)) (A.meanω Sb)

/-- **The terms `T_ȷ = 1_{in}Γ_{ι'}K_ι`** of `Γe`, the index `ι` of a long walk. -/
def gammaTailK : ProdIdx (A.ωΓ (bStarO S n)) (A.meanω Sb) → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] (LBond (TT) → Mat) :=
  prodK (fun ι Φ => (restrBonds (ulpS S mw hmw hC Sb)).comp (A.KΓ (bStarO S n) ι Φ)) (A.tailK Sb r)

variable {Sb r}

theorem tailCf_eq (ι) : tailCf r (A.meanω Sb) ι = 0 ∨ tailCf r (A.meanω Sb) ι = 1 := by
  unfold tailCf; split_ifs <;> simp

include A in
/-- `r₁(α, δ) ≤ RM` for all `αδ ≥ δ_Γ/32`. -/
theorem r1_of {α δ : ℝ} (h : F.δI / 32 ≤ α * δ) : (TT).toContSeq.r1 α δ ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ) := by
  refine le_trans ?_ A.r1
  have hI := F.δI_pos
  have hL : (1 : ℝ) ≤ ((TT).toContSeq).L := by
    have := ((TT).toContSeq).three_le_L
    exact_mod_cast (show 1 ≤ ((TT).toContSeq).L by omega)
  unfold Summation.ContSeq.r1
  refine max_le_max le_rfl (div_le_div_of_nonneg_left ?_ (by positivity) (by linarith only [h]))
  have := Real.log_nonneg hL
  positivity

theorem tail_family (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) :
    ∃ b, IsWalkFamily G (dataKind (TT)) (dataKind (TT)) (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (F.meanC (TT) CD) 0
      (F.δI / 2) (A.meanω Sb) b (A.tailK Sb r) := by
  obtain ⟨b, hb⟩ := A.mean_family hγr hSb (A.r1_of (by linarith only [F.δI_pos]))
  exact ⟨b, hb.coef (dataKind_isBlockNorm (N := N) (TT) A.hRM) dataKind_isSeminormKind _ fun ι => by
    rcases A.tailCf_eq (r := r) ι with h | h <;> rw [h] <;> simp⟩

theorem head_family (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) :
    ∃ b, IsWalkFamily G (dataKind (TT)) (dataKind (TT)) (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (F.meanC (TT) CD) 0
      (F.δI / 2) (A.meanω Sb) b (A.headK Sb r) := by
  obtain ⟨b, hb⟩ := A.mean_family hγr hSb (A.r1_of (by linarith only [F.δI_pos]))
  exact ⟨b, hb.coef (dataKind_isBlockNorm (N := N) (TT) A.hRM) dataKind_isSeminormKind _ fun ι => by
    rcases A.tailCf_eq (r := r) ι with h | h <;> rw [h] <;> norm_num⟩

/-- The constant of the family of `Γe`. -/
def _root_.CoreLean.WalkFamilies.ActNums.gammaTailC (F : ActNums) (T : SeqDom) (CD : ℝ) : ℝ :=
  T.toContSeq.c1 (1 / 4) (F.δI / 2) * countN2 T.L F.RW * (F.CU + CD) * F.meanC T CD

/-- The family of `1_{in}Γ`, with the rate of the family of the mean. -/
theorem gamma_family : ∃ b, IsWalkFamily G (dataKind (TT)) (dataKind (TT)) (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (F.CU + CD) 0
    (F.δI / 2) (A.ωΓ (bStarO S n)) b fun ι Φ => (restrBonds (ulpS S mw hmw hC Sb)).comp (A.KΓ (bStarO S n) ι Φ) := by
  obtain ⟨b, hb⟩ := A.famΓ (Sb := bStarO S n) subset_rfl
  exact ⟨b, (hb.restr_left _).mono_rate (dataKind_isBlockNorm (N := N) (TT) A.hRM).nonneg (by linarith only [F.δI_pos])⟩

/-- **The family of `Γe`** has the constants `(C, 0, ¼δ_Γ)`. -/
theorem gammaTail_family (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) :
    ∃ b, IsWalkFamily G (dataKind (TT)) (dataKind (TT)) (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (F.gammaTailC (TT) CD) 0
      (F.δI / 2 / 2) (A.gammaTailω Sb) b (A.gammaTailK Sb r) := by
  obtain ⟨b₁, h1⟩ := A.gamma_family (Sb := Sb)
  obtain ⟨b₂, h2⟩ := A.tail_family (r := r) hγr hSb
  have hbn := dataKind_isBlockNorm (N := N) (TT) A.hRM
  have hδ : 0 < F.δI / 2 := by linarith only [F.δI_pos]
  exact ⟨_, (prod_family A.hsep h1 h2 hbn hbn hδ (A.r1_of (by linarith only [F.δI_pos])) (by
      rw [Int.cast_zero, abs_zero, mul_zero, zero_mul]; exact mul_nonneg hδ.le (Nat.cast_nonneg _))).recast
    (by unfold ActNums.gammaTailC; rw [Int.natAbs_zero, pow_zero, mul_one]) (add_zero 0) (fun _ => rfl) fun _ _ => rfl⟩

/-- The walks of the terms of `Γe` are long. -/
theorem gammaTail_long (x) : (∀ Φ, A.gammaTailK Sb r x Φ = 0) ∨ ∀ y y', r - 2 * diamC (TT) F.RW ≤ (A.gammaTailω Sb x).dist y y' := by
  by_cases h : (A.meanω Sb x.1.2).Within r
  · refine Or.inl fun Φ => ?_
    have h0 : A.tailK Sb r x.1.2 Φ = 0 := by
      unfold tailK tailCf
      rw [ite_eq_left h]
      exact ContinuousLinearMap.ext fun f => zero_smul ℂ _
    show ContinuousLinearMap.comp _ (A.tailK Sb r x.1.2 Φ) = 0
    rw [h0, ContinuousLinearMap.comp_zero]
  · exact Or.inr (RWalk.sub_dist_compose A.hsep x.2 h)

/-! ### The sums at the background -/

section Background

variable {Φ : Quad (TT) N} {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n} {f a : LBond (TT) → Matrix (Fin N) (Fin N) ℂ}
  (h : A.Bg Sb Φ σ) (h' : A.Bg (bStarO S n) Φ σ) (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) (hf : ∀ c, f c ∈ G.lieC)
  (ha : IsInnerMean (ΩD := ΩD) hG Sb Φ σ f a)

include h h' hγr hSb hf ha

theorem tail_hasSum : HasSum (fun ι => A.tailK Sb r ι Φ f) fun c => a c - A.localMean Sb r Φ f c := by
  have hr1 := A.r1_of (α := 1 / 4) (δ := F.δI) (by linarith only [F.δI_pos])
  have hδ : 0 < F.δI / 2 := by linarith only [F.δI_pos]
  obtain ⟨b, hb⟩ := A.mean_family hγr hSb hr1
  have hbn := dataKind_isBlockNorm (N := N) (TT) A.hRM
  have hsn := dataKind_isSeminormKind (N := N) (S := TT)
  have ht0 : 0 ≤ ∑ c, ‖f c‖ := sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨hs, -⟩ := hb.tail_le hbn hbn hsn hsn A.hsep hδ A.r1' h.good.1 r f ht0
    fun y => dataKind_blk_le (TT) Φ.U f y (fun c' _ => single_le_sum (f := fun c => ‖f c‖) (fun _ _ => norm_nonneg _) (mem_univ c')) ht0
  have e : ∑' ι, tailCf r (A.meanω Sb) ι • A.meanK Sb ι Φ f = fun c => a c - A.localMean Sb r Φ f c := funext fun c =>
    eq_sub_of_add_eq' (data_value_eq A.hRM hb h.good.1 (ha.hasSum A h h' hγr hSb hr1 hf) r hs c).symm
  exact e ▸ hs.hasSum

theorem head_hasSum : HasSum (fun ι => A.headK Sb r ι Φ f) fun c => A.localMean Sb r Φ f c + (1 / 2 : ℂ) • (a c - A.localMean Sb r Φ f c) := by
  have hr1 := A.r1_of (α := 1 / 4) (δ := F.δI) (by linarith only [F.δI_pos])
  have h1 := (ha.hasSum A h h' hγr hSb hr1 hf).sub ((A.tail_hasSum (r := r) h h' hγr hSb hf ha).const_smul (1 / 2 : ℂ))
  have e : (a - (1 / 2 : ℂ) • fun c => a c - A.localMean Sb r Φ f c) =
      fun c => A.localMean Sb r Φ f c + (1 / 2 : ℂ) • (a c - A.localMean Sb r Φ f c) := funext fun c => by
    show a c - (1 / 2 : ℂ) • (a c - A.localMean Sb r Φ f c) = _
    module
  rw [e] at h1
  refine h1.congr_fun fun ι => ?_
  show (1 - 1 / 2 * tailCf r (A.meanω Sb) ι) • A.meanK Sb ι Φ f = A.meanK Sb ι Φ f - (1 / 2 : ℂ) • tailCf r (A.meanω Sb) ι • A.meanK Sb ι Φ f
  rw [sub_smul, one_smul, mul_smul]

/-- **The expansion of `1_{in}Γe`** at the background. -/
theorem gammaTail_hasSum : HasSum (fun x => A.gammaTailK Sb r x Φ f)
    (restrBonds (ulpS S mw hmw hC Sb) (GB hG ΩD Φ σ (bStarO S n) fun c => a c - A.localMean Sb r Φ f c)) := by
  have hδ : 0 < F.δI / 2 := by linarith only [F.δI_pos]
  obtain ⟨Kr, hK1, hK2⟩ := A.exists_gamma h' subset_rfl
  obtain ⟨b₁, h1⟩ := A.gamma_family (Sb := Sb)
  obtain ⟨b₂, h2⟩ := A.tail_family (r := r) hγr hSb
  have hbn := dataKind_isBlockNorm (N := N) (TT) A.hRM
  have hsum : Summable fun ι => A.tailK Sb r ι Φ :=
    (coef_summable (cf := fun _ => 1) (κp := 0) A.hsep hδ h2 (fun ι y y' => by
      exact norm_one_le_exp hδ _ y y') fun ι _ => h.good.1.mono (Set.subset_univ _)).congr
      fun ι => one_smul ℂ _
  have hexp := prod_expansion A.hsep h1 h2 hbn hbn hbn hδ (A.r1_of (by linarith only [F.δI_pos])) (by
      rw [Int.cast_zero, abs_zero, mul_zero, zero_mul]; exact mul_nonneg hδ.le (Nat.cast_nonneg _)) Φ
    ((restrBonds (ulpS S mw hmw hC Sb)).comp Kr) (∑' ι, A.tailK Sb r ι Φ) h.good.1
    (fun g => (restrBonds (ulpS S mw hmw hC Sb)).hasSum (hK1 g)) (isWalkExpansion_tsum hsum) f
  have e : (∑' ι, A.tailK Sb r ι Φ) f = fun c => a c - A.localMean Sb r Φ f c :=
    (isWalkExpansion_tsum hsum f).unique (A.tail_hasSum h h' hγr hSb hf ha)
  have hmem : ∀ c, a c - A.localMean Sb r Φ f c ∈ G.lieC := fun c =>
    (GaugeGroup.mem_lieCSubmodule hG).1 ((G.lieCSubmodule hG).sub_mem ((GaugeGroup.mem_lieCSubmodule hG).2 (ha.mem c))
      ((GaugeGroup.mem_lieCSubmodule hG).2 ((A.localMean_mem hγr hSb (A.r1_of (by linarith only [F.δI_pos]))
        (h.good.1.mono (Set.subset_univ _))).1 hf)))
  have e2 : ((restrBonds (ulpS S mw hmw hC Sb)).comp Kr).comp (∑' ι, A.tailK Sb r ι Φ) f =
      restrBonds (ulpS S mw hmw hC Sb) (GB hG ΩD Φ σ (bStarO S n) fun c => a c - A.localMean Sb r Φ f c) := by
    show restrBonds _ (Kr ((∑' ι, A.tailK Sb r ι Φ) f)) = _
    rw [e, hK2 _ hmem]
  rw [← e2]
  exact hexp

end Background

/-! ### The supports and the reality of the terms -/

variable {Φ : Quad (TT) N} {f : LBond (TT) → Matrix (Fin N) (Fin N) ℂ}

theorem meanK_off (ι) {c : LBond (TT)} (hc : c ∉ ulpS S mw hmw hC Sb) : A.meanK Sb ι Φ f c = 0 := by
  show restrBonds (ulpS S mw hmw hC Sb) _ c = 0
  rw [restr_apply, ite_eq_right hc]

theorem gammaTailK_off (x) {c : LBond (TT)} (hc : c ∉ ulpS S mw hmw hC Sb) : A.gammaTailK Sb r x Φ f c = 0 := by
  show restrBonds (ulpS S mw hmw hC Sb) _ c = 0
  rw [restr_apply, ite_eq_right hc]

theorem tailK_herm (hΦ : Φ.conj = Φ) (ι) (hf : ∀ c, (f c)ᴴ = f c) (c) : (A.tailK Sb r ι Φ f c)ᴴ = A.tailK Sb r ι Φ f c := by
  show (tailCf r (A.meanω Sb) ι • A.meanK Sb ι Φ f c)ᴴ = tailCf r (A.meanω Sb) ι • A.meanK Sb ι Φ f c
  rcases A.tailCf_eq (r := r) ι with h | h <;> rw [h, Matrix.conjTranspose_smul, A.meanK_herm hΦ ι hf c] <;> simp

theorem headK_herm (hΦ : Φ.conj = Φ) (ι) (hf : ∀ c, (f c)ᴴ = f c) (c) : (A.headK Sb r ι Φ f c)ᴴ = A.headK Sb r ι Φ f c := by
  show ((1 - 1 / 2 * tailCf r (A.meanω Sb) ι) • A.meanK Sb ι Φ f c)ᴴ = (1 - 1 / 2 * tailCf r (A.meanω Sb) ι) • A.meanK Sb ι Φ f c
  rcases A.tailCf_eq (r := r) ι with h | h <;> rw [h, Matrix.conjTranspose_smul, A.meanK_herm hΦ ι hf c] <;> simp

theorem gammaTailK_herm (hΦ : Φ.conj = Φ) (x) (hf : ∀ c, (f c)ᴴ = f c) (c) : (A.gammaTailK Sb r x Φ f c)ᴴ = A.gammaTailK Sb r x Φ f c :=
  restr_herm (realD_herm _ hG _ hΦ (A.tailK_herm hΦ _ hf)) c

/-! ### The potentials -/

variable (Sb r) in
/-- **The potentials `𝐕^t(Y; A^{in}, A^{out})`** of the tail. -/
def tailPot (Y : Finset A.cubes.Idx) (Φ : Quad (TT) N) (fi f : LBond (TT) → Mat) : ℂ :=
  linPair fi (fun Y => walkPot A.cubes (S.L ^ n) (A.gammaTailω Sb) (A.gammaTailK Sb r) Y Φ f) Y

variable (Sb r) in
/-- **The potentials `𝐍^t(Y; A^{out})`** of the outer field alone. -/
def tailOuterPot (Y : Finset A.cubes.Idx) (Φ : Quad (TT) N) (f : LBond (TT) → Mat) : ℂ :=
  quadPair (fun Y => walkPot A.cubes (S.L ^ n) (A.meanω Sb) (A.headK Sb r) Y Φ f)
    (fun Y => walkPot A.cubes (S.L ^ n) (A.gammaTailω Sb) (A.gammaTailK Sb r) Y Φ f) Y

/-- **`eq:tail-potentials`**: `-⟨A^{in}, Γe⟩ = ∑_Y 𝐕^t(Y; A^{in}, A^{out})` at the background. -/
theorem sum_tailPot {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n} {a fi : LBond (TT) → Mat} (h : A.Bg Sb Φ σ)
    (h' : A.Bg (bStarO S n) Φ σ) (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) (hf : ∀ c, f c ∈ G.lieC) (ha : IsInnerMean (ΩD := ΩD) hG Sb Φ σ f a)
    (hfi : ∀ c ∉ ulpS S mw hmw hC Sb, fi c = 0) :
    ∑ Y, A.tailPot Sb r Y Φ fi f = -∑ c, ntr (fi c * GB hG ΩD Φ σ (bStarO S n) (fun c => a c - A.localMean Sb r Φ f c) c) := by
  unfold tailPot
  rw [sum_linPair, sum_walkPot (g := A.cubes) (ρ := S.L ^ n) (ω := A.gammaTailω Sb) (A.gammaTail_hasSum (r := r) h h' hγr hSb hf ha)]
  refine congrArg Neg.neg (sum_congr rfl fun c _ => ?_)
  rw [restr_apply]
  split_ifs with hc
  · rfl
  · rw [hfi c hc, zero_mul, zero_mul]

/-- **The identity of the terms of the outer field alone** (`lem:tail-potentials`(iv)): `-⟨ã, Γe⟩ - ½⟨e, Γe⟩ = ∑_Y 𝐍^t(Y; A^{out})` at the
background. -/
theorem sum_tailOuterPot {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n} {a : LBond (TT) → Mat} (h : A.Bg Sb Φ σ)
    (h' : A.Bg (bStarO S n) Φ σ) (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) (hf : ∀ c, f c ∈ G.lieC) (ha : IsInnerMean (ΩD := ΩD) hG Sb Φ σ f a) :
    ∑ Y, A.tailOuterPot Sb r Y Φ f =
      -∑ c, ntr (A.localMean Sb r Φ f c * GB hG ΩD Φ σ (bStarO S n) (fun c => a c - A.localMean Sb r Φ f c) c) -
        1 / 2 * ∑ c, ntr ((a c - A.localMean Sb r Φ f c) * GB hG ΩD Φ σ (bStarO S n) (fun c => a c - A.localMean Sb r Φ f c) c) := by
  have hb := A.head_hasSum (r := r) h h' hγr hSb hf ha
  have h0 : ∀ c ∉ ulpS S mw hmw hC Sb, A.localMean Sb r Φ f c + (1 / 2 : ℂ) • (a c - A.localMean Sb r Φ f c) = 0 := fun c hc =>
    ((Pi.hasSum.1 hb) c).unique (hasSum_zero.congr_fun fun ι => by
      show (1 - 1 / 2 * tailCf r (A.meanω Sb) ι) • A.meanK Sb ι Φ f c = 0
      rw [A.meanK_off ι hc, smul_zero])
  unfold tailOuterPot
  rw [sum_quadPair, sum_walkPot (g := A.cubes) (ρ := S.L ^ n) (ω := A.meanω Sb) hb, sum_walkPot (g := A.cubes) (ρ := S.L ^ n) (ω := A.gammaTailω Sb) (A.gammaTail_hasSum (r := r) h h' hγr hSb hf ha), mul_sum, ← sum_neg_distrib, ← sum_neg_distrib,
    ← sum_sub_distrib]
  refine sum_congr rfl fun c _ => ?_
  set X := GB hG ΩD Φ σ (bStarO S n) (fun c => a c - A.localMean Sb r Φ f c) c with hX
  have e : ntr ((A.localMean Sb r Φ f c + (1 / 2 : ℂ) • (a c - A.localMean Sb r Φ f c)) * X) =
      ntr (A.localMean Sb r Φ f c * X) + 1 / 2 * ntr ((a c - A.localMean Sb r Φ f c) * X) := by
    rw [add_mul, ntr_add', smul_mul_assoc, ← ntrL_apply ((1 / 2 : ℂ) • _), map_smul, smul_eq_mul, ntrL_apply]
  have e2 : ntr ((A.localMean Sb r Φ f c + (1 / 2 : ℂ) • (a c - A.localMean Sb r Φ f c)) *
      restrBonds (ulpS S mw hmw hC Sb) (GB hG ΩD Φ σ (bStarO S n) fun c => a c - A.localMean Sb r Φ f c) c) =
      ntr ((A.localMean Sb r Φ f c + (1 / 2 : ℂ) • (a c - A.localMean Sb r Φ f c)) * X) := by
    rw [restr_apply]
    split_ifs with hc
    · rfl
    · rw [h0 c hc, zero_mul, zero_mul]
  refine (congrArg Neg.neg (e2.trans e)).trans ?_
  ring

/-! ### The bounds -/

section Bounds

include A

/-- The side of the cubes of `π_n`. -/
theorem side_cubes : (A.cubes.side : ℝ) * eta (TT).L (TT).k = (S.L : ℝ) ^ S.mM * sp S.L S.k n := by
  show ((S.L ^ (S.mM + n) : ℕ) : ℝ) * eta S.L S.k = (S.L : ℝ) ^ S.mM * ((S.L : ℝ) ^ n * eta S.L S.k)
  push_cast
  rw [pow_add]
  ring

theorem last_region : (TT).Ω (n + 1) = ∅ := by
  show (if n + 1 ≤ n then S.Ω (n + 1) else ∅) = ∅
  simp

theorem small_cubes : 4 * ((20 + 2 * F.RW) * sM (TT) n + 2 * (S.L ^ n : ℕ) * eta (TT).L (TT).k) < A.cubes.side * eta (TT).L (TT).k := by
  rw [A.side_cubes]
  have ha : 0 < sp S.L S.k n := Lattices.sp_pos (k := S.k) S.Lpos n
  have h1 : ((20 + 2 * F.RW : ℕ) : ℝ) * S.L * (S.L : ℝ) ^ mw ≤ (S.L : ℝ) ^ S.mM := by exact_mod_cast A.size
  have h2 : (28 : ℝ) ≤ S.L := by exact_mod_cast A.h28
  have hL : 0 < (S.L : ℝ) := by linarith only [h2]
  have h3 : 0 < ((20 + 2 * F.RW : ℕ) : ℝ) * (S.L : ℝ) ^ mw := by positivity
  have h0 : 1 ≤ ((20 + 2 * F.RW : ℕ) : ℝ) * (S.L : ℝ) ^ mw := by
    have h6 : (1 : ℝ) ≤ ((20 + 2 * F.RW : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 20 + 2 * F.RW)
    have h7 : (1 : ℝ) ≤ (S.L : ℝ) ^ mw := one_le_pow₀ (by linarith only [h2])
    exact one_le_mul_of_one_le_of_one_le h6 h7
  have h4 : 4 * (((20 + 2 * F.RW : ℕ) : ℝ) * (S.L : ℝ) ^ mw + 2) < (S.L : ℝ) ^ S.mM := by
    have := mul_le_mul_of_nonneg_right h2 h3.le
    linarith only [this, h1, h3, h0]
  have h5 := mul_lt_mul_of_pos_right h4 ha
  have e : sM (TT) n = (S.L : ℝ) ^ mw * sp S.L S.k n := by
    show ((S.L ^ mw : ℕ) : ℝ) * sp S.L S.k n = _
    push_cast; rfl
  have e' : ((S.L ^ n : ℕ) : ℝ) * eta (TT).L (TT).k = sp S.L S.k n := by push_cast; rfl
  rw [e, mul_assoc 2, e']
  push_cast at h5
  linarith only [h5]

/-- **The number of the bonds of `B^{in}` in a union of cubes** is at most `8M⁴` for each cube. -/
theorem card_bonds_le (Y : Finset A.cubes.Idx) :
    ((univ.filter fun c : LBond (TT) => c ∈ ulpS S mw hmw hC Sb ∧ cm c ∈ cubeSet A.cubes Y).card : ℝ) ≤ 8 * ((S.L : ℝ) ^ S.mM) ^ 4 * #Y := by
  have hn := Nat.le_of_succ_le hj
  have : NeZero (2 * S.L ^ (S.mT + S.k - (0 + n))) := ⟨by have := S.Lpos; positivity⟩
  have ha : 0 < sp S.L S.k n := Lattices.sp_pos (k := S.k) S.Lpos n
  have hp := sp_period S (j := n) hn
  rw [gridSide_zero] at hp
  set P := univ.filter fun y : Site (nn (hS S) S.mT S.k n) => levelPoint S n y ∈ gset S n Y with hPdef
  have h1 := card_lat_points_le (N := 2 * S.L ^ (S.mT + S.k - (0 + n))) ha hp (P.image (levelPoint S n))
    (Y.image (gctr S n)) (S.L ^ S.mM) fun z hz => by
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
      obtain ⟨c, hc, hyc⟩ := Set.mem_iUnion₂.1 (mem_filter.1 hy).2
      exact ⟨levelPoint_mem_lattice S hn y, _, mem_image_of_mem _ hc, hyc⟩
  rw [card_image_of_injective _ (levelPoint_injective S hn)] at h1
  have h2 : (univ.filter fun c : LBond (TT) => c ∈ ulpS S mw hmw hC Sb ∧ cm c ∈ cubeSet A.cubes Y).card ≤ 4 * P.card := by
    refine (card_le_card_of_injOn (t := ((univ : Finset (Fin 4)) ×ˢ P).image fun b => ((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4))
      (fun c => c.1) (fun c hc => ?_) Subtype.val_injective.injOn).trans (card_image_le.trans (le_of_eq (by
        rw [card_product, card_univ, Fintype.card_fin])))
    obtain ⟨⟨b, -, hb⟩, hc2⟩ := (mem_filter.1 hc).2
    refine mem_coe.2 (mem_image.2 ⟨b, mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, ?_⟩⟩, hb⟩)
    have h3 : (TT).ef (cm c) ∈ gset S n Y := (ef_mem_gset_iff (S := S) hn).2 hc2
    have h4 : (TT).ef (cm c) = c.1.2.1 := BlockFormDirichlet.LayerBump.ef_initialFine (TT) c
    rw [h4, ← hb] at h3
    exact h3
  have h3 := h2.trans (Nat.mul_le_mul_left 4 (h1.trans (Nat.mul_le_mul_right _ card_image_le)))
  have h4 : ((univ.filter fun c : LBond (TT) => c ∈ ulpS S mw hmw hC Sb ∧ cm c ∈ cubeSet A.cubes Y).card : ℝ) ≤
      4 * (Y.card * ((S.L : ℝ) ^ S.mM + 1) ^ (4 : ℕ)) := by exact_mod_cast h3
  have hM : (12 : ℝ) ≤ (S.L : ℝ) ^ S.mM := by
    have h5 : (12 : ℝ) ≤ (S.L : ℝ) ^ mw := by exact_mod_cast A.hM
    exact h5.trans (pow_le_pow_right₀ (by exact_mod_cast S.Lpos) hmw)
  have h5 : ((S.L : ℝ) ^ S.mM + 1) ^ (4 : ℕ) ≤ 2 * ((S.L : ℝ) ^ S.mM) ^ (4 : ℕ) := by
    refine (pow_le_pow_left₀ (by positivity) (show (S.L : ℝ) ^ S.mM + 1 ≤ 7 / 6 * (S.L : ℝ) ^ S.mM by
      linarith only [hM]) 4).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have h6 := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) Y.card)
  linarith only [h4, h6]

end Bounds

/-- The pair is admissible on `Y`. -/
abbrev AdmOn (Y : Finset A.cubes.Idx) (Φ : Quad (TT) N) : Prop :=
  Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (cubeSet A.cubes Y) Φ

theorem cubeSet_mono {Y Y' : Finset A.cubes.Idx} (h : Y' ⊆ Y) : cubeSet A.cubes Y' ⊆ cubeSet A.cubes Y := fun _ hx => h hx

section Properties

variable (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) {Y : Finset A.cubes.Idx}

include hγr hSb

theorem head_isPlaced (hΦ : A.AdmOn Y Φ) : IsPlaced (fun Y => walkPot A.cubes (S.L ^ n) (A.meanω Sb) (A.headK Sb r) Y Φ f) Y := fun Y' hY' c hc => by
  obtain ⟨b, hb⟩ := A.head_family (r := r) hγr hSb
  exact ⟨not_not.1 fun h => hc (congrFun (walkPot_of_not_isConn h Φ f) c), not_not.1 fun h => hc (walkPot_eq_zero hb A.hRM A.hsep
    (by linarith only [F.δI_pos]) (hΦ.mono (A.cubeSet_mono hY')) f fun h' => h h'.1)⟩

theorem gammaTail_isPlaced (hΦ : A.AdmOn Y Φ) :
    IsPlaced (fun Y => walkPot A.cubes (S.L ^ n) (A.gammaTailω Sb) (A.gammaTailK Sb r) Y Φ f) Y := fun Y' hY' c hc => by
  obtain ⟨b, hb⟩ := A.gammaTail_family (r := r) hγr hSb
  exact ⟨not_not.1 fun h => hc (congrFun (walkPot_of_not_isConn h Φ f) c), not_not.1 fun h => hc (walkPot_eq_zero hb A.hRM A.hsep
    (by linarith only [F.δI_pos]) (hΦ.mono (A.cubeSet_mono hY')) f fun h' => h h'.1)⟩

/-- The terms of `Γe` at a union, with the small factor. -/
theorem norm_gammaTail_le {κ : ℝ} (hκ : 0 ≤ κ) (hκM : 2 ^ 17 * (3 * κ) ≤ F.δI * (S.L : ℝ) ^ S.mM) (hΦ : A.AdmOn Y Φ) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : ∀ c, cm c ∈ cubeSet A.cubes Y → ‖f c‖ ≤ t) (c : LBond (TT)) :
    ‖walkPot A.cubes (S.L ^ n) (A.gammaTailω Sb) (A.gammaTailK Sb r) Y Φ f c‖ ≤ countND F.RW * F.gammaTailC (TT) CD * (TT).toContSeq.c1 (1 / 2) (F.δI / 4) *
      Real.exp (45 * κ) * Real.exp (-(F.δI / 16 * (r - 2 * diamC (TT) F.RW))) * t * Real.exp (-(κ * A.cubes.linSize Y)) := by
  obtain ⟨b, hb⟩ := A.gammaTail_family (r := r) hγr hSb
  have hI := F.δI_pos
  have ha : 0 < sp S.L S.k n := Lattices.sp_pos (k := S.k) S.Lpos n
  have h := norm_walkPot_le hb A.hRM A.hsep (by linarith only [hI]) A.last_region A.small_cubes hκ (by
      rw [A.side_cubes]
      have := mul_le_mul_of_nonneg_right hκM ha.le
      show 2 ^ 14 * (3 * κ) * sp S.L S.k n ≤ _
      linarith only [this]) (A.r1_of (by linarith only [hI])) (fun x => (A.gammaTail_long (r := r) x).imp_left fun h Φ _ => h Φ) hΦ ht0 ht c
  rw [show F.δI / 2 / 2 / 4 = F.δI / 16 by ring, show F.δI / 2 / 2 = F.δI / 4 by ring] at h
  exact h.trans (le_of_eq (by ring))

/-- The terms of `ã + e/2` at a union. -/
theorem norm_head_le {κ : ℝ} (hκ : 0 ≤ κ) (hκM : 2 ^ 17 * (3 * κ) ≤ F.δI * (S.L : ℝ) ^ S.mM) (hΦ : A.AdmOn Y Φ) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : ∀ c, cm c ∈ cubeSet A.cubes Y → ‖f c‖ ≤ t) (c : LBond (TT)) :
    ‖walkPot A.cubes (S.L ^ n) (A.meanω Sb) (A.headK Sb r) Y Φ f c‖ ≤ countND F.RW * F.meanC (TT) CD * (TT).toContSeq.c1 (1 / 2) (F.δI / 2) *
      Real.exp (45 * κ) * t * Real.exp (-(κ * A.cubes.linSize Y)) := by
  obtain ⟨b, hb⟩ := A.head_family (r := r) hγr hSb
  have hI := F.δI_pos
  have ha : 0 < sp S.L S.k n := Lattices.sp_pos (k := S.k) S.Lpos n
  have h := norm_walkPot_le hb A.hRM A.hsep (by linarith only [hI]) A.last_region A.small_cubes hκ (by
      rw [A.side_cubes]
      have := mul_le_mul_of_nonneg_right hκM ha.le
      have h2 : 0 ≤ F.δI * (S.L : ℝ) ^ S.mM * sp S.L S.k n := by positivity
      show 2 ^ 14 * (3 * κ) * sp S.L S.k n ≤ _
      linarith only [this, h2]) (A.r1_of (by linarith only [hI])) (ℓ := 0) (fun ι => Or.inr fun y y' => RWalk.dist_nonneg _ y y') hΦ ht0 ht c
  rw [mul_zero, neg_zero, Real.exp_zero, mul_one] at h
  exact h.trans (le_of_eq (by ring))

/-- **`eq:tail-potentials-bound`**, with the constants of the families. -/
theorem norm_tailPot_le {κ : ℝ} (hκ : 0 ≤ κ) (hκM : 2 ^ 17 * (3 * (κ + 1)) ≤ F.δI * (S.L : ℝ) ^ S.mM) (hΦ : A.AdmOn Y Φ)
    {fi : LBond (TT) → Mat} (hfi : ∀ c ∉ ulpS S mw hmw hC Sb, fi c = 0) {ti t : ℝ} (hti0 : 0 ≤ ti) (ht0 : 0 ≤ t)
    (hti : ∀ c, cm c ∈ cubeSet A.cubes Y → ‖fi c‖ ≤ ti) (ht : ∀ c, cm c ∈ cubeSet A.cubes Y → ‖f c‖ ≤ t) :
    ‖A.tailPot Sb r Y Φ fi f‖ ≤ 2 ^ 9 * (8 * ((S.L : ℝ) ^ S.mM) ^ 4) * (countND F.RW * F.gammaTailC (TT) CD *
      (TT).toContSeq.c1 (1 / 2) (F.δI / 4) * Real.exp (45 * (κ + 1)) * Real.exp (-(F.δI / 16 * (r - 2 * diamC (TT) F.RW))) * t) * ti *
        Real.exp (-(κ * A.cubes.linSize Y)) := by
  obtain ⟨b, hb⟩ := A.gammaTail_family (r := r) hγr hSb
  have hB := majorant_nonneg hb
  have hND : 0 ≤ countND F.RW := by unfold countND; positivity
  have hc1 := (c1_pos (TT) (α := 1 / 2) (δ := F.δI / 4) (by norm_num) (by linarith only [F.δI_pos])).le
  exact norm_linPair_le (by positivity) A.card_bonds_le (A.gammaTail_isPlaced hγr hSb hΦ) hfi hti0 (by positivity) hti
    (A.norm_gammaTail_le hγr hSb (by linarith only [hκ]) hκM hΦ ht0 ht)

/-- **`eq:tail-outer-bound`**, with the constants of the families. -/
theorem norm_tailOuterPot_le {κ κ₀ : ℝ} (hκ : 0 ≤ κ) (hκ₀ : 2 ^ 9 * (6 * Real.log 2 + 1) ≤ κ₀)
    (hκM : 2 ^ 17 * (3 * (κ + 1 + κ₀)) ≤ F.δI * (S.L : ℝ) ^ S.mM) (hΦ : A.AdmOn Y Φ) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : ∀ c, cm c ∈ cubeSet A.cubes Y → ‖f c‖ ≤ t) :
    ‖A.tailOuterPot Sb r Y Φ f‖ ≤ 2 ^ 9 * (8 * ((S.L : ℝ) ^ S.mM) ^ 4) * (2 ^ (6 * 2 ^ 10) + 1) ^ 2 *
      ((countND F.RW * F.meanC (TT) CD * (TT).toContSeq.c1 (1 / 2) (F.δI / 2) * Real.exp (45 * (κ + 1 + κ₀)) * t) *
        (countND F.RW * F.gammaTailC (TT) CD * (TT).toContSeq.c1 (1 / 2) (F.δI / 4) * Real.exp (45 * (κ + 1 + κ₀)) *
          Real.exp (-(F.δI / 16 * (r - 2 * diamC (TT) F.RW))) * t)) * Real.exp (3 * (κ + 1)) * Real.exp (-(κ * A.cubes.linSize Y)) := by
  obtain ⟨b, hb⟩ := A.gammaTail_family (r := r) hγr hSb
  obtain ⟨b', hb'⟩ := A.head_family (r := r) hγr hSb
  have hB := majorant_nonneg hb
  have hB' := majorant_nonneg hb'
  have hND : 0 ≤ countND F.RW := by unfold countND; positivity
  have hc1 := (c1_pos (TT) (α := 1 / 2) (δ := F.δI / 4) (by norm_num) (by linarith only [F.δI_pos])).le
  have hc2 := (c1_pos (TT) (α := 1 / 2) (δ := F.δI / 2) (by norm_num) (by linarith only [F.δI_pos])).le
  have hk : 0 ≤ κ + 1 + κ₀ := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    linarith only [hκ, hκ₀, this]
  exact norm_quadPair_le (R := ulpS S mw hmw hC Sb) (by positivity) A.card_bonds_le (A.head_isPlaced hγr hSb hΦ) (A.gammaTail_isPlaced hγr hSb hΦ)
    (fun Y' hY' c hc => (walkPot_hasSum hb A.hRM A.hsep (by linarith only [F.δI_pos]) (hΦ.mono (A.cubeSet_mono hY')) f c).unique
      (hasSum_zero.congr_fun fun ι => A.gammaTailK_off ι.1 hc)) hκ (by positivity) (by positivity) hκ₀
    (fun Y' hY' c => A.norm_head_le hγr hSb hk hκM (hΦ.mono (A.cubeSet_mono hY')) ht0 (fun c hc => ht c (A.cubeSet_mono hY' hc)) c)
    fun Y' hY' c => A.norm_gammaTail_le hγr hSb hk hκM (hΦ.mono (A.cubeSet_mono hY')) ht0 (fun c hc => ht c (A.cubeSet_mono hY' hc)) c

/-- **The locality** of the two potentials: they depend on the pair and on the fields on the part of `Y` in the zone of the walks only. -/
theorem tailPot_congr (hΦ : A.AdmOn Y Φ) {Φ' : Quad (TT) N} (hE : Φ.EqOn Φ' (cubeSet A.cubes Y ∩ walkZone A.hD F.RW)) {fi fi' f' : LBond (TT) → Mat}
    (hfi : ∀ c, cm c ∈ cubeSet A.cubes Y ∩ walkZone A.hD F.RW → fi c = fi' c) (hf : ∀ c, cm c ∈ cubeSet A.cubes Y ∩ walkZone A.hD F.RW → f c = f' c) :
    A.tailPot Sb r Y Φ fi f = A.tailPot Sb r Y Φ' fi' f' := by
  obtain ⟨b, hb⟩ := A.gammaTail_family (r := r) hγr hSb
  have e := walkPot_congr (ρ := S.L ^ n) hb hΦ hE hf
  refine congrArg Neg.neg (sum_congr rfl fun c _ => ?_)
  by_cases hc : cm c ∈ cubeSet A.cubes Y ∩ walkZone A.hD F.RW
  · rw [hfi c hc]
    exact congrArg (fun P : LBond (TT) → Mat => ntr (fi' c * P c)) e
  · have h0 : walkPot A.cubes (S.L ^ n) (A.gammaTailω Sb) (A.gammaTailK Sb r) Y Φ f c = 0 :=
      walkPot_eq_zero hb A.hRM A.hsep (by linarith only [F.δI_pos]) hΦ f hc
    have h1 := (congrFun e c).symm.trans h0
    refine (congrArg (fun Z => ntr (fi c * Z)) h0).trans (Eq.trans ?_ (congrArg (fun Z => ntr (fi' c * Z)) h1).symm)
    simp only [mul_zero]

theorem tailOuterPot_congr (hΦ : A.AdmOn Y Φ) {Φ' : Quad (TT) N} (hE : Φ.EqOn Φ' (cubeSet A.cubes Y ∩ walkZone A.hD F.RW)) {f' : LBond (TT) → Mat}
    (hf : ∀ c, cm c ∈ cubeSet A.cubes Y ∩ walkZone A.hD F.RW → f c = f' c) : A.tailOuterPot Sb r Y Φ f = A.tailOuterPot Sb r Y Φ' f' := by
  obtain ⟨b, hb⟩ := A.gammaTail_family (r := r) hγr hSb
  obtain ⟨b', hb'⟩ := A.head_family (r := r) hγr hSb
  refine congrArg Neg.neg (sum_congr rfl fun q hq => sum_congr rfl fun c _ => ?_)
  have hq' := (mem_filter.1 hq).2
  have h1 := A.cubeSet_mono (hq' ▸ subset_union_left : q.1 ⊆ Y)
  have h2 := A.cubeSet_mono (hq' ▸ subset_union_right : q.2 ⊆ Y)
  exact congrArg₂ (fun P Q : LBond (TT) → Mat => ntr (P c * Q c)) (walkPot_congr hb' (hΦ.mono h1) (hE.mono (Set.inter_subset_inter_left _ h1)) fun c hc => hf c ⟨h1 hc.1, hc.2⟩)
    (walkPot_congr hb (hΦ.mono h2) (hE.mono (Set.inter_subset_inter_left _ h2)) fun c hc => hf c ⟨h2 hc.1, hc.2⟩)

/-- **The gauge invariance** of the two potentials. -/
theorem tailPot_gauge (hΦ : A.AdmOn Y Φ) (u : Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (hu : ∀ x, u x ∈ G.complexified)
    (hΦu : A.AdmOn Y (Φ.gauge u)) (fi : LBond (TT) → Mat) :
    A.tailPot Sb r Y (Φ.gauge u) (fun c => Ad (u (cm c)) (fi c)) (fun c => Ad (u (cm c)) (f c)) = A.tailPot Sb r Y Φ fi f := by
  obtain ⟨b, hb⟩ := A.gammaTail_family (r := r) hγr hSb
  exact linPair_gauge u fun c => walkPot_gauge hb A.hRM A.hsep (by linarith only [F.δI_pos]) hΦ u hu hΦu f c

theorem tailOuterPot_gauge (hΦ : A.AdmOn Y Φ) (u : Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hu : ∀ x, u x ∈ G.complexified) (hΦu : A.AdmOn Y (Φ.gauge u)) :
    A.tailOuterPot Sb r Y (Φ.gauge u) (fun c => Ad (u (cm c)) (f c)) = A.tailOuterPot Sb r Y Φ f := by
  obtain ⟨b, hb⟩ := A.gammaTail_family (r := r) hγr hSb
  obtain ⟨b', hb'⟩ := A.head_family (r := r) hγr hSb
  exact quadPair_gauge u
    (fun Y' hY' c => walkPot_gauge hb' A.hRM A.hsep (by linarith only [F.δI_pos]) (hΦ.mono (A.cubeSet_mono hY')) u hu
      (hΦu.mono (A.cubeSet_mono hY')) f c)
    fun Y' hY' c => walkPot_gauge hb A.hRM A.hsep (by linarith only [F.δI_pos]) (hΦ.mono (A.cubeSet_mono hY')) u hu
      (hΦu.mono (A.cubeSet_mono hY')) f c

/-- **The reality** of the two potentials at a real pair and Hermitean fields. -/
theorem tailPot_real (hΦ : A.AdmOn Y Φ) (hr : Φ.conj = Φ) {fi : LBond (TT) → Mat} (hfi : ∀ c, (fi c)ᴴ = fi c) (hf : ∀ c, (f c)ᴴ = f c) :
    starRingEnd ℂ (A.tailPot Sb r Y Φ fi f) = A.tailPot Sb r Y Φ fi f := by
  obtain ⟨b, hb⟩ := A.gammaTail_family (r := r) hγr hSb
  exact linPair_real hfi fun c => walkPot_herm hb A.hRM A.hsep (by linarith only [F.δI_pos]) hΦ fun x => A.gammaTailK_herm hr x hf c

theorem tailOuterPot_real (hΦ : A.AdmOn Y Φ) (hr : Φ.conj = Φ) (hf : ∀ c, (f c)ᴴ = f c) :
    starRingEnd ℂ (A.tailOuterPot Sb r Y Φ f) = A.tailOuterPot Sb r Y Φ f := by
  obtain ⟨b, hb⟩ := A.gammaTail_family (r := r) hγr hSb
  obtain ⟨b', hb'⟩ := A.head_family (r := r) hγr hSb
  exact quadPair_real
    (fun Y' hY' c => walkPot_herm hb' A.hRM A.hsep (by linarith only [F.δI_pos]) (hΦ.mono (A.cubeSet_mono hY')) fun x => A.headK_herm hr x hf c)
    fun Y' hY' c => walkPot_herm hb A.hRM A.hsep (by linarith only [F.δI_pos]) (hΦ.mono (A.cubeSet_mono hY')) fun x => A.gammaTailK_herm hr x hf c

variable (U : Config N (SequenceAverages.N0 (TT))) (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
    Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT))) {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
  (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
    Form1 N (SequenceAverages.N0 (TT)))) (hv : ∀ w, LieCQuad G (v + φ w)) (hadm : A.AdmOn Y (Quad.move U v))

include hv hadm

/-- **The holomorphy** of the two potentials in the pair. -/
theorem tailPot_analyticAt (fi : LBond (TT) → Mat) : AnalyticAt ℂ (fun w => A.tailPot Sb r Y (Quad.move U (v + φ w)) fi f) 0 := by
  obtain ⟨b, hb⟩ := A.gammaTail_family (r := r) hγr hSb
  exact linPair_analyticAt (f := fun _ => fi) (fun _ => analyticAt_const) fun c =>
    walkPot_analyticAt hb A.hRM (by linarith only [F.δI_pos]) A.loc U v f c φ hv hadm

theorem tailOuterPot_analyticAt : AnalyticAt ℂ (fun w => A.tailOuterPot Sb r Y (Quad.move U (v + φ w)) f) 0 := by
  obtain ⟨b, hb⟩ := A.gammaTail_family (r := r) hγr hSb
  obtain ⟨b', hb'⟩ := A.head_family (r := r) hγr hSb
  exact quadPair_analyticAt
    (fun Y' hY' c => walkPot_analyticAt hb' A.hRM (by linarith only [F.δI_pos]) A.loc U v f c φ hv (hadm.mono (A.cubeSet_mono hY')))
    fun Y' hY' c => walkPot_analyticAt hb A.hRM (by linarith only [F.δI_pos]) A.loc U v f c φ hv (hadm.mono (A.cubeSet_mono hY'))

end Properties

end ActStep

end CoreLean.WalkFamilies

end
