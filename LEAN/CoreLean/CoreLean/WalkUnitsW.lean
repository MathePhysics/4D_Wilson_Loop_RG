/-
`lem:walk-units`(i) as block bounds of the factors with one difference or the Laplacian on the result (BALABAN_CORE.tex,
the proof of `thm:walks`(iv)): `D_{𝐔,ρ}F`, `D^*_{𝐔,ρ}F`, `Δ_𝐔F` vanish on the blocks of the points outside `ptsB` and are
bounded on the blocks of `ptsB` by `b(y)Σ_z e^{-(7/8)δd(y, z)}[μ]_z`, with `b(y)` independent of the cube.

* `Ffac_eq_FU`: the first factor of the walks is `FU` for the cubes of `𝒟`;
* `hW_zero_of_not_ptsB`, `Ffac_zero`, `DF_vanish`: the vanishing off `ptsB`;
* `Cuw1`, `Cuw2`, `mh1_le`, `mh2_le`, `Cu1_le`, `Cu2_le`: the constants uniform in the cube (`m₁a_y ≤ K₁L/L^{m_M}`,
  `m₂a_y² ≤ K₂L⁴/L^{m_M}`);
* `DFfac_bound`: the bounds on `ptsB`.
-/
module

public import CoreLean.WalkUnitsS
public import CoreLean.WalkTheorem

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity WalksG

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The constant of the bounds of `lem:walk-units`(i) with one difference, uniform in the cube:
`((2Le^{(7/8)δ(L+4)}C_g + 8e^{(7/8)δ(L+2)}C_v) + 2K₁L^{1-m_M}e^{(7/8)δ(L+2)}C_v)a_j`. -/
def Cuw1 (T S : SeqDom) (N : ℕ) (δ α₁ C1 : ℝ) (j : ℕ) : ℝ :=
  ((2 * T.L * Real.exp (7 / 8 * δ * (T.L + 4)) * Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ +
      8 * Real.exp (7 / 8 * δ * (T.L + 2)) * Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4)) +
    2 * ((776 * max C1 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM) * Real.exp (7 / 8 * δ * (T.L + 2)) *
      Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4)) * (T.L : ℝ) ^ j

/-- The constant of the bound of `Δ_𝐔F`, uniform in the cube and the scale. -/
def Cuw2 (T S : SeqDom) (N : ℕ) (δ α₁ C1 C2 : ℝ) : ℝ :=
  CDel T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) +
    4 * ((776 * max C1 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM * (1 + 2 * T.L * Real.exp (7 / 8 * δ * (T.L + 4))) *
        Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ +
      (1000 * C2 + 6000000 * max C1 3 ^ 2) * S.L ^ 4 / (S.L : ℝ) ^ S.mM * Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4))

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
  (heM : e + 1 ≤ S.mM)

lemma scale_eq (q : (WalkBridge.toScales S hM hR).Idx) :
    (WalkBridge.toScales S hM hR).s q.1 = ((S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ)) * eta S.L S.k := by
  show sM S q.1 = _
  simp only [sM, sp]; push_cast; ring

/-- `m₁a_j ≤ K₁L/L^{m_M}` for `j ≤ j(□) + 1`. -/
lemma mh1_le (q : (WalkBridge.toScales S hM hR).Idx) (C1 : ℝ) {j : ℕ} (hj : j ≤ (q.1 : ℕ) + 1) :
    mh1 hM hR (q := q) C1 * (S.L : ℝ) ^ j ≤ (776 * max C1 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM := by
  have heta := eta_pos (k := S.k) S.Lpos
  have hLp : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have e1 : mh1 hM hR (q := q) C1 = (776 * max C1 3 * S.L + 3) / ((S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ)) := by
    simp only [mh1, scale_eq hM hR q]
    field_simp
  have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hC3 : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
  set K1 := 776 * max C1 3 * S.L + 3
  have hK1 : 0 ≤ K1 := by positivity
  set P := (S.L : ℝ) ^ S.mM
  set Q := (S.L : ℝ) ^ (q.1 : ℕ)
  have hP : 0 < P := by positivity
  have hQ : 0 < Q := by positivity
  have hpow : (S.L : ℝ) ^ j ≤ (S.L : ℝ) * Q := by
    calc (S.L : ℝ) ^ j ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) := pow_le_pow_right₀ (by linarith) hj
      _ = _ := by ring
  rw [e1]
  have hXQ : (S.L : ℝ) ^ j / (P * Q) ≤ S.L / P := by
    rw [div_le_div_iff₀ (by positivity) hP]
    nlinarith [mul_le_mul_of_nonneg_left hpow hP.le]
  calc K1 / (P * Q) * (S.L : ℝ) ^ j = K1 * ((S.L : ℝ) ^ j / (P * Q)) := by ring
    _ ≤ K1 * (S.L / P) := mul_le_mul_of_nonneg_left hXQ hK1
    _ = K1 * S.L / P := by ring

/-- `m₂a_j² ≤ K₂L⁴/L^{m_M}` for `j ≤ j(□) + 1`. -/
lemma mh2_le (q : (WalkBridge.toScales S hM hR).Idx) (C1 C2 : ℝ) (hC20 : 0 ≤ C2) {j : ℕ}
    (hj : j ≤ (q.1 : ℕ) + 1) :
    mh2 hM hR (q := q) C1 C2 * (S.L : ℝ) ^ (2 * j) ≤
      (1000 * C2 + 6000000 * max C1 3 ^ 2) * S.L ^ 4 / (S.L : ℝ) ^ S.mM := by
  have heta := eta_pos (k := S.k) S.Lpos
  have hLp : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have e1 : mh2 hM hR (q := q) C1 C2 = (1000 * C2 + 6000000 * max C1 3 ^ 2) * (S.L : ℝ) ^ 2 /
      ((S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ)) ^ 2 := by
    simp only [mh2, scale_eq hM hR q]
    field_simp
  have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  set K2 := 1000 * C2 + 6000000 * max C1 3 ^ 2
  have hK2 : 0 ≤ K2 := by positivity
  set P := (S.L : ℝ) ^ S.mM
  set Q := (S.L : ℝ) ^ (q.1 : ℕ)
  have hP : 0 < P := by positivity
  have hQ : 0 < Q := by positivity
  have hM1 : (1 : ℝ) ≤ P := one_le_pow₀ (by linarith)
  set X := (S.L : ℝ) ^ j with hXd
  have hpow : X ≤ (S.L : ℝ) * Q := by
    calc X ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) := pow_le_pow_right₀ (by linarith) hj
      _ = _ := by ring
  have hX2 : (S.L : ℝ) ^ (2 * j) = X ^ 2 := by rw [hXd, ← pow_mul, mul_comm]
  rw [e1, hX2]
  have hXQ : X / (P * Q) ≤ S.L / P := by
    rw [div_le_div_iff₀ (by positivity) hP]
    nlinarith [mul_le_mul_of_nonneg_left hpow hP.le]
  have h0 : 0 ≤ X / (P * Q) := by positivity
  have h2 : (X / (P * Q)) ^ 2 ≤ ((S.L : ℝ) / P) ^ 2 := pow_le_pow_left₀ h0 hXQ 2
  have h3 : ((S.L : ℝ) / P) ^ 2 ≤ (S.L : ℝ) ^ 2 / P := by
    rw [div_pow, div_le_div_iff₀ (by positivity) hP]
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (S.L : ℝ)) hP.le) (sub_nonneg.2 hM1)]
  calc K2 * (S.L : ℝ) ^ 2 / (P * Q) ^ 2 * X ^ 2 = K2 * (S.L : ℝ) ^ 2 * (X / (P * Q)) ^ 2 := by
        rw [div_pow]; ring
    _ ≤ K2 * (S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ 2 / P) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
    _ = K2 * S.L ^ 4 / P := by ring

/-- **`Cu1` by the uniform constant.** -/
lemma Cu1_le (T : SeqDom) (hT : T.L = S.L) (q : (WalkBridge.toScales S hM hR).Idx) (δ α₁ C1 : ℝ) (hδ : 0 ≤ δ)
    (hCv : 0 ≤ Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4)) {j : ℕ} (hj : j ≤ (q.1 : ℕ) + 1) :
    Cu1 T N δ α₁ (mh1 hM hR (q := q) C1) j ≤ Cuw1 T S N δ α₁ C1 j := by
  have hm : mh1 hM hR (q := q) C1 * (T.L : ℝ) ^ j ≤ (776 * max C1 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM := by
    rw [hT]; exact mh1_le hM hR q C1 hj
  set m1 := mh1 hM hR (q := q) C1
  set X := (T.L : ℝ) ^ j
  set Km := (776 * max C1 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM
  set E2 := Real.exp (7 / 8 * δ * (T.L + 2))
  set cv := Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4)
  have hX : 0 ≤ X := by positivity
  have hE : 0 ≤ E2 := (Real.exp_pos _).le
  have hX2 : (T.L : ℝ) ^ (2 * j) = X * X := by rw [two_mul, pow_add]
  unfold Cu1 Cuw1
  rw [hX2]
  have := mul_le_mul_of_nonneg_left hm (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hE) hCv) hX)
  nlinarith [this]

/-- **`Cu2` by the uniform constant.** -/
lemma Cu2_le (T : SeqDom) (hT : T.L = S.L) (q : (WalkBridge.toScales S hM hR).Idx) (δ α₁ C1 C2 : ℝ) (hC20 : 0 ≤ C2)
    (hCv : 0 ≤ Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4)) (hCg : 0 ≤ Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁)
    {j : ℕ} (hj : j ≤ (q.1 : ℕ) + 1) :
    Cu2 T N δ α₁ (mh1 hM hR (q := q) C1) (mh2 hM hR (q := q) C1 C2) j ≤ Cuw2 T S N δ α₁ C1 C2 := by
  have hm1 : mh1 hM hR (q := q) C1 * (T.L : ℝ) ^ j ≤ (776 * max C1 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM := by
    rw [hT]; exact mh1_le hM hR q C1 hj
  have hm2 : mh2 hM hR (q := q) C1 C2 * (T.L : ℝ) ^ (2 * j) ≤
      (1000 * C2 + 6000000 * max C1 3 ^ 2) * S.L ^ 4 / (S.L : ℝ) ^ S.mM := by
    rw [hT]; exact mh2_le hM hR q C1 C2 hC20 hj
  have hL0 : (0 : ℝ) ≤ T.L := by positivity
  have hE : 0 ≤ 1 + 2 * T.L * Real.exp (7 / 8 * δ * (T.L + 4)) := by positivity
  unfold Cu2 Cuw2
  have k1 := mul_le_mul_of_nonneg_right hm1 (mul_nonneg hE hCg)
  have k2 := mul_le_mul_of_nonneg_right hm2 hCv
  nlinarith [k1, k2]

/-- The first factor of the walks is `FU` for the cubes of `𝒟`. -/
lemma Ffac_eq_FU [NeZero N] (U : Config N (SequenceAverages.N0 S)) {q : (WalkBridge.toScales S hM hR).Idx}
    (hq : (WalkBridge.toDomains S hM hR).InD q) (μ : Site (SequenceAverages.N0 S) → Mat) :
    Ffac (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q μ = FU hM hR hq hme heM U μ := by
  funext x
  change hmul (hW S hM hR q) (GC hM hR hme heM U q (hmul (hW S hM hR q) μ)) x = _
  rw [GC_apply hM hR hme heM U hq]
  rfl

/-- Off `ptsB`, `h_□` vanishes within the distance `1` of the block. -/
lemma hW_zero_of_not_ptsB (q : (WalkBridge.toScales S hM hR).Idx) {y : Bp S} (hy : y ∉ ptsB hM hR q)
    {x : Site (SequenceAverages.N0 S)} (hx : x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y.1) y.1)
    {w : Site (SequenceAverages.N0 S)} (hw : Blocks.dinf w x ≤ 1) : hW S hM hR q w = 0 := by
  classical
  by_contra hne
  apply hy
  rw [mem_ptsB]
  unfold ptsQ
  simp only [Finset.mem_filter]
  exact ⟨y.2, x, bc_of_mem_blk S.toDomSeq y.2 hx, w, hw, hne⟩

lemma Ffac_zero (U : Config N (SequenceAverages.N0 S)) (q : (WalkBridge.toScales S hM hR).Idx)
    (μ : Site (SequenceAverages.N0 S) → Mat) {z : Site (SequenceAverages.N0 S)} (hz : hW S hM hR q z = 0) :
    Ffac (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q μ z = 0 := by
  change hmul (hW S hM hR q) (GC hM hR hme heM U q (hmul (hW S hM hR q) μ)) z = 0
  simp [hmul, hz]

/-- **`D_{𝐔,ρ}F`, `D^*_{𝐔,ρ}F`, `Δ_𝐔F` vanish on the blocks of the points outside `ptsB`.** -/
lemma DF_vanish (U : Config N (SequenceAverages.N0 S)) (q : (WalkBridge.toScales S hM hR).Idx)
    (μ : Site (SequenceAverages.N0 S) → Mat) {y : Bp S} (hy : y ∉ ptsB hM hR q) (ρ : Fin 4) :
    nrmB S (Dfw 1 U ρ (Ffac (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q μ)) y = 0 ∧
      nrmB S (Dbw 1 U ρ (Ffac (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q μ)) y = 0 ∧
      nrmB S (Lap 1 U (Ffac (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q μ)) y = 0 := by
  set v := Ffac (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q μ
  have hz : ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y.1) y.1, ∀ w, Blocks.dinf w x ≤ 1 → v w = 0 :=
    fun x hx w hw => Ffac_zero hM hR hme heM U q μ (hW_zero_of_not_ptsB hM hR q hy hx hw)
  have h0 : ∀ x, Blocks.dinf x x ≤ 1 := fun x => by rw [dinf_self'' S x]; omega
  have hp : ∀ x μ', Blocks.dinf (x + unit _ μ') x ≤ 1 := fun x μ' => SFBounds.dinf_add_unit' S x μ'
  have hm : ∀ x μ', Blocks.dinf (x - unit _ μ') x ≤ 1 := fun x μ' => by
    have := SFBounds.dinf_add_unit' S (x - unit _ μ') μ'
    rwa [sub_add_cancel, Blocks.dinf_comm] at this
  refine ⟨le_antisymm (nrmB_le_of le_rfl fun x hx => ?_) (nrmB_nonneg _ _),
    le_antisymm (nrmB_le_of le_rfl fun x hx => ?_) (nrmB_nonneg _ _),
    le_antisymm (nrmB_le_of le_rfl fun x hx => ?_) (nrmB_nonneg _ _)⟩
  · simp [Dfw, hz x hx x (h0 x), hz x hx _ (hp x ρ), Ad]
  · simp [Dbw, hz x hx x (h0 x), hz x hx _ (hm x ρ), Ad]
  · have e : ∀ μ', Dbw 1 U μ' (Dfw 1 U μ' v) x = 0 := fun μ' => by
      simp [Dbw, Dfw, hz x hx x (h0 x), hz x hx _ (hp x μ'), hz x hx _ (hm x μ'), Ad]
    simp [Lap, e]

/-- `C_Δ ≥ 0` (from `C_v ≥ 0`). -/
lemma CDel_nonneg (T : SeqDom) {δ : ℝ} (hδ : 0 < δ) (hCv : 0 ≤ Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4)) :
    0 ≤ CDel T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) := by
  have hL : (1 : ℝ) ≤ T.L := by exact_mod_cast (show 1 ≤ T.L by have := T.three_le_L; omega)
  have hCs : 0 < Csc T N := by unfold Csc; positivity
  have hpre : 0 < 16 * (T.L : ℝ) ^ 5 * Real.exp (2 * δ) * Csc T N := by positivity
  have hC2 : 0 ≤ SFBounds.C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) := by
    by_contra h
    push_neg at h
    have := mul_neg_of_pos_of_neg hpre h
    unfold Cv at hCv
    linarith
  have hCF : 0 ≤ CF T δ := by unfold CF Summation.ContSeq.c1; positivity
  have a1 : 0 ≤ Csc T N * SFBounds.C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * T.L * Real.exp T.L :=
    mul_nonneg (mul_nonneg (mul_nonneg hCs.le hC2) (by positivity)) (Real.exp_pos _).le
  have a2 : 0 ≤ Csc T N * CF T δ := mul_nonneg hCs.le hCF
  have a3 := mul_nonneg hpre.le (add_nonneg a1 a2)
  unfold CDel
  linarith
/-- **The block bounds of `D_{𝐔,ρ}F`, `D^*_{𝐔,ρ}F`, `Δ_𝐔F` on `ptsB`**, with the constants `√N Cuw1 a_{j(y)}` and
`√N Cuw2`, given the data of `cube_fine_ops_U` (`r = 0`). -/
theorem DFfac_bound [NeZero N] (hM3 : 3 ≤ S.mM) (U : Config N (SequenceAverages.N0 S))
    {q : (WalkBridge.toScales S hM hR).Idx} (hq : (WalkBridge.toDomains S hM hR).InD q)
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
    {C1 C2 : ℝ} (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C2 * (|a| * |b|))
    (μ : Site (SequenceAverages.N0 S) → Mat) {y : Bp S} (hy : y ∈ ptsB hM hR q) (ρ : Fin 4) :
    nrmB S (Dfw 1 U ρ (Ffac (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q μ)) y ≤
        Real.sqrt N * Cuw1 (cubeT hM hR hq hme heM) S N δ α₁ C1 ((S.toDomSeq).sc y.1) *
          ∑ z ∈ ptsB hM hR q, Real.exp (-(7 / 8 * δ * S.dF y.1 z.1)) * nrmB S μ z ∧
      nrmB S (Dbw 1 U ρ (Ffac (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q μ)) y ≤
        Real.sqrt N * Cuw1 (cubeT hM hR hq hme heM) S N δ α₁ C1 ((S.toDomSeq).sc y.1) *
          ∑ z ∈ ptsB hM hR q, Real.exp (-(7 / 8 * δ * S.dF y.1 z.1)) * nrmB S μ z ∧
      nrmB S (Lap 1 U (Ffac (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q μ)) y ≤
        Real.sqrt N * Cuw2 (cubeT hM hR hq hme heM) S N δ α₁ C1 C2 *
          ∑ z ∈ ptsB hM hR q, Real.exp (-(7 / 8 * δ * S.dF y.1 z.1)) * nrmB S μ z := by
  classical
  have hcn := CoreLean.WalkLocal.consts_nonneg (N := N) H
  have hδ := H.hδ0
  have hyQ : y.1 ∈ ptsQ hM hR (q := q) := (mem_ptsB hM hR).1 hy
  set ν : Site (SequenceAverages.N0 S) → ℝ := fun z => if hz : z ∈ detB S.toDomSeq then nrmB S μ ⟨z, hz⟩ else 0
    with hνdef
  have hν0 : ∀ z, 0 ≤ ν z := fun z => by simp only [hνdef]; split_ifs; exacts [nrmB_nonneg _ _, le_rfl]
  have hν : ∀ z ∈ ptsQ hM hR (q := q), ∀ x', bc S.toDomSeq x' = z → hs (μ x') ≤ ν z := by
    intro z hz x' hx'
    have hzD : z ∈ detB S.toDomSeq := (Finset.mem_filter.1 hz).1
    simp only [hνdef, dif_pos hzD]
    have := mem_blk_bc S x'
    rw [hx'] at this
    exact (hs_le_opNorm (Nat.pos_of_ne_zero (NeZero.ne N)) _).trans (norm_le_nrmB μ ⟨z, hzD⟩ this)
  set Ssum := ∑ z ∈ ptsB hM hR q, Real.exp (-(7 / 8 * δ * S.dF y.1 z.1)) * nrmB S μ z
  have hsum0 : 0 ≤ Ssum := Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _)
  have hconv : ∀ K : ℝ, ∑ z ∈ ptsQ hM hR (q := q), K * (Real.exp (-(7 / 8 * δ * S.dF y.1 z)) * ν z) = K * Ssum := by
    intro K
    rw [sum_ptsQ_eq, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [hνdef, dif_pos z.2]
  have hT : (cubeT hM hR hq hme heM).L = S.L := rfl
  have hsN := Real.sqrt_nonneg N
  have hL0 : (0 : ℝ) ≤ S.L := by positivity
  have hC3 : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
  have hW1 : 0 ≤ Cuw1 (cubeT hM hR hq hme heM) S N δ α₁ C1 ((S.toDomSeq).sc y.1) := by
    have := hcn.1; have := hcn.2; unfold Cuw1; positivity
  have hCD := CDel_nonneg (N := N) (cubeT hM hR hq hme heM) hδ hcn.1
  have hW2 : 0 ≤ Cuw2 (cubeT hM hR hq hme heM) S N δ α₁ C1 C2 := by
    have := hcn.1; have := hcn.2; unfold Cuw2; positivity
  have hsite : ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y.1) y.1,
      bc S.toDomSeq x = y.1 ∧ (S.toDomSeq).sc y.1 ≤ (q.1 : ℕ) + 1 := fun x hx => by
    have hbx : bc S.toDomSeq x = y.1 := bc_of_mem_blk S.toDomSeq y.2 hx
    refine ⟨hbx, ?_⟩
    have hn := near_of_ptsQ hM hR hq hM3 hyQ hbx
    have hs := sM_pos (S := S) q.1
    have h1 := sc_le_of_near hM hR hq (x := x) (by linarith)
    rw [← hbx, sc_bc]; exact h1
  have hU := fun x (hx : x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y.1) y.1) =>
    units_i_S hM hR hq hme heM hM3 U B u hu H hGp hbond hC10 hC1 hC20 hC2 hyQ (hsite x hx).1 μ ν hν0 hν ρ
  refine ⟨nrmB_le_of (mul_nonneg (mul_nonneg hsN hW1) hsum0) fun x hx => ?_,
    nrmB_le_of (mul_nonneg (mul_nonneg hsN hW1) hsum0) fun x hx => ?_,
    nrmB_le_of (mul_nonneg (mul_nonneg hsN hW2) hsum0) fun x hx => ?_⟩
  · rw [Ffac_eq_FU hM hR hme heM U hq μ]
    have h1 := (hU x hx).1
    rw [hconv] at h1
    have hCu := Cu1_le hM hR (cubeT hM hR hq hme heM) hT q δ α₁ C1 hδ.le hcn.1 (hsite x hx).2
    exact (CoreLean.opNorm_le_sqrt_mul_hs _).trans ((mul_le_mul_of_nonneg_left
      (h1.trans (mul_le_mul_of_nonneg_right hCu hsum0)) hsN).trans (le_of_eq (by ring)))
  · rw [Ffac_eq_FU hM hR hme heM U hq μ]
    have h1 := (hU x hx).2.1
    rw [hconv] at h1
    have hCu := Cu1_le hM hR (cubeT hM hR hq hme heM) hT q δ α₁ C1 hδ.le hcn.1 (hsite x hx).2
    exact (CoreLean.opNorm_le_sqrt_mul_hs _).trans ((mul_le_mul_of_nonneg_left
      (h1.trans (mul_le_mul_of_nonneg_right hCu hsum0)) hsN).trans (le_of_eq (by ring)))
  · rw [Ffac_eq_FU hM hR hme heM U hq μ]
    have h1 := (hU x hx).2.2.2.2
    rw [hconv] at h1
    have hCu := Cu2_le hM hR (cubeT hM hR hq hme heM) hT q δ α₁ C1 C2 hC20 hcn.1 hcn.2 (hsite x hx).2
    exact (CoreLean.opNorm_le_sqrt_mul_hs _).trans ((mul_le_mul_of_nonneg_left
      (h1.trans (mul_le_mul_of_nonneg_right hCu hsum0)) hsN).trans (le_of_eq (by ring)))
/-- **`thm:walks`(iv) for the walk terms with a difference or the Laplacian on the result**: under the hypotheses of
`walks_Gp`, for every walk `ω = (q₀, l)` and `y ∈ 𝐁`, the block norms of `D_{𝐔,ρ}G'_ωμ`, `D^*_{𝐔,ρ}G'_ωμ` at `y` are at
most `√N Cuw1 a_{j(y)}(bc)^{|ω|}Σ_{y'}e^{-(7/16)δ_sf d(ω, y, y')}[μ]_{y'}` and that of `Δ_𝐔G'_ωμ` the same with
`√N Cuw2`, where `b = C_w/L^{m_M}` and `c = c₁(7/16, δ_sf)` are those of `walks_Gp` (`walk_bound` with the first factors
`D∘F`, `D^*∘F`, `Δ∘F`, `DFfac_bound`, `DF_vanish`, `Efac_bound`). -/
theorem walks_Gp_D [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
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
              nrmB S (Dfw 1 U ρ (walkTerm (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q₀ l μ)) y ≤
                  Real.sqrt N * Cuw1 S S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) C1 ((S.toDomSeq).sc y.1) *
                    (Cw S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) C1 C2 / (S.L : ℝ) ^ S.mM *
                      (S.toContSeq).c1 (7 / 16) (dsf0 S)) ^ l.length *
                    ∑ y' ∈ ptsB hM hR (lastCube q₀ l), Real.exp (-(7 / 8 * dsf0 S / 2 * Dω y')) * nrmB S μ y' ∧
                nrmB S (Dbw 1 U ρ (walkTerm (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q₀ l μ)) y ≤
                  Real.sqrt N * Cuw1 S S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) C1 ((S.toDomSeq).sc y.1) *
                    (Cw S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) C1 C2 / (S.L : ℝ) ^ S.mM *
                      (S.toContSeq).c1 (7 / 16) (dsf0 S)) ^ l.length *
                    ∑ y' ∈ ptsB hM hR (lastCube q₀ l), Real.exp (-(7 / 8 * dsf0 S / 2 * Dω y')) * nrmB S μ y' ∧
                nrmB S (Lap 1 U (walkTerm (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q₀ l μ)) y ≤
                  Real.sqrt N * Cuw2 S S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) C1 C2 *
                    (Cw S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) C1 C2 / (S.L : ℝ) ^ S.mM *
                      (S.toContSeq).c1 (7 / 16) (dsf0 S)) ^ l.length *
                    ∑ y' ∈ ptsB hM hR (lastCube q₀ l), Real.exp (-(7 / 8 * dsf0 S / 2 * Dω y')) * nrmB S μ y' := by
  obtain ⟨m0, hm0, a, KoW, CW', ha, hcube⟩ := cube_fine_ops_U G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, ?_⟩
  intro S hM hR e m' hme heM hSL hM3 he hm hRe U α α₁ hα hα₁ hsum hsa hsmall hRM C1 C2 hC10 hC1 hC20 hC2
    ρ q₀ l μ y Dω hD
  have data := fun (q : (WalkBridge.toScales S hM hR).Idx) (hq : (WalkBridge.toDomains S hM hR).InD q) =>
    hcube S hM hR hme heM (r := 0) hq (by norm_num) he hSL hm hRe U α α₁ hα hα₁ hsum hsa (hsmall q hq)
  have hδ0 := dsf0_pos S
  have hδ' : 0 < 7 / 8 * dsf0 S := by positivity
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hKH := SFLocal.KH_ge (1 / 2 : ℝ) (by norm_num)
  have hKD := SFLocal.KD_ge (1 / 2 : ℝ) (by norm_num) (by norm_num)
  have hCv : 0 ≤ Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) := by
    unfold Cv SFBounds.C2 CTh CF SFLocal.Ksf Csc Summation.ContSeq.c1
    positivity
  have hCg : 0 ≤ Cg S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) := by
    unfold Cg Cd SFBounds.C2 CTh CF SFLocal.Ksf SFLocal.Ksfb Csc Summation.ContSeq.c1
    positivity
  have hCD := CDel_nonneg (N := N) S hδ0 hCv
  have hC3 : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
  have hb : 0 ≤ Cw S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) C1 C2 / (S.L : ℝ) ^ S.mM := by
    unfold Cw
    positivity
  have hsN := Real.sqrt_nonneg N
  have hbF1 : ∀ y : Bp S, 0 ≤ Real.sqrt N * Cuw1 S S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) C1
      ((S.toDomSeq).sc y.1) := fun y => mul_nonneg hsN (by unfold Cuw1; positivity)
  have hbF2 : ∀ _y : Bp S, 0 ≤ Real.sqrt N * Cuw2 S S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) C1 C2 :=
    fun _ => mul_nonneg hsN (by unfold Cuw2; positivity)
  have hE : ∀ q, FBound (nrmB S) (fun y z => S.dF y.1 z.1) (7 / 8 * dsf0 S)
      (Efac (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q) (ptsB hM hR q)
      (fun _ => Cw S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) C1 C2 / (S.L : ℝ) ^ S.mM) := fun q μ y => by
    by_cases hq : (WalkBridge.toDomains S hM hR).InD q
    · obtain ⟨B, u, huG, -, -, -, hGp, H, hDl, hDg, -⟩ := data q hq
      have hu : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
        fun x => G.unitary _ (huG x)
      exact ⟨fun hy => Efac_vanish hM hR hme heM U q μ hy,
        fun hy => Efac_bound hM hR hme heM hM3 U hq B u hu H hGp hDl hDg hC10 hC1 hC20 hC2 μ hy⟩
    · exact ⟨fun hy => Efac_vanish hM hR hme heM U q μ hy,
        fun hy => absurd (InD_of_ptsQ hM hR ((mem_ptsB hM hR).1 hy)) hq⟩
  have hsm := hsum_inst S hRM
  rw [walkTerm_apply]
  refine ⟨?_, ?_, ?_⟩
  · refine walk_bound (nrm := nrmB S) (pts := ptsB hM hR) (d := fun y z => S.dF y.1 z.1)
      (fun v y => nrmB_nonneg v y) (fun y z => ENNReal.toReal_nonneg) hδ'
      (fun q v => Dfw 1 U ρ (Ffac (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q v))
      (Efac (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U)) hbF1 hb (fun q μ' y' => ?_) hE hsm
      q₀ l μ y Dω hD
    by_cases hq : (WalkBridge.toDomains S hM hR).InD q
    · obtain ⟨B, u, huG, -, -, -, hGp, H, -, -, hbond⟩ := data q hq
      have hu : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
        fun x => G.unitary _ (huG x)
      exact ⟨fun hy => (DF_vanish hM hR hme heM U q μ' hy ρ).1,
        fun hy => (DFfac_bound hM hR hme heM hM3 U hq B u hu H hGp hbond hC10 hC1 hC20 hC2 μ' hy ρ).1⟩
    · exact ⟨fun hy => (DF_vanish hM hR hme heM U q μ' hy ρ).1,
        fun hy => absurd (InD_of_ptsQ hM hR ((mem_ptsB hM hR).1 hy)) hq⟩
  · refine walk_bound (nrm := nrmB S) (pts := ptsB hM hR) (d := fun y z => S.dF y.1 z.1)
      (fun v y => nrmB_nonneg v y) (fun y z => ENNReal.toReal_nonneg) hδ'
      (fun q v => Dbw 1 U ρ (Ffac (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q v))
      (Efac (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U)) hbF1 hb (fun q μ' y' => ?_) hE hsm
      q₀ l μ y Dω hD
    by_cases hq : (WalkBridge.toDomains S hM hR).InD q
    · obtain ⟨B, u, huG, -, -, -, hGp, H, -, -, hbond⟩ := data q hq
      have hu : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
        fun x => G.unitary _ (huG x)
      exact ⟨fun hy => (DF_vanish hM hR hme heM U q μ' hy ρ).2.1,
        fun hy => (DFfac_bound hM hR hme heM hM3 U hq B u hu H hGp hbond hC10 hC1 hC20 hC2 μ' hy ρ).2.1⟩
    · exact ⟨fun hy => (DF_vanish hM hR hme heM U q μ' hy ρ).2.1,
        fun hy => absurd (InD_of_ptsQ hM hR ((mem_ptsB hM hR).1 hy)) hq⟩
  · refine walk_bound (nrm := nrmB S) (pts := ptsB hM hR) (d := fun y z => S.dF y.1 z.1)
      (fun v y => nrmB_nonneg v y) (fun y z => ENNReal.toReal_nonneg) hδ'
      (fun q v => Lap 1 U (Ffac (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q v))
      (Efac (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U)) hbF2 hb (fun q μ' y' => ?_) hE hsm
      q₀ l μ y Dω hD
    by_cases hq : (WalkBridge.toDomains S hM hR).InD q
    · obtain ⟨B, u, huG, -, -, -, hGp, H, -, -, hbond⟩ := data q hq
      have hu : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
        fun x => G.unitary _ (huG x)
      exact ⟨fun hy => (DF_vanish hM hR hme heM U q μ' hy 0).2.2,
        fun hy => (DFfac_bound hM hR hme heM hM3 U hq B u hu H hGp hbond hC10 hC1 hC20 hC2 μ' hy 0).2.2⟩
    · exact ⟨fun hy => (DF_vanish hM hR hme heM U q μ' hy 0).2.2,
        fun hy => absurd (InD_of_ptsQ hM hR ((mem_ptsB hM hR).1 hy)) hq⟩

end WalkLocal
end CoreLean

end
