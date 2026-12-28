module

public import CoreLean.ActivityMat
public import CoreLean.WilsonLoop.Proof.LatticeSymmetry
public import CoreLean.GridCellBase
public import CoreLean.WilsonLoop.Core.SequenceSupport
public import CoreLean.StepUnitParam
public import CoreLean.StepUnitCoord
public import CoreLean.StepActOps

@[expose] public section

/-! # Steps A and B of the proof of `lem:activity-term`: the forms with parameters at a step

For a step `A : ActStep`, a union `Z_0` of cubes of `π_n`, a union `W ⊃ Z'_0` of cubes of `π_{n+1}`, parameters `s` which
vanish outside `W` with `|s| ≤ e^κ`, and a quadruple which is admissible on `W^-`:
* `norm_Γ`, `norm_T`: the norms of the partial sums of `Γ(s)`, `T(s)` over walks with `d_ω(c₋, c'₋) ≥ 2E` are at most
  `C₀e^{16κ}e^{-δ_IE/16}`;
* `cells_near`, `cube_sub`: the walks near a bond of `S_0` have no parameter, and their cubes lie in `Z'_0`;
* `form_near`: the sum of the terms of `Γ_0` without parameters is at least `⅜γ_f` on the real functions. -/

open Set
open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

/-- The constant `C₀` of the norms of the operators with parameters. -/
def ActNums.C₀ (F : ActNums) (N : ℕ) : ℝ := √N * (countND F.RW * (F.CU + 1 + F.CT) * F.cS)

lemma ActNums.C₀_nonneg (F : ActNums) (N : ℕ) : 0 ≤ F.C₀ N := by
  have h1 := F.CU_nonneg
  have h2 := F.CT_nonneg
  have h3 := F.cS_nonneg
  have h4 : 0 ≤ countND F.RW := by unfold countND; positivity
  unfold ActNums.C₀
  positivity

/-- `S_0`: the bonds of `S` with both ends in `Z_0`. -/
def S₀ (S : SeqDom) (n : ℕ) (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) (Z : Finset (scaleGrid S n).Idx) :
    Set (Fin 4 × Site (nn (hS S) S.mT S.k n)) :=
  {b | b ∈ Sb ∧ levelPoint S n b.2 ∈ gset S n Z ∧ levelPoint S n (b.2 + unit _ b.1) ∈ gset S n Z}

namespace ActStep

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))}

omit [NeZero N] in
lemma layer_ulpS {c : LBond (TT)} (hc : c ∈ ulpS S mw hmw hC Sb) : c.1.1 = n := by
  obtain ⟨b, -, h⟩ := hc
  exact (congrArg Prod.fst h).symm

omit [NeZero N] in
lemma ef_ulpS {P : Set (Tor (ellT S.L S.mT))} (hSb : ∀ b ∈ Sb, levelPoint S n b.2 ∈ P) {c : LBond (TT)}
    (hc : c ∈ ulpS S mw hmw hC Sb) : (TT).ef (cm c) ∈ P := by
  obtain ⟨b, hb, h⟩ := hc
  have h1 : (TT).ef (cm c) = c.1.2.1 := BlockFormDirichlet.LayerBump.ef_initialFine _ c
  rw [h1, ← congrArg (fun p => p.2.1) h]
  exact hSb b hb

/-! ### The norms of partial sums -/

section Norms

variable {Z : Finset (scaleGrid S n).Idx} {W : Finset (scaleGrid S (n + 1)).Idx} (hW : coarseSet S hj Z ⊆ W)
  {s : (scaleGrid S (n + 1)).Idx → ℂ} (hs0 : ∀ C, C ∉ W → s C = 0) {κ : ℝ} (hκ : 0 ≤ κ)
  (hκM : 2 ^ 17 * κ ≤ F.δI * (S.L : ℝ) ^ S.mM) (hs : ∀ C, C ∉ coarseSet S hj Z → ‖s C‖ ≤ Real.exp κ)
  {Φ : Quad (TT) N} (hΦ : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.Zm W) Φ)

include hW hs0 hΦ in
theorem adm (ω : RWalk A.hD F.RW) (hω : A.cf Z s ω ≠ 0) :
    Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) ω.X Φ :=
  hΦ.mono (A.cf_sub Z hW hs0 ω hω)

include hκ hκM hs in
theorem cf_leΓ (ω : RWalk A.hD F.RW) (y y' : Site (SequenceAverages.N0 (TT))) :
    ‖A.cf Z s ω‖ ≤ Real.exp (16 * κ) * Real.exp (F.δI / 2 * ω.dist y y') :=
  A.cf_le Z hκ F.δI_pos (by linarith only [hκM, hκ]) hs ω y y'

include hκ hκM hs in
theorem cf_leT (ω : RWalk A.hD F.RW) (y y' : Site (SequenceAverages.N0 (TT))) :
    ‖A.cf Z s ω‖ ≤ Real.exp (16 * κ) * Real.exp (F.δI / 8 / 2 * ω.dist y y') :=
  A.cf_le Z hκ (by linarith only [F.δI_pos]) (by linarith only [hκM]) hs ω y y'

include hW hs0 hκ hκM hs hΦ in
theorem summableΓ (hSb : Sb ⊆ bStarO S n) : Summable fun ι => A.cf Z s (A.ωΓ Sb ι) • A.KΓ Sb ι Φ := by
  obtain ⟨b, hb⟩ := A.famΓ hSb
  exact coef_summable A.hsep F.δI_pos hb (fun ι y y' => A.cf_leΓ hκ hκM hs _ y y') fun ι h => A.adm hW hs0 hΦ _ h

include hW hs0 hκ hκM hs hΦ in
theorem summableT (hSb : Sb ⊆ bStarO S n) : Summable fun ι => A.cf Z s (A.ωT Sb ι) • A.KT Sb ι Φ := by
  obtain ⟨b, hb⟩ := A.famT hSb
  exact coef_summable A.hsep (by linarith only [F.δI_pos]) hb (fun ι y y' => A.cf_leT hκ hκM hs _ y y')
    fun ι h => A.adm hW hs0 hΦ _ h

include A in
/-- The arithmetic of the two norm bounds. -/
lemma const_le {B c e E δ : ℝ} (hB : 0 ≤ B) (hBC : B ≤ F.CU + 1 + F.CT) (hc : 0 ≤ c) (hcS : c ≤ F.cS) (he : 0 ≤ e)
    (hE : 0 ≤ E) (hδ : F.δI / 8 ≤ δ) :
    √N * (countND F.RW * B * e * Real.exp (-(δ / 2 * E)) * c) ≤ F.C₀ N * e * Real.exp (-(F.δI / 16 * E)) := by
  have h4 : 0 ≤ countND F.RW := by unfold countND; positivity
  have h1 : Real.exp (-(δ / 2 * E)) ≤ Real.exp (-(F.δI / 16 * E)) := by
    have := mul_le_mul_of_nonneg_right hδ hE
    exact Real.exp_le_exp.2 (by linarith only [this])
  have h2 : countND F.RW * B * c ≤ countND F.RW * (F.CU + 1 + F.CT) * F.cS :=
    mul_le_mul (mul_le_mul_of_nonneg_left hBC h4) hcS hc (mul_nonneg h4 (hB.trans hBC))
  have h3 := mul_le_mul h2 h1 (Real.exp_pos _).le ((mul_nonneg (mul_nonneg h4 hB) hc).trans h2)
  have h5 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (Real.sqrt_nonneg (N : ℝ)) he)
  unfold ActNums.C₀
  linarith only [h5]

include hW hs0 hκ hκM hs hΦ in
/-- **The norms of the partial sums of `Γ(s)`.** -/
theorem norm_Γ (hSb : Sb ⊆ bStarO S n) (Jc : Set (A.IΓ Sb)) {E : ℝ} (hE : 0 ≤ E) {R' R : Set (LBond (TT))}
    (hR' : ∀ c ∈ R', c.1.1 = n) (hR : ∀ c ∈ R, c.1.1 = n)
    (hfar : ∀ c ∈ R', ∀ c' ∈ R, ∀ ι ∈ Jc, A.cf Z s (A.ωΓ Sb ι) ≠ 0 → 2 * E ≤ (A.ωΓ Sb ι).dist (cm c) (cm c')) :
    ‖mop hG R' R (∑' ι : Jc, A.cf Z s (A.ωΓ Sb ι.1) • A.KΓ Sb ι.1 Φ)‖ ≤
      F.C₀ N * Real.exp (16 * κ) * Real.exp (-(F.δI / 16 * E)) := by
  obtain ⟨b, hb⟩ := A.famΓ hSb
  have hB : 0 ≤ F.CU + CD := add_nonneg F.CU_nonneg A.CD_nonneg
  have hc : 0 < ((TT).toContSeq).c1 (1 / 2) (F.δI / 2) := c1_pos _ (by norm_num) (by linarith only [F.δI_pos])
  have h4 : 0 ≤ countND F.RW := by unfold countND; positivity
  have key := coef_image_le A.hsep hB F.δI_pos A.r1' hb (cf := fun ι => A.cf Z s (A.ωΓ Sb ι)) (Φ := Φ) (fun ι y y' => A.cf_leΓ hκ hκM hs _ y y')
    (fun ι h => A.adm hW hs0 hΦ _ h) Jc R' R hR' hR hfar
  have hp : PresLie G (∑' ι : Jc, A.cf Z s (A.ωΓ Sb ι.1) • A.KΓ Sb ι.1 Φ) :=
    presLie_tsum hG _ fun ι => presLie_smul hG (A.lieΓ hSb ι.1 Φ) _
  have h := mop_norm_le hG R' R hp (k := √N * (countND F.RW * (F.CU + CD) * Real.exp (16 * κ) *
      Real.exp (-(F.δI / 2 * E)) * (4 * ((TT).toContSeq).c1 (1 / 2) (F.δI / 2)))) (by positivity) fun μ hμ => by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    exact key μ hμ
  have h' := A.const_le (B := F.CU + CD) (c := 4 * ((TT).toContSeq).c1 (1 / 2) (F.δI / 2)) (e := Real.exp (16 * κ))
    (E := E) (δ := F.δI) hB (by linarith only [A.CD_le, F.CT_nonneg]) (by positivity) A.c1' (Real.exp_pos _).le hE
    (by linarith only [F.δI_pos])
  exact le_trans h h'

include hW hs0 hκ hκM hs hΦ in
/-- **The norms of the partial sums of `T(s)`.** -/
theorem norm_T (hSb : Sb ⊆ bStarO S n) (Jc : Set (A.IT Sb)) {E : ℝ} (hE : 0 ≤ E) {R' R : Set (LBond (TT))}
    (hR' : ∀ c ∈ R', c.1.1 = n) (hR : ∀ c ∈ R, c.1.1 = n)
    (hfar : ∀ c ∈ R', ∀ c' ∈ R, ∀ ι ∈ Jc, A.cf Z s (A.ωT Sb ι) ≠ 0 → 2 * E ≤ (A.ωT Sb ι).dist (cm c) (cm c')) :
    ‖mop hG R' R (∑' ι : Jc, A.cf Z s (A.ωT Sb ι.1) • A.KT Sb ι.1 Φ)‖ ≤
      F.C₀ N * Real.exp (16 * κ) * Real.exp (-(F.δI / 16 * E)) := by
  obtain ⟨b, hb⟩ := A.famT hSb
  have hδ : 0 < F.δI / 8 := by linarith only [F.δI_pos]
  have hB : 0 ≤ F.CT := F.CT_nonneg
  have hc : 0 < ((TT).toContSeq).c1 (1 / 2) (F.δI / 8 / 2) := c1_pos _ (by norm_num) (by linarith only [hδ])
  have h4 : 0 ≤ countND F.RW := by unfold countND; positivity
  have key := coef_image_le A.hsep hB hδ A.r1 hb (cf := fun ι => A.cf Z s (A.ωT Sb ι)) (Φ := Φ) (fun ι y y' => A.cf_leT hκ hκM hs _ y y')
    (fun ι h => A.adm hW hs0 hΦ _ h) Jc R' R hR' hR hfar
  have hp : PresLie G (∑' ι : Jc, A.cf Z s (A.ωT Sb ι.1) • A.KT Sb ι.1 Φ) :=
    presLie_tsum hG _ fun ι => presLie_smul hG (A.lieT hSb ι.1 Φ) _
  have h := mop_norm_le hG R' R hp (k := √N * (countND F.RW * F.CT * Real.exp (16 * κ) *
      Real.exp (-(F.δI / 8 / 2 * E)) * (4 * ((TT).toContSeq).c1 (1 / 2) (F.δI / 8 / 2)))) (by positivity)
    fun μ hμ => by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      exact key μ hμ
  have h' := A.const_le (B := F.CT) (c := 4 * ((TT).toContSeq).c1 (1 / 2) (F.δI / 8 / 2)) (e := Real.exp (16 * κ))
    (E := E) (δ := F.δI / 8) hB (by linarith only [F.CU_nonneg]) (by positivity) A.c1 (Real.exp_pos _).le hE le_rfl
  exact le_trans h h'

end Norms

/-! ### The walks near `S_0` -/

/-- The cubes `□` of `𝒟` with a bond of `S_0`: a point of the torus at a distance `≤ (2R_W + 22)M_wa_n + a_n` from `□` lies in
no cube of `π_{n+1}` outside `Z'_0`. -/
theorem near_coarse {Z : Finset (scaleGrid S n).Idx} {q : Cube (TT) A.hM A.hR}
    (hq : (toDomainsDirichlet (TT) A.hM A.hR A.hD).InD q) {c : LBond (TT)} (hcq : cm c ∈ enl q 0)
    (hcZ : (TT).ef (cm c) ∈ gset S n Z) {y : Tor (ellT (TT).L (TT).mT)}
    (hy : dist y (cubeC (S := TT) A.hM A.hR (q := q)) ≤
      (2 * F.RW + 21) * ((S.L : ℝ) ^ mw * sp S.L S.k n) + sp S.L S.k n)
    {C : (scaleGrid S (n + 1)).Idx} (hyC : y ∈ cell (gridSide S (S.L ^ S.mM) (n + 1)) (gctr S (n + 1) C)) :
    C ∈ coarseSet S hj Z := by
  refine Classical.byContradiction fun hCZ => ?_
  have h1 := gset_far S hj hCZ hyC hcZ
  have hn1 : (TT).Ω (n + 1) = ∅ := by
    show (if n + 1 ≤ n then S.Ω (n + 1) else ∅) = ∅
    simp
  have han : 0 < sp S.L S.k n := Lattices.sp_pos (k := S.k) S.Lpos n
  have h2 : dist ((TT).ef (cm c)) (cubeC (S := TT) A.hM A.hR (q := q)) ≤ (((0 : ℕ) : ℝ) + 1) * sM (TT) q.1 := hcq
  have h4 : sM (TT) q.1 ≤ sM (TT) n := sM_mono (cube_scale_le A.hD hn1 hq)
  have h5 : sM (TT) n = (S.L : ℝ) ^ mw * sp S.L S.k n := by
    show ((S.L ^ mw : ℕ) : ℝ) * sp S.L S.k n = _
    push_cast; ring
  have h6 : dist y ((TT).ef (cm c)) ≤ dist y (cubeC (S := TT) A.hM A.hR (q := q)) +
      dist ((TT).ef (cm c)) (cubeC (S := TT) A.hM A.hR (q := q)) := by
    rw [dist_comm ((TT).ef (cm c))]; exact dist_triangle _ _ _
  have h9 : (20 + 2 * (F.RW : ℝ)) * (S.L : ℝ) * (S.L : ℝ) ^ mw ≤ (S.L : ℝ) ^ S.mM := by exact_mod_cast A.size
  have h10 : (12 : ℝ) ≤ (S.L : ℝ) ^ S.mM := by
    exact_mod_cast A.hM.trans (Nat.pow_le_pow_right S.Lpos hmw)
  have h11 : (28 : ℝ) ≤ S.L := by exact_mod_cast A.h28
  have h12 : 28 * ((20 + 2 * (F.RW : ℝ)) * (S.L : ℝ) ^ mw) ≤ (S.L : ℝ) ^ S.mM :=
    (mul_le_mul_of_nonneg_right h11 (by positivity)).trans (le_of_eq_of_le (by ring) h9)
  have h1' : (S.L : ℝ) ^ S.mM * sp S.L S.k n ≤ dist y ((TT).ef (cm c)) := by
    refine le_of_eq_of_le ?_ h1
    unfold gridSide; push_cast; ring
  have h13 : (2 * (F.RW : ℝ) + 22) * (S.L : ℝ) ^ mw ≤ 2 * ((20 + 2 * (F.RW : ℝ)) * (S.L : ℝ) ^ mw) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by have : (0 : ℝ) ≤ F.RW := Nat.cast_nonneg _; linarith only [this]) (by positivity)
  have h14 := mul_le_mul_of_nonneg_right (show (2 * (F.RW : ℝ) + 22) * (S.L : ℝ) ^ mw + 1 < (S.L : ℝ) ^ S.mM by
    linarith only [h12, h13, h10]).le han.le
  have h15 := mul_lt_mul_of_pos_right (show (2 * (F.RW : ℝ) + 22) * (S.L : ℝ) ^ mw + 1 < (S.L : ℝ) ^ S.mM by
    linarith only [h12, h13, h10]) han
  push_cast at h2
  linarith only [h1', h6, h2, h4, h5, hy, h15]

/-- **The set `□̃^{R_W+9}` lies in `W^-`** for a cube `□` with a bond of `S_0` and `W ⊃ Z'_0`. -/
theorem cube_sub {Z : Finset (scaleGrid S n).Idx} {W : Finset (scaleGrid S (n + 1)).Idx} (hW : coarseSet S hj Z ⊆ W)
    {q : Cube (TT) A.hM A.hR} (hq : (toDomainsDirichlet (TT) A.hM A.hR A.hD).InD q) {c : LBond (TT)}
    (hcq : cm c ∈ enl q 0) (hcZ : (TT).ef (cm c) ∈ gset S n Z) : enl q (F.RW + 9) ⊆ A.Zm W := by
  have han : 0 < sp S.L S.k n := Lattices.sp_pos (k := S.k) S.Lpos n
  have hn1 : (TT).Ω (n + 1) = ∅ := by
    show (if n + 1 ≤ n then S.Ω (n + 1) else ∅) = ∅
    simp
  have h4 : sM (TT) q.1 ≤ sM (TT) n := sM_mono (cube_scale_le A.hD hn1 hq)
  have h5 : sM (TT) n = (S.L : ℝ) ^ mw * sp S.L S.k n := by
    show ((S.L ^ mw : ℕ) : ℝ) * sp S.L S.k n = _
    push_cast; ring
  -- every point near the cube lies in `W`
  have key : ∀ y : Tor (ellT (TT).L (TT).mT), dist y (cubeC (S := TT) A.hM A.hR (q := q)) ≤
      (2 * F.RW + 21) * ((S.L : ℝ) ^ mw * sp S.L S.k n) + sp S.L S.k n → y ∈ gset S (n + 1) W := fun y hy => by
    obtain ⟨p, hp, hyp⟩ := cells_cover (gridSide_pos S S.mM (n + 1)) y
    obtain ⟨C, rfl⟩ := exists_gctr S hj hp
    exact Set.mem_iUnion₂.2 ⟨C, hW (A.near_coarse hq hcq hcZ hy hyp), hyp⟩
  intro x hx
  have h2 : dist ((TT).ef x) (cubeC (S := TT) A.hM A.hR (q := q)) ≤ (((F.RW + 9 : ℕ) : ℝ) + 1) * sM (TT) q.1 := hx
  have h3 : (((F.RW + 9 : ℕ) : ℝ) + 1) * sM (TT) q.1 ≤ (2 * F.RW + 21) * ((S.L : ℝ) ^ mw * sp S.L S.k n) := by
    refine mul_le_mul ?_ (h5 ▸ h4) (sM_pos (S := TT) _).le (by positivity)
    push_cast
    have : (0 : ℝ) ≤ F.RW := Nat.cast_nonneg _
    linarith only [this]
  refine ⟨key _ (by linarith only [h2, h3, han]), fun z hz => ?_⟩
  refine Classical.byContradiction fun hlt => hz (key _ ?_)
  have h6 := dist_triangle z ((TT).ef x) (cubeC (S := TT) A.hM A.hR (q := q))
  have h7 : SequenceAverages.a0 (TT) ≤ sp S.L S.k n := a0_le_sp (S := TT) n
  have h8 := dist_comm z ((TT).ef x)
  linarith only [h6, h7, h8, h2, h3, not_le.1 hlt]

/-- **The walks inside `□̃^{R_W+9}` have no parameter** for a cube `□` with a bond of `S_0`. -/
theorem cells_near {Z : Finset (scaleGrid S n).Idx} {q : Cube (TT) A.hM A.hR}
    (hq : (toDomainsDirichlet (TT) A.hM A.hR A.hD).InD q) {c : LBond (TT)} (hcq : cm c ∈ enl q 0)
    (hcZ : (TT).ef (cm c) ∈ gset S n Z) {ω : RWalk A.hD F.RW} (hX : ω.X ⊆ enl q (F.RW + 9)) :
    cellsP (S := TT) A.hmn (gset S (n + 1) (coarseSet S hj Z)) ω = ∅ := by
  have han : 0 < sp S.L S.k n := Lattices.sp_pos (k := S.k) S.Lpos n
  have hn1 : (TT).Ω (n + 1) = ∅ := by
    show (if n + 1 ≤ n then S.Ω (n + 1) else ∅) = ∅
    simp
  have h5 : sM (TT) n = (S.L : ℝ) ^ mw * sp S.L S.k n := by
    show ((S.L ^ mw : ℕ) : ℝ) * sp S.L S.k n = _
    push_cast; ring
  refine Finset.eq_empty_iff_forall_notMem.2 fun p hp => ?_
  obtain ⟨hpP, y, hy, hyp⟩ := mem_cellsP.1 hp
  obtain ⟨cb, hcb, hycb⟩ := Set.mem_iUnion₂.1 hy
  obtain ⟨C, hCZ, rfl⟩ := exists_of_paramCubes S hj _ hpP
  refine hCZ (A.near_coarse hq hcq hcZ (y := y) ?_ (by rw [← piSide_step]; exact hyp))
  -- a site near the centre of the cube of the walk
  obtain ⟨z, hz⟩ := GridMaps.exists_fine_near (TT) (cubeC (S := TT) A.hM A.hR (q := cb.1))
  have h1 : ∀ p : Cube (TT) A.hM A.hR, (toDomainsDirichlet (TT) A.hM A.hR A.hD).InD p →
      sM (TT) p.1 ≤ (S.L : ℝ) ^ mw * sp S.L S.k n := fun p hp => h5 ▸ sM_mono (cube_scale_le A.hD hn1 hp)
  have h2 : dist ((TT).ef z) (cubeC (S := TT) A.hM A.hR (q := cb.1)) ≤ sM (TT) cb.1.1 := by
    have h3 : SequenceAverages.a0 (TT) ≤ sp S.L S.k cb.1.1 := a0_le_sp (S := TT) _
    have h6 : sp S.L S.k cb.1.1 ≤ sM (TT) cb.1.1 := by
      show _ ≤ ((S.L ^ mw : ℕ) : ℝ) * sp S.L S.k cb.1.1
      exact le_mul_of_one_le_left (Lattices.sp_pos (k := S.k) S.Lpos _).le
        (by exact_mod_cast Nat.one_le_pow _ _ S.Lpos)
    have h7 : 0 < SequenceAverages.a0 (TT) := SequenceAverages.a0_pos _
    rw [dist_comm, dist_eq_norm]
    linarith only [hz, h3, h6, h7]
  have hzX : z ∈ ω.X := by
    refine Set.mem_iUnion₂.2 ⟨cb, hcb, ?_⟩
    show dist ((TT).ef z) (cubeC (S := TT) A.hM A.hR (q := cb.1)) ≤ (((cb.2 + 9 : ℕ) : ℝ) + 1) * sM (TT) cb.1.1
    refine h2.trans (le_mul_of_one_le_left (sM_pos (S := TT) _).le ?_)
    have : (0 : ℝ) ≤ ((cb.2 + 9 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith only [this]
  have h8 : dist ((TT).ef z) (cubeC (S := TT) A.hM A.hR (q := q)) ≤ (((F.RW + 9 : ℕ) : ℝ) + 1) * sM (TT) q.1 := hX hzX
  have h9 : dist y (cubeC (S := TT) A.hM A.hR (q := cb.1)) ≤ ((cb.2 : ℝ) + 10) * sM (TT) cb.1.1 + sp S.L S.k n := hycb
  have h10 : (cb.2 : ℝ) ≤ F.RW := by exact_mod_cast (ω.mem cb hcb).2
  have h11 := mul_le_mul (show (cb.2 : ℝ) + 10 + 1 ≤ F.RW + 11 by linarith only [h10]) (h1 _ (ω.mem cb hcb).1)
    (sM_pos (S := TT) _).le (by positivity)
  have h12 := mul_le_mul_of_nonneg_left (h1 q hq) (show (0 : ℝ) ≤ F.RW + 10 by positivity)
  have t1 := dist_triangle y (cubeC (S := TT) A.hM A.hR (q := cb.1)) (cubeC (S := TT) A.hM A.hR (q := q))
  have t2 := dist_triangle (cubeC (S := TT) A.hM A.hR (q := cb.1)) ((TT).ef z) (cubeC (S := TT) A.hM A.hR (q := q))
  have t3 := dist_comm (cubeC (S := TT) A.hM A.hR (q := cb.1)) ((TT).ef z)
  push_cast at h8
  linarith only [t1, t2, t3, h2, h8, h9, h11, h12]

/-- The walks of the family of `Γ_S` which meet no cube outside `Z'_0`. -/
def JΓ (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) (Z : Finset (scaleGrid S n).Idx) : Set (A.IΓ Sb) :=
  {ι | cellsP (S := TT) A.hmn (gset S (n + 1) (coarseSet S hj Z)) (A.ωΓ Sb ι) = ∅}

/-- The walks of the family of `Γ_S^{-1/2}` which meet no cube outside `Z'_0`. -/
def JT (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) (Z : Finset (scaleGrid S n).Idx) : Set (A.IT Sb) :=
  {ι | cellsP (S := TT) A.hmn (gset S (n + 1) (coarseSet S hj Z)) (A.ωT Sb ι) = ∅}

lemma cf_one {Z : Finset (scaleGrid S n).Idx} (s : (scaleGrid S (n + 1)).Idx → ℂ) {ω : RWalk A.hD F.RW}
    (h : cellsP (S := TT) A.hmn (gset S (n + 1) (coarseSet S hj Z)) ω = ∅) : A.cf Z s ω = 1 := by
  unfold cf cellParam
  rw [h]
  exact Finset.prod_empty

/-- The sets `X(ω)` of the walks without parameters lie in `W^-`. -/
lemma X_sub {Z : Finset (scaleGrid S n).Idx} {W : Finset (scaleGrid S (n + 1)).Idx} (hW : coarseSet S hj Z ⊆ W)
    {ω : RWalk A.hD F.RW} (h : cellsP (S := TT) A.hmn (gset S (n + 1) (coarseSet S hj Z)) ω = ∅) : ω.X ⊆ A.Zm W :=
  A.cf_sub Z hW (s := fun _ => 0) (fun _ _ => rfl) ω (by rw [A.cf_one _ h]; exact one_ne_zero)

/-- **The positivity of the part of the family of `Γ_{S_0}` without parameters**, at one quadruple. -/
theorem pos_near (hSb : Sb ⊆ bStarO S n) {Z : Finset (scaleGrid S n).Idx}
    (hSZ : ∀ b ∈ Sb, levelPoint S n b.2 ∈ gset S n Z) {W : Finset (scaleGrid S (n + 1)).Idx}
    (hW : coarseSet S hj Z ⊆ W) {Φ : Quad (TT) N}
    (hΦ : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.Zm W) Φ) :
    Summable (fun ι : A.JΓ Sb Z => A.KΓ₀ Sb ι.1 Φ) ∧
      ∀ μ : LBond (TT) → Mat, (∀ c, μ c ∈ G.lieC) → (∀ c, c ∉ ulpS S mw hmw hC Sb → μ c = 0) →
        3 / 8 * F.γf * ∑ c, hs2 (μ c) ≤ (∑ c ∈ Finset.univ.filter (· ∈ ulpS S mw hmw hC Sb),
          ntr ((μ c)ᴴ * (∑' ι : A.JΓ Sb Z, A.KΓ₀ Sb ι.1 Φ) μ c)).re := by
  obtain ⟨h1, h2, h3⟩ := (A.fam Sb hSb).1.pos (A.Zm W)
    (fun q hq _ ⟨c, hc, hcq⟩ => A.cube_sub hW hq hcq (ef_ulpS hSZ hc))
    (Sum.inl ⁻¹' A.JΓ Sb Z) (Sum.inr ⁻¹' A.JΓ Sb Z) (fun ι hι => A.X_sub hW hι) (fun ι hι => A.X_sub hW hι)
    (fun q hq _ ⟨c, hc, hcq⟩ ι hι => A.cells_near hq hcq (ef_ulpS hSZ hc) (hι.trans (CoreLean.WalkFamilies.enl_mono q (by omega)))) Φ hΦ
  have hs : HasSum (fun ι : A.JΓ Sb Z => A.KΓ₀ Sb ι.1 Φ)
      ((∑' ι : (Sum.inl ⁻¹' A.JΓ Sb Z : Set _), stKF hG A.hD F.hme A.heM F.RW F.RX F.hRW F.hRXW F.γbF Sb ι.1 Φ) +
        ∑' κ : (Sum.inr ⁻¹' A.JΓ Sb Z : Set _), (stFU hG A.hD F.hme A.heM F.RW F.RX F.hRW F.hRXW F.γbU Sb).K κ.1 Φ) := by
    have g1 := (hasSum_subtype_iff_indicator (s := Sum.inl ⁻¹' A.JΓ Sb Z)
      (f := fun ι => stKF hG A.hD F.hme A.heM F.RW F.RX F.hRW F.hRXW F.γbF Sb ι Φ)).1 h1.hasSum
    have g2 := (hasSum_subtype_iff_indicator (s := Sum.inr ⁻¹' A.JΓ Sb Z)
      (f := fun ι => (stFU hG A.hD F.hme A.heM F.RW F.RX F.hRW F.hRXW F.γbU Sb).K ι Φ)).1 h2.hasSum
    refine (hasSum_subtype_iff_indicator (s := A.JΓ Sb Z) (f := fun ι => A.KΓ₀ Sb ι Φ)).2 (HasSum.sum ?_ ?_)
    · exact g1
    · exact g2
  refine ⟨hs.summable, fun μ hμ hμ0 => ?_⟩
  rw [hs.tsum_eq]
  exact h3 μ hμ hμ0

/-- **`Re⟨A, Γ_{0,c}A⟩ ≥ ⅜γ_f‖A‖²`** on the real functions, for the sum `Γ_{0,c}` of the terms of the real version of the
family of `Γ_{S_0}` whose walks meet no cube outside `Z'_0`. -/
theorem form_near (hSb : Sb ⊆ bStarO S n) {Z : Finset (scaleGrid S n).Idx}
    (hSZ : ∀ b ∈ Sb, levelPoint S n b.2 ∈ gset S n Z) {W : Finset (scaleGrid S (n + 1)).Idx}
    (hW : coarseSet S hj Z ⊆ W) {Φ : Quad (TT) N}
    (hΦ : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.Zm W) Φ)
    (x : Cix hG (ulpS S mw hmw hC Sb) → ℝ) :
    3 / 8 * F.γf * nsq x ≤ (qf (mop hG (ulpS S mw hmw hC Sb) (ulpS S mw hmw hC Sb)
      (∑' ι : A.JΓ Sb Z, A.KΓ Sb ι.1 Φ)) x).re := by
  obtain ⟨h1, p1⟩ := A.pos_near hSb hSZ hW hΦ
  obtain ⟨h2, p2⟩ := A.pos_near hSb hSZ hW (Admissible.conj (QGamXT_conj G) hΦ)
  have h3 := (real_pair_ge (A.KΓ₀ Sb) hG (A.JΓ Sb Z) Φ (ulpS S mw hmw hC Sb) h1 h2 p1 p2).2.2
  have h4 := h3 (cvec hG _ fun i => (x i : ℂ)) (cvec_lieC hG _) fun c hc => cvec_of_notMem hG _ hc
  have hp : PresLie G (∑' ι : A.JΓ Sb Z, A.KΓ Sb ι.1 Φ) := presLie_tsum hG _ fun ι => A.lieΓ hSb ι.1 Φ
  have h5 := mop_form hG (ulpS S mw hmw hC Sb) (∑' ι : A.JΓ Sb Z, A.KΓ Sb ι.1 Φ) hp x
  have h6 : nsq x = ∑ c, hs2 (cvec hG (ulpS S mw hmw hC Sb) (fun i => (x i : ℂ)) c) := by
    rw [sum_hs2_cvec]
    exact Finset.sum_congr rfl fun i _ => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [h6]
  exact le_of_le_of_eq h4 (congrArg Complex.re h5.symm)

end ActStep

end WalkFamilies
end CoreLean

end
