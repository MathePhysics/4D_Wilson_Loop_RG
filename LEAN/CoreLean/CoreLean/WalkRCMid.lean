/-
The middle part of the remainder `R_C` of the block inverse (BALABAN_CORE.tex, the proof of the statements of `thm:walks`
on the block inverse: "the operator `χ_□Q'(G'^2 - G'^2_□)Q'^*`, on the functions supported in the points of `□`, has
the block bound `(2^8K_de^{-¼δM/L³}, 4, ⅛δ)` in `□̃^1`, by `lem:domain-difference`(iii) applied to the transported
constants on the blocks of these points"), on the fine model: with `π_𝔤` commuting with `G'` and `G'_□`,
`X - Y_□ = Q'·a₀⁴π_𝔤(G'^2 - G'^2_□)·Q'^*`; `Q'^*w` is the sum of its pieces on the blocks of the points of the support
of `w`, each bounded by `2|w(y')|`, and the bound of `(G'^2 - G'^2_□)g` for `g` in one block is the hypothesis `hsq`
(`domain_diff_iii_sq` at the walk configuration).

* `DqL`, `RC_mid_on`, `RC_mid`.
-/
import CoreLean.BlockCalcOn
import CoreLean.WalkRCFar

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  CompressedInverse BlockCalc

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

/-- **`G'^2 - G'^2_□`** on the site functions. -/
def DqL (U : Config N (SequenceAverages.N0 S)) : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat) :=
  (Ring.inverse (DeltaC S U)).toLinearMap * (Ring.inverse (DeltaC S U)).toLinearMap -
    (show Module.End ℂ (Site (SequenceAverages.N0 S) → Mat) from
      Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) *
        Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM))

open scoped Classical in
set_option maxHeartbeats 6400000 in
/-- **The kernel of `χ_□(X - Y_□)` on the inputs supported in the support of `h_□`.** -/
theorem RC_mid_on [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hπG : ∀ v, piF0 hG Set.univ (Ring.inverse (DeltaC S U) v) = Ring.inverse (DeltaC S U) (piF0 hG Set.univ v))
    (hπGT : ∀ v, piF0 hG Set.univ (Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U)
        (cubeD (S := S) hM hR hq hme heM) v) =
      Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM)
        (piF0 hG Set.univ v))
    (hGpS : ∀ v, Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ v =
      ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 • piF0 hG Set.univ (Ring.inverse (DeltaC S U) v))
    (hGpT : ∀ v, Gp (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
        (cubeD (S := S) hM hR hq hme heM) v =
      ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 • piF0 hG Set.univ (Gp' (cubeT hM hR hq hme heM).toDomSeq U
        (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) v))
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    {K2 κ : ℝ} (hK2 : 0 ≤ K2)
    (hsq : ∀ (g : Site (SequenceAverages.N0 S) → Mat) (y' : Bp S), hW S hM hR q y'.1 ≠ 0 → ∀ {gs : ℝ}, 0 ≤ gs →
      (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y'.1) y'.1 → g x = 0) → (∀ x, ‖g x‖ ≤ gs) →
      ∀ (y : Bp S) {x : Site (SequenceAverages.N0 S)}, x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y.1) y.1 →
        ‖DqL hM hR hq hme heM U g x‖ ≤ K2 * (S.L : ℝ) ^ (4 * (S.toDomSeq).sc y.1) * Real.exp (-(κ * dB S y y')) * gs) :
    BBon (aB S) (dB S) (fun w => hmul (chiC hM hR (q := q)) (XgD S hG U w - YqD hM hR hq hme heM hG U w))
      (nrmD S) (nrmD S) Finset.univ (nearF hM hR (q := q)) (nearF hM hR (q := q))
      (Real.sqrt N * 2 * ((SequenceAverages.a0 S) ^ 2 * (SequenceAverages.a0 S) ^ 2 * Real.sqrt N) * (K2 * 2))
      (2 + 2) κ := by
  have ha0 := SequenceAverages.a0_pos S
  have hsN := Real.sqrt_nonneg (N : ℝ)
  -- `G'^2 = a₀⁴πG'^2` and `G'^2_□ = a₀⁴πG'^2_□`
  have hS2 : ∀ v, Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ
      (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ v) =
      (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 * ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2) •
        piF0 hG Set.univ (Ring.inverse (DeltaC S U) (Ring.inverse (DeltaC S U) v)) := fun v => by
    rw [hGpS, hGpS, map_smul, map_smul, ← hπG (Ring.inverse (DeltaC S U) v), piF0_idem, smul_smul]
  have hT2 : ∀ v, Gp (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
      (cubeD (S := S) hM hR hq hme heM) (Gp (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
        (cubeD (S := S) hM hR hq hme heM) v) =
      (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 * ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2) •
        piF0 hG Set.univ (Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U)
          (cubeD (S := S) hM hR hq hme heM) (Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U)
            (cubeD (S := S) hM hR hq hme heM) v)) := fun v => by
    rw [hGpT, hGpT, map_smul, map_smul, ← hπGT (Gp' (cubeT hM hR hq hme heM).toDomSeq U
      (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) v), piF0_idem, smul_smul]
  intro f hf y
  refine ⟨fun hy => absurd (Finset.mem_univ y) hy, fun _ => ?_⟩
  -- the value of `X - Y_□` at `y`
  set c : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 * ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 with hc
  set v0 : Site (SequenceAverages.N0 S) → Mat := QpStar S (Wf S U) (extB S (RpL S f)) with hv0
  have hval : (XgD S hG U f - YqD hM hR hq hme heM hG U f) y.1 =
      piProj hG (avgW S.toDomSeq (Wf S U) y.1 (c • piF0 hG Set.univ (DqL hM hR hq hme heM U v0))) := by
    have hev : ∀ g, extB S (piFun hG _ (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U g)) y.1 =
        piProj hG (avgW S.toDomSeq (Wf S U) y.1 g) := fun g => by
      rw [show extB S (piFun hG _ (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U g)) y.1 =
        piProj hG (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U g (toBP S y.1 y.2)) from dif_pos y.2,
        Qpseq_eq S U g, ptOfBP_toBP S y.1 y.2]
    have hD : c • piF0 hG Set.univ (DqL hM hR hq hme heM U v0) =
        Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ
          (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ v0) -
        @id (Site (SequenceAverages.N0 S) → Mat) (Gp (cubeT hM hR hq hme heM) hG (fun _ => True)
          (fun W => LogM (W : Mat)) U 1 (cubeD (S := S) hM hR hq hme heM) (Gp (cubeT hM hR hq hme heM) hG
            (fun _ => True) (fun W => LogM (W : Mat)) U 1 (cubeD (S := S) hM hR hq hme heM) v0)) := by
      have hT2' : @id (Site (SequenceAverages.N0 S) → Mat) (Gp (cubeT hM hR hq hme heM) hG (fun _ => True)
          (fun W => LogM (W : Mat)) U 1 (cubeD (S := S) hM hR hq hme heM) (Gp (cubeT hM hR hq hme heM) hG
            (fun _ => True) (fun W => LogM (W : Mat)) U 1 (cubeD (S := S) hM hR hq hme heM) v0)) =
          c • piF0 hG Set.univ (@id (Site (SequenceAverages.N0 S) → Mat)
            (Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U)
              (cubeD (S := S) hM hR hq hme heM) (Gp' (cubeT hM hR hq hme heM).toDomSeq U
                (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) v0))) := hT2 v0
      rw [hS2, hT2', ← smul_sub, ← map_sub]
      rfl
    have hX : (XgD S hG U f - YqD hM hR hq hme heM hG U f) =
        extBL S (piFun hG _ (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U
          (c • piF0 hG Set.univ (DqL hM hR hq hme heM U v0)))) := by
      rw [hD, map_sub, map_sub, map_sub, hv0, ← QpseqStar_eq S U]
      rfl
    rw [hX]
    exact hev _
  -- the pieces of `Q'^*w` on the blocks
  let gp : Bp S → Site (SequenceAverages.N0 S) → Mat := fun y' x => if bc S.toDomSeq x = y'.1 then v0 x else 0
  have hsplit : v0 = ∑ y' : Bp S, gp y' := by
    funext x
    rw [Finset.sum_apply, Finset.sum_eq_single (⟨bc S.toDomSeq x, bc_mem_detB S x⟩ : Bp S)]
    · show v0 x = if bc S.toDomSeq x = bc S.toDomSeq x then v0 x else 0
      rw [if_pos rfl]
    · intro b _ hb
      show (if bc S.toDomSeq x = b.1 then v0 x else 0) = 0
      rw [if_neg]
      intro h
      exact hb (Subtype.ext h.symm)
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hsupp : ∀ y' : Bp S, ∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y'.1) y'.1 → gp y' x = 0 := by
    intro y' x hx
    show (if bc S.toDomSeq x = y'.1 then v0 x else 0) = 0
    rw [if_neg]
    intro h
    apply hx
    rw [← h]
    exact mem_blk_bc S x
  have hbound : ∀ y' : Bp S, ∀ x, ‖gp y' x‖ ≤ 2 * ‖f y'.1‖ := by
    intro y' x
    show ‖if bc S.toDomSeq x = y'.1 then v0 x else 0‖ ≤ 2 * ‖f y'.1‖
    split_ifs with h
    · have hx : x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y'.1) y'.1 := by rw [← h]; exact mem_blk_bc S x
      show ‖Ad (Wf S U (bc S.toDomSeq x) x)⁻¹ (extB S (RpL S f) (bc S.toDomSeq x))‖ ≤ 2 * ‖f y'.1‖
      rw [h, extB_RpL S f y'.1, if_pos y'.2]
      exact (hWS y'.1 y'.2 x hx (f y'.1)).2
    · rw [norm_zero]; positivity
  have hzero : ∀ y' : Bp S, ¬ hW S hM hR q y'.1 ≠ 0 → gp y' = 0 := by
    intro y' hy'
    have hny : y' ∉ nearF hM hR (q := q) := by
      unfold nearF; rw [Finset.mem_filter]; exact fun h => hy' h.2
    have hf0 : f y'.1 = 0 := norm_eq_zero.1 (hf y' hny)
    funext x
    show (if bc S.toDomSeq x = y'.1 then v0 x else 0) = 0
    split_ifs with h
    · show Ad (Wf S U (bc S.toDomSeq x) x)⁻¹ (extB S (RpL S f) (bc S.toDomSeq x)) = 0
      rw [h, extB_RpL S f y'.1, if_pos y'.2, hf0]
      simp [Ad]
    · rfl
  -- the block seminorm of `(G'^2 - G'^2_□)Q'^*w`
  have hDv : nrmB S (DqL hM hR hq hme heM U v0) y ≤ ∑ y' ∈ nearF hM hR (q := q),
      K2 * (S.L : ℝ) ^ (4 * (S.toDomSeq).sc y.1) * Real.exp (-(κ * dB S y y')) * (2 * ‖f y'.1‖) := by
    refine nrmB_le_of (Finset.sum_nonneg fun y' _ => by positivity) fun x hx => ?_
    rw [hsplit, map_sum, Finset.sum_apply]
    refine (norm_sum_le _ _).trans ?_
    unfold nearF
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun y' _ => ?_
    split_ifs with hy'
    · exact hsq (gp y') y' hy' (by positivity) (hsupp y') (hbound y') y hx
    · rw [hzero y' hy', map_zero, Pi.zero_apply, norm_zero]
  -- assembly
  have hpow : aB S y ^ ((2 : ℤ) + 2) = (S.L : ℝ) ^ (4 * (S.toDomSeq).sc y.1) := by
    unfold aB
    rw [show ((2 : ℤ) + 2) = ((4 : ℕ) : ℤ) by norm_num, zpow_natCast, ← pow_mul, mul_comm]
  have hchi : ∀ z, |chiC hM hR (q := q) z| ≤ 1 := fun z => by
    unfold chiC; split_ifs <;> norm_num
  have hπ : nrmB S (c • piF0 hG Set.univ (DqL hM hR hq hme heM U v0)) y ≤
      (SequenceAverages.a0 S) ^ 2 * (SequenceAverages.a0 S) ^ 2 * Real.sqrt N * nrmB S (DqL hM hR hq hme heM U v0) y := by
    refine nrmB_le_of (by have := nrmB_nonneg (DqL hM hR hq hme heM U v0) y; positivity) fun x hx => ?_
    show ‖c • (piF0 hG Set.univ (DqL hM hR hq hme heM U v0)) x‖ ≤ _
    have hpx : (piF0 hG Set.univ (DqL hM hR hq hme heM U v0)) x = piProj hG (DqL hM hR hq hme heM U v0 x) := by
      simp [piF0]
    rw [hpx, norm_smul, hc, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
    calc (SequenceAverages.a0 S) ^ 2 * (SequenceAverages.a0 S) ^ 2 * ‖piProj hG (DqL hM hR hq hme heM U v0 x)‖
        ≤ (SequenceAverages.a0 S) ^ 2 * (SequenceAverages.a0 S) ^ 2 *
            (Real.sqrt N * ‖DqL hM hR hq hme heM U v0 x‖) :=
          mul_le_mul_of_nonneg_left (opNorm_proj_le hG _) (by positivity)
      _ ≤ (SequenceAverages.a0 S) ^ 2 * (SequenceAverages.a0 S) ^ 2 *
            (Real.sqrt N * nrmB S (DqL hM hR hq hme heM U v0) y) := by
          gcongr; exact norm_le_nrmB _ y hx
      _ = _ := by ring
  have hQ := avgW_norm_le S (Wf S U) y (fun x hx Z => (hWS y.1 y.2 x hx Z).1)
    (c • piF0 hG Set.univ (DqL hM hR hq hme heM U v0))
  have hnB := nrmB_nonneg (DqL hM hR hq hme heM U v0) y
  calc nrmD S (hmul (chiC hM hR (q := q)) (XgD S hG U f - YqD hM hR hq hme heM hG U f)) y
      = |chiC hM hR (q := q) y.1| * ‖(XgD S hG U f - YqD hM hR hq hme heM hG U f) y.1‖ := by
        unfold nrmD hmul
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ 1 * ‖(XgD S hG U f - YqD hM hR hq hme heM hG U f) y.1‖ :=
        mul_le_mul_of_nonneg_right (hchi y.1) (norm_nonneg _)
    _ ≤ Real.sqrt N * (2 * ((SequenceAverages.a0 S) ^ 2 * (SequenceAverages.a0 S) ^ 2 * Real.sqrt N *
          nrmB S (DqL hM hR hq hme heM U v0) y)) := by
        rw [one_mul, hval]
        refine (opNorm_proj_le hG _).trans ?_
        gcongr
        exact hQ.trans (by gcongr)
    _ ≤ Real.sqrt N * (2 * ((SequenceAverages.a0 S) ^ 2 * (SequenceAverages.a0 S) ^ 2 * Real.sqrt N *
          ∑ y' ∈ nearF hM hR (q := q),
            K2 * (S.L : ℝ) ^ (4 * (S.toDomSeq).sc y.1) * Real.exp (-(κ * dB S y y')) * (2 * ‖f y'.1‖))) := by
        gcongr
    _ = _ := by
        rw [hpow]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y' _ => ?_
        unfold nrmD
        ring

open scoped Classical in
set_option maxHeartbeats 6400000 in
include hq in
/-- **The middle part `χ_□(X - Y_□)h_□C'_□h_□` of `R_C`**: `RC_mid_on` composed with the kernel of `h_□C'_□h_□`
(`hCh_kernel_pts`) by `lem:composition` on the inputs supported in the support of `h_□` (`BB_comp_on`). -/
theorem RC_mid [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hπG : ∀ v, piF0 hG Set.univ (Ring.inverse (DeltaC S U) v) = Ring.inverse (DeltaC S U) (piF0 hG Set.univ v))
    (hπGT : ∀ v, piF0 hG Set.univ (Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U)
        (cubeD (S := S) hM hR hq hme heM) v) =
      Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM)
        (piF0 hG Set.univ v))
    (hGpS : ∀ v, Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ v =
      ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 • piF0 hG Set.univ (Ring.inverse (DeltaC S U) v))
    (hGpT : ∀ v, Gp (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
        (cubeD (S := S) hM hR hq hme heM) v =
      ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 • piF0 hG Set.univ (Gp' (cubeT hM hR hq hme heM).toDomSeq U
        (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) v))
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    {K2 κ Kc θ c : ℝ} (hK2 : 0 ≤ K2) (hκ : 0 ≤ κ) (hKc : 0 ≤ Kc) (hθ : 0 ≤ θ)
    (hsq : ∀ (g : Site (SequenceAverages.N0 S) → Mat) (y' : Bp S), hW S hM hR q y'.1 ≠ 0 → ∀ {gs : ℝ}, 0 ≤ gs →
      (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y'.1) y'.1 → g x = 0) → (∀ x, ‖g x‖ ≤ gs) →
      ∀ (y : Bp S) {x : Site (SequenceAverages.N0 S)}, x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y.1) y.1 →
        ‖DqL hM hR hq hme heM U g x‖ ≤ K2 * (S.L : ℝ) ^ (4 * (S.toDomSeq).sc y.1) * Real.exp (-(κ * dB S y y')) * gs)
    (hloc : ∀ (b b' : SequenceIndex.BPt (cubeT hM hR hq hme heM)) (Z : Mat),
      hs (blockInvD (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
          (cubeD (S := S) hM hR hq hme heM) (Pi.single b' Z) b) ≤
        Kc * (((S.L : ℝ) ^ (4 * ((cubeT hM hR hq hme heM).toDomSeq).sc (ptOfBP (cubeT hM hR hq hme heM) b))))⁻¹ *
          (Real.exp (-(θ * (cubeT hM hR hq hme heM).dF (ptOfBP (cubeT hM hR hq hme heM) b)
            (ptOfBP (cubeT hM hR hq hme heM) b'))) * hs Z))
    (hε : (-4 : ℤ).natAbs * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ 1 / 2 * min κ θ / 2)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(1 / 2 * min κ θ / 2 * dB S y z)) ≤ c) :
    BB (aB S) (dB S)
      ((fun w => hmul (chiC hM hR (q := q)) (XgD S hG U w - YqD hM hR hq hme heM hG U w)) ∘
        (fun f => CoreLean.WalkLocal.hq hM hR q (CqD hM hR hq hme heM hG U (CoreLean.WalkLocal.hq hM hR q f))))
      (nrmD S) (nrmD S) Finset.univ (ptsB hM hR q)
      (c * (S.L : ℝ) ^ (-4 : ℤ).natAbs *
        ((Real.sqrt N * 2 * ((SequenceAverages.a0 S) ^ 2 * (SequenceAverages.a0 S) ^ 2 * Real.sqrt N) * (K2 * 2)) *
          (Real.sqrt N * Kc)))
      (2 + 2 + -4) ((1 - 1 / 2) * min κ θ) := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hε0 : 0 ≤ Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
    div_nonneg (Real.log_nonneg hL1) (by positivity)
  have hnD : ∀ (v : Site (SequenceAverages.N0 S) → Mat) y, 0 ≤ nrmD S v y := fun v y => nrmD_nonneg _ v y
  have hδ0 : 0 ≤ min κ θ := le_min hκ hθ
  have ha0 := SequenceAverages.a0_pos S
  have hsN := Real.sqrt_nonneg (N : ℝ)
  have hb1 : 0 ≤ Real.sqrt N * 2 * ((SequenceAverages.a0 S) ^ 2 * (SequenceAverages.a0 S) ^ 2 * Real.sqrt N) *
      (K2 * 2) := by positivity
  -- the left factor on the inputs supported in the support of `h_□`
  have h1 := RC_mid_on hM hR hq hme heM hG U hπG hπGT hGpS hGpT hWS hK2 hsq
  have h1' := BBon_rate_mono (fun y z => dB_nonneg _ y z) hnD (fun y _ => by
    have := aB_pos S y; positivity) (min_le_left κ θ) h1
  -- the right factor `h_□C'_□h_□` on the support of `h_□`
  have h2 := hCh_BB_near hM hR hq hme heM hG U hKc hθ hloc
  have h2' := BB_rate_mono (fun y z => dB_nonneg _ y z) hnD (fun y _ => by
    have := aB_pos S y; positivity) (min_le_right κ θ) h2
  exact BB_comp_on (aB_pos S) (fun y z => dB_nonneg _ y z) (fun x y z => S.dF_triangle x.1 y.1 z.1) hL1 hε0
    (aB_up S) (aB_dn S) hnD hnD hb1 (by positivity) hδ0 (by norm_num) (by norm_num) hε hsum h1' h2'

end WalkLocal
end CoreLean

end
