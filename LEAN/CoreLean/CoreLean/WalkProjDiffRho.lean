/-
The block bounds of the parts `ρ₁`, `ρ₂`, `ρ₃` of the difference of the block inverses (BALABAN_CORE.tex, the proof of
`lem:projection-difference`(ii)): "`(1 - χ₁)C_□`, on the functions supported in `□`, has in the local sequence the
block bound `(B_sf e^{-½δM/L³}, -4, ½δ)`; with the block bound … of `X_□` and `lem:composition`, `ν ↦ ρ₁` has the
block bound `(…e^{-½δM/L³}, 0, ¼δ)`, which holds in the given sequence, its points lying in `□̃¹` and `d_□ ≥ d`. In the
same way, with `lem:domain-difference`(iii), `ν ↦ ρ₂` has the block bound …; `ν ↦ Xχ₁ξ` has the block bound
`(…, 0, ⅛δ)`"; on the fine model, with the inputs `ψν`, `ψ = inC` the indicator of `□`.

* `chF`, `inF`: the points of `𝐁` in `□̃¹` and in `□`;
* `mid_on_chi`: the kernel of `χ₁(X - Y_□)` on the inputs supported in `□̃¹` (`RC_mid_on` with `□̃¹` in place of the
  support of `h_□`);
* `chiCq_BB`: `χ₁C_□ψ` from `□` to `□̃¹`; `rho1_BB`, `rho2_BB`, `rho3_BB`.
-/
import CoreLean.WalkProjDiffBB
import CoreLean.WalkLocalCUnif

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  CompressedInverse BlockCalc WalkIdentities WalksG

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

open scoped Classical in
/-- The points of `𝐁` in `□̃¹`. -/
def chF : Finset (Bp S) := Finset.univ.filter fun y => chiC hM hR (q := q) y.1 ≠ 0

open scoped Classical in
/-- The points of `𝐁` in `□`. -/
def inF : Finset (Bp S) := Finset.univ.filter fun y => inC hM hR (q := q) y.1 ≠ 0

/-- The local sequence of the cube (a notation, so that its terms stay syntactic). -/
local notation "TT" => cubeT hM hR hq hme heM

open scoped Classical in
set_option maxHeartbeats 6400000 in
/-- **The kernel of `χ₁(X - Y_□)` on the inputs supported in `□̃¹`**, from the bound of `(G'^2 - G'^2_□)g` for `g` in
the block of a point of `□̃¹`. -/
theorem mid_on_chi [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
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
    (hsq : ∀ (g : Site (SequenceAverages.N0 S) → Mat) (y' : Bp S), chiC hM hR (q := q) y'.1 ≠ 0 → ∀ {gs : ℝ}, 0 ≤ gs →
      (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y'.1) y'.1 → g x = 0) → (∀ x, ‖g x‖ ≤ gs) →
      ∀ (y : Bp S) {x : Site (SequenceAverages.N0 S)}, x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y.1) y.1 →
        ‖DqL hM hR hq hme heM U g x‖ ≤ K2 * (S.L : ℝ) ^ (4 * (S.toDomSeq).sc y.1) * Real.exp (-(κ * dB S y y')) * gs) :
    BBon (aB S) (dB S) (fun w => hmul (chiC hM hR (q := q)) (XgD S hG U w - YqD hM hR hq hme heM hG U w))
      (nrmD S) (nrmD S) Finset.univ (chF hM hR (q := q)) (chF hM hR (q := q))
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
  have hzero : ∀ y' : Bp S, ¬ chiC hM hR (q := q) y'.1 ≠ 0 → gp y' = 0 := by
    intro y' hy'
    have hny : y' ∉ chF hM hR (q := q) := by
      unfold chF; rw [Finset.mem_filter]; exact fun h => hy' h.2
    have hf0 : f y'.1 = 0 := norm_eq_zero.1 (hf y' hny)
    funext x
    show (if bc S.toDomSeq x = y'.1 then v0 x else 0) = 0
    split_ifs with h
    · show Ad (Wf S U (bc S.toDomSeq x) x)⁻¹ (extB S (RpL S f) (bc S.toDomSeq x)) = 0
      rw [h, extB_RpL S f y'.1, if_pos y'.2, hf0]
      simp [Ad]
    · rfl
  -- the block seminorm of `(G'^2 - G'^2_□)Q'^*w`
  have hDv : nrmB S (DqL hM hR hq hme heM U v0) y ≤ ∑ y' ∈ chF hM hR (q := q),
      K2 * (S.L : ℝ) ^ (4 * (S.toDomSeq).sc y.1) * Real.exp (-(κ * dB S y y')) * (2 * ‖f y'.1‖) := by
    refine nrmB_le_of (Finset.sum_nonneg fun y' _ => by positivity) fun x hx => ?_
    rw [hsplit, map_sum, Finset.sum_apply]
    refine (norm_sum_le _ _).trans ?_
    unfold chF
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
          ∑ y' ∈ chF hM hR (q := q),
            K2 * (S.L : ℝ) ^ (4 * (S.toDomSeq).sc y.1) * Real.exp (-(κ * dB S y y')) * (2 * ‖f y'.1‖))) := by
        gcongr
    _ = _ := by
        rw [hpow]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y' _ => ?_
        unfold nrmD
        ring


open scoped Classical in
include hq in
/-- **`χ₁C_□ψ` from `□` to `□̃¹`**, from a kernel bound of the local block inverse. -/
theorem chiCq_BB [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    {Kc θ : ℝ} (hKc : 0 ≤ Kc) (hθ : 0 ≤ θ)
    (hloc : ∀ (b b' : SequenceIndex.BPt (cubeT hM hR hq hme heM)) (Z : Mat),
      hs (blockInvD (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
          (cubeD (S := S) hM hR hq hme heM) (Pi.single b' Z) b) ≤
        Kc * (((S.L : ℝ) ^ (4 * ((cubeT hM hR hq hme heM).toDomSeq).sc (ptOfBP (cubeT hM hR hq hme heM) b))))⁻¹ *
          (Real.exp (-(θ * (cubeT hM hR hq hme heM).dF (ptOfBP (cubeT hM hR hq hme heM) b)
            (ptOfBP (cubeT hM hR hq hme heM) b'))) * hs Z)) :
    BB (aB S) (dB S)
      (fun f => hmul (chiC hM hR (q := q)) (CqD hM hR hq hme heM hG U (hmul (inC hM hR (q := q)) f)))
      (nrmD S) (nrmD S) (chF hM hR (q := q)) (inF hM hR (q := q)) (Real.sqrt N * Kc) (-4) θ := by
  have hb : 0 ≤ Real.sqrt N * Kc := mul_nonneg (Real.sqrt_nonneg _) hKc
  have hT := Cq_kernel_T hM hR hq hme heM hG U hKc hloc
  have hT' := BB_pre_hmul TT (ψ := inC (S := S) hM hR (q := q)) (inC_abs (S := S) hM hR) hb hT
  exact BB_given_of_local hM hR hq hme heM (chiC_near hM hR) (inC_near hM hR) (chiC_abs hM hR) hb hθ hT'

open scoped Classical in
set_option maxHeartbeats 3200000 in
include hq in
/-- **The block bound of `ν ↦ ρ₁`** (up to the sign): `χ₁X_□(1 - χ₁)C_□ψ` from `□` to `□̃¹`, by the gain
`e^{-(δ/2)M/L³}` of `(1 - χ₁)C_□ψ` in the local sequence (`dF_far_in`, `d ≤ d_□`), `lem:composition` with the kernel of
`X_□` there, and the passage to the given data. -/
theorem rho1_BB [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    {Kc θ bXq ρq δ cT : ℝ} (hKc : 0 ≤ Kc) (hbXq : 0 ≤ bXq) (hδ : 0 ≤ δ) (hδθ : δ ≤ θ) (hδq : δ / 2 ≤ ρq)
    (hloc : ∀ (b b' : SequenceIndex.BPt (cubeT hM hR hq hme heM)) (Z : Mat),
      hs (blockInvD (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
          (cubeD (S := S) hM hR hq hme heM) (Pi.single b' Z) b) ≤
        Kc * (((S.L : ℝ) ^ (4 * ((cubeT hM hR hq hme heM).toDomSeq).sc (ptOfBP (cubeT hM hR hq hme heM) b))))⁻¹ *
          (Real.exp (-(θ * (cubeT hM hR hq hme heM).dF (ptOfBP (cubeT hM hR hq hme heM) b)
            (ptOfBP (cubeT hM hR hq hme heM) b'))) * hs Z))
    (hXq : BB (aB (cubeT hM hR hq hme heM)) (dB (cubeT hM hR hq hme heM)) (XqD hM hR hq hme heM hG U)
      (nrmD (cubeT hM hR hq hme heM)) (nrmD (cubeT hM hR hq hme heM)) Finset.univ Finset.univ bXq (2 + 2) ρq)
    (hεT : 4 * (Real.log (cubeT hM hR hq hme heM).L / (((cubeT hM hR hq hme heM).R *
      (cubeT hM hR hq hme heM).L ^ (cubeT hM hR hq hme heM).mM : ℕ) : ℝ)) ≤ δ / 8)
    (hsumT : ∀ y : Bp (cubeT hM hR hq hme heM), ∑ z : Bp (cubeT hM hR hq hme heM),
      Real.exp (-(δ / 8 * dB (cubeT hM hR hq hme heM) y z)) ≤ cT) :
    BB (aB S) (dB S)
      (fun f => hmul (chiC hM hR (q := q)) (XqD hM hR hq hme heM hG U (hmul (fun z => 1 - chiC hM hR (q := q) z)
        (CqD hM hR hq hme heM hG U (hmul (inC hM hR (q := q)) f)))))
      (nrmD S) (nrmD S) (chF hM hR (q := q)) (inF hM hR (q := q))
      (cT * (S.L : ℝ) ^ 4 * (bXq * (Real.sqrt N * Kc * Real.exp (-(δ / 2 * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3))))))
      0 (δ / 4) := by
  have hL1 : (1 : ℝ) ≤ (TT).L := by exact_mod_cast (TT).Lpos
  have hε0 : 0 ≤ Real.log (TT).L / (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ) :=
    div_nonneg (Real.log_nonneg hL1) (by positivity)
  have hnT : ∀ (v : Site (SequenceAverages.N0 (TT)) → Mat) y, 0 ≤ nrmD TT v y := fun v y => nrmD_nonneg _ v y
  have hb : 0 ≤ Real.sqrt N * Kc := mul_nonneg (Real.sqrt_nonneg _) hKc
  have hcT : 0 ≤ cT := by
    obtain ⟨y0, hy0⟩ := (⟨⟨_, bc_mem_detB (TT) 0⟩⟩ : Nonempty (Bp (TT)))
    exact (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsumT ⟨y0, hy0⟩)
  -- `(1 - χ₁)C_□ψ` in the local sequence, with the gain
  have hT := BB_rate_mono (fun y z => dB_nonneg _ y z) hnT (fun y _ => by
    have := aB_pos (TT) y; positivity) hδθ (Cq_kernel_T hM hR hq hme heM hG U hKc hloc)
  have hA := BB_pre_hmul TT (ψ := inC (S := S) hM hR (q := q)) (inC_abs (S := S) hM hR) hb hT
  have hB := BB_hmul_out TT (φ := fun z => 1 - chiC (S := S) hM hR (q := q) z) (one_sub_chiC_abs (S := S) hM hR) hA
  have hfar : ∀ y ∈ Finset.univ.filter (fun y : Bp (TT) => 1 - chiC (S := S) hM hR (q := q) y.1 ≠ 0),
      ∀ y' ∈ Finset.univ.filter (fun y : Bp (TT) => inC (S := S) hM hR (q := q) y.1 ≠ 0),
        (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 ≤ dB TT y y' := fun y hy y' hy' => by
    have h1 := dF_far_in hM hR hq (one_sub_chiC_ne hM hR (Finset.mem_filter.1 hy).2)
      (inC_ne hM hR (Finset.mem_filter.1 hy').2)
    have h2 : S.dF y.1 y'.1 ≤ (TT).dF y.1 y'.1 := dF_cube_ge hM hR hme heM hq (r := 0) (by norm_num) _ _
    exact h1.trans h2
  have hB' := BB_gain hnT hδ (fun y _ => by have := aB_pos (TT) y; positivity) hfar hB
  -- `lem:composition` with `X_□`
  have hXq' := BB_rate_mono (fun y z => dB_nonneg _ y z) hnT (fun y _ => by
    have := aB_pos (TT) y; positivity) hδq hXq
  have hC := BB_comp (aB_pos (TT)) (fun y z => dB_nonneg _ y z) (fun x y z => (TT).dF_triangle x.1 y.1 z.1) hL1 hε0
    (aB_up (TT)) (aB_dn (TT)) hnT hnT hbXq (by positivity) (by positivity : (0 : ℝ) ≤ δ / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rw [show (1 : ℝ) / 2 * (δ / 2) / 2 = δ / 8 by ring, show ((-4 : ℤ).natAbs) = 4 by norm_num, Nat.cast_ofNat]
        exact hεT)
    (fun y => by rw [show (1 : ℝ) / 2 * (δ / 2) / 2 = δ / 8 by ring]; exact hsumT y) hXq' hB'
  rw [show ((2 : ℤ) + 2 + -4) = 0 by norm_num, show (1 - 1 / 2 : ℝ) * (δ / 2) = δ / 4 by ring,
    show ((-4 : ℤ).natAbs) = 4 by norm_num, L_cubeT hM hR hq hme heM] at hC
  have hbig : 0 ≤ cT * (S.L : ℝ) ^ 4 * (bXq * (Real.sqrt N * Kc *
      Real.exp (-(δ / 2 * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3))))) := by positivity
  exact BB_given_of_local hM hR hq hme heM
    (Top := fun g => XqD hM hR hq hme heM hG U (hmul (fun z => 1 - chiC (S := S) hM hR (q := q) z)
      (CqD hM hR hq hme heM hG U g)))
    (φ := chiC hM hR (q := q)) (ψ := inC hM hR (q := q)) (chiC_near hM hR) (inC_near hM hR) (chiC_abs hM hR) hbig
    (by positivity) hC

open scoped Classical in
set_option maxHeartbeats 6400000 in
include hq in
/-- **The block bound of `ν ↦ ρ₂`**: `χ₁(X - Y_□)χ₁C_□ψ` from `□` to `𝐁`, by `lem:composition` of `mid_on_chi` and
`chiCq_BB`. -/
theorem rho2_BB [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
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
    {K2 κ Kc θ δ cS : ℝ} (hK2 : 0 ≤ K2) (hKc : 0 ≤ Kc) (hδ : 0 ≤ δ) (hδθ : δ ≤ θ) (hδκ : δ ≤ κ)
    (hsq : ∀ (g : Site (SequenceAverages.N0 S) → Mat) (y' : Bp S), chiC hM hR (q := q) y'.1 ≠ 0 → ∀ {gs : ℝ},
      0 ≤ gs → (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y'.1) y'.1 → g x = 0) → (∀ x, ‖g x‖ ≤ gs) →
      ∀ (y : Bp S) {x : Site (SequenceAverages.N0 S)}, x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y.1) y.1 →
        ‖DqL hM hR hq hme heM U g x‖ ≤ K2 * (S.L : ℝ) ^ (4 * (S.toDomSeq).sc y.1) * Real.exp (-(κ * dB S y y')) * gs)
    (hloc : ∀ (b b' : SequenceIndex.BPt (cubeT hM hR hq hme heM)) (Z : Mat),
      hs (blockInvD (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
          (cubeD (S := S) hM hR hq hme heM) (Pi.single b' Z) b) ≤
        Kc * (((S.L : ℝ) ^ (4 * ((cubeT hM hR hq hme heM).toDomSeq).sc (ptOfBP (cubeT hM hR hq hme heM) b))))⁻¹ *
          (Real.exp (-(θ * (cubeT hM hR hq hme heM).dF (ptOfBP (cubeT hM hR hq hme heM) b)
            (ptOfBP (cubeT hM hR hq hme heM) b'))) * hs Z))
    (hεS : 4 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ δ / 8)
    (hsumS : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(δ / 4 * dB S y z)) ≤ cS) :
    BB (aB S) (dB S) (fun f => rho2 hM hR hq hme heM hG U (hmul (inC hM hR (q := q)) f))
      (nrmD S) (nrmD S) Finset.univ (inF hM hR (q := q))
      (cS * (S.L : ℝ) ^ 4 * ((Real.sqrt N * 2 * ((SequenceAverages.a0 S) ^ 2 * (SequenceAverages.a0 S) ^ 2 *
        Real.sqrt N) * (K2 * 2)) * (Real.sqrt N * Kc))) 0 (δ / 2) := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hε0 : 0 ≤ Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
    div_nonneg (Real.log_nonneg hL1) (by positivity)
  have hnD : ∀ (v : Site (SequenceAverages.N0 S) → Mat) y, 0 ≤ nrmD S v y := fun v y => nrmD_nonneg _ v y
  have ha0 := SequenceAverages.a0_pos S
  have hsN := Real.sqrt_nonneg (N : ℝ)
  have hb1 : 0 ≤ Real.sqrt N * 2 * ((SequenceAverages.a0 S) ^ 2 * (SequenceAverages.a0 S) ^ 2 * Real.sqrt N) *
      (K2 * 2) := by positivity
  have h1 := BBon_rate_mono (fun y z => dB_nonneg _ y z) hnD (fun y _ => by
    have := aB_pos S y; positivity) hδκ (mid_on_chi hM hR hq hme heM hG U hπG hπGT hGpS hGpT hWS hK2 hsq)
  have h2 := BB_rate_mono (fun y z => dB_nonneg _ y z) hnD (fun y _ => by
    have := aB_pos S y; positivity) hδθ (chiCq_BB hM hR hq hme heM hG U hKc (hδ.trans hδθ) hloc)
  have hε4 : ((-4 : ℤ).natAbs : ℝ) * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ 1 / 2 * δ / 2 := by
    rw [show ((-4 : ℤ).natAbs) = 4 by norm_num, Nat.cast_ofNat]; linarith
  have hC := BB_comp_on (aB_pos S) (fun y z => dB_nonneg _ y z) (fun x y z => S.dF_triangle x.1 y.1 z.1) hL1 hε0
    (aB_up S) (aB_dn S) hnD hnD hb1 (by positivity) hδ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) hε4
    (fun y => by rw [show (1 : ℝ) / 2 * δ / 2 = δ / 4 by ring]; exact hsumS y) h1 h2
  rw [show ((2 : ℤ) + 2 + -4) = 0 by norm_num, show (1 - 1 / 2 : ℝ) * δ = δ / 2 by ring,
    show ((-4 : ℤ).natAbs) = 4 by norm_num] at hC
  exact hC

open scoped Classical in
set_option maxHeartbeats 3200000 in
include hq in
/-- **The block bound of `ν ↦ ρ₃`**: `(1 - χ₁)Xχ₁C_□ψ` from `□` to the points beyond `2Ma_j`. -/
theorem rho3_BB [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    {bX ρX Kc θ δ cS : ℝ} (hbX : 0 ≤ bX) (hKc : 0 ≤ Kc) (hδ : 0 ≤ δ) (hδθ : δ ≤ θ) (hδX : δ ≤ ρX)
    (hX : BB (aB S) (dB S) (XgD S hG U) (nrmD S) (nrmD S) Finset.univ Finset.univ bX (2 + 2) ρX)
    (hloc : ∀ (b b' : SequenceIndex.BPt (cubeT hM hR hq hme heM)) (Z : Mat),
      hs (blockInvD (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
          (cubeD (S := S) hM hR hq hme heM) (Pi.single b' Z) b) ≤
        Kc * (((S.L : ℝ) ^ (4 * ((cubeT hM hR hq hme heM).toDomSeq).sc (ptOfBP (cubeT hM hR hq hme heM) b))))⁻¹ *
          (Real.exp (-(θ * (cubeT hM hR hq hme heM).dF (ptOfBP (cubeT hM hR hq hme heM) b)
            (ptOfBP (cubeT hM hR hq hme heM) b'))) * hs Z))
    (hεS : 4 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ δ / 8)
    (hsumS : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(δ / 4 * dB S y z)) ≤ cS) :
    BB (aB S) (dB S) (fun f => rho3 hM hR hq hme heM hG U (hmul (inC hM hR (q := q)) f))
      (nrmD S) (nrmD S) (Finset.univ.filter fun y : Bp S => 1 - chiC hM hR (q := q) y.1 ≠ 0) (inF hM hR (q := q))
      (cS * (S.L : ℝ) ^ 4 * (bX * (Real.sqrt N * Kc))) 0 (δ / 2) := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hε0 : 0 ≤ Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
    div_nonneg (Real.log_nonneg hL1) (by positivity)
  have hnD : ∀ (v : Site (SequenceAverages.N0 S) → Mat) y, 0 ≤ nrmD S v y := fun v y => nrmD_nonneg _ v y
  have hsN := Real.sqrt_nonneg (N : ℝ)
  have h1 := BB_rate_mono (fun y z => dB_nonneg _ y z) hnD (fun y _ => by
    have := aB_pos S y; positivity) hδX hX
  have h2 := BB_rate_mono (fun y z => dB_nonneg _ y z) hnD (fun y _ => by
    have := aB_pos S y; positivity) hδθ (chiCq_BB hM hR hq hme heM hG U hKc (hδ.trans hδθ) hloc)
  have hε4 : ((-4 : ℤ).natAbs : ℝ) * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ 1 / 2 * δ / 2 := by
    rw [show ((-4 : ℤ).natAbs) = 4 by norm_num, Nat.cast_ofNat]; linarith
  have hC := BB_comp (aB_pos S) (fun y z => dB_nonneg _ y z) (fun x y z => S.dF_triangle x.1 y.1 z.1) hL1 hε0
    (aB_up S) (aB_dn S) hnD hnD hbX (by positivity) hδ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) hε4
    (fun y => by rw [show (1 : ℝ) / 2 * δ / 2 = δ / 4 by ring]; exact hsumS y) h1 h2
  rw [show ((2 : ℤ) + 2 + -4) = 0 by norm_num, show (1 - 1 / 2 : ℝ) * δ = δ / 2 by ring,
    show ((-4 : ℤ).natAbs) = 4 by norm_num] at hC
  exact BB_hmul_out S (φ := fun z => 1 - chiC hM hR (q := q) z) (one_sub_chiC_abs hM hR) (Xi := inF hM hR (q := q)) hC

end WalkLocal
end CoreLean

end
