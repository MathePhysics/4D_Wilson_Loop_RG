/-
The local block bounds of `lem:projection-difference` in BALABAN_CORE.tex on the fine model (the hypotheses `hGT`,
`hDGT`, `hGrT`, `hDT`), from the kernel bounds of `G'_□`, `D_κG'_□`, `G'_□D^*_ν` on the local blocks (`GpT_ker`,
`GpT_ker_Dfw`, `GpT_ker_Dbw`): `G'_□` of the concrete layer is `a₀²π_𝔤G'_□` (`pi_facts`), and a source supported in
one block of a point of `□` reads its local block bound in the given blocks (`BB_given_of_local_B`).

* `blkI_one_blk`, `sum_one_blk`; `hGT_of`, `hDGT_of`, `hGrT_of`, `hDT_of`.
-/
module

public import CoreLean.WalkProjInstD
public import CoreLean.WalkGpTKerD

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  CompressedInverse BlockCalc WalkIdentities WalksG

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **A function supported in the block of a point of `Y` is its own restriction to the blocks of `Y`.** -/
lemma blkI_one_blk (T : SeqDom) {Y : Finset (Bp T)} {y'' : Bp T} (hy'' : y'' ∈ Y)
    {g : Site (SequenceAverages.N0 T) → Mat}
    (hsupp : ∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y''.1) y''.1 → g x = 0) : hmul (blkI T Y) g = g := by
  funext x
  by_cases hx : x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y''.1) y''.1
  · show ((blkI T Y x : ℝ) : ℂ) • g x = g x
    rw [blkI_of_mem Y hx, if_pos hy'', Complex.ofReal_one, one_smul]
  · show ((blkI T Y x : ℝ) : ℂ) • g x = g x
    rw [hsupp x hx, smul_zero]

/-- **The sum of a block bound over a source supported in one block.** -/
lemma sum_one_blk (T : SeqDom) {Y : Finset (Bp T)} {y'' : Bp T} (hy'' : y'' ∈ Y)
    {g : Site (SequenceAverages.N0 T) → Mat}
    (hsupp : ∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y''.1) y''.1 → g x = 0) {gs : ℝ} (hgs : 0 ≤ gs)
    (hgb : ∀ x, ‖g x‖ ≤ gs) (w : Bp T → ℝ) (hw : 0 ≤ w y'') :
    ∑ y' ∈ Y, w y' * nrmB T g y' ≤ w y'' * gs := by
  have h0 : ∀ y' ∈ Y, y' ≠ y'' → nrmB T g y' = 0 := fun y' _ hne => by
    refine le_antisymm (nrmB_le_of le_rfl fun x hx => ?_) (nrmB_nonneg _ _)
    have : g x = 0 := hsupp x fun hx'' => hne (Subtype.ext ((bc_of_mem_blk _ y'.2 hx).symm.trans
      (bc_of_mem_blk _ y''.2 hx'')))
    rw [this, norm_zero]
  rw [Finset.sum_eq_single_of_mem y'' hy'' fun y' hy' hne => by rw [h0 y' hy' hne, mul_zero]]
  exact mul_le_mul_of_nonneg_left (nrmB_le_of hgs fun x _ => hgb x) hw

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

/-- The local sequence of the cube (a notation, so that its terms stay syntactic). -/
local notation "TT" => cubeT hM hR hq hme heM

/-- **The local block bound of `G'_□`** from the kernel bound of the local inverse. -/
theorem hGT_of [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hGpT : ∀ v, GpT hM hR hq hme heM hG U v =
      ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 • piF0 hG Set.univ (Gp' (TT).toDomSeq U (Wf TT U)
        (cubeD (S := S) hM hR hq hme heM) v))
    {K δ : ℝ} (hk : ∀ μ (y : Bp TT), nrmB TT (Gp' (TT).toDomSeq U (Wf TT U) (cubeD (S := S) hM hR hq hme heM) μ) y ≤
      K * ((TT).L : ℝ) ^ (2 * ((TT).toDomSeq).sc y.1) * ∑ y' : Bp TT, Real.exp (-(δ * (TT).dF y.1 y'.1)) *
        nrmB TT μ y') :
    BB (aB TT) (dB TT) (GpT hM hR hq hme heM hG U) (nrmB TT) (nrmB TT) Finset.univ Finset.univ
      ((SequenceAverages.a0 S) ^ 2 * Real.sqrt N * K) 2 δ := by
  refine BB_univ_of fun μ y => ?_
  have hsN := Real.sqrt_nonneg (N : ℝ)
  refine Eq.trans_le (congrArg (fun v => nrmB TT v y) (hGpT μ)) ?_
  refine (nrmB_Gp_le (S := TT) hG _ y).trans ((mul_le_mul_of_nonneg_left (hk μ y) (by positivity)).trans
    (le_of_eq ?_))
  unfold aB dB
  rw [show (((TT).L : ℝ) ^ ((TT).toDomSeq).sc y.1) ^ (2 : ℤ) = ((TT).L : ℝ) ^ (2 * ((TT).toDomSeq).sc y.1) by
    rw [zpow_ofNat, ← pow_mul, mul_comm]]
  rw [a0_cubeT]
  ring

/-- **The local block bound of `D_κG'_□`** from the kernel bound of `D_κ` of the local inverse. -/
theorem hDGT_of [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hU : ∀ μ x, U μ x ∈ G.complexified)
    (hGpT : ∀ v, GpT hM hR hq hme heM hG U v =
      ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 • piF0 hG Set.univ (Gp' (TT).toDomSeq U (Wf TT U)
        (cubeD (S := S) hM hR hq hme heM) v))
    (κ : Fin 4) {K δ : ℝ}
    (hk : ∀ μ (y : Bp TT), nrmB TT (Dfw 1 U κ (Gp' (TT).toDomSeq U (Wf TT U) (cubeD (S := S) hM hR hq hme heM) μ)) y ≤
      K * ((TT).L : ℝ) ^ ((TT).toDomSeq).sc y.1 * ∑ y' : Bp TT, Real.exp (-(δ * (TT).dF y.1 y'.1)) *
        nrmB TT μ y') :
    BB (aB TT) (dB TT) (fun g => DdL true U κ (GpT hM hR hq hme heM hG U g)) (nrmB TT) (nrmB TT) Finset.univ
      Finset.univ ((SequenceAverages.a0 S) ^ 2 * Real.sqrt N * K) 1 δ := by
  refine BB_univ_of fun μ y => ?_
  have hsN := Real.sqrt_nonneg (N : ℝ)
  have e : DdL true U κ (GpT hM hR hq hme heM hG U μ) = ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 •
      piF0 hG Set.univ (Dfw 1 U κ (Gp' (TT).toDomSeq U (Wf TT U) (cubeD (S := S) hM hR hq hme heM) μ)) := by
    rw [DdL_apply, hGpT μ]
    exact (Dd_smul' true U κ _ _).trans (congrArg _ (Dd_comm_pi hG U hU true κ _))
  refine Eq.trans_le (congrArg (fun v => nrmB TT v y) e) ?_
  refine (nrmB_Gp_le (S := TT) hG _ y).trans ((mul_le_mul_of_nonneg_left (hk μ y) (by positivity)).trans
    (le_of_eq ?_))
  unfold aB dB
  rw [zpow_one, a0_cubeT]
  ring

/-- **The local block bound of `G'_□D^*_ν`** from the kernel bound of the local inverse composed with `D^*_ν`. -/
theorem hGrT_of [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hGpT : ∀ v, GpT hM hR hq hme heM hG U v =
      ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 • piF0 hG Set.univ (Gp' (TT).toDomSeq U (Wf TT U)
        (cubeD (S := S) hM hR hq hme heM) v))
    (ν : Fin 4) {K δ : ℝ}
    (hk : ∀ μ (y : Bp TT), nrmB TT (Gp' (TT).toDomSeq U (Wf TT U) (cubeD (S := S) hM hR hq hme heM)
        (Dbw 1 U ν μ)) y ≤
      K * ((TT).L : ℝ) ^ ((TT).toDomSeq).sc y.1 * ∑ y' : Bp TT, Real.exp (-(δ * (TT).dF y.1 y'.1)) *
        nrmB TT μ y') :
    BB (aB TT) (dB TT) (fun g => GpT hM hR hq hme heM hG U (DdL false U ν g)) (nrmB TT) (nrmB TT) Finset.univ
      Finset.univ ((SequenceAverages.a0 S) ^ 2 * Real.sqrt N * K) 1 δ := by
  refine BB_univ_of fun μ y => ?_
  have hsN := Real.sqrt_nonneg (N : ℝ)
  refine Eq.trans_le (congrArg (fun v => nrmB TT v y) (hGpT (DdL false U ν μ))) ?_
  refine (nrmB_Gp_le (S := TT) hG _ y).trans ((mul_le_mul_of_nonneg_left (hk μ y) (by positivity)).trans
    (le_of_eq ?_))
  unfold aB dB
  rw [zpow_one, a0_cubeT]
  ring

open scoped Classical in
include hq in
/-- **`hDT` from the local block bound of `𝒟G'_□`**: for a source in the block of a point of `□` and an output at a
point of `□`, read in the given blocks. -/
theorem hDT_of [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (Dl : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) {b δ : ℝ} {p : ℤ} (hb : 0 ≤ b) (hδ : 0 ≤ δ)
    (hDGT : BB (aB TT) (dB TT) (fun g => Dl (GpT hM hR hq hme heM hG U g)) (nrmB TT) (nrmB TT) Finset.univ
      Finset.univ b p δ) :
    ∀ (g : Site (SequenceAverages.N0 S) → Mat) (y'' : Bp S), y'' ∈ inF hM hR (q := q) → ∀ {gs : ℝ}, 0 ≤ gs →
      (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y''.1) y''.1 → g x = 0) → (∀ x, ‖g x‖ ≤ gs) →
      ∀ y ∈ inF hM hR (q := q), nrmB S ((Dl * GpT hM hR hq hme heM hG U) g) y ≤
        b * aB S y ^ p * Real.exp (-(δ * dB S y y'')) * gs := by
  intro g y'' hy'' gs hgs hsupp hgb y hy
  have hB := BB_given_of_local_B hM hR hq hme heM (Top := fun f => Dl (GpT hM hR hq hme heM hG U f))
    (inF_near hM hR hq) (inF_near hM hR hq) hb hδ
    (BB_blk_in_local hM hR hq hme heM (inF_near hM hR hq) hb hDGT)
  have h := (hB g y).2 hy
  dsimp only at h
  rw [blkI_one_blk S hy'' hsupp, nrmB_blkI, if_pos hy] at h
  refine h.trans ?_
  have hba : 0 ≤ b * aB S y ^ p := mul_nonneg hb (zpow_pos (aB_pos S y) _).le
  rw [mul_assoc (b * aB S y ^ p)]
  exact mul_le_mul_of_nonneg_left (sum_one_blk S hy'' hsupp hgs hgb _ (Real.exp_pos _).le) hba

end WalkLocal
end CoreLean

end
