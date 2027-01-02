module

public import CoreLean.WilsonLoop.Core.DivergenceBounds
public import CoreLean.WilsonLoop.Core.OneRunProjection
import CoreLean.GridRDtrans
import CoreLean.SBW3
import CoreLean.WalkGRemainder
import CoreLean.WilsonLoop.Core.DataKernelBounds
import CoreLean.WilsonLoop.Core.LocalCubeMargin
import CoreLean.WilsonLoop.Core.LocalCubeWide
import CoreLean.WilsonLoop.Core.SmallOnTransports

/-!
# The gauge-fixing residual of each run

For a one-form `A` of the finer run B, the gauge-fixing residual is `r_B = R_B D*_U A`, and that of
the coarser run A is `r_A = R_A D*_Ũ(χ Q₁ A)`, with `R = I - P` and `P = G'Q'ᵀCQ'G'` the scalar
projection of the run. Both are bounded by the local shell norms of `A`, weighted by the distance.

## Main definitions

* `fineProjection`, `coarseProjection`: the scalars `φ_B`, `φ_A`, the projections of the two
  divergences.
* `fineResidual`, `coarseResidual`: the residuals `r_B`, `r_A`.
* `HasOneRunResidualBounds`: the bounds of these four fields by `gaugeFormNorm`.

## Main statements

* `exists_mem_sharedSites`: the shared blocks cover the domain of run A.
* `localFormNorm_le_gaugeFormNorm`: the weighted norm dominates the local one.
* `HasScalarRunBounds.norm_residual_le`: the estimate of one run, for a source bounded on each
  block, in the block indices and the distance common to the two runs.
* `exists_hasOneRunResidualBounds`: both runs on the local cubes, uniformly.

## Implementation notes

The form `A` is arbitrary. The projection of a divergence on the complexified Lie algebra costs
`√N`, which is absorbed in the constant.

## References

Supplement `prop:form-defect`, `eq:projection-defect-core`, `eq:projection-defect-core-bound`,
`def:two-local-sequences`, `prop:data-operators`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SequenceAverages SequenceOperators MultiscaleAverages SFBounds SmallFieldBlocks
  PairConcrete WalkLocal WilsonLoop Real

variable {S : SeqDom} {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Mat)
local notation "Fine[" A "]" => Site (SequenceAverages.N0 A)

namespace Lattices.SeqDom.IsLocalShift

variable (s : S.IsLocalShift)

/-! ### The blocks of both runs in the indices of the finer one -/

/-- Each site of the cut-off domain lies in a shared block (Supplement
`def:two-local-sequences`). -/
theorem exists_mem_sharedSites {x : Fine[S]} (hx : x ∈ s.dir) :
    ∃ w : detB s.fine.toDomSeq, x ∈ s.sharedSites w := by
  have hy : bc S.toDomSeq x ∈ BD S s.dir := by
    refine (mem_BD S).2 ⟨bc_mem_detB S x, fun z hz ↦ ?_⟩
    have hz' : bc S.toDomSeq z = bc S.toDomSeq x := by
      rw [fiber_eq]; exact (Finset.mem_filter.1 hz).2
    have hsc : S.toDomSeq.sc z = S.toDomSeq.sc x := by rw [← sc_bc S.toDomSeq z, hz', sc_bc]
    rcases Nat.eq_zero_or_pos (S.toDomSeq.sc x) with h | h
    · have hzx : z = x := by
        rw [bc, bc, hsc, h] at hz'
        simpa [cen_zero] using hz'
      exact hzx ▸ hx
    · exact s.sub (S.Ω_anti h (hsc ▸ S.ef_mem_sc z))
  obtain ⟨w, hw, -⟩ := s.exists_fine_center ⟨_, hy⟩
  exact ⟨w, _, hy, hw.symm, mem_blk_bc S x⟩

/-- The blocks of run B, each indexed by its centre. -/
theorem fineSites_eq_blockUnion (w : detB s.fine.toDomSeq) :
    s.fineSites w = blockUnion s.fine {(w : Fine[s.fine])} := by
  ext x
  simp [fineSites, blockUnion]

/-- The centres of the retained blocks of run A at the position of a centre of run B (Supplement
`def:two-local-sequences`). There is at most one. -/
def sharedCenters (w : detB s.fine.toDomSeq) : Set Fine[S] :=
  {y | y ∈ BD S s.dir ∧ S.ef y = s.fine.ef w}

/-- The shared blocks, each indexed by the position of its centre. -/
theorem sharedSites_eq_blockUnion (w : detB s.fine.toDomSeq) :
    s.sharedSites w = blockUnion S (s.sharedCenters w) := by
  ext x
  simp only [sharedSites, blockUnion, sharedCenters, Set.mem_ofPred_eq, and_assoc]

/-- The blocks of run B in the distance of run A (Supplement `prop:form-defect`). -/
theorem isBlockIndex_fine (D : Set Fine[s.fine]) :
    IsBlockIndex s.fine D (fun w : detB s.fine.toDomSeq ↦ {(w : Fine[s.fine])})
      s.formDist s.formSpacing where
  mem_detB := by rintro w _ rfl; exact w.2
  subsingleton _ := Set.subsingleton_singleton
  cover x _ := ⟨⟨_, bc_mem_detB s.fine x⟩, _, rfl, mem_blk_bc s.fine x⟩
  dist_le := by rintro w v _ _ rfl rfl; exact s.formDist_le w v
  spacing := by rintro w _ rfl; rfl

/-- The retained blocks of run A in the indices of run B (Supplement `prop:form-defect`). -/
theorem isBlockIndex_coarse :
    IsBlockIndex S s.dir s.sharedCenters s.formDist s.formSpacing where
  mem_detB h := BD_sub S s.dir h.1
  subsingleton _ _ hy _ hz := GridMaps.ef_inj (hy.2.trans hz.2.symm)
  cover x hx := by
    obtain ⟨w, hw⟩ := s.exists_mem_sharedSites hx
    exact ⟨w, s.sharedSites_eq_blockUnion w ▸ hw⟩
  dist_le {w v y z} hy hz := by
    rw [formDist, ← hy.2, ← hz.2]
    exact le_rfl
  spacing {w y} hy := by
    obtain ⟨v, hv, -, hsp⟩ := s.exists_fine_center ⟨y, hy.1⟩
    rw [← hsp, show w = v from Subtype.ext (GridMaps.ef_inj (hy.2.symm.trans hv.symm))]

/-- The distance of [WL] `lem:shell-reduction`, with the shells of run B numbered from zero. -/
theorem isShellDist_form_sc :
    IsShellDist s.formDist (fun w ↦ (s.fine.toDomSeq.sc w : ℤ)) S.toContSeq.RM := by
  refine ⟨s.isShellDist_form.nonneg, s.isShellDist_form.triangle, fun x y ↦ ?_⟩
  simpa [formShell] using s.isShellDist_form.crossing x y

/-- The weighted norm [WL] `eq:weighted-shell-norm` dominates its entry at the output block. -/
theorem le_weightedShellNorm_form (ν : ℝ) (u : detB s.fine.toDomSeq → ℝ)
    (w : detB s.fine.toDomSeq) : u w ≤ weightedShellNorm s.formDist s.formSpacing ν u w := by
  have h := le_weightedShellNorm s.formDist s.formSpacing ν u w w
  have hd : s.formDist w w = 0 :=
    le_antisymm ((S.toContSeq.dd_le _ _).trans_eq (by simp [dist1])) (S.toContSeq.dd_nonneg _ _)
  have hp : 0 < s.formSpacing w := SeqDom.sp_pos S.Lpos _
  rwa [hd, mul_zero, neg_zero, Real.exp_zero, one_mul, div_self hp.ne', one_mul] at h

/-- The weighted norm of Supplement `prop:form-defect` dominates the local norm at each block. -/
theorem localFormNorm_le_gaugeFormNorm (U : Config N (SequenceAverages.N0 s.fine)) (β δ₀ : ℝ)
    (A : Form1 N (SequenceAverages.N0 s.fine)) (w : detB s.fine.toDomSeq) :
    localFormNorm s.fine U β A w ≤ gaugeFormNorm s U β A δ₀ w :=
  s.le_weightedShellNorm_form _ _ w

/-! ### The estimate of one run -/

/-- The constant of one projection in Supplement `eq:projection-defect-core-bound`, for the
constant `C` of the scalar operators and the rate `δ₀`. -/
def projectionConst (N L : ℕ) (C δ₀ : ℝ) : ℝ :=
  √N * C ^ 3 * (L : ℝ) ^ (9 : ℝ) * (2 * (L : ℝ) ^ 4 * summationC1 L (1 / 3) (δ₀ / 27)) ^ 3

theorem projectionConst_nonneg (N L : ℕ) {C : ℝ} (hC : 0 ≤ C) (δ₀ : ℝ) :
    0 ≤ projectionConst N L C δ₀ := by
  have := summationC1_nonneg L (1 / 3) (δ₀ / 27)
  unfold projectionConst
  positivity

variable [NeZero N]

/-- The projection and the residual of one run in Supplement `prop:form-defect`, for either run
`T` of a local shift, in the block indices of run B and the distance of run A. The source `f` is
bounded on each block of the domain. -/
theorem _root_.CoreLean.WilsonLoop.HasScalarRunBounds.norm_residual_le {T : SeqDom}
    (hTL : T.L = S.L) {hG : G.LieInput} {V : Config N (SequenceAverages.N0 T)} {D : Set Fine[T]}
    {r C K δ₀ : ℝ} (h : HasScalarRunBounds T hG V D r C) (hC : 0 ≤ C) (hD : WideDom T D)
    (hW : ∀ y ∈ detB T.toDomSeq, ∀ x, (Wf T V y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {c : detB s.fine.toDomSeq → Set Fine[T]}
    (hb : IsBlockIndex T D c s.formDist s.formSpacing) (hδ : δ₀ ∈ Set.Ioc (0 : ℝ) 1)
    (hr : δ₀ / 27 ≤ r) (hlog : 3 * log S.L ≤ δ₀ / 81 * S.toContSeq.RM)
    (hRM : summationR1 S.L (1 / 3) (δ₀ / 27) ≤ S.toContSeq.RM)
    {f : Form0 N (SequenceAverages.N0 T)} {u : detB s.fine.toDomSeq → ℝ} (hK : 0 ≤ K)
    (hu : ∀ w, 0 ≤ u w) (hf : ∀ w, ∀ x ∈ blockUnion T (c w), x ∈ D → ‖f x‖ ≤ K * u w)
    {w : detB s.fine.toDomSeq} {x : Fine[T]} (hx : x ∈ blockUnion T (c w)) :
    (∀ μ, ‖PsD T hG (fun _ ↦ True) logM V 1 D f x‖ +
      s.formSpacing w * ‖D0 (aC T) V (PsD T hG (fun _ ↦ True) logM V 1 D f) μ x‖ ≤
        2 * K * projectionConst N S.L C δ₀ *
          weightedShellNorm s.formDist s.formSpacing (δ₀ / 81) u w) ∧
    ‖RsD T hG (fun _ ↦ True) logM V 1 D f x‖ ≤
      (√N * K + K * projectionConst N S.L C δ₀) *
        weightedShellNorm s.formDist s.formSpacing (δ₀ / 81) u w := by
  have hsum (v) : ∑ j, exp (-(δ₀ / 81 * s.formDist v j)) ≤
      2 * (S.L : ℝ) ^ 4 * summationC1 S.L (1 / 3) (δ₀ / 27) := by
    have := s.sum_formDist_le (r := δ₀ / 27) (by linarith [hδ.1]) (by linarith [hδ.2]) hRM v
    rwa [show 1 / 3 * (δ₀ / 27) = δ₀ / 81 by ring] at this
  have hη : 0 < sp S.L (S.k + 1) 0 := SeqDom.sp_pos S.Lpos _
  have hℓ (v) : s.formSpacing v = (T.L : ℝ) ^ (((s.fine.toDomSeq.sc v : ℤ) : ℝ)) *
      sp S.L (S.k + 1) 0 := by
    rw [hTL, Int.cast_natCast, rpow_natCast]
    simp only [formSpacing, sp, pow_zero, one_mul]
  have hval := h.norm_PsD_le hC hD hW hb s.isShellDist_form_sc hη hℓ hδ.1.le hr
    (by rwa [hTL]) hsum hK hu hf (Int.natCast_nonneg _) hx
  have hgrad := h.norm_D0_PsD_le hC hD hW hb s.isShellDist_form_sc hη hℓ hδ.1.le hr
    (by rwa [hTL]) hsum hK hu hf (Int.natCast_nonneg _) hx
  have e : √N * C ^ 3 * K * (T.L : ℝ) ^ (9 : ℝ) *
      (2 * (S.L : ℝ) ^ 4 * summationC1 S.L (1 / 3) (δ₀ / 27)) ^ 3 =
        K * projectionConst N S.L C δ₀ := by
    rw [hTL, projectionConst]
    ring
  rw [e] at hval hgrad
  refine ⟨fun μ ↦ ?_, ?_⟩
  · linarith [hgrad μ]
  have hle := s.le_weightedShellNorm_form (δ₀ / 81) u w
  have hM := (hu w).trans hle
  have hP : ‖piF0 hG D f x‖ ≤
      √N * K * weightedShellNorm s.formDist s.formSpacing (δ₀ / 81) u w := by
    change ‖D.indicator (fun x ↦ piProj hG (f x)) x‖ ≤ _
    by_cases hxD : x ∈ D
    · rw [Set.indicator_of_mem hxD, mul_assoc]
      refine (WalkGSeries.norm_piProj_le hG _).trans (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _))
      exact (hf w x hx hxD).trans (mul_le_mul_of_nonneg_left hle hK)
    · rw [Set.indicator_of_notMem hxD, norm_zero]
      positivity
  change ‖piF0 hG D f x - PsD T hG (fun _ ↦ True) logM V 1 D f x‖ ≤ _
  rw [add_mul]
  exact (norm_sub_le _ _).trans (add_le_add hP hval)

/-! ### The two residuals -/

/-- The scalar `φ_B = P_B D*_U A` of Supplement `prop:form-defect`. -/
def fineProjection (hG : G.LieInput) (U : Config N (SequenceAverages.N0 s.fine))
    (D : Set Fine[s.fine]) (A : Form1 N (SequenceAverages.N0 s.fine)) :
    Form0 N (SequenceAverages.N0 s.fine) :=
  PsD s.fine hG (fun _ ↦ True) logM U 1 D (Ds1 (aC s.fine) U A)

/-- The gauge-fixing residual `r_B = R_B D*_U A` of run B in Supplement `prop:form-defect`. -/
def fineResidual (hG : G.LieInput) (U : Config N (SequenceAverages.N0 s.fine))
    (D : Set Fine[s.fine]) (A : Form1 N (SequenceAverages.N0 s.fine)) :
    Form0 N (SequenceAverages.N0 s.fine) :=
  RsD s.fine hG (fun _ ↦ True) logM U 1 D (Ds1 (aC s.fine) U A)

/-- The scalar `φ_A = P_A D*_Ũ(χ Q₁ A)` of Supplement `prop:form-defect`. -/
def coarseProjection (hG : G.LieInput) (U : Config N (SequenceAverages.N0 s.fine))
    (A : Form1 N (SequenceAverages.N0 s.fine)) : Form0 N (SequenceAverages.N0 S) :=
  PsD S hG (fun _ ↦ True) logM (firstAverage (fun _ ↦ True) logM U) 1 s.dir
    (Ds1 (aC S) (firstAverage (fun _ ↦ True) logM U) (s.restrictQ U A))

/-- The gauge-fixing residual `r_A = R_A D*_Ũ(χ Q₁ A)` of run A in Supplement
`prop:form-defect`, for the cut average of the form of run B. -/
def coarseResidual (hG : G.LieInput) (U : Config N (SequenceAverages.N0 s.fine))
    (A : Form1 N (SequenceAverages.N0 s.fine)) : Form0 N (SequenceAverages.N0 S) :=
  RsD S hG (fun _ ↦ True) logM (firstAverage (fun _ ↦ True) logM U) 1 s.dir
    (Ds1 (aC S) (firstAverage (fun _ ↦ True) logM U) (s.restrictQ U A))

/-- The bounds of each run alone in the gauge-fixing part of Supplement `prop:form-defect`, for
every form `A` of run B: the residuals, and the projections with their gradients. -/
structure HasOneRunResidualBounds (hG : G.LieInput) (U : Config N (SequenceAverages.N0 s.fine))
    (D : Set Fine[s.fine]) (β δ₀ C : ℝ) : Prop where
  /-- The residual of run B on each of its blocks. -/
  fine : ∀ (A : Form1 N (SequenceAverages.N0 s.fine)) (w : detB s.fine.toDomSeq),
    ∀ x ∈ s.fineSites w, ‖s.fineResidual hG U D A x‖ ≤ C * gaugeFormNorm s U β A δ₀ w
  /-- The residual of run A on each shared block. -/
  coarse : ∀ (A : Form1 N (SequenceAverages.N0 s.fine)) (w : detB s.fine.toDomSeq),
    ∀ x ∈ s.sharedSites w, ‖s.coarseResidual hG U A x‖ ≤ C * gaugeFormNorm s U β A δ₀ w
  /-- The projection of run B and its gradient in the spacing of the block. -/
  fineProjection : ∀ (A : Form1 N (SequenceAverages.N0 s.fine)) (w : detB s.fine.toDomSeq),
    ∀ x ∈ s.fineSites w, ∀ μ, ‖s.fineProjection hG U D A x‖ +
      s.formSpacing w * ‖D0 (aC s.fine) U (s.fineProjection hG U D A) μ x‖ ≤
        C * gaugeFormNorm s U β A δ₀ w
  /-- The projection of run A and its gradient in the spacing of the block. -/
  coarseProjection : ∀ (A : Form1 N (SequenceAverages.N0 s.fine)) (w : detB s.fine.toDomSeq),
    ∀ x ∈ s.sharedSites w, ∀ μ, ‖s.coarseProjection hG U A x‖ +
      s.formSpacing w * ‖D0 (aC S) (firstAverage (fun _ ↦ True) logM U)
        (s.coarseProjection hG U A) μ x‖ ≤ C * gaugeFormNorm s U β A δ₀ w

variable {s} in
/-- The bounds of one run in Supplement `prop:form-defect` persist under larger constants and
smaller rates of the weighted norm. -/
theorem HasOneRunResidualBounds.mono {hG : G.LieInput} {U : Config N (SequenceAverages.N0 s.fine)}
    {D : Set Fine[s.fine]} {β δ₀ δ₁ C C' : ℝ} (h : s.HasOneRunResidualBounds hG U D β δ₀ C)
    (hC₀ : 0 ≤ C) (hC : C ≤ C') (hδ : δ₁ ≤ δ₀) : s.HasOneRunResidualBounds hG U D β δ₁ C' := by
  have key (A : Form1 N (SequenceAverages.N0 s.fine)) (w : detB s.fine.toDomSeq) :
      C * gaugeFormNorm s U β A δ₀ w ≤ C' * gaugeFormNorm s U β A δ₁ w :=
    mul_le_mul hC (gaugeFormNorm_anti s U β A hδ w) ((localFormNorm_nonneg _ _ _ _ _).trans
      (s.localFormNorm_le_gaugeFormNorm U β δ₀ A w)) (hC₀.trans hC)
  exact
    { fine := fun A w x hx ↦ (h.fine A w x hx).trans (key A w)
      coarse := fun A w x hx ↦ (h.coarse A w x hx).trans (key A w)
      fineProjection := fun A w x hx μ ↦ (h.fineProjection A w x hx μ).trans (key A w)
      coarseProjection := fun A w x hx μ ↦ (h.coarseProjection A w x hx μ).trans (key A w) }

/-- The constant of `HasOneRunResidualBounds` from the constant `K` of the two sources and the
constant `C` of the scalar operators. -/
def residualConst (N L : ℕ) (K C δ₀ : ℝ) : ℝ :=
  √N * K + 2 * K * projectionConst N L C δ₀

variable {s} in
/-- The bounds of each run in Supplement `prop:form-defect`, from the scalar estimates of both runs
and the bounds of the two sources. -/
theorem HasDivergenceBounds.hasOneRunResidualBounds {hG : G.LieInput}
    {U : Config N (SequenceAverages.N0 s.fine)} {D : Set Fine[s.fine]} {β r C K δ₀ : ℝ}
    (h : s.HasDivergenceBounds U β K) (hK : 4 ≤ K) (hR : S.L ≤ S.R * S.L ^ S.mM)
    (hU : ∀ x ∈ D, ∀ μ, LatticePaths.IsU (U μ (x - unit _ μ))) (hC : 0 ≤ C)
    (hA : HasScalarRunBounds S hG (firstAverage (fun _ ↦ True) logM U) s.dir r C)
    (hB : HasScalarRunBounds s.fine hG U D r C)
    (hDA : WideDom S s.dir) (hDB : WideDom s.fine D)
    (hWA : ∀ y ∈ detB S.toDomSeq, ∀ x, (Wf S (firstAverage (fun _ ↦ True) logM U) y x : Mat) ∈
      Matrix.unitaryGroup (Fin N) ℂ)
    (hWB : ∀ y ∈ detB s.fine.toDomSeq, ∀ x, (Wf s.fine U y x : Mat) ∈
      Matrix.unitaryGroup (Fin N) ℂ)
    (hδ : δ₀ ∈ Set.Ioc (0 : ℝ) 1) (hr : δ₀ / 27 ≤ r)
    (hlog : 3 * log S.L ≤ δ₀ / 81 * S.toContSeq.RM)
    (hRM : summationR1 S.L (1 / 3) (δ₀ / 27) ≤ S.toContSeq.RM) :
    s.HasOneRunResidualBounds hG U D β δ₀ (residualConst N S.L K C δ₀) := by
  have hK₀ : 0 ≤ K := by linarith
  have hP := projectionConst_nonneg N S.L hC δ₀
  have hM (A) (w : detB s.fine.toDomSeq) := localFormNorm_nonneg s.fine U β A w
  have hM' (A w) : 0 ≤ gaugeFormNorm s U β A δ₀ w :=
    (hM A w).trans (s.localFormNorm_le_gaugeFormNorm U β δ₀ A w)
  have hle₁ : √N * K + K * projectionConst N S.L C δ₀ ≤ residualConst N S.L K C δ₀ := by
    unfold residualConst
    linarith [mul_nonneg hK₀ hP]
  have hle₂ : 2 * K * projectionConst N S.L C δ₀ ≤ residualConst N S.L K C δ₀ := by
    unfold residualConst
    linarith [mul_nonneg (sqrt_nonneg (N : ℝ)) hK₀]
  have runB (A) {w : detB s.fine.toDomSeq} {x} (hx : x ∈ s.fineSites w) :=
    HasScalarRunBounds.norm_residual_le s (T := s.fine) rfl hB hC hDB hWB (s.isBlockIndex_fine D)
      hδ hr hlog hRM hK₀ (hM A) (fun v z hz hzD ↦ (s.norm_Ds1_fine_le hR A
        (s.fineSites_eq_blockUnion v ▸ hz) (hU z hzD)).trans
          (mul_le_mul_of_nonneg_right hK (hM A v))) (s.fineSites_eq_blockUnion w ▸ hx)
  have runA (A) {w : detB s.fine.toDomSeq} {x} (hx : x ∈ s.sharedSites w) :=
    HasScalarRunBounds.norm_residual_le s (T := S) rfl hA hC hDA hWA s.isBlockIndex_coarse
      hδ hr hlog hRM hK₀ (hM A) (fun v z hz _ ↦ h.coarse A v z (s.sharedSites_eq_blockUnion v ▸ hz))
      (s.sharedSites_eq_blockUnion w ▸ hx)
  exact
    { fine := fun A w x hx ↦ (runB A hx).2.trans (mul_le_mul_of_nonneg_right hle₁ (hM' A w))
      coarse := fun A w x hx ↦ (runA A hx).2.trans (mul_le_mul_of_nonneg_right hle₁ (hM' A w))
      fineProjection := fun A w x hx μ ↦
        ((runB A hx).1 μ).trans (mul_le_mul_of_nonneg_right hle₂ (hM' A w))
      coarseProjection := fun A w x hx μ ↦
        ((runA A hx).1 μ).trans (mul_le_mul_of_nonneg_right hle₂ (hM' A w)) }

end Lattices.SeqDom.IsLocalShift

namespace WilsonLoop

/-- A field small near a domain has its links in the group on the bonds between sites within one
step of the domain (Supplement `def:two-local-sequences`(iii)). -/
theorem IsSmallNear.mem_carrier {V : Config N (SequenceAverages.N0 S)}
    {Ω : Set (Tor (ellT S.L S.mT))} {α : ℝ} (h : IsSmallNear S G V Ω α) {x : Fine[S]} {μ : Fin 4}
    (hx : x ∈ nearD S (S.ef ⁻¹' Ω)) (hx' : x + unit _ μ ∈ nearD S (S.ef ⁻¹' Ω)) :
    V μ x ∈ G.carrier := by
  obtain ⟨j, Q, hs, -, hQ⟩ := h.small
  have hsp : 0 ≤ 2 * sp S.L S.k (j + 1) := by
    have := SeqDom.sp_pos (k := S.k) S.Lpos (j + 1)
    positivity
  exact hs.mem_carrier (hQ _ hx _ (by rwa [dist_self])) (hQ _ hx' _ (by rwa [dist_self]))

/-- A field small near a domain has unitary links into each of its sites (Supplement
`def:two-local-sequences`(iii)). -/
theorem IsSmallNear.isU_sub_unit {V : Config N (SequenceAverages.N0 S)}
    {Ω : Set (Tor (ellT S.L S.mT))} {α : ℝ} (h : IsSmallNear S G V Ω α) {x : Fine[S]}
    (hx : x ∈ S.ef ⁻¹' Ω) (μ : Fin 4) : LatticePaths.IsU (V μ (x - unit _ μ)) :=
  G.unitary _ (h.mem_carrier (sub_unit_mem_nearD hx μ)
    (by rw [sub_add_cancel]; exact mem_nearD_of_mem hx))

/-- **The gauge-fixing residual of each run** on the local cubes of Supplement `prop:form-defect`.
The rate may be any number below the threshold, and the constant precedes the Hölder exponent. -/
theorem exists_hasOneRunResidualBounds [NeZero N] [CompactSpace G.carrier] (hG : G.LieInput)
    (L : ℕ) (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ (m₀ e₀ d₀ : ℕ) (α r : ℝ), 0 < α ∧ 0 < r ∧ ∀ δ₀ ∈ Set.Ioc (0 : ℝ) (min 1 r),
      ∃ C : ℝ, 0 < C ∧ ∀ β ∈ Set.Ioo (0 : ℝ) 1,
        OnLocalCubes G L (m₀ + 1) e₀ d₀ α δ₀ fun b t U D ↦ b ≤ 4 →
          t.HasOneRunResidualBounds hG U D β δ₀ C := by
  obtain ⟨m₀, a₁, r, C, ha₁, hr, hC, hdata⟩ := exists_dataKernelInputs hG L hodd hL
  obtain ⟨a₂, K, ha₂, hK, hdiv⟩ := exists_hasDivergenceBounds G L hodd hL
  let K' := K + 4
  have hK' : 0 < K' := by positivity
  refine ⟨m₀, 2, 0, min a₁ a₂, r, lt_min ha₁ ha₂, hr, fun δ₀ hδ ↦ ?_⟩
  have hN : 0 < √(N : ℝ) := sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  have hP := SeqDom.IsLocalShift.projectionConst_nonneg N L hC.le δ₀
  refine ⟨SeqDom.IsLocalShift.residualConst N L K' C δ₀, by
    unfold SeqDom.IsLocalShift.residualConst; positivity, fun β hβ ↦ ?_⟩
  intro S hSL s e m b hme heM j hj hj₀ c U hm he hd hT hw hl hsU hsV hb
  have cubes {P} {m' : ℕ} {a : ℝ} (hm' : m' ≤ m) (ha : min a₁ a₂ ≤ a)
      (H : OnLocalCubes G L m' 2 0 a δ₀ P) :=
    H.mono hm' le_rfl le_rfl ha S hSL s e m b hme heM j hj hj₀ c U le_rfl he hd hT hw hl hsU hsV
  obtain ⟨hA, hB, hDB, hWA, hWB, -⟩ := cubes (by omega) (min_le_left _ _) (hdata δ₀ hδ)
  have hdiv' := cubes (by omega) (min_le_right _ _)
    ((hdiv β hβ δ₀).mono le_rfl (Nat.zero_le 2) le_rfl le_rfl) hb
  obtain ⟨hR, -⟩ := cubes (by omega) le_rfl
    ((onLocalCubes_isSmallNearCut G L (min a₁ a₂) δ₀).mono le_rfl (Nat.zero_le 2) le_rfl le_rfl) hb
  obtain ⟨⟨Ω, hD, hΩ⟩, hE, hΩA⟩ := cubes (Nat.zero_le _) le_rfl
    (onLocalCubes_isSmallNear G L (by omega) (min a₁ a₂) δ₀)
  have hRM := cubeSpec_RM (b := b) S hme heM hj c
  subst hSL
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hlog := log_nonneg hL₁
  refine SeqDom.IsLocalShift.HasDivergenceBounds.hasOneRunResidualBounds (K := K')
    (hdiv'.mono (by linarith)) (by linarith) hR (fun x hx μ ↦ hΩ.isU_sub_unit (hD ▸ hx) μ)
    hC.le hA hB (hE ▸ hΩA.wide) hDB hWA hWB ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩ ?_ ?_ ?_
  · linarith [hδ.1, hδ.2.trans (min_le_right _ _)]
  · rw [hRM]
    change 3 * log S.L ≤ _
    linarith
  · rw [hRM]
    refine (summationR1_anti_of_mul_le S.Lpos (by linarith [hδ.1]) ?_).trans
      ((le_max_right _ _).trans hw)
    linarith [hδ.1]

end WilsonLoop

end CoreLean
