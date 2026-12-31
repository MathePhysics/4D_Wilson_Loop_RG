module

public import CoreLean.WilsonLoop.Core.BlockTransportUnitary
public import CoreLean.WilsonLoop.Core.CellUnionBall
public import CoreLean.WilsonLoop.Core.ScalarDefectDifferences
public import CoreLean.WilsonLoop.Core.TwoLocalSequences
public import CoreLean.WilsonLoop.Core.SmallFieldNormGauge
public import CoreLean.SFFarTerm
public import CoreLean.WalkSmall
public import CoreLean.WalkHloc
import CoreLean.LocalUnitsCubeGeom
import CoreLean.RAF2
import CoreLean.ShortestExists
import CoreLean.ShortestPaths
import CoreLean.StepPartsReal
import CoreLean.WilsonLoop.Core.BondLiftLocality

/-!
# The scalar defect on shared cubes

## Main definitions and statements

* `shellSource` puts arbitrary scalar coefficients on the layers of the constraint form.
* `averagingDefect_eq` identifies the source of the difference of the two constraint forms.
* `shellNorm` uses the covariant Hölder number, already scaled by the shell spacing.
* `cubeShift_dir` identifies the cutoff of a walk cube.
* `exists_scalarDefect_sources` combines the averaging and difference sources with the
  shell bound of Supplement `prop:scalar-defect`.

## Implementation notes and references

Supplement `prop:scalar-defect`, [WL] `eq:shell-norm`, `eq:defect-sources`.
We index the estimates by B, so that the extra shell is zero and A's shell zero is one.
The averages use the concrete logarithm of the Core's fine model. The identity holds
for arbitrary forms. Only the estimate of the one-form source needs the gauge change.
The reading-box diameter and the local distance estimate keep the radius at `8L`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SequenceAverages SequenceIndex MultiscaleAverages ConcretePairing PairConcrete
  SFBounds SmallFieldBlocks SmallFieldDecay RetainedSmallField

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Mat)

namespace SequenceOperators

variable (S : SeqDom) (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop)
  (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ)
  (U : Config N (SequenceAverages.N0 S)) (w : ℕ → ℝ)

/-- The source `Q'ᵀ (w ℓ⁻²) Q' v` for layer coefficients `w` (Supplement `prop:scalar-defect`). -/
def shellSource (v : Form0 N (SequenceAverages.N0 S)) : Form0 N (SequenceAverages.N0 S) :=
  QpseqStar S inN log U fun y ↦
    ((w y.1.1 : ℂ) * ((y.ay : ℂ) ^ 2)⁻¹) • Qpseq S inN log U v y

/-- Core `eq:constraint-forms` with arbitrary coefficients and two arguments. -/
theorem pairForm0_shellSource (f v : Form0 N (SequenceAverages.N0 S)) :
    pairForm0 (aC S) f (shellSource S inN log U w v) =
      ∑ y : BPt S, (w y.1.1 : ℂ) * (y.ay : ℂ) ^ 2 *
        ntr (Qpseq S inN log U f y * Qpseq S inN log U v y) := by
  rw [wpair_symm, shellSource, QpseqStar_spec]
  simp only [pairB, CriticalConcrete.pairF, wpair_apply, smul_mul_assoc, ntr_smul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hy := Complex.ofReal_ne_zero.mpr y.ay_pos.ne'
  rw [ntr_mul_comm]
  push_cast
  field_simp

/-- The scalar constraint operator uses the layer coefficients of Core `eq:constraint-forms`. -/
theorem constraintOp0_eq_shellSource (aa : ℝ) (v : Form0 N (SequenceAverages.N0 S)) :
    constraintOp0 S inN log U aa v = shellSource S inN log U (aseq aa S.L) v := rfl

/-- The scalar bilinear constraint form, Core `eq:constraint-forms`. -/
theorem pairForm0_constraintOp0 (aa : ℝ) (f v : Form0 N (SequenceAverages.N0 S)) :
    pairForm0 (aC S) f (constraintOp0 S inN log U aa v) =
      ∑ y : BPt S, (aseq aa S.L y.1.1 : ℂ) * (y.ay : ℂ) ^ 2 *
        ntr (Qpseq S inN log U f y * Qpseq S inN log U v y) := by
  rw [constraintOp0_eq_shellSource, pairForm0_shellSource]

/-- The signed coefficients in B's indices (Supplement `prop:scalar-defect`). -/
def averagingCoeff (aa : ℝ) (L : ℕ) : ℕ → ℝ
  | 0 => -aa
  | n + 1 => aseq aa L n - aseq aa L (n + 1)

end SequenceOperators

open SequenceOperators

namespace Lattices.SeqDom.IsLocalShift

variable {A : SeqDom} (s : A.IsLocalShift) (U : Config N (SequenceAverages.N0 s.fine))

/-- The first scalar average with A's Dirichlet cutoff (Supplement `def:two-local-sequences`). -/
def restrictQp (v : Form0 N (SequenceAverages.N0 s.fine)) : Form0 N (SequenceAverages.N0 A) :=
  s.dir.indicator (firstQp U v)

/-- A's unused points on its zeroth layer give no terms (Supplement `prop:scalar-defect`). -/
theorem Qpseq_restrictQp_eq_zero (v : Form0 N (SequenceAverages.N0 s.fine))
    (y : BPt A) (hy : y.1.2 ∉ s.E) :
    Qpseq A (fun _ ↦ True) logM (firstAverage (fun _ ↦ True) logM U)
      (s.restrictQp U v) y = 0 := by
  have h : y.1.1 = 0 := Nat.eq_zero_of_not_pos fun hp ↦
    hy (s.sub (A.Ω_anti hp y.2.2.1.1))
  rw [Qpseq_scale_zero _ _ _ _ _ _ h, restrictQp]
  apply Set.indicator_of_notMem
  change A.ef (crd A 0 y.1.2) ∉ s.E
  rwa [BlockFormDirichlet.LayerBump.ef_crd0 A (T_zero_of_mem A y.2.2.1.2)]

/-- The averaging part of Supplement `prop:scalar-defect`, as an identity on all forms. -/
theorem averagingDefect_eq (aa : ℝ) (f v : Form0 N (SequenceAverages.N0 s.fine)) :
    pairForm0 (aC A) (s.restrictQp U f)
        (constraintOp0 A (fun _ ↦ True) logM (firstAverage (fun _ ↦ True) logM U)
          aa (s.restrictQp U v)) -
      pairForm0 (aC s.fine) f (constraintOp0 s.fine (fun _ ↦ True) logM U aa v) =
      pairForm0 (aC s.fine) f
        (shellSource s.fine (fun _ ↦ True) logM U (averagingCoeff aa A.L) v) := by
  rw [pairForm0_constraintOp0, pairForm0_constraintOp0, pairForm0_shellSource,
    sub_eq_iff_eq_add, ← Finset.sum_add_distrib]
  apply s.sum_shift
  · intro y hy
    simp [s.Qpseq_restrictQp_eq_zero U f y hy, ntr]
  · intro y hy
    simp [hy, averagingCoeff, aseq]
  · intro y hy
    rw [s.Qpseq_shift U f y hy, s.Qpseq_shift U v y hy, s.ay_shift]
    simp only [shift_fst, averagingCoeff, fine_L, restrictQp, Complex.ofReal_sub]
    ring

end Lattices.SeqDom.IsLocalShift

namespace SequenceOperators

variable (S : SeqDom) (U : Config N (SequenceAverages.N0 S)) (β : ℝ)
  (v : Form0 N (SequenceAverages.N0 S)) (j : ℕ)

/-- [WL] `eq:shell-norm` on any set of sites. The weight in Core `eq:holder` includes the spacing to
the power β, since the distance is divided by the spacing before taking the quotient. -/
def shellNorm (X : Set (Site (SequenceAverages.N0 S))) : ℝ :=
  supOn (fun p : Fin 4 × Site (SequenceAverages.N0 S) ↦ p.2 ∈ X)
    (fun p ↦ (sp S.L S.k j)⁻¹ * ‖v p.2‖ + ‖D0 (aC S) U v p.1 p.2‖) +
  holderNormOn S.L j U β (D0 (aC S) U v) (fun _ x z ↦ x ∈ X ∧ z ∈ X)

variable {X Y : Set (Site (SequenceAverages.N0 S))}

/-- Nonnegativity of [WL] `eq:shell-norm`. -/
theorem shellNorm_nonneg : 0 ≤ shellNorm S U β v j X := by
  have := sp_pos (k := S.k) S.Lpos j
  exact add_nonneg (supOn_nonneg fun _ ↦ by positivity) holderNormOn_nonneg

/-- Enlarging the set of blocks increases the norm of [WL] `eq:shell-norm`. -/
theorem shellNorm_mono (h : X ⊆ Y) : shellNorm S U β v j X ≤ shellNorm S U β v j Y := by
  have := sp_pos (k := S.k) S.Lpos j
  apply add_le_add
  · refine (supOn_le_iff (supOn_nonneg fun _ ↦ by positivity)).mpr fun p hp ↦ ?_
    apply le_supOn (a := p)
    exact h hp
  · refine (holderNormOn_le_iff holderNormOn_nonneg).mpr fun i x z γ hx ↦ ?_
    exact (holderNormOn_le_iff holderNormOn_nonneg).mp le_rfl i x z γ ⟨h hx.1, h hx.2⟩

/-- Invariance of [WL] `eq:shell-norm` under a unitary gauge. -/
theorem shellNorm_gauge (X : Set (Site (SequenceAverages.N0 S)))
    (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hu : ∀ x, (u x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    shellNorm S (U.gauge u) β (AdF0 u v) j X = shellNorm S U β v j X := by
  rw [shellNorm, shellNorm, D0_gauge]
  simp only [AdF0, AdF1, SupportCont.opNorm_Ad_unitary (hu _)]
  exact congrArg (_ + ·) (holderNormOn_gauge_of_unitary S.L j U β (D0 (aC S) U v)
    (u := u) (P := fun _ x z ↦ x ∈ X ∧ z ∈ X) fun _ x _ _ ↦ hu x)

/-- Blocks within weighted distance `8L` in [WL] `eq:shell-norm`. -/
def shellSites (y : Site (SequenceAverages.N0 S)) : Set (Site (SequenceAverages.N0 S)) :=
  {x | ∃ z ∈ detB S.toDomSeq, S.dF y z ≤ 8 * S.L ∧ x ∈ Blk S.toDomSeq (S.toDomSeq.sc z) z}

/-- The zeroth order estimate from [WL] `eq:shell-norm`. -/
theorem norm_le_mul_shellNorm {x : Site (SequenceAverages.N0 S)} (hx : x ∈ X) :
    ‖v x‖ ≤ sp S.L S.k j * shellNorm S U β v j X := by
  rw [← inv_mul_le_iff₀ (sp_pos S.Lpos j), shellNorm]
  refine le_add_of_le_of_nonneg ?_ holderNormOn_nonneg
  generalize h : (fun p : Fin 4 × Site (SequenceAverages.N0 S) ↦
    (sp S.L S.k j)⁻¹ * ‖v p.2‖ + ‖D0 (aC S) U v p.1 p.2‖) = F
  refine le_trans ?_ (le_supOn (a := ((0 : Fin 4), x)) (f := F) (P := fun p ↦ p.2 ∈ X) hx)
  rw [← h]
  exact le_add_of_nonneg_right (norm_nonneg _)

/-- The block mean contracts the supremum for isometric transports
(Supplement `prop:scalar-defect`). -/
theorem norm_avgW_le_of_unitary {y : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq)
    (hW : ∀ z ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S U y z : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {b : ℝ} (hb : ∀ z ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ‖v z‖ ≤ b) :
    ‖avgW S.toDomSeq (Wf S U) y v‖ ≤ b := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  rw [avgW_blk _ _ hy, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    SeqDom.toDomSeq_L, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
  rw [← card_Blk S hy, ← nsmul_eq_mul, ← Finset.sum_const]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z hz ↦ ?_)
  rw [SupportCont.opNorm_Ad_unitary (hW z hz)]
  exact hb z hz

/-- Averaging and lifting cost no factor for unitary transports on the block
(Supplement `prop:scalar-defect`, averaging part). -/
theorem norm_shellSource_le [NeZero N] (w : ℕ → ℝ) {y x : Site (SequenceAverages.N0 S)}
    (hy : y ∈ detB S.toDomSeq) (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y)
    (hW : ∀ z ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S U y z : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    (toBP S y hy).ay * ‖shellSource S (fun _ ↦ True) logM U w v x‖ ≤
      |w (S.toDomSeq.sc y)| * shellNorm S U β v (S.toDomSeq.sc y) (shellSites S y) := by
  have he := (toBP S y hy).ay_pos
  have havg : ‖avgW S.toDomSeq (Wf S U) y v‖ ≤
      (toBP S y hy).ay * shellNorm S U β v (S.toDomSeq.sc y) (shellSites S y) := by
    refine norm_avgW_le_of_unitary S U v hy hW fun z hz ↦ ?_
    exact norm_le_mul_shellNorm S U β v _ (X := shellSites S y)
      ⟨y, hy, by rw [S.dF_self]; positivity, hz⟩
  rw [shellSource, QpseqStar_eq, QpStar, (sc_mem_blk _ hy hx).2, extB, dite_eq_left hy,
    SupportCont.opNorm_Ad_unitary (SupportCont.unitary_inv (hW x hx)), norm_smul,
    Qpseq_toBP S U v hy, norm_mul, norm_inv, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos he]
  change _ ≤ |w (toBP S y hy).1.1| * _
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left havg
    (by positivity)) he.le)
  exact le_of_eq (by field_simp)

/-- Sharp shell factor of Supplement `prop:scalar-defect` for the averaging part. -/
def averagingRate (L : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | n + 2 => ((L : ℝ) ^ (2 * (n + 1)))⁻¹

/-- The coefficient estimate of Supplement `lem:two-run-averages`(iv), in B's indices. -/
theorem abs_averagingCoeff_le {aa : ℝ} (ha : 0 < aa) (L n : ℕ) :
    |averagingCoeff aa L n| ≤ aa * averagingRate L n := by
  match n with
  | 0 => simp [averagingCoeff, averagingRate, abs_of_pos ha]
  | 1 => simp [averagingCoeff, averagingRate, aseq]
  | n + 2 =>
    rw [averagingCoeff, abs_of_nonneg (sub_nonneg.mpr (aseq_succ_le ha _ _)), averagingRate]
    exact (aseq_sub_aseq_succ_le ha L _).trans
      (mul_le_mul_of_nonneg_right (aseq_le ha _ _) (by positivity))

/-- Supplement `prop:scalar-defect`, the bound for the source in `averagingDefect_eq`. -/
theorem norm_averagingSource_le [NeZero N] {aa : ℝ} (ha : 0 < aa)
    {y x : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq)
    (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y)
    (hW : ∀ z ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S U y z : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    (toBP S y hy).ay * ‖shellSource S (fun _ ↦ True) logM U (averagingCoeff aa S.L) v x‖ ≤
      aa * averagingRate S.L (S.toDomSeq.sc y) *
        shellNorm S U β v (S.toDomSeq.sc y) (shellSites S y) := by
  exact (norm_shellSource_le S U β v _ hy hx hW).trans
    (mul_le_mul_of_nonneg_right (abs_averagingCoeff_le ha _ _) (shellNorm_nonneg ..))

end SequenceOperators

open WalkLocal

namespace Lattices.SeqDom.IsLocalShift

variable {S : SeqDom} (s : S.IsLocalShift) {e m' : ℕ} (r : ℕ) (hme : m' + 1 ≤ e)
  (heM : e + 1 ≤ S.mM) {j : ℕ} (hj : j ≤ S.k) (c : Tor (ellT S.L S.mT))

local notation "LA" => cubeSpec S e m' r hme heM j hj c
local notation "LB" => cubeSpec s.fine e m' r hme heM (j + 1) (Nat.succ_le_succ hj) c

/-- The radii of the two sequences agree ([WL] `eq:local-sequence`). -/
theorem cubeSpec_ρ_succ (n : ℕ) : (LB).ρ (n + 1) = (LA).ρ n := by
  simp only [cubeSpec, sM, ← Finset.sum_Ico_add' _ n j 1, S.sp_shift]

/-- The grid sides of the local sequences agree (Supplement `def:two-local-sequences`). -/
theorem cubeSpec_sl_succ (n : ℕ) : (LB).sl (n + 1) = (LA).sl n := by
  simp only [LocalSpec.sl, cubeSpec, S.sp_shift]

/-- Positive domains of the same cube in both runs ([WL] `eq:shared-shells`). -/
theorem cubeSpec_Ω_succ (hj₀ : 0 < j) {n : ℕ} (hn : 0 < n) :
    (LB).Ωl (n + 1) = (LA).Ωl n := by
  rw [LocalSpec.Ωl_of_ne _ (Nat.succ_ne_zero _), LocalSpec.Ωl_of_ne _ hn.ne',
    s.cubeSpec_sl_succ r hme heM hj c n]
  have hρ₁ : (LB).ρ1 = (LA).ρ1 := by
    simp only [cubeSpec, sM, S.sp_shift]
  congr 1
  rw [LocalSpec.tgt, LocalSpec.tgt, show (LB).j = j + 1 from rfl, show (LA).j = j from rfl,
    s.cubeSpec_ρ_succ r hme heM hj c n, s.cubeSpec_ρ_succ r hme heM hj c j, hρ₁,
    s.fine_Ω_succ hj₀, s.fine_Ω_succ (Nat.succ_pos j)]
  simp only [Nat.succ_eq_add_one, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]
  rfl

/-- Shift of the local sequences of a shared cube (Supplement `def:two-local-sequences`(i)).
`cubeLoc` is `cubeSpec` with the centre of a walk cube. -/
def cubeShift (hj₀ : 0 < j) : (LA).toSeqDom.IsLocalShift where
  E := (LB).Ωl 1
  sub := by
    change (LA).Ωl 1 ⊆ _
    rw [← s.cubeSpec_Ω_succ r hme heM hj c hj₀ one_pos]
    exact (LB).toSeqDom.Ω_succ 1
  cells := by
    have h := (LB).toSeqDom.cubes 1 le_rfl (Nat.succ_pos _)
    simpa only [LocalSpec.toSeqDom, fine_L, fine_k, fine_mT, S.sp_shift, cubeSpec] using h
  sep := by
    intro hk
    change 0 < S.k at hk
    have h := (LB).toSeqDom.sep 1 le_rfl (Nat.succ_lt_succ hk)
    change _ → ((LA).Ωl 1).Nonempty → _ < setDist _ ((LA).Ωl 1)
    rw [← s.cubeSpec_Ω_succ r hme heM hj c hj₀ one_pos]
    simpa only [LocalSpec.toSeqDom, fine_L, fine_k, fine_mT, S.sp_shift, cubeSpec] using h

/-- Run B really is the `cubeSpec` of the same centre at the next scale. -/
theorem cubeShift_fine (hj₀ : 0 < j) :
    (s.cubeShift r hme heM hj c hj₀).fine = (LB).toSeqDom := by
  let t := s.cubeShift r hme heM hj c hj₀
  refine (SeqDom.mk.injEq ..).mpr
    ⟨t.fine_L, t.fine_k, t.fine_mT, t.fine_mM, t.fine_R, heq_of_eq ?_⟩
  funext n
  match n with
  | 0 => rfl
  | 1 => rfl
  | n + 2 => exact (s.cubeSpec_Ω_succ r hme heM hj c hj₀ (Nat.succ_pos n)).symm

/-- The side of the walk grid is an integral multiple of the finest local cell side
([WL] `eq:local-sequence`). -/
theorem sM_eq_mul_sl : sM S j = ((S.L ^ (S.mM - m' + j) : ℕ) : ℝ) * (LA).sl 0 := by
  have hpow : (S.L : ℝ) ^ (S.mM - m' + j) * S.L ^ m' =
      (S.L : ℝ) ^ S.mM * S.L ^ j := by rw [← pow_add, ← pow_add]; congr 1; omega
  simp only [sM, LocalSpec.sl, cubeSpec, sp, pow_zero, Nat.cast_pow]
  linear_combination -eta S.L S.k * hpow

/-- The Dirichlet radius is a positive integral multiple of the finest local cell side
([WL] `eq:local-sequence`). -/
theorem ρ_zero_eq_mul_sl : ∃ R : ℕ, (LA).ρ 0 = (R + 1 : ℝ) * (LA).sl 0 := by
  let R := (5 + r) * S.L ^ (S.mM - m' + j) + 2 * S.L ^ (e - m') * ∑ i ∈ Finset.Ico 0 j, S.L ^ i
  have hR : 0 < R := by unfold R; have := S.Lpos; positivity
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero hR.ne'
  refine ⟨a, ?_⟩
  rw [← Nat.cast_succ, ← ha]
  change (5 + r : ℝ) * sM S j + 2 * ((S.L ^ e : ℕ) : ℝ) *
    ∑ i ∈ Finset.Ico 0 j, sp S.L S.k i = _
  rw [sM_eq_mul_sl r hme heM hj c]
  have hpow : (S.L : ℝ) ^ (e - m') * S.L ^ m' = (S.L : ℝ) ^ e := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  simp only [R, LocalSpec.sl, cubeSpec, sp, pow_zero, ← Finset.sum_mul]
  push_cast
  linear_combination -2 * (∑ i ∈ Finset.Ico 0 j, (S.L : ℝ) ^ i) * eta S.L S.k * hpow

section WalkCube

variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
  {q : (WalkBridge.toScales S hM hR).Idx} (hq : (WalkBridge.toDomains S hM hR).InD q)
  (hq₀ : 0 < q.1.val)

/-- Run B's local sequence at the shared centre (Supplement `def:two-local-sequences`(i)). -/
def walkCubeSpecB : LocalSpec s.fine :=
  cubeSpec s.fine e m' r hme heM (q.1.val + 1) (Nat.succ_le_succ (isWalkCube_of_InD hM hR hq).hj)
    (cubeC (S := S) hM hR (q := q))

/-- The shift on the local sequences of a walk cube (Supplement `def:two-local-sequences`(i)). -/
def walkCubeShift : (cubeLoc hM hR hme heM (r := r) hq).toSeqDom.IsLocalShift :=
  s.cubeShift r hme heM (isWalkCube_of_InD hM hR hq).hj (cubeC (S := S) hM hR (q := q)) hq₀

/-- The shifted local sequence is the one for B at the next scale. -/
theorem walkCubeShift_fine :
    (s.walkCubeShift r hme heM hM hR hq hq₀).fine =
      (s.walkCubeSpecB r hme heM hM hR hq).toSeqDom :=
  s.cubeShift_fine r hme heM _ _ hq₀

/-- The Dirichlet domain on B's fine sites (Supplement `def:two-local-sequences`(ii)). -/
def walkCubeDomB : Set (Site (SequenceAverages.N0 s.fine)) :=
  {x | dist (s.fine.ef x) (cubeC (S := S) hM hR (q := q)) ≤
    (s.walkCubeSpecB r hme heM hM hR hq).ρ 0}

/-- The configurations of a cube in Supplement `def:two-local-sequences`(iii). For the
enlargement of order `r` the same nine layers of smallness are required around it. -/
def IsCubePair (G : GaugeGroup N) (q : (WalkBridge.toScales S hM hR).Idx)
    (U : Config N (SequenceAverages.N0 s.fine)) (α : ℝ) : Prop :=
  SmallOn G s.fine (q.1.val + 1)
    (tcube s.fine (q.1.val + 1) (cubeC (S := S) hM hR (q := q)) (r + 9)) U α 0 ∧
  SmallOn G S q.1 (tcube S q.1 (cubeC (S := S) hM hR (q := q)) (r + 9))
    (firstAverage (fun _ ↦ True) logM U) α 0

/-- The index one domain of B restricted to A's sites is `cubeDir` ([WL] `eq:shared-shells`).
The faces are at half-odd multiples of the cell side, so no site is on one. -/
theorem cubeShift_dir :
    (s.walkCubeShift r hme heM hM hR hq hq₀).dir = cubeDir hM hR hme heM (r := r) hq := by
  let j := q.1.val
  let z := cubeC hM hR (q := q)
  let l := cubeLoc hM hR hme heM (r := r) hq
  let K := S.L ^ (S.mM - m' + j)
  have hside : sM S j = (K : ℝ) * l.sl 0 := sM_eq_mul_sl r hme heM l.hj z
  have hz (ν) : CubeGeometry.IsCornerC (ellT S.L S.mT) (l.sl 0) (z ν) := by
    obtain ⟨d, hd⟩ : Odd K := S.L_odd.pow
    refine ⟨((q.2 ν).val * K + d + 1 : ℕ), ?_⟩
    change ((sM S j * (((q.2 ν).val : ℝ) + 1 / 2) : ℝ) : AddCircle (ellT S.L S.mT)) + _ = _
    rw [← AddCircle.coe_add, hside, hd]
    congr 1
    push_cast
    ring
  obtain ⟨a, hr⟩ : ∃ a : ℕ, l.ρ 0 = (a + 1 : ℝ) * l.sl 0 := ρ_zero_eq_mul_sl r hme heM l.hj z
  let b := s.walkCubeSpecB r hme heM hM hR hq
  change S.ef ⁻¹' b.Ωl 1 = S.ef ⁻¹' Metric.closedBall z (l.ρ 0)
  rw [b.Ωl_of_ne one_ne_zero, b.tgt_lt (show 1 < j + 1 from Nat.succ_lt_succ hq₀),
    show b.sl 1 = l.sl 0 from s.cubeSpec_sl_succ r hme heM l.hj z 0,
    show b.ρ 1 = l.ρ 0 from s.cubeSpec_ρ_succ r hme heM l.hj z 0, hr]
  exact congrArg (Set.preimage S.ef) (cellUnion_ball_corner (l.sl_pos 0) hz a)

end WalkCube

/-- [WL] `eq:defect-form`, `eq:defect-sources` for the scalar operators, with B's indices.
The exponent is zero on the extra shell and the first shared shell. -/
def HasScalarDefectSources (U : Config N (SequenceAverages.N0 s.fine))
    (D : Set (Site (SequenceAverages.N0 s.fine))) (aa β C : ℝ) : Prop :=
  ∀ v : Form0 N (SequenceAverages.N0 s.fine), Function.support v ⊆ D →
    ∃ (s₁ : Form1 N (SequenceAverages.N0 s.fine)) (s₀ : Form0 N (SequenceAverages.N0 s.fine)),
      (∀ f : Form0 N (SequenceAverages.N0 s.fine), Function.support f ⊆ D →
        pairForm0 (aC S) (s.restrictQp U f)
            (DeltaP S (fun _ ↦ True) logM (firstAverage (fun _ ↦ True) logM U)
              aa (s.restrictQp U v)) -
          pairForm0 (aC s.fine) f (DeltaP s.fine (fun _ ↦ True) logM U aa v) =
        pairForm1 (aC s.fine) (D0L (aC s.fine) U f) s₁ + pairForm0 (aC s.fine) f s₀) ∧
      ∀ y ∈ detB s.fine.toDomSeq, ∀ x ∈ Blk s.fine.toDomSeq (s.fine.toDomSeq.sc y) y,
        ∀ μ, ‖s₁ μ x‖ + sp S.L s.fine.k (s.fine.toDomSeq.sc y) * ‖s₀ x‖ ≤
          C * (S.L : ℝ) ^ (-β * ((s.fine.toDomSeq.sc y - 1 : ℕ) : ℝ)) *
            shellNorm s.fine U β v (s.fine.toDomSeq.sc y) (shellSites s.fine y)

end Lattices.SeqDom.IsLocalShift

section Sources

open SeqDom RetainedUnit RetainedGauge WalkLocalTransports RelativeAverage AxialStraightLattice
  BoxGeometry RegularAverages BlockPaths LatticePaths BlockHolonomies Blocks Transports
  AxialReference

/-- The fine lattice distance dominates the weighted distance in fine units
(Core `lem:distance`). -/
theorem Lattices.SeqDom.dF_le_d1 (S : SeqDom) (x z : Site (SequenceAverages.N0 S)) :
    S.dF x z ≤ d1 x z := by
  have h := wdist_seg_le S.toContSeq.D (S.lift x) (S.dlift x z) 0
    (fun _ _ ↦ by rw [S.D_Ω, S.Ω_zero]; trivial)
  rw [S.projT_lift, S.projT_lift_dlift, S.sum_abs_dlift, S.D_a, sp, pow_zero, one_mul,
    mul_comm (d1 x z : ℝ), inv_mul_cancel_left₀ (eta_pos S.Lpos).ne'] at h
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h

namespace SequenceOperators

variable (S : SeqDom) {x y z : Site (SequenceAverages.N0 S)}

/-- Supplement `prop:scalar-defect`. Each reading box has diameter at most `2L - 1`,
leaving four units for the two block radii. On higher layers even the full `2L`
comparison ball fits, since the segment stays in the first domain. -/
theorem mem_shellSites_of_dinf (hR : S.L ≤ S.R * S.L ^ S.mM)
    (hy : y ∈ detB S.toDomSeq) (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y)
    (hz : dinf z x ≤ 2 * S.L) (hi : dinf z x < 2 * S.L ∨ 2 ≤ S.toDomSeq.sc y) :
    z ∈ shellSites S y := by
  refine ⟨_, bc_mem_detB S z, ?_, mem_blk_bc S z⟩
  have hxy : S.dF y x ≤ 2 :=
    ENNReal.toReal_le_of_le_ofReal (by norm_num) (S.wdist_block_le hy hx)
  have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hzx : (d1 x z : ℝ) ≤ 4 * dinf z x := by
    rw [dinf_comm]; exact_mod_cast S.d1_le_four_dinf x z
  have hmid : S.dF x z + 4 ≤ 8 * S.L := by
    rcases hi with hi | hi
    · have : (dinf z x : ℝ) + 1 ≤ 2 * S.L := by exact_mod_cast hi
      linarith [S.dF_le_d1 x z]
    rw [← sc_of_mem_blk S hy hx] at hi
    have hd : (dinf z x : ℝ) ≤ 2 * S.L := by exact_mod_cast hz
    have hp := pow_le_pow_right₀ (show (1 : ℝ) ≤ S.L by linarith) hi
    have hseg := S.dF_le_near (c := 1) (by rw [one_mul]; exact_mod_cast hR) x z
      (by rw [one_mul, dinf_comm]; nlinarith)
    have hpow : (S.L : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq.sc x - 1) :=
      le_self_pow₀ (by linarith) (by omega)
    have h8 : S.dF x z ≤ 8 :=
      hseg.trans ((div_le_iff₀ (by positivity)).2 (by linarith))
    linarith
  linarith [S.dF_triangle y x (bc S.toDomSeq z), S.dF_triangle x z (bc S.toDomSeq z),
    dF_bc_le S z]

/-- The first derivative term of [WL] `eq:shell-norm`. -/
theorem norm_D0_le_shellNorm (U : Config N (SequenceAverages.N0 S)) (β : ℝ)
    (v : Form0 N (SequenceAverages.N0 S)) (j : ℕ) {X : Set (Site (SequenceAverages.N0 S))}
    (hx : x ∈ X) (μ : Fin 4) : ‖D0 (aC S) U v μ x‖ ≤ shellNorm S U β v j X := by
  have := Lattices.sp_pos (k := S.k) S.Lpos j
  rw [shellNorm]
  refine le_add_of_le_of_nonneg ?_ holderNormOn_nonneg
  refine le_trans ?_ (le_supOn (a := (μ, x)) hx)
  exact le_add_of_nonneg_left (by positivity)

/-- The Hölder term of [WL] `eq:shell-norm` along a shortest comparison path. -/
theorem norm_sub_le_shellNorm (U : Config N (SequenceAverages.N0 S)) (β : ℝ)
    (v : Form0 N (SequenceAverages.N0 S)) (j : ℕ) {X : Set (Site (SequenceAverages.N0 S))}
    (hx : x ∈ X) (hz : z ∈ X) (μ : Fin 4) (hne : x ≠ z) (hd : d1 x z ≤ S.L ^ j)
    {γ : List (Bond (SequenceAverages.N0 S))} (hg : IsShortest x z γ) :
    ‖Ad (U.hol γ) (D0 (aC S) U v μ z) - D0 (aC S) U v μ x‖ ≤
      shellNorm S U β v j X * ((d1 x z : ℝ) * eta S.L S.k / sp S.L S.k j) ^ β := by
  have := Lattices.sp_pos (k := S.k) S.Lpos j
  have hL : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
  have hpos : 0 < (d1 x z : ℝ) := by exact_mod_cast d1_pos hne
  rw [sp, mul_div_mul_right _ _ (eta_pos S.Lpos).ne', mul_comm, ← inv_mul_le_iff₀
    (by positivity), ← Real.rpow_neg (by positivity), shellNorm]
  refine le_add_of_nonneg_of_le (supOn_nonneg fun _ ↦ by positivity) ?_
  exact (holderNormOn_le_iff holderNormOn_nonneg).mp le_rfl μ x z γ ⟨hx, hz⟩ hne hd hg

/-- Comparison of the averaging and oscillation rates in Supplement `prop:scalar-defect`. -/
theorem averagingRate_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ} (hβ : β ≤ 1) (i : ℕ) :
    averagingRate L i ≤ (L : ℝ) ^ (-β * ((i - 1 : ℕ) : ℝ)) := by
  have h : (1 : ℝ) ≤ L := by exact_mod_cast hL
  match i with
  | 0 => simp [averagingRate]
  | 1 => simp [averagingRate]
  | i + 2 =>
    rw [averagingRate, ← Real.rpow_natCast, ← Real.rpow_neg (by positivity)]
    apply Real.rpow_le_rpow_of_exponent_le h
    push_cast
    nlinarith

end SequenceOperators

namespace Lattices.SeqDom.IsLocalShift

variable {S : SeqDom} (s : S.IsLocalShift)

local notation "T" => s.fine
local notation "F" => Site (SequenceAverages.N0 s.fine)
local notation "C₁" => Site (nn (hS S) S.mT (S.k + 1) 1)
local notation "e₁" => nn_succ_succ (hS S) S.mT S.k 0
local notation "D₁" => Site.cast (nn_succ_succ (hS S) S.mT S.k 0) ⁻¹' s.dir
local notation "a₁" => sp S.L s.fine.k 1

/-- The first lattice of B has A's coordinates (Supplement `def:two-local-sequences`). -/
theorem mem_cast_dir_iff (w : C₁) : w ∈ D₁ ↔ levelPoint T 1 w ∈ s.fine.Ω 1 := by
  have he : S.ef (w.cast e₁) = levelPoint T 1 w := by
    funext ν
    change levelPoint S 0 _ ν = _
    refine (levelPoint_apply S (Nat.zero_le _) _ _).trans (Eq.trans ?_
      (levelPoint_apply T (j := 1) (Nat.succ_pos _) w ν).symm)
    simp only [fine_L, fine_k, S.sp_shift, Site.val_cast_apply]
    rfl
  change S.ef (w.cast e₁) ∈ s.E ↔ _
  rw [he, fine_Ω_one]

/-- A reading box meets one of the two blocks (Supplement `lem:average-square`). -/
private theorem dist_reader {x : F} {w : C₁} {κ μ : Fin 4}
    (hb : BoxBond (up (hS S) S.mT (S.k + 1) 0 w) (hS S) κ μ x) :
    dist (s.fine.ef x) (levelPoint T 1 w) ≤ 2 * a₁ ∧
    dist (s.fine.ef x) (levelPoint T 1 (w + unit _ κ)) ≤ 2 * a₁ := by
  have h := blockN_subset_of_bm_or_bp (S := T) (l := 0) (y := w) (κ := κ)
    (Nat.succ_pos _) hb.1 (mem_blockN_zero x)
  have hd := dist_levelPoint_succ T (j := 1) (Nat.succ_pos _) w κ
  change dist _ _ ≤ a₁ at hd
  have := Lattices.sp_pos (k := s.fine.k) S.Lpos 1
  simp only [blockN, Set.mem_union, Set.mem_ofPred_eq, fine_L] at h
  have hhalf : a₁ / 2 ≤ 2 * a₁ := by linarith
  rcases h with h | h
  · exact ⟨h.trans hhalf, (dist_triangle _ _ _).trans ((add_le_add h hd).trans (by linarith))⟩
  · rw [dist_comm] at hd
    exact ⟨(dist_triangle _ _ _).trans ((add_le_add h hd).trans (by linarith)), h.trans hhalf⟩

/-- Neighbours at the first spacing stay inside the cutoff on higher shells
(Supplement `prop:scalar-defect`). -/
private theorem mem_dir_of_dist (hR : S.L ≤ S.R * S.L ^ S.mM)
    {x : F} (hi : 2 ≤ s.fine.toDomSeq.sc x) {w : C₁}
    (hw : dist (s.fine.ef x) (levelPoint T 1 w) ≤ 2 * a₁) : w ∈ D₁ := by
  apply (s.mem_cast_dir_iff w).2
  refine s.fine.layer_bonds_i (c := 1) (by rw [one_mul]; exact_mod_cast hR)
    (hi.trans (s.fine.toDomSeq.sc_le x)) (s.fine.Ω_anti hi (s.fine.ef_mem_sc x)) ?_
  rw [dist_comm, one_mul]
  have hL : (2 : ℝ) < S.L := by exact_mod_cast S.three_le_L
  apply hw.trans_lt
  rw [show sp s.fine.L s.fine.k 2 = S.L * a₁ by simp [sp, sq, mul_assoc]]
  exact mul_lt_mul_of_pos_right hL (Lattices.sp_pos S.Lpos _)

/-- The boundary source vanishes above the first shared shell, and on the bottom two
shells its weighted norm costs at most eight (Supplement `prop:scalar-defect`). -/
private theorem boundary_le (hR : S.L ≤ S.R * S.L ^ S.mM)
    (U : Config N (SequenceAverages.N0 T)) (β : ℝ) (v : Form0 N (SequenceAverages.N0 T))
    (ht : ∀ w ∈ D₁, ∀ p : Pts (hS S),
      (RelativeAverage.trans U (up (hS S) S.mT (S.k + 1) 0 w) (hS S) p : Mat) ∈
        Matrix.unitaryGroup (Fin N) ℂ)
    {y x : F} (hy : y ∈ detB s.fine.toDomSeq)
    (hx : x ∈ Blk s.fine.toDomSeq (s.fine.toDomSeq.sc y) y) :
    sp S.L s.fine.k (s.fine.toDomSeq.sc y) * ‖scalarBoundarySource (h := hS S) U s.dir (aC S) v x‖ ≤
      8 * (S.L : ℝ) ^ (-β * ((s.fine.toDomSeq.sc y - 1 : ℕ) : ℝ)) *
        shellNorm T U β v (s.fine.toDomSeq.sc y) (shellSites T y) := by
  let w := blockIndex (h := hS S) (m := S.mT) (j := 0) (Nat.succ_pos S.k) x
  obtain ⟨p, hp⟩ := exists_eq_ofs_blockIndex (h := hS S) (m := S.mT) (j := 0)
    (Nat.succ_pos S.k) x
  let z := up (hS S) S.mT (S.k + 1) 0 w
  change x = ofs z (offP _ p) at hp
  have hm := shellNorm_nonneg T U β v (s.fine.toDomSeq.sc y) (X := shellSites T y)
  rw [hp]
  by_cases hd : boundaryDegree s.dir (w.cast e₁) = 0
  · rw [scalarBoundarySource_eq_zero (h := hS S) _ U _ v w p hd, norm_zero, mul_zero]
    positivity
  have hw : w ∈ D₁ := by
    by_contra h
    exact hd (boundaryDegree_eq_zero _ fun h' ↦ (h h').elim)
  have hi : s.fine.toDomSeq.sc y ≤ 1 := by
    by_contra! hi
    rw [← sc_of_mem_blk T hy hx] at hi
    have hdist : dist (s.fine.ef x) (levelPoint T 1 w) ≤ a₁ / 2 :=
      blockN_subset_blockN_of_mem_regB T (l := 0) (Nat.succ_pos _) (y := w)
        (w := x) ⟨_, offP_inM _ p, hp⟩ (mem_blockN_zero _)
    apply hd
    refine boundaryDegree_eq_zero _ fun _ μ ↦ ?_
    have hn (u : C₁) (hu : dist (levelPoint T 1 w) (levelPoint T 1 u) ≤ a₁) :
        u.cast e₁ ∈ s.dir :=
      s.mem_dir_of_dist hR hi ((dist_triangle _ _ _).trans
        ((add_le_add hdist hu).trans (by linarith [Lattices.sp_pos (k := s.fine.k) S.Lpos 1])))
    rw [← Site.cast_add_unit, ← Site.cast_unit e₁ μ, ← Site.cast_sub]
    refine ⟨hn _ (dist_levelPoint_succ T (j := 1) (Nat.succ_pos _) w μ), hn _ ?_⟩
    have hprev (u : C₁) (he : u + unit _ μ = w) :
        dist (levelPoint T 1 w) (levelPoint T 1 u) ≤ a₁ := by
      rw [dist_comm, ← he]
      exact dist_levelPoint_succ T (j := 1) (Nat.succ_pos _) u μ
    exact hprev _ (sub_add_cancel _ _)
  rw [Nat.sub_eq_zero_of_le hi, Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one]
  have hb := norm_scalarBoundarySource_le (h := hS S) (aC S) U s.dir v w p (ht w hw)
    (M := a₁ * shellNorm T U β v (s.fine.toDomSeq.sc y) (shellSites T y))
  have ha : 0 < a₁ := Lattices.sp_pos S.Lpos 1
  have he : ‖aC S‖ = a₁ := by
    rw [aC, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (SequenceAverages.a0_pos S)]
    exact (by simp [SequenceAverages.a0, sp] : SequenceAverages.a0 S = sp S.L S.k 0).trans
      (S.sp_shift 0).symm
  rw [he] at hb
  refine (mul_le_mul (s.fine.sp_mono hi) (hb ?_) (norm_nonneg _) ha.le).trans_eq
    (by field_simp)
  intro q
  refine (norm_le_mul_shellNorm T U β v _ ?_).trans
    (mul_le_mul_of_nonneg_right (s.fine.sp_mono hi) hm)
  have hd : dinf (ofs z (offP _ q)) x < 2 * S.L := by
    rw [hp]
    have hoff (u : Pts (hS S)) : Bm z (hS S) (ofs z (offP _ u)) :=
      bm_ofs (four_mul_add_two_le_nn _ _ _ 0 (Nat.succ_pos _)) (offP_inM _ u)
    exact (dinf_le_of_inBoxB (κ := 0) (.inl (hoff q)) (.inl (hoff p))).trans_lt
      (by have := L_eq S; omega)
  exact mem_shellSites_of_dinf T hR hy hx hd.le (.inl hd)

/-- The difference estimate in the gauge of the cube (Supplement `prop:scalar-defect`).
One extra layer of averaging is allowed above the scale `j` of the cube. -/
private theorem exists_difference_bound (N h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (S : SeqDom), hS S = h → ∀ (s : S.IsLocalShift),
      S.L ≤ S.R * S.L ^ S.mM → 4 * hS S + 4 ≤ SequenceAverages.N0 s.fine →
      ∀ (j : ℕ) (U : Config N (SequenceAverages.N0 s.fine))
        (A : Form1 N (SequenceAverages.N0 s.fine)) (δ β : ℝ),
        0 ≤ δ → δ ≤ c → δ ≤ ((S.L : ℝ) ^ j)⁻¹ → β ∈ Set.Ioo 0 1 →
      (∀ x : Site (SequenceAverages.N0 s.fine), s.fine.toDomSeq.sc x ≤ j + 1) →
      (∀ x : Site (SequenceAverages.N0 s.fine), s.fine.ef x ∈ s.fine.Ω 1 ∨
        (∃ w ∈ (Site.cast (nn_succ_succ (hS S) S.mT S.k 0) ⁻¹' s.dir),
          dist (s.fine.ef x) (levelPoint s.fine 1 w) ≤ 2 * sp S.L s.fine.k 1) →
        ∀ ν z, dinf z x ≤ 8 * S.L → dinf (z + unit _ ν) x ≤ 8 * S.L →
          (U ν z : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ ∧
          U ν z = expU (Complex.I • A ν z) ∧ ‖A ν z‖ ≤ δ) →
      ∀ v : Form0 N (SequenceAverages.N0 s.fine), ∀ y ∈ detB s.fine.toDomSeq,
        ∀ x ∈ Blk s.fine.toDomSeq (s.fine.toDomSeq.sc y) y, ∀ μ,
          ‖scalarDefect1 (h := hS S) (m := S.mT) (k := S.k + 1) (j := 0) U
            (Site.cast (nn_succ_succ (hS S) S.mT S.k 0) ⁻¹' s.dir) (D0 (aC s.fine) U v) μ x‖ ≤
            C * (S.L : ℝ) ^ (-β * ((s.fine.toDomSeq.sc y - 1 : ℕ) : ℝ)) *
              shellNorm s.fine U β v (s.fine.toDomSeq.sc y) (shellSites s.fine y) := by
  obtain ⟨c, C, hc, hC, hb⟩ := exists_norm_scalarDefect1_le_of_lt N h
  obtain ⟨d, K, hd, hK, hi⟩ := exists_norm_scalarDefect1_le_of_holder N h
  refine ⟨min c d, 1 + C + K, by positivity, by positivity, ?_⟩
  intro S hS' s hR hn j U A δ β hδ hcδ hδj hβ hj hchart v y hy x hx μ
  subst h
  let i := s.fine.toDomSeq.sc y
  let M := shellNorm s.fine U β v i (shellSites s.fine y)
  let Y := D0 (aC s.fine) U v
  let E := Site.cast (nn_succ_succ (hS S) S.mT S.k 0) ⁻¹' s.dir
  have hM : 0 ≤ M := shellNorm_nonneg ..
  have he := L_eq S
  have he' : s.fine.L = 2 * hS S + 1 := he
  have hY (ν z) (hz : dinf z x ≤ 2 * (2 * hS S + 1))
      (ht : dinf z x < 2 * (2 * hS S + 1) ∨ 2 ≤ i) : ‖Y ν z‖ ≤ M :=
    norm_D0_le_shellNorm s.fine U β v i (mem_shellSites_of_dinf s.fine hR hy hx
      (by rw [he']; exact hz) (by rw [he']; exact ht)) ν
  have hbox (ha : s.fine.ef x ∈ s.fine.Ω 1 ∨
      ∃ w ∈ E, dist (s.fine.ef x) (levelPoint s.fine 1 w) ≤ 2 * sp S.L s.fine.k 1) :
      HasChartOnReadingBoxes (h := hS S) (m := S.mT) (k := S.k + 1) (j := 0) U A μ x δ :=
    fun κ w hw ν z hz ↦ (hchart x ha ν z
      ((dinf_le_of_inBoxB hz.1 hw.1).trans (by omega))
      ((dinf_le_of_inBoxB hz.2 hw.1).trans (by omega))).2
  -- On the higher shells all reading bonds are interior.
  by_cases ht : 2 ≤ i
  · have hx' : 2 ≤ s.fine.toDomSeq.sc x := (sc_of_mem_blk s.fine hy hx).symm ▸ ht
    have ha := s.fine.Ω_anti (show 1 ≤ _ from le_trans one_le_two hx') (s.fine.ef_mem_sc x)
    have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    have hij : i - 1 ≤ j := Nat.sub_le_iff_le_add.mpr (hj y)
    have hsp : sp S.L s.fine.k i =
        eta S.L s.fine.k * (2 * hS S + 1 : ℕ) * (2 * hS S + 1 : ℕ) ^ (i - 1) := by
      rw [← he, sp, mul_assoc (eta _ _), ← pow_succ',
        Nat.sub_add_cancel (by omega), mul_comm]
    have hδi : δ ≤ (((2 * hS S + 1 : ℕ) : ℝ) ^ (i - 1))⁻¹ := by
      rw [← he]
      exact hδj.trans (inv_anti₀ (by have := S.Lpos; positivity) (pow_le_pow_right₀ hL hij))
    refine (hi (m := S.mT) (k := S.k + 1) (j := 0) (Nat.succ_pos _) hn U A Y E μ x
      (i - 1) hδ (le_min_iff.mp hcδ).2 hM (eta_pos S.Lpos) hsp hδi hβ.1.le hβ.2.le
      (hbox (.inl ha)) ?_ (fun ν z hz ↦ hY ν z hz (.inr ht)) ?_).trans ?_
    · intro κ w hw
      obtain ⟨h₁, h₂⟩ := s.dist_reader hw
      exact ⟨s.mem_dir_of_dist hR hx' h₁, s.mem_dir_of_dist hR hx' h₂⟩
    · intro z hz hne hlen
      obtain ⟨γ, hg⟩ := exists_shortest x z
      have hz' := mem_shellSites_of_dinf s.fine hR hy hx (z := z) (by rw [he']; exact hz) (.inr ht)
      refine ⟨γ, hg, ?_, norm_sub_le_shellNorm s.fine U β v i (x := x) (z := z)
        (X := shellSites s.fine y) ⟨y, hy, by rw [s.fine.dF_self]; positivity, hx⟩ hz' μ hne ?_ hg⟩
      · intro b hb
        have hdist : d1 x z ≤ 8 * S.L :=
          (s.fine.d1_le_four_dinf x z).trans ((Nat.mul_le_mul_left 4
            ((dinf_comm x z).trans_le hz)).trans (by omega))
        obtain ⟨h₁, h₂⟩ := between_of_shortest hg b hb
        have hq (w) (hw : d1 x w + d1 w z = d1 x z) : dinf w x ≤ 8 * S.L := by
          rw [dinf_comm]; exact (dinf_le_d1 _ _).trans (by omega)
        have hu := hq _ h₁
        have hv := hq _ h₂
        have hpu : dinf b.posCoord.2 x ≤ 8 * S.L ∧
            dinf (b.posCoord.2 + unit _ b.dir) x ≤ 8 * S.L := by
          rcases b with ⟨w, ν, _ | _⟩
          · refine ⟨hv, ?_⟩
            change dinf (w - unit _ ν + unit _ ν) x ≤ _
            exact (congrArg (fun t ↦ dinf t x) (sub_add_cancel w (unit _ ν))).trans_le hu
          · exact ⟨hu, hv⟩
        obtain ⟨hu, hA⟩ := hchart x (.inl ha) _ _ hpu.1 hpu.2
        exact ⟨hu, _, hA⟩
      · change _ ≤ S.L ^ i
        rwa [← he, Nat.sub_add_cancel (by omega)] at hlen
    · rw [← he, neg_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith : K ≤ 1 + C + K) (by positivity)) hM
  rw [Nat.sub_eq_zero_of_le (show s.fine.toDomSeq.sc y ≤ 1 by exact Nat.le_of_not_gt ht),
    Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one]
  by_cases ha : ∃ w ∈ E, dist (s.fine.ef x) (levelPoint s.fine 1 w) ≤ 2 * sp S.L s.fine.k 1
  · exact (hb (m := S.mT) (k := S.k + 1) (j := 0) (Nat.succ_pos _) hn U A Y E μ x
      hδ (le_min_iff.mp hcδ).1 hM (hbox (.inr ha)) fun ν z hz ↦ hY ν z hz.le (.inl hz)).trans
        (mul_le_mul_of_nonneg_right (by linarith) hM)
  -- Outside the chart the cut-off average vanishes, leaving just the gradient.
  have hno (κ w) (hw : BoxBond (up (hS S) S.mT (S.k + 1) 0 w) (hS S) κ μ x) :
      (κ, w) ∉ Form1.bondsIn (· ∈ E) := fun hw' ↦ ha ⟨w, hw'.1, (s.dist_reader hw).1⟩
  have hneg := scalarDefect1_apply_of_no_interior (h := hS S) (m := S.mT) (j := 0)
    (D := E) (Nat.succ_pos S.k) U Y hno
  refine (congrArg norm hneg).trans_le ?_
  rw [norm_neg]
  exact (hY μ x (by rw [dinf_self]; omega) (.inl (by rw [dinf_self]; omega))).trans
    (le_mul_of_one_le_left hM (by linarith))

/-- The margin around the first domain supplies the regularity and unitarity used
by the two parts of Supplement `prop:scalar-defect`. -/
private theorem exists_regular (N h : ℕ) [NeZero N] (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h → ∀ (s : S.IsLocalShift),
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT (S.k + 1) l) →
      ∀ j Q U (α : ℝ), 0 < α → α ≤ c →
      SmallWith (unitaryGauge (N := N)) s.fine j Q U 0 (2 * α) 0 →
      (∀ x, s.fine.toDomSeq.sc x ≤ j + 1) →
      (∀ t ∈ s.E, ∀ z, dist (s.fine.ef z) t ≤ 10 * sp S.L s.fine.k (j + 1) → z ∈ Q) →
      (∀ y ∈ detB s.fine.toDomSeq, ∀ x,
        (Wf s.fine U y x : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ) ∧
      ∀ μ (w : Site (nn (hS S) S.mT (S.k + 1) 1)), w.cast (nn_succ_succ (hS S) S.mT S.k 0)
        ∈ s.dir →
        GoodAt U (up (hS S) S.mT (S.k + 1) 0 w) (hS S) ∧
        GoodAt U (up (hS S) S.mT (S.k + 1) 0 (w + unit _ μ)) (hS S) ∧
        LoopsGood U (up (hS S) S.mT (S.k + 1) 0 w) μ (hS S) ∧
        ∀ p, (RelativeAverage.trans U (up (hS S) S.mT (S.k + 1) 0 w) (hS S) p :
          Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  obtain ⟨c, hc, hgood⟩ := qgood1_small (unitaryGauge (N := N)) unitaryGauge_isClosed h hh
  refine ⟨c / 2, by positivity, ?_⟩
  intro S he s hn j Q U α hα hcα hs hj hQ
  subst h
  obtain ⟨V, hu, hv⟩ := smallWith_gField hs
  have hnear {i : ℕ} (hi : i ≤ j + 1) : sp s.fine.L s.fine.k i ≤ sp s.fine.L s.fine.k (j + 1) :=
    s.fine.sp_mono hi
  have hg {i : ℕ} (hik : i ≤ s.fine.k) (hi : i ≤ j + 1)
      (W : Config N (SequenceAverages.N0 s.fine))
      (hw : ∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → W μ x = U μ x)
      (μ w) (ht : levelPoint s.fine i w ∈ s.E) :=
    hgood s.fine rfl hn i hik (by positivity) le_rfl (by linarith) hi hs W
      (by rw [AverageHolo.moveC_zero]; exact hw) μ w
      (fun z hz ↦ hQ _ ht z (hz.trans (by
        have := Lattices.sp_pos (k := s.fine.k) s.fine.Lpos i
        linarith [hnear hi])))
      (fun z hz ↦ hQ _ ht z ((dist_triangle _ _ _).trans
        ((add_le_add hz ((dist_comm _ _).trans_le
          (dist_levelPoint_succ s.fine hik w μ))).trans (by
          have := Lattices.sp_pos (k := s.fine.k) s.fine.Lpos i
          linarith [hnear hi]))))
  constructor
  · intro y hy x
    obtain ⟨hl, hk, hlat, hΩ, -⟩ := detB_facts s.fine hy
    rcases Nat.eq_zero_or_pos (s.fine.toDomSeq.sc y) with h0 | hp
    · rw [Wf, dite_eq_left hl]
      have hzero (i : ℕ) (hi : i = 0) (hl' : InLat s.fine.L i y) :
          Wlev s.fine U i y hl' x = 1 := by subst i; rfl
      rw [hzero _ h0, Units.val_one]
      exact one_mem _
    have ht := s.fine.Ω_anti hp hΩ
    have hball (z) (hz : dinf z y ≤ s.fine.L ^ s.fine.toDomSeq.sc y) : z ∈ Q := by
      apply hQ _ ht
      rw [WalkFamilies.dist_ef_le_dinf]
      have h := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hz)
        (eta_pos (k := s.fine.k) s.fine.Lpos).le
      rw [Nat.cast_pow] at h
      exact h.trans ((hnear (hj y)).trans (le_mul_of_one_le_left
        (Lattices.sp_pos S.Lpos _).le (by norm_num)))
    exact Wf_mem_unitary_of_eqOn s.fine U V hn hu hy
      (fun μ z hz hz' ↦ (hv μ z (hball _ hz) (hball _ hz')).symm)
      (hg hk (hj y) V hv 0 _ (by rw [levelPoint_crd s.fine hk hlat]; exact ht)) x
  · intro μ w hw
    have ht := (s.mem_cast_dir_iff w).1 hw
    have h := hg (i := 1) (Nat.succ_pos _) (by omega) U (fun _ _ _ _ ↦ rfl) μ w ht
    obtain ⟨h₁, h₂, h₃, -⟩ := h
    rw [RetainedUnit.cPlus_up (hS s.fine) s.fine.mT s.fine.k 0 (Nat.succ_pos _) w μ] at h₂
    refine ⟨h₁, h₂, h₃, fun p ↦ ?_⟩
    have hb (z) (hz : Bm (up (hS S) S.mT (S.k + 1) 0 w) (hS S) z) : z ∈ Q := by
      apply hQ _ ht
      have h := blockN_subset_blockN_of_mem_regB s.fine (l := 0) (Nat.succ_pos _)
        (y := w) (mem_regB_of_bm hz) (mem_blockN_zero _)
      exact h.trans (by
        have := Lattices.sp_pos (k := s.fine.k) s.fine.Lpos 1
        linarith [hnear (i := 1) (by omega)])
    have hloc := fun ν z hz hz' ↦ (hv ν z (hb z hz) (hb _ hz')).symm
    have hn' := four_mul_add_two_le_nn (hS S) S.mT (S.k + 1) 0 (Nat.succ_pos _)
    have hu' := trans_unitary (G := unitaryGauge) hu ((goodAt_local hn' hloc).mp h₁) p
    exact (trans_local hn' hloc p).symm ▸ hu'

/-- Supplement `prop:scalar-defect` on local sequences with the chart available within
ten spacings of the largest layer around the first domain. The identity holds for all
forms, so the support set is arbitrary. -/
private theorem exists_sources_of_margin (N h : ℕ) [NeZero N] (hh : 1 ≤ h) :
    ∃ α : ℝ, 0 < α ∧ ∀ aa β : ℝ, 0 < aa → β ∈ Set.Ioo 0 1 → ∃ C : ℝ, 0 < C ∧
      ∀ (S : SeqDom), hS S = h → ∀ (s : S.IsLocalShift),
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT (S.k + 1) l) →
      S.L ≤ S.R * S.L ^ S.mM →
      ∀ (G : GaugeGroup N) j Q U, SmallOn G s.fine j Q U α 0 →
      (∀ x, s.fine.toDomSeq.sc x ≤ j + 1) →
      (∀ t ∈ s.E, ∀ z, dist (s.fine.ef z) t ≤ 10 * sp S.L s.fine.k (j + 1) → z ∈ Q) →
      ∀ B, s.HasScalarDefectSources U B aa β C := by
  obtain ⟨c, hc, hr⟩ := exists_regular N h hh
  obtain ⟨d, K, hd, hK, hdif⟩ := exists_difference_bound N h
  let α := min c (min d 1)
  have hα : 0 < α := by unfold α; positivity
  refine ⟨α, hα, fun aa β ha hβ ↦ ⟨K + 8 + aa, by positivity, ?_⟩⟩
  intro S he s hn hR G j Q U hs hj hQ B v _
  obtain ⟨hsw, u, A, hu, hA⟩ := hs.exists_unitary_chart
  obtain ⟨hW, hg⟩ := hr S he s hn j Q U α hα (min_le_left ..) hsw hj hQ
  let E := Site.cast (nn_succ_succ (hS S) S.mT S.k 0) ⁻¹' s.dir
  let Y := D0 (aC s.fine) U v
  refine ⟨scalarDefect1 (j := 0) U E Y, scalarBoundarySource U s.dir (aC S) v +
    shellSource s.fine (fun _ ↦ True) (fun W ↦ LogM W.val) U (averagingCoeff aa S.L) v, ?_, ?_⟩
  · intro f _
    have hq := firstQ_D0L_on_bondsIn (h := hS S) (k := S.k) (m := S.mT)
      (aC s.fine) (U := U) s.dir fun μ w hw ↦
        ⟨(hg μ w hw.1).1, (hg μ w hw.1).2.1, (hg μ w hw.1).2.2.1⟩
    have hp := pairForm1_D0_indicator_firstQp_sub (h := hS S) (m := S.mT)
      (aC s.fine) U s.dir _ hq f v
    have hsp : aC s.fine * (2 * hS S + 1 : ℕ) = aC S := by
      rw [← L_eq, aC, aC, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
      congr 1
      have h := S.sp_shift 0
      simp only [sp, zero_add, pow_zero, pow_one, one_mul] at h
      exact (mul_comm _ _).trans h
    rw [hsp] at hp
    simp only [SequenceOperators.DeltaP, LinearMap.add_apply, LinearMap.comp_apply,
      map_add, ← D0L_transpose]
    rw [add_sub_add_comm, s.averagingDefect_eq]
    exact (congrArg (· + _) hp).trans (add_assoc _ _ _)
  intro y hy x hx μ
  have hb := s.boundary_le hR U β v (fun w hw ↦ (hg 0 w hw).2.2.2) hy hx
  have hav := norm_averagingSource_le s.fine U β v ha hy hx (fun z _ ↦ hW y hy z)
  have hm := shellNorm_nonneg s.fine U β v (s.fine.toDomSeq.sc y) (X := shellSites s.fine y)
  have hav' := hav.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (averagingRate_le s.fine.Lpos hβ.2.le _) ha.le) hm)
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hδ : α / S.L ^ j ≤ d :=
    (div_le_self hα.le (one_le_pow₀ hL)).trans ((min_le_right ..).trans (min_le_left ..))
  have hδj : α / S.L ^ j ≤ ((S.L : ℝ) ^ j)⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) ((min_le_right ..).trans (min_le_right ..))
  have h1 := hdif S he s hR (hn 0) j (U.gauge u) A _ β (by positivity) hδ hδj hβ hj
  have hnorm := h1 (by
    intro x hnear ν z hz hz'
    have hball (w) (hw : dinf w x ≤ 8 * S.L) : w ∈ Q := by
      have hdist : dist (s.fine.ef w) (s.fine.ef x) ≤ 8 * sp S.L s.fine.k 1 := by
        rw [WalkFamilies.dist_ef_le_dinf, sp, pow_one, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hw) (eta_pos S.Lpos).le
      have hsp : sp S.L s.fine.k 1 ≤ sp S.L s.fine.k (j + 1) := s.fine.sp_mono (by omega)
      rcases hnear with h | ⟨w', hw', hd'⟩
      · exact hQ _ h w (by linarith [dist_nonneg (x := s.fine.ef w) (y := s.fine.ef x)])
      · exact hQ _ ((s.mem_cast_dir_iff w').mp hw') w
          ((dist_triangle _ _ _).trans ((add_le_add hdist hd').trans (by linarith)))
    exact hA ν z (hball z hz) (hball _ hz')) (AdF0 u v) y hy x hx μ
  have hcov := scalarDefect1_gauge (h := hS S) (m := S.mT) (j := 0) (V := U) (D := E)
    (Nat.succ_pos S.k) u (fun _ _ ↦ hu _) (fun κ w hw ↦
      ⟨(hg κ w hw.1).1, (hg κ w hw.1).2.1, (hg κ w hw.1).2.2.1⟩) Y
  rw [shellNorm_gauge _ _ _ _ _ _ u hu] at hnorm
  have heq := (congrArg (scalarDefect1 (h := hS S) (j := 0) (m := S.mT) (U.gauge u) E)
    (D0_gauge (aC s.fine) U u v)).trans hcov
  have hnorm' := (congrArg (fun Z ↦ ‖Z μ x‖) heq).symm.trans_le hnorm
  simp only [AdF1, SupportCont.opNorm_Ad_unitary (hu x)] at hnorm'
  rw [Pi.add_apply]
  refine (add_le_add hnorm' (mul_le_mul_of_nonneg_left (norm_add_le _ _)
    (Lattices.sp_pos S.Lpos _).le)).trans ?_
  rw [mul_add, add_mul, add_mul, add_mul, add_mul, add_assoc]
  exact add_le_add le_rfl (add_le_add hb hav')

end Lattices.SeqDom.IsLocalShift

/-- Supplement `prop:scalar-defect`, with the smallness threshold chosen uniformly in the
walk regime before the fields, and the constant independent of both sequences and the cube.
The case `r = 0` is the original cube. For `r > 0` both local sequences and the region
of smallness are enlarged by `r`. -/
theorem exists_scalarDefect_sources [NeZero N] (G : GaugeGroup N) (L : ℕ) :
    ∃ α : ℝ, 0 < α ∧ ∀ aa β : ℝ, 0 < aa → β ∈ Set.Ioo 0 1 → ∃ C : ℝ, 0 < C ∧
      ∀ (S : SeqDom) (_hSL : S.L = L) (s : S.IsLocalShift)
        (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) (e m' r : ℕ)
        (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM) (q : (WalkBridge.toScales S hM hR).Idx)
        (hq : (WalkBridge.toDomains S hM hR).InD q) (hj : 0 < q.1.val)
        (U : Config N (SequenceAverages.N0 s.fine)), s.IsCubePair r hM hR G q U α →
        (s.walkCubeShift r hme heM hM hR hq hj).HasScalarDefectSources U
          (s.walkCubeDomB r hme heM hM hR hq) aa β C := by
  obtain ⟨α, hα, hsrc⟩ := Lattices.SeqDom.IsLocalShift.exists_sources_of_margin N
    (max 1 ((L - 1) / 2)) (le_max_left ..)
  refine ⟨α, hα, fun aa β ha hβ ↦ ?_⟩
  obtain ⟨C, hC, h⟩ := hsrc aa β ha hβ
  refine ⟨C, hC, ?_⟩
  intro S hSL s hM hR e m' r hme heM q hq hj U hs
  let t := s.walkCubeShift r hme heM hM hR hq hj
  let b := s.walkCubeSpecB r hme heM hM hR hq
  have hh : hS S = max 1 ((L - 1) / 2) := by
    rw [← hSL]; exact (max_eq_right (one_le_hS S S.three_le_L)).symm
  have hm : 2 ≤ S.mM := by omega
  have hsep : S.L ≤ S.L ^ (e - m') * S.L ^ m' := by
    rw [← pow_add]; exact Nat.le_self_pow (by omega) _
  refine h (cubeLoc hM hR hme heM (r := r) hq).toSeqDom hh t (hn_of_mM s.fine hm) hsep
    G (q.1.val + 1) _ U hs.1 ?_ ?_ _
  · rw [show t.fine = b.toSeqDom from s.walkCubeShift_fine ..]
    intro x
    by_contra! hx
    have hΩ := b.toSeqDom.ef_mem_sc x
    have ht := b.Ωl_subset_tgt (by omega : b.toSeqDom.toDomSeq.sc x ≠ 0) hΩ
    rw [b.tgt_gt hx] at ht
    exact ht
  · intro w hw z hz
    have ht := b.Ωl_subset_tgt one_ne_zero hw
    rw [b.tgt_lt (n := 1) (Nat.succ_lt_succ hj)] at ht
    let c := cubeC (S := S) hM hR (q := q)
    have hw' : dist w c ≤ (cubeLoc hM hR hme heM (r := r) hq).ρ 0 :=
      (Metric.mem_closedBall.mp ht).trans_eq
        (s.cubeSpec_ρ_succ r hme heM (isWalkCube_of_InD hM hR hq).hj c 0)
    have hm' : 10 * (S.L : ℝ) ≤ 4 * ((S.L ^ S.mM : ℕ) : ℝ) := by
      have hp := Nat.pow_le_pow_right S.Lpos hm
      have := S.three_le_L
      exact_mod_cast (by nlinarith : 10 * S.L ≤ 4 * S.L ^ S.mM)
    change dist (s.fine.ef z) w ≤ 10 * sp S.L (S.k + 1) (q.1.val + 1 + 1) at hz
    rw [S.sp_shift, show sp S.L S.k (q.1.val + 1) = S.L * sp S.L S.k q.1 by
      rw [sp, sp, pow_succ']; ring] at hz
    have hzw : dist (s.fine.ef z) w ≤ 4 * sM S q.1 := hz.trans (by
      rw [sM, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hm' (Lattices.sp_pos S.Lpos _).le)
    change dist (s.fine.ef z) c ≤ ((↑(r + 9) : ℝ) + 1) * sM s.fine (q.1.val + 1)
    rw [show sM s.fine (q.1.val + 1) = sM S q.1 by simp only [sM, S.sp_shift]]
    have hρ := rho_zero_add_le hM hR hme heM (r := r) hq
    push_cast at hρ ⊢
    linarith [dist_triangle (s.fine.ef z) w c, eta_pos (k := S.k) S.Lpos]

end Sources

/-- The global example of Supplement `def:equal-data` has an empty extra shell. -/
theorem Lattices.SeqDom.exists_isLocalShift_univ (S : SeqDom) :
    ∃ s : S.IsLocalShift, s.E = Set.univ := by
  refine ⟨⟨Set.univ, Set.subset_univ _, ?_, ?_⟩, rfl⟩
  · refine ⟨_, Set.Subset.rfl, (Set.univ_subset_iff.mp ?_).symm⟩
    intro z _
    obtain ⟨y, hy, hz⟩ := cells_cover (sM_pos (S := S) 0) z
    exact Set.mem_iUnion₂.mpr ⟨y, hy, hz⟩
  · simp

end CoreLean
