module

public import CoreLean.WilsonLoop.Core.ScalarDefect
public import CoreLean.WilsonLoop.Lattice.Form1SupNorm
import CoreLean.WilsonLoop.Core.CutSource

/-!
# Averaging in the defect of the one-form operator

## Main statements

* `Qseq_shift` identifies the averages on shared rows.
* `averagingPart_eq` represents the constraint difference by the excluded rows.
* `averagingSource_eq_zero` localises this source to the two bottom shells.
* `averagingPart_eq_walkCube` uses the radii of a walk cube at any allowed separation.

## References

Supplement `def:two-local-sequences`, `lem:two-run-averages`, `prop:form-defect`,
[WL] `eq:local-sequence`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean

open Lattices SequenceAverages SequenceIndex SequenceOperators MultiscaleAverages
  ConcretePairing PairConcrete SFBounds WilsonLoop WalkLocal

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Mat)

namespace Lattices.SeqDom.IsLocalShift

variable {S : SeqDom} (s : S.IsLocalShift) (U : Config N (SequenceAverages.N0 s.fine))

local notation "V" => firstAverage (fun _ ↦ True) logM U

/-- The first relative average on the uncut bonds (Supplement `def:two-local-sequences`). -/
def restrictQ (A : Form1 N (SequenceAverages.N0 s.fine)) : Form1 N (SequenceAverages.N0 S) :=
  Form1.restrictOn (· ∈ s.dir) (firstQ U A)

theorem restrictQ_apply (A : Form1 N (SequenceAverages.N0 s.fine))
    {μ : Fin 4} {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ s.dir) (hx' : x + unit _ μ ∈ s.dir) :
    s.restrictQ U A μ x = firstQ U A μ x :=
  Form1.restrictOn_apply_of_mem _ ⟨hx, hx'⟩

theorem restrictQ_supportedOn (A : Form1 N (SequenceAverages.N0 s.fine)) :
    s.restrictQ U A ∈ Form1.supportedOn (· ∈ s.dir) :=
  Form1.restrictOn_mem_supportedOn _

/-- The shared rows of the constraint form (Supplement `prop:form-defect`). -/
def sharedRow (j : ℕ) (p : Tor (ellT S.L S.mT)) (μ : Fin 4) : Prop :=
  j = 0 → p ∈ s.E ∧ p + step S j μ ∈ s.E

private theorem step_succ (j : ℕ) (μ : Fin 4) : step s.fine (j + 1) μ = step S j μ := by
  funext ν
  simp only [SequenceIndex.step, fine_L, fine_mT, S.sp_shift]

/-- The layer test agrees for every shared row (`prop:form-defect`). -/
theorem layer_succ (j : ℕ) (p : Tor (ellT S.L S.mT)) (μ : Fin 4)
    (h : s.sharedRow j p μ) :
    SequenceIndex.IsLayerBond s.fine (j + 1, p, μ) ↔
      SequenceIndex.IsLayerBond S (j, p, μ) := by
  have he := s.step_succ j μ
  cases j with
  | zero => simp [SequenceIndex.IsLayerBond, he, S.Ω_zero, (h rfl).1]
  | succ j => simp [SequenceIndex.IsLayerBond, he]

/-- A shared row in run B's numbering (Supplement `lem:two-run-averages`). -/
def shiftBond (c : LBond S)
    (hc : s.sharedRow c.1.1 c.1.2.1 c.1.2.2) : LBond s.fine :=
  ⟨(c.1.1 + 1, c.1.2), (s.layer_succ _ _ _ hc).mpr c.2⟩

private theorem mem_dir_iff (c : LBond S) (hj : c.1.1 = 0) :
    (c.1.2.2, crd S 0 c.1.2.1) ∈ Form1.bondsIn (· ∈ s.dir) ↔
      s.sharedRow c.1.1 c.1.2.1 c.1.2.2 := by
  have ht : c.1.2.1 ∈ S.TL 0 := hj ▸ c.2.2.1
  change S.ef _ ∈ s.E ∧ S.ef (_ + _) ∈ s.E ↔ _
  rw [ef_add_unit, bend_eq_step, BlockFormDirichlet.LayerBump.ef_crd0 S (T_zero_of_mem S ht)]
  simp [sharedRow, hj]

private theorem Qseq_shift_of_mem_dir [NeZero N]
    (hdir : ∀ i, 0 < i → i ≤ S.k → ∀ p ∈ S.Ω i,
      ∀ x, dist (S.ef x) p ≤ 3 / 2 * sp S.L S.k i → x ∈ s.dir)
    (A : Form1 N (SequenceAverages.N0 s.fine)) (c : LBond S)
    (hc : s.sharedRow c.1.1 c.1.2.1 c.1.2.2) :
    Qseq s.fine (fun _ ↦ True) logM U A (s.shiftBond c hc) =
      Qseq S (fun _ ↦ True) logM V (s.restrictQ U A) c := by
  have ht : c.1.2.1 ∈ s.fine.TL (c.1.1 + 1) := by rw [s.fine_TL_succ]; exact c.2.2.1
  have hk : c.1.1 + 1 ≤ s.fine.k := Nat.succ_le_succ c.2.1
  have he : (crd s.fine (c.1.1 + 1) c.1.2.1).cast (nn_succ_succ (hS S) S.mT S.k c.1.1) =
      crd S c.1.1 c.1.2.1 := by
    apply RetainedGauge.levelPoint_injective S c.1.1
    rw [RetainedGauge.levelPoint_crd S c.2.1 c.2.2.1]
    refine Eq.trans ?_ (RetainedGauge.levelPoint_crd s.fine hk ht)
    funext ν
    rw [RetainedGauge.levelPoint_apply S c.2.1, RetainedGauge.levelPoint_apply s.fine hk]
    simp only [fine_L, fine_k, fine_mT, S.sp_shift]
    exact congrArg (fun m : ℕ ↦ ((m * sp S.L S.k c.1.1 : ℝ) : AddCircle (ellT S.L S.mT)))
      (Site.val_cast_apply (nn_succ_succ (hS S) S.mT S.k c.1.1) _ ν)
  have hq := congrFun (congrFun (castₗ_Qcomp_succ (h := hS S) (m := S.mT) (k := S.k)
    (fun _ ↦ True) logM U A c.1.1) c.1.2.2) (crd S c.1.1 c.1.2.1)
  refine Eq.trans ?_ (hq.trans ?_)
  · rw [← he]
    symm
    exact Form1.cast_apply_cast _ _ _ _
  change Qseq S (fun _ ↦ True) logM V (firstQ U A) c = _
  rcases Nat.eq_zero_or_pos c.1.1 with hj | hj
  · rw [Qseq_scale_zero S (fun _ ↦ True) logM V (firstQ U A) c hj,
      Qseq_scale_zero _ _ _ _ _ _ hj]
    exact (Form1.restrictOn_apply_of_mem _ ((s.mem_dir_iff c hj).mpr hc)).symm
  have hl : S.IsLayerBond c.1.1 c.1.2.1 c.1.2.2 := by
    rw [SeqDom.IsLayerBond, bend_eq_step]
    exact c.2.2
  have hE (x) (hx : S.ef x ∈ S.blocks c.1.1 c.1.2.1 c.1.2.2) : x ∈ s.dir := by
    obtain ⟨p, hp, hd⟩ := S.near_end hl hx
    exact hdir _ hj c.2.1 p hp x hd
  refine Qseq_congr_Bc c fun μ x hx ↦ (s.restrictQ_apply U A (hE x hx.1) (hE _ ?_)).symm
  rw [ef_add_unit]
  exact hx.2

/-- Cutting the first average does not change a shared row (Supplement
`lem:two-run-averages`(i), `prop:form-defect`). -/
theorem Qseq_shift [NeZero N] (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (A : Form1 N (SequenceAverages.N0 s.fine)) (c : LBond S)
    (hc : s.sharedRow c.1.1 c.1.2.1 c.1.2.2) :
    Qseq s.fine (fun _ ↦ True) logM U A (s.shiftBond c hc) =
      Qseq S (fun _ ↦ True) logM V (s.restrictQ U A) c := by
  refine s.Qseq_shift_of_mem_dir U ?_ A c hc
  intro i hi hik p hp x hd
  have hp' : p ∈ s.fine.Ω (i + 1) := by rwa [s.fine_Ω_succ hi]
  refine s.fine.Ω_anti (show 1 ≤ i + 1 - 1 by omega)
    (s.fine.layer_bonds_i_two hRM (Nat.succ_le_succ hik) hp' ?_)
  simpa only [fine_L, fine_k, S.sp_shift] using hd

open Classical in
/-- Negative of the extra layer and the rows cut at shell zero, lifted by the transpose
in Core `eq:constraint-forms` (Supplement `prop:form-defect`). -/
def averagingSource (aa : ℝ) (A : Form1 N (SequenceAverages.N0 s.fine)) :
    Form1 N (SequenceAverages.N0 s.fine) :=
  QseqStar s.fine (fun _ ↦ True) logM U fun c ↦
    if c.1.1 ≠ 0 ∧ s.sharedRow (c.1.1 - 1) c.1.2.1 c.1.2.2 then 0
    else -(((aa : ℂ) * ((c.ac : ℂ) ^ 2)⁻¹) • Qseq s.fine (fun _ ↦ True) logM U A c)

/-- Supplement `prop:form-defect`: the averaging source vanishes on shells `n ≥ 1`. -/
theorem averagingSource_eq_zero [NeZero N] (hR : S.L ≤ S.R * S.L ^ S.mM)
    (aa : ℝ) (A : Form1 N (SequenceAverages.N0 s.fine)) (μ : Fin 4)
    {x : Site (SequenceAverages.N0 s.fine)} (hx : 2 ≤ s.fine.toDomSeq.sc x) :
    s.averagingSource U aa A μ x = 0 := by
  classical
  apply QseqStar_apply_eq_zero
  rintro ⟨⟨j, p, ν⟩, hc⟩ hn hb
  apply hn
  by_cases hj : j ≤ 1
  · have near z (hz : dist (s.fine.ef x) z ≤ 3 / 2 * sp s.fine.L s.fine.k j) : z ∈ s.E := by
      refine s.fine.layer_bonds_i (c := 1) (by rw [one_mul]; exact_mod_cast hR)
        (hx.trans (s.fine.toDomSeq.sc_le x)) (s.fine.Ω_anti hx (s.fine.ef_mem_sc x)) ?_
      rw [dist_comm, one_mul, SeqDom.sp_succ (j := 1)]
      have hl : (3 : ℝ) ≤ s.fine.L := by exact_mod_cast s.fine.three_le_L
      nlinarith [s.fine.sp_mono hj, SeqDom.sp_pos (k := s.fine.k) s.fine.Lpos 1]
    have h : p ∈ s.E ∧ s.fine.bend j p ν ∈ s.E := by
      have hdist := s.fine.dist_bend j p ν
      have hleft := dist_triangle (s.fine.ef x) p (s.fine.bend j p ν)
      have := dist_triangle (s.fine.ef x) (s.fine.bend j p ν) p
      rw [dist_comm (s.fine.bend j p ν) p] at this
      rcases hb.1 with h | h <;> have := s.fine.mem_Δ_dist h <;> constructor <;> apply near <;>
        linarith
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact (hc.2.2.2.1 h.1).elim
    · rw [bend_eq_step, s.step_succ 0] at h
      exact ite_eq_left ⟨one_ne_zero, fun _ ↦ h⟩
  exact ite_eq_left ⟨by change j ≠ 0; omega, fun h ↦ by change j - 1 = 0 at h; omega⟩

/-- The constraint contribution in Supplement `prop:form-defect`. -/
def averagingPart (aa : ℝ) (F A : Form1 N (SequenceAverages.N0 s.fine)) : ℂ :=
  pairForm1 (aC S) (s.restrictQ U F)
      (constraintOp S (fun _ ↦ True) logM V aa (s.restrictQ U A)) -
    pairForm1 (aC s.fine) F (constraintOp s.fine (fun _ ↦ True) logM U aa A)

private theorem averagingPart_eq_of_shift [NeZero N]
    (hQ : ∀ A (c : LBond S) (hc : s.sharedRow c.1.1 c.1.2.1 c.1.2.2),
      Qseq s.fine (fun _ ↦ True) logM U A (s.shiftBond c hc) =
        Qseq S (fun _ ↦ True) logM V (s.restrictQ U A) c)
    (aa : ℝ) (F A : Form1 N (SequenceAverages.N0 s.fine)) :
    s.averagingPart U aa F A = pairForm1 (aC s.fine) F (s.averagingSource U aa A) := by
  classical
  have hA (c : LBond S) (hc : ¬s.sharedRow c.1.1 c.1.2.1 c.1.2.2) :
      Qseq S (fun _ ↦ True) logM V (s.restrictQ U A) c = 0 := by
    have hj : c.1.1 = 0 := by by_contra h; exact hc fun he ↦ (h he).elim
    rw [Qseq_scale_zero _ _ _ _ _ _ hj]
    exact Form1.mem_supportedOn_iff_forall.mp (s.restrictQ_supportedOn U A) _ _
      (mt (s.mem_dir_iff c hj).mp hc)
  rw [averagingPart, sub_eq_iff_eq_add, ← map_add, constraintOp, constraintOp, averagingSource,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    ← map_add, pairForm1_symm, QseqStar_spec, pairForm1_symm, QseqStar_spec]
  simp only [pairLB, CriticalConcrete.pairF, wpair_apply, mulW, LinearMap.coe_mk,
    AddHom.coe_mk, Pi.add_apply]
  refine sum_bij_ne_zero (fun c _ hn ↦ s.shiftBond c (by
    by_contra hc
    simp [hA c hc, ntr] at hn)) (fun _ _ _ ↦ mem_univ _) ?_ ?_ ?_
  · intro c _ _ d _ _ he
    apply Subtype.ext
    simpa [shiftBond, Prod.ext_iff] using congrArg Subtype.val he
  · rintro ⟨⟨_ | j, p, μ⟩, hd⟩ _ hn
    · simp [ntr] at hn
    by_cases hc : s.sharedRow j p μ
    · let c : LBond S := ⟨(j, p, μ), (s.layer_succ j p μ hc).mp hd⟩
      refine ⟨c, mem_univ _, ?_, rfl⟩
      rw [← hQ A c hc, ← hQ F c hc]
      simpa [hc, shiftBond, c, LBond.ac, S.sp_shift] using hn
    simp [hc, ntr] at hn
  · intro c _ hn
    have hc : s.sharedRow c.1.1 c.1.2.1 c.1.2.2 := by by_contra h; simp [hA c h, ntr] at hn
    rw [hQ A c hc, hQ F c hc]
    simp [shiftBond, LBond.ac, S.sp_shift, hc]

/-- The averaging part of Supplement `prop:form-defect`, including both boundary layers. -/
theorem averagingPart_eq [NeZero N] (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (aa : ℝ) (F A : Form1 N (SequenceAverages.N0 s.fine)) :
    s.averagingPart U aa F A = pairForm1 (aC s.fine) F (s.averagingSource U aa A) := by
  exact s.averagingPart_eq_of_shift U (s.Qseq_shift U hRM) aa F A

private theorem cube_radius_gap {e i : ℕ} (he : 1 ≤ e) (hi : 0 < i) :
    3 / 2 * sp S.L S.k i ≤ 2 * ((S.L ^ e : ℕ) : ℝ) * ∑ a ∈ Ico 0 i, sp S.L S.k a := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have hpos := fun i ↦ SeqDom.sp_pos (k := S.k) S.Lpos i
  have hsum : sp S.L S.k i ≤ ∑ a ∈ Ico 0 (i + 1), sp S.L S.k a :=
    single_le_sum (f := fun a ↦ sp S.L S.k a) (fun a _ ↦ (hpos a).le) (by simp)
  have hpow : (S.L : ℝ) ≤ ((S.L ^ e : ℕ) : ℝ) := by exact_mod_cast Nat.le_self_pow (by omega) _
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have := mul_le_mul hpow hsum (hpos i).le (hL.le.trans hpow)
  rw [SeqDom.sp_succ]
  nlinarith [mul_pos hL (hpos i)]

private theorem cube_read_dist {e m' j : ℕ} (r : ℕ) (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    (hj : j ≤ S.k) (c p : Tor (ellT S.L S.mT)) {i : ℕ} (hi : 0 < i)
    (hp : p ∈ (cubeSpec S e m' r hme heM j hj c).Ωl i) :
    3 / 2 * sp S.L S.k i + dist p c ≤ (cubeSpec S e m' r hme heM j hj c).ρ 0 := by
  let d := cubeSpec S e m' r hme heM j hj c
  have ht := d.Ωl_subset_tgt hi.ne' hp
  have hd : d.j = j := rfl
  by_cases hij : i ≤ j
  · have hb : dist p c ≤ d.ρ i := by
      rcases lt_or_eq_of_le hij with h | rfl
      · rw [d.tgt_lt (by omega : i < d.j)] at ht
        exact Metric.mem_closedBall.mp ht
      rw [show i = d.j from hd.symm, d.tgt_eq] at ht
      exact Metric.mem_closedBall.mp ht.1
    have hgap := cube_radius_gap (S := S) (e := e) (by omega) hi
    change _ ≤ d.ρ 0
    have hρ : d.ρ 0 = 2 * ((S.L ^ e : ℕ) : ℝ) * (∑ a ∈ Ico 0 i, sp S.L S.k a) + d.ρ i := by
      simp only [d, cubeSpec, ← sum_Ico_consecutive (sp S.L S.k) (Nat.zero_le i) hij]
      ring
    rw [hρ]
    exact add_le_add hgap hb
  have hi' : i = j + 1 := by
    by_contra hn
    rw [d.tgt_gt (by omega)] at ht
    exact ht.elim
  subst i
  rw [show j + 1 = d.j + 1 from congrArg Nat.succ hd.symm, d.tgt_succ] at ht
  have hb : dist p c ≤ (4 + r : ℝ) * sM S j := Metric.mem_closedBall.mp ht.1
  have hL : 3 ≤ (S.L : ℝ) := by exact_mod_cast S.three_le_L
  have hm : (S.L : ℝ) ^ 2 ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right S.Lpos (show 2 ≤ S.mM by omega)
  have hg : 3 / 2 * sp S.L S.k (j + 1) ≤ sM S j := by
    rw [SeqDom.sp_succ, ← mul_assoc, sM]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (SeqDom.sp_pos S.Lpos _).le
  have hn : 0 ≤ ∑ a ∈ Ico 0 j, sp S.L S.k a :=
    sum_nonneg fun a _ ↦ (SeqDom.sp_pos S.Lpos a).le
  exact le_add_of_le_of_nonneg (show _ ≤ (5 + r : ℝ) * sM S j by linarith)
    (mul_nonneg (by positivity) hn)

/-- On a walk cube even the smallest separation in Supplement `def:two-local-sequences`
suffices for the identity in `prop:form-defect`, by the exact radii in [WL] `eq:local-sequence`. -/
theorem averagingPart_eq_walkCube [NeZero N] {e m' : ℕ} (r : ℕ) (hme : m' + 1 ≤ e)
    (heM : e + 1 ≤ S.mM) (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {q : (WalkBridge.toScales S hM hR).Idx} (hq : (WalkBridge.toDomains S hM hR).InD q)
    (hj : 0 < q.1.val) (aa : ℝ) (F A : Form1 N (SequenceAverages.N0 s.fine)) :
    (s.walkCubeShift r hme heM hM hR hq hj).averagingPart U aa F A =
      pairForm1 (aC s.fine) F ((s.walkCubeShift r hme heM hM hR hq hj).averagingSource U aa A) := by
  apply averagingPart_eq_of_shift
  apply Qseq_shift_of_mem_dir
  intro i hi _ p hp x hx
  rw [s.cubeShift_dir]
  exact (dist_triangle _ p _).trans ((add_le_add hx le_rfl).trans
    (cube_read_dist (S := S) r hme heM (isWalkCube_of_InD hM hR hq).hj
      (cubeC hM hR (q := q)) p hi hp))

end Lattices.SeqDom.IsLocalShift

end CoreLean
