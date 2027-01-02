module

public import CoreLean.WilsonLoop.Core.DivergenceDefect
import CoreLean.StepPartsReal
import CoreLean.UnitLatticeIIIProof
import CoreLean.WilsonLoop.Core.ChangeOfBaseForms
import CoreLean.WilsonLoop.Core.L1Dist
import CoreLean.WilsonLoop.Core.TensorPatchGauge
import CoreLean.WilsonLoop.GaugeGroup.AdUnitary

/-!
# The divergence of a form in the local shell norm

The divergence `D*_U A` at a site is minus the sum of the four diagonal covariant gradients at the
backward neighbours, transported to the site. Hence it has the size and the oscillation of the
gradient.

## Main statements

* `Ds1_eq_neg_sum_Ad_gradU`: this identity.
* `norm_Ds1_le_of_gradU`, `norm_Ad_hol_Ds1_sub_le`: the resulting bound, and the comparison of two
  sites along a shortest path.
* `Lattices.SeqDom.IsLocalShift.HasDivergenceBounds`: the sources of the two gauge-fixing
  residuals and the oscillation of the finer one over a block and its neighbours, by the local
  shell norm.
* `Lattices.SeqDom.IsLocalShift.exists_hasDivergenceBounds_of_margin`: these bounds for a field
  which is small near the cut.

## References

Supplement `prop:form-defect` (gauge-fixing part), `lem:divergence-relations`,
[WL] `eq:shell-norm`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator
open Finset

namespace CoreLean

open Lattices SequenceAverages SequenceOperators MultiscaleAverages WalkLocal WilsonLoop
  LatticePaths Blocks BlockHolonomies RelativeAverage BlockPaths PairConcrete Transports
  SFBounds SmallFieldBlocks AverageHolo ConcretePairing RetainedUnit

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Mat)

/-! ### The identity and its consequences on one lattice -/

section

variable [NeZero n] {W : Config N n} {A : Form1 N n} {a : ℂ} {x z : Site n} {K M ω : ℝ}

/-- The divergence in Supplement `prop:form-defect` is minus the sum of the transported diagonal
gradients at the backward neighbours. -/
theorem Ds1_eq_neg_sum_Ad_gradU (a : ℂ) (W : Config N n) (A : Form1 N n) (x : Site n) :
    Ds1 a W A x =
      -∑ μ, Ad (W μ (x - unit n μ))⁻¹ (gradU a W A (μ, μ) (x - unit n μ)) := by
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun μ _ ↦ WalkFamilies.Dbw_eq_neg_Ad_Dfw a W μ (A μ) x

/-- The divergence is at most four times the gradient if the incoming links are unitary
(Supplement `prop:form-defect`). -/
theorem norm_Ds1_le_of_gradU (hW : ∀ μ, IsU (W μ (x - unit n μ)))
    (hA : ∀ μ, ‖gradU a W A (μ, μ) (x - unit n μ)‖ ≤ M) : ‖Ds1 a W A x‖ ≤ 4 * M := by
  rw [Ds1_eq_neg_sum_Ad_gradU, norm_neg]
  refine (norm_sum_le_of_le _ (n := fun _ ↦ M) fun μ _ ↦ ?_).trans_eq (by simp)
  rw [SupportCont.opNorm_Ad_unitary (hW μ).inv]
  exact hA μ

/-- The translate of a shortest path is a shortest path. -/
theorem _root_.CoreLean.Transports.IsShortest.map_shift {γ : List (Bond n)}
    (hγ : IsShortest x z γ) (e : Site n) :
    IsShortest (x + e) (z + e) (γ.map (Bond.shift · e)) := by
  have path : ∀ (η : List (Bond n)) (y : Site n), LatticePaths.Chain y η → IsPath y η := by
    intro η
    induction η with
    | nil => exact fun _ _ ↦ trivial
    | cons b η ih => exact fun y h ↦ ⟨h.1, ih b.plus h.2⟩
  refine ⟨path _ _ (chain_shift e γ x (isPath_chain hγ.1)), ?_, ?_⟩
  · rw [pend_eq_endpt, endpt_shift, ← pend_eq_endpt, hγ.2.1]
  · rw [List.length_map, hγ.2.2, WalkLocal.d1_add_add]

/-- The comparison of the divergence at the ends of a shortest path. Each of the four gradients is
compared along the translated path, and the ladder between the two paths costs one plaquette for
each bond (Supplement `prop:form-defect`). -/
theorem norm_Ad_hol_Ds1_sub_le (hW : W.IsGaugeField) {R : Set (Site n)} (hP : PlaqBoundHS W R ω)
    {γ : List (Bond n)} (hγ : IsShortest x z γ) (hR : ∀ μ, LadderIn R (-unit n μ) γ)
    (hA : ∀ μ, ‖gradU a W A (μ, μ) (z - unit n μ)‖ ≤ M)
    (hosc : ∀ μ, ∀ η, IsShortest (x - unit n μ) (z - unit n μ) η →
      ‖Ad (W.hol η) (gradU a W A (μ, μ) (z - unit n μ)) -
        gradU a W A (μ, μ) (x - unit n μ)‖ ≤ K) :
    ‖Ad (W.hol γ) (Ds1 a W A z) - Ds1 a W A x‖ ≤
      4 * (K + 2 * (√N * (γ.length * ω)) * M) := by
  rw [Ds1_eq_neg_sum_Ad_gradU, Ds1_eq_neg_sum_Ad_gradU, Ad_neg, Ad_sum, neg_sub_neg,
    ← sum_sub_distrib]
  refine (norm_sum_le_of_le _ (n := fun _ ↦ K + 2 * (√N * (γ.length * ω)) * M)
    fun μ _ ↦ ?_).trans_eq (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl)
  rw [norm_sub_rev]
  let η := γ.map (Bond.shift · (-unit n μ))
  have hη : IsShortest (x - unit n μ) (z - unit n μ) η := by
    simpa only [sub_eq_add_neg] using hγ.map_shift (-unit n μ)
  set g := gradU a W A (μ, μ)
  -- The two paths around the ladder.
  let P := W.hol γ * (W μ (z - unit n μ))⁻¹
  let Q := (W μ (x - unit n μ))⁻¹ * W.hol η
  have hPQ : ‖(P : Mat) - Q‖ ≤ √N * (γ.length * ω) := by
    have h := hs_hol_mul_inv_sub_one_le_of_redTo hW
      (ladder_moves hP μ false γ x (isPath_chain hγ.1) (by simpa [dvec] using hR μ))
    rw [← pend_eq_endpt, hγ.2.1] at h
    have hQP : ‖((Q * P⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ ≤
        √N * (γ.length * ω) := by
      refine (opNorm_le_sqrt_mul_hs _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      simpa [LatticePaths.hol_append, LatticePaths.hol_cons, LatticePaths.hol_nil, Config.val, dvec,
        P, Q, η] using h
    have hPu : IsU P := (hol_isU hW γ).mul (show IsU _ from hW μ _).inv
    rw [norm_sub_rev, ← CStarRing.norm_mul_mem_unitary _ hPu.inv, sub_mul, ← Units.val_mul,
      ← Units.val_mul, mul_inv_cancel, Units.val_one]
    exact hQP
  have hQ : IsU Q := (show IsU _ from hW μ _).inv.mul (hol_isU hW η)
  have hP' : IsU P := (hol_isU hW γ).mul (show IsU _ from hW μ _).inv
  have hsplit : Ad (W.hol γ) (Ad (W μ (z - unit n μ))⁻¹ (g (z - unit n μ))) -
      Ad (W μ (x - unit n μ))⁻¹ (g (x - unit n μ)) =
      Ad (W μ (x - unit n μ))⁻¹ (Ad (W.hol η) (g (z - unit n μ)) - g (x - unit n μ)) +
        (Ad P (g (z - unit n μ)) - Ad Q (g (z - unit n μ))) := by
    rw [Ad_sub, ← Ad_mul, ← Ad_mul]
    abel
  rw [hsplit]
  refine norm_add_le_of_le ?_ ((norm_Ad_sub_Ad_le hP' hQ _).trans ?_)
  · rw [SupportCont.opNorm_Ad_unitary (show IsU _ from hW μ _).inv]
    exact hosc μ η hη
  · exact mul_le_mul (mul_le_mul_of_nonneg_left hPQ zero_le_two) (hA μ) (norm_nonneg _)
      (mul_nonneg zero_le_two ((norm_nonneg _).trans hPQ))

end

namespace MultiscaleAverages.IsCollarExtension

variable {h m k j : ℕ} {U V : Config N (nn h m k j)} {W : Config N (nn h m k (j + 1))}
  {D : Set (Site (nn h m k (j + 1)))} {Y : Finset (Site (nn h m k j))} {ω M K : ℝ}
  {A : Form1 N (nn h m k j)} {y : Site (nn h m k (j + 1))} {a : ℂ}
  (H : IsCollarExtension U V W D Y ω)
include H

/-- The block average of the divergence at a site of the cut-off domain is at most four times the
gradient (Supplement `prop:form-defect`). -/
theorem norm_QpStep_Ds1_le (hh : 1 ≤ h) (hn : 4 * h + 2 ≤ nn h m k j) (hy : y ∈ D)
    (hω : 4096 * Real.sqrt N * (2 * h + 1) ^ 2 * ω ≤ 1)
    (hA : ∀ q z, dinf z (up h m k j y) ≤ 4 * h + 1 → ‖gradU a U A q z‖ ≤ M) :
    ‖QpStep h m k j U (Ds1 a U A) y‖ ≤ 4 * M := by
  rw [H.QpStep_Ds1_eq hn hy, QpStep_apply]
  have hB {z} (hz : z ∈ RegB (up h m k j y) h) : dinf z (up h m k j y) ≤ 3 * h + 1 :=
    dinf_le_of_mem_plaqBox_up (regB_subset_boxR _ 0 hz)
  refine norm_blockAvg_le (G := unitaryGauge) (trans_unitary (G := unitaryGauge) H.isGaugeField
    (goodAt_of_plaqBoundHS H.isGaugeField (H.plaqBound.mono (fun z hz ↦ H.collar y hy z
      ((hB hz).trans (by omega))) le_rfl) hω)) fun p ↦ ?_
  have hz := hB ⟨_, offP_inM h p, rfl⟩
  refine norm_Ds1_le_of_gradU (fun μ ↦ H.isGaugeField μ _) fun μ ↦ ?_
  have hz' := dinf_sub_unit (ofs (up h m k j y) (offP h p)) μ
  rw [← H.gradU_eq hy hz (hz'.trans (by omega))]
  exact hA _ _ ((dinf_triangle _ _ _).trans ((add_le_add hz' hz).trans (by omega)))

/-- The oscillation of the divergence between the block of a site of the cut-off domain and the
ball of radius `ρ ≤ 3h + 1` about its centre (Supplement `prop:form-defect`), from that of the
gradient along shortest paths. These paths have unitary transports. The largest ball contains the
blocks of the neighbouring sites. -/
theorem norm_Ad_hol_Ds1_sub_le (hy : y ∈ D) (hω : 0 ≤ ω) {ρ : ℕ} (hρ : ρ ≤ 3 * h + 1)
    {x z : Site (nn h m k j)} (hx : dinf x (up h m k j y) ≤ h) (hz : dinf z (up h m k j y) ≤ ρ)
    {γ : List (Bond (nn h m k j))} (hγ : IsShortest x z γ)
    (hA : ∀ μ, ‖gradU a U A (μ, μ) (z - unit _ μ)‖ ≤ M)
    (hosc : ∀ μ, ∀ η, IsShortest (x - unit _ μ) (z - unit _ μ) η → IsU (U.hol η) →
      ‖Ad (U.hol η) (gradU a U A (μ, μ) (z - unit _ μ)) -
        gradU a U A (μ, μ) (x - unit _ μ)‖ ≤ K) :
    ‖Ad (U.hol γ) (Ds1 a U A z) - Ds1 a U A x‖ ≤
      4 * (K + 8 * √N * (h + ρ) * ω * M) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hA 0)
  have hlen : d1 x z ≤ 4 * (h + ρ) := by
    have h₁ := dinf_triangle x (up h m k j y) z
    have h₂ := dinf_comm z (up h m k j y)
    exact (d1_le_four_dinf x z).trans (by omega)
  have near {v} (hv : d1 x v ≤ 4 * (h + ρ)) : dinf v (up h m k j y) ≤ 17 * h + 4 := by
    have h₁ := dinf_triangle v x (up h m k j y)
    have h₂ := dinf_comm v x
    have h₃ := dinf_le_d1 x v
    omega
  have shift {v} (μ : Fin 4) (hv : dinf v (up h m k j y) ≤ 17 * h + 4) :
      dinf (v - unit _ μ) (up h m k j y) ≤ 17 * h + 5 :=
    (dinf_triangle _ v _).trans (by have := dinf_sub_unit v μ; omega)
  have mem {v} (hv : dinf v (up h m k j y) ≤ 17 * h + 5) : v ∈ Y :=
    H.collar y hy v (hv.trans (by omega))
  have hends {b} (hb : b ∈ γ) : dinf b.site (up h m k j y) ≤ 17 * h + 4 ∧
      dinf b.plus (up h m k j y) ≤ 17 * h + 4 := by
    obtain ⟨h₁, h₂⟩ := path_ends hγ.1 b hb
    rw [hγ.2.2] at h₁ h₂
    exact ⟨near (h₁.trans hlen), near (h₂.trans hlen)⟩
  have hx' : dinf x (up h m k j y) ≤ 17 * h + 4 := hx.trans (by omega)
  have hz' : dinf z (up h m k j y) ≤ 17 * h + 4 := hz.trans (by omega)
  have hDs {v} (hv : dinf v (up h m k j y) ≤ 3 * h + 1) : Ds1 a U A v = Ds1 a V A v := by
    refine sum_congr rfl fun μ _ ↦ ?_
    have hb : U μ (v - unit _ μ) = V μ (v - unit _ μ) := by
      refine H.eqOn (μ, _) (mem_bondsIn.2 ⟨mem (shift μ (by omega)), ?_⟩)
      rw [sub_add_cancel]
      exact mem (by omega)
    simp only [Dbw, Config.val, Bool.false_eq_true, ite_false, hb]
  have hg {v} (μ : Fin 4) (hv : dinf v (up h m k j y) ≤ 17 * h + 4) :
      gradU a U A (μ, μ) (v - unit _ μ) = gradU a V A (μ, μ) (v - unit _ μ) :=
    H.gradU_eq hy (x := up h m k j y) (by simp) ((shift μ hv).trans (by omega)) a A (μ, μ)
  rw [Config.hol_congr H.eqOn fun b hb ↦ ⟨mem ((hends hb).1.trans (by omega)),
    mem ((hends hb).2.trans (by omega))⟩, hDs (hx.trans (by omega)),
    hDs (hz.trans hρ)]
  refine (CoreLean.norm_Ad_hol_Ds1_sub_le H.isGaugeField (R := ↑Y) (K := K) H.plaqBound hγ
    (fun μ b hb ↦ ?_) (fun μ ↦ hg μ hz' ▸ hA μ) fun μ η hη ↦ ?_).trans ?_
  · obtain ⟨h₁, h₂⟩ := hends hb
    rw [← sub_eq_add_neg, ← sub_eq_add_neg]
    exact ⟨mem (by omega), mem (by omega), mem (shift μ h₁), mem (shift μ h₂)⟩
  · have hlen' : d1 (x - unit _ μ) (z - unit _ μ) ≤ 4 * (h + ρ) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, WalkLocal.d1_add_add]
      exact hlen
    have hη' {v} (hv : d1 (x - unit _ μ) v ≤ η.length) : v ∈ Y := by
      rw [hη.2.2] at hv
      have h₁ := (dinf_le_d1 _ _).trans (hv.trans hlen')
      have h₂ := dinf_triangle v (x - unit _ μ) (up h m k j y)
      have h₃ := dinf_comm v (x - unit _ μ)
      have h₄ := dinf_triangle (x - unit _ μ) x (up h m k j y)
      have h₅ := dinf_sub_unit x μ
      exact mem (by omega)
    have hol : U.hol η = V.hol η := Config.hol_congr H.eqOn fun b hb ↦
      ⟨hη' (path_ends hη.1 b hb).1, hη' (path_ends hη.1 b hb).2⟩
    have key := hosc μ η hη (hol ▸ hol_isU H.isGaugeField η)
    rwa [hol, hg μ hz', hg μ hx'] at key
  · have : (γ.length : ℝ) ≤ 4 * (h + ρ) := by
      rw [hγ.2.2]
      exact_mod_cast hlen
    have : 2 * (√N * (γ.length * ω)) * M ≤ 2 * (√N * (4 * (h + ρ) * ω)) * M := by gcongr
    linarith

end MultiscaleAverages.IsCollarExtension

/-- The Hölder bound of a shell majorant at the distance `2L`, on every shell. On the shells of
index at most one the weight is one and the size of the gradient suffices (Supplement
`prop:form-defect`). -/
theorem IsShellMajorant.norm_sub_le_of_isU {T : SeqDom}
    {U : Config N (SequenceAverages.N0 T)} {β M : ℝ} {A : Form1 N (SequenceAverages.N0 T)}
    {x y z : Site (SequenceAverages.N0 T)} (hA : IsShellMajorant T U β A y M) (hM : 0 ≤ M)
    (hL : 8 ≤ T.L) (hβ : β ∈ Set.Ioo 0 1) (hx : x ∈ shellSites T y) (hz : z ∈ shellSites T y)
    (hzx : dinf z x ≤ 2 * T.L) {γ : List (Bond (SequenceAverages.N0 T))} (hγ : IsShortest x z γ)
    (hU : IsU (U.hol γ)) (q : Fin 4 × Fin 4) :
    ‖Ad (U.hol γ) (gradU (aC T) U A q z) - gradU (aC T) U A q x‖ ≤
      8 * shellWeight T.L β ((T.toDomSeq.sc y : ℤ) - 1) * M := by
  rcases eq_or_ne x z with rfl | hne
  · have hγ₀ : γ = [] := List.length_eq_zero_iff.mp (hγ.2.2.trans (d1_self _))
    rw [hγ₀, LatticePaths.hol_nil, Ad_one, sub_self, norm_zero]
    have := shellWeight_nonneg (L := T.L) (β := β) (n := (T.toDomSeq.sc y : ℤ) - 1)
      (Nat.cast_nonneg _)
    positivity
  rcases Nat.lt_or_ge 1 (T.toDomSeq.sc y) with hn | hn
  · exact hA.norm_sub_le hM hL hβ hn hx hz hne hzx hγ q
  · rw [shellWeight_of_nonpos (by omega)]
    refine (_root_.norm_sub_le _ _).trans ?_
    rw [SupportCont.opNorm_Ad_unitary hU]
    linarith [hA.gradient q x hx, hA.gradient q z hz]

namespace Lattices.SeqDom.IsLocalShift

variable {S : SeqDom} (s : S.IsLocalShift)

local notation "e₀" => nn_succ_succ (hS S) S.mT S.k 0

/-- In Supplement `prop:form-defect`, the source `f_B` of the finer run is at most four times the
local shell norm of the form at a site where the incoming links are unitary. -/
theorem norm_Ds1_fine_le (hR : S.L ≤ S.R * S.L ^ S.mM) {U : Config N (SequenceAverages.N0 s.fine)}
    {β : ℝ} (A : Form1 N (SequenceAverages.N0 s.fine)) {w : detB s.fine.toDomSeq}
    {x : Site (SequenceAverages.N0 s.fine)} (hx : x ∈ s.fineSites w)
    (hU : ∀ μ, IsU (U μ (x - unit _ μ))) :
    ‖Ds1 (aC s.fine) U A x‖ ≤ 4 * localFormNorm s.fine U β A w := by
  refine norm_Ds1_le_of_gradU hU fun μ ↦
    (isShellMajorant_localFormNorm s.fine U β A w).gradient _ _ ?_
  have hd := dinf_sub_unit x μ
  have hL : 3 ≤ S.L := S.three_le_L
  exact mem_shellSites_of_dinf s.fine hR w.2 hx (hd.trans (by change 1 ≤ 2 * S.L; omega))
    (.inl (hd.trans_lt (by change 1 < 2 * S.L; omega)))

/-- The sources of the gauge-fixing residuals in Supplement `prop:form-defect`, in terms of the
local shell norm of the form: the size of `f_A` on the shared blocks, and the oscillation of `f_B`
from the block of each site of run A to the blocks of this site and its neighbours. -/
structure HasDivergenceBounds (U : Config N (SequenceAverages.N0 s.fine)) (β C : ℝ) : Prop where
  /-- The divergence of the cut average on a shared block. -/
  coarse : ∀ (A : Form1 N (SequenceAverages.N0 s.fine)) (w : detB s.fine.toDomSeq),
    ∀ x ∈ s.sharedSites w,
      ‖Ds1 (aC S) (firstAverage (fun _ ↦ True) logM U) (s.restrictQ U A) x‖ ≤
        C * localFormNorm s.fine U β A w
  /-- The difference of the divergence along a shortest path from a site of a block to a site
  within `3h + 1` of its centre. This ball contains the block and those of the neighbours. -/
  oscillation : ∀ (A : Form1 N (SequenceAverages.N0 s.fine)) (w : detB s.fine.toDomSeq),
    ∀ y : Site (nn (hS S) S.mT (S.k + 1) 1), y.cast e₀ ∈ s.sharedSites w →
    ∀ x z, dinf x (up (hS S) S.mT (S.k + 1) 0 y) ≤ hS S →
      dinf z (up (hS S) S.mT (S.k + 1) 0 y) ≤ 3 * hS S + 1 → ∀ γ, IsShortest x z γ →
      ‖Ad (U.hol γ) (Ds1 (aC s.fine) U A z) - Ds1 (aC s.fine) U A x‖ ≤
        C * shellWeight S.L β (s.formShell w) * localFormNorm s.fine U β A w

variable {s} in
/-- The bounds of Supplement `prop:form-defect` for the two sources persist under larger
constants. -/
theorem HasDivergenceBounds.mono {U : Config N (SequenceAverages.N0 s.fine)} {β C C' : ℝ}
    (h : s.HasDivergenceBounds U β C) (hC : C ≤ C') : s.HasDivergenceBounds U β C' where
  coarse A w x hx := (h.coarse A w x hx).trans
    (mul_le_mul_of_nonneg_right hC (localFormNorm_nonneg _ _ _ _ _))
  oscillation A w y hy x z hx hz γ hγ := (h.oscillation A w y hy x z hx hz γ hγ).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (shellWeight_nonneg (Nat.cast_nonneg _)))
      (localFormNorm_nonneg _ _ _ _ _))

/-- The local estimates of Supplement `prop:form-defect` for the two sources, for a field small
near the cut, provided the shell indices of run B are at most one above the smallness scale. -/
theorem exists_hasDivergenceBounds_of_margin (N h : ℕ) [NeZero N] (hh : 4 ≤ h) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∀ (S : SeqDom), hS S = h →
      ∀ (s : S.IsLocalShift), S.L ≤ S.R * S.L ^ S.mM →
      ∀ (G : GaugeGroup N) (j : ℕ) (U : Config N (SequenceAverages.N0 s.fine)),
        s.IsSmallNearCut G U j α → (∀ x, s.fine.toDomSeq.sc x ≤ j + 1) →
        s.HasDivergenceBounds U β C := by
  obtain ⟨a, C₀, ha, hC₀, hdef⟩ := exists_hasDivergenceDefect_of_margin N h hh
  obtain ⟨c, hc, hsmall⟩ := exists_axialGauge_threshold N h one_pos
  let C₁ : ℝ := 4 * (8 + 8 * √N * (h + (3 * h + 1 : ℕ)) * (6 * (2 * h + 1 : ℕ)))
  have hC₁ : 0 < C₁ := by positivity
  refine ⟨min a (min 1 (c / 6)), C₀ + 4 + C₁, by positivity, by positivity, ?_⟩
  intro β hβ S hS' s hR G j U hU hsc
  have hdefect := hdef β hβ S hS' s hR G j U (hU.mono (min_le_left ..)) hsc
  subst hS'
  replace hU := hU.mono (min_le_right a _)
  set α := min 1 (c / 6)
  have hα : 0 < α := by positivity
  have hα₁ : α ≤ 1 := min_le_left ..
  have hL := L_eq S
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  obtain ⟨Q, hs, hQ⟩ := hU.small
  obtain ⟨V, Y, -, H⟩ := s.exists_isCollarExtension hU.one_le (hα₁.trans one_le_two) hs hQ
  set ω := 6 * α / ((S.L : ℝ) ^ j) ^ 2
  have hω₀ : 0 ≤ ω := by positivity
  have hω : ω ≤ 6 / ((S.L : ℝ) ^ j) ^ 2 := by
    unfold ω
    gcongr
    linarith
  have hωc : ω ≤ c := by
    refine (div_le_self (by positivity) (one_le_pow₀ (one_le_pow₀ hL₁))).trans ?_
    have : α ≤ c / 6 := min_le_right ..
    linarith
  let e := nn_succ_succ (hS S) S.mT S.k 0
  -- The sites read near a site of run A lie in the shell of its block.
  have read {w : detB s.fine.toDomSeq} {y : Site (nn (hS S) S.mT (S.k + 1) 1)}
      (hy : y.cast e ∈ s.sharedSites w) {v}
      (hv : dinf v (up (hS S) S.mT (S.k + 1) 0 y) ≤ 4 * hS S + 1) : v ∈ shellSites s.fine w :=
    mem_shellSites_of_dinf s.fine hR w.2 (s.mem_dir_and_up_mem_fineSites hy).2
      (hv.trans (by change _ ≤ 2 * S.L; omega)) (.inl (hv.trans_lt (by change _ < 2 * S.L; omega)))
  refine ⟨fun A w x hx ↦ ?_, fun A w y hy x z hx hz γ hγ ↦ ?_⟩
  · have hM := localFormNorm_nonneg s.fine U β A w
    have hA := isShellMajorant_localFormNorm s.fine U β A w
    have hdx := hdefect A w x hx
    obtain ⟨y, rfl⟩ := (Site.castEquiv e).surjective x
    rw [Site.castEquiv_apply] at hx hdx ⊢
    have hq : ‖firstQp U (Ds1 (aC s.fine) U A) (y.cast e)‖ ≤
        4 * localFormNorm s.fine U β A w := by
      refine (congrArg norm (Form0.castₗ_apply_cast _ _ _)).trans_le ?_
      exact H.norm_QpStep_Ds1_le (by omega)
        (four_mul_add_two_le_nn _ _ _ _ (Nat.succ_pos _)) (s.mem_dir_and_up_mem_fineSites hx).1
        (hsmall ω hω₀ hωc).2 fun q v hv ↦ hA.gradient q v (read hx hv)
    have hw : shellWeight S.L β (s.formShell w) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hL₁
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hβ.1.le) (le_max_right _ _))
    refine (norm_le_norm_add_norm_sub' _ _).trans ((add_le_add hq hdx).trans ?_)
    have h₁ := mul_le_mul_of_nonneg_left hw hC₀.le
    have h₂ := mul_le_mul_of_nonneg_right h₁ hM
    have h₃ := mul_nonneg hC₁.le hM
    linarith
  · have hM := localFormNorm_nonneg s.fine U β A w
    have hA := isShellMajorant_localFormNorm s.fine U β A w
    have hw := shellWeight_nonneg (β := β) (n := s.formShell w) (zero_le_one.trans hL₁)
    have near {v} (hv : dinf v (up (hS S) S.mT (S.k + 1) 0 y) ≤ 3 * hS S + 1) (μ : Fin 4) :
        v - unit _ μ ∈ shellSites s.fine w :=
      read hy ((dinf_triangle _ v _).trans ((add_le_add (dinf_sub_unit v μ) hv).trans (by omega)))
    have hosc := H.norm_Ad_hol_Ds1_sub_le (a := aC s.fine) (A := A)
      (K := 8 * shellWeight S.L β (s.formShell w) * localFormNorm s.fine U β A w)
      (s.mem_dir_and_up_mem_fineSites hy).1 hω₀ le_rfl hx hz hγ
      (fun μ ↦ hA.gradient (μ, μ) _ (near hz μ)) fun μ η hη hu ↦ ?_
    · refine hosc.trans ?_
      have hωw : ω ≤ 6 * (2 * hS S + 1 : ℕ) * shellWeight S.L β (s.formShell w) := by
        rw [← hL]
        exact (le_mul_of_one_le_right hω₀ (one_le_pow₀ hL₁)).trans
          (mul_pow_le_shellWeight hL₁ hβ.2.le (hsc w) hω)
      calc _ ≤ 4 * (8 * shellWeight S.L β (s.formShell w) * localFormNorm s.fine U β A w +
            8 * √N * (hS S + (3 * hS S + 1 : ℕ)) *
              (6 * (2 * hS S + 1 : ℕ) * shellWeight S.L β (s.formShell w)) *
                localFormNorm s.fine U β A w) := by
            gcongr <;> exact le_rfl
        _ = C₁ * shellWeight S.L β (s.formShell w) * localFormNorm s.fine U β A w := by
          unfold C₁
          ring
        _ ≤ _ := by
          gcongr
          linarith
    · refine hA.norm_sub_le_of_isU hM (by change 8 ≤ S.L; omega) hβ (near (hx.trans (by omega)) μ)
        (near hz μ) ?_ hη hu (μ, μ)
      have h₁ := dinf_triangle z (up (hS S) S.mT (S.k + 1) 0 y) x
      have h₂ := dinf_comm x (up (hS S) S.mT (S.k + 1) 0 y)
      have h₃ : dinf (z - unit _ μ) (x - unit _ μ) = dinf z x := by
        simp only [dinf, Pi.sub_apply, sub_sub_sub_cancel_right]
      refine h₃.trans_le ?_
      change _ ≤ 2 * S.L
      omega

end Lattices.SeqDom.IsLocalShift

/-- The estimates of the two sources on the local cubes of Supplement `prop:form-defect`. The
constant precedes the Hölder exponent and the rate. -/
theorem exists_hasDivergenceBounds [NeZero N] (G : GaugeGroup N) (L : ℕ)
    (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ β ∈ Set.Ioo (0 : ℝ) 1,
      ∀ δ : ℝ, OnLocalCubes G L 1 0 0 α δ fun b t U _ ↦ b ≤ 4 → t.HasDivergenceBounds U β C := by
  obtain ⟨α, C, hα, hC, H⟩ :=
    Lattices.SeqDom.IsLocalShift.exists_hasDivergenceBounds_of_margin N ((L - 1) / 2) (by omega)
  refine ⟨α, C, hα, hC, fun β hβ δ ↦ ?_⟩
  intro S hSL s e m b hme heM j hj hj₀ c U hm he hd hT hw hl hsU hsV hb
  obtain ⟨hR, j', hU, hsc⟩ := onLocalCubes_isSmallNearCut G L α δ S hSL s e m b hme heM j hj hj₀ c U
    hm he hd hT hw hl hsU hsV hb
  exact H β hβ _ (by subst hSL; rfl) _ hR G j' U hU hsc

end CoreLean
