module

public import CoreLean.WilsonLoop.Core.FormDefectAveraging
public import CoreLean.WilsonLoop.Core.FormDefectCurlExtension
public import CoreLean.WilsonLoop.Core.ShellWeight
public import CoreLean.HolderNorm
import CoreLean.LayerBonds
import CoreLean.WilsonLoop.Core.AverageStepCongr
import CoreLean.WilsonLoop.Core.BondLiftLocality
import CoreLean.WilsonLoop.Core.GradientAverage
import CoreLean.WilsonLoop.Core.SmallOnCharts

/-!
# The sources of the curl part of the form defect

## Main statements

* `Lattices.SeqDom.IsLocalShift.exists_isCollarExtension`: a field which is small on a margin of
  the first domain of run B has a unitary extension from the collar of the cut-off domain.
* `Lattices.SeqDom.IsLocalShift.exists_curlSources_of_margin`: the curl part is represented by a
  gradient source and a value source with the weight of [WL] `eq:defect-sources`.

## Implementation notes

The majorant `M` of the form on the sites read by a block is arbitrary, as in
`exists_norm_averagingSource_le_of_margin`. The local shell norm of the form is an instance.
On the shells of index at most one of run B the weight is one and the bounds have no decay. On the
higher shells all coarse plaquettes which read the block are interior, the boundary source
vanishes, and the first term is estimated by the Hölder seminorm.

## References

Supplement `prop:form-defect`, `lem:curl-average`, `def:two-local-sequences`,
[WL] `eq:shell-norm`, `eq:defect-sources`.
-/

public section

noncomputable section

open scoped Matrix.Norms.L2Operator
open Finset

namespace CoreLean

open Lattices SequenceAverages SequenceIndex SequenceOperators MultiscaleAverages ConcretePairing
  PairConcrete SFBounds SmallFieldBlocks SmallFieldDecay WalkLocal WilsonLoop LatticePaths Blocks
  Transports BlockHolonomies RelativeAverage RetainedGauge

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Mat)

/-- Transporting the coarse lattice in the curl pairing of Supplement `prop:form-defect` pulls
the domain back along the site identification. -/
theorem pair2_D1_restrictOn_cast {r n : ℕ} [NeZero r] [NeZero n] (e : r = n) (b : ℂ)
    (W : Config N r) (D : Set (Site n)) (X Y : Form1 N r) :
    pair2 b (D1 b (W.cast e) (Form1.restrictOn (· ∈ D) (Form1.castₗ e X)))
        (D1 b (W.cast e) (Form1.restrictOn (· ∈ D) (Form1.castₗ e Y))) =
      pair2 b (D1 b W (Form1.restrictOn (· ∈ Site.cast e ⁻¹' D) X))
        (D1 b W (Form1.restrictOn (· ∈ Site.cast e ⁻¹' D) Y)) := by
  subst e
  rfl

/-! ### The weights -/

section Weights

variable {L β : ℝ} {n j : ℕ}

/-- The powers of the block size in the remainder terms of Supplement `prop:form-defect`. -/
theorem mul_pow_le_shellWeight (hL : 1 ≤ L) (hβ : β ≤ 1) (hn : n ≤ j + 1) {ω : ℝ}
    (hω : ω ≤ 6 / (L ^ j) ^ 2) : ω * L ^ n ≤ 6 * L * shellWeight L β ((n : ℤ) - 1) := by
  have hL₀ : 0 < L := by linarith
  have hp : 1 ≤ L ^ (n - 1) := one_le_pow₀ hL
  have h₁ : ω ≤ 6 * (L ^ (n - 1))⁻¹ ^ 2 := by
    refine hω.trans ?_
    rw [div_eq_mul_inv, inv_pow]
    gcongr
    omega
  have h₂ : (L ^ (n - 1))⁻¹ ≤ shellWeight L β ((n : ℤ) - 1) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · simp
    rw [shellWeight_of_nonneg (by omega), ← Real.rpow_natCast, ← Real.rpow_neg hL₀.le]
    refine Real.rpow_le_rpow_of_exponent_le hL ?_
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn'
    rw [Nat.cast_sub hn']
    push_cast
    nlinarith
  calc ω * L ^ n ≤ 6 * (L ^ (n - 1))⁻¹ ^ 2 * (L * L ^ (n - 1)) := by
        gcongr
        rw [← pow_succ']
        exact pow_le_pow_right₀ hL (by omega)
    _ = 6 * L * (L ^ (n - 1))⁻¹ := by field_simp
    _ ≤ _ := by gcongr

/-- The Hölder factor at the distance `8L` in Supplement `prop:form-defect`. -/
theorem rpow_div_pow_le_shellWeight (hL : 1 ≤ L) (hβ : β ∈ Set.Ioo 0 1) (hn : 1 ≤ n) {d : ℝ}
    (hd : 0 ≤ d) (hd' : d ≤ 8 * L) :
    (d / L ^ n) ^ β ≤ 8 * shellWeight L β ((n : ℤ) - 1) := by
  have hL₀ : 0 < L := by linarith
  have h₁ : d / L ^ n ≤ 8 * (L ^ (n - 1))⁻¹ := by
    rw [div_le_iff₀ (by positivity)]
    refine hd'.trans_eq ?_
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.add_sub_cancel, pow_succ']
    field_simp
  refine (Real.rpow_le_rpow (by positivity) h₁ hβ.1.le).trans ?_
  rw [Real.mul_rpow (by norm_num) (by positivity), shellWeight_of_nonneg (by omega)]
  have h₂ : ((L ^ (n - 1))⁻¹) ^ β = L ^ (-β * (((n : ℤ) - 1 : ℤ) : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hL₀.le, ← Real.rpow_mul hL₀.le, Nat.cast_sub hn]
    congr 1
    push_cast
    ring
  rw [h₂]
  gcongr
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ.2.le).trans_eq (Real.rpow_one 8)

end Weights

/-! ### The majorant of a form -/

/-- **A majorant of a one-form near a block** (the norm of [WL] `eq:shell-norm` at `y`, for
Supplement `prop:form-defect`): on the sites which the block of `y` reads, the values of `A`
divided by the spacing of the shell, the covariant gradient and its Hölder quotients along shortest
paths are at most `M`. -/
structure IsShellMajorant (S : SeqDom) (U : Config N (SequenceAverages.N0 S)) (β : ℝ)
    (A : Form1 N (SequenceAverages.N0 S)) (y : Site (SequenceAverages.N0 S)) (M : ℝ) : Prop where
  value : ∀ μ, ∀ z ∈ shellSites S y, ‖A μ z‖ ≤ sp S.L S.k (S.toDomSeq.sc y) * M
  gradient : ∀ q, ∀ z ∈ shellSites S y, ‖gradU (aC S) U A q z‖ ≤ M
  holder : ∀ q, ∀ x ∈ shellSites S y, ∀ z ∈ shellSites S y, x ≠ z →
    d1 x z ≤ S.L ^ S.toDomSeq.sc y → ∀ γ, IsShortest x z γ →
    ‖Ad (U.hol γ) (gradU (aC S) U A q z) - gradU (aC S) U A q x‖ ≤
      M * ((d1 x z : ℝ) * eta S.L S.k / sp S.L S.k (S.toDomSeq.sc y)) ^ β

namespace Lattices.SeqDom.IsLocalShift

variable {S : SeqDom} (s : S.IsLocalShift)

local notation "F₀" => Site (SequenceAverages.N0 s.fine)
local notation "C₁" => Site (nn (hS S) S.mT (S.k + 1) 1)
local notation "D₁" => Site.cast (nn_succ_succ (hS S) S.mT S.k 0) ⁻¹' s.dir
local notation "up₁" => up (hS S) S.mT (S.k + 1) 0
local notation "W₁" U => Mcfg (hS S) S.mT (S.k + 1) (fun _ ↦ True) logM 0 U

/-! ### The position of the coarse sites -/

/-- A fine site is at the distance of the centre of a block, up to half a spacing, from the point
of the block. -/
theorem dist_levelPoint_le_dinf_up (w : C₁) (x : F₀) :
    dist (s.fine.ef x) (levelPoint s.fine 1 w) ≤
      (dinf x (up₁ w) : ℝ) * eta S.L s.fine.k + sp S.L s.fine.k 1 / 2 := by
  refine (dist_triangle _ (s.fine.ef (up₁ w)) _).trans (add_le_add ?_ ?_)
  · exact (WalkFamilies.dist_ef_le_dinf _ _).le
  · exact blockN_subset_blockN_of_mem_regB s.fine (l := 0) (Nat.succ_pos _) (y := w)
      ⟨0, AxialReference.inM_zero _, (ofs_zero _).symm⟩ (mem_blockN_zero _)

/-- The distance of a fine site from the point of a block, in spacings of the block. -/
theorem dist_levelPoint_le_of_dinf_up {w : C₁} {x : F₀} {r : ℕ}
    (hx : dinf x (up₁ w) ≤ r * S.L) :
    dist (s.fine.ef x) (levelPoint s.fine 1 w) ≤ (r + 1 / 2) * sp S.L s.fine.k 1 := by
  refine (s.dist_levelPoint_le_dinf_up w x).trans ?_
  have h₁ : (dinf x (up₁ w) : ℝ) ≤ r * S.L := by exact_mod_cast hx
  have := mul_le_mul_of_nonneg_right h₁ (eta_pos (k := s.fine.k) S.Lpos).le
  rw [show sp S.L s.fine.k 1 = S.L * eta S.L s.fine.k by rw [sp, pow_one]]
  linarith

/-- Coarse sites near a shell of index at least two belong to the first domain (Supplement
`def:two-local-sequences`). -/
theorem mem_cast_dir_of_dinf_up (hh : 4 ≤ hS S) (hR : S.L ≤ S.R * S.L ^ S.mM) {x : F₀}
    (hx : 2 ≤ s.fine.toDomSeq.sc x) {w : C₁} (hw : dinf (up₁ w) x ≤ 8 * S.L) : w ∈ D₁ := by
  have hL : (9 : ℝ) ≤ S.L := by rw [L_eq S]; exact_mod_cast (by omega : 9 ≤ 2 * hS S + 1)
  have ha : 0 < sp S.L s.fine.k 1 := Lattices.sp_pos S.Lpos 1
  refine s.mem_cast_dir_of_dist_lt hR hx ?_
  refine (s.dist_levelPoint_le_of_dinf_up (r := 8) ((dinf_comm _ _).trans_le hw)).trans_lt ?_
  push_cast
  nlinarith

/-! ### The extension of the field -/

/-- **The unitary extension from the collar of the cut-off domain** (Supplement
`def:two-local-sequences`(iii)): a field which is small on a margin of ten spacings of the last
layer around the first domain of run B. The set of agreement is the whole region of smallness. -/
theorem exists_isCollarExtension [NeZero N] {G : GaugeGroup N} {j : ℕ} {Q : Set F₀}
    {U : Config N (SequenceAverages.N0 s.fine)} {α : ℝ} (hj : 1 ≤ j) (hα : α ≤ 2)
    (hs : SmallOn G s.fine j Q U α 0)
    (hQ : ∀ t ∈ s.E, ∀ z, dist (s.fine.ef z) t ≤ 10 * sp S.L s.fine.k (j + 1) → z ∈ Q) :
    ∃ U' Y, (∀ z, z ∈ Y ↔ z ∈ Q) ∧ IsCollarExtension (h := hS S) (m := S.mT) (k := S.k + 1)
      (j := 0) U U' (W₁ U) D₁ Y (6 * α / ((S.L : ℝ) ^ j) ^ 2) := by
  classical
  have hP := hs.plaqBoundHS_of_le hα
  rw [show (2 : ℝ) + 2 * 2 = 6 by norm_num] at hP
  obtain ⟨U', hU', he⟩ := WalkLocalTransports.smallWith_gField hs.exists_unitary_chart.1
  have hQ' : ((univ.filter (· ∈ Q) : Finset F₀) : Set F₀) = Q := by ext; simp
  have heq : EqOnBondsIn (univ.filter (· ∈ Q)) U U' := fun b hb ↦ by
    obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
    exact (he b.1 b.2 (mem_filter.1 h₁).2 (mem_filter.1 h₂).2).symm
  refine ⟨U', univ.filter (· ∈ Q), fun z ↦ ?_, heq, hU'.gauge, ?_,
    fun w hw x hx ↦ ?_, fun w hw κ ↦ ?_⟩
  · exact ⟨fun h ↦ (mem_filter.1 h).2, fun h ↦ mem_filter.2 ⟨mem_univ _, h⟩⟩
  · exact (plaqBoundHS_congr hP fun μ x hx ↦ he μ x hx.1 hx.2).mono hQ'.le le_rfl
  · refine mem_filter.2 ⟨mem_univ _, hQ _ ((s.mem_cast_dir_iff w).1 hw) x ?_⟩
    have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
    have ha : 0 < sp S.L s.fine.k 1 := Lattices.sp_pos S.Lpos 1
    have h₁ : S.L * sp S.L s.fine.k 1 ≤ sp S.L s.fine.k (j + 1) := by
      rw [← SeqDom.sp_succ]
      exact s.fine.sp_mono (by omega)
    refine (s.dist_levelPoint_le_of_dinf_up (r := 12) (by rw [L_eq S]; exact hx)).trans ?_
    push_cast
    nlinarith
  · refine (Mcfg_LogM ..).trans ?_
    exact avgM_congr_of_near (four_mul_add_two_le_nn _ _ _ _ (Nat.succ_pos _)) heq hw κ

/-! ### The sources -/

/-- The Hölder bound of a majorant at the distance `2L` (Supplement `prop:form-defect`). -/
theorem _root_.CoreLean.IsShellMajorant.norm_sub_le {T : SeqDom}
    {U : Config N (SequenceAverages.N0 T)} {β M : ℝ} {A : Form1 N (SequenceAverages.N0 T)}
    {x y z : Site (SequenceAverages.N0 T)} (hA : IsShellMajorant T U β A y M) (hM : 0 ≤ M)
    (hL : 8 ≤ T.L) (hβ : β ∈ Set.Ioo 0 1) (hy : 2 ≤ T.toDomSeq.sc y) (hx : x ∈ shellSites T y)
    (hz : z ∈ shellSites T y) (hne : x ≠ z) (hzx : dinf z x ≤ 2 * T.L)
    {γ : List (Bond (SequenceAverages.N0 T))} (hγ : IsShortest x z γ) (q : Fin 4 × Fin 4) :
    ‖Ad (U.hol γ) (gradU (aC T) U A q z) - gradU (aC T) U A q x‖ ≤
      8 * shellWeight T.L β ((T.toDomSeq.sc y : ℤ) - 1) * M := by
  have hd : d1 x z ≤ 8 * T.L := by
    have := T.d1_le_four_dinf x z
    rw [dinf_comm] at this
    omega
  have hpow : 8 * T.L ≤ T.L ^ T.toDomSeq.sc y :=
    (Nat.mul_le_mul_right _ hL).trans ((sq T.L).symm.trans_le (Nat.pow_le_pow_right T.Lpos hy))
  refine (hA.holder q x hx z hz hne (hd.trans hpow) γ hγ).trans ?_
  rw [mul_comm, sp, mul_div_mul_right _ _ (eta_pos T.Lpos).ne']
  exact mul_le_mul_of_nonneg_right (rpow_div_pow_le_shellWeight (by exact_mod_cast T.Lpos) hβ
    (by omega) (by positivity) (by exact_mod_cast hd)) hM

variable (N) in
/-- **The sources of the curl part** (Supplement `prop:form-defect`) on a local shift whose field
is small within ten spacings of the last layer around the first domain of run B. For every form
`A` there are a gradient source `t` and a value source `v` which represent the difference of the
curl terms of the two runs, for all test forms. On the block of `y` they are at most `C ϖ M`, for
any majorant `M` of `A` near this block. The threshold `α` depends on `N` and `L = 2h + 1` only,
and so does `C`. -/
theorem exists_curlSources_of_margin [NeZero N] (h : ℕ) (hh : 4 ≤ h) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∀ (S : SeqDom), hS S = h →
      ∀ (s : S.IsLocalShift), (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT (S.k + 1) l) →
      S.L ≤ S.R * S.L ^ S.mM →
      ∀ (G : GaugeGroup N) (j : ℕ) (Q : Set (Site (SequenceAverages.N0 s.fine)))
        (U : Config N (SequenceAverages.N0 s.fine)), 1 ≤ j → SmallOn G s.fine j Q U α 0 →
      (∀ x, s.fine.toDomSeq.sc x ≤ j + 1) →
      (∀ t ∈ s.E, ∀ z, dist (s.fine.ef z) t ≤ 10 * sp S.L s.fine.k (j + 1) → z ∈ Q) →
      ∀ A : Form1 N (SequenceAverages.N0 s.fine),
      ∃ (t : Form2 N (SequenceAverages.N0 s.fine)) (v : Form1 N (SequenceAverages.N0 s.fine)),
        (∀ F : Form1 N (SequenceAverages.N0 s.fine),
          pair2 (aC S) (D1 (aC S) (firstAverage (fun _ ↦ True) logM U) (s.restrictQ U F))
              (D1 (aC S) (firstAverage (fun _ ↦ True) logM U) (s.restrictQ U A)) -
            pair2 (aC s.fine) (D1 (aC s.fine) U F) (D1 (aC s.fine) U A) =
          (∑ μ, ∑ ν, pair0 (aC s.fine) (gradU (aC s.fine) U F (μ, ν)) (t μ ν)) +
            pairForm1 (aC s.fine) F v) ∧
        ∀ y ∈ detB s.fine.toDomSeq, ∀ M : ℝ, 0 ≤ M → IsShellMajorant s.fine U β A y M →
          ∀ x ∈ Blk s.fine.toDomSeq (s.fine.toDomSeq.sc y) y, ∀ μ ν ρ,
            ‖t μ ν x‖ + sp S.L s.fine.k (s.fine.toDomSeq.sc y) * ‖v ρ x‖ ≤
              C * shellWeight S.L β ((s.fine.toDomSeq.sc y : ℤ) - 1) * M := by
  obtain ⟨c, C, hc, hC, hb⟩ := IsCollarExtension.exists_norm_add_mul_norm_le N h
  refine ⟨min 1 (c / 6), C, by positivity, hC, ?_⟩
  intro β hβ S hS' s hn hR G j Q U hj hs hsc hQ A
  subst hS'
  set α := min 1 (c / 6)
  have hα : 0 < α := by positivity
  have hα₁ : α ≤ 1 := min_le_left ..
  have hL : S.L = 2 * hS S + 1 := L_eq S
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  obtain ⟨U', Y, -, H⟩ := s.exists_isCollarExtension hj (hα₁.trans one_le_two) hs hQ
  have hk : 0 < S.k + 1 := Nat.succ_pos _
  have hsize : 16 * hS S + 5 ≤ nn (hS S) S.mT (S.k + 1) 0 := by
    rw [nn_succ _ _ _ 0 hk]
    have := hn 1
    nlinarith
  have hspacing : aC S = aC s.fine * (2 * hS S + 1 : ℕ) := by
    rw [← L_eq, aC, aC, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    congr 1
    have h := S.sp_shift 0
    simp only [sp, zero_add, pow_zero, pow_one, one_mul] at h
    exact (h.symm.trans (mul_comm _ _))
  have hη : ‖aC s.fine‖ = eta S.L s.fine.k := by
    rw [aC, Complex.norm_real, Real.norm_of_nonneg (SequenceAverages.a0_pos _).le]
  let W := Mcfg (hS S) S.mT (S.k + 1) (fun _ ↦ True) logM 0 U
  let D := Site.cast (nn_succ_succ (hS S) S.mT S.k 0) ⁻¹' s.dir
  refine ⟨curlGradientSource (h := hS S) (m := S.mT) (j := 0) hk (aC s.fine) U U' W D A,
    curlValueSource (h := hS S) (m := S.mT) (j := 0) hk (aC s.fine) U' W D A,
    fun F ↦ ?_, ?_⟩
  · rw [hspacing]
    refine (congrArg (· - _) (pair2_D1_restrictOn_cast (nn_succ_succ (hS S) S.mT S.k 0) _ W
      s.dir _ _)).trans ?_
    exact curlPart_eq_sources (h := hS S) (m := S.mT) (j := 0)
      (fun y hy x hx ↦ H.collar y hy x (hx.trans (by omega))) hk H.eqOn (aC_ne _) W F A
  intro y hy M hM hA x hx μ ν ρ
  have hω : 6 * α / ((S.L : ℝ) ^ j) ^ 2 ≤ 6 / ((S.L : ℝ) ^ j) ^ 2 := by
    gcongr
    linarith
  have hωc : 6 * α / ((S.L : ℝ) ^ j) ^ 2 ≤ c := by
    refine (div_le_self (by positivity) (one_le_pow₀ (one_le_pow₀ hL₁))).trans ?_
    have : α ≤ c / 6 := min_le_right ..
    linarith
  have hw₀ := shellWeight_nonneg (β := β) (n := (s.fine.toDomSeq.sc y : ℤ) - 1)
    (zero_le_one.trans hL₁)
  have hw₁ : shellWeight (S.L : ℝ) β ((s.fine.toDomSeq.sc y : ℤ) - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hL₁
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hβ.1.le) (le_max_right _ _))
  have hsp : sp S.L s.fine.k (s.fine.toDomSeq.sc y) =
      ((2 * hS S + 1 : ℕ) : ℝ) ^ s.fine.toDomSeq.sc y * ‖aC s.fine‖ := by
    rw [hη, ← hL]
    rfl
  have hread (z : Site (SequenceAverages.N0 s.fine)) (hz : dinf z x ≤ 4 * hS S + 1) :
      z ∈ shellSites s.fine y :=
    mem_shellSites_of_dinf s.fine hR hy hx (by change _ ≤ 2 * S.L; omega)
      (.inl (by change _ < 2 * S.L; omega))
  have hbound := hb (m := S.mT) (j := 0) hk hsize H (by positivity) hωc (A := A) x
    (a := aC s.fine) (M := M) (n := s.fine.toDomSeq.sc y) (aC_ne _) hw₀ hw₁
    (by rw [← hL]; exact mul_pow_le_shellWeight hL₁ hβ.2.le (hsc y) hω)
    (fun i z hz ↦ (hA.value i z (hread z hz)).trans_eq (congrArg (· * M) hsp))
    (fun i z hz ↦ (hA.value i z (mem_shellSites_of_d1 s.fine hy hx
      (hz.trans (by change _ ≤ 8 * S.L; omega)))).trans_eq (congrArg (· * M) hsp))
    (fun q z hz ↦ hA.gradient q z (hread z hz)) ?_ μ ν ρ
  · rw [hsp]
    exact hbound
  rcases Nat.lt_or_ge 1 (s.fine.toDomSeq.sc y) with hy₂ | hy₁
  · have hsite (z : Site (SequenceAverages.N0 s.fine)) (hz : dinf z x ≤ 2 * (2 * hS S + 1)) :
        z ∈ shellSites s.fine y :=
      mem_shellSites_of_dinf s.fine hR hy hx
        (hz.trans (by change _ ≤ 2 * S.L; omega)) (.inr hy₂)
    refine .inr ⟨fun w hw ↦ s.mem_cast_dir_of_dinf_up hh hR
      ((sc_of_mem_blk s.fine hy hx).symm ▸ hy₂) (by rw [hL]; exact hw),
      fun q z hz ↦ hA.gradient q z (hsite z hz), fun z hne hz γ hγ q ↦ ?_⟩
    exact hA.norm_sub_le hM (by change 8 ≤ S.L; omega) hβ hy₂ (hread x (by simp)) (hsite z hz)
      hne (hz.trans (by change _ ≤ 2 * S.L; omega)) hγ q
  · exact .inl ⟨hy₁, shellWeight_of_nonpos (by omega)⟩

end Lattices.SeqDom.IsLocalShift

end CoreLean
