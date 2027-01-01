module

public import CoreLean.WilsonLoop.Core.FormDefectAveraging
public import CoreLean.WilsonLoop.Core.HessianCut
import CoreLean.WilsonLoop.Core.AdStableCurves
import CoreLean.WilsonLoop.Core.AverageDomain
import CoreLean.WilsonLoop.Core.CurlAverage
import CoreLean.WilsonLoop.Core.GradientAverage
import CoreLean.WilsonLoop.Core.PullBackPairs
import CoreLean.WilsonLoop.Core.RegularAverageField
import CoreLean.WilsonLoop.Core.SequenceOperatorsCast
import CoreLean.WilsonLoop.Lattice.Form1RestrictOnValues

/-!
# The curvature part of the defect of the one-form operator

The curvature part of Supplement `prop:form-defect` is written with the projected operator of Core
`lem:hessian`(ii) and with the first average cut to the uncut bonds of run A. Here it becomes the
difference of Hessian forms of Supplement `lem:curvature-term`, for the full average, plus the
pairing of the test with a source which comes from the plaquettes at the cut.

## Main definitions

* `cutCurvatureSource`: the source of the cut plaquettes, transposed to the lattice of run B.

## Main statements

* `MultiscaleAverages.exists_pos_Qstep_apply_mem_lieC`: one average preserves the values in `𝔤ᶜ`
  if the configuration is a small gauge field on the box of the bond.
* `exists_pos_restrictQ_mem_lieC`: the same for the cut average, with conditions on the boxes of
  the uncut bonds only.
* `MultiscaleAverages.pairForm1_firstQ`: the transpose of the first average.
* `curvaturePart_eq_hessBil`: the curvature part is a difference of Hessian forms.
* `hessBil_restrictQ_sub_eq_sum`: the cut changes only the plaquettes with a corner off the domain.
* `hessBil_firstQ`: the Hessian form of the first averages on the numbering of run B.
* `curvaturePart_eq_add_cut`: the two parts together, in the form of
  `MultiscaleAverages.hessBil_defect_on_eq`.

## References

Supplement `lem:curvature-term`, `prop:form-defect`, `def:two-local-sequences`. Core
`prop:relative-average`(vi), `lem:hessian`, `eq:hessian-form`, `eq:hessian`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Topology
open Filter Finset

noncomputable section

namespace CoreLean

open Lattices SequenceAverages SequenceOperators MultiscaleAverages ConcretePairing PairConcrete
  LatticePaths RegularAverages RelativeAverage BlockHolonomies WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Mat)

/-! ## Values in the complexified Lie algebra -/

namespace MultiscaleAverages

/-- A bond of the box of a coarse bond has both ends in the corresponding set of sites. -/
theorem mem_boxR_of_boxBond {n h : ℕ} [NeZero n] {y z : Site n} {μ ρ : Fin 4}
    (hb : BoxBond y h μ ρ z) :
    z ∈ boxR y (loD h) (hiD h μ μ) ∧ z + unit n ρ ∈ boxR y (loD h) (hiD h μ μ) :=
  ⟨⟨_, inBox_of_bmp hb.1, (StraightExtension.ofs_rep y h z).symm⟩,
    ⟨_, inBox_of_bmp hb.2, (StraightExtension.ofs_rep y h _).symm⟩⟩

variable (N) in
/-- **One average preserves the values in `𝔤ᶜ`, locally** (Core `prop:relative-average`(i), (vi)).
There is `c > 0`, depending on `N` and `h` only, such that on a lattice with at least `4h + 4` sites
per side `(Q(V)B)(κ, y) ∈ 𝔤ᶜ` if on the box of the bond `V` has its values in `G` and its
plaquettes within `c` of `1` in the Hilbert–Schmidt norm, and `B` has its values in `𝔤ᶜ`.
Nothing is assumed on `V` and `B` off the box. The group need not be closed, since the adjoint
action of `G` preserves `𝔤ᶜ`. -/
theorem exists_pos_Qstep_apply_mem_lieC (h : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {G : GaugeGroup N}, G.LieInput → ∀ {m k j : ℕ}, 4 * h + 4 ≤ nn h m k j →
      ∀ {V : Config N (nn h m k j)} {B : Form1 N (nn h m k j)} {κ : Fin 4}
        {y : Site (nn h m k (j + 1))},
      (∀ ρ z, z ∈ boxR (up h m k j y) (loD h) (hiD h κ κ) →
        z + unit _ ρ ∈ boxR (up h m k j y) (loD h) (hiD h κ κ) →
          V ρ z ∈ G.carrier ∧ B ρ z ∈ G.lieC) →
      PlaqBoundHS V (boxR (up h m k j y) (loD h) (hiD h κ κ)) c →
      Qstep h m k j V B κ y ∈ G.lieC := by
  classical
  obtain ⟨c, hc, hsmall⟩ := exists_axialGauge_threshold N h one_pos
  refine ⟨c, hc, ?_⟩
  intro G hG m k j hn V B κ y hV hp
  have hω := (hsmall c hc.le le_rfl).2
  have hloop : Real.sqrt N * (4 * (2 * h + 1) ^ 2 * c) ≤ 1 / 32 := by linarith
  have h0 : (0 : Mat) ∈ G.lieC := (GaugeGroup.mem_lieCSubmodule hG).1 (zero_mem _)
  set R := boxR (up h m k j y) (loD h) (hiD h κ κ)
  -- outside the box the configuration and the form may be replaced by `1` and `0`
  let W : Config N (nn h m k j) := fun ρ z ↦ if z ∈ R ∧ z + unit _ ρ ∈ R then V ρ z else 1
  have hWV (ρ z) (hz : z ∈ R ∧ z + unit _ ρ ∈ R) : W ρ z = V ρ z := ite_eq_left hz
  have hW : LatticeKappa.IsGField G W := fun ρ z ↦ by
    unfold W
    split_ifs with hz
    exacts [(hV ρ z hz.1 hz.2).1, one_mem _]
  have hP : PlaqBoundHS W R c := plaqBoundHS_congr hp hWV
  have hP₀ := hP.mono (regB_subset_boxR (up h m k j y) κ) le_rfl
  have hP₁ := hP.mono (regB_cPlus_subset_boxR (up h m k j y) κ) le_rfl
  have hl : LoopsIn (fun U ↦ ‖(U : Mat) - 1‖ ≤ 1 / 32) W (up h m k j y) κ h :=
    (loopsIn_of_plaqBoundHS hW.gauge hc.le (hP.mono (Set.union_subset (regB_subset_boxR _ κ)
      (regB_cPlus_subset_boxR _ κ)) le_rfl)).mono fun U hU ↦ hU.trans hloop
  have e : Qstep h m k j V B κ y = Qlin W (up h m k j y) κ h (Form1.restrictOn (· ∈ R) B) := by
    rw [Qstep_apply]
    exact Qlin_congr (by omega)
      (fun ρ z hb ↦ (hWV ρ z (mem_boxR_of_boxBond hb)).symm)
      fun ρ z hb ↦ (Form1.restrictOn_apply_of_mem B (mem_boxR_of_boxBond hb)).symm
  rw [e, ← GaugeGroup.mem_lieCSubmodule hG]
  exact Qlin_mem_of_adStabilizer
    (fun ρ z ↦ GaugeGroup.carrier_le_adStabilizer_lieC hG (hW ρ z))
    (Form1.ValuedIn.restrictOn_apply_mem (fun ρ z h₁ h₂ ↦ (hV ρ z h₁ h₂).2) h0)
    (goodAt_of_plaqBoundHS hW.gauge hP₀ hω) (goodAt_of_plaqBoundHS hW.gauge hP₁ hω) hl

/-- **The transpose of the first average**: a source on the lattice of run A, paired with `Q₁F`, is
the transposed average of this source on the lattice of run B, paired with `F` (the duality of
Supplement `lem:average-square`, for `def:two-local-sequences`(iv)). -/
theorem pairForm1_firstQ {h m k : ℕ} (U : Config N (nn h m (k + 1) 0)) (a : ℂ)
    (F : Form1 N (nn h m (k + 1) 0)) (w : Form1 N (nn h m k 0)) :
    pairForm1 (a * (2 * h + 1 : ℕ)) (firstQ U F) w =
      pairForm1 a F (QstepT h m (k + 1) 0 U (Form1.cast (nn_succ_succ h m k 0).symm w)) := by
  rw [pairForm1_symm _ F, pairForm1_QstepT, pairForm1_symm _ (Form1.cast _ w),
    ← pairForm1_cast_cast (nn_succ_succ h m k 0), Form1.cast_cast, Form1.cast_rfl, firstQ_apply,
    Form1.castₗ_apply]

end MultiscaleAverages

/-! ## The Hessian form along an equality of sizes -/

/-- The Hessian form depends on the lattice only through its size (Core `eq:hessian-form`). -/
theorem hessBil_cast {n n' : ℕ} [NeZero n] [NeZero n'] (e : n = n') (a : ℂ) (A F : Form1 N n)
    (U : Config N n) :
    hessBil a (Form1.cast e A) (Form1.cast e F) (U.cast e) = hessBil a A F U := by
  subst e
  rfl

namespace Lattices.SeqDom.IsLocalShift

variable {S : SeqDom} (s : S.IsLocalShift) (U : Config N (SequenceAverages.N0 s.fine))

local notation "V" => firstAverage (fun _ ↦ True) logM U
local notation "V₁" => Mcfg (hS S) S.mT (S.k + 1) (fun _ ↦ True) logM 0 U
local notation "Q₁" => Qstep (hS S) S.mT (S.k + 1) 0 U
local notation "e₁" => nn_succ_succ (hS S) S.mT S.k 0

variable (N) in
/-- **The cut average preserves the values in `𝔤ᶜ`** (Core `prop:relative-average`(vi), for
Supplement `def:two-local-sequences`(iv)). There is `c > 0`, depending on `N` and `L = 2h + 1`
only, such that, if the finest lattice of run B has at least `4h + 4` sites per side, it suffices
that on the boxes of the uncut bonds `U` has its values in `G` and its
plaquettes within `c` of `1` in the Hilbert–Schmidt norm, and that `F` has its values in
`𝔤ᶜ`. -/
theorem exists_pos_restrictQ_mem_lieC (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {G : GaugeGroup N}, G.LieInput →
      ∀ {S : SeqDom} (s : S.IsLocalShift), S.L = L →
      4 * hS S + 4 ≤ SequenceAverages.N0 s.fine →
      ∀ {U : Config N (SequenceAverages.N0 s.fine)} {F : Form1 N (SequenceAverages.N0 s.fine)},
      (∀ κ (y : Site (nn (hS S) S.mT (S.k + 1) 1)),
        y.cast (nn_succ_succ (hS S) S.mT S.k 0) ∈ s.dir →
        (y + unit _ κ).cast (nn_succ_succ (hS S) S.mT S.k 0) ∈ s.dir →
        PlaqBoundHS U (boxR (up (hS S) S.mT (S.k + 1) 0 y) (loD (hS S)) (hiD (hS S) κ κ)) c ∧
          ∀ ρ z, z ∈ boxR (up (hS S) S.mT (S.k + 1) 0 y) (loD (hS S)) (hiD (hS S) κ κ) →
            z + unit _ ρ ∈ boxR (up (hS S) S.mT (S.k + 1) 0 y) (loD (hS S)) (hiD (hS S) κ κ) →
              U ρ z ∈ G.carrier ∧ F ρ z ∈ G.lieC) →
      ∀ μ x, s.restrictQ U F μ x ∈ G.lieC := by
  obtain ⟨c, hc, H⟩ := exists_pos_Qstep_apply_mem_lieC N ((L - 1) / 2)
  refine ⟨c, hc, ?_⟩
  rintro G hG S s rfl hn U F hU μ x
  by_cases hb : (μ, x) ∈ Form1.bondsIn (· ∈ s.dir)
  · obtain ⟨y, rfl⟩ : ∃ y, Site.cast (nn_succ_succ (hS S) S.mT S.k 0) y = x :=
      ⟨x.cast (nn_succ_succ (hS S) S.mT S.k 0).symm, Site.cast_cast_symm _ x⟩
    have hQ := (s.restrictQ_apply U F hb.1 hb.2).trans (s.firstQ_apply_cast U F μ y)
    have h := hU μ y hb.1 (by rw [Site.cast_add_unit]; exact hb.2)
    exact Set.mem_of_eq_of_mem hQ (H hG hn h.2 h.1)
  · have h0 : s.restrictQ U F μ x = 0 := Form1.restrictOn_apply_of_notMem _ hb
    rw [h0, ← GaugeGroup.mem_lieCSubmodule hG]
    exact zero_mem _

/-! ## The curvature part -/

/-- The curvature part, using the projected operator of Core `lem:hessian`(ii). -/
def curvaturePart [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (F A : Form1 N (SequenceAverages.N0 s.fine)) : ℂ :=
  pairForm1 (aC S) (s.restrictQ U F) (hessOp' (aC S) hG V (s.restrictQ U A)) -
    pairForm1 (aC s.fine) F (hessOp' (aC s.fine) hG U A)

/-- **The curvature part is a difference of Hessian forms** (Supplement `prop:form-defect`, from
Core `lem:hessian`(ii), `eq:hessian-form`): the projection in the operator `Δ'` is not seen by a
test with values in `𝔤ᶜ`. The condition on the cut average of the test is
`exists_pos_restrictQ_mem_lieC`. -/
theorem curvaturePart_eq_hessBil [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (F A : Form1 N (SequenceAverages.N0 s.fine)) (hF : ∀ μ x, F μ x ∈ G.lieC)
    (hQF : ∀ μ x, s.restrictQ U F μ x ∈ G.lieC) :
    s.curvaturePart U hG F A =
      hessBil (aC S) (s.restrictQ U A) (s.restrictQ U F) V - hessBil (aC s.fine) A F U := by
  rw [curvaturePart, pairForm1_apply, pairForm1_apply, pair1_hessOp' _ hG (aC_ne S) _ _ hQF,
    pair1_hessOp' _ hG (aC_ne s.fine) _ _ hF]

open scoped Classical in
/-- **The cut plaquettes** in Supplement `prop:form-defect`: the cut average and the full average
give the same term of the Hessian form on a plaquette with its corners in the domain of run A. -/
theorem hessBil_restrictQ_sub_eq_sum (A F : Form1 N (SequenceAverages.N0 s.fine)) :
    hessBil (aC S) (s.restrictQ U A) (s.restrictQ U F) V -
        hessBil (aC S) (firstQ U A) (firstQ U F) V =
      ∑ x, ∑ μ, ∑ ν, if μ < ν ∧ ¬PlaqIn s.dir μ ν x then
        hessTermBil (aC S) (s.restrictQ U A) (s.restrictQ U F) V μ ν x -
          hessTermBil (aC S) (firstQ U A) (firstQ U F) V μ ν x else 0 :=
  hessBil_restrictOn_sub_eq_sum (aC S) V (· ∈ s.dir) (firstQ U A) (firstQ U F)

/-- **The Hessian form of the first averages in the numbering of run B**, at the spacing and the
configuration of Supplement `lem:curvature-term`. -/
theorem hessBil_firstQ (A F : Form1 N (SequenceAverages.N0 s.fine)) :
    hessBil (aC S) (firstQ U A) (firstQ U F) V =
      hessBil (aC s.fine * (2 * hS S + 1 : ℕ)) (Q₁ A) (Q₁ F) V₁ := by
  rw [mul_comm, ← s.aC_eq_mul_aC_fine]
  exact hessBil_cast _ _ _ _ _

/-- **The source of the cut plaquettes on the lattice of run B** (Supplement `prop:form-defect`):
the transposed average of the source of the cut on the lattice of run A. -/
def cutCurvatureSource (A : Form1 N (SequenceAverages.N0 s.fine)) :
    Form1 N (SequenceAverages.N0 s.fine) :=
  QstepT (hS S) S.mT (S.k + 1) 0 U (Form1.cast (e₁).symm
    (cutHessianSource (aC S) V (· ∈ s.dir) (firstQ U A)))

/-- The cut changes the Hessian form of the averages by the pairing of the test on the lattice of
run B with `cutCurvatureSource`. -/
theorem hessBil_restrictQ_sub_eq_pairForm1 (A F : Form1 N (SequenceAverages.N0 s.fine)) :
    hessBil (aC S) (s.restrictQ U A) (s.restrictQ U F) V -
        hessBil (aC S) (firstQ U A) (firstQ U F) V =
      pairForm1 (aC s.fine) F (s.cutCurvatureSource U A) := by
  have hp := pairForm1_firstQ (h := hS S) (m := S.mT) (k := S.k) U (aC s.fine) F
    (cutHessianSource (aC S) V (· ∈ s.dir) (firstQ U A))
  rw [mul_comm, ← s.aC_eq_mul_aC_fine] at hp
  exact (hessBil_restrictOn_sub_eq_pair1 V (· ∈ s.dir) _ _ (aC_ne S)).trans
    ((pairForm1_apply _ _ _).symm.trans hp)

/-- **The curvature part in the form of Supplement `lem:curvature-term`**: the defect of the
Hessian form under the full first average, which `MultiscaleAverages.hessBil_defect_on_eq`
expresses by its sources, plus the pairing with the source of the cut plaquettes. -/
theorem curvaturePart_eq_add_cut [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (F A : Form1 N (SequenceAverages.N0 s.fine)) (hF : ∀ μ x, F μ x ∈ G.lieC)
    (hQF : ∀ μ x, s.restrictQ U F μ x ∈ G.lieC) :
    s.curvaturePart U hG F A =
      (hessBil (aC s.fine * (2 * hS S + 1 : ℕ)) (Q₁ F) (Q₁ A) V₁ - hessBil (aC s.fine) F A U) +
        pairForm1 (aC s.fine) F (s.cutCurvatureSource U A) := by
  rw [s.curvaturePart_eq_hessBil U hG F A hF hQF, ← s.hessBil_restrictQ_sub_eq_pairForm1,
    hessBil_comm _ (Q₁ F), hessBil_comm _ F, ← s.hessBil_firstQ]
  ring

end Lattices.SeqDom.IsLocalShift

end CoreLean
