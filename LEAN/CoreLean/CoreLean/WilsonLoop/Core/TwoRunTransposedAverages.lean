module

public import CoreLean.WilsonLoop.Core.TwoRunWalkSetting
import CoreLean.WilsonLoop.Core.CutSource
import CoreLean.WilsonLoop.Core.FirstRemainderLocal
import CoreLean.WilsonLoop.Core.FormDefectAveraging
import CoreLean.WilsonLoop.Core.RegularAverageSource
import CoreLean.WilsonLoop.Core.SourceMapNorm
import CoreLean.WilsonLoop.Core.TwoRunDataDefect
import CoreLean.WilsonLoop.Core.TwoRunLiftComparison
import CoreLean.WilsonLoop.Core.TwoRunQuadraticPairing
import CoreLean.WilsonLoop.Core.TwoRunRowEquiv

/-!
# The transposed averages of two runs

On the torus the averages of run B are those of run A after one more step, `Q^B = Q^A Q₁` and
`Q'^B = Q'^A Q'₁` (Supplement `lem:two-run-averages`(i)).  With `Q₁𝓛 = 1` and `Q'₁𝓛' = 1` this gives
`𝓛ᵀ Q^{B*} = Q^{A*}` and `Q'₁ Q'^{B*} = Q'^{A*}`, the identities which the proof of
`lem:two-run-one-cube`(b) uses for the transposed averages.

## Main statements

* `SeqDom.IsLocalShift.exists_fieldMap_firstFormLift_apply`: `Q₁𝓛X = X` at a bond near which the
  plaquettes are small.
* `SeqDom.IsLocalShift.exists_formMap_QseqStar`: `𝓛ᵀ Q^{B*}ν = Q^{A*}ν` for data on the rows near
  which the plaquettes are small.
* `SeqDom.IsLocalShift.scalarMap_Qsd`: `Q'₁ Q'^{B*} = Q'^{A*}` for all configurations.

## References

* Supplement `lem:two-run-averages`, `lem:form-lift`(iv), `lem:two-run-one-cube`(b).
* Core `eq:constraint-forms`, `def:operators`(iii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceOperators SequenceIndex MultiscaleAverages
  BlockHolonomies PairConcrete ConcretePairing SmallFieldBlocks WalkLocal WalkFamilies WilsonLoop
  CriticalConcrete

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-- **`Q₁𝓛X = X` at one bond** (Supplement `lem:form-lift`(iv)): only the block `N_c` of this bond
must be near the identity. -/
theorem MultiscaleAverages.Qstep_straightLift_top_apply {h m k j : ℕ} (V : Config N (nn h m k j))
    (hj : j < k) (hn : 4 * h + 4 ≤ nn h m k j) {ν : Fin 4} {z : Site (nn h m k (j + 1))}
    (hN : ‖((2 * h + 1 : ℕ) : ℂ) • faceN V ν z hj - 1‖ ≤ 1 / 8)
    (X : Form1 N (nn h m k (j + 1))) :
    Qstep h m k j V (straightLift V hj ⊤ X) ν z = X ν z := by
  simp only [straightLift, LinearMap.sub_apply, LinearMap.comp_apply, map_sub, Pi.sub_apply,
    Qstep_crossMask_straightStepT V ν z hj hn, LinearMap.pi_apply, ContinuousLinearMap.coe_coe,
    RelativeAverage.evalL_apply, LinearMap.id_apply, Form1.restrictOn_top,
    one_apply_eq_self, faceN_faceInv V ν z hN, sub_sub_cancel]

/-- The torus lift between the finest lattices of the two runs is the lift of one step (Supplement
`lem:form-lift`(iv)). -/
theorem MultiscaleAverages.firstFormLift_castₗ {h m k : ℕ} (U : Config N (nn h m (k + 1) 0))
    (X : Form1 N (nn h m (k + 1) 1)) :
    firstFormLift U (Form1.castₗ (nn_succ_succ h m k 0) X) =
      straightLift U (Nat.succ_pos k) ⊤ X := by
  simp [firstFormLift]

namespace Lattices.SeqDom.IsLocalShift

variable {A : SeqDom} (sh : A.IsLocalShift)

variable (N) in
/-- **`Q₁𝓛X = X` at a bond of run A** near which the plaquettes of run B are small (Supplement
`lem:form-lift`(iv)). -/
theorem exists_fieldMap_firstFormLift_apply (L : ℕ) :
    ∃ c > 0, ∀ {A : SeqDom} (sh : A.IsLocalShift), A.L = L →
      ∀ {U : Config N (SequenceAverages.N0 sh.fine)} {x : Site (SequenceAverages.N0 A)},
      U.IsGaugeField → PlaqBoundHS U {z | dist (sh.fine.ef z) (A.ef x) ≤ 6 * a0 A} c →
      ∀ (X : Form1 N (SequenceAverages.N0 A)) (μ : Fin 4),
        sh.fieldMap U (MultiscaleAverages.firstFormLift (h := hS A) (m := A.mT) (k := A.k) U X) μ
          x = X μ x := by
  obtain ⟨c, hc, H⟩ := exists_norm_faceN_sub_le_of_plaqBoundHS N ((L - 1) / 2)
  refine ⟨c, hc, ?_⟩
  rintro A sh rfl U x hU hP X μ
  rw [show (A.L - 1) / 2 = hS A from rfl] at H
  obtain ⟨y, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS A) A.mT A.k 0) x
  obtain ⟨X, rfl⟩ := (Form1.castₗ (nn_succ_succ (hS A) A.mT A.k 0)).surjective X
  have hn : 4 * hS A + 4 ≤ nn (hS A) A.mT (A.k + 1) 0 := by
    have h₁ : A.L ^ 2 ≤ A.L ^ (A.mT + (A.k + 1 - 0)) :=
      Nat.pow_le_pow_right A.Lpos (by have := A.one_le_mT; omega)
    have h₂ : nn (hS A) A.mT (A.k + 1) 0 = 2 * A.L ^ (A.mT + (A.k + 1 - 0)) := by
      rw [nn, ← L_eq A]
    have h₃ := L_eq A
    have h₄ := A.three_le_L
    rw [h₂]
    nlinarith
  have e := congrArg (fun Y ↦ sh.fieldMap U Y μ (y.cast (nn_succ_succ (hS A) A.mT A.k 0)))
    (MultiscaleAverages.firstFormLift_castₗ (h := hS A) (m := A.mT) (k := A.k) U X)
  have hN := H (m := A.mT) (k := A.k + 1) (j := 0) (Nat.succ_pos A.k) hn U μ y hU
    (hP.mono (fun z hz ↦ ?_) le_rfl)
  · exact e.trans ((sh.fieldMap_apply_cast U y _ μ).trans ((Qstep_straightLift_top_apply
      (h := hS A) (m := A.mT) (k := A.k + 1) (j := 0) U (Nat.succ_pos A.k) hn hN X).trans
        (Form1.cast_apply_cast (nn_succ_succ (hS A) A.mT A.k 0) X μ y).symm))
  refine sh.dist_le_six_mul_a0 (LatticePaths.dinf_le_of_mem_boxR_of_bounds hz fun ν ↦ ?_)
  unfold RegularAverages.loD RegularAverages.hiD
  exact ⟨by push_cast; omega, by split_ifs <;> push_cast <;> omega⟩

variable (N) in
/-- **`𝓛ᵀ Q^{B*} ν = Q^{A*} ν`** (Supplement `lem:two-run-averages`, as used in the proof of
`lem:two-run-one-cube`(b)): for data `ν` on the rows of run B, if the plaquettes of `U` are small
near the bonds which the averages of run A read at the rows on which `ν` does not vanish. -/
theorem exists_formMap_QseqStar [NeZero N] (L : ℕ) :
    ∃ c > 0, ∀ {A : SeqDom} (sh : A.IsLocalShift) (hE : sh.E = Set.univ), A.L = L →
      2 * A.L ≤ A.R * A.L ^ A.mM →
      ∀ {U : Config N (SequenceAverages.N0 sh.fine)} {ν : LBond sh.fine → Matrix (Fin N) (Fin N) ℂ},
      U.IsGaugeField →
      (∀ c', ν (sh.layerBond hE c') ≠ 0 → ∀ i x, (A.ef x, i) ∈ A.Bc c'.1.1 c'.1.2.1 c'.1.2.2 →
        PlaqBoundHS U {z | dist (sh.fine.ef z) (A.ef x) ≤ 6 * a0 A} c) →
      sh.formMap U (QseqStar sh.fine (fun _ ↦ True) logM U ν) =
        QseqStar A (fun _ ↦ True) logM (sh.averageMap U) (sh.rowMap hE ν) := by
  obtain ⟨c, hc, H⟩ := exists_fieldMap_firstFormLift_apply N L
  refine ⟨c, hc, fun {A} sh hE hL hRM U ν hU hP ↦ ?_⟩
  refine sub_eq_zero.1 ((pairForm1_nondegenerate (a0_pos A)).1 _ fun δ ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  refine (sh.pairForm1_firstFormLiftT U _ δ).trans ?_
  refine (QseqStar_spec sh.fine _ _ U ν _).trans ?_
  rw [QseqStar_spec, WalkFamilies.pairLB_apply', WalkFamilies.pairLB_apply']
  refine (Fintype.sum_equiv (Equiv.ofBijective _ (sh.layerBond_bijective hE)) _ _ fun c' ↦ ?_).symm
  rw [Equiv.ofBijective_apply]
  have hac : (sh.layerBond hE c').ac = c'.ac := A.sp_shift _
  rw [hac]
  by_cases h0 : ν (sh.layerBond hE c') = 0
  · simp [rowMap, h0, ntr]
  · congr 3
    have hsr : sh.sharedRow c'.1.1 c'.1.2.1 c'.1.2.2 := fun _ ↦ by simp [hE]
    refine Eq.trans ?_ (sh.Qseq_shift U hRM _ c' hsr).symm
    refine Qseq_congr_Bc c' fun i x hx ↦ ?_
    exact (H sh hL hU (hP c' h0 i x hx) δ i).symm.trans
      (sh.restrictQ_apply U _ (by simp [dir, hE]) (by simp [dir, hE])).symm

/-- **`Q'₁ Q'^{B*} = Q'^{A*}`** (Supplement `lem:two-run-averages`(i), (iii), as used in the proof
of `lem:two-run-one-cube`(b)), for data at the sites; the determining points of the two runs are the
same. -/
theorem scalarMap_Qsd [NeZero N] (hE : sh.E = Set.univ)
    (U : Config N (SequenceAverages.N0 sh.fine)) (f : Form0 N (SequenceAverages.N0 sh.fine)) :
    sh.scalarMap U (Qsd sh.fine U f) = Qsd A (sh.averageMap U) (sh.pointMap f) := by
  refine sub_eq_zero.1 ((pairForm0_nondegenerate (a0_pos A)).1 _ fun g ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  refine (SequenceSymmetry.pairForm0_symm _ _ _).trans
    ((sh.pairForm0_firstLift_fine U g _).symm.trans
      ((SequenceSymmetry.pairForm0_symm _ _ _).trans ((pairForm0_Qsd f _).trans ?_)))
  refine Eq.trans ?_ (pairForm0_Qsd (S := A) (sh.pointMap f) g).symm
  obtain ⟨e, he⟩ := exists_detEquiv hE
  have hB {S : SeqDom} (V : Config N (SequenceAverages.N0 S))
      (f g : Form0 N (SequenceAverages.N0 S)) : pairF (siteSpacing S) f (Qd S V g) =
        ∑ y : Bp S, ((siteSpacing S y.1 ^ 4 : ℝ) : ℂ) * ntr (f y.1 * Qd S V g y.1) := by
    rw [Finset.sum_coe_sort (detB S.toDomSeq)
      fun x ↦ ((siteSpacing S x ^ 4 : ℝ) : ℂ) * ntr (f x * Qd S V g x)]
    simp only [pairF, wpair_apply]
    refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_).symm
    rw [GridMaps.Qd_apply, ite_eq_right hx, mul_zero]
    simp [ntr]
  rw [hB, hB]
  refine (Fintype.sum_equiv e _ _ fun y ↦ ?_).symm
  have hy : y.1 ∈ SFBounds.BD A sh.dir := by
    classical
    exact (Finset.mem_filter).2 ⟨y.2, fun x _ ↦ by simp [dir, hE]⟩
  have hsc := (sh.sc_fine_of_ef_eq hy (he y)).2
  have hℓ : siteSpacing sh.fine (e y).1 = siteSpacing A y.1 :=
    (congrArg (sp A.L (A.k + 1)) hsc).trans (A.sp_shift _)
  have hg : sh.restrictQpLinear U (firstLift U g) = g := by
    refine (congrArg (SmallFieldDecay.piD sh.dir) (firstQp_firstLift U g)).trans ?_
    exact Set.indicator_eq_self.2 fun x _ ↦ by simp [dir, hE]
  rw [hℓ, sh.Qd_fine_eq U hy (he y), hg, sh.pointMap_apply f (he y)]
  rfl

end Lattices.SeqDom.IsLocalShift

end CoreLean
