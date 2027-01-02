module

public import CoreLean.WilsonLoop.Core.TwoRunWalkSetting
import CoreLean.WilsonLoop.Core.AverageDivergence
import CoreLean.WilsonLoop.Core.DivergenceDefect
import CoreLean.WilsonLoop.Core.FirstRemainderLocal
import CoreLean.WilsonLoop.Core.PullBackPairs
import CoreLean.WilsonLoop.Core.ScalarDefectDifferences
import CoreLean.WilsonLoop.Core.SourceMapBounds
import CoreLean.WilsonLoop.Core.TwoRunLiftComparison

/-!
# Differences and divergences of the averages of two runs at one site

The first average of run B intertwines the covariant differences of the two runs where the
plaquettes are small, and it intertwines the divergences up to the oscillation of the differences
(Supplement `lem:two-run-averages`(ii), `lem:divergence-relations`).  The statements here are those
at one site of run A, with hypotheses near this site, as the local factors of the walks use them
(`lem:two-run-one-cube`(i)).

## Main statements

* `SeqDom.IsLocalShift.exists_fieldMap_D0L_apply`: `Q₁ D_U l = D_Ũ Q'₁ l` at a site.
* `SeqDom.IsLocalShift.exists_norm_Ds1_fieldMap_sub_le`: `D*_Ũ Q₁ u - Q'₁ D*_U u` at a site.

## References

* Supplement `lem:two-run-averages`(ii), `lem:divergence-relations`, `lem:two-run-one-cube`(i).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.Lattices.SeqDom.IsLocalShift

open Lattices SeqDom SequenceAverages SequenceOperators MultiscaleAverages PairConcrete WalkLocal
  WilsonLoop LatticePaths Blocks BlockHolonomies RelativeAverage RegularAverages BlockPaths
  Transports

/-- **`Q₁ D_U l = D_Ũ Q'₁ l` at a site of run A** near which the plaquettes of run B are small
(Supplement `lem:two-run-averages`(ii)). -/
theorem exists_fieldMap_D0L_apply (N L : ℕ) [NeZero N] :
    ∃ c > 0, ∀ {A : SeqDom} (sh : A.IsLocalShift), A.L = L →
      ∀ {U : Config N (SequenceAverages.N0 sh.fine)} {x : Site (SequenceAverages.N0 A)},
      U.IsGaugeField → PlaqBoundHS U {z | dist (sh.fine.ef z) (A.ef x) ≤ 6 * a0 A} c →
      ∀ (l : Form0 N (SequenceAverages.N0 sh.fine)) (μ : Fin 4),
        sh.fieldMap U (D0L (aC sh.fine) U l) μ x =
          D0L (aC A) (sh.averageMap U) (sh.scalarMap U l) μ x := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  refine ⟨1 / (4096 * Real.sqrt N * (L : ℝ) ^ 2 + 1), by positivity, ?_⟩
  rintro A sh rfl U x hU hP l μ
  set ω := 1 / (4096 * Real.sqrt N * (A.L : ℝ) ^ 2 + 1)
  have hω : 0 ≤ ω := by positivity
  have hL : ((2 * hS A + 1 : ℕ) : ℝ) = A.L := by rw [← L_eq A]
  have hω₁ : 4096 * Real.sqrt N * (2 * hS A + 1) ^ 2 * ω ≤ 1 := by
    have e : (2 * hS A + 1 : ℝ) = A.L := by rw [← hL]; push_cast; rfl
    rw [e, mul_one_div, div_le_one (by positivity)]
    linarith
  obtain ⟨y, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS A) A.mT A.k 0) x
  have hk := Nat.succ_pos A.k
  -- the two blocks of the bond lie near the site
  have hreg {z} (hz : z ∈ RegB (up (hS A) A.mT (A.k + 1) 0 y) (hS A) ∪
      RegB (up (hS A) A.mT (A.k + 1) 0 (y + unit _ μ)) (hS A)) :
      dist (sh.fine.ef z) (A.ef (y.cast (nn_succ_succ (hS A) A.mT A.k 0))) ≤ 6 * a0 A := by
    refine sh.dist_le_six_mul_a0 ?_
    rcases hz with hz | hz
    · exact (dinf_le_of_mem_plaqBox_up (regB_subset_boxR _ μ hz)).trans (by omega)
    · have h₁ := dinf_le_of_mem_plaqBox_up (regB_subset_boxR _ μ hz)
      have h₂ := (dinf_up_le hk (y + unit _ μ) y).trans (Nat.mul_le_mul_left _
        ((dinf_comm _ _).trans_le ((dinf_le_d1 _ _).trans (WalkLocal.d1_add_unit_le y μ))))
      exact (dinf_triangle z _ _).trans ((Nat.add_le_add h₁ h₂).trans (by omega))
  have hP' := hP.mono (fun z hz ↦ hreg hz) le_rfl
  have hplus := MultiscaleAverages.cPlus_up (h := hS A) (m := A.mT) (k := A.k + 1) (j := 0) hk y μ
  rw [sh.aC_eq_mul_aC_fine, mul_comm _ (aC sh.fine)]
  refine (firstQ_D0L_apply (h := hS A) (m := A.mT) (k := A.k)
    (goodAt_of_plaqBoundHS hU (hP'.mono Set.subset_union_left le_rfl) hω₁)
    (goodAt_of_plaqBoundHS hU (hP'.mono Set.subset_union_right le_rfl) hω₁)
    (loopsGood_of_plaqBoundHS hU (hP.mono (fun z hz ↦ hreg (hz.imp_right fun h ↦ hplus ▸ h)) le_rfl)
      ?_) loopsIn_true (fun _ _ ↦ rfl) _ l).trans ?_
  · have : 0 ≤ Real.sqrt N * (2 * hS A + 1) ^ 2 * ω := by positivity
    nlinarith
  · rfl

/-- **`D*_Ũ Q₁ u` against `Q'₁ D*_U u` at a site of run A** (Supplement
`lem:divergence-relations`, as used for `lem:two-run-one-cube`(i)): if near the site the plaquettes
are at most `ω`, `‖u‖ ≤ Lⁿ a_{-1} M`, the covariant differences of `u` are at most `M` and their
oscillation at most `8wM`, the two differ by at most `C w M`. -/
theorem exists_norm_Ds1_fieldMap_sub_le (N L : ℕ) [NeZero N] (hL : 7 ≤ L) :
    ∃ c > 0, ∃ C > 0, ∀ {A : SeqDom} (sh : A.IsLocalShift), A.L = L →
      ∀ {U : Config N (SequenceAverages.N0 sh.fine)} {x : Site (SequenceAverages.N0 A)}
        {u : Form1 N (SequenceAverages.N0 sh.fine)} {ω M w : ℝ} {n : ℕ},
      U.IsGaugeField → 0 ≤ ω → ω ≤ c → 0 ≤ M → 0 ≤ w → ω * (L : ℝ) ^ n ≤ 6 * L * w →
      PlaqBoundHS U {z | dist (sh.fine.ef z) (A.ef x) ≤ 20 * a0 A} ω →
      (∀ z, dist (sh.fine.ef z) (A.ef x) ≤ 2 * a0 A → ∀ i,
        ‖u i z‖ ≤ (L : ℝ) ^ n * a0 sh.fine * M ∧
        ∀ μ, ‖Dfw (a0 sh.fine : ℂ) U μ (u i) z‖ ≤ M) →
      (∀ z z', dist (sh.fine.ef z) (A.ef x) ≤ 2 * a0 A → dist (sh.fine.ef z') (A.ef x) ≤ 2 * a0 A →
        z ≠ z' → dinf z' z ≤ 2 * L → ∀ γ, IsShortest z z' γ → ∀ i μ,
        ‖Ad (U.hol γ) (Dfw (a0 sh.fine : ℂ) U μ (u i) z') - Dfw (a0 sh.fine : ℂ) U μ (u i) z‖ ≤
          8 * w * M) →
      ‖Ds1 (aC A) (sh.averageMap U) (sh.fieldMap U u) x -
        sh.scalarMap U (Ds1 (aC sh.fine) U u) x‖ ≤ C * w * M := by
  obtain ⟨c, C, hc, hC, hb⟩ :=
    IsCollarExtension.exists_norm_Ds1_restrictOn_sub_le N ((L - 1) / 2)
  refine ⟨c, hc, C, hC, ?_⟩
  rintro A sh rfl U x u ω M w n hU hω hωc hM hw hωw hP hu hosc
  rw [show (A.L - 1) / 2 = hS A from rfl] at hb
  obtain ⟨y, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS A) A.mT A.k 0) x
  have hk := Nat.succ_pos A.k
  have hLe := L_eq A
  let z₀ := up (hS A) A.mT (A.k + 1) 0 y
  let D : Set (Site (nn (hS A) A.mT (A.k + 1) 1)) :=
    {t | dinf (up (hS A) A.mT (A.k + 1) 0 t) z₀ ≤ 8 * (2 * hS A + 1)}
  have hnear {m : ℕ} {z} (hz : dinf z z₀ ≤ m * (2 * hS A + 1)) :
      dist (sh.fine.ef z) (A.ef (y.cast (nn_succ_succ (hS A) A.mT A.k 0))) ≤ m * a0 A := by
    have := sh.mul_dist_fine_ef_le_of_mul_dinf_up_le (m := 1) (j := m) ((one_mul _).trans_le hz)
    rwa [Nat.cast_one, one_mul] at this
  have H : IsCollarExtension U U (Mcfg (hS A) A.mT (A.k + 1) (fun _ ↦ True)
      (fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) 0 U) D (siteBox z₀ (20 * (2 * hS A + 1))) ω :=
    { eqOn := fun _ _ ↦ rfl
      isGaugeField := hU
      plaqBound := hP.mono (fun z hz ↦ hnear (mem_siteBox.1 (Finset.mem_coe.1 hz))) le_rfl
      collar := fun t ht z hz ↦ mem_siteBox.2 ((dinf_triangle z _ _).trans
        ((Nat.add_le_add hz (Set.mem_ofPred.1 ht)).trans_eq (by
          change 12 * (2 * hS A + 1) + 8 * (2 * hS A + 1) = 20 * (2 * hS A + 1)
          ring)))
      average := fun t _ κ ↦ Mcfg_LogM .. }
  have hn : 16 * hS A + 5 ≤ nn (hS A) A.mT (A.k + 1) 0 := by
    have h₁ : A.L ^ 2 ≤ A.L ^ (A.mT + (A.k + 1 - 0)) :=
      Nat.pow_le_pow_right A.Lpos (by have := A.one_le_mT; omega)
    have h₂ : nn (hS A) A.mT (A.k + 1) 0 = 2 * A.L ^ (A.mT + (A.k + 1 - 0)) := by
      rw [nn, ← L_eq A]
    rw [h₂]
    nlinarith
  have hD {t} (ht : dinf t y ≤ 1) : t ∈ D :=
    (dinf_up_le hk t y).trans ((Nat.mul_le_mul_left _ ht).trans (by omega))
  have h1 (t : Site (nn (hS A) A.mT (A.k + 1) 1)) (κ) : dinf (t + unit _ κ) t ≤ 1 :=
    (dinf_comm _ _).trans_le ((dinf_le_d1 _ _).trans (WalkLocal.d1_add_unit_le t κ))
  have hy : y ∈ D := hD (by rw [dinf_self]; omega)
  have hy' (κ) : y - unit _ κ ∈ D := hD (by
    have := h1 (y - unit _ κ) κ
    rwa [sub_add_cancel, dinf_comm] at this)
  have ha : ‖aC sh.fine‖ = a0 sh.fine := by
    rw [aC, Complex.norm_real, Real.norm_of_nonneg (a0_pos _).le]
  have h2 {z} (hz : dinf z z₀ ≤ 4 * hS A + 1) :
      dist (sh.fine.ef z) (A.ef (y.cast (nn_succ_succ (hS A) A.mT A.k 0))) ≤ 2 * a0 A := by
    exact_mod_cast hnear (m := 2) (hz.trans (by omega))
  have hb' := hb (m := A.mT) (j := 0) hk hn H hω hωc (A := u) (y := y) (n := n) hy
    (aC_ne (S := sh.fine)) hM hw (by rwa [← hLe])
    (fun ρ z hz ↦ by rw [← hLe, ha]; exact (hu z (h2 hz) ρ).1)
    (fun q z hz ↦ (hu z (h2 hz) q.2).2 q.1)
    (.inr ⟨fun t ht ↦ ht, fun z z' hz hz' hne hd γ hγ q ↦
      hosc z z' (h2 hz) (h2 hz') hne (by rwa [hLe]) γ hγ q.2 q.1⟩)
  rw [Ds1_congr_form_at (B := Qstep (hS A) A.mT (A.k + 1) 0 U u) _ _
    (fun μ ↦ Form1.restrictOn_apply_of_mem _ ⟨hy, hD (h1 y μ)⟩)
    (fun μ ↦ Form1.restrictOn_apply_of_mem _ ⟨hy' μ, by
      change y - unit _ μ + unit _ μ ∈ D
      rwa [sub_add_cancel]⟩)] at hb'
  rw [mul_comm (aC sh.fine), ← sh.aC_eq_mul_aC_fine] at hb'
  refine (congrArg norm (congrArg₂ (· - ·) ?_ (sh.scalarMap_apply_cast U y _))).trans_le hb'
  exact Ds1_castₗ_apply_cast (nn_succ_succ (hS A) A.mT A.k 0) (aC A) _ _ y

end CoreLean.Lattices.SeqDom.IsLocalShift
