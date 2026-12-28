module

public import CoreLean.RetainedVariationalSupportedAction
public import CoreLean.RetainedVariationalMinimum
public import CoreLean.RegularLayers

@[expose] public section

/-! **The action of the support and its differences.** `actionOn S W U` is the action over the plaquettes of the support
`W`, as a complex number. It is invariant under every gauge transformation (`actionOn_gauge`). If two configurations differ
only on the bonds of a set `D`, and `W` contains the points within `3a₀` of `D`, then the plaquettes which are not in `W`
have the same action for both (`action_sub_eq_actionOn_sub`): for `G`-valued configurations the difference of the actions of
the torus is the difference of the actions of the support. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths
  RetainedGauge AverageHolo ConcretePairing PairConcrete Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] (S : SeqDom)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The action over the plaquettes of the support, as a complex number. -/
def actionOn (W : Set Fine) (U : Cfg) : ℂ := ((supportAction S W (restrictSupport S W U) : ℝ) : ℂ)

theorem actionOn_im (W : Set Fine) (U : Cfg) : (actionOn S W U).im = 0 := Complex.ofReal_im _

/-- The action of the support is invariant under the gauge transformations. -/
theorem actionOn_gauge (W : Set Fine) (U : Cfg) (u : Fine → GLN) : actionOn S W (U.gauge u) = actionOn S W U :=
  congrArg Complex.ofReal (supportAction_gauge S W U u)

omit [NeZero N] in
/-- The action of the support depends only on the restriction to the support. -/
theorem actionOn_congr {W : Set Fine} {U V : Cfg} (h : restrictSupport S W U = restrictSupport S W V) :
    actionOn S W U = actionOn S W V := by
  unfold actionOn
  rw [h]

/-- Two adjacent points of `T^{(0)}` have the distance `a₀` at most. -/
private theorem dist_ef_unit (x : Fine) (μ : Fin 4) :
    dist (S.ef (x + unit _ μ)) (S.ef x) ≤ sp S.L S.k 0 := by
  rw [SFBounds.ef_add_unit]
  exact (dist_comm _ _).trans_le (S.dist_bend 0 (S.ef x) μ)

/-- **The plaquettes outside the support do not contribute to a difference of actions.** -/
theorem action_sub_eq_actionOn_sub {G : GaugeGroup N} {W D : Set Fine} {U V : Cfg} (hU : LatticeKappa.IsGField G U)
    (hV : LatticeKappa.IsGField G V) (hD : ∀ x, ∀ y ∈ D, dist (S.ef x) (S.ef y) ≤ 3 * sp S.L S.k 0 → x ∈ W)
    (he : ∀ μ x, x ∉ bondsOf D μ → V μ x = U μ x) :
    action V - action U = actionOn S W V - actionOn S W U := by
  have hs := Lattices.sp_pos S.Lpos (k := S.k) 0
  have hre : (action V).re - supportAction S W (restrictSupport S W V) =
      (action U).re - supportAction S W (restrictSupport S W U) := by
    have hsum : ∀ X : Cfg, supportAction S W (restrictSupport S W X) =
        ∑ x : Fine, ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν ∧ PlaqIn W μ ν x then (actionTerm X μ ν x).re else 0 := by
      intro X
      unfold supportAction
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
      by_cases h : μ < ν ∧ PlaqIn W μ ν x
      · have he := support_plaq_local S (supportedConfigValue S W (restrictSupport S W X)) X μ ν x
          (fun b hb => support_config_value_on S W X b.1 b.2 ((supportPlaquetteLinks_inside S W μ ν x).mpr h.2 hb))
        simp only [ite_eq_left h, actionTerm, he]
      · simp only [ite_eq_right h]
    rw [hsum, hsum]
    simp only [action, Complex.re_sum, apply_ite Complex.re, Complex.zero_re, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    by_cases h : PlaqIn W μ ν x
    · simp only [h, and_true, sub_self]
    · have hp := support_plaq_local S V U μ ν x fun b hb => by
        by_contra hne
        have hb2 : b.2 ∈ D := by
          by_contra hc
          exact hne (he b.1 b.2 fun h' => hc h'.1)
        have h1 : dist (S.ef x) (S.ef b.2) ≤ sp S.L S.k 0 := by
          have hb' : b = (μ, x) ∨ b = (ν, x + unit _ μ) ∨ b = (μ, x + unit _ ν) ∨ b = (ν, x) := by
            simpa only [supportPlaquetteLinks, Finset.mem_insert, Finset.mem_singleton] using hb
          rcases hb' with rfl | rfl | rfl | rfl
          · exact (dist_self _).trans_le hs.le
          · exact (dist_comm _ _).trans_le (dist_ef_unit S x μ)
          · exact (dist_comm _ _).trans_le (dist_ef_unit S x ν)
          · exact (dist_self _).trans_le hs.le
        have hμ := dist_ef_unit S x μ
        have hν := dist_ef_unit S x ν
        have hμν := dist_ef_unit S (x + unit _ μ) ν
        refine h ⟨hD _ _ hb2 (by linarith only [h1, hs]), hD _ _ hb2 ?_, hD _ _ hb2 ?_, hD _ _ hb2 ?_⟩
        · linarith only [h1, hμ, hs, dist_triangle (S.ef (x + unit _ μ)) (S.ef x) (S.ef b.2)]
        · linarith only [h1, hν, hs, dist_triangle (S.ef (x + unit _ ν)) (S.ef x) (S.ef b.2)]
        · linarith only [h1, hμ, hμν, dist_triangle (S.ef (x + unit _ μ + unit _ ν)) (S.ef (x + unit _ μ)) (S.ef b.2),
            dist_triangle (S.ef (x + unit _ μ)) (S.ef x) (S.ef b.2)]
      simp only [h, and_false, ite_false, sub_zero, actionTerm, hp]
  apply Complex.ext
  · simp only [actionOn, Complex.sub_re, Complex.ofReal_re]
    linarith only [hre]
  · simp only [Complex.sub_im, actionOn_im, action_im_zero_of_real S G hU, action_im_zero_of_real S G hV, sub_self]

end

end CoreLean.RetainedVariational
