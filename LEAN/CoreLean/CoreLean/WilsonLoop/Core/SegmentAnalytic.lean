module

public import CoreLean.WilsonLoop.Core.SegmentExcess
public import CoreLean.WilsonLoop.Core.JoinedPairs
public import CoreLean.WilsonLoop.Core.LogMoveField
public import CoreLean.WilsonLoop.Core.TrivialCoordinates
public import CoreLean.LADiffFamily
public import CoreLean.LAIVReal

/-!
# The forms of the excess along the segment are holomorphic, and real at real pairs

Core, `prop:chain-membership`(iii): the family which joins the pair of a chain to real pairs has to be holomorphic with its forms along the segment from `-i` to `i`, and real near `0`.  The excess of `prop:chain-excess` is given by explicit forms (`Core/SegmentExcess.lean`), which are functions of
the values of the base, of the field of the flow, of the argument, and of the continued last move on the bonds of the set.  So they inherit both properties from these data on the bonds of the set only.

## Main statements

* `SecondEntryForms.IsAnalyticOn`, `SecondEntryForms.IsRealOn`: the two properties, where the explicit conditions read the forms.
* `SecondEntryForms.isAnalyticOn_ofMove`, `isAnalyticOn_moveEntryForms`, `analyticAt_excessForm`.
* `SecondEntryForms.isRealOn_ofMove`, `isRealOn_moveEntryForms`, `excessForm_mem_lie`.

## References

* Core `def:evaluation-pairs`, `prop:chain-membership`, `prop:chain-excess`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Transports LatticePaths

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {n : ℕ} [NeZero n] {X : Finset (Site n)}

/-- A configuration at the bonds of a set, continued by `1`. -/
private def cutConfig (X : Finset (Site n)) (U : Config N n) : Config N n := open scoped Classical in fun μ x ↦ if (μ, x) ∈ bondsIn X then U μ x else 1

omit [NeZero N] in
private theorem eq_cutForm (A : Form1 N n) : EqOnBondsIn X A (cutForm (bondsIn X : Set (Fin 4 × Site n)) A) := fun b hb ↦ by rw [cutForm, ite_eq_left (mem_coe.2 hb)]

omit [NeZero N] in
private theorem eq_cutConfig (U : Config N n) : EqOnBondsIn X U (cutConfig X U) := fun b hb ↦ by rw [cutConfig, ite_eq_left hb]

/-! ### Holomorphy -/

/-- The current at an inner bond of a set is holomorphic if the configuration is on the bonds of the set. -/
theorem analyticAt_current_of_bondsIn {𝓔 : Type*} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔] (a : ℂ) (hG : G.LieInput) {W : 𝓔 → Config N n} {z : 𝓔} (hW : ∀ b ∈ bondsIn X, AnalyticAt ℂ (fun z ↦ (W z b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) z) {b : Fin 4 × Site n} (hb : b ∈ innerBondsIn X) :
    AnalyticAt ℂ (fun z ↦ current a hG (W z) b.1 b.2) z := by
  have h : (fun z ↦ current a hG (W z) b.1 b.2) = fun z ↦ current a hG (cutConfig X (W z)) b.1 b.2 := funext fun z ↦ current_congr_of_eqOnBondsIn a hG (eq_cutConfig (W z)) hb
  rw [h]
  refine RetainedSmallField.current_family_analyticAt a hG _ (fun μ x ↦ ?_) _ _
  by_cases hc : (μ, x) ∈ bondsIn X
  · simpa only [cutConfig, ite_eq_left hc] using hW _ hc
  · simpa only [cutConfig, ite_eq_right hc] using analyticAt_const

/-- **The forms of a second entry are holomorphic** at `z`, where the explicit conditions on `X` read them (Core, `def:evaluation-pairs`(ii)). -/
structure SecondEntryForms.IsAnalyticOn (X : Finset (Site n)) (F : ℂ → SecondEntryForms N n) (z : ℂ) : Prop where
  K : ∀ x μ ν, plaqCorners x μ ν ⊆ X → AnalyticAt ℂ (fun z ↦ (F z).K μ ν x) z
  ψ : ∀ x ∈ X, AnalyticAt ℂ (fun z ↦ (F z).ψ x) z
  p : ∀ b ∈ innerBondsIn X, AnalyticAt ℂ (fun z ↦ (F z).p b.1 b.2) z

omit [NeZero N] in
theorem SecondEntryForms.IsAnalyticOn.add {F F' : ℂ → SecondEntryForms N n} {z : ℂ} (h : IsAnalyticOn X F z) (h' : IsAnalyticOn X F' z) : IsAnalyticOn X (fun z ↦ F z + F' z) z :=
  ⟨fun x μ ν hx ↦ (h.K x μ ν hx).add (h'.K x μ ν hx), fun x hx ↦ (h.ψ x hx).add (h'.ψ x hx), fun b hb ↦ (h.p b hb).add (h'.p b hb)⟩

/-- **The forms of a move are holomorphic** if the base and the form of the move are, on the bonds of the set. -/
theorem SecondEntryForms.isAnalyticOn_ofMove (a : ℂ) (hG : G.LieInput) (U : Config N n) {W : ℂ → Config N n} {y : ℂ → Form1 N n} {z : ℂ} (hW : ∀ b ∈ bondsIn X, AnalyticAt ℂ (fun z ↦ (W z b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) z)
    (hy : ∀ b ∈ bondsIn X, AnalyticAt ℂ (fun z ↦ y z b.1 b.2) z) : IsAnalyticOn X (fun z ↦ ofMove a hG U (W z) (y z)) z := by
  have hW' (μ : Fin 4) (x : Site n) : AnalyticAt ℂ (fun z ↦ (cutConfig X (W z) μ x : Matrix (Fin N) (Fin N) ℂ)) z := by
    by_cases hc : (μ, x) ∈ bondsIn X
    · simpa only [cutConfig, ite_eq_left hc] using hW _ hc
    · simpa only [cutConfig, ite_eq_right hc] using analyticAt_const
  have hy' (μ : Fin 4) (x : Site n) : AnalyticAt ℂ (fun z ↦ cutForm (bondsIn X : Set (Fin 4 × Site n)) (y z) μ x) z := by
    by_cases hc : (μ, x) ∈ (bondsIn X : Set (Fin 4 × Site n))
    · simpa only [cutForm, ite_eq_left hc] using hy _ (mem_coe.1 hc)
    · simpa only [cutForm, ite_eq_right hc] using analyticAt_const
  have hWi (μ : Fin 4) (x : Site n) : AnalyticAt ℂ (fun z ↦ (((cutConfig X (W z) μ x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) z := RetainedUnit.units_inv_analyticAt (fun z ↦ cutConfig X (W z) μ x) (hW' μ x)
  have hD (μ ν : Fin 4) (x : Site n) : AnalyticAt ℂ (fun z ↦ D1 a (cutConfig X (W z)) (cutForm (bondsIn X : Set (Fin 4 × Site n)) (y z)) μ ν x) z :=
    (Dfw_family_analyticAt a _ hW' hWi (fun z ↦ cutForm (bondsIn X : Set (Fin 4 × Site n)) (y z) ν) (hy' ν) μ x).sub (Dfw_family_analyticAt a _ hW' hWi (fun z ↦ cutForm (bondsIn X : Set (Fin 4 × Site n)) (y z) μ) (hy' μ) ν x)
  have eK (z : ℂ) {x : Site n} {μ ν : Fin 4} (h : plaqCorners x μ ν ⊆ X) : D1 a (W z) (y z) μ ν x = D1 a (cutConfig X (W z)) (cutForm (bondsIn X : Set (Fin 4 × Site n)) (y z)) μ ν x := D1_congr_of_eqOnBondsIn a (eq_cutConfig _) (eq_cutForm _) h
  refine ⟨fun x μ ν h ↦ ?_, fun _ _ ↦ analyticAt_const, fun b hb ↦ ?_⟩
  · simp only [ofMove_K, eK _ h]
    exact hD μ ν x
  · have h₁ := analyticAt_current_of_bondsIn a hG (W := fun z ↦ expMul a (y z) (W z)) (fun b hb ↦ analyticAt_expMul (hy b hb) (hW b hb)) hb
    have h₂ := analyticAt_current_of_bondsIn a hG hW hb
    have e (z : ℂ) : (ofMove a hG U (W z) (y z)).p b.1 b.2 = current a hG (expMul a (y z) (W z)) b.1 b.2 - current a hG (W z) b.1 b.2 - Ds2 a U (D1 a (cutConfig X (W z)) (cutForm (bondsIn X : Set (Fin 4 × Site n)) (y z))) b.1 b.2 := by
      rw [ofMove_p, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Ds2_congr_K a U (fun x μ ν h ↦ eK z h) hb]
    have h₃ := analyticAt_Ds2 (a := a) (U := fun _ : ℂ ↦ U) (K := fun z ↦ D1 a (cutConfig X (W z)) (cutForm (bondsIn X : Set (Fin 4 × Site n)) (y z))) (e := z) (fun _ _ ↦ analyticAt_const) hD b.1 b.2
    have h₄ := (h₁.sub h₂).sub h₃
    exact h₄.congr (.of_forall fun z ↦ (e z).symm)

/-- The part of the second entry which comes from the last move is holomorphic. -/
theorem SecondEntryForms.isAnalyticOn_moveEntryForms {S : Scales} (hG : G.LieInput) {X : Finset (Site S.size)} {𝔡 y : ℂ → Form1 N S.size} {Ub W₀ : ℂ → Config N S.size} {z : ℂ} (h𝔡 : ∀ b ∈ bondsIn X, AnalyticAt ℂ (fun z ↦ 𝔡 z b.1 b.2) z)
    (hUb : ∀ b ∈ bondsIn X, AnalyticAt ℂ (fun z ↦ (Ub z b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) z) (hy : ∀ b ∈ bondsIn X, AnalyticAt ℂ (fun z ↦ y z b.1 b.2) z) (hW₀ : ∀ b ∈ bondsIn X, AnalyticAt ℂ (fun z ↦ (W₀ z b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) z) :
    IsAnalyticOn X (fun z ↦ moveEntryForms S hG (𝔡 z) (Ub z) (y z) (W₀ z)) z :=
  ⟨fun _ _ _ _ ↦ analyticAt_const, fun _ _ ↦ analyticAt_const, fun _ hb ↦ (analyticAt_current_of_bondsIn _ hG (fun b hb ↦ analyticAt_expMul (h𝔡 b hb) (hUb b hb)) hb).sub (analyticAt_current_of_bondsIn _ hG (fun b hb ↦ analyticAt_expMul (hy b hb) (hW₀ b hb)) hb)⟩

omit [NeZero N] in
/-- **The form of the excess is holomorphic** in the continued last move, the field of the flow, and the argument. -/
theorem analyticAt_excessForm {S : Scales} {H y 𝔄 : ℂ → Form1 N S.size} {z : ℂ} {μ : Fin 4} {x : Site S.size} (hH : AnalyticAt ℂ (fun z ↦ H z μ x) z) (hy : AnalyticAt ℂ (fun z ↦ y z μ x) z) (h𝔄 : AnalyticAt ℂ (fun z ↦ 𝔄 z μ x) z)
    (sH : S.spacing 0 * ‖H z μ x‖ ≤ 1 / 4096) (sy : S.spacing 0 * ‖y z μ x‖ ≤ 1 / 4096) (s𝔄 : S.spacing 0 * ‖𝔄 z μ x‖ ≤ 1 / 4096) : AnalyticAt ℂ (fun z ↦ excessForm S 1 (H z) (y z) (𝔄 z) μ x) z := by
  have hn : S.spacing 0 * ‖(-𝔄 z) μ x‖ ≤ 1 / 4096 := by rwa [Pi.neg_apply, Pi.neg_apply, norm_neg]
  have h₁ := mul_norm_movedForm_le (A := y z) (A' := -𝔄 z) le_rfl sy hn (by norm_num) (by norm_num)
  refine analyticAt_movedForm (S.spacing_pos 0) ?_ (analyticAt_movedForm (𝔄 := fun z ↦ -𝔄 z) (S.spacing_pos 0) hy h𝔄.neg (by linarith only [sy, hn, Real.log_two_gt_d9])) ?_
  · simpa only [AdF1, Pi.one_apply, inv_one, Ad_one] using hH
  · rw [AdF1, Pi.one_apply, inv_one, Ad_one]
    linarith only [h₁, sH, Real.log_two_gt_d9]

/-! ### Reality -/

/-- **The forms of a second entry have their values in `𝔤`** where the explicit conditions on `X` read them. -/
structure SecondEntryForms.IsRealOn (G : GaugeGroup N) (X : Finset (Site n)) (F : SecondEntryForms N n) : Prop where
  K : ∀ x μ ν, plaqCorners x μ ν ⊆ X → F.K μ ν x ∈ G.lie
  ψ : ∀ x ∈ X, F.ψ x ∈ G.lie
  p : ∀ b ∈ innerBondsIn X, F.p b.1 b.2 ∈ G.lie

/-- The current at an inner bond of a set is in `𝔤` if the configuration is in `G` on the bonds of the set. -/
theorem current_mem_lie_of_bondsIn (a : ℝ) (hG : G.LieInput) {W : Config N n} (hW : ∀ b ∈ bondsIn X, W b.1 b.2 ∈ G.carrier) {b : Fin 4 × Site n} (hb : b ∈ innerBondsIn X) : current (a : ℂ) hG W b.1 b.2 ∈ G.lie := by
  rw [current_congr_of_eqOnBondsIn (a : ℂ) hG (eq_cutConfig W) hb]
  refine current_mem_lie hG a (fun μ x ↦ ?_) _ _
  rw [cutConfig]
  split_ifs with hc
  exacts [hW _ hc, one_mem _]

private theorem sub_mem_lie (hG : G.LieInput) {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A ∈ G.lie) (hB : B ∈ G.lie) : A - B ∈ G.lie := by
  have h := hG.add_mem A hA _ (G.smul_mem_lie hB (-1))
  rwa [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, ← sub_eq_add_neg] at h

theorem SecondEntryForms.IsRealOn.add (hG : G.LieInput) {F F' : SecondEntryForms N n} (h : F.IsRealOn G X) (h' : F'.IsRealOn G X) : (F + F').IsRealOn G X :=
  ⟨fun x μ ν hx ↦ hG.add_mem _ (h.K x μ ν hx) _ (h'.K x μ ν hx), fun x hx ↦ hG.add_mem _ (h.ψ x hx) _ (h'.ψ x hx), fun b hb ↦ hG.add_mem _ (h.p b hb) _ (h'.p b hb)⟩

/-- **The forms of a real move are real.** -/
theorem SecondEntryForms.isRealOn_ofMove (a : ℝ) (hG : G.LieInput) {U W : Config N n} {y : Form1 N n} (hU : ∀ μ x, U μ x ∈ G.carrier) (hW : ∀ b ∈ bondsIn X, W b.1 b.2 ∈ G.carrier) (hy : ∀ b ∈ bondsIn X, y b.1 b.2 ∈ G.lie) :
    (ofMove (a : ℂ) hG U W y).IsRealOn G X := by
  have hW' (μ : Fin 4) (x : Site n) : cutConfig X W μ x ∈ G.carrier := by
    rw [cutConfig]
    split_ifs with hc
    exacts [hW _ hc, one_mem _]
  have hy' (μ : Fin 4) (x : Site n) : cutForm (bondsIn X : Set (Fin 4 × Site n)) y μ x ∈ G.lie := by
    rw [cutForm]
    split_ifs with hc
    exacts [hy _ (mem_coe.1 hc), G.zero_mem_lie]
  have hF (μ ν : Fin 4) (x : Site n) : Dfw (a : ℂ) (cutConfig X W) μ (cutForm (bondsIn X : Set (Fin 4 × Site n)) y ν) x ∈ G.lie := by
    rw [Dfw, ← Complex.ofReal_inv]
    exact G.smul_mem_lie (sub_mem_lie hG (G.Ad_mem_lie (hW' μ x) (hy' ν _)) (hy' ν x)) _
  have hD (μ ν : Fin 4) (x : Site n) : D1 (a : ℂ) (cutConfig X W) (cutForm (bondsIn X : Set (Fin 4 × Site n)) y) μ ν x ∈ G.lie := sub_mem_lie hG (hF μ ν x) (hF ν μ x)
  have eK {x : Site n} {μ ν : Fin 4} (h : plaqCorners x μ ν ⊆ X) : D1 (a : ℂ) W y μ ν x = D1 (a : ℂ) (cutConfig X W) (cutForm (bondsIn X : Set (Fin 4 × Site n)) y) μ ν x := D1_congr_of_eqOnBondsIn _ (eq_cutConfig _) (eq_cutForm _) h
  refine ⟨fun x μ ν h ↦ ?_, fun _ _ ↦ G.zero_mem_lie, fun b hb ↦ ?_⟩
  · rw [ofMove_K, eK h]
    exact hD μ ν x
  · rw [ofMove_p, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Ds2_congr_K _ U (fun x μ ν h ↦ eK h) hb]
    refine sub_mem_lie hG (sub_mem_lie hG (current_mem_lie_of_bondsIn a hG (fun b hb ↦ expMul_apply_mem_carrier a (hy b hb) (hW b hb)) hb) (current_mem_lie_of_bondsIn a hG hW hb)) ?_
    unfold Ds2
    refine Finset.sum_induction _ (· ∈ G.lie) (fun a b ha hb ↦ hG.add_mem a ha b hb) G.zero_mem_lie fun ν _ ↦ ?_
    split_ifs
    exacts [Dbw_mem_lie hG a hU ν (hD ν b.1) b.2, G.zero_mem_lie]

/-- The part of the second entry which comes from a real last move is real. -/
theorem SecondEntryForms.isRealOn_moveEntryForms {S : Scales} (hG : G.LieInput) {X : Finset (Site S.size)} {𝔡 y : Form1 N S.size} {Ub W₀ : Config N S.size} (h𝔡 : ∀ b ∈ bondsIn X, 𝔡 b.1 b.2 ∈ G.lie) (hUb : ∀ b ∈ bondsIn X, Ub b.1 b.2 ∈ G.carrier)
    (hy : ∀ b ∈ bondsIn X, y b.1 b.2 ∈ G.lie) (hW₀ : ∀ b ∈ bondsIn X, W₀ b.1 b.2 ∈ G.carrier) : (moveEntryForms S hG 𝔡 Ub y W₀).IsRealOn G X :=
  ⟨fun _ _ _ _ ↦ G.zero_mem_lie, fun _ _ ↦ G.zero_mem_lie, fun _ hb ↦ sub_mem_lie hG (current_mem_lie_of_bondsIn _ hG (fun b hb ↦ expMul_apply_mem_carrier _ (h𝔡 b hb) (hUb b hb)) hb) (current_mem_lie_of_bondsIn _ hG (fun b hb ↦ expMul_apply_mem_carrier _ (hy b hb) (hW₀ b hb)) hb)⟩

/-- **The form of the excess is real** at real data. -/
theorem excessForm_mem_lie {S : Scales} (hG : G.LieInput) {H y 𝔄 : Form1 N S.size} {μ : Fin 4} {x : Site S.size} (hH : H μ x ∈ G.lie) (hy : y μ x ∈ G.lie) (h𝔄 : 𝔄 μ x ∈ G.lie) (sH : S.spacing 0 * ‖H μ x‖ ≤ 1 / 4096) (sy : S.spacing 0 * ‖y μ x‖ ≤ 1 / 4096)
    (s𝔄 : S.spacing 0 * ‖𝔄 μ x‖ ≤ 1 / 4096) : excessForm S 1 H y 𝔄 μ x ∈ G.lie := by
  have hn : S.spacing 0 * ‖(-𝔄) μ x‖ ≤ 1 / 4096 := by rwa [Pi.neg_apply, Pi.neg_apply, norm_neg]
  have h₁ := mul_norm_movedForm_le (A := y) (A' := -𝔄) le_rfl sy hn (by norm_num) (by norm_num)
  have h𝔄' : (-𝔄) μ x ∈ G.lie := by
    have := sub_mem_lie hG G.zero_mem_lie h𝔄
    rwa [zero_sub] at this
  refine movedForm_mem_lie hG (S.spacing_pos 0) ?_ (movedForm_mem_lie hG (S.spacing_pos 0) hy h𝔄' (by linarith only [sy, hn])) ?_
  · simpa only [AdF1, Pi.one_apply, inv_one, Ad_one] using hH
  · rw [AdF1, Pi.one_apply, inv_one, Ad_one]
    linarith only [h₁, sH]

end CoreLean.WilsonLoop
