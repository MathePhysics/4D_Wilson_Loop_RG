module

public import CoreLean.WilsonLoop.Core.FinerSecondOrder
public import CoreLean.WilsonLoop.Core.NearPairExpansion

/-!
# The value of a regular term under a complex gauge transformation

Core (`BALABAN_CORE.tex`), the proof of `lem:cell-smooth`, "The third order": a regular term is invariant under the gauge transformations with values in `G` only (`def:regular-terms`(ii)). Its value at the transform by `e^{i(y₁ + wy₂)}`, with `y₁` and `y₂` in `𝔤`, is holomorphic in `w` as long as the transforms lie in the domain of the term, and it does not depend on `w` for real `w`; hence it does not depend on `w`.

* `differentiable_toAmbient_gauge`: the transforms are holomorphic in `w`.
* `RegularFamily.IsRegular.term_gauge_complex_eq`: the value at `w = i`.
-/

@[expose] public section

open Finset Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedSmallField _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The transforms of a pair by `e^{i(y₁ + wy₂)}` are holomorphic in `w`. -/
theorem differentiable_toAmbient_gauge {X : Finset (Site n)} (q : PairOn N X) (y₁ y₂ : Site n → Mat) :
    Differentiable ℂ fun w : Unit → ℂ ↦ (q.gauge fun x ↦ expU (Complex.I • (y₁ x + w () • y₂ x))).toAmbient := by
  have he : Differentiable ℂ (NormedSpace.exp : Mat → Mat) := fun M ↦ (NormedSpace.exp_analytic (𝕂 := ℂ) M).differentiableAt
  have hw : Differentiable ℂ fun w : Unit → ℂ ↦ w () := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Unit ↦ ℂ) ()).differentiable
  have h1 : ∀ x, Differentiable ℂ fun w : Unit → ℂ ↦ Complex.I • (y₁ x + w () • y₂ x) := fun x ↦
    ((differentiable_const _).add (hw.smul (differentiable_const _))).const_smul Complex.I
  have h2 : ∀ x, Differentiable ℂ fun w : Unit → ℂ ↦ ((expU (Complex.I • (y₁ x + w () • y₂ x)) : (Mat)ˣ) : Mat) := fun x ↦ by
    simp only [expU_val]
    exact he.comp (h1 x)
  have h3 : ∀ x, Differentiable ℂ fun w : Unit → ℂ ↦ (((expU (Complex.I • (y₁ x + w () • y₂ x)))⁻¹ : (Mat)ˣ) : Mat) := fun x ↦ by
    simp only [expU_inv, expU_val]
    exact he.comp (h1 x).neg
  refine Differentiable.prodMk (differentiable_pi.2 fun b ↦ ?_) (differentiable_pi.2 fun b ↦ ?_)
  · simp only [PairOn.gauge_U, Units.val_mul]
    exact ((h2 _).mul (differentiable_const _)).mul (h3 _)
  · change Differentiable ℂ fun w : Unit → ℂ ↦ Ad (expU (Complex.I • (y₁ b.1.2 + w () • y₂ b.1.2))) (q.J b)
    unfold Ad
    exact ((h2 _).mul (differentiable_const _)).mul (h3 _)

/-- **A term keeps its value under a gauge transformation with values in `G^c`** (Core, the proof of `lem:cell-smooth`, "The third order"), which is joined to the transformations with values in `G` by a disc of transformations for which the transforms of the pair lie in the domain of the term. -/
theorem RegularFamily.IsRegular.term_gauge_complex_eq {π c : CubeGrid n} {E : RegularFamily N π c} {D : PairSets N π} {E₀ κ : ℝ} (hE : E.IsRegular G D E₀ κ) (hG : G.LieInput) {X : Finset π.Idx} (hX : X ∈ Cubes.domains π.num) {z : c.Idx} (hz : z ∈ c.pointsIn (π.unionSites X))
    {q : PairOn N (π.unionSites X)} (hq : q ∈ D X) (hqC : q.MemComplexified G) {y₁ y₂ : Site n → Mat} (h₁ : ∀ x, y₁ x ∈ G.lie) (h₂ : ∀ x, y₂ x ∈ G.lie)
    (hm : ∀ w : ℂ, ‖w‖ < 2 → (q.gauge fun x ↦ expU (Complex.I • (y₁ x + w • y₂ x))) ∈ D X) :
    E X (q.gauge fun x ↦ expU (Complex.I • (y₁ x + Complex.I • y₂ x))) z = E X q z := by
  have hC : ∀ (w : ℂ) x, y₁ x + w • y₂ x ∈ G.lieC := fun w x ↦ (G.lieCSubmodule hG).add_mem (G.lie_subset_lieC (h₁ x)) ((G.lieCSubmodule hG).smul_mem w (G.lie_subset_lieC (h₂ x)))
  have hb : ∀ w ∈ ball (0 : Unit → ℂ) 2, ‖w ()‖ < 2 := fun w hw ↦ (norm_le_pi_norm w ()).trans_lt (mem_ball_zero_iff.1 hw)
  have hd : DifferentiableOn ℂ (fun w : Unit → ℂ ↦ E X (q.gauge fun x ↦ expU (Complex.I • (y₁ x + w () • y₂ x))) z - E X q z) (ball 0 2) := by
    refine DifferentiableOn.sub_const ?_ _
    refine (hE.holomorphicNear X hX z hz).holomorphicOn.differentiableOn_comp (φ := fun w : Unit → ℂ ↦ q.gauge fun x ↦ expU (Complex.I • (y₁ x + w () • y₂ x))) (differentiable_toAmbient_gauge q y₁ y₂).differentiableOn fun w hw ↦ ⟨hm _ (hb w hw), fun b ↦ ⟨?_, ?_⟩⟩
    · exact G.complexified.mul_mem (G.complexified.mul_mem (expU_mem_complexified hG (hC _ _)) (hqC b).1) (G.complexified.inv_mem (expU_mem_complexified hG (hC _ _)))
    · exact Ad_mem_lieC hG (expU_mem_complexified hG (hC _ _)) (hqC b).2
  have h := eq_zero_of_real_points (Ω := ball (0 : Unit → ℂ) 2) isOpen_ball (convex_ball _ _) (fun w hw ↦ by rw [mem_ball_zero_iff] at hw ⊢; rwa [norm_star]) (DifferentiableOn.analyticOnNhd_of_finiteDimensional hd isOpen_ball) (fun w hw hs ↦ ?_) (w := fun _ ↦ Complex.I) (by rw [mem_ball_zero_iff]; exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun _ ↦ Complex.norm_I.le) |>.trans_lt one_lt_two)
  · exact sub_eq_zero.1 h
  · obtain ⟨r, hr⟩ : ∃ r : ℝ, (r : ℂ) = w () := Complex.conj_eq_iff_real.1 (congrFun hs ()) |>.imp fun _ h ↦ h.symm
    rw [← hr, hE.gauge_invariant X hX z hz q hq _ fun x ↦ ?_, sub_self]
    exact expU_mem_of_lie (hG.add_mem _ (h₁ x) _ (G.smul_mem_lie (h₂ x) r))

end CoreLean.WilsonLoop

end
