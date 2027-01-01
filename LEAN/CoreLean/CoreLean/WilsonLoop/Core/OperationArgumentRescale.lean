module

public import CoreLean.WilsonLoop.Core.OperationArgumentFamily

/-!
# The rescaled family of an argument of an operation

Core, `prop:membership-operation`: the family `z ↦ P(rz)` with `-1 ≤ r ≤ 1` is a family from the real pairs to the member `P(ri)`. At `z = i` the line of the parameters through `s` is at `s`, so a statement on the line of the rescaled family is a statement on the member `P(ri)` at all parameters.

* `FormsAnalyticAt.rescale`: the forms.
* `OperationSetting.IsArgumentFamily.rescale`: **the rescaled family**.
-/

@[expose] public section

open Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom PairConcrete Label

variable {N : ℕ} [NeZero N]

/-- The point `r·yi` of the segment. -/
theorem ofReal_mul_mul_I (r y : ℝ) : (r : ℂ) * ((y : ℂ) * Complex.I) = ((r * y : ℝ) : ℂ) * Complex.I := by
  rw [Complex.ofReal_mul, mul_assoc]

/-- The product of two numbers of `[-1, 1]`. -/
theorem mul_mem_Icc_neg_one_one {r y : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : r * y ∈ Set.Icc (-1 : ℝ) 1 := by
  have h : |r * y| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg y) (abs_le.2 hr)).trans (abs_le.2 hy)
  exact abs_le.1 h

/-- A holomorphic function of `rz`. -/
theorem analyticAt_rescale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {h : ℂ → E} {r : ℝ} {z₀ : ℂ} (hh : AnalyticAt ℂ h ((r : ℂ) * z₀)) : AnalyticAt ℂ (fun z : ℂ ↦ h ((r : ℂ) * z)) z₀ :=
  AnalyticAt.fun_comp_of_eq (g := h) (f := fun z : ℂ ↦ (r : ℂ) * z) (x := z₀) hh (analyticAt_const.fun_mul analyticAt_id) rfl

omit [NeZero N] in
/-- The forms of the rescaled family are holomorphic. -/
theorem FormsAnalyticAt.rescale {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))} {F : ℂ → BaseForms N S} {r : ℝ} {z₀ : ℂ} (hF : FormsAnalyticAt X F ((r : ℂ) * z₀)) : FormsAnalyticAt X (fun z : ℂ ↦ F ((r : ℂ) * z)) z₀ where
  A μ x hx := analyticAt_rescale (h := fun z ↦ (F z).A μ x) (hF.A μ x hx)
  K μ ν x hμ hx := analyticAt_rescale (h := fun z ↦ (F z).K μ ν x) (hF.K μ ν x hμ hx)
  ψ x hx := analyticAt_rescale (h := fun z ↦ (F z).ψ x) (hF.ψ x hx)
  p μ x hx := analyticAt_rescale (h := fun z ↦ (F z).p μ x) (hF.p μ x hx)
  base μ x hx := analyticAt_rescale (h := fun z ↦ (F z).base μ x) (hF.base μ x hx)

variable {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ} {S : OperationSetting G K T f c ϖ a C n} {Cb : ℝ} {𝒟 : Set S.t.1.label.ChainDomains} {Yp : Finset (C.pi n S.t.1.label.ord_le).Idx}
  {fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G} {p : PairData S.Φ.D₀.toSeqDom N} {Pz : ℂ → PairData S.Φ.D₀.toSeqDom N} {Fz : ℂ → BaseForms N S.Φ.D₀.toSeqDom}

/-- **The rescaled family of an argument** (Core, `prop:membership-operation`): for `-1 ≤ r ≤ 1` the pairs `P(rz)` are a family from the real pairs to the member `P(ri)`. -/
theorem OperationSetting.IsArgumentFamily.rescale (hA : S.IsArgumentFamily Cb 𝒟 Yp fc p Pz Fz) {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1) : S.IsArgumentFamily Cb 𝒟 Yp fc (Pz ((r : ℂ) * Complex.I)) (fun z : ℂ ↦ Pz ((r : ℂ) * z)) (fun z : ℂ ↦ Fz ((r : ℂ) * z)) where
  toIsArgumentChain := hA.toIsArgumentChain
  order := (hA.fixed ((r : ℂ) * Complex.I)).1.trans hA.order
  domains i := (congrFun (hA.fixed ((r : ℂ) * Complex.I)).2.1 i).trans (hA.domains i)
  set := (hA.fixed ((r : ℂ) * Complex.I)).2.2.1.trans hA.set
  off z := hA.off ((r : ℂ) * z)
  gauge := (hA.fixed ((r : ℂ) * Complex.I)).2.2.2.trans hA.gauge
  at_I := rfl
  fixed z := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ : (Pz ((r : ℂ) * z)).j = p.j ∧ (Pz ((r : ℂ) * z)).Ω = p.Ω ∧ (Pz ((r : ℂ) * z)).X = p.X ∧ (Pz ((r : ℂ) * z)).U = p.U := hA.fixed ((r : ℂ) * z)
    obtain ⟨k₁, k₂, k₃, k₄⟩ : (Pz ((r : ℂ) * Complex.I)).j = p.j ∧ (Pz ((r : ℂ) * Complex.I)).Ω = p.Ω ∧ (Pz ((r : ℂ) * Complex.I)).X = p.X ∧ (Pz ((r : ℂ) * Complex.I)).U = p.U := hA.fixed ((r : ℂ) * Complex.I)
    exact ⟨h₁.trans k₁.symm, h₂.trans k₂.symm, h₃.trans k₃.symm, h₄.trans k₄.symm⟩
  analytic y hy := by
    have h : (∀ μ x, AnalyticAt ℂ (fun z ↦ ((Pz z).Ub μ x : Matrix (Fin N) (Fin N) ℂ)) (((r * y : ℝ) : ℂ) * Complex.I)) ∧ (∀ μ x, AnalyticAt ℂ (fun z ↦ (Pz z).J μ x) (((r * y : ℝ) : ℂ) * Complex.I)) ∧ FormsAnalyticAt p.X Fz (((r * y : ℝ) : ℂ) * Complex.I) := hA.analytic (r * y) (mul_mem_Icc_neg_one_one hr hy)
    rw [← ofReal_mul_mul_I] at h
    rw [(hA.fixed ((r : ℂ) * Complex.I)).2.2.1]
    exact ⟨fun μ x ↦ analyticAt_rescale (h := fun z ↦ ((Pz z).Ub μ x : Matrix (Fin N) (Fin N) ℂ)) (h.1 μ x), fun μ x ↦ analyticAt_rescale (h := fun z ↦ (Pz z).J μ x) (h.2.1 μ x), h.2.2.rescale⟩
  real := by
    have h₀ : Tendsto (fun x : ℝ ↦ r * x) (𝓝 0) (𝓝 0) := by
      have h₁ : Tendsto (fun x : ℝ ↦ r * x) (𝓝 0) (𝓝 (r * 0)) := (continuous_const.mul continuous_id).tendsto 0
      rwa [mul_zero] at h₁
    refine (h₀.eventually hA.real).mono fun x hx ↦ ?_
    rw [Complex.ofReal_mul] at hx
    rw [(hA.fixed ((r : ℂ) * Complex.I)).2.2.1]
    exact hx
  mem y hy := by
    have h : (Pz (((r * y : ℝ) : ℂ) * Complex.I), Fz (((r * y : ℝ) : ℂ) * Complex.I)) ∈ formedSet S.Φ.Q₀ S.Φ.ρ S.Φ.roots .strict := hA.mem (r * y) (mul_mem_Icc_neg_one_one hr hy)
    rw [← ofReal_mul_mul_I] at h
    exact h

end CoreLean.WilsonLoop

end
