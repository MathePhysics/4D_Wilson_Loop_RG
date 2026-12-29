module

public import CoreLean.WilsonLoop.Core.LayerRowsFamily
public import CoreLean.WilsonLoop.Lattice.GaugeTransformMem

/-!
# The minimiser in the axial gauge at unitary data

`U^{ax}(V) = (e^{ia₀𝓗}U₀)^g` (`DomainSeq.complexAxialMinimiser`) is defined at complex data near the
data of a base.  At unitary data where it is defined, the rows of the data are in `𝔤`: they are in
`𝔤^c`, and the logarithm of a unitary matrix is skew-adjoint.  So the data are in `G`, `𝓗` has
values in `𝔤`, and `g` and `U^{ax}(V)` have values in `G`.  Nothing is asked of the size of the rows
beyond the definedness.

## Main statements

* `CoreLean.WilsonLoop.Data.exists_toLayer_eq`: data with values in `G` on the bonds of the layers.
* `CoreLean.WilsonLoop.DomainSeq.IsComplexAxialMinimiserDefined.mem_carrier`: the data are in `G`.
* `CoreLean.WilsonLoop.DomainSeq.IsComplexAxialMinimiserDefined.complexAxialForm_mem_lie`,
  `moveGauge_mem`, `complexAxialMinimiser_mem`: the values of `𝓗`, `g` and `U^{ax}(V)`.

## References

* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `thm:background-field`(ii), (iii),
  `def:chain-pair`(ii), `lem:logarithm`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open GaugeGroup RetainedVariational SequenceIndex

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
  {D : DomainSeq S e he R}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **A function on the bonds of the layers with values in `G` is the restriction of data.** -/
theorem Data.exists_toLayer_eq {V : LBond D.toSeqDom → GLN} (hV : ∀ c, V c ∈ G.carrier) :
    ∃ V' : Data G S, V'.toLayer D = V := by
  classical
  refine ⟨fun j μ x ↦ if h : ∃ hj : j ≤ S.k, (μ, x) ∈ D.layerBonds j hj then
    ⟨V (D.toLBond h.choose (μ, x) h.choose_spec), hV _⟩ else 1, funext fun c ↦ ?_⟩
  rw [Data.toLayer, dite_eq_left ⟨c.2.1, D.mem_layerBonds_lbondSite c⟩]
  exact congrArg V (D.layerBondEquiv.right_inv c)

namespace DomainSeq.IsComplexAxialMinimiserDefined

variable [NeZero N] {hG : G.LieInput} {W : Finset (Site S.size)} {a₀v ρ B₆ : ℝ} {V₀ : Data G S}
  {U₀ : GField G S.size} {V : LBond D.toSeqDom → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- The rows of unitary data are in `𝔤`. -/
theorem layerRows_mem_rowPolydisc
    (h : D.IsComplexAxialMinimiserDefined hG W a₀v V₀ U₀ ρ B₆ V)
    (hV : ∀ c, (V c : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    WilsonLoop.layerRows V (V₀.toLayer D) ∈ rowPolydisc G (LBond D.toSeqDom) ρ :=
  ⟨fun c ↦ layerRows_mem_lie (h.layerRows_mem.1 c) (h.norm_mul_inv_sub_one_lt c) (hV c)
    (G.unitary _ (V₀.toLayer_mem D c)), h.layerRows_mem.2⟩

/-- **Unitary data at which the minimiser is defined are in `G`.** -/
theorem mem_carrier (h : D.IsComplexAxialMinimiserDefined hG W a₀v V₀ U₀ ρ B₆ V)
    (hV : ∀ c, (V c : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) (c : LBond D.toSeqDom) :
    V c ∈ G.carrier := by
  rw [← expU_I_smul_layerRows_mul (h.norm_mul_inv_sub_one_lt c)]
  exact mul_mem (expU_I_smul_mem ((h.layerRows_mem_rowPolydisc hV).1 c)) (V₀.toLayer_mem D c)

/-- **`𝓗` has values in `𝔤` at unitary data** (Core, `thm:background-field`(ii)). -/
theorem complexAxialForm_mem_lie (h : D.IsComplexAxialMinimiserDefined hG W a₀v V₀ U₀ ρ B₆ V)
    (hV : ∀ c, (V c : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) (μ : Fin 4) (x : Site S.size) :
    D.complexAxialForm hG W V₀ U₀ ρ B₆ V μ x ∈ G.lie := by
  have h₁ := (h.isSupportBackgroundBase.isLandauFamilyOn_supportBackgroundField.real _
    (h.layerRows_mem_rowPolydisc hV)).mem_lie μ (x.cast D.size_eq_N0)
  have e := Form1.cast_apply_cast D.size_eq_N0 (D.complexAxialForm hG W V₀ U₀ ρ B₆ V) μ x
  rw [cast_complexAxialForm] at e
  exact (congrArg (· ∈ G.lie) e).mp h₁

/-- **The gauge transformation of the minimiser has values in `G` at unitary data** (Core,
`thm:background-field`(iii)). -/
theorem moveGauge_mem (h : D.IsComplexAxialMinimiserDefined hG W a₀v V₀ U₀ ρ B₆ V)
    (hV : ∀ c, (V c : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) (x : Site S.size) :
    D.moveGauge (D.complexAxialForm hG W V₀ U₀ ρ B₆ V) U₀.toConfig x ∈ G.carrier := by
  have hrows := h.layerRows_mem_rowPolydisc hV
  obtain ⟨V', rfl⟩ := Data.exists_toLayer_eq (D := D) (h.mem_carrier hV)
  rw [layerRows_toLayer] at hrows
  exact h.isSupportBackgroundBase.moveGauge_complexAxialForm_mem hrows x

/-- **The minimiser has values in `G` at unitary data** (Core, `def:chain-pair`(ii)). -/
theorem complexAxialMinimiser_mem (h : D.IsComplexAxialMinimiserDefined hG W a₀v V₀ U₀ ρ B₆ V)
    (hV : ∀ c, (V c : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) (μ : Fin 4) (x : Site S.size) :
    D.complexAxialMinimiser hG W V₀ U₀ ρ B₆ V μ x ∈ G.carrier := by
  rw [complexAxialMinimiser, gaugedMove_eq_gauge]
  exact Config.gauge_apply_mem (h.moveGauge_mem hV _)
    (mul_mem (expU_I_smul_mem (G.smul_mem_lie (h.complexAxialForm_mem_lie hV μ x) _)) (U₀ μ x).2)
    (h.moveGauge_mem hV _)

end DomainSeq.IsComplexAxialMinimiserDefined

end CoreLean.WilsonLoop
