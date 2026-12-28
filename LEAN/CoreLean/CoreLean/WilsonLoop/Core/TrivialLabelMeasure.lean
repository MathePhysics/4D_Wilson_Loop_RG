module

public import CoreLean.InvariantDensity
public import CoreLean.WilsonLoop.Core.ComponentForm
public import CoreLean.WilsonLoop.Core.LabelNoLargeFields
public import CoreLean.WilsonLoop.Proof.Haar
public import CoreLean.WilsonLoop.Proof.LatticeInvariance
public import CoreLean.ChartAverage

@[expose] public section

/-!
# The measure of the term without large-field regions

Core (`BALABAN_CORE.tex`), proof of `lem:collected-terms`(iii): for the label with `Ω_j = Λ_j = 𝕋` for all `j ≤ n` there are no component integrals, so
that the map of the fields of the term to the field `V_n` carries the measure of the term to the Haar measure
(`DensityTerm.ComponentForm.measurePreserving_toBlock`). The measure of the term has therefore the density `F` with respect to the Haar measure on every
set of fields `V_n` on which its integrand is `F(V_n)` (`DensityTerm.ComponentForm.toMeasure_apply_eq`).
-/

open Finset MeasureTheory Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {n : ℕ}

namespace DensityTerm

variable {t : DensityTerm C G n} (h : t.label.NoLargeFields)
include h

/-- Without large-field regions every bond is a Haar bond. -/
theorem haarBonds_of_noLargeFields : t.haarBonds = univ := by
  have h1 : t.label.relicsAt n = ∅ := by rw [Label.relicsAt, h.relics_eq_empty, filter_empty]
  rw [t.haarBonds_eq_innerBonds h1]
  ext b
  simp [innerBonds, Label.innerBonds, h.Ω_eq_univ le_rfl]

variable [CompactSpace G.carrier] [NeZero N]

/-- **The field `V_n` of the term without large-field regions is Haar distributed.** -/
theorem ComponentForm.measurePreserving_toBlock (f : t.ComponentForm) : MeasurePreserving t.toBlock t.measure (haarField G (C.cellNum n)) := by
  have hB := haarBonds_of_noLargeFields h
  haveI : IsEmpty t.label.largeComponents := ⟨fun X => notMem_empty X.1 (Label.largeComponents_eq_empty_of_Z_eq_empty (h.Z_eq_empty le_rfl) ▸ X.2)⟩
  haveI : IsProbabilityMeasure (Measure.pi fun X : t.label.largeComponents ↦ f.τ X) := by
    refine ⟨?_⟩
    rw [Measure.pi_univ, prod_of_isEmpty]
  -- without components the density is one
  have hsplit : MeasurePreserving f.split t.measure ((Measure.pi fun _ ↦ haar G).prod (Measure.pi fun X : t.label.largeComponents ↦ f.τ X)) := by
    have h1 := f.measurePreserving_split
    simp only [Finset.univ_eq_empty, Finset.prod_empty, ENNReal.coe_one] at h1
    rwa [show (fun _ : (t.haarBonds → G.carrier) × ((X : t.label.largeComponents) → f.Φ X) ↦ (1 : ENNReal)) = 1 from rfl, withDensity_one] at h1
  have h1 : MeasurePreserving (fun x => (f.split x).1) t.measure (Measure.pi fun _ : t.haarBonds ↦ haar G) :=
    measurePreserving_fst.comp hsplit
  have h2 : MeasurePreserving (GField.restrict t.haarBonds) (haarField G (C.cellNum n)) (Measure.pi fun _ : t.haarBonds ↦ haar G) :=
    measurePreserving_fst.comp (GField.measurePreserving_splitEquiv G t.haarBonds)
  set g : (t.haarBonds → G.carrier) → GField G (C.cellNum n) := fun v => GField.glue t.haarBonds v 1 with hg
  have hgm : Measurable g := (GField.measurable_glue (B := t.haarBonds)).comp (measurable_id.prodMk measurable_const)
  have h3 : ∀ x, t.toBlock x = g (f.split x).1 := fun x => by
    rw [f.toBlock_eq]
    exact GField.glue_congr_right _ fun μ y hy => absurd (hB ▸ mem_univ _) hy
  have h4 : ∀ V : GField G (C.cellNum n), g (GField.restrict t.haarBonds V) = V := fun V =>
    (GField.glue_congr_right _ fun μ y hy => absurd (hB ▸ mem_univ _) hy).trans (GField.glue_restrict V)
  refine ⟨t.measurable_toBlock, ?_⟩
  calc t.measure.map t.toBlock = (t.measure.map fun x => (f.split x).1).map g := by
        rw [Measure.map_map hgm h1.measurable]
        exact congrArg (fun k => t.measure.map k) (funext h3)
    _ = ((haarField G (C.cellNum n)).map (GField.restrict t.haarBonds)).map g := by rw [h1.map_eq, h2.map_eq]
    _ = haarField G (C.cellNum n) := by
        rw [Measure.map_map hgm h2.measurable, show g ∘ GField.restrict t.haarBonds = id from funext h4, Measure.map_id]

/-- **The density of the term without large-field regions**: if its integrand is almost everywhere on the set `U` of fields `V_n` a function `p(V_n)`, then
its measure has the density `p` with respect to the Haar measure on `U`. -/
theorem ComponentForm.toMeasure_apply_eq (f : t.ComponentForm) {U : Set (GField G (C.cellNum n))} {p : GField G (C.cellNum n) → ℝ}
    (hp : ∀ᵐ x ∂t.measure, t.toBlock x ∈ U → (t.integrand x).re = p (t.toBlock x)) {A : Set (GField G (C.cellNum n))} (hA : MeasurableSet A)
    (hAU : A ⊆ U) (hpm : Measurable (A.indicator p)) :
    t.toMeasure A = ∫⁻ V in A, ENNReal.ofReal (p V) ∂haarField G (C.cellNum n) := by
  have hT := f.measurePreserving_toBlock h
  have h1 : ∫⁻ x in t.toBlock ⁻¹' A, t.posPart x ∂t.measure = ∫⁻ x in t.toBlock ⁻¹' A, ENNReal.ofReal (A.indicator p (t.toBlock x)) ∂t.measure := by
    refine setLIntegral_congr_fun_ae (t.measurable_toBlock hA) (hp.mono fun x hx hxA => ?_)
    have hxA' : t.toBlock x ∈ A := hxA
    rw [Set.indicator_of_mem hxA', ← hx (hAU hxA')]
    rfl
  rw [t.toMeasure_apply hA, h1, hT.setLIntegral_comp_preimage hA hpm.ennreal_ofReal]
  exact setLIntegral_congr_fun hA fun V hV => congrArg ENNReal.ofReal (Set.indicator_of_mem hV p)

end DensityTerm

/-! ### The invariance of the density -/

/-- The fields `V` with `‖V(b) - 1‖ < δ` at every bond. -/
def GField.nearOne (G : GaugeGroup N) (m : ℕ) (δ : ℝ) : Set (GField G m) :=
  {V | ∀ μ x, ‖(((V μ x : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < δ}

theorem GField.isOpen_nearOne (G : GaugeGroup N) (m : ℕ) [NeZero m] (δ : ℝ) : IsOpen (GField.nearOne G m δ) := by
  have h : GField.nearOne G m δ = ⋂ μ, ⋂ x, {V : GField G m |
      ‖(((V μ x : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < δ} := by
    ext V
    simp only [GField.nearOne, Set.mem_setOf_eq, Set.mem_iInter]
  rw [h]
  refine isOpen_iInter_of_finite fun μ => isOpen_iInter_of_finite fun x => isOpen_lt ?_ continuous_const
  exact ((Units.continuous_val.comp (continuous_subtype_val.comp ((continuous_apply x).comp (continuous_apply μ)))).sub continuous_const).norm

/-- **Every neighbourhood of the trivial field contains the fields with `‖V(b) - 1‖ < δ`** for some `δ > 0`. -/
theorem GField.exists_nearOne_subset {m : ℕ} [NeZero m] {s : Set (GField G m)} (hs : s ∈ 𝓝 (1 : GField G m)) :
    ∃ δ : ℝ, 0 < δ ∧ GField.nearOne G m δ ⊆ s := by
  let f : GField G m → Fin 4 → Site m → Matrix (Fin N) (Fin N) ℂ := fun V μ x => (((V μ x : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix _ _ ℂ)
  have hf : Topology.IsInducing f := by
    have h1 : Topology.IsInducing fun g : G.carrier => ((g : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) :=
      Units.isOpenEmbedding_val.isEmbedding.isInducing.comp Topology.IsInducing.subtypeVal
    exact Topology.IsInducing.piMap fun _ => Topology.IsInducing.piMap fun _ => h1
  rw [hf.nhds_eq_comap, Filter.mem_comap] at hs
  obtain ⟨u, hu, hus⟩ := hs
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hu
  refine ⟨δ, hδ, fun V hV => hus (hball (mem_ball_iff_norm.2 ?_))⟩
  exact (pi_norm_lt_iff hδ).2 fun μ => (pi_norm_lt_iff hδ).2 fun x => hV μ x

/-- The pull-back along a symmetry of the lattice maps the fields near `1` into themselves: `‖V⁻¹ - 1‖ = ‖V - 1‖`. -/
theorem GField.pullback_mem_nearOne {m : ℕ} [NeZero m] (r : LatticeSymm m) {δ : ℝ} {V : GField G m} (hV : V ∈ GField.nearOne G m δ) :
    r.pullback V ∈ GField.nearOne G m δ := by
  intro μ x
  rcases hb : r.bond ⟨x, μ, true⟩ with ⟨y, ν, s⟩
  have e : r.pullback V μ x = V.val ⟨y, ν, s⟩ := congrArg V.val hb
  rw [e]
  cases s
  · have h1 : ((V.val ⟨y, ν, false⟩ : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) = ((V ν (y - unit m ν) : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ)⁻¹ := rfl
    rw [h1, CoreLean.norm_inv_sub_one (G.unitary _ (V ν (y - unit m ν)).2)]
    exact hV ν _
  · exact hV ν y

theorem GField.pullback_preimage_nearOne {m : ℕ} [NeZero m] (r : LatticeSymm m) (δ : ℝ) :
    (r.pullback : GField G m → GField G m) ⁻¹' GField.nearOne G m δ = GField.nearOne G m δ := by
  refine Set.Subset.antisymm (fun V hV => ?_) fun V hV => GField.pullback_mem_nearOne r hV
  have h := GField.pullback_mem_nearOne r⁻¹ hV
  rwa [← LatticeSymm.pullback_mul, mul_inv_cancel, LatticeSymm.pullback_one] at h

/-- The pull-back as a homeomorphism of the gauge fields. -/
def GField.pullbackHomeo (G : GaugeGroup N) {m : ℕ} [NeZero m] (r : LatticeSymm m) : GField G m ≃ₜ GField G m where
  toFun := r.pullback
  invFun := r⁻¹.pullback
  left_inv V := by rw [← LatticeSymm.pullback_mul, mul_inv_cancel, LatticeSymm.pullback_one]
  right_inv V := by rw [← LatticeSymm.pullback_mul, inv_mul_cancel, LatticeSymm.pullback_one]
  continuous_toFun := r.continuous_pullback
  continuous_invFun := r⁻¹.continuous_pullback

/-- **The density of the term without large-field regions is invariant under a symmetry of the lattice under which its measure is invariant**, at the
fields near `1` at which it is continuous (Core, proof of `lem:collected-terms`(iii)). -/
theorem DensityTerm.density_pullback_of_noLargeFields [CompactSpace G.carrier] [NeZero N] {t : DensityTerm C G n} (h : t.label.NoLargeFields)
    (f : t.ComponentForm) (r : LatticeSymm (C.cellNum n)) (hinv : t.toMeasure.map r.pullback = t.toMeasure) {δ : ℝ}
    {p : GField G (C.cellNum n) → ℝ} (hp0 : ∀ V ∈ GField.nearOne G _ δ, 0 ≤ p V) (hpc : ContinuousOn p (GField.nearOne G _ δ))
    (hp : ∀ᵐ x ∂t.measure, t.toBlock x ∈ GField.nearOne G _ δ → (t.integrand x).re = p (t.toBlock x)) :
    ∀ V ∈ GField.nearOne G _ δ, p (r.pullback V) = p V := by
  have hU := GField.isOpen_nearOne G (C.cellNum n) δ
  haveI : (haar G).IsOpenPosMeasure := inferInstanceAs (Measure.haarMeasure ⊤).IsOpenPosMeasure
  haveI : (haarField G (C.cellNum n)).IsOpenPosMeasure :=
    inferInstanceAs (Measure.pi fun _ : Fin 4 => Measure.pi fun _ : Site (C.cellNum n) => haar G).IsOpenPosMeasure
  refine density_comp_eqOn_of_restrict (GField.pullbackHomeo G r) r.measurePreserving_pullback hinv hU hp0 hpc (fun A hAU hA => ?_)
    (GField.pullback_preimage_nearOne r δ)
  refine f.toMeasure_apply_eq h hp hA hAU ?_
  classical
  rw [← Set.piecewise_eq_indicator]
  exact (hpc.mono hAU).measurable_piecewise continuousOn_const hA

end CoreLean.WilsonLoop
