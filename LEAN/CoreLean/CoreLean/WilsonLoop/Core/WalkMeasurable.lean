module

public import CoreLean.StepActBackground
public import CoreLean.ParamFieldA
public import CoreLean.WilsonLoop.Core.RelativeAverageContinuous
public import CoreLean.WilsonLoop.Core.RegularFields
public import CoreLean.WilsonLoop.Core.ComponentWeightBound

@[expose] public section

/-!
# Families of walk terms are measurable in the gauge field

A family of walk terms is holomorphic in the entries `(A', K, ψ, p)` of the quadruple `(e^{ia₀A'}U, K, ψ, p)` at a fixed gauge field `U` (`IsWalkFamily.holo`).
Near `U` every gauge field is `e^{ia₀A'}U` with a continuous `A'`, so that the terms at the quadruples `(V, 0, 0, J(V))` are continuous in the gauge field `V`
at the fields at which the quadruple is admissible, and these form an open set. The weights of the components (Core, `def:component-weight`) are sums of such
terms at localised minimal configurations, which are Borel functions of the data, and hence they are Borel functions of the data as well.

* `fieldQuad`: the quadruple `(V, 0, 0, J(V))` of a gauge field.
* `isOpen_admissible_fieldQuad`, `IsWalkFamily.continuousAt_fieldQuad`: the open set of the admissible fields, and the continuity of a term on it.
* `measurable_tsum_of_le`: a series with a summable bound is measurable, for every index set.
* `IsWalkFamily.measurable_tsum`: the sum over the walks at fields which depend measurably on a parameter.
-/

open Finset Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

/-- **A series with a summable bound is measurable**: only countably many terms do not vanish identically. -/
theorem CoreLean.measurable_tsum_of_le {X I E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E] {g : I → X → E} (hg : ∀ ι, Measurable (g ι)) {b : I → ℝ} (hb : Summable b)
    {C : X → ℝ} (h : ∀ ι x, ‖g ι x‖ ≤ b ι * C x) (hs : ∀ x, Summable fun ι => g ι x) : Measurable fun x => ∑' ι, g ι x := by
  have hc : Countable (Function.support b) := hb.countable_support.to_subtype
  have h0 : ∀ x, ∑' ι, g ι x = ∑' ι : Function.support b, g ι.1 x := fun x =>
    (tsum_subtype_eq_of_support_subset (f := fun ι => g ι x) (s := Function.support b)
      (Function.support_subset_iff'.2 fun ι hb0 => norm_le_zero_iff.1 ((h ι x).trans_eq (by rw [Function.notMem_support.1 hb0, zero_mul])))).symm
  simp only [h0]
  refine measurable_of_tendsto_metrizable' (atTop : Filter (Finset (Function.support b)))
    (f := fun s x => ∑ ι ∈ s, g ι.1 x) (fun s => Finset.measurable_fun_sum s fun ι _ => hg ι.1) (tendsto_pi_nhds.2 fun x => ?_)
  exact ((hs x).comp_injective (i := fun ι : Function.support b => ι.1) Subtype.val_injective).hasSum

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField
open CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
  {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {B δ : ℝ}
  {I : Type*} {ω : I → RWalk hD RW} {b : I → ℝ}
  {K : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (hG : G.LieInput)

/-- **The quadruple `(V, 0, 0, J(V))` of a gauge field.** -/
def fieldQuad (V : GField G (SequenceAverages.N0 S)) : Quad S N := ⟨V.toConfig, 0, 0, current (PairConcrete.aC S) hG V.toConfig⟩

/-- The coordinates, over the field `V₀`, of the quadruple of a field near `V₀`. -/
def fieldCoord (V₀ V : GField G (SequenceAverages.N0 S)) : QuadCoord hG (S := S) :=
  projQC hG ((((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ • V₀.toConfig.logChart V.toConfig, 0, 0, current (PairConcrete.aC S) hG V.toConfig)

omit [NeZero N] in
theorem fieldCoord_self (V₀ : GField G (SequenceAverages.N0 S)) : fieldCoord hG V₀ V₀ = bgW hG V₀.toConfig := by
  unfold fieldCoord bgW bgV
  rw [Config.logChart_self, smul_zero]

omit [NeZero N] in
theorem continuousAt_fieldCoord (V₀ : GField G (SequenceAverages.N0 S)) : ContinuousAt (fieldCoord hG V₀) V₀ := by
  have h1 : ContinuousAt (fun V : GField G (SequenceAverages.N0 S) => V₀.toConfig.logChart V.toConfig) V₀ :=
    (V₀.toConfig.continuousAt_logChart).comp (f := GField.toConfig) GField.continuous_toConfig.continuousAt
  have h2 : Continuous fun V : GField G (SequenceAverages.N0 S) => current (PairConcrete.aC S) hG V.toConfig :=
    continuous_pi fun μ => continuous_pi fun x => continuous_current _ hG μ x
  exact (projQC hG).continuous.continuousAt.comp
    ((h1.const_smul (((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹).prodMk (continuousAt_const.prodMk (continuousAt_const.prodMk h2.continuousAt)))

/-- **Near `V₀` the quadruple of `V` is the quadruple over `V₀` with the coordinates of `V`.** -/
theorem eventually_pt_fieldCoord {r : ℝ} (hr : G.IsLogRadius r) (V₀ : GField G (SequenceAverages.N0 S)) :
    ∀ᶠ V in 𝓝 V₀, pt hG V₀.toConfig (fieldCoord hG V₀ V) = fieldQuad hG V := by
  have h1 := (GField.continuous_toConfig (G := G)).continuousAt (x := V₀) |>.eventually (RelativeAverage.eventually_moveC_logChart_eq V₀.toConfig)
  have h2 : ∀ᶠ V in 𝓝 V₀, ∀ μ x, ‖((V.toConfig μ x * (V₀.toConfig μ x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ < r := by
    refine eventually_all.2 fun μ => eventually_all.2 fun x => ?_
    exact (GField.continuous_toConfig (G := G)).continuousAt (x := V₀) |>.eventually
      ((V₀.toConfig.continuous_mul_inv_apply μ x).continuousAt.eventually_norm_units_val_sub_one_lt (mul_inv_cancel _) hr.pos)
  filter_upwards [h1, h2] with V hV hVr
  have ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  have hmem : ∀ μ x, V₀.toConfig.logChart V.toConfig μ x ∈ G.lieC := fun μ x => by
    obtain ⟨A, hA, -, -, hlog, -⟩ := hr.chart _ (G.carrier.mul_mem (V μ x).2 (G.carrier.inv_mem (V₀ μ x).2)) (hVr μ x).le
    have h3 : V₀.toConfig.logChart V.toConfig μ x = A := by
      show (1 / Complex.I) • LogM _ = A
      refine (congrArg ((1 / Complex.I) • ·) hlog).trans ?_
      rw [smul_smul, one_div_mul_cancel Complex.I_ne_zero, one_smul]
    exact h3 ▸ G.lie_subset_lieC hA
  have hv : LieCQuad G ((((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ • V₀.toConfig.logChart V.toConfig, 0, 0, current (PairConcrete.aC S) hG V.toConfig) :=
    ⟨fun μ x => (GaugeGroup.lieCSubmodule hG).smul_mem _ (hmem μ x), fun _ _ _ => (GaugeGroup.lieCSubmodule hG).zero_mem,
      fun _ => (GaugeGroup.lieCSubmodule hG).zero_mem, fun μ x => G.lie_subset_lieC (current_mem_lie hG _ (fun μ x => (V μ x).2) μ x)⟩
  unfold pt fieldCoord fieldQuad Quad.move
  rw [liftQ_projQ hG hv]
  simp only [smul_smul, mul_inv_cancel₀ ha, one_smul, hV]

theorem fieldQuad_eq_pt (V : GField G (SequenceAverages.N0 S)) : fieldQuad hG V = pt hG V.toConfig (bgW hG V.toConfig) :=
  (pt_bgW hG fun μ x => (V μ x).2).symm

/-- **The fields whose quadruple is admissible form an open set.** -/
theorem isOpen_admissible_fieldQuad {r : ℝ} (hr : G.IsLogRadius r) (hloc : IsLocalDomains G 𝔔) (Y : Set (Site (SequenceAverages.N0 S))) :
    IsOpen {V : GField G (SequenceAverages.N0 S) | Admissible hD RW 𝔔 Y (fieldQuad hG V)} := by
  refine isOpen_iff_mem_nhds.2 fun V₀ hV₀ => ?_
  have h1 := admissible_eventually_move (hD := hD) (RW := RW) hloc (Y := Y) V₀.toConfig 0 (liftQ hG) (w₁ := fieldCoord hG V₀ V₀)
    (fun w => by rw [zero_add]; exact lieCQuad_liftQ hG w) (by
      rw [zero_add, fieldCoord_self]
      exact (congrArg (Admissible hD RW 𝔔 _) (fieldQuad_eq_pt hG V₀)).mp hV₀)
  filter_upwards [(continuousAt_fieldCoord hG V₀).eventually h1, eventually_pt_fieldCoord hG hr V₀] with V h2 h3
  rw [zero_add] at h2
  show Admissible hD RW 𝔔 Y (fieldQuad hG V)
  exact h3 ▸ h2

/-- **A term of a family is jointly continuous in the gauge field and in the function** at the admissible fields. -/
theorem IsWalkFamily.continuousAt_fieldQuad (h : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B 0 δ ω b K) {r : ℝ} (hr : G.IsLogRadius r)
    (hloc : IsLocalDomains G 𝔔) (ι : I) (c : LBond S) {V₀ : GField G (SequenceAverages.N0 S)} (hV₀ : Admissible hD RW 𝔔 (ω ι).X (fieldQuad hG V₀))
    (f₀ : LBond S → Mat) : ContinuousAt (fun p : GField G (SequenceAverages.N0 S) × (LBond S → Mat) => K ι (fieldQuad hG p.1) p.2 c) (V₀, f₀) := by
  have h1 := admissible_eventually_move (hD := hD) (RW := RW) hloc (Y := (ω ι).X) V₀.toConfig 0 (liftQ hG) (w₁ := fieldCoord hG V₀ V₀)
    (fun w => by rw [zero_add]; exact lieCQuad_liftQ hG w) (by
      rw [zero_add, fieldCoord_self]
      exact (congrArg (Admissible hD RW 𝔔 _) (fieldQuad_eq_pt hG V₀)).mp hV₀)
  have h1' : ∀ᶠ w in 𝓝 (fieldCoord hG V₀ V₀), Admissible hD RW 𝔔 (ω ι).X (pt hG V₀.toConfig w) := by
    filter_upwards [h1] with w hw
    rw [zero_add] at hw
    exact hw
  have h2 : ∀ᶠ l : QuadCoord hG (S := S) × (LBond S → Mat) in 𝓝 (fieldCoord hG V₀ V₀, f₀), Admissible hD RW 𝔔 (ω ι).X (pt hG V₀.toConfig l.1) :=
    (continuousAt_fst (p := (fieldCoord hG V₀ V₀, f₀))).eventually (p := fun w => Admissible hD RW 𝔔 (ω ι).X (pt hG V₀.toConfig w)) h1'
  have h3 := (h.term_analyticAt (hG := hG) ι (U := V₀.toConfig) (w := fun l : QuadCoord hG (S := S) × (LBond S → Mat) => l.1) (f := fun l => l.2)
    (l₀ := (fieldCoord hG V₀ V₀, f₀)) analyticAt_fst analyticAt_snd h2 c).continuousAt
  have h4 : ContinuousAt (fun p : GField G (SequenceAverages.N0 S) × (LBond S → Mat) => (fieldCoord hG V₀ p.1, p.2)) (V₀, f₀) :=
    ((continuousAt_fieldCoord hG V₀).comp (f := Prod.fst) (x := (V₀, f₀)) continuousAt_fst).prodMk continuousAt_snd
  refine (ContinuousAt.comp (f := fun p : GField G (SequenceAverages.N0 S) × (LBond S → Mat) => (fieldCoord hG V₀ p.1, p.2)) (x := (V₀, f₀)) h3 h4).congr ?_
  filter_upwards [(continuousAt_fst (p := (V₀, f₀))).eventually (eventually_pt_fieldCoord hG hr V₀)] with p hp
  simp only [Function.comp_apply, hp]

/-- **The sum over the walks is measurable**, at gauge fields and a function which depend measurably on a parameter: the terms at the fields whose
quadruple is not admissible are left out. -/
theorem IsWalkFamily.measurable_tsum (h : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B 0 δ ω b K) {r : ℝ} (hr : G.IsLogRadius r)
    (hloc : IsLocalDomains G 𝔔) (hRM : S.L ≤ S.R * S.L ^ S.mM) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hδ : 0 ≤ δ) (c : LBond S)
    {X E : Type*} [MeasurableSpace X] [TopologicalSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {V : I → X → GField G (SequenceAverages.N0 S)} (hV : ∀ ι, Measurable (V ι)) {e : X → E} (he : Measurable e) {f : E → LBond S → Mat} (hf : Continuous f) :
    Measurable fun x => ∑' ι, if Admissible hD RW 𝔔 (ω ι).X (fieldQuad hG (V ι x)) then ntr (f (e x) c * K ι (fieldQuad hG (V ι x)) (f (e x)) c) else 0 := by
  have hterm : ∀ ι x, ‖if Admissible hD RW 𝔔 (ω ι).X (fieldQuad hG (V ι x)) then ntr (f (e x) c * K ι (fieldQuad hG (V ι x)) (f (e x)) c) else 0‖ ≤
      (if cm c ∈ enl (ω ι).first.1 ((ω ι).first.2 + 4) then b ι else 0) * (‖f (e x) c‖ * ∑ c', ‖f (e x) c'‖) := fun ι x => by
    have hb0 := h.b_nonneg ι
    split_ifs with h1 h2 h2
    · refine (norm_ntr_le_mul _ _).trans ((mul_le_mul_of_nonneg_left (h.norm_apply_le hRM ι h1 (f (e x)) c) (norm_nonneg _)).trans ?_)
      rw [termSize, ite_eq_left h2, ← mul_assoc, mul_comm ‖f (e x) c‖, mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_le_sum fun c' _ => ?_) (norm_nonneg _)) hb0
      refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hδ ?_)))
      exact (S.dF_nonneg _ _).trans (dF_le_dist (ω ι) _ _)
    · refine (norm_ntr_le_mul _ _).trans ((mul_le_mul_of_nonneg_left (h.norm_apply_le hRM ι h1 (f (e x)) c) (norm_nonneg _)).trans_eq ?_)
      rw [termSize, ite_eq_right h2, mul_zero, zero_mul]
    · rw [norm_zero]
      exact mul_nonneg hb0 (mul_nonneg (norm_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _))
    · rw [norm_zero, zero_mul]
  have hsum := (h.tsum_bound_le hsep (cm c)).1
  refine measurable_tsum_of_le (fun ι => ?_) hsum hterm fun x => Summable.of_norm_bounded (hsum.mul_right _) fun ι => hterm ι x
  have hop : IsOpen {p : GField G (SequenceAverages.N0 S) × E | Admissible hD RW 𝔔 (ω ι).X (fieldQuad hG p.1)} :=
    (isOpen_admissible_fieldQuad hG hr hloc (ω ι).X).preimage continuous_fst
  have hco : ContinuousOn (fun p : GField G (SequenceAverages.N0 S) × E => ntr (f p.2 c * K ι (fieldQuad hG p.1) (f p.2) c))
      {p | Admissible hD RW 𝔔 (ω ι).X (fieldQuad hG p.1)} := fun p hp => by
    have h1 := h.continuousAt_fieldQuad hG hr hloc ι c hp (f p.2)
    have h2 : ContinuousAt (fun q : GField G (SequenceAverages.N0 S) × E => (q.1, f q.2)) p :=
      continuousAt_fst.prodMk (hf.continuousAt.comp (f := Prod.snd) continuousAt_snd)
    have h3 := ContinuousAt.comp (f := fun q : GField G (SequenceAverages.N0 S) × E => (q.1, f q.2)) (x := p) h1 h2
    have h4 : ContinuousAt (fun q : GField G (SequenceAverages.N0 S) × E => f q.2 c) p :=
      ((continuous_apply c).comp (hf.comp continuous_snd)).continuousAt
    exact ((ntrL : Mat →L[ℂ] ℂ).continuous.continuousAt.comp (h4.mul h3)).continuousWithinAt
  have h5 : Measurable fun p : GField G (SequenceAverages.N0 S) × E =>
      if Admissible hD RW 𝔔 (ω ι).X (fieldQuad hG p.1) then ntr (f p.2 c * K ι (fieldQuad hG p.1) (f p.2) c) else 0 :=
    hco.measurable_piecewise (g := fun _ => (0 : ℂ)) continuousOn_const hop.measurableSet
  exact h5.comp ((hV ι).prodMk he)

end CoreLean.WalkFamilies

end
