module

public import CoreLean.WilsonLoop.Core.LocalisationField
public import CoreLean.WilsonLoop.Core.LoopWordIrrep
public import CoreLean.WilsonLoop.Core.LoopWordTransportC
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Function.StronglyMeasurable.ContinuousOn

/-!
# The words of the loops of an ensemble at the configurations of the localisation expansion

In the localisation expansion of [WL] (`sec:localisation-expansion`) the words of the dressed loop
are evaluated at the configurations `e^{iη𝐇(s, B')}e^{iηa'}U`: the background `U`, moved by the
complex part `a'` of a point of the space of the step (`lem:tensor-size`, `lem:tensor-members`) and
by the field `𝐇(s, B')` of the localisation parameters (`CoreLean.WilsonLoop.LocalisationField`).
The transports along the arcs of the loops outside the intervals are then the transports
`π_c((e^{iη𝐇(s,B')}e^{iηa'}U)(J))` of `Lattice/ComplexTransport.lean` with the two moves
`[η𝐇(s, B'), ηa']`.

This file defines these transports along the arcs, and proves the two analyticity statements of
[WL] which they enter:

* the tensor `Φ(s, t)` of the proof of `lem:tensor-size`, formed from these transports, is analytic
  in the parameters, the field `B'` and the complex part `a'` on the polydisc of the field `𝐇`;
* the integral over the fields of a word at these transports and at holomorphic insertions is
  holomorphic in a complex parameter on which `s`, `B'` and `a'` depend holomorphically
  (`prop:old-regions`(iii), where the outer field enters the tensors through `B'`, and, in the
  proof of `lem:new-insertions`, the dependence through `B'` and `a'` with `𝐇` fixed).

## Main definitions

* `CoreLean.WilsonLoop.Ensemble.arcTransportC`: the transports `π_c((e^{iB¹}⋯e^{iBᵐ}V)(J))` along
  the arcs `J` of the loops outside the intervals, the transports of the splittings
  (`ArcSplitting.arcTransport`) at the transports along the bonds.

## Main statements

* `CoreLean.WilsonLoop.Ensemble.arcTransportC_nil`: without moves they are the transports
  `π_c(V(J))` of `CoreLean.WilsonLoop.Ensemble.arcTransport`.
* `CoreLean.WilsonLoop.Ensemble.differentiableOn_arcTransportC_comp`: they are holomorphic in
  holomorphic families of moves.
* `CoreLean.WilsonLoop.Ensemble.analyticOnNhd_arcTransportC_localisation`: the transports at
  `e^{iη𝐇(s, B')}e^{iηa'}V` are analytic in `(s, B', a')` on the polydisc of `𝐇`.
* `CoreLean.WilsonLoop.Ensemble.differentiableOn_integral_familyLoopsWord_arcTransportC`,
  `CoreLean.WilsonLoop.Ensemble.analyticOnNhd_integral_familyLoopsWord_arcTransportC`: the integral
  of a word at these transports is holomorphic, resp. analytic, in the parameter.

## Implementation notes

* On the polydisc of `𝐇` the moves are bounded uniformly, `‖η𝐇(s, B')‖ ≤ |η|C_𝐇ε`
  (`CoreLean.WilsonLoop.LocalisationField.norm_toFun_le`), so that the transports are bounded
  uniformly in the fields, and only the insertions need a dominating function: the integral
  lemma (`differentiableOn_integral_familyLoopsWord_transportC_of_bounded_moves`) asks `Π_a C_a`
  integrable for bounds `‖Y_a‖ ≤ C_a(x)`.  In [WL] the Gaussian or
  Lebesgue densities of the inner integral, which depend on the outer field, and its cut-offs are
  folded into the insertions `Y`; on the support of the cut-offs `|B'| ≤ 2b_k` lies in the polydisc.
* The background `V(x)` may depend on the point `x` of the measure space; in [WL] it is the fixed
  background `U_{k+1}` of the inner integral.
* The field `B'` lives on a lattice `Site m` of its own, the lattice `T^{(k)}` of the step in
  [WL], while the background, the moves `η𝐇(s, B')`, `ηa'` and the loops live on the fine lattice
  `Site (r * n)` (`LocalisationField`).
* In the proof of `lem:new-insertions` the field `𝐇(s, B')` is formed at the pair `(U, J)`, which
  moves with the parameter, and so does the configuration.  Here `𝐇` and the background are fixed
  in the parameter, so that only the dependence through `B'` and `a'` is covered; a field `𝐇`
  depending holomorphically on the pair is owed, with the instance of `LocalisationField` for
  `k ≥ 1`.

## References

* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), Section `sec:localisation-expansion`,
  `lem:tensor-size`, `lem:tensor-members`, `lem:new-insertions`, `prop:old-regions`(iii).
-/

@[expose] public section

open Filter MeasureTheory Set Topology

open scoped TensorProduct Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

namespace Ensemble

variable {N n r : ℕ} {G : GaugeGroup N} (hG : G.LieInput) (E : Ensemble n G)
  {k : Fin E.loops.length → ℕ} (S : ∀ c, ArcSplitting (refinePath r (E.loops[c]'c.2).1.bonds) (k c))

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The transports along the arcs at a complexified configuration** ([WL]
`sec:localisation-expansion` and the proof of `lem:tensor-size`): for a splitting `S c` of each
loop and moves `B¹, …, Bᵐ`, the matrices `π_c((e^{iB¹}⋯e^{iBᵐ}V)(J))` of the representation of the
loop along its arcs `J = (S c).arc j` outside the intervals: the transports of the splitting
(`ArcSplitting.arcTransport`) at the transports along the bonds
(`CoreLean.WilsonLoop.UnitaryRep.bondTransportC` of `π_c.toUnitaryRep`), that is, the transports
along the arcs (`Ensemble.arcTransportC_apply`, `CoreLean.WilsonLoop.UnitaryRep.transportC`). -/
def arcTransportC (V : GField G (r * n)) (Bs : List (Fin 4 → Site (r * n) → Mat))
    (c : Fin E.loops.length) (j : Fin (k c + 1)) :
    Matrix (Fin E.loops[c].2.dim) (Fin E.loops[c].2.dim) ℂ :=
  (S c).arcTransport (E.loops[c].2.toUnitaryRep.bondTransportC hG V Bs) j

/-- The transports along the arcs at a complexified configuration are the transports
`UnitaryRep.transportC` along the arcs. -/
theorem arcTransportC_apply (V : GField G (r * n)) (Bs : List (Fin 4 → Site (r * n) → Mat))
    (c : Fin E.loops.length) (j : Fin (k c + 1)) :
    E.arcTransportC hG S V Bs c j =
      E.loops[c].2.toUnitaryRep.transportC hG V Bs ((S c).arc j) :=
  rfl

/-- **Without moves the transports along the arcs are those of the gauge field**,
`CoreLean.WilsonLoop.Ensemble.arcTransport` (`UnitaryRep.transportC_nil_left`). -/
@[simp]
theorem arcTransportC_nil [NeZero (r * n)] (V : GField G (r * n)) :
    E.arcTransportC hG S V [] = E.arcTransport S V := by
  funext c j
  exact E.loops[c].2.toUnitaryRep.transportC_nil_left hG V _

variable [NeZero (r * n)] {m : ℕ} [NeZero m] {ι : Type*} [Fintype ι]

/-- **The transports along the arcs are holomorphic in holomorphic families of moves**
(`UnitaryRep.differentiableOn_transportC_comp`). -/
theorem differentiableOn_arcTransportC_comp {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (V : GField G (r * n)) {Bs : List (Z → Fin 4 → Site (r * n) → Mat)} {t : Set Z}
    (hBs : ∀ B ∈ Bs, DifferentiableOn ℂ B t) (c : Fin E.loops.length) (j : Fin (k c + 1)) :
    DifferentiableOn ℂ (fun z ↦ E.arcTransportC hG S V (Bs.map (· z)) c j) t :=
  E.loops[c].2.toUnitaryRep.differentiableOn_transportC_comp hG V _ hBs

/-- **The transports along the arcs at `e^{iη𝐇(s, B')}e^{iηa'}V` are analytic** in the parameters
`s`, the field `B'` and the complex part `a'`, on the polydisc of the field `𝐇` ([WL] the proof of
`lem:tensor-size`, the transports being entire functions of the moves).  The source states that
`Φ` is analytic in `(s, t)`, with `𝐇_Y(s, Σ_Y t_Y 1_Y B')` in the tensors: this follows by
composition with the linear map `t ↦ Σ_Y t_Y 1_Y B'`, and the identification of the moves with
the `𝐇_Y` needs the locality (b), `LocalisationField.IsLocal`. -/
theorem analyticOnNhd_arcTransportC_localisation (H : LocalisationField G (r * n) m ι) (η : ℂ)
    (V : GField G (r * n)) (c : Fin E.loops.length) (j : Fin (k c + 1)) :
    AnalyticOnNhd ℂ (fun q : ((ι → ℂ) × (Fin 4 → Site m → Mat)) ×
        (Fin 4 → Site (r * n) → Mat) ↦
      E.arcTransportC hG S V [η • H q.1.1 q.1.2, η • q.2] c j) (H.domain ×ˢ univ) := by
  refine DifferentiableOn.analyticOnNhd_of_finiteDimensional ?_ (H.isOpen_domain.prod isOpen_univ)
  let Q := ((ι → ℂ) × (Fin 4 → Site m → Mat)) × (Fin 4 → Site (r * n) → Mat)
  have hH : DifferentiableOn ℂ (fun q : Q ↦ η • H q.1.1 q.1.2) (H.domain ×ˢ univ) :=
    (H.differentiableOn.comp differentiableOn_fst
      fun (q : Q) (hq : q ∈ H.domain ×ˢ univ) ↦ (mem_prod.1 hq).1).const_smul η
  have ha : DifferentiableOn ℂ (fun q : Q ↦ η • q.2) (H.domain ×ˢ univ) :=
    differentiableOn_snd.const_smul η
  simpa using E.differentiableOn_arcTransportC_comp hG S V
    (Bs := [fun q : Q ↦ η • H q.1.1 q.1.2, fun q : Q ↦ η • q.2]) (by simpa using ⟨hH, ha⟩) c j

/-! ### The integrals of the words at the configurations of the expansion -/

variable {α : Type*} {b : α → Finset (Σ c, Fin (k c))} {𝔐 : Finset α}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {X : Type*}
  [MeasurableSpace X]
  {μ : Measure X} {U : Set F}

omit [FiniteDimensional ℂ F] in
/-- **The integral of a word at the configurations of the localisation expansion is holomorphic**
([WL] `prop:old-regions`(iii): the outer field enters the tensors of the words through the field
`B'`, and the insertion of an atom, an integral over the fluctuation field, is holomorphic in it;
and, in the proof of `lem:new-insertions`, the dependence through `B'` and `a'` with `𝐇` fixed).
Let `𝐇` be a field of the localisation expansion and `η ∈ ℂ`, and let the parameters `s(z)`, the
field `B'(z, x)` and the complex part `a'(z)` depend holomorphically on `z` in the open set `U`,
with values in `𝔤^c` and `(s(z), B'(z, x))` in the polydisc of `𝐇`, for almost every point `x` of
the measure space.  For insertions `Y(z, x)` holomorphic in `z`, with `‖Y_a(z, x)‖ ≤ C_a(x)` near
each point of `U` and `Π_a C_a` integrable, the integral over `x` of the word at the transports
along the arcs of `e^{iη𝐇(s(z), B'(z,x))}e^{iηa'(z)}V(x)` is holomorphic on `U`. -/
theorem differentiableOn_integral_familyLoopsWord_arcTransportC
    (H : LocalisationField G (r * n) m ι) (η : ℂ) (hU : IsOpen U) {V : X → GField G (r * n)}
    (hV : AEStronglyMeasurable V μ) {s : F → ι → ℂ} (hs : DifferentiableOn ℂ s U)
    {B' : F → X → Fin 4 → Site m → Mat}
    (hB'_meas : ∀ z ∈ U, AEStronglyMeasurable (B' z) μ)
    (hB'_mem : ∀ᵐ x ∂μ, ∀ z ∈ U, ∀ ν y, B' z x ν y ∈ G.lieC)
    (hB'_diff : ∀ᵐ x ∂μ, DifferentiableOn ℂ (B' · x) U)
    (hB'_dom : ∀ᵐ x ∂μ, ∀ z ∈ U, (s z, B' z x) ∈ H.domain)
    {a' : F → Fin 4 → Site (r * n) → Mat} (ha'_mem : ∀ z ∈ U, ∀ ν y, a' z ν y ∈ G.lieC)
    (ha'_diff : DifferentiableOn ℂ a' U)
    {Y : F → X → ∀ a : 𝔐, ⨂[ℂ] p : b a,
      Matrix (Fin E.loops[p.1.1].2.dim) (Fin E.loops[p.1.1].2.dim) ℂ}
    (hY_meas : ∀ z ∈ U, AEStronglyMeasurable (Y z) μ)
    (hY_diff : ∀ᵐ x ∂μ, DifferentiableOn ℂ (Y · x) U)
    (hY_bound : ∀ z ∈ U, ∃ t ∈ 𝓝 z, ∃ C : X → 𝔐 → ℝ, Integrable (fun x ↦ ∏ a, C x a) μ ∧
      ∀ᵐ x ∂μ, ∀ w ∈ t, ∀ a, ‖Y w x a‖ ≤ C x a) :
    DifferentiableOn ℂ (fun z ↦ ∫ x, familyLoopsWord (fun _ ↦ ntrL)
      (E.arcTransportC hG S (V x) [η • H (s z) (B' z x), η • a' z]) b 𝔐 (Y z x) ∂μ) U := by
  let Bs : List (F → X → Fin 4 → Site (r * n) → Mat) :=
    [fun z x ↦ η • H (s z) (B' z x), fun z _ ↦ η • a' z]
  have hBs {P : (F → X → Fin 4 → Site (r * n) → Mat) → Prop} :
      (∀ B ∈ Bs, P B) ↔ P (fun z x ↦ η • H (s z) (B' z x)) ∧ P (fun z _ ↦ η • a' z) := by
    simp [Bs]
  -- the moves are measurable: `𝐇` is continuous on its polydisc
  have hmeas : ∀ z ∈ U, ∀ B ∈ Bs, AEStronglyMeasurable (B z) μ := fun z hz ↦
    hBs.2 ⟨(H.continuousOn_domain.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.prodMk (hB'_meas z hz))
      (hB'_dom.mono fun x hx ↦ hx z hz)).const_smul η, aestronglyMeasurable_const⟩
  -- the moves have values in `𝔤^c`
  have hmem : ∀ᵐ x ∂μ, ∀ z ∈ U, ∀ B ∈ Bs, ∀ ν y, B z x ν y ∈ G.lieC := by
    filter_upwards [hB'_mem, hB'_dom] with x hx hxd z hz
    have h := (H.mem_domain).1 (hxd z hz)
    exact hBs.2 ⟨fun ν y ↦ (G.lieCSubmodule hG).smul_mem η (H.mem_lieC _ _ h.1 h.2 (hx z hz) ν y),
      fun ν y ↦ (G.lieCSubmodule hG).smul_mem η (ha'_mem z hz ν y)⟩
  -- the moves are holomorphic
  have hdiff : ∀ᵐ x ∂μ, ∀ B ∈ Bs, DifferentiableOn ℂ (B · x) U := by
    filter_upwards [hB'_diff, hB'_dom] with x hx hxd
    exact hBs.2 ⟨(H.differentiableOn.comp (hs.prodMk hx) fun z hz ↦ hxd z hz).const_smul η,
      ha'_diff.const_smul η⟩
  -- the moves are bounded uniformly near each point, the insertions by `C`
  refine (differentiableOn_integral_familyLoopsWord_transportC_of_bounded_moves hG
    (fun c ↦ E.loops[c].2.toUnitaryRep) (fun _ ↦ ntrL) hU (fun c j ↦ (S c).arc j) hV hmeas hmem
    hdiff hY_meas
    hY_diff :) fun z hz ↦ ?_
  obtain ⟨t, ht, C, hC, hYC⟩ := hY_bound z hz
  have ha' : ∀ᶠ w in 𝓝 z, ‖a' w‖ < ‖a' z‖ + 1 :=
    (ha'_diff.continuousOn.continuousAt (hU.mem_nhds hz)).norm.eventually_lt_const (lt_add_one _)
  refine ⟨t ∩ {w | ‖a' w‖ < ‖a' z‖ + 1} ∩ U, inter_mem (inter_mem ht ha') (hU.mem_nhds hz),
    ‖η‖ * max (H.normConst * H.fieldRadius) (‖a' z‖ + 1), C, hC, ?_⟩
  filter_upwards [hYC, hB'_dom] with x hx hxd w ⟨⟨hwt, hwa⟩, hwU⟩
  refine ⟨hBs.2 ⟨?_, ?_⟩, hx w hwt⟩
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((H.norm_toFun_le (hxd w hwU)).trans (le_max_left _ _))
      (norm_nonneg _)
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hwa.le.trans (le_max_right _ _)) (norm_nonneg _)

/-- **The integral of a word at the configurations of the localisation expansion is analytic**,
under the hypotheses of
`CoreLean.WilsonLoop.Ensemble.differentiableOn_integral_familyLoopsWord_arcTransportC`
([WL] `prop:old-regions`(iii), and the dependence through `B'` and `a'` in the proof of
`lem:new-insertions`). -/
theorem analyticOnNhd_integral_familyLoopsWord_arcTransportC
    (H : LocalisationField G (r * n) m ι) (η : ℂ) (hU : IsOpen U) {V : X → GField G (r * n)}
    (hV : AEStronglyMeasurable V μ) {s : F → ι → ℂ} (hs : DifferentiableOn ℂ s U)
    {B' : F → X → Fin 4 → Site m → Mat}
    (hB'_meas : ∀ z ∈ U, AEStronglyMeasurable (B' z) μ)
    (hB'_mem : ∀ᵐ x ∂μ, ∀ z ∈ U, ∀ ν y, B' z x ν y ∈ G.lieC)
    (hB'_diff : ∀ᵐ x ∂μ, DifferentiableOn ℂ (B' · x) U)
    (hB'_dom : ∀ᵐ x ∂μ, ∀ z ∈ U, (s z, B' z x) ∈ H.domain)
    {a' : F → Fin 4 → Site (r * n) → Mat} (ha'_mem : ∀ z ∈ U, ∀ ν y, a' z ν y ∈ G.lieC)
    (ha'_diff : DifferentiableOn ℂ a' U)
    {Y : F → X → ∀ a : 𝔐, ⨂[ℂ] p : b a,
      Matrix (Fin E.loops[p.1.1].2.dim) (Fin E.loops[p.1.1].2.dim) ℂ}
    (hY_meas : ∀ z ∈ U, AEStronglyMeasurable (Y z) μ)
    (hY_diff : ∀ᵐ x ∂μ, DifferentiableOn ℂ (Y · x) U)
    (hY_bound : ∀ z ∈ U, ∃ t ∈ 𝓝 z, ∃ C : X → 𝔐 → ℝ, Integrable (fun x ↦ ∏ a, C x a) μ ∧
      ∀ᵐ x ∂μ, ∀ w ∈ t, ∀ a, ‖Y w x a‖ ≤ C x a) :
    AnalyticOnNhd ℂ (fun z ↦ ∫ x, familyLoopsWord (fun _ ↦ ntrL)
      (E.arcTransportC hG S (V x) [η • H (s z) (B' z x), η • a' z]) b 𝔐 (Y z x) ∂μ) U :=
  (E.differentiableOn_integral_familyLoopsWord_arcTransportC hG S H η hU hV hs hB'_meas hB'_mem
    hB'_diff hB'_dom ha'_mem ha'_diff hY_meas hY_diff hY_bound).analyticOnNhd_of_finiteDimensional
    hU

end Ensemble

end CoreLean.WilsonLoop
