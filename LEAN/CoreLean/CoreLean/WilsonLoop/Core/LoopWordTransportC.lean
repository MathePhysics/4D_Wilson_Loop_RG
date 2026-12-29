module

public import CoreLean.WilsonLoop.Core.LoopWordDeriv
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Function.StronglyMeasurable.Pi
public import CoreLean.WilsonLoop.Lattice.ComplexTransport

/-!
# The words of the loops at the complexified transports, and their integrals

In the large-field step of [WL] (`sec:large-field-step`) the tensors of `lem:tensor-size` and
`lem:tensor-members`, and the insertions of the atoms of `prop:old-regions`(iii), are formed from
the words of the loops at the transports `π_c(𝐔(γ))` of the complexified configurations
`𝐔 = e^{iηH(s,t)}e^{iηa'}U`, and integrated over fields; they must be holomorphic in the complex
parameters.  This file reads the holomorphy of the words and of their integrals
(`Core/LoopWordDeriv.lean`) at these transports.

The transports are those of `Lattice/ComplexTransport.lean`: for a continuous unitary
representation `π`, irreducible or not, a gauge field `V` with values in `G` and an ordered list of
moves `B¹, …, Bᵐ` (`1`-forms with values in `𝔤^c`), the transport of `π` at `e^{iB¹}⋯e^{iBᵐ}V`
along a path, `CoreLean.WilsonLoop.UnitaryRep.transportC`; the loops of an ensemble carry
irreducible representations `π_c`, read as `π_c.toUnitaryRep`.  Here the gauge
field and the moves depend on a point `x` of a measure space (in [WL] the fields integrated over),
and the moves on a complex parameter `z` (in [WL] `(s, t)` and the outer fields): [WL]'s
configuration is the list `[ηH(s,t), ηa']` over `U`.

## Main statements

* `CoreLean.WilsonLoop.UnitaryRep.aestronglyMeasurable_transportC`: the transport at a measurable
  gauge field and measurable moves is measurable.
* `CoreLean.WilsonLoop.differentiableOn_familyLoopsWord_transportC`: the word at the transports of
  moves holomorphic in `z` is holomorphic in `z`.
* `CoreLean.WilsonLoop.differentiableOn_integral_familyLoopsWord_transportC_of_dominated`,
  `CoreLean.WilsonLoop.analyticOnNhd_integral_familyLoopsWord_transportC_of_dominated`: for moves
  holomorphic in `z` with values in `𝔤^c`, bounded locally uniformly in `z` by `g(x)`, and
  insertions holomorphic in `z` and bounded by `C_a(x)`, with `e^{L g} Π_a C_a` integrable for the
  exponent `L` of the bound on the transports, the integral of the word is holomorphic and
  analytic in `z`.
* `CoreLean.WilsonLoop.differentiableOn_integral_familyLoopsWord_transportC_of_bounded_moves`,
  `CoreLean.WilsonLoop.analyticOnNhd_integral_familyLoopsWord_transportC_of_bounded_moves`: the case
  of moves bounded by a constant near each point, where only `Π_a C_a` need be integrable.
* `CoreLean.WilsonLoop.differentiableOn_integral_familyLoopsWord_transportC`,
  `CoreLean.WilsonLoop.analyticOnNhd_integral_familyLoopsWord_transportC`: the case of constant
  bounds over a finite measure.

## Implementation notes

The bound on the transports which the integral lemmas need comes from the bound
`‖π_c(𝐔(γ))‖ ≤ e^{2c_π (Σ_j ‖Bʲ‖)|γ|}`
(`CoreLean.WilsonLoop.UnitaryRep.norm_transportC_le_sum_norm`).

The measure is fixed.  The source's integrals over the fluctuation fields have Gaussian or
Lebesgue densities depending on the parameter (through the potentials and the mean), and
cut-offs; both are folded into the insertions `Y`.  The dominated lemmas then apply directly (the
moves grow linearly in the field, and the Gaussian factor makes `e^{L g}` integrable); with the
cut-offs restricting the fields to a bounded set, so do the lemmas with constant bounds.

## References

* [WL] `lem:tensor-size`, `lem:tensor-members`, `prop:old-regions`(iii), and the analyticity part
  of the proof of `lem:new-insertions`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

open scoped TensorProduct Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N m : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### Measurability of the transports -/

namespace UnitaryRep

variable {d : ℕ} (π : UnitaryRep G d) (hG : G.LieInput) {X : Type*} [MeasurableSpace X]
  {μ : Measure X}

/-- **The transport at a measurable gauge field and measurable moves is measurable**: for
`x ↦ V x` and moves `x ↦ Bʲ x` almost everywhere strongly measurable, so is
`x ↦ π_c((e^{iB¹(x)}⋯e^{iBᵐ(x)}V(x))(γ))`, the transport being continuous in the field and the
moves jointly (`CoreLean.WilsonLoop.UnitaryRep.continuous_transportC`). -/
theorem aestronglyMeasurable_transportC {V : X → GField G m} (hV : AEStronglyMeasurable V μ)
    {Bs : List (X → Fin 4 → Site m → Mat)} (hBs : ∀ B ∈ Bs, AEStronglyMeasurable B μ)
    (γ : List (Bond m)) :
    AEStronglyMeasurable (fun x ↦ π.transportC hG (V x) (Bs.map (· x)) γ) μ := by
  have hB : AEStronglyMeasurable (fun x (j : Fin Bs.length) ↦ Bs[(j : ℕ)] x) μ :=
    AEStronglyMeasurable.of_eval fun j ↦ hBs _ (List.getElem_mem _)
  have := (π.continuous_transportC hG (m := Bs.length) γ).comp_aestronglyMeasurable (hV.prodMk hB)
  simp_rw [← List.ofFn_getElem_eq_map]
  exact this

end UnitaryRep

/-! ### The words at the complexified transports -/

variable [NeZero m] (hG : G.LieInput) {κ : Type*} [Fintype κ] [DecidableEq κ] {d : κ → ℕ}
  (π : ∀ c, UnitaryRep G (d c))
  {k : κ → ℕ} {α : Type*} {b : α → Finset (Σ c, Fin (k c))} {𝔐 : Finset α}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **The word at the transports of holomorphic moves is holomorphic** ([WL] `lem:tensor-size`,
`lem:tensor-members`: the tensor `Φ(s, t)` is analytic in `(s, t)`): for paths `γ_{c,j}`, moves
`z ↦ Bʲ(z)` holomorphic on `s` and insertions `z ↦ Y(z)` holomorphic on `s`, the word
`w_{π_c(𝐔_z(γ_{c,j}))}(Y(z))` at `𝐔_z = e^{iB¹(z)}⋯e^{iBᵐ(z)}V` is holomorphic on `s`. -/
theorem differentiableOn_familyLoopsWord_transportC
    (τ : ∀ c, Matrix (Fin (d c)) (Fin (d c)) ℂ →L[ℂ] ℂ) (V : GField G m)
    (γ : ∀ c, Fin (k c + 1) → List (Bond m)) {Bs : List (F → Fin 4 → Site m → Mat)} {s : Set F}
    (hBs : ∀ B ∈ Bs, DifferentiableOn ℂ B s)
    {Y : F → ∀ a : 𝔐, ⨂[ℂ] p : b a, Matrix (Fin (d p.1.1)) (Fin (d p.1.1)) ℂ}
    (hY : DifferentiableOn ℂ Y s) :
    DifferentiableOn ℂ (fun z ↦ familyLoopsWord τ
      (fun c j ↦ (π c).transportC hG V (Bs.map (· z)) (γ c j)) b 𝔐 (Y z)) s :=
  DifferentiableOn.familyLoopsWord_apply (differentiableOn_pi.2 fun c ↦ differentiableOn_pi.2
    fun j ↦ (π c).differentiableOn_transportC_comp hG V (γ c j) hBs) τ hY

variable [FiniteDimensional ℂ F] {X : Type*} [MeasurableSpace X] {μ : Measure X} {U : Set F}

omit [FiniteDimensional ℂ F] in
/-- **The integral of the word at the transports of holomorphic moves is holomorphic, under a
dominating function** ([WL] `prop:old-regions`(iii) and the analyticity part of the proof of
`lem:new-insertions`: the insertions made at the step, integrals over the fields of words at the
transports of the configurations `e^{iηH(s,t)}e^{iηa'}U`, are holomorphic).  Let `V x` be a gauge
field and `Bʲ(z, x)` moves depending on a point `x` of a measure space, measurable in `x`,
holomorphic in `z` on the open set `U` and with values in `𝔤^c`, and `Y(z, x)` insertions,
measurable in `x` and holomorphic in `z` on `U`.  Suppose that near each point of `U`,
`‖Bʲ(z, x)‖ ≤ g(x)` and `‖Y_a(z, x)‖ ≤ C_a(x)` with `e^{L g(x)} Π_a C_a(x)` integrable, where
`L = 2|Bs| Σ_c c_{π_c} Σ_j |γ_{c,j}|` is the exponent of the bound
`‖π_c(𝐔(γ))‖ ≤ e^{2c_π (Σ_j ‖Bʲ‖)|γ|}`
(`CoreLean.WilsonLoop.UnitaryRep.norm_transportC_le_sum_norm`) summed over the transports of the
word.  Then `z ↦ ∫ w(z, x) dμ(x)` is holomorphic on `U`, `w(z, x)` the word at the transports
`π_c((e^{iB¹(z,x)}⋯e^{iBᵐ(z,x)}V(x))(γ_{c,j}))`.

The source's integrals fit these hypotheses directly, with the Gaussian or Lebesgue densities
depending on the parameter (through the potentials and the mean) and the cut-offs folded into the
insertions `Y`: the moves are linear in the fluctuation field `x`, so `g` grows linearly and a
Gaussian density makes `e^{L g} Π_a C_a` integrable.  With the cut-offs restricting `x` to a
bounded set, constant bounds over a finite measure suffice
(`CoreLean.WilsonLoop.differentiableOn_integral_familyLoopsWord_transportC`). -/
theorem differentiableOn_integral_familyLoopsWord_transportC_of_dominated
    (τ : ∀ c, Matrix (Fin (d c)) (Fin (d c)) ℂ →L[ℂ] ℂ) (hU : IsOpen U)
    (γ : ∀ c, Fin (k c + 1) → List (Bond m)) {V : X → GField G m}
    (hV : AEStronglyMeasurable V μ) {Bs : List (F → X → Fin 4 → Site m → Mat)}
    (hBs_meas : ∀ z ∈ U, ∀ B ∈ Bs, AEStronglyMeasurable (B z) μ)
    (hBs_mem : ∀ᵐ x ∂μ, ∀ z ∈ U, ∀ B ∈ Bs, ∀ ν y, B z x ν y ∈ G.lieC)
    (hBs_diff : ∀ᵐ x ∂μ, ∀ B ∈ Bs, DifferentiableOn ℂ (B · x) U)
    {Y : F → X → ∀ a : 𝔐, ⨂[ℂ] p : b a, Matrix (Fin (d p.1.1)) (Fin (d p.1.1)) ℂ}
    (hY_meas : ∀ z ∈ U, AEStronglyMeasurable (Y z) μ)
    (hY_diff : ∀ᵐ x ∂μ, DifferentiableOn ℂ (Y · x) U)
    (h_bound : ∀ z ∈ U, ∃ s ∈ 𝓝 z, ∃ (g : X → ℝ) (C : X → 𝔐 → ℝ),
      Integrable (fun x ↦ Real.exp (2 * Bs.length *
        (∑ c, (π c).repConst * ∑ j, ((γ c j).length : ℝ)) * g x) * ∏ a, C x a) μ ∧
      ∀ᵐ x ∂μ, ∀ w ∈ s, (∀ B ∈ Bs, ‖B w x‖ ≤ g x) ∧ ∀ a, ‖Y w x a‖ ≤ C x a) :
    DifferentiableOn ℂ (fun z ↦ ∫ x, familyLoopsWord τ
      (fun c j ↦ (π c).transportC hG (V x) (Bs.map (· z x)) (γ c j)) b 𝔐 (Y z x) ∂μ) U := by
  refine differentiableOn_integral_familyLoopsWord_apply_of_dominated τ hU (fun z hz ↦ ?_) hY_meas
    (fun z hz ↦ ?_) ?_ hY_diff
  · -- measurability of the transports in `x`
    refine AEStronglyMeasurable.of_eval fun c ↦ AEStronglyMeasurable.of_eval fun j ↦ ?_
    simpa [Function.comp_def] using (π c).aestronglyMeasurable_transportC hG hV
      (Bs := Bs.map fun B x ↦ B z x) (by simpa using hBs_meas z hz) (γ c j)
  · -- the bounds, from those on the moves
    obtain ⟨s, hs, g, C, hgC, h⟩ := h_bound z hz
    refine ⟨s ∩ U, inter_mem hs (hU.mem_nhds hz),
      fun x c j ↦ Real.exp (2 * (π c).repConst * (Bs.length * g x) * (γ c j).length), C,
      hgC.congr (Eventually.of_forall fun x ↦ ?_), ?_⟩
    · simp only [← Real.exp_sum, Finset.mul_sum, Finset.sum_mul]
      congr 2
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    filter_upwards [h, hBs_mem] with x hx hxmem w ⟨hws, hwU⟩
    refine ⟨fun c j ↦ ?_, (hx w hws).2⟩
    have hmem : ∀ B ∈ Bs.map (· w x), ∀ ν y, B ν y ∈ G.lieC := by
      simpa using fun B hB ↦ hxmem w hwU B hB
    refine ((π c).norm_transportC_le_sum_norm hG (V x) hmem (γ c j)).trans
      (Real.exp_le_exp.2 ?_)
    gcongr
    · exact mul_nonneg zero_le_two (π c).repConst_nonneg
    · have := List.sum_le_length_nsmul ((Bs.map (· w x)).map fun B ↦ ‖B‖) (g x) fun r hr ↦ by
        obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hr
        obtain ⟨B', hB', rfl⟩ := List.mem_map.1 hB
        exact (hx w hws).1 B' hB'
      simpa using this
  · -- holomorphy of the transports in `z`
    filter_upwards [hBs_diff] with x hx
    refine differentiableOn_pi.2 fun c ↦ differentiableOn_pi.2 fun j ↦ ?_
    simpa [Function.comp_def] using (π c).differentiableOn_transportC_comp hG (V x) (γ c j)
      (Bs := Bs.map fun B z ↦ B z x) (by simpa using hx)

/-- **The integral of the word at the transports of holomorphic moves is analytic, under a
dominating function**, under the hypotheses of
`CoreLean.WilsonLoop.differentiableOn_integral_familyLoopsWord_transportC_of_dominated`. -/
theorem analyticOnNhd_integral_familyLoopsWord_transportC_of_dominated
    (τ : ∀ c, Matrix (Fin (d c)) (Fin (d c)) ℂ →L[ℂ] ℂ) (hU : IsOpen U)
    (γ : ∀ c, Fin (k c + 1) → List (Bond m)) {V : X → GField G m}
    (hV : AEStronglyMeasurable V μ) {Bs : List (F → X → Fin 4 → Site m → Mat)}
    (hBs_meas : ∀ z ∈ U, ∀ B ∈ Bs, AEStronglyMeasurable (B z) μ)
    (hBs_mem : ∀ᵐ x ∂μ, ∀ z ∈ U, ∀ B ∈ Bs, ∀ ν y, B z x ν y ∈ G.lieC)
    (hBs_diff : ∀ᵐ x ∂μ, ∀ B ∈ Bs, DifferentiableOn ℂ (B · x) U)
    {Y : F → X → ∀ a : 𝔐, ⨂[ℂ] p : b a, Matrix (Fin (d p.1.1)) (Fin (d p.1.1)) ℂ}
    (hY_meas : ∀ z ∈ U, AEStronglyMeasurable (Y z) μ)
    (hY_diff : ∀ᵐ x ∂μ, DifferentiableOn ℂ (Y · x) U)
    (h_bound : ∀ z ∈ U, ∃ s ∈ 𝓝 z, ∃ (g : X → ℝ) (C : X → 𝔐 → ℝ),
      Integrable (fun x ↦ Real.exp (2 * Bs.length *
        (∑ c, (π c).repConst * ∑ j, ((γ c j).length : ℝ)) * g x) * ∏ a, C x a) μ ∧
      ∀ᵐ x ∂μ, ∀ w ∈ s, (∀ B ∈ Bs, ‖B w x‖ ≤ g x) ∧ ∀ a, ‖Y w x a‖ ≤ C x a) :
    AnalyticOnNhd ℂ (fun z ↦ ∫ x, familyLoopsWord τ
      (fun c j ↦ (π c).transportC hG (V x) (Bs.map (· z x)) (γ c j)) b 𝔐 (Y z x) ∂μ) U :=
  (differentiableOn_integral_familyLoopsWord_transportC_of_dominated hG π τ hU γ hV hBs_meas
    hBs_mem hBs_diff hY_meas hY_diff h_bound).analyticOnNhd_of_finiteDimensional hU

omit [FiniteDimensional ℂ F] in
/-- **The integral of the word at the transports of locally bounded moves is holomorphic**: under
the hypotheses of
`CoreLean.WilsonLoop.differentiableOn_integral_familyLoopsWord_transportC_of_dominated` with the
moves bounded by a constant `M` near each point of `U`, uniformly in `x`, only the bounds `C_a(x)`
of the insertions need `Π_a C_a` integrable.  This is the case of moves which a cut-off,
or the domain of holomorphy of a field, keeps bounded. -/
theorem differentiableOn_integral_familyLoopsWord_transportC_of_bounded_moves
    (τ : ∀ c, Matrix (Fin (d c)) (Fin (d c)) ℂ →L[ℂ] ℂ) (hU : IsOpen U)
    (γ : ∀ c, Fin (k c + 1) → List (Bond m)) {V : X → GField G m}
    (hV : AEStronglyMeasurable V μ) {Bs : List (F → X → Fin 4 → Site m → Mat)}
    (hBs_meas : ∀ z ∈ U, ∀ B ∈ Bs, AEStronglyMeasurable (B z) μ)
    (hBs_mem : ∀ᵐ x ∂μ, ∀ z ∈ U, ∀ B ∈ Bs, ∀ ν y, B z x ν y ∈ G.lieC)
    (hBs_diff : ∀ᵐ x ∂μ, ∀ B ∈ Bs, DifferentiableOn ℂ (B · x) U)
    {Y : F → X → ∀ a : 𝔐, ⨂[ℂ] p : b a, Matrix (Fin (d p.1.1)) (Fin (d p.1.1)) ℂ}
    (hY_meas : ∀ z ∈ U, AEStronglyMeasurable (Y z) μ)
    (hY_diff : ∀ᵐ x ∂μ, DifferentiableOn ℂ (Y · x) U)
    (h_bound : ∀ z ∈ U, ∃ s ∈ 𝓝 z, ∃ (M : ℝ) (C : X → 𝔐 → ℝ),
      Integrable (fun x ↦ ∏ a, C x a) μ ∧
      ∀ᵐ x ∂μ, ∀ w ∈ s, (∀ B ∈ Bs, ‖B w x‖ ≤ M) ∧ ∀ a, ‖Y w x a‖ ≤ C x a) :
    DifferentiableOn ℂ (fun z ↦ ∫ x, familyLoopsWord τ
      (fun c j ↦ (π c).transportC hG (V x) (Bs.map (· z x)) (γ c j)) b 𝔐 (Y z x) ∂μ) U :=
  differentiableOn_integral_familyLoopsWord_transportC_of_dominated hG π τ hU γ hV hBs_meas
    hBs_mem hBs_diff hY_meas hY_diff fun z hz ↦ by
      obtain ⟨s, hs, M, C, hC, h⟩ := h_bound z hz
      exact ⟨s, hs, fun _ ↦ M, C, hC.const_mul _, h⟩

/-- **The integral of the word at the transports of locally bounded moves is analytic**, under the
hypotheses of
`CoreLean.WilsonLoop.differentiableOn_integral_familyLoopsWord_transportC_of_bounded_moves`. -/
theorem analyticOnNhd_integral_familyLoopsWord_transportC_of_bounded_moves
    (τ : ∀ c, Matrix (Fin (d c)) (Fin (d c)) ℂ →L[ℂ] ℂ) (hU : IsOpen U)
    (γ : ∀ c, Fin (k c + 1) → List (Bond m)) {V : X → GField G m}
    (hV : AEStronglyMeasurable V μ) {Bs : List (F → X → Fin 4 → Site m → Mat)}
    (hBs_meas : ∀ z ∈ U, ∀ B ∈ Bs, AEStronglyMeasurable (B z) μ)
    (hBs_mem : ∀ᵐ x ∂μ, ∀ z ∈ U, ∀ B ∈ Bs, ∀ ν y, B z x ν y ∈ G.lieC)
    (hBs_diff : ∀ᵐ x ∂μ, ∀ B ∈ Bs, DifferentiableOn ℂ (B · x) U)
    {Y : F → X → ∀ a : 𝔐, ⨂[ℂ] p : b a, Matrix (Fin (d p.1.1)) (Fin (d p.1.1)) ℂ}
    (hY_meas : ∀ z ∈ U, AEStronglyMeasurable (Y z) μ)
    (hY_diff : ∀ᵐ x ∂μ, DifferentiableOn ℂ (Y · x) U)
    (h_bound : ∀ z ∈ U, ∃ s ∈ 𝓝 z, ∃ (M : ℝ) (C : X → 𝔐 → ℝ),
      Integrable (fun x ↦ ∏ a, C x a) μ ∧
      ∀ᵐ x ∂μ, ∀ w ∈ s, (∀ B ∈ Bs, ‖B w x‖ ≤ M) ∧ ∀ a, ‖Y w x a‖ ≤ C x a) :
    AnalyticOnNhd ℂ (fun z ↦ ∫ x, familyLoopsWord τ
      (fun c j ↦ (π c).transportC hG (V x) (Bs.map (· z x)) (γ c j)) b 𝔐 (Y z x) ∂μ) U :=
  (differentiableOn_integral_familyLoopsWord_transportC_of_bounded_moves hG π τ hU γ hV hBs_meas
    hBs_mem hBs_diff hY_meas hY_diff h_bound).analyticOnNhd_of_finiteDimensional hU

variable [IsFiniteMeasure μ]

omit [FiniteDimensional ℂ F] in
/-- **The integral of the word at the transports of holomorphic moves is holomorphic, over a
finite measure** ([WL] `prop:old-regions`(iii), `lem:new-insertions`, with the cut-offs restricting
the fields to a bounded set): for a gauge field `V x` and moves `Bʲ(z, x)` depending on a point `x`
of a finite measure space, measurable in `x`, holomorphic in `z` on the open set `U`, with values in
`𝔤^c` and bounded uniformly in `x` and locally uniformly in `z`, and for insertions `Y(z, x)` with
the same properties, `z ↦ ∫ w(z, x) dμ(x)` is holomorphic on `U`, `w(z, x)` the word at the
transports `π_c((e^{iB¹(z,x)}⋯e^{iBᵐ(z,x)}V(x))(γ_{c,j}))`.  The case of constant bounds of
`CoreLean.WilsonLoop.differentiableOn_integral_familyLoopsWord_transportC_of_bounded_moves`. -/
theorem differentiableOn_integral_familyLoopsWord_transportC
    (τ : ∀ c, Matrix (Fin (d c)) (Fin (d c)) ℂ →L[ℂ] ℂ) (hU : IsOpen U)
    (γ : ∀ c, Fin (k c + 1) → List (Bond m)) {V : X → GField G m}
    (hV : AEStronglyMeasurable V μ) {Bs : List (F → X → Fin 4 → Site m → Mat)}
    (hBs_meas : ∀ z ∈ U, ∀ B ∈ Bs, AEStronglyMeasurable (B z) μ)
    (hBs_mem : ∀ᵐ x ∂μ, ∀ z ∈ U, ∀ B ∈ Bs, ∀ ν y, B z x ν y ∈ G.lieC)
    (hBs_bound : ∀ z ∈ U, ∃ s ∈ 𝓝 z, ∃ M : ℝ, ∀ᵐ x ∂μ, ∀ w ∈ s, ∀ B ∈ Bs, ‖B w x‖ ≤ M)
    (hBs_diff : ∀ᵐ x ∂μ, ∀ B ∈ Bs, DifferentiableOn ℂ (B · x) U)
    {Y : F → X → ∀ a : 𝔐, ⨂[ℂ] p : b a, Matrix (Fin (d p.1.1)) (Fin (d p.1.1)) ℂ}
    (hY_meas : ∀ z ∈ U, AEStronglyMeasurable (Y z) μ)
    (hY_bound : ∀ z ∈ U, ∃ s ∈ 𝓝 z, ∃ C : 𝔐 → ℝ, ∀ᵐ x ∂μ, ∀ w ∈ s, ∀ a, ‖Y w x a‖ ≤ C a)
    (hY_diff : ∀ᵐ x ∂μ, DifferentiableOn ℂ (Y · x) U) :
    DifferentiableOn ℂ (fun z ↦ ∫ x, familyLoopsWord τ
      (fun c j ↦ (π c).transportC hG (V x) (Bs.map (· z x)) (γ c j)) b 𝔐 (Y z x) ∂μ) U :=
  differentiableOn_integral_familyLoopsWord_transportC_of_bounded_moves hG π τ hU γ hV hBs_meas
    hBs_mem hBs_diff hY_meas hY_diff fun z hz ↦ by
      obtain ⟨s, hs, M, hM⟩ := hBs_bound z hz
      obtain ⟨s', hs', C, hC⟩ := hY_bound z hz
      exact ⟨s ∩ s', inter_mem hs hs', M, fun _ ↦ C, integrable_const _,
        (hM.and hC).mono fun x h w hw ↦ ⟨h.1 w hw.1, h.2 w hw.2⟩⟩

/-- **The integral of the word at the transports of holomorphic moves is analytic**, under the
hypotheses of `CoreLean.WilsonLoop.differentiableOn_integral_familyLoopsWord_transportC`. -/
theorem analyticOnNhd_integral_familyLoopsWord_transportC
    (τ : ∀ c, Matrix (Fin (d c)) (Fin (d c)) ℂ →L[ℂ] ℂ) (hU : IsOpen U)
    (γ : ∀ c, Fin (k c + 1) → List (Bond m)) {V : X → GField G m}
    (hV : AEStronglyMeasurable V μ) {Bs : List (F → X → Fin 4 → Site m → Mat)}
    (hBs_meas : ∀ z ∈ U, ∀ B ∈ Bs, AEStronglyMeasurable (B z) μ)
    (hBs_mem : ∀ᵐ x ∂μ, ∀ z ∈ U, ∀ B ∈ Bs, ∀ ν y, B z x ν y ∈ G.lieC)
    (hBs_bound : ∀ z ∈ U, ∃ s ∈ 𝓝 z, ∃ M : ℝ, ∀ᵐ x ∂μ, ∀ w ∈ s, ∀ B ∈ Bs, ‖B w x‖ ≤ M)
    (hBs_diff : ∀ᵐ x ∂μ, ∀ B ∈ Bs, DifferentiableOn ℂ (B · x) U)
    {Y : F → X → ∀ a : 𝔐, ⨂[ℂ] p : b a, Matrix (Fin (d p.1.1)) (Fin (d p.1.1)) ℂ}
    (hY_meas : ∀ z ∈ U, AEStronglyMeasurable (Y z) μ)
    (hY_bound : ∀ z ∈ U, ∃ s ∈ 𝓝 z, ∃ C : 𝔐 → ℝ, ∀ᵐ x ∂μ, ∀ w ∈ s, ∀ a, ‖Y w x a‖ ≤ C a)
    (hY_diff : ∀ᵐ x ∂μ, DifferentiableOn ℂ (Y · x) U) :
    AnalyticOnNhd ℂ (fun z ↦ ∫ x, familyLoopsWord τ
      (fun c j ↦ (π c).transportC hG (V x) (Bs.map (· z x)) (γ c j)) b 𝔐 (Y z x) ∂μ) U :=
  (differentiableOn_integral_familyLoopsWord_transportC hG π τ hU γ hV hBs_meas hBs_mem hBs_bound
    hBs_diff hY_meas hY_bound hY_diff).analyticOnNhd_of_finiteDimensional hU

end CoreLean.WilsonLoop
