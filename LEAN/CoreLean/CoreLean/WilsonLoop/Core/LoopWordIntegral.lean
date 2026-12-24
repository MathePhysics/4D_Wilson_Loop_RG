module

public import CoreLean.WilsonLoop.Core.LoopWordContinuity
public import CoreLean.WilsonLoop.Lattice.Glue
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

/-!
# Bounds and integrals of the words of the loops

The words of `Core/LoopWord.lean` are bounded uniformly on bounded sets of transports, and their
integrals over the fields exist and are bounded ([WL] `eq:pre-grouping`, where the words are
integrated over the fields with the soft interactions and the activities; the bound under the
integral is [WL] `lem:word-norm`).  The insertions need only be measurable, as some are in [WL]
`sec:large-field-step`.

## Main statements

* `Bornology.IsBounded.exists_forall_norm_familyLoopsWord_le`: on a bounded set of transports the
  word is bounded in operator norm, so that `|w_T(Y)| ≤ M Π_a ‖Y_a‖` uniformly in `T` (the
  constant is `CoreLean.WilsonLoop.norm_familyLoopsWord_le_of_le`).
* `CoreLean.WilsonLoop.integrable_familyLoopsWord_apply`,
  `CoreLean.WilsonLoop.norm_integral_familyLoopsWord_apply_le`: for transports and insertions
  which are almost everywhere strongly measurable and bounded, `‖T_{c,j}‖ ≤ K_{c,j}` and
  `‖Y_a‖ ≤ C_a`, the word is integrable for every finite measure `μ`, and
  `‖∫ w_{T x}(Y x) dμ‖ ≤ Π_c ‖τ_c‖ Π_j K_{c,j} · Π_a C_a · μ(X)`.
* `CoreLean.WilsonLoop.Ensemble.integrable_familyLoopsWord_hol_comp`,
  `CoreLean.WilsonLoop.Ensemble.norm_integral_familyLoopsWord_hol_comp_le`: at the data of [WL],
  with the transports `π_c(V(γ_{c,j}))` of a gauge field `V = Φ x` along paths (in [WL] the arcs of
  the loops), for a measurable map `Φ` to the fields and insertions bounded by `C_a`, the word is
  integrable for every finite measure, and its integral is at most `Π_a C_a · μ(X)`.
* `CoreLean.WilsonLoop.Ensemble.integrable_familyLoopsWord_hol`,
  `CoreLean.WilsonLoop.Ensemble.norm_integral_familyLoopsWord_hol_le`,
  `CoreLean.WilsonLoop.Ensemble.norm_integral_familyLoopsWord_hol_le_of_isProbabilityMeasure`:
  the case of a measure on the fields; the integral is at most `Π_a C_a` for a probability measure
  such as the product `CoreLean.WilsonLoop.haarField` of the Haar measures or a Gibbs measure.
* `CoreLean.WilsonLoop.Ensemble.integrable_familyLoopsWord_hol_glue`,
  `CoreLean.WilsonLoop.Ensemble.norm_integral_familyLoopsWord_hol_glue_le`: the case of a measure
  on the values on a region `B` of bonds, the field being `GField.glue B v w` (in [WL] the product
  `Measure.pi` of the Haar measures over `B`, the field off `B` fixed).
* `CoreLean.WilsonLoop.Ensemble.integrable_familyLoopsWord_arc`,
  `CoreLean.WilsonLoop.Ensemble.norm_integral_familyLoopsWord_arc_le`: along the arcs of the loops
  between the intervals.

## Implementation notes

* The measures are any finite measures on any measurable space; the bounds hold almost
  everywhere, and no nonnegativity of the bounds is assumed.
* `PiTensorProduct` carries no `MeasurableSpace`: the insertions are almost everywhere strongly
  measurable (`Core/LoopWordContinuity.lean`).

## References

* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `lem:word-norm`, `eq:pre-grouping` and Section
  `sec:large-field-step`.
-/

open Finset PiTensorProduct MeasureTheory

open scoped TensorProduct

namespace CoreLean.WilsonLoop

section Generic

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {n : κ → ℕ} {𝒜 : κ → Type*} [∀ c, NormedRing (𝒜 c)] [∀ c, NormedAlgebra 𝕜 (𝒜 c)] {α : Type*}
  {b : α → Finset (Σ c, Fin (n c))} {𝔐 : Finset α}

/-- **The word of a family is bounded uniformly on a bounded set of transports**: there is `M`
with `‖w_T‖ ≤ M` in operator norm, hence `|w_T(Y)| ≤ M Π_a ‖Y_a‖` for all insertions
(`ContinuousMultilinearMap.le_of_opNorm_le`), for all transports `T` of the set.  For
`‖T‖ ≤ R` on the set, `M = Π_c ‖τ_c‖ R^{n_c + 1}`
(`CoreLean.WilsonLoop.norm_familyLoopsWord_le_of_le`). -/
theorem _root_.Bornology.IsBounded.exists_forall_norm_familyLoopsWord_le
    {s : Set (∀ c, Fin (n c + 1) → 𝒜 c)} (hs : Bornology.IsBounded s) (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜)
    (b : α → Finset (Σ c, Fin (n c))) (𝔐 : Finset α) :
    ∃ M, ∀ T ∈ s, ‖familyLoopsWord τ T b 𝔐‖ ≤ M := by
  obtain ⟨R, hR⟩ := hs.exists_norm_le
  exact ⟨_, fun T hT ↦ norm_familyLoopsWord_le_of_le τ (K := fun _ _ ↦ R)
    (fun c j ↦ (norm_le_pi_norm (T c) j).trans ((norm_le_pi_norm T c).trans (hR T hT))) b 𝔐⟩

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {T : X → ∀ c, Fin (n c + 1) → 𝒜 c} {K : ∀ c, Fin (n c + 1) → ℝ}
  {Y : X → ∀ a : 𝔐, ⨂[𝕜] p : b a, 𝒜 p.1.1} {C : 𝔐 → ℝ}

/-- **The word of a family at bounded measurable transports and insertions is integrable** for a
finite measure: for almost everywhere strongly measurable `T` and `Y` with `‖T_{c,j}‖ ≤ K_{c,j}`
and `‖Y_a‖ ≤ C_a` almost everywhere ([WL] `eq:pre-grouping`). -/
theorem integrable_familyLoopsWord_apply (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜)
    (hT : AEStronglyMeasurable T μ) (hTK : ∀ᵐ x ∂μ, ∀ c j, ‖T x c j‖ ≤ K c j)
    (hY : AEStronglyMeasurable Y μ) (hYC : ∀ᵐ x ∂μ, ∀ a, ‖Y x a‖ ≤ C a) :
    Integrable (fun x ↦ familyLoopsWord τ (T x) b 𝔐 (Y x)) μ :=
  .of_bound (hT.familyLoopsWord_apply τ hY) _ <| hTK.and hYC |>.mono fun _ hx ↦
    norm_familyLoopsWord_apply_le_of_le τ hx.1 hx.2

/-- **The integral of the word of a family at bounded transports and insertions** ([WL]
`lem:word-norm` and its remark, under the integral of `eq:pre-grouping`):
`‖∫ w_{T x}(Y x) dμ‖ ≤ Π_c ‖τ_c‖ Π_j K_{c,j} · Π_a C_a · μ(X)` if `‖T_{c,j}‖ ≤ K_{c,j}` and
`‖Y_a‖ ≤ C_a` almost everywhere. -/
theorem norm_integral_familyLoopsWord_apply_le [NormedSpace ℝ 𝕜] (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜)
    (hTK : ∀ᵐ x ∂μ, ∀ c j, ‖T x c j‖ ≤ K c j) (hYC : ∀ᵐ x ∂μ, ∀ a, ‖Y x a‖ ≤ C a) :
    ‖∫ x, familyLoopsWord τ (T x) b 𝔐 (Y x) ∂μ‖ ≤
      (∏ c, (‖τ c‖ * ∏ j, K c j)) * (∏ a, C a) * μ.real Set.univ :=
  norm_integral_le_of_norm_le_const <| hTK.and hYC |>.mono fun _ hx ↦
    norm_familyLoopsWord_apply_le_of_le τ hx.1 hx.2

end Generic

/-! ### At the data of [WL]: the transports of a gauge field along paths -/

namespace Ensemble

open scoped Matrix.Norms.L2Operator

variable {N n m : ℕ} {G : GaugeGroup N} (E : Ensemble n G) {k : Fin E.loops.length → ℕ}
  {α : Type*} {b : α → Finset (Σ c, Fin (k c))} {𝔐 : Finset α} {C : 𝔐 → ℝ}

section Comp

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {Φ : X → GField G m} {Y : X → ∀ a : 𝔐, ⨂[ℂ] p : b a,
    Matrix (Fin (E.loops[p.1.1]'p.1.1.2).2.dim) (Fin (E.loops[p.1.1]'p.1.1.2).2.dim) ℂ}

/-- **The word with the transports of a gauge field along paths is integrable**: for a measurable
map `Φ` to the fields, every finite measure, and insertions which are almost everywhere strongly
measurable and bounded, `‖Y_a‖ ≤ C_a` almost everywhere, the word at the field `Φ x` is integrable
([WL] `eq:pre-grouping`). -/
theorem integrable_familyLoopsWord_hol_comp [OpensMeasurableSpace (GField G m)]
    (γ : ∀ c, Fin (k c + 1) → List (Bond m)) (hΦ : Measurable Φ)
    (hY : AEStronglyMeasurable Y μ) (hYC : ∀ᵐ x ∂μ, ∀ a, ‖Y x a‖ ≤ C a) :
    Integrable (fun x ↦ familyLoopsWord (fun _ ↦ ntrL) (fun c j ↦ (E.loops[c].2.toHom
      ((Φ x).hol (γ c j)) : Matrix (Fin E.loops[c].2.dim) (Fin E.loops[c].2.dim) ℂ)) b 𝔐 (Y x))
      μ :=
  .of_bound (((E.continuous_toHom_hol γ).stronglyMeasurable.comp_measurable
      hΦ).aestronglyMeasurable.familyLoopsWord_apply _ hY) _ <|
    hYC.mono fun x hx ↦ E.norm_familyLoopsWord_hol_apply_le_of_le (Φ x) γ hx

/-- **The integral of the word with the transports of a gauge field along paths** is at most
`Π_a C_a · μ(X)` for insertions bounded by `C_a` almost everywhere ([WL] `lem:word-norm` under
the integral of `eq:pre-grouping`), for any map `Φ` to the fields. -/
theorem norm_integral_familyLoopsWord_hol_comp_le (γ : ∀ c, Fin (k c + 1) → List (Bond m))
    (hYC : ∀ᵐ x ∂μ, ∀ a, ‖Y x a‖ ≤ C a) :
    ‖∫ x, familyLoopsWord (fun _ ↦ ntrL) (fun c j ↦ (E.loops[c].2.toHom
      ((Φ x).hol (γ c j)) : Matrix (Fin E.loops[c].2.dim) (Fin E.loops[c].2.dim) ℂ)) b 𝔐 (Y x)
      ∂μ‖ ≤ (∏ a, C a) * μ.real Set.univ :=
  norm_integral_le_of_norm_le_const <|
    hYC.mono fun x hx ↦ E.norm_familyLoopsWord_hol_apply_le_of_le (Φ x) γ hx

end Comp

section Field

variable {μ : Measure (GField G m)} [IsFiniteMeasure μ] {Y : GField G m → ∀ a : 𝔐, ⨂[ℂ] p : b a,
    Matrix (Fin (E.loops[p.1.1]'p.1.1.2).2.dim) (Fin (E.loops[p.1.1]'p.1.1.2).2.dim) ℂ}

/-- **The word with the transports of a gauge field along paths is integrable** for every finite
measure on the fields, for insertions which are almost everywhere strongly measurable and bounded,
`‖Y_a‖ ≤ C_a` almost everywhere ([WL] `eq:pre-grouping`; in [WL] the paths are the arcs of the
loops between the insertions, `CoreLean.WilsonLoop.Ensemble.integrable_familyLoopsWord_arc`). -/
theorem integrable_familyLoopsWord_hol [OpensMeasurableSpace (GField G m)]
    (γ : ∀ c, Fin (k c + 1) → List (Bond m)) (hY : AEStronglyMeasurable Y μ)
    (hYC : ∀ᵐ V ∂μ, ∀ a, ‖Y V a‖ ≤ C a) :
    Integrable (fun V ↦ familyLoopsWord (fun _ ↦ ntrL) (fun c j ↦ (E.loops[c].2.toHom
      (V.hol (γ c j)) : Matrix (Fin E.loops[c].2.dim) (Fin E.loops[c].2.dim) ℂ)) b 𝔐 (Y V)) μ :=
  E.integrable_familyLoopsWord_hol_comp γ measurable_id hY hYC

/-- **The integral of the word with the transports of a gauge field along paths** is at most
`Π_a C_a · μ(fields)` for insertions bounded by `C_a` almost everywhere ([WL] `lem:word-norm`
under the integral of `eq:pre-grouping`). -/
theorem norm_integral_familyLoopsWord_hol_le (γ : ∀ c, Fin (k c + 1) → List (Bond m))
    (hYC : ∀ᵐ V ∂μ, ∀ a, ‖Y V a‖ ≤ C a) :
    ‖∫ V, familyLoopsWord (fun _ ↦ ntrL) (fun c j ↦ (E.loops[c].2.toHom
      (V.hol (γ c j)) : Matrix (Fin E.loops[c].2.dim) (Fin E.loops[c].2.dim) ℂ)) b 𝔐 (Y V) ∂μ‖ ≤
      (∏ a, C a) * μ.real Set.univ :=
  E.norm_integral_familyLoopsWord_hol_comp_le (Φ := id) γ hYC

/-- **The integral of the word for a probability measure on the fields**, such as the product
`CoreLean.WilsonLoop.haarField` of the Haar measures or a Gibbs measure: `‖∫ w dμ‖ ≤ Π_a C_a`
for insertions bounded by `C_a` almost everywhere ([WL] `lem:word-norm`). -/
theorem norm_integral_familyLoopsWord_hol_le_of_isProbabilityMeasure [IsProbabilityMeasure μ]
    (γ : ∀ c, Fin (k c + 1) → List (Bond m)) (hYC : ∀ᵐ V ∂μ, ∀ a, ‖Y V a‖ ≤ C a) :
    ‖∫ V, familyLoopsWord (fun _ ↦ ntrL) (fun c j ↦ (E.loops[c].2.toHom
      (V.hol (γ c j)) : Matrix (Fin E.loops[c].2.dim) (Fin E.loops[c].2.dim) ℂ)) b 𝔐 (Y V) ∂μ‖ ≤
      ∏ a, C a := by
  simpa using E.norm_integral_familyLoopsWord_hol_le γ hYC

end Field

section Region

variable {B : Finset (Fin 4 × Site m)} {μ : Measure (B → G.carrier)} [IsFiniteMeasure μ]
  {Y : (B → G.carrier) → ∀ a : 𝔐, ⨂[ℂ] p : b a,
    Matrix (Fin (E.loops[p.1.1]'p.1.1.2).2.dim) (Fin (E.loops[p.1.1]'p.1.1.2).2.dim) ℂ}

/-- **The word at the fields of a region is integrable**: for a finite measure on the values `v`
on a set `B` of bonds (in [WL] the product of the Haar measures over `B`), the field being
`GField.glue B v w` with `w` fixed off `B`, and insertions which are almost everywhere strongly
measurable and bounded by `C_a` almost everywhere ([WL] `eq:pre-grouping`). -/
theorem integrable_familyLoopsWord_hol_glue [OpensMeasurableSpace (GField G m)]
    (γ : ∀ c, Fin (k c + 1) → List (Bond m)) (w : GField G m) (hY : AEStronglyMeasurable Y μ)
    (hYC : ∀ᵐ v ∂μ, ∀ a, ‖Y v a‖ ≤ C a) :
    Integrable (fun v ↦ familyLoopsWord (fun _ ↦ ntrL) (fun c j ↦ (E.loops[c].2.toHom
      ((GField.glue B v w).hol (γ c j)) :
        Matrix (Fin E.loops[c].2.dim) (Fin E.loops[c].2.dim) ℂ)) b 𝔐 (Y v)) μ :=
  E.integrable_familyLoopsWord_hol_comp γ (GField.measurable_glue_left (B := B) w) hY hYC

/-- **The integral of the word at the fields of a region** is at most `Π_a C_a · μ(values)` for
insertions bounded by `C_a` almost everywhere, hence at most `Π_a C_a` for the product of the Haar
measures over the region ([WL] `lem:word-norm`). -/
theorem norm_integral_familyLoopsWord_hol_glue_le (γ : ∀ c, Fin (k c + 1) → List (Bond m))
    (w : GField G m) (hYC : ∀ᵐ v ∂μ, ∀ a, ‖Y v a‖ ≤ C a) :
    ‖∫ v, familyLoopsWord (fun _ ↦ ntrL) (fun c j ↦ (E.loops[c].2.toHom
      ((GField.glue B v w).hol (γ c j)) :
        Matrix (Fin E.loops[c].2.dim) (Fin E.loops[c].2.dim) ℂ)) b 𝔐 (Y v) ∂μ‖ ≤
      (∏ a, C a) * μ.real Set.univ :=
  E.norm_integral_familyLoopsWord_hol_comp_le γ hYC

end Region

/-! #### The arcs of the loops between the intervals -/

variable {r : ℕ} (S : ∀ c, ArcSplitting (refinePath r (E.loops[c]'c.2).1.bonds) (k c))
  {ν : Measure (GField G (r * n))} [IsFiniteMeasure ν]
  {Z : GField G (r * n) → ∀ a : 𝔐, ⨂[ℂ] p : b a,
    Matrix (Fin (E.loops[p.1.1]'p.1.1.2).2.dim) (Fin (E.loops[p.1.1]'p.1.1.2).2.dim) ℂ}

/-- **The word with the transports along the arcs is integrable** for every finite measure on the
fields, for bounded, almost everywhere strongly measurable insertions ([WL] `eq:pre-grouping`). -/
theorem integrable_familyLoopsWord_arc [OpensMeasurableSpace (GField G (r * n))]
    (hZ : AEStronglyMeasurable Z ν) (hZC : ∀ᵐ V ∂ν, ∀ a, ‖Z V a‖ ≤ C a) :
    Integrable (fun V ↦ familyLoopsWord (fun _ ↦ ntrL) (E.arcTransport S V) b 𝔐 (Z V)) ν :=
  E.integrable_familyLoopsWord_hol (fun c j ↦ (S c).arc j) hZ hZC

/-- **The integral of the word with the transports along the arcs** is at most
`Π_a C_a · ν(fields)` for insertions bounded by `C_a` almost everywhere ([WL] `lem:word-norm`). -/
theorem norm_integral_familyLoopsWord_arc_le (hZC : ∀ᵐ V ∂ν, ∀ a, ‖Z V a‖ ≤ C a) :
    ‖∫ V, familyLoopsWord (fun _ ↦ ntrL) (E.arcTransport S V) b 𝔐 (Z V) ∂ν‖ ≤
      (∏ a, C a) * ν.real Set.univ :=
  E.norm_integral_familyLoopsWord_hol_le (fun c j ↦ (S c).arc j) hZC

end Ensemble

end CoreLean.WilsonLoop
