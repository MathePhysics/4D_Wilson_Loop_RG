module

public import CoreLean.WilsonLoop.Core.LandauTrivialField

/-!
# The image of a Landau family under maps of the rows and of the forms

A Landau family `φ` at a base `(V₀, U₀)` of a sequence `S` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:background-field`(ii);
`RetainedVariational.IsLandauFamily`) is carried to a Landau family of another sequence `S'` by a
continuous linear equivalence `T` of the rows which preserves the real rows and a continuous
linear map `E` of the forms, as soon as `E` maps the Landau critical fields of the data `e^{iB}V₀`
to those of the data `e^{iTB}V₀'`: the family `Y ↦ E φ(T⁻¹Y)` is one (`IsLandauFamily.map`).  When
these maps carry the trivial Landau families of `S` to those of `S'`, the uniqueness of the Landau
family near `0` gives the covariance of the chosen family, `𝓗'(T Y) = E 𝓗(Y)` on the real rows
near `0` (`exists_trivialLandauField_map`).

The symmetries of the Core are instances: the translations of a sequence
(`Core/LandauTrivialFieldTranslation.lean`, `T` the permutation of the bonds and `E` the
translation of the forms) and the change of units (`Core/LandauCriticalFieldDilation.lean`, `T`
the transport of the bonds and `E = λ⁻¹ ·` the transport of the forms).

## Main statements

* `CoreLean.RetainedVariational.IsLandauFamily.map`: the image of a Landau family is a Landau
  family; `IsLandauFamily.map_of_eventually`, the same for maps which carry the Landau critical
  fields only near `0`.
* `CoreLean.RetainedVariational.exists_trivialLandauField_map`: the chosen trivial Landau family is
  covariant under every such pair of maps, near `0` on the real rows.

## References

* Core, `thm:background-field`(ii), `thm:critical`(ii).
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {S S' : SeqDom}

/-- **The image of a Landau family under maps which act near `0` is a Landau family** (Core
`thm:background-field`(ii)): let `T` be a continuous linear equivalence of the rows of `S` and of
`S'` which preserves the rows with values in `𝔤`, and `E` a continuous linear map of the forms
which maps the Landau critical fields `A` of the data `e^{iB}V₀` at `U₀`, for `(B, A)` near
`(0, 0)`, to Landau critical fields of the data `e^{iTB}V₀'` at `U₀'`.  Then for a Landau family
`φ` at `(V₀, U₀)`, the family `Y ↦ E φ(T⁻¹Y)` is a Landau family at `(V₀', U₀')`: the pair
`(T⁻¹Y, φ(T⁻¹Y))` tends to `(0, 0)` with `Y`, `φ` being continuous at `0` with `φ(0) = 0`. -/
theorem IsLandauFamily.map_of_eventually {hG : G.LieInput} {V₀ : LBond S → GLN}
    {U₀ : Config N (SequenceAverages.N0 S)} {V₀' : LBond S' → GLN}
    {U₀' : Config N (SequenceAverages.N0 S')}
    {φ : (LBond S → Mat) → Form1 N (SequenceAverages.N0 S)} (hφ : IsLandauFamily S hG V₀ U₀ φ)
    (T : (LBond S → Mat) ≃L[ℂ] (LBond S' → Mat))
    (hT : ∀ Y, (∀ c, T Y c ∈ G.lie) ↔ ∀ c, Y c ∈ G.lie)
    (E : Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S'))
    (hE : ∀ᶠ p in 𝓝 0 ×ˢ 𝓝 0, LandauCriticalField S hG V₀ U₀ p.1 p.2 →
      LandauCriticalField S' hG V₀' U₀' (T p.1) (E p.2)) :
    IsLandauFamily S' hG V₀' U₀' (fun Y ↦ E (φ (T.symm Y))) := by
  obtain ⟨han, h0, hL⟩ := hφ
  have ht : Tendsto T.symm (𝓝 0) (𝓝 0) := by simpa using T.symm.continuous.tendsto 0
  have hφt : Tendsto (fun Y ↦ φ (T.symm Y)) (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_def, h0] using han.continuousAt.tendsto.comp ht
  refine ⟨(E.analyticAt _).comp_of_eq (han.comp_of_eq (T.symm.analyticAt 0) (by simp)) rfl,
    by simp [h0], ?_⟩
  filter_upwards [ht.eventually hL, (ht.prodMk hφt).eventually hE] with Y hY hEY hYl
  have hY' := hEY (hY ((hT _).1 (by simpa using hYl)))
  rwa [ContinuousLinearEquiv.apply_symm_apply] at hY'

/-- **The image of a Landau family is a Landau family** (Core `thm:background-field`(ii)): let `T`
be a continuous linear equivalence of the rows of `S` and of `S'` which preserves the rows with
values in `𝔤`, and `E` a continuous linear map of the forms which maps every Landau critical field
of the data `e^{iB}V₀` at `U₀` to a Landau critical field of the data `e^{iTB}V₀'` at `U₀'`.  Then
for a Landau family `φ` at `(V₀, U₀)`, the family `Y ↦ E φ(T⁻¹Y)` is a Landau family at
`(V₀', U₀')` (`IsLandauFamily.map_of_eventually`). -/
theorem IsLandauFamily.map {hG : G.LieInput} {V₀ : LBond S → GLN}
    {U₀ : Config N (SequenceAverages.N0 S)} {V₀' : LBond S' → GLN}
    {U₀' : Config N (SequenceAverages.N0 S')}
    {φ : (LBond S → Mat) → Form1 N (SequenceAverages.N0 S)} (hφ : IsLandauFamily S hG V₀ U₀ φ)
    (T : (LBond S → Mat) ≃L[ℂ] (LBond S' → Mat))
    (hT : ∀ Y, (∀ c, T Y c ∈ G.lie) ↔ ∀ c, Y c ∈ G.lie)
    (E : Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S'))
    (hE : ∀ B A, LandauCriticalField S hG V₀ U₀ B A →
      LandauCriticalField S' hG V₀' U₀' (T B) (E A)) :
    IsLandauFamily S' hG V₀' U₀' (fun Y ↦ E (φ (T.symm Y))) :=
  hφ.map_of_eventually T hT E (Eventually.of_forall fun p ↦ hE p.1 p.2)

/-- **The chosen trivial Landau family is covariant under the maps which preserve the trivial
Landau families** (Core `thm:background-field`(ii), with the uniqueness of `thm:critical`(ii)):
for a closed connected group and every `L` there is a block size `M_c` such that for two
sequences `S`, `S'` with `L`, block size `M ≥ M_c` and `R ≥ 27`, every continuous linear
equivalence `T` of the rows which preserves the rows with values in `𝔤` and every continuous linear
map `E` of the forms such that `Y ↦ E φ(T⁻¹Y)` is a trivial Landau family of `S'` for every trivial
Landau family `φ` of `S` (as `IsLandauFamily.map` gives), the chosen families satisfy
`𝓗'(TY) = E 𝓗(Y)` for the real rows `Y` near `0`: the image of the chosen family of `S` agrees
with the chosen family of `S'` near `0` (`exists_trivialLandauField_spec`). -/
theorem exists_trivialLandauField_map (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (L : ℕ) :
    ∃ Mc : ℕ, ∀ S S' : SeqDom, S.L = L → Mc ≤ S.L ^ S.mM → 27 ≤ S.R → S'.L = L →
      Mc ≤ S'.L ^ S'.mM → 27 ≤ S'.R →
      ∀ (T : (LBond S → Mat) ≃L[ℂ] (LBond S' → Mat)),
        (∀ Y, (∀ c, T Y c ∈ G.lie) ↔ ∀ c, Y c ∈ G.lie) →
      ∀ (E : Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S')),
        (∀ φ, IsTrivialLandauFamily S hG φ →
          IsTrivialLandauFamily S' hG (fun Y ↦ E (φ (T.symm Y)))) →
      ∀ᶠ Y in 𝓝 0, (∀ c, Y c ∈ G.lie) →
        trivialLandauField S' hG (T Y) = E (trivialLandauField S hG Y) := by
  obtain ⟨Mc, _, -, hspec⟩ := exists_trivialLandauField_spec hG hGc hconn L
  refine ⟨Mc, fun S S' hL hMc hR hL' hMc' hR' T hT E hE ↦ ?_⟩
  obtain ⟨hfam, -, -⟩ := hspec S hL hMc hR
  obtain ⟨-, huniq, -⟩ := hspec S' hL' hMc' hR'
  have hmap := huniq _ (hE _ hfam)
  have ht : Tendsto T (𝓝 0) (𝓝 0) := by simpa using T.continuous.tendsto 0
  filter_upwards [ht.eventually hmap] with Y hY hYl
  have hφ := hY ((hT Y).2 hYl)
  rw [ContinuousLinearEquiv.symm_apply_apply] at hφ
  exact hφ.symm

end CoreLean.RetainedVariational
