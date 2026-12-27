module

public import CoreLean.WilsonLoop.Core.LandauTrivialField
public import CoreLean.WilsonLoop.Core.LayerBondTransport
public import CoreLean.WilsonLoop.Core.PrincipalConstraintTranslation

@[expose] public section

/-!
# The Landau-gauge background field commutes with the translations

The Landau-gauge background field `𝓗(𝔟_Y)` at the trivial base (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:background-field`(ii); `trivialLandauField`,
`Core/LandauTrivialField.lean`) and its configuration `U(Y) = e^{ia₀𝓗(𝔟_Y)}` commute with the
translations `θ` of the sequence (Supplement `S-lem:top-taylor`(i): "`A(τ)` … commute[s] with the
translations").  The source's argument: the operators of the Landau gauge, the averages and the
constraint commute with the translations, so the translate of a Landau critical field is a Landau
critical field of the translated data; by the uniqueness of the Landau critical field near `0`,
`𝓗(𝔟_{Y ∘ θ⁻¹}) = θ 𝓗(𝔟_Y)`.

## Main statements

* `CoreLean.RetainedVariational.LandauCriticalField.translate`: the translate of a Landau critical
  field of the data `e^{iY}` is a Landau critical field of the data `e^{i Y ∘ θ⁻¹}`.
* `CoreLean.RetainedVariational.lbTransport_idPerm`: the translation of the rows is upstream's
  transport `SignedPerm.lbTransport` along the translation.
* `CoreLean.RetainedVariational.IsTrivialLandauFamily.translate`: the translate
  `Y ↦ θ φ(Y ∘ θ)` of a trivial Landau family is one.
* `CoreLean.RetainedVariational.exists_trivialLandauField_translate`: **the chosen family commutes
  with the translations** near `0` on the real rows, `𝓗(𝔟_{Y ∘ θ⁻¹}) = θ 𝓗(𝔟_Y)`, and so does its
  configuration (`trivialLandauConfig`).

## Implementation notes

* **The translations.**  The translations of a sequence are upstream's isometries
  `SignedPerm.IsoData` with the trivial signed permutation `idPerm`; they act on the rows by the
  permutation `SignedPerm.lbEquiv` of the bonds of the layers, and on the forms by `translateForm`.
* **The group.**  The criticality of the translate is read from the current of a configuration with
  values in `G^c` (`criticalField_translate`), which the configurations `e^{ia₀A}`, `A` with values
  in `𝔤`, are for a closed connected `G` (`AverageHolo.carrier_le_complexified`).

## References

* Core, `thm:background-field`(ii), `thm:critical`(ii), `thm:landau-gauge`.
* Supplement, `S-lem:top-taylor`(i), `S-sec:symbols`.
-/

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SequenceIndex StraightExtension RelativeAverage RetainedSmallField SignedPerm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {S : SeqDom} {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : idPerm.IsoData S J t)

omit [NeZero N] in
/-- The configuration `e^{ia₀θA}` is the translate of `e^{ia₀A}`. -/
theorem moveC_oneC_translateForm (A : Form1 N (SequenceAverages.N0 S)) :
    AverageHolo.moveC oneC (PairConcrete.aC S • translateForm t A) =
      translate (AverageHolo.moveC oneC (PairConcrete.aC S • A)) t := by
  rw [← map_smul, ← translate_moveC_translateForm]
  rfl

/-- **The translate of a Landau critical field is a Landau critical field of the translated
data** (Core `thm:background-field`(ii), Supplement `S-lem:top-taylor`(i)): if `A` is a Landau
critical field of the data `e^{iY}`, then `θA` is one of the data `e^{i Y ∘ θ⁻¹}`, for a group
contained in its complexification.  The Landau gauge (`inLandauGauge_oneC_translate`), the
criticality (`criticalField_translate`), the relative average (`relativeAverage_translate`) and
the constraint (`retainedBackgroundConstraint_translate`) commute with the translation. -/
theorem LandauCriticalField.translate {hG : G.LieInput} (hGc : G.carrier ≤ G.complexified)
    {Y : LBond S → Mat} {A : Form1 N (SequenceAverages.N0 S)}
    (h : LandauCriticalField S hG 1 oneC Y A) :
    LandauCriticalField S hG 1 oneC (Y ∘ (idPerm.lbEquiv S hd).symm) (translateForm t A) where
  mem_lie μ x := h.mem_lie μ (x - t)
  inLandauGauge :=
    RetainedGauge.inLandauGauge_oneC_translate hd hG (fun _ ↦ Iff.rfl) h.inLandauGauge
  criticalField := by
    rw [moveC_oneC_translateForm]
    refine criticalField_translate hd hG (fun μ x ↦ hGc ?_) h.criticalField
    change expU (Complex.I • ((PairConcrete.aC S : ℂ) • A μ x)) * 1 ∈ G.carrier
    rw [mul_one]
    exact exp_mem_of_lie G (G.smul_mem_lie (h.mem_lie μ x) _)
  relativeAverage_eq := by
    funext c'
    obtain ⟨c, rfl⟩ := (idPerm.lbEquiv S hd).surjective c'
    have h1 := retainedBackgroundConstraint_translate hd 1 Y c
    have h2 := RetainedGauge.relativeAverage_translate hd oneC A c
    rw [h.relativeAverage_eq] at h2
    exact h2.trans h1.symm

/-- The precomposition of the rows with the translation of the bonds of the layers, as a
continuous linear equivalence. -/
def rowsTranslate : (LBond S → Mat) ≃L[ℂ] (LBond S → Mat) :=
  ContinuousLinearEquiv.piCongrLeft ℂ (fun _ ↦ Mat) (idPerm.lbEquiv S hd)

omit [NeZero N] in
@[simp]
theorem rowsTranslate_apply (Y : LBond S → Mat) :
    rowsTranslate hd Y = Y ∘ (idPerm.lbEquiv S hd).symm := by
  funext c
  simp [rowsTranslate, ContinuousLinearEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]

omit [NeZero N] in
/-- **The precomposition with the translation of the bonds is upstream's transport of the rows
along the translation** (`SignedPerm.lbTransport`), whose weights are trivial for a translation,
at every family of configurations of the levels. -/
theorem lbTransport_idPerm
    (V : ∀ j, Config N (MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k j)) :
    idPerm.lbTransport S hd V = (rowsTranslate hd).toLinearEquiv := by
  refine LinearEquiv.ext fun Y ↦ funext fun c ↦ ?_
  simp [lbTransport_apply, lbWeight_apply, idPerm]

/-- **The translate of a trivial Landau family is one** (Core `thm:background-field`(ii)): for a
trivial Landau family `φ`, the family `Y ↦ θ φ(Y ∘ θ)` is holomorphic at `0`, vanishes there, and
is a Landau critical field of the data `e^{iY}` for the real rows near `0`
(`LandauCriticalField.translate`). -/
theorem IsTrivialLandauFamily.translate {hG : G.LieInput} (hGc : G.carrier ≤ G.complexified)
    {φ : (LBond S → Mat) → Form1 N (SequenceAverages.N0 S)} (hφ : IsTrivialLandauFamily S hG φ) :
    IsTrivialLandauFamily S hG
      (fun Y ↦ translateForm t (φ ((rowsTranslate hd).symm Y))) := by
  obtain ⟨han, h0, hL⟩ := hφ
  have ht : Tendsto (rowsTranslate (N := N) hd).symm (𝓝 0) (𝓝 0) := by
    simpa using (rowsTranslate (N := N) hd).symm.continuous.tendsto 0
  refine ⟨(translateForm t).analyticAt _ |>.comp (?_ : AnalyticAt ℂ _ _), by simp [h0], ?_⟩
  · refine AnalyticAt.comp (by simpa using han) ((rowsTranslate hd).symm.analyticAt 0)
  · filter_upwards [ht.eventually hL] with Y hY hYl
    have hY' := (hY fun c ↦ ?_).translate hd hGc
    · rwa [← rowsTranslate_apply, ContinuousLinearEquiv.apply_symm_apply] at hY'
    · have e := rowsTranslate_apply hd ((rowsTranslate hd).symm Y)
      rw [ContinuousLinearEquiv.apply_symm_apply] at e
      have := hYl (idPerm.lbEquiv S hd c)
      rwa [e, Function.comp_apply, Equiv.symm_apply_apply] at this

/-- **The Landau-gauge background field at the trivial base commutes with the translations**
(Supplement `S-lem:top-taylor`(i), at the real rows near `0`; Core `thm:background-field`(ii)): for
a closed connected group and every `L` there is a block size `M_c` such that on every sequence with
`L`, block size `M ≥ M_c` and `R ≥ 27`, for every translation `θ` of the sequence, the chosen
family satisfies `𝓗(𝔟_{Y ∘ θ⁻¹}) = θ 𝓗(𝔟_Y)` and `U(Y ∘ θ⁻¹) = θ U(Y)` for the real rows `Y`
near `0`.  The translate of the chosen family is a trivial Landau family
(`IsTrivialLandauFamily.translate`), so it agrees with the chosen family near `0`
(`exists_trivialLandauField_spec`). -/
theorem exists_trivialLandauField_translate (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (L : ℕ) :
    ∃ Mc : ℕ, ∀ S : SeqDom, S.L = L → Mc ≤ S.L ^ S.mM → 27 ≤ S.R →
      ∀ {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : idPerm.IsoData S J t),
        ∀ᶠ Y in 𝓝 0, (∀ c, Y c ∈ G.lie) →
          trivialLandauField S hG (Y ∘ (idPerm.lbEquiv S hd).symm) =
              translateForm t (trivialLandauField S hG Y) ∧
            trivialLandauConfig S hG (Y ∘ (idPerm.lbEquiv S hd).symm) =
              translate (trivialLandauConfig S hG Y) t := by
  obtain ⟨Mc, _, -, hspec⟩ := exists_trivialLandauField_spec hG hGc hconn L
  refine ⟨Mc, fun S hL hMc hR J t hd ↦ ?_⟩
  obtain ⟨hfam, huniq, -⟩ := hspec S hL hMc hR
  have hθ := huniq _ (hfam.translate hd (AverageHolo.carrier_le_complexified G hGc hconn))
  have ht : Tendsto (rowsTranslate (N := N) hd) (𝓝 0) (𝓝 0) := by
    simpa using (rowsTranslate (N := N) hd).continuous.tendsto 0
  filter_upwards [ht.eventually hθ] with Y hY hYl
  have hreal : ∀ c, rowsTranslate hd Y c ∈ G.lie := fun c ↦ by
    rw [rowsTranslate_apply, Function.comp_apply]
    exact hYl _
  have hφ := hY hreal
  rw [ContinuousLinearEquiv.symm_apply_apply, rowsTranslate_apply] at hφ
  refine ⟨hφ.symm, ?_⟩
  rw [trivialLandauConfig, trivialLandauConfig, ← hφ, moveC_oneC_translateForm]

end CoreLean.RetainedVariational
