module

public import CoreLean.WilsonLoop.Core.LandauFamilyMap
public import CoreLean.WilsonLoop.Core.LandauTrivialField
public import CoreLean.WilsonLoop.Core.PrincipalConstraintTranslation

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
* `CoreLean.RetainedVariational.IsTrivialLandauFamily.translate`: the translate
  `Y ↦ θ φ(Y ∘ θ)` of a trivial Landau family is one, an instance of `IsLandauFamily.map`.
* `CoreLean.RetainedVariational.exists_trivialLandauField_translate`: **the chosen family commutes
  with the translations** near `0` on the real rows, `𝓗(𝔟_{Y ∘ θ⁻¹}) = θ 𝓗(𝔟_Y)`, and so does its
  configuration (`trivialLandauConfig`), an instance of `exists_trivialLandauField_map`.

## Implementation notes

* **The translations.**  The translations of a sequence are upstream's isometries
  `SignedPerm.IsoData` with the trivial signed permutation `idPerm`; they act on the rows by the
  permutation `SignedPerm.lbEquiv` of the bonds of the layers (`SignedPerm.rowsTranslate`), and on
  the forms by `translateForm`.
* **The group.**  The criticality of the translate is read from the current of a configuration with
  values in `G^c` (`criticalField_translate`), which the configurations `e^{ia₀A}`, `A` with values
  in `𝔤`, are for a closed connected `G` (`AverageHolo.carrier_le_complexified`).

## References

* Core, `thm:background-field`(ii), `thm:critical`(ii), `thm:landau-gauge`.
* Supplement, `S-lem:top-taylor`(i), `S-sec:symbols`.
-/

@[expose] public section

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

omit [NeZero N] in
/-- The translation of the rows preserves the rows with values in `𝔤`. -/
theorem forall_rowsTranslate_mem_lie_iff (Y : LBond S → Mat) :
    (∀ c, rowsTranslate hd Y c ∈ G.lie) ↔ ∀ c, Y c ∈ G.lie := by
  rw [rowsTranslate_apply]
  exact ((idPerm.lbEquiv S hd).forall_congr_left (p := fun c ↦ Y c ∈ G.lie)).symm

/-- **The translate of a trivial Landau family is one** (Core `thm:background-field`(ii)): for a
trivial Landau family `φ`, the family `Y ↦ θ φ(Y ∘ θ)` is holomorphic at `0`, vanishes there, and
is a Landau critical field of the data `e^{iY}` for the real rows near `0`
(`LandauCriticalField.translate`, `IsLandauFamily.map`). -/
theorem IsTrivialLandauFamily.translate {hG : G.LieInput} (hGc : G.carrier ≤ G.complexified)
    {φ : (LBond S → Mat) → Form1 N (SequenceAverages.N0 S)} (hφ : IsTrivialLandauFamily S hG φ) :
    IsTrivialLandauFamily S hG
      (fun Y ↦ translateForm t (φ ((rowsTranslate hd).symm Y))) :=
  hφ.map (V₀' := 1) (U₀' := oneC) (rowsTranslate hd) (forall_rowsTranslate_mem_lie_iff hd)
    (translateForm t).toContinuousLinearMap fun _ _ hA ↦ by
      simpa only [rowsTranslate_apply, ContinuousLinearEquiv.coe_coe] using hA.translate hd hGc

/-- **The Landau-gauge background field at the trivial base commutes with the translations**
(Supplement `S-lem:top-taylor`(i), at the real rows near `0`; Core `thm:background-field`(ii)): for
a closed connected group and every `L` there is a block size `M_c` such that on every sequence with
`L`, block size `M ≥ M_c` and `R ≥ 27`, for every translation `θ` of the sequence, the chosen
family satisfies `𝓗(𝔟_{Y ∘ θ⁻¹}) = θ 𝓗(𝔟_Y)` and `U(Y ∘ θ⁻¹) = θ U(Y)` for the real rows `Y`
near `0`: the translation preserves the trivial Landau families
(`IsTrivialLandauFamily.translate`, `exists_trivialLandauField_map`). -/
theorem exists_trivialLandauField_translate (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (L : ℕ) :
    ∃ Mc : ℕ, ∀ S : SeqDom, S.L = L → Mc ≤ S.L ^ S.mM → 27 ≤ S.R →
      ∀ {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : idPerm.IsoData S J t),
        ∀ᶠ Y in 𝓝 0, (∀ c, Y c ∈ G.lie) →
          trivialLandauField S hG (Y ∘ (idPerm.lbEquiv S hd).symm) =
              translateForm t (trivialLandauField S hG Y) ∧
            trivialLandauConfig S hG (Y ∘ (idPerm.lbEquiv S hd).symm) =
              translate (trivialLandauConfig S hG Y) t := by
  obtain ⟨Mc, hmap⟩ := exists_trivialLandauField_map hG hGc hconn L
  refine ⟨Mc, fun S hL hMc hR J t hd ↦ ?_⟩
  filter_upwards [hmap S S hL hMc hR hL hMc hR (rowsTranslate hd)
    (forall_rowsTranslate_mem_lie_iff hd) (translateForm t).toContinuousLinearMap
    fun _ hφ ↦
      hφ.translate hd (AverageHolo.carrier_le_complexified G hGc hconn)] with Y hY hYl
  have hφ := hY hYl
  rw [rowsTranslate_apply] at hφ
  refine ⟨hφ, ?_⟩
  rw [trivialLandauConfig, trivialLandauConfig, hφ]
  exact moveC_oneC_translateForm _

end CoreLean.RetainedVariational
