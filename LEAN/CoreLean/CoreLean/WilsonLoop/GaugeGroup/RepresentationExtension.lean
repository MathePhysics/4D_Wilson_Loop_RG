module

public import CoreLean.RealPoints
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Matrix.GeneralLinearGroup.RegularExtension
public import CoreLean.WilsonLoop.GaugeGroup.ComplexRepresentation
public import CoreLean.WilsonLoop.GaugeGroup.ExpAnalytic
public import CoreLean.WilsonLoop.GaugeGroup.ZariskiClosure

/-!
# The holomorphic extension of a representation to the complexified group

[WL] reads a representation `π` of the compact gauge group `G` on the complexified group `G^c`
(`eq:base-point-form`, `lem:complexified-covariance`: "since `π` is holomorphic on `G^c`").  This
file constructs the extension, as a homomorphism of the Zariski closure of `G` in `GL_N(ℂ)`, which
contains `G^c` and `G`: its matrix coefficients are polynomials in the entries of `g` and `g⁻¹`
(`Matrix.GeneralLinearGroup.regularExtension`).  On the exponentials it is the function
`π_c(e^{iX}) = e^{iπ_*(X)}` of `GaugeGroup/ComplexRepresentation.lean`, which is thereby seen to
depend on the matrix `e^{iX}` only.

## Main definitions

* `CoreLean.WilsonLoop.UnitaryRep.extension`: the extension of `π` to the Zariski closure of `G`.
* `CoreLean.WilsonLoop.UnitaryRep.complexified`: its restriction to `G^c`.

## Main statements

* `CoreLean.WilsonLoop.UnitaryRep.extension_of_mem`: it is `π` on `G`.
* `CoreLean.WilsonLoop.UnitaryRep.extension_expU`, `UnitaryRep.complexified_expU`: it is
  `π_c(e^{iX})` at `e^{iX}`, `X ∈ 𝔤^c`.
* `CoreLean.WilsonLoop.UnitaryRep.complexified_of_mem`: `π` at the elements of `G ∩ G^c`; for a
  connected `G` these are all elements of `G` (`GaugeGroup.carrier_le_complexified`).

## References

* [WL] `lem:complexified-covariance`, `eq:base-point-form`.
* Core `def:group`(i).
-/

@[expose] public section

open Complex Matrix.GeneralLinearGroup

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.UnitaryRep

variable {N d : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] (π : UnitaryRep G d)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The extension of a representation of the gauge group to its Zariski closure** in `GL_N(ℂ)`, a
homomorphism whose matrix coefficients are regular functions. -/
def extension : zariskiClosure G.carrier →* Matrix (Fin d) (Fin d) ℂ :=
  regularExtension G.unitary (ρ := (Submonoid.subtype _).comp π.toMonoidHom) π.continuous_toMatrix

/-- The matrix coefficients of the extension are regular functions. -/
theorem exists_mem_regularFunctions_extension_eq (i j : Fin d) :
    ∃ f ∈ regularFunctions (Fin N) ℂ, ∀ g, π.extension g i j = f g :=
  exists_mem_regularFunctions_regularExtension_eq G.unitary π.continuous_toMatrix i j

/-- The extension is `π` on `G`. -/
@[simp]
theorem extension_of_mem (g : G.carrier) :
    π.extension ⟨g, le_zariskiClosure _ g.2⟩ = π g :=
  regularExtension_of_mem G.unitary π.continuous_toMatrix g

/-- **The extension at an exponential**: `π(e^{iX}) = e^{iπ_*(X)}` for `X ∈ 𝔤^c`.  Both sides are
holomorphic in `X` and agree on `𝔤`. -/
theorem extension_expU (hG : G.LieInput) {X : Mat} (hX : X ∈ G.lieC)
    (h : expU (I • X) ∈ zariskiClosure G.carrier) :
    π.extension ⟨expU (I • X), h⟩ = π.complexExp hG X := by
  ext i j
  obtain ⟨f, hf, hfe⟩ := π.exists_mem_regularFunctions_extension_eq i j
  rw [hfe]
  obtain ⟨A, hA, B, hB, rfl⟩ := hX
  -- the entire function `z ↦ f(e^{i(A + zB)}) - π_c(e^{i(A + zB)})_{ij}` vanishes for real `z`
  have hline (z : ℂ) : AnalyticAt ℂ (fun z : ℂ ↦ A + z • B) z :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hentry {F : ℂ → Mat} {z : ℂ} (hF : AnalyticAt ℂ F z) (k l : Fin N) :
      AnalyticAt ℂ (fun z ↦ F z k l) z :=
    ((Matrix.entryLinearMap ℂ ℂ k l).toContinuousLinearMap.analyticAt _).comp hF
  have h1 : AnalyticOnNhd ℂ (fun z : ℂ ↦ f (expU (I • (A + z • B)))) Set.univ := fun z _ ↦
    analyticAt_comp_of_mem_regularFunctions (hentry (analyticAt_expU_I_smul (hline z)))
      (hentry (analyticAt_expU_I_smul_inv (hline z))) hf
  have h2 : AnalyticOnNhd ℂ (fun z : ℂ ↦ π.complexExp hG (A + z • B) i j) Set.univ := fun z _ ↦
    ((Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.analyticAt _).comp
      ((π.analyticAt_complexExp hG _).comp (hline z))
  have hreal (t : ℝ) : f (expU (I • (A + (t : ℂ) • B))) =
      π.complexExp hG (A + (t : ℂ) • B) i j := by
    have hm : A + (t : ℂ) • B ∈ G.lie := hG.add_mem _ hA _ (G.smul_mem_lie hB t)
    rw [π.complexExp_of_mem_lie hG hm, ← extension_of_mem, hfe]
  have hfreq : ∃ᶠ z in nhdsWithin (0 : ℂ) {0}ᶜ,
      f (expU (I • (A + z • B))) = π.complexExp hG (A + z • B) i j := by
    have ht : Filter.Tendsto (fun t : ℝ ↦ (t : ℂ)) (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) :=
      tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left
        nhdsWithin_le_nhds, by
          filter_upwards [self_mem_nhdsWithin] with t ht using ofReal_ne_zero.2 ht⟩
    exact ht.frequently (Filter.Eventually.of_forall hreal).frequently
  exact h1.eqOn_of_preconnected_of_frequently_eq h2 isPreconnected_univ (Set.mem_univ 0) hfreq
    (Set.mem_univ I)

/-- **The holomorphic extension of a representation to the complexified group `G^c`** ([WL]
`eq:base-point-form`, `lem:complexified-covariance`). -/
def complexified : G.complexified →* Matrix (Fin d) (Fin d) ℂ :=
  π.extension.comp (Subgroup.inclusion G.complexified_le_zariskiClosure)

/-- `π` on `G^c` is the restriction of its extension to the Zariski closure of `G`. -/
theorem complexified_apply (g : G.complexified) :
    π.complexified g = π.extension ⟨g, G.complexified_le_zariskiClosure g.2⟩ :=
  rfl

/-- The extension is `π` at the elements of `G ∩ G^c`. -/
@[simp]
theorem complexified_of_mem {g : (Matrix (Fin N) (Fin N) ℂ)ˣ} (hg : g ∈ G.carrier)
    (hg' : g ∈ G.complexified) : π.complexified ⟨g, hg'⟩ = π ⟨g, hg⟩ :=
  π.extension_of_mem ⟨g, hg⟩

/-- `π(e^{iX}) = e^{iπ_*(X)}` for `X ∈ 𝔤^c`. -/
theorem complexified_expU (hG : G.LieInput) {X : Mat} (hX : X ∈ G.lieC)
    (h : expU (I • X) ∈ G.complexified) :
    π.complexified ⟨expU (I • X), h⟩ = π.complexExp hG X :=
  π.extension_expU hG hX _

end CoreLean.WilsonLoop.UnitaryRep
