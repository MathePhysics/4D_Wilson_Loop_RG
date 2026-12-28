module

public import CoreLean.WilsonLoop.Core.DeterminantPolymerTerms
public import CoreLean.WilsonLoop.Lattice.PlaqIn

@[expose] public section

/-!
# The determinant terms read the quadruple near the polymer only — `lem:pair-terms`(ii)

The Core's `lem:pair-terms`(ii) (`Continuum Limit Drafts/BALABAN_CORE.tex`) begins: the number
`𝖤^d(X)` of `lem:determinant-polymers` takes the same value at two quadruples on the bonds of `X`
which are admissible on `X⁻` and have the same configuration and the same second entry at the
interior bonds of `X`.  Its proof: a term `s_ι ℒ_ι` of `ℒ_b(s)` with `s` vanishing outside
`σ(X, b) ∪ {𝗄_b}` and a nonvanishing parameter has `X(ω(ι)) ⊆ X⁻`, and there the terms of a
family whose terms depend on the second entry only (`lem:second-entry`(i)) agree.  This file
proves it for every such family, through two general congruences: of `𝖤^d` in the functions `𝗅_b`
on the slices of `σ(X, b)` (`determinantTerm_congr`), and of the functions `𝗅_c` in the terms of
the walks with a nonvanishing parameter (`WalkTermFamily.logTrace_congr`).

## Main statements

* `CoreLean.WilsonLoop.determinantTerm_congr`: `𝖤^d(X)` depends on the functions `𝗅_b`, `𝗄_b ∈ X`,
  on the parameters vanishing outside `X \ {𝗄_b}` only.
* `CoreLean.WilsonLoop.WalkTermFamily.logTrace_congr`: `𝗅_c(s)` depends on the terms of the walks
  with a nonvanishing parameter only.
* `CoreLean.WilsonLoop.WalkTermFamily.IsPairFunction.determinantPolymerTerm_congr`:
  **`lem:pair-terms`(ii), the function of the pair**: for a family whose terms depend on the second
  entry only, `𝖤^d(X)` takes the same value at two quadruples admissible on `X⁻` with the same
  configuration and the same second entry at the bonds of `X⁻` all of whose plaquettes lie in
  `X⁻`.

## References

* Core `lem:pair-terms`(ii), `lem:determinant-polymers`, `eq:determinant-term`,
  `lem:second-entry`(i), the remark after `lem:walk-expansion-parameters`.
-/

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

section General

variable {β ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Finset β} {k : β → ι} {l l' : β → (ι → ℂ) → E}

/-- **`𝖤^d(X)` reads the functions `𝗅_b` on the slices of `σ(X, b)` only** (Core,
`eq:determinant-term`): if `𝗅_b = 𝗅'_b` at the parameters vanishing outside `X \ {𝗄_b}`, for the
bonds `b ∈ S` with `𝗄_b ∈ X`, then the two terms of `X` agree. -/
theorem determinantTerm_congr {X : Finset ι}
    (h : ∀ b ∈ S, k b ∈ X → ∀ s, l b ((X.erase (k b)).piecewise s 0) =
      l' b ((X.erase (k b)).piecewise s 0)) :
    determinantTerm S k l X = determinantTerm S k l' X := by
  simp only [determinantTerm_def, determinantCoeff]
  congr 1
  refine sum_congr rfl fun b hb ↦ ?_
  obtain ⟨hbS, hbX⟩ := mem_filter.1 hb
  exact congrArg (ParamExp.coeff _ · 0) (funext (h b hbS hbX))

end General

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies

namespace WalkTermFamily

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM}
  {hR : 12 * T.L ≤ T.R} {ΩD : Set (Tor (ellT T.L T.mT))} {hD : GridDirichlet T hM hR ΩD}
  {RW : ℕ} {F : DataFamily hD RW N} {g : CubeGrid (SequenceAverages.N0 T)} {ρ : ℕ}

/-- **`𝗅_c(s)` reads the terms of the walks with a nonvanishing parameter only**: if the terms of
the walks `ω(ι)` with `s_ι ≠ 0` agree at `Φ` and `Φ'`, then `𝗅_c(s)` agrees. -/
theorem logTrace_congr {Φ Φ' : Quad T N} {c : LBond T} {s : g.Idx → ℂ}
    (h : ∀ ι, cubeParam g ρ {g.cubeOf (cm c)} s (F.walk ι) ≠ 0 → F.term ι Φ = F.term ι Φ') :
    F.logTrace hG Φ g ρ c s = F.logTrace hG Φ' g ρ c s := by
  refine tsum_congr fun ι ↦ ?_
  by_cases hι : cubeParam g ρ {g.cubeOf (cm c)} s (F.walk ι) = 0
  · rw [hι, zero_mul, zero_mul]
  · rw [h ι hι]

/-- **`lem:pair-terms`(ii), the function of the pair**: for a family whose terms depend on the
second entry only (`IsPairFunction`, `lem:second-entry`(i)), `𝖤^d(X)` takes the same value at two
quadruples which are admissible on `X⁻` (`CubeGrid.innerSites`) and have the same configuration and
the same second entry at the bonds all of whose plaquettes lie in `X⁻` (these are interior bonds
of `X`).  A walk with a nonvanishing parameter of `𝗅_{b, σ(X, b)}` lies in `X⁻`
(`WalkFamilies.RWalk.X_subset_innerSites_of_cubeParam_ne_zero`), where the two quadruples are
admissible and have the same second entry.  The configurations are asked to agree everywhere, as
in `SameSecondEntryOn`, through which `IsPairFunction` reads the terms. -/
theorem IsPairFunction.determinantPolymerTerm_congr
    {𝔔 : WalkFamilies.DomFamily (S := T) (hM := hM) (hR := hR) (N := N)}
    (hF : F.IsPairFunction G 𝔔) (hρ : 1 ≤ ρ) {Sb : Finset (LBond T)} {X : Finset g.Idx}
    {Φ Φ' : Quad T N} (hO : VOk G Φ) (hO' : VOk G Φ')
    (hΦ : WalkFamilies.Admissible hD RW 𝔔 (g.innerSites X) Φ)
    (hΦ' : WalkFamilies.Admissible hD RW 𝔔 (g.innerSites X) Φ') (hU : Φ.U = Φ'.U)
    (hJ : ∀ μ x, (∀ ν, ν ≠ μ → LatticePaths.PlaqIn (g.innerSites X) μ ν x ∧
      LatticePaths.PlaqIn (g.innerSites X) μ ν (x - CoreLean.unit _ ν)) → Φ.J μ x = Φ'.J μ x) :
    F.determinantPolymerTerm hG Φ g ρ Sb X = F.determinantPolymerTerm hG Φ' g ρ Sb X := by
  refine determinantTerm_congr fun c _ hcX s ↦ logTrace_congr hG fun ι hι ↦ ?_
  have hsub : (F.walk ι).X ⊆ g.innerSites X := by
    have := WalkFamilies.RWalk.X_subset_innerSites_of_cubeParam_ne_zero hρ
      (Yc := {g.cubeOf (cm c)}) (σ := X.erase (g.cubeOf (cm c)))
      (fun Δ hΔ hΔσ ↦ piecewise_eq_of_notMem _ _ _ hΔσ) (F.walk ι) hι
    rwa [singleton_union, insert_erase hcX] at this
  refine hF ι Φ Φ' hO hO' (fun q r hq hr hqr ↦ hΦ q r hq hr (hqr.trans hsub))
    (fun q r hq hr hqr ↦ hΦ' q r hq hr (hqr.trans hsub)) ⟨hU, fun μ x hx ↦ hJ μ x fun ν hν ↦ ?_⟩
  exact ⟨LatticePaths.PlaqIn.mono (hx ν hν).1 hsub, LatticePaths.PlaqIn.mono (hx ν hν).2 hsub⟩

end WalkTermFamily

end CoreLean.WilsonLoop
