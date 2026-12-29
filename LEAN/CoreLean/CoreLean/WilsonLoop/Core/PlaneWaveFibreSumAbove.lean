module

public import CoreLean.WilsonLoop.Core.BlochFibreIntegrand
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochRestrict
public import CoreLean.WilsonLoop.Lattice.ConfigCastGroup

/-!
# Symbols as sums over the fibres above the cosets of a coarser lattice

Supplement `S-prop:one-loop-window`, Step 2: "The fields of a level decompose under the
translations of `T^{(k)}` … the sum over the cosets of `T^{(k)}` is the sum over `l` of the sums of
the level at the external momentum `p₀ + l`, over the quasi-momenta of the level which lie above
the quasi-momenta of `T^{(k)}` outside `ℤp₀`".

A function `F` of the fields of a lattice `(ℤ/K)^4` whose translations `T_ψ` are read through a
homomorphism `φ : H →+ (ℤ/K)^4` from a coarser group of translations `H` (the functionals of the
levels formed with the cosets of a coarse character `ψ`), at a label `θ` with `ψ_θ ∘ φ = ψ`: the
symbol of `F` at `θ` is that of `F` at the average over the translations `T_θ`
(`planeWaveSymbol_comp_planeWaveAverage`), and if that average has, near `0`, the sum `g` over the
fibres of the pairs of cosets of `ℤψ_θ` above the pairs `𝒪 ≠ ℤψ` (`AddChar.blochPairsAbove`),
then the symbol is `K⁻⁴ Σ_χ g(χ)` over the characters `χ` with `χ ∘ φ ∉ ℤψ`
(`planeWaveSymbol_eq_sum_of_hasPlaneWaveFibreSum_blochPairsAbove`).  The statement is the common
step of the bare level (`planeWaveSymbol_windowBareLevelFunctional_eq_sum`) and of the levels
`j + 1` (`eventually_planeWaveSymbol_windowLevelCurrentTerm_eq_sum`), where the fibre sums are those
of another reading of the same lattice, transported along an equality of the sizes
(`planeWaveSymbol_eq_sum_of_hasPlaneWaveFibreSum_blochPairsAbove_cast`).

## Main statements

* `planeWaveSymbol_eq_sum_of_hasPlaneWaveFibreSum_blochPairsAbove`: the symbol at `θ` of a
  function whose average over `T_θ` has the sum `g` over the fibres of the pairs above the cosets
  `𝒪 ≠ ℤψ` is `K⁻⁴ Σ_{χ ∘ φ ∉ ℤψ} g(χ)`;
  `planeWaveSymbol_eq_sum_of_hasPlaneWaveFibreSum_blochPairsAbove_cast`: the same with the sums
  over the fibres of another reading of the lattice.

## References

* Supplement `S-sec:symbols` ("Symbols"), `S-prop:one-loop-window` (Step 2).
-/

@[expose] public section

open Filter Finset
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {K K' : ℕ} [NeZero K] [NeZero K'] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open scoped Classical in
/-- **The symbol of a function whose average over `T_θ` has the sums over the fibres above the
cosets of a coarse character** (Supplement `S-prop:one-loop-window`, Step 2: "each coset of
`T^{(k)}` is a union of fibres of that level"): let `φ : H →+ (ℤ/K)^4` read the translations of a
group `H` on the lattice, `ψ` a character of `H` and `θ` a label with `ψ_θ ∘ φ = ψ`.  If `F` is of
class `C²` at `0` and, near `0`, `F ∘ P_θ` is a function with the sum `g` over the fibres of the
pairs of cosets of `ℤψ_θ` above the pairs `𝒪 ≠ ℤψ` (`AddChar.blochPairsAbove`), then the symbol of
`F` at `θ` is `K⁻⁴ Σ_χ g(χ)` over the characters `χ` with `χ ∘ φ ∉ ℤψ`: the symbol at `θ` is that of
`F ∘ P_θ` (`planeWaveSymbol_comp_planeWaveAverage`), and the characters of these pairs are the `χ`
with `χ ∘ φ ∉ ℤψ` (`AddChar.blochPair_mem_blochPairsAbove_nonzeroBlochPairs_iff`). -/
theorem planeWaveSymbol_eq_sum_of_hasPlaneWaveFibreSum_blochPairsAbove {H : Type*}
    [AddCommGroup H] [Fintype H] {φ : H →+ Site K} {ψ : AddChar H ℂ} {θ : Site K}
    (hθ : (planeWave θ).compAddMonoidHom φ = ψ) {F F' : (Fin 4 × Site K → E) → ℝ}
    {g : AddChar (Site K) ℂ → Matrix (Fin 4) (Fin 4) ℂ} (hF : ContDiffAt ℝ 2 F 0)
    (hF' : F ∘ planeWaveAverage E θ =ᶠ[𝓝 0] F')
    (h : HasPlaneWaveFibreSum F' θ ({χ | (planeWave θ).blochPair χ ∈ AddChar.blochPairsAbove φ
      (planeWave θ) ((planeWave θ).compAddMonoidHom φ).nonzeroBlochPairs}.indicator g)) :
    planeWaveSymbol F θ =
      ((K : ℂ) ^ 4)⁻¹ • ∑ χ with χ.compAddMonoidHom φ ∉ AddSubgroup.zmultiples ψ, g χ := by
  have hs := AddChar.blochPairsAbove_nonzeroBlochPairs_subset (φ := φ) (ψ₀ := planeWave θ)
  rw [← planeWaveSymbol_comp_planeWaveAverage hF θ, (h.congr hF').planeWaveSymbol_eq,
    AddChar.sum_indicator_blochPair_mem _ hs]
  refine congrArg _ (sum_congr (filter_congr fun χ _ ↦ ?_) fun _ _ ↦ rfl)
  rw [AddChar.blochPair_mem_blochPairsAbove_nonzeroBlochPairs_iff, hθ]

open scoped Classical in
/-- **The symbol of a function whose average over `T_θ` has the sums over the fibres above the
cosets of a coarse character, on another reading of the lattice**: as
`planeWaveSymbol_eq_sum_of_hasPlaneWaveFibreSum_blochPairsAbove`, with `F ∘ P_θ` near `0` a
function `F'` of the fields of `(ℤ/K')^4`, `K = K'`, read on `(ℤ/K)^4`, which has the sum `g` over
the fibres of the pairs above the cosets `𝒪 ≠ ℤψ` at the transported label and the transported
translations.  The symbol of `F` at `θ` is `K⁻⁴ Σ_χ g(χ')` over the characters `χ` with
`χ ∘ φ ∉ ℤψ`, `χ'` the character `χ` read on `(ℤ/K')^4`. -/
theorem planeWaveSymbol_eq_sum_of_hasPlaneWaveFibreSum_blochPairsAbove_cast (e : K = K')
    {H : Type*} [AddCommGroup H] [Fintype H] {φ : H →+ Site K} {ψ : AddChar H ℂ} {θ : Site K}
    (hθ : (planeWave θ).compAddMonoidHom φ = ψ) {F : (Fin 4 × Site K → E) → ℝ}
    {F' : (Fin 4 × Site K' → E) → ℝ} {g : AddChar (Site K') ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    (hF : ContDiffAt ℝ 2 F 0)
    (hF' : F ∘ planeWaveAverage E θ =ᶠ[𝓝 0] fun B ↦ F' (B ∘ Site.bondCastEquiv e.symm))
    (h : HasPlaneWaveFibreSum F' (θ.cast e) ({χ | (planeWave (θ.cast e)).blochPair χ ∈
      AddChar.blochPairsAbove ((Site.castAddEquiv e).toAddMonoidHom.comp φ) (planeWave (θ.cast e))
        ((planeWave (θ.cast e)).compAddMonoidHom
          ((Site.castAddEquiv e).toAddMonoidHom.comp φ)).nonzeroBlochPairs}.indicator g)) :
    planeWaveSymbol F θ =
      ((K : ℂ) ^ 4)⁻¹ • ∑ χ : AddChar (Site K) ℂ with χ.compAddMonoidHom φ ∉
        AddSubgroup.zmultiples ψ,
          g (χ.compAddMonoidHom (Site.castAddEquiv e.symm).toAddMonoidHom) := by
  subst e
  exact planeWaveSymbol_eq_sum_of_hasPlaneWaveFibreSum_blochPairsAbove hθ hF hF' h

end CoreLean.WilsonLoop
