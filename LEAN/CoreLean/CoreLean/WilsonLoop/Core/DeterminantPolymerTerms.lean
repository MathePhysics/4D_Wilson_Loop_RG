import CoreLean.WilsonLoop.Core.DeterminantPolymers
import CoreLean.WilsonLoop.Core.SiteNeighbourhood
import CoreLean.WilsonLoop.Core.StepWalks
import CoreLean.WilsonLoop.Core.WalkParameters
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.TraceCompression

/-!
# The determinant terms of a step — `lem:determinant-polymers`, `eq:determinant-term`

The Core's `lem:determinant-polymers` (`Continuum Limit Drafts/BALABAN_CORE.tex`) forms, from the
family of walk terms of `log(Γ_S/γ_r)` (`lem:logarithm-walks`, the field `log` of `StepWalks`),
for each bond `b ∈ S` the function of the parameters
`𝗅_b(s) = tr(Z ↦ (ℒ_b(s)(Z 1_b))(b))`, the trace on `𝔤^c` of the diagonal entry at `b` of the
operator with parameters `ℒ_b(s)` whose parameters are those of the cubes of `π_{n+1}` other than
the cube `𝗄_b` of the first end of `b`, a walk `ω` carrying the product of the parameters of the
cubes which meet `X⁺(ω)`, the points within the `ℓ^∞`-distance `a_n` of `X(ω)` (the remark after
`lem:walk-expansion-parameters`).  The determinant terms `𝖤^d(X)` of `eq:determinant-term` are the
terms `determinantTerm` of `Core/DeterminantPolymers.lean` of these functions.

## Main definitions

* `CoreLean.WilsonLoop.diagEntry A c`, `CoreLean.WilsonLoop.entryTrace hG A c`: the diagonal entry
  `Z ↦ (A(Z 1_c))(c)` of an operator on the data, as a linear map of the matrices, and its trace on
  `𝔤^c` (`LinearMap.traceCompression`).
* `CoreLean.WalkFamilies.RWalk.plusCubes g ρ ω`: the cubes of a grid `g` of the fine lattice which
  meet `X⁺(ω)`, the sites within the `ℓ^∞`-distance `ρ` of `X(ω)`;
  `CoreLean.WilsonLoop.cubeParam g ρ Y_c s ω`: the parameter `s_ω` of `eq:parameter-operator`, the
  product of the `s(Δ)` over these cubes outside the centre `Y_c`.
* `CoreLean.WilsonLoop.WalkTermFamily.logTrace`: the function `𝗅_c(s)` of a family from data to
  data at a layer bond `c`, the series of the traces of the diagonal entries of its terms.
* `CoreLean.WilsonLoop.WalkTermFamily.determinantPolymerTerm`: `𝖤^d(X)`.
* `CoreLean.WilsonLoop.layerBondsOf S n S_b`: the bonds of the layer `n` of the bonds of
  `S_b ⊆ 𝖻^*(𝒪)`, on which `1_S` (`restrS`) keeps the data.
* `CoreLean.WilsonLoop.CubeGrid.innerSites g X`: the set `X⁻` of the sites of the union `X` of
  cubes at the distance at least `a_0` from its complement.
* `CoreLean.WilsonLoop.DeterminantSetting`: the setting of `lem:determinant-polymers` (the
  parameters of the cubes of `π_{n+1}`, the rate of the family against `κ₁`).

## Main statements

* `WalkTermFamily.IsExpansion.hasSum_entryTrace`, `WalkTermFamily.IsExpansion.logTrace_one`: for an
  expansion of `K`, the traces of the diagonal entries of the terms sum to that of `K`, and
  `𝗅_c(1) = tr K[c, c]` (`lem:walk-expansion-parameters`(iii)).
* `WalkTermFamily.IsExpansion.sum_determinantPolymerTerm`: **`lem:determinant-polymers`(iii), the
  sum**: `Σ_X 𝖤^d(X) = -½ Σ_{c ∈ S} tr K[c, c]` for a family which is an expansion of `K`, when the
  functions `𝗅_c` are holomorphic on a polydisc of a radius `r > 1`.
* `entryTrace_eq_of_isLogOn`: two logarithms of `Γ_S/γ_r` on the data with values in `𝔤` have the
  same diagonal traces on `S`.
* `IsLogWalks.logTrace_analytic_bound`: the functions `𝗅_c` of the family of the logarithm are
  holomorphic, and bounded by `dim 𝔤 e^{16(κ₁ + 1)} N_𝒟 C_log` on the parameters of a polymer
  (the proof of `lem:determinant-polymers`, "The functions `𝗅_b`"); `sorry`, see below.
* `IsLogWalks.isBondComponentLocal_logTrace`: they read only the parameters of the component of
  `𝗄_c` (the proof of `lem:determinant-polymers`(i)); `sorry`.
* `IsLogWalks.sum_determinantPolymerTerm_of_isLogOn`,
  `IsLogWalks.sum_domains_determinantPolymerTerm_of_isLogOn`: **`lem:determinant-polymers`(iii)**,
  the identity `Σ_X 𝖤^d(X) = -½ Σ_{c ∈ S} tr X[c, c]` for every logarithm `X` of `Γ_S/γ_r`, at a
  quadruple as in `thm:walks` at which `Γ_S` is symmetric and positive definite, summed over all
  the unions of cubes or over the polymers.
* `IsLogWalks.norm_determinantPolymerTerm_le`: **`lem:determinant-polymers`(ii), the bound**
  `|𝖤^d(X)| ≤ ½ m F e^{κ₁ - 1} #X e^{-(κ₁ - 1)#X}` at the quadruples admissible on `X⁻`, with
  `F = dim 𝔤 e^{16(κ₁ + 1)} N_𝒟 C_log` and `m` the number of bonds of `S` with first end in a cube.

## Implementation notes

* **`𝗅_c(s)` is the series of the traces.**  The Core's `𝗅_b(s)` is the trace of the diagonal entry
  of `ℒ_b(s) = Σ_ι s_ι ℒ_ι`, whose series converges absolutely (`lem:walk-expansion-parameters`(i));
  the trace being linear, it is `Σ_ι s_ι tr ℒ_ι[b, b]`, the definition here
  (`WalkTermFamily.logTrace`), which needs no convergence to be stated.
* **The trace on `𝔤^c`** is the trace of the compression to `𝔤^c` (`GaugeGroup.lieCSubmodule`)
  along a chosen complement (`LinearMap.traceCompression`), which is the trace of the restriction
  for the maps which map `𝔤^c` to itself, as the terms of the families of the step do at the
  admissible quadruples (`IsDataFamilyOn.mapsToOn`).
* **The cubes of `π_{n+1}`** are those of a grid `g : CubeGrid (N0 T)` of the fine lattice, and
  `X⁺(ω)` is the set of the fine sites within the `ℓ^∞`-distance `ρ = a_n / a_0` of `X(ω)`; a cube
  meets `X⁺(ω)` if it contains one of its sites (upstream's convention for `walkParam`, the sets of
  the walks being sets of fine sites).  The definitions take `g` and `ρ` as arguments; the step has
  `g = π_{n+1}`, of side `M a_{n+1} = L^{m + n} a_0` with `L^m = LM`, and `ρ = L^n`
  (`DeterminantSetting`).
* **`lem:walk-expansion-parameters` for these parameters is not formalised.**  The Core states it
  holds for the parameters of `π_{n+1}` "with the same proofs" (the remark after the lemma); our
  `Core/WalkParameters.lean` proves it for upstream's parameters of `π_n` meeting `X(ω)`.  The
  holomorphy and the bound of the functions `𝗅_c` which the proof of `lem:determinant-polymers`
  draws from it are the named theorem `IsLogWalks.logTrace_analytic_bound`, and the locality of
  the proof of (i) is `IsLogWalks.isBondComponentLocal_logTrace`, both with a `sorry`.
* **(iii) stops at the traces of the diagonal entries.**  The identification of
  `Σ_{c ∈ S} tr X[c, c]` with the trace of the logarithm on the real space of the data on `S` with
  values in `𝔤`, and the Gaussian integral of `eq:determinant-polymers`, are left to the next
  step.

## References

* Core, `lem:determinant-polymers`, `eq:determinant-term`, `eq:determinant-term-bound`,
  `lem:logarithm-walks`, `def:parameter-operators`, `eq:parameter-operator`,
  `lem:walk-expansion-parameters` and the remark after it.
-/

open scoped Matrix Matrix.Norms.L2Operator

open Finset Metric

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge

variable {N : ℕ} {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R}
  {ΩD : Set (Tor (ellT T.L T.mT))} {hD : GridDirichlet T hM hR ΩD} {RW : ℕ}

open Classical in
/-- **The cubes of a grid which meet `X⁺(ω)`** (Core, the remark after
`lem:walk-expansion-parameters`): the cubes of `g` which contain a site of the fine lattice within
the `ℓ^∞`-distance `ρ` of `X(ω)` (`CubeGrid.meeting`, `siteNbhd`).  For the step, `g = π_{n+1}` and
`ρ = a_n / a_0`. -/
def RWalk.plusCubes (g : CoreLean.WilsonLoop.CubeGrid (SequenceAverages.N0 T)) (ρ : ℕ)
    (ω : RWalk hD RW) : Finset g.Idx :=
  g.meeting (CoreLean.WilsonLoop.siteNbhd {x | x ∈ ω.X} ρ)

end CoreLean.WalkFamilies

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies RetainedUnit
  MultiscaleAverages ContinuousLinearMap Blocks RetainedGauge

/-! ### The diagonal entries and their traces -/

section Entry

variable {N : ℕ} {T : SeqDom}

open Classical in
/-- **The diagonal entry `Z ↦ (A(Z 1_c))(c)`** of an operator on the data on the layers at the
layer bond `c` (upstream's `WalkFamilies.entry A c c`), as a linear map of the matrices. -/
def diagEntry
    (A : (LBond T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond T → Matrix (Fin N) (Fin N) ℂ))
    (c : LBond T) : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ :=
  LinearMap.proj c ∘ₗ A.toLinearMap ∘ₗ LinearMap.single ℂ (fun _ ↦ Matrix (Fin N) (Fin N) ℂ) c

theorem diagEntry_apply
    (A : (LBond T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond T → Matrix (Fin N) (Fin N) ℂ))
    (c : LBond T) (Z : Matrix (Fin N) (Fin N) ℂ) : diagEntry A c Z = entry A c c Z := by
  classical
  simp [diagEntry, entry]

/-- **A linear map of the matrices is determined on `𝔤^c` by its values on `𝔤`**, `𝔤^c` being
`𝔤 + i𝔤` (`GaugeGroup.lieC`). -/
theorem _root_.CoreLean.GaugeGroup.eqOn_lieC_of_eqOn_lie {G : GaugeGroup N} {M : Type*}
    [AddCommGroup M] [Module ℂ M] {f f' : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] M}
    (h : Set.EqOn f f' G.lie) : Set.EqOn f f' G.lieC := by
  rintro _ ⟨A, hA, B, hB, rfl⟩
  simp [h hA, h hB]

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- **The trace on `𝔤^c` of the diagonal entry at `c`** (Core, `lem:determinant-polymers`:
"`tr(Z ↦ (ℒ_b(s)(Z 1_b))(b))`, the trace of a linear map of `𝔤^c`"): the trace of the compression
of the entry to `𝔤^c` (`GaugeGroup.lieCSubmodule`) along a complement
(`LinearMap.traceCompression`), which is the trace of the restriction when the entry maps `𝔤^c`
to itself, whatever the complement (`entryTrace_eq_trace_restrict`). -/
def entryTrace
    (A : (LBond T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond T → Matrix (Fin N) (Fin N) ℂ))
    (c : LBond T) : ℂ :=
  LinearMap.traceCompression (GaugeGroup.lieCSubmodule hG).exists_isCompl.choose_spec
    (diagEntry A c)

/-- For an entry which maps `𝔤^c` to itself, `entryTrace` is the trace of its restriction to
`𝔤^c`. -/
theorem entryTrace_eq_trace_restrict
    {A : (LBond T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond T → Matrix (Fin N) (Fin N) ℂ)}
    {c : LBond T} (h : ∀ Z ∈ GaugeGroup.lieCSubmodule hG, diagEntry A c Z ∈
      GaugeGroup.lieCSubmodule hG) :
    entryTrace hG A c = LinearMap.trace ℂ _ ((diagEntry A c).restrict h) :=
  LinearMap.traceCompression_eq_trace_restrict _ h

/-- **`entryTrace` reads the entry on `𝔤` only**: two operators whose diagonal entries at `c` agree
on `𝔤` have the same trace there. -/
theorem entryTrace_congr
    {A A' : (LBond T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond T → Matrix (Fin N) (Fin N) ℂ)}
    {c : LBond T} (h : ∀ Z ∈ G.lie, entry A c c Z = entry A' c c Z) :
    entryTrace hG A c = entryTrace hG A' c :=
  LinearMap.traceCompression_congr _ fun Z hZ ↦ GaugeGroup.eqOn_lieC_of_eqOn_lie
    (f := diagEntry A c) (f' := diagEntry A' c)
    (fun Z hZ ↦ by simpa only [diagEntry_apply] using h Z hZ) hZ

end Entry

/-! ### The parameters of the cubes meeting `X⁺(ω)` -/

section Param

variable {N : ℕ} {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R}
  {ΩD : Set (Tor (ellT T.L T.mT))} {hD : GridDirichlet T hM hR ΩD} {RW : ℕ}
  (g : CubeGrid (SequenceAverages.N0 T)) (ρ : ℕ)

/-- **The parameter `s_ω`** of a walk (Core, `eq:parameter-operator`, with the parameters of the
cubes of `π_{n+1}` of the remark after `lem:walk-expansion-parameters`): the product of the
parameters `s(Δ)` of the cubes `Δ` of `g` outside the centre `Y_c` which meet `X⁺(ω)`
(`RWalk.plusCubes`). -/
def cubeParam (Yc : Finset g.Idx) (s : g.Idx → ℂ) (ω : RWalk hD RW) : ℂ :=
  ∏ Δ ∈ ω.plusCubes g ρ \ Yc, s Δ

/-- **The parameter is `1` at the parameters `1` outside the centre** (Core,
`lem:walk-expansion-parameters`(iii)). -/
theorem cubeParam_eq_one {Yc : Finset g.Idx} {s : g.Idx → ℂ} (hs : ∀ Δ ∉ Yc, s Δ = 1)
    (ω : RWalk hD RW) : cubeParam g ρ Yc s ω = 1 :=
  prod_eq_one fun Δ hΔ ↦ hs Δ (mem_sdiff.1 hΔ).2

/-- The parameter does not read the parameters of the centre. -/
theorem cubeParam_congr {Yc : Finset g.Idx} {s s' : g.Idx → ℂ} (h : ∀ Δ ∉ Yc, s Δ = s' Δ)
    (ω : RWalk hD RW) : cubeParam g ρ Yc s ω = cubeParam g ρ Yc s' ω :=
  prod_congr rfl fun Δ hΔ ↦ h Δ (mem_sdiff.1 hΔ).2

end Param

/-! ### The functions `𝗅_c` and the determinant terms of a family -/

namespace WalkTermFamily

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM}
  {hR : 12 * T.L ≤ T.R} {ΩD : Set (Tor (ellT T.L T.mT))} {hD : GridDirichlet T hM hR ΩD} {RW : ℕ}
  (F : DataFamily hD RW N) (Φ : Quad T N) (g : CubeGrid (SequenceAverages.N0 T)) (ρ : ℕ)

/-- **The function `𝗅_c(s)`** (Core, `lem:determinant-polymers`) of a family from data to data at
the quadruple `Φ` and the layer bond `c`: the trace on `𝔤^c` of the diagonal entry at `c` of the
operator with parameters `Σ_ι s_ι ℒ_ι`, the parameters being those of the cubes of `g` other than
the cube `𝗄_c` of the first end of `c` (`cubeParam`), written as the series
`Σ_ι s_ι tr ℒ_ι[c, c]` (see the module docstring). -/
def logTrace (c : LBond T) (s : g.Idx → ℂ) : ℂ :=
  ∑' ι, cubeParam g ρ {g.cubeOf (cm c)} s (F.walk ι) * entryTrace hG (F.term ι Φ) c

/-- **`𝖤^d(X)`** (Core, `eq:determinant-term`) of a family from data to data at the quadruple `Φ`,
for the set `S_b` of layer bonds: `-½ Σ_{c ∈ S_b, 𝗄_c ⊆ X} 𝗅_{c, σ(X, c)}`, with the functions
`𝗅_c` of `logTrace` (`determinantTerm`). -/
def determinantPolymerTerm (Sb : Finset (LBond T)) (X : Finset g.Idx) : ℂ :=
  determinantTerm Sb (fun c ↦ g.cubeOf (cm c)) (F.logTrace hG Φ g ρ) X

variable {F Φ} {K : (LBond T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond T → Matrix (Fin N) (Fin N) ℂ)}

/-- **For an expansion of `K`, the traces of the diagonal entries of the terms sum to that of
`K`.** -/
theorem IsExpansion.hasSum_entryTrace (h : F.IsExpansion Φ K) (c : LBond T) :
    HasSum (fun ι ↦ entryTrace hG (F.term ι Φ) c) (entryTrace hG K c) :=
  LinearMap.hasSum_traceCompression _ fun Z ↦ by
    classical
    exact Pi.hasSum.1 (h (Pi.single c Z)) c

/-- **`𝗅_c(1) = tr K[c, c]`** (Core, the proof of `lem:determinant-polymers`(iii), by
`lem:walk-expansion-parameters`(iii)): for an expansion of `K`, at the parameters `1` outside
`𝗄_c`. -/
theorem IsExpansion.logTrace_one (h : F.IsExpansion Φ K) (c : LBond T) :
    F.logTrace hG Φ g ρ c (({g.cubeOf (cm c)}ᶜ : Finset g.Idx).piecewise 1 0) =
      entryTrace hG K c := by
  have hp : ∀ ι, cubeParam g ρ {g.cubeOf (cm c)}
      (({g.cubeOf (cm c)}ᶜ : Finset g.Idx).piecewise 1 0) (F.walk ι) = 1 :=
    fun ι ↦ cubeParam_eq_one g ρ (fun Δ hΔ ↦ by
      rw [piecewise_eq_of_mem _ _ _ (mem_compl.2 hΔ), Pi.one_apply]) (F.walk ι)
  simp only [logTrace, hp, one_mul]
  exact (h.hasSum_entryTrace hG c).tsum_eq

/-- **`lem:determinant-polymers`(iii), the sum, for a family which is an expansion of `K`**: if the
functions `𝗅_c`, `c ∈ S_b`, are holomorphic on a polydisc of a radius `r > 1`, then
`Σ_X 𝖤^d(X) = -½ Σ_{c ∈ S_b} tr K[c, c]`, the sum over all the unions `X` of cubes of `g`. -/
theorem IsExpansion.sum_determinantPolymerTerm (h : F.IsExpansion Φ K) (Sb : Finset (LBond T))
    {r : ℝ} (hr : 1 < r) (hl : ∀ c ∈ Sb, AnalyticOnNhd ℂ (F.logTrace hG Φ g ρ c) (ball 0 r)) :
    ∑ X, F.determinantPolymerTerm hG Φ g ρ Sb X = -(1 / 2 : ℂ) * ∑ c ∈ Sb, entryTrace hG K c := by
  simp only [determinantPolymerTerm, sum_determinantTerm hr hl, smul_eq_mul,
    h.logTrace_one hG g ρ]

end WalkTermFamily

/-! ### The determinant terms of the step -/

section Step

/-- **The sites of `X⁻`** (Core, `lem:determinant-polymers`(ii), `lem:space-admissible`): for a
union `X` of cubes of a grid of the fine lattice, the sites of `X` at the distance at least `a_0`
from its complement, those whose neighbours at the `ℓ^∞`-distance at most `1` lie in `X`. -/
def CubeGrid.innerSites {n : ℕ} (g : CubeGrid n) (X : Finset g.Idx) : Set (Site n) :=
  {x | ∀ y, dinf x y ≤ 1 → g.cubeOf y ∈ X}

open Classical in
/-- **The bonds of the layer `n` of a set `S_b ⊆ 𝖻^*(𝒪)` of bonds of `T^{(n)}`**: the layer bonds
`(n, b₋, μ_b)` of the bonds `b ∈ S_b`, on which the restriction `1_S` keeps the data
(`restrS_apply_layerBondsOf`). -/
def layerBondsOf (S : SeqDom) (n : ℕ) (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) :
    Finset (LBond (oldSeq S n)) :=
  {c | ∃ b ∈ Sb, ((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.1}

open Classical in
/-- `1_S` keeps the data at the layer bonds of `S_b` and annihilates it elsewhere. -/
theorem restrS_apply_layerBondsOf {N : ℕ} (S : SeqDom) (n : ℕ)
    (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)))
    (f : LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ) (c : LBond (oldSeq S n)) :
    restrS S n Sb f c = if c ∈ layerBondsOf S n Sb then f c else 0 := by
  simp only [restrS, LinearMap.coe_toContinuousLinearMap', LinearMap.pi_apply, layerBondsOf,
    mem_filter, mem_univ, true_and]
  split_ifs <;> simp

/-- **The setting of `lem:determinant-polymers`** for the walk sequence `T` (Core, the hypotheses of
the lemma and the first step of its proof): the setting of `def:parameter-operators`(i)
(`ParamSetting`) for the cubes of `π_{n+1}`, whose side is `LM a_n`, so that the exponent `m` of
`ParamSetting` is here that of `L^m = LM`; the grid `g` of these cubes, of side `L^{m + n}` fine
spacings; the distance `ρ = L^n = a_n / a_0` of `X⁺(ω)`; `κ₁ ≥ 1`; and a rate `δ > 0` with
`δ L^m ≥ 2¹⁴(κ₁ + 1)`.  For the family of `lem:logarithm-walks`, of the rate `δ = δ_I / 8`, the
last condition is implied by the Core's `δ_I M ≥ 2¹⁷(κ₁ + 1)`, as `L^m = LM ≥ M`; it is the
condition under which the proof applies `lem:walk-expansion-parameters` (`eq:parameter-walks`)
with `κ₁ + 1` in the place of `κ₁` to the parameters of the cubes of `π_{n+1}`. -/
structure DeterminantSetting (T : SeqDom) (RW m n : ℕ) (g : CubeGrid (SequenceAverages.N0 T))
    (ρ : ℕ) (κ₁ δ : ℝ) : Prop where
  /-- The setting of `def:parameter-operators`(i), with `L^m = LM`. -/
  paramSetting : ParamSetting T RW m n
  /-- The cubes of `π_{n+1}` have the side `LM a_n = L^{m + n} a_0`. -/
  side_eq : g.side = T.L ^ (m + n)
  /-- `X⁺(ω)` is the set of the points within the distance `a_n = L^n a_0` of `X(ω)`. -/
  rho_eq : ρ = T.L ^ n
  /-- `κ₁ ≥ 1`. -/
  one_le : 1 ≤ κ₁
  /-- The rate of the family is positive. -/
  rate_pos : 0 < δ
  /-- `δ L^m ≥ 2¹⁴(κ₁ + 1)`. -/
  rate_large : 2 ^ 14 * (κ₁ + 1) ≤ δ * (T.L : ℝ) ^ m

/-! ### The data with values in `𝔤` and the pairing -/

/-- **The pairing is positive definite on the data with Hermitian values**: for positive weights
`r` and data `u ≠ 0` with Hermitian values, `0 < Re Σ_i r_i tr(u(i) u(i))`. -/
theorem _root_.CoreLean.ConcretePairing.re_wpair_self_pos {N : ℕ} [NeZero N] {ι : Type*}
    [Fintype ι] (r : ι → ℝ) (hr : ∀ i, 0 < r i) {u : ι → Matrix (Fin N) (Fin N) ℂ}
    (hu : ∀ i, (u i)ᴴ = u i) (h0 : u ≠ 0) :
    0 < (ConcretePairing.wpair (fun i ↦ (r i : ℂ)) u u).re := by
  have key : (ConcretePairing.wpair (fun i ↦ (r i : ℂ)) u u).re =
      ∑ i, r i * ((N : ℝ)⁻¹ * ∑ a, ∑ b, Complex.normSq (u i b a)) := by
    simp only [ConcretePairing.wpair_apply, Complex.re_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [show u i * u i = u i * (u i)ᴴ by rw [hu i], ConcretePairing.ntr_mul_conj,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
  obtain ⟨a, b, hab⟩ : ∃ a b, u i a b ≠ 0 := by
    by_contra! h
    exact hi (Matrix.ext h)
  have hnn : ∀ j a', 0 ≤ ∑ b', Complex.normSq (u j b' a') :=
    fun _ _ ↦ sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  rw [key]
  have hN : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N)))
  refine (mul_pos (hr i) (mul_pos hN ?_)).trans_le
    (single_le_sum (f := fun j ↦ r j * ((N : ℝ)⁻¹ * ∑ a, ∑ b, Complex.normSq (u j b a)))
      (fun j _ ↦ mul_nonneg (hr j).le (mul_nonneg hN.le (sum_nonneg fun _ _ ↦ hnn j _)))
      (mem_univ i))
  exact (Complex.normSq_pos.2 hab).trans_le
    ((single_le_sum (f := fun b' ↦ Complex.normSq (u i b' b))
      (fun _ _ ↦ Complex.normSq_nonneg _) (mem_univ a)).trans
      (single_le_sum (f := fun a' ↦ ∑ b', Complex.normSq (u i b' a')) (fun _ _ ↦ hnn i _)
        (mem_univ b)))

/-- **The data with values in `𝔤` are closed under real linear combinations**
(`lem:lie-algebra`). -/
theorem real_smul_add_smul_mem_lieData {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {T : SeqDom}
    {μ ν : LBond T → Matrix (Fin N) (Fin N) ℂ} (hμ : μ ∈ lieData G T) (hν : ν ∈ lieData G T)
    (a b : ℝ) : (a : ℂ) • μ + (b : ℂ) • ν ∈ lieData G T :=
  fun c ↦ hG.add_mem _ (G.smul_mem_lie (hμ c) a) _ (G.smul_mem_lie (hν c) b)

/-- **The pairing `⟨μ, ν⟩ = Σ_c tr μ(c)ν(c)` is positive definite on the data with values in
`𝔤`**, the elements of `𝔤` being Hermitian. -/
theorem re_wpair_one_pos_of_mem_lieData {N : ℕ} [NeZero N] {G : GaugeGroup N} {T : SeqDom}
    {μ : LBond T → Matrix (Fin N) (Fin N) ℂ} (hμ : μ ∈ lieData G T) (h0 : μ ≠ 0) :
    0 < (ConcretePairing.wpair 1 μ μ).re := by
  rw [show (1 : LBond T → ℂ) = fun _ ↦ ((1 : ℝ) : ℂ) by ext; simp]
  exact ConcretePairing.re_wpair_self_pos _ (fun _ ↦ one_pos) (fun c ↦ (hμ c).1) h0

/-- **Two logarithms of `Γ_S/γ_r` on the data with values in `𝔤` have the same diagonal traces on
`S`** (Core, the proof of `lem:determinant-polymers`(iii)): for operators `X`, `X'` which are
logarithms of `A` on the data on `S` with values in `𝔤` (`ContinuousLinearMap.IsLogOn`), the
traces on `𝔤^c` of their diagonal entries at a layer bond of `S` agree, by the uniqueness of the
logarithm there (`ContinuousLinearMap.IsLogOn.eqOn`). -/
theorem entryTrace_eq_of_isLogOn {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    {S : SeqDom} {n : ℕ} {Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))}
    {A X X' : (LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ)}
    (hX : IsLogOn (restrS S n Sb) (lieData G (oldSeq S n)) (ConcretePairing.wpair 1) A X)
    (hX' : IsLogOn (restrS S n Sb) (lieData G (oldSeq S n)) (ConcretePairing.wpair 1) A X')
    {c : LBond (oldSeq S n)} (hc : c ∈ layerBondsOf S n Sb) :
    entryTrace hG X c = entryTrace hG X' c := by
  classical
  refine entryTrace_congr hG fun Z hZ ↦ ?_
  have hmem : (Pi.single c Z : LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ) ∈
      lieData G (oldSeq S n) ∩ Function.fixedPoints (restrS S n Sb) := by
    refine ⟨fun c' ↦ ?_, funext fun c' ↦ ?_⟩
    · rcases eq_or_ne c' c with rfl | h
      · simpa using hZ
      · simpa [h] using G.zero_mem_lie
    · rw [restrS_apply_layerBondsOf]
      split_ifs with h
      · rfl
      · rw [Pi.single_eq_of_ne fun h' ↦ h (by rwa [h'])]
  exact congrFun (IsLogOn.eqOn (fun μ hμ ν hν a b ↦ real_smul_add_smul_mem_lieData hG hμ hν a b)
    (fun μ _ ν _ ↦ ConcretePairing.wpair_symm 1 μ ν)
    (fun μ hμ h0 ↦ re_wpair_one_pos_of_mem_lieData hμ.1 h0) hX hX' hmem) c

/-! ### The determinant terms of the family of the logarithm -/

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {n mw : ℕ}
  {hmw : mw ≤ S.mM} {hC : RetainedBaseCells (oldSeq S n) mw}
  {hM : 12 ≤ (retainedBaseReblock (oldSeq S n) mw hmw hC).L ^
    (retainedBaseReblock (oldSeq S n) mw hmw hC).mM}
  {hR : 12 * (retainedBaseReblock (oldSeq S n) mw hmw hC).L ≤
    (retainedBaseReblock (oldSeq S n) mw hmw hC).R}
  {hD : GridDirichlet (retainedBaseReblock (oldSeq S n) mw hmw hC) hM hR Set.univ} {RW : ℕ}
  {Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))}
  {𝔔 : DomFamily (S := retainedBaseReblock (oldSeq S n) mw hmw hC) (hM := hM) (hR := hR) (N := N)}
  {aw rM γr B δ : ℝ} {F : DataFamily hD RW N} {m : ℕ}
  {g : CubeGrid (SequenceAverages.N0 (retainedBaseReblock (oldSeq S n) mw hmw hC))} {ρ : ℕ}
  {κ₁ : ℝ}

/-- **The functions `𝗅_c` of the family of the logarithm** (Core, the proof of
`lem:determinant-polymers`, "The functions `𝗅_b`", from `lem:walk-expansion-parameters`(i)–(iii)
for the parameters of the cubes of `π_{n+1}` which meet `X⁺(ω)`, the remark after that lemma): in
the setting of the lemma (`DeterminantSetting`), for the family of `lem:logarithm-walks` with the
constants `(C_log, 0, δ)` on local domains and `c ∈ S`:
(a) at a quadruple as in `thm:walks` on the torus, `𝗅_c` is holomorphic on the polydisc
`|s(Δ)| < e^{κ₁ + 1}`;
(b) for a union `X ∋ 𝗄_c` of cubes and a quadruple admissible on `X⁻`, `𝗅_c` read on the
parameters of `σ(X, c)` is holomorphic on that polydisc and bounded there by
`dim 𝔤 e^{16(κ₁ + 1)} N_𝒟 C_log`.

The proof is that of `lem:walk-expansion-parameters` (`Core/WalkParameters.lean`,
`Core/WalkParametersHolomorphy.lean`) for these parameters, by `eq:parameter-walks` for them with
`κ₁ + 1` in the place of `κ₁` (which `δ L^m ≥ 2¹⁴(κ₁ + 1)` allows), with the block bound at
`y = y' = c₋` and the trace bounded by `dim 𝔤` times the norm. -/
theorem IsLogWalks.logTrace_analytic_bound (hF : IsLogWalks hG Sb 𝔔 aw rM γr B δ F)
    (h𝔔 : IsLocalDomains G 𝔔)
    (hset : DeterminantSetting (retainedBaseReblock (oldSeq S n) mw hmw hC) RW m n g ρ κ₁ δ)
    {c : LBond (oldSeq S n)} (hc : c ∈ layerBondsOf S n Sb) :
    (∀ Φ, IsWalkQuad G hD RW 𝔔 aw Φ →
      AnalyticOnNhd ℂ (F.logTrace hG Φ g ρ c) (ball 0 (Real.exp (κ₁ + 1)))) ∧
    ∀ (X : Finset g.Idx) Φ, g.cubeOf (cm c) ∈ X →
      WalkFamilies.Admissible hD RW 𝔔 (g.innerSites X) Φ →
      AnalyticOnNhd ℂ (fun s ↦ F.logTrace hG Φ g ρ c ((X.erase (g.cubeOf (cm c))).piecewise s 0))
        (ball 0 (Real.exp (κ₁ + 1))) ∧
      ∀ s ∈ ball (0 : g.Idx → ℂ) (Real.exp (κ₁ + 1)),
        ‖F.logTrace hG Φ g ρ c ((X.erase (g.cubeOf (cm c))).piecewise s 0)‖ ≤
          Module.finrank ℂ (GaugeGroup.lieCSubmodule hG) * Real.exp (16 * (κ₁ + 1)) *
            countND RW * B := by
  sorry

/-- **The functions `𝗅_c` of the family of the logarithm read only the parameters of the component
of `𝗄_c`** (Core, the proof of `lem:determinant-polymers`(i)): in the setting of the lemma, at a
quadruple as in `thm:walks` on the torus, for parameters `s` vanishing outside `σ`, a term of
`ℒ_c(s)` which contributes to `𝗅_c(s)` has the first end of `c` in the first enlarged cube of its
walk ((W1)), and the cubes of `π_{n+1}` which meet its set `X⁺(ω)` form a connected union which
contains `𝗄_c` and lies in `𝗄_c ∪ ⋃σ`; so `𝗅_c(s)` depends on `s(Δ)` only for the cubes `Δ` of the
component of `𝗄_c` in `𝗄_c ∪ ⋃σ` (`IsBondComponentLocal`). -/
theorem IsLogWalks.isBondComponentLocal_logTrace (hF : IsLogWalks hG Sb 𝔔 aw rM γr B δ F)
    (h𝔔 : IsLocalDomains G 𝔔)
    (hset : DeterminantSetting (retainedBaseReblock (oldSeq S n) mw hmw hC) RW m n g ρ κ₁ δ)
    {Φ : Quad (retainedBaseReblock (oldSeq S n) mw hmw hC) N} (hΦ : IsWalkQuad G hD RW 𝔔 aw Φ) :
    IsBondComponentLocal (layerBondsOf S n Sb) (fun c ↦ g.cubeOf (cm c))
      (F.logTrace hG Φ g ρ) := by
  sorry

/-- **The identity `Tr log(Γ_S/γ_r) = -2 Σ_X 𝖤^d(X)` of the proof of
`lem:determinant-polymers`(iii)**, summed over all the unions `X` of cubes of `π_{n+1}`: in the
setting of the lemma, at a quadruple as in `thm:walks` and a coordinate setting of the step at
which `Γ_S(𝐔, 𝐉)` is symmetric and positive definite on the data with values in `𝔤`, for every
logarithm `X` of `Γ_S/γ_r` there (`ContinuousLinearMap.IsLogOn`),
`Σ_Y 𝖤^d(Y) = -½ Σ_{c ∈ S} tr X[c, c]`, the traces on `𝔤^c` of the diagonal entries of `X`.  The
family is an expansion of one such logarithm (`IsLogWalks`), and the traces of the diagonal entries
on `S` do not depend on the logarithm (`entryTrace_eq_of_isLogOn`).  That `Σ_c tr X[c, c]` is the
trace of `X` on the real space of the data on `S` with values in `𝔤`, and the Gaussian integral of
`eq:determinant-polymers`, are the next step. -/
theorem IsLogWalks.sum_determinantPolymerTerm_of_isLogOn (hF : IsLogWalks hG Sb 𝔔 aw rM γr B δ F)
    (h𝔔 : IsLocalDomains G 𝔔)
    (hset : DeterminantSetting (retainedBaseReblock (oldSeq S n) mw hmw hC) RW m n g ρ κ₁ δ)
    {Φ : Quad (retainedBaseReblock (oldSeq S n) mw hmw hC) N} (hΦ : IsWalkQuad G hD RW 𝔔 aw Φ)
    {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n} (hσ : IsStepCoord S n rM Φ.U σ)
    (hpos : IsSymmPosDefOn (restrS S n Sb) (lieData G (oldSeq S n)) (ConcretePairing.wpair 1)
      (GammaS hG S n Set.univ Φ.U Φ.J σ Sb))
    {X : (LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ)}
    (hX : IsLogOn (restrS S n Sb) (lieData G (oldSeq S n)) (ConcretePairing.wpair 1)
      ((γr⁻¹ : ℂ) • GammaS hG S n Set.univ Φ.U Φ.J σ Sb) X) :
    ∑ Y, F.determinantPolymerTerm hG Φ g ρ (layerBondsOf S n Sb) Y =
      -(1 / 2 : ℂ) * ∑ c ∈ layerBondsOf S n Sb, entryTrace hG X c := by
  obtain ⟨X₀, hX₀, hexp⟩ := hF.isExpansion Φ hΦ σ hσ hpos
  rw [hexp.sum_determinantPolymerTerm hG g ρ _ (r := Real.exp (κ₁ + 1))
    (Real.one_lt_exp_iff.2 (by linarith [hset.one_le]))
    fun c hc ↦ (hF.logTrace_analytic_bound h𝔔 hset hc).1 Φ hΦ]
  exact congrArg _ (sum_congr rfl fun c hc ↦ entryTrace_eq_of_isLogOn hG hX₀ hX hc)

/-- **`lem:determinant-polymers`(iii), the sum over the polymers**: in the setting of
`IsLogWalks.sum_determinantPolymerTerm_of_isLogOn`, `Σ_Y 𝖤^d(Y) = -½ Σ_{c ∈ S} tr X[c, c]` with the
sum over the polymers `Y` of `π_{n+1}` (`Cubes.domains`), the other unions contributing nothing
(`lem:determinant-polymers`(i), `IsLogWalks.isBondComponentLocal_logTrace`). -/
theorem IsLogWalks.sum_domains_determinantPolymerTerm_of_isLogOn
    (hF : IsLogWalks hG Sb 𝔔 aw rM γr B δ F) (h𝔔 : IsLocalDomains G 𝔔)
    (hset : DeterminantSetting (retainedBaseReblock (oldSeq S n) mw hmw hC) RW m n g ρ κ₁ δ)
    {Φ : Quad (retainedBaseReblock (oldSeq S n) mw hmw hC) N} (hΦ : IsWalkQuad G hD RW 𝔔 aw Φ)
    {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n} (hσ : IsStepCoord S n rM Φ.U σ)
    (hpos : IsSymmPosDefOn (restrS S n Sb) (lieData G (oldSeq S n)) (ConcretePairing.wpair 1)
      (GammaS hG S n Set.univ Φ.U Φ.J σ Sb))
    {X : (LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ)}
    (hX : IsLogOn (restrS S n Sb) (lieData G (oldSeq S n)) (ConcretePairing.wpair 1)
      ((γr⁻¹ : ℂ) • GammaS hG S n Set.univ Φ.U Φ.J σ Sb) X) :
    ∑ Y ∈ Cubes.domains g.num, F.determinantPolymerTerm hG Φ g ρ (layerBondsOf S n Sb) Y =
      -(1 / 2 : ℂ) * ∑ c ∈ layerBondsOf S n Sb, entryTrace hG X c := by
  rw [← hF.sum_determinantPolymerTerm_of_isLogOn h𝔔 hset hΦ hσ hpos hX]
  exact sum_domains_determinantTerm (hF.isBondComponentLocal_logTrace h𝔔 hset hΦ)
    (Real.one_lt_exp_iff.2 (by linarith [hset.one_le]))
    fun c hc ↦ (hF.logTrace_analytic_bound h𝔔 hset hc).1 Φ hΦ

/-- **`lem:determinant-polymers`(ii), the bound `eq:determinant-term-bound`** for the family of the
logarithm: in the setting of the lemma, if every cube of `π_{n+1}` contains the first ends of at
most `m'` bonds of `S` (the Core's `4(LM + 1)⁴`), then at every quadruple admissible on `X⁻`,
`|𝖤^d(X)| ≤ ½ m' F e^{κ₁ - 1} #X e^{-(κ₁ - 1)#X}`, `F = dim 𝔤 e^{16(κ₁ + 1)} N_𝒟 C_log`; the
Core's `C_det = 2(LM + 1)⁴ dim 𝔤 e^{17(κ₁ + 1)} N_𝒟 C_log` bounds `½ m' F e^{κ₁ - 1}`. -/
theorem IsLogWalks.norm_determinantPolymerTerm_le (hF : IsLogWalks hG Sb 𝔔 aw rM γr B δ F)
    (h𝔔 : IsLocalDomains G 𝔔)
    (hset : DeterminantSetting (retainedBaseReblock (oldSeq S n) mw hmw hC) RW m n g ρ κ₁ δ)
    {m' : ℕ} (hm' : ∀ Δ, #{c ∈ layerBondsOf S n Sb | g.cubeOf (cm c) = Δ} ≤ m')
    {X : Finset g.Idx} {Φ : Quad (retainedBaseReblock (oldSeq S n) mw hmw hC) N}
    (hΦ : WalkFamilies.Admissible hD RW 𝔔 (g.innerSites X) Φ) :
    ‖F.determinantPolymerTerm hG Φ g ρ (layerBondsOf S n Sb) X‖ ≤
      1 / 2 * m' * (Module.finrank ℂ (GaugeGroup.lieCSubmodule hG) * Real.exp (16 * (κ₁ + 1)) *
        countND RW * B) * Real.exp (κ₁ - 1) * #X * Real.exp (-(κ₁ - 1) * #X) := by
  have hl := fun c (hc : c ∈ layerBondsOf S n Sb) (hcX : g.cubeOf (cm c) ∈ X) ↦
    (hF.logTrace_analytic_bound h𝔔 hset hc).2 X Φ hcX hΦ
  have hsub : ball (0 : g.Idx → ℂ) (Real.exp κ₁) ⊆ ball 0 (Real.exp (κ₁ + 1)) :=
    ball_subset_ball (Real.exp_le_exp.2 (by linarith))
  have hB : 0 ≤ B := IsWalkFamily.majorant_nonneg hF.isFamily
  refine norm_determinantTerm_le_of_card_le hset.one_le (by unfold countND; positivity) hm'
    (fun c hc hcX ↦ (hl c hc hcX).1.mono hsub) fun c hc hcX s hs ↦ (hl c hc hcX).2 s (hsub hs)

end Step

end CoreLean.WilsonLoop
