import CoreLean.LCM2
import CoreLean.LP3g

/-! # `lem:critical-membership`, LCM3: a critical configuration is its own derived configuration

Proof of `lem:critical-membership`, the first assertion: "`U|_Z` is a minimal configuration of the [minimal sequence of
`Z`] for this data [`prop:comparison`(i)]. By the uniqueness of `thm:minimiser`(ii) on the support `Z`, it differs from
the minimal configuration `U_0` of `def:derived-minimiser` by a gauge transformation which is trivial on `𝐁_m(Z)`. Since
the deviation of the data of `U` from itself vanishes, `U_{m,Z}(U; U)` is the configuration `eq:moved-minimiser` at
`B = 0`, which is `U_0`." At a chart `d` at `(U|_Z, U|_Z)`: `d.moved 0 = U₀` (`chart_critical_self`,
`chart_wB_self`); `U|_Z` is minimal (`restrict_minimal_of_critical`, with the data of `U` and of `U|_Z` equal on the
layer bonds of the support, `supportSetting_restricted_data`); `minimal_gauge_rel` relates `U₀` and `U|_Z`.
* `minimalDomain_subset`, `chart_moved_self_base`, `critical_derived_self`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-- `Ω_i(X) ⊂ X` for `i ≥ 1`. -/
theorem minimalDomain_subset (S : SeqDom) (m₁ mc : ℕ) (X : Set (Tor (ellT S.L S.mT))) :
    ∀ i, 1 ≤ i → minimalDomain S m₁ mc X i ⊆ X
  | 0, h => absurd h (by norm_num)
  | 1, _ => minimalDomain_one_subset S m₁ mc X
  | i + 2, _ => (minimalDomain_succ_subset S m₁ mc X (i + 1)).trans (minimalDomain_subset S m₁ mc X (i + 1) (by omega))

variable {G : GaugeGroup N} {hG : G.LieInput} {Q : SeqDom} {P : DerivedConstants hG Q.L} {hm : P.m₁ ≤ Q.mM}
  {Y : Set (Tor (ellT Q.L Q.mT))}

local notation "T" => retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)
local notation "Yf" => SeqDom.ef T ⁻¹' Y

/-- **The configuration of a chart at `(V, V)` is its base.** -/
theorem chart_moved_self_base {V : SupportedConfig T Yf N} (d : SupportChart hG Q P hm Y V V) :
    d.moved (supportDeviation hG Q P hm Y V V) = supportedConfigValue T Yf d.U₀ := by
  rw [chart_moved_self, chart_critical_self, chart_wB_self]
  funext μ x
  simp [Config.gauge]

/-- **`lem:critical-membership`, the first assertion, at a chart**: for a critical field `U'` of a sequence `S` whose
domains contain those of `Q`, and a chart at `(U'|_Y, U'|_Y)`, the configuration of the chart is `(U'|_Y)^u` on the
bonds of `Y`, with `u` with values in `G` and trivial on the determining set. -/
theorem critical_derived_self (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN)) {S : SeqDom}
    (hRMS : 2 * S.L ≤ S.R * S.L ^ S.mM) (hL : S.L = (T).L) (hk : S.k = (T).k) (hmT : S.mT = (T).mT)
    (hNest : ∀ j (x : Site (SequenceAverages.N0 S)),
      (T).ef (retained_comparison_lattice_size S (T) hL hk hmT ▸ x) ∈ (T).Ω j → S.ef x ∈ S.Ω j)
    (hcol : SupportCollar T Yf) (hRM : 2 * (T).L ≤ (T).R * (T).L ^ (T).mM)
    (U' : Config N (SequenceAverages.N0 S)) (haV0 : 0 ≤ P.aV0) (hReg : RegularField S hG U' P.aV0)
    (hCrit : CriticalField S hG U') {α : ℝ}
    (hOrb : RetainedSupportedMinimalOrbitAt hG T Yf
      (supportData hG Q P hm Y (restrictSupport T Yf (retained_comparison_lattice_size S (T) hL hk hmT ▸ U')))
      P.aV0 α)
    (d : SupportChart hG Q P hm Y (restrictSupport T Yf (retained_comparison_lattice_size S (T) hL hk hmT ▸ U'))
      (restrictSupport T Yf (retained_comparison_lattice_size S (T) hL hk hmT ▸ U'))) :
    ∃ u : Site (SequenceAverages.N0 (T)) → GLN, (∀ x, u x ∈ G.carrier) ∧ FixesDetermining T u ∧
      restrictSupport T Yf (d.moved (supportDeviation hG Q P hm Y
        (restrictSupport T Yf (retained_comparison_lattice_size S (T) hL hk hmT ▸ U'))
        (restrictSupport T Yf (retained_comparison_lattice_size S (T) hL hk hmT ▸ U')))) =
        gaugeSupportedConfig T Yf u (restrictSupport T Yf (retained_comparison_lattice_size S (T) hL hk hmT ▸ U')) := by
  have hdata : ∀ c ∈ retainedLayerBonds T ((T).ef '' Yf),
      supportData hG Q P hm Y (restrictSupport T Yf (retained_comparison_lattice_size S (T) hL hk hmT ▸ U' : Config N (SequenceAverages.N0 (T)))) c = layerData T (retained_comparison_lattice_size S (T) hL hk hmT ▸ U' : Config N (SequenceAverages.N0 (T))) c :=
    fun c hc => supportSetting_restricted_data T Yf hcol hRM (retained_comparison_lattice_size S (T) hL hk hmT ▸ U' : Config N (SequenceAverages.N0 (T))) c hc
  have hOrb' := orbit_congr hdata hOrb
  obtain ⟨hMinR, -⟩ := restrict_minimal_of_critical G hG hGc hconn hRMS T hL hk hmT hNest Yf hcol hRM U' haV0 hReg
    hCrit hOrb'
  have hMin0 : SupportedMinimalField T hG Yf P.aV0 (layerData T (retained_comparison_lattice_size S (T) hL hk hmT ▸ U' : Config N (SequenceAverages.N0 (T)))) d.U₀ :=
    (supportedMinimal_congr hdata d.U₀).1 d.minimal
  obtain ⟨u, hu, hfix, hrel⟩ := minimal_gauge_rel hOrb' hMinR hMin0
  refine ⟨u, hu, hfix, ?_⟩
  rw [chart_moved_self_base, support_config_restrict, ← hrel]

end RetainedSmallField
end CoreLean

end
