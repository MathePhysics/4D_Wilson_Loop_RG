module

public import CoreLean.LAVIc
public import CoreLean.WilsonLoop.Core.ChainHypotheses
public import CoreLean.WilsonLoop.Core.CriticalExpansionGrid
public import CoreLean.WilsonLoop.Core.CubeTestLocality
public import CoreLean.WilsonLoop.Core.MinimiserRegime
public import CoreLean.WilsonLoop.Core.RegularFieldsRestrict
public import CoreLean.WilsonLoop.Core.SupportBackgroundBase
public import CoreLean.WilsonLoop.Core.SupportLayerData

/-!
# A critical configuration about a field of a set `𝔘(α₀)` — `lem:critical-expansion`

`lem:critical-expansion` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`): let `U₀ ∈ 𝔘(α₀)`, not
assumed critical, and let `U ∈ 𝔘(α₀)` be critical for its own averages `V`, equal to `U₀` off the
support, in the axial gauge of `U₀`, with `‖V(c)V₀(c)⁻¹ - 1‖ ≤ α₁` for the averages `V₀` of `U₀`,
where `α₀`, `α₁` satisfy `eq:critical-expansion-smallness`.  Then `U = (e^{ia₀𝓗(𝔟)}U₀)^u`,
`𝔟 = 𝖻(V, V₀)`, with an admissible gauge transformation `u`, and the field `𝓗(𝔟)` is in the Landau
gauge of `U₀` and has the bounds `eq:landau-bounds` with `ε = C_pf α₀ + α₁`.  The chain of the
operation `𝐑` uses it at the base `U_{1,2}`, which is not critical for the sequence of the label
(`lem:third-link-identity`).

## Main definitions

* `CoreLean.WilsonLoop.HasCriticalExpansion K hr hG P Kc`: the lemma at the numbers `K` of
  `thm:minimiser`, `P` of `thm:propagators` and `Kc` of `eq:critical-expansion-smallness`, for every
  sequence of domains and every support, the torus included.

## Main statements

* `CoreLean.WilsonLoop.exists_hasCriticalExpansion`: **`lem:critical-expansion`**: there are numbers
  `Kc` such that `HasCriticalExpansion` holds at all numbers `K` of `thm:minimiser` beyond some
  thresholds.

## Implementation notes

* **The function `𝓗`** is `expansionFieldOn`, a chosen holomorphic family of Landau critical fields
  on the polydisc `‖B‖_∞ ≤ 2α₁` of the rows `B` of the data `e^{iB}V₀`, in the ball
  `‖A‖_{∞,*} ≤ a₅` of `thm:critical`(ii).  The conclusion includes that there is such a family and
  that it is unique, so that the field in it is the Core's.  The rows of `V` are
  `(1/i) log(V V₀⁻¹)` (`DomainSeq.dataRows`), of norm at most `2α₁` (`lem:logarithm`(iii)).
* **The fields with a support.**  The base is a field with the bounds `eq:base-setting` on a set `𝒩`
  as in `lem:base-setting`(i), as in `HasSupportBackgroundField` (the Core's "gauge field as in
  `lem:plaquette-fields`").  So is `U`: by `thm:support`, in `thm:landau-gauge` "the gauge field `U`
  is given on the bonds of `𝒩`, satisfies `eq:base-setting` there with the constant `α₀`, and equals
  `U₀` on the bonds of `𝒩` which are not bonds of `W`".
* **The numbers.**  The smallness is `CriticalExpansionNumbers.IsSmall`, for any `M_c`.  The numbers
  `Kc` depend on `L` and `G` only.  The Core's `c'₄ ≤ min{c₂, c₄}` enters through
  `α₀ ≤ L⁻²c'₄ ≤ c₂` only, the condition under which critical fields are defined.  So `c'₄ = c₂`
  serves here, and the statements record `c'₄ ≤ c₂`; the bound `c'₄ ≤ c₄` is used by the averages of
  complex configurations (`prop:relative-average-order`), which do not occur.  The smallness
  `(20L + 3R₁)M₁L³α₀ ≤ c'₅` of `lem:plaquette-fields` is one of the bounds by which `c₅` is chosen
  here.
* **The block size.**  Upstream's theorems hold on one grid `L^{m₁}`.  A sequence for the numbers
  `K` with `M₁ ≥ L^{m₁}` is one for this grid, a support is a support and a set `𝒩` is a set `𝒩`
  (`DomainSeq.FitsBlock.mono`, `DomainSeq.Support.mono`, `RetainedBaseNeighbourhood.mono`), and the
  objects of the lemma do not read the block size.

## References

* Core, `lem:critical-expansion`, `eq:critical-expansion-smallness`, `eq:critical-expansion`,
  `cor:minimiser-regular`, `thm:landau-gauge`, `thm:critical`, `lem:plaquette-fields`,
  `thm:support`, `lem:base-setting`, `def:background-field`, `eq:constraint-field`.
-/

@[expose] public section

open Set

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices RetainedVariational SequenceIndex PairConcrete RetainedGauge WalkLocal
  BlockFormDirichlet SFBounds SequenceOperators

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable [NeZero R]

/-! ### The supports of upstream's theorems -/

/-- **A support of a sequence is a support of upstream's theorems** (Core, `def:support`), for the
sequence reblocked to `M₁ = L^{e'}` and `R₂ > 5`: it is a wide Dirichlet domain, has the collar in
which the constraints are read, and is a union of cubes of side `M₁a₀`. -/
theorem DomainSeq.Support.toSeqDom_reblock_conditions {D : DomainSeq S e he R} {e' : ℕ}
    {he'' : e' ≤ S.mT + S.k} {R₂ : ℕ} (W : D.Support e' he'' R₂) (he' : e' ≤ e) (hR₂ : 5 < R₂) :
    (D.reblock e' he').toSeqDom.IsWide (S.toTorus W.sites) ∧
      SupportCollar (D.reblock e' he').toSeqDom
        ((D.reblock e' he').toSeqDom.ef ⁻¹' S.toTorus W.sites) ∧
      ∃ C : Set (Tor (ellT S.L S.mT)),
        C ⊆ Lat (ellT S.L S.mT) (sM (D.reblock e' he').toSeqDom 0) ∧
          S.toTorus W.sites = ⋃ x ∈ C, cell (sM (D.reblock e' he').toSeqDom 0) x := by
  have hwide : RetainedSupportWideCollar (D.reblock e' he').toSeqDom e' 5 (S.toTorus W.sites) :=
    (W.reblock he').retainedSupportWideCollar hR₂
  refine ⟨.inr fun x ⟨y, hy, hxy⟩ ↦ by_contra fun hx ↦ (hwide x hx y hy).not_ge (hxy.trans ?_),
    retained_support_test_collar _ e' 5 hwide (by norm_num), ?_⟩
  · have h1 : (1 : ℝ) ≤ ((D.reblock e' he').toSeqDom.L : ℝ) ^ e' :=
      one_le_pow₀ (by exact_mod_cast S.L_pos)
    exact mul_le_mul_of_nonneg_right (by push_cast; linarith) (sp_pos S.L_pos _).le
  · have hsp : sM (D.reblock e' he').toSeqDom 0 = sp S.L S.k e' := natCast_pow_mul_sp S.L S.k e' 0
    rw [hsp]
    exact Scales.exists_toTorus_eq_biUnion_cell he'' W.isUnion

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ}

/-! ### The lemma -/

/-- For numbers with `c'₄ ≤ c₂` (`prop:relative-average-order`) the condition `α₀ ≤ L⁻²c'₄` of
`eq:critical-expansion-smallness` puts `α₀` in the range of the domain of the averages. -/
theorem CriticalExpansionNumbers.IsSmall.α₀_le_regAvgSmallConst {K : CriticalExpansionNumbers}
    {α₀ α₁ : ℝ} {L Mc M₁ : ℕ} (hs : K.IsSmall L Mc M₁ α₀ α₁) (hr : 0 < r) (hL : 0 < L)
    (hK : K.c₄' ≤ regAvgSmallConst G r L) : α₀ ≤ regAvgSmallConst G r L := by
  have hL' : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hL)
  refine hs.2.1.trans <| (mul_le_mul_of_nonneg_left hK (by positivity)).trans ?_
  exact mul_le_of_le_one_left (regAvgSmallConst_pos G hr hL).le (inv_le_one_of_one_le₀ hL')

/-- **The averages of a regular base** (Core, `eq:base-setting`, `prop:relative-average-order`): the
data of a gauge field with the bounds of `lem:base-setting` on the neighbourhood `𝒩` of a support
are its averages. -/
theorem DomainSeq.layerData_eq_toLayer_averages_of_baseFieldBounds (hr : G.IsLogRadius r)
    (hG : G.LieInput) {D : DomainSeq S e he R} {W : Finset (Site S.size)}
    (hΩ : D.toSeqDom.IsWide (S.toTorus W)) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hW : SupportCollar D.toSeqDom (D.toSeqDom.ef ⁻¹' S.toTorus W)) {m R₁ : ℕ}
    {𝒩 : Set (Site (SequenceAverages.N0 D.toSeqDom))}
    (h𝒩 : RetainedBaseNeighbourhood D.toSeqDom m R₁ (S.toTorus W) 𝒩) {α₀ : ℝ} (hα₀ : 0 ≤ α₀)
    (hα₀r : α₀ ≤ regAvgSmallConst G r S.L) {U : GField G S.size}
    (hU : RetainedBaseFieldBounds hG 𝒩 (U.toConfig.cast D.size_eq_N0) α₀) :
    layerData D.toSeqDom (U.toConfig.cast D.size_eq_N0) = (Data.averages hr U).toLayer D := by
  have hsub : Site.cast D.size_eq_N0 '' (W : Set (Site S.size)) ⊆ 𝒩 := by
    rw [← D.ef_preimage_toTorus]
    exact retained_plaquette_neighbourhood_contains_support _ _ _ _ _ h𝒩
  exact DomainSeq.layerData_eq_toLayer_averages_of_mem_regularFields hr hG (D := D) hΩ hRM
    (D.ef_preimage_toTorus W ▸ hW) hα₀ hα₀r <|
      (retainedBaseFieldBounds_iff_restrict_mem_regularFields hα₀ U).1
        (RetainedSmallField.retainedBaseFieldBounds_subset (S := D.toSeqDom) hsub hU)

/-- **`lem:critical-expansion` at fixed numbers** (Core): on every sequence of domains `D` for the
numbers `M₁`, `R₂` of `K` and every support `W` of it (the torus included,
`DomainSeq.Support.univ`), for all `α₀ > 0`, `α₁ ≥ 0` with `eq:critical-expansion-smallness`, let
`U₀` be a gauge field with the bounds `eq:base-setting` with the constant `α₀` on a set `𝒩` as in
`lem:base-setting`(i), and `V₀` its averages.  Then
* `B ↦ 𝓗(𝔟_B)` (`expansionFieldOn`) is a holomorphic family of Landau critical fields of the data
  `e^{iB}V₀` about `U₀` on the polydisc `‖B‖_∞ ≤ 2α₁`, in the ball `‖A‖_{∞,*} ≤ a₅`, and these
  fields are unique in it (`thm:critical`(i), (ii));
* for every gauge field `U` with the same bounds on `𝒩`, equal to `U₀` off the bonds of `W`
  (`thm:support` asks both of the field of `thm:landau-gauge`), critical on `W` in the class
  `𝔘(α₀)` for its own averages `V`, in the axial gauge of `U₀` for the transport rule `𝗆`, with
  `‖V(c)V₀(c)⁻¹ - 1‖ ≤ α₁` on the bonds `c` of the layers in `W`: there are an admissible gauge
  transformation `u` and a form `A` with values in `𝔤` in the Landau gauge of `U₀`, with the bounds
  `eq:landau-bounds` for `ε = C_pf α₀ + α₁`, such that `A = 𝓗(𝔟)` for the rows `(1/i) log(V V₀⁻¹)`,
  `𝔟 = 𝖻(V, V₀)`, and `U = (e^{ia₀A}U₀)^u` (`HasExpansionAt`).

`U₀` is not assumed critical.  A named `Prop`, as `HasSupportBackgroundField` is for
`thm:background-field`; `exists_hasCriticalExpansion` proves it at the numbers of the Core. -/
def HasCriticalExpansion {L : ℕ} (K : MinimiserConstants G r L) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (P : PropagatorNumbers L K.R₂) (Kc : CriticalExpansionNumbers) : Prop :=
  HoldsOnSupportsAt L K.eM₁ K.R₂ fun {S} _ _ _ _ D W ↦
    ∀ (Mc : ℕ) (α₀ α₁ : ℝ), 0 < α₀ → 0 ≤ α₁ → Kc.IsSmall L Mc K.M₁ α₀ α₁ →
    ∀ (U₀ : GField G S.size) (𝒩 : Set (Site (SequenceAverages.N0 D.toSeqDom))),
      RetainedBaseNeighbourhood D.toSeqDom K.eM₁ P.R₁ (S.toTorus W) 𝒩 →
      RetainedBaseFieldBounds hG 𝒩 (U₀.toConfig.cast D.size_eq_N0) α₀ →
      IsExpansionFamilyOn D.toSeqDom hG (S.toTorus W) ((Data.averages hr U₀).toLayer D)
        (U₀.toConfig.cast D.size_eq_N0) (2 * α₁) Kc.a₅
        (expansionFieldOn D.toSeqDom hG (S.toTorus W) ((Data.averages hr U₀).toLayer D)
          (U₀.toConfig.cast D.size_eq_N0) (2 * α₁) Kc.a₅) ∧
      IsExpansionUniqueOn D.toSeqDom hG (S.toTorus W) ((Data.averages hr U₀).toLayer D)
        (U₀.toConfig.cast D.size_eq_N0) (2 * α₁) Kc.a₅ ∧
      ∀ U : GField G S.size, RetainedBaseFieldBounds hG 𝒩 (U.toConfig.cast D.size_eq_N0) α₀ →
        (∀ b, b ∉ bondsIn W → U b.1 b.2 = U₀ b.1 b.2) →
        IsCritical hr D W hG α₀ (Data.averages hr U) (SupportField.restrict W U) →
        InAxialGauge D.toSeqDom .mean (U₀.toConfig.cast D.size_eq_N0)
          (U.toConfig.cast D.size_eq_N0) →
        (∀ c ∈ retainedLayerBonds D.toSeqDom (S.toTorus W),
          ‖(((Data.averages hr U).toLayer D c * ((Data.averages hr U₀).toLayer D c)⁻¹ : GLN) : Mat)
            - 1‖ ≤ α₁) →
        HasExpansionAt D.toSeqDom hG (S.toTorus W) ((Data.averages hr U₀).toLayer D)
          (U₀.toConfig.cast D.size_eq_N0) (U.toConfig.cast D.size_eq_N0) (2 * α₁) Kc.a₅
          (Kc.B₂ * (Kc.Cpf * α₀ + α₁)) (D.dataRows (Data.averages hr U) (Data.averages hr U₀))

/-- **`lem:critical-expansion` from upstream's theorems on one grid** `L^{m₁}`, `R₁` (Core, the
proof of the lemma): `lem:plaquette-fields` with `thm:landau-gauge`, and `thm:critical` at a regular
base, give numbers at which the lemma holds, for all `K` with `eM₁ ≥ m₁` and large `R₂`. -/
theorem exists_hasCriticalExpansion_of_grid (hr : G.IsLogRadius r) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN)) {L m₁ R₁ : ℕ}
    {ϱF cBox BBox β : ℝ} (hL : 3 ≤ L) (hm₂ : 2 ≤ m₁) (hcBox : 0 < cBox)
    (hF : RetainedPlaquetteFieldsTheorem hG L m₁ R₁ ϱF cBox BBox)
    (hB : RetainedSupportedCriticalBackgroundOnGrid hG L m₁ R₁ β) :
    ∃ (ϱ : ℝ) (Kc : CriticalExpansionNumbers), Kc.IsPos ∧ Kc.c₄' ≤ regAvgSmallConst G r L ∧
      ∀ K : MinimiserConstants G r L, m₁ ≤ K.eM₁ → ϱ ≤ (K.R₂ : ℝ) →
        ∀ P : PropagatorNumbers L K.R₂, R₁ ≤ P.R₁ → HasCriticalExpansion K hr hG P Kc := by
  obtain ⟨ϱ, c, a, B₂, Cpf, hc, ha, hB₂, hCpf, hgrid⟩ :=
    exists_criticalExpansion_onGrid hG hGc hconn hL hm₂ hcBox hF hB
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hc₂ : 0 < regAvgSmallConst G r L := regAvgSmallConst_pos G hr.pos (by omega)
  refine ⟨ϱ, ⟨a, regAvgSmallConst G r L, min (c / 2) (min r (1 / 2)), Cpf, B₂⟩, {
    a₅_pos := ha
    c₄'_pos := hc₂
    c₅_pos := lt_min (by positivity) (lt_min hr.pos (by norm_num))
    one_le_Cpf := hCpf
    B₂_nonneg := hB₂ }, le_rfl, ?_⟩
  rintro K hKm hKϱ P hP S e he R _ D hDK heM₁K WK Mc α₀ α₁ hα₀ hα₁ hs U₀ 𝒩 h𝒩 hU₀
  -- the sequence and the support for the block size `L^{m₁}` of the grid
  have hD := hDK.mono hKm le_rfl
  have heM₁ : m₁ ≤ S.mT + S.k := hKm.trans heM₁K
  let W : D.Support m₁ heM₁ K.R₂ := WK.mono hKm le_rfl
  have hWs : WK.sites = W.sites := rfl
  rw [hWs] at h𝒩 ⊢
  replace h𝒩 := h𝒩.mono hKm hP
  have hSL : S.L = L := hD.L_eq
  -- the smallness
  have hα₀2 : α₀ ≤ regAvgSmallConst G r S.L :=
    hSL ▸ hs.α₀_le_regAvgSmallConst hr.pos (by omega) le_rfl
  obtain ⟨-, -, hs3, hs4⟩ := hs
  simp only at hs3 hs4
  have hM₁ : (1 : ℝ) ≤ (K.M₁ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) K.M₁]
  have hα₀3 : α₀ ≤ ((K.M₁ : ℝ) + 1) * Cpf * α₀ :=
    le_mul_of_one_le_left hα₀.le (one_le_mul_of_one_le_of_one_le hM₁ hCpf)
  have hα₀c : α₀ ≤ c / 2 := by linarith [min_le_left (c / 2) (min r (1 / 2))]
  have hα₁' : α₁ ≤ min (c / 2) (min r (1 / 2)) := by linarith
  have hα₁c : α₁ ≤ c / 2 := hα₁'.trans (min_le_left _ _)
  have hα₁r : α₁ ≤ r := hα₁'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα₁2 : α₁ ≤ 1 / 2 := hα₁'.trans ((min_le_right _ _).trans (min_le_right _ _))
  set T := (D.reblock m₁ hD.eM₁_le).toSeqDom with hTdef
  have hTRM : T.R * T.L ^ T.mM = R * S.L ^ e := DomainSeq.reblock_mul_pow S hD.eM₁_le R
  have hR₂ := K.twentyOne_mul_le_R₂
  have hpow : 1 ≤ L ^ m₁ := Nat.one_le_pow _ _ (by omega)
  have hRM2 : K.R₂ ≤ R * S.L ^ e := (Nat.le_mul_of_pos_right _ hpow).trans hD.R₂_mul_le
  have hRM : 2 * S.L ≤ R * S.L ^ e := by omega
  obtain ⟨hΩ, hW, hcell⟩ := W.toSeqDom_reblock_conditions hD.eM₁_le (by omega)
  have hW' : SupportCollar D.toSeqDom (Site.cast D.size_eq_N0 '' (W.sites : Set (Site S.size))) :=
    D.ef_preimage_toTorus W.sites ▸ hW
  have hdat {U : GField G S.size}
      (hb : RetainedBaseFieldBounds hG 𝒩 (U.toConfig.cast D.size_eq_N0) α₀) :
      layerData D.toSeqDom (U.toConfig.cast D.size_eq_N0) = (Data.averages hr U).toLayer D :=
    DomainSeq.layerData_eq_toLayer_averages_of_baseFieldBounds hr hG (D := D) hΩ hRM hW h𝒩
      hα₀.le hα₀2 hb
  have hcar (U : GField G S.size) (μ : Fin 4) (x : Site (SequenceAverages.N0 D.toSeqDom)) :
      U.toConfig.cast D.size_eq_N0 μ x ∈ G.carrier := by
    rw [← GField.toConfig_cast]
    exact (U.cast D.size_eq_N0 μ x).2
  obtain ⟨hex, huniq, hexp⟩ := hgrid T hSL rfl
    (hKϱ.trans (by rw [hTRM]; exact_mod_cast hRM2)) (by rw [hTRM]; exact hRM)
    hD.ten_mul_lt_toSeqDom_reblock (S.toTorus W.sites) hΩ hW hcell 𝒩 h𝒩
    (U₀.toConfig.cast D.size_eq_N0) α₀ hα₀ (by linarith) (fun μ x _ ↦ hcar U₀ μ x) hU₀ (2 * α₁)
    (by positivity) (by linarith)
  rw [← hdat hU₀]
  have hmm : m₁ ≤ D.toSeqDom.mM := hD.eM₁_le
  have hC := retained_base_cells hmm
  have hfam : IsExpansionFamilyOn D.toSeqDom hG (S.toTorus W.sites)
      (layerData D.toSeqDom (U₀.toConfig.cast D.size_eq_N0)) (U₀.toConfig.cast D.size_eq_N0)
      (2 * α₁) a (expansionFieldOn D.toSeqDom hG (S.toTorus W.sites)
        (layerData D.toSeqDom (U₀.toConfig.cast D.size_eq_N0)) (U₀.toConfig.cast D.size_eq_N0)
        (2 * α₁) a) := by
    obtain ⟨φ, hφ⟩ := hex
    exact isHoloFamilyOn_holoFamily ⟨φ, (isExpansionFamilyOn_retainedBaseReblock_iff hmm hC).1 hφ⟩
  refine ⟨hfam, (isExpansionUniqueOn_retainedBaseReblock_iff hmm hC).1 huniq,
    fun U hU hoff hcrit hax hV ↦ ?_⟩
  obtain ⟨-, hreg, hcrit⟩ := (isCritical_iff_supported hRM hW' hα₀.le hα₀2).1 hcrit
  rw [SupportField.toSupported_restrict, ← D.ef_preimage_toTorus] at hreg hcrit
  have hoff' := D.toConfig_cast_eq_of_not_bondOf hoff
  have hdev (c : LBond D.toSeqDom) : ‖(((Data.averages hr U).toLayer D c *
      ((Data.averages hr U₀).toLayer D c)⁻¹ : Matˣ) : Mat) - 1‖ ≤ α₁ := by
    by_cases h : c ∈ retainedLayerBonds D.toSeqDom (S.toTorus W.sites)
    · simpa only [hdat hU₀] using hV c h
    · rw [← hdat hU, ← hdat hU₀, layerData_eq_of_eq_off (S := D.toSeqDom) hΩ hRM hoff' h]
      simpa using hα₁
  have hB := D.dataRows_mem_rowPolydisc (V := Data.averages hr U) (V₀ := Data.averages hr U₀) hr
    (by positivity : 0 ≤ 2 * α₁) (fun c ↦ (hdev c).trans hα₁r) fun c ↦
      (DomainSeq.norm_dataRows_le ((hdev c).trans hα₁2)).trans (by linarith [hdev c])
  have hmv : retainedBackgroundMovedData ((Data.averages hr U₀).toLayer D)
      (D.dataRows (Data.averages hr U) (Data.averages hr U₀)) = (Data.averages hr U).toLayer D :=
    funext fun c ↦ D.retainedBackgroundMovedData_dataRows ((hdev c).trans_lt (by linarith))
  exact HasExpansionAt.of_retainedBaseReblock (S := D.toSeqDom) (hm := hmm) (hC := hC)
    (hexp (U.toConfig.cast D.size_eq_N0) α₁ hα₁ (by linarith) hs4 (fun μ x _ ↦ hcar U μ x) hU
      hoff' hreg hcrit hax (fun c hc ↦ (hdat hU ▸ hdat hU₀ ▸ hdev c :)) _ hB
      (by rw [← hdat hU₀, ← hdat hU] at hmv; exact hmv))

/-- **A critical configuration about a field of a set `𝔘(α₀)`** (Core, `lem:critical-expansion`):
for `L ≥ 3` there are numbers `a₅, c'₄, c₅ > 0`, `C_pf ≥ 1`, `B₂ ≥ 0`
(`CriticalExpansionNumbers.IsPos`), which depend on `L` and `G` only, with `c'₄ ≤ c₂` as in
`prop:relative-average-order` (`regAvgSmallConst`), thresholds `T` on the numbers of `thm:minimiser`
and a range `R₁` such that `HasCriticalExpansion` holds for all numbers `K` beyond `T` and every
range `P.R₁ ≥ R₁` of `thm:propagators`; such ranges exist for every such `K`. -/
theorem exists_hasCriticalExpansion [ConnectedSpace G.carrier] (hr : G.IsLogRadius r)
    (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L) :
    ∃ (T : MinimiserThresholds) (R₁ : ℕ) (Kc : CriticalExpansionNumbers),
      Kc.IsPos ∧ Kc.c₄' ≤ regAvgSmallConst G r L ∧
        ∀ K : MinimiserConstants G r L, T.Holds K →
          (∃ P : PropagatorNumbers L K.R₂, R₁ ≤ P.R₁) ∧
            ∀ P : PropagatorNumbers L K.R₂, R₁ ≤ P.R₁ → HasCriticalExpansion K hr hG P Kc := by
  have hc₂ : 0 < regAvgSmallConst G r L := regAvgSmallConst_pos G hr.pos (by omega)
  by_cases hodd : Odd L
  swap
  · refine ⟨⟨0, L * (20 + 5 * (21 * L)) + 6, 1, fun _ _ ↦ one_pos⟩, 21 * L,
      ⟨1, regAvgSmallConst G r L, 1, 1, 0⟩, {
        a₅_pos := one_pos
        c₄'_pos := hc₂
        c₅_pos := one_pos
        one_le_Cpf := le_rfl
        B₂_nonneg := le_rfl }, le_rfl, fun K hK ↦ ⟨⟨⟨_, le_rfl, hK.R₀_le⟩, le_rfl⟩,
        fun P _ S e he R _ D hD ↦ absurd (hD.L_eq ▸ S.odd_L) hodd⟩⟩
  obtain ⟨m₁, R₁, -, _, cBox, BBox, -, -, -, -, hm₂, hR₁, -, -, -, -, -, -, hcBox, hF, hB, -⟩ :=
    exists_retainedVariationalProblemOnSupportAt_with_grid (SeqDom.torus L hodd hL) hG
      G.isClosed_mats G.isConnected_carrier (βb := 3 / 4) (by norm_num) (by norm_num) 0
  obtain ⟨ϱ, Kc, hpos, hc₄', h⟩ := exists_hasCriticalExpansion_of_grid hr hG
    G.isClosed_mats G.isConnected_carrier hL hm₂ hcBox hF hB
  refine ⟨⟨m₁, max ⌈ϱ⌉₊ (L * (20 + 5 * R₁) + 6), 1, fun _ _ ↦ one_pos⟩, R₁, Kc, hpos,
    hc₄', fun K hK ↦ ⟨⟨⟨R₁, hR₁, (le_max_right _ _).trans hK.R₀_le⟩, le_rfl⟩,
      h K hK.e₀_le ?_⟩⟩
  exact (Nat.le_ceil ϱ).trans (by exact_mod_cast (le_max_left _ _).trans hK.R₀_le)

end CoreLean.WilsonLoop
