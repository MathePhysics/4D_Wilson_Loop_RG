module

public import CoreLean.ParamLocR
public import CoreLean.RetainedContinuationIndependence
public import CoreLean.RetainedCubePairOperatorLocality
public import CoreLean.RetainedSupportContinuedBackgroundOfGrid
public import CoreLean.WilsonLoop.Core.ExpansionFamily

/-!
# The objects about a base read it near the support — `thm:support`, `lem:base-setting`

With a support `ΩD`, the Core gives the base `U₀` with a continuation to the bonds of a set `𝒩`
about the support (`lem:base-setting`(i), upstream's `RetainedBaseNeighbourhood`), and upstream's
theorems are stated at the extension `retainedBaseGaugeExtension` of the base by `1` off `𝒩`.
This file shows that the objects of `lem:critical-expansion` at `U₀` and at this extension are the
same: they read the base only on the bonds from the sites within one fine spacing of the support
(`nearD`), and on the blocks of the determining set.

## Main statements

For two bases which agree on the bonds of a domain:

* `CoreLean.RetainedVariational.LandauCriticalFieldOn.congr_of_eqOn_bondsOf`,
  `inLandauGauge_congr_of_eqOn_bondsOf`: they have the same Landau critical fields, also for two
  reference data which agree on the layers of the domain, and the same forms in the Landau gauge.
* `CoreLean.RetainedVariational.retainedLinearisingConstraint_congr`: they have the same relative
  average `𝖷(A)`.

For two bases which agree at the sites of `nearD S (S.ef ⁻¹' ΩD)`:

* `CoreLean.RetainedVariational.LandauCriticalFieldOn.congr_base`, `IsExpansionFamilyOn.congr_base`,
  `IsExpansionUniqueOn.congr_base`: they have the same Landau critical fields and expansion
  families.
* `CoreLean.RetainedVariational.inLandauGauge_congr_of_nearD`, `landauFieldNorm_congr_of_nearD`,
  `dfw_congr_of_nearD`, `ds2_d1_congr_of_nearD`, `lap_congr_of_nearD`: the same for the Landau
  gauge, the norm `‖A‖_{∞,*}` and the derivatives of a form on the support.

For two bases which agree on the blocks of the determining set:

* `CoreLean.RetainedVariational.inAxialGauge_congr`, `CoreLean.RetainedGauge.Admissible.congr_base`:
  they have the same configurations in the axial gauge and the same admissible gauge
  transformations.

The extension of a base:

* `CoreLean.RetainedVariational.retainedBaseGaugeExtension_eq_of_mem_nearD`,
  `agreesOnDeterminingBlock_retainedBaseGaugeExtension`, `layerData_retainedBaseGaugeExtension`: it
  agrees with the base in these places, and has the same averages on the layers of the support.

## References

* Core, `thm:support`, `lem:base-setting`(i), `def:landau-gauge`, `def:axial-gauge`,
  `lem:critical-expansion`; the remark before `lem:support-continuation`.
-/

@[expose] public section

open Filter Set

open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge WalkLocal
  BlockFormDirichlet SFBounds PairConcrete BlockFormDirichlet.LayerBump

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))

variable {S : SeqDom} {hG : G.LieInput} {ΩD : Set (Tor (ellT S.L S.mT))}
  {Z : Set (Site (SequenceAverages.N0 S))} {m R₁ : ℕ}
  {U U' U₀ U₀' : Config N (SequenceAverages.N0 S)} {A : Form1 N (SequenceAverages.N0 S)}
  {B : LBond S → Matrix (Fin N) (Fin N) ℂ} {r a : ℝ}

/-! ### The derivatives of a form on the support -/

/-- A form on the support vanishes on the other bonds. -/
theorem eq_zero_of_piF1_eq_of_not_bondOf [NeZero N] (hA : piF1 hG (S.ef ⁻¹' ΩD) A = A) {μ : Fin 4}
    {x : Site (SequenceAverages.N0 S)} (hx : ¬SupportCont.BondOf (S.ef ⁻¹' ΩD) μ x) : A μ x = 0 :=
  (congrFun (congrFun hA μ) x).symm.trans (Set.indicator_of_notMem
    (s := bondsOf (S.ef ⁻¹' ΩD) μ) (f := fun x ↦ piProj hG (A μ x)) hx)

/-- A form on the support vanishes at the sites off it. -/
theorem eq_zero_of_piF1_eq [NeZero N] (hA : piF1 hG (S.ef ⁻¹' ΩD) A = A) {μ : Fin 4}
    {x : Site (SequenceAverages.N0 S)} (hx : x ∉ S.ef ⁻¹' ΩD) : A μ x = 0 :=
  eq_zero_of_piF1_eq_of_not_bondOf hA fun h ↦ hx h.1

/-- The forward derivatives of a function which vanishes off a set read the base near the set. -/
theorem dfw_congr_of_nearD {Ω : Set (Site (SequenceAverages.N0 S))}
    (hU : ∀ i x, x ∈ nearD S Ω → U i x = U' i x) {f : Form0 N (SequenceAverages.N0 S)}
    (hf : ∀ x ∉ Ω, f x = 0) (ν : Fin 4) : Dfw (aC S) U ν f = Dfw (aC S) U' ν f := by
  funext x
  by_cases hx : x + unit _ ν ∈ Ω
  · simp only [Dfw, hU ν x ⟨_, hx, by rw [Blocks.dinf_comm]; exact dinf_add_unit x ν⟩]
  · simp [Dfw, hf _ hx, Ad]

/-- The exterior derivative `D_{U₀}A` of a form on the support reads the base near the support. -/
theorem D1_congr_of_nearD [NeZero N] (hU : ∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U i x = U' i x)
    (hA : piF1 hG (S.ef ⁻¹' ΩD) A = A) : D1 (aC S) U A = D1 (aC S) U' A := by
  funext μ ν x
  simp only [D1, dfw_congr_of_nearD hU fun x hx ↦ eq_zero_of_piF1_eq hA hx]

/-- The backward derivatives at the sites of a set read the base near the set. -/
theorem dbw_congr_of_nearD {D : Set (Site (SequenceAverages.N0 S))}
    (hU : ∀ i x, x ∈ nearD S D → U i x = U' i x)
    (f : Form0 N (SequenceAverages.N0 S)) (ν : Fin 4) {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ D) : Dbw (aC S) U ν f x = Dbw (aC S) U' ν f x := by
  simp only [Dbw, Config.val, Bool.false_eq_true, ite_false, hU _ _ (sub_unit_mem_nearD hx _)]

/-- `D^*_{U₀}D_{U₀}A` at the sites of the support reads the base near the support. -/
theorem ds2_d1_congr_of_nearD [NeZero N] (hU : ∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U i x = U' i x)
    (hA : piF1 hG (S.ef ⁻¹' ΩD) A = A) (μ : Fin 4) {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ S.ef ⁻¹' ΩD) :
    Ds2 (aC S) U (D1 (aC S) U A) μ x = Ds2 (aC S) U' (D1 (aC S) U' A) μ x := by
  simp only [Ds2, D1_congr_of_nearD hU hA, dbw_congr_of_nearD hU _ _ hx]

/-- The Laplacian `Δ_{U₀}A` at the sites of the support reads the base near the support. -/
theorem lap_congr_of_nearD [NeZero N] (hU : ∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U i x = U' i x)
    (hA : piF1 hG (S.ef ⁻¹' ΩD) A = A) (μ : Fin 4) {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ S.ef ⁻¹' ΩD) :
    Lap (aC S) U (A μ) x = Lap (aC S) U' (A μ) x := by
  simp only [Lap, dfw_congr_of_nearD hU fun x hx ↦ eq_zero_of_piF1_eq hA hx,
    dbw_congr_of_nearD hU _ _ hx]

/-! ### The Landau critical fields -/

section Landau

variable [NeZero N]

/-- The norm `‖A‖_{∞,*}` of a form on the support reads the base near the support. -/
theorem landauFieldNorm_congr_of_nearD (hU : ∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U i x = U' i x)
    (hA : piF1 hG (S.ef ⁻¹' ΩD) A = A) (w : Bp S → ℝ) :
    landauFieldNorm U w A = landauFieldNorm U' w A := by
  simp only [landauFieldNorm, dfw_congr_of_nearD hU fun x hx ↦ eq_zero_of_piF1_eq hA hx]

omit [NeZero N] in
/-- The divergence `D^*_U A` of a form reads the configuration on the bonds where the form is not
`0`. -/
theorem Ds1_congr_of_eqOn_support {n : ℕ} {a : ℂ} {U U' : Config N n} {A : Form1 N n}
    (h : ∀ i x, A i x ≠ 0 → U i x = U' i x) : Ds1 a U A = Ds1 a U' A := by
  funext x
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hA : A i (x - unit n i) = 0
  · simp [Dbw, hA, Ad]
  · simp only [Dbw, Config.val, Bool.false_eq_true, ite_false, h _ _ hA]

/-- **The Landau gauge of a form on a domain reads the base on the bonds of the domain** (Core,
`def:landau-gauge`(ii), `lem:continuation-independence`), by upstream's
`retained_continuation_scalar_operators`. -/
theorem inLandauGauge_congr_of_eqOn_bondsOf (hΩ : S.IsWide ΩD) (hm : 2 ≤ S.mM)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hU : ∀ i, ∀ x ∈ bondsOf (S.ef ⁻¹' ΩD) i, U i x = U' i x)
    (hA : piF1 hG (S.ef ⁻¹' ΩD) A = A) :
    InLandauGauge S hG ΩD U A ↔ InLandauGauge S hG ΩD U' A := by
  have hR := (retained_continuation_scalar_operators hG ΩD
    (retained_landau_wide_domain_conditions ΩD hΩ).1 hRM hm U U' hU).2.2.2.1
  have hD : Ds1 (aC S) U A = Ds1 (aC S) U' A := Ds1_congr_of_eqOn_support fun i x h ↦
    hU i x (by_contra fun hx ↦ h (eq_zero_of_piF1_eq_of_not_bondOf hA hx))
  simp only [InLandauGauge, hR, hD]

/-- **The Landau gauge of a form on the support reads the base near the support** (Core,
`def:landau-gauge`(ii) with the Dirichlet domain). -/
theorem inLandauGauge_congr_of_nearD (hΩ : S.IsWide ΩD) (hm : 2 ≤ S.mM)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hU : ∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U i x = U' i x)
    (hA : piF1 hG (S.ef ⁻¹' ΩD) A = A) :
    InLandauGauge S hG ΩD U A ↔ InLandauGauge S hG ΩD U' A :=
  inLandauGauge_congr_of_eqOn_bondsOf hΩ hm hRM (fun i x hx ↦ hU i x (mem_nearD_of_mem hx.1)) hA

/-- **The relative average `𝖷(A)` on the layers of the support reads the base on the bonds of the
support** (Core, `eq:landau-constraint`, `lem:average`(ii)). -/
theorem retainedLinearisingConstraint_congr (hΩ : S.IsWide ΩD) (hm : 2 ≤ S.mM)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hU : ∀ i x, x ∈ S.ef ⁻¹' ΩD → x + unit _ i ∈ S.ef ⁻¹' ΩD → U i x = U' i x) :
    retainedLinearisingConstraint ΩD U = retainedLinearisingConstraint ΩD U' := by
  have hW := (retained_landau_wide_domain_conditions ΩD hΩ).1
  have hRM' : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hRM
  have hQ := Qseq_local' hRM' (hn_of_mM S hm)
    (fun x hx ↦ hW x x hx (by rw [dinf_self'']; omega)) hW fun i x ↦ hU i x
  have hR := retained_pair_relative_average_locality (S.ef ⁻¹' ΩD) U U' hW hRM' (hn_of_mM S hm) hU
  funext A c
  change Qseq S _ _ U A c.val + (c.val.ac : ℂ)⁻¹ • (remMap S _ _ U c.val A -
      (c.val.ac : ℂ) • Qseq S _ _ U A c.val) =
    Qseq S _ _ U' A c.val + (c.val.ac : ℂ)⁻¹ • (remMap S _ _ U' c.val A -
      (c.val.ac : ℂ) • Qseq S _ _ U' A c.val)
  rw [hQ, hR c.val]

/-- **The Landau critical fields of a domain read the base on the bonds of the domain**, and the
reference data on the layers of the domain (Core, `thm:critical`(ii),
`lem:continuation-independence`, `thm:support`). -/
theorem LandauCriticalFieldOn.congr_of_eqOn_bondsOf {V V' : LBond S → GLN} (hΩ : S.IsWide ΩD)
    (hm : 2 ≤ S.mM) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hU : ∀ i, ∀ x ∈ bondsOf (S.ef ⁻¹' ΩD) i, U i x = U' i x)
    (hV : ∀ c ∈ retainedLayerBonds S ΩD, V c = V' c) (h : LandauCriticalFieldOn S hG ΩD V U B A) :
    LandauCriticalFieldOn S hG ΩD V' U' B A where
  piF1_eq := h.piF1_eq
  mem_lie := h.mem_lie
  inLandauGauge := (inLandauGauge_congr_of_eqOn_bondsOf hΩ hm hRM hU h.piF1_eq).1 h.inLandauGauge
  supportedCriticalField := by
    rw [← restrictSupport_congr (U := AverageHolo.moveC U (aC S • A))]
    · exact h.supportedCriticalField
    · intro μ x hx
      change _ * U μ x = _ * U' μ x
      rw [hU μ x hx]
  constraint_eq := by
    rw [← retainedLinearisingConstraint_congr hΩ hm hRM fun i x hx hx' ↦ hU i x ⟨hx, hx'⟩,
      h.constraint_eq, retained_supported_principal_constraint_congr_base ΩD hΩ hRM V V' hV]

/-- **The Landau critical fields read the base near the support**, and the reference data on the
layers of the support (Core, `thm:support`, `thm:critical`). -/
theorem LandauCriticalFieldOn.congr_base {V V' : LBond S → GLN} (hΩ : S.IsWide ΩD) (hm : 2 ≤ S.mM)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hU : ∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U i x = U' i x)
    (hV : ∀ c ∈ retainedLayerBonds S ΩD, V c = V' c) (h : LandauCriticalFieldOn S hG ΩD V U B A) :
    LandauCriticalFieldOn S hG ΩD V' U' B A :=
  h.congr_of_eqOn_bondsOf hΩ hm hRM (fun i x hx ↦ hU i x (mem_nearD_of_mem hx.1)) hV

/-- The expansion families read the base near the support, and the reference data on its layers. -/
theorem IsExpansionFamilyOn.congr_base {V V' : LBond S → GLN} (hΩ : S.IsWide ΩD) (hm : 2 ≤ S.mM)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hU : ∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U i x = U' i x)
    (hV : ∀ c ∈ retainedLayerBonds S ΩD, V c = V' c) {φ : (LBond S → Mat) → Forms[S]}
    (h : IsExpansionFamilyOn S hG ΩD V U r a φ) : IsExpansionFamilyOn S hG ΩD V' U' r a φ :=
  h.mono le_rfl
    (fun _ _ _ hA ↦ ⟨hA.1, (inLandauGauge_congr_of_nearD hΩ hm hRM hU hA.1).1 hA.2⟩)
    fun _ _ _ hA ↦ ⟨hA.1.congr_base hΩ hm hRM hU hV,
      (landauFieldNorm_congr_of_nearD hU hA.1.piF1_eq _).symm.trans_le hA.2⟩

/-- The uniqueness of the expansion field reads the base near the support, and the reference data on
its layers. -/
theorem IsExpansionUniqueOn.congr_base {V V' : LBond S → GLN} (hΩ : S.IsWide ΩD) (hm : 2 ≤ S.mM)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hU : ∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U i x = U' i x)
    (hV : ∀ c ∈ retainedLayerBonds S ΩD, V c = V' c)
    (h : IsExpansionUniqueOn S hG ΩD V U r a) : IsExpansionUniqueOn S hG ΩD V' U' r a := by
  have hU' : ∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U' i x = U i x := fun i x hx ↦ (hU i x hx).symm
  refine fun B hB ↦ (h B hB).anti fun A hA ↦ ⟨⟨hA.1.1, ?_⟩, ?_, ?_⟩
  · exact (inLandauGauge_congr_of_nearD hΩ hm hRM hU hA.1.1).2 hA.1.2
  · exact hA.2.1.congr_base hΩ hm hRM hU' fun c hc ↦ (hV c hc).symm
  · exact (landauFieldNorm_congr_of_nearD hU hA.1.1 _).trans_le hA.2.2

end Landau

/-! ### The gauges and the determining set -/

/-- **The axial gauge reads the two configurations on the blocks of the determining set** (Core,
`def:axial-gauge`). -/
theorem inAxialGauge_congr {t : TransportRule} {U₀' : Cfg[S]}
    (h₀ : ∀ p : BPt S, 0 < p.val.1 → AgreesOnDeterminingBlock S p 0 U₀ U₀')
    (h : ∀ p : BPt S, 0 < p.val.1 → AgreesOnDeterminingBlock S p 0 U U')
    (hA : InAxialGauge S t U₀ U) : InAxialGauge S t U₀' U' := by
  intro p j hj z hz x
  have hs : ∀ j < p.val.1, 4 * hS S + 2 ≤ MultiscaleAverages.nn (hS S) S.mT S.k j := fun j hj ↦
    (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans
      (RetainedInteriorAveragesStep.level_size S (hj.trans_le p.property.1))
  have hp := (Nat.zero_le j).trans_lt hj
  exact (averaged_transport_congr_on_determining_block S t p hs (h p hp) hj z hz x).symm.trans
    ((hA p j hj z hz x).trans
      (averaged_transport_congr_on_determining_block S t p hs (h₀ p hp) hj z hz x))

/-- The averages of a gauge transformation over the blocks of the determining set read the base on
these blocks (Core, `def:landau-gauge`, `lem:average`(ii)). -/
theorem averagedGauge_congr_on_determining_block (t : TransportRule) (p : BPt S)
    (h : AgreesOnDeterminingBlock S p 0 U₀ U₀')
    (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    ∀ j ≤ p.val.1, ∀ y, levelPoint S j y ∈ S.Δy p.val →
      averagedGauge S t U₀ u j y = averagedGauge S t U₀' u j y := by
  have hs : ∀ j < p.val.1, 4 * hS S + 2 ≤ MultiscaleAverages.nn (hS S) S.mT S.k j := fun j hj ↦
    (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans
      (RetainedInteriorAveragesStep.level_size S (hj.trans_le p.property.1))
  intro j
  induction j with
  | zero => exact fun _ _ _ ↦ rfl
  | succ j ih =>
    intro hj y hy
    have hj' : j < p.val.1 := hj
    have hz (x : BlockPaths.Pts (hS S)) := ih hj'.le
      (LatticePaths.ofs (MultiscaleAverages.up (hS S) S.mT S.k j y) (BlockPaths.offP (hS S) x))
      (bm_mem_determining_block S p hj' y hy _
        (AxialReference.bm_ofs (hs j hj') (BlockPaths.offP_inM (hS S) x)))
    have hz0 := ih hj'.le (MultiscaleAverages.up (hS S) S.mT S.k j y)
      (bm_mem_determining_block S p hj' y hy _ (by
        have h0 := AxialReference.bm_ofs (y := MultiscaleAverages.up (hS S) S.mT S.k j y)
          (hs j hj') (v := 0) fun _ ↦ by simp
        rwa [LatticePaths.ofs_zero] at h0))
    simp only [averagedGauge, hz, hz0,
      averaged_transport_congr_on_determining_block S t p hs h hj' y hy]

/-- **The admissible gauge transformations read the base on the blocks of the determining set**
(Core, `def:landau-gauge`). -/
theorem _root_.CoreLean.RetainedGauge.Admissible.congr_base {t : TransportRule}
    {u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h : RetainedGauge.Admissible S t U₀ u)
    (hU : ∀ p : BPt S, 0 < p.val.1 → AgreesOnDeterminingBlock S p 0 U₀ U₀') :
    RetainedGauge.Admissible S t U₀' u := by
  intro p
  rw [← h p]
  rcases Nat.eq_zero_or_pos p.val.1 with h0 | h0
  · rw [h0]; rfl
  · exact (averagedGauge_congr_on_determining_block t p (hU p h0) u _ le_rfl _
      (determining_centre_mem S p)).symm

/-! ### The extension of a base -/

/-- The neighbourhood `𝒩` for a block size `M₁` and a range `R₁` is one for smaller numbers (Core,
`lem:base-setting`(i)). -/
theorem _root_.CoreLean.WalkLocal.RetainedBaseNeighbourhood.mono {S : SeqDom} {m m' R₁ R₁' : ℕ}
    {ΩD : Set (Tor (ellT S.L S.mT))} {Z : Set (Site (SequenceAverages.N0 S))}
    (h : RetainedBaseNeighbourhood S m' R₁' ΩD Z) (hm : m ≤ m') (hR : R₁ ≤ R₁') :
    RetainedBaseNeighbourhood S m R₁ ΩD Z := by
  refine fun j hj y hy hy' hv x hx ↦ h j hj y hy hy' hv x (hx.trans ?_)
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
  gcongr

/-- The bonds of the layers of a support are those of the points of its fine sites: the ends of a
bond of a layer are fine sites. -/
theorem mem_retainedLayerBonds_ef_image_preimage_iff {c : LBond S} :
    c ∈ retainedLayerBonds S (S.ef '' (S.ef ⁻¹' ΩD)) ↔ c ∈ retainedLayerBonds S ΩD := by
  have h₀ : c.1.2.1 ∈ range S.ef := ⟨_, LayerBump.ef_initialFine S c⟩
  have h₁ : S.bend c.scale c.1.2.1 c.1.2.2 ∈ range S.ef := by
    rw [← LayerBump.ef_initialFine S c]
    exact ⟨_, ef_ynext S c.scale (LayerBump.initialFine S c) c.1.2.2⟩
  simp only [retainedLayerBonds, mem_ofPred_eq, image_preimage_eq_inter_range, mem_inter_iff, h₀,
    h₁, and_true]

/-- The sites within two fine spacings of the support lie in the neighbourhood `𝒩` of the base
(Core, `lem:base-setting`(i)). -/
theorem mem_of_dinf_le_two_of_retainedBaseNeighbourhood
    (hZ : RetainedBaseNeighbourhood S m R₁ ΩD Z) {x y : Site (SequenceAverages.N0 S)}
    (hy : S.ef y ∈ ΩD) (hxy : Blocks.dinf x y ≤ 2) : x ∈ Z := by
  refine retained_plaquette_neighbourhood_ball S m R₁ ΩD Z hZ (Nat.zero_le _)
    (by rw [S.Ω_zero]; exact mem_univ _) hy ?_
  have h0 : sp S.L S.k 0 = SequenceAverages.a0 S := by simp [sp, SequenceAverages.a0]
  rw [WalkFamilies.dist_ef_eq, h0]
  have h2 : (Blocks.dinf x y : ℝ) ≤ 2 := by exact_mod_cast hxy
  have ha := Lattices.sp_pos (k := S.k) S.Lpos 0
  rw [h0] at ha
  nlinarith

/-- **The extension of a base by `1` off `𝒩` is the base near the support.** -/
theorem retainedBaseGaugeExtension_eq_of_mem_nearD
    (hZ : RetainedBaseNeighbourhood S m R₁ ΩD Z) (U : Cfg[S]) (i : Fin 4)
    {x : Site (SequenceAverages.N0 S)} (hx : x ∈ nearD S (S.ef ⁻¹' ΩD)) :
    retainedBaseGaugeExtension (S := S) Z U i x = U i x := by
  classical
  obtain ⟨y, hy, hxy⟩ := hx
  refine ite_eq_left ⟨mem_of_dinf_le_two_of_retainedBaseNeighbourhood hZ hy (hxy.trans one_le_two),
    mem_of_dinf_le_two_of_retainedBaseNeighbourhood hZ hy ?_⟩
  refine (Blocks.dinf_triangle _ x _).trans ?_
  have : Blocks.dinf (x + unit (SequenceAverages.N0 S) i) x ≤ 1 := by
    exact dinf_add_unit x i
  omega

/-- **The extension of a base is the base on the blocks of the determining set** of positive scale:
they lie in `Ω₁`, hence in the support. -/
theorem agreesOnDeterminingBlock_retainedBaseGaugeExtension
    (hZ : RetainedBaseNeighbourhood S m R₁ ΩD Z) (hΩ : S.IsWide ΩD) (U : Cfg[S]) (p : BPt S)
    (hp : 0 < p.val.1) :
    AgreesOnDeterminingBlock S p 0 U (retainedBaseGaugeExtension (S := S) Z U) := by
  classical
  have hmem {x : Site (SequenceAverages.N0 S)} (hx : levelPoint S 0 x ∈ S.Δy p.val) : x ∈ Z := by
    have hΩ1 : S.ef x ∈ S.Ω 1 := S.Ω_anti hp
      (S.Δ_subset_Ω p.property.1 p.property.2.1.2 p.property.2.1.1 (S.mem_Δy.1 hx).1)
    refine retained_plaquette_neighbourhood_contains_support S m R₁ ΩD Z hZ ?_
    rcases hΩ with h | h
    · rw [h]; trivial
    · exact h _ ⟨_, hΩ1, by
        rw [dist_self]; exact mul_nonneg (by norm_num) (Lattices.sp_pos S.Lpos 1).le⟩
  intro μ x hx hx'
  exact (ite_eq_left ⟨hmem hx, hmem hx'⟩).symm

/-- **The extension of a base has the averages of the base on the layers of the support** (Core,
`lem:average`(ii)). -/
theorem layerData_retainedBaseGaugeExtension [NeZero N] (hZ : RetainedBaseNeighbourhood S m R₁ ΩD Z)
    (hW : SupportCollar S (S.ef ⁻¹' ΩD)) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (U : Cfg[S])
    {c : LBond S} (hc : c ∈ retainedLayerBonds S ΩD) :
    layerData S (retainedBaseGaugeExtension (S := S) Z U) c = layerData S U c := by
  classical
  have hZD := retained_plaquette_neighbourhood_contains_support S m R₁ ΩD Z hZ
  refine support_layerData_local S hW hRM _ _ (fun i x hx ↦ ite_eq_left ⟨hZD hx.1, hZD hx.2⟩) c ?_
  exact mem_retainedLayerBonds_ef_image_preimage_iff.2 hc

/-- **Fields which agree off the support have the same averages on the layers off the support**
(Core, `lem:critical-expansion`, the bonds off the support): those layers have the scale `0`, where
the averages are the fields. -/
theorem layerData_eq_of_eq_off [NeZero N] (hΩ : S.IsWide ΩD) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (h : ∀ μ x, ¬SupportCont.BondOf (S.ef ⁻¹' ΩD) μ x → U μ x = U₀ μ x) {c : LBond S}
    (hc : c ∉ retainedLayerBonds S ΩD) : layerData S U c = layerData S U₀ c := by
  have h0 : c.scale = 0 := by
    by_contra h0
    exact hc (retained_of_scale_pos S ΩD hRM (retained_nested_wide_margin ΩD hΩ) c
      (Nat.pos_of_ne_zero h0))
  rw [support_layerData_zero S U c h0, support_layerData_zero S U₀ c h0]
  refine h _ _ fun hb ↦ hc ⟨?_, ?_⟩
  · simpa [ef_initialFine] using hb.1
  · have h2 := ef_ynext S c.scale (initialFine S c) c.val.2.2
    rw [h0, ynext, pow_zero, Nat.cast_one, one_smul, ef_initialFine] at h2
    have h3 := hb.2
    rw [mem_preimage, h2] at h3
    rwa [← h0] at h3

end CoreLean.RetainedVariational
