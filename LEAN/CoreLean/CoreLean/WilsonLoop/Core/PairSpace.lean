module

public import CoreLean.WilsonLoop.Core.DerivedCondition
public import CoreLean.WilsonLoop.Core.DivergenceForm

/-!
# The space of pairs of a scale

The terms of an effective action of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) are
holomorphic functions on sets of pairs `(𝐔, 𝐉)` on the bonds of a domain `X`: the spaces
`𝔘^c_j(X; α₀, α₁, γ₀)` of `def:pair-space`.  A pair of the space is `𝐔 = e^{i a₀ A'} U` with a gauge
field `U` (its *real part*) whose plaquettes are small and which has a small gauge on the boxes in
`X` of a size `O(L M a_j)`, a small `1`-form `A'` with values in `𝔤^c`, small plaquettes of `𝐔`,
and a second entry `𝐉` of a small size in divergence form (`def:local-divergence-form`,
`Core/DivergenceForm.lean`); the condition (iv) bounds the derived minimisers of the pair
(`def:derived-minimiser`, `Core/DerivedCondition.lean`).

## Main definitions

* `CoreLean.WilsonLoop.PairOn.toForm`: the second entry `𝐉` of a pair, continued by `0` off the
  bonds of its set.
* `CoreLean.WilsonLoop.PairOn.toConfig`: the configuration `𝐔` of a pair, continued by `1` off the
  bonds of its set.
* `CoreLean.WilsonLoop.CoverBox`: a rectangular box of the covering space `ℤ⁴` of the torus, with
  `CoverBox.IsUnionOfCubes σ` (a union of cubes of the preimage of a grid of side `σ`) and
  `CoverBox.side` (its longest side).
* `CoreLean.WilsonLoop.HasGaugeOn G a U D s r`: on the set `D` of the covering space there is a
  gauge transformation `v` with values in `G` such that the lift of `U` is `U^v = e^{i a A}` with
  `s ‖A‖_∞ ≤ r` and `s² ‖∇_{id} A‖_∞ ≤ r` (Core, `eq:pair-space-real`, `eq:regular`).
* `CoreLean.WilsonLoop.IsPairSpaceConfigRep`: the conditions of `def:pair-space` on the
  configuration `𝐔` of a pair with a real part `U` and a form `A'` (a *representative*): (i), (ii)
  and the plaquettes of (iii).
* `CoreLean.WilsonLoop.IsPairSpaceRep`: the conditions (i)–(iii), adding those on the second
  entry.
* `CoreLean.WilsonLoop.repForms`: the forms `A'` of the representatives with a fixed real part
  `U`.
* `CoreLean.WilsonLoop.PairSpaceParams`: the fixed data `CoreLean.WilsonLoop.CorePairSetting` of
  the spaces (upstream's `PairSetting`: `β_d`, `B_r`, the constants of the derived minimisers of
  (iv), `M_c`, with the conditions of `def:minimal-sequence` and `def:block-size`) and the number
  `β ∈ (0, 1)`.
* `CoreLean.WilsonLoop.pairSpace`: the set `𝔘^c_j(X; α₀, α₁, γ₀)` of `def:pair-space`.

## Main statements

* `CoreLean.WilsonLoop.pairSpace_mono`: the spaces increase with the constants.
* `CoreLean.WilsonLoop.PairOn.restrict_mem_pairSpace`: the restriction to `Y ⊆ X` of a pair of
  `𝔘^c_j(X; α₀, α₁, γ₀)` lies in `𝔘^c_j(Y; α₀, α₁, γ₀)` (Core, `lem:restriction` for `j' = j`).
* `CoreLean.WilsonLoop.PairOn.trivial_mem_pairSpace`: the trivial pair `(1, 0)` lies in every
  space with nonnegative constants (its condition (iv) is
  `CoreLean.RetainedSmallField.derivedCharts_one` and
  `CoreLean.RetainedSmallField.derivedBounds_one`, `lem:critical-membership` at `U = 1`).
* `CoreLean.WilsonLoop.CoverBox.IsUnionOfCubes.coverCube_subset`: a box which is a union of cubes
  contains every cube of the grid which it meets.

## Implementation notes

* **The boxes of (i) are boxes of the covering space** `ℤ⁴`, as the Core states ("the boxes are
  boxes of `ℝ⁴` whose images under the covering map lie in `X`, the grid and the field being
  replaced by their preimage and lift").  A box is a union of cubes of the preimage of `π_j`, of
  the side `σ = M L^j` (in units of `a₀`), when its corner is `≡ -(σ - 1)/2 (mod σ)` and its sides
  are multiples of `σ` (`CoverBox.IsUnionOfCubes`); the cubes of `π_j` are centred at the multiples
  of `σ` (`CubeGrid.centre`).  The side `s_□` of the Core is `CoverBox.side · a₀`.
* **The gauge `A` of (i) takes its values in `𝔤`**: `U^v = e^{i a₀ A}` with `U^v` in `G`; the Core
  does not say it in `def:pair-space` and says it in `def:regular-pairs`(ii), of which (i) is the
  local form.
* **The plaquettes of `X`** are the plaquettes `p_{μν}(x)`, `μ ≠ ν`, of both orientations with
  their four corners in `X`, as the Core's `S_p` (`def:bonds`(iii), (v)); for the real part `U`
  the two orientations give the same bound (`plaqDev_swap`); for the configuration `𝐔` of a pair
  the plaquette `V = 𝐔(∂p)` of one orientation is the inverse of the other, and
  `|V⁻¹ - 1| ≤ ‖V⁻¹‖ |V - 1|`; `|·|` is the Hilbert–Schmidt norm
  `CoreLean.hs` (Core, `def:group`), as in `plaqDev`.  The norms `‖·‖` of forms are operator
  norms.
* **The real part** is a field `U : SupportField G X` on the bonds of `X`; the differences and
  transports read it continued by `1`, and they read it on the bonds of `X` only (the `congr`
  lemmas).  The form `A'` is a form on the torus read on the bonds of `X`.
* **The condition (iv)** is `CoreLean.WilsonLoop.CorePairSetting.Derived`
  (`Core/DerivedCondition.lean`), for the real part `U` and the configuration `𝐔` of the pair
  continued by `1`: upstream's derived minimisers (`CoreLean.RetainedSmallField.derivedMinimiser`)
  on the torus of the cube system have charts of `lem:support-moved-minimiser`
  (`CoreLean.RetainedSmallField.DerivedCharts`) and satisfy upstream's bounds
  (`CoreLean.RetainedSmallField.DerivedBounds`); both read `U` and `𝐔` on the bonds of `X` only.
  The chart is picked by choice upstream.  Its independence of the base `U₀` (the uniqueness of
  the axial minimal configuration, `def:derived-minimiser`, `thm:minimiser`(ii), `thm:support`)
  and the independence of the real part `U` (`lem:derived-real-part`) are not proved.
* The definitions are stated for every `j`; the Core's `j ∈ [k]` enters the lemmas which need it.

## Bridges

`Core/PairSpaceBridge.lean` connects these objects to upstream's encodings
(`CoreLean/WideClassCover.lean`): `CoverBox.sites_cube` (`Blocks.Box`), `ofs_zero_eq_proj`
(`Blocks.proj`), `CoverBox.isUnionOfCubes_pow_iff` (the congruence of the corners),
`CoverBox.isClassCube_cube_iff_liftCube` (`Blocks.DomSeq.LiftCube`), `regWide_iff_hasGaugeOn`
(`Blocks.DomSeq.RegWide`) and `PairOn.eqOnBondsIn_toConfig_expMul` (`expMul`).
-/

@[expose] public section

open Finset Matrix Complex

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open LatticePaths

/-! ### The configuration of a pair -/

namespace PairOn

variable [NeZero n] {X Y : Finset (Site n)}

/-- The configuration `𝐔` of a pair on `X` as a configuration on the torus, continued by `1` off
the bonds of `X`.  The plaquettes of `X` read it on the bonds of `X` only. -/
def toConfig (q : PairOn N X) : Config N n :=
  fun μ x ↦ if h : (μ, x) ∈ bondsIn X then q.U ⟨(μ, x), h⟩ else 1

theorem toConfig_of_mem (q : PairOn N X) {b : Fin 4 × Site n} (hb : b ∈ bondsIn X) :
    q.toConfig b.1 b.2 = q.U ⟨b, hb⟩ :=
  dite_eq_left hb

@[simp]
theorem toConfig_trivial : (trivial : PairOn N X).toConfig = 1 := by
  funext μ x
  simp [toConfig, trivial]

/-- The configuration of the restriction agrees with that of the pair on the bonds of `Y`. -/
theorem toConfig_restrict (h : Y ⊆ X) (q : PairOn N X) :
    EqOnBondsIn Y (q.restrict h).toConfig q.toConfig := fun b hb ↦ by
  rw [toConfig_of_mem _ hb, toConfig_of_mem _ (bondsIn_mono h hb)]
  rfl

/-- **The second entry `𝐉` of a pair as a `1`-form of the torus**, continued by `0` off the bonds
of `X` (as `toConfig` continues `𝐔` by `1`). -/
def toForm (q : PairOn N X) : Form1 N n :=
  Form1.ofBondsIn X q.J

theorem toForm_of_mem (q : PairOn N X) {b : Fin 4 × Site n} (hb : b ∈ bondsIn X) :
    q.toForm b.1 b.2 = q.J ⟨b, hb⟩ :=
  Form1.ofBondsIn_of_mem q.J hb

@[simp]
theorem toForm_apply (q : PairOn N X) (b : bondsIn X) : q.toForm b.1.1 b.1.2 = q.J b :=
  q.toForm_of_mem b.2

theorem toForm_of_notMem (q : PairOn N X) {μ : Fin 4} {x : Site n} (hb : (μ, x) ∉ bondsIn X) :
    q.toForm μ x = 0 :=
  Form1.ofBondsIn_of_notMem q.J hb

@[simp]
theorem toForm_trivial : (trivial : PairOn N X).toForm = 0 := by
  funext μ x
  by_cases hb : (μ, x) ∈ bondsIn X
  · exact (toForm_of_mem _ (b := (μ, x)) hb).trans rfl
  · exact toForm_of_notMem _ hb

/-- The second entry of the restriction agrees with that of the pair on the bonds of `Y`. -/
theorem toForm_restrict (h : Y ⊆ X) (q : PairOn N X) :
    EqOnBondsIn Y (q.restrict h).toForm q.toForm := fun b hb ↦ by
  rw [toForm_of_mem _ hb, toForm_of_mem _ (bondsIn_mono h hb)]
  rfl

/-- The configuration of the restriction to `X` of a pair on the torus agrees with the
configuration of the torus on the bonds of `X`. -/
theorem toConfig_ofConfig (U : Config N n) (J : Form1 N n) :
    EqOnBondsIn X (ofConfig X U J).toConfig U := fun b hb ↦ by
  rw [toConfig_of_mem _ hb, ofConfig_U]

end PairOn

/-- A field on `X` continued by `1` is the field at the bonds of `X`. -/
theorem SupportField.toConfig_extend_of_mem [NeZero n] {G : GaugeGroup N} {X : Finset (Site n)}
    (U : SupportField G X) {b : Fin 4 × Site n} (hb : b ∈ bondsIn X) :
    (U.extend 1).toConfig b.1 b.2 = (U ⟨b, hb⟩ : GLN) := by
  simp [GField.toConfig, SupportField.extend_of_mem 1 U hb]

/-- A field on `X` continued by `1` agrees at the bonds of `Y` with the continuation of its
restriction to `Y`. -/
theorem SupportField.toConfig_extend_restrict_of_mem [NeZero n] {G : GaugeGroup N}
    {X Y : Finset (Site n)} (U : SupportField G X) {b : Fin 4 × Site n} (hb : b ∈ bondsIn Y) :
    ((SupportField.restrict Y (U.extend 1)).extend 1).toConfig b.1 b.2 =
      (U.extend 1).toConfig b.1 b.2 := by
  simp only [GField.toConfig, SupportField.extend_of_mem 1 _ hb, SupportField.restrict]

/-! ### Boxes of the covering space -/

/-- **A rectangular box of the covering space** `ℤ⁴` of the torus: the sites `z` with
`corner ν ≤ z ν < corner ν + len ν` in every direction `ν` (Core, `def:pair-space`(i): "the boxes
are boxes of `ℝ⁴`"). -/
@[ext]
structure CoverBox where
  /-- The corner of the box with the least coordinates. -/
  corner : Fin 4 → ℤ
  /-- The number of sites of the box in each direction. -/
  len : Fin 4 → ℕ

namespace CoverBox

/-- The sites of the box. -/
def sites (B : CoverBox) : Set (Fin 4 → ℤ) :=
  {z | ∀ ν, B.corner ν ≤ z ν ∧ z ν < B.corner ν + B.len ν}

/-- The longest side `s_□ / a₀` of the box. -/
def side (B : CoverBox) : ℕ := univ.sup B.len

@[simp]
theorem mem_sites {B : CoverBox} {z : Fin 4 → ℤ} :
    z ∈ B.sites ↔ ∀ ν, B.corner ν ≤ z ν ∧ z ν < B.corner ν + B.len ν :=
  Iff.rfl

theorem len_le_side (B : CoverBox) (ν : Fin 4) : B.len ν ≤ B.side :=
  le_sup (f := B.len) (mem_univ ν)

/-- **The box is a union of cubes of the preimage of a grid of side `σ`**: the cubes of the
grid are centred at the multiples of `σ` and contain the sites within `(σ - 1)/2` of their
centres (`CubeGrid.sites`), so the box is a union of them when its corner is
`≡ -(σ - 1)/2 (mod σ)` and its sides are multiples of `σ`. -/
def IsUnionOfCubes (B : CoverBox) (σ : ℕ) : Prop :=
  ∀ ν, (σ : ℤ) ∣ B.corner ν + ((σ : ℤ) - 1) / 2 ∧ σ ∣ B.len ν

/-- The box is a cube. -/
def IsCube (B : CoverBox) : Prop := ∀ μ ν, B.len μ = B.len ν

/-- The cube of the preimage in `ℤ⁴` of the grid of side `σ` with the centre `σ u`: the sites
within `(σ - 1)/2` of the centre in every coordinate (`CubeGrid.sites` in the torus). -/
def coverCube (σ : ℕ) (u : Fin 4 → ℤ) : Set (Fin 4 → ℤ) :=
  {w | ∀ ν, |w ν - σ * u ν| ≤ ((σ : ℤ) - 1) / 2}

/-- **A union of cubes contains every cube of the grid which it meets**, for an odd side `σ`:
the arithmetic condition `IsUnionOfCubes` says that the box is a union of cubes of the preimage
of the grid. -/
theorem IsUnionOfCubes.coverCube_subset {B : CoverBox} {σ : ℕ} (hB : B.IsUnionOfCubes σ)
    (hσ : Odd σ) {u : Fin 4 → ℤ} (hu : (coverCube σ u ∩ B.sites).Nonempty) :
    coverCube σ u ⊆ B.sites := by
  obtain ⟨w, hw, hwB⟩ := hu
  obtain ⟨k, rfl⟩ := hσ
  intro w' hw' ν
  have hk : (((2 * k + 1 : ℕ) : ℤ) - 1) / 2 = k := by push_cast; omega
  obtain ⟨⟨t, ht⟩, ⟨l, hl⟩⟩ := hB ν
  have h1 := abs_le.1 (hw ν)
  have h2 := abs_le.1 (hw' ν)
  rw [hk] at h1 h2
  obtain ⟨h3, h4⟩ := hwB ν
  have hl' : (B.len ν : ℤ) = ((2 * k + 1 : ℕ) : ℤ) * l := by exact_mod_cast hl
  push_cast at ht hl' h1 h2
  rw [show (2 * (k : ℤ) + 1 - 1) / 2 = k by omega] at ht
  have hσ0 : (0 : ℤ) < 2 * k + 1 := by positivity
  have htu : t ≤ u ν := by
    by_contra hc
    nlinarith [mul_le_mul_of_nonneg_left (show u ν + 1 ≤ t by omega) hσ0.le]
  have hut : u ν + 1 ≤ t + l := by
    by_contra hc
    nlinarith [mul_le_mul_of_nonneg_left (show t + l ≤ u ν by omega) hσ0.le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left htu hσ0.le]
  · nlinarith [mul_le_mul_of_nonneg_left hut hσ0.le]

end CoverBox

/-! ### Gauges on sets of the covering space -/

/-- **A small gauge on a set of the covering space** (Core, `def:pair-space`(i),
`eq:pair-space-real`; `def:regular-pairs`(ii), `eq:regular`): there are a gauge transformation `v`
with values in `G` on the sites of `D ⊆ ℤ⁴` and a `1`-form `A` with values in `𝔤` on its bonds
such that the lift `z ↦ U(proj z)` of `U` satisfies `U^v = e^{i a A}` on the bonds of `D`, with
`s ‖A‖_∞ ≤ r` on the bonds of `D` and `s² ‖∇_{id} A‖_∞ ≤ r` on the cells in `D`, the component
`(∇_{id} A)_{μν}(z) = a⁻¹ (A_ν(z + e_μ) - A_ν(z))` having the cell of the bonds `(z, z + e_ν)` and
`(z + e_μ, z + e_μ + e_ν)`.  In `def:pair-space`(i) the scale is `s = a_j`. -/
def HasGaugeOn (G : GaugeGroup N) (a : ℝ) (U : Config N n) (D : Set (Fin 4 → ℤ)) (s r : ℝ) :
    Prop :=
  ∃ (v : (Fin 4 → ℤ) → G.carrier) (A : Fin 4 → (Fin 4 → ℤ) → Mat),
    (∀ μ z, z ∈ D → z + Pi.single μ 1 ∈ D → A μ z ∈ G.lie ∧
      (v z : GLN) * U μ (ofs 0 z) * ((v (z + Pi.single μ 1) : GLN))⁻¹ =
        expU ((I * a) • A μ z) ∧ s * ‖A μ z‖ ≤ r) ∧
    ∀ μ ν z, z ∈ D → z + Pi.single ν 1 ∈ D → z + Pi.single μ 1 ∈ D →
      z + Pi.single μ 1 + Pi.single ν 1 ∈ D →
      s ^ 2 * ‖(a : ℂ)⁻¹ • (A ν (z + Pi.single μ 1) - A ν z)‖ ≤ r

namespace HasGaugeOn

variable {G : GaugeGroup N} {a s r r' : ℝ} {U U' : Config N n} {D D' : Set (Fin 4 → ℤ)}

/-- The gauge condition weakens with the bound. -/
theorem mono_const (h : HasGaugeOn G a U D s r) (hr : r ≤ r') : HasGaugeOn G a U D s r' :=
  let ⟨v, A, hb, hc⟩ := h
  ⟨v, A, fun μ z hz hz' ↦ ⟨(hb μ z hz hz').1, (hb μ z hz hz').2.1, (hb μ z hz hz').2.2.trans hr⟩,
    fun μ ν z h₀ h₁ h₂ h₃ ↦ (hc μ ν z h₀ h₁ h₂ h₃).trans hr⟩

/-- The gauge condition holds on smaller sets. -/
theorem mono (h : HasGaugeOn G a U D s r) (hD : D' ⊆ D) : HasGaugeOn G a U D' s r :=
  let ⟨v, A, h₁, h₂⟩ := h
  ⟨v, A, fun μ z hz hz' ↦ h₁ μ z (hD hz) (hD hz'),
    fun μ ν z h₀ h₁' h₂' h₃ ↦ h₂ μ ν z (hD h₀) (hD h₁') (hD h₂') (hD h₃)⟩

/-- The gauge condition on `D` reads the configuration on the bonds of the image of `D` only. -/
theorem congr (hU : ∀ μ z, z ∈ D → z + Pi.single μ 1 ∈ D → U μ (ofs 0 z) = U' μ (ofs 0 z))
    (h : HasGaugeOn G a U D s r) : HasGaugeOn G a U' D s r :=
  let ⟨v, A, h₁, h₂⟩ := h
  ⟨v, A, fun μ z hz hz' ↦ by rw [← hU μ z hz hz']; exact h₁ μ z hz hz', h₂⟩

/-- The trivial configuration has the trivial gauge, `v = 1`, `A = 0`. -/
theorem one (hr : 0 ≤ r) : HasGaugeOn G a (1 : Config N n) D s r :=
  ⟨1, 0, fun μ z _ _ ↦ ⟨G.zero_mem_lie, by ext1; simp, by simpa using hr⟩,
    fun μ ν z _ _ _ _ ↦ by simpa using hr⟩

end HasGaugeOn

/-- The gauge condition on a set whose image lies in `X` reads the configuration on the bonds of
`X` only. -/
theorem HasGaugeOn.congr_of_subset [NeZero n] {G : GaugeGroup N} {a s r : ℝ} {U U' : Config N n}
    {D : Set (Fin 4 → ℤ)} {X : Finset (Site n)} (hU : EqOnBondsIn X U U')
    (hD : ∀ z ∈ D, ofs 0 z ∈ X) (h : HasGaugeOn G a U D s r) : HasGaugeOn G a U' D s r :=
  h.congr fun _ z hz hz' ↦ hU _ (mem_bondsIn_ofs (hD z hz) (hD _ hz'))

/-! ### The space of pairs of a scale -/

/-- **The conditions of `def:pair-space` on the configuration of a pair**: for a pair
`q = (𝐔, 𝐉)` on the bonds of `X`, at the scale `j`, with the constants `α₀`, `α₁`, the number
`B_r`, the real part `U` and the `1`-form `A'`:

* `𝐔 = e^{i a₀ A'} U` on the bonds of `X`;
* (i) `|U(∂p) - 1| ≤ α₀ (a₀/a_j)²` for the plaquettes `p` of `X`, and every box `□` of the covering
  space which is a union of cubes of the preimage of `π_j`, with sides of at most `20 L M a_j` and
  with its image in `X`, has a gauge `U^v = e^{i a₀ A}` with
  `a_j ‖A‖_∞, a_j² ‖∇_{id} A‖_∞ ≤ (s_□/a_j) B_r α₀` (`eq:pair-space-real`);
* (ii) `A'` has its values in `𝔤^c`, and `a_j ‖A'‖_∞ ≤ α₁`, `a_j² ‖∇_U A'‖_∞ ≤ α₁` on `X`, the
  component `(∇_U A')_{μν}(x) = D_{U,μ} A'_ν(x)` having the cell of the corners of `p_{μν}(x)`;
* (iii), the plaquettes: `|𝐔(∂p) - 1| ≤ α₀ (a₀/a_j)²` for the plaquettes `p` of `X`.

These are the conditions which do not read the second entry `𝐉`; `IsPairSpaceRep` adds those on
`𝐉`.  The terms which read the configuration only (`lem:pair-terms`) are stated on them. -/
structure IsPairSpaceConfigRep (C : CubeSystem) (G : GaugeGroup N) (Br : ℝ) (j : ℕ)
    {X : Finset (Site C.size)} (α₀ α₁ : ℝ) (q : PairOn N X) (U : SupportField G X)
    (A' : Form1 N C.size) : Prop where
  /-- `𝐔 = e^{i a₀ A'} U` on the bonds of `X`. -/
  eq : ∀ b, q.U b = expU ((I * C.spacing 0) • A' b.1.1 b.1.2) * (U b : GLN)
  /-- (i) The plaquettes `p_{μν}(x)`, `μ ≠ ν`, of the real part, of both orientations (the
  Core's plaquettes `S_p`). -/
  plaq_le : ∀ x μ ν, μ ≠ ν → plaqCorners x μ ν ⊆ X →
    (plaqDev (U.extend 1) (x, μ, ν) : ℝ) ≤ α₀ * (C.spacing 0 / C.spacing j) ^ 2
  /-- (i) The gauges on the boxes of the covering space in `X` (`eq:pair-space-real`). -/
  box : ∀ B : CoverBox, B.IsUnionOfCubes (C.L ^ (C.eM + j)) → B.side ≤ 20 * C.L * C.M * C.L ^ j →
    (∀ z ∈ B.sites, ofs 0 z ∈ X) →
    HasGaugeOn G (C.spacing 0) (U.extend 1).toConfig B.sites (C.spacing j)
      (B.side * C.spacing 0 / C.spacing j * Br * α₀)
  /-- (ii) `A'` has its values in `𝔤^c` on the bonds of `X`. -/
  form_mem : ∀ b ∈ bondsIn X, A' b.1 b.2 ∈ G.lieC
  /-- (ii) `a_j ‖A'‖_∞ ≤ α₁` on `X`. -/
  form_le : ∀ b ∈ bondsIn X, C.spacing j * ‖A' b.1 b.2‖ ≤ α₁
  /-- (ii) `a_j² ‖∇_U A'‖_∞ ≤ α₁` on `X`. -/
  grad_le : ∀ x μ ν, plaqCorners x μ ν ⊆ X →
    C.spacing j ^ 2 * ‖Dfw (C.spacing 0 : ℂ) (U.extend 1).toConfig μ (A' ν) x‖ ≤ α₁
  /-- (iii) The plaquettes `p_{μν}(x)`, `μ ≠ ν`, of the pair, of both orientations (the Core's
  plaquettes `S_p`, `def:bonds`(iii), (v)); for a complex configuration the plaquette of the
  opposite orientation is the inverse `V⁻¹` of `V = 𝐔(∂p)`, and `|V⁻¹ - 1| ≤ ‖V⁻¹‖ |V - 1|`. -/
  plaq_pair_le : ∀ x μ ν, μ ≠ ν → plaqCorners x μ ν ⊆ X →
    hs (((plaq q.toConfig μ ν x : GLN) : Mat) - 1) ≤ α₀ * (C.spacing 0 / C.spacing j) ^ 2

/-- **The conditions (i)–(iii) of `def:pair-space`** for a pair `q = (𝐔, 𝐉)` on the bonds of `X`,
at the scale `j`, with the constants `α₀`, `α₁`, `γ₀`, the number `B_r` and the Hölder exponent
`β_d` of the second entries, the real part `U` and the `1`-form `A'`: the conditions on the
configuration (`IsPairSpaceConfigRep`), and

* (iii) `𝐉` has its values in `𝔤^c` and is of the size `γ₀` at the scale `j` on `X` with respect
  to `U` (`def:local-divergence-form`).

The forms of the second entry are not part of the representative: (iii) asks that they exist. -/
structure IsPairSpaceRep (C : CubeSystem) (G : GaugeGroup N) (βd Br : ℝ) (j : ℕ)
    {X : Finset (Site C.size)} (α₀ α₁ γ₀ : ℝ) (q : PairOn N X) (U : SupportField G X)
    (A' : Form1 N C.size) : Prop extends IsPairSpaceConfigRep C G Br j α₀ α₁ q U A' where
  /-- The second entry has its values in `𝔤^c` at every bond of `X` (Core, `def:pair-space`: the
  pairs are points of `(G^c)^𝖻 × (𝔤^c)^𝖻`), also at the bonds which are not interior. -/
  J_mem : ∀ b, q.J b ∈ G.lieC
  /-- (iii) The second entry is of the size `γ₀` at the scale `j` on `X` with respect to `U`. -/
  size : HasDivergenceSize G C.toScales (U.extend 1).toConfig X j βd γ₀ q.J

/-- **The forms of the representatives with a fixed real part**: the `1`-forms `A'` such that
`e^{i a₀ A'} U` is the configuration of a pair on `X` with the conditions of `def:pair-space` on
the configuration at the scale `j` (`IsPairSpaceConfigRep`), for the real part `U`.  The Core's
`lem:pair-terms` asks the holomorphy of the terms in `A'` at a fixed real part on the forms of the
representatives of the pairs of the space; the terms read the configuration only, and this set
contains those forms (`IsPairSpaceRep.mem_repForms`). -/
def repForms (C : CubeSystem) (G : GaugeGroup N) (Br : ℝ) (j : ℕ) {X : Finset (Site C.size)}
    (α₀ α₁ : ℝ) (U : SupportField G X) : Set (Form1 N C.size) :=
  {A' | ∃ q, IsPairSpaceConfigRep C G Br j α₀ α₁ q U A'}

@[simp]
theorem mem_repForms {C : CubeSystem} {G : GaugeGroup N} {Br : ℝ} {j : ℕ}
    {X : Finset (Site C.size)} {α₀ α₁ : ℝ} {U : SupportField G X} {A' : Form1 N C.size} :
    A' ∈ repForms C G Br j α₀ α₁ U ↔ ∃ q, IsPairSpaceConfigRep C G Br j α₀ α₁ q U A' :=
  Iff.rfl

/-- The form of a representative of a pair lies in the forms of the representatives. -/
theorem IsPairSpaceRep.mem_repForms {C : CubeSystem} {G : GaugeGroup N} {βd Br : ℝ} {j : ℕ}
    {X : Finset (Site C.size)} {α₀ α₁ γ₀ : ℝ} {q : PairOn N X} {U : SupportField G X}
    {A' : Form1 N C.size} (h : IsPairSpaceRep C G βd Br j α₀ α₁ γ₀ q U A') :
    A' ∈ repForms C G Br j α₀ α₁ U :=
  ⟨q, h.toIsPairSpaceConfigRep⟩

variable (N) in
/-- **The numbers of the spaces of pairs** (Core, `def:pair-space`, `def:pair-space-layers`,
`def:other-terms`): the fixed data `CorePairSetting` of the spaces of pairs (upstream's
`PairSetting` on the torus of `C`: the Hölder exponent `β_d ∈ (0, 1)` of the second entries, the
number `B_r ≥ 1` of the gauges on the boxes, the constants of `lem:support-moved-minimiser` and the
block size `M_c` of the minimal sequences of the condition (iv), with the conditions of
`def:minimal-sequence` and `def:block-size`), and the constant `β ∈ (0, 1)` of the factors
`c_{j,n}` of the spaces of several scales. -/
structure PairSpaceParams (C : CubeSystem) (G : GaugeGroup N) [NeZero N] where
  /-- The fixed data of the spaces of pairs. -/
  setting : CorePairSetting N C G
  /-- The constant `β` of the factors `c_{j,n}` (`eq:layer-factor`). -/
  β : ℝ
  β_pos : 0 < β
  β_lt_one : β < 1

namespace PairSpaceParams

variable [NeZero N] {C : CubeSystem} {G : GaugeGroup N} (P : PairSpaceParams N C G)

/-- The Hölder exponent `β_d` of the second entries. -/
abbrev βd : ℝ := P.setting.pair.βd

/-- The number `B_r` of the gauges on the boxes. -/
abbrev Br : ℝ := P.setting.pair.Br

/-- `β_d > 0`. -/
theorem βd_pos : 0 < P.βd := P.setting.pair.βd_pos

/-- `β_d < 1`. -/
theorem βd_lt_one : P.βd < 1 := P.setting.pair.βd_lt_one

/-- `B_r ≥ 1`. -/
theorem one_le_Br : 1 ≤ P.Br := P.setting.pair.one_le_Br

/-- `B_r ≥ 0`. -/
theorem Br_nonneg : 0 ≤ P.Br :=
  zero_le_one.trans P.one_le_Br

end PairSpaceParams

/-- **The space of pairs of a scale** `𝔘^c_j(X; α₀, α₁, γ₀)` (Core, `def:pair-space`): the pairs on
the bonds of `X` which have a representative satisfying (i)–(iii) (`IsPairSpaceRep`) with the
numbers `β_d`, `B_r` of `P`, and the condition (iv) (`CorePairSetting.Derived`): for the real part
`U` and the configuration `𝐔` of the pair, both continued by `1`, the derived configurations of
`def:derived-minimiser` on the unions of cubes in `X` have charts and satisfy
`eq:pair-space-derived`.  The Core's `𝔘^c_j(X; α₀, α₁)` is `pairSpace P j X α₀ α₁ α₀`. -/
def pairSpace [NeZero N] {C : CubeSystem} {G : GaugeGroup N} (P : PairSpaceParams N C G) (j : ℕ)
    (X : Finset (Site C.size)) (α₀ α₁ γ₀ : ℝ) : Set (PairOn N X) :=
  {q | ∃ U A', IsPairSpaceRep C G P.βd P.Br j α₀ α₁ γ₀ q U A' ∧
    P.setting.Derived j X α₀ (U.extend 1).toConfig q.toConfig}

section PairSpaceAPI

variable {C : CubeSystem} {G : GaugeGroup N} {βd Br : ℝ} {j : ℕ}
  {X Y : Finset (Site C.size)} {α₀ α₁ γ₀ α₀' α₁' γ₀' : ℝ} {q : PairOn N X}
  {U : SupportField G X} {A' : Form1 N C.size}

variable [NeZero N] {P : PairSpaceParams N C G} in
theorem mem_pairSpace :
    q ∈ pairSpace P j X α₀ α₁ γ₀ ↔
      ∃ U A', IsPairSpaceRep C G P.βd P.Br j α₀ α₁ γ₀ q U A' ∧
        P.setting.Derived j X α₀ (U.extend 1).toConfig q.toConfig :=
  Iff.rfl

/-- The plaquette bound (i) of the real part at a positive plaquette of `X`. -/
theorem IsPairSpaceConfigRep.plaq_le_of_mem (h : IsPairSpaceConfigRep C G Br j α₀ α₁ q U A')
    {p : Site C.size × Fin 4 × Fin 4} (hp : p ∈ plaquettesIn X) :
    (plaqDev (U.extend 1) p : ℝ) ≤ α₀ * (C.spacing 0 / C.spacing j) ^ 2 :=
  let ⟨hlt, hsub⟩ := mem_plaquettesIn.1 hp
  h.plaq_le p.1 p.2.1 p.2.2 hlt.ne hsub

/-- The plaquette bound (iii) of the pair at a positive plaquette of `X`. -/
theorem IsPairSpaceConfigRep.plaq_pair_le_of_mem (h : IsPairSpaceConfigRep C G Br j α₀ α₁ q U A')
    {p : Site C.size × Fin 4 × Fin 4} (hp : p ∈ plaquettesIn X) :
    hs (((plaq q.toConfig p.2.1 p.2.2 p.1 : GLN) : Mat) - 1) ≤
      α₀ * (C.spacing 0 / C.spacing j) ^ 2 :=
  let ⟨hlt, hsub⟩ := mem_plaquettesIn.1 hp
  h.plaq_pair_le p.1 p.2.1 p.2.2 hlt.ne hsub

/-- The factor `(s_□/a_m) B_r` of the bounds of the gauges on a box is nonnegative for
`B_r ≥ 0`. -/
theorem boxFactor_nonneg (C : CubeSystem) (B : CoverBox) (m : ℕ) {Br : ℝ} (hBr : 0 ≤ Br) :
    0 ≤ B.side * C.spacing 0 / C.spacing m * Br :=
  mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (C.spacing_pos 0).le)
    (C.spacing_pos m).le) hBr

/-- The conditions on the configuration weaken as the constants grow, for `B_r ≥ 0`. -/
theorem IsPairSpaceConfigRep.mono (h : IsPairSpaceConfigRep C G Br j α₀ α₁ q U A') (hBr : 0 ≤ Br)
    (h₀ : α₀ ≤ α₀') (h₁ : α₁ ≤ α₁') : IsPairSpaceConfigRep C G Br j α₀' α₁' q U A' where
  eq := h.eq
  plaq_le x μ ν hμν hp :=
    (h.plaq_le x μ ν hμν hp).trans (mul_le_mul_of_nonneg_right h₀ (sq_nonneg _))
  box B hB hs hX :=
    (h.box B hB hs hX).mono_const <| mul_le_mul_of_nonneg_left h₀ (boxFactor_nonneg C B j hBr)
  form_mem := h.form_mem
  form_le b hb := (h.form_le b hb).trans h₁
  grad_le x μ ν hp := (h.grad_le x μ ν hp).trans h₁
  plaq_pair_le x μ ν hμν hp :=
    (h.plaq_pair_le x μ ν hμν hp).trans (mul_le_mul_of_nonneg_right h₀ (sq_nonneg _))

/-- The conditions (i)–(iii) weaken as the constants grow, for `B_r ≥ 0`. -/
theorem IsPairSpaceRep.mono (h : IsPairSpaceRep C G βd Br j α₀ α₁ γ₀ q U A') (hBr : 0 ≤ Br)
    (h₀ : α₀ ≤ α₀') (h₁ : α₁ ≤ α₁') (hγ : γ₀ ≤ γ₀') :
    IsPairSpaceRep C G βd Br j α₀' α₁' γ₀' q U A' where
  toIsPairSpaceConfigRep := h.toIsPairSpaceConfigRep.mono hBr h₀ h₁
  J_mem := h.J_mem
  size := h.size.mono_const hγ

variable [NeZero N] {P : PairSpaceParams N C G} in
/-- **The spaces increase with the constants** (Core, the proof of `lem:restriction`: "the sets of
`def:pair-space` increase with the constants"). -/
theorem pairSpace_mono (h₀ : α₀ ≤ α₀') (h₁ : α₁ ≤ α₁') (hγ : γ₀ ≤ γ₀') :
    pairSpace P j X α₀ α₁ γ₀ ⊆ pairSpace P j X α₀' α₁' γ₀' :=
  fun _ ⟨U, A', hq, hD⟩ ↦ ⟨U, A', hq.mono P.Br_nonneg h₀ h₁ hγ, hD.mono h₀⟩

/-- **Restriction at the same scale of the conditions on the configuration**: the restriction to
`Y ⊆ X` of a representative is a representative on `Y`, with the restricted real part, the same
form `A'`, and the same constants.  The plaquettes and bonds of `Y` are those of `X`, a box with
its image in `Y` has its image in `X`, and the gauges, differences and transports read the real
part on the bonds of `Y` only. -/
theorem IsPairSpaceConfigRep.restrict (h : IsPairSpaceConfigRep C G Br j α₀ α₁ q U A')
    (hY : Y ⊆ X) :
    IsPairSpaceConfigRep C G Br j α₀ α₁ (q.restrict hY) (SupportField.restrict Y (U.extend 1))
      A' := by
  have hU : EqOnBondsIn Y ((SupportField.restrict Y (U.extend 1)).extend 1).toConfig
      (U.extend 1).toConfig := fun _ hb ↦ SupportField.toConfig_extend_restrict_of_mem U hb
  refine
    { eq := fun b ↦ ?_
      plaq_le := fun x μ ν hμν hp ↦ ?_
      box := fun B hB hs hX ↦ ((h.box B hB hs fun z hz ↦ hY (hX z hz)).congr_of_subset
        hU.symm hX)
      form_mem := fun b hb ↦ h.form_mem b (bondsIn_mono hY hb)
      form_le := fun b hb ↦ h.form_le b (bondsIn_mono hY hb)
      grad_le := fun x μ ν hp ↦ ?_
      plaq_pair_le := fun x μ ν hμν hp ↦ ?_ }
  · rw [PairOn.restrict_U, h.eq]
    simp only [SupportField.restrict, SupportField.extend_of_mem 1 U (bondsIn_mono hY b.2)]
  · rw [coe_plaqDev, plaq_congr_of_bondsIn hU hp]
    exact h.plaq_le x μ ν hμν (hp.trans hY)
  · obtain ⟨hx, hxμ, -, -⟩ := plaqCorners_subset_iff.1 hp
    rw [Dfw_congr _ hU _ _ hx hxμ]
    exact h.grad_le x μ ν (hp.trans hY)
  · rw [plaq_congr_of_bondsIn (PairOn.toConfig_restrict hY q) hp]
    exact h.plaq_pair_le x μ ν hμν (hp.trans hY)

/-- **Restriction at the same scale** (Core, `lem:restriction` for `j' = j`): the restriction to
`Y ⊆ X` of a representative is a representative on `Y`, with the restricted real part, the same
form `A'`, and the same constants (`IsPairSpaceConfigRep.restrict`); the interior bonds of `Y` are
interior bonds of `X`, and the size of the second entry reads the real part on the bonds of `Y`
only. -/
theorem IsPairSpaceRep.restrict (h : IsPairSpaceRep C G βd Br j α₀ α₁ γ₀ q U A') (hY : Y ⊆ X)
    (hj : j ≤ C.k) :
    IsPairSpaceRep C G βd Br j α₀ α₁ γ₀ (q.restrict hY) (SupportField.restrict Y (U.extend 1))
      A' where
  toIsPairSpaceConfigRep := h.toIsPairSpaceConfigRep.restrict hY
  J_mem _ := h.J_mem _
  size := (h.size.restrict hY).congr
    (fun _ hb ↦ (SupportField.toConfig_extend_restrict_of_mem U hb).symm) hj

variable [NeZero N] {P : PairSpaceParams N C G} in
/-- **The restriction of a pair of the space lies in the space on a smaller set** (Core,
`lem:restriction` for `j' = j`, with the same constants): the conditions (i)–(iii) restrict
(`IsPairSpaceRep.restrict`), and the condition (iv) passes to the subsets and reads the real part
and the configuration on the bonds of `Y` only (`CorePairSetting.Derived.anti_congr`). -/
theorem PairOn.restrict_mem_pairSpace (hq : q ∈ pairSpace P j X α₀ α₁ γ₀) (hY : Y ⊆ X)
    (hj : j ≤ C.k) : q.restrict hY ∈ pairSpace P j Y α₀ α₁ γ₀ :=
  let ⟨U, A', hq, hD⟩ := hq
  ⟨_, A', hq.restrict hY hj, hD.anti_congr hY
    (fun _ hb ↦ (SupportField.toConfig_extend_restrict_of_mem U hb).symm)
    (PairOn.toConfig_restrict hY q).symm⟩

/-- The trivial pair with the real part `1` and `A' = 0` satisfies the conditions on the
configuration for nonnegative constants. -/
theorem isPairSpaceConfigRep_trivial (hBr : 0 ≤ Br) (h₀ : 0 ≤ α₀) (h₁ : 0 ≤ α₁) :
    IsPairSpaceConfigRep C G Br j α₀ α₁ (PairOn.trivial : PairOn N X) 1 0 := by
  have hc := SupportField.toConfig_extend_one_one (G := G) (D := X)
  have hp : ∀ p : Site C.size × Fin 4 × Fin 4,
      hs (((plaq (1 : Config N C.size) p.2.1 p.2.2 p.1 : GLN) : Mat) - 1) = 0 := fun _ ↦ by
    simp [hs, hs2, ntr]
  have hr : 0 ≤ α₀ * (C.spacing 0 / C.spacing j) ^ 2 := mul_nonneg h₀ (sq_nonneg _)
  refine
    { eq := fun b ↦ ?_
      plaq_le := fun x μ ν _ _ ↦ ?_
      box := fun B _ _ _ ↦ ?_
      form_mem := fun _ _ ↦ GaugeGroup.lie_subset_lieC G.zero_mem_lie
      form_le := fun _ _ ↦ by simpa using h₁
      grad_le := fun x μ ν _ ↦ by simpa [Dfw, Ad] using h₁
      plaq_pair_le := fun x μ ν _ _ ↦ by rw [PairOn.toConfig_trivial, hp (x, μ, ν)]; exact hr }
  · ext1
    simp
  · rw [coe_plaqDev, hc, hp (x, μ, ν)]
    exact hr
  · rw [hc]
    exact HasGaugeOn.one (mul_nonneg (boxFactor_nonneg C B j hBr) h₀)

/-- The trivial pair with the real part `1` and `A' = 0` satisfies (i)–(iii) for nonnegative
constants. -/
theorem isPairSpaceRep_trivial (hBr : 0 ≤ Br) (h₀ : 0 ≤ α₀) (h₁ : 0 ≤ α₁) (hγ : 0 ≤ γ₀) :
    IsPairSpaceRep C G βd Br j α₀ α₁ γ₀ (PairOn.trivial : PairOn N X) 1 0 where
  toIsPairSpaceConfigRep := isPairSpaceConfigRep_trivial hBr h₀ h₁
  J_mem _ := GaugeGroup.lie_subset_lieC G.zero_mem_lie
  size := HasDivergenceSize.of_norm_le hγ fun _ _ ↦ ⟨GaugeGroup.lie_subset_lieC G.zero_mem_lie,
    by simpa using hγ⟩

/-- The form `0` is the form of a representative with the real part `1` for nonnegative
constants (`isPairSpaceConfigRep_trivial`). -/
theorem zero_mem_repForms (hBr : 0 ≤ Br) (h₀ : 0 ≤ α₀) (h₁ : 0 ≤ α₁) :
    (0 : Form1 N C.size) ∈ repForms C G Br j α₀ α₁ (1 : SupportField G X) :=
  ⟨_, isPairSpaceConfigRep_trivial hBr h₀ h₁⟩

variable [NeZero N] {P : PairSpaceParams N C G} in
/-- A pair of the space `𝔘^c_j(X; α₀, α₁, γ₀)` has a real part whose forms of the representatives
(`repForms`) are not empty. -/
theorem exists_repForms_nonempty_of_mem_pairSpace {q : PairOn N X}
    (hq : q ∈ pairSpace P j X α₀ α₁ γ₀) :
    ∃ U : SupportField G X, (repForms C G P.Br j α₀ α₁ U).Nonempty :=
  let ⟨U, A', h, _⟩ := hq
  ⟨U, A', h.mem_repForms⟩

variable [NeZero N] {P : PairSpaceParams N C G} in
/-- **The trivial pair lies in the space** `𝔘^c_j(X; α₀, α₁, γ₀)` for nonnegative constants
(Core, `def:other-terms`(i): the domains of the `𝐑`-terms contain the trivial pair).  The
condition (iv) is `CorePairSetting.derived_one` (`lem:critical-membership` at the critical
configuration `1`), from `CoreLean.RetainedSmallField.derivedCharts_one` and
`CoreLean.RetainedSmallField.derivedBounds_one`. -/
theorem PairOn.trivial_mem_pairSpace (h₀ : 0 ≤ α₀) (h₁ : 0 ≤ α₁) (hγ : 0 ≤ γ₀) :
    (PairOn.trivial : PairOn N X) ∈ pairSpace P j X α₀ α₁ γ₀ :=
  ⟨1, 0, isPairSpaceRep_trivial P.Br_nonneg h₀ h₁ hγ, by
    rw [SupportField.toConfig_extend_one_one, PairOn.toConfig_trivial]
    exact P.setting.derived_one j X h₀⟩

end PairSpaceAPI

end WilsonLoop

end CoreLean
