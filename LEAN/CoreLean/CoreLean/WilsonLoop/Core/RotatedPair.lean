module

public import CoreLean.WilsonLoop.Core.BaseCurrent
public import CoreLean.WilsonLoop.Core.BoundaryGeometry
public import CoreLean.WilsonLoop.Core.ConstructionPairField
public import CoreLean.WilsonLoop.Core.PointGauge
public import CoreLean.WilsonLoop.Core.RotationTwist
public import CoreLean.WilsonLoop.Core.TwistMembership

/-!
# The transform of a pair by a rotation at the anchors

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) `prop:lumped-rotations`(ii): let `P` be a pair of
`𝔈_n(Y; θρ)` of one of the kinds (i)–(iv), `𝒜` a set of points of `T^{(n)}`, and `g` a function on
`𝒜` with values in `G^c` and `‖g^{±1} - 1‖ ≤ ν ≤ θ^a_n = c_a ρ_{2,n}`.  If the quantities of (E1),
(E3) and (E4) of `P` near the sets `S_y`, `y ∈ 𝒜`, are at most `θ - ϖ` times the radii, with
`ϖ = 2C_tw C_int ν / ρ_{1,n}`, then the transform `P^w` by `w = e^{iλ_σ}` (`Scales.rotationTwist`),
which equals `g⁻¹` on `𝒜`, is a twisted pair of `𝔈_n(Y; θρ)` over `P`.

## Main definitions

* `Scales.nearPoints S m Y 𝒜`: the sites of `Y` within `a_m` of the sets `S_y`, `y ∈ 𝒜`.
* `EvaluationRadii.rotationMargin R n ν`: the number `ϖ`.
* `IsRotationSetting`: the hypotheses of `prop:lumped-rotations`(ii) on the pair and the rotation.

## Main statements

* `HasLayerGauges.exists_isRotationSetting`: the gauges of (i) at the anchors of a region `X`, from
  the condition (E2) of the gauge field (`CubeSystem.exists_gauges_relicAnchors`), for all the pairs
  with this gauge field; `IsLayerPairRep.exists_isRotationSetting`: for one pair.
* `IsRotationSetting.isLayerPairRep`: the explicit conditions of `P^w` with the radii `θρ`.
* `IsRotationSetting.isConstructionPair` and `IsRotationSetting.gauge_mem_scaledConstructionPairs`
  give the twisted formation over `P` and membership of `P^w` in `𝔈_n(Y; θρ)`.
* `IsRotationSetting.gauge_mem_scaledConstructionPairs_of_isValidForFactorField`: the same for the
  radii of `lem:factor-field`(ii), where no field of the move of `P^w` has to be given.
* `IsRotationSetting.isReal_gauge`: `P^w` is real if `P` is real and `g` has its values in `G`.

The real point of `P^w` is that of `P` (`IsRotationSetting.hasRealPoint`,
`Core/ConstructionRealPoint.lean`), and along a family the pairs `P^w` form a family
(`prop:lumped-rotations`(iv), first clause; `IsConstructionFamily.rotate`,
`Core/RotatedFamilies.lean`).  The clauses on the term `𝖥_X`, its domain in (ii), its values in
(iii) and its behaviour along the families in (iv), are outside these modules.

## Implementation notes

* The gauges `v` of the sets `S_y` are data, since the pairs `P^w` along a family of pairs are
  formed with the same gauges (`prop:lumped-rotations`(iv)).
* The witnesses of `mem_scaledConstructionPairs` fix the gauge field and the field of the move
  of the parent. Its base current satisfies (E4) by `lem:base-current`(ii). The variants
  ending in `_of_baseCurrent` take (E4) directly.
* `ν` is at most a number of `GaugeGroup.IsExponentRadius`, which depends on `G`, so that the
  exponents of `g` lie in `𝔤^c`.
* The set `𝒜` is any set of points of `T^{(n)}`; the Core's is `CubeSystem.relicAnchors`.

## References

* Core `prop:lumped-rotations`, `lem:membership-twist`, `lem:twist-interpolation`,
  `def:evaluation-pairs`, `lem:base-current`.
-/

@[expose] public section

open Finset Complex

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticePaths

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The sites of `Y` within the distance `a_m` of the sets `S_y`**, `y ∈ 𝒜` (Core
`prop:lumped-rotations`). -/
def Scales.nearPoints (S : Scales) (m : ℕ) (Y 𝒜 : Finset (Site S.size)) : Finset (Site S.size) :=
  Y.filter fun x ↦ ∃ y ∈ 𝒜, ∃ z ∈ pointBall (S.L ^ m) y, dinf x z ≤ S.L ^ m

/-- **The number `ϖ = 2 C_tw C_int ν / ρ_{1,n}`** by which the conditions of a pair have to be
stronger near the anchors (Core `prop:lumped-rotations`), with `C_tw = 2¹⁴` and `C_int = 2⁷`. -/
def EvaluationRadii.rotationMargin (R : EvaluationRadii) (n : ℕ) (ν : ℝ) : ℝ :=
  2 * 2 ^ 14 * 2 ^ 7 * ν / R.ρ₁ n

variable {C : CubeSystem} {G : GaugeGroup N}

/-- **The gauges at the anchors of a region** (Core, the proof of `prop:lumped-rotations`(i)): if
the sites within `11 M a_n` of `X` lie in `Y ∩ Ω_n`, the condition (E2) for the scale `n` on `Y`
with `10 M B_r r_n ≤ 1` gives on each set `S_y`, `y` an anchor of `X`, a gauge as in
`lem:twist-interpolation`. -/
theorem CubeSystem.exists_gauges_relicAnchors {Br : ℝ} {Ω : ℕ → Finset (Site C.size)} {n : ℕ}
    {X Y : Finset (Site C.size)} {r : ℕ → ℝ} {V : Config N C.size}
    (h : HasLayerGauges C G Br Ω n Y r V) (hr : 10 * C.M * Br * r n ≤ 1)
    (hX : ∀ x ∈ X, ∀ z, dinf z x ≤ 11 * C.M * C.L ^ n → z ∈ Y ∩ Ω n) :
    ∃ v : Site C.size → Site C.size → G.carrier, ∀ y ∈ C.relicAnchors (n, X),
      IsSmallGaugeOn G (C.spacing 0) V (pointBall (C.L ^ n) y) (C.spacing n) 1 (v y) := by
  have key (y) (hy : y ∈ C.relicAnchors (n, X)) : ∃ v : Site C.size → G.carrier,
      IsSmallGaugeOn G (C.spacing 0) V (pointBall (C.L ^ n) y) (C.spacing n) 1 v := by
    simp only [relicAnchors] at hy
    split_ifs at hy with hn
    · obtain ⟨-, x, hx, hyx⟩ := (mem_filter.1 hy).2
      refine h.exists_isSmallGaugeOn_pointBall hn hr fun z hz ↦ hX x hx z ?_
      have h1 := dinf_triangle z y x
      have h2 : C.L ^ n ≤ C.M * C.L ^ n :=
        Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ C.L_pos)
      calc _ ≤ 10 * C.M * C.L ^ n + C.M * C.L ^ n := by omega
        _ = 11 * C.M * C.L ^ n := by ring
    · simp at hy
  choose! v hv using key
  exact ⟨v, hv⟩

/-- The anchors of a region of the scale `n` are points of `T^{(n)}`. -/
theorem CubeSystem.mem_range_of_mem_relicAnchors {n : ℕ} (hn : n ≤ C.k) {X : Finset (Site C.size)}
    {y : Site C.size} (hy : y ∈ C.relicAnchors (n, X)) : y ∈ Set.range (C.cells n hn).centre := by
  rw [relicAnchors, dite_eq_left hn] at hy
  exact (mem_filter.1 hy).2.1

/-- The sites near the sets `S_y` of the anchors `y` of `X` are within `11 M a_n` of `X`. -/
theorem CubeSystem.exists_dinf_le_of_mem_nearPoints {n : ℕ} (hn : n ≤ C.k)
    {X Y : Finset (Site C.size)} {x : Site C.size}
    (hx : x ∈ C.nearPoints n Y (C.relicAnchors (n, X))) :
    ∃ x' ∈ X, dinf x x' ≤ 11 * C.M * C.L ^ n := by
  obtain ⟨-, y, hy, z, hz, hxz⟩ := mem_filter.1 hx
  rw [relicAnchors, dite_eq_left hn] at hy
  obtain ⟨-, x', hx', hyx⟩ := (mem_filter.1 hy).2
  refine ⟨x', hx', ?_⟩
  have h0 : dinf y x' ≤ C.L ^ n := hyx
  have h1 := dinf_triangle x z x'
  have h2 := dinf_triangle z y x'
  have h3 := mem_pointBall.1 hz
  have h4 : C.L ^ n ≤ C.M * C.L ^ n := Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ C.L_pos)
  calc _ ≤ 11 * (C.M * C.L ^ n) := by omega
    _ = 11 * C.M * C.L ^ n := by ring

variable [NeZero N]

/-- **The hypotheses of `prop:lumped-rotations`(ii)** on a pair `q = (𝐔, 𝐉)` on the bonds of `Y`
with the gauge field `U`, the form `A'` and the forms `F`, and on a rotation `g` at the points `𝒜`
with the number `ν`, for the gauges `v` of the sets `S_y`. -/
structure IsRotationSetting (P : PairSpaceParams N C G) (R : EvaluationRadii)
    (Ω : ℕ → Finset (Site C.size)) (n : ℕ) (hn : n ≤ C.k) {Y : Finset (Site C.size)}
    (q : PairOn N Y) (U : SupportField G Y) (A' : Form1 N C.size) (F : SecondEntryForms N C.size)
    (𝒜 : Finset (Site C.size)) (v : Site C.size → Site C.size → G.carrier)
    (g : Site C.size → GLN) (r ν : ℝ) : Prop where
  /-- The explicit conditions of the pair with the radii `θρ`. -/
  rep : IsLayerPairRep C G P.βd P.Br Ω n (R.scaledBounds P.β n) q U A' F
  /-- The conditions (E1), (E3), (E4) near the sets `S_y`, with the factor `θ - ϖ`. -/
  room : HasLayerBoundsOn C P.βd (C.nearPoints n Y 𝒜) n
    (R.scaledBy P.β n (R.θ - R.rotationMargin n ν)) q U A' F
  /-- The domains of the label decrease. -/
  antitone : Antitone Ω
  /-- `Y` lies in the domain `Ω_0`. -/
  subset : Y ⊆ Ω 0
  /-- The points `𝒜` belong to `T^{(n)}`. -/
  mem_range : ∀ y ∈ 𝒜, y ∈ Set.range (C.cells n hn).centre
  /-- The sites near the sets `S_y` lie in the layer `n`. -/
  near_subset : C.nearPoints n Y 𝒜 ⊆ Ω n
  /-- The gauges of the sets `S_y`. -/
  gauge : ∀ y ∈ 𝒜, IsSmallGaugeOn G (C.spacing 0) (U.extend 1).toConfig (pointBall (C.L ^ n) y)
    (C.spacing n) 1 (v y)
  /-- `g` has its values in `G^c`. -/
  mem_complexified : ∀ y ∈ 𝒜, g y ∈ G.complexified ⊔ G.carrier
  /-- `‖g(y)^{±1} - 1‖ ≤ ν`. -/
  bound : ∀ y ∈ 𝒜, AnchorBound (g y) ν
  /-- `r` is a radius of the exponents. -/
  isExponentRadius : G.IsExponentRadius r
  /-- `0 ≤ ν`. -/
  nonneg : 0 ≤ ν
  /-- `ν ≤ r`. -/
  le_radius : ν ≤ r
  /-- `ν ≤ θ^a_n = c_a ρ_{2,n}`. -/
  le_anchor : ν ≤ C.anchorConst * R.ρ₂ n

/-- **The gauges at the anchors of a region serve all the pairs with one gauge field**: if `U`
satisfies (E2) for the radii `θρ`, `10 M B_r ρ_{0,n} ≤ 1`, and the sites within `11 M a_n` of the
region `X` lie in `Y ∩ Ω_n`, there are gauges `v` of the sets `S_y` with which every pair with the
gauge field `U` and the explicit conditions of the radii `θρ`, and every rotation `g` within the
bounds of `prop:lumped-rotations`, satisfy its hypotheses.  Along a family of pairs the gauge field
is fixed, and with it `v` (Core, the proof of `prop:lumped-rotations`(iv)). -/
theorem HasLayerGauges.exists_isRotationSetting {P : PairSpaceParams N C G} {R : EvaluationRadii}
    {Ω : ℕ → Finset (Site C.size)} {n : ℕ} (hn : n ≤ C.k) {X Y : Finset (Site C.size)}
    {U : SupportField G Y}
    (h : HasLayerGauges C G P.Br Ω n Y (R.scaledBounds P.β n).box (U.extend 1).toConfig)
    (hΩ : Antitone Ω) (hY : Y ⊆ Ω 0) (hρ₀ : 10 * C.M * P.Br * R.ρ₀ n ≤ 1)
    (hX : ∀ x ∈ X, ∀ z, dinf z x ≤ 11 * C.M * C.L ^ n → z ∈ Y ∩ Ω n) :
    ∃ v : Site C.size → Site C.size → G.carrier, ∀ (q : PairOn N Y) (A' : Form1 N C.size)
      (F : SecondEntryForms N C.size) (g : Site C.size → GLN) (r ν : ℝ),
      IsLayerPairRep C G P.βd P.Br Ω n (R.scaledBounds P.β n) q U A' F →
      HasLayerBoundsOn C P.βd (C.nearPoints n Y (C.relicAnchors (n, X))) n
        (R.scaledBy P.β n (R.θ - R.rotationMargin n ν)) q U A' F →
      (∀ y ∈ C.relicAnchors (n, X), g y ∈ G.complexified ⊔ G.carrier) →
      (∀ y ∈ C.relicAnchors (n, X), AnchorBound (g y) ν) → G.IsExponentRadius r → 0 ≤ ν → ν ≤ r →
      ν ≤ C.anchorConst * R.ρ₂ n →
      IsRotationSetting P R Ω n hn q U A' F (C.relicAnchors (n, X)) v g r ν := by
  obtain ⟨v, hv⟩ := CubeSystem.exists_gauges_relicAnchors h (X := X) (by
    have h1 : 0 ≤ 10 * C.M * P.Br * R.ρ₀ n :=
      mul_nonneg (mul_nonneg (by positivity) P.Br_nonneg) (R.ρ₀_pos n).le
    calc 10 * C.M * P.Br * (R.θ * R.ρ₀ n) = R.θ * (10 * C.M * P.Br * R.ρ₀ n) := by ring
      _ ≤ 1 := (mul_le_of_le_one_left h1 R.θ_lt_one.le).trans hρ₀) hX
  exact ⟨v, fun q A' F g r ν hq hroom hg hgν hr h0 hνr hν ↦
    { rep := hq
      room := hroom
      antitone := hΩ
      subset := hY
      mem_range := fun y hy ↦ CubeSystem.mem_range_of_mem_relicAnchors hn hy
      near_subset := fun x hx ↦
        have ⟨x', hx', hd⟩ := CubeSystem.exists_dinf_le_of_mem_nearPoints hn hx
        (mem_inter.1 (hX x' hx' x hd)).2
      gauge := hv
      mem_complexified := hg
      bound := hgν
      isExponentRadius := hr
      nonneg := h0
      le_radius := hνr
      le_anchor := hν }⟩

/-- **The `0`-form `λ_σ` of `prop:lumped-rotations`(i) is defined at the anchors of a region `X`**:
for a pair with the explicit conditions of the radii `θρ`, `10 M B_r ρ_{0,n} ≤ 1`, and a region `X`
such that the sites within `11 M a_n` of `X` lie in `Y ∩ Ω_n`, there are gauges `v` of the sets
`S_y` with which every rotation `g` within the bounds of the proposition satisfies its
hypotheses. -/
theorem IsLayerPairRep.exists_isRotationSetting {P : PairSpaceParams N C G} {R : EvaluationRadii}
    {Ω : ℕ → Finset (Site C.size)} {n : ℕ} (hn : n ≤ C.k) {X Y : Finset (Site C.size)}
    {q : PairOn N Y} {U : SupportField G Y} {A' : Form1 N C.size} {F : SecondEntryForms N C.size}
    (h : IsLayerPairRep C G P.βd P.Br Ω n (R.scaledBounds P.β n) q U A' F) (hΩ : Antitone Ω)
    (hY : Y ⊆ Ω 0) (hρ₀ : 10 * C.M * P.Br * R.ρ₀ n ≤ 1)
    (hX : ∀ x ∈ X, ∀ z, dinf z x ≤ 11 * C.M * C.L ^ n → z ∈ Y ∩ Ω n) :
    ∃ v : Site C.size → Site C.size → G.carrier, ∀ (g : Site C.size → GLN) (r ν : ℝ),
      HasLayerBoundsOn C P.βd (C.nearPoints n Y (C.relicAnchors (n, X))) n
        (R.scaledBy P.β n (R.θ - R.rotationMargin n ν)) q U A' F →
      (∀ y ∈ C.relicAnchors (n, X), g y ∈ G.complexified ⊔ G.carrier) →
      (∀ y ∈ C.relicAnchors (n, X), AnchorBound (g y) ν) → G.IsExponentRadius r → 0 ≤ ν → ν ≤ r →
      ν ≤ C.anchorConst * R.ρ₂ n →
      IsRotationSetting P R Ω n hn q U A' F (C.relicAnchors (n, X)) v g r ν :=
  let ⟨v, hv⟩ := h.toHasLayerGauges.exists_isRotationSetting hn hΩ hY hρ₀ hX
  ⟨v, fun g r ν ↦ hv q A' F g r ν h⟩

namespace IsRotationSetting

variable {P : PairSpaceParams N C G} {R : EvaluationRadii} {Ω : ℕ → Finset (Site C.size)} {n : ℕ}
  {hn : n ≤ C.k} {Y : Finset (Site C.size)} {q : PairOn N Y} {U : SupportField G Y}
  {A' : Form1 N C.size} {F : SecondEntryForms N C.size} {𝒜 : Finset (Site C.size)}
  {v : Site C.size → Site C.size → G.carrier} {g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {r ν : ℝ}

omit [NeZero N] in
private theorem isGField (U : SupportField G Y) : LatticeKappa.IsGField G (U.extend 1).toConfig :=
  fun κ y ↦ (U.extend 1 κ y).2

/-- `2²² ν ≤ ρ_{2,n}`: the number `c_a` of the anchors is `(L² C_tw C_int)⁻¹`. -/
theorem mul_le_ρ₂ (h : IsRotationSetting P R Ω n hn q U A' F 𝒜 v g r ν) :
    2 ^ 22 * ν ≤ R.ρ₂ n := by
  have hL : (3 : ℝ) ≤ C.L := by exact_mod_cast C.three_le_L
  have h1 : (2 : ℝ) ^ 22 * C.anchorConst ≤ 1 := by
    rw [CubeSystem.anchorConst, ← div_eq_mul_inv, div_le_one (by positivity)]
    nlinarith
  calc 2 ^ 22 * ν ≤ 2 ^ 22 * (C.anchorConst * R.ρ₂ n) := by gcongr; exact h.le_anchor
    _ = 2 ^ 22 * C.anchorConst * R.ρ₂ n := by ring
    _ ≤ R.ρ₂ n := mul_le_of_le_one_left (R.ρ₂_pos n).le h1

/-- `λ_σ` has its values in `𝔤^c`. -/
theorem rotationTwist_mem_lieC (h : IsRotationSetting P R Ω n hn q U A' F 𝒜 v g r ν)
    (hL : 7 ≤ C.L ^ n) (x : Site C.size) : C.rotationTwist n 𝒜 v g x ∈ G.lieC :=
  Scales.rotationTwist_mem_lieC hn hL h.mem_range h.isExponentRadius h.le_radius h.bound
    h.mem_complexified x

omit [NeZero N] in
/-- `λ_σ` vanishes within `a_n` of a site of `Y` which is not near the sets `S_y`. -/
theorem rotationTwist_eq_zero_of_notMem {x x' : Site C.size} (hx : x ∈ Y)
    (hx' : x ∉ C.nearPoints n Y 𝒜) (hd : d1 x x' ≤ C.L ^ n) :
    C.rotationTwist n 𝒜 v g x' = 0 :=
  Scales.rotationTwist_eq_zero fun y hy hz ↦ hx' <| mem_filter.2
    ⟨hx, y, hy, x', hz, (dinf_le_d1 x x').trans hd⟩

/-- **`eq:twist-size` for `λ_σ` near the sets `S_y`**, with `μ_n = 2⁸ν`, and the other hypotheses of
`lem:membership-twist` there. -/
theorem isTwistableOn_near (h : IsRotationSetting P R Ω n hn q U A' F 𝒜 v g r ν)
    (hL : 7 ≤ C.L ^ n) (hρ₁ : R.ρ₁ n ≤ 1 / 64) (hρ₂ : R.ρ₂ n ≤ 1) :
    IsTwistableOn C P.βd (C.nearPoints n Y 𝒜) n
      (R.scaledBy P.β n (R.θ - R.rotationMargin n ν)) (2 ^ 8 * ν) q U A' F
      (C.rotationTwist n 𝒜 v g) where
  bounds := h.room
  form_le := by
    have h1 : 0 ≤ R.rotationMargin n ν :=
      div_nonneg (mul_nonneg (by norm_num) h.nonneg) (R.ρ₁_pos n).le
    have h2 := R.ρ₁_pos n
    have h3 := R.θ_lt_one
    simp only [EvaluationRadii.scaledBy, LayerBounds.explicit_form, layerFactor_self, mul_one]
    nlinarith
  nonneg := mul_nonneg (by norm_num) h.nonneg
  le_one_div_128 := by linarith [h.mul_le_ρ₂]
  twistSize := .of_hasTwistBoundsOn <|
    ((Scales.hasTwistBoundsOn_rotationTwist hn hL h.mem_range (fun b _ ↦ isGField U b.1 b.2) h.gauge
      h.nonneg (h.le_radius.trans h.isExponentRadius.le_half) h.bound).mono subset_rfl
        (Set.subset_univ _)).mono_const (by linarith [h.nonneg]) le_rfl

/-- The hypotheses of `lem:membership-twist` at a site of `Y` which is not near the sets `S_y`,
where `λ_σ` vanishes, with the number `0`. -/
theorem isTwistableOn_far (h : IsRotationSetting P R Ω n hn q U A' F 𝒜 v g r ν)
    (hL : 7 ≤ C.L ^ n) (hρ₁ : ∀ i ≤ n, R.ρ₁ i ≤ 1 / 64) {i : ℕ} (hi : i ≤ n) {x : Site C.size}
    (hx : x ∈ layerOf Ω n Y i) (hx' : x ∉ C.nearPoints n Y 𝒜) :
    IsTwistableOn C P.βd {x} i (R.scaledBounds P.β n) 0 q U A' F (C.rotationTwist n 𝒜 v g) where
  bounds := (h.rep.hasLayerBoundsOn hi).mono_set (singleton_subset_iff.2 hx)
  form_le := (EvaluationRadii.scaledBy_leUpTo_ofRadii P.β_lt_one.le R.θ_pos.le R.θ_lt_one.le i
    hi).2.2.2.trans <| (mul_le_of_le_one_left (R.ρ₁_pos i).le
      (layerFactor_le_one P.β_pos.le n i)).trans (hρ₁ i hi)
  nonneg := le_rfl
  le_one_div_128 := by norm_num
  twistSize := .zero fun x' _ ⟨y, hy, hd⟩ ↦ by
    obtain rfl := mem_singleton.1 hy
    exact rotationTwist_eq_zero_of_notMem (layerOf_subset Ω n Y i hx) hx'
      (hd.trans (max_le (Nat.pow_le_pow_right C.L_pos hi) (by omega)))

/-- Each site of `Y` lies in a set on which the hypotheses of `lem:membership-twist` hold. -/
theorem exists_isTwistableOn (h : IsRotationSetting P R Ω n hn q U A' F 𝒜 v g r ν)
    (hL : 7 ≤ C.L ^ n) (hρ₁ : ∀ i ≤ n, R.ρ₁ i ≤ 1 / 64) (hρ₂ : R.ρ₂ n ≤ 1) {x : Site C.size}
    (hx : x ∈ Y) : ∃ i T b m, x ∈ T ∧
      IsTwistableOn C P.βd T i b m q U A' F (C.rotationTwist n 𝒜 v g) := by
  by_cases hx' : x ∈ C.nearPoints n Y 𝒜
  · exact ⟨_, _, _, _, hx', h.isTwistableOn_near hL (hρ₁ _ le_rfl) hρ₂⟩
  · obtain ⟨i, -, hi, hxi⟩ := exists_mem_layerOf n.zero_le hx (h.subset hx)
    exact ⟨_, _, _, _, mem_singleton_self x, h.isTwistableOn_far hL hρ₁ hi hxi hx'⟩

/-- With the factor `θ - ϖ` the bounds of the transform are those with the radii `θρ`. -/
theorem twist_scaledBy_leAt (hν : 0 ≤ ν) (hρ₁ : R.ρ₁ n ≤ 1 / 64) :
    ((R.scaledBy P.β n (R.θ - R.rotationMargin n ν)).twist fun _ ↦ 2 ^ 8 * ν).LeAt n
      (R.scaledBounds P.β n) := by
  have h1 := R.ρ₁_pos n
  have h0 := R.ρ₀_pos n
  have hm : 2 ^ 14 * (2 ^ 8 * ν) = R.rotationMargin n ν * R.ρ₁ n := by
    rw [EvaluationRadii.rotationMargin, div_mul_cancel₀ _ h1.ne']
    ring
  have hm₀ : 0 ≤ R.rotationMargin n ν := div_nonneg (by positivity) h1.le
  have key : (1 + 2 ^ 14 * (2 ^ 8 * ν)) * (R.θ - R.rotationMargin n ν) ≤ R.θ := by
    rw [hm]
    have h2 := R.θ_pos
    have h3 := R.θ_lt_one
    nlinarith [mul_nonneg hm₀ h1.le, mul_nonneg (mul_nonneg hm₀ h1.le) hm₀,
      mul_nonneg hm₀ (sub_nonneg.2 (hρ₁.trans (by norm_num : (1 : ℝ) / 64 ≤ 1))),
      mul_nonneg (mul_nonneg hm₀ h1.le) (sub_nonneg.2 h3.le)]
  have hCJ := zero_lt_one.trans_le R.one_le_CJ
  constructor <;> simp only [LayerBounds.twist, EvaluationRadii.scaledBounds,
    EvaluationRadii.scaledBy, LayerBounds.explicit_plaq, LayerBounds.explicit_size,
    LayerBounds.explicit_form, layerFactor_self, mul_one]
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right key h0.le
  · rw [← mul_div_assoc, ← mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right key h0.le) hCJ.le
  · rw [hm]
    linarith

/-- **The explicit conditions of `P^w` with the radii `θρ`** (Core `prop:lumped-rotations`(ii)),
with the gauge field of `P`. -/
theorem isLayerPairRep (h : IsRotationSetting P R Ω n hn q U A' F 𝒜 v g r ν)
    (hL : 7 ≤ C.L ^ n) (hρ₁ : ∀ i ≤ n, R.ρ₁ i ≤ 1 / 64) (hρ₂ : R.ρ₂ n ≤ 1) :
    IsLayerPairRep C G P.βd P.Br Ω n (R.scaledBounds P.β n)
      (q.gauge fun x ↦ expU (I • C.rotationTwist n 𝒜 v g x)) U
      (movedForm (C.spacing 0)
        (twistField (C.spacing 0) q.toConfig (C.rotationTwist n 𝒜 v g)) A')
      (F.twist (C.spacing 0 : ℂ) (U.extend 1).toConfig
        fun x ↦ expU (I • C.rotationTwist n 𝒜 v g x)) := by
  refine h.rep.twist_of_forall_mem P.setting.hG hn P.βd_pos.le P.βd_lt_one.le h.subset
    (fun x _ ↦ h.rotationTwist_mem_lieC hL x) rfl fun i hi x hx ↦ ?_
  by_cases hx' : x ∈ C.nearPoints n Y 𝒜
  · obtain rfl : i = n := by
      by_contra hne
      have hlt := lt_of_le_of_ne hi hne
      rw [layerOf_of_lt Ω Y hlt] at hx
      exact (mem_sdiff.1 (mem_inter.1 hx).2).2 (h.antitone hlt (h.near_subset hx'))
    exact ⟨_, _, _, hx', filter_subset _ _, h.isTwistableOn_near hL (hρ₁ _ le_rfl) hρ₂,
      twist_scaledBy_leAt h.nonneg (hρ₁ _ le_rfl)⟩
  · refine ⟨_, _, _, mem_singleton_self x, singleton_subset_iff.2 (layerOf_subset Ω n Y i hx),
      h.isTwistableOn_far hL hρ₁ hi hx hx', ?_⟩
    constructor <;> simp [LayerBounds.twist]

/-- **`𝐔^w = e^{ia₀𝐀}𝐔`** on the bonds of `Y`, for a field `𝐀` with values in `𝔤^c` whose size at
the scale `n` is at most `C_tw μ_n = 2²²ν ≤ ρ_{2,n}` (Core `prop:lumped-rotations`(ii)). -/
theorem twistField_spec (h : IsRotationSetting P R Ω n hn q U A' F 𝒜 v g r ν)
    (hL : 7 ≤ C.L ^ n) (hρ₁ : ∀ i ≤ n, R.ρ₁ i ≤ 1 / 64) (hρ₂ : R.ρ₂ n ≤ 1) :
    (∀ b : bondsIn Y, (q.gauge fun x ↦ expU (I • C.rotationTwist n 𝒜 v g x)).U b =
        expU ((I * C.spacing 0) •
          twistField (C.spacing 0) q.toConfig (C.rotationTwist n 𝒜 v g) b.1.1 b.1.2) * q.U b) ∧
      (∀ b ∈ bondsIn Y,
        twistField (C.spacing 0) q.toConfig (C.rotationTwist n 𝒜 v g) b.1 b.2 ∈ G.lieC) ∧
      IsFieldOfSize C.toScales (U.extend 1).toConfig Y n (2 ^ 22 * ν)
        (twistField (C.spacing 0) q.toConfig (C.rotationTwist n 𝒜 v g)) := by
  have key {x : Site C.size} (hx : x ∈ Y) := h.exists_isTwistableOn hL hρ₁ hρ₂ hx
  refine ⟨fun b ↦ ?_, fun b hb ↦ ?_, isFieldOfSizeOn_self_iff.1 (.of_forall_mem fun x hx ↦ ?_)⟩
  · obtain ⟨_, _, _, _, hx, h'⟩ := key (mem_bondsIn.1 b.2).1
    exact h'.gauge_U h.rep.toConfig_eq b hx
  · obtain ⟨_, _, _, _, hx, h'⟩ := key (mem_bondsIn.1 hb).1
    exact h'.twistField_mem h.rep.toConfig_eq P.setting.hG h.rep.form_mem
      (fun x _ ↦ h.rotationTwist_mem_lieC hL x) hb hx
  · by_cases hx' : x ∈ C.nearPoints n Y 𝒜
    · exact ⟨_, hx', ((h.isTwistableOn_near hL (hρ₁ _ le_rfl) hρ₂).isFieldOfSizeOn
        h.rep.toConfig_eq).mono_const (le_of_eq (by ring))⟩
    · -- the field vanishes near a site at which `λ_σ` vanishes within `a_n`
      have h0 : 0 ≤ 2 ^ 22 * ν := mul_nonneg (by norm_num) h.nonneg
      have zero (x') (hd : d1 x x' ≤ C.L ^ n) : C.rotationTwist n 𝒜 v g x' = 0 :=
        rotationTwist_eq_zero_of_notMem hx hx' hd
      have hxx : d1 x x = 0 := by simp [Transports.d1_self]
      have h1 (μ : Fin 4) := WalkLocal.d1_add_unit_le x μ
      have h2 (μ ν : Fin 4) : d1 x (x + unit _ μ + unit _ ν) ≤ 2 :=
        (Transports.d1_triangle x (x + unit _ μ) _).trans (add_le_add (h1 μ)
          (WalkLocal.d1_add_unit_le _ _))
      refine ⟨{x}, mem_singleton_self x, fun ⟨μ, y⟩ _ hy ↦ ?_, fun y hy μ κ _ ↦ ?_⟩
      · obtain rfl := mem_singleton.1 hy
        rw [twistField_eq_zero (zero _ (by omega)) (zero _ ((h1 μ).trans (by omega))), norm_zero,
          mul_zero]
        exact h0
      · obtain rfl := mem_singleton.1 hy
        rw [Dfw, twistField_eq_zero (zero _ (by omega)) (zero _ ((h1 κ).trans (by omega))),
          twistField_eq_zero (zero _ ((h1 μ).trans (by omega)))
            (zero _ ((h2 μ κ).trans (by omega)))]
        simpa [Ad] using h0

/-- The fields `𝐀` and `𝔄` are small on the bonds of `Y` if `a₀‖𝔄‖ ≤ 1/32` there:
`a₀‖𝐀‖ + a₀‖𝔄‖ < 1/10`. -/
theorem norm_twistField_add_lt (h : IsRotationSetting P R Ω n hn q U A' F 𝒜 v g r ν)
    (hL : 7 ≤ C.L ^ n) (hρ₁ : ∀ i ≤ n, R.ρ₁ i ≤ 1 / 64) (hρ₂ : R.ρ₂ n ≤ 1) {𝔄 : Form1 N C.size}
    (h𝔄 : ∀ b ∈ bondsIn Y, C.spacing 0 * ‖𝔄 b.1 b.2‖ ≤ 1 / 32) (b : Fin 4 × Site C.size)
    (hb : b ∈ bondsIn Y) :
    C.spacing 0 * ‖twistField (C.spacing 0) q.toConfig (C.rotationTwist n 𝒜 v g) b.1 b.2‖ +
      C.spacing 0 * ‖𝔄 b.1 b.2‖ < 1 / 10 := by
  obtain ⟨_, _, _, _, hx, ht⟩ := h.exists_isTwistableOn hL hρ₁ hρ₂ (mem_bondsIn.1 hb).1
  linarith [ht.mul_norm_twistField_le h.rep.toConfig_eq hb hx, h𝔄 b hb]

/-- **The canonical field of the move of the rotated pair** (Core `def:evaluation-pairs`): if
`a₀‖𝔄‖ ≤ 1/32` on the bonds of `Y`, the logarithm of `e^{ia₀𝐀}e^{ia₀𝔄}` is a field of the move.
For a pair of the constructions the bound is `eq:factor-field`
(`IsConstructionPair.spacing_zero_mul_norm_moveField_le`), for the radii of
`lem:factor-field`(ii). -/
theorem isLogMoveField_movedFormOn (h : IsRotationSetting P R Ω n hn q U A' F 𝒜 v g r ν)
    (hL : 7 ≤ C.L ^ n) (hρ₁ : ∀ i ≤ n, R.ρ₁ i ≤ 1 / 64) (hρ₂ : R.ρ₂ n ≤ 1) {𝔄 : Form1 N C.size}
    (h𝔄 : ∀ b ∈ bondsIn Y, C.spacing 0 * ‖𝔄 b.1 b.2‖ ≤ 1 / 32) :
    IsLogMoveField (C.spacing 0) Y
      (twistField (C.spacing 0) q.toConfig (C.rotationTwist n 𝒜 v g)) 𝔄
      (movedFormOn (C.spacing 0) Y
        (twistField (C.spacing 0) q.toConfig (C.rotationTwist n 𝒜 v g)) 𝔄) :=
  WilsonLoop.isLogMoveField_movedFormOn (C.spacing_pos 0) fun b hb ↦
    (h.norm_twistField_add_lt hL hρ₁ hρ₂ h𝔄 b hb).trans (by linarith [Real.log_two_gt_d9])

/-- **`P^w` is a twisted pair of `𝔈_n(Y; θρ)` over `P`** (Core `prop:lumped-rotations`(ii)), with
the gauge field of `P`: `P` is a pair of the constructions of a kind other than (v), the current of
its base satisfies (E4) with the radii `θρ`, `λ_σ` is an admitted twist, and `𝔄'` is the field of
the move, the logarithm of `e^{ia₀𝐀}e^{ia₀𝔄}` on the bonds of `Y`
(`IsRotationSetting.isLogMoveField_movedFormOn` for a small `𝔄`).
Membership in the domain of `𝖥_X` is not stated here. -/
theorem isConstructionPair_of_baseCurrent
    (h : IsRotationSetting P R Ω n hn q U A' F 𝒜 v g r ν)
    (hL : 7 ≤ C.L ^ n) (hρ₁ : ∀ i ≤ n, R.ρ₁ i ≤ 1 / 64) (hρ₂ : R.ρ₂ n ≤ 1)
    {D : ℕ → Set (Finset (Site C.size))} {𝓚 : ConstructionClasses C G} {o : ℕ∞}
    {κ : ConstructionKind} {𝔄 𝔄' : Form1 N C.size}
    (hP : IsConstructionPair P D R 𝓚 o κ Ω n Y q U 𝔄) (hκ : κ ≠ .twisted)
    (hb : HasBaseCurrentConditions P Ω (R.scaledBounds P.β n) n q U 𝔄)
    (h𝓚 : C.rotationTwist n 𝒜 v g ∈ 𝓚.twist n Y U)
    (h𝔄 : IsLogMoveField (C.spacing 0) Y
      (twistField (C.spacing 0) q.toConfig (C.rotationTwist n 𝒜 v g)) 𝔄 𝔄') :
    IsConstructionPair P D R 𝓚 o .twisted Ω n Y
        (q.gauge fun x ↦ expU (I • C.rotationTwist n 𝒜 v g x)) U 𝔄' ∧
      HasScaledConditions P Ω R .twisted n
        (q.gauge fun x ↦ expU (I • C.rotationTwist n 𝒜 v g x)) U 𝔄' := by
  obtain ⟨hU, hA, hs⟩ := h.twistField_spec hL hρ₁ hρ₂
  have hrep := h.isLayerPairRep hL hρ₁ hρ₂
  have hb' := hb.of_isMoveFieldProduct hU h𝔄.product
  have hle := EvaluationRadii.scaledBounds_leUpTo_plusBounds (R := R) (j := n) P.β_pos.le
    P.β_lt_one.le
  have e : SupportField.restrict Y (U.extend 1) = U := SupportField.restrict_extend 1 U
  refine ⟨?_, ⟨_, _, hrep⟩, fun _ ↦ hb'⟩
  have := IsConstructionPair.step (X := Y) (j := n) (𝔄 := 𝔄') (Ω := Ω)
    (twistField (C.spacing 0) q.toConfig (C.rotationTwist n 𝒜 v g)) (C.rotationTwist n 𝒜 v g) hP
    Subset.rfl (.twisted hκ (e.symm ▸ h𝓚) hU hA (e.symm ▸ hs.mono_const h.mul_le_ρ₂))
    { le := le_rfl
      label := fun _ _ ↦ Subset.rfl
      dom := hP.mem_domains
      explicit := e.symm ▸ ⟨_, _, hrep.mono P.Br_nonneg hle⟩
      field := h𝔄
      base := fun _ ↦ e.symm ▸ hb'.mono hle }
  rwa [e] at this

/-- **`P^w` belongs to `𝔈_n(Y; θρ)`** given (E4) for the current of the base of `P` (Core
`prop:lumped-rotations`(ii)). Membership in the domain of `𝖥_X` is not stated here. -/
theorem gauge_mem_scaledConstructionPairs_of_baseCurrent
    (h : IsRotationSetting P R Ω n hn q U A' F 𝒜 v g r ν)
    (hL : 7 ≤ C.L ^ n) (hρ₁ : ∀ i ≤ n, R.ρ₁ i ≤ 1 / 64) (hρ₂ : R.ρ₂ n ≤ 1)
    {D : ℕ → Set (Finset (Site C.size))} {𝓚 : ConstructionClasses C G} {o : ℕ∞}
    {κ : ConstructionKind} {𝔄 𝔄' : Form1 N C.size}
    (hP : IsConstructionPair P D R 𝓚 o κ Ω n Y q U 𝔄) (hκ : κ ≠ .twisted)
    (hb : HasBaseCurrentConditions P Ω (R.scaledBounds P.β n) n q U 𝔄)
    (h𝓚 : C.rotationTwist n 𝒜 v g ∈ 𝓚.twist n Y U)
    (h𝔄 : IsLogMoveField (C.spacing 0) Y
      (twistField (C.spacing 0) q.toConfig (C.rotationTwist n 𝒜 v g)) 𝔄 𝔄') :
    q.gauge (fun x ↦ expU (I • C.rotationTwist n 𝒜 v g x)) ∈
      scaledConstructionPairs P D R 𝓚 Ω n Y :=
  ⟨o, _, U, 𝔄', h.isConstructionPair_of_baseCurrent hL hρ₁ hρ₂ hP hκ hb h𝓚 h𝔄⟩

section Scaled

variable {D : ℕ → Set (Finset (Site C.size))} {𝓚 : ConstructionClasses C G} {o : ℕ∞}
  {κ : ConstructionKind} {𝔄 𝔄' : Form1 N C.size}
  (h : IsRotationSetting P R Ω n hn q U A' F 𝒜 v g r ν)
  (hL : 7 ≤ C.L ^ n) (hρ₁ : ∀ i ≤ n, R.ρ₁ i ≤ 1 / 64) (hρ₂ : R.ρ₂ n ≤ 1)
  (hp : IsConstructionPair P D R 𝓚 o κ Ω n Y q U 𝔄) (hs : HasScaledConditions P Ω R κ n q U 𝔄)
  (hc : 𝓚.HasRootCurrents P) (hR : R.IsValidForBaseCurrent P.β C.L C.k)
  (hκ : κ ≠ .twisted) (h𝓚 : C.rotationTwist n 𝒜 v g ∈ 𝓚.twist n Y U)
  (h𝔄 : IsLogMoveField (C.spacing 0) Y
    (twistField (C.spacing 0) q.toConfig (C.rotationTwist n 𝒜 v g)) 𝔄 𝔄')

include h hL hρ₁ hρ₂ hp hs hc hR hκ h𝓚 h𝔄

/-- **The rotated formation in the small set** (Core `prop:lumped-rotations`(ii)).
The parent formation supplies the base current by `lem:base-current`(ii). Membership in the domain
of `𝖥_X` is not stated here. -/
theorem isConstructionPair :
    IsConstructionPair P D R 𝓚 o .twisted Ω n Y
        (q.gauge fun x ↦ expU (I • C.rotationTwist n 𝒜 v g x)) U 𝔄' ∧
      HasScaledConditions P Ω R .twisted n
        (q.gauge fun x ↦ expU (I • C.rotationTwist n 𝒜 v g x)) U 𝔄' :=
  h.isConstructionPair_of_baseCurrent hL hρ₁ hρ₂ hp hκ
    (hp.hasBaseCurrentConditions_scaled hs hc hR) h𝓚 h𝔄

/-- **The rotated pair belongs to the small set** (Core `prop:lumped-rotations`(ii)),
using `lem:base-current`(ii) on its parent. Membership in the domain of `𝖥_X` is not stated
here. -/
theorem gauge_mem_scaledConstructionPairs :
    q.gauge (fun x ↦ expU (I • C.rotationTwist n 𝒜 v g x)) ∈
      scaledConstructionPairs P D R 𝓚 Ω n Y :=
  ⟨o, .twisted, U, 𝔄', h.isConstructionPair hL hρ₁ hρ₂ hp hs hc hR hκ h𝓚 h𝔄⟩

end Scaled

/-- **The rotated pair belongs to the small set** (Core `prop:lumped-rotations`(ii)), with the
canonical field of the move: over a pair whose field of the move satisfies `a₀‖𝔄‖ ≤ 1/32` on the
bonds of `Y` (`isLogMoveField_movedFormOn`), no field of the move of the rotated pair has to be
given. -/
theorem gauge_mem_scaledConstructionPairs_of_norm_le
    (h : IsRotationSetting P R Ω n hn q U A' F 𝒜 v g r ν)
    (hL : 7 ≤ C.L ^ n) (hρ₁ : ∀ i ≤ n, R.ρ₁ i ≤ 1 / 64) (hρ₂ : R.ρ₂ n ≤ 1)
    {D : ℕ → Set (Finset (Site C.size))} {𝓚 : ConstructionClasses C G} {o : ℕ∞}
    {κ : ConstructionKind} {𝔄 : Form1 N C.size}
    (hp : IsConstructionPair P D R 𝓚 o κ Ω n Y q U 𝔄) (hs : HasScaledConditions P Ω R κ n q U 𝔄)
    (hc : 𝓚.HasRootCurrents P) (hR : R.IsValidForBaseCurrent P.β C.L C.k)
    (hκ : κ ≠ .twisted) (h𝓚 : C.rotationTwist n 𝒜 v g ∈ 𝓚.twist n Y U)
    (h𝔄 : ∀ b ∈ bondsIn Y, C.spacing 0 * ‖𝔄 b.1 b.2‖ ≤ 1 / 32) :
    q.gauge (fun x ↦ expU (I • C.rotationTwist n 𝒜 v g x)) ∈
      scaledConstructionPairs P D R 𝓚 Ω n Y :=
  h.gauge_mem_scaledConstructionPairs hL hρ₁ hρ₂ hp hs hc hR hκ h𝓚
    (h.isLogMoveField_movedFormOn hL hρ₁ hρ₂ h𝔄)

/-- The formation of the rotated pair at the logarithm of the product
(Core `prop:lumped-rotations`(ii), `lem:factor-field`(ii)). -/
theorem isConstructionPair_of_isValidForFactorField
    (h : IsRotationSetting P R Ω n hn q U A' F 𝒜 v g r ν)
    (hL : 7 ≤ C.L ^ n) (hρ₁ : ∀ i ≤ n, R.ρ₁ i ≤ 1 / 64)
    {D : ℕ → Set (Finset (Site C.size))} {𝓚 : ConstructionClasses C G} {o : ℕ∞}
    {κ : ConstructionKind} {𝔄 : Form1 N C.size}
    (hp : IsConstructionPair P D R 𝓚 o κ Ω n Y q U 𝔄) (hs : HasScaledConditions P Ω R κ n q U 𝔄)
    (hc : 𝓚.HasRootCurrents P) (hR : R.IsValidForBaseCurrent P.β C.L C.k) {β₀ c : ℝ}
    (hF : R.IsValidForFactorField β₀ c C.k) (hκ : κ ≠ .twisted)
    (h𝓚 : C.rotationTwist n 𝒜 v g ∈ 𝓚.twist n Y U) :
    IsConstructionPair P D R 𝓚 o .twisted Ω n Y
        (q.gauge fun x ↦ expU (I • C.rotationTwist n 𝒜 v g x)) U
        (movedFormOn (C.spacing 0) Y
          (twistField (C.spacing 0) q.toConfig (C.rotationTwist n 𝒜 v g)) 𝔄) ∧
      HasScaledConditions P Ω R .twisted n
        (q.gauge fun x ↦ expU (I • C.rotationTwist n 𝒜 v g x)) U
        (movedFormOn (C.spacing 0) Y
          (twistField (C.spacing 0) q.toConfig (C.rotationTwist n 𝒜 v g)) 𝔄) := by
  have hρ₂ := (hF.ρ₂_le hn).trans (by norm_num : (1 : ℝ) / 1024 ≤ 1)
  exact h.isConstructionPair hL hρ₁ hρ₂ hp hs hc hR hκ h𝓚
    (h.isLogMoveField_movedFormOn hL hρ₁ hρ₂ (hp.spacing_zero_mul_norm_moveField_le hF))

/-- **The rotated pair belongs to the small set** (Core `prop:lumped-rotations`(ii)), for radii
with the hypotheses of `lem:factor-field`(ii): the field of the move of the pair is small by
`eq:factor-field` (`IsConstructionPair.spacing_zero_mul_norm_moveField_le`), so that neither a bound
of it nor a field of the move of the rotated pair has to be given. -/
theorem gauge_mem_scaledConstructionPairs_of_isValidForFactorField
    (h : IsRotationSetting P R Ω n hn q U A' F 𝒜 v g r ν)
    (hL : 7 ≤ C.L ^ n) (hρ₁ : ∀ i ≤ n, R.ρ₁ i ≤ 1 / 64)
    {D : ℕ → Set (Finset (Site C.size))} {𝓚 : ConstructionClasses C G} {o : ℕ∞}
    {κ : ConstructionKind} {𝔄 : Form1 N C.size}
    (hp : IsConstructionPair P D R 𝓚 o κ Ω n Y q U 𝔄) (hs : HasScaledConditions P Ω R κ n q U 𝔄)
    (hc : 𝓚.HasRootCurrents P) (hR : R.IsValidForBaseCurrent P.β C.L C.k) {β₀ c : ℝ}
    (hF : R.IsValidForFactorField β₀ c C.k) (hκ : κ ≠ .twisted)
    (h𝓚 : C.rotationTwist n 𝒜 v g ∈ 𝓚.twist n Y U) :
    q.gauge (fun x ↦ expU (I • C.rotationTwist n 𝒜 v g x)) ∈
      scaledConstructionPairs P D R 𝓚 Ω n Y :=
  ⟨o, .twisted, U, _, h.isConstructionPair_of_isValidForFactorField hL hρ₁ hp hs hc hR hF hκ h𝓚⟩

/-- **`P^w` is real if `P` is real and `g` has its values in `G`** (Core
`prop:lumped-rotations`(ii)). -/
theorem isReal_gauge (h : IsRotationSetting P R Ω n hn q U A' F 𝒜 v g r ν) (hL : 7 ≤ C.L ^ n)
    (hq : q.IsReal G) (hg : ∀ y ∈ 𝒜, g y ∈ G.carrier) :
    (q.gauge fun x ↦ expU (I • C.rotationTwist n 𝒜 v g x)).IsReal G :=
  hq.gauge fun x ↦ Scales.expU_rotationTwist_mem hn hL h.mem_range h.isExponentRadius h.le_radius
    h.bound hg x

end IsRotationSetting

end CoreLean.WilsonLoop
