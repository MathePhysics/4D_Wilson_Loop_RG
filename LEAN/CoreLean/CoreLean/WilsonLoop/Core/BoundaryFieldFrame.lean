module

public import CoreLean.WilsonLoop.Core.BoundaryFieldFirst

/-!
# The fields of the chain in a frame near the boundary of their domains

The second and the third field of the chain are formed in a frame of their pair: the pair is the
transform by a transformation `k`, with `‖Ad_{k(x)}^{±1}‖ ≤ 16`, of a pair with the configuration
`e^{ia₀A'}U` near the boundary of the domain, over the gauge field `U` of a base (Core, "The
covariance" and "The bound" in the proofs of `lem:boundary-field-second` and
`lem:boundary-field-third`).  This file has the common part of the two lemmas, for any sequence with
a region of sources (`Label.AreSmallOld.IsSourceRegion`): from a bound of the constraint field, and
of the source term, the field is defined, and the bound near the boundary of the domain holds in the
norms of `eq:unit-norms`.

## Main definitions

* `PairFrame.IsBoundedOn`: the transformation of a frame has values in `Gᶜ` and is bounded.
* `PairFrame.IsOverOn`: the configuration of a frame is `e^{ia₀A'}U`, with a small form `A'`.
* `boundaryFieldConst`: the numbers `C₃₇`, `C₃₈` up to the constants of the sources.

## Main statements

* `DomainSeq.IsSmallCubeData.of_isBoundedOn`, `DomainSeq.IsSmallCubeSource.of_isBoundedOn`: the
  fields are defined.
* `Label.AreSmallOld.IsSourceRegion.unit_paramCubeField_le`,
  `Label.AreSmallOld.IsSourceRegion.unit_paramCubeSourceField_le`: the bounds.

## References

* Core `lem:boundary-field-second`, `lem:boundary-field-third`, `prop:parameter-field`,
  `def:chain-fields`, `eq:unit-norms`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks Lattices SeqDom SequenceIndex Transports WalkFamilies WalkLocal

variable {N : ℕ}

/-! ### The frames -/

/-- **The transformation of a frame is bounded on `V`** (Core, "The covariance" in the proof of
`lem:boundary-field-second`): its values are in `Gᶜ`, and `‖Ad_{k(x)}⁻¹‖ ≤ 16`. -/
structure PairFrame.IsBoundedOn (G : GaugeGroup N) {m : ℕ} (V : Finset (Site m))
    (F : PairFrame N m) : Prop where
  /-- The values are in `Gᶜ`. -/
  mem_complexified : ∀ x ∈ V, F.gauge x ∈ G.complexified
  /-- The adjoint action of the inverses is bounded. -/
  norm_Ad_inv_le : ∀ x ∈ V, ∀ Z : Matrix (Fin N) (Fin N) ℂ, ‖Ad (F.gauge x)⁻¹ Z‖ ≤ 16 * ‖Z‖

/-- A frame whose transformation is bounded on `V` is bounded on every subset of `V`. -/
theorem PairFrame.IsBoundedOn.mono {G : GaugeGroup N} {m : ℕ} {V V' : Finset (Site m)}
    {F : PairFrame N m} (h : F.IsBoundedOn G V) (hV : V' ⊆ V) : F.IsBoundedOn G V' :=
  ⟨fun x hx ↦ h.1 x (hV hx), fun x hx ↦ h.2 x (hV hx)⟩

/-- The frame of a pair with the transformation `1` is bounded everywhere. -/
theorem PairFrame.IsBoundedOn.of_gauge_eq_one {G : GaugeGroup N} {m : ℕ} (V : Finset (Site m))
    {F : PairFrame N m} (h : F.gauge = 1) : F.IsBoundedOn G V where
  mem_complexified x _ := by
    rw [h]
    exact G.complexified.one_mem
  norm_Ad_inv_le x _ Z := by
    have := norm_nonneg Z
    simp only [h, Pi.one_apply, inv_one, Ad, Units.val_one, one_mul, mul_one]
    linarith

variable {C : CubeSystem} {e R : ℕ} {he : e ≤ C.mT} [NeZero R]

/-- **The configuration of a frame is `e^{ia₀A'}U` on `V`** (Core, "The bound" in the proofs of
`lem:boundary-field-second` and `lem:boundary-field-third`: `W₃ = e^{ia₀A₃}U` with `N(A₃; ·) ≤ 1`):
`U` is a gauge field, and `a‖A'‖` and `a²‖∇_U A'‖` are at most `α` on `V`, in the units of the
sequence `D`. -/
structure PairFrame.IsOverOn (F : PairFrame N C.size) (D : DomainSeq C.toScales e he R)
    (U : Config N C.size) (α : ℝ) (A' : Form1 N C.size) (V : Finset (Site C.size)) : Prop where
  /-- The configuration of the frame is a move of `U`. -/
  config_eq : ∀ x ∈ V, ∀ μ, F.config μ x = expMul (C.spacing 0 : ℂ) A' U μ x
  /-- The form is small, in the units. -/
  norm_le : ∀ x ∈ V, ∀ μ, D.spacingAt x * ‖A' μ x‖ ≤ α
  /-- The covariant differences of the form are small, in the units. -/
  norm_gradU_le : ∀ x ∈ V, ∀ i,
    D.spacingAt x ^ 2 * ‖gradU (C.spacing 0 : ℂ) U A' i x‖ ≤ α

omit [NeZero R] in
/-- A frame whose configuration is over `U` on `V` is over `U` on every subset of `V`, with the same
form and the same bound. -/
theorem PairFrame.IsOverOn.mono {F : PairFrame N C.size} {D : DomainSeq C.toScales e he R}
    {U : Config N C.size} {α : ℝ} {A' : Form1 N C.size} {V V' : Finset (Site C.size)}
    (h : F.IsOverOn D U α A' V) (hV : V' ⊆ V) : F.IsOverOn D U α A' V' :=
  ⟨fun x hx ↦ h.1 x (hV hx), fun x hx ↦ h.2 x (hV hx), fun x hx ↦ h.3 x (hV hx)⟩

omit [NeZero R] in
/-- The frame of a pair with the configuration `1` is one over the gauge field `1`. -/
theorem PairFrame.isOverOn_one {F : PairFrame N C.size} (hF : F.config = 1)
    (D : DomainSeq C.toScales e he R) {α : ℝ} (hα : 0 ≤ α) (V : Finset (Site C.size)) :
    F.IsOverOn D 1 α 0 V where
  config_eq x _ μ := by simp [hF, expMul]
  norm_le x _ μ := by simpa using hα
  norm_gradU_le x _ i := by simpa [gradU, Dfw] using hα

/-! ### The fields are defined -/

variable [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {κ : ℝ} {n : ℕ} {hn : n ≤ C.k}
  {D : DomainSeq C.toScales e he R} {E : ParameterFamilies D.toSeqDom hG C.eM n κ}
  {A₀ B : Finset (C.pi n hn).Idx} {s : (C.pi n hn).Idx → ℂ} {F : PairFrame N C.size}
  {𝔧 : Form1 N C.size} {𝔟 : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ} {a r₀ ρ : ℝ}

namespace DomainSeq

omit [NeZero N] in
/-- **The constraint field in a bounded frame** (Core, "The covariance" in the proof of
`lem:boundary-field-second`: `a_i‖𝔟'(c)‖ ≤ 16 a_i‖𝔟(c)‖`). -/
theorem gaugeRow_mem_and_norm_le (hF : F.IsBoundedOn G
      ((C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s)))
    (h𝔟 : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈
      (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s) → 𝔟 c ∈ G.lieC ∧ c.ac * ‖𝔟 c‖ ≤ r₀)
    (hG : G.LieInput) {c : LBond D.toSeqDom}
    (hc : (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈
      (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s)) :
    ParameterFamilies.gaugeRow (F.toGauge D)⁻¹ 𝔟 c ∈ G.lieC ∧
      c.ac * ‖ParameterFamilies.gaugeRow (F.toGauge D)⁻¹ 𝔟 c‖ ≤ 16 * r₀ := by
  have e₁ : ParameterFamilies.gaugeRow (F.toGauge D)⁻¹ 𝔟 c =
      Ad (F.gauge ((C.cells c.scale c.2.1).centre (D.lbondSite c)))⁻¹ (𝔟 c) := by
    rw [ParameterFamilies.gaugeRow, D.initialFine_eq_cast_levelEmbedding c]
    simp only [Pi.inv_apply, PairFrame.toGauge, Site.cast_cast, Site.cast_rfl]
    rfl
  obtain ⟨h₁, h₂⟩ := h𝔟 c hc
  rw [e₁]
  refine ⟨GaugeGroup.Ad_mem_lieC hG (G.complexified.inv_mem (hF.mem_complexified _ hc)) h₁, ?_⟩
  have := c.ac_pos.le
  calc _ ≤ c.ac * (16 * ‖𝔟 c‖) := by gcongr; exact hF.norm_Ad_inv_le _ hc _
    _ = 16 * (c.ac * ‖𝔟 c‖) := by ring
    _ ≤ _ := by gcongr

/-- **A field in a bounded frame is defined, if its constraint field is small** (Core
`lem:boundary-field-second`: `2⁸ e^{112κ₁} r₀ ≤ c₁₂`, with the room `a = 16` of
`prop:parameter-field`(iii)). -/
theorem IsSmallCubeData.of_isBoundedOn (hF : F.IsBoundedOn G
      ((C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s)))
    (h𝔟 : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈
      (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s) → 𝔟 c ∈ G.lieC ∧ c.ac * ‖𝔟 c‖ ≤ r₀)
    (ha : 0 ≤ a) (hr₀ : 0 ≤ r₀) (h : 16 * a * Real.exp (112 * κ) * r₀ ≤ E.c₁₂) :
    D.IsSmallCubeData E A₀ s F a 𝔟 :=
  .of_le ha (by positivity) (fun _ hc ↦ (gaugeRow_mem_and_norm_le hF h𝔟 hG hc).1)
    (fun _ hc ↦ (gaugeRow_mem_and_norm_le hF h𝔟 hG hc).2) ((by ring : _ = _).trans_le h)

/-- **A field with a source in a bounded frame is defined, if its data are small** (Core
`lem:boundary-field-third`: `2⁸ e^{112κ₁}(r₀ + Σ) ≤ c₁₂`), for a source term which decays from a set
`𝒩` in the frame (`eq:cut-source-supposition`). -/
theorem IsSmallCubeSource.of_isBoundedOn (hF : F.IsBoundedOn G
      ((C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s)))
    (h𝔟 : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈
      (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s) → 𝔟 c ∈ G.lieC ∧ c.ac * ‖𝔟 c‖ ≤ r₀)
    {𝒩 : Finset (Site C.size)} {δ : ℝ}
    (h𝔧 : D.DecaysFrom 𝒩 (F.config.cast D.size_eq_N0) E.β δ ρ (D.cubeForce E A₀ s F 𝔧))
    (ha : 0 ≤ a) (hr₀ : 0 ≤ r₀) (h : a * Real.exp (112 * κ) * (16 * r₀ + ρ) ≤ E.c₁₂) :
    D.IsSmallCubeSource E A₀ s F a 𝔧 𝔟 :=
  .of_le ha (by positivity) (fun _ hc ↦ (gaugeRow_mem_and_norm_le hF h𝔟 hG hc).1)
    (fun _ hc ↦ (gaugeRow_mem_and_norm_le hF h𝔟 hG hc).2)
    (fun y ↦ by simpa using h𝔧 y 0 fun _ _ ↦ D.toSeqDom.dF_nonneg _ _) h

end DomainSeq

/-! ### The bounds near the boundary of the domain -/

/-- **The constant of the bounds near the boundary of the domains** (Core, the numbers `C₃₆`, `C₃₇`,
`C₃₈` without the constants of the constraint fields), for the numbers `C₁₉` and `δ₅ = θ/2` of
`prop:parameter-field`: it depends on these and on `L` only. -/
def boundaryFieldConst (L : ℕ) (C₁₉ θ : ℝ) : ℝ :=
  (18 + 25000 * L ^ 4) * (2048 * C₁₉ * (summationC1 L (1 / 2) (θ / 2) + 1))

theorem boundaryFieldConst_nonneg (L : ℕ) {C₁₉ : ℝ} (h : 0 ≤ C₁₉) (θ : ℝ) :
    0 ≤ boundaryFieldConst L C₁₉ θ := by
  have := summationC1_nonneg L (1 / 2) (θ / 2)
  unfold boundaryFieldConst
  positivity

namespace Label.AreSmallOld.IsSourceRegion

variable {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P 𝒳} {hL : 28 ≤ C.L}
  {Λ : Finset (C.pi n ℓ.ord_le).Idx → Finset (Site C.size)} {A₀ B Y : Finset (C.pi n ℓ.ord_le).Idx}
  {s : (C.pi n ℓ.ord_le).Idx → ℂ} {eMc : ℕ} {U : Config N C.size} {α : ℝ} {A' : Form1 N C.size}
  {y x : Site C.size}

omit [NeZero R] in
/-- The sites within `a_m + 1` of a site `y` near the boundary of a domain, in the layer `m`, are
near it too. -/
theorem mem_boundary (hS : h𝒳.IsSourceRegion hL Λ D)
    (hy : y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y) (7 * (C.L ^ eMc * C.L ^ n)))
    (hy' : y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y)ᶜ (7 * (C.L ^ eMc * C.L ^ n)))
    (hx : dinf y x ≤ C.L ^ D.toDomSeq.sc y + 1) :
    x ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y) (9 * (C.L ^ eMc * C.L ^ n)) ∩
      siteNbhd ((C.pi n ℓ.ord_le).unionSites Y)ᶜ (9 * (C.L ^ eMc * C.L ^ n)) := by
  have h₂ := Nat.pow_le_pow_right C.L_pos (hS.sc_le y)
  have h₃ : C.L ^ n ≤ C.L ^ eMc * C.L ^ n := Nat.le_mul_of_pos_left _ (Nat.pow_pos C.L_pos)
  have h₄ : 0 < C.L ^ n := Nat.pow_pos C.L_pos
  have hmem {V : Finset (Site C.size)} (h : y ∈ siteNbhd V (7 * (C.L ^ eMc * C.L ^ n))) :
      x ∈ siteNbhd V (9 * (C.L ^ eMc * C.L ^ n)) := by
    obtain ⟨q, hq, hyq⟩ := mem_siteNbhd.1 h
    refine mem_siteNbhd.2 ⟨q, hq, ?_⟩
    have h₁ := dinf_triangle x y q
    rw [dinf_comm x y] at h₁
    omega
  exact mem_inter.2 ⟨hmem hy, hmem hy'⟩

variable (hS : h𝒳.IsSourceRegion hL Λ D) (heMc : eMc + 2 ≤ C.eM)
  (hY : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y) (hβ : E.β ≤ 1) (hθ : 2 ≤ E.θ / 2 * C.M)
  (h : D.IsCubeFieldDefined E A₀ s F B)
  (hF : F.IsBoundedOn G ((C.pi n ℓ.ord_le).unionSites (CubeSystem.fieldCubes A₀ s)))
  (h𝔟 : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈
    (C.pi n ℓ.ord_le).unionSites (CubeSystem.fieldCubes A₀ s) → 𝔟 c ∈ G.lieC ∧ c.ac * ‖𝔟 c‖ ≤ r₀)
  (h𝔟₀ : ∀ c, 𝔟 c ≠ 0 →
    ∃ X ∈ 𝒳, (c.1.2.2, D.lbondSite c) ∈ C.bondsMeeting c.scale c.2.1 (Λ X)) (hr₀ : 0 ≤ r₀)
  (hU : U.IsGaugeField) (hα : α ≤ 1)
  (hFU : F.IsOverOn D U α A'
    (siteNbhd ((C.pi n ℓ.ord_le).unionSites Y) (9 * (C.L ^ eMc * C.L ^ n)) ∩
      siteNbhd ((C.pi n ℓ.ord_le).unionSites Y)ᶜ (9 * (C.L ^ eMc * C.L ^ n))))
  {e' R' : ℕ} {he' : e' ≤ C.mT} (𝔖 : LocalisedSetting he R he' R') (h𝔖 : 𝔖.D = D)
  (hy : y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y) (7 * (C.L ^ eMc * C.L ^ n)))
  (hy' : y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y)ᶜ (7 * (C.L ^ eMc * C.L ^ n)))
include hS heMc hY hβ hθ h hF h𝔟 h𝔟₀ hr₀ hU hα hFU h𝔖 hy hy'

/-- **A field of the chain in a frame near the boundary of its domain** (Core
`lem:boundary-field-second`, "The bound"): the constraint field `𝔟` lives on the bonds with an end
in a region of sources and is at most `r₀` in the units.  Then at a site `y` within `7M_c a_n` of
the domain and of its complement, in the layer `m`, the field `H' = Ad_k⁻¹H` of the frame satisfies
`N(H'; y) + [H']_β(y) ≤ C e^{112κ - δ₅M} r₀ 4^{-(n-m)}`, `δ₅ = θ/2`. -/
theorem unit_paramCubeField_le (hc₁₂ : 16 * Real.exp (112 * κ) * r₀ ≤ E.c₁₂) :
    unitNorm U (AdF1 F.gauge⁻¹ (D.paramCubeField E A₀ s F 𝔟)) (𝔖.D.spacingAt y) y +
        𝔖.unitHolder E.β U (AdF1 F.gauge⁻¹ (D.paramCubeField E A₀ s F 𝔟)) y ≤
      boundaryFieldConst C.L E.C₁₉ E.θ * Real.exp (112 * κ - E.θ / 2 * C.M) * r₀ *
        (1 / 4) ^ (n - 𝔖.D.toDomSeq.sc y) := by
  have hR : 12 * C.L ≤ R := E.hR
  have hC := E.hC
  have hc := summationC1_nonneg C.L (1 / 2) (E.θ / 2)
  have hrow := fun c hc ↦ DomainSeq.gaugeRow_mem_and_norm_le hF h𝔟 hG (c := c) hc
  rw [congrArg (·.spacingAt y) h𝔖, congrArg (·.toDomSeq.sc y) h𝔖]
  refine (𝔖.unit_le_of_yNorm h𝔖 (by omega) (by omega) hU E.hβ hβ hα
    (fun μ x hx ↦ hFU.config_eq x (hS.mem_boundary hy hy' hx) μ)
    (fun μ x hx ↦ hFU.norm_le x (hS.mem_boundary hy hy' hx) μ)
    (fun i x hx ↦ hFU.norm_gradU_le x (hS.mem_boundary hy hy' hx) i) (by positivity)
    fun x hx ↦ hS.yNorm_paramCubeField_le hY hθ h (by positivity : 0 ≤ 16 * r₀)
      (fun c hc ↦ (hrow c hc).2) h𝔟₀ hy hy' (C.seven_mul_add_le hL heMc n)
      (.of_isBoundedOn hF h𝔟 zero_le_one hr₀ (by rwa [mul_one])) hx).trans ?_
  calc _ = (18 + 25000 * (C.L : ℝ) ^ 4) * (2048 * E.C₁₉ * summationC1 C.L (1 / 2) (E.θ / 2)) *
        Real.exp (112 * κ - E.θ / 2 * C.M) * r₀ * (1 / 4) ^ (n - D.toDomSeq.sc y) := by ring
    _ ≤ _ := by
      unfold boundaryFieldConst
      gcongr
      linarith

/-- **A field of the chain with a source, in a frame near the boundary of its domain** (Core
`lem:boundary-field-third`, "The bound"): as `unit_paramCubeField_le`, with a source term which
decays from a set `𝒩` in the regions of the sources (`eq:cut-source-supposition`, with the number
`ρ`), of the weighted distance `q` from the sites near `y`:
`N(H'; y) + [H']_β(y) ≤ C e^{112κ - δ₅M}(r₀ + e^{-δ₅q/2} ρ) 4^{-(n-m)}`. -/
theorem unit_paramCubeSourceField_le {𝒩 : Finset (Site C.size)} {q : ℝ} (hρ : 0 ≤ ρ)
    (h𝔧 : D.DecaysFrom 𝒩 (F.config.cast D.size_eq_N0) E.β (E.θ / 2) ρ (D.cubeForce E A₀ s F 𝔧))
    (h𝒩 : ∀ v ∈ 𝒩, ∃ X ∈ 𝒳, v ∈ Λ X)
    (hq : ∀ x, dinf y x ≤ C.L ^ D.toDomSeq.sc y + 1 →
      ∀ v ∈ 𝒩, q ≤ D.siteDist v (SmallFieldBlocks.bc D.toDomSeq x))
    (hc₁₂ : Real.exp (112 * κ) * (16 * r₀ + ρ) ≤ E.c₁₂) :
    unitNorm U (AdF1 F.gauge⁻¹ (D.paramCubeSourceField E A₀ s F 𝔧 𝔟)) (𝔖.D.spacingAt y) y +
        𝔖.unitHolder E.β U (AdF1 F.gauge⁻¹ (D.paramCubeSourceField E A₀ s F 𝔧 𝔟)) y ≤
      boundaryFieldConst C.L E.C₁₉ E.θ * Real.exp (112 * κ - E.θ / 2 * C.M) *
        (r₀ + Real.exp (-(E.θ / 4 * q)) * ρ) * (1 / 4) ^ (n - 𝔖.D.toDomSeq.sc y) := by
  have hR : 12 * C.L ≤ R := E.hR
  have hC := E.hC
  have hc := summationC1_nonneg C.L (1 / 2) (E.θ / 2)
  have hrow := fun c hc ↦ DomainSeq.gaugeRow_mem_and_norm_le hF h𝔟 hG (c := c) hc
  rw [congrArg (·.spacingAt y) h𝔖, congrArg (·.toDomSeq.sc y) h𝔖]
  refine (𝔖.unit_le_of_yNorm h𝔖 (by omega) (by omega) hU E.hβ hβ hα
    (fun μ x hx ↦ hFU.config_eq x (hS.mem_boundary hy hy' hx) μ)
    (fun μ x hx ↦ hFU.norm_le x (hS.mem_boundary hy hy' hx) μ)
    (fun i x hx ↦ hFU.norm_gradU_le x (hS.mem_boundary hy hy' hx) i) (by positivity)
    fun x hx ↦ hS.yNorm_paramCubeSourceField_le hY hθ h (by positivity : 0 ≤ 16 * r₀)
      (fun c hc ↦ (hrow c hc).2) h𝔟₀ hy hy' (C.seven_mul_add_le hL heMc n)
      (.of_isBoundedOn hF h𝔟 h𝔧 zero_le_one hr₀ (by rwa [one_mul])) hρ h𝔧 h𝒩 hx (hq x hx)).trans ?_
  have h₁ : 2048 * E.C₁₉ * summationC1 C.L (1 / 2) (E.θ / 2) * r₀ +
      16 * E.C₁₉ * (Real.exp (-(E.θ / 4 * q)) * ρ) ≤
      2048 * E.C₁₉ * (summationC1 C.L (1 / 2) (E.θ / 2) + 1) *
        (r₀ + Real.exp (-(E.θ / 4 * q)) * ρ) := by
    have h₂ : 0 ≤ E.C₁₉ * (Real.exp (-(E.θ / 4 * q)) * ρ) := by positivity
    have h₃ : 0 ≤ E.C₁₉ * r₀ := by positivity
    have h₄ : 0 ≤ E.C₁₉ * summationC1 C.L (1 / 2) (E.θ / 2) *
      (Real.exp (-(E.θ / 4 * q)) * ρ) := by positivity
    nlinarith
  calc _ = (18 + 25000 * (C.L : ℝ) ^ 4) * Real.exp (112 * κ - E.θ / 2 * C.M) *
        (1 / 4) ^ (n - D.toDomSeq.sc y) *
        (2048 * E.C₁₉ * summationC1 C.L (1 / 2) (E.θ / 2) * r₀ +
          16 * E.C₁₉ * (Real.exp (-(E.θ / 4 * q)) * ρ)) := by ring
    _ ≤ (18 + 25000 * (C.L : ℝ) ^ 4) * Real.exp (112 * κ - E.θ / 2 * C.M) *
        (1 / 4) ^ (n - D.toDomSeq.sc y) *
        (2048 * E.C₁₉ * (summationC1 C.L (1 / 2) (E.θ / 2) + 1) *
          (r₀ + Real.exp (-(E.θ / 4 * q)) * ρ)) := by gcongr
    _ = _ := by unfold boundaryFieldConst; ring

end Label.AreSmallOld.IsSourceRegion

end CoreLean.WilsonLoop
