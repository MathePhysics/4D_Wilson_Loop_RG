module

public import CoreLean.WilsonLoop.Core.FreeMinimiserRegular
public import CoreLean.WilsonLoop.Core.MinimiserLocality
public import CoreLean.WilsonLoop.Core.WilsonTailCubes
public import CoreLean.WilsonLoop.Core.WilsonTailRestriction

/-!
# The box and the free minimiser in the Wilson tail — `lem:wilson-tail`(3)

## Main definitions and statements

* `Label.IsWilsonTailData` states the regularity and shell comparison for a pair of data.
* `MinimiserConstants.IsWilsonTailNumbers` collects the scale and smallness bounds.
* `MinimiserConstants.exists_norm_wilsonBox_sub_le` bounds the third bracket, with its coupling.

## Implementation notes

The agreement on the outer bonds of the box gives exact agreement of the two straight data
throughout the selected cubes. Thus the only possible disagreements of the averages on the
restriction are in lower layers. The count allows any choice of layer indices at most `n`.

## References

Core, `lem:wilson-tail`, `def:box-pair`, `def:wilson-part`, `lem:two-minimisers-near`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SupportField _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {hr : G.IsLogRadius r} {hG : G.LieInput}

namespace Label

variable {e₁ e₂ R₁ R₂ : ℕ} {he₁ : e₁ ≤ C.mT} {he₂ : e₂ ≤ C.mT}

/-- **The data of a pair in the Wilson tail** (Core, `lem:wilson-tail`). On a common layer
bond in the shell `X^{∼1} ∖ X^{∼-2}` of the grid `𝖗_n`, the data differ by a factor `exp(iB)`
with `‖B‖ ≤ b`. Only bonds on the respective supports are read. -/
structure IsWilsonTailData (ℓ : Label C n) (X : Finset (C.pi n ℓ.ord_le).Idx)
    (hr : G.IsLogRadius r) (hG : G.LieInput) (aStar b : ℝ)
    (D₁ : DomainSeq C.toScales e₁ he₁ R₁) (D₂ : DomainSeq C.toScales e₂ he₂ R₂)
    (W₁ W₂ : Finset (Site C.size)) (V₁ V₂ : Data G C.toScales) : Prop where
  /-- Regularity with constant `2 a_⋆` on the first sequence and its support. -/
  regular_left : IsRegularData hr D₁ W₁ V₁ (2 * aStar)
  /-- Regularity with constant `2 a_⋆` on the second sequence and its support. -/
  regular_right : IsRegularData hr D₂ W₂ V₂ (2 * aStar)
  /-- The bound on the discrepancy is nonnegative. -/
  nonneg : 0 ≤ b
  /-- The data on each common layer bond in the shell differ by a factor `exp(iB)`
  with `‖B‖ ≤ b`. -/
  close : ∀ i (hi : i ≤ C.k), ∀ c ∈ D₁.layerBonds i hi, c ∈ D₂.layerBonds i hi →
    c ∈ C.bondsWithin i hi W₁ → c ∈ C.bondsWithin i hi W₂ →
    c ∈ C.bondsWithin i hi (ℓ.componentNbhd X 1 \ ℓ.componentInterior X 2) →
    ∃ B : LieSpace hG, ‖LieSpace.val B‖ ≤ b ∧ V₂ i c.1 c.2 = LieSpace.expChart B * V₁ i c.1 c.2

/-- **Trivial data satisfy the shell condition with `b = 0`** (Core, `lem:wilson-tail`),
including on different sequences and supports. -/
theorem isWilsonTailData_one (ℓ : Label C n) (X : Finset (C.pi n ℓ.ord_le).Idx)
    (hr : G.IsLogRadius r) (hG : G.LieInput) {aStar : ℝ} (ha : 0 ≤ aStar)
    (D₁ : DomainSeq C.toScales e₁ he₁ R₁) (D₂ : DomainSeq C.toScales e₂ he₂ R₂)
    (W₁ W₂ : Finset (Site C.size)) : ℓ.IsWilsonTailData X hr hG aStar 0 D₁ D₂ W₁ W₂ 1 1 where
  regular_left := (isRegularData_one hr D₁ W₁).mono (by positivity)
  regular_right := (isRegularData_one hr D₂ W₂).mono (by positivity)
  nonneg := le_rfl
  close _ _ _ _ _ _ _ _ := ⟨0, by simp, by simp [LieSpace.expChart_zero]⟩

local notation "W" => CubeGrid.unionSites (C.pi n ℓ.ord_le) X
local notation "Z" => wilsonRegion ℓ X (wilsonBoxPlaquettes ℓ X)

variable {P : OperationParams} {V V' : GField G (C.cellNum n)}

/-- **The two straight data agree on the restriction** (`lem:wilson-tail`(3)). It suffices to
know the top data on the outer bonds of `def:box-pair`. -/
theorem IsSmallOld.eqOnBondsUpTo_wilsonRegion (hX : ℓ.IsSmallOld P X) (hr : G.IsLogRadius r)
    (hout : ∀ c ∈ C.outerBonds n ℓ.ord_le W (ℓ.treatedBox P X), V c.1 c.2 = V' c.1 c.2) :
    (cubeData C hr n ℓ.ord_le V).EqOnBondsUpTo n Z (cubeData C hr n ℓ.ord_le V') := by
  have hZ : (C.pi n ℓ.ord_le).IsUnion Z := CubeGrid.isUnion_unionSites _
  have he : EqOnBondsIn (n := C.cellNum n) ((C.cells n ℓ.ord_le).pointsIn Z) V V' := by
    intro c hc
    have h := Scales.mem_bondsWithin_iff_mem_bondsIn.2 hc
    apply hout c
    refine Scales.mem_outerBonds.2 ⟨Scales.bondsWithin_mono wilsonRegion_subset h, ?_⟩
    obtain ⟨hl, hr⟩ := Scales.mem_bondsWithin.1 h
    have hd := disjoint_left.1 hX.disjoint_wilsonRegion_treatedBox
    exact fun h ↦ (Scales.mem_bondsMeeting.1 h).elim (hd hl) (hd hr)
  exact he.eqOnBondsUpTo_cubeData hr (hZ.of_dvd (C.cells_side_dvd_pi ℓ.ord_le))

variable {eMc M₁ : ℕ} {heMc : eMc ≤ C.mT}
local notation "DX" => minimalSeq C.toScales eMc M₁ W heMc n ℓ.ord_le
local notation "DZ" => minimalSeq C.toScales eMc M₁ Z heMc n ℓ.ord_le

/-- **A straight datum is a reference on every bond of the restriction** (Core,
`lem:wilson-tail`(3)). On a newly exposed bond take the straight continuation from `n`. -/
theorem isLayerReference_cubeData_wilsonRegion (hr : G.IsLogRadius r) (hL : 28 ≤ C.L)
    (hM₂ : eMc ≤ C.eM₂) (hM₁ : M₁ ≤ C.L ^ eMc) {i : ℕ} {hi : i ≤ C.k}
    {c : Fin 4 × Site (C.cellNum i)} (hc : c ∈ (DZ).layerBonds i hi)
    (V : GField G (C.cellNum n)) :
    (DX).IsLayerReference hr (cubeData C hr n ℓ.ord_le V) hi c (cubeData C hr n ℓ.ord_le V i) := by
  rcases mem_layerBonds_or_top_wilsonBoxPlaquettes (ℓ := ℓ) (X := X) hL hM₂ hM₁ hc with h | ⟨h, ht⟩
  · exact .datum h
  have hs : c ∈ C.bondsWithin i hi ((DX).Ω n \ (DX).Ω (n + 1)) := by
    rw [minimalSeq_Ω_succ, sdiff_empty, minimalSeq_Ω_of_le le_rfl]
    exact ht
  have href := DomainSeq.IsLayerReference.straight (hr := hr) (V := cubeData C hr n ℓ.ord_le V)
    (D := DX) ℓ.ord_le h.le hs
  rw [cubeData_self] at href
  exact href

/-- **Counting the third bracket** (Core, `lem:wilson-tail`(3)). The plaquettes of `W_h`
are excluded by separation from the box. The top spacing is at least every layer spacing. -/
theorem IsSmallOld.sum_le_wilsonCount (hX : ℓ.IsSmallOld P X)
    {Pl : Finset (Site C.size × Fin 4 × Fin 4)} (hPl : Pl ⊆ ℓ.wilsonBoxPlaquettes X)
    {j : Site C.size → ℕ} (hj : ∀ x, j x ≤ n) :
    (∑ _x ∈ Pl.image Prod.fst, (C.spacing 0 / C.spacing n) ^ 4) ≤ ℓ.wilsonCount P X j := by
  have hsub : Pl.image Prod.fst ⊆ ℓ.componentNbhd X 1 \ ℓ.oldNbhd X (P.oldOrder n) 0 := by
    intro _ hx
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
    have hp' := hPl hp
    have hx := (mem_plaquettesIn.1 (mem_filter.1 hp').1).2 (mem_plaqCorners_self _ _ _)
    refine mem_sdiff.2 ⟨ℓ.unionSites_subset_componentNbhd X hx, fun h ↦ ?_⟩
    have h₁ := hX.isActive.oldOrder_lt_baseOrder
    have h₂ := hX.isActive.baseOrder_add_one_lt
    have hΛ : p.1 ∈ ℓ.treatedBox P X :=
      oldNbhd_mono (by norm_num : 0 ≤ 4) (hX.oldNbhd_subset_oldNbhd le_rfl h₁ (by omega)
        (by norm_num) h)
    exact disjoint_left.1 hX.disjoint_wilsonRegion_treatedBox
      (mem_wilsonRegion hp' (mem_plaqCorners_self _ _ _) hx (by simp)) hΛ
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)).trans ?_
  exact sum_le_sum fun x _ ↦ pow_le_pow_left₀
    (div_nonneg (C.spacing_pos _).le (C.spacing_pos _).le)
    (div_le_div_of_nonneg_left (C.spacing_pos _).le (C.spacing_pos _) (C.spacing_monotone (hj x))) _

end Label

/-- **Reading the data of a restriction** (Core, `lem:wilson-tail`, "The restriction",
`def:support`(ii)). At a bond of the original layer whose ends lie in the support, the
averages of any continuation give precisely the prescribed data. -/
theorem DomainSeq.ContainsLayerBlocks.averages_eqOnLayers_of_restrict_mem
    {S : Scales} {e R : ℕ} {he : e ≤ S.mT} {D : DomainSeq S e he R}
    {Y : Finset (Site S.size)} {V : Data G S} {U : GField G S.size}
    (hY : D.ContainsLayerBlocks Y) (h : restrict Y U ∈ fieldsWithData hr D Y V) :
    (Data.averages hr U).EqOnLayers D Y V := by
  refine ⟨fun i hi c hc hx hy ↦ ?_⟩
  rw [Data.averages_apply_congr_of_restrict_eq (restrict_extend V.background (restrict Y U)).symm
    hi (hY i hi c hc hx hy), Data.averages_apply_of_le hr _ hi]
  exact h i hi c hc hx hy

/-- **Restricting an action to its weighted plaquettes** (Core, `lem:wilson-tail`).
Only plaquettes in increasing direction order and of nonzero weight need be kept. -/
theorem plaquetteAction_ite_of_mem {m : ℕ} [NeZero m] {Pl : Finset (Site m × Fin 4 × Fin 4)}
    {w : Site m × Fin 4 × Fin 4 → ℝ} (h : ∀ p, p.2.1 < p.2.2 → w p ≠ 0 → p ∈ Pl)
    (A : Config N m) :
    plaquetteAction (fun p ↦ if p ∈ Pl then w p else 0) A = plaquetteAction w A := by
  unfold plaquetteAction
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ ?_
  by_cases hp : μ < ν
  swap
  · simp [hp]
  by_cases hn : w (x, μ, ν) = 0
  · simp [hn]
  simp [h (x, μ, ν) hp hn]

omit [CompactSpace G.carrier] in
/-- **Coupling a real action difference** (Core, `lem:action`(i), `lem:wilson-tail`).
The actions of gauge fields are real, so a bound on their real parts gives the same
bound on the norm of the difference, multiplied by the inverse squared coupling. -/
theorem norm_inv_sq_mul_plaquetteAction_sub_le {m : ℕ} [NeZero m]
    {w : Site m × Fin 4 × Fin 4 → ℝ} {U U' : GField G m} (g : ℝ) {t : ℝ}
    (h : |(plaquetteAction w U.toConfig).re - (plaquetteAction w U'.toConfig).re| ≤ t) :
    ‖((g ^ 2)⁻¹ : ℝ) * (plaquetteAction w U.toConfig - plaquetteAction w U'.toConfig)‖ ≤
      (g ^ 2)⁻¹ * t := by
  rw [norm_mul, Complex.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im, im_plaquetteAction_eq_zero _ U.isGaugeField_toConfig,
    im_plaquetteAction_eq_zero _ U'.isGaugeField_toConfig, sub_zero, abs_zero, add_zero]
  exact h

namespace MinimiserConstants

open Label

/-- **Numerical hypotheses for the Wilson tail** (Core, `lem:wilson-tail`, `eq:a-star`,
`eq:operation-class`). Here `M₁` is the first-domain distance of the localisation, which in
the box problem is `K.M₁`. The comparison of minimisers is a separate hypothesis. -/
structure IsWilsonTailNumbers [NeZero N] {L : ℕ} (K : MinimiserConstants G r L)
    (Q : LocalisedBackgroundConstants) (Kd : BackgroundFieldNumbers) (C : CubeSystem)
    (eMc M₁ : ℕ) (Cs cs aStar b : ℝ) : Prop where
  /-- The scale factor of the lattice is that of the minimiser constants. -/
  L_eq : C.L = L
  /-- The lower bound on the scale factor used by the chain and the layer estimates. -/
  le_L : 28 ≤ C.L
  /-- The support collar fits inside an `M_c` block (`eq:layer-condition`). -/
  R₂_mul_M₁_le : K.R₂ * K.M₁ ≤ C.L ^ eMc
  /-- The first minimal domain is separated from the exterior. -/
  M₁_pos : 0 < M₁
  /-- The minimal block size is at most `M₂` (`def:parameters`). -/
  eMc_le_eM₂ : eMc ≤ C.eM₂
  /-- The comparison constant covers the one from `cor:axial-straight`. -/
  Cs_le : Cs ≤ Q.Cs
  /-- Nonnegativity of the regularity parameter. -/
  aStar_nonneg : 0 ≤ aStar
  /-- The two data are within the threshold of `thm:minimiser`. -/
  two_mul_le_a₁v : 2 * aStar ≤ K.a₁v
  /-- The plaquettes of the minimisers are within the range of `cor:axial-straight`. -/
  two_mul_B₃_mul_le : 2 * K.B₃ * aStar ≤ cs
  /-- Smallness for regular averages and `lem:two-minimisers-near`. -/
  operationClass : K.IsOperationClass Kd eMc (2 * K.B₃ * aStar)
  /-- The shell discrepancy fits in the range of `lem:two-minimisers`(ii). -/
  le_aCirc : b + 4 * Q.Cs * K.B₃ * aStar ≤ 4 * Q.Cs * K.B₃ * Q.aCirc
  /-- The discrepancy is within the logarithm radius (`lem:logarithm`). This follows from
  `le_aCirc` for `a_∘` so small that `4 C_s B₃ a_∘ ≤ r`. `TwoMinimisersComparison.mono` allows
  a smaller `a_∘`. -/
  le_radius : 4 * Q.Cs * K.B₃ * aStar + b ≤ r

/-- **The common bound for a Wilson bracket** (Core, end of the proof of `lem:wilson-tail`).
At distance `m R / 4`, the right side of `lem:two-minimisers-near` with weighted count `s`,
multiplied by `g⁻²`, is bounded by the tail with any larger count. -/
theorem exists_wilsonBracket_le [NeZero N] {L : ℕ} (K : MinimiserConstants G r L)
    (Q : LocalisedBackgroundConstants) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {a b s count m R : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ s → s ≤ count →
      ∀ g : ℝ, (g ^ 2)⁻¹ *
        (6 * (10 * Q.Cc) * (2 * K.B₃ * a + 10 * Q.Cc * (2 * (4 * Q.Cs * K.B₃ * a + b))) * s *
          (2 * (4 * Q.Cs * K.B₃ * a + b)) * Real.exp (-(Q.δ₂ / 2 * (m * R / 4)))) ≤
        A * (g ^ 2)⁻¹ * count * (a + b) ^ 2 * Real.exp (-(Q.δ₂ * m * R / 8)) := by
  let F := 2 * (4 * Q.Cs * K.B₃ + 1)
  have hB := K.B₃_nonneg
  have hQ := Q.Cs_nonneg
  have hCc := Q.Cc_nonneg
  have hF : 0 ≤ F := by unfold F; positivity
  refine ⟨6 * (10 * Q.Cc) * (2 * K.B₃ + 10 * Q.Cc * F) * F, by positivity, ?_⟩
  intro a b s count m R ha hb hs hsum g
  have hc := hs.trans hsum
  have hb₂ : 2 * (4 * Q.Cs * K.B₃ * a + b) ≤ F * (a + b) := by
    unfold F
    linear_combination 2 * ha + 8 * mul_nonneg (mul_nonneg hQ hB) hb
  calc
    _ ≤ (g ^ 2)⁻¹ * (6 * (10 * Q.Cc) * (2 * K.B₃ * (a + b) + 10 * Q.Cc * (F * (a + b))) *
        count * (F * (a + b)) *
        Real.exp (-(Q.δ₂ / 2 * (m * R / 4)))) := by
      gcongr
      exact le_add_of_nonneg_right hb
    _ = _ := by ring_nf

/-- **The third bracket of the Wilson tail** (Core, `lem:wilson-tail`(3)). The axial
minimisers on `X` have the straight data of the two top fields in `def:box-pair` and
`def:wilson-part`, which agree on the outer bonds. The shell comparison of `IsWilsonTailData`
is automatic here where the data agree. The constant `A` depends only on `K` and `Q`,
before the lattice, shell width, fields and smallness parameters are chosen. -/
theorem exists_norm_wilsonBox_sub_le [NeZero N] (hr : G.IsLogRadius r) (hG : G.LieInput)
    {L : ℕ} (K : MinimiserConstants G r L) (Q : LocalisedBackgroundConstants) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧
    ∀ {eMc : ℕ} {Kd : BackgroundFieldNumbers}, K.IsMinimalOrbit hr hG →
      K.TwoMinimisersComparison hr hG eMc Kd Q →
    ∀ {C : CubeSystem} {he : eMc ≤ C.mT} {aStar b : ℝ},
      K.IsWilsonTailNumbers Q Kd C eMc K.M₁ Cs cs aStar b →
    ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx},
      ℓ.IsSmallOld P X → ∀ {V V' : GField G (C.cellNum n)},
      (∀ c ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P X),
        V c.1 c.2 = V' c.1 c.2) →
      ℓ.IsWilsonTailData X hr hG aStar b
        (minimalSeq C.toScales eMc K.M₁ ((C.pi n ℓ.ord_le).unionSites X) he n ℓ.ord_le)
        (minimalSeq C.toScales eMc K.M₁ ((C.pi n ℓ.ord_le).unionSites X) he n ℓ.ord_le)
        ((C.pi n ℓ.ord_le).unionSites X) ((C.pi n ℓ.ord_le).unionSites X)
        (cubeData C hr n ℓ.ord_le V) (cubeData C hr n ℓ.ord_le V') →
    ∀ {U U' : GField G C.size} {t t' : RetainedGauge.TransportRule},
      IsMinimal hr (minimalSeq C.toScales eMc K.M₁ ((C.pi n ℓ.ord_le).unionSites X) he n ℓ.ord_le)
        ((C.pi n ℓ.ord_le).unionSites X) hG K.a₀v (cubeData C hr n ℓ.ord_le V)
        (restrict ((C.pi n ℓ.ord_le).unionSites X) U) →
      IsMinimal hr (minimalSeq C.toScales eMc K.M₁ ((C.pi n ℓ.ord_le).unionSites X) he n ℓ.ord_le)
        ((C.pi n ℓ.ord_le).unionSites X) hG K.a₀v (cubeData C hr n ℓ.ord_le V')
        (restrict ((C.pi n ℓ.ord_le).unionSites X) U') →
      (minimalSeq C.toScales eMc K.M₁ ((C.pi n ℓ.ord_le).unionSites X) he n ℓ.ord_le).IsAxialGaugeOn
        ((C.pi n ℓ.ord_le).unionSites X) (TransportRule.ofRetained C.toScales hr hG t) hr
        (cubeData C hr n ℓ.ord_le V) (restrict ((C.pi n ℓ.ord_le).unionSites X) U) →
      (minimalSeq C.toScales eMc K.M₁ ((C.pi n ℓ.ord_le).unionSites X) he n ℓ.ord_le).IsAxialGaugeOn
        ((C.pi n ℓ.ord_le).unionSites X) (TransportRule.ofRetained C.toScales hr hG t') hr
        (cubeData C hr n ℓ.ord_le V') (restrict ((C.pi n ℓ.ord_le).unionSites X) U') →
    ∀ (j : Site C.size → ℕ), (∀ x, j x ≤ n) → ∀ g : ℝ,
      ‖((g ^ 2)⁻¹ : ℝ) * (plaquetteAction (ℓ.wilsonInnerWeight X - ℓ.boxActionWeight X) U.toConfig -
        plaquetteAction (ℓ.wilsonInnerWeight X - ℓ.boxActionWeight X) U'.toConfig)‖ ≤
        A * (g ^ 2)⁻¹ * ℓ.wilsonCount P X j * (aStar + b) ^ 2 *
          Real.exp (-(Q.δ₂ * C.M * C.R n / 8)) := by
  classical
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_abs_action_sub_le_of_restrict hr hG
  obtain ⟨A, hA, hbr⟩ := exists_wilsonBracket_le K Q
  refine ⟨A, hA, Cs, hCs, cs, hcs, ?_⟩
  intro eMc Kd hK hcomp C he a b hnum
    n ℓ P X hX V V' hout hdata U U' t t' hU hU' hax hax' j hj g
  obtain rfl := hnum.L_eq
  have hMc := hnum.R₂_mul_M₁_le
  have hM₂ := hnum.eMc_le_eM₂
  have hL' := hnum.le_L
  let T := K.cubeTestParams hr hG C eMc he
  let W := (C.pi n ℓ.ord_le).unionSites X
  let Z := ℓ.wilsonRegion X (ℓ.wilsonBoxPlaquettes X)
  let D := T.freeSeq n ℓ.ord_le W
  let S := T.freeSeq n ℓ.ord_le Z
  have hM₁ : K.M₁ ≤ C.L ^ eMc := (Nat.le_mul_of_pos_left _ K.R₂_pos).trans hMc
  have hD : K.Fits D := fits_freeSeq rfl hMc
  have hS : K.Fits S := fits_freeSeq rfl hMc
  have hZ : Z ⊆ W := wilsonRegion_subset
  have hΩ (i) : S.Ω i ⊆ D.Ω i := minimalSeq_Ω_mono hZ i
  let Y := T.freeSeqSupport (heM₁ := DomainSeq.FitsBlock.eM₁_le_add hD) K.R₂_pos K.M₁_pos
    hMc hM₂ (CubeGrid.isUnion_unionSites X)
  let Y' := T.freeSeqSupport (heM₁ := DomainSeq.FitsBlock.eM₁_le_add hS) K.R₂_pos K.M₁_pos
    hMc hM₂ (show (C.pi n ℓ.ord_le).IsUnion Z from CubeGrid.isUnion_unionSites _)
  have heq := Data.eqOnBondsUpTo_iff.1 (hX.eqOnBondsUpTo_wilsonRegion hr hout)
  let w := ℓ.wilsonInnerWeight X - ℓ.boxActionWeight X
  let Pl := (ℓ.wilsonBoxPlaquettes X).filter fun p ↦ w p ≠ 0
  have hw (p) (hp : w p ≠ 0) : ℓ.wilsonInnerWeight X p = 1 := by
    have hpos := (boxActionWeight_mem_Icc (ℓ := ℓ) (X := X) p).1
    have hlt := lt_of_le_of_ne (boxActionWeight_le_wilsonInnerWeight p) (Ne.symm (sub_ne_zero.1 hp))
    unfold wilsonInnerWeight at hlt ⊢
    split_ifs at hlt ⊢
    · rfl
    · exact (hlt.not_ge hpos).elim
  have hdist (p) (hp : p ∈ Pl) (z) (hz : z ∈ plaqCorners p.1 p.2.1 p.2.2) :=
    wilsonRegion_distance (heMc := he) hL' hM₂ hM₁ (mem_filter.1 hp).1
      ((hw p (mem_filter.1 hp).2).trans_ne one_ne_zero) hz
  have hPl : Pl ⊆ plaquettesIn Z := fun p hp ↦ mem_plaquettesIn.2
    ⟨(mem_plaquettesIn.1 (mem_filter.1 (mem_filter.1 hp).1).1).1, fun z hz ↦ (hdist p hp z hz).1⟩
  have hle := H hK hcomp hnum.Cs_le hnum.aStar_nonneg hnum.two_mul_le_a₁v
    hnum.two_mul_B₃_mul_le hnum.operationClass hdata.nonneg hnum.le_aCirc hnum.le_radius
    Y' Y Y hS le_rfl le_rfl
    hD hD hΩ hΩ hZ hZ hdata.regular_left hdata.regular_right hU hU' hax hax' (fun i hi c hc hz ↦
      ⟨_, _, isLayerReference_cubeData_wilsonRegion (ℓ := ℓ) (X := X) hr hL' hM₂ hM₁ hc V,
        isLayerReference_cubeData_wilsonRegion (ℓ := ℓ) (X := X) hr hL' hM₂ hM₁ hc V', ?_⟩)
    hPl (w := w) (w₀ := 1) (fun p _ ↦ sub_nonneg.2 (boxActionWeight_le_wilsonInnerWeight p))
    (fun p _ ↦ ?_) (j := fun _ ↦ n) (fun p hp z hz ↦ (hdist p hp z hz).2.1.ge)
    (d := (C.M : ℝ) * C.R n / 4) (fun p hp z hz i hi c hc hZc hne y hy ↦ ?_)
  · have cut (B : Config N C.size) :
        plaquetteAction (fun p ↦ if p ∈ Pl then w p else 0) B = plaquetteAction w B := by
      refine plaquetteAction_ite_of_mem (fun p hp hn ↦ ?_) B
      have hinner := hw p hn
      refine mem_filter.2 ⟨mem_filter.2 ⟨mem_plaquettesIn.2 ⟨hp, ?_⟩, ?_⟩, hn⟩
      · exact fun z hz ↦ by_contra fun h ↦ one_ne_zero
          (hinner.symm.trans (wilsonInnerWeight_eq_zero_of_notMem hz h))
      · exact fun h ↦ hn (sub_eq_zero.2 (hinner.trans h.symm))
    rw [cut, cut, mul_one] at hle
    exact (norm_inv_sq_mul_plaquetteAction_sub_le g hle).trans
      (hbr hnum.aStar_nonneg hdata.nonneg (by positivity)
        (hX.sum_le_wilsonCount (filter_subset _ _) hj) g)
  · have h := heq i hi (DomainSeq.le_of_mem_layerBonds minimalSeq_Ω_succ hc) c
      (Scales.mem_bondsWithin_iff_mem_bondsIn.1 hz)
    rw [bondDeviation_congr h.symm rfl, bondDeviation_self]
    exact zero_le
  · refine (sub_le_self _ (boxActionWeight_mem_Icc p).1).trans ?_
    unfold wilsonInnerWeight
    split <;> norm_num
  · refine (hdist p hp z hz).2.2 i hi (fun h ↦ ?_) c hc y hy
    subst i
    have hco : c ∈ D.layerBonds n hi :=
      (mem_layerBonds_or_top_wilsonBoxPlaquettes (ℓ := ℓ) (X := X) hL' hM₂ hM₁ hc).resolve_right
        fun h ↦ (lt_irrefl n h.1)
    obtain ⟨hx, hy'⟩ := Scales.mem_bondsWithin.1 (Scales.bondsWithin_mono hZ hZc)
    have hblocks := Y.containsLayerBlocks hD.two_mul_L_le hD.two_le_R₂_mul
    have key {A : Data G C.toScales} {B : GField G C.size}
        (hm : IsMinimal hr D W hG K.a₀v A (restrict W B)) :
        Data.averages hr B n c.1 c.2 = A n c.1 c.2 :=
      (hblocks.averages_eqOnLayers_of_restrict_mem hm.1.2).layer n hi c hco hx hy'
    exact hne ((key hU').trans ((heq n hi le_rfl c
      (Scales.mem_bondsWithin_iff_mem_bondsIn.1 hZc)).symm.trans (key hU).symm))

end MinimiserConstants

end CoreLean.WilsonLoop
