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
* `DomainSeq.exists_isLayerReference_of_top`: the references of two sequences on common top cells.
* `Label.IsSmallOld.cubeData_eq_of_outerBonds`: the straight data of two fields agree off the box.
* `MinimiserConstants.exists_norm_wilsonBox_sub_le` bounds the third bracket, with its coupling.

## Implementation notes

The two configurations have arbitrary data which agree on the bonds of the sequence off the box, so
the data agree throughout the selected cubes. No common gauge field enters; this is the form for
lower layer data which vary independently of the top data. The only possible disagreements of the
averages on the restriction are in lower layers. The count allows any choice of layer indices at
most `n`.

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

/-- The numbers `a_⋆` and `b` of a pair in the Wilson tail may be increased (Core,
`lem:wilson-tail`). -/
theorem IsWilsonTailData.mono {aStar aStar' b b' : ℝ}
    {D₁ : DomainSeq C.toScales e₁ he₁ R₁} {D₂ : DomainSeq C.toScales e₂ he₂ R₂}
    {W₁ W₂ : Finset (Site C.size)} {V₁ V₂ : Data G C.toScales}
    (h : ℓ.IsWilsonTailData X hr hG aStar b D₁ D₂ W₁ W₂ V₁ V₂) (ha : aStar ≤ aStar')
    (hb : b ≤ b') : ℓ.IsWilsonTailData X hr hG aStar' b' D₁ D₂ W₁ W₂ V₁ V₂ where
  regular_left := h.regular_left.mono (by linarith)
  regular_right := h.regular_right.mono (by linarith)
  nonneg := h.nonneg.trans hb
  close i hi c h₁ h₂ hw₁ hw₂ hs :=
    let ⟨B, hB, e⟩ := h.close i hi c h₁ h₂ hw₁ hw₂ hs
    ⟨B, hB.trans hb, e⟩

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

/-- **The straight extensions of two fields agree off the box** (Core, `def:box-pair`,
`lem:wilson-tail`(3)), if the fields agree on the outer bonds, those in `X` with no end in `Λ_X`: at
every bond of `T^{(i)}`, `i ≤ n`, in `X` with no end in `Λ_X`. -/
theorem IsSmallOld.cubeData_eq_of_outerBonds (hX : ℓ.IsSmallOld P X) (hr : G.IsLogRadius r)
    (h : ∀ c ∈ C.outerBonds n ℓ.ord_le W (ℓ.treatedBox P X), V c.1 c.2 = V' c.1 c.2) {i : ℕ}
    {hi : i ≤ C.k} (hin : i ≤ n) {c : Fin 4 × Site (C.cellNum i)} (hcX : c ∈ C.bondsWithin i hi W)
    (hc : c ∉ C.bondsMeeting i hi (ℓ.treatedBox P X)) :
    cubeData C hr n ℓ.ord_le V i c.1 c.2 = cubeData C hr n ℓ.ord_le V' i c.1 c.2 := by
  have hZ : (C.cells n ℓ.ord_le).IsUnion (W \ ℓ.treatedBox P X) :=
    ((CubeGrid.isUnion_unionSites X).sdiff hX.isUnion_treatedBox).of_dvd
      (C.cells_side_dvd_pi ℓ.ord_le)
  have he : EqOnBondsIn (n := C.cellNum n)
      ((C.cells n ℓ.ord_le).pointsIn (W \ ℓ.treatedBox P X)) V V' := by
    intro b hb
    replace hb := Scales.mem_bondsWithin_iff_mem_bondsIn.2 hb
    exact h b (Scales.mem_outerBonds.2 ⟨Scales.bondsWithin_mono sdiff_subset hb,
      disjoint_right.1 (Scales.disjoint_bondsMeeting_bondsWithin disjoint_sdiff) hb⟩)
  refine Data.eqOnBondsUpTo_iff.1 (he.eqOnBondsUpTo_cubeData hr hZ) i hi hin c
    (Scales.mem_bondsWithin_iff_mem_bondsIn.1 ?_)
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hcX
  have hc' := not_or.1 (mt Scales.mem_bondsMeeting.2 hc)
  exact Scales.mem_bondsWithin.2 ⟨mem_sdiff.2 ⟨h₁, hc'.1⟩, mem_sdiff.2 ⟨h₂, hc'.2⟩⟩

omit [CompactSpace G.carrier] in
/-- The weight `χ_in - ζ_X` of the third bracket has its values in `[0, 1]` (Core,
`lem:wilson-tail`(3)). -/
theorem wilsonInnerWeight_sub_boxActionWeight_mem_Icc (p : Site C.size × Fin 4 × Fin 4) :
    (ℓ.wilsonInnerWeight X - ℓ.boxActionWeight X) p ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨sub_nonneg.2 (boxActionWeight_le_wilsonInnerWeight p),
    (sub_le_self _ (boxActionWeight_mem_Icc p).1).trans ?_⟩
  unfold wilsonInnerWeight
  split <;> norm_num

omit [CompactSpace G.carrier] in
/-- **The plaquettes of the third bracket** (Core, `lem:wilson-tail`(3)): where `χ_in - ζ_X` does
not vanish, `χ_in = 1`, and the plaquette is one of those which select the cubes. -/
theorem wilsonInnerWeight_eq_one_of_sub_boxActionWeight_ne_zero {p : Site C.size × Fin 4 × Fin 4}
    (hp : (ℓ.wilsonInnerWeight X - ℓ.boxActionWeight X) p ≠ 0) :
    ℓ.wilsonInnerWeight X p = 1 ∧ (p.2.1 < p.2.2 → p ∈ ℓ.wilsonBoxPlaquettes X) := by
  have hpos := (boxActionWeight_mem_Icc (ℓ := ℓ) (X := X) p).1
  have hlt := lt_of_le_of_ne (boxActionWeight_le_wilsonInnerWeight p) (Ne.symm (sub_ne_zero.1 hp))
  have h₁ : ℓ.wilsonInnerWeight X p = 1 := by
    unfold wilsonInnerWeight at hlt ⊢
    split_ifs at hlt ⊢
    · rfl
    · exact (hlt.not_ge hpos).elim
  exact ⟨h₁, fun h ↦ mem_filter.2 ⟨mem_plaquettesIn.2 ⟨h, fun z hz ↦ by_contra fun h' ↦
    one_ne_zero (h₁.symm.trans (wilsonInnerWeight_eq_zero_of_notMem hz h'))⟩,
    fun h' ↦ hp (sub_eq_zero.2 (h₁.trans h'.symm))⟩⟩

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

omit [CompactSpace G.carrier] in
/-- **The cells of `T^{(n)}` in the last domain of a minimal sequence** (Core,
`def:minimal-sequence`): the domain is a union of blocks of side `M_c a_n`. -/
theorem CubeGrid.IsUnion.inter_minimalSeq_Ω {eMc M₁ : ℕ}
    {he : eMc ≤ C.mT} {hn : n ≤ C.k} {A B : Finset (Site C.size)} (hA : (C.cells n hn).IsUnion A) :
    (C.cells n hn).IsUnion (A ∩ (minimalSeq C.toScales eMc M₁ B he n hn).Ω n) := by
  rw [minimalSeq_Ω_of_le le_rfl]
  exact hA.inter ((isUnion_minimalDomain (Nat.add_le_add he hn)).of_dvd
    (Scales.grid_side_dvd _ _ (by omega)))

omit [CompactSpace G.carrier] in
/-- **The bonds in the last domain** (Core, `eq:layers`, `def:determining-set`): if `Ω_{n+1} = ∅`,
every bond of `T^{(n)}` in `Ω_n` is a bond of the layer `n`. -/
theorem DomainSeq.mem_layerBonds_of_mem_bondsWithin_Ω {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    {D : DomainSeq S e he R} (hD : D.Ω (n + 1) = ∅) {hn : n ≤ S.k} {c : Fin 4 × Site (S.cellNum n)}
    (hc : c ∈ S.bondsWithin n hn (D.Ω n)) : c ∈ D.layerBonds n hn := by
  rw [DomainSeq.mem_layerBonds, hD]
  exact ⟨.inl (Scales.mem_bondsWithin.1 hc).1, by simp⟩

/-- **The references of two sequences at a bond of the top cells** (Core, `lem:wilson-tail`, "The
restriction"). If the last domains `Ω_n` of two sequences contain a union `A` of cells of `T^{(n)}`,
in which two data agree at the order `n`, then at every bond of a lower layer in `A` both straight
continuations are references, and they agree. -/
theorem DomainSeq.exists_isLayerReference_of_top (hr : G.IsLogRadius r) {e₁ e₂ R₁ R₂ : ℕ}
    {he₁ : e₁ ≤ C.mT} {he₂ : e₂ ≤ C.mT} {D₁ : DomainSeq C.toScales e₁ he₁ R₁}
    {D₂ : DomainSeq C.toScales e₂ he₂ R₂} (h₁ : D₁.Ω (n + 1) = ∅) (h₂ : D₂.Ω (n + 1) = ∅)
    {hn : n ≤ C.k} {A : Finset (Site C.size)} (hA : (C.cells n hn).IsUnion A) (hA₁ : A ⊆ D₁.Ω n)
    (hA₂ : A ⊆ D₂.Ω n) {V₁ V₂ : Data G C.toScales}
    (h : ∀ c ∈ C.bondsWithin n hn A, V₂ n c.1 c.2 = V₁ n c.1 c.2) {i : ℕ} {hi : i ≤ C.k}
    (hin : i ≤ n) {c : Fin 4 × Site (C.cellNum i)} (hc : c ∈ C.bondsWithin i hi A) {b : ℝ} :
    ∃ A₁ A₂, D₁.IsLayerReference hr V₁ hi c A₁ ∧ D₂.IsLayerReference hr V₂ hi c A₂ ∧
      bondDeviation A₂ A₁ c ≤ ENNReal.ofReal b := by
  refine ⟨_, _, .straight hn hin ?_, .straight hn hin ?_, ?_⟩
  · rw [h₁, sdiff_empty]
    exact Scales.bondsWithin_mono hA₁ hc
  · rw [h₂, sdiff_empty]
    exact Scales.bondsWithin_mono hA₂ hc
  · have he : EqOnBondsIn (n := C.cellNum n) ((C.cells n hn).pointsIn A) (V₂ n) (V₁ n) :=
      fun c hc ↦ h c (Scales.mem_bondsWithin_iff_mem_bondsIn.2 hc)
    have hec := Data.eqOnBondsUpTo_iff.1 (he.eqOnBondsUpTo_cubeData hr hA) i hi hin c
      (Scales.mem_bondsWithin_iff_mem_bondsIn.1 hc)
    change bondDeviation (cubeData C hr n hn (V₂ n) i) (cubeData C hr n hn (V₁ n) i) c ≤ _
    rw [bondDeviation_congr hec rfl, bondDeviation_self]
    exact zero_le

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
minimisers on `X` have arbitrary data `V` and `V'` which agree on the bonds of the sequence with no
end in the box. In `def:box-pair` and `def:wilson-part` they are the straight data of two top fields
which agree on the outer bonds (`Label.IsSmallOld.cubeData_eq_of_outerBonds`). The shell comparison
of `IsWilsonTailData` is automatic here where the data agree. The thresholds `C_s`,
`c_s` depend only on `K`, and `A` only on `K` and `Q`, before the lattice, shell width, fields and
smallness parameters are chosen. -/
theorem exists_norm_wilsonBox_sub_le [NeZero N] (hr : G.IsLogRadius r) (hG : G.LieInput)
    {L : ℕ} (K : MinimiserConstants G r L) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ Q : LocalisedBackgroundConstants, ∃ A : ℝ, 0 ≤ A ∧
    ∀ {eMc : ℕ} {Kd : BackgroundFieldNumbers}, K.IsMinimalOrbit hr hG →
      K.TwoMinimisersComparison hr hG eMc Kd Q →
    ∀ {C : CubeSystem} {he : eMc ≤ C.mT} {aStar b : ℝ},
      K.IsWilsonTailNumbers Q Kd C eMc K.M₁ Cs cs aStar b →
    ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx},
      ℓ.IsSmallOld P X → ∀ {V V' : Data G C.toScales},
      (∀ i (hi : i ≤ C.k), ∀ c ∈ (minimalSeq C.toScales eMc K.M₁
          ((C.pi n ℓ.ord_le).unionSites X) he n ℓ.ord_le).layerBonds i hi,
        c ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X) →
        c ∉ C.bondsMeeting i hi (ℓ.treatedBox P X) → V' i c.1 c.2 = V i c.1 c.2) →
      ℓ.IsWilsonTailData X hr hG aStar b
        (minimalSeq C.toScales eMc K.M₁ ((C.pi n ℓ.ord_le).unionSites X) he n ℓ.ord_le)
        (minimalSeq C.toScales eMc K.M₁ ((C.pi n ℓ.ord_le).unionSites X) he n ℓ.ord_le)
        ((C.pi n ℓ.ord_le).unionSites X) ((C.pi n ℓ.ord_le).unionSites X)
        V V' →
    ∀ {U U' : GField G C.size} {t t' : RetainedGauge.TransportRule},
      IsMinimal hr (minimalSeq C.toScales eMc K.M₁ ((C.pi n ℓ.ord_le).unionSites X) he n ℓ.ord_le)
        ((C.pi n ℓ.ord_le).unionSites X) hG K.a₀v V
        (restrict ((C.pi n ℓ.ord_le).unionSites X) U) →
      IsMinimal hr (minimalSeq C.toScales eMc K.M₁ ((C.pi n ℓ.ord_le).unionSites X) he n ℓ.ord_le)
        ((C.pi n ℓ.ord_le).unionSites X) hG K.a₀v V'
        (restrict ((C.pi n ℓ.ord_le).unionSites X) U') →
      (minimalSeq C.toScales eMc K.M₁ ((C.pi n ℓ.ord_le).unionSites X) he n ℓ.ord_le).IsAxialGaugeOn
        ((C.pi n ℓ.ord_le).unionSites X) (TransportRule.ofRetained C.toScales hr hG t) hr
        V (restrict ((C.pi n ℓ.ord_le).unionSites X) U) →
      (minimalSeq C.toScales eMc K.M₁ ((C.pi n ℓ.ord_le).unionSites X) he n ℓ.ord_le).IsAxialGaugeOn
        ((C.pi n ℓ.ord_le).unionSites X) (TransportRule.ofRetained C.toScales hr hG t') hr
        V' (restrict ((C.pi n ℓ.ord_le).unionSites X) U') →
    ∀ (j : Site C.size → ℕ), (∀ x, j x ≤ n) → ∀ g : ℝ,
      ‖((g ^ 2)⁻¹ : ℝ) * (plaquetteAction (ℓ.wilsonInnerWeight X - ℓ.boxActionWeight X) U.toConfig -
        plaquetteAction (ℓ.wilsonInnerWeight X - ℓ.boxActionWeight X) U'.toConfig)‖ ≤
        A * (g ^ 2)⁻¹ * ℓ.wilsonCount P X j * (aStar + b) ^ 2 *
          Real.exp (-(Q.δ₂ * C.M * C.R n / 8)) := by
  classical
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_abs_action_sub_le_of_restrict hr hG
  refine ⟨Cs, hCs, cs, hcs, fun Q ↦ ?_⟩
  obtain ⟨A, hA, hbr⟩ := exists_wilsonBracket_le K Q
  refine ⟨A, hA, ?_⟩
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
  have heq {i : ℕ} {hi : i ≤ C.k} {c : Fin 4 × Site (C.cellNum i)} (hc : c ∈ D.layerBonds i hi)
      (hz : c ∈ C.bondsWithin i hi Z) : V' i c.1 c.2 = V i c.1 c.2 :=
    hout i hi c hc (Scales.bondsWithin_mono hZ hz) (disjoint_right.1
      (Scales.disjoint_bondsMeeting_bondsWithin hX.disjoint_wilsonRegion_treatedBox.symm) hz)
  let w := ℓ.wilsonInnerWeight X - ℓ.boxActionWeight X
  let Pl := (ℓ.wilsonBoxPlaquettes X).filter fun p ↦ w p ≠ 0
  have hdist (p) (hp : p ∈ Pl) (z) (hz : z ∈ plaqCorners p.1 p.2.1 p.2.2) :=
    wilsonRegion_distance (heMc := he) hL' hM₂ hM₁ (mem_filter.1 hp).1
      ((wilsonInnerWeight_eq_one_of_sub_boxActionWeight_ne_zero (mem_filter.1 hp).2).1.trans_ne
        one_ne_zero) hz
  have hPl : Pl ⊆ plaquettesIn Z := fun p hp ↦ mem_plaquettesIn.2
    ⟨(mem_plaquettesIn.1 (mem_filter.1 (mem_filter.1 hp).1).1).1, fun z hz ↦ (hdist p hp z hz).1⟩
  have hle := H hK hcomp hnum.Cs_le hnum.aStar_nonneg hnum.two_mul_le_a₁v
    hnum.two_mul_B₃_mul_le hnum.operationClass hdata.nonneg hnum.le_aCirc hnum.le_radius
    Y' Y Y hS le_rfl le_rfl
    hD hD hΩ hΩ hZ hZ hdata.regular_left hdata.regular_right hU hU' hax hax' (fun i hi c hc hz ↦ ?_)
    hPl (w := w) (w₀ := 1) (fun p _ ↦ (wilsonInnerWeight_sub_boxActionWeight_mem_Icc p).1)
    (fun p _ ↦ (wilsonInnerWeight_sub_boxActionWeight_mem_Icc p).2) (j := fun _ ↦ n)
    (fun p hp z hz ↦ (hdist p hp z hz).2.1.ge)
    (d := (C.M : ℝ) * C.R n / 4) (fun p hp z hz i hi c hc hZc hne y hy ↦ ?_)
  · have cut (B : Config N C.size) :
        plaquetteAction (fun p ↦ if p ∈ Pl then w p else 0) B = plaquetteAction w B := by
      exact plaquetteAction_ite_of_mem (fun p hp hn ↦ mem_filter.2
        ⟨(wilsonInnerWeight_eq_one_of_sub_boxActionWeight_ne_zero hn).2 hp, hn⟩) B
    rw [cut, cut, mul_one] at hle
    exact (norm_inv_sq_mul_plaquetteAction_sub_le g hle).trans
      (hbr hnum.aStar_nonneg hdata.nonneg (by positivity)
        (hX.sum_le_wilsonCount (filter_subset _ _) hj) g)
  · rcases mem_layerBonds_or_top_wilsonBoxPlaquettes (ℓ := ℓ) (X := X) hL' hM₂ hM₁ hc with
      hcD | ⟨hin, ht⟩
    · refine ⟨_, _, .datum hcD, .datum hcD, ?_⟩
      rw [bondDeviation_congr (heq hcD hz) rfl, bondDeviation_self]
      exact zero_le
    -- a new bond reads both straight continuations on the same top cells
    have hcells : (C.cells n ℓ.ord_le).IsUnion Z :=
      (show (C.pi n ℓ.ord_le).IsUnion Z from CubeGrid.isUnion_unionSites _).of_dvd
        (C.cells_side_dvd_pi ℓ.ord_le)
    refine DomainSeq.exists_isLayerReference_of_top (A := Z ∩ D.Ω n) hr minimalSeq_Ω_succ
      minimalSeq_Ω_succ hcells.inter_minimalSeq_Ω inter_subset_right inter_subset_right
      (fun c h ↦ heq (DomainSeq.mem_layerBonds_of_mem_bondsWithin_Ω minimalSeq_Ω_succ
        (Scales.bondsWithin_mono inter_subset_right h))
          (Scales.bondsWithin_mono inter_subset_left h)) hin.le ?_
    · rw [show D.Ω n = _ from minimalSeq_Ω_of_le le_rfl]
      obtain ⟨hl, hr⟩ := Scales.mem_bondsWithin.1 ht
      obtain ⟨hz₁, hz₂⟩ := Scales.mem_bondsWithin.1 hz
      exact Scales.mem_bondsWithin.2 ⟨mem_inter.2 ⟨hz₁, hl⟩, mem_inter.2 ⟨hz₂, hr⟩⟩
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
    exact hne ((key hU').trans ((heq hco hZc).trans (key hU).symm))

end MinimiserConstants

end CoreLean.WilsonLoop
