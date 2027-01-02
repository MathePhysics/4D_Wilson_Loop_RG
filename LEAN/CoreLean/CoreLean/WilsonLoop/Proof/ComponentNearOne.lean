module

public import CoreLean.WilsonLoop.Core.BoundaryBonds
public import CoreLean.WilsonLoop.Core.CentralBondClose
public import CoreLean.WilsonLoop.Core.FineDataAverages
public import CoreLean.WilsonLoop.Proof.RunData

/-!
# Reference measures of the components which charge the fields near `1`

The stages of an operation (Core, `lem:stage-coordinates`) have room at the fields of a component
whose data are near `1`.  Here we say that the reference measure `τ_X` of a component `X` of a term
(Core, `def:density`(iv)) charges these fields, however small the distance to `1` is, and prove that
a step of the construction keeps this.

The data cannot be near `1` everywhere.  A relic region `(Y, m)` has the density
`1 - χ_m(Y^{∼-6})` (Core, `def:r-operation`), which vanishes near `1`, so there the data of the
order `m` are only within a fixed `θ m` of `1`, and the averages of such data of a higher order have
no bound.  So `CoreTerm.NearOneOn` asks the distance `η`, which is as small as we like, at the bonds
whose blocks meet no relic region, and the distance `θ i` at the bonds of the layer `i`, which meet
no relic region of an order `< i`.

The measure of a component `X` of a new term of a step is the product of the measures `τ_Y` of the
components `Y ⊆ X` of the old term, of the Haar measures of the values of `V^{out}_n`, and of the
Lebesgue measures of the values of `A'^{out}` (the product form in the proof of Core
`lem:step-term`; `CoreTerm.stepTermComponentForm`).  The product of the sets of the fields near `1`
of these variables is not null, and at its fields the new data are near `1`: below `n` they are old
data, on the layer `n` they are `V^{out}_n` or an old block field, and the new block field is an
average of the field of the layer `n`.

The tests and the weights of a term are in its integrand here, while the Core has them as densities
of the measures; only the density `κ_Y` of a relic region `Y`, with its test and the weight of its
box, is in `τ_Y`.  The sets of fields above concern the measures `τ_X` only, without the function
`weight` of a component form, which is `1` along a run.

## Main definitions

* `CoreTerm.NearOneOn`: the data and the block field of a component are near `1` at a field.
* `DensityTerm.ComponentForm.ChargesNearOne`: the reference measure of every component charges the
  fields near `1`.

## Main statements

* `exists_bondDeviation_stepAverage_one_le`: the average at a bond is near `1` if the field is near
  `1` in the blocks of the bond.
* `CoreTerm.nearOneOn_stepTermOfIntegrand`: the data of a new term of a step are near `1` if the
  old data and `V^{out}_n` are.
* `RunData.chargesNearOne_freshForm`: the step of a run keeps `ChargesNearOne`.

## References

* Core, `def:density`(iv), `def:history`, `def:step-operation`, `lem:step-term`,
  `lem:stage-coordinates`, `def:average`; the confined relic regions after `def:label`.
-/

@[expose] public section

open MeasureTheory Finset

open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N}

/-! ### The average of a field near `1` -/

/-- **The average at a bond is as near to `1` as we like if the field is near enough to `1` in the
blocks of the bond** (Core, `def:average`, `lem:average-domain`(i); the quantitative form is
`exists_norm_stepAverage_sub_one_le`). -/
theorem exists_bondDeviation_stepAverage_one_le [CompactSpace G.carrier] [NeZero N] {r : ℝ}
    (hr : G.IsLogRadius r) {S : Scales} {i : ℕ} (hi : i + 1 ≤ S.k) {t : ℝ≥0∞} (ht : 0 < t) :
    ∃ s : ℝ≥0∞, 0 < s ∧ ∀ (V : GField G (S.cellNum i)) (b : Fin 4 × Site (S.cellNum (i + 1))),
      (∀ d ∈ S.bondsWithin i (Nat.le_of_succ_le hi) (S.bondCells hi b), bondDeviation V 1 d ≤ s) →
        bondDeviation (stepAverage S hr i hi V) 1 b ≤ t := by
  obtain ⟨A, c, hA, hc, H⟩ := exists_norm_stepAverage_sub_one_le (G := G) hr
  obtain ⟨t', ht', htt'⟩ : ∃ t' : ℝ, 0 < t' ∧ ENNReal.ofReal t' ≤ t := by
    obtain ⟨u, hu, hut⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
    exact ⟨u, by exact_mod_cast hu, by simpa using hut.le⟩
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  -- the radius `δ`, for which the plaquettes are at most `β L⁻²` with `β = 4 L² δ`
  obtain ⟨δ, hδ, hδc, hδt⟩ : ∃ δ : ℝ, 0 < δ ∧ 4 * (S.L : ℝ) ^ 2 * δ ≤ c ∧
      A * (4 * (S.L : ℝ) ^ 2 * δ) + S.L * δ ≤ t' := by
    refine ⟨min (c / (4 * (S.L : ℝ) ^ 2)) (t' / (A * (4 * (S.L : ℝ) ^ 2) + S.L)), by positivity,
      ?_, ?_⟩
    · rw [← le_div_iff₀' (by positivity)]
      exact min_le_left _ _
    · rw [← mul_assoc, ← add_mul, ← le_div_iff₀' (by positivity)]
      exact min_le_right _ _
  refine ⟨ENNReal.ofReal δ, ENNReal.ofReal_pos.2 hδ, fun V b hV ↦ le_trans ?_ htt'⟩
  have hV' := fun d hd ↦ (bondDeviation_le_ofReal_iff_norm_sub_le hδ.le).1 (hV d hd)
  refine (bondDeviation_le_ofReal_iff_norm_sub_le ht'.le).2 ((H hi b V (by positivity) hδc
    (fun p hp ↦ ?_) hV').trans hδt)
  have hcorner {w : Site (S.cellNum i)} (hw : w ∈ plaqCorners p.1 p.2.1 p.2.2) :
      (S.cells i (Nat.le_of_succ_le hi)).centre w ∈ S.bondCells hi b := by
    refine hp ?_
    simp only [plaqCorners, mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    exacts [mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _),
      mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)),
      mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))]
  refine (plaqDev_le_add_four_mul (V := 1) fun σ w hw hw' ↦
    hV' (σ, w) (Scales.mem_bondsWithin.2 ⟨hcorner hw, hcorner hw'⟩)).trans_eq ?_
  rw [plaqDev_one]
  field_simp
  simp

/-- **Haar measure charges the elements of `G` near the value of a field `W` at a bond** (Core,
`def:density`(iv): the fields `V^{out}_n` of a step are Haar distributed), at the distance of the
deviation at the bond. -/
theorem haar_setOf_bondDeviation_const_le_ne_zero [CompactSpace G.carrier] {m : ℕ}
    (W : GField G m) (b : Fin 4 × Site m) {s : ℝ≥0∞} (hs : 0 < s) :
    haar G {g | bondDeviation (fun _ _ ↦ g : GField G m) W b ≤ s} ≠ 0 := by
  have : (haar G).IsOpenPosMeasure := inferInstanceAs (Measure.haarMeasure ⊤).IsOpenPosMeasure
  have hpair : Continuous fun g : G.carrier ↦ ((fun _ _ ↦ g : GField G m), W) := by
    fun_prop
  have hcont := (continuous_bondDeviation (G := G) b).comp hpair
  refine mt (measure_mono_null fun g hg ↦ le_of_lt hg)
    ((isOpen_Iio.preimage hcont).measure_ne_zero (haar G) ⟨W b.1 b.2, ?_⟩)
  exact ((bondDeviation_congr rfl rfl).trans (bondDeviation_self W b)).trans_lt hs

/-! ### The relic regions of a smaller order are far from a domain -/

/-- **The blocks of a bond of `T^{(i)}` with an end in `Ω_i` meet no relic region of an order
`< i`** (Core, the confined relic regions after `def:label`): these are at a distance of at least
`M R_i a_i ≥ 2 a_i` from `Ω_i`, and two points of the blocks are within `2 a_i` of each other. -/
theorem Label.ConfinedRelics.disjoint_bondCells {n : ℕ} {ℓ : Label C n} (h : ℓ.ConfinedRelics)
    {i : ℕ} (hi : i ≤ n) {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ C.bondsMeeting i (hi.trans ℓ.ord_le) (ℓ.Ω i)) {q : ℕ × Finset (Site C.size)}
    (hq : q ∈ ℓ.relics) (hqi : q.1 < i) :
    Disjoint (C.bondCells (hi.trans ℓ.ord_le) b) q.2 := by
  refine disjoint_left.2 fun z hz hzq ↦ ?_
  have hM : 2 * C.L ^ i ≤ C.M * C.R i * C.L ^ i := by
    refine Nat.mul_le_mul_right _ ((?_ : 2 ≤ C.M).trans
      (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _)))
    exact (by have := C.three_le_L; omega : 2 ≤ C.L).trans
      (Nat.le_self_pow (by have := C.eM₂_add_two_le; omega) _)
  have hfar := h.2 q hq i hqi hi
  have hzΩ : z ∉ ℓ.Ω i := disjoint_right.1 (hfar.disjoint (C.one_le_M_mul_R_mul_pow i)) hzq
  have key {x : Site C.size} (hx : x ∈ C.bondCells (hi.trans ℓ.ord_le) b) : x ∉ ℓ.Ω i :=
    hfar.notMem_of_dinf_le hzq hzΩ ((Scales.dinf_le_two_mul_of_mem_bondCells hx hz).trans hM)
  exact (Scales.mem_bondsMeeting.1 hb).elim (key (C.centre_mem_bondCells_left _ b))
    (key (C.centre_mem_bondCells_right _ b))

/-- **The blocks of a bond of the block field of a component `X` of `Z_{n+1}` lie in `X` off
`Ω_{n+1}`** (Core, `def:density`(iv) for the new term of `lem:step-term`): the bond has both ends
there, and the set is a union of blocks. -/
theorem Label.bondCells_subset_of_mem_componentBonds_step {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
    (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) {X : Finset (C.pi (n + 1) hk).Idx}
    (hX : X ∈ (ℓ.step σ hLR).largeComponents) {b : Fin 4 × Site (C.cellNum (n + 1))}
    (hb : b ∈ (ℓ.step σ hLR).componentBonds X) :
    C.bondCells hk b ⊆
      (C.pi (n + 1) hk).unionSites X \ (C.r (n + 1) hk).unionSites σ.region := by
  obtain ⟨hbX, hbh⟩ := Label.mem_componentBonds.1 hb
  rw [haarBonds_eq_innerBonds _ (relicsAt_step σ hLR)] at hbh
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1
    (mem_bondsWithin_unionSites_of_mem_largeComponents le_rfl hX
      (mem_bondsWithin_Z_of_notMem_bondsMeeting_Ω _ hbh) hbX)
  rw [innerBonds, step_Ω_succ, Scales.mem_bondsMeeting, not_or] at hbh
  exact C.bondCells_subset hk
    (((CubeGrid.isUnion_unionSites X).of_dvd (C.grid_side_dvd _ _ (by omega))).sdiff
      ((CubeGrid.isUnion_unionSites _).of_dvd (C.grid_side_dvd _ _ (by omega))))
    (mem_sdiff.2 ⟨h₁, hbh.1⟩) (mem_sdiff.2 ⟨h₂, hbh.2⟩)

/-! ### Fields of a component near `1` -/

namespace CoreTerm

variable {n : ℕ}

/-- **The data and the block field of a component `X` of a term are near `1` at the field `y`**
(Core, `def:density`(iv), `def:history`).  At the bonds whose blocks meet no relic region they are
within `η` of `1`.  On the layers `i < n` the data are within `θ i` of `1`, and the block field is
within `θ n` of `1` at the bonds whose blocks meet relic regions of the order `n` only.  At the
other bonds the data are averages of data in a relic region, and nothing is asked. -/
structure NearOneOn (t : CoreTerm C G n) (X : Finset (C.pi n t.label.ord_le).Idx) (θ : ℕ → ℝ≥0∞)
    (η : ℝ≥0∞) (y : t.Field) : Prop where
  /-- The data of the layer `i` are within `θ i` of `1`. -/
  data_le_of_mem_layerBonds : ∀ i (hi : i ≤ C.k), i < n → ∀ b : Fin 4 × Site (C.cellNum i),
    (⟨i, b⟩ : C.toScales.Bond) ∈ t.label.dataBonds X → b ∈ t.label.toDomainSeq.layerBonds i hi →
      bondDeviation (t.data y i) 1 b ≤ θ i
  /-- Off the relic regions the data are within `η` of `1`. -/
  data_le : ∀ i (hi : i ≤ C.k), i < n → ∀ b : Fin 4 × Site (C.cellNum i),
    (⟨i, b⟩ : C.toScales.Bond) ∈ t.label.dataBonds X →
      (∀ q ∈ t.label.relics, Disjoint (C.bondCells hi b) q.2) →
        bondDeviation (t.data y i) 1 b ≤ η
  /-- Off the relic regions of the orders `< n` the block field is within `θ n` of `1`. -/
  toBlock_le_of_lt : ∀ b ∈ t.componentBonds X,
    (∀ q ∈ t.label.relics, q.1 < n → Disjoint (C.bondCells t.label.ord_le b) q.2) →
      bondDeviation (t.toBlock y) 1 b ≤ θ n
  /-- Off the relic regions the block field is within `η` of `1`. -/
  toBlock_le : ∀ b ∈ t.componentBonds X,
    (∀ q ∈ t.label.relics, Disjoint (C.bondCells t.label.ord_le b) q.2) →
      bondDeviation (t.toBlock y) 1 b ≤ η

/-- Being near `1` is monotone in the distances. -/
theorem NearOneOn.mono {t : CoreTerm C G n} {X : Finset (C.pi n t.label.ord_le).Idx}
    {θ θ' : ℕ → ℝ≥0∞} {η η' : ℝ≥0∞} {y : t.Field} (h : t.NearOneOn X θ η y)
    (hθ : ∀ i ≤ n, θ i ≤ θ' i) (hη : η ≤ η') : t.NearOneOn X θ' η' y where
  data_le_of_mem_layerBonds i hi hin b hb hbl :=
    (h.data_le_of_mem_layerBonds i hi hin b hb hbl).trans (hθ i hin.le)
  data_le i hi hin b hb hq := (h.data_le i hi hin b hb hq).trans hη
  toBlock_le_of_lt b hb hq := (h.toBlock_le_of_lt b hb hq).trans (hθ n le_rfl)
  toBlock_le b hb hq := (h.toBlock_le b hb hq).trans hη

end CoreTerm

namespace DensityTerm.ComponentForm

variable [CompactSpace G.carrier] {n : ℕ} {t : CoreTerm C G n}

/-- **The reference measure of every component charges the fields near `1`** (Core,
`def:density`(iv)): for every component `X` and every `η > 0`, the fields of `X` at which the data
and the block field of `X` are near `1` (`CoreTerm.NearOneOn`), whatever the other fields of the
term are, are not a null set of `τ_X`. -/
def ChargesNearOne (f : t.ComponentForm) (θ : ℕ → ℝ≥0∞) : Prop :=
  ∀ (X : t.label.largeComponents) (η : ℝ≥0∞), 0 < η →
    f.τ X {φ | ∀ y : t.Field, (f.split y).2 X = φ → t.NearOneOn X θ η y} ≠ 0

variable {f : t.ComponentForm} {θ : ℕ → ℝ≥0∞}

/-- The property is monotone in the distances on the layers. -/
theorem ChargesNearOne.mono (h : f.ChargesNearOne θ) {θ' : ℕ → ℝ≥0∞} (hθ : ∀ i ≤ n, θ i ≤ θ' i) :
    f.ChargesNearOne θ' := fun X η hη ↦
  mt (measure_mono_null fun _ hφ y hy ↦ (hφ y hy).mono hθ le_rfl) (h X η hη)

/-- A further factor in the integrand changes neither the fields, nor their measures, nor the
data. -/
theorem ChargesNearOne.mulIntegrand (h : f.ChargesNearOne θ) (W : t.Field → ℂ)
    (hW : Measurable W) : (f.mulIntegrand W hW).ChargesNearOne θ := fun X η hη ↦
  mt (measure_mono_null fun _ hφ y hy ↦ ⟨(hφ y hy).1, (hφ y hy).2, (hφ y hy).3, (hφ y hy).4⟩)
    (h X η hη)

/-- Recording other fluctuation fields changes neither the fields, nor their measures, nor the
data. -/
theorem ChargesNearOne.withFluct (h : f.ChargesNearOne θ) {A : t.Field → ScaleForms N C.size}
    (hA : Measurable A) : ChargesNearOne (t := t.withFluct A hA) f θ := fun X η hη ↦
  mt (measure_mono_null fun _ hφ y hy ↦ ⟨(hφ y hy).1, (hφ y hy).2, (hφ y hy).3, (hφ y hy).4⟩)
    (h X η hη)

/-- At the order `0` there are no components. -/
theorem chargesNearOne_of_ord_eq_zero {t : CoreTerm C G 0} (f : t.ComponentForm)
    (θ : ℕ → ℝ≥0∞) : f.ChargesNearOne θ := fun X ↦
  have : IsEmpty t.label.largeComponents :=
    Finset.isEmpty_coe_sort.2 (Label.largeComponents_eq_empty_of_Z_eq_empty t.label.Z_zero)
  isEmptyElim X

end DensityTerm.ComponentForm

/-! ### The step of a term -/

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable [CompactSpace G.carrier] [NeZero N] {n : ℕ} {t : CoreTerm C G n}
  {c : DensityConstants C G} {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {hk : n < C.k} {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk}
  {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx}
  {Λ : Finset (C.r (n + 1) hk).Idx}

variable (c T Ω R Λ) in
/-- **A bond which meets `Z_n` and a component `X` of `Z_{n+1}` meets a component of `Z_n` whose
fields belong to `X`** (Core, `def:density`(iv); `stepVarComponent`). -/
theorem exists_stepVarComponent_inl_eq {j : ℕ} (hj : j ≤ n) {b : Fin 4 × Site (C.cellNum j)}
    (hbZ : b ∈ C.bondsMeeting j (hj.trans t.label.ord_le) (t.label.Z n))
    (X : (t.label.step (.ofCascade Ω R Λ) T.hLR).largeComponents)
    (hbX : b ∈ C.bondsMeeting j (hj.trans hk.le) ((C.pi (n + 1) hk).unionSites X.1)) :
    ∃ Y : t.label.largeComponents, t.stepVarComponent c T Ω R Λ (.inl Y) = X ∧
      b ∈ C.bondsMeeting j (hj.trans t.label.ord_le) ((C.pi n t.label.ord_le).unionSites Y.1) := by
  obtain ⟨Y, hY, hbY⟩ := Label.exists_mem_largeComponents_of_mem_bondsMeeting_Z hbZ
  have hX' := t.stepVarComponent_inl_mem_largeComponents c T Ω R Λ ⟨Y, hY⟩
  exact ⟨⟨Y, hY⟩, Label.eq_of_mem_bondsMeeting_largeComponents (hj.trans n.le_succ) hX' X.2
    (Scales.bondsMeeting_mono ((t.stepVarComponent_inl_eq_iff c T Ω R Λ hX').1 rfl) hbY) hbX, hbY⟩

variable (c T Ω R Λ) in
/-- **Below the layer `n` a bond of the data of a component `X` of `Z_{n+1}` is a bond of the data
of a component of `Z_n` whose fields belong to `X`** (Core, `def:density`(iv), `lem:step-term`). -/
theorem exists_mem_dataBonds_of_mem_dataBonds_step {i : ℕ} (hin : i < n)
    {b : Fin 4 × Site (C.cellNum i)}
    {X : (t.label.step (.ofCascade Ω R Λ) T.hLR).largeComponents}
    (hb : (⟨i, b⟩ : C.toScales.Bond) ∈ (t.label.step (.ofCascade Ω R Λ) T.hLR).dataBonds X.1) :
    ∃ Y : t.label.largeComponents, t.stepVarComponent c T Ω R Λ (.inl Y) = X ∧
      (⟨i, b⟩ : C.toScales.Bond) ∈ t.label.dataBonds Y.1 := by
  obtain ⟨hb₁, hb₂⟩ := Label.mem_dataBonds.1 hb
  obtain ⟨hi, -, hbX⟩ := Scales.mem_bondsUpTo_iff_mem_bondsWithin.1 hb₁
  have hbΩ := hb₂ hi
  rw [Label.step_Ω_of_ne _ _ (by simp only; omega)] at hbΩ
  have hbZ := Scales.bondsWithin_mono (t.label.Z_mono (Nat.succ_le_of_lt hin))
    (Label.mem_bondsWithin_Z_of_notMem_bondsMeeting_Ω (i + 1) hbΩ)
  obtain ⟨Y, hYX, hbY⟩ := exists_stepVarComponent_inl_eq c T Ω R Λ hin.le
    (Scales.bondsWithin_subset_bondsMeeting _ hbZ) X (Scales.bondsWithin_subset_bondsMeeting _ hbX)
  exact ⟨Y, hYX, Label.mk_mem_dataBonds hin.le
    (Label.mem_bondsWithin_unionSites_of_mem_largeComponents hin.le Y.2 hbZ hbY) hbΩ⟩

variable (c T Ω R Λ) in
/-- **A bond of the layer `n` of the data of a component `X` of `Z_{n+1}` meets `X` and has no end
in `Ω_{n+1}`** (Core, `def:density`(iv), `def:step-operation`). -/
theorem mem_bondsMeeting_of_mem_dataBonds_step {b : Fin 4 × Site (C.cellNum n)}
    {X : Finset (C.pi (n + 1) hk).Idx}
    (hb : (⟨n, b⟩ : C.toScales.Bond) ∈ (t.label.step (.ofCascade Ω R Λ) T.hLR).dataBonds X) :
    b ∈ C.bondsMeeting n hk.le ((C.pi (n + 1) hk).unionSites X) ∧ b ∉ C.stepBonds hk Ω := by
  obtain ⟨hb₁, hb₂⟩ := Label.mem_dataBonds.1 hb
  obtain ⟨hi, -, hbX⟩ := Scales.mem_bondsUpTo_iff_mem_bondsWithin.1 hb₁
  have hbΩ := hb₂ hi
  rw [Label.step_Ω_succ] at hbΩ
  exact ⟨Scales.bondsWithin_subset_bondsMeeting _ hbX, hbΩ⟩

section Data

variable {θ : ℕ → ℝ≥0∞} {η : ℝ≥0∞} {y : t.stepTermField c f T Ω R Λ}
  {X : (t.label.step (.ofCascade Ω R Λ) T.hLR).largeComponents}

/-- **The field of the layer `n` of a new term at a bond of a component `X` of `Z_{n+1}` with no end
in `Ω_{n+1}`** (Core, `lem:step-term`) is within `a` of `1` if the values of `V^{out}_n` in `X` are
and the old block field on the bonds of the components of `Z_n` in `X` is: it is one of the two. -/
theorem bondDeviation_stepTermOutField_le {a : ℝ≥0∞} {d : Fin 4 × Site (C.cellNum n)}
    (hdX : d ∈ C.bondsMeeting n hk.le ((C.pi (n + 1) hk).unionSites X.1))
    (hdΩ : d ∉ C.stepBonds hk Ω)
    (hout : ∀ b : t.label.stepOutBonds Ω, t.stepVarComponent c T Ω R Λ (.inr (.inl b)) = X →
      bondDeviation (stepTermOutField y) 1 b.1 ≤ a)
    (hold : ∀ Y : t.label.largeComponents, t.stepVarComponent c T Ω R Λ (.inl Y) = X →
      d ∈ t.componentBonds Y → bondDeviation (t.toBlock (t.stepTermBase c f T Ω R Λ y)) 1 d ≤ a) :
    bondDeviation (stepTermOutField y) 1 d ≤ a := by
  by_cases hdo : d ∈ t.label.stepOutBonds Ω
  · exact hout ⟨d, hdo⟩ ((t.stepVarComponent_inr_inl_eq_iff c T Ω R Λ X.2).2 hdX)
  · have hdh : d ∉ t.label.haarBonds := fun h ↦ hdo ((Label.mem_stepOutBonds _).2 ⟨h, hdΩ⟩)
    obtain ⟨Y, hYX, hdY⟩ := exists_stepVarComponent_inl_eq c T Ω R Λ le_rfl
      (Label.mem_bondsMeeting_Z_of_notMem_haarBonds hdh) X hdX
    refine (bondDeviation_congr ?_ rfl).trans_le (hold Y hYX (mem_sdiff.2 ⟨hdY, hdh⟩))
    rw [stepTermBase, toBlock_fibrePoint]
    exact (GField.glue_of_notMem hdo).trans (GField.glue_of_notMem hdh).symm

variable (hΛ : (Label.StepChoice.ofCascade Ω R Λ).newΛ ⊆ Λ)
  (hT : T.HasReferenceFamilies) (F : t.stepTermField c f T Ω R Λ → ℂ) (hF : Measurable F)
  (w : t.stepTermField c f T Ω R Λ → ℝ≥0) (hw : Measurable w)

include hΛ in
/-- **The data of a new term of a step are near `1`** (Core, `def:step-operation`, `lem:step-term`)
in a component `X` of `Z_{n+1}` if, for a distance `s`, the old data are near `1` in the components
of `Z_n` in `X` and the values of `V^{out}_n` in `X` are within `s` of `1`, and if the average of a
field within `s` of `1` is within `η` and `θ (n + 1)` of `1`. -/
theorem nearOneOn_stepTermOfIntegrand (hℓ : t.label.ConfinedRelics) {s : ℝ≥0∞} (hsη : s ≤ η)
    (hsθ : s ≤ θ n)
    (havg : ∀ (V : GField G (C.cellNum n)) (b : Fin 4 × Site (C.cellNum (n + 1))),
      (∀ d ∈ C.bondsWithin n hk.le (C.bondCells hk b), bondDeviation V 1 d ≤ s) →
        bondDeviation (stepAverage C.toScales c.historyTests.cubeTest.hr n hk V) 1 b ≤
          min η (θ (n + 1)))
    (hold : ∀ Y : t.label.largeComponents, t.stepVarComponent c T Ω R Λ (.inl Y) = X →
      t.NearOneOn Y θ s (t.stepTermBase c f T Ω R Λ y))
    (hout : ∀ b : t.label.stepOutBonds Ω, t.stepVarComponent c T Ω R Λ (.inr (.inl b)) = X →
      bondDeviation (stepTermOutField y) 1 b.1 ≤ s) :
    (t.stepTermOfIntegrand c f T hT Ω R Λ F hF w hw).NearOneOn X θ η y := by
  -- the field of the layer `n`, off the relic regions and on the layer
  have htop {d : Fin 4 × Site (C.cellNum n)}
      (hdX : d ∈ C.bondsMeeting n hk.le ((C.pi (n + 1) hk).unionSites X.1))
      (hdΩ : d ∉ C.stepBonds hk Ω)
      (hq : ∀ q ∈ t.label.relics, Disjoint (C.bondCells hk.le d) q.2) :
      bondDeviation (stepTermOutField y) 1 d ≤ s :=
    bondDeviation_stepTermOutField_le hdX hdΩ hout fun Y hY hd ↦ (hold Y hY).toBlock_le d hd hq
  have hlayer {d : Fin 4 × Site (C.cellNum n)}
      (hdX : d ∈ C.bondsMeeting n hk.le ((C.pi (n + 1) hk).unionSites X.1))
      (hdΩ : d ∉ C.stepBonds hk Ω) (hd : d ∈ t.label.innerBonds) :
      bondDeviation (stepTermOutField y) 1 d ≤ θ n :=
    bondDeviation_stepTermOutField_le hdX hdΩ (fun b hb ↦ (hout b hb).trans hsθ) fun Y hY hdY ↦
      (hold Y hY).toBlock_le_of_lt d hdY fun q hq hqn ↦ hℓ.disjoint_bondCells le_rfl hd hq hqn
  -- the new block field is an average of the field of the layer `n`
  have hblock {b : Fin 4 × Site (C.cellNum (n + 1))}
      (hb : b ∈ (t.label.step (.ofCascade Ω R Λ) T.hLR).componentBonds X.1)
      (hq : ∀ q ∈ t.label.relics, Disjoint (C.bondCells hk b) q.2) :
      bondDeviation (t.stepTermToBlock c f T Ω R Λ y) 1 b ≤ min η (θ (n + 1)) := by
    obtain ⟨hbX, hbh⟩ := Label.mem_componentBonds.1 hb
    have hcells := Label.bondCells_subset_of_mem_componentBonds_step _ T.hLR X.2 hb
    refine (bondDeviation_congr ?_ rfl).trans_le (havg (stepTermOutField y) b fun d hd ↦ ?_)
    · rw [stepTermToBlock_eq_glue t c f T hΛ, GField.glue_of_notMem hbh, stepTermRest_stepTermSplit]
    · obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hd
      refine htop (Scales.mem_bondsMeeting.2 (.inl (mem_sdiff.1 (hcells h₁)).1))
        (fun h ↦ (Scales.mem_bondsMeeting.1 h).elim (mem_sdiff.1 (hcells h₁)).2
          (mem_sdiff.1 (hcells h₂)).2) fun q hq' ↦ (hq q hq').mono_left ?_
      exact C.bondCells_subset hk.le ((C.isUnion_bondCells hk b).of_dvd
        (C.grid_side_dvd _ _ (by omega))) h₁ h₂
  refine ⟨fun i hi hin b hb hbl ↦ ?_, fun i hi hin b hb hq ↦ ?_, fun b hb hq ↦ ?_, fun b hb hq ↦ ?_⟩
  · change bondDeviation (t.stepTermData c f T Ω R Λ y i) 1 b ≤ θ i
    rcases Nat.lt_succ_iff_lt_or_eq.1 hin with hin | rfl
    · obtain ⟨Y, hYX, hbY⟩ :=
        exists_mem_dataBonds_of_mem_dataBonds_step c T Ω R Λ hin hb
      rw [stepTermData, stepNewData, Data.withStep_of_lt hin]
      refine (hold Y hYX).data_le_of_mem_layerBonds i hi hin b hbY ?_
      rw [DomainSeq.layerBonds_eq_sdiff] at hbl ⊢
      change b ∈ C.bondsMeeting i hi ((t.label.step _ T.hLR).Ω i) \
        C.bondsMeeting i hi ((t.label.step _ T.hLR).Ω (i + 1)) at hbl
      rwa [Label.step_Ω_of_ne _ _ (by omega), Label.step_Ω_of_ne _ _ (by omega)] at hbl
    · rw [stepTermData, stepNewData, Data.withStep_self]
      rw [DomainSeq.layerBonds_eq_sdiff] at hbl
      have hbi := (mem_sdiff.1 hbl).1
      change b ∈ C.bondsMeeting i hi ((t.label.step _ T.hLR).Ω i) at hbi
      rw [Label.step_Ω_of_ne _ _ (by omega)] at hbi
      obtain ⟨hbX, hbΩ⟩ := mem_bondsMeeting_of_mem_dataBonds_step c T Ω R Λ hb
      exact hlayer hbX hbΩ hbi
  · change bondDeviation (t.stepTermData c f T Ω R Λ y i) 1 b ≤ η
    rcases Nat.lt_succ_iff_lt_or_eq.1 hin with hin | rfl
    · obtain ⟨Y, hYX, hbY⟩ :=
        exists_mem_dataBonds_of_mem_dataBonds_step c T Ω R Λ hin hb
      rw [stepTermData, stepNewData, Data.withStep_of_lt hin]
      exact ((hold Y hYX).data_le i hi hin b hbY hq).trans hsη
    · rw [stepTermData, stepNewData, Data.withStep_self]
      obtain ⟨hbX, hbΩ⟩ := mem_bondsMeeting_of_mem_dataBonds_step c T Ω R Λ hb
      exact (htop hbX hbΩ hq).trans hsη
  · exact (hblock hb fun q hq' ↦ hq q hq' (Nat.lt_succ_of_le (t.label.relic_scale q hq').2)).trans
      (min_le_right _ _)
  · exact (hblock hb hq).trans (min_le_left _ _)

end Data

/-! ### The measure of a component of a new term -/

variable (c f Ω R Λ) in
/-- **The values near `1` of a variable of a new term of a step** (Core, `def:step-operation`): the
fields of a component `Y` of `Z_n` at which the old data are near `1`, the values of `V^{out}_n`
within `s` of `1`, and every value of `A'^{out}`. -/
def stepVarNearOne (θ : ℕ → ℝ≥0∞) (s : ℝ≥0∞) : ∀ i, Set (t.StepVar c f Ω R Λ i)
  | .inl Y => {φ | ∀ x : t.Field, (f.split x).2 Y = φ → t.NearOneOn Y θ s x}
  | .inr (.inl b) => {g | bondDeviation (fun _ _ ↦ g) 1 b.1 ≤ s}
  | .inr (.inr _) => Set.univ

/-- **The values near `1` of a variable of a new term are not a null set**: for the old components
this is the hypothesis, and the Haar and the Lebesgue measures charge the open sets. -/
theorem stepVarMeasure_stepVarNearOne_ne_zero {θ : ℕ → ℝ≥0∞} (hf : f.ChargesNearOne θ) {s : ℝ≥0∞}
    (hs : 0 < s) : ∀ i, t.stepVarMeasure c f Ω R Λ i (stepVarNearOne c f Ω R Λ θ s i) ≠ 0
  | .inl Y => hf Y s hs
  | .inr (.inl b) => haar_setOf_bondDeviation_const_le_ne_zero 1 b.1 hs
  | .inr (.inr _) => Measure.measure_univ_ne_zero.2
      (NeZero.ne (volume : Measure (GaugeGroup.LieSpace c.historyTests.cubeTest.hG)))

/-- **A step keeps the property that the measures of the components charge the fields near `1`**
(Core, `def:step-operation`, `def:density`(iv); the product form in the proof of `lem:step-term`),
for positive distances `θ` and confined relic regions, whatever the integrand of the new term is. -/
theorem chargesNearOne_stepTermComponentForm (hℓ : t.label.ConfinedRelics) {θ : ℕ → ℝ≥0∞}
    (hθ : ∀ i, 0 < θ i) (hf : f.ChargesNearOne θ)
    (hΛ : (Label.StepChoice.ofCascade Ω R Λ).newΛ ⊆ Λ) (hT : T.HasReferenceFamilies)
    (F : t.stepTermField c f T Ω R Λ → ℂ) (hF : Measurable F)
    (w : t.stepTermField c f T Ω R Λ → ℝ≥0) (hw : Measurable w) :
    (t.stepTermComponentForm c f T hΛ hT F hF w hw).ChargesNearOne θ := by
  intro X η hη
  obtain ⟨s, hs, havg⟩ := exists_bondDeviation_stepAverage_one_le c.historyTests.cubeTest.hr
    (S := C.toScales) hk (lt_min hη (hθ (n + 1)))
  have hs' : 0 < min s (min η (θ n)) := lt_min hs (lt_min hη (hθ n))
  have hprod : Measure.pi (fun i : {i // t.stepVarComponent c T Ω R Λ i = X} ↦
      t.stepVarMeasure c f Ω R Λ i)
      (Set.univ.pi fun i ↦ stepVarNearOne c f Ω R Λ θ (min s (min η (θ n))) i) ≠ 0 := by
    rw [Measure.pi_pi]
    exact Finset.prod_ne_zero_iff.2 fun i _ ↦ stepVarMeasure_stepVarNearOne_ne_zero hf hs' i.1
  refine mt (measure_mono_null fun φ hφ y hy ↦ ?_) hprod
  subst hy
  refine nearOneOn_stepTermOfIntegrand hΛ hT F hF w hw hℓ
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
    (fun V b hV ↦ havg V b fun d hd ↦ (hV d hd).trans (min_le_left _ _))
    (fun Y hY ↦ hφ ⟨.inl Y, hY⟩ trivial _ ?_) fun b hb ↦
      (bondDeviation_congr (GField.glue_of_mem b.2) rfl).trans_le (hφ ⟨.inr (.inl b), hb⟩ trivial)
  exact congrFun (congrArg Prod.snd (split_fibrePoint (stepTermFibre y) 1)) Y

end CoreTerm

/-! ### The step of a run -/

namespace Density

variable [CompactSpace G.carrier] [NeZero N] {n : ℕ} {ϱ : Density C G n} {c : DensityConstants C G}
  {hk : n < C.k} {θ : ℕ → ℝ≥0∞}

/-- **The measures of the components of the terms of `F T ϱ` charge the fields near `1`** (Core,
`def:step-operation`, `lem:step-term`), for optional step data, if those of the forms of the terms
of `ϱ` in the step data do. -/
theorem chargesNearOne_stepOptComponentForm (hℓ : ∀ i, (ϱ.term i).label.ConfinedRelics)
    (hθ : ∀ i, 0 < θ i) (a : ℝ) (σ : Option (ϱ.StepData c hk))
    (h : ∀ τ ∈ σ, ∀ i, (τ.componentForm i).ChargesNearOne θ)
    (i : ((ϱ.stepOpt σ).mulFactor a).Index) : (stepOptComponentForm a σ i).ChargesNearOne θ :=
  forall_stepOpt (p := fun σ i ↦ (stepOptComponentForm a σ i).ChargesNearOne θ)
    (fun τ hτ p ↦ DensityTerm.ComponentForm.ChargesNearOne.mulIntegrand
      (CoreTerm.chargesNearOne_stepTermComponentForm (hℓ p.1) hθ (h τ hτ p.1)
        p.2.newΛ_choice.le (τ.hasReferenceFamilies p.1) _ _ _ _) _
      (CoreTerm.measurable_historyFactor _ a)) i

end Density

namespace RunData

variable [CompactSpace G.carrier] [NeZero N] (𝔇 : RunData C G) {n : ℕ}

/-- **The step of a run keeps the property that the measures of the components charge the fields
near `1`** (Core, `def:density`(iv), `def:step-operation`, `lem:step-term`): if in the forms `f` of
the terms of `ϱ` they do, with positive distances `θ` on the layers, and the labels have confined
relic regions, then so they do in the forms of the terms of `F T ϱ`. -/
theorem chargesNearOne_freshForm {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm}
    (hℓ : ∀ i, (ϱ.term i).label.ConfinedRelics) {θ : ℕ → ℝ≥0∞} (hθ : ∀ i, 0 < θ i)
    (hf : ∀ i, (f i).ChargesNearOne θ) (hk : n < C.k) (a : ℝ) (i : (𝔇.fresh f hk a).Index) :
    (𝔇.freshForm f hk a i).ChargesNearOne θ :=
  DensityTerm.ComponentForm.ChargesNearOne.withFluct
    (Density.chargesNearOne_stepOptComponentForm hℓ hθ a (𝔇.stepData f hk)
      (fun _ hσ i ↦ 𝔇.componentForm_eq_of_mem_stepData hσ i ▸ hf i) i)
    (Density.measurable_stepOptFluct (𝔇.stepData f hk) i)

end RunData

end WilsonLoop

end CoreLean
