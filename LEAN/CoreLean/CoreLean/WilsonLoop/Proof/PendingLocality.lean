module

public import CoreLean.WilsonLoop.Core.RIntegratedHistory
public import CoreLean.WilsonLoop.Proof.LatticeRecord
public import CoreLean.WilsonLoop.Proof.PendingReading

/-!
# The pending family and the base point of the operation — [WL] `sec:old-regions`

Over one field `y` of a term of `𝐑ϱ` lie many fields `oldPoint y β` of the old term, which differ in
the components of the first class only (Core, the text after `lem:r-integrals`). A run reads the
pending variables of the relic regions at one of them, `basePoint y`, where the integrand may
vanish. This file shows that the choice does not matter: the pending family after the operation is
the same at all old fields over `y`.

The reason is the locality of what is recorded. A new relic region is a component of the second
class, and a bond which meets it meets no component of the first class. So the live data, the outer
fields and the pending values of the absorbed relic regions, which are recorded there, read no field
of the first class. A relic region which survives misses all treated components. An absorbed region
whose entry is kept lies in a relic region of the new label, hence off the first class.

## Main definitions

* `CubeSystem.IsIndexedRecord`: a record has entries at the indices `1, …, n` only.
* `DensityTerm.ComponentForm.PendingLocal`: the value of a pending family at a region reads the
  components which meet the bonds of `T^{(0)}` at this region only.
* `Label.RChoice.pendingFamily`: the pending family after an operation as a function of the data,
  the record and the pending family of the old term at one field.

## Main statements

* `Label.RChoice.notMem_bondsMeeting_firstRegion`: a bond which meets a part of `Z_n` off the first
  class does not meet the first class.
* `Label.RChoice.pendingFamily_of_not_subset_firstRegion` and
  `Label.RChoice.pendingFamily_of_subset_firstRegion`: the operation keeps the entry at a relic
  region of the old label, or at a region absorbed in one, unless it lies in the first class. There
  it makes the entry trivial.
* `ComponentForm.pendingFamily_apply_congr`: what the pending family after the operation reads at a
  region, for an old term with a local state and a local pending family.
* `ROperationData.toBlock_oldPoint_eq_basePoint` and `ROperationData.liveData_oldPoint_apply`: on
  the bonds which do not meet the first class the block field and the live data are the same at all
  old fields over a new one.
* `ROperationData.pendingFamily_oldPoint`: so is the pending family after the operation.

## Implementation notes

* No integrand occurs in the statements. In particular they hold at old fields where the integrand
  of the old term vanishes.
* `PendingLocal` is stated with the bonds of `T^{(0)}`, which have the sites of the region as ends
  and lie next to it. A long bond which meets the region can reach another component, so that
  agreement at the bonds of all scales would be a stronger hypothesis and the locality a weaker
  statement.
* `ROperationData.agreeAt_oldPoint_basePoint` asks that a bond miss all treated components. At a new
  relic region this fails, and the version here asks that it miss the first class only.

## References

* [WL] `sec:old-regions`.
* Core `def:label`, `def:density`(iv), `def:r-operation`, `lem:r-integrals` and the text after it,
  `thm:r-operation`(i), (v).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid Blocks

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N}

/-! ### Bonds off the first class -/

/-- **A bond of `T^{(j)}`, `j ≤ n`, which meets a part of `Z_n` off the first class does not meet
the first class** (Core `def:label`, `def:r-operation`), since a bond which meets a component of
`Z_n` meets no other part of `Z_n`. -/
theorem Label.RChoice.notMem_bondsMeeting_firstRegion {ℓ : Label C n} (ρ : ℓ.RChoice)
    {Y : Finset (Site C.size)} (hY : Y ⊆ ℓ.Z n) (hd : Disjoint Y ρ.firstRegion) {j : ℕ}
    (hj : j ≤ n) {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∈ C.bondsMeeting j (hj.trans ℓ.ord_le) Y) :
    b ∉ C.bondsMeeting j (hj.trans ℓ.ord_le) ρ.firstRegion := by
  intro hb'
  obtain ⟨X, hX, hbX⟩ : ∃ X ∈ ρ.first,
      b ∈ C.bondsMeeting j (hj.trans ℓ.ord_le) ((C.pi n ℓ.ord_le).unionSites X) := by
    rcases Scales.mem_bondsMeeting.1 hb' with h | h <;>
      obtain ⟨X, hX, h⟩ := ρ.mem_firstRegion.1 h
    exacts [⟨X, hX, Scales.mem_bondsMeeting.2 (.inl h)⟩,
      ⟨X, hX, Scales.mem_bondsMeeting.2 (.inr h)⟩]
  exact Label.not_disjoint_unionSites_of_mem_bondsMeeting hj (ρ.first_subset_largeComponents hX) hY
    hbX hb (hd.symm.mono_left fun _ hx ↦ ρ.mem_firstRegion.2 ⟨X, hX, hx⟩)

/-! ### Records with entries at the orders of a label -/

/-- **A record with entries at the indices `1, …, n` only** (Core `def:label`): the outer variables
of a label of order `n` have these indices. -/
def CubeSystem.IsIndexedRecord (C : CubeSystem) (n : ℕ) (A : ScaleForms N C.size) : Prop :=
  ∀ i, i = 0 ∨ n < i → A i = 0

/-- A record cut to the outer bonds of a label has entries at the indices `1, …, n` only (Core
`def:label`). -/
theorem Label.isIndexedRecord_outerFluct (ℓ : Label C n) (A : ScaleForms N C.size) :
    C.IsIndexedRecord n (ℓ.outerFluct A) := fun i hi ↦ funext fun μ ↦ funext fun x ↦
  Label.outerFluct_apply_of_not_isOuterBond (fun h ↦ by have := h.1; omega) A

/-- **Two lattice records agree on the fine bonds which meet `Y` if their outer variables agree on
the bonds of the lattices `T^{(j)}`, `j < n`, which meet `Y`** (Core `def:label`,
`lem:step-term`). -/
theorem CubeSystem.IsLatticeRecord.apply_eq_of_latticeForm {A A' : ScaleForms N C.size}
    (h : C.IsLatticeRecord n A) (h' : C.IsLatticeRecord n A') (hi : C.IsIndexedRecord n A)
    (hi' : C.IsIndexedRecord n A') (hn : n ≤ C.k) {Y : Finset (Site C.size)}
    (e : ∀ j (hj : j < n), ∀ b ∈ C.bondsMeeting j (hj.le.trans hn) Y,
      C.latticeForm A j b.1 b.2 = C.latticeForm A' j b.1 b.2)
    {i : ℕ} {μ : Fin 4} {x : Site C.size} (hx : x ∈ Y ∨ x + C.L ^ (i - 1) • unit _ μ ∈ Y) :
    A i μ x = A' i μ x := by
  by_cases h0 : i = 0 ∨ n < i
  · rw [hi i h0, hi' i h0]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero fun hz ↦ h0 (.inl hz)
  have hj : j < n := by omega
  have hk : j ≤ C.k := hj.le.trans hn
  by_cases hc : (C.cells j hk).centre ((C.cells j hk).cubeOf x) = x
  · have hend : (C.cells j hk).centre ((C.cells j hk).cubeOf x + unit _ μ) =
        x + C.L ^ (j + 1 - 1) • unit _ μ :=
      (centre_add_unit_eq (C.cells j hk) _ μ).trans (congrArg (· + C.L ^ j • unit _ μ) hc)
    have key := e j hj (μ, (C.cells j hk).cubeOf x) (Scales.mem_bondsMeeting.2
      (hx.imp (fun h ↦ hc.symm ▸ h) fun h ↦ hend.symm ▸ h))
    rwa [Scales.latticeForm_apply hk, Scales.latticeForm_apply hk, hc] at key
  · exact (h j hj hk μ x hc).trans (h' j hj hk μ x hc).symm

/-! ### The pending family after an operation -/

/-- The live data of a label of order `n` are trivial on the layers above `n` (Core
`def:density`(iv)). -/
theorem Label.liveData_apply_of_lt {ℓ : Label C n} (V : Data G C.toScales) {j : ℕ} (hj : n < j)
    (b : Fin 4 × Site (C.cellNum j)) : ℓ.liveData V j b.1 b.2 = 1 :=
  Label.liveData_apply_of_notMem (b := ⟨j, b⟩) V fun h ↦ hj.not_ge h.1

/-- Two values with the same data and the same outer fields on the bonds which meet `Y` have the
same cut to `Y` ([WL] `sec:old-regions`). -/
theorem PendingValue.cut_congr {Y : Finset (Site C.size)} {p q : PendingValue G C}
    (hd : ∀ j (hj : j ≤ C.k), ∀ b ∈ C.bondsMeeting j hj Y, p.1 j b.1 b.2 = q.1 j b.1 b.2)
    (ho : ∀ i μ x, x ∈ Y ∨ x + C.L ^ (i - 1) • unit _ μ ∈ Y → p.2 i μ x = q.2 i μ x) :
    p.cut Y = q.cut Y := by
  refine Prod.ext (funext fun j ↦ funext fun μ ↦ funext fun x ↦ ?_)
    (funext fun i ↦ funext fun μ ↦ funext fun x ↦ ?_)
  · by_cases hj : j ≤ C.k
    · by_cases hb : (μ, x) ∈ C.bondsMeeting j hj Y
      · rw [cut_data_of_mem _ hb, cut_data_of_mem _ hb]
        exact hd j hj _ hb
      · simp only [cut, dite_eq_left hj, ite_eq_right hb]
    · simp only [cut, dite_eq_right hj]
  · by_cases hx : x ∈ Y ∨ x + C.L ^ (i - 1) • unit _ μ ∈ Y
    · rw [cut_outer_of_mem _ hx, cut_outer_of_mem _ hx, ho i μ x hx]
    · simp only [cut, ite_eq_right hx]

/-- **What the update reads at a region `r`** (Core `thm:r-operation`(v), [WL] `sec:old-regions`).
The updated families agree at `r` if, for a surviving region of another order and for an absorbed
region, the old families agree at `r`, and for a region of the order `m` of the operation, the fresh
data and outer fields agree on the bonds which meet `r` and the old families agree at the regions
which `r` absorbs. -/
theorem pendingUpdateWithRelics_apply_congr {prior S : Finset (ℕ × Finset (Site C.size))}
    {m : ℕ} {now now' : PendingValue G C} {a a' : PendingFamily G C}
    {r : ℕ × Finset (Site C.size)} (hs : r ∈ S → r.1 ≠ m → a r = a' r)
    (ha : r ∉ S → IsAbsorbedIn S r → a r = a' r)
    (hd : r ∈ S → r.1 = m → ∀ j (hj : j ≤ C.k), ∀ b ∈ C.bondsMeeting j hj r.2,
      now.1 j b.1 b.2 = now'.1 j b.1 b.2)
    (ho : r ∈ S → r.1 = m → ∀ i μ x, x ∈ r.2 ∨ x + C.L ^ (i - 1) • unit _ μ ∈ r.2 →
      now.2 i μ x = now'.2 i μ x)
    (hq : r ∈ S → r.1 = m → ∀ q ∈ prior, q.2 ⊆ r.2 → a q = a' q) :
    pendingUpdateWithRelics prior S m now a r = pendingUpdateWithRelics prior S m now' a' r := by
  unfold pendingUpdateWithRelics pendingUpdate
  split_ifs with hr hm habs
  · refine PendingValue.cut_congr (hd hr hm) fun i μ x hx ↦ ?_
    dsimp only [PendingValue.mergeAbsorbedWith]
    split_ifs with h
    · rw [hq hr hm _ h.choose_spec.1 h.choose_spec.2.1]
    · exact ho hr hm i μ x hx
  · exact hs hr hm
  · exact ha hr habs
  · rfl

/-- **The pending family after the operation `ρ`** (Core `thm:r-operation`(v), [WL]
`sec:old-regions`) as a function of the data `V`, the record `B` and the pending family `a` of the
old term at one field. The run evaluates it at the base point of the operation
(`RunData.nextPending`). -/
def Label.RChoice.pendingFamily {ℓ : Label C n} (ρ : ℓ.RChoice) (hLR : 27 < C.L * C.R n)
    (V : Data G C.toScales) (B : ScaleForms N C.size) (a : PendingFamily G C) :
    PendingFamily G C :=
  pendingUpdateWithRelics ℓ.relics (ℓ.rLabel ρ hLR).relics n (ℓ.liveData V, B) a

/-- **A relic region of order `n` of the new label is a component of the second class** (Core
`def:r-operation`), if the relic regions of the old label have orders below `n`. -/
theorem Label.exists_mem_sdiff_first_of_mem_rLabel_relics {ℓ : Label C n} {ρ : ℓ.RChoice}
    {hLR : 27 < C.L * C.R n} (hrel : ∀ r ∈ ℓ.relics, r.1 < n) {r : ℕ × Finset (Site C.size)}
    (hr : r ∈ (ℓ.rLabel ρ hLR).relics) (hm : r.1 = n) :
    ∃ X ∈ ρ.treated \ ρ.first, r.2 = (C.pi n ℓ.ord_le).unionSites X := by
  rcases (Label.mem_rLabel_relics ρ hLR).1 hr with ⟨X, hX, rfl⟩ | ⟨hr, -⟩
  · exact ⟨X, hX, rfl⟩
  · exact absurd hm (hrel r hr).ne

/-- A relic region of the new label lies in `Z_n` of the old one, off the first class (Core
`def:r-operation`). -/
theorem Label.subset_Z_sdiff_firstRegion_of_mem_rLabel_relics {ℓ : Label C n} {ρ : ℓ.RChoice}
    {hLR : 27 < C.L * C.R n} {r : ℕ × Finset (Site C.size)}
    (hr : r ∈ (ℓ.rLabel ρ hLR).relics) : r.2 ⊆ ℓ.Z n \ ρ.firstRegion :=
  ((Label.relic_subset_Z _ hr).trans (Label.Z_mono _ (Label.relic_scale _ r hr).2)).trans
    (Label.rLabel_Z_self ρ hLR).subset

/-- **A relic region of the old label which does not lie in the first class is a relic region of the
new label or absorbed in one** (Core `def:r-operation`, `thm:r-operation`(v)): it misses the treated
components or lies in one of them. -/
theorem Label.mem_or_isAbsorbedIn_rLabel_relics {ℓ : Label C n} {ρ : ℓ.RChoice}
    {hLR : 27 < C.L * C.R n} {q : ℕ × Finset (Site C.size)} (hq : q ∈ ℓ.relics) (hn : q.1 < n)
    (hf : ¬ q.2 ⊆ ρ.firstRegion) :
    q ∈ (ℓ.rLabel ρ hLR).relics ∨ IsAbsorbedIn (ℓ.rLabel ρ hLR).relics q := by
  by_cases hZ : q.2 ⊆ ρ.region
  swap
  · exact .inl ((Label.mem_rLabel_relics ρ hLR).2 (.inr ⟨hq, hZ⟩))
  obtain ⟨x, hx, hxf⟩ := not_subset.1 hf
  obtain ⟨X, hX, hxX⟩ := ρ.mem_region.1 (hZ hx)
  have hqX := (ρ.subset_or_disjoint_unionSites (ℓ.relic_box q hq).isDinfPreconnected
    (hZ.trans ρ.region_subset_Z) hX).resolve_right fun h ↦ disjoint_left.1 h hx hxX
  have hX₁ : X ∉ ρ.first := fun h ↦ hxf (ρ.mem_firstRegion.2 ⟨X, h, hxX⟩)
  exact .inr ⟨_, (Label.mem_rLabel_relics ρ hLR).2
    (.inl ⟨X, mem_sdiff.2 ⟨hX, hX₁⟩, rfl⟩), hn, hqX⟩

/-- **The operation keeps the entry at a relic region of the old label, or at a region absorbed in
one, which does not lie in the first class** (Core `thm:r-operation`(v), [WL] `sec:old-regions`).
In particular the entry of a relic region absorbed by a component of the second class is kept, and
so are the entries which an earlier operation kept in this way. -/
theorem Label.RChoice.pendingFamily_of_not_subset_firstRegion {ℓ : Label C n} (ρ : ℓ.RChoice)
    (hLR : 27 < C.L * C.R n) (hrel : ∀ r ∈ ℓ.relics, r.1 < n) (V : Data G C.toScales)
    (B : ScaleForms N C.size) (a : PendingFamily G C) {q : ℕ × Finset (Site C.size)}
    (hq : q ∈ ℓ.relics ∨ IsAbsorbedIn ℓ.relics q) (hf : ¬ q.2 ⊆ ρ.firstRegion) :
    ρ.pendingFamily hLR V B a q = a q := by
  rcases hq with hq | hq
  · exact (Label.mem_or_isAbsorbedIn_rLabel_relics hq (hrel q hq) hf).elim
      (fun h ↦ pendingUpdate_of_mem_ne _ _ h (hrel q hq).ne)
      fun h ↦ pendingUpdate_of_isAbsorbedIn _ _ h (hrel q hq).ne
  · refine pendingUpdate_of_isAbsorbedIn _ _ (hq.trans fun r hr hqr ↦
      Label.mem_or_isAbsorbedIn_rLabel_relics hr (hrel r hr) fun h ↦ hf (hqr.trans h)) ?_
    obtain ⟨r, hr, hlt, -⟩ := hq
    exact (hlt.trans (hrel r hr)).ne

/-- **The operation makes the entry at a region in the first class trivial** (Core
`def:r-operation`, `thm:r-operation`(v)): it integrates the variables there. -/
theorem Label.RChoice.pendingFamily_of_subset_firstRegion {ℓ : Label C n} (ρ : ℓ.RChoice)
    (hLR : 27 < C.L * C.R n) (V : Data G C.toScales) (B : ScaleForms N C.size)
    (a : PendingFamily G C) {q : ℕ × Finset (Site C.size)} (hne : q.2.Nonempty)
    (hq : q.2 ⊆ ρ.firstRegion) : ρ.pendingFamily hLR V B a q = .trivial := by
  obtain ⟨x, hx⟩ := hne
  have key {r : ℕ × Finset (Site C.size)} (hr : r ∈ (ℓ.rLabel ρ hLR).relics) : ¬ q.2 ⊆ r.2 :=
    fun h ↦ (mem_sdiff.1 (Label.subset_Z_sdiff_firstRegion_of_mem_rLabel_relics hr (h hx))).2
      (hq hx)
  exact pendingUpdate_of_notMem_of_not_isAbsorbedIn _ _ _ (fun h ↦ key h subset_rfl)
    fun ⟨_, hr, _, hqr⟩ ↦ key hr hqr

variable [CompactSpace G.carrier]

namespace DensityTerm.ComponentForm

/-! ### Local pending families -/

/-- **A pending family which is local component by component** ([WL] `sec:old-regions`, Core
`def:density`(iv)): its value at a region `r` is the same at two fields of the term with the same
fields of the components which meet a bond of `T^{(0)}` at `r`. This is the counterpart of
`ComponentLocal` for the pending variables. -/
def PendingLocal {t : CoreTerm C G n} (f : t.ComponentForm) (A : t.Field → PendingFamily G C) :
    Prop :=
  ∀ (r : ℕ × Finset (Site C.size)) (x y : t.Field),
    (∀ b ∈ C.bondsMeeting 0 (Nat.zero_le _) r.2, f.AgreeAt x y (Nat.zero_le _) b) → A x r = A y r

/-- A local pending family reads the fields of the components only, not the block field on the Haar
distributed bonds ([WL] `sec:old-regions`, Core `def:density`(iv)). -/
theorem PendingLocal.eq_of_split_eq {t : CoreTerm C G n} {f : t.ComponentForm}
    {A : t.Field → PendingFamily G C} (h : f.PendingLocal A) {x y : t.Field}
    (hxy : (f.split x).2 = (f.split y).2) : A x = A y :=
  funext fun r ↦ h r x y fun _ _ X _ ↦ congrFun hxy X

/-- A factor of the integrand keeps the locality of a pending family ([WL] `sec:old-regions`). -/
theorem PendingLocal.mulIntegrand {t : CoreTerm C G n} {f : t.ComponentForm}
    {A : t.Field → PendingFamily G C} (h : f.PendingLocal A) (F : t.Field → ℂ)
    (hF : Measurable F) : PendingLocal (t := t.mulIntegrand F hF) (f.mulIntegrand F hF) A :=
  h

/-- **The live data at a bond of `T^{(j)}` read the components which the bond meets if `j < n`, and
the block field if `j = n`** (Core `def:density`(iv)), for a term with a local state. Above the
order `n` they are trivial. -/
theorem liveData_apply_congr {t : CoreTerm C G n} {f : t.ComponentForm} (hf : f.ComponentLocal)
    (hs : f.StateLocal) {x x' : t.Field} {j : ℕ} {b : Fin 4 × Site (C.cellNum j)}
    (h : ∀ hj : j < n, f.AgreeAt x x' (hj.le.trans t.label.ord_le) b)
    (hn : ∀ hj : j = n, t.toBlock x b.1 (hj ▸ b.2) = t.toBlock x' b.1 (hj ▸ b.2)) :
    t.label.liveData (t.data x) j b.1 b.2 = t.label.liveData (t.data x') j b.1 b.2 := by
  rcases lt_or_ge n j with hj | hj
  · exact (Label.liveData_apply_of_lt _ hj b).trans (Label.liveData_apply_of_lt _ hj b).symm
  change (t.label.liveData _).toBond ⟨j, b⟩ = (t.label.liveData _).toBond ⟨j, b⟩
  by_cases hl : (⟨j, b⟩ : C.toScales.Bond) ∈ t.label.termDataBonds
  swap
  · rw [Label.liveData_apply_of_notMem _ hl, Label.liveData_apply_of_notMem _ hl]
  rw [Label.liveData_apply_of_mem _ hl, Label.liveData_apply_of_mem _ hl]
  rcases hj.lt_or_eq with hj | rfl
  · exact hf.data_eq _ _ j hj b hl (h hj)
  · change t.data _ j b.1 b.2 = t.data _ j b.1 b.2
    rw [hs.data_self, hs.data_self]
    exact hn rfl

/-- **What the pending family after the operation reads at a region `r`** (Core
`thm:r-operation`(v), [WL] `sec:old-regions`). It is the same at two old fields `x` and `x'` which
have the same fields of the components at `r` and, if `r` is a new relic region, the same block
field on the bonds which meet `r`. At a surviving region and at an absorbed one the family reads the
old entry, so only the components at the bonds of `T^{(0)}` enter. The state and the pending family
of the old term are local. -/
theorem pendingFamily_apply_congr {t : CoreTerm C G n} {f : t.ComponentForm} {ρ : t.label.RChoice}
    (hf : f.ComponentLocal) (hs : f.StateLocal) (hA : t.HasLatticeRecord)
    (hi : ∀ x, C.IsIndexedRecord n (t.fluct x)) {A : t.Field → PendingFamily G C}
    (hA' : f.PendingLocal A) (hLR : 27 < C.L * C.R n) {x x' : t.Field}
    {r : ℕ × Finset (Site C.size)}
    (hold : (r ∈ (t.label.rLabel ρ hLR).relics ∧ r.1 ≠ n ∨
        IsAbsorbedIn (t.label.rLabel ρ hLR).relics r) →
      ∀ b ∈ C.bondsMeeting 0 (Nat.zero_le _) r.2, f.AgreeAt x x' (Nat.zero_le _) b)
    (hnew : r ∈ (t.label.rLabel ρ hLR).relics → r.1 = n → ∀ j (hj : j ≤ n),
      ∀ b ∈ C.bondsMeeting j (hj.trans t.label.ord_le) r.2,
        f.AgreeAt x x' (hj.trans t.label.ord_le) b)
    (hblock : r ∈ (t.label.rLabel ρ hLR).relics → r.1 = n →
      ∀ b ∈ C.bondsMeeting n t.label.ord_le r.2, t.toBlock x b.1 b.2 = t.toBlock x' b.1 b.2) :
    ρ.pendingFamily hLR (t.data x) (t.fluct x) (A x) r =
      ρ.pendingFamily hLR (t.data x') (t.fluct x') (A x') r := by
  refine pendingUpdateWithRelics_apply_congr (fun hr hm ↦ hA' r _ _ (hold (.inl ⟨hr, hm⟩)))
    (fun _ hr ↦ hA' r _ _ (hold (.inr hr)))
    (fun hr hm j hj b hb ↦ ?_) (fun hr hm i μ z hz ↦ ?_) fun hr hm q _ hqr ↦ ?_
  · refine liveData_apply_congr hf hs (fun hjn ↦ hnew hr hm j hjn.le b hb) fun hjn ↦ ?_
    subst hjn
    exact hblock hr hm b hb
  · exact (hA _).apply_eq_of_latticeForm (hA _) (hi _) (hi _) t.label.ord_le
      (fun j hj b hb ↦ hf.outerVariables_eq _ _ j _ b (hnew hr hm j hj.le b hb)) hz
  · exact hA' q _ _ fun b hb ↦
      hnew hr hm 0 (Nat.zero_le n) b (Scales.bondsMeeting_mono hqr hb)

namespace ROperationData

-- The unifier must not unfold the new label in the types of the fields.
attribute [local irreducible] Label.rLabel

variable {t : CoreTerm C G n} {f : t.ComponentForm} {P : ROperationParams} {D : f.ROperationData P}
  {hL : 28 ≤ C.L} {ρ : t.label.RChoice}

/-! ### The old fields over a field of the new term -/

/-- **At a bond which does not meet the first class the old fields over a field of the new term have
the fields of the components of `basePoint`** (Core, the text after `lem:r-integrals`). The bond may
meet a component of the second class. -/
theorem agreeAt_oldPoint_basePoint_of_notMem_firstRegion (y : f.RSpace P hL ρ) (β : D.RCoord ρ)
    {j : ℕ} {hj : j ≤ C.k} {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∉ C.bondsMeeting j hj ρ.firstRegion) :
    f.AgreeAt (D.oldPoint y β) (D.basePoint y) hj b := by
  intro X hbX
  have hX : X.1 ∉ ρ.first := fun h ↦ hb <| Scales.bondsMeeting_mono
    (fun x hx ↦ ρ.mem_firstRegion.2 ⟨X.1, h, hx⟩) hbX
  simp only [oldPoint, basePoint, split_fibrePoint]
  exact (RFields.joinAt_of_notMem _ _ X.2 hX).trans (RFields.joinAt_of_notMem _ _ X.2 hX).symm

/-- **The block field is the same at all old fields over a field of the new term**, on the bonds
which do not meet the first class (Core, the text after `lem:r-integrals`, `thm:r-operation`(i)).
On a Haar distributed bond it is the new field, and any other bond reads one component, which is not
of the first class. -/
theorem toBlock_oldPoint_eq_basePoint (y : f.RSpace P hL ρ) (β : D.RCoord ρ)
    {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∉ C.bondsMeeting n t.label.ord_le ρ.firstRegion) :
    t.toBlock (D.oldPoint y β) b.1 b.2 = t.toBlock (D.basePoint y) b.1 b.2 := by
  simp only [oldPoint, basePoint, toBlock_fibrePoint]
  by_cases hbh : b ∈ t.haarBonds
  · rw [GField.glue_of_mem hbh, GField.glue_of_mem hbh]
  rw [GField.glue_of_notMem hbh, GField.glue_of_notMem hbh]
  obtain ⟨X, hX, hbX⟩ := Label.exists_mem_largeComponents_of_notMem_haarBonds hbh
  have hXf : X ∉ ρ.first := fun h ↦ hb <| Scales.bondsMeeting_mono
    (fun x hx ↦ ρ.mem_firstRegion.2 ⟨X, h, hx⟩) hbX
  exact RFields.rest_join_congr hX ((RFields.joinAt_of_notMem _ _ hX hXf).trans
    (RFields.joinAt_of_notMem _ _ hX hXf).symm) (Label.mem_componentBonds.2 ⟨hbX, hbh⟩)

/-- **The live data of the old label are the same at all old fields over a field of the new term**,
on the bonds which do not meet the first class (Core, the text after `lem:r-integrals`,
`thm:r-operation`(i)), if the state of the old term is local. -/
theorem liveData_oldPoint_apply (hf : f.ComponentLocal) (hs : f.StateLocal)
    (y : f.RSpace P hL ρ) (β : D.RCoord ρ) {j : ℕ} (hj : j ≤ n) {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∉ C.bondsMeeting j (hj.trans t.label.ord_le) ρ.firstRegion) :
    t.label.liveData (t.data (D.oldPoint y β)) j b.1 b.2 =
      t.label.liveData (t.data (D.basePoint y)) j b.1 b.2 :=
  liveData_apply_congr hf hs
    (fun _ ↦ agreeAt_oldPoint_basePoint_of_notMem_firstRegion y β hb) fun hjn ↦ by
      subst hjn
      exact toBlock_oldPoint_eq_basePoint y β hb

/-- **The pending family after the operation is the same at all old fields over a field of the new
term** ([WL] `sec:old-regions`; Core `def:r-operation`, the text after `lem:r-integrals`,
`thm:r-operation`(i), (v)), whether or not the integrand of the old term vanishes there.

The old term has a local state and lattice records with entries at `1, …, n`, and its pending family
is local. -/
theorem pendingFamily_oldPoint (hf : f.ComponentLocal) (hs : f.StateLocal)
    (hA : t.HasLatticeRecord) (hi : ∀ x, C.IsIndexedRecord n (t.fluct x))
    {A : t.Field → PendingFamily G C}
    (hA' : f.PendingLocal A) (hLR : 27 < C.L * C.R n) (y : f.RSpace P hL ρ) (β : D.RCoord ρ) :
    ρ.pendingFamily hLR (t.data (D.oldPoint y β)) (t.fluct (D.oldPoint y β)) (A (D.oldPoint y β)) =
      ρ.pendingFamily hLR (t.data (D.basePoint y)) (t.fluct (D.basePoint y))
        (A (D.basePoint y)) := by
  funext r
  -- a bond at a part of a relic region of the new label does not meet the first class
  have hfar {q : ℕ × Finset (Site C.size)} (hq : q ∈ (t.label.rLabel ρ hLR).relics)
      (hr : r.2 ⊆ q.2) {j : ℕ} (hj : j ≤ n) {b : Fin 4 × Site (C.cellNum j)}
      (hb : b ∈ C.bondsMeeting j (hj.trans t.label.ord_le) r.2) :=
    have h := subset_sdiff.1 (hr.trans (Label.subset_Z_sdiff_firstRegion_of_mem_rLabel_relics hq))
    ρ.notMem_bondsMeeting_firstRegion h.1 h.2 hj hb
  refine pendingFamily_apply_congr hf hs hA hi hA' hLR (fun hr b hb ↦ ?old)
    (fun hr _ j hj b hb ↦ ?agree) fun hr _ b hb ↦ ?block
  case old =>
    refine agreeAt_oldPoint_basePoint_of_notMem_firstRegion y β ?_
    rcases hr with ⟨hr, -⟩ | ⟨q, hq, -, hrq⟩
    exacts [hfar hr subset_rfl (Nat.zero_le n) hb, hfar hq hrq (Nat.zero_le n) hb]
  case agree =>
    exact agreeAt_oldPoint_basePoint_of_notMem_firstRegion y β (hfar hr subset_rfl hj hb)
  case block =>
    exact toBlock_oldPoint_eq_basePoint y β (hfar hr subset_rfl le_rfl hb)

end ROperationData

end DensityTerm.ComponentForm

end CoreLean.WilsonLoop
