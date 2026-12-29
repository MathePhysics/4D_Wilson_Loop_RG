module

public import CoreLean.WilsonLoop.Core.AxialTransport
public import CoreLean.WilsonLoop.Core.CubeLayers
public import CoreLean.WilsonLoop.Core.DeviationTest
public import CoreLean.WilsonLoop.Core.StepRegions
public import CoreLean.WilsonLoop.Core.WallConnectedSets

/-!
# The region of small fields of a step as a function of the fluctuation field

The region `Λ_{n+1}` of a step (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:step-regions`(vi)) is formed by a cascade which reads the fluctuation field `A` through the
bonds at which it fails the second test `g_n ‖A(b)‖ ≥ ϑ_n / K_m`
(`CoreLean.WilsonLoop.CubeSystem.cascadeRegion`).  This file states and proves how the region
depends on the field, `lem:region-cascade`(i) (its last clause), (ii)–(iv) and (vi).  As in the
Core ("let `Ω_{n+1}` and `𝖱` be given"), the objects depend on the label only through the region
`Ω = Ω_{n+1}`, a union of cubes of `𝗋_{n+1}`.

## Main definitions

* `CoreLean.WilsonLoop.failingBonds a t`: the bonds `b` with `t ≤ a b`, for the magnitudes
  `a b = g_n ‖A(b)‖` of a field and the threshold `t = ϑ_n / K_m`.
* `CoreLean.WilsonLoop.CubeSystem.fluctTestBonds`: the set `𝖳` of the bonds of the tests of the
  fluctuation, the union of the sets `(□'^{∼2})^*` of the cubes `□'` of `𝗌_{n+1}` in
  `Ω_{n+1}^{∼-1}` (`def:boundary-field`(iv)).

## Main statements

* `CoreLean.WilsonLoop.measurable_failingBonds`, `exists_failingBonds_eq`: the failing bonds are
  a measurable function of measurable magnitudes, and every set of bonds is one.
* `CoreLean.WilsonLoop.Scales.mem_bondsMeeting_of_centralBondAt_mem`: a bond of `T^{(n+1)}` whose
  central bond meets a union of cells of `T^{(n+1)}` meets it;
  `Scales.centralBondAt_ne_of_mem_stepStarBonds`, `Scales.mem_stepStarBonds_of_mem_bondsMeeting`:
  a bond of `𝖻^*(X)` is no central bond, and it is a bond of `𝖻^*(Y)` if it has an end in `Y`.
* `CoreLean.WilsonLoop.Scales.mem_stepStarBonds_of_parent_eq`: the bonds of a block of order one are
  bonds of `𝖻^*(X)`, for a set `X` which contains a point of each.
* `CoreLean.WilsonLoop.CubeSystem.fluctTestBonds_subset_stepStarBonds`: `𝖳 ⊆ 𝖻^*(Ω_{n+1})`, so
  that the tests of the fluctuation read the field on `𝖻^*(Ω_{n+1})` only.
* `CoreLean.WilsonLoop.CubeSystem.cubeSupport_subset_unionSites`,
  `cubeSupport_two_subset_unionSites`, `cubeSupport_four_subset_unionSites`: the sets `□'^{∼l}` of
  the cubes `□'` of `𝗌_{n+1}` in `Ω^{∼-1}_{n+1}` lie in `Ω_{n+1}` for `L + l ≤ L²`, in particular
  for `l = 2` and `l = 4` (`lem:old-tests`(iii)).
* `CoreLean.WilsonLoop.CubeSystem.deviationBonds_subset_fluctTestBonds`: the bonds `(□'^{∼2})^*`
  of these cubes are bonds of `𝖳`.
* `CoreLean.WilsonLoop.CubeSystem.lt_of_mem_bondsAtBoundary_cascadeRegion`: the last clause of
  `lem:region-cascade`(i), for magnitudes.
* `CoreLean.WilsonLoop.CubeSystem.bondsAtBoundary_subset_fluctTestBonds`: `lem:region-cascade`(ii).
* `CoreLean.WilsonLoop.CubeSystem.cascadeRegion_eq_iff_of_forall_notMem_bondsWithin`,
  `CubeSystem.cascadeRegion_failingBonds_eq_iff_of_eqOn`,
  `CubeSystem.measurableSet_cascadeRegion_eq`: `lem:region-cascade`(iii): whether the field gives
  the region `Λ` depends only on its values at the bonds of `𝖻^*(Ω_{n+1})` which do not have both
  ends in `Λ`, and the set of the fields which give `Λ` is a Borel set.
* `CoreLean.WilsonLoop.CubeSystem.cascadeRegion_eq_of_forall_fluctTestBonds`,
  `CubeSystem.cascadeRegion_failingBonds_eq_of_forall_fluctTestBonds`: `lem:region-cascade`(iv),
  for sets of failing bonds and for magnitudes.
* `CoreLean.WilsonLoop.CubeSystem.dinf_le_of_mem_cascadeStart_sdiff_cascadeRegion`:
  `lem:region-cascade`(vi).

## Implementation notes

* The cascade reads the field only through the set of its failing bonds; the statements are
  made for sets of failing bonds, and for the sets `failingBonds a t` of magnitudes `a` of the
  bonds, of which the Core's `g_n ‖A(b)‖` is one (`Core/StepTests.lean`).  The magnitudes form the
  more general hypothesis of (iv): the Core asks that `Ã(b) = A(b)` or that both fail.

## References

* Core, `def:step-regions`(vi), `lem:region-cascade`, `def:boundary-field`(iv), the text after
  `def:step-operation`.
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

/-! ### The failing bonds of a field -/

section Failing

variable {β : Type*} [Fintype β]

/-- **The failing bonds** (Core, `def:step-regions`(vi)): the bonds `b` with `t ≤ a b`, for the
magnitudes `a b = g_n ‖A(b)‖` of a fluctuation field and the threshold `t = ϑ_n / K_m`. -/
noncomputable def failingBonds (a : β → ℝ≥0∞) (t : ℝ≥0∞) : Finset β :=
  univ.filter fun b ↦ t ≤ a b

@[simp]
theorem mem_failingBonds {a : β → ℝ≥0∞} {t : ℝ≥0∞} {b : β} :
    b ∈ failingBonds a t ↔ t ≤ a b := by
  simp [failingBonds]

/-- **Every set of bonds is the set of the failing bonds of some magnitudes**, for a positive
threshold. -/
theorem exists_failingBonds_eq {t : ℝ≥0∞} (ht : t ≠ 0) (F : Finset β) :
    ∃ a : β → ℝ≥0∞, failingBonds a t = F := by
  classical
  refine ⟨fun b ↦ if b ∈ F then ⊤ else 0, Finset.ext fun b ↦ ?_⟩
  by_cases hb : b ∈ F <;> simp [hb, ht]

/-- **The failing bonds are a measurable function of the point**, when the magnitudes are
(`Finset β` with the σ-algebra of `Finset.instMeasurableSpace`, which is discrete). -/
theorem measurable_failingBonds {α : Type*} [MeasurableSpace α] {a : α → β → ℝ≥0∞}
    (ha : ∀ b, Measurable fun x ↦ a x b) (t : ℝ≥0∞) :
    Measurable fun x ↦ failingBonds (a x) t :=
  measurable_finset_iff.2 fun b ↦ by
    simpa only [mem_failingBonds] using
      measurableSet_setOfPred.1 (measurableSet_le measurable_const (ha b))

end Failing

/-! ### The central bonds and the cells of `T^{(n+1)}` -/

namespace Scales

variable {S : Scales} {n : ℕ} {hn : n + 1 ≤ S.k}

/-- The block index of a site does not change when the site is transported along an equality of
the sizes of the lattice. -/
theorem _root_.CoreLean.WilsonLoop.blockIdx_cast_apply {L m M : ℕ} (h : L * m = M)
    (x : Site (L * m)) (σ : Fin 4) :
    blockIdx L m (x.cast h σ) = blockIdx L m (x σ) := by
  subst h
  rfl

/-- The first end of the central bond `b₀(c)` lies in the block of order one of `c_-`. -/
theorem parent_centralBondAt (c : Fin 4 × Site (S.cellNum (n + 1))) :
    parent (S.cells n (by omega)) (S.cells (n + 1) hn) (S.centralBondAt n hn c).2 = c.2 :=
  funext fun σ ↦ by
    rw [parent_cells_apply, centralBondAt, blockIdx_cast_apply]
    exact blockIdx_unitCentralBond S.odd_L c σ

/-- The second end of the central bond `b₀(c)` lies in the block of order one of `c_+`. -/
theorem parent_centralBondAt_add_unit (c : Fin 4 × Site (S.cellNum (n + 1))) :
    parent (S.cells n (by omega)) (S.cells (n + 1) hn)
        ((S.centralBondAt n hn c).2 + unit _ (S.centralBondAt n hn c).1 : Site (S.cellNum n)) =
      (c.2 + unit _ c.1 : Site (S.cellNum (n + 1))) :=
  funext fun σ ↦ by
    rw [parent_cells_apply, fst_centralBondAt, centralBondAt, ← Site.cast_add_unit,
      blockIdx_cast_apply]
    exact blockIdx_unitCentralBond_add_unit S.odd_L c σ

/-- **A bond of `T^{(n+1)}` whose central bond meets a union `X` of cells of `T^{(n+1)}` meets
`X`**: the ends of `b₀(c)` lie in the blocks of order one of the ends of `c`. -/
theorem mem_bondsMeeting_of_centralBondAt_mem {X : Finset (Site S.size)}
    (hX : (S.cells (n + 1) hn).IsUnion X) {c : Fin 4 × Site (S.cellNum (n + 1))}
    (h : S.centralBondAt n hn c ∈ S.bondsMeeting n (by omega) X) :
    c ∈ S.bondsMeeting (n + 1) hn X := by
  have hdvd : (S.cells n (by omega)).side ∣ (S.cells (n + 1) hn).side :=
    pow_dvd_pow _ (Nat.le_succ n)
  have key : ∀ z : Site (S.cellNum n), (S.cells n (by omega)).centre z ∈ X →
      (S.cells (n + 1) hn).centre (parent (S.cells n (by omega)) (S.cells (n + 1) hn) z) ∈ X :=
    fun z hz ↦ hX _ hz (by erw [cubeOf_centre_eq_parent hdvd]; exact centre_mem_sites _)
  rcases mem_bondsMeeting.1 h with h | h
  · have h' := key _ h
    erw [parent_centralBondAt] at h'
    exact mem_bondsMeeting.2 (Or.inl h')
  · have h' := key _ h
    erw [parent_centralBondAt_add_unit] at h'
    exact mem_bondsMeeting.2 (Or.inr h')

/-- **A bond of `𝖻^*(X)` is not a central bond**, for a union `X` of cells of `T^{(n+1)}`: the
bond `c` of `T^{(n+1)}` of which it would be the central bond meets `X`
(`mem_bondsMeeting_of_centralBondAt_mem`). -/
theorem centralBondAt_ne_of_mem_stepStarBonds {X : Finset (Site S.size)}
    (hX : (S.cells (n + 1) hn).IsUnion X) {b : Fin 4 × Site (S.cellNum n)}
    (hb : b ∈ S.stepStarBonds n hn X) (c : Fin 4 × Site (S.cellNum (n + 1))) :
    S.centralBondAt n hn c ≠ b := fun hc ↦
  centralBondAt_notMem_stepStarBonds
    (mem_bondsMeeting_of_centralBondAt_mem hX (hc ▸ stepStarBonds_subset n hn X hb)) (hc ▸ hb)

/-- **A bond of `𝖻^*(X)` with an end in `Y` is a bond of `𝖻^*(Y)`**, for a union `X` of cells of
`T^{(n+1)}` (`centralBondAt_ne_of_mem_stepStarBonds`). -/
theorem mem_stepStarBonds_of_mem_bondsMeeting {X Y : Finset (Site S.size)}
    (hX : (S.cells (n + 1) hn).IsUnion X) {b : Fin 4 × Site (S.cellNum n)}
    (hbX : b ∈ S.stepStarBonds n hn X) (hbY : b ∈ S.bondsMeeting n (by omega) Y) :
    b ∈ S.stepStarBonds n hn Y :=
  mem_stepStarBonds.2 ⟨hbY, fun c _ ↦ centralBondAt_ne_of_mem_stepStarBonds hX hbX c⟩

/-- **The bonds of a block of order one are not central**, so that those which meet a set `X` are
bonds of `𝖻^*(X)` (Core, the proof of `lem:old-tests`(i), "The transports": "the bonds of `B^1(y)`,
none of them central"): the ends of the central bond of a bond `c` of `T^{(n+1)}` lie in the blocks
of the two ends of `c` (`parent_centralBondAt`, `parent_centralBondAt_add_unit`), which are
distinct. -/
theorem mem_stepStarBonds_of_parent_eq {X : Finset (Site S.size)}
    {b : Fin 4 × Site (S.cellNum n)} (hb : b ∈ S.bondsMeeting n (by omega) X)
    (h : parent (S.cells n (by omega)) (S.cells (n + 1) hn) (b.2 + unit _ b.1) =
      parent (S.cells n (by omega)) (S.cells (n + 1) hn) b.2) :
    b ∈ S.stepStarBonds n hn X := by
  refine mem_stepStarBonds.2 ⟨hb, fun c _ hc ↦ add_unit_ne (S.two_le_cellNum _) c.2 c.1 ?_⟩
  have h₁ := parent_centralBondAt (hn := hn) c
  have h₂ := parent_centralBondAt_add_unit (hn := hn) c
  rw [hc] at h₁ h₂
  exact h₂.symm.trans (h.trans h₁)

end Scales

/-! ### The bonds of the tests of the fluctuation and the cascade -/

namespace CubeSystem

variable {C : CubeSystem} {ord : ℕ} {hk : ord < C.k} {Ω : Finset (C.r (ord + 1) hk).Idx}
  {R : Finset (C.s (ord + 1) hk).Idx} {F F' : Finset (Fin 4 × Site (C.cellNum ord))}

variable (C hk Ω) in
/-- **The bonds `𝖳` of the tests of the fluctuation** (Core, `def:boundary-field`(iv)): the union
of the sets `(□'^{∼2})^*` (`deviationBonds`) of the cubes `□'` of `𝗌_{n+1}` in `Ω_{n+1}^{∼-1}`. -/
def fluctTestBonds : Finset (Fin 4 × Site (C.cellNum ord)) :=
  (refine (C.s (ord + 1) hk) (C.r (ord + 1) hk) (shrink 1 Ω)).biUnion (deviationBonds ord hk)

/-- **The set `□'^{∼l}` of a cube `□'` of `𝗌_{n+1}` in `Ω^{∼-1}` lies in `Ω`**, for
`L + l ≤ L²` (Core, the proofs of `lem:region-cascade`(ii), with `l = 2`, and of
`lem:old-tests`(iii), with `l = 4`): `□'^{∼l}` lies in the cubes of `𝗋_{n+1}` touching the cube
which contains `□'`. -/
theorem cubeSupport_subset_unionSites {c : (C.s (ord + 1) hk).Idx} {l : ℕ}
    (hl : C.L + l ≤ C.L ^ 2)
    (hc : c ∈ refine (C.s (ord + 1) hk) (C.r (ord + 1) hk) (shrink 1 Ω)) :
    cubeSupport C (ord + 1) hk c l ⊆ (C.r (ord + 1) hk).unionSites Ω := by
  refine (cubeSupport_subset_unionSites_enlarge C (ord + 1) hk c hl).trans
    (unionSites_mono fun c' hc' ↦ (mem_shrink.1 (mem_refine.1 hc)) c' ?_)
  obtain ⟨d, hd, hdc'⟩ := mem_enlarge.1 hc'
  rwa [mem_singleton.1 hd] at hdc'

/-- The set `□'^{∼2}` of a cube `□'` of `𝗌_{n+1}` in `Ω^{∼-1}` lies in `Ω`. -/
theorem cubeSupport_two_subset_unionSites {c : (C.s (ord + 1) hk).Idx}
    (hc : c ∈ refine (C.s (ord + 1) hk) (C.r (ord + 1) hk) (shrink 1 Ω)) :
    cubeSupport C (ord + 1) hk c 2 ⊆ (C.r (ord + 1) hk).unionSites Ω :=
  cubeSupport_subset_unionSites (by have := C.three_le_L; nlinarith) hc

/-- **The set `□'^{∼4}` of a cube `□'` of `𝗌_{n+1}` in `Ω^{∼-1}` lies in `Ω`** (Core, the proof of
`lem:old-tests`(iii): "for a cube in `Ω^{∼-1}_{n+1}` this holds because `4 M₂ ≤ M`"). -/
theorem cubeSupport_four_subset_unionSites {c : (C.s (ord + 1) hk).Idx}
    (hc : c ∈ refine (C.s (ord + 1) hk) (C.r (ord + 1) hk) (shrink 1 Ω)) :
    cubeSupport C (ord + 1) hk c 4 ⊆ (C.r (ord + 1) hk).unionSites Ω :=
  cubeSupport_subset_unionSites (by have := C.three_le_L; nlinarith) hc

/-- The bonds `(□'^{∼2})^*` of a cube `□'` of `𝗌_{n+1}` in `Ω^{∼-1}` are bonds of `𝖳`. -/
theorem deviationBonds_subset_fluctTestBonds {c : (C.s (ord + 1) hk).Idx}
    (hc : c ∈ refine (C.s (ord + 1) hk) (C.r (ord + 1) hk) (shrink 1 Ω)) :
    deviationBonds ord hk c ⊆ C.fluctTestBonds hk Ω :=
  subset_biUnion_of_mem _ hc

/-- **`𝖳 ⊆ 𝖻^*(Ω_{n+1})`** (Core, the text after `def:step-operation`): the tests of the
fluctuation of the cubes of `Ω_{n+1}^{∼-1}` read the field on the bonds of `𝖻^*(Ω_{n+1})` only;
`□'^{∼2}` lies in `Ω_{n+1}`, and a central bond of `𝖼(Ω_{n+1})` with an end in `□'^{∼2}` is the
central bond of a bond meeting `□'^{∼2}`. -/
theorem fluctTestBonds_subset_stepStarBonds :
    C.fluctTestBonds hk Ω ⊆ C.stepStarBonds ord hk ((C.r (ord + 1) hk).unionSites Ω) := by
  intro b hb
  obtain ⟨c, hc, hbc⟩ := mem_biUnion.1 hb
  exact Scales.mem_stepStarBonds_of_mem_bondsMeeting (isUnion_cubeSupport C (ord + 1) hk c 2) hbc
    (C.bondsMeeting_mono (cubeSupport_two_subset_unionSites hc) (C.stepStarBonds_subset _ _ _ hbc))

/-- **`lem:region-cascade`(ii)**: for a union `Λ'` of cubes of `𝗋_{n+1}` in `Ω_{n+1}^{∼-2}`, every
bond of `𝖻^∂(Λ')` lies in the set `(□'^{∼2})^*` of a cube `□'` of `𝗌_{n+1}` in `Ω_{n+1}^{∼-1}`. -/
theorem bondsAtBoundary_subset_fluctTestBonds {Λ' : Finset (C.r (ord + 1) hk).Idx}
    (hΛ' : Λ' ⊆ shrink 2 Ω) :
    C.bondsAtBoundary hk Ω Λ' ⊆ C.fluctTestBonds hk Ω := by
  intro b hb
  obtain ⟨hb₁, hb₂, -⟩ := mem_bondsAtBoundary.1 hb
  -- an end `x` of `b` in `Λ'^∼`, in a cube of `𝗋_{n+1}` which lies in `Ω^{∼-1}`
  obtain ⟨x, hx, hxb⟩ : ∃ x ∈ (C.r (ord + 1) hk).unionSites (enlarge Λ'),
      x = (C.cells ord hk.le).centre b.2 ∨
        x = (C.cells ord hk.le).centre (b.2 + unit _ b.1) := by
    rcases Scales.mem_bondsMeeting.1 hb₂ with h | h
    exacts [⟨_, h, Or.inl rfl⟩, ⟨_, h, Or.inr rfl⟩]
  have hP := Label.enlarge_subset_shrink_one hk hΛ' (mem_unionSites.1 hx)
  have hc : (C.s (ord + 1) hk).cubeOf x ∈
      refine (C.s (ord + 1) hk) (C.r (ord + 1) hk) (shrink 1 Ω) :=
    mem_refine.2 (parent_cubeOf (C.s_side_dvd_r hk) x ▸ hP)
  refine mem_biUnion.2 ⟨_, hc, ?_⟩
  have hxs : x ∈ cubeSupport C (ord + 1) hk ((C.s (ord + 1) hk).cubeOf x) 2 := by
    rw [cubeSupport, mem_unionSites]
    exact subset_enlargeIter _ _
      (mem_refine.2 (by rw [parent_cubeOf (C.m_side_dvd_s hk)]; exact mem_singleton_self _))
  refine Scales.mem_stepStarBonds.2 ⟨Scales.mem_bondsMeeting.2 ?_, fun c hc' ↦
    (Scales.mem_stepStarBonds.1 hb₁).2 c
      (C.bondsMeeting_mono (cubeSupport_two_subset_unionSites hc) hc')⟩
  rcases hxb with rfl | rfl
  exacts [Or.inl hxs, Or.inr hxs]

/-- **`lem:region-cascade`(i), the last clause, for magnitudes**: at every bond of
`𝖻^∂(Λ_{n+1})` the magnitude is below the threshold of the second test. -/
theorem lt_of_mem_bondsAtBoundary_cascadeRegion {a : Fin 4 × Site (C.cellNum ord) → ℝ≥0∞}
    {t : ℝ≥0∞} {b : Fin 4 × Site (C.cellNum ord)}
    (hb : b ∈ C.bondsAtBoundary hk Ω (C.cascadeRegion hk Ω R (failingBonds a t))) : a b < t :=
  not_le.1 fun h ↦ notMem_of_mem_bondsAtBoundary_cascadeRegion hb (mem_failingBonds.2 h)

/-- The stages of the cascade lie in `Ω_{n+1}^{∼-2}`. -/
theorem cascade_subset_shrink_two (F : Finset (Fin 4 × Site (C.cellNum ord))) (i : ℕ) :
    cascade 100 (C.badOf hk Ω F) (C.cascadeStart hk Ω R) i ⊆ shrink 2 Ω :=
  (cascade_anti (Nat.zero_le i)).trans cascadeStart_subset_shrink_two

/-- One direction of `cascadeRegion_eq_iff_of_forall_notMem_bondsWithin`. -/
theorem cascadeRegion_eq_of_forall_notMem_bondsWithin {Λ : Finset (C.r (ord + 1) hk).Idx}
    (hΛ : C.cascadeRegion hk Ω R F = Λ)
    (h : ∀ b ∈ C.stepStarBonds ord hk ((C.r (ord + 1) hk).unionSites Ω),
      b ∉ C.bondsWithin ord hk.le ((C.r (ord + 1) hk).unionSites Λ) → (b ∈ F ↔ b ∈ F')) :
    C.cascadeRegion hk Ω R F' = Λ := by
  rw [← hΛ, cascadeRegion, cascadeRegion]
  refine (cascadeLimit_congr fun i ↦ badOf_congr fun b hb ↦ ?_).symm
  obtain ⟨hb₁, -, hb₃⟩ := mem_bondsAtBoundary.1 hb
  refine h b hb₁ fun hbΛ ↦ hb₃ (C.bondsWithin_mono (unionSites_mono ?_) hbΛ)
  rw [← hΛ]
  exact cascadeLimit_subset_cascade i

/-- **`lem:region-cascade`(iii), the dependence**: for two sets of failing bonds which agree at
the bonds of `𝖻^*(Ω_{n+1})` which do not have both ends in `Λ`, the first gives the region `Λ` iff
the second does. -/
theorem cascadeRegion_eq_iff_of_forall_notMem_bondsWithin {Λ : Finset (C.r (ord + 1) hk).Idx}
    (h : ∀ b ∈ C.stepStarBonds ord hk ((C.r (ord + 1) hk).unionSites Ω),
      b ∉ C.bondsWithin ord hk.le ((C.r (ord + 1) hk).unionSites Λ) → (b ∈ F ↔ b ∈ F')) :
    C.cascadeRegion hk Ω R F = Λ ↔ C.cascadeRegion hk Ω R F' = Λ :=
  ⟨fun hΛ ↦ cascadeRegion_eq_of_forall_notMem_bondsWithin hΛ h,
    fun hΛ ↦ cascadeRegion_eq_of_forall_notMem_bondsWithin hΛ fun b hb hbΛ ↦ (h b hb hbΛ).symm⟩

/-- **`lem:region-cascade`(iii), the dependence, for magnitudes**: whether the magnitudes give
the region `Λ` depends only on their values at the bonds of `𝖻^*(Ω_{n+1})` which do not have both
ends in `Λ`. -/
theorem cascadeRegion_failingBonds_eq_iff_of_eqOn {a a' : Fin 4 × Site (C.cellNum ord) → ℝ≥0∞}
    {t : ℝ≥0∞} {Λ : Finset (C.r (ord + 1) hk).Idx}
    (h : ∀ b ∈ C.stepStarBonds ord hk ((C.r (ord + 1) hk).unionSites Ω),
      b ∉ C.bondsWithin ord hk.le ((C.r (ord + 1) hk).unionSites Λ) → a b = a' b) :
    C.cascadeRegion hk Ω R (failingBonds a t) = Λ ↔
      C.cascadeRegion hk Ω R (failingBonds a' t) = Λ :=
  cascadeRegion_eq_iff_of_forall_notMem_bondsWithin fun b hb hbΛ ↦ by simp [h b hb hbΛ]

/-- **`lem:region-cascade`(iii), the measurability**: the set of the points at which measurable
magnitudes give the region `Λ` is measurable. -/
theorem measurableSet_cascadeRegion_eq {α : Type*} [MeasurableSpace α]
    {a : α → Fin 4 × Site (C.cellNum ord) → ℝ≥0∞} (ha : ∀ b, Measurable fun x ↦ a x b)
    (t : ℝ≥0∞) (Λ : Finset (C.r (ord + 1) hk).Idx) :
    MeasurableSet {x | C.cascadeRegion hk Ω R (failingBonds (a x) t) = Λ} :=
  measurable_failingBonds ha t (Set.toFinite {F | C.cascadeRegion hk Ω R F = Λ}).measurableSet

/-- **`lem:region-cascade`(iv), for sets of failing bonds**: two sets of failing bonds which agree
at the bonds of the tests of the fluctuation give the same region. -/
theorem cascadeRegion_eq_of_forall_fluctTestBonds
    (h : ∀ b ∈ C.fluctTestBonds hk Ω, b ∈ F ↔ b ∈ F') :
    C.cascadeRegion hk Ω R F = C.cascadeRegion hk Ω R F' :=
  cascadeLimit_congr fun i ↦ badOf_congr fun b hb ↦
    h b (bondsAtBoundary_subset_fluctTestBonds (cascade_subset_shrink_two F i) hb)

/-- **`lem:region-cascade`(iv)**: two fields whose magnitudes at every bond of the tests of the
fluctuation are equal, or both at least the threshold, give the same region.  The Core asks that
`Ã(b) = A(b)` or that both fail; equal magnitudes are a weaker condition. -/
theorem cascadeRegion_failingBonds_eq_of_forall_fluctTestBonds
    {a a' : Fin 4 × Site (C.cellNum ord) → ℝ≥0∞} {t : ℝ≥0∞}
    (h : ∀ b ∈ C.fluctTestBonds hk Ω, a b = a' b ∨ t ≤ a b ∧ t ≤ a' b) :
    C.cascadeRegion hk Ω R (failingBonds a t) = C.cascadeRegion hk Ω R (failingBonds a' t) :=
  cascadeRegion_eq_of_forall_fluctTestBonds fun b hb ↦ by
    rcases h b hb with e | ⟨h₁, h₂⟩
    · simp [e]
    · simp [h₁, h₂]

private theorem linked_box_to_origin {m : ℕ} [NeZero m] {a : Fin 4 → ZMod m} {l : Fin 4 → ℕ}
    {c : Fin 4 → ZMod m} (hc : c ∈ box a l) : Linked (box a l) c a := by
  suffices ∀ k, ∀ c ∈ box a l, (∑ μ : Fin 4, (c μ - a μ).val) = k → Linked (box a l) c a from
    this _ c hc rfl
  intro k
  induction k with
  | zero =>
    intro c _ hk
    have hca : c = a := funext fun μ ↦ by
      have h0 : (c μ - a μ).val = 0 :=
        (Finset.sum_eq_zero_iff.1 hk) μ (Finset.mem_univ μ)
      exact sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h0)
    subst hca
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    intro c hc hk
    obtain ⟨μ, hμ⟩ : ∃ μ : Fin 4, 0 < (c μ - a μ).val := by
      by_contra! h
      have h0 : ∑ μ : Fin 4, (c μ - a μ).val = 0 :=
        Finset.sum_eq_zero fun μ _ ↦ Nat.eq_zero_of_le_zero (h μ)
      omega
    let c' : Fin 4 → ZMod m := c - Pi.single μ 1
    have hsub_eq : c' μ - a μ = (((c μ - a μ).val - 1 : ℕ) : ZMod m) := by
      rw [Nat.cast_sub (Nat.succ_le_of_lt hμ), Nat.cast_one, ZMod.natCast_zmod_val]
      simp [c']
      ring
    have hval_lt : (c μ - a μ).val - 1 < m := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt _)
    have hval' : (c' μ - a μ).val = (c μ - a μ).val - 1 := by
      rw [hsub_eq, ZMod.val_natCast_of_lt hval_lt]
    have hc' : c' ∈ box a l := mem_box.2 fun ν ↦ by
      by_cases hν : ν = μ
      · subst hν
        rw [mem_arc, hval']
        exact lt_of_lt_of_le (Nat.sub_lt hμ Nat.one_pos) (mem_arc.1 (mem_box.1 hc ν)).le
      · have : c' ν = c ν := by simp [c', Pi.single_eq_of_ne hν]
        rw [this]
        exact mem_box.1 hc ν
    have hne : c ≠ c' := fun h ↦ by
      have h1 := congrArg (fun f ↦ (f μ - a μ).val) h
      rw [hval'] at h1
      omega
    have hadj : (wallGraph (ZMod m)).Adj c c' := ⟨hne, (μ, false), rfl⟩
    have hsum : (∑ ν : Fin 4, (c' ν - a ν).val) = k := by
      have hsplit : ∀ f : Fin 4 → ℕ,
          (∑ ν : Fin 4, f ν) = f μ + ∑ ν ∈ Finset.univ.erase μ, f ν := fun f ↦
        (Finset.add_sum_erase Finset.univ f (Finset.mem_univ μ)).symm
      rw [hsplit] at hk
      rw [hsplit]
      have herase : ∑ ν ∈ Finset.univ.erase μ, (c' ν - a ν).val =
          ∑ ν ∈ Finset.univ.erase μ, (c ν - a ν).val :=
        Finset.sum_congr rfl fun ν hν ↦ by
          simp [c', Pi.single_eq_of_ne (Finset.ne_of_mem_erase hν)]
      rw [herase, hval']
      omega
    exact Relation.ReflTransGen.head ⟨hadj, hc, hc'⟩ (ih c' hc' hsum)

/-- Two cubes of a box are joined by a chain of cubes of the box in which consecutive cubes share a wall. -/
theorem linked_box {m : ℕ} [NeZero m] {a : Fin 4 → ZMod m} {l : Fin 4 → ℕ}
    {c d : Fin 4 → ZMod m} (hc : c ∈ box a l) (hd : d ∈ box a l) : Linked (box a l) c d :=
  (linked_box_to_origin hc).trans (linked_box_to_origin hd).symm

private theorem near_of_mem_box {m : ℕ} [NeZero m] {a : Fin 4 → ZMod m} {l : Fin 4 → ℕ} {w : ℕ}
    (hl : ∀ μ, l μ ≤ w) {c d : Fin 4 → ZMod m} (hc : c ∈ box a l) (hd : d ∈ box a l) :
    Near (w - 1) c d := near_iff.2 fun μ ↦ by
  have hcμ : (c μ - a μ).val < w := lt_of_lt_of_le (mem_arc.1 (mem_box.1 hc μ)) (hl μ)
  have hdμ : (d μ - a μ).val < w := lt_of_lt_of_le (mem_arc.1 (mem_box.1 hd μ)) (hl μ)
  set t : ℤ := ((c μ - a μ).val : ℤ) - ((d μ - a μ).val : ℤ)
  have heq : c μ - d μ = (t : ZMod m) := by
    simp only [t, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_sub_sub_cancel_right]
  rw [heq]
  exact (Blocks.cd_intCast_le t).trans (by omega)

private theorem exists_linked_cascade_sdiff {m : ℕ} [NeZero m] (w : ℕ)
    (bad : Finset (Fin 4 → ZMod m) → Finset (Fin 4 → ZMod m))
    (Λ0 : Finset (Fin 4 → ZMod m)) :
    ∀ k, ∀ q ∈ (cascade w bad Λ0 k \ enlarge (bad (cascade w bad Λ0 k)))ᶜ,
      ∃ d, (d ∉ Λ0 ∨ ∃ i ≤ k, d ∈ enlarge (bad (cascade w bad Λ0 i))) ∧
        Linked (cascade w bad Λ0 k \ enlarge (bad (cascade w bad Λ0 k)))ᶜ q d := by
  classical
  have hmain : ∀ k, ∀ p ∈ (cascade w bad Λ0 k)ᶜ,
      ∃ d, (d ∉ Λ0 ∨ ∃ i < k, d ∈ enlarge (bad (cascade w bad Λ0 i))) ∧
        Linked (cascade w bad Λ0 k)ᶜ p d := by
    intro k
    induction k with
    | zero =>
      intro p hp
      exact ⟨p, Or.inl (by simpa [cascade] using hp), Relation.ReflTransGen.refl⟩
    | succ k ih =>
      set Λ := cascade w bad Λ0 k
      set A := Λ \ enlarge (bad Λ)
      have hΛA : Λᶜ ⊆ Aᶜ := Finset.compl_subset_compl.2 sdiff_subset
      have hA : ∀ q ∈ Aᶜ,
          ∃ d, (d ∉ Λ0 ∨ ∃ i < k + 1, d ∈ enlarge (bad (cascade w bad Λ0 i))) ∧
            Linked Aᶜ q d := by
        intro q hq
        by_cases hqe : q ∈ enlarge (bad Λ)
        · exact ⟨q, Or.inr ⟨k, Nat.lt_succ_self k, hqe⟩, Relation.ReflTransGen.refl⟩
        · have hqΛ : q ∈ Λᶜ := by
            rw [mem_compl] at hq ⊢
            exact fun h ↦ hq (mem_sdiff.2 ⟨h, hqe⟩)
          obtain ⟨d, hd, hqd⟩ := ih q hqΛ
          refine ⟨d, hd.imp_right fun ⟨i, hi, hdi⟩ ↦ ⟨i, Nat.lt_succ_of_lt hi, hdi⟩,
            hqd.mono hΛA⟩
      intro p hp
      rw [cascade_succ, cascadeStep] at hp ⊢
      have hAf : Aᶜ ⊆ (fill w A)ᶜ := Finset.compl_subset_compl.2 (fill_subset w A)
      by_cases hpA : p ∈ Aᶜ
      · obtain ⟨d, hd, hpd⟩ := hA p hpA
        exact ⟨d, hd, hpd.mono hAf⟩
      · have hpA' : p ∈ A := by simpa [mem_compl] using hpA
        have hpf : p ∉ fill w A := mem_compl.1 hp
        rw [fill, mem_sdiff] at hpf
        have hpU : p ∈ ((components Aᶜ).filter (IsSmall w)).biUnion hull :=
          Classical.not_not.1 fun h ↦ hpf ⟨hpA', h⟩
        obtain ⟨K, hKf, hpK⟩ := mem_biUnion.1 hpU
        obtain ⟨hKc, _⟩ := mem_filter.1 hKf
        obtain ⟨q, hqA, rfl⟩ := mem_components.1 hKc
        have hqK : q ∈ hull (component Aᶜ q) := subset_hull _ (self_mem_component hqA)
        have hhull_sub : hull (component Aᶜ q) ⊆ (fill w A)ᶜ := fun r hr ↦ by
          rw [mem_compl, fill, mem_sdiff]
          exact fun ⟨_, hnr⟩ ↦ hnr (mem_biUnion.2 ⟨_, hKf, hr⟩)
        obtain ⟨d, hd, hqd⟩ := hA q hqA
        exact ⟨d, hd, (((isConn_box ⟨p, hpK⟩).linked hpK hqK).mono hhull_sub).trans (hqd.mono hAf)⟩
  intro k q hq
  by_cases hqe : q ∈ enlarge (bad (cascade w bad Λ0 k))
  · exact ⟨q, Or.inr ⟨k, le_rfl, hqe⟩, Relation.ReflTransGen.refl⟩
  · have hqΛ : q ∈ (cascade w bad Λ0 k)ᶜ := by
      rw [mem_compl] at hq ⊢
      exact fun h ↦ hq (mem_sdiff.2 ⟨h, hqe⟩)
    obtain ⟨d, hd, hqd⟩ := hmain k q hqΛ
    exact ⟨d, hd.imp_right fun ⟨i, hi, hdi⟩ ↦ ⟨i, hi.le, hdi⟩,
      hqd.mono (Finset.compl_subset_compl.2 sdiff_subset)⟩

private theorem exists_cascade_removed {m : ℕ} [NeZero m] (w : ℕ) (hw : 1 ≤ w)
    (bad : Finset (Fin 4 → ZMod m) → Finset (Fin 4 → ZMod m))
    (Λ0 : Finset (Fin 4 → ZMod m)) {c : Fin 4 → ZMod m}
    (hc0 : c ∈ Λ0) (hcL : c ∉ cascadeLimit w bad Λ0) :
    (∃ d ∉ Λ0, Near (w - 1) c d) ∨
      ∃ i, ∃ e ∈ bad (cascade w bad Λ0 i), Near w c e := by
  classical
  have hstep : ∀ N, c ∈ cascade w bad Λ0 0 → c ∉ cascade w bad Λ0 N →
      ∃ k, c ∈ cascade w bad Λ0 k ∧ c ∉ cascade w bad Λ0 (k + 1) := by
    intro N h0 hN
    induction N with
    | zero => exact (hN h0).elim
    | succ N ih =>
      by_cases hN' : c ∈ cascade w bad Λ0 N
      · exact ⟨N, hN', hN⟩
      · exact ih hN'
  obtain ⟨k, hck, hck'⟩ := hstep (Fintype.card (Fin 4 → ZMod m)) (by simpa [cascade] using hc0) hcL
  set Λk := cascade w bad Λ0 k
  set A := Λk \ enlarge (bad Λk)
  by_cases hce : c ∈ enlarge (bad Λk)
  · obtain ⟨e, he, hec⟩ := mem_enlarge.1 hce
    exact Or.inr ⟨k, e, he, hec.symm.mono hw⟩
  · have hcA : c ∈ A := mem_sdiff.2 ⟨hck, hce⟩
    rw [cascade_succ, cascadeStep, fill, mem_sdiff] at hck'
    have hcU : c ∈ ((components Aᶜ).filter (IsSmall w)).biUnion hull :=
      Classical.not_not.1 fun h ↦ hck' ⟨hcA, h⟩
    obtain ⟨K, hKf, hcK⟩ := mem_biUnion.1 hcU
    obtain ⟨hKc, hKs⟩ := mem_filter.1 hKf
    obtain ⟨q, hqA, rfl⟩ := mem_components.1 hKc
    obtain ⟨d, hd, hqd⟩ := exists_linked_cascade_sdiff w bad Λ0 k q hqA
    have hdK : d ∈ hull (component Aᶜ q) :=
      subset_hull _ (mem_component.2 ⟨hqd.mem hqA, hqd⟩)
    have hcd : Near (w - 1) c d := near_of_mem_box hKs hcK hdK
    rcases hd with hd0 | ⟨i, -, hdi⟩
    · exact Or.inl ⟨d, hd0, hcd⟩
    · obtain ⟨e, he, hed⟩ := mem_enlarge.1 hdi
      exact Or.inr ⟨i, e, he, (hcd.trans hed.symm).mono (by omega)⟩

/-- **`lem:region-cascade`(vi)**: with `s = M R_{n+1} a_{n+1}` the side of the cubes of `𝗋_{n+1}`,
every point of `Λ^{(0)} \ Λ_{n+1}` lies within the `ℓ^∞`-distance `100 s` of a point of the
complement of `Λ^{(0)}` or within `102 s` of an end of a failing bond, a bond of `F` in a set
`𝖻^∂(Λ^{(i)})` of a stage of the cascade. -/
theorem dinf_le_of_mem_cascadeStart_sdiff_cascadeRegion {x : Site C.size}
    (hx : x ∈ (C.r (ord + 1) hk).unionSites (C.cascadeStart hk Ω R) \
      (C.r (ord + 1) hk).unionSites (C.cascadeRegion hk Ω R F)) :
    (∃ y ∉ (C.r (ord + 1) hk).unionSites (C.cascadeStart hk Ω R),
        Blocks.dinf x y ≤ 100 * (C.r (ord + 1) hk).side) ∨
      ∃ i, ∃ b ∈ C.bondsAtBoundary hk Ω
          (cascade 100 (C.badOf hk Ω F) (C.cascadeStart hk Ω R) i) ∩ F,
        Blocks.dinf x ((C.cells ord hk.le).centre b.2) ≤ 102 * (C.r (ord + 1) hk).side ∨
          Blocks.dinf x ((C.cells ord hk.le).centre (b.2 + unit _ b.1)) ≤
            102 * (C.r (ord + 1) hk).side := by
  rw [mem_sdiff, mem_unionSites, mem_unionSites] at hx
  rcases exists_cascade_removed 100 (by omega) (C.badOf hk Ω F) (C.cascadeStart hk Ω R) hx.1 hx.2
    with ⟨d, hd0, hcd⟩ | ⟨i, e, he, hce⟩
  · refine Or.inl ⟨(C.r (ord + 1) hk).centre d, ?_, ?_⟩
    · intro hmem
      exact hd0 (by rwa [mem_unionSites, CubeGrid.cubeOf_centre] at hmem)
    · have h1 : Blocks.dinf x ((C.r (ord + 1) hk).centre d) ≤
          ((C.r (ord + 1) hk).side - 1) / 2 + (C.r (ord + 1) hk).side * 99 :=
        Blocks.dinf_le_iff.2 fun μ ↦ by
          rw [CubeGrid.centre, cd_sub_blockCtr_le_iff (C.r (ord + 1) hk).side_mul_num
            (C.r (ord + 1) hk).odd_side]
          exact near_iff.1 hcd μ
      omega
  · obtain ⟨b, hb, hbe⟩ := Scales.mem_endCubes.1 he
    have hdist : ∀ z : Site C.size, (C.r (ord + 1) hk).cubeOf z = e →
        Blocks.dinf x z ≤ 102 * (C.r (ord + 1) hk).side := fun z hz ↦ by
      have h1 : Blocks.dinf x ((C.r (ord + 1) hk).centre e) ≤
          ((C.r (ord + 1) hk).side - 1) / 2 + (C.r (ord + 1) hk).side * 100 :=
        Blocks.dinf_le_iff.2 fun μ ↦ by
          rw [CubeGrid.centre, cd_sub_blockCtr_le_iff (C.r (ord + 1) hk).side_mul_num
            (C.r (ord + 1) hk).odd_side]
          exact near_iff.1 hce μ
      have h2 : Blocks.dinf z ((C.r (ord + 1) hk).centre e) ≤
          ((C.r (ord + 1) hk).side - 1) / 2 :=
        Blocks.dinf_le_iff.2 fun μ ↦ by
          have h0 : Blocks.cd ((C.r (ord + 1) hk).cubeOf z μ - e μ) ≤ 0 := by
            rw [hz, sub_self, Blocks.cd_zero]
          simpa [CubeGrid.centre] using
            (cd_sub_blockCtr_le_iff (C.r (ord + 1) hk).side_mul_num
              (C.r (ord + 1) hk).odd_side (z μ) (e μ) 0).2 h0
      have htri := Blocks.dinf_triangle x ((C.r (ord + 1) hk).centre e) z
      rw [Blocks.dinf_comm ((C.r (ord + 1) hk).centre e) z] at htri
      omega
    exact Or.inr ⟨i, b, hb, hbe.imp (hdist _) (hdist _)⟩

end CubeSystem

end WilsonLoop

end CoreLean
