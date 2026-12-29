module

public import CoreLean.WilsonLoop.Core.NewDataConstantBounds
public import CoreLean.WilsonLoop.Core.MinimiserSettingLocalised
public import CoreLean.WilsonLoop.Core.DensityConstants
public import CoreLean.WilsonLoop.Core.OperationHistory
public import CoreLean.WilsonLoop.Core.DomSeqNearScales
public import CoreLean.WilsonLoop.Core.OldTestsNewMinimiser
public import CoreLean.WilsonLoop.Core.StepComparison
public import CoreLean.WilsonLoop.Core.StepPlaquettes
public import CoreLean.WilsonLoop.Core.StepTopLayer

/-!
# The lower layers of the background after a step — `prop:history-regular`(ii)

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) bounds, in the proof of
`prop:history-regular`(ii), "a step from an order `n ≥ 1`", the plaquettes of the background
`U_{n+1}` of a label formed by a step from a label `ℓ` of the order `n` in the layers `j ≤ n` by
`lem:step-plaquettes`: the old background `U_n` (the background of `ℓ` for the data `V^o` of `ℓ`
which the step forms) and `U_{n+1}`, restricted to the common support `W⁺`, are both critical for
the old sequence, with the data `V^o` and the averages `V'` of `U_{n+1}`, which agree off the bonds
`𝖻(Ω_{n+1})` and are close on them (`lem:old-tests`(ii)); `lem:two-minimisers`(ii) gives

`(a_j/a_0)² |U_{n+1}(∂p) - 1| ≤ (a_j/a_0)² |U_n(∂p) - 1| + C₃₄ L^{-16 max {n-j-2, 0}} ε_n`

at a plaquette `p` for which `j` is the lowest index of a layer of the new label which contains a
corner of `p`: "a plaquette for which `j ≤ n` is the lowest index of a layer of the new label that
contains one of its corners has its corners in the layers `j` and `j + 1` of the old sequence, the
layers of the higher indices being farther away than a plaquette reaches, and in the old sequence
`j` is again the lowest index".

## Main statements

* `Blocks.DomSeq.sc_le_succ_of_mem_plaqCorners`: the scales of two corners of a plaquette differ by
  at most one.
* `Label.sc_eq_of_forall_mem_Ω_iff`: two labels have the same layer at a site where their domains
  agree.
* `Label.sc_mem_plaqCorners_of_step`: the corners of a plaquette whose lowest index of a layer of
  the new label is `j ≤ n` lie in the layers `j` and `j + 1` of the old sequence.
* `Label.layerBonds_step_self`: the layer `n` of the new sequence is that of the old one without
  `𝖻(Ω_{n+1})`.
* `Label.averages_backgroundField_step_apply`: off `𝖻(Ω_{n+1})`, the averages `V'` of the new
  background on the layers of the old sequence are the data `V^o` of the old label.
* `HistoryTests.fieldAverage_backgroundField_step_eq`: on `𝖻(Ω_{n+1})`, they are the field
  `V^{(n)}` of `lem:old-tests`(ii).
* `DensityConstants.stepLayerIncrement`: the increment of the lower layers at a step from `n ≥ 1`
  (`HistoryNumbers.StepLayerIncrement`), with `C₃₄ = 40 C_c C₁₂` (`40 = 4 C_p`, `C_p = 10`).
* `Scales.bondsMeetingFamily`: the bonds of all the orders which meet a set, the set `𝖻(Ω_{n+1})`
  of `lem:step-plaquettes`.

## References

* Core, `prop:history-regular`(ii) and its proof, `lem:step-plaquettes`,
  `eq:step-plaquettes-data`, `lem:two-minimisers`(ii), `lem:old-tests`(ii), `prop:comparison`(i),
  `def:sequence`.
-/

@[expose] public section

open Finset

namespace CoreLean

/-! ### The scales of neighbouring sites -/

namespace Blocks.DomSeq

variable {M : ℕ} [NeZero M] (S : DomSeq M)

/-- **The scales of two corners of a plaquette differ by at most one**, if `RM ≥ 1`: the corners
are at the `ℓ^∞`-distance at most `1` (`touch_of_corners`), and upstream's `near` bounds the
scales of two sites at the distance at most `3`. -/
theorem sc_le_succ_of_mem_plaqCorners (hRM : 1 ≤ S.RM) {x : Site M} {μ ν : Fin 4} (hμν : μ ≠ ν)
    {y z : Site M} (hy : y ∈ WilsonLoop.plaqCorners x μ ν) (hz : z ∈ WilsonLoop.plaqCorners x μ ν) :
    S.sc z ≤ S.sc y + 1 :=
  S.near hRM <| (dinf_le_iff.2 <| WilsonLoop.Cubes.near_iff.1 <|
    WilsonLoop.touch_of_corners hμν (by simpa [WilsonLoop.plaqCorners] using hy)
      (by simpa [WilsonLoop.plaqCorners] using hz)).trans (by norm_num)

end Blocks.DomSeq

namespace WilsonLoop

/-! ### The bonds of all the orders which meet a set -/

namespace Scales

variable (S : Scales)

/-- **The bonds of the lattices `T^{(i)}` which meet a set `Ω`**, as a family over the orders
`i` (`bondsMeeting` at `i ≤ k`, and empty above `k`): the set `S₂ = 𝖻(Ω_{n+1})` of
`lem:two-minimisers`(ii) in the proof of `lem:step-plaquettes` (Core), for `Ω = Ω_{n+1}`. -/
def bondsMeetingFamily (Ω : Finset (Site S.size)) (i : ℕ) : Set (Fin 4 × Site (S.cellNum i)) :=
  if hi : i ≤ S.k then (S.bondsMeeting i hi Ω : Set _) else ∅

variable {S}

/-- At the orders `i ≤ k` the family is `bondsMeeting`. -/
theorem bondsMeetingFamily_of_le {Ω : Finset (Site S.size)} {i : ℕ} (hi : i ≤ S.k) :
    S.bondsMeetingFamily Ω i = S.bondsMeeting i hi Ω := by
  simp only [bondsMeetingFamily, hi, ↓reduceDIte]

/-- Above the order `k` the family is empty. -/
@[simp]
theorem bondsMeetingFamily_of_lt {Ω : Finset (Site S.size)} {i : ℕ} (hi : S.k < i) :
    S.bondsMeetingFamily Ω i = ∅ := by
  simp only [bondsMeetingFamily, not_le.2 hi, ↓reduceDIte]

@[simp]
theorem mem_bondsMeetingFamily {Ω : Finset (Site S.size)} {i : ℕ} (hi : i ≤ S.k)
    {b : Fin 4 × Site (S.cellNum i)} :
    b ∈ S.bondsMeetingFamily Ω i ↔ b ∈ S.bondsMeeting i hi Ω := by
  rw [bondsMeetingFamily_of_le hi, mem_coe]

end Scales

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem}

/-! ### A support with given sites -/

namespace DomainSeq.Support

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {eM₁ : ℕ}
  {heM₁ : eM₁ ≤ S.mT + S.k} {R₂ : ℕ}

/-- **A copy of a support with its sites given by a set equal to them**, so that its sites are
that set definitionally: the fields on the sites of the copy are the fields on the set.  Its home
is next to `DomainSeq.Support` (`Core/SequenceSupport.lean`). -/
def copy (W : D.Support eM₁ heM₁ R₂) (s : Finset (Site S.size)) (hs : s = W.sites) :
    D.Support eM₁ heM₁ R₂ where
  sites := s
  isUnion := hs ▸ W.isUnion
  mem_of_dinf_le := hs ▸ W.mem_of_dinf_le

@[simp]
theorem copy_sites (W : D.Support eM₁ heM₁ R₂) (s : Finset (Site S.size)) (hs : s = W.sites) :
    (W.copy s hs).sites = s :=
  rfl

theorem copy_eq (W : D.Support eM₁ heM₁ R₂) (s : Finset (Site S.size)) (hs : s = W.sites) :
    W.copy s hs = W :=
  Support.ext hs

end DomainSeq.Support

/-! ### The layers of a label and of a step from it -/

namespace Label

variable {n : ℕ} (ℓ : Label C n)

/-- The sites of the sequence of a label of the order `n` have scales at most `n`: `Ω_{n+1}` is
empty. -/
theorem sc_le (z : Site C.size) : ℓ.toDomainSeq.toDomSeq.sc z ≤ n := by
  by_contra h
  have hz := (Blocks.DomSeq.mem_iff ℓ.toDomainSeq.toDomSeq z (n + 1)).2 (by omega)
  rw [DomainSeq.mem_toDomSeq_Ω] at hz
  change z ∈ ℓ.Ω (n + 1) at hz
  rw [ℓ.Ω_of_lt _ n.lt_succ_self] at hz
  exact notMem_empty _ hz

/-- A site lies in a layer of an index at least `j` of the sequence of a label iff it lies in
`Ω_j`. -/
theorem le_sc_iff {j : ℕ} {z : Site C.size} : j ≤ ℓ.toDomainSeq.toDomSeq.sc z ↔ z ∈ ℓ.Ω j := by
  rw [← Blocks.DomSeq.mem_iff, DomainSeq.mem_toDomSeq_Ω]
  rfl

/-- **Two labels have the same layer at a site where their domains `Ω_j`, `j ≤ n`, agree**, if
that layer of the second one is at most `n`, the order of the first. -/
theorem sc_eq_of_forall_mem_Ω_iff {m : ℕ} {ℓ' : Label C m} {z : Site C.size}
    (hz : ℓ'.toDomainSeq.toDomSeq.sc z ≤ n) (h : ∀ j ≤ n, z ∈ ℓ'.Ω j ↔ z ∈ ℓ.Ω j) :
    ℓ.toDomainSeq.toDomSeq.sc z = ℓ'.toDomainSeq.toDomSeq.sc z := by
  have h₁ := ℓ.le_sc_iff.2 ((h _ hz).1 (ℓ'.le_sc_iff.1 le_rfl))
  rcases hz.lt_or_eq with hzn | hzn
  · have h₂ := mt ℓ.le_sc_iff.1 (mt (h _ hzn).2 (mt ℓ'.le_sc_iff.2 (by omega)))
    omega
  · exact le_antisymm (hzn ▸ ℓ.sc_le z) h₁

/-- `RM ≥ 1` for the sequence of a label. -/
theorem one_le_toDomSeq_RM : 1 ≤ ℓ.toDomainSeq.toDomSeq.RM := by
  rw [DomainSeq.toDomSeq_RM]
  exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by norm_num) (pow_pos C.L_pos _).ne')

variable {hk : n < C.k} (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1))

/-- **A step keeps the layers below its new domain**: for `j ≤ n`, a site lies in a layer of an
index at least `j` of the new sequence iff it does in the old one (`Ω_j` is kept). -/
theorem le_sc_step_iff {j : ℕ} (hj : j ≤ n) (z : Site C.size) :
    j ≤ (ℓ.step σ hLR).toDomainSeq.toDomSeq.sc z ↔ j ≤ ℓ.toDomainSeq.toDomSeq.sc z := by
  rw [le_sc_iff, le_sc_iff, ℓ.step_Ω_of_ne σ hLR (by omega)]

/-- **A site of the layer `j ≤ n` of the new sequence lies in the layer `j` of the old one.** -/
theorem sc_eq_of_sc_step_eq {j : ℕ} (hj : j ≤ n) {z : Site C.size}
    (h : (ℓ.step σ hLR).toDomainSeq.toDomSeq.sc z = j) : ℓ.toDomainSeq.toDomSeq.sc z = j :=
  (ℓ.sc_eq_of_forall_mem_Ω_iff (h.trans_le hj) fun _ hi ↦ by
    rw [ℓ.step_Ω_of_ne σ hLR (by omega)]).trans h

/-- **The corners of a plaquette at a step** (Core, the proof of `prop:history-regular`(ii), "a step
from an order `n ≥ 1`"): if the corners of a plaquette lie in layers of indices at least `j ≤ n` of
the new sequence, and one of them, `y`, in the layer `j`, then the corners lie in the layers `j` and
`j + 1` of the old sequence, `y` in the layer `j`: the layers of the higher indices are farther away
than a plaquette reaches (`Blocks.DomSeq.sc_le_succ_of_mem_plaqCorners`). -/
theorem sc_mem_plaqCorners_of_step {j : ℕ} (hj : j ≤ n) {x : Site C.size} {μ ν : Fin 4}
    (hμν : μ ≠ ν) (hjz : ∀ z ∈ plaqCorners x μ ν, j ≤ (ℓ.step σ hLR).toDomainSeq.toDomSeq.sc z)
    {y : Site C.size} (hy : y ∈ plaqCorners x μ ν)
    (hyj : (ℓ.step σ hLR).toDomainSeq.toDomSeq.sc y = j) :
    ∀ z ∈ plaqCorners x μ ν,
      j ≤ ℓ.toDomainSeq.toDomSeq.sc z ∧ ℓ.toDomainSeq.toDomSeq.sc z ≤ j + 1 := fun z hz ↦
  ⟨(ℓ.le_sc_step_iff σ hLR hj z).1 (hjz z hz), ℓ.sc_eq_of_sc_step_eq σ hLR hj hyj ▸
    ℓ.toDomainSeq.toDomSeq.sc_le_succ_of_mem_plaqCorners ℓ.one_le_toDomSeq_RM hμν hy hz⟩

/-- **The layer `n` of the new sequence is the layer `n` of the old one without `𝖻(Ω_{n+1})`**
(Core, the proof of `lem:step-plaquettes`): the bonds of `T^{(n)}` with an end in `Ω_n` and none in
`Ω_{n+1}`. -/
theorem layerBonds_step_self :
    (ℓ.step σ hLR).toDomainSeq.layerBonds n hk.le =
      ℓ.toDomainSeq.layerBonds n hk.le \ C.stepBonds hk σ.region := by
  rw [DomainSeq.layerBonds_eq_sdiff, ℓ.layerBonds_self]
  change C.bondsMeeting n hk.le ((ℓ.step σ hLR).Ω n) \
    C.bondsMeeting n hk.le ((ℓ.step σ hLR).Ω (n + 1)) = _
  rw [ℓ.step_Ω_of_ne σ hLR (by omega), ℓ.step_Ω_succ σ hLR]

/-- `Ω^∼_{n+1}` lies in the domain `Ω_n` of the label. -/
theorem unionSites_enlarge_region_subset_Ω :
    (C.r (n + 1) hk).unionSites (Cubes.enlarge (σ.region : Finset (C.r (n + 1) hk).Idx)) ⊆
      ℓ.Ω n :=
  (unionSites_enlarge_subset_Λ_of_mem_newRegions σ.region.2).trans (ℓ.Λ_subset_Ω n)

/-- **The bonds of `𝖻(Ω_{n+1})` lie in `Ω^∼_{n+1}`**: a bond of `T^{(n)}` with an end in `Ω_{n+1}`
has its other end within `a_n` of it, and `Ω_{n+1}` is a cube of `𝗋_{n+1}` away from the
complement of `Ω^∼_{n+1}`. -/
theorem stepBonds_subset_bondsWithin :
    C.stepBonds hk σ.region ⊆ C.bondsWithin n hk.le
      ((C.r (n + 1) hk).unionSites (Cubes.enlarge (σ.region : Finset (C.r (n + 1) hk).Idx))) := by
  have hd := CubeGrid.distGE_unionSites_enlargeIter (C.r (n + 1) hk)
    (σ.region : Finset (C.r (n + 1) hk).Idx) 0 1
  rw [one_mul] at hd
  exact Scales.bondsMeeting_subset_bondsWithin hk.le
    (CubeGrid.unionSites_mono (Cubes.subset_enlarge _)) hd (C.pow_le_r_side n.le_succ hk)

/-- **The bonds of a layer of a label which meet the new domain `Ω_{n+1}` belong to the layer
`n`**: the layers below `n` have no end in `Ω_n ⊇ Ω_{n+1}`, and those above `n` are empty. -/
theorem eq_of_mem_layerBonds_of_mem_bondsMeeting {i : ℕ} (hi : i ≤ C.k)
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ ℓ.toDomainSeq.layerBonds i hi)
    (hbO : b ∈ C.bondsMeeting i hi ((ℓ.step σ hLR).Ω (n + 1))) : i = n := by
  rcases lt_trichotomy i n with hin | rfl | hni
  · have hsub : (ℓ.step σ hLR).Ω (n + 1) ⊆ ℓ.toDomainSeq.Ω (i + 1) := by
      rw [ℓ.step_Ω_succ σ hLR]
      exact (CubeGrid.unionSites_mono (Cubes.subset_enlarge _)).trans
        ((ℓ.unionSites_enlarge_region_subset_Ω σ).trans (ℓ.toDomainSeq.Ω_anti hin))
    obtain ⟨-, h₁, h₂⟩ := (DomainSeq.mem_layerBonds _).1 hb
    rcases Scales.mem_bondsMeeting.1 hbO with h | h
    · exact absurd (hsub h) h₁
    · exact absurd (hsub h) h₂
  · rfl
  · exact absurd hb (ℓ.toDomainSeq.notMem_layerBonds_of_lt (ℓ.Ω_of_lt _ n.lt_succ_self) hi hni b)

/-- **A bond of a layer of a label off the new domain `Ω_{n+1}` is a bond of the same layer of the
new sequence** (`layerBonds_step_of_lt`, `layerBonds_step_self`). -/
theorem mem_layerBonds_step_of_notMem_bondsMeeting {i : ℕ} (hi : i ≤ C.k)
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ ℓ.toDomainSeq.layerBonds i hi)
    (hbO : b ∉ C.bondsMeeting i hi ((ℓ.step σ hLR).Ω (n + 1))) :
    b ∈ (ℓ.step σ hLR).toDomainSeq.layerBonds i hi := by
  rcases lt_trichotomy i n with hin | rfl | hni
  · rwa [ℓ.layerBonds_step_of_lt σ hLR hi hin]
  · rw [ℓ.layerBonds_step_self σ hLR]
    rw [ℓ.step_Ω_succ σ hLR] at hbO
    exact mem_sdiff.2 ⟨hb, hbO⟩
  · exact absurd hb (ℓ.toDomainSeq.notMem_layerBonds_of_lt (ℓ.Ω_of_lt _ n.lt_succ_self) hi hni b)

variable [CompactSpace G.carrier] {r : ℝ} {P : CubeTestParams C G} {𝔱 : TransportRule G C.toScales}

/-- **Off `𝖻(Ω_{n+1})`, the averages of the new background are the old data** (Core, the proof of
`lem:step-plaquettes`: "on a bond of a layer below `n`, and on a bond of the layer `Γ_n` of the new
sequence, `V'` is the datum `V` of `U_{n+1}`, which is `V^o`"): at a step, if the background of the
new label has the data `V` (`fieldsWithData`) and `V_n` equals `V` on the layer `n` of the new
sequence, then at a bond of a layer of the old sequence in the set `W⁺` of the new label with no end
in `Ω_{n+1}` the average of the new background is the datum of `V^o`, the data of the old label
which equal `V` below `n` and `V_n` on the layer `n`. -/
theorem averages_backgroundField_step_apply {V : Data G C.toScales}
    (hmin : (ℓ.step σ hLR).background P 𝔱 V ∈
      fieldsWithData P.hr (ℓ.step σ hLR).toDomainSeq (ℓ.step σ hLR).supportPlus V)
    {Vn : GField G (C.cellNum n)}
    (hVn : ∀ b ∈ (ℓ.step σ hLR).toDomainSeq.layerBonds n hk.le, Vn b.1 b.2 = V n b.1 b.2)
    {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ ℓ.toDomainSeq.layerBonds i hi)
    (hbO : b ∉ C.bondsMeeting i hi ((ℓ.step σ hLR).Ω (n + 1)))
    (h₁ : (C.cells i hi).centre b.2 ∈ (ℓ.step σ hLR).supportPlus)
    (h₂ : (C.cells i hi).centre (b.2 + unit _ b.1) ∈ (ℓ.step σ hLR).supportPlus) :
    Data.averages P.hr ((ℓ.step σ hLR).backgroundField P 𝔱 V) i b.1 b.2 =
      Function.update V n Vn i b.1 b.2 := by
  have hb' := ℓ.mem_layerBonds_step_of_notMem_bondsMeeting σ hLR hi hb hbO
  rw [Data.averages_apply_of_le _ _ hi, backgroundField, hmin i hi b hb' h₁ h₂]
  rcases eq_or_ne i n with rfl | hin
  · rw [Function.update_self]
    exact (hVn b hb').symm
  · rw [Function.update_of_ne hin]

end Label

/-! ### The averages of the new background on `𝖻(Ω_{n+1})` -/

namespace HistoryTests

variable [NeZero N] [CompactSpace G.carrier] (H : HistoryTests C G) {n : ℕ} {ℓ : Label C n}
  {hk : n < C.k} (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) {V : Data G C.toScales}
  {Vn : GField G (C.cellNum n)} {W : Finset (Site C.size)} {B₃ : ℝ}

/-- **On `𝖻(Ω_{n+1})`, the average of the order `n` of the new background is `V^{(n)}`** (Core,
the proof of `lem:step-plaquettes`: "the remaining bonds of the layer `n` of the old sequence are
those of `𝖻(𝒪)`, on which `V' = M^n(U_{n+1}) = V^{(n)}`"): at a step, under the hypotheses of
`eqOnBondsIn_backgroundField_step_stepMinimiser`, the background of the new label and `U_{n+1}`
agree on the set `W⁺` of the new label, which contains the blocks of the bonds of `𝖻(Ω_{n+1})`, by
its collar about `Ω₁ ⊇ Ω_{n+1}` (`DomainSeq.HasCollar.bondCells_subset`). -/
theorem fieldAverage_backgroundField_step_eq
    (hV : (Data.afterStep H.cubeTest.hr n hk V Vn).EqOnLayers (ℓ.step σ hLR).toDomainSeq
      (ℓ.step σ hLR).supportPlus V)
    (hW : (ℓ.step σ hLR).toDomainSeq.HasCollar W) (hWW : (ℓ.step σ hLR).supportPlus ⊆ W)
    (HW : (ℓ.step σ hLR).toDomainSeq.MinimiserUniquenessHyp H.cubeTest.hr W H.cubeTest.hG
      H.cubeTest.a₀v H.cubeTest.a₁v B₃)
    (HWp : (ℓ.step σ hLR).toDomainSeq.MinimiserUniquenessHyp H.cubeTest.hr
      (ℓ.step σ hLR).supportPlus H.cubeTest.hG H.cubeTest.a₀v H.cubeTest.a₁v B₃)
    (hreg : IsRegularData H.cubeTest.hr (ℓ.step σ hLR).toDomainSeq W
      (Data.afterStep H.cubeTest.hr n hk V Vn) H.cubeTest.a₁v)
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ C.stepBonds hk σ.region) :
    fieldAverage C.toScales H.cubeTest.hr n hk.le
        ((ℓ.step σ hLR).backgroundField H.cubeTest H.𝔱 V) b.1 b.2 =
      H.stepEvaluationField ℓ σ hLR W V Vn b.1 b.2 := by
  have heq := H.eqOnBondsIn_backgroundField_step_stepMinimiser σ hLR hV hW hWW HW HWp hreg
  have hcells : C.bondCells hk.le b ⊆ (ℓ.step σ hLR).supportPlus :=
    (ℓ.step σ hLR).hasCollar_supportPlus.bondCells_subset C.two_mul_L_le_mul_pow_eM hk.le
      (Nat.succ_pos n) n.le_succ (by
        change b ∈ C.bondsMeeting n hk.le ((ℓ.step σ hLR).Ω (n + 1))
        rwa [ℓ.step_Ω_succ σ hLR])
  rw [stepEvaluationField_eq]
  exact fieldAverage_apply_congr_of_bondCells C.toScales _ hk.le b fun μ x hx hx' ↦
    heq (μ, x) (mem_bondsIn.2 ⟨hcells hx, hcells hx'⟩)

end HistoryTests

namespace OldTestsConstants.NewBackgroundHolds

variable [NeZero N] [CompactSpace G.carrier] {O : OldTestsConstants} {H : HistoryTests C G}
  {eM₁ R₂ : ℕ} {B₃ : ℝ} {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
  {hLR : 27 < 8 * C.L * C.R (n + 1)} {V : Data G C.toScales} {Vn : GField G (C.cellNum n)}
  {heM₁ : eM₁ ≤ C.mT + C.k}

/-- **`eq:step-plaquettes-data` on the background of the label of the step** (Core,
`lem:old-tests`(ii), third assertion, with the proof of `lem:step-plaquettes`): at a step, under
the hypotheses of `lem:old-tests`(ii) on a support `W` of the new sequence which contains `W⁺` and
those of `HistoryTests.eqOnBondsIn_backgroundField_step_stepMinimiser`, the average `V'` of the
order `n` of the background of the new label has `‖V_n(b) V'(b)⁻¹ - 1‖ ≤ C₁₂ ε_n` on
`𝖻(Ω_{n+1})`, where it is `V^{(n)}` (`HistoryTests.fieldAverage_backgroundField_step_eq`). -/
theorem bondDeviation_backgroundField_step_le (h : O.NewBackgroundHolds H eM₁ R₂ B₃)
    (W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂) {ε B₃' : ℝ}
    (hnum : H.OldTestsNumbers O n) (hT : H.StepTestsPass ℓ σ Vn)
    (hO : H.OldTestsRegular O ℓ σ hLR Vn V W ε)
    (hV : (Data.afterStep H.cubeTest.hr n hk V Vn).EqOnLayers (ℓ.step σ hLR).toDomainSeq
      (ℓ.step σ hLR).supportPlus V)
    (hM : 2 ≤ R₂ * C.L ^ eM₁) (hWW : (ℓ.step σ hLR).supportPlus ⊆ W.sites)
    (HW : (ℓ.step σ hLR).toDomainSeq.MinimiserUniquenessHyp H.cubeTest.hr W.sites H.cubeTest.hG
      H.cubeTest.a₀v H.cubeTest.a₁v B₃')
    (HWp : (ℓ.step σ hLR).toDomainSeq.MinimiserUniquenessHyp H.cubeTest.hr
      (ℓ.step σ hLR).supportPlus H.cubeTest.hG H.cubeTest.a₀v H.cubeTest.a₁v B₃')
    (hreg : IsRegularData H.cubeTest.hr (ℓ.step σ hLR).toDomainSeq W.sites
      (Data.afterStep H.cubeTest.hr n hk V Vn) H.cubeTest.a₁v)
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ C.stepBonds hk σ.region) :
    bondDeviation Vn (fieldAverage C.toScales H.cubeTest.hr n hk.le
        ((ℓ.step σ hLR).backgroundField H.cubeTest H.𝔱 V)) b ≤
      ENNReal.ofReal O.C₁₂ * H.ε n := by
  rw [bondDeviation_congr rfl (H.fieldAverage_backgroundField_step_eq σ hLR hV (W.hasCollar hM)
    hWW HW HWp hreg hb)]
  exact h.bondDeviation_le n hk ℓ σ hLR Vn V heM₁ W ε hnum hT hO b hb

end OldTestsConstants.NewBackgroundHolds

/-! ### The lower layers after a step -/

namespace OperationConstants

variable [NeZero N] [CompactSpace G.carrier] (c : OperationConstants C G)

/-- **The increment of the lower layers at a step from `n ≥ 1`** (Core, the proof of
`prop:history-regular`(ii), "a step from an order `n ≥ 1`", with `lem:step-plaquettes`): under the
hypotheses of `lem:old-tests` at every step with `ε̂ = δ_n` (`OldTestsAlongSteps`), with
`lem:two-minimisers`(ii) at the numbers `Kd`, `Q` (`MinimiserConstants.TwoMinimisersComparison`),
the rate `32 log L ≤ 27 δ₂ M_c`, the regularity constant `δ_n ≤ ε_⋆` and `eq:step-plaquettes-data`'s
smallness `C₁₂ ε_n ≤ r_G`, `4 C₁₂ ε_n ≤ 8 C_s B₃ a_∘` at the orders `1 ≤ n < k`, a step from `n ≥ 1`
adds at most `C₃₄ L^{-16 max {n-j-2, 0}} ε_n` to the plaquettes of the layers `j ≤ n` whose old
bound is at most `c_p` (`HistoryNumbers.StepLayerIncrement`), with `C₃₄ = 40 C_c C₁₂`, the Core's
`C₃₄ = 4 C_p C_c C₁₂` with `C_p = 10`.

The old background `U_n` and the new one `U_{n+1}`, restricted to `W⁺` (the same for the two
labels, `Label.supportPlus_step_of_one_le`), are critical for the old sequence with the data `V^o`
and the averages `V'` of `U_{n+1}` (`Label.isCritical_background`,
`Label.isCritical_restrict_backgroundField_step`); these agree off the bonds `𝖻(Ω_{n+1})`
(`Label.averages_backgroundField_step_apply`) and are `C₁₂ ε_n`-close on them
(`NewBackgroundHolds.bondDeviation_backgroundField_step_le`), and the corners of the plaquette lie
in the layers `j` and `j + 1` of the old sequence (`Label.sc_mem_plaqCorners_of_step`), so that
`lem:step-plaquettes` applies (`TwoMinimisersComparison.stepPlaquettes`). -/
theorem stepLayerIncrement {O : OldTestsConstants} {δ : ℕ → ℝ} (h : c.OldTestsAlongSteps O δ)
    {Kd : BackgroundFieldNumbers} {Q : LocalisedBackgroundConstants}
    (h₂ : c.minimiser.TwoMinimisersComparison c.hr c.hG c.eMc Kd Q)
    (hδ₂ : 32 * Real.log C.L ≤ 27 * Q.δ₂ * (C.L : ℝ) ^ c.eMc)
    (hεStar : ∀ n < C.k, 1 ≤ n → δ n ≤ c.minimiser.εStar Kd c.eMc)
    (hrG : ∀ n < C.k, 1 ≤ n → O.C₁₂ * (c.ε n).toReal ≤ c.r)
    (hsmall : ∀ n < C.k, 1 ≤ n →
      4 * (O.C₁₂ * (c.ε n).toReal) ≤ 8 * Q.Cs * c.minimiser.B₃ * Q.aCirc) :
    c.historyNumbers.StepLayerIncrement (twoMinimisersThreshold N) (40 * Q.Cc * O.C₁₂) := by
  intro n ℓ f hk σ hLR β hn₁ hβ hfβ V hV _ j hj x μ ν hμν hW hjz hjz'
  obtain ⟨Vn, hVa, hold, hχ, hT, W, hWs, hOR⟩ := h.exists_oldTestsRegular f hk σ hLR hV
  have hn := h.oldTestsNumbers n hk
  have hS := h.minimiserSetting hk
  have hH := h.holds hk
  have hsupp := ℓ.supportPlus_step_of_one_le σ hLR hn₁
  -- `δ_n ≤ ε' ≤ a^v_1`
  have hδ₀ := h.δ_nonneg hk
  have hδε := c.historyTests.self_le_newDataConstant hn.κs_pos.le hδ₀
  have ha₁ : c.historyTests.newDataConstant (δ n) ≤ c.historyTests.cubeTest.a₁v :=
    (h.isOldTestsChoice.isC₈Choice.newDataConstant_le_a₁v hS.L_eq hn
      hOR.toOldTestsParams).trans_eq hS.a₁v_eq.symm
  -- the old data are regular on `W⁺` with `δ_n` (the part (i))
  have hreg₁ : IsRegularData c.hr ℓ.toDomainSeq ℓ.supportPlus (Function.update V n Vn) (δ n) :=
    h.historyRegular.isRegularData hn₁ (h.δ_mono n hk) f hold.hasHistory (by rwa [Function.update_self])
  -- the new data are regular on `W⁺` with `ε'` (`lem:old-tests`(ii))
  have hVeq : (Data.afterStep c.historyTests.cubeTest.hr n hk V Vn).EqOnLayers
      (ℓ.step σ hLR).toDomainSeq
      (ℓ.step σ hLR).supportPlus V := ⟨fun i hi b hb _ _ ↦ hVa i hi b hb⟩
  have hWW : (ℓ.step σ hLR).supportPlus ⊆ W.sites :=
    hWs ▸ ℓ.supportPlus_step_subset_stepSupport (hn.fifty_le_R.trans' (by norm_num)) σ
  have hnew := (hH.oldTestsNewRegular hn hT.plaquetteTestProduct_ne_zero hOR).isRegularData
  have hreg₂ : IsRegularData c.hr (ℓ.step σ hLR).toDomainSeq (ℓ.step σ hLR).supportPlus V
      (c.historyTests.newDataConstant (δ n)) :=
    (hVeq.isRegularData_iff C.two_mul_L_le_mul_pow_eM (ℓ.step σ hLR).hasCollar_supportPlus).1
      fun i hi p hp hpW ↦ hnew i hi p hp (hpW.trans hWW)
  -- `thm:minimiser` on `W⁺` for the two sequences, and on `W`
  obtain ⟨Wp, hWp⟩ := hS.exists_support_toDomainSeq_eq_supportPlus ℓ
  have Hold := (hS.minimiserHyp_supportPlus ℓ).toMinimiserUniquenessHyp
  have Hnew := (hS.minimiserHyp_supportPlus (ℓ.step σ hLR)).toMinimiserUniquenessHyp
  have HW := (hS.minimiserHyp hS.eMc_le_eM _ W).toMinimiserUniquenessHyp
  have hreg := hnew.mono ha₁
  -- the two critical configurations
  have hU₁ := ℓ.isCritical_background (by omega) c.historyTests.cubeTest c.historyTests.𝔱 Hold
    hδ₀ (hδε.trans ha₁) hreg₁
  have hU₂ := ℓ.isCritical_restrict_backgroundField_step σ hLR hn₁ c.historyTests.cubeTest
    c.historyTests.𝔱 Hnew (hδ₀.trans hδε) ha₁ hreg₂
  -- the corners of the plaquette in the old sequence, and its old bound
  obtain ⟨y, hy, hyj⟩ := hjz'
  have hj' := ℓ.sc_mem_plaqCorners_of_step σ hLR hj hμν hjz hy hyj
  have hW' : plaqCorners x μ ν ⊆ ℓ.supportPlus := hsupp ▸ hW
  have hp := hfβ hn₁ (Function.update V n Vn) hold (by rwa [Function.update_self]) j hj x μ ν hμν
    hW' (fun z hz ↦ (hj' z hz).1) ⟨y, hy, ℓ.sc_eq_of_sc_step_eq σ hLR hj hyj⟩
  -- the bonds `𝖻(Ω_{n+1})`, the data off them and their deviation on them
  set 𝒪 := C.bondsMeetingFamily ((ℓ.step σ hLR).Ω (n + 1))
  have hmem𝒪 {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)} :
      b ∈ 𝒪 i ↔ b ∈ C.bondsMeeting i hi ((ℓ.step σ hLR).Ω (n + 1)) :=
    Scales.mem_bondsMeetingFamily hi
  have hO : ∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi, b ∈ 𝒪 i →
      ∀ y ∈ bondEnds b, n ≤ ℓ.toDomainSeq.toDomSeq.sc ((C.cells i hi).centre y) := by
    intro i hi b hb hb𝒪 y hy
    rw [hmem𝒪 hi] at hb𝒪
    obtain rfl := ℓ.eq_of_mem_layerBonds_of_mem_bondsMeeting σ hLR hi hb hb𝒪
    rw [ℓ.step_Ω_succ σ hLR] at hb𝒪
    obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 (ℓ.stepBonds_subset_bondsWithin σ hb𝒪)
    refine (Blocks.DomSeq.mem_iff _ _ _).1 ((DomainSeq.mem_toDomSeq_Ω _).2 ?_)
    rcases Sym2.mem_iff.1 hy with rfl | rfl
    · exact ℓ.unionSites_enlarge_region_subset_Ω σ h₁
    · exact ℓ.unionSites_enlarge_region_subset_Ω σ h₂
  have hVO : ∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi, b ∉ 𝒪 i →
      (C.cells i hi).centre b.2 ∈ (Wp.copy ℓ.supportPlus hWp.symm).sites →
      (C.cells i hi).centre (b.2 + unit _ b.1) ∈ (Wp.copy ℓ.supportPlus hWp.symm).sites →
        Data.averages c.hr
          ((ℓ.step σ hLR).backgroundField c.historyTests.cubeTest c.historyTests.𝔱 V) i
          b.1 b.2 = (Function.update V n Vn) i b.1 b.2 := fun i hi b hb hb𝒪 h₁ h₂ ↦
    ℓ.averages_backgroundField_step_apply σ hLR ((ℓ.step σ hLR).isMinimal_background (by omega)
      c.historyTests.cubeTest c.historyTests.𝔱 Hnew ha₁ hreg₂).1.2
      (Vn := Vn) (fun b hb ↦ by rw [← hVa n hk.le b hb, Data.afterStep_self]) hi hb
      ((hmem𝒪 hi).not.1 hb𝒪) (hsupp.ge h₁) (hsupp.ge h₂)
  have hdev : ∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi, b ∈ 𝒪 i →
      bondDeviation ((Function.update V n Vn) i) (Data.averages c.hr
        ((ℓ.step σ hLR).backgroundField c.historyTests.cubeTest c.historyTests.𝔱 V) i) b ≤
        ENNReal.ofReal (O.C₁₂ * (c.ε n).toReal) := by
    intro i hi b hb hb𝒪
    rw [hmem𝒪 hi] at hb𝒪
    obtain rfl := ℓ.eq_of_mem_layerBonds_of_mem_bondsMeeting σ hLR hi hb hb𝒪
    rw [ℓ.step_Ω_succ σ hLR] at hb𝒪
    rw [Function.update_self, Data.averages_apply_of_le _ _ hi,
      ENNReal.ofReal_mul O.C₁₂_nonneg, ENNReal.ofReal_toReal
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h.ε_le _ hk))]
    exact hH.toNewBackgroundHolds.bondDeviation_backgroundField_step_le W hn hT hOR hVeq
      c.minimiser.two_le_R₂_mul_M₁ hWW HW Hnew hreg hb𝒪
  have hstep := h₂.stepPlaquettes hδ₂ rfl (Wp.copy ℓ.supportPlus hWp.symm)
    (hS.fits hS.eMc_le_eM (by norm_num) _) hS.eMc_le_eM le_rfl hU₁ hU₂
    (hreg₁.mono (hεStar n hk hn₁)) 𝒪 hO hVO
    (mul_nonneg O.C₁₂_nonneg ENNReal.toReal_nonneg) hdev (hrG n hk hn₁) (hsmall n hk hn₁) hW' hj'
    (hp.trans (hβ j hj))
  -- `U_{n+1}` on `W⁺`, continued by the datum of its averages, is `U_{n+1}`
  have hU : (SupportField.restrict ℓ.supportPlus
      ((ℓ.step σ hLR).backgroundField c.historyNumbers.cubeTest c.historyNumbers.𝔱 V)).extend
      (Data.averages c.hr ((ℓ.step σ hLR).backgroundField c.historyNumbers.cubeTest
        c.historyNumbers.𝔱 V)).background =
      (ℓ.step σ hLR).backgroundField c.historyNumbers.cubeTest c.historyNumbers.𝔱 V := by
    rw [Data.background_averages, SupportField.extend_restrict]
  rw [← hU]
  exact hstep.trans (add_le_add hp le_rfl)

end OperationConstants

end WilsonLoop

end CoreLean
