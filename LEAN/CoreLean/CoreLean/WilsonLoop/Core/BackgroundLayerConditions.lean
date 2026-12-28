module

public import CoreLean.WilsonLoop.Core.CriticalCurrent
public import CoreLean.WilsonLoop.Core.DomainSites
public import CoreLean.WilsonLoop.Core.HistoryLayerPlaquettes
public import CoreLean.WilsonLoop.Core.InteriorEvaluationPairs
public import CoreLean.WilsonLoop.Core.MinimiserBoundaryParams
public import CoreLean.WilsonLoop.Core.ScalesPlaquetteFactor
public import CoreLean.WilsonLoop.Core.StepLayerIncrement
public import CoreLean.WilsonLoop.Core.SupportFieldRestrict
public import CoreLean.WilsonLoop.Core.SupportPlusNeighbourhood

/-!
# A background regular in the layers — Core `prop:membership-background`

## Main definitions

* `MinimiserConstants.LayerGaugeCondition` asks for `MinimiserConstants.LayerGaugeEstimates`
  under the block size hypotheses of `lem:layer-gauge-condition`.
* `Label.supportDomains` takes the parts of domains in the support of the reading label.

## Main statements

* `Label.LayerPlaquettesLE.plaqDev_le_of_corner` bounds a plaquette at **any** corner in `Ωᵢ`.
* `Label.LayerPlaquettesLE.hasExplicitConditions` gives (E1)–(E4) at every smaller label.

## Implementation notes

We absorb `K_b` into `αᵢ = K_b ε̄ᵢ`. Of the growth bound in `lem:cascade-factor`(i) we need
only `αᵢ₊₁ ≤ L² αᵢ`, since every step gains `L²` in the plaquette estimate. For a plaquette
or bond touching `Ωᵢ` we use the estimate in `Ω_{i-1}` directly. The current estimate in
`lem:critical-current` takes a single threshold on **all** layers, so here we use the last
conclusion of `lem:layer-gauge-condition`, as in the Core.

## References

Core, `def:label`, `def:pair-space-layers`, `def:evaluation-pairs`, `prop:membership-background`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

variable {N n m j : ℕ} {G : GaugeGroup N} {C : CubeSystem}
  {ℓ : Label C n} {ℓ' : Label C m} {U : GField G C.size} {α : ℕ → ℝ}

/-- The sites `X° = X ∩ W` of a domain on which a label reads a pair (Core `def:label`). -/
def Label.supportDomains (ℓ : Label C n) (j : ℕ) : Set (Finset (Site C.size)) :=
  (fun X ↦ X ∩ ℓ.support) '' C.domainSites j

/-- A localisation domain gives a reading domain (Core `def:label`). -/
theorem Label.inter_support_mem_supportDomains (ℓ : Label C n) {X : Finset (Site C.size)}
    (hX : X ∈ C.domainSites j) : X ∩ ℓ.support ∈ ℓ.supportDomains j :=
  ⟨X, hX, rfl⟩

/-- **From lowest layers to whole domains** (Core `eq:background-layers` to
`eq:layer-gauge-condition`). The plaquette bound in fine units decreases with the index. -/
theorem Label.LayerPlaquettesLE.plaqDev_le_of_subset
    (h : ℓ.LayerPlaquettesLE U α) (hg : ∀ i < n, α (i + 1) ≤ (C.L : ℝ) ^ 2 * α i)
    {i : ℕ} {x : Site C.size} {μ ν : Fin 4} (hne : μ ≠ ν)
    (hp : plaqCorners x μ ν ⊆ ℓ.supportPlus ∩ ℓ.Ω i) :
    (plaqDev U (x, μ, ν) : ℝ) ≤ α i * (C.spacing 0 / C.spacing i) ^ 2 := by
  obtain ⟨z, hz, hmin⟩ := exists_min_image (plaqCorners x μ ν) ℓ.toDomainSeq.toDomSeq.sc
    ⟨x, mem_plaqCorners_self ..⟩
  have hi := ℓ.le_sc_iff.2 (mem_inter.1 (hp hz)).2
  refine ((C.toScales.le_mul_spacing_zero_div_sq_iff' _).2
    (h _ (ℓ.sc_le z) x μ ν hne (hp.trans inter_subset_left) hmin ⟨z, hz, rfl⟩)).trans ?_
  have hmono : AntitoneOn (fun l ↦ α l * (C.spacing 0 / C.spacing l) ^ 2) (Set.Iic n) := by
    apply antitoneOn_of_succ_le (Set.ordConnected_Iic)
    intro l _ _ hl
    calc
      _ ≤ ((C.L : ℝ) ^ 2 * α l) * (C.spacing 0 / C.spacing (l + 1)) ^ 2 :=
        mul_le_mul_of_nonneg_right (hg l hl) (sq_nonneg _)
      _ = _ := by rw [← C.toScales.spacing_zero_div_succ_sq_mul l]; ring
  exact hmono (hi.trans (ℓ.sc_le z)) (ℓ.sc_le z) hi

/-- **The estimate at a corner** (Core `prop:membership-background`, (E1)). All four corners
belong to `Ω_{i-1}`, so at most a factor `L²` is lost, also for a plaquette crossing layers. -/
theorem Label.LayerPlaquettesLE.plaqDev_le_of_corner
    (h : ℓ.LayerPlaquettesLE U α) (hg : ∀ i < n, α (i + 1) ≤ (C.L : ℝ) ^ 2 * α i)
    (ha : ∀ i ≤ n, 0 < α i) (hm : MonotoneOn α (Set.Iic n))
    {i : ℕ} {x z : Site C.size} {μ ν : Fin 4} (hne : μ ≠ ν)
    (hp : plaqCorners x μ ν ⊆ ℓ.supportPlus) (hz : z ∈ plaqCorners x μ ν) (hi : z ∈ ℓ.Ω i) :
    (plaqDev U (x, μ, ν) : ℝ) ≤ (C.L : ℝ) ^ 2 * α i * (C.spacing 0 / C.spacing i) ^ 2 := by
  have hs := ℓ.le_sc_iff.2 hi
  have hin := hs.trans (ℓ.sc_le z)
  have hsub : plaqCorners x μ ν ⊆ ℓ.Ω (i - 1) := fun y hy ↦ ℓ.le_sc_iff.1
    (Nat.sub_le_iff_le_add.2 (hs.trans (ℓ.toDomainSeq.toDomSeq.sc_le_succ_of_mem_plaqCorners
      ℓ.one_le_toDomSeq_RM hne hy hz)))
  refine (h.plaqDev_le_of_subset hg hne (subset_inter hp hsub)).trans ?_
  cases i with
  | zero =>
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (ha 0 hin).le (one_le_pow₀ (by exact_mod_cast C.L_pos))) (sq_nonneg _)
  | succ i =>
    rw [Nat.add_sub_cancel, ← C.toScales.spacing_zero_div_succ_sq_mul i]
    calc
      _ ≤ α (i + 1) * ((C.spacing 0 / C.spacing (i + 1)) ^ 2 * (C.L : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (hm (by exact Nat.le_of_succ_le hin) hin (Nat.le_succ i))
          (by positivity)
      _ = _ := by ring

variable [NeZero N] {P : PairSpaceParams N C G} {R : EvaluationRadii}

/-- **The zero field over a gauge field**, with `K = ψ = 0` and `p = J(U)` (Core
`def:evaluation-pairs`, `prop:membership-background`). Only the current on interior bonds
enters the size estimate. The extension of the gauge field fixes its other entries. -/
theorem isLayerPairRep_ofCurrent {Ω : ℕ → Finset (Site C.size)} {X : Finset (Site C.size)}
    {bd : LayerBounds} (hb : bd.NonnegUpTo j)
    (hbox : HasLayerGauges C G P.Br Ω j X bd.box ((SupportField.restrict X U).extend 1).toConfig)
    (hp : ∀ i ≤ j, ∀ x μ ν, μ ≠ ν → plaqCorners x μ ν ⊆ X → x ∈ layerOf Ω j X i →
      (plaqDev U (x, μ, ν) : ℝ) ≤ bd.plaq i * (C.spacing 0 / C.spacing i) ^ 2)
    (hJ : ∀ i ≤ j, ∀ b ∈ innerBondsIn X, b.2 ∈ layerOf Ω j X i →
      C.spacing i ^ 3 * ‖current (C.spacing 0 : ℂ) P.setting.hG U.toConfig b.1 b.2‖ ≤ bd.size i) :
    IsLayerPairRep C G P.βd P.Br Ω j bd
      (PairOn.ofCurrent (C.spacing 0) P.setting.hG X U.toConfig) (SupportField.restrict X U) 0
      (SecondEntryForms.ofP (current (C.spacing 0) P.setting.hG U.toConfig)) := by
  have hmem (μ x) : current (C.spacing 0 : ℂ) P.setting.hG U.toConfig μ x ∈ G.lieC :=
    GaugeGroup.lie_subset_lieC (current_mem_lie_of_isGField P.setting.hG (by simp)
      U.isGField_toConfig μ x)
  refine
    { toHasLayerGauges := hbox
      eq := fun b ↦ by simp [PairOn.ofCurrent, SupportField.restrict, GField.toConfig]
      forms := SecondEntryForms.isFormOf_ofP (fun b _ ↦ hmem b.1 b.2) (fun _ _ ↦ rfl)
      J_mem := fun b ↦ hmem b.1.1 b.1.2
      plaq_le := fun i hi x μ ν hne hX hx ↦ ?_
      plaq_pair_le := fun i hi x μ ν hne hX hx ↦ ?_
      size := fun i hi ↦ SecondEntryForms.isOfSizeOn_ofP (hb i hi).2.1 (hJ i hi)
      form_mem := fun _ _ ↦ GaugeGroup.lie_subset_lieC G.zero_mem_lie
      form_le := fun i hi _ _ _ ↦ by simpa using (hb i hi).2.2.2
      grad_le := fun i hi _ _ _ _ _ ↦ by simpa [Dfw, Ad] using (hb i hi).2.2.2 }
  · rw [coe_plaqDev, plaq_congr_of_bondsIn
      (SupportField.eqOnBondsIn_toConfig_extend_restrict X U 1) hX]
    exact hp i hi x μ ν hne hX hx
  · unfold PairOn.ofCurrent
    rw [plaq_congr_of_bondsIn (PairOn.toConfig_ofConfig _ _) hX]
    exact hp i hi x μ ν hne hX hx

variable [CompactSpace G.carrier] {r : ℝ}

/-- The common smallness threshold of Core `eq:layer-gauge-room` and `eq:background-room`.
As in `MinimiserConstants`, `regAvgSmallConst` plays the role of `c₂`. -/
def MinimiserConstants.layerGaugeThreshold {L : ℕ} (K : MinimiserConstants G r L)
    (M : ℕ) (εStar : ℝ) : ℝ :=
  min εStar (min (2 * regAvgSmallConst G r L) (K.a₁v * K.R₂ * K.M₁ / (11 * M)))

/-- **The estimates of Core `lem:layer-gauge-condition`** for two labels of separation 27
and the support `W⁺` of the first, once the constants have been fixed.
The two neighbourhoods are measured in fine lattice units. We ask only for the current on
interior bonds of `X°`, where it is independent of the continuation. The conclusions are
the gauges (E2) and the current in the units of a layer containing **both** ends. -/
abbrev MinimiserConstants.LayerGaugeEstimates (K : MinimiserConstants G r C.L)
    (P : PairSpaceParams N C G) (εStar : ℝ) : Prop :=
  ∀ {n m j : ℕ} (ℓ : Label C n) (ℓ' : Label C m) (X : Finset (Site C.size))
    (U : GField G C.size) (α ρ₀ : ℕ → ℝ) (ϑ : ℝ),
    1 ≤ n → 1 ≤ m → j ≤ m → j ≤ n → X ∈ ℓ'.supportDomains j →
    SupportField.restrict ℓ.supportPlus U ∈
      regularFields ℓ.toDomainSeq ℓ.supportPlus P.setting.hG K.a₀v →
    IsStationary ℓ.toDomainSeq ℓ.supportPlus P.setting.hG (SupportField.restrict ℓ.supportPlus U) →
    (∀ i ≤ n, 0 < α i) → MonotoneOn α (Set.Iic n) →
    (∀ i ≤ n, ∀ x μ ν, μ ≠ ν → plaqCorners x μ ν ⊆ ℓ.supportPlus ∩ ℓ.Ω i →
      (plaqDev U (x, μ, ν) : ℝ) ≤ α i * (C.spacing 0 / C.spacing i) ^ 2) →
    (∀ i ≤ j, ∀ x ∈ ℓ'.Ω i, ∀ y ∈ X, Blocks.dinf x y ≤ 20 * C.M * C.L ^ j → x ∈ ℓ.Ω i) →
    (∀ y ∈ ℓ.Ω 1 ∪ X, ∀ x, Blocks.dinf x y ≤ C.M * C.L → x ∈ ℓ.supportPlus) →
    (∀ i ≤ j, 0 < ρ₀ i) → 0 < ϑ → ϑ ≤ 1 →
    (∀ i ≤ j, 2 * (C.L : ℝ) ^ 2 * K.B₃ * α i ≤ P.Br * ϑ * ρ₀ i) →
    (∀ i ≤ n, 2 * (C.L : ℝ) ^ 2 * α i ≤ K.layerGaugeThreshold C.M εStar) →
    HasLayerGauges C G P.Br ℓ'.Ω j X (fun i ↦ ϑ * ρ₀ i)
      ((SupportField.restrict X U).extend 1).toConfig ∧
    ∀ i ≤ n, ∀ b ∈ innerBondsIn X, b ∈ bondsIn (ℓ.Ω i) →
      C.spacing i ^ 3 * ‖current (C.spacing 0 : ℂ) P.setting.hG U.toConfig b.1 b.2‖ ≤
        2 * (C.L : ℝ) ^ 2 * K.B₃ * α i

/-- **Core `lem:layer-gauge-condition`**, assumed at the run's block size `M_c = L^{eMc}`.
The threshold `ε_⋆` of `eq:layer-gauge-room` is for this block size, which may differ from
the block size of the derived charts of `P`.

The numerical premises below give the room for the cubes and the separation. They do not
suffice to prove the estimates. In `lem:layer-gauges` the Core localises to block size `M_c`
and invokes `thm:background-field`, `prop:comparison`(i), `thm:minimiser` and `thm:support`.
Applying those results requires the remaining conditions of `eq:layer-condition`,
`eq:layer-condition-operators` and `eq:layer-condition-walks` of `def:minimal-sequence`.
Verifying them for the chosen constants belongs to the proof of this reserved input. -/
def MinimiserConstants.LayerGaugeCondition (K : MinimiserConstants G r C.L)
    (P : PairSpaceParams N C G) (Kd : BackgroundFieldNumbers) (eMc : ℕ) : Prop :=
  28 ≤ C.L → eMc + 2 ≤ C.eM → C.L * (K.R₂ + 1) * K.M₁ ≤ C.L ^ eMc →
  K.LayerGaugeEstimates P (K.εStar Kd eMc)

variable {K : MinimiserConstants G r C.L} {εStar ϑ : ℝ} {X : Finset (Site C.size)}

/-- **Moving the units of the current** (Core `prop:membership-background`, (E4)). The second
end of a bond starting in `Ωᵢ` belongs to `Ω_{i-1}`. This costs at most `L³` in `aᵢ³ ‖J‖`. -/
private theorem Label.current_le_of_first_mem {J : Form1 N C.size}
    (hm : MonotoneOn α (Set.Iic n))
    (hJ : ∀ i ≤ n, ∀ b ∈ innerBondsIn X, b ∈ bondsIn (ℓ.Ω i) →
      C.spacing i ^ 3 * ‖J b.1 b.2‖ ≤ 2 * (C.L : ℝ) ^ 2 * K.B₃ * α i)
    {i : ℕ} {b : Fin 4 × Site C.size} (hb : b ∈ innerBondsIn X) (hi : b.2 ∈ ℓ.Ω i) :
    C.spacing i ^ 3 * ‖J b.1 b.2‖ ≤ 2 * (C.L : ℝ) ^ 5 * K.B₃ * α i := by
  have hs := ℓ.le_sc_iff.2 hi
  have hin := hs.trans (ℓ.sc_le _)
  have hl := (Nat.sub_le i 1).trans hin
  have hbond : b ∈ bondsIn (ℓ.Ω (i - 1)) := by
    refine mem_bondsIn.2 ⟨ℓ.le_sc_iff.1 ((Nat.sub_le i 1).trans hs), ℓ.le_sc_iff.1 ?_⟩
    refine Nat.sub_le_iff_le_add.2 (hs.trans (ℓ.toDomainSeq.toDomSeq.near
      ℓ.one_le_toDomSeq_RM ?_))
    rw [Blocks.dinf_comm]
    exact (dinf_self_add_unit ..).trans (by norm_num)
  have hsp : C.spacing i ≤ C.L * C.spacing (i - 1) := by
    rw [← C.toScales.spacing_succ]
    exact C.toScales.spacing_monotone (by omega)
  have hB := K.B₃_pos
  have hL := C.spacing_pos i
  calc
    _ ≤ ((C.L : ℝ) * C.spacing (i - 1)) ^ 3 * ‖J b.1 b.2‖ := by gcongr
    _ = (C.L : ℝ) ^ 3 * (C.spacing (i - 1) ^ 3 * ‖J b.1 b.2‖) := by ring
    _ ≤ (C.L : ℝ) ^ 3 * (2 * (C.L : ℝ) ^ 2 * K.B₃ * α i) :=
      mul_le_mul_of_nonneg_left ((hJ _ hl b hb hbond).trans
        (mul_le_mul_of_nonneg_left (hm hl hin (Nat.sub_le i 1)) (by positivity))) (by positivity)
    _ = _ := by ring

/-- **A background regular in the layers** (Core `prop:membership-background`). The two
room inequalities are `eq:background-room` with `αᵢ = K_b ε̄ᵢ`. We need only the consecutive
growth bound, and allow arbitrary positive radii with this room. The pair is formed on
`X° = X ∩ W'`, with the layers of the smaller label and the zero field over `U`. -/
theorem Label.LayerPlaquettesLE.hasExplicitConditions
    (h : ℓ.LayerPlaquettesLE U α) (hG : K.LayerGaugeEstimates P εStar)
    (hreg : SupportField.restrict ℓ.supportPlus U ∈
      regularFields ℓ.toDomainSeq ℓ.supportPlus P.setting.hG K.a₀v)
    (hs : IsStationary ℓ.toDomainSeq ℓ.supportPlus P.setting.hG
      (SupportField.restrict ℓ.supportPlus U))
    (ha : ∀ i ≤ n, 0 < α i) (hm : MonotoneOn α (Set.Iic n))
    (hg : ∀ i < n, α (i + 1) ≤ (C.L : ℝ) ^ 2 * α i)
    (hϑ : 0 < ϑ) (hϑ' : ϑ ≤ 1)
    (hr : ∀ i ≤ j, 2 * (C.L : ℝ) ^ 5 * K.B₃ * α i * R.CJ ≤ ϑ * (1 - P.β) * R.ρ₀ i)
    (hc : ∀ i ≤ n, 2 * (C.L : ℝ) ^ 2 * α i ≤ K.layerGaugeThreshold C.M εStar)
    (hm₀ : 1 ≤ m) (hmn : m ≤ n) (hΩ : ∀ i ≤ m, ℓ'.Ω i ⊆ ℓ.Ω i)
    (hj : j ≤ m) (hX : X ∈ C.domainSites j) :
    HasExplicitConditions P ℓ'.Ω (R.scaledBy P.β j ϑ) j
      (PairOn.ofCurrent (C.spacing 0) P.setting.hG (X ∩ ℓ'.support) U.toConfig)
      (SupportField.restrict (X ∩ ℓ'.support) U) := by
  have hn := hm₀.trans hmn
  have hW : ℓ'.support ⊆ ℓ.support := by
    rw [ℓ'.support_of_one_le hm₀, ℓ.support_of_one_le hn]
    exact CubeGrid.unionSites_mono (Cubes.enlarge_mono (CubeGrid.inner_mono (hΩ 1 hm₀)))
  have hL : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have hB := K.B₃_pos
  have hjn := hj.trans hmn
  have hroom (i : ℕ) (hi : i ≤ j) :
      2 * (C.L : ℝ) ^ 5 * K.B₃ * α i ≤ ϑ * (1 - P.β) * R.ρ₀ i := by
    have := ha i (hi.trans hjn)
    exact (le_mul_of_one_le_right (by positivity) R.one_le_CJ).trans (hr i hi)
  have hbox (i : ℕ) (hi : i ≤ j) : 2 * (C.L : ℝ) ^ 2 * K.B₃ * α i ≤ P.Br * ϑ * R.ρ₀ i := by
    have := ha i (hi.trans hjn)
    calc
      _ ≤ 2 * (C.L : ℝ) ^ 5 * K.B₃ * α i := by gcongr; norm_num
      _ ≤ _ := hroom i hi
      _ ≤ ϑ * R.ρ₀ i := mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hϑ.le (sub_le_self _ P.β_pos.le)) (R.ρ₀_pos i).le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hϑ.le P.one_le_Br) (R.ρ₀_pos i).le
  obtain ⟨hE₂, hJ⟩ := hG ℓ ℓ' _ U α R.ρ₀ ϑ hn hm₀ hj hjn (ℓ'.inter_support_mem_supportDomains hX)
    hreg hs ha hm (fun _ _ _ _ _ hne hp ↦ h.plaqDev_le_of_subset hg hne hp)
    (fun i hi _ hx _ _ _ ↦ hΩ i (hi.trans hj) hx)
    (fun _ hy _ hxy ↦ ℓ.mem_supportPlus_of_mem_support_of_dinf_le
      ((mem_union.1 hy).elim (fun h ↦ ℓ.Ω_one_subset_support hn h)
        fun h ↦ hW (mem_inter.1 h).2) hxy)
    (fun i _ ↦ R.ρ₀_pos i) hϑ hϑ' hbox hc
  have hsite {i : ℕ} (hi : i ≤ j) :
      layerOf ℓ'.Ω j (X ∩ ℓ'.support) i ⊆ ℓ.Ω i :=
    (layerOf_subset_inter _ _ hi).trans (inter_subset_right.trans (hΩ i (hi.trans hj)))
  have hd (i : ℕ) : ϑ * (1 - P.β) * R.ρ₀ i ≤ (R.scaledBy P.β j ϑ).plaq i :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (one_sub_le_layerFactor P.β_pos.le j i) hϑ.le) (R.ρ₀_pos i).le
  refine ⟨0, SecondEntryForms.ofP (current (C.spacing 0) P.setting.hG U.toConfig),
    isLayerPairRep_ofCurrent (P := P) (R.nonnegUpTo_scaledBy P.β_lt_one.le hϑ.le) hE₂ ?_ ?_⟩
  · intro i hi x μ ν hne hp hx
    have hsub := hp.trans (inter_subset_right.trans (hW.trans ℓ.support_subset_supportPlus))
    refine (h.plaqDev_le_of_corner hg ha hm hne hsub (mem_plaqCorners_self ..)
      (hsite hi hx)).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    have := ha i (hi.trans hjn)
    refine le_trans ?_ ((hroom i hi).trans (hd i))
    gcongr
    exact le_trans (pow_le_pow_right₀ hL (by norm_num : 2 ≤ 5))
      ((le_mul_of_one_le_left (by positivity) one_le_two).trans
        (le_mul_of_one_le_right (by positivity) K.one_le_B₃))
  · intro i hi b hb hx
    refine (le_div_iff₀ (zero_lt_one.trans_le R.one_le_CJ)).2 ?_
    exact (mul_le_mul_of_nonneg_right
      (Label.current_le_of_first_mem hm hJ hb (hsite hi hx)) (zero_le_one.trans R.one_le_CJ)).trans
        ((hr i hi).trans (hd i))

end CoreLean.WilsonLoop
