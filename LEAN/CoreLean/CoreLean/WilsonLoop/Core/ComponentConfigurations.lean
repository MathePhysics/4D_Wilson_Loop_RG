module

public import CoreLean.WilsonLoop.Core.ComponentFactor
public import CoreLean.WilsonLoop.Core.ComponentSites
public import CoreLean.WilsonLoop.Core.DeviationTestSetting
public import CoreLean.WilsonLoop.Core.EnlargeCount
public import CoreLean.WilsonLoop.Core.LabelBackgroundLocality
public import CoreLean.WilsonLoop.Core.LayerComparison
public import CoreLean.WilsonLoop.Core.PlaquetteTestAction
public import CoreLean.WilsonLoop.Core.SupportRestriction

/-!
# The configurations of a component near a failed test

The factor of a component `𝒳` is formed with the infimum of the action over the set `𝒦_𝒳`.  Near a
cube `□'` with a failed test, deep inside the component, every configuration of `𝒦_𝒳` has nearly the
action of the background of the term (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`lem:component-configurations`).

## Main statements

* `CoreLean.WilsonLoop.Label.deviationHull_subset_unionSites`,
  `CoreLean.WilsonLoop.Label.deviationHull_subset_Λ`,
  `CoreLean.WilsonLoop.Label.disjoint_deviationHull_region`: part (i), the set `H` of the points
  within the distance `2MR_{n+1}a_{n+1}` of `□'` lies in the component of `Z_{n+1}` which contains
  `□'` and in `Λ_n`, and does not meet `Ω_{n+1}`.
* `CoreLean.WilsonLoop.Label.abs_regionAction_sub_le_of_mem_componentConfigs`: part (ii), for the
  plaquettes based in a neighbourhood of `□'` of a radius of at most `¾MR_{n+1}a_{n+1}`.

## Implementation notes

* Part (iii) combines (ii) with the lower bounds of the action of the background
  (`Core/PlaquetteTestAction.lean`, `Core/DeviationTestAction.lean`).
* The numbers of (ii) are those of the comparison in the interior of one layer
  (`Core/LayerComparison.lean`); the rate is that of `lem:two-minimisers`(ii) in the unit `a_n`.
* The Core asks for `R_{n+1} > 1`, a power of `L ≥ 11`, and we ask for `96 ≤ L R_{n+1}`.

## References

* Core, `lem:component-configurations`, `def:component-factor`, `def:step-regions`, `eq:new-omega`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid HistoryTests

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {n : ℕ}

namespace Label

/-- **A connected neighbourhood in `Z_n` of a set of a component lies in the component**: if the
points within the distance `ρ` of a subset `S` of a component `X` of `Z_n` lie in `Z_n`, they lie in
`X`. -/
theorem siteNbhd_subset_unionSites {ℓ : Label C n} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : X ∈ ℓ.largeComponents) {S : Finset (Site C.size)}
    (hS : S ⊆ (C.pi n ℓ.ord_le).unionSites X) {ρ : ℕ} (hZ : siteNbhd S ρ ⊆ ℓ.Z n) :
    siteNbhd S ρ ⊆ (C.pi n ℓ.ord_le).unionSites X := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 hx
  have key : ∀ m ≤ ρ, ∀ z, dinf z y ≤ m → ℓ.compAt z = X := by
    intro m
    induction m with
    | zero =>
      intro _ z hz
      have h0 : z ∈ siteNbhd S 0 := mem_siteNbhd.2 ⟨y, hy, hz⟩
      rw [siteNbhd_zero] at h0
      exact compAt_eq_of_mem hX (hS h0)
    | succ m ih =>
      intro hm z hz
      obtain ⟨w, hw, hzw⟩ := exists_dinf_le_of_dinf_le_add hz
      rw [← ih (by omega) w hw]
      refine compAt_eq_of_dinf_le (hZ (mem_siteNbhd.2 ⟨y, hy, by omega⟩))
        (hZ (mem_siteNbhd.2 ⟨y, hy, by omega⟩)) ?_
      rw [dinf_comm]
      exact hzw.trans (Nat.one_le_iff_ne_zero.2 (C.pi n ℓ.ord_le).side_pos.ne')
  rw [← key ρ le_rfl x hxy]
  exact mem_unionSites_compAt (hZ hx)

section Step

variable {ℓ : Label C n} {hk : n < C.k} {P Q : Finset (C.s (n + 1) hk).Idx}
  {c : (C.s (n + 1) hk).Idx}

variable (hP : P ⊆ refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₁ hk))
  (hQ : Q ⊆ refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₃ hk P)) (hc : c ∈ P ∪ Q)

/-- The set `H` of `□'` lies in the two layers of cubes of `𝗋_{n+1}` about the cube of `□'`. -/
theorem deviationHull_subset_enlargeIter (c : (C.s (n + 1) hk).Idx) :
    deviationHull hk c ⊆
      (C.r (n + 1) hk).unionSites (enlargeIter 2 {parent (C.s (n + 1) hk) (C.r (n + 1) hk) c}) := by
  refine (siteNbhd_mono (fun x hx ↦ ?_) le_rfl).trans
    ((C.r (n + 1) hk).siteNbhd_unionSites_subset_enlargeIter (r := 2) ?_)
  · rw [mem_unionSites, mem_singleton] at hx ⊢
    rw [← hx, parent_cubeOf (C.s_side_dvd_r hk)]
  · rw [C.r_side]
    exact le_of_eq (by ring)

include hP hQ hc in
/-- The cube of `𝗋_{n+1}` of a cube `□'` of `𝖯` or `𝖰` lies in `D₁`. -/
theorem parent_mem_D₁ : parent (C.s (n + 1) hk) (C.r (n + 1) hk) c ∈ ℓ.D₁ hk := by
  rcases mem_union.1 hc with h | h
  · exact mem_refine.1 (hP h)
  · exact ℓ.D₂_subset_D₁ hk (shrink_subset 1 _ (mem_refine.1 (hQ h)))

include hP hQ hc in
/-- **`H` does not meet `Ω_{n+1}`** (Core, `lem:component-configurations`(i)): the two layers about
the cube of `□' ∈ 𝖯` lie in `(𝕋 ∖ D₂)^{∼3}`, those about the cube of `□' ∈ 𝖰` in `𝖰'^{∼2}`
(`eq:new-omega`). -/
theorem disjoint_deviationHull_region :
    Disjoint (deviationHull hk c) ((C.r (n + 1) hk).unionSites (ℓ.newΩ hk P Q)) := by
  refine disjoint_left.2 fun x hx hxΩ ↦ ?_
  have hself : ∀ {A : Finset (C.s (n + 1) hk).Idx}, c ∈ A →
      parent (C.s (n + 1) hk) (C.r (n + 1) hk) c ∈ meet (C.s (n + 1) hk) (C.r (n + 1) hk) A :=
    fun h ↦ mem_meet.2 ⟨c, rfl, c, h, near_refl 1 c⟩
  obtain ⟨q, hq, hqx⟩ := mem_enlargeIter.1 (mem_unionSites.1 (deviationHull_subset_enlargeIter c hx))
  obtain rfl := mem_singleton.1 hq
  refine mem_compl.1 (mem_unionSites.1 hxΩ) ?_
  rcases mem_union.1 hc with h | h
  · refine mem_union_right _ (enlargeIter_mono_left (by omega : 2 ≤ 3) _
      (mem_enlargeIter.2 ⟨_, mem_compl.2 fun h2 ↦ ?_, hqx⟩))
    exact mem_compl.1 h2 (mem_union_left _ (subset_enlarge _ (hself h)))
  · exact mem_union_left _ (mem_enlargeIter.2 ⟨_, hself h, hqx⟩)

include hP hQ hc in
/-- **`H` lies in `Λ_n`** (Core, `lem:component-configurations`(i)): the cube of `□'` lies in
`D₁ = 𝕋 ∖ Z'^{∼4}_n`. -/
theorem deviationHull_subset_Λ : deviationHull hk c ⊆ ℓ.Λ n := by
  refine fun x hx ↦ by_contra fun hxΛ ↦ ?_
  obtain ⟨q, hq, hqx⟩ := mem_enlargeIter.1 (mem_unionSites.1 (deviationHull_subset_enlargeIter c hx))
  obtain rfl := mem_singleton.1 hq
  have hd : (C.pi n hk.le).side ∣ (C.r (n + 1) hk).side := C.pi_side_dvd_r_succ hk
  have hZ : (C.r (n + 1) hk).cubeOf x ∈ ℓ.Zp hk := mem_meet.2
    ⟨(C.pi n hk.le).cubeOf x, parent_cubeOf hd x, _, cubeOf_mem_largeCubes (mem_compl.2 hxΛ),
      near_refl 1 _⟩
  exact mem_compl.1 (parent_mem_D₁ hP hQ hc) (enlargeIter_mono_left (by omega : 2 ≤ 4) _
    (mem_enlargeIter.2 ⟨_, hZ, hqx.symm⟩))

include hP hQ hc in
/-- **`H` lies in the component of `Z_{n+1}` which contains `□'`** (Core,
`lem:component-configurations`(i)). -/
theorem deviationHull_subset_unionSites {σ : ℓ.StepChoice hk} (hσ : ℓ.newΩ hk P Q = σ.region)
    {hLR : 27 < 8 * C.L * C.R (n + 1)} {X : Finset (C.pi (n + 1) hk).Idx}
    (hX : X ∈ (ℓ.step σ hLR).largeComponents)
    (hcX : (C.s (n + 1) hk).unionSites {c} ⊆ (C.pi (n + 1) hk).unionSites X) :
    deviationHull hk c ⊆ (C.pi (n + 1) hk).unionSites X :=
  siteNbhd_subset_unionSites hX hcX fun _ hx ↦ mem_step_Z_of_notMem_region σ hLR
    (hσ ▸ disjoint_left.1 (disjoint_deviationHull_region hP hQ hc) hx)

end Step

section Comparison

variable [NeZero N] [CompactSpace G.carrier] {κ : DensityConstants C G} {hk : n < C.k}
  {ℓ : Label C (n + 1)} {c : (C.s (n + 1) hk).Idx} {c₀ Cα δ a a₁ : ℝ}

/-- **The configurations of a component near a failed test** (Core,
`lem:component-configurations`(ii)): let `X` be a region of a label `ℓ` of the order `n + 1` such
that the points `H` within the distance `2MR_{n+1}a_{n+1}` of a cube `□'` of `𝗌_{n+1}` lie in `X` and
in `Ω_n ∖ Ω_{n+1}`, and `U₂ ∈ 𝒦_X` at the fields `V` of `X`.  Let `U₁` be a minimal configuration in the
axial gauge, on the torus, of a sequence whose layer `n` contains `H`, for data `V₁` which are
regular with a constant `a₁ ≥ a` and equal `V_n` on the bonds of `T^{(n)}` in `H`.  Then for every set
`Pl` of positive plaquettes based within a distance `ρ ≤ ¾MR_{n+1}a_{n+1}` of `□'`, the actions of
`U₁` and `U₂` on `Pl` differ by at most `C_𝒦 (LMR_{n+1})⁴ a₁² e^{-δLMR_{n+1}}`,
`C_𝒦 = 2592 Cα (B₃ + Cα)`.

In the Core `U₁` is the background of the term, whose data is regular if the fields outside `X` are;
here it may be the background of any other field which equals `V_n` near `□'`. -/
theorem abs_regionAction_sub_le_of_mem_componentConfigs
    (H : κ.minimiser.IsLayerComparisonConstants κ.hr κ.hG κ.eMc c₀ Cα δ)
    (hK : κ.minimiser.IsMinimalOrbit κ.hr κ.hG) (h𝔱 : κ.𝔱 = TransportRule.mean C.toScales κ.hr κ.hG)
    {heM₁ : κ.minimiser.eM₁ ≤ C.mT + C.k} (ha : 0 ≤ a) (haa : a ≤ a₁) (hac : a₁ ≤ c₀)
    {D₁ : DomainSeq C.toScales C.eM C.eM_le_mT 27} (hfit : κ.minimiser.Fits D₁)
    (hD₁ : deviationHull hk c ⊆ D₁.Ω n) (hD₁' : Disjoint (deviationHull hk c) (D₁.Ω (n + 1)))
    {V V₁ : Data G C.toScales} (hV₁ : IsRegularData κ.hr D₁ univ V₁ a₁)
    (hVV₁ : ∀ b ∈ C.bondsWithin n hk.le (deviationHull hk c), V₁ n b.1 b.2 = V n b.1 b.2)
    {U₁ : SupportField G (univ : Finset (Site C.size))}
    (hU₁ : IsMinimal κ.hr D₁ univ κ.hG κ.a₀v V₁ U₁) (hax₁ : D₁.IsAxialGaugeOn univ κ.𝔱 κ.hr V₁ U₁)
    {X : Finset (C.pi (n + 1) hk).Idx}
    (hHX : deviationHull hk c ⊆ (C.pi (n + 1) hk).unionSites X)
    (hHn : deviationHull hk c ⊆ ℓ.Ω n) (hHn' : Disjoint (deviationHull hk c) (ℓ.Ω (n + 1)))
    {U₂ : GField G C.size} (hU₂ : U₂ ∈ ℓ.componentConfigs X κ heM₁ a V)
    (hLR : 96 ≤ C.L * C.R (n + 1)) {ρ : ℕ} (hρ : 4 * ρ ≤ 3 * (C.M * C.R (n + 1) * C.L ^ (n + 1)))
    {Pl : Finset (Site C.size × Fin 4 × Fin 4)}
    (hPl : Pl ⊆ plaquettesBasedIn (siteNbhd ((C.s (n + 1) hk).unionSites {c}) ρ)) :
    |regionAction (fun _ ↦ 1) Pl U₂.toConfig -
        regionAction (fun _ ↦ 1) Pl (U₁.extend V₁.background).toConfig| ≤
      2592 * Cα * (κ.minimiser.B₃ + Cα) * ((C.L * C.M * C.R (n + 1) : ℕ) : ℝ) ^ 4 * a₁ ^ 2 *
        Real.exp (-δ * (C.L * C.M * C.R (n + 1) : ℕ)) := by
  obtain ⟨e, he, D₂, W₂, V₂, U', hMc, hXW, hagree, hreg₂, hdata, hmin₂, hax₂, rfl⟩ := hU₂
  have hB0 := κ.minimiser.B₃_nonneg
  have ha₁ : 0 ≤ a₁ := ha.trans haa
  obtain ⟨hc0, hca, hCα, hδ, -⟩ := id H
  have hL1 : 1 ≤ C.L := C.L_pos
  have hsite : siteNbhd ((C.s (n + 1) hk).unionSites {c}) ρ ⊆ deviationHull hk c :=
    siteNbhd_mono Subset.rfl (by
      have h : 2 * C.M * C.R (n + 1) * C.L ^ (n + 1) = 2 * (C.M * C.R (n + 1) * C.L ^ (n + 1)) := by
        ring
      omega)
  have hiffH : ∀ j, ∀ z ∈ deviationHull hk c, z ∈ D₂.Ω j ↔ z ∈ ℓ.Ω j := fun j z hz ↦ by
    have hz' : z ∈ ℓ.componentNbhd X 1 := ℓ.unionSites_subset_componentNbhd X (hHX hz)
    have h := Finset.ext_iff.1 (hagree j) z
    rw [mem_inter, mem_inter, and_iff_left hz', and_iff_left hz'] at h
    exact h
  have hpos : ∀ p ∈ Pl, p.2.1 < p.2.2 := fun p hp ↦
    (mem_plaquettesIn.1 (mem_filter.1 (hPl hp)).1).1
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · -- at the order `0` both configurations are the field `V₀` near the cube
    have hbond : ∀ μ x, x ∈ deviationHull hk c → x + unit _ μ ∈ deviationHull hk c →
        U'.extend V₂.background μ x = U₁.extend V₁.background μ x := fun μ x h1 h2 ↦ by
      have hc1 : (C.cells 0 hk.le).centre (x.cast C.cellNum_zero.symm) = x :=
        C.toScales.centre_cells_zero_cast x
      have hc2 : (C.cells 0 hk.le).centre (x.cast C.cellNum_zero.symm + unit _ μ) = x + unit _ μ :=
        C.toScales.centre_cells_zero_cast_add_unit x μ
      have h1' := disjoint_left.1 hHn' h1
      have h2' := disjoint_left.1 hHn' h2
      rw [DomainSeq.extend_eq_background hmin₂.1.2 (mt (hiffH 1 x h1).1 h1')
          (mt (hiffH 1 _ h2).1 h2'),
        DomainSeq.extend_eq_background hU₁.1.2 (disjoint_left.1 hD₁' h1) (disjoint_left.1 hD₁' h2),
        Data.background_apply, Data.background_apply]
      refine (hdata.1 0 zero_lt_one (μ, x.cast C.cellNum_zero.symm) (mem_inter.2
        ⟨DomainSeq.mem_layerBonds_zero_cast_iff.2 ⟨h1', h2'⟩,
          Scales.mem_bondsMeeting.2 (Or.inl (hc1.symm ▸ hHX h1))⟩)).trans
        (hVV₁ (μ, x.cast C.cellNum_zero.symm) (Scales.mem_bondsWithin.2
          ⟨hc1.symm ▸ h1, hc2.symm ▸ h2⟩)).symm
    have hA : 96 ≤ C.M * C.R (0 + 1) * C.L ^ (0 + 1) := by
      have h1 : C.M * C.R (0 + 1) * C.L ^ (0 + 1) = C.M * (C.L * C.R (0 + 1)) := by ring
      rw [h1]
      exact hLR.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos C.L_pos))
    have heq : regionAction (fun _ ↦ 1) Pl (U'.extend V₂.background).toConfig =
        regionAction (fun _ ↦ 1) Pl (U₁.extend V₁.background).toConfig := by
      rw [regionAction_eq_sum _ hpos, regionAction_eq_sum _ hpos]
      refine sum_congr rfl fun p hp ↦ ?_
      have hcor : plaqCorners p.1 p.2.1 p.2.2 ⊆ deviationHull hk c := fun w hw ↦ by
        obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 (mem_filter.1 (hPl hp)).2
        refine mem_siteNbhd.2 ⟨y, hy, ?_⟩
        have h2 := dinf_triangle w p.1 y
        have h3 := dinf_le_two_of_mem_plaqCorners hw
        have h4 : 2 * C.M * C.R (0 + 1) * C.L ^ (0 + 1) =
          2 * (C.M * C.R (0 + 1) * C.L ^ (0 + 1)) := by ring
        omega
      rw [plaqDev_congr (eqOnBondsIn_toConfig_iff.2 fun b hb ↦
        hbond b.1 b.2 (hcor (mem_bondsIn.1 hb).1) (hcor (mem_bondsIn.1 hb).2))]
    rw [heq, sub_self, abs_zero]
    positivity
  have hHW : deviationHull hk c ⊆ W₂.sites := fun z hz ↦
    hXW (mem_inter.2 ⟨ℓ.unionSites_subset_componentNbhd X (hHX hz),
      ℓ.support_subset_supportPlus (ℓ.Ω_one_subset_support n.succ_pos
        (ℓ.toDomainSeq.Ω_anti hn1 (hHn hz)))⟩)
  have hn : n ≤ C.k := hk.le
  have heMc : κ.eMc ≤ C.eM := by have := κ.eMc_add_two_le; omega
  set A := C.M * C.R (n + 1) * C.L ^ (n + 1) with hA
  set m := C.M * C.L ^ n with hm
  have hm1 : 1 ≤ m := Nat.mul_pos (Nat.pow_pos C.L_pos) (Nat.pow_pos C.L_pos)
  have hAm : A = C.L * C.R (n + 1) * m := by rw [hA, hm, pow_succ]; ring
  have hAm' : 96 * m ≤ A := hAm ▸ Nat.mul_le_mul_right m hLR
  -- the set `Y`
  set Y := (C.pi n hn).deep (deviationHull hk c) 0 with hYdef
  have hYH : Y ⊆ deviationHull hk c := deep_subset _ _
  have hYu : (C.grid (κ.eMc + n) (by have := κ.heMc; omega)).IsUnion Y :=
    (isUnion_deep _ _).of_dvd (Scales.grid_side_dvd _ _ (by omega))
  have hY₁ : Y ⊆ (DomainSeq.Support.univ D₁ κ.minimiser.eM₁ heM₁ κ.minimiser.R₂).sites ∩
      (D₁.Ω n \ D₁.Ω (n + 1)) := fun z hz ↦
    mem_inter.2 ⟨mem_univ z, mem_sdiff.2 ⟨hD₁ (hYH hz), disjoint_left.1 hD₁' (hYH hz)⟩⟩
  have hiff : ∀ j, ∀ z ∈ Y, z ∈ D₂.Ω j ↔ z ∈ ℓ.Ω j := fun j z hz ↦ hiffH j z (hYH hz)
  have hY₂ : Y ⊆ W₂.sites ∩ (D₂.Ω n \ D₂.Ω (n + 1)) := fun z hz ↦
    mem_inter.2 ⟨hHW (hYH hz), mem_sdiff.2 ⟨(hiff n z hz).2 (hHn (hYH hz)),
      mt (hiff (n + 1) z hz).1 (disjoint_left.1 hHn' (hYH hz))⟩⟩
  have hVV : EqOnBondsIn ((C.cells n hn).pointsIn Y) (V₂ n) (V₁ n) := fun b hb ↦ by
    obtain ⟨h1, h2⟩ := mem_bondsIn.1 hb
    have h1' := hYH (mem_pointsIn.1 h1)
    have h2' := hYH (mem_pointsIn.1 h2)
    rw [hVV₁ b (Scales.mem_bondsWithin.2 ⟨h1', h2'⟩)]
    exact hdata.1 n n.lt_succ_self b (mem_inter.2 ⟨ℓ.toDomainSeq.mem_layerBonds.2
      ⟨Or.inl (hHn h1'), disjoint_left.1 hHn' h1', disjoint_left.1 hHn' h2'⟩,
      Scales.mem_bondsMeeting.2 (Or.inl (hHX h1'))⟩)
  -- the distance of the corners from the complement of `Y`
  set d : ℝ := ((C.L * C.M * C.R (n + 1) : ℕ) : ℝ) with hd
  have hdist : ∀ x ∈ siteNbhd ((C.s (n + 1) hk).unionSites {c}) ρ, ∀ μ ν, ∀ w ∈ plaqCorners x μ ν,
      ∀ z ∉ Y, (d + 22 * (C.L : ℝ) ^ κ.eMc) * (C.L : ℝ) ^ n ≤ dinf w z := fun x hx μ ν w hw z hz ↦ by
    obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 hx
    have h1 : ¬ DistGE m (deviationHull hk c)ᶜ {z} := fun h ↦ hz
      (subset_deep_of_distGE (by rw [C.pi_side]; omega) hm1 h (mem_singleton_self z))
    obtain ⟨z', hz', hzz'⟩ := exists_dinf_le_of_not_distGE h1
    have h2 : 2 * A < dinf z' y := not_le.1 fun h ↦ mem_compl.1 hz'
      (mem_siteNbhd.2 ⟨y, hy, h.trans_eq (by rw [hA]; ring)⟩)
    have h3 := dinf_le_two_of_mem_plaqCorners hw
    have h4 := dinf_triangle z' z y
    have h5 := dinf_triangle z w y
    have h6 := dinf_triangle w x y
    rw [dinf_comm z w] at h5
    have h7 : C.L ^ κ.eMc * C.L ^ n ≤ m :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right C.L_pos heMc)
    have h8 : C.L * C.M * C.R (n + 1) * C.L ^ n = A := by rw [hAm, hm]; ring
    have h9 : (C.L * C.M * C.R (n + 1) + 22 * C.L ^ κ.eMc) * C.L ^ n ≤ dinf w z := by
      rw [add_mul, h8, mul_assoc]
      omega
    rw [hd]
    exact_mod_cast h9
  -- one plaquette
  set q : ℝ := (C.spacing 0 / C.spacing n) ^ 2 with hq
  have hq0 : 0 ≤ q := sq_nonneg _
  set E : ℝ := Real.exp (-δ * d) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hδ])
    (Nat.cast_nonneg _))
  have hUreg : U₁ ∈ regularFields D₁ univ κ.hG (κ.minimiser.B₃ * a₁) :=
    (hK D₁ hfit heM₁ (DomainSeq.Support.univ ..)).mem_regularFields_of_isMinimal ha₁
      (hac.trans hca) hV₁ hU₁
  have hplaq : ∀ p ∈ Pl, |1 * ((plaqDev (U'.extend V₂.background) p : ℝ) ^ 2 / 2) -
      1 * ((plaqDev (U₁.extend V₁.background) p : ℝ) ^ 2 / 2)| ≤
        2 * Cα * (κ.minimiser.B₃ + Cα) * a₁ ^ 2 * E * q ^ 2 := by
    rintro ⟨x, μ, ν⟩ hp
    have hx := (mem_filter.1 (hPl hp)).2
    have h1 : |(plaqDev (U'.extend V₂.background) (x, μ, ν) : ℝ) -
        plaqDev (U₁.extend V₁.background) (x, μ, ν)| ≤ 2 * (Cα * E * a₁ * q) :=
      H.abs_sub_le (S := C.toScales) rfl heMc hMc le_rfl le_rfl
      (DomainSeq.Support.univ D₁ κ.minimiser.eM₁ heM₁ κ.minimiser.R₂) W₂ ha₁ hac hV₁ (hreg₂.mono haa)
      hU₁ hmin₂ (h𝔱 ▸ hax₁) (h𝔱 ▸ hax₂) hn hYu hY₁ hY₂ hVV μ ν x (Nat.cast_nonneg _)
      (hdist x hx μ ν)
    have hcor : plaqCorners x μ ν ⊆ univ ∩ D₁.Ω n := fun w hw ↦ by
      refine mem_inter.2 ⟨mem_univ w, by_contra fun h ↦ ?_⟩
      have h2 := hdist x hx μ ν w hw w fun h' ↦ h (hD₁ (hYH h'))
      rw [dinf_self, Nat.cast_zero] at h2
      have h3 : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
      have h4 : 0 < (d + 22 * (C.L : ℝ) ^ κ.eMc) * (C.L : ℝ) ^ n := by positivity
      exact absurd h2 (not_le.2 h4)
    have h2 : (plaqDev (U₁.extend V₁.background) (x, μ, ν) : ℝ) ≤ κ.minimiser.B₃ * a₁ * q :=
      plaqDev_extend_le_of_mem_regularFields D₁ κ.hG (mul_nonneg hB0 ha₁) hUreg
        V₁.background hn hcor
    set u : ℝ := ((plaqDev (U'.extend V₂.background) (x, μ, ν) : NNReal) : ℝ)
    set v : ℝ := ((plaqDev (U₁.extend V₁.background) (x, μ, ν) : NNReal) : ℝ)
    have hv0 : 0 ≤ v := NNReal.coe_nonneg _
    have hu0 : 0 ≤ u := NNReal.coe_nonneg _
    set η : ℝ := 2 * (Cα * E * a₁ * q) with hη
    have hη1 : η ≤ 2 * (Cα * a₁ * q) := by
      have h := mul_le_mul_of_nonneg_right hE1 (mul_nonneg (mul_nonneg hCα.le ha₁) hq0)
      rw [hη]; linarith only [h]
    have hη0 : 0 ≤ η := by positivity
    have huv : u + v ≤ 2 * (κ.minimiser.B₃ + Cα) * a₁ * q := by
      have h3 := (abs_le.1 h1).2
      linarith only [h3, h2, hη1]
    have e1 : 1 * (u ^ 2 / 2) - 1 * (v ^ 2 / 2) = (u - v) * ((u + v) / 2) := by ring
    rw [e1, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (u + v) / 2)]
    calc |u - v| * ((u + v) / 2) ≤ η * (2 * (κ.minimiser.B₃ + Cα) * a₁ * q / 2) :=
          mul_le_mul h1 (by linarith only [huv]) (by positivity) hη0
      _ = _ := by rw [hη]; ring
  -- the number of the plaquettes
  have hcard : #Pl ≤ 16 * (81 * A ^ 4) := by
    have h1 : Pl ⊆ (C.r (n + 1) hk).unionSites (enlarge {parent (C.s (n + 1) hk) (C.r (n + 1) hk) c})
        ×ˢ (univ : Finset (Fin 4 × Fin 4)) := fun p hp ↦ by
      refine mem_product.2 ⟨?_, mem_univ _⟩
      refine siteNbhd_unionSites_subset_enlarge (C.r (n + 1) hk) (ρ := ρ) ?_
        (siteNbhd_mono (fun x hx ↦ ?_) le_rfl (mem_filter.1 (hPl hp)).2)
      · rw [C.r_side]; omega
      · rw [mem_unionSites, mem_singleton] at hx ⊢
        rw [← hx, parent_cubeOf (C.s_side_dvd_r hk)]
    refine (card_le_card h1).trans ?_
    rw [card_product, card_unionSites, C.r_side, ← hA, mul_comm]
    refine Nat.mul_le_mul (by simp) (Nat.mul_le_mul_right _ ?_)
    simpa using card_enlargeIter_le_two_mul_add_one 1
      ({parent (C.s (n + 1) hk) (C.r (n + 1) hk) c} : Finset (C.r (n + 1) hk).Idx)
  rw [regionAction_eq_sum _ hpos, regionAction_eq_sum _ hpos, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hplaq).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  have hqA : (A : ℝ) ^ 4 * q ^ 2 = d ^ 4 := by
    have hLn : (C.L : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast C.L_pos.ne')
    have h1 : C.spacing 0 / C.spacing n = ((C.L : ℝ) ^ n)⁻¹ := by
      rw [Scales.spacing_div_spacing, Nat.cast_zero, zero_sub, zpow_neg, zpow_natCast]
    have h2 : (A : ℝ) = d * (C.L : ℝ) ^ n := by
      rw [hd]
      exact_mod_cast (by rw [hAm, hm]; ring : A = C.L * C.M * C.R (n + 1) * C.L ^ n)
    rw [hq, h1, h2]
    field_simp
  have hcard' : (#Pl : ℝ) ≤ 16 * (81 * (A : ℝ) ^ 4) := by exact_mod_cast hcard
  calc (#Pl : ℝ) * (2 * Cα * (κ.minimiser.B₃ + Cα) * a₁ ^ 2 * E * q ^ 2)
      ≤ 16 * (81 * (A : ℝ) ^ 4) * (2 * Cα * (κ.minimiser.B₃ + Cα) * a₁ ^ 2 * E * q ^ 2) :=
        mul_le_mul_of_nonneg_right hcard' (by positivity)
    _ = 2592 * Cα * (κ.minimiser.B₃ + Cα) * ((A : ℝ) ^ 4 * q ^ 2) * a₁ ^ 2 * E := by ring
    _ = _ := by rw [hqA]

end Comparison

end Label

end CoreLean.WilsonLoop

end

end
