module

public import CoreLean.WilsonLoop.Core.BoxOuterFailure
public import CoreLean.WilsonLoop.Core.StepFactorsTreated

/-!
# The action of a component of the second class

Let `X` be a component of `Z_n` which lies in the layer `n` of the label, as a component of the second class does in the new label, let the plaquettes of `V_n` in `X` be at most `η`, and let a cube `□` of `𝗌_n` in `X^{∼-6}` have
`f_□(V_n) > ε_n`. Then every configuration of `𝒦_X` has an action of the order `(ε_n/B₃)²` in `X` (Core, `BALABAN_CORE.tex`, the proof of `lem:second-class-factor`, step (3)).

The core compares the configuration with the minimal configuration of a cube `Y'` for the straight extension of `V_n`. Here `lem:large-plaquette-data` gives the bound of its plaquettes: a plaquette larger than `2B₃η` far from the complement
of `X` would require a plaquette of `V_n` in `X` larger than `η`.

* `Label.plaqDev_le_of_mem_componentConfigs_of_subset_Ω`: the plaquettes of the configurations.
* `Label.le_regionAction_of_componentTest_lt_one`: the action.
-/

@[expose] public section

open Finset

open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {X : Finset (C.pi n ℓ.ord_le).Idx} {κ : DensityConstants C G} {g : ℕ → ℝ} {heM₁ : κ.minimiser.eM₁ ≤ C.mT + C.k}

namespace Label

/-- **The plaquettes of a configuration of a component in the layer `n`** (Core, the proof of `lem:second-class-factor`, step (3), "The plaquettes above `p'`"): they are at most `2B₃η(a₀/a_n)²` at the distance `(d + 22M_c)a_n` from the complement
of `X`, if the plaquettes of `V_n` in `X` are at most `η`. -/
theorem plaqDev_le_of_mem_componentConfigs_of_subset_Ω (hn : 1 ≤ n) (hXΩ : (C.pi n ℓ.ord_le).unionSites X ⊆ ℓ.Ω n) (hS : (κ.stageNumbers g).MinimiserSetting κ.minimiser κ.hr κ.hG κ.eMc) (h𝔱 : (κ.stageNumbers g).UsesMeanTransports)
    {c Cα δ : ℝ} (H : κ.minimiser.IsLargePlaqDataConstants κ.hr κ.hG κ.eMc c Cα δ) {a η d : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (haa : a ≤ κ.minimiser.a₁v) (hd : 0 ≤ d) (hsmall : Cα * Real.exp (-δ * d) * a ≤ κ.minimiser.B₃ * η / 2)
    {V : Data G C.toScales} (hV : C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) η (V n)) {U : GField G C.size} (hU : U ∈ ℓ.componentConfigs X κ heM₁ a V) (x : Site C.size) (μ ν : Fin 4)
    (hx : ∀ w ∈ plaqCorners x μ ν, ∀ z ∉ (C.pi n ℓ.ord_le).unionSites X, (d + 22 * (C.L : ℝ) ^ κ.eMc) * (C.L : ℝ) ^ n ≤ dinf w z) :
    (plaqDev U (x, μ, ν) : ℝ) ≤ 2 * κ.minimiser.B₃ * η * (C.spacing 0 / C.spacing n) ^ 2 := by
  obtain ⟨e, he, D, W, V', U', hMc, hW, hagree, hreg, hdata, hmin, hax, rfl⟩ := hU
  have hB := κ.minimiser.B₃_pos
  have hXn : (C.pi n ℓ.ord_le).unionSites X ⊆ ℓ.componentNbhd X 1 := ℓ.unionSites_subset_componentNbhd X
  have hXW : (C.pi n ℓ.ord_le).unionSites X ⊆ W.sites := fun y hy ↦ hW (mem_inter.2 ⟨hXn hy, ℓ.Ω_self_subset_supportPlus hn (hXΩ hy)⟩)
  have hiff : ∀ j, ∀ y ∈ (C.pi n ℓ.ord_le).unionSites X, y ∈ D.Ω j ↔ y ∈ ℓ.Ω j := fun j y hy ↦ by
    have h := Finset.ext_iff.1 (hagree j) y
    rwa [mem_inter, mem_inter, and_iff_left (hXn hy), and_iff_left (hXn hy)] at h
  have hlayer : ∀ y ∈ (C.pi n ℓ.ord_le).unionSites X, y ∈ D.Ω n ∧ y ∉ D.Ω (n + 1) := fun y hy ↦
    ⟨(hiff n y hy).2 (hXΩ hy), fun h ↦ notMem_empty y (ℓ.Ω_of_lt (n + 1) n.lt_succ_self ▸ (hiff (n + 1) y hy).1 h)⟩
  -- the configuration is the minimiser of its data
  have HU := hS.minimiserHyp hMc D W
  have hmean : κ.𝔱 = TransportRule.mean C.toScales κ.hr κ.hG := hS.𝔱_eq h𝔱
  have hUeq : U' = axialMinimiser κ.hr D W.sites κ.hG (TransportRule.mean C.toScales κ.hr κ.hG) κ.minimiser.a₀v κ.minimiser.a₁v V' := by
    rw [hmean] at hax
    exact eq_axialMinimiser HU.two_mul_L_le HU.containsLayerBlocks HU.containsΩOneBonds HU.minimalOrbit HU.a₁v_nonneg (hreg.mono haa) hmin hax
  by_contra! hlarge
  have hs0 := C.spacing_pos 0
  have hsn := C.spacing_pos n
  have hlarge' : 2 * κ.minimiser.B₃ * η < (C.spacing n / C.spacing 0) ^ 2 * plaqDev (U'.extend V'.background) (x, μ, ν) := by
    refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left hlarge (by positivity : 0 < (C.spacing n / C.spacing 0) ^ 2))
    field_simp
  obtain ⟨p, hp, hpl⟩ := H.2.2.2 rfl D hMc le_rfl W ha hac hreg _ (by rw [← hUeq]) ℓ.ord_le (hc := by have := C.eM_le_mT; have := C.eM₂_add_two_le; have := hS.eMc_le_eM₂; have := ℓ.ord_le; omega) (Y := (C.pi n ℓ.ord_le).unionSites X)
    (τ := 2 * κ.minimiser.B₃ * η) (d := d) ((isUnion_unionSites X).of_dvd (Scales.grid_side_dvd _ _ (by have := C.eM₂_add_two_le; have := hS.eMc_le_eM₂; omega)))
    (fun y hy ↦ mem_inter.2 ⟨hXW hy, mem_sdiff.2 (hlayer y hy)⟩) μ ν x hd hx (hsmall.trans_eq (by ring)) hlarge'
  rw [show 2 * κ.minimiser.B₃ * η / (2 * κ.minimiser.B₃) = η by field_simp] at hpl
  -- the data there is `V_n`
  refine hpl.not_ge (le_of_eq_of_le (congrArg _ (plaqDev_congr (eqOnBondsIn_toConfig_iff.2 fun b hb ↦ ?_))) (hV p hp))
  obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
  have h₁ := mem_pointsIn.1 ((mem_plaquettesIn.1 hp).2 hb₁)
  have h₂ := mem_pointsIn.1 ((mem_plaquettesIn.1 hp).2 hb₂)
  refine hdata n le_rfl b (mem_inter.2 ⟨(DomainSeq.mem_layerBonds _).2 ⟨Or.inl (hXΩ h₁), ?_, ?_⟩, Scales.mem_bondsMeeting.2 (Or.inl h₁)⟩)
  · exact fun h ↦ (hlayer _ h₁).2 ((hiff _ _ h₁).2 h)
  · exact fun h ↦ (hlayer _ h₂).2 ((hiff _ _ h₂).2 h)

/-- **The averages of a configuration of a component in the layer `n`** are the field `V_n`. -/
theorem fieldAverage_eq_of_mem_componentConfigs_of_subset_Ω (hn : 1 ≤ n) (hXΩ : (C.pi n ℓ.ord_le).unionSites X ⊆ ℓ.Ω n) {a : ℝ} {V : Data G C.toScales} {U : GField G C.size} (hU : U ∈ ℓ.componentConfigs X κ heM₁ a V)
    {b : Fin 4 × Site (C.cellNum n)} (h₁ : (C.cells n ℓ.ord_le).centre b.2 ∈ (C.pi n ℓ.ord_le).unionSites X) (h₂ : (C.cells n ℓ.ord_le).centre (b.2 + unit _ b.1) ∈ (C.pi n ℓ.ord_le).unionSites X) :
    fieldAverage C.toScales κ.hr n ℓ.ord_le U b.1 b.2 = V n b.1 b.2 := by
  obtain ⟨e, he, D, W, V', U', -, hW, hagree, -, hdata, hmin, -, rfl⟩ := hU
  have hXn : (C.pi n ℓ.ord_le).unionSites X ⊆ ℓ.componentNbhd X 1 := ℓ.unionSites_subset_componentNbhd X
  have hXW : (C.pi n ℓ.ord_le).unionSites X ⊆ W.sites := fun y hy ↦ hW (mem_inter.2 ⟨hXn hy, ℓ.Ω_self_subset_supportPlus hn (hXΩ hy)⟩)
  have hiff : ∀ j, ∀ y ∈ (C.pi n ℓ.ord_le).unionSites X, y ∈ D.Ω j ↔ y ∈ ℓ.Ω j := fun j y hy ↦ by
    have h := Finset.ext_iff.1 (hagree j) y
    rwa [mem_inter, mem_inter, and_iff_left (hXn hy), and_iff_left (hXn hy)] at h
  have hb : b ∈ ℓ.toDomainSeq.layerBonds n ℓ.ord_le := (DomainSeq.mem_layerBonds _).2
    ⟨Or.inl (hXΩ h₁), fun h ↦ notMem_empty _ ((ℓ.Ω_of_lt (n + 1) n.lt_succ_self).subset h), fun h ↦ notMem_empty _ ((ℓ.Ω_of_lt (n + 1) n.lt_succ_self).subset h)⟩
  have hbD : b ∈ D.layerBonds n ℓ.ord_le := by
    rw [DomainSeq.mem_layerBonds] at hb ⊢
    rwa [hiff _ _ h₁, hiff _ _ h₂, hiff _ _ h₁, hiff _ _ h₂]
  exact (hmin.1.2 n ℓ.ord_le b hbD (hXW h₁) (hXW h₂)).trans (hdata n le_rfl b (mem_inter.2 ⟨hb, Scales.mem_bondsMeeting.2 (Or.inl h₁)⟩))

/-- **The action of the configurations of a component of the second class** (Core, the proof of `lem:second-class-factor`, step (3)): where `1 - χ_n(X^{∼-6})` does not vanish and the plaquettes of `V_n` in `X` are at most `η`, the action in `X` is at
least `¼(ε_n/B₃)² − ½C_A(2B₃η)⁴`. -/
theorem le_regionAction_of_componentTest_lt_one (hn : 1 ≤ n) (hXΩ : (C.pi n ℓ.ord_le).unionSites X ⊆ ℓ.Ω n) (hXr : (C.r n ℓ.ord_le).IsUnion ((C.pi n ℓ.ord_le).unionSites X)) (hL : 28 ≤ C.L)
    (hS : (κ.stageNumbers g).MinimiserSetting κ.minimiser κ.hr κ.hG κ.eMc) (h𝔱 : (κ.stageNumbers g).UsesMeanTransports) (hκ : 0 < (κ.stageNumbers g).κs) (hR : 7 ≤ C.R n)
    {c Cα δ : ℝ} (H : κ.minimiser.IsLargePlaqDataConstants κ.hr κ.hG κ.eMc c Cα δ) {a η d εn : ℝ} (hεn : 0 < εn) (hε : (κ.stageNumbers g).ε n = ENNReal.ofReal εn) (hεa : εn / κ.minimiser.B₃ ≤ κ.minimiser.a₁v)
    (ha : 0 ≤ a) (hac : a ≤ c) (haa : a ≤ κ.minimiser.a₁v) (hd : 0 ≤ d) (hdR : d + 22 * (C.L : ℝ) ^ κ.eMc ≤ C.M * C.R n) (hsmall : Cα * Real.exp (-δ * d) * a ≤ κ.minimiser.B₃ * η / 2)
    (hηr : 2 * κ.minimiser.B₃ * η ≤ regAvgSmallConst G κ.r C.L / 2) {V : Data G C.toScales} (hV : C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) η (V n))
    (htest : ℓ.componentTest X (κ.stageNumbers g).toHistoryTests (V n) < 1) {U : GField G C.size} (hU : U ∈ ℓ.componentConfigs X κ heM₁ a V) :
    (εn / κ.minimiser.B₃) ^ 2 / 4 - 81 * (2 ^ 27 * N) ^ 2 * (2 * κ.minimiser.B₃ * η) ^ 4 / 2 ≤ regionAction (fun _ ↦ 1) (plaquettesIn ((C.pi n ℓ.ord_le).unionSites X)) U.toConfig := by
  -- the failed cube
  obtain ⟨q, hq, hlt⟩ : ∃ q ∈ (C.s n ℓ.ord_le).inner (ℓ.componentCore X), ENNReal.ofReal εn < (κ.stageNumbers g).cubeTest.test n ℓ.ord_le q (V n) := by
    by_contra! h
    refine htest.ne ?_
    rw [componentTest, HistoryTests.regionTest, ite_eq_right (by omega), CubeTestParams.testProduct_eq_softProduct]
    exact softProduct_eq_one hκ fun q hq ↦ (h q hq).trans_eq hε.symm
  -- its neighbourhood lies deep in the component
  have hq0 : (C.s n ℓ.ord_le).centre q ∈ ℓ.componentCore X := mem_inner.1 hq (mem_sites.2 ((C.s n ℓ.ord_le).cubeOf_centre q))
  have hq6 : parent (C.s n ℓ.ord_le) (C.r n ℓ.ord_le) q ∈ shrink 6 ((C.r n ℓ.ord_le).inner ((C.pi n ℓ.ord_le).unionSites X)) := by
    have h := mem_unionSites.1 hq0
    rwa [cubeOf_centre_eq_parent (C.s_side_dvd_r ℓ.ord_le)] at h
  have hdeep : cubeSupport C n ℓ.ord_le q 4 ⊆ (C.r n ℓ.ord_le).unionSites (shrink 5 ((C.r n ℓ.ord_le).inner ((C.pi n ℓ.ord_le).unionSites X))) := fun y hy ↦ by
    obtain ⟨q', hq', hn'⟩ := mem_enlarge.1 (mem_unionSites.1 (cubeSupport_subset_unionSites_enlarge C n ℓ.ord_le q (by nlinarith only [hL]) hy))
    rw [mem_singleton.1 hq'] at hn'
    exact mem_unionSites.2 (mem_shrink.2 fun c' hc' ↦ mem_shrink.1 hq6 c' (Near.trans hn' hc'))
  have hdist : ∀ y ∈ cubeSupport C n ℓ.ord_le q 4, ∀ z ∉ (C.pi n ℓ.ord_le).unionSites X, C.M * C.R n * C.L ^ n ≤ dinf y z := fun y hy z hz ↦ by
    have h := (C.r n ℓ.ord_le).distGE_unionSites_shrink _ 5 y (hdeep hy) z (mem_compl.2 (by rwa [hXr.unionSites_inner]))
    rw [C.r_side] at h
    omega
  have hin : cubeSupport C n ℓ.ord_le q 4 ⊆ (C.pi n ℓ.ord_le).unionSites X := fun y hy ↦ by
    have h := unionSites_mono (shrink_subset 5 _) (hdeep hy)
    rwa [hXr.unionSites_inner] at h
  obtain ⟨p, hp, -, hact⟩ := hS.plaquetteTestAction hεn.le (by rw [hS.a₁v_eq]; exact hεa) hR hηr hlt
  have hpc : ∀ y ∈ plaqCorners p.1 p.2.1 p.2.2, (C.cells n ℓ.ord_le).centre y ∈ cubeSupport C n ℓ.ord_le q 4 := fun y hy ↦ mem_pointsIn.1 ((mem_plaquettesIn.1 hp).2 hy)
  have hcells : C.toScales.plaqCells ℓ.ord_le p ⊆ cubeSupport C n ℓ.ord_le q 4 := fun x hx ↦
    ((isUnion_cubeSupport C n ℓ.ord_le q 4).mem_iff_centre x).2 (hpc _ (Scales.mem_plaqCells.1 hx))
  refine (hact _ (C.toScales.isUnion_plaqCells ℓ.ord_le p) (C.toScales.plaqCornerSites_subset_plaqCells ℓ.ord_le p) U (fun x μ ν hx ↦ ?_) ?_).trans ?_
  · refine plaqDev_le_of_mem_componentConfigs_of_subset_Ω hn hXΩ hS h𝔱 H ha hac haa hd hsmall hV hU x μ ν fun w hw z hz ↦ ?_
    refine (mul_le_mul_of_nonneg_right hdR (by positivity)).trans ?_
    exact_mod_cast hdist w (hcells (hx hw)) z hz
  · refine plaqDev_congr (eqOnBondsIn_toConfig_iff.2 fun b hb ↦ ?_)
    obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
    exact fieldAverage_eq_of_mem_componentConfigs_of_subset_Ω hn hXΩ hU (hin (hpc _ hb₁)) (hin (hpc _ hb₂))
  · refine regionAction_le_of_subset (fun q' hq' ↦ ?_) (fun _ _ ↦ zero_le_one) (GField.isGField_toConfig U).gauge
    exact plaquettesIn_mono (hcells.trans hin) hq'

end Label

end CoreLean.WilsonLoop

end
