module

public import CoreLean.WilsonLoop.Core.BoxLastTestExtension
public import CoreLean.WilsonLoop.Core.BoxTestExponents
public import CoreLean.WilsonLoop.Core.BoxTestSmall
public import CoreLean.WilsonLoop.Core.ComponentAverages
public import CoreLean.WilsonLoop.Core.LargePlaquetteData
public import CoreLean.WilsonLoop.Core.PlaquetteTestAction

/-!
# A failed test of the outer field of the box

Let `X` be small and old and `Λ` its box. If the test `χ_{n,Λ}` of the outer field `V_n` fails, a plaquette of `V_n` in `X^{∼-1} \ Λ` is larger than `ε_n/(B₃C_Λ)`, `C_Λ = 15√N(100M + 2)²`, and
every configuration of `𝒦_X` has a large action near it (Core, `prop:operation-failures`, step (f) of the proof).

* `Label.IsSmallOld.isFreeDataRegion_componentInterior`: the box lies well inside `X^{∼-1}`.
* `Label.IsSmallOld.plaqSmallOn_sdiff_treatedBox`: the plaquettes of `V_n` outside the box.
* `Label.IsSmallOld.exists_plaqDev_of_boxTestFactorAt_lt_one`: the large plaquette.
* `Label.IsSmallOld.le_regionAction_of_boxTestFactorAt_lt_one`: the action outside the old region.
* `AdmissibleConstants.exists_outerTestNumbers`: the conditions on the numbers, and the exponents.
-/

@[expose] public section

open Finset
open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid LatticePath

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

namespace Label.IsSmallOld

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The box lies well inside `X^{∼-1}`** (Core, `lem:reduced-regions`(ii)): `X^{∼-1}` with the box is a region of `prop:free-data`. -/
theorem isFreeDataRegion_componentInterior (hX : ℓ.IsSmallOld P.toOperationParams X) :
    C.IsFreeDataRegion n ℓ.ord_le (ℓ.componentInterior X) (ℓ.treatedBox P.toOperationParams X) :=
  { hX.isFreeDataRegion with
    isBox := isBox_unionSites_of_isBox (isBox_of_isBox_unionSites (hX.isUnion_r.unionSites_inner.symm ▸ hX.isFreeDataRegion.isBox)).shrink
    isUnion := CubeGrid.isUnion_shrinkSites _ _
    inCube := hX.inCube.mono (componentInterior_subset X)
    inShortBox := hX.inShortBox.mono (componentInterior_subset X)
    subset := hX.treatedBox_subset_componentInterior (by norm_num)
    distGE := fun x hx z hz ↦ by
      by_contra! h
      refine (mem_compl.1 hz) (hX.mem_componentInterior_of_dinf_le hx ?_)
      have h1 : C.M * C.L ^ n ≤ C.M * C.R n * C.L ^ n := Nat.mul_le_mul_right (C.L ^ n) (Nat.le_mul_of_pos_right C.M (pow_pos C.L_pos _ : 0 < C.R n))
      have h2 : 0 < C.M * C.R n * C.L ^ n := Nat.mul_pos (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)) (pow_pos C.L_pos _)
      omega }

variable {κ : DensityConstants C G} {g : ℕ → ℝ}

/-- **The plaquettes of the outer field outside the box** (Core, `prop:operation-failures`, step (f) of the proof): where the data of the last stage are regular with `ε₁ ≥ 5ε_n/2` and the tests of the cubes in `Ω_n` near `X` do
not vanish, the plaquettes of `V_n` in `X \ Λ` are at most `ε₁`. -/
theorem plaqSmallOn_sdiff_treatedBox (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (hS : (κ.stageNumbers g).MinimiserSetting κ.minimiser κ.hr κ.hG κ.eMc) (hR : 7 ≤ C.R n)
    (hκ : 0 < (κ.stageNumbers g).κs) (hκ' : (κ.stageNumbers g).κs ≤ 1 / 4) {εn ε₁ : ℝ} (hεn : 0 < εn) (hε : (κ.stageNumbers g).ε n = ENNReal.ofReal εn) (hε₁ : 5 / 2 * εn ≤ ε₁) {W : Data G C.toScales}
    (hreg : IsRegularData κ.hr (hX.stageLocalSeq hL (κ.stageNumbers g) P.depth) (ℓ.componentSupport X) (hX.stageLocalData hL (κ.stageNumbers g) P.depth W) ε₁)
    (htp : (κ.stageNumbers g).cubeTest.testProduct n ℓ.ord_le (κ.stageNumbers g).κs ((κ.stageNumbers g).ε n)
      ((C.pi n ℓ.ord_le).unionSites X ∩ (C.r n ℓ.ord_le).unionSites (Cubes.enlargeIter 4 ((C.r n ℓ.ord_le).inner (ℓ.Ω n)))) (W n) ≠ 0) :
    C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X \ ℓ.treatedBox P.toOperationParams X) ε₁ (W n) := by
  have hn1 := hX.one_le
  have hdn : P.oldOrder n + P.depth = n := by have := hX.isActive.one_le_oldOrder; simp only [OperationParams.oldOrder] at this ⊢; omega
  refine Scales.plaqSmallOn_iff.2 fun p hp hpX ↦ ?_
  by_cases hd : Disjoint (DomainSeq.plaqCornerSites n ℓ.ord_le p) (ℓ.Ω n)
  · have hI : DomainSeq.plaqCornerSites n ℓ.ord_le p ⊆ ℓ.componentInterior X := fun x hx ↦ by
      refine hX.unionSites_sdiff_Ω_subset_componentInterior (i := n - 1) (by omega) ?_
      rw [Nat.sub_add_cancel hn1]
      exact mem_sdiff.2 ⟨(mem_sdiff.1 (hpX hx)).1, disjoint_left.1 hd hx⟩
    have hΩ : DomainSeq.plaqCornerSites n ℓ.ord_le p ⊆ (hX.stageLocalSeq hL (κ.stageNumbers g) P.depth).Ω n := fun x hx ↦
      (hX.mem_stageLocalSeq_depth_Ω_iff_mem_reducedΩ hL _ le_rfl (hI hx)).2 (hX.mem_reducedΩ_of_notMem_treatedBox (mem_sdiff.1 (hpX hx)).1 (mem_sdiff.1 (hpX hx)).2 le_rfl)
    have hemp : (hX.stageLocalSeq hL (κ.stageNumbers g) P.depth).Ω (n + 1) = ∅ := DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self _)
    have hc := DomainSeq.centre_mem_plaqCornerSites ℓ.ord_le p.1 p.2.1 p.2.2
    have h1 := hreg n ℓ.ord_le p ((DomainSeq.mem_layerPlaquettes _).2 ⟨hp, ⟨_, hc.1, hΩ hc.1⟩, fun x _ ↦ hemp ▸ notMem_empty x⟩)
      fun x hx ↦ hX.stageLocalSeq_Ω_one_subset hL _ P.depth (DomainSeq.Ω_anti _ hn1 (hΩ hx))
    rw [plaqDev_dataPlaqField_of_subset _ _ _ ℓ.ord_le hΩ] at h1
    refine le_of_eq_of_le (congrArg _ (plaqDev_congr (eqOnBondsIn_toConfig_iff.2 fun b hb ↦ ?_))) h1
    obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
    have hs : ∀ y ∈ plaqCorners p.1 p.2.1 p.2.2, (C.cells n ℓ.ord_le).centre y ∈ DomainSeq.plaqCornerSites n ℓ.ord_le p := fun y hy ↦ by
      simp only [plaqCorners, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact hc.1
      · exact hc.2.1
      · exact hc.2.2.1
      · exact hc.2.2.2.1
    have hlb : b ∈ (hX.stageLocalSeq hL (κ.stageNumbers g) P.depth).layerBonds n ℓ.ord_le := (DomainSeq.mem_layerBonds _).2 ⟨Or.inl (hΩ (hs _ hb₁)), hemp ▸ notMem_empty _, hemp ▸ notMem_empty _⟩
    exact (hX.stageLocalData_of_mem hL _ ℓ.ord_le (hX.mem_layerBonds_stageSeq_of_componentInterior hL _ hdn.le hlb (hI (hs _ hb₁)) (hI (hs _ hb₂))).2).symm
  · obtain ⟨z, hz, hzΩ⟩ := not_disjoint_iff.1 hd
    rw [hε] at htp
    exact (hX.plaqDev_le_of_corner_mem_Ω (κ.minimiser.parameterBounds_cubeTestParams κ.hr κ.hG rfl hS.R₂_mul_M₁_le hS.eMc_le_eM₂) hR hκ hκ' hεn (GField.self_mem_extensions _ _) htp hp.ne hz
      (mem_inter.2 ⟨(mem_sdiff.1 (hpX hz)).1, hzΩ⟩)).trans hε₁

/-- **A failed test of the outer field gives a large plaquette of it** (Core, `prop:operation-failures`, step (f) of the proof): let the plaquettes of `V_n` in `X \ Λ` be at most `ε₁`, with `C_Λε₁` in the range of
`lem:large-plaquette-data`, and let `d` be a distance with `(d + 22M_c)a_n ≤ MR_na_n` and `C_αe^{-δd}C_Λε₁ ≤ ε_n/2`. If `χ_{n,Λ}(V_n) < 1`, a plaquette of `V_n` in `X^{∼-1} \ Λ` is larger than `ε_n/(B₃C_Λ)`. For otherwise the
extension of `V_n` into the box has plaquettes of at most `ε_n/B₃` in `X^{∼-1}`. -/
theorem exists_plaqDev_of_boxTestFactorAt_lt_one (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) {c Cα δ : ℝ} (H : κ.minimiser.IsLargePlaqDataConstants κ.hr κ.hG κ.eMc c Cα δ)
    (hS : (κ.stageNumbers g).MinimiserSetting κ.minimiser κ.hr κ.hG κ.eMc) (h𝔱 : (κ.stageNumbers g).UsesMeanTransports) (hκ : 0 < (κ.stageNumbers g).κs)
    {CΛ : ℝ} (hCΛ : CΛ = 15 * Real.sqrt N * (100 * C.M + 2) ^ 2) {εn ε₁ d : ℝ} (hεn : 0 < εn) (hε : (κ.stageNumbers g).ε n = ENNReal.ofReal εn) (hε₁ : 0 ≤ ε₁) (hc : CΛ * ε₁ ≤ c) (ha : CΛ * ε₁ ≤ κ.minimiser.a₁v)
    (hd : 0 ≤ d) (hdR : d + 22 * (C.L : ℝ) ^ κ.eMc ≤ C.M * C.R n) (hsmall : Cα * Real.exp (-δ * d) * (CΛ * ε₁) ≤ εn / 2) {V : GField G (C.cellNum n)}
    (hV : C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X \ ℓ.treatedBox P.toOperationParams X) ε₁ V) (h : ℓ.boxTestFactorAt P X (κ.stageNumbers g) V < 1) :
    ∃ p ∈ plaquettesIn ((C.cells n ℓ.ord_le).pointsIn (ℓ.componentInterior X \ ℓ.treatedBox P.toOperationParams X)), εn / (κ.minimiser.B₃ * CΛ) < plaqDev V p := by
  by_contra! hcon
  have hn := ℓ.ord_le
  have hB := κ.minimiser.B₃_pos
  have hCΛ1 : 1 ≤ CΛ := by
    have h1 : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)
    have h2 : (1 : ℝ) ≤ (100 * C.M + 2) ^ 2 := one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) C.M])
    rw [hCΛ]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) h1) h2
  have hCΛ0 : 0 < CΛ := one_pos.trans_le hCΛ1
  have hη0 : 0 ≤ min ε₁ (εn / (κ.minimiser.B₃ * CΛ)) := le_min hε₁ (by positivity)
  have hIsub := componentInterior_subset (ℓ := ℓ) (d := 1) X
  have hfree := hX.isFreeDataRegion
  -- the extension into the box
  obtain ⟨Ve, he, hVe⟩ := hX.isFreeDataRegion_componentInterior.exists_extension_plaqSmallOn V hη0 fun p hp ↦
    le_min (hV p (plaquettesIn_mono (fun y hy ↦ CubeGrid.mem_pointsIn.2 (sdiff_subset_sdiff hIsub Subset.rfl (CubeGrid.mem_pointsIn.1 hy))) hp)) (hcon p hp)
  rw [← hCΛ] at hVe
  have hVeZ : C.PlaqSmallOn n hn ((C.pi n hn).unionSites X) (CΛ * ε₁) Ve := by
    refine Scales.plaqSmallOn_iff.2 fun p hp hpX ↦ ?_
    by_cases hpI : DomainSeq.plaqCornerSites n hn p ⊆ ℓ.componentInterior X
    · exact (Scales.plaqSmallOn_iff.1 hVe p hp hpI).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hCΛ0.le)
    · obtain ⟨y, hy, hyI⟩ := not_subset.1 hpI
      have hdis : Disjoint (DomainSeq.plaqCornerSites n hn p) (ℓ.treatedBox P.toOperationParams X) := disjoint_left.2 fun x hx hxΛ ↦ by
        refine hyI (hX.mem_componentInterior_of_dinf_le hxΛ ((DomainSeq.dinf_le_of_mem_plaqCornerSites hp.ne hx hy).trans ?_))
        have h1 := Nat.mul_le_mul_right (C.L ^ n) (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _) : 1 ≤ C.M * C.R n)
        omega
      rw [plaqDev_eq_of_mem_extensions he hdis]
      exact (Scales.plaqSmallOn_iff.1 hV p hp fun x hx ↦ mem_sdiff.2 ⟨hpX hx, disjoint_left.1 hdis hx⟩).trans (le_mul_of_one_le_left hε₁ hCΛ1)
  -- its minimal configuration
  have hMc := hS.R₂_mul_M₁_le
  have hM₂ := hS.eMc_le_eM₂
  have hK := hS.isMinimalOrbit
  have hπ : (C.pi n hn).IsUnion ((C.pi n hn).unionSites X) := CubeGrid.isUnion_unionSites X
  have hf := κ.minimiser.fits_freeSeq (hr := κ.hr) (hG := κ.hG) (heMc := κ.heMc) (hn := hn) (Z := (C.pi n hn).unionSites X) rfl hMc
  let W := κ.cubeTest.freeSeqSupport (heM₁ := DomainSeq.FitsBlock.eM₁_le_add hf) κ.minimiser.R₂_pos (pow_pos C.L_pos _) hMc hM₂ hπ
  have HU : (κ.cubeTest.freeSeq n hn ((C.pi n hn).unionSites X)).MinimiserUniquenessHyp κ.hr ((C.pi n hn).unionSites X) κ.hG κ.minimiser.a₀v κ.minimiser.a₁v κ.minimiser.B₃ := (hK.minimiserHyp hf W).toMinimiserUniquenessHyp
  have hdef : κ.cubeTest.IsFreeDefined (κ.stageNumbers g).𝔱 n hn ((C.pi n hn).unionSites X) Ve := hfree.isFreeDefined_of_plaqSmallOn HU hVeZ ha
  have hregE := hfree.isRegularData_freeSeq κ.cubeTest hVeZ
  refine h.ne (softChi_eq_one hκ (ENNReal.div_le_of_le_mul ?_))
  rw [one_mul, hε, ENNReal.toReal_ofReal hεn.le]
  refine (CubeTestParams.boxTest_le he hdef).trans (C.plaqTestValue_le_of_forall_plaqDev_extend_le n sdiff_subset (by positivity) (cubeData C κ.hr n hn Ve).background fun x ν ρ hx ↦ ?_)
  by_contra! hlarge
  have hs0 := C.spacing_pos 0
  have hsn := C.spacing_pos n
  have hlarge' : 2 * εn < (C.spacing n / C.spacing 0) ^ 2 * plaqDev ((κ.cubeTest.freeMinimiser (κ.stageNumbers g).𝔱 n hn ((C.pi n hn).unionSites X) Ve).extend (cubeData C κ.hr n hn Ve).background) (x, ν, ρ) := by
    have h1 := mul_lt_mul_of_pos_left hlarge (by positivity : 0 < (C.spacing n / C.spacing 0) ^ 2)
    refine lt_of_eq_of_lt ?_ h1
    field_simp
  obtain ⟨p, hp, hpl⟩ := H.2.2.2 rfl (κ.cubeTest.freeSeq n hn ((C.pi n hn).unionSites X)) le_rfl le_rfl W (mul_nonneg hCΛ0.le hε₁) hc hregE _ rfl hn (hc := by have := C.eM_le_mT; have := C.eM₂_add_two_le; omega) (Y := ℓ.componentInterior X) (τ := 2 * εn) (d := d)
    ((CubeGrid.isUnion_shrinkSites _ _).of_dvd (Scales.grid_side_dvd _ _ (by have := C.eM₂_add_two_le; omega)))
    (fun y hy ↦ mem_inter.2 ⟨hIsub hy, mem_sdiff.2 ⟨by
      change y ∈ (minimalSeq C.toScales κ.eMc κ.minimiser.M₁ ((C.pi n hn).unionSites X) κ.heMc n hn).Ω n
      rw [minimalSeq_Ω_of_le le_rfl]
      exact componentInterior_subset_minimalDomain hL (κ.stageNumbers g).M₁_le (κ.stageNumbers g).eMc_add_two_le le_rfl hy, by
      rw [CubeTestParams.freeSeq_Ω_succ]; exact notMem_empty _⟩⟩)
    ν ρ x hd (fun w hw z hz ↦ by
      have h1 : C.M * C.R n * C.L ^ n ≤ dinf w z := by
        by_contra! h1
        exact hz (hX.mem_componentInterior_of_dinf_lt (mem_sdiff.1 (hx hw)).1 (mem_sdiff.1 (hx hw)).2 h1)
      refine (mul_le_mul_of_nonneg_right hdR (by positivity)).trans ?_
      exact_mod_cast h1) (hsmall.trans_eq (by ring)) (by rwa [CubeTestParams.freeMinimiser, show (κ.stageNumbers g).𝔱 = TransportRule.mean C.toScales κ.hr κ.hG from hS.𝔱_eq h𝔱] at hlarge')
  rw [cubeData_self] at hpl
  refine (hpl.trans_le (hVe p hp)).not_ge ((mul_le_mul_of_nonneg_left (min_le_right _ _) hCΛ0.le).trans_eq ?_)
  field_simp

variable {heM₁ : κ.minimiser.eM₁ ≤ C.mT + C.k}

/-- **The action outside the old region at a failed test of the outer field** (Core, `prop:operation-failures`, step (f) of the proof): in the situation of `exists_plaqDev_of_boxTestFactorAt_lt_one` for the field `V_n` of the last
stage, let the plaquettes of `U ∈ 𝒦_X` in `X^{∼-1}` and in the domain `h` be at most `β(a₀/a_h)²`. With `α = βL^{2N}`, `N = n - h`, the action of `U` outside `Z_h ∩ X` is at least `¼(ε_n/(B₃C_Λ))² − ½C_Aα⁴`. -/
theorem le_regionAction_of_boxTestFactorAt_lt_one (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) {V : Data G C.toScales} {a t β : ℝ} (ht : 0 ≤ t) {U : GField G C.size} (hU : U ∈ ℓ.componentConfigs X κ heM₁ a V)
    (hplaq : ∀ p : Site C.size × Fin 4 × Fin 4, (∀ x ∈ plaqCorners p.1 p.2.1 p.2.2, x ∈ ℓ.componentInterior X ∧ x ∈ (hX.stageLocalSeq hL (κ.stageNumbers g) 0).Ω (P.oldOrder n)) →
      (plaqDev U p : ℝ) ≤ β * (C.spacing 0 / C.spacing (P.oldOrder n)) ^ 2)
    (hβ : β * ((C.L : ℝ) ^ P.depth) ^ 2 ≤ regAvgSmallConst G κ.r C.L / 2) {p : Site (C.cellNum n) × Fin 4 × Fin 4}
    (hp : p ∈ plaquettesIn ((C.cells n ℓ.ord_le).pointsIn (ℓ.componentInterior X \ ℓ.treatedBox P.toOperationParams X))) (hdev : t ≤ plaqDev (ℓ.stageData P.toOperationParams X κ.hr V P.depth n) p) :
    t ^ 2 / 4 - 81 * (2 ^ 27 * N) ^ 2 * (β * ((C.L : ℝ) ^ P.depth) ^ 2) ^ 4 / 2 ≤
      regionAction (fun _ ↦ 1) (plaquettesIn ((C.pi n ℓ.ord_le).unionSites X) \ plaquettesIn (ℓ.Z (P.oldOrder n) ∩ (C.pi n ℓ.ord_le).unionSites X)) U.toConfig := by
  have hhn := hX.oldOrder_lt
  have hdn : P.oldOrder n + P.depth = n := by have := hX.isActive.one_le_oldOrder; simp only [OperationParams.oldOrder] at this ⊢; omega
  obtain ⟨hp0, hpI⟩ := mem_plaquettesIn.1 hp
  have hc : ∀ y ∈ plaqCorners p.1 p.2.1 p.2.2, (C.cells n ℓ.ord_le).centre y ∈ ℓ.componentInterior X ∧ (C.cells n ℓ.ord_le).centre y ∉ ℓ.treatedBox P.toOperationParams X := fun y hy ↦ mem_sdiff.1 (CubeGrid.mem_pointsIn.1 (hpI hy))
  have hWI : ∀ x ∈ C.toScales.plaqCells ℓ.ord_le p, x ∈ ℓ.componentInterior X ∧ x ∉ ℓ.treatedBox P.toOperationParams X := fun x hx ↦ by
    obtain ⟨h1, h2⟩ := hc _ (Scales.mem_plaqCells.1 hx)
    exact ⟨((isUnion_cells_componentInterior X 1).mem_iff_centre x).2 h1, fun h ↦ h2 (((hX.isUnion_treatedBox.of_dvd (C.cells_side_dvd_pi ℓ.ord_le)).mem_iff_centre x).1 h)⟩
  have hΩN : ∀ {x}, x ∈ ℓ.componentInterior X → x ∉ ℓ.treatedBox P.toOperationParams X → x ∈ (hX.stageLocalSeq hL (κ.stageNumbers g) P.depth).Ω n := fun hx hxΛ ↦
    (hX.mem_stageLocalSeq_depth_Ω_iff_mem_reducedΩ hL _ le_rfl hx).2 (hX.mem_reducedΩ_of_notMem_treatedBox (componentInterior_subset _ hx) hxΛ le_rfl)
  have hΩ0 : ∀ {x}, x ∈ ℓ.componentInterior X → x ∉ ℓ.treatedBox P.toOperationParams X → x ∈ (hX.stageLocalSeq hL (κ.stageNumbers g) 0).Ω (P.oldOrder n) := fun hx hxΛ ↦ by
    have h1 := DomainSeq.Ω_anti _ hhn.le (hΩN hx hxΛ)
    rw [hX.stageLocalSeq_depth_Ω hL (κ.stageNumbers g) hhn.le] at h1
    rwa [stageLocalSeq, DomainSeq.localisedSeq_Ω_of_le hhn.le, stageSeq_Ω, stageΩ_of_le (by omega)]
  have hemp : (hX.stageLocalSeq hL (κ.stageNumbers g) P.depth).Ω (n + 1) = ∅ := DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self _)
  have hav : plaqDev (fieldAverage C.toScales κ.hr n ℓ.ord_le U) p = plaqDev (ℓ.stageData P.toOperationParams X κ.hr V P.depth n) p := by
    refine plaqDev_congr (eqOnBondsIn_toConfig_iff.2 fun b hb ↦ ?_)
    obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
    obtain ⟨i₁, o₁⟩ := hc _ hb₁
    obtain ⟨i₂, o₂⟩ := hc _ hb₂
    have hW : ∀ {x}, x ∈ (hX.stageLocalSeq hL (κ.stageNumbers g) P.depth).Ω n → x ∈ ℓ.supportPlus := fun hx ↦
      (mem_componentSupport.1 (hX.stageLocalSeq_Ω_one_subset hL _ P.depth (DomainSeq.Ω_anti _ hX.one_le hx))).2
    exact hX.fieldAverage_eq_stageData_of_mem_componentConfigs hL hU hdn.le (g := g) ((DomainSeq.mem_layerBonds _).2 ⟨Or.inl (hΩN i₁ o₁), hemp ▸ notMem_empty _, hemp ▸ notMem_empty _⟩)
      (mem_inter.2 ⟨i₁, hW (hΩN i₁ o₁)⟩) (mem_inter.2 ⟨i₂, hW (hΩN i₂ o₂)⟩)
  have hs0 := C.spacing_pos 0
  have hratio : β * (C.spacing 0 / C.spacing (P.oldOrder n)) ^ 2 = β * ((C.L : ℝ) ^ P.depth) ^ 2 * (C.spacing 0 / C.spacing n) ^ 2 := by
    have h1 : C.spacing n = C.L ^ P.depth * C.spacing (P.oldOrder n) := by
      have h3 := C.toScales.spacing_div_spacing n (P.oldOrder n)
      rw [div_eq_iff (C.spacing_pos _).ne', show ((n : ℤ) - P.oldOrder n) = (P.depth : ℤ) by omega, zpow_natCast] at h3
      exact h3
    have h2 := C.spacing_pos (P.oldOrder n)
    have h3 : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
    rw [h1]
    field_simp
  refine (C.toScales.quarter_sq_sub_le_regionAction_of_le_plaqDev κ.hr ℓ.ord_le (C.toScales.isUnion_plaqCells ℓ.ord_le p) p (C.toScales.plaqCornerSites_subset_plaqCells ℓ.ord_le p) hβ (fun x ν ρ hx ↦ ?_) ht (hav ▸ hdev)).trans ?_
  · rw [← hratio]
    exact hplaq (x, ν, ρ) fun y hy ↦ ⟨(hWI y (hx hy)).1, hΩ0 (hWI y (hx hy)).1 (hWI y (hx hy)).2⟩
  · refine regionAction_le_of_subset (fun q hq ↦ ?_) (fun _ _ ↦ zero_le_one) (GField.isGField_toConfig U).gauge
    obtain ⟨hlt, hqW⟩ := mem_plaquettesIn.1 hq
    refine mem_sdiff.2 ⟨mem_plaquettesIn.2 ⟨hlt, fun z hz ↦ componentInterior_subset _ (hWI z (hqW hz)).1⟩, fun hZ ↦ ?_⟩
    exact (hWI _ (hqW (mem_plaqCorners_self _ _ _))).2 (hX.oldNbhd_oldOrder_three_subset_treatedBox (inter_Z_subset_oldNbhd hhn 3 ((mem_plaquettesIn.1 hZ).2 (mem_plaqCorners_self _ _ _))))

end Label.IsSmallOld

omit [NeZero N] in
open Filter in
/-- **The numbers of a failed test of the outer field** (Core, `prop:operation-failures`, steps (f) and (i) of the proof): let `ε₁ = 4L²δ̄_n`. For small couplings `ε₁ ≥ 5ε_n/2`, the numbers `C_Λε₁` and `α = 2Bε₁L^{2N}` are at most `θ`,
the condition of `lem:large-plaquette-data` holds at the distance `MR_n/2`, and an action of at least `¼(ε_n/(BC_Λ))² − ½C_Aα⁴` gives `Tℓ^{p_⋆} ≤ A/(2g_n²)`. -/
theorem AdmissibleConstants.exists_outerTestNumbers (a : AdmissibleConstants) (hp₀ : 0 ≤ a.p₀) (hp₁ : 0 ≤ a.p₁) (hq₁ : 0 ≤ a.q₁) {L : ℕ} (hL : 1 < L) (M : ℕ) {Cα δ B CΛ CA θ T : ℝ} (hCα : 0 ≤ Cα) (hδ : 0 < δ)
    (hB : 0 < B) (hCΛ : 0 < CΛ) (hCA : 0 ≤ CA) (hθ : 0 < θ) (hT : 0 < T) :
    ∃ γ₀ > (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ → S.L = L → S.M = M → ĝ S.k ≤ γ₀ → ∀ P : ROperationParams, ∀ n ≤ S.k,
      P.oldOrder n < n → P.depth = S.depth a ĝ n → P.δ' n = a.opThreshold ĝ n → ∀ ε₁ : ℝ, ε₁ = 4 * (S.L : ℝ) ^ 2 * a.cascadeThreshold S.L ĝ n →
      5 / 2 * S.ε n ≤ ε₁ ∧ CΛ * ε₁ ≤ θ ∧ Cα * Real.exp (-δ * (S.M * S.R n / 2)) * (CΛ * ε₁) ≤ S.ε n / 2 ∧ 2 * B * ε₁ * ((S.L : ℝ) ^ P.depth) ^ 2 ≤ θ ∧
      ∀ A : ℝ, (S.ε n / (B * CΛ)) ^ 2 / 4 - CA * (2 * B * ε₁ * ((S.L : ℝ) ^ P.depth) ^ 2) ^ 4 / 2 ≤ A →
        T * Real.log (ĝ n ^ (-2 : ℤ)) ^ (2 * a.p₁ - 14 * a.r) ≤ 1 / (2 * S.coupling n ^ 2) * A := by
  have hA₀ := a.A₀_pos
  have hr := a.two_le_r
  obtain ⟨p, hp⟩ : ∃ p, p = 2 * a.p₁ - 14 * a.r := ⟨_, rfl⟩
  obtain ⟨θ', hθ'⟩ : ∃ θ', θ' = min (min (θ / CΛ) (θ / (2 * B))) (1 / (CA * (2 * B) ^ 4 + 1)) := ⟨_, rfl⟩
  have hθ0 : 0 < θ' := by rw [hθ']; positivity
  obtain ⟨γ₁, hγ₁, G₁⟩ := a.exists_boxTestNumbers hp₀ hp₁ hq₁ hL M 12 (half_pos hδ) hθ0
  obtain ⟨γ₂, hγ₂, G₂⟩ := a.exists_rpow_le_of_le_action (c := a.A₀ ^ 2 / (4 * (B * CΛ) ^ 2)) (p := p) (s := 2 * a.p₀) (by positivity) hT (by rw [hp]; linarith only [hr, a.p₁_lt_p₀])
  obtain ⟨γ₃, hγ₃, hx, H⟩ := (eventually_mem_nhdsWithin.and ((a.eventually_forall_log_ref (eventually_ge_atTop 1)).and
    (a.eventually_forall_ref (((tendsto_couplingThreshold (2 * Cα * θ) 0).eventually (ge_mem_nhds hA₀)).and (((tendsto_couplingThreshold 1 (-p)).eventually (ge_mem_nhds one_pos)).and (Filter.eventually_mem_set.2 (Ioo_mem_nhdsGT one_pos))))))).exists
  refine ⟨min γ₁ (min γ₂ γ₃), lt_min hγ₁ (lt_min hγ₂ hγ₃), fun S ĝ hS hSL hSM hγ P n hn hold hdep hδ' ε₁ hε₁ ↦ ?_⟩
  simp only [le_min_iff] at hγ
  obtain ⟨g₁, g₂, g₃⟩ := hγ
  obtain ⟨Y, hY1, hY, -, -, hYN, -, hYε, -, -, hexp, -⟩ := G₁ hS hSL hSM g₁ P n hn hold hdep hδ'
  rw [← hε₁] at hYε
  obtain ⟨h₁, h₂, hg0, hg1⟩ := H hS g₃ n hn
  have hx1 := hx hS g₃ n hn
  have hx0 := one_pos.trans_le hx1
  have hεeq := hS.ε_eq n hn
  have hεn := S.ε_pos n hn
  have hδε : S.ε n ≤ a.cascadeThreshold S.L ĝ n := hεeq ▸ a.couplingThreshold_le_cascadeThreshold S.L_pos hg0 hx1
  have hL2 : (1 : ℝ) ≤ (S.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast S.L_pos)
  have hε₁ε : 4 * S.ε n ≤ ε₁ := by
    rw [hε₁]
    have := mul_le_mul hL2 hδε hεn.le (zero_le_one.trans hL2)
    linarith only [this]
  have hε₁0 : 0 < ε₁ := by linarith only [hε₁ε, hεn]
  have hY0 := one_pos.trans_le hY1
  have hθ1 : θ' ≤ θ / CΛ := hθ' ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hθ2 : θ' ≤ θ / (2 * B) := hθ' ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hθ3 : θ' ≤ 1 / (CA * (2 * B) ^ 4 + 1) := hθ' ▸ min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at hθ1 hθ2 hθ3
  have hYm : ∀ m ≤ 12, ĝ n * Y ^ m ≤ θ' := fun m hm ↦ (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hY1 hm) hg0.le).trans hY
  have hCε : CΛ * ε₁ ≤ θ := by
    have h1 := hYm 1 (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left (hYε.trans ((le_of_eq (by ring)).trans h1)) hCΛ.le
    linarith only [h2, hθ1]
  have hα : 2 * B * ε₁ * ((S.L : ℝ) ^ P.depth) ^ 2 ≤ 2 * B * (Y * ĝ n) * Y ^ 2 := by gcongr
  refine ⟨by linarith only [hε₁ε, hεn], hCε, ?_, ?_, fun A hA ↦ ?_⟩
  · have h1 : Real.exp (-δ * (S.M * S.R n / 2)) ≤ ĝ n ^ 3 := by rw [show -δ * (S.M * S.R n / 2 : ℝ) = -(δ / 2 * (S.M * S.R n)) by ring]; exact hexp
    have h2 : a.A₀ * ĝ n ≤ S.ε n := by
      rw [hεeq, couplingThreshold]
      exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hx1 hp₀)
    rw [couplingThreshold, Real.rpow_zero, mul_one] at h₁
    have h3 : Cα * Real.exp (-δ * (S.M * S.R n / 2)) * (CΛ * ε₁) ≤ Cα * ĝ n ^ 3 * θ := by gcongr
    have h4 : 2 * Cα * θ * ĝ n * ĝ n * ĝ n ≤ a.A₀ * 1 * ĝ n := by gcongr
    linarith only [h2, h3, h4]
  · have h1 := mul_le_mul_of_nonneg_left (hYm 3 (by norm_num)) (by positivity : 0 ≤ 2 * B)
    linarith only [hα, h1, hθ2]
  · rw [← hp]
    refine G₂ hS g₂ n hn A (CA * (2 * B * ε₁ * ((S.L : ℝ) ^ P.depth) ^ 2) ^ 4 / 2) (le_trans (le_of_eq ?_) (sub_le_iff_le_add.1 hA)) ?_
    · rw [hεeq, couplingThreshold, two_mul a.p₀, Real.rpow_add hx0]
      field_simp
    · have h1 : ĝ n ≤ Real.log (ĝ n ^ (-2 : ℤ)) ^ p := by
        rw [couplingThreshold, Real.rpow_neg hx0.le, one_mul, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hx0 _)] at h₂
        exact h₂
      have h2 : CA * (2 * B * ε₁ * ((S.L : ℝ) ^ P.depth) ^ 2) ^ 4 ≤ CA * (2 * B * (Y * ĝ n) * Y ^ 2) ^ 4 := by gcongr
      have h3 : CA * (2 * B * (Y * ĝ n) * Y ^ 2) ^ 4 = CA * (2 * B) ^ 4 * (ĝ n * Y ^ 12) * ĝ n ^ 3 := by ring
      have h4 : CA * (2 * B) ^ 4 * (ĝ n * Y ^ 12) ≤ 1 := by
        have h5 := mul_le_mul_of_nonneg_left hY (by positivity : 0 ≤ CA * (2 * B) ^ 4)
        linarith only [h5, hθ3, hθ0]
      have h5 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ ĝ n ^ 3)
      have h6 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (ĝ n))
      have h7 : 0 < ĝ n ^ 3 := by positivity
      linarith only [h2, h3, h5, h6, h7]

end CoreLean.WilsonLoop
