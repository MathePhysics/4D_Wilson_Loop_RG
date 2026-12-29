module

public import CoreLean.WilsonLoop.Core.AwayFromOldPlaquettes
public import CoreLean.WilsonLoop.Core.AxialBall
public import CoreLean.WilsonLoop.Core.BondComparison
public import CoreLean.WilsonLoop.Core.BoxLayerPoints
public import CoreLean.WilsonLoop.Core.BoxNearWeight
public import CoreLean.WilsonLoop.Core.BoundarySupport
public import CoreLean.WilsonLoop.Core.CubeLayers

/-!
# The last stage and its reference field on the bonds away from the old region

Let `U₀` be a reference field for the data `W` of the last stage of a small and old component (`Label.IsSmallOld.LastStageReference`). The configuration of the last stage is in a gauge close to `U₀` on
the bonds with no end in `W_h^{∼2}`, up to the size of the field `B'` on the box and an error which is exponentially small in the separation `M R_{h+1}` (Core, the proof of `lem:box-test-action`, which
compares the data in place of the configurations; `prop:comparison`).

* `Label.IsSmallOld.oldNbhd_two_subset_boxQ`: the box of the layer `h + 1` contains `W_h^{∼2}`.
* `Label.IsSmallOld.LastStageReference.exists_gauge_norm_sub_le`: the bound.
* `Label.IsSmallOld.exists_gauge_boxNbhd`: a field with small plaquettes in `X^{∼-1}` is in a gauge near `1` next to the box.
* `Label.IsSmallOld.LastStageReference.exists_gauge_norm_sub_one_le`: the configuration of the last stage is in a gauge near `1` next to the box and outside the box of the layer `h + 1`.
* `Label.IsSmallOld.exists_norm_fieldAverage_sub_one_le_of_boxNbhd`: the averages of a field near `1` next to the box and outside the box of the layer `h + 1`, on the bonds of the layers above `h + 1`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

open Finset _root_.CoreLean.GaugeGroup

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L}
  {𝔫 : StageNumbers C G} {α a δ ϑ : ℝ} {B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ} {W : Data G C.toScales}
  {U₀ F : GField G C.size} {r : ℝ} {L eMc : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers} {Cs cs : ℝ}

/-- **The box of the layer `h + 1` contains `W_h^{∼2}`**: it is `Z''_{h+1} = W_h^{∼3}` (Core, `def:reduced-regions`, `def:box-fluctuation`). -/
theorem oldNbhd_two_subset_boxQ (hX : ℓ.IsSmallOld P.toOperationParams X) : ℓ.oldNbhd X (P.oldOrder n) 2 ⊆ ℓ.boxQ P.toOperationParams X (P.oldOrder n + 1) := by
  have h : ℓ.boxQ P.toOperationParams X (P.oldOrder n + 1) = ℓ.reducedRegion P.toOperationParams X (P.oldOrder n + 1) :=
    boxShell_succ_sub_eq_reducedRegion (Nat.lt_succ_self _) hX.oldOrder_add_one_lt.le
  rw [h, hX.reducedRegion_oldOrder_add_one]
  exact oldNbhd_mono (by norm_num)

/-- **The last stage and its reference field on the bonds** (Core, `prop:comparison`, in the setting of "Away from the old region" of `prop:last-tests`): there is a gauge transformation `u` such that on
every bond of `X` with no end in `W_h^{∼2}` and with its first end in a layer of an index at least `j`

`‖F^u(μ, x) - U₀(μ, x)‖ ≤ C_b (δ + e^{-¼ δ_b L M R_{h+1}} · 2(C_s B₃ a + δ + 2ϑ)) a₀/a_j`,

where `F` is on `X` the configuration of the last stage and `δ` bounds `B'` on the box. -/
theorem LastStageReference.exists_gauge_norm_sub_le (h : hX.LastStageReference hL 𝔫 α a δ ϑ B' W U₀) (hS : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesMeanTransports)
    (hs : IsAxialStraightConstants hr hG Cs cs) (ha : a ≤ K.a₁v) (hacs : K.B₃ * a ≤ cs) (hα : (C.L : ℝ) ^ 2 * α ≤ regAvgSmallConst G 𝔫.cubeTest.r C.L)
    (hαε : 2 * ((C.L : ℝ) ^ 2 * α) ≤ K.εStar Kd eMc) (hΔ : Cs * (K.B₃ * a) + δ + 2 * ϑ ≤ r) {cb δb Cb : ℝ} (hb : K.BondComparison hr hG eMc cb δb Cb)
    (hαc : 2 * ((C.L : ℝ) ^ 2 * α) ≤ cb) (hc : δ + 2 * (Cs * (K.B₃ * a) + δ + 2 * ϑ) ≤ cb) (hF : SupportField.restrict _ F = hX.localMinimiser hL 𝔫 P.depth W) :
    ∃ u : Site C.size → G.carrier, ∀ (j : ℕ) (μ : Fin 4), ∀ x ∈ (C.pi n ℓ.ord_le).unionSites X, x + unit _ μ ∈ (C.pi n ℓ.ord_le).unionSites X → x ∉ ℓ.oldNbhd X (P.oldOrder n) 2 →
      x + unit _ μ ∉ ℓ.oldNbhd X (P.oldOrder n) 2 → j ≤ (hX.boxHoleSeq hL 𝔫).toDomSeq.sc x →
      ‖(((F.gauge u) μ x : GLN) : Mat) - ((U₀ μ x : GLN) : Mat)‖ ≤
        Cb * (δ + Real.exp (-(δb / 2 * (C.L * C.M * C.R (P.oldOrder n + 1) / 2))) * (2 * (Cs * (K.B₃ * a) + δ + 2 * ϑ))) * (C.spacing 0 / C.spacing j) := by
  obtain ⟨B, hB, -⟩ := h.exists_isTwoMinimisersSetting (Kd := Kd) hS h𝔱 hs ha hacs hα hαε hΔ hF
  have hreg := (h.isRegularData_averages hS hα).mono hαc
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  obtain ⟨u, hu⟩ := hb (hS.boxHoleSupport hX hL) hB.fits hB.eMc_le hB.twentySeven_le hB.isCritical_left hB.isCritical_right hreg B _ δ _ hB.b₁_nonneg hB.b₂_nonneg hB.eqOnLayers
    hB.norm_le_of_notMem hB.norm_le_of_mem hc
  refine ⟨u, fun j μ x hx hx' hx₂ hx₂' hj ↦ hu j μ x _ (by positivity) ?_ hj fun i hi b _ hbS ↦ ?_⟩
  · have hc (y : Site C.size) (hy : y ∉ ℓ.oldNbhd X (P.oldOrder n) 2) : y ∈ (ℓ.oldNbhd X (P.oldOrder n) 1)ᶜ :=
      hX.siteNbhd_compl_oldNbhd_two_subset (subset_siteNbhd _ _ (mem_compl.2 hy))
    exact mem_bondsIn.2 ⟨mem_inter.2 ⟨hx, hc _ hx₂⟩, mem_inter.2 ⟨hx', hc _ hx₂'⟩⟩
  · obtain ⟨_, hbS⟩ := hbS
    exact hX.half_mul_le_siteDist_bc_boxHoleSeq hL 𝔫 (subset_siteNbhd _ _ (mem_compl.2 hx₂)) hbS (by simp [bondEnds])

omit [CompactSpace G.carrier] in
/-- **The gauge of a ball about the box** (Core, `lem:box-gauges`(i)): the box `Λ_X` lies in a cube of the side `100 M a_n`, so that it lies with its neighbourhood in a ball in `X^{∼-1}` if `R_n ≥ 107`. A field
with plaquettes of at most `η L^{-2n}` in `X^{∼-1}` has a gauge transform within `636 M √N η L^{-n}` of `1` on the bonds next to the box. -/
theorem exists_gauge_boxNbhd (hX : ℓ.IsSmallOld P.toOperationParams X) (hR : 107 ≤ C.R n) (V : GField G C.size) {η : ℝ}
    (h : ∀ p ∈ plaquettesIn (ℓ.componentInterior X), (plaqDev V p : ℝ) ≤ η * (((C.L : ℝ) ^ n) ^ 2)⁻¹) :
    ∃ u : Site C.size → G.carrier, ∀ μ, ∀ x ∈ ℓ.boxNbhd P.toOperationParams X (6 * C.L ^ n), x + unit _ μ ∈ ℓ.boxNbhd P.toOperationParams X (6 * C.L ^ n) →
      ‖(((V.gauge u) μ x : GLN) : Mat) - 1‖ ≤ 636 * C.M * (Real.sqrt N * η) * ((C.L : ℝ) ^ n)⁻¹ := by
  rcases (ℓ.treatedBox P.toOperationParams X).eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
  · refine ⟨1, fun μ x hx => ?_⟩
    obtain ⟨y, hy, -⟩ := mem_boxNbhd.1 hx
    rw [he] at hy
    exact absurd hy (notMem_empty y)
  have hLn : 0 < C.L ^ n := pow_pos C.L_pos n
  have hM : 1 ≤ C.M := Nat.one_le_pow _ _ C.L_pos
  have hML : C.L ^ n ≤ C.M * C.L ^ n := Nat.le_mul_of_pos_left _ hM
  have hMR : 107 * (C.M * C.L ^ n) ≤ C.M * C.R n * C.L ^ n := by
    calc 107 * (C.M * C.L ^ n) ≤ C.R n * (C.M * C.L ^ n) := Nat.mul_le_mul_right _ hR
      _ = _ := by ring
  -- the box lies in a ball about each of its points
  have hdiam : ∀ y ∈ ℓ.treatedBox P.toOperationParams X, dinf y x₀ ≤ 100 * (C.M * C.L ^ n) := by
    intro y hy
    obtain ⟨hj, c, hc⟩ := hX.inCube_treatedBox
    have hn := near_of_mem_box (fun _ => le_rfl) (CubeGrid.mem_unionSites.1 (hc hy)) (CubeGrid.mem_unionSites.1 (hc hx₀))
    have h1 := CubeGrid.dinf_le_of_near hn
    rwa [C.r_side, hX.M_mul_R_mul_pow_baseOrder_succ_eq] at h1
  have hball : ∀ x ∈ ℓ.boxNbhd P.toOperationParams X (6 * C.L ^ n), x ∈ siteBox x₀ (106 * (C.M * C.L ^ n)) := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := mem_boxNbhd.1 hx
    have h1 := hdiam y hy
    have h2 := dinf_triangle x y x₀
    rw [dinf_comm x y] at h2
    exact mem_siteBox.2 (by omega)
  -- the ball lies in `X`, and is smaller than the torus
  have hsub : siteBox x₀ (106 * (C.M * C.L ^ n)) ⊆ ℓ.componentInterior X := fun y hy => by
    have h1 := mem_siteBox.1 hy
    rw [dinf_comm] at h1
    exact hX.mem_componentInterior_of_dinf_le hx₀ (by omega)
  have hsize : 2 * (106 * (C.M * C.L ^ n)) + 1 < C.size := by
    have h1 : C.M * C.R n * C.L ^ n ≤ C.L ^ (C.mT + C.k) := by
      have h2 : C.M * C.R n * C.L ^ n = C.L ^ (C.eM + C.eR n + n) := by simp [CubeSystem.M, CubeSystem.R, pow_add]
      rw [h2]
      exact Nat.pow_le_pow_right C.L_pos (C.fits n ℓ.ord_le)
    have h3 : C.size = 2 * C.L ^ (C.mT + C.k) := rfl
    omega
  obtain ⟨u, hu⟩ := exists_gauge_siteBox hsize V fun p hp => h p (plaquettesIn_mono hsub hp)
  refine ⟨u, fun μ x hx hx' => (hu μ x (hball x hx) (hball _ hx')).trans_eq ?_⟩
  have hL0 : (C.L : ℝ) ^ n ≠ 0 := by exact_mod_cast hLn.ne'
  push_cast
  field_simp
  ring

/-- **The last stage is in a gauge near `1` next to the box** (Core, the proof of `lem:box-test-action`, step (5)): with the error
`ε = 636 M √N α + C_b (δ + e^{-¼ δ_b L M R_{h+1}} · 2(C_s B₃ a + δ + 2ϑ)) L^{n-h-1}`
there is a gauge transformation `u` such that `F^u` is within `ε L^{-n}` of `1` on the bonds next to the box `Λ_X` with no end in the box of the layer `h + 1`. -/
theorem LastStageReference.exists_gauge_norm_sub_one_le (h : hX.LastStageReference hL 𝔫 α a δ ϑ B' W U₀) (hR : 107 ≤ C.R n) (hS : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesMeanTransports)
    (hs : IsAxialStraightConstants hr hG Cs cs) (ha : a ≤ K.a₁v) (hacs : K.B₃ * a ≤ cs) (hα : (C.L : ℝ) ^ 2 * α ≤ regAvgSmallConst G 𝔫.cubeTest.r C.L)
    (hαε : 2 * ((C.L : ℝ) ^ 2 * α) ≤ K.εStar Kd eMc) (hΔ : Cs * (K.B₃ * a) + δ + 2 * ϑ ≤ r) {cb δb Cb : ℝ} (hb : K.BondComparison hr hG eMc cb δb Cb)
    (hαc : 2 * ((C.L : ℝ) ^ 2 * α) ≤ cb) (hc : δ + 2 * (Cs * (K.B₃ * a) + δ + 2 * ϑ) ≤ cb) (hF : SupportField.restrict _ F = hX.localMinimiser hL 𝔫 P.depth W) :
    ∃ u : Site C.size → G.carrier, ∀ μ, ∀ x ∈ ℓ.boxNbhd P.toOperationParams X (6 * C.L ^ n), x + unit _ μ ∈ ℓ.boxNbhd P.toOperationParams X (6 * C.L ^ n) →
      x ∉ ℓ.boxQ P.toOperationParams X (P.oldOrder n + 1) → x + unit _ μ ∉ ℓ.boxQ P.toOperationParams X (P.oldOrder n + 1) →
      ‖(((F.gauge u) μ x : GLN) : Mat) - 1‖ ≤ (636 * C.M * (Real.sqrt N * α) +
        Cb * (δ + Real.exp (-(δb / 2 * (C.L * C.M * C.R (P.oldOrder n + 1) / 2))) * (2 * (Cs * (K.B₃ * a) + δ + 2 * ϑ))) * (C.L : ℝ) ^ (n - (P.oldOrder n + 1))) * ((C.L : ℝ) ^ n)⁻¹ := by
  have hsp (i : ℕ) : C.spacing 0 / C.spacing i = ((C.L : ℝ) ^ i)⁻¹ := by
    rw [Scales.spacing_div_spacing, Nat.cast_zero, zero_sub, zpow_neg, zpow_natCast]
  have hhn : P.oldOrder n + 1 ≤ n := hX.oldOrder_add_one_lt.le
  have hL0 : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  obtain ⟨v, hv⟩ := h.exists_gauge_norm_sub_le (Kd := Kd) hS h𝔱 hs ha hacs hα hαε hΔ hb hαc hc hF
  obtain ⟨u, hu⟩ := hX.exists_gauge_boxNbhd hR U₀ (η := α) fun p hp => by
    have h1 := h.plaqDev_reference_le (mem_plaquettesIn.1 hp).2
    rwa [hsp, inv_pow] at h1
  -- the sites next to the box and outside the box of the layer `h + 1`
  have hX' : ∀ x ∈ ℓ.boxNbhd P.toOperationParams X (6 * C.L ^ n), x ∈ ℓ.componentInterior X := fun x hx => by
    obtain ⟨y, hy, hyx⟩ := mem_boxNbhd.1 hx
    refine hX.mem_componentInterior_of_dinf_le hy (hyx.trans ?_)
    have h1 : 1 ≤ C.M * C.R n := Nat.mul_pos (Nat.one_le_pow _ _ C.L_pos) (by omega)
    have h2 := Nat.mul_le_mul_right (C.L ^ n) h1
    omega
  refine ⟨u * v, fun μ x hx hx' hxQ hxQ' => ?_⟩
  have hx₂ : x ∉ ℓ.oldNbhd X (P.oldOrder n) 2 := fun h1 => hxQ (hX.oldNbhd_two_subset_boxQ h1)
  have hsc : P.oldOrder n + 1 ≤ (hX.boxHoleSeq hL 𝔫).toDomSeq.sc x := by
    refine ((hX.boxHoleSeq hL 𝔫).toDomSeq.mem_iff x _).1 ((DomainSeq.mem_toDomSeq_Ω _).2 ((hX.mem_boxHoleSeq_Ω_iff_mem_reducedΩ hL 𝔫 hhn (hX' x hx) (subset_siteNbhd _ _ (mem_compl.2 hx₂))).2 ?_))
    by_cases hxΛ : x ∈ ℓ.treatedBox P.toOperationParams X
    · exact hX.mem_reducedΩ_of_notMem_boxQ hxΛ (Nat.le_succ _) hhn hxQ
    · exact hX.mem_reducedΩ_of_notMem_treatedBox (ℓ.componentInterior_subset X (hX' x hx)) hxΛ hhn
  have h1 := hv _ μ x (ℓ.componentInterior_subset X (hX' x hx)) (ℓ.componentInterior_subset X (hX' _ hx')) hx₂ (fun h1 => hxQ' (hX.oldNbhd_two_subset_boxQ h1)) hsc
  have h2 := hu μ x hx hx'
  -- the gauge transformation `u` keeps the norm of the difference
  have h3 : ‖(((F.gauge (u * v)) μ x : GLN) : Mat) - (((U₀.gauge u) μ x : GLN) : Mat)‖ = ‖(((F.gauge v) μ x : GLN) : Mat) - ((U₀ μ x : GLN) : Mat)‖ := by
    have e : (((F.gauge (u * v)) μ x : GLN) : Mat) - (((U₀.gauge u) μ x : GLN) : Mat) =
        ((u x : GLN) : Mat) * ((((F.gauge v) μ x : GLN) : Mat) - ((U₀ μ x : GLN) : Mat)) * (((u (x + unit _ μ))⁻¹ : G.carrier) : GLN) := by
      rw [← GField.gauge_gauge, mul_sub, sub_mul]
      rfl
    rw [e, CStarRing.norm_mul_mem_unitary _ (G.unitary _ (u (x + unit _ μ))⁻¹.2), CStarRing.norm_mem_unitary_mul _ (G.unitary _ (u x).2)]
  have hpow : ((C.L : ℝ) ^ (P.oldOrder n + 1))⁻¹ = (C.L : ℝ) ^ (n - (P.oldOrder n + 1)) * ((C.L : ℝ) ^ n)⁻¹ := by
    have h4 : (C.L : ℝ) ^ n = (C.L : ℝ) ^ (n - (P.oldOrder n + 1)) * (C.L : ℝ) ^ (P.oldOrder n + 1) := by rw [← pow_add, Nat.sub_add_cancel hhn]
    rw [h4]
    field_simp
  rw [hsp, hpow] at h1
  calc ‖(((F.gauge (u * v)) μ x : GLN) : Mat) - 1‖ ≤ ‖(((F.gauge (u * v)) μ x : GLN) : Mat) - (((U₀.gauge u) μ x : GLN) : Mat)‖ + ‖(((U₀.gauge u) μ x : GLN) : Mat) - 1‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := (add_le_add (h3.trans_le h1) h2).trans_eq (by ring)

/-- **The averages next to the box**: if a field is within `ε L^{-n}` of `1` on the bonds next to the box with no end in the box of the layer `h + 1`, then its averages of the order `i ≤ n`, `i > h + 1`,
are within a multiple of `ε` of `1` on the bonds next to the box with an end outside the box of the layer `i`. The blocks of the bond are at the distance `2 L^i` of its ends, and the box of the layer `h + 1`
is further from the complement of the box of the layer `i`. -/
theorem exists_norm_fieldAverage_sub_one_le_of_boxNbhd (hr : G.IsLogRadius r) {L : ℕ} (hL3 : 3 ≤ L) :
    ∃ ε₀ C₀ : ℝ, 0 < ε₀ ∧ 0 ≤ C₀ ∧ ∀ (C : CubeSystem), C.L = L → 28 ≤ C.L → ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx), ℓ.IsSmallOld P.toOperationParams X →
      ∀ (U : GField G C.size) (ε : ℝ), 0 ≤ ε → ε ≤ ε₀ →
      (∀ μ, ∀ x ∈ ℓ.boxNbhd P.toOperationParams X (6 * C.L ^ n), x + unit _ μ ∈ ℓ.boxNbhd P.toOperationParams X (6 * C.L ^ n) →
        x ∉ ℓ.boxQ P.toOperationParams X (P.oldOrder n + 1) → x + unit _ μ ∉ ℓ.boxQ P.toOperationParams X (P.oldOrder n + 1) → ‖((U μ x : GLN) : Mat) - 1‖ ≤ ε * ((C.L : ℝ) ^ n)⁻¹) →
      ∀ i (hi : i ≤ C.k), P.oldOrder n + 1 < i → i ≤ n → ∀ b : Fin 4 × Site (C.cellNum i), (C.cells i hi).centre b.2 ∈ ℓ.boxNbhd P.toOperationParams X (4 * C.L ^ n) →
      ((C.cells i hi).centre b.2 ∉ ℓ.boxQ P.toOperationParams X i ∨ (C.cells i hi).centre (b.2 + unit _ b.1) ∉ ℓ.boxQ P.toOperationParams X i) → ‖((fieldAverage C.toScales hr i hi U b.1 b.2 : GLN) : Mat) - 1‖ ≤ C₀ * ε := by
  obtain ⟨ε₀, hε₀, C₀, hC₀, H⟩ := exists_norm_fieldAverage_sub_one_le_of_bondCells (G := G) hr hL3
  refine ⟨ε₀, C₀, hε₀, hC₀, ?_⟩
  rintro C rfl hL n ℓ P X hX U ε h0 hε hU i hi hhi hin b hb hbQ
  have hL1 : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have hLp (m : ℕ) : 0 < C.L ^ m := pow_pos C.L_pos m
  refine H C.toScales rfl C.one_le_mT U i hi b ε h0 hε fun μ x hx hx' => ?_
  have hd (y : Site C.size) (hy : y ∈ C.bondCells hi b) : dinf ((C.cells i hi).centre b.2) y ≤ 2 * C.L ^ i := Scales.dinf_le_two_mul_of_mem_bondCells (C.toScales.centre_mem_bondCells_left hi b) hy
  have hin' : C.L ^ i ≤ C.L ^ n := Nat.pow_le_pow_right C.L_pos hin
  have hn (y : Site C.size) (hy : y ∈ C.bondCells hi b) : y ∈ ℓ.boxNbhd P.toOperationParams X (6 * C.L ^ n) := by
    obtain ⟨z, hz, hzb⟩ := mem_boxNbhd.1 hb
    refine mem_boxNbhd.2 ⟨z, hz, ?_⟩
    have h1 := dinf_triangle z ((C.cells i hi).centre b.2) y
    have h2 := hd y hy
    omega
  have hQ (y : Site C.size) (hy : y ∈ C.bondCells hi b) : y ∉ ℓ.boxQ P.toOperationParams X (P.oldOrder n + 1) := fun hyQ => by
    obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
    have h1 := hX.distGE_reducedRegion_succ hL (j := l) (by omega) (by omega)
    rw [← boxShell_succ_sub_eq_reducedRegion (by omega) (by omega), ← boxShell_succ_sub_eq_reducedRegion (by omega) hin] at h1
    obtain ⟨z, hz, hzQ⟩ : ∃ z ∈ C.bondCells hi b, z ∉ ℓ.boxQ P.toOperationParams X (l + 1) :=
      hbQ.elim (fun h => ⟨_, C.toScales.centre_mem_bondCells_left hi b, h⟩) fun h => ⟨_, C.toScales.centre_mem_bondCells_right hi b, h⟩
    have h2 := h1 y (hX.boxQ_mono (by omega) hyQ) _ (mem_compl.2 hzQ)
    have h3 : dinf y z ≤ 2 * C.L ^ (l + 1) := Scales.dinf_le_two_mul_of_mem_bondCells hy hz
    have h4 : C.L ^ 2 ≤ C.M := Nat.pow_le_pow_right C.L_pos (by have := C.eM₂_add_two_le; omega)
    have h5 : C.L ≤ C.M := (Nat.le_self_pow (by norm_num) _).trans h4
    have h6 := Nat.mul_le_mul_right (C.L ^ l) h5
    have h7 : 27 * C.M * C.L ^ l = 27 * (C.M * C.L ^ l) := by ring
    have h8 := hLp l
    rw [pow_succ'] at h3
    rw [h7] at h2
    have h9 : 0 < C.L * C.L ^ l := Nat.mul_pos C.L_pos h8
    omega
  have h1 := hU μ x (hn x hx) (hn _ hx') (hQ x hx) (hQ _ hx')
  have hLi : (0 : ℝ) < (C.L : ℝ) ^ i := by positivity
  have h2 : (C.L : ℝ) ^ i * ((C.L : ℝ) ^ n)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact div_le_one_of_le₀ (pow_le_pow_right₀ hL1 hin) (by positivity)
  calc (C.L : ℝ) ^ i * ‖((U μ x : GLN) : Mat) - 1‖ ≤ (C.L : ℝ) ^ i * (ε * ((C.L : ℝ) ^ n)⁻¹) := mul_le_mul_of_nonneg_left h1 hLi.le
    _ = ε * ((C.L : ℝ) ^ i * ((C.L : ℝ) ^ n)⁻¹) := by ring
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left h2 h0
    _ = ε := mul_one ε

end Label.IsSmallOld

end CoreLean.WilsonLoop
