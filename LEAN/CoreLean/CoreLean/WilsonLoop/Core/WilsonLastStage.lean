module

public import CoreLean.WilsonLoop.Core.LastStageOutside
public import CoreLean.WilsonLoop.Core.StageInvariance
public import CoreLean.WilsonLoop.Core.WilsonLocalReal
public import CoreLean.WilsonLoop.Core.WilsonTailCollar

/-!
# The last stage and the background of the box near the complement of a component

Step (5) of "The local part" in the proof of `prop:lumped-real` (Core, `BALABAN_CORE.tex`): the plaquettes with `ζ_X < 1` lie within `(5/2) M R_n a_n` of the complement of `X`. There the sequence of the last stage is the minimal sequence of `X`, and the data of
`c^{(N)}_X` and of `U^r_0` agree outside `X^{∼-6}`, so that the actions of the two minimal configurations with the weight `1 - ζ_X` differ by a multiple of `(L M R_n)⁴ e^{-δ₂ M R_n/8}`: the count of the fine layers next to the complement of `X` is beaten by the decay across the layers, as in `lem:wilson-tail`(5).

* `Label.IsSmallOld.boxActionWeight_margin`: the place of the plaquettes with `ζ_X ≠ 1`.
* `MinimiserConstants.exists_abs_lastStage_sub_le`: the comparison.
-/

@[expose] public section

open Finset

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks SupportField _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N}

/-- **The plaquettes with `ζ_X ≠ 1`** (Core, the proof of `prop:lumped-real`, "The local part", (5)): their corners are farther than `3 M R_n a_n` from `X^{∼-6}`. -/
theorem Label.IsSmallOld.boxActionWeight_margin {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {X : Finset (C.pi n ℓ.ord_le).Idx} {p : Site C.size × Fin 4 × Fin 4} (hp : p.2.1 ≠ p.2.2) (hζ : ℓ.boxActionWeight X p ≠ 1) {z : Site C.size}
    (hz : z ∈ plaqCorners p.1 p.2.1 p.2.2) {u : Site C.size} (hu : u ∈ ℓ.componentInterior X 6) : 3 * (C.M * C.R n * C.L ^ n) ≤ dinf u z := by
  obtain ⟨c, hc, y, hy, hcy⟩ : ∃ c ∈ plaqCorners p.1 p.2.1 p.2.2, ∃ y ∉ (C.pi n ℓ.ord_le).unionSites X, (dinf c y : ℝ) < 5 / 2 * (C.M * C.R n * C.L ^ n : ℕ) := by
    by_contra! h
    exact hζ (boxActionWeight_eq_one_of_forall_le h)
  have h₁ : 2 * dinf c y < 5 * (C.M * C.R n * C.L ^ n) := by
    have : 2 * (dinf c y : ℝ) < 5 * (C.M * C.R n * C.L ^ n : ℕ) := by linarith only [hcy]
    exact_mod_cast this
  have h₂ := distGE_componentInterior (ℓ := ℓ) X 6 u hu y (mem_compl.2 hy)
  have h₃ := dinf_le_one_of_mem_plaqCorners hp hz hc
  have h₄ := dinf_triangle u z y
  have h₅ := dinf_triangle z c y
  have h₆ := C.two_mul_pow_le_M_mul_R_mul_pow n n
  have h₇ := pow_pos C.L_pos n
  omega

namespace MinimiserConstants

variable [CompactSpace G.carrier] [NeZero N] {r : ℝ}

/-- **The last stage and the background of the box near the complement of `X`** (Core, the proof of `prop:lumped-real`, "The local part", (5), by `lem:two-minimisers-near`): let `U` be minimal for data `V` of the last stage on `X ∩ W⁺` and `U'` minimal for data `V'` of the minimal sequence of `X`,
both in the axial gauge and for data regular with `2 a_⋆`, which agree at the bonds of the layers of the last stage in `X` with no end in `X^{∼-6}`. Then `g⁻² |A((1 - ζ_X) χ_X, U) - A((1 - ζ_X) χ_X, U')| ≤ A g⁻² (L M R_n)⁴ (a_⋆ + b)² e^{-δ₂ M R_n/8}`, for `32 log L ≤ 27 δ₂ M_c`. -/
theorem exists_abs_lastStage_sub_le (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (K : MinimiserConstants G r L) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ Q : LocalisedBackgroundConstants, ∃ A : ℝ, 0 ≤ A ∧
    ∀ {C : CubeSystem} (𝔫 : StageNumbers C G) {eMc : ℕ} {Kd : BackgroundFieldNumbers}, 𝔫.MinimiserSetting K hr hG eMc → K.TwoMinimisersComparison hr hG eMc Kd Q →
    ∀ {aStar b : ℝ}, 0 ≤ b → K.IsWilsonTailNumbers Q Kd C eMc 𝔫.cubeTest.M₁ Cs cs aStar b → 32 * Real.log C.L ≤ 27 * Q.δ₂ * (C.L : ℝ) ^ eMc →
    ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) {V V' : Data G C.toScales},
      (∀ i (hi : i ≤ C.k), ∀ c ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi, c ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X) → c ∉ C.bondsMeeting i hi (ℓ.componentInterior X 6) → V' i c.1 c.2 = V i c.1 c.2) →
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth) (ℓ.componentSupport X) V (2 * aStar) →
      IsRegularData 𝔫.cubeTest.hr (𝔫.cubeTest.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)) ((C.pi n ℓ.ord_le).unionSites X) V' (2 * aStar) →
    ∀ {U U' : GField G C.size} {t t' : RetainedGauge.TransportRule},
      IsMinimal 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth) (ℓ.componentSupport X) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v V (restrict (ℓ.componentSupport X) U) →
      IsMinimal 𝔫.cubeTest.hr (𝔫.cubeTest.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)) ((C.pi n ℓ.ord_le).unionSites X) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v V' (restrict ((C.pi n ℓ.ord_le).unionSites X) U') →
      (hX.stageLocalSeq hL 𝔫 P.depth).IsAxialGaugeOn (ℓ.componentSupport X) (TransportRule.ofRetained C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG t) 𝔫.cubeTest.hr V (restrict (ℓ.componentSupport X) U) →
      (𝔫.cubeTest.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).IsAxialGaugeOn ((C.pi n ℓ.ord_le).unionSites X) (TransportRule.ofRetained C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG t') 𝔫.cubeTest.hr V' (restrict ((C.pi n ℓ.ord_le).unionSites X) U') →
    ∀ g : ℝ,
      (g ^ 2)⁻¹ * |(plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) (fun p ↦ 1 - ℓ.boxActionWeight X p) U.toConfig).re - (plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) (fun p ↦ 1 - ℓ.boxActionWeight X p) U'.toConfig).re| ≤
        A * (g ^ 2)⁻¹ * (C.L * C.M * C.R n) ^ 4 * (aStar + b) ^ 2 * Real.exp (-(Q.δ₂ * C.M * C.R n / 8)) := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_abs_action_sub_le_of_restrict hr hG
  refine ⟨Cs, hCs, cs, hcs, fun Q ↦ ?_⟩
  obtain ⟨A, hA, hbr⟩ := exists_wilsonBracket_le K Q
  refine ⟨A * ((L : ℝ) ^ 12 * 100 ^ 4), by positivity, ?_⟩
  intro C 𝔫 eMc Kd hS hcomp a b hb hnum hδL n ℓ P X hX hL V V' hV hreg hreg' U U' t t' hU hU' hax hax' g
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  obtain rfl := hS.eMc_eq
  have hK := hS.isMinimalOrbit
  rw [hS.a₀v_eq] at hU hU'
  let W₀ := (C.pi n ℓ.ord_le).unionSites X
  let I₀ := ℓ.componentInterior X 6
  let Z₀ := W₀ \ I₀
  let T := 𝔫.cubeTest
  let D := T.freeSeq n ℓ.ord_le W₀
  let B := hX.stageLocalSeq hL 𝔫 P.depth
  let S := T.freeSeq n ℓ.ord_le Z₀
  have hMc := hnum.R₂_mul_M₁_le
  have hZ : Z₀ ⊆ W₀ := sdiff_subset
  have hZI : Disjoint Z₀ I₀ := disjoint_left.2 fun _ h ↦ (mem_sdiff.1 h).2
  have hu : (C.pi n ℓ.ord_le).IsUnion Z₀ := (hX.isUnion_r.sdiff ((C.r n ℓ.ord_le).isUnion_shrinkSites _ 6)).of_dvd (C.pi_side_dvd_r ℓ.ord_le)
  have hD (i) : S.Ω i ⊆ D.Ω i := minimalSeq_Ω_mono hZ i
  have hBD (i) : B.Ω i ⊆ D.Ω i := DomainSeq.localisedSeq_Ω_subset_minimalSeq i
  -- outside `X^{∼-6}` the sequence of the last stage is the minimal sequence of `X`
  have hB₀ {i : ℕ} (hi : i ≤ n) : Z₀ ∩ D.Ω i ⊆ B.Ω i := fun x hx ↦
    hX.minimalDomain_sdiff_subset_stageLocalSeq_Ω hL 𝔫 (by norm_num) hi (mem_sdiff.2 ⟨(mem_inter.1 hx).2, (mem_sdiff.1 (mem_inter.1 hx).1).2⟩)
  have hB (i) : S.Ω i ⊆ B.Ω i := fun x hx ↦ by
    rcases Nat.eq_zero_or_pos i with rfl | hi₀
    · simp [B.Ω_zero]
    have hi := DomainSeq.le_of_mem_Ω minimalSeq_Ω_succ hx
    have hxS := hx
    rw [show S.Ω i = _ from minimalSeq_Ω_of_le hi] at hxS
    exact hB₀ hi (mem_inter.2 ⟨minimalDomain_subset hi₀ hxS, hD i hx⟩)
  have hw₀ : 32 * (C.L ^ T.eMc * C.L ^ n) ≤ C.M * C.R n * C.L ^ n := by
    rw [← mul_assoc]
    refine le_trans ?_ (C.two_mul_pow_mul_pow_le_M_mul_R_mul_pow (show T.eMc + 1 < C.eM from 𝔫.eMc_add_two_le) n n)
    rw [pow_succ', ← mul_assoc 2]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have hcut (u) (hu : u ∈ W₀ \ Z₀) (y) (hy : y ∉ W₀) : C.M * C.R n * C.L ^ n < dinf u y := by
    have h : u ∈ I₀ := by_contra fun ho ↦ (mem_sdiff.1 hu).2 (mem_sdiff.2 ⟨(mem_sdiff.1 hu).1, ho⟩)
    have := Label.distGE_componentInterior (ℓ := ℓ) X 6 u h y (mem_compl.2 hy)
    have := C.one_le_M_mul_R_mul_pow n
    omega
  have hM₁ : T.M₁ ≤ C.L ^ T.eMc := 𝔫.toBoundaryParams.M₁_le
  have hnew {i : ℕ} {hi : i ≤ C.k} {c : Fin 4 × Site (C.cellNum i)} (hc : c ∈ S.layerBonds i hi) (ho : c ∉ D.layerBonds i hi) :=
    Label.top_of_notMem_layerBonds_of_cut (ℓ := ℓ) (X := X) hZ hcut hL hnum.eMc_le_eM₂ hM₁ hc ho
  have hcB {i : ℕ} {hi : i ≤ C.k} {c : Fin 4 × Site (C.cellNum i)} (hc : c ∈ S.layerBonds i hi) (hcD : c ∈ D.layerBonds i hi) : c ∈ B.layerBonds i hi := by
    obtain ⟨-, hl, hr⟩ := D.mem_layerBonds.1 hcD
    exact B.mem_layerBonds.2 ⟨(S.mem_layerBonds.1 hc).1.imp (@hB i _) (@hB i _), fun h ↦ hl (hBD _ h), fun h ↦ hr (hBD _ h)⟩
  have heq {i : ℕ} {hi : i ≤ C.k} {c : Fin 4 × Site (C.cellNum i)} (hc : c ∈ B.layerBonds i hi) (hz : c ∈ C.bondsWithin i hi Z₀) : V' i c.1 c.2 = V i c.1 c.2 :=
    hV i hi c hc (Scales.bondsWithin_mono hZ hz) (disjoint_right.1 (Scales.disjoint_bondsMeeting_bondsWithin hZI.symm) hz)
  have fits (E : DomainSeq C.toScales T.eMc T.heMc 27) : K.Fits E := K.fits_of_le rfl T.heMc hMc (by norm_num) le_rfl E
  let Y := T.freeSeqSupport (heM₁ := hS.eM₁_le) K.R₂_pos hnum.M₁_pos hMc hnum.eMc_le_eM₂ (CubeGrid.isUnion_unionSites X)
  let YB := hS.stageSupport hX hL P.depth
  let R := T.freeSeqSupport (heM₁ := hS.eM₁_le) K.R₂_pos hnum.M₁_pos hMc hnum.eMc_le_eM₂ hu
  have hZB : Z₀ ⊆ YB.sites := fun x hx ↦ hX.mem_componentSupport_of_notMem_oldNbhd (k := 0) (hZ hx) fun h ↦ (mem_sdiff.1 hx).2 (hX.oldNbhd_subset_componentInterior le_rfl hX.oldOrder_lt (m := 0) (k := 6) (by omega) h)
  let w := fun p : Site C.size × Fin 4 × Fin 4 ↦ 1 - ℓ.boxActionWeight X p
  let Pl := (plaquettesIn W₀).filter fun p ↦ ℓ.boxActionWeight X p ≠ 1
  have hfar (p) (h : p ∈ Pl) (z) (hz : z ∈ plaqCorners p.1 p.2.1 p.2.2) (u) (hu : u ∈ I₀) : 3 * (C.M * C.R n * C.L ^ n) ≤ dinf u z :=
    Label.IsSmallOld.boxActionWeight_margin (mem_plaquettesIn.1 (mem_filter.1 h).1).1.ne (mem_filter.1 h).2 hz hu
  have hPl : Pl ⊆ plaquettesIn Z₀ := fun p h ↦ by
    obtain ⟨hlt, hpX⟩ := mem_plaquettesIn.1 (mem_filter.1 h).1
    refine mem_plaquettesIn.2 ⟨hlt, fun z hz ↦ mem_sdiff.2 ⟨hpX hz, fun hzI ↦ ?_⟩⟩
    have := hfar p h z hz z hzI
    have := C.one_le_M_mul_R_mul_pow n
    rw [dinf_self] at *
    omega
  have hsc (p) (h : p ∈ Pl) (z) (hz : z ∈ plaqCorners p.1 p.2.1 p.2.2) : D.toDomSeq.sc z ≤ S.toDomSeq.sc z := by
    have hzD : z ∈ D.Ω (D.toDomSeq.sc z) := (D.toDomSeq.mem_iff _ _).2 le_rfl
    have hn := DomainSeq.le_of_mem_Ω minimalSeq_Ω_succ hzD
    refine (S.toDomSeq.mem_iff _ _).1 (S.mem_toDomSeq_Ω.2 ?_)
    rw [show D.Ω (D.toDomSeq.sc z) = _ from minimalSeq_Ω_of_le hn] at hzD
    rw [show S.Ω (D.toDomSeq.sc z) = _ from minimalSeq_Ω_of_le hn]
    refine subset_minimalDomain_of_distGE_sdiff (singleton_subset_iff.2 hzD) (fun u hu v hv ↦ ?_) (mem_singleton_self _)
    obtain rfl := mem_singleton.1 hv
    have h₁ := (minimalDepth_le_four_mul (S := C.toScales) (by omega) hM₁ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos hn))
    rw [mul_assoc 4] at h₁
    have := hfar p h v hz u (by_contra fun ho ↦ (mem_sdiff.1 hu).2 (mem_sdiff.2 ⟨(mem_sdiff.1 hu).1, ho⟩))
    omega
  have hDS (z) : S.toDomSeq.sc z ≤ D.toDomSeq.sc z := (D.toDomSeq.mem_iff z _).1 (hD _ ((S.toDomSeq.mem_iff z _).2 le_rfl))
  have hsn (z) : S.toDomSeq.sc z ≤ n := DomainSeq.le_of_mem_Ω minimalSeq_Ω_succ ((S.toDomSeq.mem_iff z _).2 le_rfl)
  have hDn (z) : D.toDomSeq.sc z ≤ n := DomainSeq.le_of_mem_Ω minimalSeq_Ω_succ ((D.toDomSeq.mem_iff z _).2 le_rfl)
  -- the sites far from the complement of `X` and from the cut lie in the last domain of the restriction
  have hlast (v : Site C.size) (h₁ : ∀ y ∉ W₀, C.M * C.R n * C.L ^ n ≤ 2 * dinf v y) (h₂ : ∀ u ∈ I₀, C.M * C.R n * C.L ^ n ≤ dinf u v) : v ∈ S.Ω n := by
    have hdepth := minimalDepth_le_four_mul (S := C.toScales) (by omega) hM₁ n
    rw [mul_assoc 4] at hdepth
    rw [show S.Ω n = _ from minimalSeq_Ω_of_le le_rfl]
    refine subset_minimalDomain_of_distGE_sdiff (X := W₀) (singleton_subset_iff.2 (mem_minimalDomain_of_distGE (Nat.add_le_add T.heMc ℓ.ord_le) fun y hy v' hv' ↦ ?_)) (fun u hu v' hv' ↦ ?_) (mem_singleton_self _)
    · obtain rfl := mem_singleton.1 hv'
      have := h₁ y (mem_compl.1 hy)
      rw [dinf_comm]
      omega
    · obtain rfl := mem_singleton.1 hv'
      have := h₂ u (by_contra fun ho ↦ (mem_sdiff.1 hu).2 (mem_sdiff.2 ⟨(mem_sdiff.1 hu).1, ho⟩))
      omega
  -- the distance from a tested plaquette to the bonds near the cut, across the layers between
  have hdist (p) (h : p ∈ Pl) (z) (hz : z ∈ plaqCorners p.1 p.2.1 p.2.2) {i : ℕ} (hi : i ≤ C.k) (y : Site (C.cellNum i)) (u) (hu : u ∈ W₀ \ Z₀) (huy : dinf u ((C.cells i hi).centre y) ≤ 4 * (C.L ^ T.eMc * C.L ^ n) + C.L ^ n) :
      (C.M : ℝ) * C.R n / 4 + 27 * (C.L : ℝ) ^ T.eMc / 2 * ((n - S.toDomSeq.sc z - 1 : ℕ) : ℝ) ≤ S.siteDist (SmallFieldBlocks.bc S.toDomSeq z) ((C.cells i hi).centre y) := by
    have huI : u ∈ I₀ := by_contra fun ho ↦ (mem_sdiff.1 hu).2 (mem_sdiff.2 ⟨(mem_sdiff.1 hu).1, ho⟩)
    have h₅ : C.L ^ n ≤ C.L ^ T.eMc * C.L ^ n := Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _)
    by_cases hz' : ∃ y ∉ W₀, 2 * dinf z y ≤ C.M * C.R n * C.L ^ n + 2
    · have key := Label.le_siteDist_of_collar (ℓ := ℓ) (X := X) (D := S) (z := z) (u := (C.cells i hi).centre y) hL minimalSeq_Ω_succ (fun v _ h₁ h₂ ↦ hlast v (fun y hy ↦ by have := h₁ y hy; omega) fun u hu ↦ ?_) hz' fun w hw ↦ ?_
      · refine le_trans (add_le_add le_rfl ?_) key
        have hinv : (C.L : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos (by exact_mod_cast (by omega : 2 ≤ C.L))
        have h₀ : 0 ≤ 27 * (C.L : ℝ) ^ T.eMc * ((n - S.toDomSeq.sc z - 1 : ℕ) : ℝ) := by positivity
        push_cast
        linarith only [mul_le_mul_of_nonneg_right hinv h₀]
      · obtain ⟨y', hy', hvy⟩ := h₂
        have := Label.distGE_componentInterior (ℓ := ℓ) X 6 u hu y' (mem_compl.2 hy')
        have := dinf_triangle u v y'
        omega
      · have := Label.distGE_componentInterior (ℓ := ℓ) X 6 u huI w (mem_compl.2 hw)
        have := dinf_triangle u ((C.cells i hi).centre y) w
        omega
    · push Not at hz'
      have h₁ := hfar p h z hz u huI
      have hz₀ : S.toDomSeq.sc z = n := le_antisymm (hsn z) ((S.toDomSeq.mem_iff _ _).1 (S.mem_toDomSeq_Ω.2 (hlast z (fun y hy ↦ by have := hz' y hy; omega) fun u hu ↦ by have := hfar p h z hz u hu; omega)))
      have h₂ : dinf (SmallFieldBlocks.bc S.toDomSeq z) z ≤ C.L ^ n := by
        rw [dinf_comm]
        exact (SmallFieldBlocks.dinf_bc_lt _ _).le.trans (Nat.pow_le_pow_right C.L_pos (hsn z))
      have h₃ := dinf_triangle u ((C.cells i hi).centre y) z
      have h₄ := dinf_triangle ((C.cells i hi).centre y) (SmallFieldBlocks.bc S.toDomSeq z) z
      have h₆ : C.M * C.R n * C.L ^ n ≤ 4 * dinf (SmallFieldBlocks.bc S.toDomSeq z) ((C.cells i hi).centre y) := by
        rw [dinf_comm (SmallFieldBlocks.bc S.toDomSeq z)]
        omega
      rw [hz₀, show n - n - 1 = 0 by omega, Nat.cast_zero, mul_zero, add_zero]
      refine le_trans ?_ (S.dinf_div_pow_le_siteDist minimalSeq_Ω_succ _ _)
      rw [le_div_iff₀ (pow_pos (by exact_mod_cast C.L_pos) _), div_mul_eq_mul_div, div_le_iff₀ (by norm_num), mul_comm _ (4 : ℝ)]
      exact_mod_cast h₆
  -- the plaquettes based in the layer `l`
  have hle (l : ℕ) := H hK hcomp hnum.Cs_le hnum.aStar_nonneg hnum.two_mul_le_a₁v hnum.two_mul_B₃_mul_le hnum.operationClass hb hnum.le_aCirc hnum.le_radius
    R YB Y (fits S) le_rfl le_rfl (fits B) (fits D) hB hD hZB hZ hreg hreg' hU hU' hax hax' (fun i hi c hc hz ↦ ?_) ((filter_subset (fun p ↦ D.toDomSeq.sc p.1 = l) Pl).trans hPl) (w := w) (w₀ := 1)
    (fun p _ ↦ sub_nonneg.2 (Label.boxActionWeight_mem_Icc p).2) (fun p _ ↦ sub_le_self _ (Label.boxActionWeight_mem_Icc p).1) (j := fun x ↦ D.toDomSeq.sc x - 1) (fun p h z hz ↦ ?_)
    (d := (C.M : ℝ) * C.R n / 4 + 27 * (C.L : ℝ) ^ T.eMc / 2 * ((n - l - 2 : ℕ) : ℝ)) (fun p h z hz i hi c hc hZc hne y hy ↦ ?_)
  · have cut (F : GField G C.size) : (plaquetteActionOn W₀ w F.toConfig).re = ∑ l ∈ range (n + 1), (plaquetteAction (fun p ↦ if p ∈ Pl.filter (fun p ↦ D.toDomSeq.sc p.1 = l) then w p else 0) F.toConfig).re := by
      rw [re_plaquetteActionOn_eq_sum, ← sum_filter_of_ne (p := fun p ↦ ℓ.boxActionWeight X p ≠ 1) fun p _ hne h ↦ hne (by rw [show w p = 0 from sub_eq_zero.2 h.symm, zero_mul]),
        ← sum_fiberwise_of_maps_to (g := fun p ↦ D.toDomSeq.sc p.1) (t := range (n + 1)) fun p _ ↦ mem_range.2 (Nat.lt_succ_of_le (hDn p.1))]
      exact sum_congr rfl fun l _ ↦ (re_plaquetteAction_ite_eq_sum _ (fun p h ↦ (mem_plaquettesIn.1 (mem_filter.1 (mem_filter.1 h).1).1).1) F).symm
    -- the count with the decay across the layers
    obtain ⟨e, he⟩ : ∃ e : ℕ → ℝ, e = fun l ↦ Real.exp (-(Q.δ₂ / 4 * (27 * (C.L : ℝ) ^ T.eMc * ((n - l - 2 : ℕ) : ℝ)))) := ⟨_, rfl⟩
    have hcount : ∑ l ∈ range (n + 1), (∑ x ∈ (Pl.filter fun p ↦ D.toDomSeq.sc p.1 = l).image Prod.fst, (C.spacing 0 / C.spacing (D.toDomSeq.sc x - 1)) ^ 4) * e l ≤ (C.L : ℝ) ^ 12 * 100 ^ 4 * (C.L * C.M * C.R n) ^ 4 := by
      calc _ ≤ ∑ l ∈ range (n + 1), (C.L : ℝ) ^ 4 * ∑ x ∈ (Pl.image Prod.fst).filter (fun x ↦ D.toDomSeq.sc x = l), (C.spacing 0 / C.spacing (D.toDomSeq.sc x)) ^ 4 * e (D.toDomSeq.sc x) := sum_le_sum fun l _ ↦ by
            refine (mul_le_mul_of_nonneg_right (Label.sum_spacing_pred_le (C := C) D.toDomSeq.sc (Y' := (Pl.image Prod.fst).filter fun x ↦ D.toDomSeq.sc x = l) fun x hx ↦ ?_) (by rw [he]; positivity)).trans_eq ?_
            · obtain ⟨p, h, rfl⟩ := mem_image.1 hx
              exact mem_filter.2 ⟨mem_image_of_mem _ (mem_filter.1 h).1, (mem_filter.1 h).2⟩
            · rw [mul_assoc, sum_mul]
              exact congrArg _ (sum_congr rfl fun x hx ↦ by rw [(mem_filter.1 hx).2])
        _ = (C.L : ℝ) ^ 4 * ∑ x ∈ Pl.image Prod.fst, (C.spacing 0 / C.spacing (D.toDomSeq.sc x)) ^ 4 * e (D.toDomSeq.sc x) := by
            rw [← mul_sum, sum_fiberwise_of_maps_to fun x _ ↦ mem_range.2 (Nat.lt_succ_of_le (hDn x))]
        _ ≤ (C.L : ℝ) ^ 4 * (C.L ^ 8 * (100 * (C.L * C.M * C.R n)) ^ 4) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [he]
            refine hX.sum_layer_decay_le hδL (fun x hx ↦ ?_) _
            obtain ⟨p, h, rfl⟩ := mem_image.1 hx
            exact (mem_plaquettesIn.1 (mem_filter.1 h).1).2 (mem_plaqCorners_self _ _ _)
        _ = _ := by ring
    have hsum : |(plaquetteActionOn W₀ w U.toConfig).re - (plaquetteActionOn W₀ w U'.toConfig).re| ≤ 6 * (10 * Q.Cc) * (2 * K.B₃ * a + 10 * Q.Cc * (2 * (4 * Q.Cs * K.B₃ * a + b))) *
        (∑ l ∈ range (n + 1), (∑ x ∈ (Pl.filter fun p ↦ D.toDomSeq.sc p.1 = l).image Prod.fst, (C.spacing 0 / C.spacing (D.toDomSeq.sc x - 1)) ^ 4) * e l) * (2 * (4 * Q.Cs * K.B₃ * a + b)) * Real.exp (-(Q.δ₂ / 2 * (C.M * C.R n / 4))) := by
      rw [cut, cut, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun l _ ↦ hle l).trans_eq ?_)
      rw [mul_sum, sum_mul, sum_mul]
      refine sum_congr rfl fun l _ ↦ ?_
      rw [he, show Q.δ₂ / 2 * ((C.M : ℝ) * C.R n / 4 + 27 * (C.L : ℝ) ^ T.eMc / 2 * ((n - l - 2 : ℕ) : ℝ)) = Q.δ₂ / 4 * (27 * (C.L : ℝ) ^ T.eMc * ((n - l - 2 : ℕ) : ℝ)) + Q.δ₂ / 2 * (C.M * C.R n / 4) by ring, neg_add, Real.exp_add]
      ring
    refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ((hbr (m := C.M) (R := C.R n) hnum.aStar_nonneg hb (sum_nonneg fun l _ ↦ mul_nonneg (by positivity) (by rw [he]; positivity)) hcount g).trans_eq ?_)
    ring
  · by_cases hcD : c ∈ D.layerBonds i hi
    · have hb' := hcB hc hcD
      refine ⟨_, _, .datum hb', .datum hcD, ?_⟩
      rw [bondDeviation_congr (heq hb' hz) rfl, bondDeviation_self]
      exact zero_le
    -- a new bond reads both straight continuations on the same top cells
    obtain ⟨hin, ht, -⟩ := hnew hc hcD
    have hct : c ∈ C.bondsWithin i hi (Z₀ ∩ D.Ω n) := by
      rw [show D.Ω n = _ from minimalSeq_Ω_of_le le_rfl]
      obtain ⟨hl, hr⟩ := Scales.mem_bondsWithin.1 ht
      obtain ⟨hz₁, hz₂⟩ := Scales.mem_bondsWithin.1 hz
      exact Scales.mem_bondsWithin.2 ⟨mem_inter.2 ⟨hz₁, hl⟩, mem_inter.2 ⟨hz₂, hr⟩⟩
    have hBt : B.Ω (n + 1) = ∅ := DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self n)
    refine DomainSeq.exists_isLayerReference_of_top 𝔫.cubeTest.hr hBt minimalSeq_Ω_succ (hu.of_dvd (C.cells_side_dvd_pi ℓ.ord_le)).inter_minimalSeq_Ω (hB₀ le_rfl) inter_subset_right (fun c h ↦ ?_) hin.le hct
    exact heq (DomainSeq.mem_layerBonds_of_mem_bondsWithin_Ω hBt (Scales.bondsWithin_mono (hB₀ le_rfl) h)) (Scales.bondsWithin_mono inter_subset_left h)
  · replace h := (mem_filter.1 h).1
    exact (Nat.sub_le_iff_le_add.2 (D.sc_le_plaqMinLayer_add_one (p := p) (mem_plaquettesIn.1 (mem_filter.1 h).1).1.ne)).trans ((D.plaqMinLayer_le_sc hz).trans (hsc p h z hz))
  · by_cases hcD : c ∈ D.layerBonds i hi
    · obtain ⟨hx, hy'⟩ := Scales.mem_bondsWithin.1 (Scales.bondsWithin_mono hZ hZc)
      have hb' := hcB hc hcD
      have bD := Y.containsLayerBlocks (fits D).two_mul_L_le (fits D).two_le_R₂_mul
      have bB := YB.containsLayerBlocks (fits B).two_mul_L_le (fits B).two_le_R₂_mul
      have heD := (bD.averages_eqOnLayers_of_restrict_mem hU'.1.2).layer i hi c hcD hx hy'
      obtain ⟨hxB, hyB⟩ := Scales.mem_bondsWithin.1 (Scales.bondsWithin_mono hZB hZc)
      have heB := (bB.averages_eqOnLayers_of_restrict_mem hU.1.2).layer i hi c hb' hxB hyB
      exact (hne (heD.trans ((heq hb' hZc).trans heB.symm))).elim
    -- a new bond is near the cut
    obtain ⟨u, hu', huy⟩ := (hnew hc hcD).2.2 y hy
    obtain ⟨h, hl⟩ := mem_filter.1 h
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))) (hdist p h z hz hi y u hu' huy)
    have h₁ := hDS z
    have h₂ := D.sc_le_succ_of_mem_plaqCorners (mem_plaquettesIn.1 (mem_filter.1 h).1).1.ne (mem_plaqCorners_self ..) hz
    exact_mod_cast (by omega : n - l - 2 ≤ n - S.toDomSeq.sc z - 1)

end MinimiserConstants

end CoreLean.WilsonLoop

end
