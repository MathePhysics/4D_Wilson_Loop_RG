module

public import CoreLean.WilsonLoop.Core.BackgroundLayers
public import CoreLean.WilsonLoop.Core.CubeTestPlaquettes
public import CoreLean.WilsonLoop.Core.DeviationTest
public import CoreLean.WilsonLoop.Core.OldTests
public import CoreLean.WilsonLoop.Core.TransportedData

@[expose] public section

/-!
# The minimiser of a cube as a field

Core, `def:cube-minimiser`, as the proof of `lem:old-tests` uses it: the minimiser `U_□(V)` of a cube `□` in the axial gauge of the mean transports, continued by its data, with its averages, its
transports, and its plaquettes near the cube.
-/

open scoped Classical Matrix Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Blocks CubeGrid DomainSeq

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace MinimiserConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}

/-- **The conditions under which the numbers `K` serve the cubes of `C` with the block size `L^{eMc}`** (Core, `def:cube-minimiser`(ii), `eq:layer-condition`). -/
structure FitsCubes (K : MinimiserConstants G r L) (C : CubeSystem) (eMc : ℕ) : Prop where
  L_eq : C.L = L
  mul_le : K.R₂ * K.M₁ ≤ C.L ^ eMc
  le_eM₂ : eMc ≤ C.eM₂

/-- **The minimiser of a cube as a field on the torus** (Core, `def:cube-minimiser`): the minimiser for the data of `V` in the axial gauge of the mean transports, continued by the data. -/
def cubeField (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput) (C : CubeSystem) (eMc : ℕ) (heMc : eMc ≤ C.mT) (j : ℕ) (hj : j ≤ C.k)
    (c : (C.s j hj).Idx) (V : GField G (C.cellNum j)) : GField G C.size :=
  (axialMinimiser hr (cubeSeq C eMc K.M₁ heMc j hj c) (cubeSupport C j hj c 4) hG (TransportRule.mean C.toScales hr hG) K.a₀v K.a₁v (cubeData C hr j hj V)).extend
    (cubeData C hr j hj V).background

/-- **The minimiser for regular data as a field**: its plaquettes, its averages on the layers, and its transports. -/
theorem IsMinimalOrbit.field_spec [ConnectedSpace G.carrier] {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} (hK : K.IsMinimalOrbit hr hG)
    {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} (hD : K.Fits D) {h : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ h K.R₂) {V : Data G S}
    {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ K.a₁v) (hV : IsRegularData hr D W.sites V ε) {F : GField G S.size}
    (hF : F = (axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V).extend V.background) :
    IsMinimal hr D W.sites hG K.a₀v V (axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V) ∧
    (∀ i ≤ S.k, ∀ x μ ν, plaqCorners x μ ν ⊆ W.sites ∩ D.Ω i → (plaqDev F (x, μ, ν) : ℝ) ≤ K.B₃ * ε * (S.spacing 0 / S.spacing i) ^ 2) ∧
    (∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, (S.cells i hi).centre b.2 ∈ W.sites → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W.sites →
      fieldAverage S hr i hi F b.1 b.2 = V i b.1 b.2) ∧
    ∀ x, ∀ l < D.toDomSeq.sc x, (TransportRule.mean S hr hG).chainStep hr F l x = 1 := by
  obtain rfl := hD.L_eq
  have h3L := S.three_le_L
  have hKR := K.twentyOne_mul_le_R₂
  have hRM := hD.two_mul_L_le
  have hR2 : 2 ≤ K.R₂ * S.L ^ K.eM₁ := (by omega : 2 ≤ K.R₂).trans (Nat.le_mul_of_pos_right _ (pow_pos S.L_pos _))
  have hO : MinimalOrbit hr D W.sites hG K.a₀v K.a₁v K.B₃ := hK D hD h W
  have hWL := W.containsLayerBlocks hRM hR2
  have hWO := W.containsΩOneBonds (by omega : 0 < K.R₂)
  obtain ⟨hmin, hax⟩ := axialMinimiser_isMinimal_isAxialGaugeOn (𝔱 := TransportRule.mean S hr hG) hRM hWL hWO hO K.a₁v_pos.le (hV.mono hε')
  have hreg := axialMinimiser_mem_regularFields (𝔱 := TransportRule.mean S hr hG) hRM hWL hWO hO hε hε' hV
  subst hF
  exact ⟨hmin, fun i hi x μ ν hx => plaqDev_extend_le_of_mem_regularFields D hG (mul_nonneg K.B₃_pos.le hε) hreg V.background hi hx, hmin.1.2, hax⟩

/-- **`□^{∼2}` lies deep in the last domain of the minimal sequence of `□`** (Core, the proof of `lem:old-tests`): every point off `Ω_j` is at the distance `M₂ R_j a_j` from it. -/
theorem FitsCubes.distGE_cubeSupport_two {K : MinimiserConstants G r L} {C : CubeSystem} {eMc : ℕ} (hF : K.FitsCubes C eMc) {heMc : eMc ≤ C.mT} {j : ℕ} {hj : j ≤ C.k} (hR : 20 ≤ C.R j)
    (c : (C.s j hj).Idx) : DistGE (C.M₂ * C.R j * C.L ^ j) ((cubeSeq C eMc K.M₁ heMc j hj c).Ω j)ᶜ (cubeSupport C j hj c 2) := by
  have h3 := distGE_unionSites_enlargeIter (C.m j hj) (refine (C.m j hj) (C.s j hj) {c}) 2 1
  rw [C.m_side, one_mul] at h3
  refine h3.symm.mono le_rfl (Finset.compl_subset_compl.2 ?_) Finset.Subset.rfl
  rw [cubeSeq, minimalSeq_Ω_of_le le_rfl]
  obtain rfl | hj0 := Nat.eq_zero_or_pos j
  · rw [minimalDomain_zero]
    exact Finset.subset_univ _
  have hfit : eMc + j ≤ C.mT + C.k := by omega
  have hM₁ : K.M₁ ≤ C.L ^ eMc := (Nat.le_mul_of_pos_left _ K.R₂_pos).trans hF.mul_le
  refine subset_minimalDomain_of_distGE_two_mul hM₁ hfit ((distGE_unionSites_enlargeIter (C.m j hj) _ 3 1).symm.mono ?_ Finset.Subset.rfl Finset.Subset.rfl)
  have h1 : C.L ^ eMc ≤ C.M₂ := Nat.pow_le_pow_right C.L_pos hF.le_eM₂
  have h3 := C.three_le_L
  rw [C.m_side, one_mul]
  have h4 : C.L * C.L ^ (j - 1) = C.L ^ j := by rw [← pow_succ', Nat.sub_add_cancel hj0]
  calc 2 * (27 + C.L) * C.L ^ eMc * C.L ^ (j - 1) ≤ 20 * C.L * C.M₂ * C.L ^ (j - 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) h1)
    _ = C.M₂ * 20 * (C.L * C.L ^ (j - 1)) := by ring
    _ ≤ C.M₂ * C.R j * C.L ^ j := by rw [h4]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hR)

/-- **The minimiser of a cube near the cube** (Core, `def:cube-minimiser`, `thm:minimiser`(ii), `cor:axial-straight`), for data which are regular with the constant `ε`. -/
theorem exists_cubeField_spec [ConnectedSpace G.carrier] (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ cs Cs : ℝ, 0 < cs ∧ 0 < Cs ∧ ∀ {K : MinimiserConstants G r L}, K.IsMinimalOrbit hr hG → ∀ {C : CubeSystem} {eMc : ℕ}, K.FitsCubes C eMc → ∀ {heMc : eMc ≤ C.mT} {j : ℕ} {hj : j ≤ C.k},
      20 ≤ C.R j → ∀ (c : (C.s j hj).Idx) {V : GField G (C.cellNum j)} {ε : ℝ}, 0 ≤ ε → ε ≤ K.a₁v →
      IsRegularData hr (cubeSeq C eMc K.M₁ heMc j hj c) (cubeSupport C j hj c 4) (cubeData C hr j hj V) ε →
      (∀ x μ ν, plaqCorners x μ ν ⊆ cubeSupport C j hj c 2 → (plaqDev (K.cubeField hr hG C eMc heMc j hj c V) (x, μ, ν) : ℝ) ≤ K.B₃ * ε * (C.spacing 0 / C.spacing j) ^ 2) ∧
      (∀ b ∈ C.bondsWithin j hj (cubeSupport C j hj c 2), fieldAverage C.toScales hr j hj (K.cubeField hr hG C eMc heMc j hj c V) b.1 b.2 = V b.1 b.2) ∧
      (∀ x ∈ cubeSupport C j hj c 2, ∀ l < j, (TransportRule.mean C.toScales hr hG).chainStep hr (K.cubeField hr hG C eMc heMc j hj c V) l x = 1) ∧
      (K.B₃ * ε ≤ cs → ∀ i (hi : i ≤ j), ∀ b ∈ C.bondsWithin i (hi.trans hj) (cubeSupport C j hj c 2),
        ‖((fieldAverage C.toScales hr i (hi.trans hj) (K.cubeField hr hG C eMc heMc j hj c V) b.1 b.2 : GLN) : Mat) - (cubeData C hr j hj V i b.1 b.2 : GLN)‖ ≤ Cs * (K.B₃ * ε)) := by
  obtain ⟨cs, hcs, H⟩ := DomainSeq.exists_norm_fieldAverage_sub_straightExt_le (N := N) hG hr L
  refine ⟨cs, max 1 (4 * (59 * Real.sqrt N)), hcs, lt_max_of_lt_left one_pos, fun {K} hK {C eMc} hF {heMc j hj} hR c {V ε} hε hε' hV => ?_⟩
  have hD : K.Fits (cubeSeq C eMc K.M₁ heMc j hj c) := fits_cubeSeq hF.L_eq hF.mul_le
  have heM₁ : K.eM₁ ≤ C.mT + C.k := DomainSeq.FitsBlock.eM₁_le_add hD
  obtain rfl := hF.L_eq
  set D := cubeSeq C eMc K.M₁ heMc j hj c with hDdef
  set F := K.cubeField hr hG C eMc heMc j hj c V with hFdef
  obtain ⟨-, hP, hA, hX⟩ := hK.field_spec hD (cubeSeqSupport C (heMc := heMc) (hj := hj) (c := c) (heM₁ := heM₁) K.R₂_pos hF.mul_le hF.le_eM₂) hε hε' hV (F := F) rfl
  have hdist := hF.distGE_cubeSupport_two (heMc := heMc) (hj := hj) hR c
  have hM₂R : C.L ^ j ≤ C.M₂ * C.R j * C.L ^ j := Nat.le_mul_of_pos_left _ (Nat.mul_pos (pow_pos C.L_pos _) (by omega))
  have hΩ : cubeSupport C j hj c 2 ⊆ D.Ω j := fun x hx => hdist.mem_of_dinf_le ((pow_pos C.L_pos _).trans_le hM₂R) hx (by rw [dinf_self]; exact Nat.zero_le _)
  have hΩs : D.Ω (j + 1) = ∅ := cubeSeq_Ω_succ C eMc K.M₁ heMc j hj c
  have h24 : cubeSupport C j hj c 2 ⊆ cubeSupport C j hj c 4 := cubeSupport_mono C j hj c (by norm_num)
  have hsc : ∀ x ∈ D.Ω j, D.toDomSeq.sc x = j := fun x hx => (D.mem_sdiff_iff_eq_sc.1 (Finset.mem_sdiff.2 ⟨hx, by rw [hΩs]; exact Finset.notMem_empty _⟩)).symm
  have hself : cubeData C hr j hj V j = V := (dite_eq_left hj).trans (fieldAverage_straightExt_self C.toScales hr hj V)
  have hbj : ∀ b : Fin 4 × Site (C.cellNum j), (C.cells j hj).centre b.2 ∈ D.Ω j → (C.cells j hj).centre b.2 ∈ cubeSupport C j hj c 4 →
      (C.cells j hj).centre (b.2 + unit _ b.1) ∈ cubeSupport C j hj c 4 → fieldAverage C.toScales hr j hj F b.1 b.2 = V b.1 b.2 := fun b h1 h2 h3 =>
    (hA j hj b (D.mem_layerBonds.2 ⟨Or.inl h1, by rw [hΩs]; exact Finset.notMem_empty _, by rw [hΩs]; exact Finset.notMem_empty _⟩) h2 h3).trans (by rw [hself])
  have hb2 : ∀ b ∈ C.bondsWithin j hj (cubeSupport C j hj c 2), fieldAverage C.toScales hr j hj F b.1 b.2 = V b.1 b.2 := fun b hb =>
    have h1 := Scales.mem_bondsWithin.1 hb
    hbj b (hΩ h1.1) (h24 h1.1) (h24 h1.2)
  refine ⟨fun x μ ν hx => hP j hj x μ ν (Finset.subset_inter (hx.trans h24) (hx.trans hΩ)), hb2, fun x hx l hl => hX x l (by rw [hsc x (hΩ hx)]; exact hl), fun hcsε i hi b hb => ?_⟩
  rcases hi.eq_or_lt with rfl | hij
  · rw [hb2 b hb, hself, sub_self, norm_zero]
    exact mul_nonneg (zero_le_one.trans (le_max_left _ _)) (mul_nonneg K.B₃_pos.le hε)
  have hj1 : 1 ≤ j := by omega
  have hΩW : D.Ω j ⊆ cubeSupport C j hj c 4 := (D.Ω_anti hj1).trans minimalSeq_Ω_one_subset
  have hdvd := C.cells_side_dvd_cells (hi.trans hj) hj hi
  obtain ⟨ν, x⟩ := b
  obtain ⟨h1, h2⟩ := Scales.mem_bondsWithin.1 hb
  set p : Site (C.cellNum j) := CubeGrid.parent (C.cells i (hi.trans hj)) (C.cells j hj) x with hp
  have hcp : (C.cells j hj).cubeOf ((C.cells i (hi.trans hj)).centre x) = p := CubeGrid.cubeOf_centre_eq_parent hdvd x
  have hU2 := isUnion_cubeSupport C j hj c 2
  have hpin : (C.cells j hj).centre p ∈ cubeSupport C j hj c 2 := by rw [← hcp]; exact (hU2.mem_iff_centre _).1 h1
  have hqin : (C.cells j hj).centre (p + unit _ ν) ∈ D.Ω j := by
    refine hdist.mem_of_dinf_le ((pow_pos C.L_pos _).trans_le hM₂R) hpin (le_trans ?_ hM₂R)
    rw [dinf_comm]
    exact (C.cells j hj).dinf_centre_add_unit_le p ν
  have hUΩ := D.isUnion_cells hj
  have hbc : C.bondCells hj (ν, p) ⊆ D.Ω j := fun z hz => by
    rw [hUΩ.mem_iff_centre z]
    rcases Scales.mem_bondCells.1 hz with h | h <;> rw [h]
    · exact hΩ hpin
    · exact hqin
  have hx1 : (C.cells i (hi.trans hj)).centre x ∈ C.bondCells hj (ν, p) := Scales.mem_bondCells.2 (Or.inl hcp)
  have hx2 : (C.cells i (hi.trans hj)).centre (x + unit _ ν) ∈ C.bondCells hj (ν, p) :=
    Scales.mem_bondCells.2 ((CubeGrid.parent_add_unit hdvd x ν).imp (fun h => (CubeGrid.cubeOf_centre_eq_parent hdvd _).trans h) fun h => (CubeGrid.cubeOf_centre_eq_parent hdvd _).trans h)
  refine (H rfl D (mul_nonneg K.B₃_pos.le hε) hcsε hj (ν, p) (fun z hz => hsc z (hbc hz)) (fun z hz l hl => hX z l (by rw [hsc z (hbc hz)]; exact hl))
    (fun y μ' ν' hy => hP j hj y μ' ν' (Finset.subset_inter ((hy.trans hbc).trans hΩW) (hy.trans hbc))) V (hbj (ν, p) (hΩ hpin) (hΩW (hΩ hpin)) (hΩW hqin)).symm hij ν x hx1 hx2).trans' (le_of_eq ?_)
  rw [show cubeData C hr j hj V i = fieldAverage C.toScales hr i (hi.trans hj) (straightExt C.toScales j hj V) from dite_eq_left (hi.trans hj)]

/-- **The value of the plaquette test of a cube** (Core, `eq:plaquette-test`): it is at most `a` iff the data are regular with the constant `a^v_1` and the plaquettes of the minimiser in `□^∼` are at
most `a (a₀/a_j)²`. -/
theorem IsMinimalOrbit.cubeTest_le_iff [ConnectedSpace G.carrier] {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} (hK : K.IsMinimalOrbit hr hG) {C : CubeSystem}
    {eMc : ℕ} (hF : K.FitsCubes C eMc) {heMc : eMc ≤ C.mT} {j : ℕ} {hj : j ≤ C.k} (c : (C.s j hj).Idx) {V : GField G (C.cellNum j)} {a : ℝ} (ha : 0 ≤ a) :
    cubeTest C hr eMc K.M₁ heMc j hj c hG K.a₀v K.a₁v V ≤ ENNReal.ofReal a ↔
      IsRegularData hr (cubeSeq C eMc K.M₁ heMc j hj c) (cubeSupport C j hj c 4) (cubeData C hr j hj V) K.a₁v ∧
      ∀ x μ ν, plaqCorners x μ ν ⊆ cubeSupport C j hj c 1 → (plaqDev (K.cubeField hr hG C eMc heMc j hj c V) (x, μ, ν) : ℝ) ≤ a * (C.spacing 0 / C.spacing j) ^ 2 := by
  have hD : K.Fits (cubeSeq C eMc K.M₁ heMc j hj c) := fits_cubeSeq hF.L_eq hF.mul_le
  have heM₁ : K.eM₁ ≤ C.mT + C.k := DomainSeq.FitsBlock.eM₁_le_add hD
  obtain rfl := hF.L_eq
  have key : IsRegularData hr (cubeSeq C eMc K.M₁ heMc j hj c) (cubeSupport C j hj c 4) (cubeData C hr j hj V) K.a₁v →
      (cubeTest C hr eMc K.M₁ heMc j hj c hG K.a₀v K.a₁v V ≤ ENNReal.ofReal a ↔
        ∀ x μ ν, plaqCorners x μ ν ⊆ cubeSupport C j hj c 1 → (plaqDev (K.cubeField hr hG C eMc heMc j hj c V) (x, μ, ν) : ℝ) ≤ a * (C.spacing 0 / C.spacing j) ^ 2) := fun hreg => by
    have hmin : IsMinimal hr (cubeSeq C eMc K.M₁ heMc j hj c) (cubeSupport C j hj c 4) hG K.a₀v (cubeData C hr j hj V)
        (axialMinimiser hr (cubeSeq C eMc K.M₁ heMc j hj c) (cubeSupport C j hj c 4) hG (TransportRule.mean C.toScales hr hG) K.a₀v K.a₁v (cubeData C hr j hj V)) :=
      (hK.field_spec hD (cubeSeqSupport C (heMc := heMc) (hj := hj) (c := c) (heM₁ := heM₁) K.R₂_pos hF.mul_le hF.le_eM₂) K.a₁v_pos.le le_rfl hreg rfl).1
    have h0 : (0 : ℝ) < (C.spacing j / C.spacing 0) ^ 2 := pow_pos (div_pos (C.spacing_pos j) (C.spacing_pos 0)) 2
    have h1 : (C.spacing 0 / C.spacing j) ^ 2 = ((C.spacing j / C.spacing 0) ^ 2)⁻¹ := by rw [← inv_pow, inv_div]
    rw [hK.cubeTest_eq_of_isMinimal rfl hF.mul_le hF.le_eM₂ hreg hmin]
    refine (ENNReal.ofReal_le_ofReal_iff ha).trans ?_
    change (C.spacing j / C.spacing 0) ^ 2 * ((SupportField.plaqSup (cubeSupport C j hj c 1) _ : NNReal) : ℝ) ≤ a ↔ _
    rw [SupportField.plaqSup_congr (cubeSupport_one_subset_four C j hj c) (cubeData C hr j hj V).background, h1, ← div_eq_mul_inv]
    have ha' : 0 ≤ a / (C.spacing j / C.spacing 0) ^ 2 := div_nonneg ha h0.le
    rw [mul_comm, ← le_div_iff₀ h0, ← Real.coe_toNNReal _ ha', NNReal.coe_le_coe, Finset.sup_le_iff]
    exact ⟨fun h x μ ν hx => plaqDev_le_of_forall_mem_plaquettesIn ha' (fun p hp => (NNReal.coe_le_coe.2 (h p hp)).trans_eq (Real.coe_toNNReal _ ha')) hx |>.trans_eq (Real.coe_toNNReal _ ha').symm,
      fun h p hp => NNReal.coe_le_coe.1 (h p.1 p.2.1 p.2.2 (mem_plaquettesIn.1 hp).2)⟩
  refine ⟨fun h => ?_, fun h => (key h.1).2 h.2⟩
  have hreg := (isRegularCubeData_of_cubeTest_ne_top (h.trans_lt ENNReal.ofReal_lt_top).ne).1
  exact ⟨hreg, (key hreg).1 h⟩

end MinimiserConstants

end WilsonLoop

end CoreLean

end
