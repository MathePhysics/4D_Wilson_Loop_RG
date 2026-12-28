module

public import CoreLean.WilsonLoop.Core.CentralBondClose
public import CoreLean.WilsonLoop.Core.CentralBondLatticeSymm
public import CoreLean.WilsonLoop.Core.CubeField
public import CoreLean.WilsonLoop.Core.CubeProblemSymm
public import CoreLean.WilsonLoop.Core.GridIsometries
public import CoreLean.WilsonLoop.Core.History

@[expose] public section

/-!
# The tests of the cubes under the symmetries of their grid

Core (`BALABAN_CORE.tex`), `def:cube-minimiser`, `eq:plaquette-test`, `def:box-background`(i): a symmetry `h` of `T^{(n+1)}` which maps the grid `𝗌_{n+1}` to itself
permutes the tests of the cubes: `f_□(hV) = f_{h□}(V)` for the plaquette tests (`MinimiserConstants.IsMinimalOrbit.cubeTest_pullback`) and
`f'_□(gV_n) = f'_{h□}(V_n)` for the deviation tests, `g` the symmetry of `T^{(n)}` induced by `h` (`deviationTest_pullback`). The products of the tests over the
torus are therefore invariant (`HistoryTests.regionTest_pullback`, `deviationTestProduct_pullback`).
-/

open Finset Matrix
open scoped Matrix.Norms.L2Operator NNReal ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open CubeGrid Cubes SupportField

variable {N : ℕ} {G : GaugeGroup N}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Distances of the values at a bond -/

/-- `‖U⁻¹ V - 1‖ = ‖U V⁻¹ - 1‖`. -/
theorem norm_inv_mul_inv_inv_sub_one [NeZero N] (U V : G.carrier) :
    ‖((U⁻¹ * V⁻¹⁻¹ : G.carrier) : GLN).val - 1‖ = ‖((U * V⁻¹ : G.carrier) : GLN).val - 1‖ := by
  rw [norm_coe_mul_inv_sub_one, norm_coe_mul_inv_sub_one, InvMemClass.coe_inv, InvMemClass.coe_inv, RelativeAverage.coe_inv_eq_star_of_mem_unitaryGroup (G.unitary _ U.2),
    RelativeAverage.coe_inv_eq_star_of_mem_unitaryGroup (G.unitary _ V.2), ← star_sub, norm_star]

/-- A function of the values of two fields at a bond which does not change when both are inverted reads the images of the fields at the image of the bond. -/
theorem LatticeSymm.pullback_apply₂ {n : ℕ} [NeZero n] (k : LatticeSymm n) {α : Type*} (f : G.carrier → G.carrier → α) (hf : ∀ U V, f U⁻¹ V⁻¹ = f U V) (V W : GField G n)
    (b : Fin 4 × Site n) : f (k.pullback V b.1 b.2) (k.pullback W b.1 b.2) = f (V (k.imageBond b).1 (k.imageBond b).2) (W (k.imageBond b).1 (k.imageBond b).2) := by
  rw [LatticeSymm.pullback_apply_eq, LatticeSymm.pullback_apply_eq]
  split_ifs
  · rfl
  · exact hf _ _

theorem bondsDeviation_pullback [NeZero N] {n : ℕ} [NeZero n] (k : LatticeSymm n) {B B' : Finset (Fin 4 × Site n)} (hB : ∀ b, b ∈ B' ↔ k.imageBond b ∈ B) (V W : GField G n) :
    bondsDeviation B' (k.pullback V) (k.pullback W) = bondsDeviation B V W := by
  have h1 : ∀ b, bondDeviation (k.pullback V) (k.pullback W) b = bondDeviation V W (k.imageBond b) := fun b =>
    k.pullback_apply₂ (fun U V : G.carrier => ((‖((U * V⁻¹ : G.carrier) : GLN).val - 1‖₊ : ℝ≥0) : ℝ≥0∞))
      (fun U V => congrArg _ (NNReal.eq (norm_inv_mul_inv_inv_sub_one U V))) V W b
  refine le_antisymm (Finset.sup_le fun b hb => (h1 b).le.trans (le_sup (f := bondDeviation V W) ((hB b).1 hb))) (Finset.sup_le fun b hb => ?_)
  have h2 := h1 (k.preBond b)
  rw [k.imageBond_preBond] at h2
  exact h2.ge.trans (le_sup (f := bondDeviation (k.pullback V) (k.pullback W)) ((hB _).2 (by rwa [k.imageBond_preBond])))

/-- The largest plaquette on a set is transported. -/
theorem SupportField.plaqSup_pull {n : ℕ} [NeZero n] (k : LatticeSymm n) {W W' T T' : Finset (Site n)} (hW : ∀ x, x ∈ W' ↔ k.site x ∈ W)
    (hT : ∀ x, x ∈ T' ↔ k.site x ∈ T) (U : SupportField G W) : (U.pull k W').plaqSup T' = U.plaqSup T := by
  unfold plaqSup
  rw [pull_extend_one k hW]
  refine le_antisymm (Finset.sup_le fun p hp => (k.plaqDev_pullback_eq _ p).le.trans
    (le_sup (f := plaqDev (U.extend 1)) ((k.imagePlaq_mem_plaquettesIn_iff hT (mem_plaquettesIn.1 hp).1).2 hp))) (Finset.sup_le fun q hq => ?_)
  have h1 : q ∈ (univ.filter fun p : Site n × Fin 4 × Fin 4 => p.2.1 < p.2.2 ∧ k.imagePlaq p ∈ plaquettesIn T).image k.imagePlaq := by
    rw [k.image_imagePlaq (fun p => p ∈ plaquettesIn T)]
    exact mem_filter.2 ⟨mem_univ _, (mem_plaquettesIn.1 hq).1, hq⟩
  obtain ⟨p, hp, rfl⟩ := mem_image.1 h1
  exact (k.plaqDev_pullback_eq _ p).ge.trans
    (le_sup (f := plaqDev (k.pullback (U.extend 1))) ((k.imagePlaq_mem_plaquettesIn_iff hT (mem_filter.1 hp).2.1).1 (mem_filter.1 hp).2.2))

/-! ### The bonds of the deviation tests -/

section Bonds

theorem LatticeSymm.imageBond_cast {n m : ℕ} (e : n = m) (k : LatticeSymm n) (b : Fin 4 × Site n) :
    (k.cast e).imageBond (b.1, b.2.cast e) = ((k.imageBond b).1, (k.imageBond b).2.cast e) := by
  subst e
  rfl

variable {S : Scales} {n : ℕ} (hk : n + 1 ≤ S.k) (h : LatticeSymm (S.cellNum (n + 1)))

/-- The central bonds are transported. -/
theorem Scales.imageBond_centralBondAt (c : Fin 4 × Site (S.cellNum (n + 1))) :
    (S.symmAt n.le_succ hk h).imageBond (S.centralBondAt n hk c) = S.centralBondAt n hk (h.imageBond c) := by
  have h1 : (S.symmAt n.le_succ hk h).cast (S.L_mul_cellNum_succ (by omega)).symm = h.scale S.L := Scales.cast_refineSymm_cells (S := S) hk h
  have h2 : S.symmAt n.le_succ hk h = (h.scale S.L).cast (S.L_mul_cellNum_succ (by omega)) := by
    rw [← h1]
    unfold LatticeSymm.cast
    simp only [Site.cast_cast, Site.cast_rfl]
  rw [h2]
  refine (LatticeSymm.imageBond_cast _ (h.scale S.L) (unitCentralBond S.L c)).trans ?_
  rw [LatticeSymm.scale_imageBond_unitCentralBond h S.odd_L c]
  rfl

theorem Scales.mem_bondsMeeting_iff_imageBond {j : ℕ} (hj : j ≤ S.k) (g : LatticeSymm (S.cellNum j)) {k : LatticeSymm S.size} (hg : (S.cells j hj).liftSymm g = k)
    {Y Y' : Finset (Site S.size)} (hY : k.IsPreimage Y' Y) (b : Fin 4 × Site (S.cellNum j)) : b ∈ S.bondsMeeting j hj Y' ↔ g.imageBond b ∈ S.bondsMeeting j hj Y := by
  have h1 : ∀ y : Site (S.cellNum j), (S.cells j hj).centre y ∈ Y' ↔ (S.cells j hj).centre (g.site y) ∈ Y := fun y => by
    rw [hY]
    exact iff_of_eq (congrArg (· ∈ Y) (centre_site_of_lift hg y).symm)
  have h2 := h1 b.2
  have h3 := h1 (b.2 + unit _ b.1)
  refine mem_bondsMeeting.trans (Iff.trans ?_ mem_bondsMeeting.symm)
  rcases Scales.centre_imageBond_ends hj g b with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e2, e1]
  · exact or_congr h2 h3
  · exact (or_congr h2 h3).trans or_comm

/-- The bonds of the star of a step are transported. -/
theorem Scales.mem_stepStarBonds_iff_imageBond {Y Y' : Finset (Site S.size)} (hY : (S.fineSymm hk h).IsPreimage Y' Y) (b : Fin 4 × Site (S.cellNum n)) :
    b ∈ S.stepStarBonds n hk Y' ↔ (S.symmAt n.le_succ hk h).imageBond b ∈ S.stepStarBonds n hk Y := by
  rw [mem_stepStarBonds, mem_stepStarBonds, Scales.mem_bondsMeeting_iff_imageBond (by omega) (S.symmAt n.le_succ hk h) (liftSymm_symmAt n.le_succ hk h) hY]
  refine and_congr Iff.rfl ⟨fun H c hc he => ?_, fun H c hc he => H (h.imageBond c) ((Scales.mem_bondsMeeting_iff_imageBond hk h rfl hY c).1 hc) ?_⟩
  · have h1 : h.preBond c ∈ S.bondsMeeting (n + 1) hk Y' := by
      rw [Scales.mem_bondsMeeting_iff_imageBond hk h rfl hY, h.imageBond_preBond]
      exact hc
    refine H _ h1 ?_
    have h2 := congrArg (S.symmAt n.le_succ hk h).preBond ((Scales.imageBond_centralBondAt hk h (h.preBond c)).trans ((congrArg _ (h.imageBond_preBond c)).trans he))
    rwa [LatticeSymm.preBond_imageBond, LatticeSymm.preBond_imageBond] at h2
  · rw [← Scales.imageBond_centralBondAt, he]

end Bonds

/-! ### The tests -/

namespace MinimiserConstants

variable [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {C : CubeSystem} {eMc : ℕ}
  {heMc : eMc ≤ C.mT} {j : ℕ} {hj : j ≤ C.k} {h : LatticeSymm (C.cellNum j)} {σ : LatticeSymm (C.s j hj).num}

/-- **The plaquette tests are permuted**: `f_□(hV) = f_{h□}(V)`. -/
theorem IsMinimalOrbit.cubeTest_pullback (hK : K.IsMinimalOrbit hr hG) (hL : C.L = L) (hMc : K.R₂ * K.M₁ ≤ C.L ^ eMc) (hM₂ : eMc ≤ C.eM₂)
    (hσ : (C.s j hj).liftSymm σ = C.toScales.fineSymm hj h) (c : (C.s j hj).Idx) (V : GField G (C.cellNum j)) :
    cubeTest C hr eMc K.M₁ heMc j hj c hG K.a₀v K.a₁v (h.pullback V) = cubeTest C hr eMc K.M₁ heMc j hj (σ.site c) hG K.a₀v K.a₁v V := by
  have H := C.isImageProblem_cube hr hσ (M₁ := K.M₁) (heMc := heMc) hM₂ c V
  by_cases hreg : IsRegularCubeData C hr eMc K.M₁ heMc j hj (σ.site c) K.a₁v V
  · obtain ⟨U, -, hU, h1, -⟩ := hK.exists_cubeTest_eq hL hMc hM₂ hreg
    rw [h1, hK.cubeTest_eq_of_isMinimal hL hMc hM₂ ((H.isRegularData_iff hr).2 hreg) (H.isMinimal_pull hr hU)]
    unfold cubeTestValue CubeSystem.plaqTestValue CubeSystem.plaqValue
    rw [plaqSup_pull _ H.sites (isPreimage_cubeSupport hσ c 1)]
  · unfold cubeTest
    exact (ite_eq_right (mt (H.isRegularData_iff hr).1 hreg)).trans (ite_eq_right hreg).symm

/-- The hypotheses of the minimiser at the problem of a cube. -/
theorem IsMinimalOrbit.minimiserHyp_cubeSeq (hK : K.IsMinimalOrbit hr hG) (hL : C.L = L) (hMc : K.R₂ * K.M₁ ≤ C.L ^ eMc) (hM₂ : eMc ≤ C.eM₂) (c : (C.s j hj).Idx) :
    (cubeSeq C eMc K.M₁ heMc j hj c).MinimiserHyp hr (cubeSupport C j hj c 4) hG K.a₀v K.a₁v K.B₃ := by
  have h1 := fits_cubeSeq (heMc := heMc) (hj := hj) (c := c) hL hMc
  subst hL
  exact hK.minimiserHyp h1 (heM₁ := DomainSeq.FitsBlock.eM₁_le_add h1) (cubeSeqSupport C K.R₂_pos hMc hM₂)

variable {n : ℕ} {hk : n < C.k} {h' : LatticeSymm (C.cellNum (n + 1))} {σ' : LatticeSymm (C.s (n + 1) hk).num}

/-- **The deviation tests are permuted.** -/
theorem IsMinimalOrbit.deviationTest_pullback (hK : K.IsMinimalOrbit hr hG) (hL : C.L = L) (hMc : K.R₂ * K.M₁ ≤ C.L ^ eMc) (hM₂ : eMc ≤ C.eM₂)
    (hσ : (C.s (n + 1) hk).liftSymm σ' = C.toScales.fineSymm hk h') (c : (C.s (n + 1) hk).Idx) (V : GField G (C.cellNum n)) :
    (K.cubeTestParams hr hG C eMc heMc).deviationTest (TransportRule.mean C.toScales hr hG) n hk c ((C.symmAt n.le_succ hk h').pullback V) =
      (K.cubeTestParams hr hG C eMc heMc).deviationTest (TransportRule.mean C.toScales hr hG) n hk (σ'.site c) V := by
  have H := C.isImageProblem_cube hr hσ (M₁ := K.M₁) (heMc := heMc) hM₂ c (stepAverage C.toScales hr n hk V)
  have h1 : stepAverage C.toScales hr n hk ((C.symmAt n.le_succ hk h').pullback V) = h'.pullback (stepAverage C.toScales hr n hk V) := stepAverage_pullback hr hk h' V
  have h2 : (K.cubeTestParams hr hG C eMc heMc).test (n + 1) hk c (h'.pullback (stepAverage C.toScales hr n hk V)) =
      (K.cubeTestParams hr hG C eMc heMc).test (n + 1) hk (σ'.site c) (stepAverage C.toScales hr n hk V) := hK.cubeTest_pullback hL hMc hM₂ hσ c _
  have h3 : (K.cubeTestParams hr hG C eMc heMc).cubeReferenceField (TransportRule.mean C.toScales hr hG) n hk c (h'.pullback (stepAverage C.toScales hr n hk V)) =
      (C.symmAt n.le_succ hk h').pullback
        ((K.cubeTestParams hr hG C eMc heMc).cubeReferenceField (TransportRule.mean C.toScales hr hG) n hk (σ'.site c) (stepAverage C.toScales hr n hk V)) :=
    (congrArg (fieldAverage C.toScales hr n hk.le) (H.axialMinimiser_extend (hK.minimiserHyp_cubeSeq hL hMc hM₂ _) (hK.minimiserHyp_cubeSeq hL hMc hM₂ _))).trans
      (fieldAverage_pullback_refineSymm C.toScales hr n.le_succ hk h' _)
  unfold CubeTestParams.deviationTest
  rw [show stepAverage C.toScales (K.cubeTestParams hr hG C eMc heMc).hr n hk ((C.symmAt n.le_succ hk h').pullback V) =
    h'.pullback (stepAverage C.toScales (K.cubeTestParams hr hG C eMc heMc).hr n hk V) from h1]
  rw [show (K.cubeTestParams hr hG C eMc heMc).test (n + 1) hk c (h'.pullback (stepAverage C.toScales (K.cubeTestParams hr hG C eMc heMc).hr n hk V)) = _ from h2,
    show (K.cubeTestParams hr hG C eMc heMc).cubeReferenceField (TransportRule.mean C.toScales hr hG) n hk c
      (h'.pullback (stepAverage C.toScales (K.cubeTestParams hr hG C eMc heMc).hr n hk V)) = _ from h3]
  refine congrArg _ ?_
  exact bondsDeviation_pullback _ (Scales.mem_stepStarBonds_iff_imageBond hk h' (isPreimage_cubeSupport hσ c 2)) V _

end MinimiserConstants

/-! ### The products over the torus -/

theorem inner_univ {n : ℕ} [NeZero n] (g : CubeGrid n) : g.inner univ = univ := eq_univ_of_forall fun _ => mem_inner.2 (subset_univ _)

theorem softProduct_univ_comp {n : ℕ} [NeZero n] (σ : LatticeSymm n) (κ : ℝ) (t : ℝ≥0∞) {f f' : Site n → ℝ≥0∞} (hf : ∀ c, f' c = f (σ.site c)) :
    softProduct κ t f' univ = softProduct κ t f univ :=
  Fintype.prod_equiv σ.siteEquiv _ _ fun c => by rw [hf]; rfl

namespace HistoryTests

variable [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {C : CubeSystem} {eMc : ℕ}
  {heMc : eMc ≤ C.mT} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {h : LatticeSymm (C.cellNum (n + 1))}

theorem regionTest_pullback (hP : H.cubeTest = K.cubeTestParams hr hG C eMc heMc) (hK : K.IsMinimalOrbit hr hG) (hF : K.FitsCubes C eMc)
    (hh : h ∈ C.gridIsometries hk) (V : GField G (C.cellNum (n + 1))) : H.regionTest (n + 1) hk univ (h.pullback V) = H.regionTest (n + 1) hk univ V := by
  obtain ⟨σ, hσ⟩ := C.exists_symm_s hh
  obtain ⟨P, κs, ε, ϑ, 𝔱⟩ := H
  obtain rfl : P = _ := hP
  unfold regionTest
  rw [ite_eq_right n.succ_ne_zero, ite_eq_right n.succ_ne_zero]
  unfold CubeTestParams.testProduct cubeTestProduct
  rw [inner_univ]
  exact softProduct_univ_comp σ _ _ fun c => hK.cubeTest_pullback hF.L_eq hF.mul_le hF.le_eM₂ hσ c V

theorem deviationTestProduct_pullback (hP : H.cubeTest = K.cubeTestParams hr hG C eMc heMc) (hm : H.𝔱 = TransportRule.mean C.toScales hr hG)
    (hK : K.IsMinimalOrbit hr hG) (hF : K.FitsCubes C eMc) (hh : h ∈ C.gridIsometries hk) (V : GField G (C.cellNum n)) :
    H.deviationTestProduct n hk univ ((C.symmAt n.le_succ hk h).pullback V) = H.deviationTestProduct n hk univ V := by
  obtain ⟨σ, hσ⟩ := C.exists_symm_s hh
  obtain ⟨P, κs, ε, ϑ, 𝔱⟩ := H
  obtain rfl : P = _ := hP
  obtain rfl : 𝔱 = _ := hm
  unfold deviationTestProduct
  rw [inner_univ]
  exact softProduct_univ_comp σ _ _ fun c => hK.deviationTest_pullback hF.L_eq hF.mul_le hF.le_eM₂ hσ c V

end HistoryTests

end CoreLean.WilsonLoop
