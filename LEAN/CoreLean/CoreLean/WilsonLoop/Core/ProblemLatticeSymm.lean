module

public import CoreLean.WilsonLoop.Core.FieldAverageLinear
public import CoreLean.WilsonLoop.Core.GridIsometries
public import CoreLean.WilsonLoop.Core.MinimiserLatticeSymm
public import CoreLean.WilsonLoop.Core.SupportFieldSymm

@[expose] public section

/-!
# The variational problem of a sequence of domains and its image under a symmetry

Core (`BALABAN_CORE.tex`), `lem:problem-covariance`, for the symmetries of a lattice `T^{(p)}` and a sequence of domains `Ω_1 ⊃ ⋯ ⊃ Ω_p` on a support `W`: let
`ĥ` be the symmetry of the fine lattice given by a symmetry `h` of `T^{(p)}`, and let the domains, the support, and the data of a second problem be the images
under `ĥ` of those of the first (`DomainSeq.IsImageProblem`). Then the data are regular together (`IsImageProblem.isRegularData_iff`), and `U ↦ ĥU` maps the
minimal fields of the first problem to those of the second (`IsImageProblem.isMinimal_pull`).
-/

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open CubeGrid SupportField

variable {N : ℕ} {G : GaugeGroup N} {S : Scales}

/-- **The symmetry of `T^{(j)}` induced by a symmetry of `T^{(p)}`**, `j ≤ p` (`CubeSystem.symmAt`). -/
def Scales.symmAt (S : Scales) {j p : ℕ} (hjp : j ≤ p) (hp : p ≤ S.k) (h : LatticeSymm (S.cellNum p)) : LatticeSymm (S.cellNum j) :=
  refineSymm (S.cells j (hjp.trans hp)) (S.cells p hp) h

/-- The symmetry of the fine lattice given by a symmetry of `T^{(p)}`. -/
def Scales.fineSymm (S : Scales) {p : ℕ} (hp : p ≤ S.k) (h : LatticeSymm (S.cellNum p)) : LatticeSymm S.size := (S.cells p hp).liftSymm h

namespace Scales

theorem liftSymm_symmAt {j p : ℕ} (hjp : j ≤ p) (hp : p ≤ S.k) (h : LatticeSymm (S.cellNum p)) : (S.cells j (hjp.trans hp)).liftSymm (S.symmAt hjp hp h) = S.fineSymm hp h :=
  liftSymm_refineSymm _ (S.cells_side_dvd_cells _ _ hjp)

theorem centre_symmAt_site {j p : ℕ} (hjp : j ≤ p) (hp : p ≤ S.k) (h : LatticeSymm (S.cellNum p)) (y : Site (S.cellNum j)) :
    (S.cells j (hjp.trans hp)).centre ((S.symmAt hjp hp h).site y) = (S.fineSymm hp h).site ((S.cells j (hjp.trans hp)).centre y) := by
  rw [← liftSymm_symmAt hjp hp h]
  exact centre_site _ _

/-- The centres of the ends of the image of a bond. -/
theorem centre_imageBond_ends {j : ℕ} (hj : j ≤ S.k) (g : LatticeSymm (S.cellNum j)) (b : Fin 4 × Site (S.cellNum j)) :
    ((S.cells j hj).centre (g.imageBond b).2 = (S.cells j hj).centre (g.site b.2) ∧
        (S.cells j hj).centre ((g.imageBond b).2 + unit _ (g.imageBond b).1) = (S.cells j hj).centre (g.site (b.2 + unit _ b.1))) ∨
      ((S.cells j hj).centre (g.imageBond b).2 = (S.cells j hj).centre (g.site (b.2 + unit _ b.1)) ∧
        (S.cells j hj).centre ((g.imageBond b).2 + unit _ (g.imageBond b).1) = (S.cells j hj).centre (g.site b.2)) :=
  (g.imageBond_ends b).imp (fun h => ⟨congrArg _ h.1, congrArg _ h.2⟩) fun h => ⟨congrArg _ h.1, congrArg _ h.2⟩

theorem symmAt_inv {j p : ℕ} (hjp : j ≤ p) (hp : p ≤ S.k) (h : LatticeSymm (S.cellNum p)) : S.symmAt hjp hp h⁻¹ = (S.symmAt hjp hp h)⁻¹ :=
  refineSymm_inv _ (S.cells_side_dvd_cells _ _ hjp)

theorem fineSymm_inv {p : ℕ} (hp : p ≤ S.k) (h : LatticeSymm (S.cellNum p)) : S.fineSymm hp h⁻¹ = (S.fineSymm hp h)⁻¹ := liftSymm_inv _ _

/-- Refining a symmetry in two steps. -/
theorem symmAt_symmAt {i j p : ℕ} (hij : i ≤ j) (hjp : j ≤ p) (hp : p ≤ S.k) (h : LatticeSymm (S.cellNum p)) :
    S.symmAt hij (hjp.trans hp) (S.symmAt hjp hp h) = S.symmAt (hij.trans hjp) hp h :=
  refineSymm_refineSymm (g := S.cells i ((hij.trans hjp).trans hp)) (g' := S.cells j (hjp.trans hp)) (G := S.cells p hp) h
    (S.cells_side_dvd_cells _ _ hij) (S.cells_side_dvd_cells _ _ hjp)

theorem symmAt_succ_cast {j p : ℕ} (hjp : j + 1 ≤ p) (hp : p ≤ S.k) (h : LatticeSymm (S.cellNum p)) :
    (S.symmAt ((Nat.le_succ j).trans hjp) hp h).cast (S.L_mul_cellNum_succ (by omega)).symm = (S.symmAt hjp hp h).scale S.L := by
  rw [← cast_refineSymm_cells (hjp.trans hp) (S.symmAt hjp hp h)]
  have e : S.symmAt ((Nat.le_succ j).trans hjp) hp h =
      refineSymm (S.cells j (((Nat.le_succ j).trans hjp).trans hp)) (S.cells (j + 1) (hjp.trans hp)) (S.symmAt hjp hp h) :=
    (refineSymm_refineSymm (g := S.cells j (((Nat.le_succ j).trans hjp).trans hp)) (g' := S.cells (j + 1) (hjp.trans hp)) (G := S.cells p hp) h
      (S.cells_side_dvd_cells _ _ (Nat.le_succ j)) (S.cells_side_dvd_cells _ _ hjp)).symm
  rw [e]

end Scales

variable {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {p : ℕ}

namespace DomainSeq

/-- **The image of a problem**: the domains, the support, and the data up to the order `p` are the images under the symmetry `h` of `T^{(p)}`. -/
structure IsImageProblem (hp : p ≤ S.k) (h : LatticeSymm (S.cellNum p)) (D : DomainSeq S e he R) (W : Finset (Site S.size)) (V : Data G S)
    (D' : DomainSeq S e he R) (W' : Finset (Site S.size)) (V' : Data G S) : Prop where
  Ω : ∀ j x, x ∈ D'.Ω j ↔ (S.fineSymm hp h).site x ∈ D.Ω j
  sites : ∀ x, x ∈ W' ↔ (S.fineSymm hp h).site x ∈ W
  /-- There is no domain above the order `p`. -/
  empty : D.Ω (p + 1) = ∅
  data : ∀ j (hj : j ≤ p), V' j = (S.symmAt hj hp h).pullback (V j)

namespace IsImageProblem

variable {hp : p ≤ S.k} {h : LatticeSymm (S.cellNum p)} {D D' : DomainSeq S e he R} {W W' : Finset (Site S.size)} {V V' : Data G S}
  (H : IsImageProblem hp h D W V D' W' V')
include H

theorem empty' : D'.Ω (p + 1) = ∅ := eq_empty_of_forall_notMem fun x hx => by
  have h1 := (H.Ω _ x).1 hx
  rw [H.empty] at h1
  exact notMem_empty _ h1

/-- The inverse symmetry maps the second problem to the first. -/
theorem symm : IsImageProblem hp h⁻¹ D' W' V' D W V where
  Ω j x := by rw [H.Ω, Scales.fineSymm_inv, LatticeSymm.site_inv, LatticeSymm.site_invSite]
  sites x := by rw [H.sites, Scales.fineSymm_inv, LatticeSymm.site_inv, LatticeSymm.site_invSite]
  empty := H.empty'
  data j hj := by rw [H.data j hj, ← LatticeSymm.pullback_mul, Scales.symmAt_inv, mul_inv_cancel, LatticeSymm.pullback_one]

omit H in
theorem Ω_eq_empty_of_lt (h0 : D.Ω (p + 1) = ∅) {j : ℕ} (hj : p < j) : D.Ω j = ∅ := subset_empty.1 (h0 ▸ D.Ω_anti hj)

theorem centre_mem_Ω {j : ℕ} (hj : j ≤ p) (i : ℕ) (y : Site (S.cellNum j)) :
    (S.cells j (hj.trans hp)).centre y ∈ D'.Ω i ↔ (S.cells j (hj.trans hp)).centre ((S.symmAt hj hp h).site y) ∈ D.Ω i := by
  rw [H.Ω, Scales.centre_symmAt_site hj hp h y]

theorem centre_mem_sites {j : ℕ} (hj : j ≤ p) (y : Site (S.cellNum j)) :
    (S.cells j (hj.trans hp)).centre y ∈ W' ↔ (S.cells j (hj.trans hp)).centre ((S.symmAt hj hp h).site y) ∈ W := by
  rw [H.sites, Scales.centre_symmAt_site hj hp h y]

/-- The image of a bond of a layer is a bond of the layer. -/
theorem imageBond_mem_layerBonds {j : ℕ} (hj : j ≤ p) {b : Fin 4 × Site (S.cellNum j)} (hb : b ∈ D'.layerBonds j (hj.trans hp)) :
    (S.symmAt hj hp h).imageBond b ∈ D.layerBonds j (hj.trans hp) := by
  obtain ⟨h1, h2, h3⟩ := (mem_layerBonds _).1 hb
  have a1 := fun i => H.centre_mem_Ω hj i b.2
  have a2 := fun i => H.centre_mem_Ω hj i (b.2 + unit _ b.1)
  refine (mem_layerBonds _).2 ?_
  rcases Scales.centre_imageBond_ends (hj.trans hp) (S.symmAt hj hp h) b with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e2, e1]
  · exact ⟨h1.imp (a1 _).1 (a2 _).1, mt (a1 _).2 h2, mt (a2 _).2 h3⟩
  · exact ⟨h1.symm.imp (a2 _).1 (a1 _).1, mt (a2 _).2 h3, mt (a1 _).2 h2⟩

theorem centre_imageBond_mem {j : ℕ} (hj : j ≤ p) {b : Fin 4 × Site (S.cellNum j)} (h1 : (S.cells j (hj.trans hp)).centre b.2 ∈ W')
    (h2 : (S.cells j (hj.trans hp)).centre (b.2 + unit _ b.1) ∈ W') : (S.cells j (hj.trans hp)).centre ((S.symmAt hj hp h).imageBond b).2 ∈ W ∧
      (S.cells j (hj.trans hp)).centre (((S.symmAt hj hp h).imageBond b).2 + unit _ ((S.symmAt hj hp h).imageBond b).1) ∈ W := by
  have h3 := (H.centre_mem_sites hj b.2).1 h1
  have h4 := (H.centre_mem_sites hj (b.2 + unit _ b.1)).1 h2
  rcases Scales.centre_imageBond_ends (hj.trans hp) (S.symmAt hj hp h) b with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e2, e1]
  · exact ⟨h3, h4⟩
  · exact ⟨h4, h3⟩

variable [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)

theorem background (hr : G.IsLogRadius r) : V'.background = (S.fineSymm hp h).pullback V.background := by
  have h1 : fieldAverage S hr 0 (Nat.zero_le _) V.background = V 0 := funext fun μ => funext fun x => by
    rw [Scales.fieldAverage_zero_apply S hr (Nat.zero_le _) S.cellNum_zero, Data.background_apply, Site.cast_cast, Site.cast_rfl]
  have h2 : fieldAverage S hr 0 (Nat.zero_le _) ((S.fineSymm hp h).pullback V.background) = V' 0 := by
    rw [H.data 0 (Nat.zero_le p), ← h1]
    exact fieldAverage_pullback_refineSymm S hr (Nat.zero_le p) hp h _
  funext μ x
  rw [Data.background_apply, ← h2, Scales.fieldAverage_zero_apply S hr (Nat.zero_le _) S.cellNum_zero, Site.cast_cast, Site.cast_rfl]

/-- **The constraints are transported** (`lem:average`(iv)). -/
theorem pull_mem_fieldsWithData {U : SupportField G W} (hU : U ∈ fieldsWithData hr D W V) : U.pull (S.fineSymm hp h) W' ∈ fieldsWithData hr D' W' V' := by
  intro j hj b hb h1 h2
  rcases le_or_gt j p with hjp | hjp
  · rw [H.background hr, pull_extend _ H.sites, H.data j hjp, show fieldAverage S hr j hj ((S.fineSymm hp h).pullback (U.extend V.background)) =
      (S.symmAt hjp hp h).pullback (fieldAverage S hr j hj (U.extend V.background)) from fieldAverage_pullback_refineSymm S hr hjp hp h _]
    obtain ⟨h3, h4⟩ := H.centre_imageBond_mem hjp h1 h2
    exact LatticeSymm.pullback_congr_at _ (hU j hj _ (H.imageBond_mem_layerBonds hjp hb) h3 h4)
  · rw [mem_layerBonds, Ω_eq_empty_of_lt H.empty' hjp] at hb
    exact absurd hb.1 (by simp)

omit [CompactSpace G.carrier] in
/-- **The regular fields are transported.** -/
theorem pull_mem_regularFields [NeZero N] {hG : G.LieInput} {α : ℝ} {U : SupportField G W} (hU : U ∈ regularFields D W hG α) :
    U.pull (S.fineSymm hp h) W' ∈ regularFields D' W' hG α := by
  refine ⟨fun j hj q hq => ?_, fun j hj b hb hbj => ?_⟩ <;> rw [pull_extend_one _ H.sites]
  · rw [LatticeSymm.plaqDev_pullback_eq]
    exact hU.1 j hj _ (((S.fineSymm hp h).imagePlaq_mem_plaquettesIn_iff (W' := W' ∩ D'.Ω j) (fun x => by rw [mem_inter, mem_inter, H.sites, H.Ω]) (mem_plaquettesIn.1 hq).1).2 hq)
  · rw [LatticeSymm.norm_current_pullback]
    exact hU.2 j hj _ ((S.fineSymm hp h).imageBond_mem_innerBondsIn H.sites hb) (((S.fineSymm hp h).imageBond_mem_bondsIn_iff (H.Ω j) b).2 hbj)

/-- **The minimal fields are transported** (Core, `lem:problem-covariance`). -/
theorem isMinimal_pull [NeZero N] {hG : G.LieInput} {α : ℝ} {U : SupportField G W} (hU : IsMinimal hr D W hG α V U) :
    IsMinimal hr D' W' hG α V' (U.pull (S.fineSymm hp h) W') := by
  refine ⟨⟨H.pull_mem_regularFields hU.1.1, H.pull_mem_fieldsWithData hr hU.1.2⟩, fun U' hU' => ?_⟩
  have h1 := hU.2 (⟨H.symm.pull_mem_regularFields hU'.1, H.symm.pull_mem_fieldsWithData hr hU'.2⟩ : U'.pull (S.fineSymm hp h⁻¹) W ∈ constraintSet hr D W hG α V)
  simp only [Set.mem_ofPred_eq, action_pull _ H.symm.sites, action_pull _ H.sites] at h1 ⊢
  exact h1

/-- The plaquette field of the data is transported. -/
theorem dataPlaqField_eq {j : ℕ} (hj : j ≤ p) : dataPlaqField hr D' V' j (hj.trans hp) = (S.symmAt hj hp h).pullback (dataPlaqField hr D V j (hj.trans hp)) := by
  rcases j with _ | j
  · exact H.data 0 hj
  · funext μ y
    have h1 : blockAverage G hr S.L ((V' j).cast (S.L_mul_cellNum_succ (by omega)).symm) =
        (S.symmAt hj hp h).pullback (blockAverage G hr S.L ((V j).cast (S.L_mul_cellNum_succ (by omega)).symm)) := by
      rw [H.data j (by omega), LatticeSymm.cast_pullback, Scales.symmAt_succ_cast hj hp h, blockAverage_pullback]
    have h2 : ((S.cells (j + 1) (hj.trans hp)).centre y ∈ D'.Ω (j + 1) ∨ (S.cells (j + 1) (hj.trans hp)).centre (y + unit _ μ) ∈ D'.Ω (j + 1)) ↔
        ((S.cells (j + 1) (hj.trans hp)).centre ((S.symmAt hj hp h).imageBond (μ, y)).2 ∈ D.Ω (j + 1) ∨
          (S.cells (j + 1) (hj.trans hp)).centre (((S.symmAt hj hp h).imageBond (μ, y)).2 + unit _ ((S.symmAt hj hp h).imageBond (μ, y)).1) ∈ D.Ω (j + 1)) := by
      have a1 := H.centre_mem_Ω hj (j + 1) y
      have a2 := H.centre_mem_Ω hj (j + 1) (y + unit _ μ)
      rcases Scales.centre_imageBond_ends (hj.trans hp) (S.symmAt hj hp h) (μ, y) with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e2, e1]
      · exact or_congr a1 a2
      · exact (or_congr a1 a2).trans or_comm
    refine (show dataPlaqField hr D' V' (j + 1) (hj.trans hp) μ y = if (S.cells (j + 1) (hj.trans hp)).centre y ∈ D'.Ω (j + 1) ∨
        (S.cells (j + 1) (hj.trans hp)).centre (y + unit _ μ) ∈ D'.Ω (j + 1) then V' (j + 1) μ y
      else blockAverage G hr S.L ((V' j).cast (S.L_mul_cellNum_succ (by omega)).symm) μ y from rfl).trans ?_
    split_ifs with h3
    · rw [H.data (j + 1) hj]
      exact LatticeSymm.pullback_congr_at (b := (μ, y)) _ (ite_eq_left (h2.1 h3)).symm
    · rw [h1]
      exact LatticeSymm.pullback_congr_at (b := (μ, y)) _ (ite_eq_right (mt h2.2 h3)).symm

/-- **The regularity of the data is transported.** -/
theorem isRegularData {ε : ℝ} (hV : IsRegularData hr D W V ε) : IsRegularData hr D' W' V' ε := by
  intro j hj q hq hqW
  rcases le_or_gt j p with hjp | hjp
  · have h0 : ∀ (q : Site (S.cellNum j) × Fin 4 × Fin 4) (z : Site S.size), z ∈ plaqCornerSites j hj q ↔ ∃ y ∈ plaqCorners q.1 q.2.1 q.2.2, (S.cells j hj).centre y = z := fun q z => by
      constructor
      · intro hz
        rcases mem_insert.1 hz with h1 | h1
        · exact ⟨_, by simp [plaqCorners], h1.symm⟩
        rcases mem_insert.1 h1 with h1 | h1
        · exact ⟨q.1 + unit _ q.2.1, by simp [plaqCorners], h1.symm⟩
        rcases mem_insert.1 h1 with h1 | h1
        · exact ⟨q.1 + unit _ q.2.2, by simp [plaqCorners], h1.symm⟩
        · exact ⟨q.1 + unit _ q.2.1 + unit _ q.2.2, by simp [plaqCorners], (mem_singleton.1 h1).symm⟩
      · rintro ⟨y, hy, rfl⟩
        simp only [plaqCorners, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_insert_self _ _)
        · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
        · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    have h1 : ∀ z, z ∈ plaqCornerSites j hj ((S.symmAt hjp hp h).imagePlaq q) ↔ ∃ x ∈ plaqCornerSites j hj q, (S.fineSymm hp h).site x = z := fun z => by
      rw [h0, LatticeSymm.plaqCorners_imagePlaq]
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
        exact ⟨_, (h0 q _).2 ⟨x, hx, rfl⟩, (Scales.centre_symmAt_site hjp hp h x).symm⟩
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨y, hy, rfl⟩ := (h0 q _).1 hx
        exact ⟨_, mem_image_of_mem _ hy, Scales.centre_symmAt_site hjp hp h y⟩
    obtain ⟨hq1, ⟨x, hx, hxj⟩, hq3⟩ := (mem_layerPlaquettes _).1 hq
    rw [H.dataPlaqField_eq hr hjp, LatticeSymm.plaqDev_pullback_eq]
    refine hV j hj _ ((mem_layerPlaquettes _).2 ⟨(S.symmAt hjp hp h).imagePlaq_lt hq1, ⟨_, (h1 _).2 ⟨x, hx, rfl⟩, (H.Ω j x).1 hxj⟩, fun y hy => ?_⟩) fun y hy => ?_
    · obtain ⟨x, hx, rfl⟩ := (h1 _).1 hy
      exact mt (H.Ω _ x).2 (hq3 x hx)
    · obtain ⟨x, hx, rfl⟩ := (h1 _).1 hy
      exact (H.sites x).1 (hqW hx)
  · rw [mem_layerPlaquettes, Ω_eq_empty_of_lt H.empty' hjp] at hq
    obtain ⟨x, -, hx⟩ := hq.2.1
    exact absurd hx (notMem_empty _)

theorem isRegularData_iff {ε : ℝ} : IsRegularData hr D' W' V' ε ↔ IsRegularData hr D W V ε := ⟨H.symm.isRegularData hr, H.isRegularData hr⟩

end IsImageProblem

end DomainSeq

end CoreLean.WilsonLoop
