module

public import CoreLean.WilsonLoop.Core.AxialMinimiserSymm
public import CoreLean.WilsonLoop.Core.MinimiserSetting

@[expose] public section

/-!
# The problems of the cubes under the symmetries of their grid

Core (`BALABAN_CORE.tex`), `def:minimal-sequence`, `def:cube-minimiser`, with `lem:average`(iv) and `lem:problem-covariance`: a symmetry `h` of `T^{(j)}` which maps
the grid `𝗌_j` to itself maps the problem of a cube `□` (its support `□^{∼4}`, the minimal sequence, and the data `V_j ∘ h` extended by straight lines) to that of
the cube `h□` with the data `V_j` (`CubeSystem.isImageProblem_cube`). The test `f_□` is therefore invariant, `f_□(hV) = f_{h□}(V)` (`cubeTest_pullback`).
-/

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open CubeGrid Cubes Blocks

/-! ### Preimages of sets of sites and of cubes -/

namespace LatticeSymm

variable {n : ℕ} [NeZero n] (k : LatticeSymm n)

/-- `X'` is the preimage of `X` under the symmetry `k`. -/
def IsPreimage (X' X : Finset (Site n)) : Prop := ∀ x, x ∈ X' ↔ k.site x ∈ X

variable {k} {X X' : Finset (Site n)}

theorem IsPreimage.eq_image (hX : k.IsPreimage X' X) : X = X'.image k.site := by
  ext y
  rw [k.mem_image_site, hX, k.site_invSite]

theorem isPreimage_of_eq_image (hX : X = X'.image k.site) : k.IsPreimage X' X := fun x => by rw [hX, k.mem_image_site, k.invSite_site]

theorem IsPreimage.enlargeIter (hX : k.IsPreimage X' X) (l : ℕ) : k.IsPreimage (enlargeIter l X') (enlargeIter l X) :=
  isPreimage_of_eq_image (by rw [hX.eq_image, enlargeIter_image_site])

/-- The symmetries preserve the distances of the sites. -/
theorem dinf_site (x y : Site n) : dinf (k.site x) (k.site y) = dinf x y :=
  eq_of_forall_ge_iff fun r => near_site_iff (r := r) k

end LatticeSymm

namespace CubeGrid

variable {n : ℕ} [NeZero n] {g G : CubeGrid n} {γ : LatticeSymm g.num} {Γ : LatticeSymm G.num} {k : LatticeSymm n}

theorem cubeOf_site_of_lift (hγ : g.liftSymm γ = k) (x : Site n) : g.cubeOf (k.site x) = γ.site (g.cubeOf x) := by
  rw [← hγ]
  exact cubeOf_liftSymm_site _ _

theorem centre_site_of_lift (hγ : g.liftSymm γ = k) (c : g.Idx) : g.centre (γ.site c) = k.site (g.centre c) := by
  rw [← hγ]
  exact centre_site _ _

theorem isPreimage_unionSites (hγ : g.liftSymm γ = k) {Y Y' : Finset g.Idx} (hY : ∀ c, c ∈ Y' ↔ γ.site c ∈ Y) : k.IsPreimage (g.unionSites Y') (g.unionSites Y) := fun x => by
  rw [mem_unionSites, mem_unionSites, cubeOf_site_of_lift hγ, hY]

theorem parent_site_of_lift (hγ : g.liftSymm γ = k) (hΓ : G.liftSymm Γ = k) (hd : g.side ∣ G.side) (c : g.Idx) : parent g G (γ.site c) = Γ.site (parent g G c) := by
  rw [← cubeOf_centre_eq_parent hd, ← cubeOf_centre_eq_parent hd, centre_site_of_lift hγ, cubeOf_site_of_lift hΓ]

theorem mem_refine_singleton_of_lift (hγ : g.liftSymm γ = k) (hΓ : G.liftSymm Γ = k) (hd : g.side ∣ G.side) (Q : G.Idx) (c : g.Idx) :
    c ∈ refine g G {Q} ↔ γ.site c ∈ refine g G {Γ.site Q} := by
  rw [mem_refine, mem_refine, mem_singleton, mem_singleton, parent_site_of_lift hγ hΓ hd]
  exact ⟨fun h => congrArg _ h, fun h => by have h1 := congrArg Γ.invSite h; rwa [Γ.invSite_site, Γ.invSite_site] at h1⟩

/-- The cubes deep in a set go over to the cubes deep in its image. -/
theorem isPreimage_deep (hγ : g.liftSymm γ = k) {X X' : Finset (Site n)} (hX : k.IsPreimage X' X) (d : ℕ) : k.IsPreimage (g.deep X' d) (g.deep X d) := by
  refine isPreimage_unionSites hγ fun c => ?_
  have h1 : ∀ y, y ∈ g.sites (γ.site c) ↔ ∃ x ∈ g.sites c, k.site x = y := fun y => by
    constructor
    · intro hy
      refine ⟨k.invSite y, ?_, k.site_invSite y⟩
      have h2 := mem_sites.1 hy
      rw [← k.site_invSite y, cubeOf_site_of_lift hγ] at h2
      have h3 := congrArg γ.invSite h2
      rw [γ.invSite_site, γ.invSite_site] at h3
      exact mem_sites.2 h3
    · rintro ⟨x, hx, rfl⟩
      exact mem_sites.2 ((cubeOf_site_of_lift hγ x).trans (congrArg _ (mem_sites.1 hx)))
  rw [mem_deepCubes, mem_deepCubes]
  refine and_congr ⟨fun h y hy => ?_, fun h x hx => (hX x).2 (h ((h1 _).2 ⟨x, hx, rfl⟩))⟩ ⟨fun h y hy z hz => ?_, fun h x hx z hz => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := (h1 y).1 hy
    exact (hX x).1 (h hx)
  · obtain ⟨w, hw, rfl⟩ := (h1 z).1 hz
    rw [← k.site_invSite y, LatticeSymm.dinf_site]
    refine h _ (mem_compl.2 fun h2 => mem_compl.1 hy ?_) w hw
    have h3 := (hX _).1 h2
    rwa [k.site_invSite] at h3
  · rw [← LatticeSymm.dinf_site (k := k)]
    exact h _ (mem_compl.2 fun h2 => mem_compl.1 hx ((hX x).2 h2)) _ ((h1 _).2 ⟨z, hz, rfl⟩)

end CubeGrid

/-! ### The minimal sequence and the straight extension -/

section Scales

variable {S : Scales}

theorem isPreimage_minimalDomain {k : LatticeSymm S.size} {eMc M₁ J : ℕ}
    (hk : ∀ i, 1 ≤ i → i ≤ J → ∀ hi : eMc + i ≤ S.mT + S.k, ∃ γ, (S.grid (eMc + i) hi).liftSymm γ = k) {X X' : Finset (Site S.size)} (hX : k.IsPreimage X' X) :
    ∀ {i : ℕ}, i ≤ J → k.IsPreimage (minimalDomain S eMc M₁ X' i) (minimalDomain S eMc M₁ X i)
  | 0, _ => fun x => iff_of_true (mem_univ _) (mem_univ _)
  | 1, h1 => by
    simp only [minimalDomain]
    split_ifs with h
    · obtain ⟨γ, hγ⟩ := hk 1 le_rfl h1 h
      exact isPreimage_deep hγ hX _
    · exact fun x => iff_of_false (notMem_empty _) (notMem_empty _)
  | m + 2, h1 => by
    simp only [minimalDomain]
    split_ifs with h
    · obtain ⟨γ, hγ⟩ := hk (m + 2) (by omega) h1 h
      exact isPreimage_deep hγ (isPreimage_minimalDomain hk hX (by omega)) _
    · exact fun x => iff_of_false (notMem_empty _) (notMem_empty _)

variable {N : ℕ} {G : GaugeGroup N}

/-- **The straight extension commutes with the symmetries.** -/
theorem straightExt_pullback {j : ℕ} (hj : j ≤ S.k) (h : LatticeSymm (S.cellNum j)) (V : GField G (S.cellNum j)) :
    straightExt S j hj (h.pullback V) = (S.fineSymm hj h).pullback (straightExt S j hj V) := by
  funext μ x
  have hc : ∀ y, (S.cells j hj).cubeOf ((S.fineSymm hj h).site y) = h.site ((S.cells j hj).cubeOf y) := fun y => cubeOf_liftSymm_site _ _
  refine Eq.trans ?_ (LatticeSymm.pullback_apply_eq (S.fineSymm hj h) (straightExt S j hj V) (μ, x)).symm
  have hs : (S.fineSymm hj h).sign μ = h.sign μ := rfl
  have hends := (S.fineSymm hj h).imageBond_ends (μ, x)
  by_cases he : (S.cells j hj).cubeOf x = (S.cells j hj).cubeOf (x + unit _ μ)
  · have h1 : straightExt S j hj V ((S.fineSymm hj h).imageBond (μ, x)).1 ((S.fineSymm hj h).imageBond (μ, x)).2 = 1 := by
      refine ite_eq_left ?_
      rcases hends with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e2, e1, hc, hc, he]
    rw [h1, inv_one, ite_self]
    exact ite_eq_left he
  · have h0 : (S.cells j hj).cubeOf (x + unit _ μ) = (S.cells j hj).cubeOf x + unit _ μ := (cubeOf_add_unit _ x μ).resolve_left fun h1 => he h1.symm
    have h1 : ¬(S.cells j hj).cubeOf ((S.fineSymm hj h).imageBond (μ, x)).2 =
        (S.cells j hj).cubeOf (((S.fineSymm hj h).imageBond (μ, x)).2 + unit _ ((S.fineSymm hj h).imageBond (μ, x)).1) := by
      intro h2
      have h3 : h.site ((S.cells j hj).cubeOf x) = h.site ((S.cells j hj).cubeOf (x + unit _ μ)) := by
        rcases hends with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e2, e1, hc, hc] at h2
        · exact h2
        · exact h2.symm
      exact he (((h.invSite_site _).symm.trans (congrArg h.invSite h3)).trans (h.invSite_site _))
    have h2 : straightExt S j hj V ((S.fineSymm hj h).imageBond (μ, x)).1 ((S.fineSymm hj h).imageBond (μ, x)).2 =
        V (h.imageBond (μ, (S.cells j hj).cubeOf x)).1 (h.imageBond (μ, (S.cells j hj).cubeOf x)).2 := by
      refine (ite_eq_right h1).trans ?_
      have h3 : (S.cells j hj).cubeOf ((S.fineSymm hj h).imageBond (μ, x)).2 = (h.imageBond (μ, (S.cells j hj).cubeOf x)).2 := by
        unfold LatticeSymm.imageBond
        rw [hs]
        by_cases h4 : h.sign μ
        · simp only [h4, ↓reduceIte]
          exact hc x
        · simp only [h4, Bool.false_eq_true, ↓reduceIte]
          exact (hc _).trans (congrArg h.site h0)
      have h5 : ((S.fineSymm hj h).imageBond (μ, x)).1 = (h.imageBond (μ, (S.cells j hj).cubeOf x)).1 := by
        rw [LatticeSymm.imageBond_fst, LatticeSymm.imageBond_fst]
        rfl
      rw [h5]
      exact congrArg _ h3
    rw [h2, hs]
    exact (ite_eq_right he).trans (LatticeSymm.pullback_apply_eq h V (μ, (S.cells j hj).cubeOf x))

end Scales

/-! ### The problem of a cube -/

section Cube

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {j : ℕ} {hj : j ≤ C.k} {h : LatticeSymm (C.cellNum j)}
  {σ : LatticeSymm (C.s j hj).num}

/-- A symmetry which preserves `𝗋_j` preserves `𝗌_j`. -/
theorem CubeSystem.exists_symm_s (hh : h ∈ C.gridIsometries hj) : ∃ σ : LatticeSymm (C.s j hj).num, (C.s j hj).liftSymm σ = C.toScales.fineSymm hj h := by
  obtain ⟨Γ, hΓ⟩ := hh
  exact ⟨refineSymm (C.s j hj) (C.r j hj) Γ, (liftSymm_refineSymm Γ (C.s_side_dvd_r hj)).trans hΓ⟩

/-- The grids finer than `𝗌_j` are preserved with it. -/
theorem CubeSystem.exists_symm_grid (hσ : (C.s j hj).liftSymm σ = C.toScales.fineSymm hj h) {e : ℕ} (he : e ≤ 1 + C.eM₂ + C.eR j + j) (he' : e ≤ C.mT + C.k) :
    ∃ γ : LatticeSymm (C.grid e he').num, (C.grid e he').liftSymm γ = C.toScales.fineSymm hj h :=
  ⟨refineSymm (C.grid e he') (C.s j hj) σ, (liftSymm_refineSymm σ (Scales.grid_side_dvd _ _ he)).trans hσ⟩

theorem isPreimage_cubeSupport (hσ : (C.s j hj).liftSymm σ = C.toScales.fineSymm hj h) (c : (C.s j hj).Idx) (l : ℕ) :
    (C.toScales.fineSymm hj h).IsPreimage (cubeSupport C j hj c l) (cubeSupport C j hj (σ.site c) l) := by
  have h1 := liftSymm_refineSymm (g := C.m j hj) σ (C.m_side_dvd_s hj)
  exact isPreimage_unionSites (h1.trans hσ)
    (LatticeSymm.IsPreimage.enlargeIter (k := refineSymm (C.m j hj) (C.s j hj) σ) (mem_refine_singleton_of_lift (h1.trans hσ) hσ (C.m_side_dvd_s hj) c) l)

/-- **The problem of the cube `□` with the data `hV` is the preimage of that of `h□` with the data `V`** (Core, `def:cube-minimiser`, `lem:problem-covariance`). -/
theorem CubeSystem.isImageProblem_cube {r : ℝ} (hr : G.IsLogRadius r) (hσ : (C.s j hj).liftSymm σ = C.toScales.fineSymm hj h) {eMc M₁ : ℕ} {heMc : eMc ≤ C.mT}
    (hM : eMc ≤ C.eM₂) (c : (C.s j hj).Idx) (V : GField G (C.cellNum j)) :
    DomainSeq.IsImageProblem hj h (cubeSeq C eMc M₁ heMc j hj (σ.site c)) (cubeSupport C j hj (σ.site c) 4) (cubeData C hr j hj V)
      (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4) (cubeData C hr j hj (h.pullback V)) where
  Ω i x := by
    by_cases hi : i ≤ j
    · unfold cubeSeq
      rw [minimalSeq_Ω_of_le hi, minimalSeq_Ω_of_le hi]
      exact isPreimage_minimalDomain (J := j) (fun i _ hi he => C.exists_symm_grid hσ (by omega) he) (isPreimage_cubeSupport hσ c 4) hi x
    · unfold cubeSeq
      rw [minimalSeq_Ω, minimalSeq_Ω, minimalΩ_of_lt (not_le.1 hi), minimalΩ_of_lt (not_le.1 hi)]
      exact iff_of_false (notMem_empty _) (notMem_empty _)
  sites := isPreimage_cubeSupport hσ c 4
  empty := ite_eq_right (by omega)
  data i hi := by
    refine (dite_eq_left (hi.trans hj)).trans (Eq.trans ?_ (congrArg _ (dite_eq_left (hi.trans hj)).symm))
    rw [straightExt_pullback]
    exact fieldAverage_pullback_refineSymm C.toScales hr hi hj h _

end Cube

end CoreLean.WilsonLoop
