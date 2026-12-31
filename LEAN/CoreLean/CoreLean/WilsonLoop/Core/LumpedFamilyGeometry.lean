module

public import CoreLean.WilsonLoop.Core.LumpedOscillationCount
public import CoreLean.WilsonLoop.Core.ThirdInsideRows
public import CoreLean.WilsonLoop.Core.WilsonBodyOuter
public import CoreLean.WilsonLoop.Core.LumpedTerm

/-!
# The domains of the attached terms in the comparison region

Core (`BALABAN_CORE.tex`), `lem:lumped-oscillation`(4), (6). In the body
the point of `Z_j` near a boundary domain lies in the component. The same
holds for the point of `Z_j` near a site outside the width of its domain.
These two observations treat all the lower boundary domains in the body.
-/

@[expose] public section

open Finset
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid Label CoreTerm

namespace LumpedOscillation

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- The points within `23σ/8` of the old region are in the comparison
region, including the margin `σ/8` from its outer boundary. -/
theorem inside_of_old_distance (hX : ℓ.IsSmallOld P X) {x z : Site C.size}
    (hz : z ∈ ℓ.Z (P.oldOrder n) ∩ (C.pi n ℓ.ord_le).unionSites X)
    (hd : 8 * dinf x z ≤ 23 * (C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1))) :
    x ∈ ℓ.thirdInsideSites P X 8 := by
  have he := distGE_oldNbhd hX.oldOrder_lt 0 3 z
    (inter_Z_subset_oldNbhd hX.oldOrder_lt 0 hz)
  have hs := C.one_le_M_mul_R_mul_pow (P.oldOrder n + 1)
  refine mem_filter.2 ⟨by_contra fun hx ↦ ?_, fun y hy ↦ ?_⟩
  · have := he x (mem_compl.2 hx)
    rw [dinf_comm] at hd
    omega
  · have := he y (mem_compl.2 hy)
    have ht := dinf_triangle z x y
    rw [dinf_comm] at hd
    omega

/-- A set inside the comparison region reads only the layers up to `h`. -/
theorem layer_le_of_inside (hX : ℓ.IsSmallOld P X) {S : Finset (Site C.size)}
    (hS : S ⊆ ℓ.thirdInsideSites P X 8) {j : ℕ} (hj : j ≤ P.oldOrder n) :
    ℓ.layerIndex S j ≤ P.oldOrder n := by
  refine max_le (Finset.sup_le fun i hi ↦ ?_) hj
  change i ≤ P.oldOrder n
  by_contra! h
  obtain ⟨x,hx,hΩ⟩ := not_disjoint_iff.1 (mem_filter.1 hi).2
  exact hX.notMem_Ω_of_mem_oldNbhd_three (mem_filter.1 (hS hx)).1
    (antitone_nat_of_succ_le ℓ.Ω_succ_subset h hΩ)

/-- A site of a lower domain with a point within two sides of `𝗋_j` of
`Z_j ∩ X`, including the width of the term, unless the linear size is
at least `R_h L^(h-j)/2`. -/
theorem inside_of_near_domain (hX : ℓ.IsSmallOld P X) {j : ℕ} (hj : j ≤ P.oldOrder n)
    {hj' : j ≤ C.k} (hR : 16 ≤ C.R (P.oldOrder n))
    {Y : Finset (C.pi j hj').Idx} (hY : IsConn Y) {w : ℕ} (hw : w ≤ 3)
    {y z : Site C.size} (hy : y ∈ (C.pi j hj').unionSites Y)
    (hz : z ∈ ℓ.Z j ∩ (C.pi n ℓ.ord_le).unionSites X)
    (hyz : dinf y z ≤ 2 * (C.M * C.R j * C.L ^ j))
    (hd : (C.pi j hj').linSize Y ≤ (C.R (P.oldOrder n) : ℝ) * C.L ^ (P.oldOrder n - j) / 2) :
    (C.pi j hj').unionSites (enlargeIter w Y) ⊆ ℓ.thirdInsideSites P X 8 := by
  intro x hx
  refine inside_of_old_distance hX (z := z)
    (mem_inter.2 ⟨ℓ.Z_mono hj (mem_inter.1 hz).1, (mem_inter.1 hz).2⟩) ?_
  let h := P.oldOrder n
  let σ := C.M * C.R (h + 1) * C.L ^ (h + 1)
  have hk := hX.oldOrder_lt.trans_le ℓ.ord_le
  have hσ : C.M * C.R h * C.L ^ h ≤ σ :=
    CubeSystem.M_mul_R_mul_pow_le (Nat.le_succ h) hk
  have h1 : (dinf y z : ℝ) ≤ 2 * (σ : ℝ) := by
    exact_mod_cast hyz.trans (Nat.mul_le_mul_left 2
      ((CubeSystem.M_mul_R_mul_pow_le hj (Nat.le_of_succ_le hk)).trans hσ))
  have h2 : (C.R h : ℝ) * C.L ^ (h - j) * (C.M * C.L ^ j : ℕ) ≤ (σ : ℝ) := by
    have e : C.R h * C.L ^ (h - j) * (C.M * C.L ^ j) = C.M * C.R h * C.L ^ h := by
      rw [mul_mul_mul_comm, ← pow_add, Nat.sub_add_cancel hj, mul_comm (C.R h)]
    exact_mod_cast e.trans_le hσ
  have h3 : (16 : ℝ) * (C.M * C.L ^ j : ℕ) ≤ (σ : ℝ) := by
    have e : 16 * (C.M * C.L ^ j) ≤ C.M * C.R h * C.L ^ h := by
      rw [← mul_assoc, mul_comm 16]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hR) (Nat.pow_le_pow_right C.L_pos hj)
    exact_mod_cast e.trans hσ
  have h4 := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) (C.M * C.L ^ j))
  have h5 := Label.dist_le_linSize hY hw (z := z) hx hy
  change 8 * dinf x z ≤ 23 * σ
  suffices (8 : ℝ) * dinf x z ≤ 23 * (σ : ℝ) by exact_mod_cast this
  unfold h at h2
  linarith only [h1, h2, h3, h4, h5]

/-- Beyond the width of a lower boundary term, the support is near
`Z_j ∩ X` by `lem:boundary-geometry`(ii) and the separation of components. -/
theorem inside_of_mem_support (hX : ℓ.IsSmallOld P X) {j : ℕ} (hj : j ≤ P.oldOrder n)
    {hj' : j ≤ C.k} (hR : 16 ≤ C.R j)
    {Y : Finset (C.pi j hj').Idx} {w k : ℕ} (hw : w ≤ 3) (hk : k ≤ C.R j / 8 + 4)
    {x : Site C.size} (hx : x ∈ ℓ.boundarySupport j hj' w k Y)
    (hb : x ∈ ℓ.bodyDomain X 0) (hn : x ∉ (C.pi j hj').unionSites (enlargeIter w Y)) :
    x ∈ ℓ.thirdInsideSites P X 8 := by
  obtain ⟨z,hz,hd⟩ := ℓ.exists_dinf_le_of_mem_support hw hk hx hn
  rw [bodyDomain_zero] at hb
  obtain ⟨y,hy,hyx⟩ := exists_dinf_le_of_mem_enlargeSites hb
  have hjn := hj.trans hX.oldOrder_lt.le
  have h1 : 8 * dinf x z ≤ 23 * (C.M * C.R j * C.L ^ j) := by
    refine (Nat.mul_le_mul_left 8 hd).trans ?_
    rw [← mul_assoc, show 23 * (C.M * C.R j * C.L ^ j) = 23 * C.R j * (C.M * C.L ^ j) by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  have h2 := ℓ.r_side_le hjn
  have h3 := dinf_triangle y x z
  rw [dinf_comm] at hyx
  have h4 : 6 * (C.r n ℓ.ord_le).side ≤ (2 * P.width + 2) * (C.r n ℓ.ord_le).side :=
    Nat.mul_le_mul_right _ (by have := P.three_le_width; omega)
  have hzX := hX.mem_of_dinf_le hy (ℓ.Z_mono hjn hz) (by omega)
  exact inside_of_old_distance hX (mem_inter.2 ⟨ℓ.Z_mono hj hz, hzX⟩)
    (h1.trans (Nat.mul_le_mul_left 23 (CubeSystem.M_mul_R_mul_pow_le
      (hj.trans (Nat.le_succ _)) (hX.oldOrder_lt.trans_le ℓ.ord_le))))

/-- The small lower boundary domains in (6). -/
theorem boundary_inside_of_small (hX : ℓ.IsSmallOld P X) {j : Fin n}
    (hj : j.val + 1 ≤ P.oldOrder n) (hR : ∀ i ≤ P.oldOrder n, 16 ≤ C.R i)
    {Y : Finset (C.pi (j + 1) (ℓ.succ_le_k j)).Idx} (hY : Y ∈ ℓ.boundaryDomains j)
    {w k : ℕ} (hw : w ≤ 3) (hk : k ≤ C.R (j + 1) / 8 + 4)
    (hb : ℓ.readingSet j.2 Y (ℓ.boundarySupport (j + 1) (ℓ.succ_le_k j) w k Y) ⊆ ℓ.bodyDomain X 0)
    (hd : (C.pi (j + 1) (ℓ.succ_le_k j)).linSize Y ≤
      (C.R (P.oldOrder n) : ℝ) * C.L ^ (P.oldOrder n - (j + 1)) / 2) :
    ℓ.boundarySupport (j + 1) (ℓ.succ_le_k j) w k Y ⊆ ℓ.thirdInsideSites P X 8 := by
  obtain ⟨y,hy,z,hz,hyz⟩ := hX.exists_mem_Z_of_mem_boundaryDomains hY
    ((CubeSystem.unionSites_subset_scaleSet j.2 ℓ.ord_le _).trans (subset_union_left.trans hb))
  have he := dinf_le_of_near hyz
  rw [C.r_side] at he
  intro x hx
  by_cases hm : x ∈ (C.pi (j + 1) (ℓ.succ_le_k j)).unionSites (enlargeIter w Y)
  · exact inside_of_near_domain hX hj (hR _ le_rfl) (Cubes.mem_domains.1 (mem_filter.1 hY).1)
      hw hy hz he hd hm
  exact inside_of_mem_support hX hj (hR _ hj) hw hk hx
    (hb (mem_union_right _ ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _ hx))) hm

/-- A point of the width of the domain within `(2R_j + 8) M a_j` of
the relic which contributes a layer of the support. -/
theorem dinf_of_nearRelics {j : ℕ} {hj : j ≤ C.k} {Y : Finset (C.pi j hj).Idx}
    {w : ℕ} (hw : w ≤ 3) {r : ℕ × Finset (Site C.size)}
    (hr : r ∈ ℓ.nearRelics j ((C.pi j hj).unionSites (enlargeIter w Y))) :
    ∃ a ∈ (C.pi j hj).unionSites (enlargeIter w Y), ∃ z ∈ r.2,
      dinf a z ≤ (2 * C.R j + 8) * (C.M * C.L ^ j) := by
  obtain ⟨hr₁,hr₂,hr₃⟩ := ℓ.mem_nearRelics.1 hr
  obtain ⟨a,ha,b,hb,hab⟩ : ∃ a ∈ (C.pi j hj).unionSites (enlargeIter w Y),
      ∃ b ∈ C.relicPlus r, dinf a b ≤ 1 := by
    by_contra! h
    exact hr₃ fun a ha b hb ↦ Nat.le_sub_one_of_lt (h a ha b hb)
  have hb' : b ∈ (C.pi j hj).unionSites (enlargeIter (w + 3) (C.relicCubes j hj r)) :=
    mem_unionSites.2 (subset_enlargeIter _ _ (mem_meeting_iff_exists_cubeOf_eq.2 ⟨b,hb,rfl⟩))
  obtain ⟨z,hz,_,hd⟩ := (ℓ.exists_dinf_le_of_mem_relicLayers hw hr₁ hr₂ hb').2.1
  refine ⟨a,ha,z,hz,(dinf_triangle a b z).trans ?_⟩
  have hpos : 0 < C.M * C.L ^ j := Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
  rw [show 2 * C.R j + 8 = 2 * C.R j + 7 + 1 by omega, Nat.add_mul, one_mul]
  omega

/-- A relic contributing to the support near the component lies wholly in it. -/
theorem relic_near_component (hX : ℓ.IsSmallOld P X) {j : ℕ} (hj : j ≤ n)
    (hR : 16 ≤ C.R j) {r : ℕ × Finset (Site C.size)} (hr : r ∈ ℓ.relics)
    {z y : Site C.size} (hz : z ∈ r.2) (hy : y ∈ (C.pi n ℓ.ord_le).unionSites X)
    (hd : dinf y z ≤ (2 * C.R j + 8) * (C.M * C.L ^ j)) :
    r.2 ⊆ (C.pi n ℓ.ord_le).unionSites X := by
  have hzn := ℓ.Z_mono (ℓ.relic_scale r hr).2 (ℓ.relic_subset_Z hr hz)
  refine hX.relic_subset_unionSites_of_mem_siteNbhd hr (subset_siteNbhd _ _ hz)
    (hX.mem_of_dinf_le hy hzn ?_)
  refine hd.trans ((Nat.mul_le_mul_right _ (show 2 * C.R j + 8 ≤ 3 * C.R j by omega)).trans ?_)
  rw [show 3 * C.R j * (C.M * C.L ^ j) = 3 * (C.M * C.R j * C.L ^ j) by ring]
  exact Nat.mul_le_mul (by have := P.three_le_width; omega) (ℓ.r_side_le hj)

/-- The entire support of a relic in the body lies in the comparison region.
This includes the layers contributed by other relics near its marked cube. -/
theorem body_relic_inside (hX : ℓ.IsSmallOld P X) (hiso : ℓ.IsolatedRelics)
    {r : ℕ × Finset (Site C.size)} (hr : r ∈ ℓ.relics)
    (hrX : r.2 ⊆ (C.pi n ℓ.ord_le).unionSites X) (hR : 16 ≤ C.R r.1)
    {hj : r.1 ≤ C.k} {c : (C.pi r.1 hj).Idx} (hc : (C.pi r.1 hj).sites c ⊆ r.2)
    {w k : ℕ} (hw : w ≤ 3) (hk : k ≤ C.R r.1 / 8 + 4) :
    ℓ.boundarySupport r.1 hj w k {c} ⊆ ℓ.thirdInsideSites P X 8 := by
  have hjh := hX.relic_scale_le_oldOrder hiso hr hrX
  have hnear {x z : Site C.size}
      (hz : z ∈ ℓ.Z r.1 ∩ (C.pi n ℓ.ord_le).unionSites X)
      (hd : dinf x z ≤ (2 * C.R r.1 + 8) * (C.M * C.L ^ r.1)) :
      x ∈ ℓ.thirdInsideSites P X 8 := by
    have hle := CubeSystem.M_mul_R_mul_pow_le (C := C) (hjh.trans (Nat.le_succ _))
      (hX.oldOrder_lt.trans_le ℓ.ord_le)
    refine inside_of_old_distance hX (mem_inter.2
      ⟨ℓ.Z_mono hjh (mem_inter.1 hz).1,(mem_inter.1 hz).2⟩)
      ((Nat.mul_le_mul_left 8 hd).trans (le_trans ?_ (Nat.mul_le_mul_left 23 hle)))
    rw [← mul_assoc, show 23 * (C.M * C.R r.1 * C.L ^ r.1) =
      23 * C.R r.1 * (C.M * C.L ^ r.1) by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  have he (x : Site C.size) (hx : x ∈ (C.pi r.1 hj).unionSites (enlargeIter w {c})) :
      ∃ z ∈ ℓ.Z r.1 ∩ (C.pi n ℓ.ord_le).unionSites X, dinf x z ≤ w * (C.M * C.L ^ r.1) := by
    obtain ⟨d,hd,hdx⟩ := mem_enlargeIter.1 (mem_unionSites.1 hx)
    obtain rfl := mem_singleton.1 hd
    obtain ⟨z,hz,hdz⟩ := (C.pi r.1 hj).exists_cubeOf_eq_dinf_le hdx.symm
    rw [C.pi_side] at hdz
    have hz' := hc (mem_sites.2 hz)
    exact ⟨z,mem_inter.2 ⟨ℓ.relic_subset_Z hr hz',hrX hz'⟩,hdz⟩
  have hW : (C.pi r.1 hj).unionSites (enlargeIter w {c}) ⊆ ℓ.thirdInsideSites P X 8 := by
    intro x hx
    obtain ⟨z,hz,hd⟩ := he x hx
    exact hnear hz (hd.trans (Nat.mul_le_mul_right _ (by omega)))
  intro x hx
  rcases ℓ.mem_boundarySupport.1 hx with hm | hl | ⟨p,hp,hl⟩
  · exact hW hm
  · obtain ⟨y,hy,hd⟩ := (ℓ.exists_dinf_le_of_mem_largeLayers hl).1
    obtain ⟨z,hz,hyz⟩ := he y hy
    refine hnear hz ((dinf_triangle x y z).trans ((add_le_add hd hyz).trans ?_))
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  · obtain ⟨a,ha,z,hz,hd⟩ := dinf_of_nearRelics hw hp
    obtain ⟨hp₁,hp₂,_⟩ := ℓ.mem_nearRelics.1 hp
    have haX := hX.oldNbhd_subset_unionSites le_rfl hX.oldOrder_lt (by decide : 3 ≤ 10)
      (mem_filter.1 (hW ha)).1
    have hpX := relic_near_component hX (ℓ.relic_scale r hr).2 hR hp₁ hz haX hd
    obtain ⟨u,hu,_,hxu⟩ := (ℓ.exists_dinf_le_of_mem_relicLayers hw hp₁ hp₂ hl).2.1
    exact hnear (mem_inter.2 ⟨ℓ.Z_mono hp₂ (ℓ.relic_subset_Z hp₁ hu),hpX hu⟩)
      (hxu.trans (Nat.mul_le_mul_right _ (by omega)))

/-- The width of an attached term meets the three layers about the old
region at the scale of the term. A nearby relic contributes only if it
belongs to the same component. -/
theorem attached_width (hX : ℓ.IsSmallOld P X) (hiso : ℓ.IsolatedRelics)
    {j : ℕ} (hjn : j ≤ n) {hj : j ≤ C.k} (hR : 16 ≤ C.R j)
    {Y : Finset (C.pi j hj).Idx} {w k : ℕ} (hw : w ≤ 3) (hk : k ≤ C.R j / 8 + 4)
    (ha : ¬ Disjoint (ℓ.boundarySupport j hj w k Y)
      (ℓ.Z (P.oldOrder n) ∩ (C.pi n ℓ.ord_le).unionSites X)) :
    ∃ a ∈ (C.pi j hj).unionSites (enlargeIter w Y),
      ∃ z ∈ ℓ.Z (P.oldOrder n) ∩ (C.pi n ℓ.ord_le).unionSites X,
        dinf a z ≤ 3 * (C.M * C.R j * C.L ^ j) := by
  have hc : (2 * C.R j + 8) * (C.M * C.L ^ j) ≤ 3 * (C.M * C.R j * C.L ^ j) := by
    rw [show 3 * (C.M * C.R j * C.L ^ j) = 3 * C.R j * (C.M * C.L ^ j) by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨x,hx,hz⟩ := not_disjoint_iff.1 ha
  rcases ℓ.mem_boundarySupport.1 hx with hm | hl | ⟨p,hp,hl⟩
  · exact ⟨x,hm,x,hz,by simp⟩
  · obtain ⟨a,ha,hd⟩ := (ℓ.exists_dinf_le_of_mem_largeLayers hl).1
    rw [dinf_comm] at hd
    exact ⟨a,ha,x,hz,hd.trans ((Nat.mul_le_mul_right _ (by omega)).trans hc)⟩
  · obtain ⟨a,ha,z,hz',hd⟩ := dinf_of_nearRelics hw hp
    obtain ⟨hp₁,hp₂,_⟩ := ℓ.mem_nearRelics.1 hp
    obtain ⟨u,hu,_,hxu⟩ := (ℓ.exists_dinf_le_of_mem_relicLayers hw hp₁ hp₂ hl).2.1
    have hpX := relic_near_component hX hjn hR hp₁ hu (mem_inter.1 hz).2
      (hxu.trans (Nat.mul_le_mul_right _ (by omega)))
    exact ⟨a,ha,z,mem_inter.2 ⟨ℓ.Z_mono (hX.relic_scale_le_oldOrder hiso hp₁ hpX)
      (ℓ.relic_subset_Z hp₁ hz'),hpX hz'⟩,hd.trans hc⟩

/-- Above the old order the domain reaches `Ω_j` but its support meets
`Z_h ∩ X`. Hence it has linear size at least `4 R_j`. -/
theorem high_boundary_large (hX : ℓ.IsSmallOld P X) (hiso : ℓ.IsolatedRelics)
    {j : Fin n} (hj : P.oldOrder n ≤ j.val) (hR : 16 ≤ C.R (j + 1))
    {Y : Finset (C.pi (j + 1) (ℓ.succ_le_k j)).Idx} (hY : Y ∈ ℓ.boundaryDomains j)
    {w k : ℕ} (hw : w ≤ 3) (hk : k ≤ C.R (j + 1) / 8 + 4)
    (ha : ¬ Disjoint (ℓ.boundarySupport (j + 1) (ℓ.succ_le_k j) w k Y)
      (ℓ.Z (P.oldOrder n) ∩ (C.pi n ℓ.ord_le).unionSites X)) :
    4 * (C.R (j + 1) : ℝ) ≤ (C.pi (j + 1) (ℓ.succ_le_k j)).linSize Y := by
  obtain ⟨a,ha,z,hz,haz⟩ := attached_width hX hiso (j := j.val + 1) j.2 hR hw hk ha
  obtain ⟨hc,hΩ,_⟩ := mem_filter.1 hY
  obtain ⟨y,hy,hyΩ⟩ := not_disjoint_iff.1 hΩ
  have hz' := inter_Z_subset_oldNbhd (ℓ := ℓ) j.2 0 (X := X)
    (mem_inter.2 ⟨ℓ.Z_mono hj (mem_inter.1 hz).1,(mem_inter.1 hz).2⟩)
  have hny : y ∉ ℓ.oldNbhd X j 8 := by
    rw [← hX.sdiff_Ω j hj j.2]
    exact fun h ↦ (mem_sdiff.1 h).2 hyΩ
  have hd := distGE_oldNbhd j.2 0 8 z hz' y (mem_compl.2 hny)
  have ht := dinf_triangle z a y
  rw [dinf_comm a z] at haz
  have h₁ := Label.dist_le_linSize (Cubes.mem_domains.1 hc) hw (z := y) ha hy
  rw [dinf_self, Nat.cast_zero, zero_add] at h₁
  have h₂ : 5 * (C.M * C.R (j + 1) * C.L ^ (j.val + 1)) ≤ dinf a y := by omega
  rw [show 5 * (C.M * C.R (j + 1) * C.L ^ (j.val + 1)) =
    5 * C.R (j + 1) * (C.M * C.L ^ (j.val + 1)) by ring] at h₂
  have h₃ : 5 * (C.R (j + 1) : ℝ) * (C.M * C.L ^ (j.val + 1) : ℕ) ≤ dinf a y := by
    exact_mod_cast h₂
  have hpos : 0 < ((C.M * C.L ^ (j.val + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
  have h₄ := le_of_mul_le_mul_right (h₃.trans h₁) hpos
  linarith only [h₄, show (16 : ℝ) ≤ C.R (j + 1) by exact_mod_cast hR]

end LumpedOscillation

end CoreLean.WilsonLoop

end
