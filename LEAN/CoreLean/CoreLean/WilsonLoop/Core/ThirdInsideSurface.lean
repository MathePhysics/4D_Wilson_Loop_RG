module

public import CoreLean.WilsonLoop.Core.ThirdInsideBox

/-!
# The configuration of the last test next to the surface

Core (`BALABAN_CORE.tex`), `prop:third-inside`, the third identity of `eq:third-inside` with the third line
of `eq:third-inside-bounds`: in the set `Y_a` between `W_h^{∼1}` and `W_h^{∼3}` the data `D_h` of
`U_{h,1/2}` are `1`, so that `U_{h,1/2} = (e^{ia₀H'''})^{w'''}` there, and near `∂W_h^{∼2}`, at a distance
of a multiple of `σ = LMR_{h+1}a_h` from the complement of `Y_a`, the field and `w''' - 1` are at most
a constant times `e^{-κLMR_{h+1}} a_⋆` in the unit `a_h`.

The sequence is localised to the cubes of the side `LM_ca_h` which lie in `Y_a` at the distance `σ/8`
from its complement.  The Core localises it to `Y_a`.  The smaller set is used because the domain `Ω^h_h`
of the sequence of `U_{h,1/2}` does not contain the sites of `Y_a` next to the complement of `W_h^{∼3}`.

## Main definitions

* `Label.thirdSurfaceSites`: the sites of `W_h^{∼3} \ W_h^{∼1}` at the distance `σ/q` from the
  complement.

## Main statements

* `Label.IsSmallOld.mem_thirdSurfaceSites_two`: the sites within `σ/4` of `∂W_h^{∼2}` are among them,
  for `q = 2`.
* `MinimiserConstants.IsMinimalOrbit.exists_boxHalfMinimiser_eq_spacingMove_one`: the third identity.

## References

* Core `prop:third-inside`, `cor:axial-straight`, `prop:comparison`.
-/

@[expose] public section

open Finset Filter Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex Label _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N}

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (P : OperationParams)
  (X : Finset (C.pi n ℓ.ord_le).Idx)

/-- **The sites next to the surface** (Core, `prop:third-inside`, the sets `Y_a` and `K₂`): the sites of
`W_h^{∼3} \ W_h^{∼1}` at a distance of at least `σ/q` from the complement, `σ = MR_{h+1}a_{h+1}`. -/
def thirdSurfaceSites (q : ℕ) : Finset (Site C.size) :=
  {x ∈ ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 1 |
    ∀ y ∉ ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 1,
      C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) ≤ q * Blocks.dinf x y}

variable {ℓ P X}

/-- **The set `K₂`** (Core, `prop:third-inside`): the sites within `σ/4` of an end of a bond which
crosses the surface `∂W_h^{∼2}` are at a distance of at least `σ/2` from the complement of
`W_h^{∼3} \ W_h^{∼1}`. -/
theorem mem_thirdSurfaceSites_two (hh : P.oldOrder n < n) {x z z' : Site C.size}
    (hz : z ∈ ℓ.oldNbhd X (P.oldOrder n) 2) (hz' : z' ∉ ℓ.oldNbhd X (P.oldOrder n) 2)
    (hzz : Blocks.dinf z z' ≤ 1)
    (hx : 4 * Blocks.dinf x z ≤ C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1)) :
    x ∈ ℓ.thirdSurfaceSites P X 2 := by
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) := ⟨_, rfl⟩
  have hσ₁ : 1 ≤ σ := hσ ▸ C.one_le_M_mul_R_mul_pow (P.oldOrder n + 1)
  have key : ∀ y ∉ ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 1,
      σ ≤ 2 * Blocks.dinf x y ∧ y ≠ x := fun y hy ↦ by
    have hy' : σ ≤ Blocks.dinf z y := by
      by_cases hy₃ : y ∈ ℓ.oldNbhd X (P.oldOrder n) 3
      · have hy₁ : y ∈ ℓ.oldNbhd X (P.oldOrder n) 1 :=
          by_contra fun h ↦ hy (mem_sdiff.2 ⟨hy₃, h⟩)
        have h₁ := distGE_oldNbhd hh 1 1 y hy₁ z' (mem_compl.2 hz')
        rw [one_mul, ← hσ, Blocks.dinf_comm] at h₁
        have h₂ := Blocks.dinf_triangle z' z y
        rw [Blocks.dinf_comm z' z] at h₂
        omega
      · have h₁ := distGE_oldNbhd hh 2 1 z hz y (mem_compl.2 hy₃)
        rw [one_mul, ← hσ] at h₁
        omega
    have h₃ := Blocks.dinf_triangle z x y
    rw [Blocks.dinf_comm z x] at h₃
    rw [← hσ] at hx
    refine ⟨by omega, fun h ↦ ?_⟩
    subst h
    rw [Blocks.dinf_comm z y] at hy'
    omega
  refine mem_filter.2 ⟨by_contra fun h ↦ (key x h).2 rfl, fun y hy ↦ hσ ▸ (key y hy).1⟩

end Label

/-- **The configuration of the last test next to the surface** (Core, `prop:third-inside`, the third
identity of `eq:third-inside` with the third line of `eq:third-inside-bounds`): there are `κ > 0`,
`A ≥ 0`, `ϱ` and `c₀ > 0`, depending on the numbers `K` of `thm:minimiser` and `Q` of
`prop:comparison` only, with the following property.  Let `M_c ≥ ϱ`, let `X` be a small old component, and
let the data `D_h` formed with a field `V` be regular with the constant `a_⋆ ≤ c₀`.  Then
`U_{h,1/2} = (e^{ia₀H})^w` on the bonds of `W⁺` between sites of `W_h^{∼3} \ W_h^{∼1}` at a distance of
at least `σ/4` from its complement, with `H` with values in `𝔤` and `w` with values in `G`.  At the
sites at a distance of at least `σ/2`, the left side of the third line of `eq:third-inside-bounds` and
`‖w - 1‖` are at most `A e^{-κLMR_{h+1}} a_⋆`. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_boxHalfMinimiser_eq_spacingMove_one [NeZero N]
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] {r : ℝ} {L : ℕ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
    (hK : K.IsMinimalOrbit hr hG) {Q : ComparisonConstants}
    (hQ : Q.ComparesAt hG hr L K.eM₁ K.R₂) :
    ∃ κ A ϱ c₀ : ℝ, 0 < κ ∧ 0 ≤ A ∧ 0 < c₀ ∧ ∀ ⦃eMc : ℕ⦄,
      ϱ ≤ (L : ℝ) ^ eMc →
      ∀ ⦃C : CubeSystem⦄, 28 ≤ C.L → ∀ ⦃𝔫 : StageNumbers C G⦄,
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃P : ROperationParams⦄ ⦃X : Finset (C.pi n ℓ.ord_le).Idx⦄,
      ℓ.IsSmallOld P.toOperationParams X → ∀ ⦃V : Data G C.toScales⦄, P.aStar ≤ c₀ →
      ℓ.IsBoxHalfRegular P X 𝔫 V →
      ∃ (H : Form1 N C.size) (hH : ∀ μ x, H μ x ∈ G.lie) (w : Site C.size → G.carrier),
        SupportField.restrict (ℓ.thirdSurfaceSites P.toOperationParams X 4 ∩ ℓ.supportPlus)
            ((ℓ.boxHalfMinimiser P X 𝔫 V).extend 1) =
          SupportField.restrict (ℓ.thirdSurfaceSites P.toOperationParams X 4 ∩ ℓ.supportPlus)
            ((1 : GField G C.size).spacingMove hH w) ∧
        ∀ x ∈ ℓ.thirdSurfaceSites P.toOperationParams X 2,
          comparisonFieldSize (1 : GField G C.size) H (C.spacing (P.oldOrder n)) x ≤
            A * (Real.exp (-(κ * (C.L * C.M * C.R (P.oldOrder n + 1)))) * P.aStar) ∧
          ‖((w x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
            A * (Real.exp (-(κ * (C.L * C.M * C.R (P.oldOrder n + 1)))) * P.aStar) := by
  have hL₁ := K.one_lt_L
  obtain ⟨ϱ, A, c₀, hA, hc₀, hmain⟩ := hK.exists_spacingMove_one_of_trivialData hQ
  refine ⟨Q.δ₂ / 16, A, ϱ, c₀, by have := Q.δ₂_pos; positivity, hA, hc₀, ?_⟩
  rintro eMc hϱ C hL 𝔫 hS h𝔱 n ℓ P X hsm V haS hbox
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  obtain rfl := hS.eMc_eq
  have hh := hsm.oldOrder_lt
  have hfit : K.Fits (ℓ.boxHalfSeq P X 𝔫) := hS.fits le_rfl (by norm_num) _
  have he := 𝔫.eMc_add_two_le
  have hm := C.eM_le_mT
  have hhk : P.oldOrder n ≤ C.k := (P.oldOrder_le n).trans ℓ.ord_le
  -- the unit `σ` and the side `s` of the cubes of the region
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = C.L ^ 𝔫.cubeTest.eMc * C.L ^ P.oldOrder n := ⟨_, rfl⟩
  have ht₁ : 1 ≤ t := ht ▸ Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
  have hLt : C.L ^ P.oldOrder n ≤ t := ht ▸ Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _)
  have hs : C.L ^ (𝔫.cubeTest.eMc + 1 + P.oldOrder n) = C.L * t := by
    rw [ht]
    ring
  have hσt : C.L ^ 3 * t ≤ σ := by
    have h : C.L ^ (𝔫.cubeTest.eMc + 2) * C.L ^ (P.oldOrder n + 1) ≤ σ := hσ ▸
      Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right C.L_pos he).trans
        (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _)))
    refine le_trans (le_of_eq ?_) h
    rw [ht]
    ring
  have hL2 : C.L * 784 ≤ C.L ^ 3 := by
    rw [pow_succ' C.L 2]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL 2)
  have hsσ : 784 * (C.L * t) ≤ σ := by
    have := Nat.mul_le_mul_right t hL2
    rw [mul_right_comm] at this
    omega
  have htσ : 21952 * t ≤ σ := by
    have := Nat.mul_le_mul_right t hL
    omega
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 1 := ⟨_, rfl⟩
  have hg₀ : 𝔫.cubeTest.eMc + 1 + P.oldOrder n ≤ C.mT + C.k := by omega
  have hZu : ∀ e (heg : e ≤ C.mT + C.k), e ≤ 𝔫.cubeTest.eMc + 1 + P.oldOrder n →
      ∀ S : Finset (Site C.size), (C.grid (𝔫.cubeTest.eMc + 1 + P.oldOrder n) hg₀).IsUnion S →
        (C.grid e heg).IsUnion S := fun e heg hle S hS' ↦ hS'.of_dvd (Scales.grid_side_dvd _ _ hle)
  -- the region
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (C.grid (𝔫.cubeTest.eMc + 1 + P.oldOrder n) hg₀).deep Z (σ / 8) :=
    ⟨_, rfl⟩
  have hYu : (C.grid (𝔫.cubeTest.eMc + 1 + P.oldOrder n) hg₀).IsUnion Y :=
    hY ▸ CubeGrid.isUnion_deep _ _
  have hYZ : Y ⊆ Z := hY ▸ CubeGrid.deep_subset _ _
  have hYd : ∀ x ∈ Y, ∀ y ∉ Z, σ ≤ 8 * Blocks.dinf x y := fun x hx y hy ↦ by
    have h := CubeGrid.distGE_deep Z (σ / 8) y (mem_compl.2 hy) x (hY ▸ hx)
    rw [Blocks.dinf_comm] at h
    omega
  have hSY : ℓ.thirdSurfaceSites P.toOperationParams X 4 ⊆ Y := fun x hx ↦ by
    obtain ⟨-, hx⟩ := mem_filter.1 hx
    rw [← hσ, ← hZ] at hx
    have hz : ∀ z ∈ (C.grid (𝔫.cubeTest.eMc + 1 + P.oldOrder n) hg₀).sites
        ((C.grid (𝔫.cubeTest.eMc + 1 + P.oldOrder n) hg₀).cubeOf x), Blocks.dinf x z ≤ C.L * t - 1 :=
      fun z hz ↦ (CubeGrid.dinf_le_side_sub_one_of_mem_sites (CubeGrid.mem_sites_cubeOf x) hz).trans
        (by rw [Scales.grid_side, hs])
    rw [hY]
    refine CubeGrid.mem_unionSites.2 (CubeGrid.mem_deepCubes.2 ⟨fun z hz' ↦ ?_, fun y hy z hz' ↦ ?_⟩)
    · by_contra h
      have h₁ := hx z h
      have h₂ := hz z hz'
      omega
    · have h₁ := hx y (mem_compl.1 hy)
      have h₂ := hz z hz'
      have h₃ := Blocks.dinf_triangle x z y
      rw [Blocks.dinf_comm z y] at h₃
      omega
  have hSd : ∀ x ∈ ℓ.thirdSurfaceSites P.toOperationParams X 2, ∀ y ∉ Y,
      σ ≤ 4 * Blocks.dinf x y := fun x hx y hy ↦ by
    obtain ⟨-, hx⟩ := mem_filter.1 hx
    rw [← hσ, ← hZ] at hx
    by_cases hyZ : y ∈ Z
    · have hy' := mt (fun h ↦ hSY h) hy
      rw [thirdSurfaceSites, mem_filter, not_and, ← hσ, ← hZ] at hy'
      obtain ⟨z, hz, hyz⟩ : ∃ z ∉ Z, 4 * Blocks.dinf y z < σ := by simpa using hy' hyZ
      have h₁ := hx z hz
      have h₂ := Blocks.dinf_triangle x y z
      omega
    · have := hx y hyZ
      omega
  have hYΩ : ∀ x ∈ Y, x ∈ (ℓ.boxHalfSeq P X 𝔫).Ω (P.oldOrder n) := fun x hx ↦ by
    have hxZ := mem_sdiff.1 (hZ ▸ hYZ hx)
    refine (hsm.hasOldLayers_boxHalfSeq hL 𝔫).mem x (mem_filter.2 ⟨hxZ.1, fun y hy ↦ ?_⟩)
      fun h ↦ hxZ.2 (oldNbhd_mono (by norm_num) h)
    exact hσ ▸ hYd x hx y fun h ↦ hy (mem_sdiff.1 (hZ ▸ h)).1
  have hYe : Disjoint Y ((ℓ.boxHalfSeq P X 𝔫).Ω (P.oldOrder n + 1)) := by
    rw [boxHalfSeq_Ω_succ_oldOrder]
    exact disjoint_empty_right _
  have hg : 𝔫.cubeTest.eMc + 1 ≤ C.mT + C.k := by omega
  -- the comparison with the trivial field
  obtain ⟨H, hH, w, hEq, hbd⟩ := hmain rfl (by omega) hfit (hS.boxHalfSupport hsm) P.aStar_pos.le haS
    hbox.1 (M₁ := 𝔫.cubeTest.M₁) 𝔫.cubeTest.heMc le_rfl le_rfl hhk (Y := Y) (hg := hg)
    hS.cubeTest_M₁_pos 𝔫.M₁_le hfit.2 hS.R₂_mul_M₁_le
    (hϱ.trans (by exact_mod_cast Nat.le_mul_of_pos_left _ (by norm_num : 0 < 27)))
    (hZu _ _ (by omega) Y hYu) (hZu _ _ (by omega) Y hYu) hYe (fun x hx _ ↦ hYΩ x hx)
    (fun j hj b _ hb ↦ boxHalfData_of_notMem hj fun h ↦ by
      have hb' := Scales.mem_bondsWithin.1 hb
      have h₁ := (mem_sdiff.1 (hZ ▸ hYZ (mem_inter.1 hb'.1).1)).2
      have h₂ := (mem_sdiff.1 (hZ ▸ hYZ (mem_inter.1 hb'.2).1)).2
      exact (Scales.mem_bondsMeeting.1 h).elim h₁ h₂)
  -- the configuration `U_{h,1/2}`
  have hU₀ : ℓ.boxHalfMinimiser P X 𝔫 V = axialMinimiser hr (ℓ.boxHalfSeq P X 𝔫)
      (ℓ.boxHalfSites P X) hG (TransportRule.mean C.toScales hr hG) K.a₀v K.a₁v
        (ℓ.boxHalfData P X V) := by
    have h := congrFun ((hS.boxHalfMinimal hsm).measurableAxialMinimiser_eq 𝔫.𝔱)
      (ℓ.boxHalfData P X V)
    rw [hS.a₀v_eq, hS.a₁v_eq, h𝔱] at h
    rw [Label.boxHalfMinimiser, hS.a₀v_eq, hS.a₁v_eq, h𝔱]
    exact h
  rw [hU₀]
  refine ⟨H, hH, w, ?_, fun x hx ↦ ?_⟩
  · have hsub : ℓ.thirdSurfaceSites P.toOperationParams X 4 ∩ ℓ.supportPlus ⊆
        Y ∩ ℓ.boxHalfSites P X := fun x hx ↦ by
      have h := mem_inter.1 hx
      exact mem_inter.2 ⟨hSY h.1, mem_inter.2 ⟨(mem_sdiff.1 (hZ ▸ hYZ (hSY h.1))).1, h.2⟩⟩
    exact funext fun b ↦ congrFun hEq ⟨b.1, bondsIn_mono hsub b.2⟩
  · have hd := hSd x hx
    have hxY : x ∈ Y := by
      by_contra h
      have := hd x h
      rw [Blocks.dinf_self] at this
      omega
    -- the site is in the layer `h`
    have hsc : P.oldOrder n = ((ℓ.boxHalfSeq P X 𝔫).localisedSeq 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ Y
        𝔫.cubeTest.heMc le_rfl le_rfl (P.oldOrder n) hhk).toDomSeq.sc x := by
      refine (DomainSeq.mem_sdiff_iff_eq_sc _).1 (mem_sdiff.2 ⟨mem_inter.2 ⟨hYΩ x hxY, ?_⟩, ?_⟩)
      · rw [minimalSeq_Ω_of_le le_rfl]
        refine subset_minimalDomain_of_distGE_two_mul (A := {x}) 𝔫.M₁_le (by
          change 𝔫.cubeTest.eMc + _ ≤ C.mT + C.k
          omega) (fun y hy z hz ↦ ?_) (mem_singleton_self x)
        rw [mem_singleton.1 hz, Blocks.dinf_comm]
        have h₁ := hd y (mem_compl.1 hy)
        obtain ⟨h, hh'⟩ := Nat.exists_eq_add_of_le' hsm.isActive.one_le_oldOrder
        rw [hh'] at ht
        rw [hh', Nat.add_sub_cancel]
        obtain ⟨t', ht'⟩ : ∃ t', t' = C.L ^ 𝔫.cubeTest.eMc * C.L ^ h := ⟨_, rfl⟩
        have h₂ : t = C.L * t' := by
          rw [ht, ht']
          ring
        have h₃ : 1 ≤ t' := ht' ▸ Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
        rw [mul_assoc (2 * (27 + C.L)), ← ht']
        have h₄ : 2 * (27 + C.L) * t' + t' ≤ 4 * (C.L * t') := by
          have := Nat.mul_le_mul_right t' (show 2 * (27 + C.L) + 1 ≤ 4 * C.L by omega)
          rw [add_mul, one_mul, mul_assoc 4] at this
          exact this
        omega
      · rw [DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self _)]
        exact notMem_empty x
    have hLn : (0 : ℝ) < (C.L : ℝ) ^ P.oldOrder n := pow_pos (Nat.cast_pos.2 C.L_pos) _
    have h := hbd x (C.L * C.M * C.R (P.oldOrder n + 1) / 8) fun y hy ↦ by
      have h₁ : (σ : ℝ) ≤ 4 * Blocks.dinf x y := by exact_mod_cast hd y hy
      have h₂ : (σ : ℝ) = C.L * C.M * C.R (P.oldOrder n + 1) * (C.L : ℝ) ^ P.oldOrder n := by
        rw [hσ]
        push_cast
        ring
      have h₃ : (21952 : ℝ) * t ≤ σ := by exact_mod_cast htσ
      have h₄ : (t : ℝ) = (C.L : ℝ) ^ 𝔫.cubeTest.eMc * (C.L : ℝ) ^ P.oldOrder n := by
        rw [ht]
        push_cast
        rfl
      have h₅ : (C.L : ℝ) ^ P.oldOrder n ≤ t := by exact_mod_cast hLt
      have h₆ : (C.L * C.M * C.R (P.oldOrder n + 1) / 8 +
          (4 * (C.L : ℝ) ^ 𝔫.cubeTest.eMc + 3)) * (C.L : ℝ) ^ P.oldOrder n =
          σ / 8 + 4 * t + 3 * (C.L : ℝ) ^ P.oldOrder n := by
        rw [h₂, h₄]
        ring
      have h₇ : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      refine h₆.trans_le ?_
      linarith only [h₁, h₃, h₅, h₇]
    rw [← hsc, show Q.δ₂ / 2 * (C.L * C.M * C.R (P.oldOrder n + 1) / 8 : ℝ) =
      Q.δ₂ / 16 * (C.L * C.M * C.R (P.oldOrder n + 1)) by ring] at h
    exact h

end CoreLean.WilsonLoop

end
