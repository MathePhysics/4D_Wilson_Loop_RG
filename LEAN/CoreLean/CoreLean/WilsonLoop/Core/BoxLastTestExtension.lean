module

public import CoreLean.WilsonLoop.Core.BoxBackgroundExtension
public import CoreLean.WilsonLoop.Core.BoxExtension
public import CoreLean.WilsonLoop.Core.FreeDataRegion
public import CoreLean.WilsonLoop.Core.FreeHessianBase
public import CoreLean.WilsonLoop.Core.FreeMinimiserRegular

/-!
# A regular field outside the box has a regular extension

Core (`BALABAN_CORE.tex`), `lem:box-extension`. Let `X` be small and old and `Λ` its box. If the plaquettes of `V_n` with their corners in `X \ Λ` are at most `η`, then `V_n` has an
extension into `Λ` with plaquettes in `X` of at most `C_Λ η`, `C_Λ = 15 √N (100 M + 2)²`; and if `C_Λ η ≤ a^v_1` and `B₃ C_Λ η ≤ ε_n`, the test of the box is at most `ε_n`, so that `χ_{n,Λ} = 1`.

* `CubeSystem.IsFreeDataRegion.exists_outer_box`: the box of the points of `Λ` enlarged by one point on each side lies in `Z` and is shorter than the torus.
* `CubeSystem.IsFreeDataRegion.exists_extension_plaqSmallOn`: the extension.
* `MinimiserConstants.IsMinimalOrbit.boxTestFactor_eq_one`: `lem:box-extension`.
-/

@[expose] public section

open Finset
open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

namespace CubeSystem.IsFreeDataRegion

variable {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k} {Z Λ : Finset (Site C.size)}

/-- **The box of the points of `Λ` and the box one point larger on each side** (Core, the proof of `lem:box-extension`, `Λ_X` and `P`): the larger box lies in `Z`, since `Λ` has the
distance `M a_n` from the complement of `Z`, and its sides are shorter than the torus, since otherwise a line of cells would lie in `Z`, which does not wrap around the torus. -/
theorem exists_outer_box (h : C.IsFreeDataRegion n hn Z Λ) :
    ∃ (x₁ : Site (C.cellNum n)) (ℓv : Fin 4 → ℕ), (∀ μ, 0 < ℓv μ) ∧ (∀ μ, ℓv μ + 2 < C.cellNum n) ∧ (∀ μ, ℓv μ ≤ 100 * C.M) ∧
      (C.cells n hn).pointsIn Λ = Cubes.box (pt x₁ fun _ ↦ 1) ℓv ∧ Cubes.box x₁ (fun μ ↦ ℓv μ + 2) ⊆ (C.cells n hn).pointsIn Z := by
  obtain ⟨x₀, ℓv, -, hM, hΛ⟩ := h.exists_pointsIn_eq_box_le
  have hM0 : 0 < C.M := pow_pos C.L_pos _
  have hc : (C.cells n hn).side ∣ (C.pi n hn).side := C.cells_side_dvd_pi hn
  have hU : (C.cells n hn).IsUnion Λ := h.isUnion_box.of_dvd hc
  have hUZ : (C.cells n hn).IsUnion Z := h.isUnion.of_dvd (hc.trans (C.pi_side_dvd_r hn))
  -- `Λ` has points of `T^{(n)}`, so its sides are positive
  obtain ⟨x, hx⟩ := h.nonempty
  have hx' : (C.cells n hn).cubeOf x ∈ Cubes.box x₀ ℓv := hΛ ▸ CubeGrid.mem_pointsIn.2 ((hU.mem_iff_centre x).1 hx)
  have hpos : ∀ μ, 0 < ℓv μ := fun μ ↦ (Nat.zero_le _).trans_lt (mem_box_iff_val.1 hx' μ)
  let x₁ : Site (C.cellNum n) := fun μ ↦ x₀ μ - 1
  have hx₁ : pt x₁ (fun _ ↦ 1) = x₀ := funext fun μ ↦ by simp [pt, x₁]
  -- the larger box lies in `Z`
  have hsub : Cubes.box x₁ (fun μ ↦ ℓv μ + 2) ⊆ (C.cells n hn).pointsIn Z := by
    intro y hy
    have hy' := mem_box_iff_val.1 hy
    set v : Fin 4 → ℕ := fun μ ↦ (y μ - x₁ μ).val with hv
    have hyv : ∀ μ, y μ = x₀ μ - 1 + (v μ : ZMod (C.cellNum n)) := fun μ ↦ by simp [hv, x₁]
    let w : Fin 4 → ℕ := fun μ ↦ min (v μ - 1) (ℓv μ - 1)
    let z : Site (C.cellNum n) := fun μ ↦ x₀ μ + (w μ : ZMod (C.cellNum n))
    have hz : z ∈ Cubes.box x₀ ℓv := mem_box_iff_val.2 fun μ ↦ by
      have h1 : (z μ - x₀ μ).val ≤ w μ := by
        rw [show z μ - x₀ μ = (w μ : ZMod (C.cellNum n)) by simp [z], ZMod.val_natCast]
        exact Nat.mod_le _ _
      have h2 : w μ ≤ ℓv μ - 1 := min_le_right _ _
      have := hpos μ
      omega
    have hd : Blocks.dinf y z ≤ 1 := Blocks.dinf_le_iff.2 fun μ ↦ by
      have h1 : y μ - z μ = (((v μ : ℤ) - 1 - w μ : ℤ) : ZMod (C.cellNum n)) := by
        rw [hyv]
        push_cast
        ring
      rw [h1]
      refine (Blocks.cd_intCast_le _).trans ?_
      have h2 : v μ < ℓv μ + 2 := hy' μ
      have h3 := hpos μ
      change ((v μ : ℤ) - 1 - ((min (v μ - 1) (ℓv μ - 1) : ℕ) : ℤ)).natAbs ≤ 1
      omega
    have hzΛ : (C.cells n hn).centre z ∈ Λ := CubeGrid.mem_pointsIn.1 (hΛ ▸ hz)
    refine CubeGrid.mem_pointsIn.2 (h.distGE.symm.mem_of_dinf_le (Nat.mul_pos hM0 (pow_pos C.L_pos _)) hzΛ ?_)
    rw [Scales.dinf_centre_cells hn]
    calc C.L ^ n * Blocks.dinf y z ≤ C.L ^ n * C.M := Nat.mul_le_mul_left _ (hd.trans hM0)
      _ = C.M * C.L ^ n := Nat.mul_comm _ _
  -- a side as long as the torus would give a line in `Z`
  refine ⟨x₁, ℓv, hpos, fun μ ↦ ?_, hM, by rw [hx₁, hΛ], hsub⟩
  by_contra hμ
  obtain ⟨u, hu⟩ := h.inShortBox.exists_forall_ne μ
  let y : Site (C.cellNum n) := Function.update x₁ μ (blockIdx (C.cells n hn).side (C.cells n hn).num u)
  have hy : y ∈ Cubes.box x₁ (fun μ ↦ ℓv μ + 2) := mem_box_iff_val.2 fun ν ↦ by
    by_cases hν : ν = μ
    · subst hν
      exact (ZMod.val_lt _).trans_le (not_lt.1 hμ)
    · simp [y, Function.update_of_ne hν]
  obtain ⟨x, hx, hxu⟩ := CubeGrid.exists_mem_unionSites_apply_eq (g := C.cells n hn) (Y := ({y} : Finset (C.cells n hn).Idx)) (mem_singleton_self y) (μ := μ) (v := u) (by simp [y])
  refine hu x ?_ hxu
  have hx1 : (C.cells n hn).cubeOf x = y := mem_singleton.1 (CubeGrid.mem_unionSites.1 hx)
  rw [hUZ.mem_iff_centre, hx1]
  exact CubeGrid.mem_pointsIn.1 (hsub hy)

/-- **The extension into the box** (Core, `lem:box-extension`, the first assertion): a gauge field whose plaquettes with their corners in `Z \ Λ` are at most `η` has an extension into `Λ` whose
plaquettes in `Z` are at most `15 √N (100 M + 2)² η`. -/
theorem exists_extension_plaqSmallOn (h : C.IsFreeDataRegion n hn Z Λ) (V : GField G (C.cellNum n)) {η : ℝ} (hη : 0 ≤ η) (hV : C.PlaqSmallOn n hn (Z \ Λ) η V) :
    ∃ Ve ∈ GField.extensions (C.bondsMeeting n hn Λ) V, C.PlaqSmallOn n hn Z (15 * Real.sqrt N * (100 * C.M + 2) ^ 2 * η) Ve := by
  obtain ⟨x₁, ℓv, hpos, hlt, hM, hΛ, hsub⟩ := h.exists_outer_box
  obtain ⟨Ve, he, hVe⟩ := LatticePath.exists_extension_plaqDev_le (x₀ := x₁) (ℓv := fun μ ↦ ℓv μ + 2) (r := fun _ ↦ 1) (s := ℓv) (NeZero.pos N) (fun _ ↦ one_pos) hpos
    (fun μ ↦ by omega) hlt (K := 100 * C.M + 2) (fun μ ↦ Nat.add_le_add_right (hM μ) 2) V hη fun p hp ↦ by
      refine plaqDev_le_of_forall_mem_plaquettesIn hη hV (hp.trans fun y hy ↦ ?_)
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hy
      exact CubeGrid.mem_pointsIn.2 (mem_sdiff.2 ⟨CubeGrid.mem_pointsIn.1 (hsub h1), fun h3 ↦ h2 (hΛ ▸ CubeGrid.mem_pointsIn.2 h3)⟩)
  have hext : Ve ∈ GField.extensions (C.bondsMeeting n hn Λ) V := fun b hb ↦ by
    rw [Scales.mem_bondsMeeting, not_or] at hb
    exact he b.1 b.2 (fun h1 ↦ hb.1 (CubeGrid.mem_pointsIn.1 (hΛ ▸ h1))) (fun h1 ↦ hb.2 (CubeGrid.mem_pointsIn.1 (hΛ ▸ h1)))
  refine ⟨Ve, hext, fun p hp ↦ ?_⟩
  obtain ⟨hpo, hpZ⟩ := mem_plaquettesIn.1 hp
  by_cases hd : Disjoint (plaqCorners p.1 p.2.1 p.2.2) (Cubes.box (pt x₁ fun _ ↦ 1) ℓv)
  · -- a plaquette without a corner in the box is one of `V`
    have hd' : Disjoint (DomainSeq.plaqCornerSites n hn p) Λ := by
      refine disjoint_left.2 fun x hx hxΛ ↦ ?_
      have h1 : ∀ y ∈ plaqCorners p.1 p.2.1 p.2.2, (C.cells n hn).centre y ∉ Λ := fun y hy h2 ↦ disjoint_left.1 hd hy (hΛ ▸ CubeGrid.mem_pointsIn.2 h2)
      simp only [plaqCorners, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq] at h1
      simp only [DomainSeq.plaqCornerSites, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact h1.1 hxΛ
      · exact h1.2.1 hxΛ
      · exact h1.2.2.1 hxΛ
      · exact h1.2.2.2 hxΛ
    rw [plaqDev_eq_of_mem_extensions hext hd']
    refine (hV p (mem_plaquettesIn.2 ⟨hpo, fun y hy ↦ ?_⟩)).trans (le_mul_of_one_le_left hη ?_)
    · exact CubeGrid.mem_pointsIn.2 (mem_sdiff.2 ⟨CubeGrid.mem_pointsIn.1 (hpZ hy), fun h3 ↦ disjoint_left.1 hd hy (hΛ ▸ CubeGrid.mem_pointsIn.2 h3)⟩)
    · have h1 : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)
      have h2 : (1 : ℝ) ≤ (100 * C.M + 2) ^ 2 := one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) C.M])
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) h1) h2
  · exact_mod_cast hVe p hd

end CubeSystem.IsFreeDataRegion

variable [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ}

/-- **A regular field outside the box has a regular extension** (Core, `lem:box-extension`). Let `X` be small and old, `Λ` its box, and `V_n` a gauge field whose plaquettes with their corners
in `X \ Λ` are at most `η`. With `C_Λ = 15 √N (100 M + 2)²`, `C_Λ η ≤ a^v_1`, and `B₃ C_Λ η ≤ ε_n`, the test of the box `f_{n,Λ}(V_n)` is at most `ε_n`, and `χ_{n,Λ}(V_n) = 1`. The proof: the
data of the extension are regular, so `U_{n,X}(V^e) ∈ 𝔘_X(B₃ C_Λ η)` by `thm:minimiser`(i), and `X \ Ω_n` lies in the top domain of the minimal sequence of `X`
(`Label.IsSmallOld.sdiff_Ω_subset_minimalSeq_Ω`). -/
theorem MinimiserConstants.IsMinimalOrbit.boxTestFactor_eq_one {K : MinimiserConstants G r L} (hK : K.IsMinimalOrbit hr hG) {eMc : ℕ} (hMc : K.R₂ * K.M₁ ≤ L ^ eMc) {C : CubeSystem}
    (hL : C.L = L) {heMc : eMc ≤ C.mT} (hM₂ : eMc ≤ C.eM₂) (𝔱 : TransportRule G C.toScales) {n : ℕ} {ℓ : Label C n} {Q : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld Q X) (hR : 3 ≤ C.R n) {V : GField G (C.cellNum n)} {η : ℝ} (hη : 0 ≤ η)
    (hV : C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X \ ℓ.treatedBox Q X) η V) (ha : 15 * Real.sqrt N * (100 * C.M + 2) ^ 2 * η ≤ K.a₁v) {εn : ℝ} (hε : 0 < εn)
    (hB : K.B₃ * (15 * Real.sqrt N * (100 * C.M + 2) ^ 2 * η) ≤ εn) {κ : ℝ} (hκ : 0 < κ) :
    (K.cubeTestParams hr hG C eMc heMc).boxTest 𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox Q X) ((C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω n) V ≤ ENNReal.ofReal εn ∧
      (K.cubeTestParams hr hG C eMc heMc).boxTestFactor 𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox Q X) κ εn ((C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω n) V = 1 := by
  set Z := (C.pi n ℓ.ord_le).unionSites X
  set P := K.cubeTestParams hr hG C eMc heMc
  set α := 15 * Real.sqrt N * (100 * C.M + 2) ^ 2 * η with hα
  have hα0 : 0 ≤ α := by positivity
  have hfree := hX.isFreeDataRegion
  obtain ⟨Ve, he, hVe⟩ := hfree.exists_extension_plaqSmallOn V hη hV
  have hMc' : K.R₂ * K.M₁ ≤ C.L ^ eMc := hL ▸ hMc
  have hπ : (C.pi n ℓ.ord_le).IsUnion Z := CubeGrid.isUnion_unionSites X
  have H : MinimalOrbit hr (P.freeSeq n ℓ.ord_le Z) Z hG K.a₀v K.a₁v K.B₃ := hK.minimalOrbit_freeSeq hL hMc' hM₂ hπ
  have hcells : (C.cells n ℓ.ord_le).IsUnion Z := hπ.of_dvd (C.cells_side_dvd_pi ℓ.ord_le)
  have HU : (P.freeSeq n ℓ.ord_le Z).MinimiserUniquenessHyp hr Z hG K.a₀v K.a₁v K.B₃ := by
    subst hL
    have hf := K.fits_freeSeq (hr := hr) (hG := hG) (heMc := heMc) (hn := ℓ.ord_le) (Z := Z) rfl hMc'
    exact (hK.minimiserHyp hf (P.freeSeqSupport (heM₁ := DomainSeq.FitsBlock.eM₁_le_add hf) K.R₂_pos (pow_pos C.L_pos _) hMc' hM₂ hπ)).toMinimiserUniquenessHyp
  have hdef : P.IsFreeDefined 𝔱 n ℓ.ord_le Z Ve := hfree.isFreeDefined_of_plaqSmallOn HU hVe ha
  have hmem := CubeTestParams.freeMinimiser_mem_regularFields H K.B₃_nonneg K.a₁v_pos.le hdef hVe hα0 hcells
  have hM₁ : K.M₁ ≤ C.L ^ eMc := (Nat.le_mul_of_pos_left _ K.R₂_pos).trans hMc'
  have hΩ := hX.sdiff_Ω_subset_minimalSeq_Ω (heMc := heMc) hM₁ hM₂ hR
  have hval : C.plaqTestValue n (Z \ ℓ.Ω n) (P.freeMinimiser 𝔱 n ℓ.ord_le Z Ve) ≤ ENNReal.ofReal (K.B₃ * α) :=
    C.plaqTestValue_le_of_forall_plaqDev_extend_le n sdiff_subset (mul_nonneg K.B₃_nonneg hα0) 1 fun x ν ρ hx ↦
      plaqDev_extend_le_of_mem_regularFields _ hG (mul_nonneg K.B₃_nonneg hα0) hmem 1 ℓ.ord_le (hx.trans (subset_inter sdiff_subset hΩ))
  have hbox := (CubeTestParams.boxTest_le he hdef).trans (hval.trans (ENNReal.ofReal_le_ofReal hB))
  refine ⟨hbox, softChi_eq_one hκ (ENNReal.div_le_of_le_mul ?_)⟩
  rw [one_mul]
  exact hbox.trans (ENNReal.ofReal_le_ofReal (by linarith only [hε]))

end CoreLean.WilsonLoop
