module

public import CoreLean.WilsonLoop.Core.BoxFieldSize
public import CoreLean.WilsonLoop.Core.BoxBaseComparison
public import CoreLean.WilsonLoop.Core.LargeFieldFactors
public import CoreLean.WilsonLoop.Core.StageTestAction

/-!
# The action of a configuration at a large field on the inner bonds of the box

Let the averages of a configuration `U` agree with those of the reference field on the tree of the box. If they are far from them on a bond of a layer of the first four scales of the box, then an
average of `U` of such an order has a large plaquette, and `U` has action outside the old region (Core, the proof of `lem:box-test-action`, step (3), with `lem:coarse-plaquette-action`).

* `Label.IsSmallOld.exists_dev_box_le_action`: the size of the distance on `𝐁₀`, and its bound by the action on the inner bonds.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open LatticePath Blocks

variable {N : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier]

namespace Label.IsSmallOld

/-- **The sites of the cells of the layers near the box** (Core, the regions `Π_q`): the cells of the scale `i` at the points of the shell of the layer `i`, at the outermost points of the next box, and
near the surface of the box, lie next to the box and outside the box of the layer `h`. -/
theorem mem_boxNbhd_and_notMem_boxQ {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    {i : ℕ} (hi : i ≤ C.k) (hhi : P.oldOrder n ≤ i) (hin : i ≤ n) {x : Site C.size}
    (hx : (C.cells i hi).cubeOf x ∈ C.toScales.pointsAt i hi (ℓ.boxQ P.toOperationParams X (i + 1)) \ C.toScales.pointsAt i hi (ℓ.boxQ P.toOperationParams X i) ∨
      (P.oldOrder n < i ∧ (C.cells i hi).cubeOf x ∈ boxOuter (C.toScales.pointsAt i hi (ℓ.boxQ P.toOperationParams X (i + 1))) (C.toScales.pointsAt i hi (ℓ.boxQ P.toOperationParams X i))) ∨
      (i = n ∧ (C.cells i hi).cubeOf x ∈ surfaceNbhd (C.toScales.pointsAt i hi (ℓ.boxQ P.toOperationParams X (i + 1))))) :
    x ∈ ℓ.boxNbhd P.toOperationParams X (3 * C.L ^ n) ∧ x ∉ ℓ.boxQ P.toOperationParams X (P.oldOrder n) := by
  have H : C.toScales.IsLayerBoxes (P.oldOrder n) n (ℓ.boxQ P.toOperationParams X) := hX.isLayerBoxes_boxShell hL
  have hhn := hX.oldOrder_add_one_lt
  have hin2 := H.isUnion_inner i hhi hin hi
  have hout2 := H.isUnion_outer hhi hin hi
  have hLi : 0 < C.L ^ i := pow_pos C.L_pos i
  have hcen : dinf x ((C.cells i hi).centre ((C.cells i hi).cubeOf x)) ≤ C.L ^ i := by
    have h1 : (C.cells i hi).side = C.L ^ i := rfl
    have h2 := (C.cells i hi).dinf_centre_cubeOf_le x
    omega
  have hbox : x ∈ ℓ.boxQ P.toOperationParams X (i + 1) → x ∈ ℓ.boxNbhd P.toOperationParams X (3 * C.L ^ n) := fun h => treatedBox_subset_boxNbhd (hX.boxQ_subset_treatedBox _ h)
  have hsub : ℓ.boxQ P.toOperationParams X (P.oldOrder n) ⊆ ℓ.boxQ P.toOperationParams X i := hX.boxQ_mono hhi
  rcases hx with hx | ⟨hhi', hx⟩ | ⟨rfl, hx⟩
  · obtain ⟨h1, h2⟩ := mem_sdiff.1 hx
    exact ⟨hbox ((hout2.mem_iff_centre x).2 (Scales.mem_pointsAt.1 h1)), fun h => h2 (Scales.mem_pointsAt.2 ((hin2.mem_iff_centre x).1 (hsub h)))⟩
  · obtain ⟨h1, y', hy', hy'Q⟩ := mem_boxOuter.1 hx
    rw [Scales.mem_pointsAt] at hy'Q
    refine ⟨hbox ((hout2.mem_iff_centre x).2 (Scales.mem_pointsAt.1 h1)), fun h => ?_⟩
    have hd : dinf x ((C.cells i hi).centre y') ≤ 2 * C.L ^ i := by
      have h2 := C.toScales.dinf_centre_cells hi ((C.cells i hi).cubeOf x) y'
      have h3 := Nat.mul_le_mul_left (C.L ^ i) ((dinf_comm _ _).trans_le hy')
      have h4 := dinf_triangle x ((C.cells i hi).centre ((C.cells i hi).cubeOf x)) ((C.cells i hi).centre y')
      omega
    have hsep : DistGE (2 * C.L ^ i) (ℓ.boxQ P.toOperationParams X (P.oldOrder n)) (ℓ.boxQ P.toOperationParams X (P.oldOrder n + 1))ᶜ ∨ P.oldOrder n + 1 < i := by
      rcases (Nat.succ_le_of_lt hhi').eq_or_lt with h2 | h2
      · left
        have h3 := distGE_oldNbhd (ℓ := ℓ) (X := X) (j := P.oldOrder n) (by omega) 1 2
        have h4 : ℓ.boxQ P.toOperationParams X (P.oldOrder n + 1) = ℓ.oldNbhd X (P.oldOrder n) 3 := by
          rw [show ℓ.boxQ P.toOperationParams X (P.oldOrder n + 1) = ℓ.reducedRegion P.toOperationParams X (P.oldOrder n + 1) from
            boxShell_succ_sub_eq_reducedRegion (Nat.lt_succ_self _) hhn.le, hX.reducedRegion_oldOrder_add_one]
        rw [hX.boxQ_oldOrder, h4]
        refine h3.mono ?_ Subset.rfl Subset.rfl
        have h5 : 1 ≤ C.M * C.R (P.oldOrder n + 1) := Nat.mul_pos (Nat.one_le_pow _ _ C.L_pos) (Nat.one_le_pow _ _ C.L_pos)
        rw [← h2]
        exact Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ h5)
      · exact Or.inr h2
    rcases hsep with hsep | h2
    · by_cases h3 : (C.cells i hi).centre y' ∈ ℓ.boxQ P.toOperationParams X (P.oldOrder n + 1)
      · exact hy'Q (hX.boxQ_mono hhi' h3)
      · have := hsep x h _ (mem_compl.2 h3)
        omega
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have h3 := hX.distGE_reducedRegion_succ hL (show P.oldOrder n < j by omega) (by omega)
      rw [← boxShell_succ_sub_eq_reducedRegion (show P.oldOrder n < j by omega) (by omega), ← boxShell_succ_sub_eq_reducedRegion (by omega) hin] at h3
      have h4 := h3 x (hX.boxQ_mono (show P.oldOrder n ≤ j by omega) h) _ (mem_compl.2 hy'Q)
      have h5 : C.L ≤ C.M := (Nat.le_self_pow (by norm_num) _).trans (Nat.pow_le_pow_right C.L_pos (by have := C.eM₂_add_two_le; omega) : C.L ^ 2 ≤ C.M)
      have h6 := Nat.mul_le_mul_right (C.L ^ j) h5
      have h7 : 27 * C.M * C.L ^ j = 27 * (C.M * C.L ^ j) := by ring
      rw [pow_succ'] at hd
      rw [h7] at h4
      omega
  · refine ⟨?_, fun h => H.notMem_inner_of_mem_surfaceNbhd hx (Scales.mem_pointsAt.2 ((hin2.mem_iff_centre x).1 (hsub h)))⟩
    obtain ⟨⟨y', hy', hd⟩, -⟩ := mem_surfaceNbhd.1 hx
    rw [Scales.mem_pointsAt] at hy'
    refine mem_boxNbhd.2 ⟨_, hX.boxQ_subset_treatedBox _ hy', ?_⟩
    have h2 := C.toScales.dinf_centre_cells hi y' ((C.cells i hi).cubeOf x)
    have h3 := Nat.mul_le_mul_left (C.L ^ i) hd
    have h4 := dinf_triangle ((C.cells i hi).centre y') ((C.cells i hi).centre ((C.cells i hi).cubeOf x)) x
    rw [dinf_comm] at hcen
    omega

/-- **The distance on the bonds of the box, and the action** (Core, `lem:box-test-action`, steps (1) and (3)): let the averages of `U` and `F` agree on the tree `T^r_0`, and near the box on the bonds of the
layer `n` with no end in it. Let the plaquettes of `U` next to the box and outside the box of the layer `h` be at most `β(a₀/a_h)²`, and those of `F` next to the box at most `α(a₀/a_n)²`. Then on `𝐁₀` the averages
are within `C₀K³(L^{2N}β + α)`, and on the bonds in the box of the layers up to `h + 3` the square of the distance is at most `C₀K⁴(A(χ_{X∖Z}, U) + (L^{2N}β)⁴ + (αL^{-2N})²)`. -/
theorem exists_dev_box_le_action {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) (hL0 : 0 < L) :
    ∃ c C₀ : ℝ, 0 < c ∧ 0 < C₀ ∧ ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
      (R : SignedPerm (Fin 4)) {K : ℕ}, 1 ≤ K →
      (∀ i (hi : i ≤ C.k), P.oldOrder n ≤ i → i ≤ n →
        SidesLE K ((C.toScales.pointsAt i hi (ℓ.boxQ P.toOperationParams X (i + 1))).image (LatticeSymm.ofSignedPerm R : LatticeSymm (C.cellNum i)).site)) →
      ∀ {U F : GField G C.size},
      (∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.boxTree P.toOperationParams X R i hi, fieldAverage C.toScales hr i hi U b.1 b.2 = fieldAverage C.toScales hr i hi F b.1 b.2) →
      (∀ b ∈ bondsIn (surfaceNbhd (C.toScales.pointsAt n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X))), b.2 ∉ C.toScales.pointsAt n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X) →
        b.2 + unit _ b.1 ∉ C.toScales.pointsAt n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X) → fieldAverage C.toScales hr n ℓ.ord_le U b.1 b.2 = fieldAverage C.toScales hr n ℓ.ord_le F b.1 b.2) →
      ∀ {α β : ℝ}, 0 ≤ α → 0 ≤ β → α ≤ c → (C.L : ℝ) ^ (2 * P.depth) * β ≤ c →
      (∀ p : Site C.size × Fin 4 × Fin 4, (∀ x ∈ plaqCorners p.1 p.2.1 p.2.2, x ∈ ℓ.boxNbhd P.toOperationParams X (3 * C.L ^ n) ∧ x ∉ ℓ.boxQ P.toOperationParams X (P.oldOrder n)) →
        (plaqDev U p : ℝ) ≤ β * (C.spacing 0 / C.spacing (P.oldOrder n)) ^ 2) →
      (∀ p : Site C.size × Fin 4 × Fin 4, (∀ x ∈ plaqCorners p.1 p.2.1 p.2.2, x ∈ ℓ.boxNbhd P.toOperationParams X (3 * C.L ^ n)) → (plaqDev F p : ℝ) ≤ α * (C.spacing 0 / C.spacing n) ^ 2) →
      ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi,
        dev (fieldAverage C.toScales hr i hi U b.1 b.2 * (fieldAverage C.toScales hr i hi F b.1 b.2)⁻¹) ≤ C₀ * K ^ 3 * ((C.L : ℝ) ^ (2 * P.depth) * β + α) ∧
        (i ≤ P.oldOrder n + 3 → (C.cells i hi).centre b.2 ∈ ℓ.treatedBox P.toOperationParams X → (C.cells i hi).centre (b.2 + unit _ b.1) ∈ ℓ.treatedBox P.toOperationParams X →
          dev (fieldAverage C.toScales hr i hi U b.1 b.2 * (fieldAverage C.toScales hr i hi F b.1 b.2)⁻¹) ^ 2 ≤ C₀ * K ^ 4 *
            (regionAction (fun _ ↦ 1) (plaquettesIn ((C.pi n ℓ.ord_le).unionSites X) \ plaquettesIn (ℓ.Z (P.oldOrder n) ∩ (C.pi n ℓ.ord_le).unionSites X)) U.toConfig +
              ((C.L : ℝ) ^ (2 * P.depth) * β) ^ 4 + (α * (C.L : ℝ)⁻¹ ^ (2 * P.depth)) ^ 2)) := by
  obtain ⟨c, C₀, hc, hC₀, hdev⟩ := exists_dev_boxBonds_le (N := N) hr hG L
  have hreg0 : 0 < regAvgSmallConst G r L := regAvgSmallConst_pos _ hr.pos hL0
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL0
  set CA : ℝ := 81 * (2 ^ 27 * N) ^ 2 with hCA
  have hCA0 : 0 ≤ CA := by positivity
  refine ⟨min (c / 2) (regAvgSmallConst G r L / 2), 8 * C₀ + C₀ ^ 2 * (64 + 32 * CA + 32 * (L : ℝ) ^ 12), by positivity, by positivity, ?_⟩
  intro C hCL n ℓ P X hX hL R K hK1 hK U F hT hout α β hα hβ hαc hβc hU hF
  subst hCL
  obtain ⟨hα1, hα2⟩ := le_min_iff.1 hαc
  obtain ⟨hβ1, hβ2⟩ := le_min_iff.1 hβc
  have hLN := hX.oldOrder_add_depth
  have hhn := hX.oldOrder_add_one_lt
  have hL1 : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have hK1r : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  set β' := (C.L : ℝ) ^ (2 * P.depth) * β with hβ'
  have hβ'0 : 0 ≤ β' := by positivity
  set A := regionAction (fun _ ↦ 1) (plaquettesIn ((C.pi n ℓ.ord_le).unionSites X) \ plaquettesIn (ℓ.Z (P.oldOrder n) ∩ (C.pi n ℓ.ord_le).unionSites X)) U.toConfig with hA
  have hA0 : 0 ≤ A := regionAction_nonneg (fun _ _ ↦ zero_le_one) (GField.isGField_toConfig U).gauge
  have hsp : ∀ {j m : ℕ}, j ≤ m → (C.spacing 0 / C.spacing j) ^ 2 = ((C.L : ℝ) ^ (m - j)) ^ 2 * (C.spacing 0 / C.spacing m) ^ 2 := fun {j m} hjm => by
    rw [CubeSystem.spacing_div_spacing_eq_inv_pow C (Nat.zero_le j), CubeSystem.spacing_div_spacing_eq_inv_pow C (Nat.zero_le m), Nat.sub_zero, Nat.sub_zero, ← mul_pow]
    have h1 : (C.L : ℝ) ^ m = (C.L : ℝ) ^ (m - j) * (C.L : ℝ) ^ j := by rw [← pow_add, Nat.sub_add_cancel hjm]
    have h2 : (C.L : ℝ) ^ (m - j) ≠ 0 := by positivity
    have h3 : (C.L : ℝ) ^ j ≠ 0 := by positivity
    rw [h1]; field_simp
  -- the plaquettes of the averages
  have havg : ∀ i (hi : i ≤ C.k), P.oldOrder n ≤ i → i ≤ n → ∀ p : Site (C.cellNum i) × Fin 4 × Fin 4,
      (∀ y ∈ plaqCorners p.1 p.2.1 p.2.2, ∀ x, (C.cells i hi).cubeOf x = y → x ∈ ℓ.boxNbhd P.toOperationParams X (3 * C.L ^ n) ∧ x ∉ ℓ.boxQ P.toOperationParams X (P.oldOrder n)) →
      (plaqDev (fieldAverage C.toScales hr i hi U) p : ℝ) ≤ 2 * β' ∧ (plaqDev (fieldAverage C.toScales hr i hi U) p : ℝ) ^ 2 ≤ 4 * A + 2 * CA * β' ^ 4 ∧
        (plaqDev (fieldAverage C.toScales hr i hi F) p : ℝ) ≤ 2 * (α * ((C.L : ℝ) ^ (n - i))⁻¹ ^ 2) := by
    intro i hi hhi hin p hp
    set W : Finset (Site C.size) := (C.cells i hi).unionSites (plaqCorners p.1 p.2.1 p.2.2) with hW
    have hWu : (C.cells i hi).IsUnion W := CubeGrid.isUnion_unionSites _
    have hWs : ∀ x ∈ W, x ∈ ℓ.boxNbhd P.toOperationParams X (3 * C.L ^ n) ∧ x ∉ ℓ.boxQ P.toOperationParams X (P.oldOrder n) := fun x hx => hp _ (CubeGrid.mem_unionSites.1 hx) x rfl
    have hpW : DomainSeq.plaqCornerSites i hi p ⊆ W := fun z hz => by
      have key : ∀ y ∈ plaqCorners p.1 p.2.1 p.2.2, (C.cells i hi).centre y ∈ W := fun y hy => CubeGrid.mem_unionSites.2
        (Eq.mpr (congrArg (fun z : (C.cells i hi).Idx => z ∈ (plaqCorners p.1 p.2.1 p.2.2 : Finset (C.cells i hi).Idx)) (CubeGrid.cubeOf_centre _)) hy)
      simp only [DomainSeq.plaqCornerSites, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      exacts [key _ (mem_insert_self _ _), key _ (mem_insert_of_mem (mem_insert_self _ _)), key _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))),
        key _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))]
    have hUW : ∀ x ν ρ, plaqCorners x ν ρ ⊆ W → (plaqDev U (x, ν, ρ) : ℝ) ≤ β' * (C.spacing 0 / C.spacing i) ^ 2 := fun x ν ρ hx => by
      refine (hU (x, ν, ρ) fun z hz => hWs z (hx hz)).trans ?_
      rw [hsp hhi, hβ', ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [mul_comm, ← pow_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by omega)) hβ
    have hfac : ((C.L : ℝ) ^ (n - i))⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hL1))
    have hFW : ∀ x ν ρ, plaqCorners x ν ρ ⊆ W → (plaqDev F (x, ν, ρ) : ℝ) ≤ α * ((C.L : ℝ) ^ (n - i))⁻¹ ^ 2 * (C.spacing 0 / C.spacing i) ^ 2 := fun x ν ρ hx => by
      refine (hF (x, ν, ρ) fun z hz => (hWs z (hx hz)).1).trans (le_of_eq ?_)
      rw [hsp hin]
      have : (C.L : ℝ) ^ (n - i) ≠ 0 := by positivity
      field_simp
    refine ⟨?_, ?_, ?_⟩
    · exact plaqDev_fieldAverage_le_two_mul_of_cells C.toScales hr hi hWu le_rfl hβ'0 (by linarith only [hβ2, hreg0]) hUW p hpW
    · have h1 := Scales.half_sq_plaqDev_fieldAverage_sub_le_sum_sq (S := C.toScales) (hr := hr) hi hWu p hpW hβ2 hUW
      have h2 : regionAction (fun _ ↦ 1) (plaquettesIn W) U.toConfig ≤ A := by
        refine regionAction_le_of_subset (fun q hq => ?_) (fun _ _ ↦ zero_le_one) (GField.isGField_toConfig U).gauge
        obtain ⟨hlt, hqW⟩ := mem_plaquettesIn.1 hq
        have hint : ∀ z ∈ W, z ∈ (C.pi n ℓ.ord_le).unionSites X := fun z hz => by
          obtain ⟨y, hy, hyz⟩ := mem_boxNbhd.1 (hWs z hz).1
          have h3 : 1 ≤ C.M * C.R n := Nat.mul_pos (Nat.one_le_pow _ _ C.L_pos) (Nat.one_le_pow _ _ C.L_pos)
          have h4 := Nat.mul_le_mul_right (C.L ^ n) h3
          exact componentInterior_subset _ (hX.mem_componentInterior_of_dinf_le hy (by omega))
        refine mem_sdiff.2 ⟨mem_plaquettesIn.2 ⟨hlt, fun z hz => hint z (hqW hz)⟩, fun hZ => ?_⟩
        have h3 := (mem_plaquettesIn.1 hZ).2 (mem_plaqCorners_self _ _ _)
        refine (hWs _ (hqW (mem_plaqCorners_self _ _ _))).2 ?_
        rw [hX.boxQ_oldOrder]
        exact inter_Z_subset_oldNbhd hX.oldOrder_lt 1 h3
      rw [regionAction_eq_sum _ fun q hq => (mem_plaquettesIn.1 hq).1] at h2
      have h3 : ∑ q ∈ plaquettesIn W, (1 : ℝ) * ((plaqDev U q : ℝ) ^ 2 / 2) = (∑ q ∈ plaquettesIn W, (plaqDev U q : ℝ) ^ 2) / 2 := by rw [sum_div]; exact sum_congr rfl fun _ _ => one_mul _
      rw [h3] at h2
      rw [hCA]
      linarith only [h1, h2]
    · exact plaqDev_fieldAverage_le_two_mul_of_cells C.toScales hr hi hWu le_rfl (by positivity) ((mul_le_of_le_one_right hα hfac).trans (by linarith only [hα2, hreg0])) hFW p hpW
  -- the numbers of the layers
  set τ := Real.sqrt (4 * A + 2 * CA * β' ^ 4) with hτ
  have hτ0 : 0 ≤ τ := Real.sqrt_nonneg _
  have hτ2 : τ ^ 2 = 4 * A + 2 * CA * β' ^ 4 := Real.sq_sqrt (by positivity)
  have hcorner : ∀ {m : ℕ} [NeZero m] {p : Site m × Fin 4 × Fin 4} {S : Finset (Site m)}, p ∈ plaquettesIn S → ∀ y ∈ plaqCorners p.1 p.2.1 p.2.2, y ∈ S := fun hp y hy => (mem_plaquettesIn.1 hp).2 hy
  have key : ∀ i (hi : i ≤ C.k), P.oldOrder n ≤ i → i ≤ n → ∀ p : Site (C.cellNum i) × Fin 4 × Fin 4,
      (∀ y ∈ plaqCorners p.1 p.2.1 p.2.2, ∀ x, (C.cells i hi).cubeOf x = y → x ∈ ℓ.boxNbhd P.toOperationParams X (3 * C.L ^ n) ∧ x ∉ ℓ.boxQ P.toOperationParams X (P.oldOrder n)) →
      (plaqDev (fieldAverage C.toScales hr i hi U) p : ℝ) ≤ min τ (2 * β') ∧ (plaqDev (fieldAverage C.toScales hr i hi F) p : ℝ) ≤ 2 * (α * ((C.L : ℝ) ^ (n - i))⁻¹ ^ 2) := fun i hi h1 h2 p hp => by
    obtain ⟨e₁, e₂, e₃⟩ := havg i hi h1 h2 p hp
    exact ⟨le_min (Real.le_sqrt_of_sq_le e₂) e₁, e₃⟩
  have hη' : ∀ i, 2 * (α * ((C.L : ℝ) ^ (n - i))⁻¹ ^ 2) ≤ 2 * α := fun i =>
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hα (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hL1)))) zero_le_two
  have hmin0 : 0 ≤ min τ (2 * β') := le_min hτ0 (by positivity)
  intro i hi b hb
  obtain ⟨hhi, hin, -⟩ := hX.mem_boxBonds_cases hL hb
  obtain ⟨d₁, d₂⟩ := hdev rfl hL hX hL R hK1 hK hT hout (η := fun _ => min τ (2 * β')) (η' := fun i => 2 * (α * ((C.L : ℝ) ^ (n - i))⁻¹ ^ 2)) (fun i => ⟨hmin0, by positivity⟩)
    (fun i _ => ⟨(min_le_right _ _).trans (by linarith only [hβ1]), (hη' i).trans (by linarith only [hα1])⟩)
    (fun j hj h1 h2 p hp => key j hj h1 h2 p fun y hy x hx => hX.mem_boxNbhd_and_notMem_boxQ hL hj h1 h2 (Or.inl (hx ▸ hcorner hp y hy)))
    (fun j hj h1 h2 p hp => key j hj h1.le h2 p fun y hy x hx => hX.mem_boxNbhd_and_notMem_boxQ hL hj h1.le h2 (Or.inr (Or.inl ⟨h1, hx ▸ hcorner hp y hy⟩)))
    (fun p hp => key n ℓ.ord_le (by omega) le_rfl p fun y hy x hx => hX.mem_boxNbhd_and_notMem_boxQ hL ℓ.ord_le (by omega) le_rfl
      (Or.inr (Or.inr ⟨rfl, by rw [boxQ_top]; exact hx ▸ hcorner hp y hy⟩))) i hi b hb
  refine ⟨d₁.trans ?_, fun hi3 hb₁ hb₂ => ?_⟩
  · have e₁ := hη' i
    have e₂ := hη' (i - 1)
    have e₃ := min_le_right τ (2 * β')
    have e₄ : min τ (2 * β') + 2 * (α * ((C.L : ℝ) ^ (n - i))⁻¹ ^ 2) + (min τ (2 * β') + 2 * (α * ((C.L : ℝ) ^ (n - (i - 1)))⁻¹ ^ 2)) ≤ 8 * (β' + α) := by linarith only [e₁, e₂, e₃, hα, hβ'0]
    refine (mul_le_mul_of_nonneg_left e₄ (by positivity)).trans ?_
    have e₅ : 0 ≤ C₀ ^ 2 * (64 + 32 * CA + 32 * (C.L : ℝ) ^ 12) * K ^ 3 * (β' + α) := by positivity
    linarith only [e₅]
  · have hd := d₂ hb₁ hb₂
    set s := α * (C.L : ℝ)⁻¹ ^ (2 * P.depth) with hs
    have hs0 : 0 ≤ s := by positivity
    have hsm : ∀ j, j ≤ P.oldOrder n + 3 → 2 * (α * ((C.L : ℝ) ^ (n - j))⁻¹ ^ 2) ≤ 2 * (C.L : ℝ) ^ 6 * s := fun j hj => by
      have e₁ : ((C.L : ℝ) ^ (n - j))⁻¹ ^ 2 ≤ (C.L : ℝ) ^ 6 * (C.L : ℝ)⁻¹ ^ (2 * P.depth) := by
        have e₂ : (C.L : ℝ) ^ (2 * P.depth) ≤ (C.L : ℝ) ^ 6 * ((C.L : ℝ) ^ (n - j)) ^ 2 := by
          rw [← pow_mul, ← pow_add]
          exact pow_le_pow_right₀ hL1 (by omega)
        rw [inv_pow, inv_pow, ← div_eq_mul_inv, inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div, one_le_div (by positivity)]
        exact e₂
      have e₃ := mul_le_mul_of_nonneg_left e₁ hα
      rw [hs]
      linarith only [e₃]
    have e₁ := hsm i hi3
    have e₂ := hsm (i - 1) (by omega)
    have e₃ := min_le_left τ (2 * β')
    have e₄ : min τ (2 * β') + 2 * (α * ((C.L : ℝ) ^ (n - i))⁻¹ ^ 2) + (min τ (2 * β') + 2 * (α * ((C.L : ℝ) ^ (n - (i - 1)))⁻¹ ^ 2)) ≤ 2 * τ + 4 * (C.L : ℝ) ^ 6 * s := by linarith only [e₁, e₂, e₃]
    have e₅ := hd.trans (mul_le_mul_of_nonneg_left e₄ (by positivity))
    have e₆ := pow_le_pow_left₀ (norm_nonneg _) e₅ 2
    refine e₆.trans ?_
    have e₇ := add_sq_le (a := 2 * τ) (b := 4 * (C.L : ℝ) ^ 6 * s)
    have e₈ : 2 * ((2 * τ) ^ 2 + (4 * (C.L : ℝ) ^ 6 * s) ^ 2) = 32 * A + 16 * CA * β' ^ 4 + 32 * (C.L : ℝ) ^ 12 * s ^ 2 := by
      have : (2 * τ) ^ 2 = 4 * τ ^ 2 := by ring
      rw [this, hτ2]; ring
    rw [e₈] at e₇
    calc (C₀ * K ^ 2 * (2 * τ + 4 * (C.L : ℝ) ^ 6 * s)) ^ 2 = C₀ ^ 2 * K ^ 4 * (2 * τ + 4 * (C.L : ℝ) ^ 6 * s) ^ 2 := by ring
      _ ≤ C₀ ^ 2 * K ^ 4 * ((64 + 32 * CA + 32 * (C.L : ℝ) ^ 12) * (A + β' ^ 4 + s ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (e₇.trans ?_) (by positivity)
        have f₁ : 0 ≤ (32 + 32 * CA + 32 * (C.L : ℝ) ^ 12) * A := by positivity
        have f₂ : 0 ≤ (64 + 16 * CA + 32 * (C.L : ℝ) ^ 12) * β' ^ 4 := by positivity
        have f₃ : 0 ≤ (64 + 32 * CA) * s ^ 2 := by positivity
        linarith only [f₁, f₂, f₃]
      _ ≤ _ := by
        have f₁ : 0 ≤ 8 * C₀ * K ^ 4 * (A + β' ^ 4 + s ^ 2) := by positivity
        linarith only [f₁]

end Label.IsSmallOld

end CoreLean.WilsonLoop
