module

public import CoreLean.WilsonLoop.Core.LowerCells
public import CoreLean.WilsonLoop.Core.RelativeFactor
public import CoreLean.WilsonLoop.Core.WilsonTailUniform

/-!
# The sum of the bounds of the cells over the cells of a component

Core (`BALABAN_CORE.tex`), the proof of `prop:lumped-real`, "The terms attached to `Z`", with `def:relative-factor`: a cell `□` of the scale `j` in the layer `i ≥ j` has the bound
`B M⁴ h^{4+β'}`, `h = a_j / a_i`.  It has the volume of `M⁴ h⁴` cells of the scale `i`, so that the bounds of the cells of the scale `j` in the layer `i` add up to at most
`B L^{-β'(i-j)}` times the number of the points of the layer whose cells meet these cells (`CoreTerm.card_cells_mul_le`).  The sum over `j ≤ i` gives the factor
`(1 - L^{-β'})^{-1}` of `𝖤_n` (`CoreTerm.sum_cells_le`).  In the body of a component the points of the layers `i < n` are those of the component
(`CoreTerm.layerCount_bodyDomain_le`), and the layer `n` has at most `(500 M R_n)⁴` points whose cells meet the body (`CoreTerm.layerCount_bodyDomain_last_le`).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid Label

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] {n : ℕ} (t : CoreTerm C G n)

namespace CoreTerm

omit [CompactSpace G.carrier] in
/-- **The cells of the scale `j` in the layer `i`** have at most the volume of the cells of the points of this layer which meet them. -/
theorem card_cells_mul_le {i j : ℕ} (hji : j ≤ i) (hin : i ≤ n) (hj : j ≤ C.k) {𝒮 : Finset (C.pi j hj).Idx} (h𝒮 : ∀ b ∈ 𝒮, t.label.cellLayer hj b = i) {Y : Finset (Site C.size)}
    (hY : ∀ b ∈ 𝒮, (C.pi j hj).sites b ⊆ Y) :
    (#𝒮 : ℝ) * ((C.M : ℝ) ^ 4 * (((C.L : ℝ) ^ (i - j))⁻¹) ^ 4) ≤ t.layerCount i (hin.trans t.label.ord_le) Y := by
  classical
  have hik := hin.trans t.label.ord_le
  have hd := C.pi_side_dvd_pi_of_le hji hik
  have hΩ : (C.pi j hj).IsUnion (t.label.Ω i) := (t.label.isUnion_Ω i hin).of_dvd hd
  have hnext : (C.pi i hik).IsUnion (t.label.Ω (i + 1)) := by
    rcases hin.lt_or_eq with h | rfl
    · exact (t.label.isUnion_Ω _ h).of_dvd (C.pi_side_dvd_pi_of_le i.le_succ (h.trans_le t.label.ord_le))
    · rw [t.label.Ω_of_lt _ (Nat.lt_succ_self _)]
      exact isUnion_empty
  have hΓ : (C.pi i hik).IsUnion (t.label.Ω i \ t.label.Ω (i + 1)) := (t.label.isUnion_Ω i hin).sdiff hnext
  have hcells : (C.cells i hik).IsUnion (t.label.Ω i \ t.label.Ω (i + 1)) := hΓ.of_dvd (C.cells_side_dvd_pi hik)
  -- the cells lie in the layer
  have hsub : ∀ b ∈ 𝒮, (C.pi j hj).sites b ⊆ t.label.Ω i \ t.label.Ω (i + 1) := fun b hb => by
    have h1 : (C.pi j hj).centre b ∈ t.label.Ω i \ t.label.Ω (i + 1) := by
      refine mem_sdiff.2 ⟨?_, centre_notMem_Ω (hj := hj) (by rw [h𝒮 b hb]; exact Nat.lt_succ_self i)⟩
      have h2 := centre_mem_Ω_cellLayer (ℓ := t.label) (hj := hj) (Q := b)
      rwa [h𝒮 b hb] at h2
    have h3 := hΓ.of_dvd hd _ h1
    rwa [cubeOf_centre] at h3
  obtain ⟨F, hF⟩ : ∃ F, F = ((C.cells i hik).pointsIn (t.label.Ω i \ t.label.Ω (i + 1))).filter fun z => ¬ Disjoint ((C.cells i hik).unionSites {z}) Y := ⟨_, rfl⟩
  have hcover : (C.pi j hj).unionSites 𝒮 ⊆ (C.cells i hik).unionSites F := fun x hx => by
    have hb := mem_unionSites.1 hx
    have hx' := mem_sites_cubeOf (g := C.pi j hj) x
    refine mem_unionSites.2 ?_
    rw [hF]
    refine mem_filter.2 ⟨mem_pointsIn.2 (hcells x (hsub _ hb hx') (centre_mem_sites _)), fun h => ?_⟩
    refine disjoint_left.1 h ?_ (hY _ hb hx')
    rw [unionSites_singleton]
    exact mem_sites_cubeOf x
  have h1 := card_le_card hcover
  rw [card_unionSites, card_unionSites, CubeSystem.pi_side, Scales.cells_side] at h1
  have h2 : (#𝒮 : ℝ) * ((C.M : ℝ) * (C.L : ℝ) ^ j) ^ 4 ≤ (#F : ℝ) * ((C.L : ℝ) ^ i) ^ 4 := by exact_mod_cast h1
  have hL : 0 < (C.L : ℝ) := by exact_mod_cast C.L_pos
  have h3 : (C.L : ℝ) ^ i = (C.L : ℝ) ^ (i - j) * (C.L : ℝ) ^ j := by rw [← pow_add, Nat.sub_add_cancel hji]
  have hcount : t.layerCount i hik Y = #F := by rw [hF, layerCount]
  rw [hcount, inv_pow, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  rw [h3] at h2
  have h4 : 0 < ((C.L : ℝ) ^ j) ^ 4 := by positivity
  refine le_of_mul_le_mul_right ?_ h4
  calc (#𝒮 : ℝ) * (C.M : ℝ) ^ 4 * ((C.L : ℝ) ^ j) ^ 4 = (#𝒮 : ℝ) * ((C.M : ℝ) * (C.L : ℝ) ^ j) ^ 4 := by ring
    _ ≤ _ := h2
    _ = _ := by ring

omit [CompactSpace G.carrier] in
/-- **The sum of the bounds of the cells** (Core `eq:theorem-two`, "The sum", with `def:relative-factor`): the scales below a layer give a geometric series. -/
theorem sum_cells_le (hL : 2 ≤ C.L) {β' : ℝ} (hβ' : 0 < β') {𝒮 : ∀ j : Fin n, Finset (C.pi (j + 1) (t.label.succ_le_k j)).Idx} (h𝒮 : ∀ j, ∀ b ∈ 𝒮 j, (j : ℕ) + 1 ≤ t.label.cellLayer (t.label.succ_le_k j) b)
    {Y : Finset (Site C.size)} (hY : ∀ j, ∀ b ∈ 𝒮 j, (C.pi (j + 1) (t.label.succ_le_k j)).sites b ⊆ Y) :
    ∑ j, ∑ b ∈ 𝒮 j, (C.M : ℝ) ^ 4 * ((C.L : ℝ) ^ (t.label.cellLayer (t.label.succ_le_k j) b - (j + 1)))⁻¹ ^ (4 + β') ≤
      1 / (1 - (C.L : ℝ) ^ (-β')) * ∑ i : Fin n, (t.layerCount (i + 1) (t.label.succ_le_k i) Y : ℝ) := by
  classical
  have hL1 : (1 : ℝ) < C.L := by exact_mod_cast (by omega : 1 < C.L)
  have hL0 : (0 : ℝ) < C.L := zero_lt_one.trans hL1
  obtain ⟨r, hr⟩ : ∃ r, r = (C.L : ℝ) ^ (-β') := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ Real.rpow_pos_of_pos hL0 _
  have hr1 : r < 1 := hr ▸ Real.rpow_lt_one_of_one_lt_of_neg hL1 (neg_lt_zero.2 hβ')
  rw [← hr]
  have hpow : ∀ m : ℕ, ((C.L : ℝ) ^ m)⁻¹ ^ (4 + β') = ((C.L : ℝ) ^ m)⁻¹ ^ 4 * r ^ m := fun m => by
    have h1 : ((C.L : ℝ) ^ β') ^ m = (C.L : ℝ) ^ ((m : ℝ) * β') := by rw [← Real.rpow_mul_natCast hL0.le, mul_comm]
    rw [Real.rpow_add (by positivity), Real.rpow_ofNat, hr, Real.inv_rpow (by positivity), Real.rpow_neg hL0.le, inv_pow _ m, h1, ← Real.rpow_natCast_mul hL0.le]
  -- one scale
  have hscale : ∀ j : Fin n, ∑ b ∈ 𝒮 j, (C.M : ℝ) ^ 4 * ((C.L : ℝ) ^ (t.label.cellLayer (t.label.succ_le_k j) b - (j + 1)))⁻¹ ^ (4 + β') ≤
      ∑ i : Fin n with j ≤ i, r ^ ((i : ℕ) - j) * (t.layerCount (i + 1) (t.label.succ_le_k i) Y : ℝ) := fun j => by
    obtain ⟨f, hf⟩ : ∃ f : (C.pi (j + 1) (t.label.succ_le_k j)).Idx → ℝ, f = fun b => (C.M : ℝ) ^ 4 * ((C.L : ℝ) ^ (t.label.cellLayer (t.label.succ_le_k j) b - (j + 1)))⁻¹ ^ (4 + β') := ⟨_, rfl⟩
    have hf0 : ∀ b, 0 ≤ f b := fun b => by
      rw [hf]
      positivity
    rw [show ∑ b ∈ 𝒮 j, (C.M : ℝ) ^ 4 * ((C.L : ℝ) ^ (t.label.cellLayer (t.label.succ_le_k j) b - (j + 1)))⁻¹ ^ (4 + β') = ∑ b ∈ 𝒮 j, f b by rw [hf]]
    have h1 : ∀ b ∈ 𝒮 j, f b ≤ ∑ i : Fin n with j ≤ i, if t.label.cellLayer (t.label.succ_le_k j) b = i + 1 then f b else 0 := fun b hb => by
      have h2 := h𝒮 j b hb
      have h3 : t.label.cellLayer (t.label.succ_le_k j) b ≤ n := t.label.topLayer_le _
      obtain ⟨m, hm⟩ : ∃ m, t.label.cellLayer (t.label.succ_le_k j) b = m + 1 := ⟨t.label.cellLayer (t.label.succ_le_k j) b - 1, by omega⟩
      refine le_trans (le_of_eq ?_) (single_le_sum (f := fun i : Fin n => if t.label.cellLayer (t.label.succ_le_k j) b = i + 1 then f b else 0) (fun i _ => ?_)
        (mem_filter.2 ⟨mem_univ (⟨m, by omega⟩ : Fin n), Fin.le_def.2 (show (j : ℕ) ≤ m by omega)⟩))
      · exact (ite_eq_left hm).symm
      · split_ifs
        exacts [hf0 b, le_rfl]
    refine (sum_le_sum h1).trans ?_
    rw [sum_comm]
    refine sum_le_sum fun i hi => ?_
    have hji : (j : ℕ) ≤ i := (mem_filter.1 hi).2
    rw [← sum_filter]
    have h4 := t.card_cells_mul_le (i := i + 1) (j := j + 1) (Nat.succ_le_succ hji) i.2 (t.label.succ_le_k j) (𝒮 := (𝒮 j).filter fun b => t.label.cellLayer (t.label.succ_le_k j) b = i + 1)
      (fun b hb => (mem_filter.1 hb).2) (Y := Y) fun b hb => hY j b (mem_filter.1 hb).1
    rw [Nat.add_sub_add_right] at h4
    calc ∑ b ∈ 𝒮 j with t.label.cellLayer (t.label.succ_le_k j) b = i + 1, f b =
          ∑ b ∈ 𝒮 j with t.label.cellLayer (t.label.succ_le_k j) b = i + 1, (C.M : ℝ) ^ 4 * (((C.L : ℝ) ^ ((i : ℕ) - j))⁻¹ ^ 4 * r ^ ((i : ℕ) - j)) := sum_congr rfl fun b hb => by
            rw [hf]
            dsimp only
            rw [hpow, (mem_filter.1 hb).2, Nat.add_sub_add_right]
      _ = r ^ ((i : ℕ) - j) * ((#((𝒮 j).filter fun b => t.label.cellLayer (t.label.succ_le_k j) b = i + 1) : ℝ) * ((C.M : ℝ) ^ 4 * ((C.L : ℝ) ^ ((i : ℕ) - j))⁻¹ ^ 4)) := by
            rw [sum_const, nsmul_eq_mul]
            ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
  refine (sum_le_sum fun j _ => hscale j).trans ?_
  simp only [sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_filter, ← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  -- the geometric series
  have h1 : ∑ j : Fin n with j ≤ i, r ^ ((i : ℕ) - j) ≤ ∑ k ∈ range ((i : ℕ) + 1), r ^ k := by
    rw [← sum_image (f := fun k => r ^ k) (s := univ.filter fun j : Fin n => j ≤ i) (g := fun j : Fin n => (i : ℕ) - j) (fun a ha b hb hab => by
      have h1 : (a : ℕ) ≤ i := (mem_filter.1 ha).2
      have h2 : (b : ℕ) ≤ i := (mem_filter.1 hb).2
      have h3 : (i : ℕ) - a = i - b := hab
      exact Fin.ext (by omega))]
    refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun _ _ _ => by positivity
    obtain ⟨j, -, rfl⟩ := mem_image.1 hk
    exact mem_range.2 (by omega)
  refine h1.trans ((Summable.sum_le_tsum _ (fun _ _ => by positivity) (summable_geometric_of_lt_one hr0.le hr1)).trans_eq ?_)
  rw [tsum_geometric_of_lt_one hr0.le hr1, one_div]

omit [CompactSpace G.carrier] in
/-- **The points of the layers `i < n` whose cells meet the body of a component are those whose cells meet the component** (Core `eq:old-component`): the sites of the body outside `X` lie in `Ω_n`. -/
theorem layerCount_bodyDomain_le {P : OperationParams} {X : Finset (C.pi n t.label.ord_le).Idx} (hX : t.label.IsSmallOld P X) {i : ℕ} (hin : i < n) :
    t.layerCount i (hin.le.trans t.label.ord_le) (t.label.bodyDomain X 0) ≤ t.layerCount i (hin.le.trans t.label.ord_le) ((C.pi n t.label.ord_le).unionSites X) := by
  classical
  have hik := hin.le.trans t.label.ord_le
  have hcells : (C.cells i hik).IsUnion (t.label.Ω i \ t.label.Ω (i + 1)) :=
    ((t.label.isUnion_Ω i hin.le).sdiff ((t.label.isUnion_Ω _ hin).of_dvd (C.pi_side_dvd_pi_of_le i.le_succ (hin.trans_le t.label.ord_le)))).of_dvd (C.cells_side_dvd_pi hik)
  unfold layerCount
  refine card_le_card fun z hz => ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 hz
  refine mem_filter.2 ⟨h1, fun h3 => h2 (disjoint_left.2 fun x hx hxY => ?_)⟩
  have hxΓ : x ∈ t.label.Ω i \ t.label.Ω (i + 1) := by
    have h4 := hcells _ (mem_pointsIn.1 h1)
    rw [cubeOf_centre] at h4
    rw [unionSites_singleton] at hx
    exact h4 hx
  refine (mem_sdiff.1 hxΓ).2 (t.label.toDomainSeq.Ω_anti hin (hX.mem_Ω_of_mem_bodyDomain_of_notMem (by norm_num) hxY fun hxX => ?_))
  exact disjoint_left.1 h3 hx hxX

omit [CompactSpace G.carrier] in
/-- **The points of the layer `n` whose cells meet the body of a component** are at most `(500 M R_n)⁴` (Core `def:treated-components`(i)), for the
label of the component and for any other label of the order `n`. -/
theorem layerCount_bodyDomain_last_le {P : OperationParams} {ℓ : Label C n} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) :
    t.layerCount n t.label.ord_le (ℓ.bodyDomain X 0) ≤ (500 * (C.M * C.R n)) ^ 4 := by
  classical
  have hu : (C.pi n t.label.ord_le).IsUnion (ℓ.componentNbhd X 2) := (CubeGrid.isUnion_enlargeSites _ 2 _).of_dvd (C.pi_side_dvd_r _)
  have hbody : ℓ.bodyDomain X 0 ⊆ ℓ.componentNbhd X 2 := fun x hx => by
    rw [bodyDomain, enlargeSites, Cubes.enlargeIter_zero] at hx
    obtain ⟨y, hy, hyx⟩ := mem_meeting_iff_exists_cubeOf_eq.1 (mem_unionSites.1 hx)
    exact hu y hy (mem_sites.2 hyx.symm)
  obtain ⟨F, hF⟩ : ∃ F, F = ((C.cells n t.label.ord_le).pointsIn (t.label.Ω n \ t.label.Ω (n + 1))).filter fun z => ¬ Disjoint ((C.cells n t.label.ord_le).unionSites {z}) (ℓ.bodyDomain X 0) :=
    ⟨_, rfl⟩
  have hsub : (C.cells n t.label.ord_le).unionSites F ⊆ ℓ.componentNbhd X 2 := fun x hx => by
    have h1 := mem_unionSites.1 hx
    rw [hF] at h1
    obtain ⟨y, hy, hyY⟩ := not_disjoint_iff.1 (mem_filter.1 h1).2
    rw [unionSites_singleton] at hy
    have h2 := (hu.of_dvd (C.cells_side_dvd_pi _)) y (hbody hyY)
    rw [mem_sites.1 hy] at h2
    exact h2 (mem_sites_cubeOf x)
  have h1 := (card_le_card hsub).trans (hX.card_componentNbhd_le 2)
  rw [card_unionSites, Scales.cells_side, show 100 * (2 * 2 + 1) * (C.M * C.R n * C.L ^ n) = 500 * (C.M * C.R n) * C.L ^ n by ring, mul_pow _ (C.L ^ n)] at h1
  have h2 := Nat.le_of_mul_le_mul_right h1 (pow_pos (pow_pos C.L_pos _) _)
  rw [layerCount, ← hF]
  exact h2

end CoreTerm

end CoreLean.WilsonLoop

end
