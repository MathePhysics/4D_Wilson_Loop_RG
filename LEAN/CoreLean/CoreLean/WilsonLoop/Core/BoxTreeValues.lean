module

public import CoreLean.WilsonLoop.Core.BoxCrossingLayers
public import CoreLean.WilsonLoop.Core.PlaquetteImage
public import CoreLean.WilsonLoop.Core.SupportFieldSymm

/-!
# The tree of nested boxes and the values of the fields (Core, `lem:box-tree-values`(i))

Two families of fields on the lattices `T^{(i)}`, `h ≤ i ≤ n`, which agree on the tree of the layers of nested boxes `Q_h ⊂ … ⊂ Q_{n+1}` (`Scales.layerTree`) are close
on all the bonds of the layers, if their plaquettes are small. A bond of the layer `i` with both ends in `Q_{i+1} \ Q_i` is closed by the tree of its own layer; a bond
which enters `Q_i` is closed by the trees of the layers `i` and `i - 1`, the fields of the layer `i` being extended into `Q_i` by the averages of the fields of the
layer `i - 1`.

* `Scales.IsLayerBoxes.dev_shell_le`: the bonds with both ends in `Q_{i+1} \ Q_i`.
* `Scales.IsLayerBoxes.exists_dev_crossing_le`: the bonds which enter `Q_{j+1}` from the layer `j + 1`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open LatticePath Blocks

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "pt" => CoreLean.pt

/-! ### The image of a field under a symmetry -/

section Push

variable {m : ℕ} [NeZero m] {G : GaugeGroup N}

/-- The field whose pull-back under the symmetry `k` is `V`. -/
def pushField (k : LatticeSymm m) (V : GField G m) : GField G m := fun μ x =>
  if k.sign (k.preBond (μ, x)).1 then V (k.preBond (μ, x)).1 (k.preBond (μ, x)).2 else (V (k.preBond (μ, x)).1 (k.preBond (μ, x)).2)⁻¹

theorem pushField_imageBond (k : LatticeSymm m) (V : GField G m) (b : Fin 4 × Site m) :
    pushField k V (k.imageBond b).1 (k.imageBond b).2 = if k.sign b.1 then V b.1 b.2 else (V b.1 b.2)⁻¹ := by
  rw [pushField, Prod.mk.eta, k.preBond_imageBond]

theorem pullback_pushField (k : LatticeSymm m) (V : GField G m) : k.pullback (pushField k V) = V := by
  funext μ x
  have h := k.pullback_apply_eq (pushField k V) (μ, x)
  rw [pushField_imageBond] at h
  refine h.trans ?_
  split
  · rfl
  · exact inv_inv _

theorem dev_pushField (k : LatticeSymm m) (V V' : GField G m) (b : Fin 4 × Site m) :
    dev (pushField k V (k.imageBond b).1 (k.imageBond b).2 * (pushField k V' (k.imageBond b).1 (k.imageBond b).2)⁻¹) = dev (V b.1 b.2 * (V' b.1 b.2)⁻¹) := by
  rw [pushField_imageBond, pushField_imageBond]
  split
  · rfl
  · generalize V b.1 b.2 = g
    generalize V' b.1 b.2 = g'
    rw [show g⁻¹ * g'⁻¹⁻¹ = g⁻¹ * (g * g'⁻¹)⁻¹ * g⁻¹⁻¹ by group, dev_conj, dev_inv]

/-- The plaquettes of the image of a field, in the operator norm. -/
theorem norm_plaq_pushField_le [NeZero N] (k : LatticeSymm m) {V : GField G m} {A : Finset (Site m)} {η : ℝ} (h0 : 0 ≤ η)
    (hη : ∀ p ∈ plaquettesIn A, (plaqDev V p : ℝ) ≤ η) {x : Site m} {μ ν : Fin 4} (hx : plaqCorners x μ ν ⊆ A.image k.site) :
    ‖((plaq (pushField k V).toConfig μ ν x : GLN) : Mat) - 1‖ ≤ Real.sqrt N * η := by
  have h0' : 0 ≤ Real.sqrt N * η := mul_nonneg (Real.sqrt_nonneg _) h0
  have key : ∀ p ∈ plaquettesIn (A.image k.site), ‖((plaq (pushField k V).toConfig p.2.1 p.2.2 p.1 : GLN) : Mat) - 1‖ ≤ Real.sqrt N * η := fun q hq => by
    have h1 : q ∈ univ.filter fun p : Site m × Fin 4 × Fin 4 => p.2.1 < p.2.2 ∧ True := mem_filter.2 ⟨mem_univ _, (mem_plaquettesIn.1 hq).1, trivial⟩
    rw [← k.image_imagePlaq fun _ => True] at h1
    obtain ⟨p, hp, rfl⟩ := mem_image.1 h1
    have h2 := (k.imagePlaq_mem_plaquettesIn_iff (W := A.image k.site) (W' := A) (fun x => k.site_mem_image_site.symm) (mem_filter.1 hp).2.1).1 hq
    have h3 := hη p h2
    rw [← pullback_pushField k V, k.plaqDev_pullback_eq, coe_plaqDev] at h3
    exact (opNorm_le_sqrt_mul_hs _).trans (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _))
  by_cases hμν : μ = ν
  · subst hμν
    rw [show plaq (pushField k V).toConfig μ μ x = 1 by rw [plaq_eq]; group]
    simpa using h0'
  · exact plaqBound_toConfig_iff.2 key μ ν x hμν (plaqIn_coe_iff.2 hx)

end Push

/-! ### The outermost layer of the inner box -/

/-- The points of `A` which do not lie in `A'` or have a neighbour outside `A'`: for the points `A ⊃ A'` of a lattice in `P_q ⊃ P_{q+1}`, the set `R_q`, which consists
of the shell and of the outermost layer of the points in `P_{q+1}` (Core, the paragraph before `lem:tree-loops`). -/
def boxOuter {m : ℕ} [NeZero m] (A A' : Finset (Site m)) : Finset (Site m) := by
  classical exact A.filter fun y => ∃ y', dinf y' y ≤ 1 ∧ y' ∉ A'

theorem mem_boxOuter {m : ℕ} [NeZero m] {A A' : Finset (Site m)} {y : Site m} : y ∈ boxOuter A A' ↔ y ∈ A ∧ ∃ y', dinf y' y ≤ 1 ∧ y' ∉ A' := by
  simp [boxOuter]

theorem sdiff_subset_boxOuter {m : ℕ} [NeZero m] (A A' : Finset (Site m)) : A \ A' ⊆ boxOuter A A' := fun y hy =>
  mem_boxOuter.2 ⟨(mem_sdiff.1 hy).1, y, by rw [dinf_self]; exact Nat.zero_le _, (mem_sdiff.1 hy).2⟩

section Boxes

variable {m : ℕ} [NeZero m] {x₀ : Site m} {ℓv r s : Fin 4 → ℕ}

/-- In coordinates `R_q` is `P_q` without the points of the lattice at the distance at least two from the complement of `P_{q+1}`. -/
theorem sdiff_subset_boxOuter_box (hℓ : ∀ μ, ℓv μ < m) (hr : ∀ μ, 0 < r μ) (hrs : ∀ μ, r μ + s μ < ℓv μ) (hs : ∀ μ, 3 ≤ s μ) :
    Cubes.box x₀ ℓv \ Cubes.box (pt x₀ (r + 1)) (s - 2) ⊆ boxOuter (Cubes.box x₀ ℓv) (Cubes.box (pt x₀ r) s) := by
  intro y hy
  obtain ⟨h1, h2⟩ := mem_sdiff.1 hy
  refine mem_boxOuter.2 ⟨h1, ?_⟩
  by_cases h3 : y ∈ Cubes.box (pt x₀ r) s
  · have hsm : ∀ μ, s μ < m := fun μ => by have := hrs μ; have := hℓ μ; omega
    have h4 := (mem_box_pt_iff_val fun μ => (hrs μ).trans (hℓ μ)).1 h3
    rw [mem_box_pt_iff_val fun μ => by have := hrs μ; have := hℓ μ; have := hs μ; change r μ + 1 + (s μ - 2) < m; omega] at h2
    obtain ⟨μ, hμ⟩ := not_forall.1 h2
    change ¬(r μ + 1 ≤ (y μ - x₀ μ).val ∧ (y μ - x₀ μ).val < r μ + 1 + (s μ - 2)) at hμ
    have h5 := h4 μ; have h6 := hs μ; have h7 := hrs μ; have h8 := hℓ μ
    by_cases hlow : (y μ - x₀ μ).val = r μ
    · refine ⟨y - unit m μ, by
        have := dinf_add_unit (y - unit m μ) μ
        rwa [sub_add_cancel, dinf_comm] at this, fun h => ?_⟩
      have h9 := (mem_box_pt_iff_val fun μ => (hrs μ).trans (hℓ μ)).1 h μ
      rw [val_sub_unit_sub (x₀ := x₀) (x := y) (ν := μ) (by have := hr μ; omega) μ, ite_eq_left rfl] at h9
      have := hr μ
      omega
    · refine ⟨y + unit m μ, dinf_add_unit y μ, fun h => ?_⟩
      have h9 := (mem_box_pt_iff_val fun μ => (hrs μ).trans (hℓ μ)).1 h μ
      rw [val_add_unit_sub (x₀ := x₀) (x := y) (ν := μ) (by omega) μ, ite_eq_left rfl] at h9
      omega
  · exact ⟨y, by rw [dinf_self]; exact Nat.zero_le _, h3⟩

/-- A point of the inner box with a neighbour outside it lies in its outermost layer. -/
theorem mem_boxSurface_of_neighbour (hℓ : ∀ μ, ℓv μ < m) (hrs : ∀ μ, r μ + s μ < ℓv μ) {y : Site m} {μ : Fin 4} (hy : y ∈ Cubes.box (pt x₀ r) s)
    (h : y + unit m μ ∉ Cubes.box (pt x₀ r) s ∨ y - unit m μ ∉ Cubes.box (pt x₀ r) s) : y ∈ boxSurface (pt x₀ r) s := by
  have hsm : ∀ μ, s μ < m := fun μ => by have := hrs μ; have := hℓ μ; omega
  refine mem_sdiff.2 ⟨hy, fun h1 => ?_⟩
  have h0 := mem_box_iff_val.1 hy
  have hs2 : (1 : Fin 4 → ℕ) μ + (s - 2) μ < m := by change 1 + (s μ - 2) < m; have := hsm μ; have := h0 μ; omega
  have h2 := (mem_box_pt_iff_val fun ν => by change 1 + (s ν - 2) < m; have := hsm ν; have := h0 ν; have := hrs ν; have := hℓ ν; omega).1 h1 μ
  change 1 ≤ (y μ - pt x₀ r μ).val ∧ (y μ - pt x₀ r μ).val < 1 + (s μ - 2) at h2
  rcases h with h | h
  · exact h ((add_unit_mem_box_iff_val hsm hy μ).2 (by omega))
  · exact h ((sub_unit_mem_box_iff_val hsm hy μ).2 (by omega))

end Boxes

/-! ### The two cases -/

section Layers

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- `K` bounds the number of points on a side of the box `A`, however it is written as a box shorter than the torus. -/
def SidesLE {m : ℕ} [NeZero m] (K : ℕ) (A : Finset (Site m)) : Prop :=
  ∀ (x₀ : Site m) (ℓv : Fin 4 → ℕ), (∀ μ, ℓv μ < m) → A = Cubes.box x₀ ℓv → ∀ μ, ℓv μ ≤ K

/-- **Two fields on a bond which enters the next box** (Core, `lem:box-tree-values`(i), the second case). The fields `V`, `V'` of `T^{(j+1)}` and `W`, `W'` of `T^{(j)}`
agree on the bonds of the tree of the layers of these scales, and `V`, `V'` are the averages of `W`, `W'` on the bonds with both ends in `Q_{j+1}`. The plaquettes of
`V`, `V'` on `Q_{j+2}` without the points of `T^{(j+1)}` at the distance at least two from the complement of `Q_{j+1}` are at most `η`, `η'`, and those of `W`, `W'` on
`Q_{j+1} \ Q_j` at most `η_f`, `η'_f`. -/
theorem Scales.IsLayerBoxes.exists_dev_crossing_le (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ {C : CubeSystem} {h n : ℕ} {Q : ℕ → Finset (Site C.size)}, C.toScales.IsLayerBoxes h n Q → ∀ (R : SignedPerm (Fin 4)) {K j : ℕ},
      h ≤ j → j + 1 ≤ n → ∀ hj : j + 1 ≤ C.k,
      SidesLE K ((C.toScales.pointsAt (j + 1) hj (Q (j + 2))).image (LatticeSymm.ofSignedPerm R : LatticeSymm (C.cellNum (j + 1))).site) →
      SidesLE K ((C.toScales.pointsAt j (by omega) (Q (j + 1))).image (LatticeSymm.ofSignedPerm R : LatticeSymm (C.cellNum j)).site) →
      ∀ {V V' : GField G (C.cellNum (j + 1))} {W W' : GField G (C.cellNum j)},
      (∀ b ∈ C.toScales.layerTree h n Q (fun _ => LatticeSymm.ofSignedPerm R) (j + 1) hj, V b.1 b.2 = V' b.1 b.2) →
      (∀ b ∈ C.toScales.layerTree h n Q (fun _ => LatticeSymm.ofSignedPerm R) j (by omega), W b.1 b.2 = W' b.1 b.2) →
      (∀ b ∈ bondsIn (C.toScales.pointsAt (j + 1) hj (Q (j + 1))), V b.1 b.2 = stepAverage C.toScales hr j hj W b.1 b.2) →
      (∀ b ∈ bondsIn (C.toScales.pointsAt (j + 1) hj (Q (j + 1))), V' b.1 b.2 = stepAverage C.toScales hr j hj W' b.1 b.2) →
      ∀ {η η' ηF ηF' : ℝ}, 0 ≤ η → 0 ≤ η' → 0 ≤ ηF → 0 ≤ ηF' → (C.L : ℝ) ^ 2 * (Real.sqrt N * ηF) ≤ c → (C.L : ℝ) ^ 2 * (Real.sqrt N * ηF') ≤ c →
      (∀ p ∈ plaquettesIn (boxOuter (C.toScales.pointsAt (j + 1) hj (Q (j + 2))) (C.toScales.pointsAt (j + 1) hj (Q (j + 1)))), (plaqDev V p : ℝ) ≤ η) →
      (∀ p ∈ plaquettesIn (boxOuter (C.toScales.pointsAt (j + 1) hj (Q (j + 2))) (C.toScales.pointsAt (j + 1) hj (Q (j + 1)))), (plaqDev V' p : ℝ) ≤ η') →
      (∀ p ∈ plaquettesIn (C.toScales.pointsAt j (by omega) (Q (j + 1)) \ C.toScales.pointsAt j (by omega) (Q j)), (plaqDev W p : ℝ) ≤ ηF) →
      (∀ p ∈ plaquettesIn (C.toScales.pointsAt j (by omega) (Q (j + 1)) \ C.toScales.pointsAt j (by omega) (Q j)), (plaqDev W' p : ℝ) ≤ ηF') →
      ∀ b : Fin 4 × Site (C.cellNum (j + 1)),
        (b.2 ∈ C.toScales.pointsAt (j + 1) hj (Q (j + 2)) \ C.toScales.pointsAt (j + 1) hj (Q (j + 1)) ∧
            b.2 + unit _ b.1 ∈ C.toScales.pointsAt (j + 1) hj (Q (j + 1))) ∨
          (b.2 ∈ C.toScales.pointsAt (j + 1) hj (Q (j + 1)) ∧
            b.2 + unit _ b.1 ∈ C.toScales.pointsAt (j + 1) hj (Q (j + 2)) \ C.toScales.pointsAt (j + 1) hj (Q (j + 1))) →
        dev (V b.1 b.2 * (V' b.1 b.2)⁻¹) ≤ Real.sqrt N * (40 * K ^ 2 * (η + η') + 60 * C.L ^ 2 * K ^ 2 * (ηF + ηF')) := by
  obtain ⟨c, hc, A⟩ := IsNestedBox.exists_dev_mul_inv_le (N := N) hr hG
  refine ⟨c, hc, ?_⟩
  intro C h n Q H R K j hhj hjn hj hK hKF V V' W W' hT hTF hM hM' η η' ηF ηF' h0 h0' h0F h0F' hc1 hc2 hη hη' hηF hηF' b hb
  obtain ⟨x₀, ℓv, r', s, z₀, rf, sf, HB, e1, e2, e3, e4⟩ := H.exists_isNestedBox hhj hjn hj R
  set Γ : LatticeSymm (C.cellNum (j + 1)) := LatticeSymm.ofSignedPerm R with hΓ
  set γ : LatticeSymm (C.cellNum j) := LatticeSymm.ofSignedPerm R with hγ
  set A₂ := C.toScales.pointsAt (j + 1) hj (Q (j + 2))
  set A₁ := C.toScales.pointsAt (j + 1) hj (Q (j + 1))
  set B₁ := C.toScales.pointsAt j (by omega) (Q (j + 1))
  set B₀ := C.toScales.pointsAt j (by omega) (Q j)
  -- agreement on the trees
  have push : ∀ {m : ℕ} [NeZero m] (k : LatticeSymm m) {U U' : GField G m} {T : Finset (Fin 4 × Site m)},
      (∀ b, k.imageBond b ∈ T → U b.1 b.2 = U' b.1 b.2) → ∀ b ∈ T, pushField k U b.1 b.2 = pushField k U' b.1 b.2 := by
    intro m _ k U U' T hU b hb
    obtain ⟨b, rfl⟩ : ∃ a, b = k.imageBond a := ⟨k.preBond b, (k.imageBond_preBond b).symm⟩
    rw [pushField_imageBond, pushField_imageBond, hU b hb]
  have t1 := push Γ (U := V) (U' := V') (T := shellTree (Cubes.box x₀ ℓv) (Cubes.box (pt x₀ r') s)) fun b hb => hT b (mem_layerTree.2 (Or.inl
    ((LatticeSymm.mem_pullbackBonds _).2 (by rw [← e1, ← e2] at hb; exact hb))))
  have t2 := push Γ (U := V) (U' := V') (T := axialRoot (Cubes.box (pt x₀ r') s)) fun b hb => hT b (mem_layerTree.2 (Or.inr (Or.inr
    ⟨by omega, (LatticeSymm.mem_pullbackBonds _).2 (by rw [← e2] at hb; exact hb)⟩)))
  have t3 := push γ (U := W) (U' := W') (T := shellTree (Cubes.box z₀ fun μ => C.L * s μ) (Cubes.box (pt z₀ rf) sf)) fun b hb => hTF b (mem_layerTree.2 (Or.inl
    ((LatticeSymm.mem_pullbackBonds _).2 (by rw [← e3, ← e4] at hb; exact hb))))
  -- the averages
  have hsub : ∀ y, y ∈ boxSurface (pt x₀ r') s → y ∈ A₁.image Γ.site := fun y hy => e2 ▸ (mem_sdiff.1 hy).1
  have av : ∀ {V : GField G (C.cellNum (j + 1))} {W : GField G (C.cellNum j)}, (∀ b ∈ bondsIn A₁, V b.1 b.2 = stepAverage C.toScales hr j hj W b.1 b.2) →
      ∀ μ y, y ∈ boxSurface (pt x₀ r') s → y + unit _ μ ∈ boxSurface (pt x₀ r') s → pushField Γ V μ y = stepAverage C.toScales hr j hj (pushField γ W) μ y := by
    intro V W hM μ y h1 h2
    obtain ⟨b, hb⟩ : ∃ b, (μ, y) = Γ.imageBond b := ⟨Γ.preBond (μ, y), (Γ.imageBond_preBond _).symm⟩
    have h3 : b ∈ bondsIn A₁ := (Γ.imageBond_mem_bondsIn_iff (W := A₁.image Γ.site) (W' := A₁) (fun x => Γ.site_mem_image_site.symm) b).1
      (by rw [← hb]; exact mem_bondsIn.2 ⟨hsub _ h1, hsub _ h2⟩)
    have h4 := stepAverage_pullback hr hj Γ (pushField γ W)
    rw [hΓ, C.symmAt_ofSignedPerm, ← hγ, ← hΓ, pullback_pushField] at h4
    have h5 := (congrFun (congrFun h4 b.1) b.2).trans (Γ.pullback_apply_eq _ b)
    have h6 := pushField_imageBond Γ V b
    rw [hM b h3, h5, ← hb] at h6
    refine h6.trans ?_
    split
    · rfl
    · exact inv_inv _
  -- the plaquettes
  have hsN : (0 : ℝ) ≤ Real.sqrt N := Real.sqrt_nonneg _
  have o1 : Cubes.box x₀ ℓv \ Cubes.box (pt x₀ (r' + 1)) (s - 2) ⊆ (boxOuter A₂ A₁).image Γ.site := fun y hy => by
    obtain ⟨h1, y', h2, h3⟩ := mem_boxOuter.1 (sdiff_subset_boxOuter_box HB.short HB.r_pos HB.room HB.three_le hy)
    rw [← e1] at h1
    obtain ⟨z, hz, rfl⟩ := mem_image.1 h1
    obtain ⟨z', rfl⟩ : ∃ z', y' = Γ.site z' := ⟨Γ.invSite y', (Γ.site_invSite y').symm⟩
    rw [Γ.dinf_site] at h2
    rw [← e2, Γ.site_mem_image_site] at h3
    exact mem_image_of_mem _ (mem_boxOuter.2 ⟨hz, z', h2, h3⟩)
  have o2 : Cubes.box z₀ (fun μ => C.L * s μ) \ Cubes.box (pt z₀ rf) sf ⊆ (B₁ \ B₀).image γ.site := fun y hy => by
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hy
    rw [← e3] at h1
    obtain ⟨z, hz, rfl⟩ := mem_image.1 h1
    rw [← e4, γ.site_mem_image_site] at h2
    exact mem_image_of_mem _ (mem_sdiff.2 ⟨hz, h2⟩)
  -- the ends of the bond
  have o3 : ∀ {y : Site (C.cellNum (j + 1))}, y ∈ A₂ \ A₁ → Γ.site y ∈ Cubes.box x₀ ℓv \ Cubes.box (pt x₀ r') s := fun hy => by
    rw [← e1, ← e2]
    exact mem_sdiff.2 ⟨mem_image_of_mem _ (mem_sdiff.1 hy).1, fun h => (mem_sdiff.1 hy).2 (Γ.site_mem_image_site.1 h)⟩
  have o4 : ∀ {y : Site (C.cellNum (j + 1))}, y ∈ A₁ → Γ.site y ∈ Cubes.box (pt x₀ r') s := fun hy => e2 ▸ mem_image_of_mem _ hy
  have hends : ((Γ.imageBond b).2 ∈ Cubes.box x₀ ℓv \ Cubes.box (pt x₀ r') s ∧ (Γ.imageBond b).2 + unit _ (Γ.imageBond b).1 ∈ boxSurface (pt x₀ r') s) ∨
      ((Γ.imageBond b).2 ∈ boxSurface (pt x₀ r') s ∧ (Γ.imageBond b).2 + unit _ (Γ.imageBond b).1 ∈ Cubes.box x₀ ℓv \ Cubes.box (pt x₀ r') s) := by
    have hE : ((Γ.imageBond b).2 ∈ Cubes.box x₀ ℓv \ Cubes.box (pt x₀ r') s ∧ (Γ.imageBond b).2 + unit _ (Γ.imageBond b).1 ∈ Cubes.box (pt x₀ r') s) ∨
        ((Γ.imageBond b).2 ∈ Cubes.box (pt x₀ r') s ∧ (Γ.imageBond b).2 + unit _ (Γ.imageBond b).1 ∈ Cubes.box x₀ ℓv \ Cubes.box (pt x₀ r') s) := by
      rcases Γ.imageBond_ends b with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2, h1]
      · exact hb.imp (fun h => ⟨o3 h.1, o4 h.2⟩) fun h => ⟨o4 h.1, o3 h.2⟩
      · exact hb.symm.imp (fun h => ⟨o3 h.2, o4 h.1⟩) fun h => ⟨o4 h.2, o3 h.1⟩
    refine hE.imp (fun h => ⟨h.1, mem_boxSurface_of_neighbour HB.short HB.room (μ := (Γ.imageBond b).1) h.2 (Or.inr ?_)⟩)
      fun h => ⟨mem_boxSurface_of_neighbour HB.short HB.room (μ := (Γ.imageBond b).1) h.1 (Or.inl (mem_sdiff.1 h.2).2), h.2⟩
    rw [add_sub_cancel_right]
    exact (mem_sdiff.1 h.1).2
  have key := A HB (hK x₀ ℓv HB.short e1) (hKF z₀ _ HB.fine_short e3) t1 t2 t3 (av hM) (av hM') (mul_nonneg hsN h0) (mul_nonneg hsN h0') (mul_nonneg hsN h0F)
    (mul_nonneg hsN h0F') hc1 hc2 (fun x μ ν hx => norm_plaq_pushField_le Γ h0 hη (hx.trans o1)) (fun x μ ν hx => norm_plaq_pushField_le Γ h0' hη' (hx.trans o1))
    (fun x μ ν hx => norm_plaq_pushField_le γ h0F hηF (hx.trans o2)) (fun x μ ν hx => norm_plaq_pushField_le γ h0F' hηF' (hx.trans o2)) _ _ hends
  rw [dev_pushField] at key
  exact key.trans (le_of_eq (by ring))

omit [CompactSpace G.carrier] in
/-- **Two fields on a bond of a shell** (Core, `lem:box-tree-values`(i), the first case): the fields `V`, `V'` of `T^{(i)}` agree on the bonds of the tree of the layers of
the scale `i`, and their plaquettes on `Q_{i+1} \ Q_i` are at most `η`, `η'`. -/
theorem Scales.IsLayerBoxes.dev_shell_le {C : CubeSystem} {h n : ℕ} {Q : ℕ → Finset (Site C.size)} (H : C.toScales.IsLayerBoxes h n Q) (R : SignedPerm (Fin 4))
    {K i : ℕ} (hhi : h ≤ i) (hin : i ≤ n) (hi : i ≤ C.k)
    (hK : SidesLE K ((C.toScales.pointsAt i hi (Q (i + 1))).image (LatticeSymm.ofSignedPerm R : LatticeSymm (C.cellNum i)).site)) {V V' : GField G (C.cellNum i)}
    (hT : ∀ b ∈ C.toScales.layerTree h n Q (fun _ => LatticeSymm.ofSignedPerm R) i hi, V b.1 b.2 = V' b.1 b.2) {η η' : ℝ} (h0 : 0 ≤ η) (h0' : 0 ≤ η')
    (hη : ∀ p ∈ plaquettesIn (C.toScales.pointsAt i hi (Q (i + 1)) \ C.toScales.pointsAt i hi (Q i)), (plaqDev V p : ℝ) ≤ η)
    (hη' : ∀ p ∈ plaquettesIn (C.toScales.pointsAt i hi (Q (i + 1)) \ C.toScales.pointsAt i hi (Q i)), (plaqDev V' p : ℝ) ≤ η') {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ bondsIn (C.toScales.pointsAt i hi (Q (i + 1)) \ C.toScales.pointsAt i hi (Q i))) :
    dev (V b.1 b.2 * (V' b.1 b.2)⁻¹) ≤ Real.sqrt N * (5 * K ^ 2 * (η + η')) := by
  set Γ : LatticeSymm (C.cellNum i) := LatticeSymm.ofSignedPerm R with hΓ
  set A₂ := C.toScales.pointsAt i hi (Q (i + 1))
  set A₁ := C.toScales.pointsAt i hi (Q i)
  obtain ⟨x₀, ℓv, hℓ, e1⟩ : ∃ x₀ ℓv, (∀ μ, ℓv μ < C.cellNum i) ∧ A₂.image Γ.site = Cubes.box x₀ ℓv := by
    have hu := H.isUnion_outer hhi hin hi
    obtain ⟨x₀, ℓv, -, h1, h2⟩ := (hu.isBox_pointsIn (H.isBox (i + 1) (by omega) (by omega))).exists_eq_box_of_inShortBox
      (hu.inShortBox_pointsIn (H.inShortBox_of_le (by omega) (by omega))) (hu.pointsIn_nonempty (H.nonempty_of_le (by omega) (by omega)))
    have h3 : A₂ = Cubes.box x₀ ℓv := h2
    rw [h3]
    exact ⟨_, _, fun μ => h1 _, Γ.image_site_box x₀ ℓv⟩
  have hu1 := H.isUnion_inner i hhi hin hi
  have hint : IsInteriorIn (A₁.image Γ.site) (A₂.image Γ.site) := (H.isInteriorIn hhi hin hi).image_site Γ
  rw [e1] at hint
  have hbx : Cubes.IsBox (A₁.image Γ.site) := (hu1.isBox_pointsIn (H.isBox i hhi (by omega))).image_site Γ
  have hne : (A₁.image Γ.site).Nonempty := (hu1.pointsIn_nonempty (H.nonempty_of_le hhi (by omega))).image _
  obtain ⟨r', s, hr', hs, hrs, e2⟩ := hint.exists_eq_box_pt hℓ hbx hne
  have hsN : (0 : ℝ) ≤ Real.sqrt N := Real.sqrt_nonneg _
  have o2 : Cubes.box x₀ ℓv \ Cubes.box (pt x₀ r') s = (A₂ \ A₁).image Γ.site := by
    rw [← e1, ← e2]
    exact (image_sdiff A₂ A₁ (f := Γ.site) Γ.siteEquiv.injective).symm
  have hb' : Γ.imageBond b ∈ bondsIn (Cubes.box x₀ ℓv \ Cubes.box (pt x₀ r') s) := by
    rw [o2]
    exact (Γ.imageBond_mem_bondsIn_iff (W := (A₂ \ A₁).image Γ.site) (W' := A₂ \ A₁) (fun x => Γ.site_mem_image_site.symm) b).2 hb
  have key := dev_mul_inv_le_of_eq_on_shellTree hr' hs hrs hℓ (hK x₀ ℓv hℓ e1) (V := pushField Γ V) (V' := pushField Γ V') (fun a ha => by
      obtain ⟨a, rfl⟩ : ∃ a', a = Γ.imageBond a' := ⟨Γ.preBond a, (Γ.imageBond_preBond a).symm⟩
      rw [pushField_imageBond, pushField_imageBond, hT a (mem_layerTree.2 (Or.inl ((LatticeSymm.mem_pullbackBonds _).2 (by rw [← e1, ← e2] at ha; exact ha))))])
    (mul_nonneg hsN h0) (mul_nonneg hsN h0') (fun x μ ν hx => norm_plaq_pushField_le Γ h0 hη (hx.trans o2.subset))
    (fun x μ ν hx => norm_plaq_pushField_le Γ h0' hη' (hx.trans o2.subset)) (mem_bondsIn.1 hb').1 (mem_bondsIn.1 hb').2
  rw [dev_pushField] at key
  exact key.trans (le_of_eq (by ring))

end Layers

end CoreLean.WilsonLoop
