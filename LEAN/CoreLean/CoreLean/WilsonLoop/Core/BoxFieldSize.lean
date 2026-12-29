module

public import CoreLean.WilsonLoop.Core.BoxOutwardLayer
public import CoreLean.WilsonLoop.Core.BoxTreeValues
public import CoreLean.WilsonLoop.Core.BoxLayerPoints

/-!
# The size of the fluctuation field of the box

Two fields whose averages agree on the tree `T^r_0` of the box and on the bonds of the last layer outside the box differ on the bonds of `𝐁₀` by a multiple of their plaquettes (Core,
`lem:box-tree-values`(i), with the bonds which leave the box).

* `Scales.IsLayerBoxes.dev_outward_le`: two fields on a bond which leaves the box.
* `Label.IsSmallOld.exists_dev_boxBonds_le`: the bound on the bonds of `𝐁₀`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open LatticePath Blocks

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **Two fields around a plaquette**: their distance on one of its bonds is at most the sum of their distances on the three others and of the deviations of the two plaquettes. -/
theorem dev_plaquette_le (a b c d a' b' c' d' : G.carrier) :
    dev (c * c'⁻¹) ≤ dev (a * a'⁻¹) + dev (b * b'⁻¹) + dev (d * d'⁻¹) + (dev (a * b * c⁻¹ * d⁻¹) + dev (a' * b' * c'⁻¹ * d'⁻¹)) := by
  have e1 : c * c'⁻¹ = d⁻¹ * ((a * b * c⁻¹ * d⁻¹)⁻¹ * ((a * (b * b'⁻¹) * a⁻¹) * (a * a'⁻¹) * ((a' * b' * c'⁻¹ * d'⁻¹) * (d * d'⁻¹)⁻¹))) * d⁻¹⁻¹ := by group
  rw [e1, dev_conj]
  have h1 := dev_mul_le (a * b * c⁻¹ * d⁻¹)⁻¹ ((a * (b * b'⁻¹) * a⁻¹) * (a * a'⁻¹) * ((a' * b' * c'⁻¹ * d'⁻¹) * (d * d'⁻¹)⁻¹))
  have h2 := dev_mul_le ((a * (b * b'⁻¹) * a⁻¹) * (a * a'⁻¹)) ((a' * b' * c'⁻¹ * d'⁻¹) * (d * d'⁻¹)⁻¹)
  have h3 := dev_mul_le (a * (b * b'⁻¹) * a⁻¹) (a * a'⁻¹)
  have h4 := dev_mul_le (a' * b' * c'⁻¹ * d'⁻¹) (d * d'⁻¹)⁻¹
  rw [dev_inv] at h1 h4
  rw [dev_conj] at h3
  linarith only [h1, h2, h3, h4]

variable [NeZero N]

/-- **Two fields on a bond which leaves the box** (Core, `lem:box-tree-values`(i), for the bonds of `𝐁₀` which cross the boundary of `Λ_X`): the fields `V`, `V'` of `T^{(n)}` agree on the tree
of the last layer and near the box on the bonds with no end in it, and their plaquettes on the last shell and near the surface of the box are at most `η`, `η'`. -/
theorem Scales.IsLayerBoxes.dev_outward_le {C : CubeSystem} {h n : ℕ} {Q : ℕ → Finset (Site C.size)} (H : C.toScales.IsLayerBoxes h n Q) (R : SignedPerm (Fin 4)) {K : ℕ}
    (hK : SidesLE K ((C.toScales.pointsAt n H.le_k (Q (n + 1))).image (LatticeSymm.ofSignedPerm R : LatticeSymm (C.cellNum n)).site)) {V V' : GField G (C.cellNum n)}
    (hT : ∀ b ∈ C.toScales.layerTree h n Q (fun _ => LatticeSymm.ofSignedPerm R) n H.le_k, V b.1 b.2 = V' b.1 b.2)
    (hout : ∀ c ∈ bondsIn (surfaceNbhd (C.toScales.pointsAt n H.le_k (Q (n + 1)))), c.2 ∉ C.toScales.pointsAt n H.le_k (Q (n + 1)) →
      c.2 + unit _ c.1 ∉ C.toScales.pointsAt n H.le_k (Q (n + 1)) → V c.1 c.2 = V' c.1 c.2) {η η' : ℝ} (h0 : 0 ≤ η) (h0' : 0 ≤ η')
    (hη : ∀ p ∈ plaquettesIn (C.toScales.pointsAt n H.le_k (Q (n + 1)) \ C.toScales.pointsAt n H.le_k (Q n)), (plaqDev V p : ℝ) ≤ η)
    (hη' : ∀ p ∈ plaquettesIn (C.toScales.pointsAt n H.le_k (Q (n + 1)) \ C.toScales.pointsAt n H.le_k (Q n)), (plaqDev V' p : ℝ) ≤ η')
    (hs : ∀ p ∈ plaquettesIn (surfaceNbhd (C.toScales.pointsAt n H.le_k (Q (n + 1)))), (plaqDev V p : ℝ) ≤ η)
    (hs' : ∀ p ∈ plaquettesIn (surfaceNbhd (C.toScales.pointsAt n H.le_k (Q (n + 1)))), (plaqDev V' p : ℝ) ≤ η') {b : Fin 4 × Site (C.cellNum n)}
    (hb : (b.2 ∈ C.toScales.pointsAt n H.le_k (Q (n + 1)) ∧ b.2 + unit _ b.1 ∉ C.toScales.pointsAt n H.le_k (Q (n + 1))) ∨
      (b.2 ∉ C.toScales.pointsAt n H.le_k (Q (n + 1)) ∧ b.2 + unit _ b.1 ∈ C.toScales.pointsAt n H.le_k (Q (n + 1)))) :
    dev (V b.1 b.2 * (V' b.1 b.2)⁻¹) ≤ (4 * K + 2) * (Real.sqrt N * (5 * K ^ 2 * (η + η')) + Real.sqrt N * (η + η')) := by
  classical
  set Γ : LatticeSymm (C.cellNum n) := LatticeSymm.ofSignedPerm R with hΓ
  set A₂ := C.toScales.pointsAt n H.le_k (Q (n + 1)) with hA₂
  set A₁ := C.toScales.pointsAt n H.le_k (Q n) with hA₁
  have hsN : (0 : ℝ) ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hDA₁ : ∀ y ∈ surfaceNbhd A₂, y ∉ A₁ := fun y hy => H.notMem_inner_of_mem_surfaceNbhd hy
  obtain ⟨x₀, ℓv, hℓ, e1⟩ : ∃ x₀ ℓv, (∀ μ, ℓv μ < C.cellNum n) ∧ A₂.image Γ.site = Cubes.box x₀ ℓv := by
    have hu := H.isUnion_outer H.le le_rfl H.le_k
    obtain ⟨x₀, ℓv, -, h1, h2⟩ := (hu.isBox_pointsIn (H.isBox (n + 1) (by have := H.le; omega) (by omega))).exists_eq_box_of_inShortBox
      (hu.inShortBox_pointsIn (H.inShortBox_of_le (by have := H.le; omega) (by omega))) (hu.pointsIn_nonempty (H.nonempty_of_le (by have := H.le; omega) (by omega)))
    have h3 : A₂ = Cubes.box x₀ ℓv := h2
    rw [h3]
    exact ⟨_, _, fun μ => h1 _, Γ.image_site_box x₀ ℓv⟩
  have hside := hK x₀ ℓv hℓ e1
  have hne : A₂.Nonempty := (H.isUnion_outer H.le le_rfl H.le_k).pointsIn_nonempty (H.nonempty_of_le (by have := H.le; omega) (by omega))
  have h1ℓ : ∀ μ, 1 ≤ ℓv μ := fun μ => by
    obtain ⟨y, hy⟩ := hne.image Γ.site
    rw [e1] at hy
    exact (Nat.zero_le _).trans_lt (Cubes.mem_arc.1 (Cubes.mem_box.1 hy μ))
  have memA : ∀ x, Γ.site x ∈ Cubes.box x₀ ℓv ↔ x ∈ A₂ := fun x => by rw [← e1]; exact Γ.site_mem_image_site
  have pre : ∀ a : Fin 4 × Site (C.cellNum n), ∃ a', Γ.imageBond a' = a := fun a => ⟨Γ.preBond a, Γ.imageBond_preBond a⟩
  have memD : ∀ a, Γ.imageBond a ∈ bondsIn ((surfaceNbhd A₂).image Γ.site) → a ∈ bondsIn (surfaceNbhd A₂) := fun a =>
    (Γ.imageBond_mem_bondsIn_iff (W := (surfaceNbhd A₂).image Γ.site) (W' := surfaceNbhd A₂) (fun x => Γ.site_mem_image_site.symm) a).1
  have ibox : ∀ a, Γ.imageBond a ∈ bondsIn (Cubes.box x₀ ℓv) ↔ a ∈ bondsIn A₂ := fun a =>
    Γ.imageBond_mem_bondsIn_iff (W := Cubes.box x₀ ℓv) (W' := A₂) (fun x => (memA x).symm) a
  have icompl : ∀ a, Γ.imageBond a ∈ bondsIn (Cubes.box x₀ ℓv)ᶜ ↔ a ∈ bondsIn A₂ᶜ := fun a =>
    Γ.imageBond_mem_bondsIn_iff (W := (Cubes.box x₀ ℓv)ᶜ) (W' := A₂ᶜ) (fun x => by rw [mem_compl, mem_compl, memA]) a
  have hone : ∀ g : G.carrier, dev (g * g⁻¹) = 0 := fun g => by rw [mul_inv_cancel, dev_one]
  rw [← dev_pushField Γ V V' b]
  refine outward_box_le hℓ h1ℓ hside (ofs_mem_image_of_near Γ hℓ h1ℓ e1 fun y h1 h2 => mem_surfaceNbhd.2 ⟨h1, h2⟩)
    (f := fun a => dev (pushField Γ V a.1 a.2 * (pushField Γ V' a.1 a.2)⁻¹)) (by positivity) (by positivity) (fun a ha i1 i2 => ?_) (fun a ha i1 i2 => ?_)
    (fun μ ν x hμν c1 c2 c3 c4 => ?_) (fun a ha => ?_) (μ := (Γ.imageBond b).1) (y := (Γ.imageBond b).2) ?_
  · obtain ⟨a, rfl⟩ := pre a
    have h4 := mem_bondsIn.1 ((ibox a).1 (mem_bondsIn.2 ⟨i1, i2⟩))
    have h5 := mem_bondsIn.1 (memD a ha)
    exact (dev_pushField Γ V V' a).trans_le (H.dev_shell_le R H.le le_rfl H.le_k hK hT h0 h0' hη hη'
      (mem_bondsIn.2 ⟨mem_sdiff.2 ⟨h4.1, hDA₁ _ h5.1⟩, mem_sdiff.2 ⟨h4.2, hDA₁ _ h5.2⟩⟩))
  · obtain ⟨a, rfl⟩ := pre a
    have h4 := mem_bondsIn.1 ((icompl a).1 (mem_bondsIn.2 ⟨mem_compl.2 i1, mem_compl.2 i2⟩))
    exact (dev_pushField Γ V V' a).trans (by rw [hout a (memD a ha) (mem_compl.1 h4.1) (mem_compl.1 h4.2)]; exact hone _)
  · have hx : plaqCorners x μ ν ⊆ (surfaceNbhd A₂).image Γ.site := fun y hy => by
      simp only [plaqCorners, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      exacts [c1, c2, c3, c4]
    have h5 := norm_plaq_pushField_le Γ h0 hs hx
    have h6 := norm_plaq_pushField_le Γ h0' hs' hx
    rw [plaq_eq] at h5 h6
    have h7 := dev_plaquette_le (pushField Γ V μ x) (pushField Γ V ν (x + unit _ μ)) (pushField Γ V μ (x + unit _ ν)) (pushField Γ V ν x)
      (pushField Γ V' μ x) (pushField Γ V' ν (x + unit _ μ)) (pushField Γ V' μ (x + unit _ ν)) (pushField Γ V' ν x)
    refine h7.trans (add_le_add le_rfl ((add_le_add h5 h6).trans (le_of_eq (by ring))))
  · obtain ⟨a, rfl⟩ := pre a
    refine (dev_pushField Γ V V' a).trans ?_
    rw [hT a (mem_layerTree.2 (Or.inr (Or.inl ⟨rfl, (LatticeSymm.mem_pullbackBonds _).2 (by rw [← e1] at ha; exact ha)⟩)))]
    exact hone _
  · have hb1 : Γ.imageBond b ∉ bondsIn (Cubes.box x₀ ℓv) := fun h => by
      have h2 := mem_bondsIn.1 ((ibox b).1 h)
      exact hb.elim (fun h3 => h3.2 h2.2) fun h3 => h3.1 h2.1
    have hb2 : Γ.imageBond b ∉ bondsIn (Cubes.box x₀ ℓv)ᶜ := fun h => by
      have h2 := mem_bondsIn.1 ((icompl b).1 h)
      exact hb.elim (fun h3 => mem_compl.1 h2.1 h3.1) fun h3 => mem_compl.1 h2.2 h3.2
    by_cases hy : (Γ.imageBond b).2 ∈ Cubes.box x₀ ℓv
    · exact Or.inl ⟨hy, fun h => hb1 (mem_bondsIn.2 ⟨hy, h⟩)⟩
    · exact Or.inr ⟨hy, by_contra fun h => hb2 (mem_bondsIn.2 ⟨mem_compl.2 hy, mem_compl.2 h⟩)⟩

/-- **The distance of two fields on the bonds of `𝐁₀`** (Core, `lem:box-tree-values`(i)): let the averages of `U` and `U'` agree on the tree `T^r_0`, and near the box on the bonds of the layer
`n` with no end in the box. Let their plaquettes be at most `η_i`, `η'_i` in the shell of the layer `i`, on the outermost points of the next box, and near the surface of the box. Then on a
bond of `𝐁₀` of the layer `i` they differ by at most `C₀K³` times the bounds of the layers `i` and `i - 1`, and by `C₀K²` times these if the bond has both ends in the box, where the
boxes have at most `K` points on a side. -/
theorem Label.IsSmallOld.exists_dev_boxBonds_le [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c C₀ : ℝ, 0 < c ∧ 0 < C₀ ∧ ∀ {C : CubeSystem}, C.L = L → 28 ≤ C.L → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X)
      (hL : 28 ≤ C.L) (R : SignedPerm (Fin 4)) {K : ℕ}, 1 ≤ K →
      (∀ i (hi : i ≤ C.k), P.oldOrder n ≤ i → i ≤ n →
        SidesLE K ((C.toScales.pointsAt i hi (ℓ.boxQ P.toOperationParams X (i + 1))).image (LatticeSymm.ofSignedPerm R : LatticeSymm (C.cellNum i)).site)) →
      ∀ {U U' : GField G C.size},
      (∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.boxTree P.toOperationParams X R i hi, fieldAverage C.toScales hr i hi U b.1 b.2 = fieldAverage C.toScales hr i hi U' b.1 b.2) →
      (∀ b ∈ bondsIn (surfaceNbhd (C.toScales.pointsAt n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X))), b.2 ∉ C.toScales.pointsAt n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X) →
        b.2 + unit _ b.1 ∉ C.toScales.pointsAt n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X) → fieldAverage C.toScales hr n ℓ.ord_le U b.1 b.2 = fieldAverage C.toScales hr n ℓ.ord_le U' b.1 b.2) →
      ∀ {η η' : ℕ → ℝ}, (∀ i, 0 ≤ η i ∧ 0 ≤ η' i) → (∀ i ≤ n, η i ≤ c ∧ η' i ≤ c) →
      (∀ i (hi : i ≤ C.k), P.oldOrder n ≤ i → i ≤ n → ∀ p ∈ plaquettesIn (C.toScales.pointsAt i hi (ℓ.boxQ P.toOperationParams X (i + 1)) \ C.toScales.pointsAt i hi (ℓ.boxQ P.toOperationParams X i)),
        (plaqDev (fieldAverage C.toScales hr i hi U) p : ℝ) ≤ η i ∧ (plaqDev (fieldAverage C.toScales hr i hi U') p : ℝ) ≤ η' i) →
      (∀ i (hi : i ≤ C.k), P.oldOrder n < i → i ≤ n → ∀ p ∈ plaquettesIn (boxOuter (C.toScales.pointsAt i hi (ℓ.boxQ P.toOperationParams X (i + 1))) (C.toScales.pointsAt i hi (ℓ.boxQ P.toOperationParams X i))),
        (plaqDev (fieldAverage C.toScales hr i hi U) p : ℝ) ≤ η i ∧ (plaqDev (fieldAverage C.toScales hr i hi U') p : ℝ) ≤ η' i) →
      (∀ p ∈ plaquettesIn (surfaceNbhd (C.toScales.pointsAt n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X))),
        (plaqDev (fieldAverage C.toScales hr n ℓ.ord_le U) p : ℝ) ≤ η n ∧ (plaqDev (fieldAverage C.toScales hr n ℓ.ord_le U') p : ℝ) ≤ η' n) →
      ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi,
        dev (fieldAverage C.toScales hr i hi U b.1 b.2 * (fieldAverage C.toScales hr i hi U' b.1 b.2)⁻¹) ≤ C₀ * K ^ 3 * (η i + η' i + (η (i - 1) + η' (i - 1))) ∧
        ((C.cells i hi).centre b.2 ∈ ℓ.treatedBox P.toOperationParams X → (C.cells i hi).centre (b.2 + unit _ b.1) ∈ ℓ.treatedBox P.toOperationParams X →
          dev (fieldAverage C.toScales hr i hi U b.1 b.2 * (fieldAverage C.toScales hr i hi U' b.1 b.2)⁻¹) ≤ C₀ * K ^ 2 * (η i + η' i + (η (i - 1) + η' (i - 1)))) := by
  classical
  obtain ⟨c, hc, hcross⟩ := Scales.IsLayerBoxes.exists_dev_crossing_le (N := N) hr hG
  have hsN : (0 : ℝ) ≤ Real.sqrt N := Real.sqrt_nonneg _
  refine ⟨c / ((L : ℝ) ^ 2 * Real.sqrt N + 1), Real.sqrt N * (60 * L ^ 2 + 40) + 1, by positivity, by positivity, ?_⟩
  intro C hCL _ n ℓ P X hX hL R K hK1 hK U U' hT hout η η' h0 hηc hsh hbo hsu i hi b hb
  subst hCL
  have H : C.toScales.IsLayerBoxes (P.oldOrder n) n (ℓ.boxQ P.toOperationParams X) := hX.isLayerBoxes_boxShell hL
  have hK1r : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hL1 : (1 : ℝ) ≤ (C.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast C.L_pos)
  have hK23 : (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 3 := pow_le_pow_right₀ hK1r (by norm_num)
  have htree : ∀ j (hj : j ≤ C.k), P.oldOrder n ≤ j → j ≤ n → ∀ a ∈ C.toScales.layerTree (P.oldOrder n) n (ℓ.boxQ P.toOperationParams X) (fun _ => LatticeSymm.ofSignedPerm R) j hj,
      fieldAverage C.toScales hr j hj U a.1 a.2 = fieldAverage C.toScales hr j hj U' a.1 a.2 := fun j hj h1 h2 a ha => hT j hj a (by rw [← layerTree_boxShell R hj h1 h2]; exact ha)
  have hηL : ∀ j ≤ n, (C.L : ℝ) ^ 2 * (Real.sqrt N * η j) ≤ c ∧ (C.L : ℝ) ^ 2 * (Real.sqrt N * η' j) ≤ c := fun j hj => by
    have key : ∀ x, 0 ≤ x → x ≤ c / ((C.L : ℝ) ^ 2 * Real.sqrt N + 1) → (C.L : ℝ) ^ 2 * (Real.sqrt N * x) ≤ c := fun x hx h => by
      rw [le_div_iff₀ (by positivity)] at h
      linarith only [h, hx]
    exact ⟨key _ (h0 j).1 (hηc j hj).1, key _ (h0 j).2 (hηc j hj).2⟩
  obtain ⟨S, hS⟩ : ∃ S, S = η i + η' i + (η (i - 1) + η' (i - 1)) := ⟨_, rfl⟩
  have s1 := h0 i
  have s2 := h0 (i - 1)
  have hS0 : 0 ≤ S := by rw [hS]; linarith only [s1.1, s1.2, s2.1, s2.2]
  have hS1 : η i + η' i ≤ S := by rw [hS]; linarith only [s2.1, s2.2]
  have hS2 : η (i - 1) + η' (i - 1) ≤ S := by rw [hS]; linarith only [s1.1, s1.2]
  rw [← hS]
  have hboth : ∀ {x : ℝ}, x ≤ (Real.sqrt N * (60 * C.L ^ 2 + 40) + 1) * K ^ 2 * S → ∀ (p : Prop), x ≤ (Real.sqrt N * (60 * C.L ^ 2 + 40) + 1) * K ^ 3 * S ∧ (p → x ≤ (Real.sqrt N * (60 * C.L ^ 2 + 40) + 1) * K ^ 2 * S) :=
    fun h _ => ⟨h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK23 (by positivity)) hS0), fun _ => h⟩
  rw [← and_imp]
  obtain ⟨hhi, hin, h3⟩ := hX.mem_boxBonds_cases hL hb
  rcases h3 with h3 | ⟨hhi', h3⟩ | ⟨rfl, h3⟩
  · -- a bond of the shell
    refine hboth ?_ _
    refine (H.dev_shell_le R hhi hin hi (hK i hi hhi hin) (htree i hi hhi hin) (h0 i).1 (h0 i).2 (fun p hp => (hsh i hi hhi hin p hp).1) (fun p hp => (hsh i hi hhi hin p hp).2) h3).trans ?_
    have e1 := mul_le_mul_of_nonneg_left hS1 (by positivity : 0 ≤ Real.sqrt N * (5 * (K : ℝ) ^ 2))
    have e2 : 0 ≤ (Real.sqrt N * (60 * C.L ^ 2 + 35) + 1) * K ^ 2 * S := by positivity
    linarith only [e1, e2]
  · -- a bond which enters the next box
    refine hboth ?_ _
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have hj : j ≤ C.k := (Nat.le_succ j).trans hi
    have hav : ∀ V : GField G C.size, fieldAverage C.toScales hr (j + 1) hi V = stepAverage C.toScales hr j hi (fieldAverage C.toScales hr j hj V) := fun V => fieldAverage_succ _ _ hi V
    have key := hcross H R (Nat.lt_succ_iff.1 hhi') hin hi (hK (j + 1) hi hhi hin) (hK j hj (Nat.lt_succ_iff.1 hhi') (by omega)) (htree (j + 1) hi hhi hin) (htree j hj (Nat.lt_succ_iff.1 hhi') (by omega))
      (fun a _ => by rw [hav]) (fun a _ => by rw [hav]) (h0 (j + 1)).1 (h0 (j + 1)).2 (h0 j).1 (h0 j).2 (hηL j (by omega)).1 (hηL j (by omega)).2
      (fun p hp => (hbo (j + 1) hi hhi' hin p hp).1) (fun p hp => (hbo (j + 1) hi hhi' hin p hp).2) (fun p hp => (hsh j hj (Nat.lt_succ_iff.1 hhi') (by omega) p hp).1)
      (fun p hp => (hsh j hj (Nat.lt_succ_iff.1 hhi') (by omega) p hp).2) b h3
    refine key.trans ?_
    rw [Nat.add_sub_cancel] at hS2
    have e1 := mul_le_mul_of_nonneg_left hS1 (by positivity : 0 ≤ Real.sqrt N * (40 * (K : ℝ) ^ 2))
    have e2 := mul_le_mul_of_nonneg_left hS2 (by positivity : 0 ≤ Real.sqrt N * (60 * (C.L : ℝ) ^ 2 * K ^ 2))
    have e3 : 0 ≤ (K : ℝ) ^ 2 * S := by positivity
    linarith only [e1, e2, e3]
  · -- a bond which leaves the box
    have hbox : ∀ {y : Site (C.cellNum i)}, y ∈ C.toScales.pointsAt i H.le_k (ℓ.boxQ P.toOperationParams X (i + 1)) ↔ (C.cells i hi).centre y ∈ ℓ.treatedBox P.toOperationParams X := fun {y} => by
      rw [Scales.mem_pointsAt, Label.IsSmallOld.boxQ_top]
    refine ⟨?_, fun h => ?_⟩
    · have hQt : C.toScales.pointsAt i ℓ.ord_le (ℓ.treatedBox P.toOperationParams X) = C.toScales.pointsAt i H.le_k (ℓ.boxQ P.toOperationParams X (i + 1)) := by rw [Label.IsSmallOld.boxQ_top]
      rw [hQt] at hout hsu
      refine (H.dev_outward_le R (hK i hi hhi le_rfl) (htree i hi hhi le_rfl) hout (h0 i).1 (h0 i).2 (fun p hp => (hsh i hi hhi le_rfl p hp).1) (fun p hp => (hsh i hi hhi le_rfl p hp).2)
        (fun p hp => (hsu p hp).1) (fun p hp => (hsu p hp).2) (h3.imp (fun h => ⟨hbox.2 h.1, fun h' => h.2 (hbox.1 h')⟩) fun h => ⟨fun h' => h.1 (hbox.1 h'), hbox.2 h.2⟩)).trans ?_
      have e1 : (4 * K + 2 : ℝ) * (5 * K ^ 2 + 1) ≤ 36 * K ^ 3 := by
        have a1 : (K : ℝ) ≤ K ^ 3 := le_self_pow₀ hK1r (by norm_num)
        have a2 : (1 : ℝ) ≤ K ^ 3 := one_le_pow₀ hK1r
        linarith only [a1, a2, hK23]
      have e2 := mul_le_mul e1 (mul_le_mul_of_nonneg_left hS1 hsN) (mul_nonneg hsN (add_nonneg s1.1 s1.2)) (by positivity)
      have e3 : 0 ≤ (Real.sqrt N * (60 * C.L ^ 2 + 4) + 1) * K ^ 3 * S := by positivity
      linarith only [e2, e3]
    · rcases h3 with h3 | h3
      · exact absurd h.2 h3.2
      · exact absurd h.1 h3.1

end CoreLean.WilsonLoop
