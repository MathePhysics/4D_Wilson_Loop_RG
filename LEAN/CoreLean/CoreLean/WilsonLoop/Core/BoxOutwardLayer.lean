module

public import CoreLean.WilsonLoop.Core.BoxOutwardBonds
public import CoreLean.WilsonLoop.Core.BoxTreeLinear
public import CoreLean.WilsonLoop.Core.BoxFormBound
public import CoreLean.WilsonLoop.Core.CellCentreDistance
public import CoreLean.WilsonLoop.Core.CubeProblemSymm
public import CoreLean.SFBoundsSetup

/-!
# The bonds of the last layer which leave the box

The bonds of the lattice `T^{(n)}` from a point of the box `Λ_X` to a point outside it belong to `𝐁₀`. A function on the bonds near the surface of a box of the torus which vanishes on
the bonds outside the box and on the root of the tree of the box is bounded on them by its values in the box and by its curvature.

* `outward_box_le`: the bound for nonnegative numbers on the bonds, in the coordinates of the box.
* `norm_outward_le`: the bound of a function by its curvature.
* `Scales.IsLayerBoxes.sq_norm_outward_le_of_form`: the bound by the curvature of a form whose averages are the function.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open AxialReference LatticePaths BoxOutward Blocks

local notation "pt" => CoreLean.pt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : ℕ} [NeZero M]

/-- The point `x₀ + m` lies in the box at `x₀` if and only if `m` does, for `m` at the distance at most one from it. -/
theorem ofs_mem_box_iff {x₀ : Site M} {ℓ : Fin 4 → ℕ} (hℓ : ∀ μ, ℓ μ < M) {m : Fin 4 → ℤ} (hm : ∀ ν, -1 ≤ m ν ∧ m ν ≤ ℓ ν) : ofs x₀ m ∈ Cubes.box x₀ ℓ ↔ Inside ℓ m := by
  constructor
  · intro h ν
    obtain ⟨m', h1, -, h2⟩ := exists_pt_eq_of_mem_box h
    have h3 := congrFun h2 ν
    simp only [ofs, CoreLean.pt, Pi.add_apply] at h3
    have h4 : (((m ν - m' ν : ℤ)) : ZMod M) = 0 := by
      push_cast
      rw [sub_eq_zero]
      exact add_left_cancel h3
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h4
    have h5 := h1 ν
    have h6 := hℓ ν
    have h7 := hm ν
    have h8 : k = 0 := by
      by_contra h9
      rcases lt_or_gt_of_ne h9 with h10 | h10
      · have : (M : ℤ) * k ≤ M * (-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      · have : (M : ℤ) * 1 ≤ M * k := mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
    rw [h8, mul_zero] at hk
    omega
  · intro h
    have h1 : ofs x₀ m = pt x₀ fun ν => (m ν).toNat := by
      funext ν
      have h2 : ((m ν).toNat : ℤ) = m ν := Int.toNat_of_nonneg (h ν).1
      simp only [ofs, CoreLean.pt, Pi.add_apply]
      rw [← Int.cast_natCast (R := ZMod M), h2]
    rw [h1]
    exact (pt_mem_box_iff fun ν => by have := h ν; have := hℓ ν; omega).2 fun ν => by have := h ν; omega

/-- A plaquette with its four corners in a set. -/
theorem mem_plaquettesIn_of_corners {D : Finset (Site M)} {x : Site M} {μ ν : Fin 4} (h : μ < ν) (h1 : x ∈ D) (h2 : x + unit M μ ∈ D) (h3 : x + unit M ν ∈ D)
    (h4 : x + unit M μ + unit M ν ∈ D) : (x, μ, ν) ∈ plaquettesIn D := by
  refine mem_plaquettesIn.2 ⟨h, fun z hz => ?_⟩
  simp only [plaqCorners, mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> assumption

/-- The points near the surface of a box have points of the box and points outside it at the distance at most one. -/
theorem BoxOutward.Near.exists_near {x₀ : Site M} {ℓ : Fin 4 → ℕ} (hℓ : ∀ μ, ℓ μ < M) (h1 : ∀ μ, 1 ≤ ℓ μ) {m : Fin 4 → ℤ} (hm : Near ℓ m) :
    (∃ y ∈ Cubes.box x₀ ℓ, dinf y (ofs x₀ m) ≤ 1) ∧ ∃ y ∉ Cubes.box x₀ ℓ, dinf y (ofs x₀ m) ≤ 1 := by
  have hd : ∀ m' : Fin 4 → ℤ, (∀ ν, |m' ν - m ν| ≤ 1) → dinf (ofs x₀ m') (ofs x₀ m) ≤ 1 := fun m' h => by
    refine dinf_le_iff.2 fun ν => ?_
    have h2 : ofs x₀ m' ν - ofs x₀ m ν = ((m' ν - m ν : ℤ) : ZMod M) := by simp [ofs]
    rw [h2]
    have h3 := h ν
    refine (cd_intCast_le _).trans ?_
    rw [abs_le] at h3
    omega
  obtain ⟨hm1, ν, hν⟩ := hm
  constructor
  · refine ⟨ofs x₀ fun i => max 0 (min (m i) (ℓ i - 1)), (ofs_mem_box_iff hℓ fun i => ?_).2 fun i => ?_, hd _ fun i => ?_⟩ <;>
      · have := hm1 i; have := h1 i
        first | omega | (rw [abs_le]; omega)
  · have hc := h1 ν
    rcases hν with hν | hν
    · refine ⟨ofs x₀ (Function.update m ν (-1)), fun h => ?_, hd _ fun i => ?_⟩
      · have h2 := (ofs_mem_box_iff hℓ fun i => ?_).1 h ν
        · simp at h2
        · rcases eq_or_ne i ν with rfl | hi <;> simp_all <;> omega
      · have := hm1 i
        rcases eq_or_ne i ν with rfl | hi
        · rw [Function.update_self, abs_le]; omega
        · rw [Function.update_of_ne hi]; simp
    · refine ⟨ofs x₀ (Function.update m ν (ℓ ν)), fun h => ?_, hd _ fun i => ?_⟩
      · have h2 := (ofs_mem_box_iff hℓ fun i => ?_).1 h ν
        · simp at h2
        · rcases eq_or_ne i ν with rfl | hi <;> simp_all <;> omega
      · have := hm1 i
        rcases eq_or_ne i ν with rfl | hi
        · rw [Function.update_self, abs_le]; omega
        · rw [Function.update_of_ne hi]; simp

/-- **The bonds which leave a box of the torus, for nonnegative numbers.** Let `D` contain the points near the surface of the box at `x₀` with the sides `ℓ`, of at most `K` points. Let the
numbers `f` on the bonds of `D` be at most `κ` on those with both ends in the box, zero on those with no end in it and on its root, and let one number around each plaquette be at most the sum
of the three others and of `e`. Then `f ≤ (4K + 2)(κ + e)` on the bonds with one end in the box. -/
theorem outward_box_le {x₀ : Site M} {ℓ : Fin 4 → ℕ} (hℓ : ∀ μ, ℓ μ < M) (h1 : ∀ μ, 1 ≤ ℓ μ) {K : ℕ} (hK : ∀ μ, ℓ μ ≤ K) {D : Finset (Site M)} (hD : ∀ m, Near ℓ m → ofs x₀ m ∈ D)
    {f : Fin 4 × Site M → ℝ} {κ e : ℝ} (hκ : 0 ≤ κ) (he : 0 ≤ e) (hin : ∀ b ∈ bondsIn D, b.2 ∈ Cubes.box x₀ ℓ → b.2 + unit M b.1 ∈ Cubes.box x₀ ℓ → f b ≤ κ)
    (hout : ∀ b ∈ bondsIn D, b.2 ∉ Cubes.box x₀ ℓ → b.2 + unit M b.1 ∉ Cubes.box x₀ ℓ → f b = 0)
    (hcurv : ∀ μ ν x, μ ≠ ν → x ∈ D → x + unit M μ ∈ D → x + unit M ν ∈ D → x + unit M μ + unit M ν ∈ D → f (μ, x + unit M ν) ≤ f (μ, x) + f (ν, x + unit M μ) + f (ν, x) + e)
    (hroot : ∀ b ∈ axialRoot (Cubes.box x₀ ℓ), f b = 0) {μ : Fin 4} {y : Site M}
    (hb : (y ∈ Cubes.box x₀ ℓ ∧ y + unit M μ ∉ Cubes.box x₀ ℓ) ∨ (y ∉ Cubes.box x₀ ℓ ∧ y + unit M μ ∈ Cubes.box x₀ ℓ)) : f (μ, y) ≤ (4 * K + 2) * (κ + e) := by
  have shift : ∀ (m : Fin 4 → ℤ) μ, ofs x₀ (m + Pi.single μ 1) = ofs x₀ m + unit M μ := fun m μ => by rw [ofs_add_single, one_smul]
  have bD : ∀ μ m, Near ℓ m → Near ℓ (m + Pi.single μ 1) → (μ, ofs x₀ m) ∈ bondsIn D := fun μ m h2 h3 => mem_bondsIn.2 ⟨hD m h2, by rw [← shift]; exact hD _ h3⟩
  have H : SurfaceBound ℓ (fun μ m => f (μ, ofs x₀ m)) κ e := by
    refine ⟨fun μ m n1 n2 i1 i2 => ?_, fun μ m n1 n2 i1 i2 => ?_, fun μ ν m hμν n1 n2 n3 n4 => ?_, ?_⟩
    · exact hin _ (bD μ m n1 n2) ((ofs_mem_box_iff hℓ n1.1).2 i1) (by rw [← shift]; exact (ofs_mem_box_iff hℓ n2.1).2 i2)
    · exact hout _ (bD μ m n1 n2) (fun h => i1 ((ofs_mem_box_iff hℓ n1.1).1 h)) (by rw [← shift]; exact fun h => i2 ((ofs_mem_box_iff hℓ n2.1).1 h))
    · have c2 := hD _ n2
      have c3 := hD _ n3
      have c4 := hD _ n4
      rw [shift] at c2 c3
      rw [shift, shift] at c4
      have h := hcurv μ ν _ hμν (hD _ n1) c2 c3 c4
      rwa [← shift, ← shift] at h
    · refine hroot _ ?_
      have h3 := (sub_unit_mem_axialRoot_box_iff (x₀ := x₀) hℓ (m' := fun _ => 0) (fun μ => h1 μ) 0).2 ⟨rfl, fun _ => rfl⟩
      have h4 : ofs x₀ (-Pi.single 0 1) = pt x₀ (fun _ => 0) - unit M 0 := by
        rw [eq_sub_iff_add_eq, ← shift, neg_add_cancel]
        funext i; simp [ofs, CoreLean.pt]
      rwa [h4]
  have toInt : ∀ y ∈ Cubes.box x₀ ℓ, ∃ m, Inside ℓ m ∧ y = ofs x₀ m := fun y hy => by
    obtain ⟨m', h2, -, rfl⟩ := exists_pt_eq_of_mem_box hy
    exact ⟨fun ν => m' ν, fun ν => ⟨Int.natCast_nonneg _, Int.ofNat_lt.2 (h2 ν)⟩, by funext i; simp [ofs, CoreLean.pt]⟩
  rcases hb with ⟨hy, hy'⟩ | ⟨hy, hy'⟩
  · obtain ⟨m, hm, rfl⟩ := toInt y hy
    refine H.crossing_le hκ he hK (Or.inl ⟨hm, fun h => hy' ?_⟩)
    rw [← shift]
    exact (ofs_mem_box_iff hℓ fun ν => by have := h ν; omega).2 h
  · obtain ⟨m, hm, hm'⟩ := toInt _ hy'
    have e1 : m - Pi.single μ 1 + Pi.single μ 1 = m := sub_add_cancel _ _
    have e2 : y = ofs x₀ (m - Pi.single μ 1) := by
      refine add_right_cancel (b := unit M μ) ?_
      rw [← shift, e1, hm']
    rw [e2]
    refine H.crossing_le hκ he hK (Or.inr ⟨fun h => hy ?_, by rw [e1]; exact hm⟩)
    rw [e2]
    exact (ofs_mem_box_iff hℓ fun ν => by have := h ν; omega).2 h

/-- The points at the distance at most one from a box and from its complement are those near its surface, in the coordinates of a symmetry. -/
theorem ofs_mem_image_of_near (Γ : LatticeSymm M) {A D : Finset (Site M)} {x₀ : Site M} {ℓ : Fin 4 → ℕ} (hℓ : ∀ μ, ℓ μ < M) (h1 : ∀ μ, 1 ≤ ℓ μ) (hA : A.image Γ.site = Cubes.box x₀ ℓ)
    (hD : ∀ y, (∃ y' ∈ A, dinf y' y ≤ 1) → (∃ y' ∉ A, dinf y' y ≤ 1) → y ∈ D) (m : Fin 4 → ℤ) (hm : Near ℓ m) : ofs x₀ m ∈ D.image Γ.site := by
  have memA : ∀ x, Γ.site x ∈ Cubes.box x₀ ℓ ↔ x ∈ A := fun x => by rw [← hA]; exact Γ.site_mem_image_site
  obtain ⟨⟨y, hy, hy1⟩, z, hz, hz1⟩ := hm.exists_near (x₀ := x₀) hℓ h1
  obtain ⟨x, hx⟩ : ∃ x, Γ.site x = ofs x₀ m := Γ.siteEquiv.surjective _
  obtain ⟨y, rfl⟩ : ∃ y', Γ.site y' = y := Γ.siteEquiv.surjective _
  obtain ⟨z, rfl⟩ : ∃ z', Γ.site z' = z := Γ.siteEquiv.surjective _
  rw [← hx, LatticeSymm.dinf_site] at hy1 hz1
  rw [← hx]
  exact mem_image_of_mem _ (hD x ⟨y, (memA y).1 hy, hy1⟩ ⟨z, fun h => hz ((memA z).2 h), hz1⟩)

/-- **The bonds which leave a box of the torus.** Let `A` be a box with sides of at most `K` points, shorter than the torus, in the coordinates of a symmetry `Γ`, and `D` a set which
contains the points at the distance at most one from `A` and from its complement. Let `B` be at most `κ` on the bonds of `D` with both ends in `A`, zero on those with no end in `A` and
on the root of the tree of `A`, and let its curvature in `D` have the energy at most `e²`. Then `‖B‖ ≤ (4K + 2)(κ + e)` on the bonds with one end in `A`. -/
theorem norm_outward_le (Γ : LatticeSymm M) {A D : Finset (Site M)} {x₀ : Site M} {ℓ : Fin 4 → ℕ} (hℓ : ∀ μ, ℓ μ < M) (h1 : ∀ μ, 1 ≤ ℓ μ) (hA : A.image Γ.site = Cubes.box x₀ ℓ)
    {K : ℕ} (hK : ∀ μ, ℓ μ ≤ K) (hD : ∀ y, (∃ y' ∈ A, dinf y' y ≤ 1) → (∃ y' ∉ A, dinf y' y ≤ 1) → y ∈ D) {B : Fin 4 × Site M → E} {κ e : ℝ} (hκ : 0 ≤ κ) (he : 0 ≤ e)
    (hin : ∀ b ∈ bondsIn D, b.2 ∈ A → b.2 + unit M b.1 ∈ A → ‖B b‖ ≤ κ) (hout : ∀ b ∈ bondsIn D, b.2 ∉ A → b.2 + unit M b.1 ∉ A → B b = 0)
    (hcurv : curvatureEnergyOn B (plaquettesIn D) ≤ e ^ 2) (hroot : ∀ b ∈ Γ.pullbackBonds (axialRoot (A.image Γ.site)), B b = 0)
    {b : Fin 4 × Site M} (hb : (b.2 ∈ A ∧ b.2 + unit M b.1 ∉ A) ∨ (b.2 ∉ A ∧ b.2 + unit M b.1 ∈ A)) : ‖B b‖ ≤ (4 * K + 2) * (κ + e) := by
  classical
  obtain ⟨B', hB'⟩ : ∃ B', B' = Γ.fieldEquiv E B := ⟨_, rfl⟩
  have hBn : ∀ a, ‖B' (Γ.imageBond a)‖ = ‖B a‖ := fun a => by rw [hB', Γ.fieldEquiv_apply_imageBond, Γ.norm_dirSign_smul]
  have memA : ∀ x, Γ.site x ∈ Cubes.box x₀ ℓ ↔ x ∈ A := fun x => by rw [← hA]; exact Γ.site_mem_image_site
  have pre : ∀ a : Fin 4 × Site M, ∃ a', Γ.imageBond a' = a := fun a => ⟨Γ.preBond a, Γ.imageBond_preBond a⟩
  have memD : ∀ a, Γ.imageBond a ∈ bondsIn (D.image Γ.site) → a ∈ bondsIn D := fun a =>
    (Γ.imageBond_mem_bondsIn_iff (W := D.image Γ.site) (W' := D) (fun x => Γ.site_mem_image_site.symm) a).1
  have ibox : ∀ a, Γ.imageBond a ∈ bondsIn (Cubes.box x₀ ℓ) ↔ a ∈ bondsIn A := fun a =>
    Γ.imageBond_mem_bondsIn_iff (W := Cubes.box x₀ ℓ) (W' := A) (fun x => (memA x).symm) a
  have icompl : ∀ a, Γ.imageBond a ∈ bondsIn (Cubes.box x₀ ℓ)ᶜ ↔ a ∈ bondsIn Aᶜ := fun a =>
    Γ.imageBond_mem_bondsIn_iff (W := (Cubes.box x₀ ℓ)ᶜ) (W' := Aᶜ) (fun x => by rw [mem_compl, mem_compl, memA]) a
  have hcu : ∀ p ∈ plaquettesIn (D.image Γ.site), ‖bondCurvature B' p.2.1 p.2.2 p.1‖ ≤ e := fun p hp => by
    refine le_of_sq_le_sq ?_ he
    rw [← curvatureEnergyOn_fieldEquiv Γ, ← hB'] at hcurv
    exact (single_le_sum (f := fun p : Site M × Fin 4 × Fin 4 => ‖bondCurvature B' p.2.1 p.2.2 p.1‖ ^ 2) (fun _ _ => sq_nonneg _) hp).trans hcurv
  rw [← hBn b]
  refine outward_box_le hℓ h1 hK (ofs_mem_image_of_near Γ hℓ h1 hA hD) (f := fun a => ‖B' a‖) hκ he (fun a ha i1 i2 => ?_) (fun a ha i1 i2 => ?_) (fun μ ν x hμν c1 c2 c3 c4 => ?_)
    (fun a ha => ?_) (μ := (Γ.imageBond b).1) (y := (Γ.imageBond b).2) ?_
  · obtain ⟨a, rfl⟩ := pre a
    have h4 := mem_bondsIn.1 ((ibox a).1 (mem_bondsIn.2 ⟨i1, i2⟩))
    exact (hBn a).trans_le (hin a (memD a ha) h4.1 h4.2)
  · obtain ⟨a, rfl⟩ := pre a
    have h4 := mem_bondsIn.1 ((icompl a).1 (mem_bondsIn.2 ⟨mem_compl.2 i1, mem_compl.2 i2⟩))
    exact (hBn a).trans (by rw [hout a (memD a ha) (mem_compl.1 h4.1) (mem_compl.1 h4.2), norm_zero])
  · have h : ‖(B' (ν, x + unit M μ) - B' (ν, x)) - (B' (μ, x + unit M ν) - B' (μ, x))‖ ≤ e := by
      change ‖bondCurvature B' μ ν x‖ ≤ e
      rcases lt_or_gt_of_ne hμν with h2 | h2
      · exact hcu (x, μ, ν) (mem_plaquettesIn_of_corners h2 c1 c2 c3 c4)
      · rw [bondCurvature_swap, norm_neg]
        exact hcu (x, ν, μ) (mem_plaquettesIn_of_corners h2 c1 c3 c2 (by rwa [add_right_comm] at c4))
    have e1 : B' (μ, x + unit M ν) = B' (μ, x) + B' (ν, x + unit M μ) - B' (ν, x) - ((B' (ν, x + unit M μ) - B' (ν, x)) - (B' (μ, x + unit M ν) - B' (μ, x))) := by abel
    change ‖B' (μ, x + unit M ν)‖ ≤ _
    rw [e1]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) h)
  · obtain ⟨a, rfl⟩ := pre a
    exact (hBn a).trans (by rw [hroot a ((LatticeSymm.mem_pullbackBonds _).2 (by rwa [hA])), norm_zero])
  · have hb1 : Γ.imageBond b ∉ bondsIn (Cubes.box x₀ ℓ) := fun h => by
      have h2 := mem_bondsIn.1 ((ibox b).1 h)
      exact hb.elim (fun h3 => h3.2 h2.2) fun h3 => h3.1 h2.1
    have hb2 : Γ.imageBond b ∉ bondsIn (Cubes.box x₀ ℓ)ᶜ := fun h => by
      have h2 := mem_bondsIn.1 ((icompl b).1 h)
      exact hb.elim (fun h3 => mem_compl.1 h2.1 h3.1) fun h3 => mem_compl.1 h2.2 h3.2
    by_cases hy : (Γ.imageBond b).2 ∈ Cubes.box x₀ ℓ
    · exact Or.inl ⟨hy, fun h => hb1 (mem_bondsIn.2 ⟨hy, h⟩)⟩
    · exact Or.inr ⟨hy, by_contra fun h => hb2 (mem_bondsIn.2 ⟨mem_compl.2 hy, mem_compl.2 h⟩)⟩

/-! ### The bound by the curvature of a form -/

section Form

open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : Scales} {h n : ℕ} {Q : ℕ → Finset (Site S.size)}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The points at the distance at most one from a set and from its complement. -/
noncomputable def surfaceNbhd (A : Finset (Site M)) : Finset (Site M) := by
  classical
  exact univ.filter fun y => (∃ y' ∈ A, dinf y' y ≤ 1) ∧ ∃ y' ∉ A, dinf y' y ≤ 1

theorem mem_surfaceNbhd {A : Finset (Site M)} {y : Site M} : y ∈ surfaceNbhd A ↔ (∃ y' ∈ A, dinf y' y ≤ 1) ∧ ∃ y' ∉ A, dinf y' y ≤ 1 := by
  classical
  simp [surfaceNbhd]

theorem card_surfaceNbhd_le (A : Finset (Site M)) : (#(surfaceNbhd A) : ℝ) ≤ 256 * #A := by
  classical
  have h1 : surfaceNbhd A ⊆ A.biUnion fun y' => univ.filter fun x => dinf x y' < 2 := fun y hy => by
    obtain ⟨⟨y', hy', h2⟩, -⟩ := mem_surfaceNbhd.1 hy
    exact mem_biUnion.2 ⟨y', hy', mem_filter.2 ⟨mem_univ _, by rw [dinf_comm]; omega⟩⟩
  calc (#(surfaceNbhd A) : ℝ) ≤ ∑ y' ∈ A, (#(univ.filter fun x => dinf x y' < 2) : ℝ) := by exact_mod_cast (card_le_card h1).trans card_biUnion_le
    _ ≤ ∑ _y' ∈ A, (256 : ℝ) := sum_le_sum fun y' _ => (SFBounds.card_near y' 2).trans (by norm_num)
    _ = 256 * #A := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- The points of the last layer near the outer surface of the box lie outside the next box. -/
theorem Scales.IsLayerBoxes.notMem_inner_of_mem_surfaceNbhd (H : S.IsLayerBoxes h n Q) {y : Site (S.cellNum n)}
    (hy : y ∈ surfaceNbhd (S.pointsAt n H.le_k (Q (n + 1)))) : y ∉ S.pointsAt n H.le_k (Q n) := fun hy1 => by
  obtain ⟨-, y', hy', h2⟩ := mem_surfaceNbhd.1 hy
  have h3 := H.sep n H.le le_rfl _ (Scales.mem_pointsAt.1 hy1) _ (mem_compl.2 fun h => hy' (Scales.mem_pointsAt.2 h))
  have h4 := S.dinf_centre_cells H.le_k y y'
  have h5 := Nat.mul_le_mul_left (S.L ^ n) ((dinf_comm _ _).trans_le h2)
  have h6 : S.L ^ n < S.L ^ (n + 1) := Nat.pow_lt_pow_right S.one_lt_L (Nat.lt_succ_self n)
  rw [h4] at h3
  omega

omit [NeZero N] in
/-- **The values on the bonds which leave the box** (Core, the repair of `lem:box-tree-values`(ii) for the bonds of `𝐁₀` which cross the boundary of `Λ_X`, with
`lem:averaged-plaquettes`). -/
theorem Scales.IsLayerBoxes.sq_norm_outward_le_of_form (H : S.IsLayerBoxes h n Q) (R : SignedPerm (Fin 4)) {K : ℕ} (hK1 : 1 ≤ K)
    (hK : SidesLE K ((S.pointsAt n H.le_k (Q (n + 1))).image (LatticeSymm.ofSignedPerm R : LatticeSymm (S.cellNum n)).site)) {A : Fin 4 × Site S.size → Mat}
    {B : Fin 4 × Site (S.cellNum n) → Mat} (hT : ∀ b ∈ S.layerTree h n Q (fun _ => LatticeSymm.ofSignedPerm R) n H.le_k, B b = 0) {ω : ℝ} (h0 : 0 ≤ ω)
    (hrel : ∀ c ∈ bondsIn (S.pointsAt n H.le_k (Q (n + 1)) \ S.pointsAt n H.le_k (Q n)) ∪ bondsIn (surfaceNbhd (S.pointsAt n H.le_k (Q (n + 1)))),
      ‖((S.L : ℝ) ^ n • S.levelAverage Mat n (H.le_k.trans (Nat.le_add_left _ _)) A) c - B c‖ ≤ ω)
    (hout : ∀ c ∈ bondsIn (surfaceNbhd (S.pointsAt n H.le_k (Q (n + 1)))), c.2 ∉ S.pointsAt n H.le_k (Q (n + 1)) → c.2 + unit _ c.1 ∉ S.pointsAt n H.le_k (Q (n + 1)) → B c = 0)
    {W : Finset (Site S.size)} (hW₁ : Q (n + 1) \ Q n ⊆ W) (hW₂ : ∀ x, (S.cells n H.le_k).cubeOf x ∈ surfaceNbhd (S.pointsAt n H.le_k (Q (n + 1))) → x ∈ W)
    {b : Fin 4 × Site (S.cellNum n)} (hb : (b.2 ∈ S.pointsAt n H.le_k (Q (n + 1)) ∧ b.2 + unit _ b.1 ∉ S.pointsAt n H.le_k (Q (n + 1))) ∨
      (b.2 ∉ S.pointsAt n H.le_k (Q (n + 1)) ∧ b.2 + unit _ b.1 ∈ S.pointsAt n H.le_k (Q (n + 1)))) :
    ‖B b‖ ^ 2 ≤ K ^ 4 * (4500 * curvatureEnergyOn A (plaquettesIn W) + 11000000 * K ^ 4 * ω ^ 2) := by
  classical
  have hn : n ≤ S.mT + S.k := H.le_k.trans (Nat.le_add_left _ _)
  obtain ⟨A₂, hA₂⟩ : ∃ A₂, A₂ = S.pointsAt n H.le_k (Q (n + 1)) := ⟨_, rfl⟩
  obtain ⟨A₁, hA₁⟩ : ∃ A₁, A₁ = S.pointsAt n H.le_k (Q n) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = (S.L : ℝ) ^ n • S.levelAverage Mat n hn A := ⟨_, rfl⟩
  obtain ⟨En, hEn⟩ : ∃ En, En = curvatureEnergyOn A (plaquettesIn W) := ⟨_, rfl⟩
  have hE0 : 0 ≤ En := hEn ▸ curvatureEnergyOn_nonneg _ _
  have hK1r : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hDA₁ : ∀ y ∈ surfaceNbhd A₂, y ∉ A₁ := fun y hy => by
    rw [hA₂] at hy; rw [hA₁]; exact H.notMem_inner_of_mem_surfaceNbhd hy
  obtain ⟨x₀, ℓv, hℓ, e1⟩ : ∃ x₀ ℓv, (∀ μ, ℓv μ < S.cellNum n) ∧ A₂.image (LatticeSymm.ofSignedPerm R : LatticeSymm (S.cellNum n)).site = Cubes.box x₀ ℓv := by
    have hu := H.isUnion_outer H.le le_rfl H.le_k
    obtain ⟨x₀, ℓv, -, h1, h2⟩ := (hu.isBox_pointsIn (H.isBox (n + 1) (by have := H.le; omega) (by omega))).exists_eq_box_of_inShortBox
      (hu.inShortBox_pointsIn (H.inShortBox_of_le (by have := H.le; omega) (by omega))) (hu.pointsIn_nonempty (H.nonempty_of_le (by have := H.le; omega) (by omega)))
    have h3 : A₂ = Cubes.box x₀ ℓv := hA₂.trans h2
    rw [h3]
    exact ⟨_, _, fun μ => h1 _, LatticeSymm.image_site_box _ x₀ ℓv⟩
  have hside := hK x₀ ℓv hℓ (by rw [← hA₂]; exact e1)
  have hne : A₂.Nonempty := hA₂ ▸ (H.isUnion_outer H.le le_rfl H.le_k).pointsIn_nonempty (H.nonempty_of_le (by have := H.le; omega) (by omega))
  have h1ℓ : ∀ μ, 1 ≤ ℓv μ := fun μ => by
    obtain ⟨y, hy⟩ := hne.image (LatticeSymm.ofSignedPerm R : LatticeSymm (S.cellNum n)).site
    rw [e1] at hy
    exact (Nat.zero_le _).trans_lt (Cubes.mem_arc.1 (Cubes.mem_box.1 hy μ))
  have hcard : (#A₂ : ℝ) ≤ K ^ 4 := by
    have h1 : #A₂ = #(Cubes.box x₀ ℓv) := by rw [← e1]; exact (card_image_of_injective _ (LatticeSymm.siteEquiv _).injective).symm
    have h2 : #(Cubes.box x₀ ℓv) ≤ K ^ 4 := (Cubes.card_box_le x₀ ℓv).trans ((prod_le_prod' fun μ _ => hside μ).trans (by simp))
    exact_mod_cast h1.trans_le h2
  rw [← hA₁, ← hA₂, ← hβ] at hrel
  rw [← hA₂] at hout hW₂ hb
  rw [← hEn]
  -- the bonds in the box
  have hin : ∀ c ∈ bondsIn (surfaceNbhd A₂), c.2 ∈ A₂ → c.2 + unit _ c.1 ∈ A₂ → ‖B c‖ ≤ K * Real.sqrt (60 * En + 20000 * K ^ 4 * ω ^ 2) := fun c hc h1 h2 => by
    have h3 := mem_bondsIn.1 hc
    have h4 : c ∈ bondsIn (S.pointsAt n H.le_k (Q (n + 1)) \ S.pointsAt n H.le_k (Q n)) := by
      rw [← hA₁, ← hA₂]
      exact mem_bondsIn.2 ⟨mem_sdiff.2 ⟨h1, hDA₁ _ h3.1⟩, mem_sdiff.2 ⟨h2, hDA₁ _ h3.2⟩⟩
    have h5 := H.sq_norm_shell_le_of_form R H.le le_rfl H.le_k hK hT h0 (fun c hc => by rw [← hβ]; exact hrel c (mem_union_left _ (by rw [hA₁, hA₂]; exact hc))) h4
    have h6 : curvatureEnergyOn A (plaquettesIn (Q (n + 1) \ Q n)) ≤ En := hEn ▸ sum_le_sum_of_subset_of_nonneg (plaquettesIn_mono hW₁) fun _ _ _ => sq_nonneg _
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    refine h5.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith only [h6]
  -- the curvature near the surface
  have hcu : curvatureEnergyOn B (plaquettesIn (surfaceNbhd A₂)) ≤ Real.sqrt (2 * En + 131072 * K ^ 4 * ω ^ 2) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    obtain ⟨β', hβ'⟩ : ∃ β' : Fin 4 × Site (S.cellNum n) → Mat, β' = fun c => if c ∈ bondsIn (surfaceNbhd A₂) then B c else β c := ⟨_, rfl⟩
    have h1 : ∀ c, ‖β' c - β c‖ ≤ ω := fun c => by
      rw [hβ']
      dsimp only
      split_ifs with hc
      · rw [norm_sub_rev]; exact hrel c (mem_union_right _ hc)
      · rwa [sub_self, norm_zero]
    have h2 : curvatureEnergyOn B (plaquettesIn (surfaceNbhd A₂)) = curvatureEnergyOn β' (plaquettesIn (surfaceNbhd A₂)) := by
      refine sum_congr rfl fun p hp => ?_
      obtain ⟨-, h3⟩ := mem_plaquettesIn.1 hp
      have c1 : p.1 ∈ surfaceNbhd A₂ := h3 (by simp [plaqCorners])
      have c2 : p.1 + unit _ p.2.1 ∈ surfaceNbhd A₂ := h3 (by simp [plaqCorners])
      have c3 : p.1 + unit _ p.2.2 ∈ surfaceNbhd A₂ := h3 (by simp [plaqCorners])
      have c4 : p.1 + unit _ p.2.1 + unit _ p.2.2 ∈ surfaceNbhd A₂ := h3 (by simp [plaqCorners])
      have hv : ∀ c ∈ bondsIn (surfaceNbhd A₂), β' c = B c := fun c hc => by rw [hβ']; exact ite_eq_left hc
      have b1 := hv (p.2.2, p.1 + unit _ p.2.1) (mem_bondsIn.2 ⟨c2, c4⟩)
      have b2 := hv (p.2.2, p.1) (mem_bondsIn.2 ⟨c1, c3⟩)
      have b3 := hv (p.2.1, p.1 + unit _ p.2.2) (mem_bondsIn.2 ⟨c3, by rw [add_right_comm]; exact c4⟩)
      have b4 := hv (p.2.1, p.1) (mem_bondsIn.2 ⟨c1, c2⟩)
      simp only [unit] at b1 b3
      rw [bondCurvature_apply, bondCurvature_apply, b1, b2, b3, b4]
    have h3 := curvatureEnergyOn_le_of_norm_sub_le h1 (plaquettesIn (surfaceNbhd A₂))
    have h4 : curvatureEnergyOn β (plaquettesIn (surfaceNbhd A₂)) ≤ En := by
      rw [hβ, hEn]
      exact S.curvatureEnergyOn_smul_levelAverage_le _ A fun y hy v hv => hW₂ _ (by rwa [Scales.cubeOf_ofs_levelEmbedding H.le_k y hv])
    have h5 : (#(plaquettesIn (surfaceNbhd A₂)) : ℝ) ≤ 4096 * K ^ 4 := by
      have h6 : (#(plaquettesIn (surfaceNbhd A₂)) : ℝ) ≤ 16 * #(surfaceNbhd A₂) := by exact_mod_cast card_plaquettesIn_le_mul _
      linarith only [h6, card_surfaceNbhd_le A₂, hcard]
    have h7 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 32 * ω ^ 2)
    rw [h2]
    linarith only [h3, h4, h7]
  have key := norm_outward_le (LatticeSymm.ofSignedPerm R) hℓ h1ℓ e1 hside (fun y h1 h2 => mem_surfaceNbhd.2 ⟨h1, h2⟩) (by positivity) (Real.sqrt_nonneg _) hin hout hcu
    (fun c hc => hT c (mem_layerTree.2 (Or.inr (Or.inl ⟨rfl, by rw [hA₂] at hc; exact hc⟩)))) hb
  have h1 := pow_le_pow_left₀ (norm_nonneg _) key 2
  have h2 : ((4 * K + 2 : ℝ)) ^ 2 ≤ 36 * K ^ 2 := by nlinarith only [hK1r]
  have h3 := add_sq_le (a := K * Real.sqrt (60 * En + 20000 * K ^ 4 * ω ^ 2)) (b := Real.sqrt (2 * En + 131072 * K ^ 4 * ω ^ 2))
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h3
  rw [mul_pow] at h1
  refine h1.trans ((mul_le_mul h2 h3 (sq_nonneg _) (by positivity)).trans ?_)
  have h4 : (1 : ℝ) ≤ K ^ 2 := one_le_pow₀ hK1r
  have h5 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ 2 * En + 131072 * K ^ 4 * ω ^ 2)
  have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 72 * K ^ 2)
  have h7 : 0 ≤ (K : ℝ) ^ 4 * En := by positivity
  have h8 : 0 ≤ (K : ℝ) ^ 8 * ω ^ 2 := by positivity
  linarith only [h6, h7, h8]

end Form

end CoreLean.WilsonLoop
