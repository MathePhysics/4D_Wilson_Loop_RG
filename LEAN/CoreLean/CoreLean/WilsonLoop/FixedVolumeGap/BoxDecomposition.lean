module

public import CoreLean.WilsonLoop.FixedVolumeGap.Cluster
public import CoreLean.WilsonLoop.FixedVolumeGap.Poincare
public import CoreLean.WilsonLoop.ForMathlib.Data.Finset.CardTwo
public import CoreLean.WilsonLoop.ForMathlib.Data.ZMod.ValMinAbsBound

/-!
# A cocycle supported near a sparse set of sites is a sum of box cocycles

The combinatorial half of [FV] §4 `lem:correction` (upstream's
`drafts/FINITE_VOLUME_MASS_GAP.tex`, fv:248, fv:257): a `k`-cocycle `w` of the periodic lattice,
with values in any additive group, whose nonzero values on the `k`-cells sit within `D` of a
finite set `M` of sites, no box of radius `R` containing `K` of them, is a sum of `k`-cocycles each
supported in a box which does not wrap around the torus, as soon as `R ≥ (K - 1)(2D + 2)` and the
sides exceed the boxes.  The sites of `M` are grouped into clusters at the scale `s = 2D + 2`
(`TorusSite.clusters`): a cluster has fewer than `K` sites and diameter at most `(K - 2) s`; the
cells within `D` of distinct clusters are at distance more than `2` from each other, so that no
cell of degree `k + 1` has faces near two clusters, and the restriction of `w` to the cells near
one cluster is again a cocycle (`TorusCochain.IsCocycle.restrict`).  It lives in the box of side
`2r + 1`, `r = (K - 2) s + D`, around a site of the cluster.

## Main statements

* `CoreLean.WilsonLoop.TorusSite.offset_le_of_isWithin`: a site within `r` of `y` lies in the box
  of side `2r` with the corner `y - r`.
* `CoreLean.WilsonLoop.TorusCochain.IsFace.isWithin`: the base point of a face of a cell is within
  `1` of the base point of the cell.
* `CoreLean.WilsonLoop.TorusCochain.IsCocycle.exists_sum_eq_of_support_near`,
  `CoreLean.WilsonLoop.TorusCochain.IsCocycle.isBoxCocycleSum_of_support_near`: a cocycle
  supported near a sparse set of sites is a sum of cocycles in boxes around sites of the set.
* `CoreLean.WilsonLoop.TorusCochain.IsCocycle.exists_coboundary_eq_of_support_near`: in degree
  `k < d`, it is the coboundary of a cochain supported near the set.
* `CoreLean.WilsonLoop.TorusCochain.IsCocycle.isBoxCocycleSum_sub_of_eq`: two `2`-cocycles which
  agree on the plaquettes far from a sparse set of sites differ by a sum of box cocycles.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean

namespace WilsonLoop

variable {d : ℕ} {n : Fin d → ℕ} [∀ i, NeZero (n i)]

namespace TorusSite

/-- A unit step moves a site by `1`. -/
theorem isWithin_one_add_unit (x : TorusSite n) (i : Fin d) : IsWithin 1 (x + unit i) x :=
  fun l ↦ by
  rw [Pi.add_apply, add_sub_cancel_left]
  by_cases h : l = i
  · subst h
    simpa [unit] using ZMod.natAbs_valMinAbs_intCast_le (m := n l) 1
  · simp [unit, h]

/-- **A site within `r` of `y` lies in the box of side `2r` with the corner `y - r`**, when the
box does not wrap around the torus. -/
theorem offset_le_of_isWithin {x y : TorusSite n} {r : ℕ} (h : IsWithin r x y)
    (hr : ∀ i, 2 * r < n i) (i : Fin d) :
    offset (y - fun j ↦ (r : ZMod (n j))) x i ≤ 2 * r := by
  rw [offset, Pi.sub_apply, sub_sub_eq_add_sub, add_sub_right_comm]
  exact ZMod.val_add_natCast_le_of_natAbs_valMinAbs_le (h i) (hr i)

end TorusSite

namespace TorusCochain

/-- The base point of a face of a cell is within `1` of the base point of the cell. -/
theorem IsFace.isWithin {S T : Finset (Fin d)} {x y : TorusSite n} (h : IsFace S y T x) :
    TorusSite.IsWithin 1 y x := by
  obtain ⟨i, -, -, rfl | rfl⟩ := h
  · exact TorusSite.isWithin_one_add_unit x i
  · exact TorusSite.isWithin_refl 1 y

variable {A : Type*} [AddCommGroup A]

/-- **A cocycle supported near a sparse set of sites is a sum of cocycles in boxes around the
sites** ([FV] §4, `lem:correction`, fv:248, fv:257, in any degree and with any coefficients): if
the nonzero values of the `k`-cocycle `w` on the `k`-cells sit within `D` of the finite set `M`,
no box of radius `R` contains `K` sites of `M`, `(K - 1)(2D + 2) ≤ R`, and the sides exceed
`2r + 2`, `r = (K - 2)(2D + 2) + D`, then `w` is, on the `k`-cells, a sum of `k`-cocycles, each
supported in the box of side `2r + 1` with the corner `y - r` for a site `y` of `M`: one for each
cluster of `M` at the scale `2D + 2`, the restriction of `w` to the cells within `D` of the
cluster. -/
theorem IsCocycle.exists_sum_eq_of_support_near {k : ℕ} {w : TorusCochain A n}
    (hw : IsCocycle k w) {M : Finset (TorusSite n)} {D K R : ℕ}
    (hsupp : ∀ S x, S.card = k → w S x ≠ 0 → ∃ y ∈ M, TorusSite.IsWithin D x y)
    (hM : ∀ y, #{x ∈ M | TorusSite.IsWithin R x y} < K) (hR : (K - 1) * (2 * D + 2) ≤ R)
    (hn : ∀ i, 2 * ((K - 2) * (2 * D + 2) + D) + 2 < n i) :
    ∃ (m : ℕ) (v : Fin m → TorusCochain A n) (y : Fin m → TorusSite n),
      (∀ b, IsCocycle k (v b)) ∧ (∀ b, y b ∈ M) ∧
      (∀ b S x, S.card = k → v b S x ≠ 0 →
        TorusSite.IsCellInBox (y b - fun i ↦ (((K - 2) * (2 * D + 2) + D : ℕ) : ZMod (n i)))
          (fun _ ↦ 2 * ((K - 2) * (2 * D + 2) + D) + 1) S x) ∧
      ∀ S : Finset (Fin d), S.card = k → w S = ∑ b, v b S := by
  classical
  set s := 2 * D + 2 with hs
  set r := (K - 2) * s + D with hr
  set C := TorusSite.clusters s M
  -- the clusters, numbered, and a site in each
  let e := C.parts.equivFin
  let cl : Fin #C.parts → Finset (TorusSite n) := fun b ↦ (e.symm b : Finset (TorusSite n))
  have hcl (b) : cl b ∈ C.parts := (e.symm b).2
  have hpart {b z} (hz : z ∈ cl b) : C.part z = cl b := C.part_eq_of_mem (hcl b) hz
  have hMcl {b z} (hz : z ∈ cl b) : z ∈ M := C.le (hcl b) hz
  have hne (b) : (cl b).Nonempty := C.nonempty_of_mem_parts (hcl b)
  -- two sites within `s` are in the same cluster
  have hsame {b z z'} (hz : z ∈ cl b) (hz' : z' ∈ M) (h : TorusSite.IsWithin s z z') :
      z' ∈ cl b := by
    rw [← hpart hz, TorusSite.part_clusters_eq (hMcl hz) hz' h]
    exact C.mem_part hz'
  -- the restriction of `w` to the `k`-cells
  let w₀ := TorusCochain.restrict (fun S (_ : TorusSite n) ↦ S.card = k) w
  have hw₀ : IsCocycle k w₀ := hw.restrict fun T x hT S y S' y' hF hF' _ _ _ ↦ by
    have := hF'.card_add_one
    omega
  have hw₀_ne {S x} (h : w₀ S x ≠ 0) : ∃ z ∈ M, TorusSite.IsWithin D x z := by
    by_cases hS : S.card = k
    · exact hsupp S x hS (by rwa [show w₀ S x = w S x from restrict_apply_of_pos hS] at h)
    · exact absurd (restrict_apply_of_neg hS) h
  let P (b : Fin #C.parts) (_ : Finset (Fin d)) (x : TorusSite n) : Prop :=
    ∃ z ∈ cl b, TorusSite.IsWithin D x z
  refine ⟨#C.parts, fun b ↦ TorusCochain.restrict (P b) w₀, fun b ↦ (hne b).choose,
    fun b ↦ hw₀.restrict ?_, fun b ↦ hMcl (hne b).choose_spec, fun b S x _ hv ↦ ?_,
    fun S hS ↦ ?_⟩
  · -- the restriction to the cells near one cluster is a cocycle
    rintro T x - S y S' y' hF hF' - hw' ⟨z, hz, hyz⟩
    obtain ⟨z', hz', hyz'⟩ := hw₀_ne hw'
    refine ⟨z', hsame hz hz' ?_, hyz'⟩
    exact (((hyz.symm.trans hF.isWithin).trans hF'.isWithin.symm).trans hyz').mono (by omega)
  · -- it lives in a box around a site of the cluster
    obtain ⟨z, hz, hxz⟩ := restrict_mem_supported (P b) w₀ S x hv
    have hy₀ := (hne b).choose_spec
    have hcard := TorusSite.card_part_clusters_lt (s := s) hM hR (hne b).choose
    have hdiam := TorusSite.isWithin_of_mem_part_clusters ((hpart hy₀).symm ▸ hz :
      z ∈ C.part (hne b).choose)
    rw [hpart hy₀] at hcard hdiam
    have hle : (#(cl b) - 1) * s ≤ (K - 2) * s := Nat.mul_le_mul_right s (by omega)
    have hx : TorusSite.IsWithin r x (hne b).choose :=
      (hxz.trans hdiam.symm).mono (by omega)
    intro i
    dsimp only
    have := TorusSite.offset_le_of_isWithin hx (fun i ↦ by have := hn i; omega) i
    exact ⟨by omega, fun _ ↦ by omega⟩
  · -- the restrictions add up to `w` on the `k`-cells
    have hsum := sum_restrict (w := w₀) (P := P) fun S x hx ↦ by
      obtain ⟨z, hz, hxz⟩ := hw₀_ne hx
      refine ⟨e ⟨C.part z, C.part_mem.2 hz⟩, ⟨z, ?_, hxz⟩, fun b' ⟨z', hz', hxz'⟩ ↦ ?_⟩
      · simp only [cl, Equiv.symm_apply_apply]
        exact C.mem_part hz
      · have hzb' : z ∈ cl b' := hsame hz' hz ((hxz'.symm.trans hxz).mono (by omega))
        rw [← Equiv.symm_apply_eq]
        exact Subtype.ext (hpart hzb').symm
    calc w S = w₀ S := funext fun x ↦ (restrict_apply_of_pos hS).symm
      _ = (∑ b, TorusCochain.restrict (P b) w₀) S := by rw [hsum]
      _ = ∑ b, TorusCochain.restrict (P b) w₀ S := Finset.sum_apply _ _ _

/-- **A cocycle supported near a sparse set of sites is a sum of box cocycles**
(`IsCocycle.exists_sum_eq_of_support_near`): one for each cluster of `M` at the scale `2D + 2`,
in the box of side `2r + 1`, `r = (K - 2)(2D + 2) + D`, around a site of the cluster. -/
theorem IsCocycle.isBoxCocycleSum_of_support_near {k : ℕ} {w : TorusCochain A n}
    (hw : IsCocycle k w) {M : Finset (TorusSite n)} {D K R : ℕ}
    (hsupp : ∀ S x, S.card = k → w S x ≠ 0 → ∃ y ∈ M, TorusSite.IsWithin D x y)
    (hM : ∀ y, #{x ∈ M | TorusSite.IsWithin R x y} < K) (hR : (K - 1) * (2 * D + 2) ≤ R)
    (hn : ∀ i, 2 * ((K - 2) * (2 * D + 2) + D) + 2 < n i) : IsBoxCocycleSum k w := by
  obtain ⟨m, v, y, hv, -, hbox, hsum⟩ := hw.exists_sum_eq_of_support_near hsupp hM hR hn
  exact ⟨m, v, _, _, hv, fun _ i ↦ hn i, hbox, hsum⟩

/-- **A cocycle supported near a sparse set of sites is the coboundary of a cochain supported
near the sites** ([FV] §4, `lem:correction`, first sentence, fv:244–248: "there is a two-cochain
`c_b` with `d c_b = j`, determined locally within bounded distance of the marks"), in degree
`k < d`: under the hypotheses of `IsCocycle.exists_sum_eq_of_support_near`, `w` is, on the
`k`-cells, the coboundary of a cochain whose nonzero values sit within `2r + 1` of `M`,
`r = (K - 2)(2D + 2) + D`.  Each box cocycle is a coboundary in its box (the lattice Poincaré lemma,
`TorusCochain.exists_coboundary_eq_of_sum_eq`), and the box of side `2r + 1` with the corner
`y - r` lies within `2r + 1` of `y`. -/
theorem IsCocycle.exists_coboundary_eq_of_support_near {k : ℕ} (hk : k < d)
    {w : TorusCochain A n} (hw : IsCocycle k w) {M : Finset (TorusSite n)} {D K R : ℕ}
    (hsupp : ∀ S x, S.card = k → w S x ≠ 0 → ∃ y ∈ M, TorusSite.IsWithin D x y)
    (hM : ∀ y, #{x ∈ M | TorusSite.IsWithin R x y} < K) (hR : (K - 1) * (2 * D + 2) ≤ R)
    (hn : ∀ i, 2 * ((K - 2) * (2 * D + 2) + D) + 2 < n i) :
    ∃ c : TorusCochain A n,
      (∀ S x, c S x ≠ 0 → ∃ y ∈ M, TorusSite.IsWithin (2 * ((K - 2) * (2 * D + 2) + D) + 1) x y) ∧
      ∀ S : Finset (Fin d), S.card = k → coboundary c S = w S := by
  obtain ⟨m, v, y, hv, hyM, hbox, hsum⟩ := hw.exists_sum_eq_of_support_near hsupp hM hR hn
  obtain ⟨c, hc, hcw⟩ := exists_coboundary_eq_of_sum_eq hk hv (fun _ i ↦ hn i) hbox hsum
  refine ⟨c, fun S x hx ↦ ?_, hcw⟩
  obtain ⟨b, hb⟩ := (mem_supported.1 hc) S x hx
  refine ⟨y b, hyM b, fun i ↦ ?_⟩
  have h := (hb i).1
  rw [TorusSite.offset, Pi.sub_apply, sub_sub_eq_add_sub, add_sub_right_comm] at h
  exact (ZMod.natAbs_valMinAbs_le_of_val_add_natCast_le h).trans (max_le le_rfl (by omega))

/-- **Two `2`-cocycles which agree far from a sparse set of sites differ by a sum of box
cocycles** ([FV] §4, `lem:correction`, fv:248, fv:257: "the difference of two corrections is
closed and supported near marks"): if `w` and `w'` agree on the plaquettes `p_{μν}(x)`, `μ < ν`,
whose base point `x` is farther than `E` from every site of the finite set `M`, no box of radius
`R` contains `K` sites of `M`, `(K - 1)(2E + 2) ≤ R`, and the sides exceed `2r + 2`,
`r = (K - 2)(2E + 2) + E`, then `w - w'` is a sum of box cocycles
(`IsCocycle.isBoxCocycleSum_of_support_near`). -/
theorem IsCocycle.isBoxCocycleSum_sub_of_eq {w w' : TorusCochain A n} (hw : IsCocycle 2 w)
    (hw' : IsCocycle 2 w') {M : Finset (TorusSite n)} {E K R : ℕ}
    (heq : ∀ μ ν x, μ < ν → (∀ y ∈ M, ¬ TorusSite.IsWithin E x y) → w {μ, ν} x = w' {μ, ν} x)
    (hM : ∀ y, #{x ∈ M | TorusSite.IsWithin R x y} < K) (hR : (K - 1) * (2 * E + 2) ≤ R)
    (hn : ∀ i, 2 * ((K - 2) * (2 * E + 2) + E) + 2 < n i) : IsBoxCocycleSum 2 (w - w') := by
  refine (hw.sub hw').isBoxCocycleSum_of_support_near (fun S x hS hne ↦ ?_) hM hR hn
  obtain ⟨μ, ν, hμν, rfl⟩ := card_eq_two_iff_exists_lt.1 hS
  by_contra hfar
  exact hne (sub_eq_zero.2 (heq μ ν x hμν fun y hy hxy ↦ hfar ⟨y, hy, hxy⟩))

end TorusCochain

end WilsonLoop

end CoreLean
