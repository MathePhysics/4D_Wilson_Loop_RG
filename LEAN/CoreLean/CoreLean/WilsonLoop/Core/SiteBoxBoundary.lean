module

public import CoreLean.WilsonLoop.Core.SiteSets

/-!
# Boxes of the torus are connected — a discrete intermediate value theorem

A set `Y` of sites and a box `siteBox c r` (the sites within the `ℓ^∞`-distance `r` of `c`)
which contains a site of `Y` and a site outside `Y` contains two sites at the `ℓ^∞`-distance one,
one in `Y` and one outside: the discrete form of "a path from a point of `Y` to a point of its
complement crosses the boundary of `Y`".  The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) uses
this in the proof of `lem:join-plaquettes`: "a path from it to the complement of `𝖸` passes through
`𝖪`", and "a cube of `Ω_i` lies in `𝖸 \ 𝖪` or does not meet `𝖸`".

## Main statements

* `CoreLean.WilsonLoop.Int.exists_boundary_pair_uIcc`: in `ι → ℤ`, a predicate true at `a` and
  false at `b` changes between two points of the box `[[a, b]]` at the `ℓ^∞`-distance one.
* `CoreLean.WilsonLoop.exists_boundary_pair_siteBox`: the same in a box of the torus.
* `CoreLean.WilsonLoop.exists_boundary_pair_dinf_le`: a site `x ∈ Y` and a site `w ∉ Y` give a
  site of `Y` next to a site of `Yᶜ`, both at most as far from `x` as `w` is.
* `CoreLean.WilsonLoop.CubeGrid.IsUnion.inter_of_distGE`: if the sites of `Y` in a union `X` of
  cubes are not next to `Yᶜ`, then `X ∩ Y` is a union of cubes.

## Implementation notes

The box `siteBox c r` is described through the integer representatives `valMinAbs` of the
displacements from its centre, which lie in `[-r, r]`; the path is the coordinatewise path of
`ι → ℤ` between two such representatives, which stays in the box.  No bound on `r` relative to
the size of the torus is needed.
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

open Blocks

/-- **A discrete intermediate value theorem in `ι → ℤ`**: a predicate true at `a` and false at
`b` changes between two points `c`, `c'` of the box `[[a, b]]` at the `ℓ^∞`-distance one.  By
induction on the `ℓ¹`-distance from `a` to `b`: a unit step from `a` towards `b` stays in the
box. -/
theorem Int.exists_boundary_pair_uIcc {ι : Type*} [Finite ι] {p : (ι → ℤ) → Prop}
    {a b : ι → ℤ} (ha : p a) (hb : ¬p b) :
    ∃ c ∈ Set.uIcc a b, ∃ c' ∈ Set.uIcc a b, p c ∧ ¬p c' ∧ ∀ i, |c i - c' i| ≤ 1 := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ N a, ∑ i, (a i - b i).natAbs = N → p a →
      ∃ c ∈ Set.uIcc a b, ∃ c' ∈ Set.uIcc a b, p c ∧ ¬p c' ∧ ∀ i, |c i - c' i| ≤ 1 from
    h _ a rfl ha
  intro N
  induction N with
  | zero =>
    intro a hN ha
    refine absurd ((funext fun i ↦ ?_ : a = b) ▸ ha) hb
    have := (sum_eq_zero_iff.1 hN) i (mem_univ i)
    omega
  | succ N ih =>
    intro a hN ha
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
      by_contra! h
      exact hb (funext h ▸ ha)
    -- the unit step from `a` towards `b` in the direction `i`
    set a' := Function.update a i (a i + Int.sign (b i - a i)) with ha'
    have hstep : |a' i - a i| = 1 ∧ a' i ∈ Set.uIcc (a i) (b i) ∧
        (a' i - b i).natAbs + 1 = (a i - b i).natAbs := by
      rw [ha', Function.update_self, Set.mem_uIcc]
      rcases lt_or_gt_of_ne hi with h | h
      · rw [Int.sign_eq_one_of_pos (by omega)]; refine ⟨by simp, ?_⟩; omega
      · rw [Int.sign_eq_neg_one_of_neg (by omega)]; refine ⟨by simp, ?_⟩; omega
    have hmem : a' ∈ Set.uIcc a b := by
      rw [← Set.pi_univ_uIcc]
      intro j _
      rcases eq_or_ne j i with rfl | hj
      · exact hstep.2.1
      · rw [ha', Function.update_of_ne hj]; exact Set.left_mem_uIcc
    by_cases hpa' : p a'
    · have hN' : ∑ j, (a' j - b j).natAbs = N := by
        have e : ∀ j, (a' j - b j).natAbs + (if j = i then 1 else 0) = (a j - b j).natAbs := by
          intro j
          rcases eq_or_ne j i with rfl | hj
          · simpa using hstep.2.2
          · simp [ha', hj]
        have := sum_congr rfl fun j (_ : j ∈ univ) ↦ e j
        rw [sum_add_distrib, sum_ite_eq' univ i] at this
        simp only [mem_univ, ↓reduceIte] at this
        omega
      obtain ⟨c, hc, c', hc', h⟩ := ih a' hN' hpa'
      have hsub : Set.uIcc a' b ⊆ Set.uIcc a b := Set.uIcc_subset_uIcc hmem Set.right_mem_uIcc
      exact ⟨c, hsub hc, c', hsub hc', h⟩
    · refine ⟨a, Set.left_mem_uIcc, a', hmem, ha, hpa', fun j ↦ ?_⟩
      rcases eq_or_ne j i with rfl | hj
      · rw [abs_sub_comm]; exact hstep.1.le
      · simp [ha', Function.update_of_ne hj]

variable {n : ℕ} [NeZero n]

/-- **A box of the torus which meets `Y` and its complement contains a site of `Y` next to a site
of `Yᶜ`** (a discrete intermediate value theorem; the Core, the proof of `lem:join-plaquettes`:
"a path from it to the complement of `𝖸` passes through `𝖪`").  The coordinatewise path between
the integer representatives of the displacements from the centre stays in the box
(`Int.exists_boundary_pair_uIcc`). -/
theorem exists_boundary_pair_siteBox (Y : Finset (Site n)) {c x w : Site n} {r : ℕ}
    (hx : x ∈ siteBox c r) (hw : w ∈ siteBox c r) (hxY : x ∈ Y) (hwY : w ∉ Y) :
    ∃ z ∈ siteBox c r, ∃ z' ∈ siteBox c r, z ∈ Y ∧ z' ∉ Y ∧ dinf z z' ≤ 1 := by
  -- the sites `c + t`, `t ∈ ℤ⁴`
  let φ : (Fin 4 → ℤ) → Site n := fun t μ ↦ c μ + (t μ : ZMod n)
  have hφ : ∀ y : Site n, φ (fun μ ↦ (y μ - c μ).valMinAbs) = y := fun y ↦
    funext fun μ ↦ by simp [φ]
  have hcd : ∀ y ∈ siteBox c r, ∀ μ, ((y μ - c μ).valMinAbs).natAbs ≤ r := fun y hy μ ↦
    dinf_le_iff.1 (mem_siteBox.1 hy) μ
  obtain ⟨t, ht, t', ht', htY, ht'Y, htt'⟩ := Int.exists_boundary_pair_uIcc
    (p := fun t ↦ φ t ∈ Y) (a := fun μ ↦ (x μ - c μ).valMinAbs)
    (b := fun μ ↦ (w μ - c μ).valMinAbs) (by simpa only [hφ] using hxY)
    (by simpa only [hφ] using hwY)
  have hbox : ∀ s ∈ Set.uIcc (fun μ ↦ (x μ - c μ).valMinAbs) (fun μ ↦ (w μ - c μ).valMinAbs),
      φ s ∈ siteBox c r := fun s hs ↦ by
    rw [← Set.pi_univ_uIcc] at hs
    refine mem_siteBox.2 (dinf_le_iff.2 fun μ ↦ ?_)
    have h1 := hcd x hx μ
    have h2 := hcd w hw μ
    simp only [φ, add_sub_cancel_left]
    refine (cd_intCast_le _).trans ?_
    rw [← Int.ofNat_le, Int.natCast_natAbs] at h1 h2 ⊢
    rcases Set.mem_uIcc.1 (hs μ (Set.mem_univ μ)) with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact (abs_le_max_abs_abs h3 h4).trans (max_le h1 h2)
    · exact (abs_le_max_abs_abs h3 h4).trans (max_le h2 h1)
  refine ⟨φ t, hbox t ht, φ t', hbox t' ht', htY, ht'Y, dinf_le_iff.2 fun μ ↦ ?_⟩
  have h := htt' μ
  simp only [φ, add_sub_add_left_eq_sub, ← Int.cast_sub]
  refine (cd_intCast_le _).trans ?_
  rw [abs_le] at h
  omega

/-- **A site of `Y` and a site of `Yᶜ` give a site of `Y` next to a site of `Yᶜ`, no farther from
the first than the second is** (`exists_boundary_pair_siteBox` in the box of the centre `x` and
the radius `|w - x|_∞`). -/
theorem exists_boundary_pair_dinf_le (Y : Finset (Site n)) {x w : Site n} (hxY : x ∈ Y)
    (hwY : w ∉ Y) :
    ∃ z z', z ∈ Y ∧ z' ∉ Y ∧ dinf z z' ≤ 1 ∧ dinf z x ≤ dinf w x ∧ dinf z' x ≤ dinf w x := by
  obtain ⟨z, hz, z', hz', h⟩ := exists_boundary_pair_siteBox Y (self_mem_siteBox x (dinf w x))
    (mem_siteBox.2 le_rfl) hxY hwY
  exact ⟨z, z', h.1, h.2.1, h.2.2, mem_siteBox.1 hz, mem_siteBox.1 hz'⟩

/-- If the sites of `Y` in a box are not next to `Yᶜ` (`DistGE 1`: their cells do not touch the
cells of `Yᶜ`), the box lies in `Y` or misses it. -/
theorem siteBox_subset_or_disjoint_of_distGE {Y : Finset (Site n)} {c : Site n} {r : ℕ}
    (h : DistGE 1 Yᶜ (Y ∩ siteBox c r)) : siteBox c r ⊆ Y ∨ Disjoint (siteBox c r) Y := by
  by_contra! hc
  obtain ⟨w, hw, hwY⟩ := not_subset.1 hc.1
  obtain ⟨x, hx, hxY⟩ := not_disjoint_iff.1 hc.2
  obtain ⟨z, hz, z', -, hzY, hz'Y, hzz'⟩ := exists_boundary_pair_siteBox Y hx hw hxY hwY
  have := h z' (mem_compl.2 hz'Y) z (mem_inter.2 ⟨hzY, hz⟩)
  rw [dinf_comm] at this
  omega

namespace CubeGrid

variable {g : CubeGrid n}

/-- If the sites of `Y` in a cube are not next to `Yᶜ`, the cube lies in `Y` or misses it
(`siteBox_subset_or_disjoint_of_distGE`). -/
theorem sites_subset_or_disjoint_of_distGE {Y : Finset (Site n)} {c : g.Idx}
    (h : DistGE 1 Yᶜ (Y ∩ g.sites c)) : g.sites c ⊆ Y ∨ Disjoint (g.sites c) Y :=
  siteBox_subset_or_disjoint_of_distGE h

/-- **A union of cubes cut by a set whose boundary it avoids**: if `X` is a union of cubes of a
grid and the sites of `Y` in `X` are not next to `Yᶜ`, then `X ∩ Y` is a union of cubes (the Core,
the proof of `lem:join-plaquettes`: "a cube of `Ω_i` lies in `𝖸 \ 𝖪` or does not meet `𝖸`"). -/
theorem IsUnion.inter_of_distGE {X Y : Finset (Site n)} (hX : g.IsUnion X)
    (h : DistGE 1 Yᶜ (Y ∩ X)) : g.IsUnion (X ∩ Y) := fun x hx ↦ by
  have hQ := hX x (mem_inter.1 hx).1
  rcases sites_subset_or_disjoint_of_distGE (h.mono le_rfl Subset.rfl
      (inter_subset_inter_left hQ)) with hY | hY
  · exact subset_inter hQ hY
  · exact absurd (mem_inter.1 hx).2 (disjoint_left.1 hY (mem_sites_cubeOf x))

end CubeGrid

end WilsonLoop

end CoreLean
