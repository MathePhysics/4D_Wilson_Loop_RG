module

public import CoreLean.WilsonLoop.Core.ComponentBody
public import CoreLean.WilsonLoop.Core.OperationUntreatedCosts

/-!
# The boundary terms in the body of a component

Core (`BALABAN_CORE.tex`), the proof of `prop:lumped-real`, "The terms attached to `Z`": a domain `Y` of a boundary term of the scale `j` contains a point within `MR_ja_j` of `Z_j`. For a domain in the body of a small and old component `X` this point of `Z_j` lies in `X`,
so that `Y^{(i)}`, `i = ī(Y)`, has a cube of `π_i` in `(Z_i ∩ X)^{∼2}`. By the count `eq:countable` at these cubes the sum of the terms is at most the number `𝖡_n(X)` of `def:relative-factor`; the count here has no factor `104⁴`.

* `Label.IsSmallOld.exists_mem_Z_of_mem_boundaryDomains`: the point of `Z_j ∩ X`.
* `CoreTerm.sum_boundary_le`: the sum over the domains in the body.
* `CoreTerm.sum_boundary_le_boundaryCost`: twice this sum is at most `𝖡_n(X)`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid Label

variable {N : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}

/-- **A boundary domain in the body of `X` is near `Z_j ∩ X`** (Core, `lem:boundary-geometry`(ii)): it has a site whose cube of `𝗋_j` touches the cube of a site of `Z_j ∩ X`. -/
theorem Label.IsSmallOld.exists_mem_Z_of_mem_boundaryDomains {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) {j : Fin n} {Y : Finset (C.pi (j + 1) (ℓ.succ_le_k j)).Idx} (hY : Y ∈ ℓ.boundaryDomains j)
    (hYX : (C.pi (j + 1) (ℓ.succ_le_k j)).unionSites Y ⊆ ℓ.bodyDomain X 0) :
    ∃ x ∈ (C.pi (j + 1) (ℓ.succ_le_k j)).unionSites Y, ∃ z ∈ ℓ.Z (j + 1) ∩ (C.pi n ℓ.ord_le).unionSites X, Near 1 ((C.r (j + 1) (ℓ.succ_le_k j)).cubeOf x) ((C.r (j + 1) (ℓ.succ_le_k j)).cubeOf z) := by
  classical
  obtain ⟨-, -, hmeet⟩ := mem_filter.1 hY
  obtain ⟨x, hxY, hxZ⟩ := not_disjoint_iff.1 hmeet
  obtain ⟨Q, hQ, hQx⟩ := mem_enlargeIter.1 (mem_unionSites.1 hxZ)
  obtain ⟨z, hzQ, hzΛ⟩ := not_subset.1 fun h ↦ mem_compl.1 hQ (mem_inner.2 h)
  have hzZ : z ∈ ℓ.Z (j + 1) := mem_compl.2 hzΛ
  rw [← mem_sites.1 hzQ] at hQx
  obtain ⟨y, hyX, hxy⟩ := exists_dinf_le_of_mem_enlargeSites (bodyDomain_subset_componentNbhd (Nat.zero_le 3) (hYX hxY))
  have h1 := dinf_le_of_near hQx
  have h2 := dinf_triangle y x z
  rw [dinf_comm y x, dinf_comm x z] at h2
  have hside : (C.r (j + 1) (ℓ.succ_le_k j)).side ≤ (C.r n ℓ.ord_le).side := Nat.le_of_dvd (C.r n ℓ.ord_le).side_pos (C.r_side_dvd_r_of_le j.2 ℓ.ord_le)
  have h3 : (2 * 3 + 2) * (C.r n ℓ.ord_le).side ≤ (2 * P.width + 2) * (C.r n ℓ.ord_le).side := Nat.mul_le_mul_right _ (by have := P.three_le_width; omega)
  exact ⟨x, hxY, z, mem_inter.2 ⟨hzZ, hX.mem_of_dinf_le hyX (ℓ.Z_mono j.2 hzZ) (by omega)⟩, hQx.symm⟩

namespace CoreTerm

variable {t : CoreTerm C G n}

/-- **The sum over the boundary domains in the body** (Core, the proof of `prop:lumped-real`, "The terms attached to `Z`"): numbers `b_j(Y) ≤ B e^{-κ d_j(Y)}` of domains of boundary terms which do not vanish identically have a sum of at most `2 c_dom B ∑_i R_i⁴ #(Z_i ∩ X)^{∼2}`,
the cubes those of `𝗋_i`. -/
theorem sum_boundary_le (hc : t.HasCountableBoundaryTerms) {P : OperationParams} {X : Finset (C.pi n t.label.ord_le).Idx} (hX : t.label.IsSmallOld P X) {𝒮 : ∀ j : Fin n, Finset (Finset (C.pi (j + 1) (t.label.succ_le_k j)).Idx)}
    (h𝒮 : ∀ j, ∀ Y ∈ 𝒮 j, Y ∈ t.label.boundaryDomains j ∧ ¬ (t.bFamily j).VanishesAt Y ∧ (C.pi (j + 1) (t.label.succ_le_k j)).unionSites Y ⊆ t.label.bodyDomain X 0)
    {b : ∀ j : Fin n, Finset (C.pi (j + 1) (t.label.succ_le_k j)).Idx → ℝ} {B : ℝ} (hB : 0 ≤ B) (hb : ∀ j, ∀ Y ∈ 𝒮 j, b j Y ≤ B * Real.exp (-(kappaC + 1) * (C.pi (j + 1) (t.label.succ_le_k j)).linSize Y)) :
    ∑ j, ∑ Y ∈ 𝒮 j, b j Y ≤
      2 * PolymerGrid.D7 * B * ∑ i : Fin n, (C.R (i + 1) : ℝ) ^ 4 * #(enlargeIter 2 (rCubes (t.label.succ_le_k i) (t.label.Z (i + 1) ∩ (C.pi n t.label.ord_le).unionSites X))) := by
  classical
  obtain ⟨E, hE⟩ : ∃ E : ∀ i : Fin n, Finset (C.pi (i + 1) (t.label.succ_le_k i)).Idx,
    E = fun i : Fin n ↦ refine (C.pi (i + 1) (t.label.succ_le_k i)) (C.r (i + 1) (t.label.succ_le_k i)) (enlargeIter 2 (rCubes (t.label.succ_le_k i) (t.label.Z (i + 1) ∩ (C.pi n t.label.ord_le).unionSites X))) := ⟨_, rfl⟩
  -- every domain is counted at a cube near `Z_i ∩ X`
  have hcount : ∀ j, ∀ Y ∈ 𝒮 j, ∃ i : Fin n, ∃ Δ ∈ E i, (j : ℕ) + 1 ≤ i + 1 ∧ t.CountsBoundary (i + 1) (t.label.succ_le_k i) Δ j Y := fun j Y hY ↦ by
    obtain ⟨h1, h2, h3⟩ := h𝒮 j Y hY
    obtain ⟨x, hx, z, hz, hxz⟩ := hX.exists_mem_Z_of_mem_boundaryDomains h1 h3
    obtain ⟨m, hm⟩ : ∃ m, m = t.label.layerIndex ((t.bFamily j).support Y) (j + 1) := ⟨_, rfl⟩
    have hjm : (j : ℕ) + 1 ≤ m := hm ▸ le_max_right _ _
    have hmn : m ≤ n := hm ▸ max_le (t.label.topLayer_le _) j.2
    obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
    have hi : i + 1 ≤ C.k := hmn.trans t.label.ord_le
    have hd := C.r_side_dvd_r_of_le hjm hi
    have h4 : Near 1 (parent (C.r (j + 1) (t.label.succ_le_k j)) (C.r (i + 1) hi) ((C.r (j + 1) (t.label.succ_le_k j)).cubeOf x)) (parent (C.r (j + 1) (t.label.succ_le_k j)) (C.r (i + 1) hi) ((C.r (j + 1) (t.label.succ_le_k j)).cubeOf z)) := Near.parent hd hxz
    rw [parent_cubeOf hd, parent_cubeOf hd] at h4
    obtain ⟨hz1, hz2⟩ := mem_inter.1 hz
    refine ⟨⟨i, hmn⟩, (C.pi (i + 1) hi).cubeOf x, ?_, hjm, h1, h2, hm.symm, mem_cover.2 ⟨_, mem_unionSites.1 hx, parent_cubeOf (C.pi_side_dvd_pi_of_le hjm hi) x⟩⟩
    rw [hE]
    refine mem_refine.2 ?_
    rw [parent_cubeOf (C.pi_side_dvd_r hi)]
    refine mem_enlargeIter.2 ⟨(C.r (i + 1) hi).cubeOf z, mem_filter.2 ⟨mem_univ _, not_disjoint_iff.2 ⟨z, mem_unionSites.2 (mem_singleton_self _), mem_inter.2 ⟨t.label.Z_mono hjm hz1, hz2⟩⟩⟩, (h4.mono (by norm_num)).symm⟩
  have hcard : ∀ i : Fin n, (#(E i) : ℝ) = (C.R (i + 1) : ℝ) ^ 4 * #(enlargeIter 2 (rCubes (t.label.succ_le_k i) (t.label.Z (i + 1) ∩ (C.pi n t.label.ord_le).unionSites X))) := fun i ↦ by
    have h1 : (C.r (i + 1) (t.label.succ_le_k i)).side / (C.pi (i + 1) (t.label.succ_le_k i)).side = C.R (i + 1) := by
      rw [C.r_side, C.pi_side, show C.M * C.R (i + 1) * C.L ^ ((i : ℕ) + 1) = C.R (i + 1) * (C.M * C.L ^ ((i : ℕ) + 1)) by ring]
      exact Nat.mul_div_cancel _ (by rw [← C.pi_side (t.label.succ_le_k i)]; exact (C.pi (i + 1) (t.label.succ_le_k i)).side_pos)
    rw [hE, card_refine (C.pi_side_dvd_r _), h1]
    push_cast
    ring
  obtain ⟨e, he⟩ : ∃ e : ∀ j : Fin n, Finset (C.pi (j + 1) (t.label.succ_le_k j)).Idx → ℝ, e = fun (j : Fin n) Y ↦ Real.exp (-(kappaC + 1) * (C.pi (j + 1) (t.label.succ_le_k j)).linSize Y) := ⟨_, rfl⟩
  have he0 : ∀ j Y, 0 ≤ e j Y := fun j Y ↦ by rw [he]; exact (Real.exp_pos _).le
  calc ∑ j, ∑ Y ∈ 𝒮 j, b j Y
      ≤ ∑ j, ∑ Y ∈ 𝒮 j, ∑ i, ∑ Δ ∈ E i, if (j : ℕ) + 1 ≤ i + 1 ∧ t.CountsBoundary (i + 1) (t.label.succ_le_k i) Δ j Y then B * e j Y else 0 := by
        refine sum_le_sum fun j _ ↦ sum_le_sum fun Y hY ↦ ?_
        obtain ⟨i, Δ, hΔ, h⟩ := hcount j Y hY
        have h0 : ∀ i, ∀ Δ ∈ E i, 0 ≤ if (j : ℕ) + 1 ≤ i + 1 ∧ t.CountsBoundary (i + 1) (t.label.succ_le_k i) Δ j Y then B * e j Y else 0 := fun i Δ _ ↦ by
          split_ifs
          exacts [mul_nonneg hB (he0 j Y), le_rfl]
        refine (hb j Y hY).trans (le_trans ?_ (single_le_sum (fun i _ ↦ sum_nonneg (h0 i)) (mem_univ i)))
        refine le_trans (le_of_eq ?_) (single_le_sum (h0 i) hΔ)
        rw [ite_eq_left h, he]
    _ = ∑ i, ∑ Δ ∈ E i, ∑ j, ∑ Y ∈ 𝒮 j, if (j : ℕ) + 1 ≤ i + 1 ∧ t.CountsBoundary (i + 1) (t.label.succ_le_k i) Δ j Y then B * e j Y else 0 := by
        rw [sum_congr rfl fun j _ ↦ sum_comm, sum_comm]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [sum_congr rfl fun j _ ↦ sum_comm, sum_comm]
    _ ≤ ∑ i, ∑ _Δ ∈ E i, B * (2 * PolymerGrid.D7) := by
        refine sum_le_sum fun i _ ↦ sum_le_sum fun Δ _ ↦ le_trans ?_ (mul_le_mul_of_nonneg_left (hc (i + 1) i.2 Δ) hB)
        rw [boundaryCount, mul_sum]
        refine sum_le_sum fun j _ ↦ ?_
        rw [← sum_filter, mul_sum]
        refine (sum_le_sum_of_subset_of_nonneg (fun Y hY ↦ ?_) fun Y _ _ ↦ mul_nonneg hB (he0 j Y)).trans_eq (sum_congr rfl fun Y _ ↦ by rw [he])
        obtain ⟨-, h1, h2⟩ := mem_filter.1 hY
        exact mem_filter.2 ⟨(mem_filter.1 h2.1).1, h1, .inl h2⟩
    _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [sum_const, nsmul_eq_mul, hcard i]
        ring

/-- **The boundary terms in the body of `X` at two configurations** (Core, the proof of `prop:lumped-real`): twice the sum of the bounds is at most `𝖡_n(X)`. -/
theorem sum_boundary_le_boundaryCost (hc : t.HasCountableBoundaryTerms) (c : DensityConstants C G) (hB : 0 ≤ c.B₀) {P : OperationParams} {X : Finset (C.pi n t.label.ord_le).Idx} (hX : t.label.IsSmallOld P X)
    {𝒮 : ∀ j : Fin n, Finset (Finset (C.pi (j + 1) (t.label.succ_le_k j)).Idx)}
    (h𝒮 : ∀ j, ∀ Y ∈ 𝒮 j, Y ∈ t.label.boundaryDomains j ∧ ¬ (t.bFamily j).VanishesAt Y ∧ (C.pi (j + 1) (t.label.succ_le_k j)).unionSites Y ⊆ t.label.bodyDomain X 0)
    {b : ∀ j : Fin n, Finset (C.pi (j + 1) (t.label.succ_le_k j)).Idx → ℝ} (hb : ∀ j, ∀ Y ∈ 𝒮 j, b j Y ≤ c.B₀ * Real.exp (-(kappaC + 1) * (C.pi (j + 1) (t.label.succ_le_k j)).linSize Y)) :
    2 * ∑ j, ∑ Y ∈ 𝒮 j, b j Y ≤ t.boundaryCost c ((C.pi n t.label.ord_le).unionSites X) := by
  have h := sum_boundary_le hc hX h𝒮 hB hb
  unfold boundaryCost
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i : Fin n, (C.R (i + 1) : ℝ) ^ 4 * #(enlargeIter 2 (rCubes (t.label.succ_le_k i) (t.label.Z (i + 1) ∩ (C.pi n t.label.ord_le).unionSites X))) := ⟨_, rfl⟩
  rw [← hS] at h ⊢
  have hS0 : 0 ≤ S := hS ▸ sum_nonneg fun _ _ ↦ by positivity
  have h1 : 0 ≤ PolymerGrid.D7 * c.B₀ * S := mul_nonneg (mul_nonneg PolymerGrid.D7_pos.le hB) hS0
  linarith only [h, h1]

end CoreTerm

end CoreLean.WilsonLoop

end
