module

public import CoreLean.WilsonLoop.Core.BoundaryCounts
public import CoreLean.WilsonLoop.Core.FinerSum

/-!
# The count of the relic terms

`prop:boundary-potentials`(v), the part of the relic terms (Core, `BALABAN_CORE.tex`): the domain of the relic term of a region at the
scale `m` is one cube of `π_m`, different regions have different cubes, and the support meets no `Ω_i` with `i ≥ m + 2`. So for a cube
`Δ` of `π_i` the terms of the layer `i` with their cube in `Δ` have `m = i` or `m = i - 1`, and their weights have a sum of at most
`W_i + L⁴W_{i-1}` (`sum_relic_count_le`). This is the hypothesis `near_count` of `BoundarySetting` for these terms.
-/

@[expose] public section

open Finset Real
open scoped Classical

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages RetainedSmallField

variable {S : SeqDom} {n : ℕ} {hn : n ≤ S.k}

/-- **The count of the relic terms.** -/
theorem sum_relic_count_le {ι : Type*} {T : Finset ι} {idx : ι → FinerIdx hn} (hT : ∀ τ ∈ T, ∃ c, (idx τ).2 = {c})
    (hinj : Set.InjOn idx T) {lay : ι → ℕ} (hlay : ∀ τ ∈ T, lay τ ≤ (idx τ).1 + 1) {w : ι → ℝ} {W : ℕ → ℝ} (hW0 : ∀ m, 0 ≤ W m)
    (hw : ∀ τ ∈ T, w τ ≤ W (idx τ).1) (i : Fin (n + 1)) (Δ : (FinerIdx.grid hn i).Idx) :
    ∑ τ ∈ T with max (lay τ) (idx τ).1 = (i : ℕ) ∧ Δ ∈ CubeGrid.cover (FinerIdx.grid hn (idx τ).1) (FinerIdx.grid hn i) (idx τ).2,
      w τ ≤ W i + (S.L : ℝ) ^ 4 * W (i - 1) := by
  have hgr : ∀ a b : Fin (n + 1), a ≤ b → (FinerIdx.grid hn a).side ∣ (FinerIdx.grid hn b).side := fun a b hab =>
    pow_dvd_pow _ (Nat.add_le_add_left hab _)
  let A : Finset (Fin (n + 1)) := Finset.univ.filter fun a => a = i ∨ (a : ℕ) + 1 = i
  let B : Finset (FinerIdx hn) := A.sigma fun a =>
    (CubeGrid.children (FinerIdx.grid hn a) (FinerIdx.grid hn i) Δ).image fun c => ({c} : Finset (FinerIdx.grid hn a).Idx)
  set T' := T.filter fun τ => max (lay τ) (idx τ).1 = (i : ℕ) ∧
    Δ ∈ CubeGrid.cover (FinerIdx.grid hn (idx τ).1) (FinerIdx.grid hn i) (idx τ).2 with hT'
  have hsub : T'.image idx ⊆ B := fun p hp => by
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨hτT, hmax, hΔ⟩ := Finset.mem_filter.1 hτ
    obtain ⟨c, hc⟩ := hT τ hτT
    refine Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, Finset.mem_image.2 ⟨c, ?_, hc.symm⟩⟩
    · have h1 := hlay τ hτT
      rw [Fin.ext_iff]
      omega
    · rw [hc] at hΔ
      obtain ⟨c', hc', hpar⟩ := CubeGrid.mem_cover.1 hΔ
      rw [Finset.mem_singleton.1 hc'] at hpar
      exact CubeGrid.mem_children.2 hpar
  calc ∑ τ ∈ T', w τ ≤ ∑ τ ∈ T', W (idx τ).1 := Finset.sum_le_sum fun τ hτ => hw τ (Finset.mem_filter.1 hτ).1
    _ = ∑ p ∈ T'.image idx, W p.1 := (Finset.sum_image (f := fun p : FinerIdx hn => W p.1) fun a ha b hb hab =>
        hinj (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 hb).1 hab).symm
    _ ≤ ∑ p ∈ B, W p.1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hW0 _
    _ = ∑ a ∈ A, (((FinerIdx.grid hn i).side / (FinerIdx.grid hn a).side : ℕ) : ℝ) ^ 4 * W a := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hai : a ≤ i := Fin.le_def.2 (by
          rcases (Finset.mem_filter.1 ha).2 with h | h
          · rw [h]
          · omega)
        show ∑ _s ∈ (CubeGrid.children (FinerIdx.grid hn a) (FinerIdx.grid hn i) Δ).image
          (fun c => ({c} : Finset (FinerIdx.grid hn a).Idx)), W a = _
        rw [Finset.sum_const, Finset.card_image_of_injective _ Finset.singleton_injective, CubeGrid.card_children (hgr a i hai),
          nsmul_eq_mul, Nat.cast_pow]
    _ ≤ W i + (S.L : ℝ) ^ 4 * W (i - 1) := by
        have hside : ∀ a : Fin (n + 1), (FinerIdx.grid hn a).side = S.L ^ (S.mM + (a : ℕ)) := fun a => rfl
        have hL := S.Lpos
        by_cases hi : ∃ a : Fin (n + 1), (a : ℕ) + 1 = i
        · obtain ⟨a, ha⟩ := hi
          have hA : A = {i, a} := by
            ext b
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
            omega
          have hne : i ≠ a := fun h => by rw [h] at ha; omega
          have e : S.L ^ (S.mM + (i : ℕ)) / S.L ^ (S.mM + (a : ℕ)) = S.L := by
            rw [← ha, ← add_assoc, pow_succ, Nat.mul_div_cancel_left _ (pow_pos hL _)]
          have e' : (i : ℕ) - 1 = a := by omega
          rw [hA, Finset.sum_pair hne, hside, hside, Nat.div_self (pow_pos hL _), e, e', Nat.cast_one, one_pow, one_mul]
        · have hA : A = {i} := by
            ext b
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => h.resolve_right fun h' => hi ⟨b, h'⟩, Or.inl⟩
          rw [hA, Finset.sum_singleton, hside, Nat.div_self (pow_pos hL _), Nat.cast_one, one_pow, one_mul]
          exact le_add_of_nonneg_right (mul_nonneg (by positivity) (hW0 _))

end CoreLean.WilsonLoop

end
