module

public import CoreLean.CubeCountTorus
public import CoreLean.WilsonLoop.Core.TorusDilation

@[expose] public section

/-!
# The linear size of a union of cubes does not depend on the unit of length

`lem:cube-count` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) is stated in upstream's
`CubeCountTorus.lean` for the grid of side `s` with `N` cubes in each direction of the torus
`(ℝ / sNℤ)⁴`, with the linear size `CoreLean.size s N X` (`eq:contracted-size` with `D = ∅`).
The linear size counts lengths in units of the side `s`, so it does not depend on `s`: the
dilation `z ↦ (t/s) z` of the torus (`CoreLean.Lattices.torDilate`) maps the cubes, segments and
admissible families of the grid of side `s` onto those of the grid of side `t`, and multiplies
every length by `t/s`.  The same union of cubes is read with the side `M a_j` on upstream's torus
of side `ℓ_𝕋` and with the side `M L^j` on the fine lattice; this file identifies the two sizes.

## Main statements

* `CoreLean.Admissible.dilate`: the dilation of an admissible family is admissible.
* `CoreLean.size_indep_side`: `size s N X = size t N X` for `s, t > 0`.
* `CoreLean.size_empty`: the empty union has the linear size `0`.

## References

* Core, `def:localisation`(iii), `eq:contracted-size`, `lem:cube-count`.
-/

open Set
open scoped Pointwise

noncomputable section

namespace CoreLean

open Lattices

variable {N : ℕ} [NeZero N] {s t : ℝ}

/-- The dilation of the torus of the grid of side `s` onto that of the grid of side `t`. -/
abbrev dil (hs : 0 < s) (ht : 0 < t) : Torus s N ≃+ Torus t N :=
  torDilate (s * N) (t * N) (mul_pos hs (by exact_mod_cast (NeZero.pos N))).ne'
    (mul_pos ht (by exact_mod_cast (NeZero.pos N))).ne'

/-- The factor `(sN)⁻¹ (tN) = t/s` of the dilation. -/
abbrev fac (s t : ℝ) (N : ℕ) : ℝ := (s * N)⁻¹ * (t * N)

private theorem fac_pos (hs : 0 < s) (ht : 0 < t) : 0 < fac s t N := by
  have : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  unfold fac
  positivity

private theorem fac_eq (hs : 0 < s) : fac s t N = t / s := by
  have : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  unfold fac
  field_simp

private theorem fac_mul (hs : 0 < s) : fac s t N * s = t := by
  have : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  unfold fac
  field_simp

private theorem dil_proj (hs : 0 < s) (ht : 0 < t) (x : Fin 4 → ℝ) :
    dil (N := N) hs ht (proj s N x) = proj t N (fac s t N • x) := by
  funext ν
  simp only [torDilate_apply, proj, AddCircle.equivAddCircle_apply_mk, Pi.smul_apply,
    smul_eq_mul]
  congr 1
  ring

private theorem continuous_dil (hs : 0 < s) (ht : 0 < t) : Continuous (dil (N := N) hs ht) :=
  (LipschitzWith.of_dist_le_mul fun z w ↦ by
    rw [dist_torDilate, Real.coe_toNNReal _ (abs_nonneg _)]).continuous

private theorem image_dil_segSet (hs : 0 < s) (ht : 0 < t) (σ : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    dil (N := N) hs ht '' segSet s N σ = segSet t N (fac s t N • σ) := by
  rw [segSet, segSet, image_image]
  refine image_congr fun θ _ ↦ ?_
  rw [dil_proj, smul_add, smul_comm, Prod.smul_fst, Prod.smul_snd]

private theorem dil_centre (hs : 0 < s) (ht : 0 < t) (k : Fin 4 → ZMod N) :
    dil hs ht (centre s N k) = centre t N k := by
  rw [centre, dil_proj, centre]
  congr 1
  funext ν
  change fac s t N * (s * _) = t * _
  rw [← mul_assoc, fac_mul hs]

private theorem image_dil_cube (hs : 0 < s) (ht : 0 < t) (k : Fin 4 → ZMod N) :
    dil hs ht '' cube s N k = cube t N k := by
  have hc := fac_pos (N := N) hs ht
  have hd : ∀ z w, dist (dil (N := N) hs ht z) (dil hs ht w) = fac s t N * dist z w :=
    fun z w ↦ by rw [dist_torDilate, abs_of_pos hc]
  have h2 : fac s t N * (s / 2) = t / 2 := by linarith [fac_mul (N := N) (t := t) hs]
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [cube, Metric.mem_closedBall, ← dil_centre hs ht, hd, ← h2]
    exact mul_le_mul_of_nonneg_left (Metric.mem_closedBall.1 hw) hc.le
  · intro hz
    refine ⟨(dil hs ht).symm z, ?_, (dil hs ht).apply_symm_apply z⟩
    have h1 := hd ((dil hs ht).symm z) (centre s N k)
    rw [AddEquiv.apply_symm_apply, dil_centre] at h1
    rw [cube, Metric.mem_closedBall] at hz ⊢
    exact le_of_mul_le_mul_left (by rw [← h1, h2]; exact hz) hc

private theorem image_dil_cubes (hs : 0 < s) (ht : 0 < t) (X : Finset (Fin 4 → ZMod N)) :
    dil hs ht '' cubes s N X = cubes t N X := by
  simp only [cubes, image_iUnion₂, image_dil_cube]

private theorem eu_smul {c : ℝ} (hc : 0 ≤ c) (v : Fin 4 → ℝ) : eu (c • v) = c * eu v := by
  simp only [eu, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- **The dilation of an admissible family is admissible**: if a family `S` of segments is
admissible in `eq:contracted-size` for the union `X` of cubes of the grid of side `s`, its image
under the dilation by `t/s` is admissible for `X` in the grid of side `t`. -/
theorem Admissible.dilate (hs : 0 < s) (ht : 0 < t) {X : Finset (Fin 4 → ZMod N)}
    {S : Finset ((Fin 4 → ℝ) × (Fin 4 → ℝ))} (h : Admissible s N X S) :
    Admissible t N X (S.image ((t / s) • ·)) := by
  classical
  rw [← fac_eq (N := N) hs]
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨fun σ' hσ' ↦ ?_, fun c hc ↦ ?_, ?_⟩
  · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hσ'
    rw [← image_dil_segSet hs ht, ← image_dil_cubes hs ht]
    exact image_mono (h₁ σ hσ)
  · obtain ⟨σ, hσ, hne⟩ := h₂ c hc
    refine ⟨_, Finset.mem_image_of_mem _ hσ, ?_⟩
    rw [← image_dil_segSet hs ht, ← image_dil_cube hs ht]
    exact (hne.image _).mono (image_inter_subset _ _ _)
  · have e : (⋃ σ' ∈ S.image (fac s t N • ·), segSet t N σ') =
        dil (N := N) hs ht '' ⋃ σ ∈ S, segSet s N σ := by
      rw [Finset.set_biUnion_finset_image, image_iUnion₂]
      simp only [image_dil_segSet]
    rw [e]
    exact h₃.image _ (continuous_dil hs ht).continuousOn

private theorem sum_eu_image {c : ℝ} (hc : 0 < c) (S : Finset ((Fin 4 → ℝ) × (Fin 4 → ℝ))) :
    ∑ σ ∈ S.image (c • ·), eu σ.2 = c * ∑ σ ∈ S, eu σ.2 := by
  classical
  rw [Finset.sum_image fun _ _ _ _ e ↦ smul_right_injective _ hc.ne' e, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ eu_smul hc.le σ.2

/-- The lengths of the admissible families of the grid of side `t` are `t/s` times those of the
grid of side `s`. -/
private theorem lengths_eq (hs : 0 < s) (ht : 0 < t) (X : Finset (Fin 4 → ZMod N)) :
    (fun S ↦ ∑ σ ∈ S, eu σ.2) '' {S | Admissible t N X S} =
      (t / s) • ((fun S ↦ ∑ σ ∈ S, eu σ.2) '' {S | Admissible s N X S}) := by
  ext x
  simp only [mem_image, mem_ofPred_eq, mem_smul_set, smul_eq_mul]
  constructor
  · rintro ⟨S', hS', rfl⟩
    refine ⟨_, ⟨_, hS'.dilate ht hs, rfl⟩, ?_⟩
    rw [sum_eu_image (div_pos hs ht), ← mul_assoc,
      show t / s * (s / t) = 1 by field_simp, one_mul]
  · rintro ⟨_, ⟨S, hS, rfl⟩, rfl⟩
    exact ⟨_, hS.dilate hs ht, sum_eu_image (div_pos ht hs) S⟩

/-- **The linear size does not depend on the side of the cubes** (`eq:contracted-size`, lengths
in units of the side): `size s N X = size t N X` for `s, t > 0`. -/
theorem size_indep_side (hs : 0 < s) (ht : 0 < t) (X : Finset (Fin 4 → ZMod N)) :
    size s N X = size t N X := by
  rw [size, size, lengths_eq hs ht, Real.sInf_smul_of_nonneg (div_pos ht hs).le, smul_eq_mul,
    ← mul_assoc]
  congr 1
  field_simp

/-- **The empty union of cubes has the linear size `0`**: the empty family of segments is
admissible. -/
@[simp]
theorem size_empty : size s N ∅ = 0 := by
  have h0 : (0 : ℝ) ∈ (fun S ↦ ∑ σ ∈ S, eu σ.2) '' {S | Admissible s N ∅ S} :=
    ⟨∅, ⟨by simp, by simp, by simpa using isPreconnected_empty⟩, by simp⟩
  have hnn : ∀ x ∈ (fun S ↦ ∑ σ ∈ S, eu σ.2) '' {S | Admissible s N ∅ S}, 0 ≤ x := by
    rintro _ ⟨S, -, rfl⟩
    exact Finset.sum_nonneg fun σ _ ↦ eu_nonneg _
  rw [size, le_antisymm (csInf_le ⟨0, hnn⟩ h0) (Real.sInf_nonneg hnn), mul_zero]

end CoreLean
