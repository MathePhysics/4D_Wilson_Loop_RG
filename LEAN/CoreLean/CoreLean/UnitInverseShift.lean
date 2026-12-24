module

public import CoreLean.UnitInverseKernel

@[expose] public section

/-! # `lem:unit-inverse-walks`(i): the shifted operator and its kernel on `𝔤^c`

BALABAN_CORE.tex, l. 10763, with the shift of `UnitInverseWalksT` (module documentation there). For an operator `Γ` on
the data with values in `𝔤^c` (`πΓ = Γ`) and `x ≥ 0`, the kernel of `x + Γ` on `𝔤^c` (`gKer`, on a set `R` of bonds,
`lieCE →L lieCE`) extended by `0` off `𝔤^c`, with `(x + 1)P_{Wᗮ}` on the diagonal, is the kernel of the shifted
operator `x + Γπ + (1 − π)` (`entry_shift`). The norms of the entries of `gKer` are bounded through the entries of `Γ`
(`norm_gKer_le`, the factor `√N` comparing the operator norms), and `gKer` is additive in `Γ` (`gKer_sub`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SequenceIndex KernelEmbed
open scoped Classical

variable {N : ℕ} [NeZero N] {S : SeqDom} {R : Set (LBond S)} {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "EN" => EuclideanSpace ℂ (Fin N × Fin N)
local notation "Dat" => (LBond S → Mat) →L[ℂ] (LBond S → Mat)

/-- The entry of `x + Γ` on all of `ℂ^{N×N}`: `flat Z ↦ flat(xδ_{cc'}Z + Γ[c, c']Z)`. -/
def gKerFull (Γ : Dat) (x : ℝ) (c c' : R) : EN →ₗ[ℂ] EN where
  toFun v := flat ((if c = c' then ((x : ℝ) : ℂ) • flat.symm v else 0) + entry Γ c.1 c'.1 (flat.symm v))
  map_add' v w := by
    have e : flat.symm (v + w) = flat.symm v + flat.symm w := map_add _ _ _
    rw [e, entry_add_arg]
    split_ifs <;> simp only [smul_add, add_zero, zero_add, map_add, map_zero] <;> abel
  map_smul' a v := by
    rw [RingHom.id_apply, LinearEquiv.map_smul flat.symm a v, entry_smul]
    split_ifs
    · rw [smul_comm, ← smul_add, LinearEquiv.map_smul]
    · rw [zero_add, zero_add, LinearEquiv.map_smul]

lemma gKerFull_apply (Γ : Dat) (x : ℝ) (c c' : R) (Z : Mat) :
    gKerFull Γ x c c' (flat Z) = flat ((if c = c' then ((x : ℝ) : ℂ) • Z else 0) + entry Γ c.1 c'.1 Z) := by
  simp only [gKerFull, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.symm_apply_apply]

/-- `x + Γ` maps `𝔤^c` into itself if `Γ` has its values in `𝔤^c`. -/
lemma gKerFull_mem (Γ : Dat) (hΓ : ∀ f c, Γ f c ∈ G.lieC) (x : ℝ) (c c' : R) :
    ∀ v ∈ lieCE hG, gKerFull Γ x c c' v ∈ lieCE hG := by
  intro v hv
  have hv' := (mem_lieCE' hG).1 hv
  have hZ : flat.symm v = flat.symm v := rfl
  rw [show v = flat (flat.symm v) from (LinearEquiv.apply_symm_apply _ _).symm, gKerFull_apply, mem_lieCE]
  refine (GaugeGroup.mem_lieCSubmodule hG).1 (add_mem ?_ ((GaugeGroup.mem_lieCSubmodule hG).2 (hΓ _ _)))
  split_ifs
  · exact (GaugeGroup.lieCSubmodule hG).smul_mem _ ((GaugeGroup.mem_lieCSubmodule hG).2 hv')
  · exact zero_mem _

/-- **The kernel of `x + Γ` on `𝔤^c`.** -/
def gKer (Γ : Dat) (hΓ : ∀ f c, Γ f c ∈ G.lieC) (x : ℝ) : R → R → (lieCE hG →L[ℂ] lieCE hG) :=
  fun c c' => LinearMap.toContinuousLinearMap ((gKerFull Γ x c c').restrict (gKerFull_mem hG Γ hΓ x c c'))

lemma gKer_coe (Γ : Dat) (hΓ : ∀ f c, Γ f c ∈ G.lieC) (x : ℝ) (c c' : R) (v : lieCE hG) :
    ((gKer hG Γ hΓ x c c' v : lieCE hG) : EN) = gKerFull Γ x c c' v := rfl

/-- `π` sends `δ_{c'}Z` to `δ_{c'}πZ`. -/
lemma projD_single (c' : LBond S) (Z : Mat) :
    projD hG S (Pi.single c' Z) = Pi.single c' (piProj hG Z) := by
  funext b
  rw [projD_apply]
  by_cases h : b = c'
  · subst h
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h]
    simpa using proj_smul hG 0 (0 : Mat)

/-- **The kernel of the shifted operator** `x + Γπ + (1 − π)`: `K̂ + (x + 1)P_{Wᗮ}`, `K = gKer Γ x`. -/
theorem entry_shift (Γ : Dat) (hΓ : ∀ f c, Γ f c ∈ G.lieC) (x : ℝ) (c c' : R) (Z : Mat) :
    (embK (lieCE hG) (gKer hG Γ hΓ x) + compK (lieCE hG) (x + 1) : R → R → (EN →L[ℂ] EN)) c c' (flat Z) =
      flat (entry (((x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (LBond S → Mat) + Γ.comp (projD hG S) +
        (ContinuousLinearMap.id ℂ (LBond S → Mat) - projD hG S)) c.1 c'.1 Z) := by
  have hw : ((lieCE hG).orthogonalProjectionOnto (flat Z) : EN) = flat (piProj hG Z) := (flat_proj hG Z).symm
  have hP : (lieCE hG)ᗮ.starProjection (flat Z) = flat (Z - piProj hG Z) := by
    rw [map_sub, flat_proj]
    exact (eq_sub_of_add_eq' ((lieCE hG).starProjection_add_starProjection_orthogonal (flat Z)))
  have hK : embK (lieCE hG) (gKer hG Γ hΓ x) c c' (flat Z) =
      flat ((if c = c' then ((x : ℝ) : ℂ) • piProj hG Z else 0) + entry Γ c.1 c'.1 (piProj hG Z)) := by
    rw [embK_apply, gKer_coe, hw, gKerFull_apply]
  have hent : entry (((x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (LBond S → Mat) + Γ.comp (projD hG S) +
      (ContinuousLinearMap.id ℂ (LBond S → Mat) - projD hG S)) c.1 c'.1 Z =
      (if c = c' then ((x : ℝ) : ℂ) • Z + (Z - piProj hG Z) else 0) + entry Γ c.1 c'.1 (piProj hG Z) := by
    unfold entry
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      projD_single hG]
    by_cases h : c = c'
    · subst h
      rw [if_pos rfl, Pi.single_eq_same, Pi.single_eq_same]
      abel
    · have hne : c.1 ≠ c'.1 := fun he => h (Subtype.ext he)
      rw [if_neg h, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne]
      simp
  rw [Pi.add_apply, Pi.add_apply, ContinuousLinearMap.add_apply, hK, hent]
  by_cases h : c = c'
  · subst h
    simp only [compK, if_true, ContinuousLinearMap.smul_apply, hP]
    rw [← map_smul, ← map_add]
    congr 1
    push_cast
    rw [add_smul, one_smul, smul_sub]
    abel
  · simp only [compK, if_neg h, ContinuousLinearMap.zero_apply, add_zero, zero_add]

/-- **The norm of an entry of `gKer`**: at most `xδ_{cc'} + √Nb` if `‖Γ[c, c']Z‖ ≤ b‖Z‖`. -/
lemma norm_gKer_le (Γ : Dat) (hΓ : ∀ f c, Γ f c ∈ G.lieC) {x : ℝ} (hx : 0 ≤ x) (c c' : R) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ Z : Mat, ‖entry Γ c.1 c'.1 Z‖ ≤ b * ‖Z‖) :
    ‖gKer hG Γ hΓ x c c'‖ ≤ (if c = c' then x else 0) + Real.sqrt N * b := by
  have h0 : 0 ≤ (if c = c' then x else 0) + Real.sqrt N * b := by
    have : 0 ≤ (if c = c' then x else 0) := by split_ifs <;> linarith
    positivity
  refine ContinuousLinearMap.opNorm_le_bound _ h0 fun v => ?_
  set Z := flat.symm (v : EN) with hZ
  have hv : (v : EN) = flat Z := by rw [hZ, LinearEquiv.apply_symm_apply]
  have hZv : ‖Z‖ ≤ ‖v‖ := by
    have h1 := opNorm_le_sqrt_mul_hs Z
    rwa [← norm_flat, ← hv] at h1
  rw [← Submodule.norm_coe, gKer_coe, hv, gKerFull_apply, map_add]
  have hnv : ‖(v : EN)‖ = ‖v‖ := Submodule.norm_coe v
  refine (norm_add_le _ _).trans ?_
  have e1 : ‖flat (if c = c' then ((x : ℝ) : ℂ) • Z else 0)‖ ≤ (if c = c' then x else 0) * ‖v‖ := by
    split_ifs
    · rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hx, ← hv, hnv]
    · simp
  have e2 : ‖flat (entry Γ c.1 c'.1 Z)‖ ≤ Real.sqrt N * b * ‖v‖ := by
    rw [norm_flat]
    calc Real.sqrt N * hs (entry Γ c.1 c'.1 Z) ≤ Real.sqrt N * (b * ‖Z‖) :=
          mul_le_mul_of_nonneg_left ((hs_le_opNorm (NeZero.pos N) _).trans (h Z)) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt N * (b * ‖v‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZv hb) (Real.sqrt_nonneg _)
      _ = Real.sqrt N * b * ‖v‖ := by ring
  calc _ ≤ (if c = c' then x else 0) * ‖v‖ + Real.sqrt N * b * ‖v‖ := add_le_add e1 e2
    _ = _ := by ring

/-- **The entries of `gKer`, pointwise**: `‖gKer Γ x[c, c']v‖ ≤ (xδ_{cc'} + √Nb)‖v‖`. -/
lemma norm_gKer_apply_le (Γ : Dat) (hΓ : ∀ f c, Γ f c ∈ G.lieC) {x : ℝ} (hx : 0 ≤ x) (c c' : R) {b : ℝ}
    (hb : 0 ≤ b) (h : ∀ Z : Mat, ‖entry Γ c.1 c'.1 Z‖ ≤ b * ‖Z‖) (v : lieCE hG) :
    ‖gKer hG Γ hΓ x c c' v‖ ≤ ((if c = c' then x else 0) + Real.sqrt N * b) * ‖v‖ :=
  ContinuousLinearMap.le_of_opNorm_le _ (norm_gKer_le hG Γ hΓ hx c c' hb h) v

omit [NeZero N] in
/-- `|πZ| ≤ |Z|` in the Hilbert–Schmidt norm. -/
lemma norm_flat_proj_le (Z : Mat) : ‖flat (piProj hG Z)‖ ≤ ‖flat Z‖ := by
  rw [flat_proj]
  exact (lieCE hG).norm_starProjection_apply_le _

/-- **The kernel of an operator whose entries act through `π`**: `‖uKer X[k, k']‖ ≤ √Nb` if
`X[k, k']Z = Y[k, k']πZ` and `‖Y[k, k']W‖ ≤ b‖W‖`. -/
lemma norm_uKer_le_proj [Fintype R] (s : Finset R) (X Y : Dat) (k k' : s) {b : ℝ} (hb : 0 ≤ b)
    (hXY : ∀ Z, entry X k.1.1 k'.1.1 Z = entry Y k.1.1 k'.1.1 (piProj hG Z))
    (h : ∀ W : Mat, ‖entry Y k.1.1 k'.1.1 W‖ ≤ b * ‖W‖) : ‖uKer s X k k'‖ ≤ Real.sqrt N * b := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.sqrt_nonneg _) hb) fun v => ?_
  set Z := flat.symm v with hZ
  have hv : v = flat Z := by rw [hZ, LinearEquiv.apply_symm_apply]
  have hPZ : ‖piProj hG Z‖ ≤ ‖v‖ := by
    have h1 := opNorm_le_sqrt_mul_hs (piProj hG Z)
    rw [← norm_flat] at h1
    rw [hv]
    exact h1.trans (norm_flat_proj_le hG Z)
  rw [hv, uKer_apply, hXY, norm_flat, ← hv]
  calc Real.sqrt N * hs (entry Y k.1.1 k'.1.1 (piProj hG Z)) ≤ Real.sqrt N * (b * ‖piProj hG Z‖) :=
        mul_le_mul_of_nonneg_left ((hs_le_opNorm (NeZero.pos N) _).trans (h _)) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt N * (b * ‖v‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPZ hb) (Real.sqrt_nonneg _)
    _ = Real.sqrt N * b * ‖v‖ := by ring

/-- **`gKer` is additive in `Γ`**: `gKer Γ₁ x - gKer Γ₀ x = gKer (Γ₁ - Γ₀) 0`. -/
lemma gKer_sub (Γ₁ Γ₀ : Dat) (h₁ : ∀ f c, Γ₁ f c ∈ G.lieC) (h₀ : ∀ f c, Γ₀ f c ∈ G.lieC)
    (h₁₀ : ∀ f c, (Γ₁ - Γ₀) f c ∈ G.lieC) (x : ℝ) :
    gKer hG Γ₁ h₁ x - gKer hG Γ₀ h₀ x = (gKer hG (Γ₁ - Γ₀) h₁₀ 0 : R → R → (lieCE hG →L[ℂ] lieCE hG)) := by
  funext c c'
  ext1 v
  apply Subtype.ext
  simp only [Pi.sub_apply, ContinuousLinearMap.sub_apply, Submodule.coe_sub, gKer_coe]
  set Z := flat.symm (v : EN) with hZ
  have hv : (v : EN) = flat Z := by rw [hZ, LinearEquiv.apply_symm_apply]
  rw [hv, gKerFull_apply, gKerFull_apply, gKerFull_apply, ← map_sub, entry_sub]
  congr 1
  split_ifs <;> simp

end WalkFamilies
end CoreLean

end
