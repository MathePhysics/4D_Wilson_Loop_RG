module

public import CoreLean.CubeField2
public import CoreLean.ContourGauge
public import CoreLean.LP5a
public import CoreLean.SA1c
public import CoreLean.RegularAverages
public import CoreLean.HolderCube

@[expose] public section

/-! # `lem:cube-field`: the modulus, auxiliary estimates

BALABAN_CORE.tex (`959793639893`), proof of `lem:cube-field`, "The modulus": "`E ≔ 𝐔^Θ(γ)`, a product of
`|x − x'|₁/a₀` factors `e^{±ia₀𝔥(b)}`, so that `‖E^{±1} − id‖ ⩽ e^{|x − x'|₁‖𝔥‖_∞} − 1 ⩽ ϱ/8`; hence
`‖Ad_E^{−1}Z − Z‖ ⩽ ‖E^{−1} − id‖‖Z‖‖E‖ + ‖Z‖‖E − id‖ ⩽ ϱ‖Z‖` and `‖Ad_E^{−1}Z‖ ⩽ 2‖Z‖`."

* `norm_prod_sub_one_le_pow`: `‖∏gᵢ − id‖ ⩽ (1 + ε)^m − 1` for `m` factors with `‖gᵢ − id‖ ⩽ ε`;
* `Ad_inv_near`: for `‖E^{±1} − id‖ ⩽ ε ⩽ 1`, `‖Ad_E^{−1}Z − Z‖ ⩽ 3ε‖Z‖`;
* `pairBox_near`: the points of the box of a pair `x, x'` lie within `(|x − x'|₁ + 2)a₀` of `x` and of `x'`, for offsets
  with coordinates in `[0, 2]` (the squares `squareOffsets μ ν`, `squareOffsets_range`). -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`‖∏gᵢ − id‖ ⩽ (1 + ε)^m − 1`.** -/
theorem norm_prod_sub_one_le_pow {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ (l : List (Matrix (Fin N) (Fin N) ℂ)ˣ), (∀ g ∈ l, ‖((g : Matˣ) : Mat) - 1‖ ≤ ε) →
      ‖((l.prod : Matˣ) : Mat) - 1‖ ≤ (1 + ε) ^ l.length - 1
  | [], _ => by simp
  | g :: t, h => by
    have ih := norm_prod_sub_one_le_pow hε t fun g' hg' => h g' (List.mem_cons_of_mem _ hg')
    have hg := h g List.mem_cons_self
    have key := one_add_norm_mul_sub_one (N := N) (g : Mat) ((t.prod : Matˣ) : Mat)
    rw [List.prod_cons, Units.val_mul, List.length_cons, pow_succ]
    have hp : 0 ≤ (1 + ε) ^ t.length := pow_nonneg (by linarith only [hε]) _
    have h1 : (1 + ‖(g : Mat) - 1‖) * (1 + ‖((t.prod : Matˣ) : Mat) - 1‖) ≤ (1 + ε) * (1 + ε) ^ t.length :=
      mul_le_mul (by linarith only [hg]) (by linarith only [ih]) (by positivity) (by linarith only [hε])
    nlinarith only [key, h1]

/-- **`‖Ad_E^{−1}Z − Z‖ ⩽ 3ε‖Z‖`** for `‖E − id‖, ‖E^{−1} − id‖ ⩽ ε ⩽ 1`. -/
theorem Ad_inv_near {E : Matˣ} {ε : ℝ} (hε1 : ε ≤ 1) (hE : ‖((E : Matˣ) : Mat) - 1‖ ≤ ε)
    (hEi : ‖(((E⁻¹ : Matˣ)) : Mat) - 1‖ ≤ ε) (Z : Mat) : ‖Ad E⁻¹ Z - Z‖ ≤ 3 * ε * ‖Z‖ := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hE
  have hEn : ‖((E : Matˣ) : Mat)‖ ≤ 1 + ε := by
    calc ‖((E : Matˣ) : Mat)‖ = ‖(((E : Matˣ) : Mat) - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖((E : Matˣ) : Mat) - 1‖ + ‖(1 : Mat)‖ := norm_add_le _ _
      _ ≤ ε + 1 := add_le_add hE (CoreLean.norm_one_mat_le (N := N))
      _ = 1 + ε := by ring
  have e : Ad E⁻¹ Z - Z = ((((E⁻¹ : Matˣ)) : Mat) - 1) * Z * ((E : Matˣ) : Mat) + Z * (((E : Matˣ) : Mat) - 1) := by
    simp only [Ad, inv_inv]
    noncomm_ring
  rw [e]
  have hZ := norm_nonneg Z
  calc ‖((((E⁻¹ : Matˣ)) : Mat) - 1) * Z * ((E : Matˣ) : Mat) + Z * (((E : Matˣ) : Mat) - 1)‖
      ≤ ‖(((E⁻¹ : Matˣ)) : Mat) - 1‖ * ‖Z‖ * ‖((E : Matˣ) : Mat)‖ + ‖Z‖ * ‖((E : Matˣ) : Mat) - 1‖ :=
        (norm_add_le _ _).trans (add_le_add
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
          (norm_mul_le _ _))
    _ ≤ ε * ‖Z‖ * (1 + ε) + ‖Z‖ * ε := by gcongr
    _ ≤ 3 * ε * ‖Z‖ := by
        have := mul_nonneg (mul_nonneg hε0 hZ) (sub_nonneg.2 hε1)
        nlinarith only [this]

theorem squareOffsets_range (μ ν : Fin 4) : ∀ o ∈ squareOffsets μ ν, ∀ κ, 0 ≤ o κ ∧ o κ ≤ 2 := by
  intro o ho κ
  simp only [squareOffsets, Finset.mem_insert, Finset.mem_singleton] at ho
  rcases ho with rfl | rfl | rfl | rfl
  · simp
  · simp only [Pi.single_apply]; split_ifs <;> norm_num
  · simp only [Pi.single_apply]; split_ifs <;> norm_num
  · simp only [Pi.add_apply, Pi.single_apply]; split_ifs <;> norm_num

variable (S : SeqDom)

/-- **The points of the box of a pair are within `(|x − x'|₁ + 2)a₀` of both sites.** -/
theorem pairBox_near {O : Finset (Fin 4 → ℤ)} (hO : O.Nonempty) (hOr : ∀ o ∈ O, ∀ κ, 0 ≤ o κ ∧ o κ ≤ 2)
    {x x' : Site (SequenceAverages.N0 S)} {z : Tor (ellT S.L S.mT)} (hz : z ∈ pairBox S O hO x x') :
    dist z (S.ef x) ≤ ((Blocks.d1 x x' : ℝ) + 2) * a0 S ∧ dist z (S.ef x') ≤ ((Blocks.d1 x x' : ℝ) + 2) * a0 S := by
  have ha := a0_pos S
  obtain ⟨t, ht, rfl⟩ := hz
  have hinf : ∀ κ, 0 ≤ O.inf' hO (fun o => o κ) := fun κ => Finset.le_inf' _ _ fun o ho => (hOr o ho κ).1
  have hsup : ∀ κ, O.sup' hO (fun o => o κ) ≤ 2 := fun κ => Finset.sup'_le _ _ fun o ho => (hOr o ho κ).2
  set d : Fin 4 → ℤ := fun κ => (x' κ - x κ).valMinAbs with hd
  have hdd : ∀ κ, |(d κ : ℝ)| ≤ (Blocks.d1 x x' : ℝ) := fun κ => by
    have h1 := Blocks.cd_le_d1 x' x κ
    rw [Transports.d1_comm x' x] at h1
    have e : |(d κ : ℝ)| = ((Blocks.cd (x' κ - x κ) : ℕ) : ℝ) := by
      simp only [hd, Blocks.cd]
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [e]; exact_mod_cast h1
  -- the coordinates of `t`
  have hco : ∀ κ, a0 S * ((x κ).val + min 0 (d κ : ℝ)) ≤ t κ ∧ t κ ≤ a0 S * ((x κ).val + (max 0 (d κ : ℝ) + 2)) :=
    fun κ => by
      obtain ⟨h1, h2⟩ := ht κ
      beta_reduce at h1 h2
      have l1z : min 0 (d κ) ≤ min 0 (d κ) + O.inf' hO (fun o => o κ) := by linarith only [hinf κ]
      have l1 : ((min 0 (d κ) + O.inf' hO (fun o => o κ) : ℤ) : ℝ) ≥ min 0 (d κ : ℝ) := by
        have := (Int.cast_le (R := ℝ)).2 l1z
        rwa [Int.cast_min, Int.cast_zero] at this
      have l2z : max 0 (d κ) + O.sup' hO (fun o => o κ) ≤ max 0 (d κ) + 2 := by linarith only [hsup κ]
      have l2 : ((max 0 (d κ) + O.sup' hO (fun o => o κ) : ℤ) : ℝ) ≤ max 0 (d κ : ℝ) + 2 := by
        have := (Int.cast_le (R := ℝ)).2 l2z
        have e : ((max 0 (d κ) + 2 : ℤ) : ℝ) = max 0 (d κ : ℝ) + 2 := by push_cast; rfl
        rw [e] at this
        exact this
      constructor
      · refine le_trans ?_ h1
        exact mul_le_mul_of_nonneg_left (by linarith only [l1]) ha.le
      · refine h2.trans ?_
        exact mul_le_mul_of_nonneg_left (by linarith only [l2]) ha.le
  have hr : 0 ≤ ((Blocks.d1 x x' : ℝ) + 2) * a0 S := by positivity
  -- the site `x'` as `x + d`
  set Y : Fin 4 → ℤ := fun κ => ((x κ).val : ℤ) + d κ with hY
  have hproj : WalkFamilies.projZ S Y = x' := by
    funext κ
    simp only [WalkFamilies.projZ, hY, hd]
    push_cast
    try rw [ZMod.natCast_zmod_val]
    try rw [ZMod.coe_valMinAbs]
    ring
  refine ⟨(dist_pi_le_iff hr).2 fun κ => ?_, (dist_pi_le_iff hr).2 fun κ => ?_⟩
  · have e : S.ef x κ = ((((x κ).val : ℝ) * eta S.L S.k : ℝ) : AddCircle (ellT S.L S.mT)) := rfl
    rw [e, dist_eq_norm, ← AddCircle.coe_sub]
    refine (WalkFamilies.norm_coe_le_abs _ _).trans ?_
    obtain ⟨h1, h2⟩ := hco κ
    have hdk := hdd κ
    have hm : -|(d κ : ℝ)| ≤ min 0 (d κ : ℝ) := by
      rcases le_total 0 (d κ : ℝ) with h | h
      · rw [min_eq_left h]; linarith only [abs_nonneg (d κ : ℝ)]
      · rw [min_eq_right h, abs_of_nonpos h]; linarith only
    have hM : max 0 (d κ : ℝ) ≤ |(d κ : ℝ)| := max_le (abs_nonneg _) (le_abs_self _)
    rw [abs_le]
    have ea : a0 S = eta S.L S.k := rfl
    rw [← ea]
    constructor <;> nlinarith only [h1, h2, hm, hM, hdk, ha]
  · have hx' : S.ef x' κ = (((Y κ : ℝ) * eta S.L S.k : ℝ) : AddCircle (ellT S.L S.mT)) := by
      rw [← WalkFamilies.ef_proj, hproj]
    rw [hx', dist_eq_norm, ← AddCircle.coe_sub]
    refine (WalkFamilies.norm_coe_le_abs _ _).trans ?_
    obtain ⟨h1, h2⟩ := hco κ
    have hdk := hdd κ
    have hm : min 0 (d κ : ℝ) - d κ ≥ -|(d κ : ℝ)| := by
      rcases le_total 0 (d κ : ℝ) with h | h
      · rw [min_eq_left h, abs_of_nonneg h]; linarith only
      · rw [min_eq_right h]; linarith only [abs_nonneg (d κ : ℝ)]
    have hM : max 0 (d κ : ℝ) - d κ ≤ |(d κ : ℝ)| := by
      rcases le_total 0 (d κ : ℝ) with h | h
      · rw [max_eq_right h]; linarith only [abs_nonneg (d κ : ℝ)]
      · rw [max_eq_left h, abs_of_nonpos h]; linarith only
    have ea : a0 S = eta S.L S.k := rfl
    simp only [hY]
    push_cast
    rw [← ea, abs_le]
    have p1 := mul_le_mul_of_nonneg_left hdk ha.le
    have p2 := mul_le_mul_of_nonneg_left hM ha.le
    have p3 := mul_le_mul_of_nonneg_left hm ha.le
    constructor
    · nlinarith only [h1, h2, p1, p2, p3]
    · nlinarith only [h1, h2, p1, p2, p3]

end RetainedSmallField
end CoreLean

end
