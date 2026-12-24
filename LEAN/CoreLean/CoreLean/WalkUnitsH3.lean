/-
`lem:walk-units`(ii), the first Hölder bound with the scaling of the core, in the frame of `ScalarHyp` (trivial transports,
the scale `j(y)`): `ζ𝒟(hv) = (ζh^𝒟)𝒟v + ζ((∂_𝒟h)v)`; the first term by `holder_grad`/`holder_Dbw`, the second by
`eq:unit-holder` (`holder_vi_triv`) applied to the form `(∂_𝒟h)v`, whose size and differences on the cube of the radius
`2a_j` about `y` are bounded by the suprema of `v` and `D_νv` there (`sup_u`, `sup_Du`), the mixed second differences of
`h` (`m₂`) and the field on the bonds of the cube (`‖X‖ ≤ α₁La_j^{-1}`, `normX_cube`).

* `normX_cube`, `step_v`;
* `holder_DF2`.
-/
module

public import CoreLean.WalkUnitsH2

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SFLocal LocalLaplacian InteriorSchauder
  SmallFieldDecay SmallFieldCoercivity SequenceOperators CompressedInverse SFBounds

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable [NeZero N]

section Frame

variable {T : SeqDom} {X : Fin 4 → Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ} {α₁ : ℝ}
  {η : ℝ} {ΩD : Set (Site (SequenceAverages.N0 T))} {δ : ℝ}

/-- **The field on a bond of the cube of the radius `2a_j` about `y`**: `‖X_μ(z)‖ ≤ α₁La_j^{-1}`. -/
lemma normX_cube {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) {y z : Site (SequenceAverages.N0 T)} (μ : Fin 4)
    (hz : (dinf z y : ℝ) < 2 * (T.L : ℝ) ^ (T.toDomSeq).sc y)
    (hz' : (dinf (z + unit _ μ) y : ℝ) < 2 * (T.L : ℝ) ^ (T.toDomSeq).sc y) :
    ‖X μ z‖ ≤ α₁ * T.L * ((T.L : ℝ) ^ (T.toDomSeq).sc y)⁻¹ := by
  have h1 := sc_cube_ge T H.hRM8 hz
  have h2 := sc_cube_ge T H.hRM8 hz'
  set i := min ((T.toDomSeq).sc z) ((T.toDomSeq).sc (z + unit _ μ))
  have hL1 : (1 : ℝ) ≤ T.L := by exact_mod_cast (show 1 ≤ T.L by have := T.three_le_L; omega)
  have hx : T.ef z ∈ T.Ω i := (T.toDomSeq).Ω_anti (min_le_left _ _) (T.ef_mem_sc z)
  have hx' : T.ef (z + unit _ μ) ∈ T.Ω i := (T.toDomSeq).Ω_anti (min_le_right _ _) (T.ef_mem_sc _)
  have hb := H.hX.hA i z μ hx hx'
  have hi : (T.toDomSeq).sc y ≤ i + 1 := by simp only [i]; omega
  have hpow : ((T.L : ℝ) ^ i)⁻¹ ≤ T.L * ((T.L : ℝ) ^ (T.toDomSeq).sc y)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), ← div_eq_inv_mul, div_le_iff₀ (by positivity), ← pow_succ']
    exact pow_le_pow_right₀ hL1 hi
  have h0 := H.hα0
  calc ‖X μ z‖ ≤ α₁ * ((T.L : ℝ) ^ i)⁻¹ := hb
    _ ≤ α₁ * (T.L * ((T.L : ℝ) ^ (T.toDomSeq).sc y)⁻¹) := mul_le_mul_of_nonneg_left hpow h0
    _ = _ := by ring

/-- **The difference of `v` along a forward bond of the cube**: `|v(z + e_μ) - v(z)| ≤ |D_μv(z)| + 6‖X_μ(z)‖|v(z + e_μ)|`. -/
lemma step_v {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) (v : Site (SequenceAverages.N0 T) → Mat) (μ : Fin 4)
    (z : Site (SequenceAverages.N0 T)) :
    hs (v (z + unit _ μ) - v z) ≤ hs (Dfw 1 (cfgX X) μ v z) + 6 * ‖X μ z‖ * hs (v (z + unit _ μ)) := by
  have e : v (z + unit _ μ) - v z = Dfw 1 (cfgX X) μ v z - (Ad (cfgX X μ z) (v (z + unit _ μ)) - v (z + unit _ μ)) := by
    simp only [Dfw, inv_one, one_smul]; abel
  rw [e]
  refine (RegularAverages.hs_sub_le' _ _).trans ?_
  exact add_le_add le_rfl (hs_Ad_exp_sub_le (H.normX_le μ z) _)
/-- **`lem:walk-units`(ii), `‖ζ𝒟Fλ‖^{(j)}_β`** with the scaling of the core, in the frame, at the scale `j = j(y)`: with
`S_v`, `S_{dv}` the suprema of `v` and `D_νv` on the cube of the radius `2a_j` (`sup_u`, `sup_Du`) and
`t = √N(m₁S_v + a_j(m₁(S_{dv} + 6α₁La_j^{-1}S_v) + m₂S_v))`,
`‖ζ𝒟Fλ‖^{(j)}_β ≤ (Z_β + Z_∞m₁a_j + Z_∞)K_{hb}a_j^{-2}e^{-φ(y)}M₀ + (Z_∞ + Z_β)t`. -/
theorem holder_DF2_on {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) (h : Site (SequenceAverages.N0 T) → ℝ) (hh1 : ∀ z, |h z| ≤ 1) {m1 m2 : ℝ}
    (hm1 : ∀ μ z, |h (z + unit _ μ) - h z| ≤ m1 ∧ |h (z - unit _ μ) - h z| ≤ m1)
    (hhl : ∀ x x', |h x - h x'| ≤ m1 * Blocks.d1 x x')
    (hm20 : 0 ≤ m2)
    (hm2 : ∀ (b : Bool) (κ : Fin 4) (b' : Bool) (ν : Fin 4) (z : Site (SequenceAverages.N0 T)), z ∈ ΩD →
      |h (z + sh b κ + sh b' ν) - h (z + sh b κ) - h (z + sh b' ν) + h z| ≤ m2)
    (b : Bool) (κ : Fin 4)
    {y y' : Site (SequenceAverages.N0 T)} (hy' : y' ∈ detB T.toDomSeq) {lam : Site (SequenceAverages.N0 T) → Mat}
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hsupp : ∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → lam x' = 0)
    (hbd : ∀ x', hs (lam x') ≤ Λ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ζ : Site (SequenceAverages.N0 T) → ℝ)
    {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi)
    (hζs : ∀ x, (T.L : ℝ) ^ (T.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
    (hζm : ∀ x x', (Blocks.d1 x x' : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y →
      |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β) :
    Transports.holderNorm T.L ((T.toDomSeq).sc y) SmallPlaquettes.triv β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dd b (cfgX X) κ (FL T (cfgX X) W ΩD h lam) x) ≤
      (Zβ + Zi * m1 * (T.L : ℝ) ^ (T.toDomSeq).sc y + Zi) *
          (Khb T N δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β * (((T.L : ℝ) ^ (T.toDomSeq).sc y)⁻¹ ^ 2 *
            Real.exp (-phiY T δ y' y) * M0 T (Csc T N) y' Λ 0)) +
        (Zi + Zβ) * (Real.sqrt N * (m1 * (C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) *
            (T.L * ((T.L : ℝ) ^ (T.toDomSeq).sc y)⁻¹) * (Real.exp (8 * T.L * δ) * Real.exp (-phiY T δ y' y)) *
              M0 T (Csc T N) y' Λ 0) +
          (T.L : ℝ) ^ (T.toDomSeq).sc y * (m1 * ((Cd T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) +
              24 * α₁ * (T.L : ℝ) ^ 2 * C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4)) *
              ((T.L : ℝ) ^ 2 * ((T.L : ℝ) ^ (T.toDomSeq).sc y)⁻¹ ^ 2) *
              (Real.exp (8 * T.L * δ) * Real.exp (-phiY T δ y' y)) * M0 T (Csc T N) y' Λ 0 +
            6 * (α₁ * T.L * ((T.L : ℝ) ^ (T.toDomSeq).sc y)⁻¹) * (C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) *
              (T.L * ((T.L : ℝ) ^ (T.toDomSeq).sc y)⁻¹) * (Real.exp (8 * T.L * δ) * Real.exp (-phiY T δ y' y)) *
                M0 T (Csc T N) y' Λ 0)) +
            m2 * (C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L * ((T.L : ℝ) ^ (T.toDomSeq).sc y)⁻¹) *
              (Real.exp (8 * T.L * δ) * Real.exp (-phiY T δ y' y)) * M0 T (Csc T N) y' Λ 0)))) := by
  have hm10 : 0 ≤ m1 := (abs_nonneg _).trans (hm1 0 y).1
  have hL : (0 : ℝ) < T.L := by exact_mod_cast T.Lpos
  set aj := (T.L : ℝ) ^ (T.toDomSeq).sc y
  have haj : 0 < aj := by positivity
  set s : Site (SequenceAverages.N0 T) := sh b κ
  have hfs : ∀ x, (T.L : ℝ) ^ (T.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → hmul h lam x = 0 := fun x hx => by
    have : x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' := fun hm => absurd (dinf_lt_of_blk T hm) (not_lt.2 hx)
    simp only [hmul, hsupp x this, smul_zero]
  have Hb := H.sfbHyp hy' (f := hmul h lam) (g := 0) (F := Λ) (G := 0) hΛ le_rfl hfs (fun μ x _ => rfl)
    (fun x => (hs_hmul_le h hh1 lam x).trans (hbd x)) (fun μ x => by simp [hs, hs2, ntr])
  set v := Gp' T.toDomSeq (cfgX X) W ΩD (hmul h lam)
  have ev : Gp' T.toDomSeq (cfgX X) W ΩD (hmul h lam + Ds1L a1 (cfgX X) 0) = v := by rw [map_zero, add_zero]
  -- the split
  set ζ1 : Site (SequenceAverages.N0 T) → ℝ := fun x => ζ x * h (x + s)
  set f : Site (SequenceAverages.N0 T) → Mat := fun x => (((h (x + s) - h x : ℝ)) : ℂ) • v x
  have hsplit : (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dd b (cfgX X) κ (FL T (cfgX X) W ΩD h lam) x) =
      (fun (_ : Unit) x => ((ζ1 x : ℝ) : ℂ) • Dd b (cfgX X) κ v x + ((ζ x : ℝ) : ℂ) • f x) := by
    funext _ x
    rw [FL_apply, Dd_hmul]
    simp only [ζ1, f]
    push_cast
    module
  rw [hsplit]
  refine (holderNorm_add_le' _ _).trans (add_le_add ?_ ?_)
  · -- the first term
    have hζ1s : ∀ x, (T.L : ℝ) ^ (T.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ1 x = 0 := fun x hx => by
      simp only [ζ1, hζs x hx, zero_mul]
    have hζ1b : ∀ x, |ζ1 x| ≤ Zi := fun x => by
      simp only [ζ1]; rw [abs_mul]
      nlinarith [hζb x, hh1 (x + s), abs_nonneg (ζ x), abs_nonneg (h (x + s))]
    have hdβ : ∀ x x' : Site (SequenceAverages.N0 T), (Blocks.d1 x x' : ℝ) ≤ aj →
        (Blocks.d1 x x' : ℝ) ≤ aj * ((Blocks.d1 x x' : ℝ) / aj) ^ β := fun x x' hd =>
      le_mul_rpow_div (Nat.cast_nonneg _) haj hd hβ0 hβ1.le
    have hζ1m : ∀ x x', (Blocks.d1 x x' : ℝ) ≤ aj →
        |ζ1 x - ζ1 x'| ≤ (Zβ + Zi * m1 * aj) * ((Blocks.d1 x x' : ℝ) / aj) ^ β := fun x x' hd => by
      simp only [ζ1]
      have e : ζ x * h (x + s) - ζ x' * h (x' + s) =
          (ζ x - ζ x') * h (x + s) + ζ x' * (h (x + s) - h (x' + s)) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h1 : |ζ x - ζ x'| * |h (x + s)| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / aj) ^ β :=
        (mul_le_of_le_one_right (abs_nonneg _) (hh1 _)).trans (hζm x x' hd)
      have h2 : |ζ x'| * |h (x + s) - h (x' + s)| ≤ Zi * (m1 * (aj * ((Blocks.d1 x x' : ℝ) / aj) ^ β)) := by
        have hl := hhl (x + s) (x' + s)
        rw [d1_add_add] at hl
        exact mul_le_mul (hζb x') (hl.trans (mul_le_mul_of_nonneg_left (hdβ x x' hd) hm10)) (abs_nonneg _) hZi
      nlinarith
    have hpow1 : ((T.L : ℝ) ^ (T.toDomSeq).sc y / aj) ^ β = 1 := by rw [div_self haj.ne', Real.one_rpow]
    have hpow1' : (((T.L : ℝ) ^ (T.toDomSeq).sc y) / ((T.L : ℝ) ^ (T.toDomSeq).sc y)) ^ β = 1 := by
      rw [div_self (pow_ne_zero _ hL.ne'), Real.one_rpow]
    have hZ1 : (0 : ℝ) ≤ Zβ + Zi * m1 * aj + Zi := by positivity
    cases b
    · have h1 := Hb.holder_Dbw (fun k μ x => rfl) hβ0 hβ1 0 κ ζ1 (by positivity) hZi hζ1s hζ1b hζ1m le_rfl
      simp only [ev] at h1
      rw [hpow1', one_mul] at h1
      exact h1
    · have h1 := Hb.holder_grad (fun k μ x => rfl) hβ0 hβ1 0 κ ζ1 (by positivity) hZi hζ1s hζ1b hζ1m le_rfl
      simp only [ev] at h1
      rw [hpow1', one_mul] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hZ1)
      have hN0 : (0 : ℝ) ≤ Real.sqrt N := Real.sqrt_nonneg _
      have hα0 := H.hα0
      have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
      have hc1 : 0 ≤ (T.toContSeq).c1 (1 / 2) δ := by unfold Summation.ContSeq.c1; positivity
      have hCd : 0 ≤ Cd T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) := by
        unfold Cd Ksfb CTh CF; have := KH_ge (1 / 2) (by norm_num); have := KD_ge (1 / 2) (by norm_num) (by norm_num)
        positivity
      have hC2 : 0 ≤ C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) := by unfold C2 Ksf CTh CF; positivity
      have hKs : 0 ≤ Ksfb (4 * N * (T.L : ℝ) ^ 4) β := by
        unfold Ksfb; have := KH_ge β hβ1; have := KD_ge β hβ0 hβ1; positivity
      have hCTh : 0 ≤ CTh T δ (Csc T N) := by unfold CTh CF; positivity
      have hM0 := Hb.M0_nonneg
      have hX : 0 ≤ aj⁻¹ ^ 2 * Real.exp (-phiY T δ y' y) * M0 T (Csc T N) y' Λ 0 := by positivity
      unfold Khb
      have hA : 0 ≤ (Cd T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) + 24 * α₁ * (T.L : ℝ) ^ 2 *
          C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4)) * (T.L : ℝ) ^ 2 * Real.exp (8 * T.L * δ) := by positivity
      have hB : 0 ≤ Ksfb (4 * N * (T.L : ℝ) ^ 4) β * CTh T δ (Csc T N) * (1 + 6 * α₁ * T.L) +
          16 * α₁ * (T.L : ℝ) ^ 4 * C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * Real.exp (8 * T.L * δ) := by
        positivity
      have hα8 : 0 ≤ 8 * α₁ * (T.L : ℝ) ^ 2 := by positivity
      have key : 2 * (Real.sqrt N * ((Cd T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) + 24 * α₁ * (T.L : ℝ) ^ 2 *
            C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4)) * ((T.L : ℝ) ^ 2 * aj⁻¹ ^ 2) *
            (Real.exp (8 * T.L * δ) * Real.exp (-phiY T δ y' y)) * M0 T (Csc T N) y' Λ 0)) +
          (Real.sqrt N * ((Ksfb (4 * N * (T.L : ℝ) ^ 4) β * CTh T δ (Csc T N) * (1 + 6 * α₁ * T.L) +
            16 * α₁ * (T.L : ℝ) ^ 4 * C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * Real.exp (8 * T.L * δ)) *
            aj⁻¹ ^ 2 * Real.exp (-phiY T δ y' y) * M0 T (Csc T N) y' Λ 0) +
          2 * T.L * (Real.sqrt N * ((Cd T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) + 24 * α₁ * (T.L : ℝ) ^ 2 *
            C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4)) * ((T.L : ℝ) ^ 2 * aj⁻¹ ^ 2) *
            (Real.exp (8 * T.L * δ) * Real.exp (-phiY T δ y' y)) * M0 T (Csc T N) y' Λ 0))) =
          Real.sqrt N * ((2 + 2 * T.L) * ((Cd T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) + 24 * α₁ * (T.L : ℝ) ^ 2 *
            C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4)) * (T.L : ℝ) ^ 2 * Real.exp (8 * T.L * δ)) +
            (Ksfb (4 * N * (T.L : ℝ) ^ 4) β * CTh T δ (Csc T N) * (1 + 6 * α₁ * T.L) +
            16 * α₁ * (T.L : ℝ) ^ 4 * C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * Real.exp (8 * T.L * δ))) *
            (aj⁻¹ ^ 2 * Real.exp (-phiY T δ y' y) * M0 T (Csc T N) y' Λ 0) := by ring
      rw [key]
      refine mul_le_mul_of_nonneg_right ?_ hX
      refine mul_le_mul_of_nonneg_left ?_ hN0
      nlinarith
  · -- the second term, by `eq:unit-holder`
    set Sv := C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L * aj⁻¹) *
      (Real.exp (8 * T.L * δ) * Real.exp (-phiY T δ y' y)) * M0 T (Csc T N) y' Λ 0
    set Sdv := (Cd T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) + 24 * α₁ * (T.L : ℝ) ^ 2 *
      C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4)) * ((T.L : ℝ) ^ 2 * aj⁻¹ ^ 2) *
      (Real.exp (8 * T.L * δ) * Real.exp (-phiY T δ y' y)) * M0 T (Csc T N) y' Λ 0
    have hsv : ∀ z, (dinf z y : ℝ) < 2 * aj → hs (v z) ≤ Sv := fun z hz => by
      have := Hb.sup_u hz
      simp only [nsq_one, ev] at this
      exact this
    have hsdv : ∀ z (μ : Fin 4), (dinf z y : ℝ) < 2 * aj → hs (Dfw 1 (cfgX X) μ v z) ≤ Sdv := fun z μ hz => by
      have := Hb.sup_Du (fun k μ x => rfl) hz μ
      simp only [nsq_one, ev] at this
      exact this
    have hSv0 : 0 ≤ Sv := (hs_nonneg _).trans (hsv y (by rw [dinf_self'' T y]; push_cast; positivity))
    have hSdv0 : 0 ≤ Sdv := (hs_nonneg _).trans (hsdv y 0 (by rw [dinf_self'' T y]; push_cast; positivity))
    have hα0 := H.hα0
    set t := Real.sqrt N * (m1 * Sv + aj * (m1 * (Sdv + 6 * (α₁ * T.L * aj⁻¹) * Sv) + m2 * Sv))
    have hN0 : (0 : ℝ) ≤ Real.sqrt N := Real.sqrt_nonneg _
    have ht0 : 0 ≤ t := by positivity
    -- the size and the steps of `f`
    have hft : ∀ z, (dinf z y : ℝ) < 2 * aj → ‖f z‖ ≤ t := fun z hz => by
      refine (opNorm_le_sqrt_mul_hs _).trans ?_
      simp only [f]
      rw [RegularAverages.hs_smul, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |h (z + s) - h z| * hs (v z) ≤ m1 * Sv :=
        mul_le_mul (hm1_sh h hm1 b κ z) (hsv z hz) (hs_nonneg _) hm10
      have h2 : 0 ≤ aj * (m1 * (Sdv + 6 * (α₁ * T.L * aj⁻¹) * Sv) + m2 * Sv) := by positivity
      calc Real.sqrt N * (|h (z + s) - h z| * hs (v z)) ≤ Real.sqrt N * (m1 * Sv) :=
            mul_le_mul_of_nonneg_left h1 hN0
        _ ≤ t := mul_le_mul_of_nonneg_left (by linarith) hN0
    have hstep : ∀ (μ : Fin 4) (p : Site (SequenceAverages.N0 T)), (dinf p y : ℝ) < 2 * aj →
        (dinf (p + unit _ μ) y : ℝ) < 2 * aj →
        hs (f (p + unit _ μ) - f p) ≤ m1 * (Sdv + 6 * (α₁ * T.L * aj⁻¹) * Sv) + m2 * Sv := by
      intro μ p hp hp'
      have e : f (p + unit _ μ) - f p = (((h (p + unit _ μ + s) - h (p + unit _ μ) : ℝ)) : ℂ) •
          (v (p + unit _ μ) - v p) + (((h (p + unit _ μ + s) - h (p + unit _ μ) - (h (p + s) - h p) : ℝ)) : ℂ) • v p := by
        simp only [f]; push_cast; module
      rw [e]
      refine (hs_add_le _ _).trans ?_
      rw [RegularAverages.hs_smul, RegularAverages.hs_smul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      have hd1 : |h (p + unit _ μ + s) - h (p + unit _ μ)| ≤ m1 := hm1_sh h hm1 b κ _
      have hd2 : |h (p + unit _ μ + s) - h (p + unit _ μ) - (h (p + s) - h p)| * hs (v p) ≤ m2 * Sv := by
        by_cases hpD : p ∈ ΩD
        · have hd := hm2 true μ b κ p hpD
          have e1 : p + sh (n := SequenceAverages.N0 T) true μ = p + unit _ μ := by simp [sh]
          rw [e1] at hd
          have e2 : h (p + unit _ μ + s) - h (p + unit _ μ) - (h (p + s) - h p) =
              h (p + unit _ μ + s) - h (p + unit _ μ) - h (p + s) + h p := by ring
          rw [e2]
          exact mul_le_mul hd (hsv p hp) (hs_nonneg _) hm20
        · have hvp : v p = 0 := by
            change piD ΩD (Ring.inverse (ckern (piD ΩD)
              (DeltaS T.toDomSeq (cfgX X) W)) (hmul h lam)) p = 0
            rw [piD_apply, ite_eq_right hpD]
          rw [hvp, CoreLean.SupportCont.hs_zero, mul_zero]
          exact mul_nonneg hm20 hSv0
      have hX := normX_cube H μ hp hp'
      have hsvp := step_v H v μ p
      have hv1 := hsv _ hp'
      have hdv := hsdv p μ hp
      have hsteps : hs (v (p + unit _ μ) - v p) ≤ Sdv + 6 * (α₁ * T.L * aj⁻¹) * Sv := by
        refine hsvp.trans (add_le_add hdv ?_)
        have : ‖X μ p‖ * hs (v (p + unit _ μ)) ≤ α₁ * T.L * aj⁻¹ * Sv :=
          mul_le_mul hX hv1 (hs_nonneg _) (by positivity)
        nlinarith
      exact add_le_add (mul_le_mul hd1 hsteps (hs_nonneg _) hm10) hd2
    have hfd : ∀ bd : Bond (SequenceAverages.N0 T), (dinf bd.site y : ℝ) < 2 * aj → (dinf bd.plus y : ℝ) < 2 * aj →
        ‖f bd.plus - f bd.site‖ ≤ t / aj := by
      intro bd h1 h2
      have hs1 : hs (f bd.plus - f bd.site) ≤ m1 * (Sdv + 6 * (α₁ * T.L * aj⁻¹) * Sv) + m2 * Sv := by
        unfold Bond.plus at h2 ⊢
        split_ifs at h2 ⊢ with hpos
        · exact hstep bd.dir bd.site h1 h2
        · have h1' : (dinf (bd.site - unit _ bd.dir + unit _ bd.dir) y : ℝ) < 2 * aj := by rwa [sub_add_cancel]
          have := hstep bd.dir (bd.site - unit _ bd.dir) h2 h1'
          rw [sub_add_cancel] at this
          have e : f (bd.site - unit _ bd.dir) - f bd.site = -(f bd.site - f (bd.site - unit _ bd.dir)) := by abel
          rw [e, SupportCont.hs_neg]
          exact this
      refine (opNorm_le_sqrt_mul_hs _).trans ?_
      have : t / aj = Real.sqrt N * (m1 * Sv / aj + (m1 * (Sdv + 6 * (α₁ * T.L * aj⁻¹) * Sv) + m2 * Sv)) := by
        simp only [t]; field_simp
      rw [this]
      refine mul_le_mul_of_nonneg_left ?_ hN0
      have : 0 ≤ m1 * Sv / aj := by positivity
      linarith
    exact holder_vi_triv T.Lpos hβ0 hβ1.le y ζ f hZi hZβ ht0 hζs hζb hζm hft hfd

/-- The first Hölder bound with a global second-difference bound on the cutoff. -/
theorem holder_DF2 {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) (h : Site (SequenceAverages.N0 T) → ℝ) (hh1 : ∀ z, |h z| ≤ 1) {m1 m2 : ℝ}
    (hm1 : ∀ μ z, |h (z + unit _ μ) - h z| ≤ m1 ∧ |h (z - unit _ μ) - h z| ≤ m1)
    (hhl : ∀ x x', |h x - h x'| ≤ m1 * Blocks.d1 x x')
    (hm2 : ∀ (b : Bool) (κ : Fin 4) (b' : Bool) (ν : Fin 4) (z : Site (SequenceAverages.N0 T)),
      |h (z + sh b κ + sh b' ν) - h (z + sh b κ) - h (z + sh b' ν) + h z| ≤ m2)
    (b : Bool) (κ : Fin 4)
    {y y' : Site (SequenceAverages.N0 T)} (hy' : y' ∈ detB T.toDomSeq) {lam : Site (SequenceAverages.N0 T) → Mat}
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hsupp : ∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → lam x' = 0)
    (hbd : ∀ x', hs (lam x') ≤ Λ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ζ : Site (SequenceAverages.N0 T) → ℝ)
    {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi)
    (hζs : ∀ x, (T.L : ℝ) ^ (T.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
    (hζm : ∀ x x', (Blocks.d1 x x' : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y →
      |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β) :
    Transports.holderNorm T.L ((T.toDomSeq).sc y) SmallPlaquettes.triv β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dd b (cfgX X) κ (FL T (cfgX X) W ΩD h lam) x) ≤
      (Zβ + Zi * m1 * (T.L : ℝ) ^ (T.toDomSeq).sc y + Zi) *
          (Khb T N δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β * (((T.L : ℝ) ^ (T.toDomSeq).sc y)⁻¹ ^ 2 *
            Real.exp (-phiY T δ y' y) * M0 T (Csc T N) y' Λ 0)) +
        (Zi + Zβ) * (Real.sqrt N * (m1 * (C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) *
            (T.L * ((T.L : ℝ) ^ (T.toDomSeq).sc y)⁻¹) * (Real.exp (8 * T.L * δ) * Real.exp (-phiY T δ y' y)) *
              M0 T (Csc T N) y' Λ 0) +
          (T.L : ℝ) ^ (T.toDomSeq).sc y * (m1 * ((Cd T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) +
              24 * α₁ * (T.L : ℝ) ^ 2 * C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4)) *
              ((T.L : ℝ) ^ 2 * ((T.L : ℝ) ^ (T.toDomSeq).sc y)⁻¹ ^ 2) *
              (Real.exp (8 * T.L * δ) * Real.exp (-phiY T δ y' y)) * M0 T (Csc T N) y' Λ 0 +
            6 * (α₁ * T.L * ((T.L : ℝ) ^ (T.toDomSeq).sc y)⁻¹) * (C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) *
              (T.L * ((T.L : ℝ) ^ (T.toDomSeq).sc y)⁻¹) * (Real.exp (8 * T.L * δ) * Real.exp (-phiY T δ y' y)) *
                M0 T (Csc T N) y' Λ 0)) +
            m2 * (C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L * ((T.L : ℝ) ^ (T.toDomSeq).sc y)⁻¹) *
              (Real.exp (8 * T.L * δ) * Real.exp (-phiY T δ y' y)) * M0 T (Csc T N) y' Λ 0)))) :=
  holder_DF2_on H h hh1 hm1 hhl ((abs_nonneg _).trans (hm2 true 0 true 0 y))
    (fun a i a' i' z _ => hm2 a i a' i' z) b κ hy' hΛ hsupp hbd hβ0 hβ1 ζ hZβ hZi hζs hζb hζm

end Frame

end WalkLocal
end CoreLean

end
