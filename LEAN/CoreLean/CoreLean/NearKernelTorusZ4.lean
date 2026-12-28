module

public import CoreLean.NearGraphCoord
public import CoreLean.NearKernelMom
public import CoreLean.NearTorusKernel

@[expose] public section

/-! # The kernel on `ℤ⁴` from the torus kernel

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`, "(c): the torus kernel" and "(c): the kernel on `ℤ⁴`".

For the coefficients `Π` of the torus function and `Π^a` of the action, with the decays `C₉e^{−ρ|b − b'|_∞/a_j}` and
`C_ae^{−δ_a|b − b'|₁/a_j}`, their isometry invariance, and the moments of the orders `0`, `1`, `2` of `polK Π` and
`polK Π^a` up to `e_E`, `e_a` (`prop:polarisation`(iv), `lem:action-coefficient`(iii)), and `|β − β(Π)| ⩽ e_r`
(`def:reference-coefficient`), the torus kernel `K_𝕋 = NΠ − NβΠ^a` (`torusK`) decays as
`C_K e^{−δ_K|n(x)|₁}`, `C_K = N(C₉ + |β|C_a)`, `δ_K = min{ρ, δ_a}/4` (`torusK_decay`); its moments of the orders at most
three are at most `η₃ = 4η + n⁴·2(n/2 + 1)³C_Ke^{−δ_K(n/2 − 1)}`, `η = N(e_E + |β|e_a + 2e_r)`, the third by the
reflection `x ↦ e_μ − e_ν − x` (`torusK_refl`, `moments_le_three`); and the moment correction gives the kernel `K` on
`ℤ⁴` with vanishing moments of the orders at most three (`kernel_Z4`): `torus_kernel_Z4`.
* `dist_le_sum_coord`, `torusK_decay`, `torus_kernel_Z4`. -/

open Set Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge MultiscaleAverages Polarisation RetainedNear
  VanishingMoments PairConcrete RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- `|p − q|_∞ ⩽ Σ_ν|p_ν − q_ν|`. -/
lemma dist_le_sum_coord {p : ℝ} [Fact (0 < p)] (x y : Tor p) : dist x y ≤ ∑ ν, dist (x ν) (y ν) :=
  (dist_pi_le_iff (Finset.sum_nonneg fun _ _ => dist_nonneg)).2 fun ν =>
    Finset.single_le_sum (f := fun ν => dist (x ν) (y ν)) (fun _ _ => dist_nonneg) (Finset.mem_univ ν)

variable (S : SeqDom) {hG : G.LieInput} (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k)

/-- **The decay of the torus kernel.** -/
lemma torusK_decay (P Pa : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ) (β : ℝ)
    {C₉ ρ Ca δa : ℝ} (hC₉ : 0 ≤ C₉) (hρ : 0 < ρ) (hCa : 0 ≤ Ca) (hδa : 0 < δa)
    (hP : ∀ b b' : LBond (zoneT S Q univ j hj),
      ‖P b b'‖ ≤ C₉ * Real.exp (-(ρ * (dist b.val.2.1 b'.val.2.1 / sp S.L S.k j))))
    (hPa : ∀ b b' : LBond (zoneT S Q univ j hj),
      ‖Pa b b'‖ ≤ Ca * Real.exp (-(δa * ((∑ ν, dist (b.val.2.1 ν) (b'.val.2.1 ν)) / sp S.L S.k j))))
    (μ ν : Fin 4) (x : Site (nn (hS S) S.mT S.k j)) :
    ‖torusK S Q hj P Pa β μ ν x‖ ≤
      (N : ℝ) * (C₉ + |β| * Ca) * Real.exp (-(min ρ δa / 4) * n1 (nc x)) := by
  have hsp := sp_pos' (S := S) j
  have hd : dist (zoneBond S Q hj 0 μ).val.2.1 (zoneBond S Q hj x ν).val.2.1 / sp S.L S.k j =
      (Blocks.dinf 0 x : ℝ) := by
    show dist (levelPoint S j 0) (levelPoint S j x) / sp S.L S.k j = _
    rw [RetainedUnit.dist_levelPoint S hj, mul_div_cancel_right₀ _ hsp.ne']
  have hP' : ‖polK S Q hj P μ ν x‖ ≤ C₉ * Real.exp (-(min ρ δa * (Blocks.dinf 0 x : ℝ))) := by
    refine (hP _ _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₉)
    rw [hd]
    have := Nat.cast_nonneg (α := ℝ) (Blocks.dinf 0 x)
    nlinarith [min_le_left ρ δa]
  have hPa' : ‖polK S Q hj Pa μ ν x‖ ≤ Ca * Real.exp (-(min ρ δa * (Blocks.dinf 0 x : ℝ))) := by
    refine (hPa _ _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hCa)
    have hs : (Blocks.dinf 0 x : ℝ) ≤ (∑ κ, dist ((zoneBond S Q hj 0 μ).val.2.1 κ)
        ((zoneBond S Q hj x ν).val.2.1 κ)) / sp S.L S.k j := by
      rw [← hd]
      exact div_le_div_of_nonneg_right (dist_le_sum_coord _ _) hsp.le
    have := Nat.cast_nonneg (α := ℝ) (Blocks.dinf 0 x)
    nlinarith [min_le_right ρ δa, min_le_left ρ δa, lt_min hρ hδa]
  have hnc : ∀ i, |(nc x i : ℝ)| ≤ (Blocks.dinf 0 x : ℝ) := fun i => by
    have h := Blocks.cd_le_dinf x 0 i
    rw [Blocks.dinf_comm, Pi.zero_apply, sub_zero] at h
    have e : |(nc x i : ℝ)| = (Blocks.cd (x i) : ℝ) := by
      unfold nc Blocks.cd; rw [Nat.cast_natAbs, Int.cast_abs]
    rw [e]; exact_mod_cast h
  have hmin : 0 < min ρ δa := lt_min hρ hδa
  have hK : ‖torusK S Q hj P Pa β μ ν x‖ ≤
      (N : ℝ) * (C₉ + |β| * Ca) * Real.exp (-(min ρ δa * (Blocks.dinf 0 x : ℝ))) := by
    unfold torusK
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs]
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    calc (N : ℝ) * ‖polK S Q hj P μ ν x‖ + (N : ℝ) * |β| * ‖polK S Q hj Pa μ ν x‖
        ≤ (N : ℝ) * (C₉ * Real.exp (-(min ρ δa * (Blocks.dinf 0 x : ℝ)))) +
          (N : ℝ) * |β| * (Ca * Real.exp (-(min ρ δa * (Blocks.dinf 0 x : ℝ)))) :=
          add_le_add (mul_le_mul_of_nonneg_left hP' hN0) (mul_le_mul_of_nonneg_left hPa' (by positivity))
      _ = _ := by ring
  refine decay_n1_of_coord (by positivity) (by positivity) fun i => hK.trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have := hnc i
  nlinarith

/-- **The kernel on `ℤ⁴`** (see the module documentation). -/
theorem torus_kernel_Z4 (P Pa : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ) (β : ℝ)
    {C₉ ρ Ca δa eE ea er : ℝ} (hC₉ : 0 ≤ C₉) (hρ : 0 < ρ) (hCa : 0 ≤ Ca) (hδa : 0 < δa)
    (heE : 0 ≤ eE) (hea : 0 ≤ ea) (her : 0 ≤ er)
    (hP : ∀ b b' : LBond (zoneT S Q univ j hj),
      ‖P b b'‖ ≤ C₉ * Real.exp (-(ρ * (dist b.val.2.1 b'.val.2.1 / sp S.L S.k j))))
    (hPa : ∀ b b' : LBond (zoneT S Q univ j hj),
      ‖Pa b b'‖ ≤ Ca * Real.exp (-(δa * ((∑ ν, dist (b.val.2.1 ν) (b'.val.2.1 ν)) / sp S.L S.k j))))
    (hcE : ∀ (r : SignedPerm) {t : Site (SequenceAverages.N0 (zoneT S Q univ j hj))}
      (ht : (zoneT S Q univ j hj).ef t ∈ (zoneT S Q univ j hj).TL j) (c c' : LBond (zoneT S Q univ j hj)),
      P (r.lbImg (zoneT S Q univ j hj) (zone_isoData S Q hj r ht) c) (r.lbImg (zoneT S Q univ j hj)
        (zone_isoData S Q hj r ht) c') = lbSign r (zoneT S Q univ j hj) c * lbSign r (zoneT S Q univ j hj) c' * P c c')
    (hca : ∀ (r : SignedPerm) {t : Site (SequenceAverages.N0 (zoneT S Q univ j hj))}
      (ht : (zoneT S Q univ j hj).ef t ∈ (zoneT S Q univ j hj).TL j) (c c' : LBond (zoneT S Q univ j hj)),
      Pa (r.lbImg (zoneT S Q univ j hj) (zone_isoData S Q hj r ht) c) (r.lbImg (zoneT S Q univ j hj)
        (zone_isoData S Q hj r ht) c') = lbSign r (zoneT S Q univ j hj) c * lbSign r (zoneT S Q univ j hj) c' * Pa c c')
    (hE0 : ∀ μ ν, ‖∑ x, polK S Q hj P μ ν x‖ ≤ eE)
    (hE1 : ∀ μ ν κ, ‖∑ x, polK S Q hj P μ ν x * (nc x κ : ℂ)‖ ≤ eE)
    (hE2 : ∀ μ ν κ l, ‖∑ x, polK S Q hj P μ ν x * ((nc x κ : ℂ) * (nc x l : ℂ)) -
      (∑ x, polK S Q hj P 1 2 x * ((nc x 1 : ℂ) * (nc x 2 : ℂ))) * (invTensor μ ν κ l : ℂ)‖ ≤ eE)
    (ha0 : ∀ μ ν, ∑ x, polK S Q hj Pa μ ν x = 0)
    (ha1 : ∀ μ ν κ, ‖∑ x, polK S Q hj Pa μ ν x * (nc x κ : ℂ)‖ ≤ ea)
    (ha2 : ∀ μ ν κ l, ‖∑ x, polK S Q hj Pa μ ν x * ((nc x κ : ℂ) * (nc x l : ℂ)) - invTensor μ ν κ l‖ ≤ ea)
    (hβ : ‖(β : ℂ) - ∑ x, polK S Q hj P 1 2 x * ((nc x 1 : ℂ) * (nc x 2 : ℂ))‖ ≤ er)
    (hn4 : 4 ≤ nn (hS S) S.mT S.k j) :
    ∃ K : Fin 4 → Fin 4 → Z4 → ℂ, (∀ μ ν, VanMom (K μ ν) 4) ∧
      (∀ μ ν z, ‖K μ ν z - ktilde (torusK S Q hj P Pa β μ ν) z‖ ≤
        2 ^ 16 * 81 * (4 * ((N : ℝ) * (eE + |β| * ea + 2 * er)) +
          ((nn (hS S) S.mT S.k j : ℕ) : ℝ) ^ 4 * (2 * (((nn (hS S) S.mT S.k j : ℕ) : ℝ) / 2 + 1) ^ 3 *
            ((N : ℝ) * (C₉ + |β| * Ca) *
              Real.exp (-(min ρ δa / 4) * (((nn (hS S) S.mT S.k j : ℕ) : ℝ) / 2 - 1))))) *
          Real.exp (12 * (min ρ δa / 4)) * Real.exp (-(min ρ δa / 4) * n1 z)) ∧
      ∀ μ ν z, ‖K μ ν z‖ ≤ ((N : ℝ) * (C₉ + |β| * Ca) + 2 ^ 16 * 81 *
          (4 * ((N : ℝ) * (eE + |β| * ea + 2 * er)) +
          ((nn (hS S) S.mT S.k j : ℕ) : ℝ) ^ 4 * (2 * (((nn (hS S) S.mT S.k j : ℕ) : ℝ) / 2 + 1) ^ 3 *
            ((N : ℝ) * (C₉ + |β| * Ca) *
              Real.exp (-(min ρ δa / 4) * (((nn (hS S) S.mT S.k j : ℕ) : ℝ) / 2 - 1))))) *
          Real.exp (12 * (min ρ δa / 4))) * Real.exp (-(min ρ δa / 4) * n1 z) := by
  have hmin : 0 < min ρ δa := lt_min hρ hδa
  have hCK : 0 ≤ (N : ℝ) * (C₉ + |β| * Ca) := by positivity
  have hη : 0 ≤ (N : ℝ) * (eE + |β| * ea + 2 * er) := by positivity
  have hex : ∀ μ ν, ∃ K : Z4 → ℂ, VanMom K 4 ∧
      (∀ z, ‖K z - ktilde (torusK S Q hj P Pa β μ ν) z‖ ≤
        2 ^ 16 * 81 * (4 * ((N : ℝ) * (eE + |β| * ea + 2 * er)) +
          ((nn (hS S) S.mT S.k j : ℕ) : ℝ) ^ 4 * (2 * (((nn (hS S) S.mT S.k j : ℕ) : ℝ) / 2 + 1) ^ 3 *
            ((N : ℝ) * (C₉ + |β| * Ca) *
              Real.exp (-(min ρ δa / 4) * (((nn (hS S) S.mT S.k j : ℕ) : ℝ) / 2 - 1))))) *
          Real.exp (12 * (min ρ δa / 4)) * Real.exp (-(min ρ δa / 4) * n1 z)) ∧
      ∀ z, ‖K z‖ ≤ ((N : ℝ) * (C₉ + |β| * Ca) + 2 ^ 16 * 81 *
          (4 * ((N : ℝ) * (eE + |β| * ea + 2 * er)) +
          ((nn (hS S) S.mT S.k j : ℕ) : ℝ) ^ 4 * (2 * (((nn (hS S) S.mT S.k j : ℕ) : ℝ) / 2 + 1) ^ 3 *
            ((N : ℝ) * (C₉ + |β| * Ca) *
              Real.exp (-(min ρ δa / 4) * (((nn (hS S) S.mT S.k j : ℕ) : ℝ) / 2 - 1))))) *
          Real.exp (12 * (min ρ δa / 4))) * Real.exp (-(min ρ δa / 4) * n1 z) := fun μ ν => by
    have hdec := torusK_decay S Q hj P Pa β hC₉ hρ hCa hδa hP hPa μ ν
    obtain ⟨h0, h1, h2⟩ := torusK_moments S Q hj P Pa β hE0 hE1 hE2 ha0 ha1 ha2 hβ μ ν
    have hmom := moments_le_three (torusK S Q hj P Pa β μ ν) (reflV _ μ ν)
      (fun x => torusK_refl S Q hj P Pa β hcE hca μ ν x) (fun i => nc_reflV hn4 μ ν i) hη
      (by positivity) hCK hdec h0 h1 h2
    exact kernel_Z4 (torusK S Q hj P Pa β μ ν) (by positivity) hCK (by
      have : 0 ≤ ((nn (hS S) S.mT S.k j : ℕ) : ℝ) := Nat.cast_nonneg _
      positivity) hdec hmom
  choose K hK1 hK2 hK3 using hex
  exact ⟨K, hK1, hK2, hK3⟩

end RetainedSmallField
end CoreLean

end
