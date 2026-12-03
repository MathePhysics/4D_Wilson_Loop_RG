import CoreLean.WalkVectorDirichletCutoff
import CoreLean.WalkVectorDirichletFactors
import CoreLean.WalkBBSingle

/-! The local projection commutator with a retained walk cutoff. -/

namespace CoreLean
namespace WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox
  SequenceOperators BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open scoped Classical in
set_option maxHeartbeats 3900000 in
-- Subtract the cutoff value at the observation site before composing the two kernels.
/-- The commutator of an order-minus-two vector projection term with a
cutoff, applied to an order-two Green profile, has order zero. -/
theorem vector_projection_cutoff_commutator_site (T : SeqDom)
    (Q : Module.End ℂ (Form1 N (SequenceAverages.N0 T)))
    (h : Site (SequenceAverages.N0 T) → ℝ) (v : Form1 N (SequenceAverages.N0 T))
    (y y₀ : Bp T) (x : Site (SequenceAverages.N0 T))
    (hx : x ∈ Blk T.toDomSeq (T.toDomSeq.sc y.1) y.1) (μ : Fin 4)
    {b B K ρ γ c : ℝ} (hb : 0 ≤ b) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) (hγρ : γ ≤ ρ / 2)
    (hε : 2 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ ρ / 8)
    (hsum : ∀ y : Bp T, ∑ z : Bp T, Real.exp (-(ρ / 8 * dB T y z)) ≤ c)
    (hQ : BB (aB T) (dB T) Q (nrmB1 T) (nrmB1 T) Finset.univ Finset.univ b (-2) ρ)
    (hV : ∀ z : Bp T, nrmB1 T v z ≤ B * aB T z ^ (2 : ℤ) * Real.exp (-(ρ * dB T z y₀)))
    (hvar : ∀ z, |h z - h x| ≤ K * Real.exp (γ * T.dF x z)) :
    ‖(Q (HL h v) - HL h (Q v)) μ x‖ ≤
      c * (T.L : ℝ) ^ 2 * (b * K * Real.exp (4 * γ) * B) *
        Real.exp (-(ρ / 4 * dB T y y₀)) := by
  classical
  let w := HL (fun z => h z - h x) v
  let k := K * Real.exp (4 * γ)
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  have hform : w = HL h v - (h x : ℂ) • v := by
    funext i z
    simp [w, HL_apply, hmul, Complex.ofReal_sub, sub_smul]
  have he : (Q (HL h v) - HL h (Q v)) μ x = Q w μ x := by
    rw [hform, map_sub, map_smul]
    rfl
  have hbcx := bc_of_mem_blk T.toDomSeq y.2 hx
  have hv (z : Bp T) : nrmB1 T w z ≤ k * Real.exp (γ * dB T y z) * nrmB1 T v z := by
    have h1 (i : Fin 4) : nrmB T (w i) z ≤ k * Real.exp (γ * dB T y z) * nrmB T (v i) z := by
      have hnonneg := nrmB_nonneg (v i) z
      refine nrmB_le_of (by positivity) fun t ht => ?_
      have hbct := bc_of_mem_blk T.toDomSeq z.2 ht
      have hx₂ := dF_bc_le T x
      rw [hbcx] at hx₂
      have ht₂ := dF_bc_le T t
      rw [hbct, T.dF_comm t z.1] at ht₂
      have hd : T.dF x t ≤ dB T y z + 4 := by
        calc
          _ ≤ T.dF x y.1 + T.dF y.1 t := T.dF_triangle _ _ _
          _ ≤ T.dF x y.1 + (T.dF y.1 z.1 + T.dF z.1 t) :=
            add_le_add le_rfl (T.dF_triangle _ _ _)
          _ ≤ _ := by unfold dB; linarith only [hx₂, ht₂]
      have he' : Real.exp (γ * T.dF x t) ≤ Real.exp (4 * γ) * Real.exp (γ * dB T y z) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_left hd hγ
        linarith
      have hvar' : |h t - h x| ≤ k * Real.exp (γ * dB T y z) :=
        (hvar t).trans ((mul_le_mul_of_nonneg_left he' hK).trans_eq (by dsimp only [k]; ring))
      change ‖((h t - h x : ℝ) : ℂ) • v i t‖ ≤ _
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hvar' (norm_le_nrmB _ z ht) (norm_nonneg _) (by positivity)
    unfold nrmB1
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => h1 i
  have hterm (z : Bp T) : Real.exp (-(ρ * dB T y z)) * nrmB1 T w z ≤
      (k * B) * (Real.exp (-(ρ / 2 * dB T y z)) *
        (aB T z ^ (2 : ℤ) * Real.exp (-(ρ / 2 * dB T z y₀)))) := by
    have hn := (zpow_pos (aB_pos T z) (2 : ℤ)).le
    have h₁ : Real.exp (-(ρ * dB T y z)) * Real.exp (γ * dB T y z) ≤
        Real.exp (-(ρ / 2 * dB T y z)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_right hγρ (dB_nonneg T y z)]
    have h₂ : Real.exp (-(ρ * dB T z y₀)) ≤ Real.exp (-(ρ / 2 * dB T z y₀)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) (dB_nonneg T z y₀)))
    calc
      _ ≤ Real.exp (-(ρ * dB T y z)) *
          (k * Real.exp (γ * dB T y z) * (B * aB T z ^ (2 : ℤ) * Real.exp (-(ρ * dB T z y₀)))) :=
        mul_le_mul_of_nonneg_left ((hv z).trans (mul_le_mul_of_nonneg_left (hV z) (by positivity)))
          (Real.exp_pos _).le
      _ = (k * B) * ((Real.exp (-(ρ * dB T y z)) * Real.exp (γ * dB T y z)) *
          (aB T z ^ (2 : ℤ) * Real.exp (-(ρ * dB T z y₀)))) := by ring
      _ ≤ _ := by gcongr
  have hL₀ : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  have hε₀ := div_nonneg (Real.log_nonneg hL₀) (by positivity : 0 ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
  have hchain := chain_sum (aB_pos T) (dB_nonneg T) (fun y z w => T.dF_triangle y.1 z.1 w.1)
    hL₀ hε₀ (aB_up T) (aB_dn T) (p := 2) (δ := ρ / 2) (α := 1 / 2)
    (by positivity) (by norm_num) (by norm_num)
    (by simpa only [show (2 : ℤ).natAbs = 2 by norm_num, Nat.cast_ofNat,
      show (1 / 2 : ℝ) * (ρ / 2) / 2 = ρ / 8 by ring] using hε)
    (by simpa only [show (1 / 2 : ℝ) * (ρ / 2) / 2 = ρ / 8 by ring] using hsum)
    y y₀
  simp only [show (2 : ℤ).natAbs = 2 by norm_num, one_mul, mul_one,
    show (1 - 1 / 2 : ℝ) * (ρ / 2) = ρ / 4 by ring] at hchain
  have hnorm : nrmB T (Q w μ) y ≤ nrmB1 T (Q w) y :=
    Finset.single_le_sum (f := fun i => nrmB T (Q w i) y)
      (fun _ _ => nrmB_nonneg _ _) (Finset.mem_univ μ)
  rw [he]
  refine (norm_le_nrmB (Q w μ) y hx).trans (hnorm.trans (((hQ w y).2 (Finset.mem_univ _)).trans ?_))
  have hb' := mul_nonneg hb (zpow_pos (aB_pos T y) (-2 : ℤ)).le
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hterm z) hb').trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hchain (by positivity)) hb').trans_eq ?_
  have hcancel : aB T y ^ (-2 : ℤ) * aB T y ^ (2 : ℤ) = 1 := by
    rw [← zpow_add₀ (aB_pos T y).ne', show (-2 + 2 : ℤ) = 0 by norm_num, zpow_zero]
  calc
    _ = (aB T y ^ (-2 : ℤ) * aB T y ^ (2 : ℤ)) *
        (c * (T.L : ℝ) ^ 2 * (b * K * Real.exp (4 * γ) * B) *
          Real.exp (-(ρ / 4 * dB T y y₀))) := by dsimp only [k]; ring
    _ = _ := by rw [hcancel, one_mul]

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {G : GaugeGroup N} (hG : G.LieInput)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

open scoped Classical in
set_option maxHeartbeats 2300000 in
-- The retained cutoff variation supplies the inverse large-block factor.
/-- The local projection commutator in the Dirichlet vector remainder
has an explicit inverse large-block factor. -/
theorem vector_dirichlet_local_projection_commutator_bound
    (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (J : Forms) (x : Fine)
    (hxnear : dist (S.ef x) (cubeC (S := S) hM hR (q := q)) ≤ 10 * sM S q.1)
    (μ : Fin 4) {b B C ρ γ c : ℝ} (hb : 0 ≤ b) (hB : 0 ≤ B) (hC₀ : 0 ≤ C)
    (hC : ∀ x y, |prof x - prof y| ≤ C * |x - y|)
    (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) (hγρ : γ ≤ ρ / 2)
    (hγS : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) < γ)
    (hεT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      2 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ ρ / 8)
    (hsum : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ y : Bp T, ∑ z : Bp T, Real.exp (-(ρ / 8 * dB T y z)) ≤ c) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := scalarCubeDir (S := S) hM hR hme heM hD q
    let Q : Module.End ℂ Forms := vectorDirichletDP hG T U D
    let h := hWDir S hM hR hD q
    let H : Module.End ℂ Forms := HL h
    let v := vectorCubeGreen hM hR hme heM hD hG U q (H J)
    let K := (776 * max C 3 * S.L + 3) * (S.L : ℝ) ^ 2 / (S.L : ℝ) ^ S.mM *
      (Real.exp γ / (γ - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)))
    ∀ y y₀ : Bp T, x ∈ Blk T.toDomSeq (T.toDomSeq.sc y.1) y.1 →
    BB (aB T) (dB T) Q (nrmB1 T) (nrmB1 T) Finset.univ Finset.univ b (-2) ρ →
    (∀ z : Bp T, nrmB1 T v z ≤ B * aB T z ^ (2 : ℤ) * Real.exp (-(ρ * dB T z y₀))) →
    ‖(Q (H v) - H (Q v)) μ x‖ ≤ c * (S.L : ℝ) ^ 2 *
      (b * K * Real.exp (4 * γ) * B) * Real.exp (-(ρ / 4 * dB T y y₀)) := by
  dsimp only
  intro y y₀ hx hQ hV
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let D := scalarCubeDir (S := S) hM hR hme heM hD q
  let Q : Module.End ℂ (Form1 N (SequenceAverages.N0 T)) := vectorDirichletDP hG T U D
  let h := hWDir S hM hR hD q
  let v : Form1 N (SequenceAverages.N0 T) :=
    vectorCubeGreen hM hR hme heM hD hG U q (HL h J)
  let K := (776 * max C 3 * S.L + 3) * (S.L : ℝ) ^ 2 / (S.L : ℝ) ^ S.mM *
    (Real.exp γ / (γ - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)))
  have hK : 0 ≤ K := by
    have h₁ : 0 ≤ max C (3 : ℝ) := (show (0 : ℝ) ≤ 3 by norm_num).trans (le_max_right _ _)
    have h₂ := sub_pos.mpr hγS
    dsimp only [K]
    positivity
  have hVar (z : Site (SequenceAverages.N0 T)) :
      |h z - h x| ≤ K * Real.exp (γ * T.dF x z) :=
    dir_cutoff_weighted_variation hM hR hD hme heM hq S.one_le_R hC₀ hC hxnear hγS z
  have hbound := vector_projection_cutoff_commutator_site T Q h v y y₀ x hx μ
    hb hB hK hρ hγ hγρ hεT hsum hQ hV hVar
  exact hbound

end WalkLocal
end CoreLean
