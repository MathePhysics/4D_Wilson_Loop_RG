import CoreLean.WalkVectorDirichletGradientSeries

/-! Weighted supremum estimates for the undifferentiated vector Green series. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds
  SequenceOperators CompressedInverse BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms
local notation "CLM" => Forms →L[ℂ] Forms
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

set_option maxHeartbeats 2400000 in
/-- The cutoff value rows summed over the retained cubes. -/
theorem vector_dirichlet_first_approx_value_single (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM)
    {Bv Bg ρ : ℝ} (hBv : 0 ≤ Bv) (hρ : 0 ≤ ρ)
    (hKernel : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ρ ≤ 7 / 8 * dsf1 T N ∧
        ClippedVectorKernel T U (vectorCubeGreen hM hR hme heM hD hG U q) Bv Bg)
    (p : Bp S) (J : Forms) {m : ℝ} (hm : 0 ≤ m) (hJ : ∀ j x, ‖J j x‖ ≤ m)
    (hsrc : ∀ j x, bc S.toDomSeq x ≠ p.1 → J j x = 0)
    (i : Fin 4) (x : Fine) :
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U
    let a := SequenceAverages.a0 S
    ‖(WalkIdentities.G0 H F J) i x‖ ≤
      48 * (8 * Real.sqrt N * Bv * (a * (S.L : ℝ) ^ S.toDomSeq.sc x) ^ 2) *
          Real.exp (-(ρ * S.dF (bc S.toDomSeq x) p.1)) * m := by
  classical
  dsimp only
  let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
  let F := vectorCubeGreen hM hR hme heM hD hG U
  let a := SequenceAverages.a0 S
  let B := (8 * Real.sqrt N * Bv * (a * (S.L : ℝ) ^ S.toDomSeq.sc x) ^ 2)
  let y : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  let b := B * Real.exp (-(ρ * dB S y p)) * m
  have hb : 0 ≤ b := by
    have ha := (SequenceAverages.a0_pos S).le
    dsimp only [b, B]
    positivity
  have ht (q : (WalkBridge.toScales S hM hR).Idx) :
      ‖((H q * F q * H q) J) i x‖ ≤
        if y ∈ ptsB hM hR q then b else 0 :=
    by
      by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
      · have he₁ := norm_le_nrmB (S := S) (((H q * F q * H q) J) i) y (mem_blk_bc S x)
        have he₂ : nrmB S (((H q * F q * H q) J) i) y ≤ nrmB1 S ((H q * F q * H q) J) y :=
          Finset.single_le_sum (fun _ _ => nrmB_nonneg _ _) (Finset.mem_univ i)
        have hk := hKernel q hq
        have key := vector_cutoff_green_block_profile hM hR hme heM hD hG U hM3 q hq
          hBv hρ hk.1 hk.2 p J hm hJ hsrc y
        change nrmB1 S ((H q * F q * H q) J) y ≤ _ at key
        refine (he₁.trans (he₂.trans key)).trans_eq ?_
        have haB : aB S y = (S.L : ℝ) ^ S.toDomSeq.sc x := by
          unfold aB
          change (S.L : ℝ) ^ S.toDomSeq.sc (bc S.toDomSeq x) = _
          rw [sc_bc]
        split_ifs <;> simp only [b, B, haB, zpow_ofNat] <;> ring
      · have h0 : H q J = 0 := by
          funext i z
          simp [H, HL_apply, hmul, hWDir, Domains.hpu, hq]
        change ‖H q (F q (H q J)) i x‖ ≤ _
        rw [h0, map_zero, map_zero]
        simp only [Pi.zero_apply, norm_zero]
        split_ifs
        · exact hb
        · exact le_rfl
  change ‖(WalkIdentities.G0 H F J) i x‖ ≤ _
  rw [WalkIdentities.G0, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun q _ => ht q).trans ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hc : (((Finset.univ.filter fun q : (WalkBridge.toScales S hM hR).Idx =>
      y ∈ ptsB hM hR q).card : ℕ) : ℝ) ≤ 48 := by exact_mod_cast card_ptsB_le hM hR hM3 y
  exact (mul_le_mul_of_nonneg_right hc hb).trans_eq (by dsimp only [b, B, dB, y]; ring)

set_option maxHeartbeats 2600000 in
/-- The vector first approximation preserves a weighted source profile,
with two powers of the physical output spacing. -/
theorem vector_dirichlet_first_approx_value_weighted (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM)
    {Bv Bg ρ σ c : ℝ} (hBv : 0 ≤ Bv) (hρ : 0 ≤ ρ)
    (hKernel : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ρ ≤ 7 / 8 * dsf1 T N ∧
        ClippedVectorKernel T U (vectorCubeGreen hM hR hme heM hD hG U q) Bv Bg)
    (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ / 2)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 2 * dB S y z)) ≤ c)
    (p : Bp S) (J : Forms) {m : ℝ} (hm : 0 ≤ m)
    (hJ : ∀ i x, ‖J i x‖ ≤ m * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)))
    (i : Fin 4) (x : Fine) :
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U
    let a := SequenceAverages.a0 S
    ‖(WalkIdentities.G0 H F J) i x‖ ≤
      48 * (8 * Real.sqrt N * Bv * (a * (S.L : ℝ) ^ S.toDomSeq.sc x) ^ 2) * c *
          Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) * m := by
  classical
  dsimp only
  let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
  let F := vectorCubeGreen hM hR hme heM hD hG U
  let a := SequenceAverages.a0 S
  let y : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  let bl (z : Fine) : Bp S := ⟨bc S.toDomSeq z, bc_mem_detB S z⟩
  let Jb (z : Bp S) := WalkGSeries.rst bl z J
  let A := 48 * (8 * Real.sqrt N * Bv * (a * (S.L : ℝ) ^ S.toDomSeq.sc x) ^ 2)
  have hA : 0 ≤ A := by
    have ha := (SequenceAverages.a0_pos S).le
    dsimp only [A]
    positivity
  have hJb (z : Bp S) (j : Fin 4) (t : Fine) :
      ‖Jb z j t‖ ≤ m * Real.exp (-(σ * dB S z p)) := by
    dsimp only [Jb, WalkGSeries.rst]
    split_ifs with h
    · have ht : bc S.toDomSeq t = z.1 := congrArg Subtype.val h
      have hh := hJ j t
      rwa [ht] at hh
    · rw [norm_zero]
      exact mul_nonneg hm (Real.exp_pos _).le
  have hsrc (z : Bp S) (j : Fin 4) (t : Fine) (ht : bc S.toDomSeq t ≠ z.1) :
      Jb z j t = 0 :=
    ite_eq_right fun h => ht (congrArg Subtype.val h)
  have ht (z : Bp S) : ‖(WalkIdentities.G0 H F (Jb z)) i x‖ ≤
      A * Real.exp (-(ρ * dB S y z)) * (m * Real.exp (-(σ * dB S z p))) :=
    vector_dirichlet_first_approx_value_single hG hM hR hme heM hD U hM3 hBv hρ hKernel
      z (Jb z) (by positivity) (hJb z) (hsrc z) i x
  have hsumJ : ∑ z : Bp S, Jb z = J := WalkGSeries.sum_rst bl J
  change ‖(WalkIdentities.G0 H F J) i x‖ ≤ _
  rw [← hsumJ, map_sum, Finset.sum_apply, Finset.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun z _ => ht z).trans ?_)
  have hexp (z : Bp S) : Real.exp (-(ρ * dB S y z)) * Real.exp (-(σ * dB S z p)) ≤
      Real.exp (-(ρ / 2 * dB S y z)) * Real.exp (-(σ * dB S y p)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h₁ := mul_le_mul_of_nonneg_left (S.dF_triangle y.1 z.1 p.1) hσ
    have h₂ := mul_le_mul_of_nonneg_right hσρ (dB_nonneg S y z)
    dsimp only [dB] at h₂ ⊢
    linarith only [h₁, h₂]
  calc
    _ ≤ ∑ z : Bp S, (A * m * Real.exp (-(σ * dB S y p))) * Real.exp (-(ρ / 2 * dB S y z)) := by
      refine Finset.sum_le_sum fun z _ => ?_
      have h := mul_le_mul_of_nonneg_left (hexp z) (mul_nonneg hA hm)
      convert h using 1 <;> ring
    _ ≤ (A * m * Real.exp (-(σ * dB S y p))) * c := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hsum y) (by positivity)
    _ = _ := by dsimp only [A, a, dB, y]; ring

set_option maxHeartbeats 3500000 in
/-- The full vector Neumann inverse in the undifferentiated weighted norm.
Its series is absolutely summable at each bond. -/
theorem vector_dirichlet_green_value_weighted (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {Bv Bg ρ τ σ c cR b : ℝ}
    (hBv : 0 ≤ Bv) (hρ : 0 ≤ ρ)
    (hKernel : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ρ ≤ 7 / 8 * dsf1 T N ∧
        ClippedVectorKernel T U (vectorCubeGreen hM hR hme heM hD hG U q) Bv Bg)
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ / 2) (hστ : σ ≤ τ / 2)
    (hb : 0 ≤ b) (hcR : 0 ≤ cR) (hsmall : b * cR ≤ 1 / 2)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 2 * dB S y z)) ≤ c)
    (hsumR : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(τ / 2 * dB S y z)) ≤ cR)
    (p : Bp S) (J : Forms) {m : ℝ} (hm : 0 ≤ m)
    (hJ : ∀ j z, ‖J j z‖ ≤ m * Real.exp (-(σ * S.dF (bc S.toDomSeq z) p.1)))
    (i : Fin 4) (x : Fine) :
    let a := SequenceAverages.a0 S
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U
    let D := S.ef ⁻¹' ΩD
    let P : Op := piF1 hG D
    let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
    let A := Asop S hG U
    let R := (P * WalkIdentities.RG A (A - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U) H F) * P
    let Rc : CLM := LinearMap.toContinuousLinearMap R
    let G₀ := WalkIdentities.G0 H F
    ‖Rc‖ < 1 →
    cinv P Δ = G₀ * ((∑' n : ℕ, Rc ^ n : CLM) : Op) →
    (∀ (p : Bp S) (J : Forms) (m : ℝ), (∀ i x, ‖J i x‖ ≤ m) →
      (∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0) →
      ∀ i x, ‖R J i x‖ ≤ b * Real.exp (-(τ * S.dF (bc S.toDomSeq x) p.1)) * m) →
    Summable (fun n : ℕ => ‖(G₀ ((Rc ^ n) J)) i x‖) ∧
      ‖(cinv P Δ J) i x‖ ≤
        (96 * (8 * Real.sqrt N * Bv * (a * (S.L : ℝ) ^ S.toDomSeq.sc x) ^ 2) * c *
          Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) * m) := by
  classical
  dsimp only
  intro hRn hInverse hRemainder
  let a := SequenceAverages.a0 S
  let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
  let F := vectorCubeGreen hM hR hme heM hD hG U
  let D := S.ef ⁻¹' ΩD
  let P : Op := piF1 hG D
  let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  let A := Asop S hG U
  let R := (P * WalkIdentities.RG A (A - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U) H F) * P
  let Rc : CLM := LinearMap.toContinuousLinearMap R
  let G₀ := WalkIdentities.G0 H F
  let Gc := LinearMap.toContinuousLinearMap G₀
  let r := b * cR
  let w (x : Fine) := Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1))
  let B := 48 * (8 * Real.sqrt N * Bv * (a * (S.L : ℝ) ^ S.toDomSeq.sc x) ^ 2) * c * w x * m
  have hr₀ : 0 ≤ r := mul_nonneg hb hcR
  have hr₁ : r < 1 := lt_of_le_of_lt hsmall (by norm_num)
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans
    (hsum ⟨bc S.toDomSeq x, bc_mem_detB S x⟩)
  have hB : 0 ≤ B := by
    have ha := (SequenceAverages.a0_pos S).le
    dsimp only [B, w]
    positivity
  have hpowers (n : ℕ) (j : Fin 4) (z : Fine) : ‖(Rc ^ n) J j z‖ ≤ (r ^ n * m) * w z := by
    induction n generalizing j z with
    | zero => simpa only [pow_zero, one_mul, ContinuousLinearMap.one_apply] using hJ j z
    | succ n ih =>
      have h := vector_operator_weighted_profile S R hb hτ hσ hστ hsumR hRemainder
        p ((Rc ^ n) J) (mul_nonneg (pow_nonneg hr₀ _) hm) ih j z
      rw [pow_succ', ContinuousLinearMap.mul_apply]
      exact h.trans_eq (by change r * (r ^ n * m) * w z = _; ring)
  let Ev : CLM →L[ℂ] Mat :=
    (ContinuousLinearMap.proj x).comp ((ContinuousLinearMap.proj i).comp
      (Gc.comp (ContinuousLinearMap.apply ℂ Forms J)))
  have hterms (n : ℕ) : ‖Ev (Rc ^ n)‖ ≤ B * r ^ n := by
    have h := vector_dirichlet_first_approx_value_weighted hG hM hR hme heM hD U hM3
      hBv hρ hKernel hσ hσρ hsum p ((Rc ^ n) J)
      (mul_nonneg (pow_nonneg hr₀ _) hm) (hpowers n) i x
    change ‖Ev (Rc ^ n)‖ ≤ 48 * (8 * Real.sqrt N * Bv * (a * (S.L : ℝ) ^ S.toDomSeq.sc x) ^ 2) * c * w x * (r ^ n * m) at h
    exact h.trans_eq (by dsimp only [B]; ring)
  have hgeom := summable_geometric_of_lt_one hr₀ hr₁
  have hbound := hgeom.mul_left B
  have hnorm := Summable.of_nonneg_of_le (fun n => norm_nonneg _) hterms hbound
  refine ⟨hnorm, ?_⟩
  have hvalue : (cinv P Δ J) i x = ∑' n, Ev (Rc ^ n) := by
    rw [hInverse]
    change Ev (∑' n, Rc ^ n) = _
    exact (Ev.hasSum (summable_geometric_of_norm_lt_one hRn).hasSum).tsum_eq.symm
  change ‖(cinv P Δ J) i x‖ ≤ _
  rw [hvalue]
  calc
    _ ≤ ∑' n, ‖Ev (Rc ^ n)‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n, B * r ^ n := Summable.tsum_le_tsum hterms hnorm hbound
    _ = B * (1 - r)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr₀ hr₁]
    _ ≤ B * 2 := mul_le_mul_of_nonneg_left
      ((inv_le_comm₀ (by linarith : 0 < 1 - r) (by norm_num : (0 : ℝ) < 2)).2 (by linarith [hsmall])) hB
    _ = _ := by dsimp only [B, a, w]; ring

end WalkLocal
end CoreLean

