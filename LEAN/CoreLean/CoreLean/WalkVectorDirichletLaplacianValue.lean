import CoreLean.WalkVectorDirichletEllipticRemainder
import CoreLean.WalkVectorDirichletConstraintValue
import CoreLean.WalkVectorDirichletCurvatureValue
import CoreLean.WalkVectorDirichletProjectionValue

/-! The pointwise Laplacian of the retained vector inverse. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SFBounds SmallFieldBlocks SequenceOperators CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option maxHeartbeats 1800000 in
/-- On a retained bond, the Laplacian is controlled by the source and
the three lower order contributions in the compressed inverse equation. -/
theorem retained_vector_laplacian_le (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) (hU : ∀ μ x, U μ x ∈ G.complexified)
    (D : Set (Site (SequenceAverages.N0 S))) (J v : Form1 N (SequenceAverages.N0 S))
    (hv : piF1 hG D v = v)
    (hΔ : piF1 hG D
      (DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') v) = piF1 hG D J)
    (i : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : x ∈ bondsOf D i) :
    let a := (SequenceAverages.a0 S : ℂ)
    ‖Lap a U (v i) x‖ ≤ Real.sqrt N *
      (‖J i x‖ + (‖Kop a U v i x‖ + ‖hessOp' a hG U v i x‖) +
        ‖SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) U 1 v i x‖ +
        ‖vectorDirichletDP hG S U D v i x‖) := by
  let a := (SequenceAverages.a0 S : ℂ)
  let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  let K := Kop a U v i x
  let H := hessOp' a hG U v i x
  let Q := SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) U 1 v i x
  let P := vectorDirichletDP hG S U D v i x
  let l := Lap a U (v i) x
  change ‖l‖ ≤ Real.sqrt N * (‖J i x‖ + (‖K‖ + ‖H‖) + ‖Q‖ + ‖P‖)
  have hLie : piF0 hG Set.univ (v i) = v i := by
    have he := congrFun (piF1_univ_piF1 hG D v) i
    rw [hv] at he
    funext z
    have hz := congrFun he z
    simpa [piF0, piF1, bondsOf] using hz
  have hl : piProj hG l = l := by
    dsimp only [l]
    rw [Lap_scale' S, proj_smul, ← Lap_comm_pi S hG U hU, hLie]
  have hp := congrFun (congrFun (As_sub_Delta_retained hG S U hU D hv) i) x
  change Asop S hG U v i x - Δ v i x = P at hp
  rw [Asop_eq_laplacian_add_curvature] at hp
  change l + K + H + Q - Δ v i x = P at hp
  have hp' : l + K + H + Q - P = Δ v i x := by
    calc
      _ = (l + K + H + Q - Δ v i x) + Δ v i x - P := by abel
      _ = _ := by rw [hp]; abel
  have hj := congrFun (congrFun hΔ i) x
  change (bondsOf D i).indicator (fun z => piProj hG (Δ v i z)) x =
    (bondsOf D i).indicator (fun z => piProj hG (J i z)) x at hj
  simp only [Set.indicator_of_mem hx] at hj
  have hL : l = piProj hG (J i x - (K + H) - Q + P) := by
    have hh := congrArg (piProj hG) hp'
    rw [hj] at hh
    have hs (X Y : Mat) : piProj hG (X - Y) = piProj hG X - piProj hG Y := by
      simp [piProj, map_sub]
    simp only [proj_add, hs, hl] at hh ⊢
    rw [← hh]
    abel
  rw [hL]
  refine (WalkGSeries.norm_piProj_le hG _).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  have h₁ := norm_add_le (J i x - (K + H) - Q) P
  have h₂ := norm_sub_le (J i x - (K + H)) Q
  have h₃ := norm_sub_le (J i x) (K + H)
  have h₄ := norm_add_le K H
  linarith only [h₁, h₂, h₃, h₄]

set_option maxHeartbeats 1600000 in
/-- The wide margin places all sites of an exterior bond's Laplacian
stencil at scale zero, where the two physical spacings cancel directly. -/
theorem exterior_vector_laplacian_weighted_le (S : SeqDom)
    (U : Config N (SequenceAverages.N0 S)) (D : Set (Site (SequenceAverages.N0 S)))
    (hWide : WideDom S D)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {σ m : ℝ} (hσ : 0 ≤ σ) (hm : 0 ≤ m)
    (hAd : ∀ ν z (Z : Mat), ‖Ad (U ν z) Z‖ ≤ 2 * ‖Z‖ ∧
      ‖Ad (U ν z)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (p : Bp S) (v : Form1 N (SequenceAverages.N0 S))
    (hv : ∀ j z, ‖v j z‖ ≤ m * (vectorBlockSpacing S z) ^ 2 *
      Real.exp (-(σ * S.dF (bc S.toDomSeq z) p.1)))
    (i : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : x ∉ bondsOf D i) :
    ‖Lap (SequenceAverages.a0 S : ℂ) U (v i) x‖ ≤
      (36 * Real.exp (5 * σ)) * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) * m := by
  let a := SequenceAverages.a0 S
  let E := Real.exp (5 * σ) * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1))
  let H := a ^ 2 * E * m
  have ha : 0 < a := SequenceAverages.a0_pos S
  have hscale (z : Site (SequenceAverages.N0 S)) (hz : Blocks.dinf z x ≤ 1) :
      S.toDomSeq.sc z = 0 := by
    have hn : z ∉ S.toDomSeq.Ω 1 := by
      intro hΩ
      apply hx
      have hz' : Blocks.dinf x z ≤ 1 := by rwa [Blocks.dinf_comm]
      have ht := Blocks.dinf_triangle (x + unit _ i) x z
      have hu := dinf_add_unit x i
      have hL := S.three_le_L
      exact ⟨hWide x z hΩ (by omega), hWide _ z hΩ (by omega)⟩
    have hh : ¬ 1 ≤ S.toDomSeq.sc z := fun h => hn ((S.toDomSeq.mem_iff z 1).2 h)
    omega
  have hVal (z : Site (SequenceAverages.N0 S)) (hz : Blocks.dinf z x ≤ 1)
      (hd : S.dF x z ≤ 1) : ‖v i z‖ ≤ H := by
    have hx' := dF_bc_le S x
    rw [S.dF_comm] at hx'
    have hz' := dF_bc_le S z
    have hDist : S.dF (bc S.toDomSeq x) p.1 ≤ S.dF (bc S.toDomSeq z) p.1 + 5 := by
      linarith only [hx', hz', hd, S.dF_triangle (bc S.toDomSeq x) x (bc S.toDomSeq z),
        S.dF_triangle x z (bc S.toDomSeq z),
        S.dF_triangle (bc S.toDomSeq x) (bc S.toDomSeq z) p.1]
    have he : Real.exp (-(σ * S.dF (bc S.toDomSeq z) p.1)) ≤ E := by
      dsimp only [E]
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hDist hσ])
    have hv' := hv i z
    rw [vectorBlockSpacing, hscale z hz, pow_zero, mul_one] at hv'
    exact hv'.trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by
      dsimp only [H, a]; ring))
  have hx₀ : ‖v i x‖ ≤ H := hVal x (by rw [dinf_self'' S]; omega)
    (by rw [S.dF_self]; norm_num)
  have hInv : ‖(a : ℂ)⁻¹‖ = a⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have hFw (ν : Fin 4) (z : Site (SequenceAverages.N0 S))
      (hz : ‖v i z‖ ≤ H) (hz' : ‖v i (z + unit _ ν)‖ ≤ H) :
      ‖Dfw (a : ℂ) U ν (v i) z‖ ≤ a⁻¹ * (3 * H) := by
    rw [Dfw, norm_smul, hInv]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (inv_nonneg.mpr ha.le)
    have hh := (hAd ν z (v i (z + unit _ ν))).1
    linarith only [hz, hz', hh]
  have hDir (ν : Fin 4) : ‖Dbw (a : ℂ) U ν (Dfw (a : ℂ) U ν (v i)) x‖ ≤
      a⁻¹ * (9 * (a⁻¹ * H)) := by
    have hhd := dF_nbr_le hRM x ν
    have hPlus := hVal (x + unit _ ν) (dinf_add_unit x ν) hhd.1
    have hMinus := hVal (x - unit _ ν) (dinf_sub_unit x ν) hhd.2
    have hf₁ := hFw ν x hx₀ hPlus
    have hf₂ := hFw ν (x - unit _ ν) hMinus (by simpa only [sub_add_cancel] using hx₀)
    rw [Dbw, norm_smul, hInv]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (inv_nonneg.mpr ha.le)
    change ‖Ad (U ν (x - unit _ ν))⁻¹ (Dfw (a : ℂ) U ν (v i) (x - unit _ ν))‖ + _ ≤ _
    have he := (hAd ν (x - unit _ ν) (Dfw (a : ℂ) U ν (v i) (x - unit _ ν))).2
    linarith only [hf₁, hf₂, he]
  calc
    ‖Lap (a : ℂ) U (v i) x‖ ≤ ∑ ν : Fin 4, ‖Dbw (a : ℂ) U ν (Dfw (a : ℂ) U ν (v i)) x‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ν : Fin 4, a⁻¹ * (9 * (a⁻¹ * H)) := Finset.sum_le_sum fun ν _ => hDir ν
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      dsimp only [H, E]
      field_simp [ha.ne']
      <;> ring

end CoreLean.WalkLocal
