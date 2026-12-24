/-
`lem:walk-units`(iv), `‖gF𝒟𝒟'λ‖₂`, in the frame of `ScalarHyp` (BALABAN_CORE.tex), by transposition as in the
proof: `‖w‖₂² = Re P₀(gw^*, F𝒟𝒟'λ) = Re P₀(𝒟'^T𝒟^TF(gw^*), λ)` (`F` symmetric by `Gp'_symm`, the adjoints
`P0_Dbw'`, `P0_Dfw'`, the multiplications symmetric), and `L2_DDF` with `y` and `y'` exchanged.

* `P0_hmul`, `P0_Dd`: the symmetry of the multiplications and the adjoint of `Dd b · κ` (`Dd (!b) · κ`);
* `L2_FDD`: `‖gF𝒟𝒟'λ‖₂ ≤ G_ge^{-(7/8)δd(y, y')}(K₂ + (24Lm₁ + m₂a_{j'})e^{2δ}C_*e^{2δ}a_j)‖λ‖₂`.
-/
module

public import CoreLean.WalkUnitsL2DD

@[expose] public section

open Set
open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SFLocal LocalLaplacian InteriorSchauder
  SmallFieldDecay SmallFieldCoercivity SequenceOperators CompressedInverse SFBounds ConcretePairing

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The multiplications by real functions are symmetric for `P₀`. -/
lemma P0_hmul (T : SeqDom) (c : Site (SequenceAverages.N0 T) → ℝ) (a b : Site (SequenceAverages.N0 T) → Mat) :
    P0 (hmul c a) b = P0 a (hmul c b) := by
  rw [P0_apply', P0_apply']
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [hmul, Matrix.smul_mul, Matrix.mul_smul]

/-- The adjoint of `Dd b · κ` for `P₀` is `Dd (!b) · κ`. -/
lemma P0_Dd (T : SeqDom) (U : Config N (SequenceAverages.N0 T)) (b : Bool) (κ : Fin 4)
    (v g : Site (SequenceAverages.N0 T) → Mat) : P0 v (Dd b U κ g) = P0 (Dd (!b) U κ v) g := by
  cases b
  · rw [Dd_false, Bool.not_false, Dd_true]; exact P0_Dbw' T U κ v g
  · rw [Dd_true, Bool.not_true, Dd_false]; exact P0_Dfw' T U κ v g

variable [NeZero N]

section Frame

variable {T : SeqDom} {X : Fin 4 → Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ} {α₁ : ℝ}
  {η : ℝ} {ΩD : Set (Site (SequenceAverages.N0 T))} {δ : ℝ}
/-- **`lem:walk-units`(iv), `‖gF𝒟𝒟'λ‖₂`**, in the frame, differences of either kinds, by transposition. -/
theorem L2_FDD {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) (h : Site (SequenceAverages.N0 T) → ℝ) (hh1 : ∀ z, |h z| ≤ 1) {m1 m2 : ℝ}
    (hm1 : ∀ μ z, |h (z + unit _ μ) - h z| ≤ m1 ∧ |h (z - unit _ μ) - h z| ≤ m1)
    (hm2 : ∀ (b : Bool) (κ : Fin 4) (b' : Bool) (ν : Fin 4) (z : Site (SequenceAverages.N0 T)),
      |h (z + sh b κ + sh b' ν) - h (z + sh b κ) - h (z + sh b' ν) + h z| ≤ m2)
    (b : Bool) (κ : Fin 4) (b' : Bool) (ν : Fin 4)
    {y y' : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq) (hy' : y' ∈ detB T.toDomSeq)
    (g : Site (SequenceAverages.N0 T) → ℝ) {Gg : ℝ} (hGg : 0 ≤ Gg)
    (hgs : ∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y) y → g x = 0) (hgb : ∀ x, |g x| ≤ Gg)
    {lam : Site (SequenceAverages.N0 T) → Mat}
    (hsupp : ∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → lam x' = 0) :
    Real.sqrt (∑ x, hs2 (hmul g (FL T (cfgX X) W ΩD h (Dd b (cfgX X) κ (Dd b' (cfgX X) ν lam))) x)) ≤
      Gg * Real.exp (-(7 / 8 * δ * T.dF y y')) *
        (K2s T N δ + (24 * T.L * m1 + m2 * (T.L : ℝ) ^ (T.toDomSeq).sc y') * Real.exp (2 * δ) *
          (Csc T N * Real.exp (2 * δ) * (T.L : ℝ) ^ (T.toDomSeq).sc y)) *
        Real.sqrt (∑ x, hs2 (lam x)) := by
  have hδ0 := H.hδ0
  have hm10 : 0 ≤ m1 := (abs_nonneg _).trans (hm1 0 y).1
  have hm20 : 0 ≤ m2 := (abs_nonneg _).trans (hm2 b κ b' ν y)
  set U := cfgX X
  set v := FL T U W ΩD h (Dd b U κ (Dd b' U ν lam)) with hv
  set w := hmul g v
  set fs : Site (SequenceAverages.N0 T) → Mat := fun x => ((g x : ℝ) : ℂ) • (w x)ᴴ
  set W2 := ∑ x, hs2 (w x)
  have hW0 : 0 ≤ W2 := Finset.sum_nonneg fun _ _ => hs2_nonneg _
  -- `‖w‖₂² = Re P₀(gw^*, v)`
  have hW2 : W2 = (P0 fs v).re := by
    rw [P0_apply', Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [fs, w, hmul, hs2]
    rw [Matrix.smul_mul, Matrix.mul_smul]
  -- the transposition
  have hsym : P0 fs v = P0 (Dd (!b') U ν (Dd (!b) U κ (FL T U W ΩD h fs))) lam := by
    calc P0 fs v = P0 fs (hmul h (Gp' T.toDomSeq U W ΩD (hmul h (Dd b U κ (Dd b' U ν lam))))) := rfl
      _ = P0 (hmul h fs) (Gp' T.toDomSeq U W ΩD (hmul h (Dd b U κ (Dd b' U ν lam)))) := (P0_hmul T h fs _).symm
      _ = P0 (Gp' T.toDomSeq U W ΩD (hmul h fs)) (hmul h (Dd b U κ (Dd b' U ν lam))) :=
        (Gp'_symm T.toDomSeq U W ΩD H.hK _ _).symm
      _ = P0 (hmul h (Gp' T.toDomSeq U W ΩD (hmul h fs))) (Dd b U κ (Dd b' U ν lam)) := (P0_hmul T h _ _).symm
      _ = P0 (Dd (!b) U κ (hmul h (Gp' T.toDomSeq U W ΩD (hmul h fs)))) (Dd b' U ν lam) := P0_Dd T U b κ _ _
      _ = P0 (Dd (!b') U ν (Dd (!b) U κ (hmul h (Gp' T.toDomSeq U W ΩD (hmul h fs))))) lam :=
        P0_Dd T U b' ν _ _
  set Z := Dd (!b') U ν (Dd (!b) U κ (FL T U W ΩD h fs))
  -- the pairing bound
  have hpair : ∀ (A B : Site (SequenceAverages.N0 T) → Mat), ‖P0 A B‖ ≤ ∑ x, hs (A x) * hs (B x) := fun A B => by
    rw [P0_apply']
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => norm_ntr_mul_le _ _)
  set χ : Site (SequenceAverages.N0 T) → ℝ := fun x => if x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y') y' then 1 else 0
  have hχ1 : ∀ x, |χ x| ≤ 1 := fun x => by simp only [χ]; split_ifs <;> norm_num
  have hχs : ∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → χ x = 0 := fun x hx => by simp only [χ, hx, ite_false]
  have hs0 : hs (0 : Mat) = 0 := by simp [hs, hs2, ntr]
  have e1 : ∑ x, hs (Z x) * hs (lam x) = ∑ x, (χ x * hs (Z x)) * hs (lam x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y') y'
    · simp [χ, hx]
    · simp [hsupp x hx, hs0]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun x => χ x * hs (Z x)) (fun x => hs (lam x))
  have e2 : ∑ x, (χ x * hs (Z x)) ^ 2 = ∑ x, hs2 (hmul χ Z x) :=
    Finset.sum_congr rfl fun x _ => by simp only [hmul]; rw [hs2_rsmul, mul_pow, hs_sq]
  have e3 : ∑ x, hs (lam x) ^ 2 = ∑ x, hs2 (lam x) := Finset.sum_congr rfl fun x _ => hs_sq _
  rw [e2, e3] at hcs
  -- the source `gw^*`
  have hfs0 : ∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y) y → fs x = 0 := fun x hx => by
    simp only [fs, hgs x hx]; simp
  have hfsW : Real.sqrt (∑ x, hs2 (fs x)) ≤ Gg * Real.sqrt W2 := by
    rw [← Real.sqrt_sq hGg, ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    simp only [fs]
    rw [hs2_rsmul, hs2_conjTranspose]
    have h2 : g x ^ 2 ≤ Gg ^ 2 := by
      have := hgb x; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
    exact mul_le_mul_of_nonneg_right h2 (hs2_nonneg _)
  -- `L2_DDF` with `y` and `y'` exchanged
  have bD := L2_DDF H h hh1 hm1 (!b') ν (!b) κ (hm2 (!b') ν (!b) κ) hy' hy χ zero_le_one hχs hχ1 hfs0
  rw [T.dF_comm y' y] at bD
  set K := K2s T N δ + (24 * T.L * m1 + m2 * (T.L : ℝ) ^ (T.toDomSeq).sc y') * Real.exp (2 * δ) *
    (Csc T N * Real.exp (2 * δ) * (T.L : ℝ) ^ (T.toDomSeq).sc y)
  set E7 := Real.exp (-(7 / 8 * δ * T.dF y y'))
  have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
  have hK : 0 ≤ K := by
    have := add_nonneg (K2L_nonneg T N hδ0.le) (K2Lb_nonneg T N hδ0.le)
    simp only [K]; unfold K2s; positivity
  have hE7 : 0 ≤ E7 := (Real.exp_pos _).le
  set nl := Real.sqrt (∑ x, hs2 (lam x))
  have hnl : 0 ≤ nl := Real.sqrt_nonneg _
  have hb' : Real.sqrt (∑ x, hs2 (hmul χ Z x)) ≤ E7 * K * (Gg * Real.sqrt W2) := by
    refine bD.trans ?_
    calc 1 * E7 * K * Real.sqrt (∑ x, hs2 (fs x)) ≤ 1 * E7 * K * (Gg * Real.sqrt W2) :=
          mul_le_mul_of_nonneg_left hfsW (by positivity)
      _ = _ := by ring
  have hmain : W2 ≤ Gg * E7 * K * nl * Real.sqrt W2 := by
    refine hW2.le.trans ?_
    refine (Complex.re_le_norm _).trans ?_
    rw [hsym]
    refine (hpair _ _).trans ?_
    rw [e1]
    refine hcs.trans ?_
    calc Real.sqrt (∑ x, hs2 (hmul χ Z x)) * nl ≤ E7 * K * (Gg * Real.sqrt W2) * nl :=
          mul_le_mul_of_nonneg_right hb' hnl
      _ = _ := by ring
  have hsq := Real.sq_sqrt hW0
  have hs0' := Real.sqrt_nonneg W2
  have hR : 0 ≤ Gg * E7 * K * nl := by positivity
  have : Real.sqrt W2 ≤ Gg * E7 * K * nl := by
    by_contra hcon
    push_neg at hcon
    nlinarith [mul_lt_mul_of_pos_left hcon (lt_of_le_of_lt hR hcon)]
  exact this

end Frame

end WalkLocal
end CoreLean

end
