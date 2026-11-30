/-
`lem:walk-units`(iv), `‖g𝒟Fλ‖₂` and `‖g𝒟F𝒟'λ‖₂` for differences of either kinds, in the frame of `ScalarHyp`
(BALABAN_CORE.tex). For `g𝒟F𝒟'λ` the proof: `h𝒟'λ = 𝒟'(hλ) - μ'` with `μ' = (∂_{𝒟'}h)T_{𝒟'}λ` (the second
identity `eq:unit-leibniz`), `v = G'𝒟'(hλ) - G'μ'`, `g𝒟(hv) = gh^𝒟𝒟v + g(∂_𝒟h)v`, and the frame bounds of
`G'`, `∇G'`, `∇^*G'` on the sources `𝒟'(hλ)` (`D_ν = D^*_ν` of a shifted form, `Dfw_eq_Dbw`) and `μ'`, supported
in `Δ̃(y'')` for a point `y''` near `y'` (`shift_ref`, `shift_ref_neg`).

* `fr_tilde`: the frame bounds of `G'(f + D^*gg)`, `𝒟G'(f + D^*gg)` for sources supported in `Δ̃(y'')`;
* `fr_GD`, `fr_Gsh`: the sources `𝒟'f₁`, `f₁` supported in `Δ(y')`, and the sources supported in `Δ(y') - sh`;
* `Tsh`, `hmul_Dd`, `Dd_sub`, `l2_Tsh`;
* `L2_DF`: `‖g𝒟Fλ‖₂ ≤ (12L + m₁a_j)e^{2δ}e^{-δd(y, y')}G_g·C_*e^{2δ}a_{j'}‖λ‖₂`;
* `L2_DFD`: `‖g𝒟F𝒟'λ‖₂ ≤ G_ge^{2δ}e^{δ(L+2)}e^{-δd(y, y')}(12L + m₁a_j)·4C_*(1 + m₁L²a_{j'})‖λ‖₂`.
-/
import CoreLean.WalkUnitsL2FDD

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SFLocal LocalLaplacian InteriorSchauder
  SmallFieldDecay SmallFieldCoercivity SequenceOperators CompressedInverse SFBounds

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Ops

variable {n : ℕ} [NeZero n]

/-- The translation of `Dd b · κ`: `T_κw(x) = Ad_{𝐔(x, x ± e_κ)}w(x ± e_κ)`. -/
def Tsh (b : Bool) (U : Config N n) (κ : Fin 4) (w : Site n → Mat) : Site n → Mat :=
  if b then fun x => Ad (U κ x) (w (x + unit n κ)) else fun x => Ad (U.val ⟨x, κ, false⟩) (w (x - unit n κ))

/-- **The second identity `eq:unit-leibniz` for either kind**: `h𝒟w = 𝒟(hw) - (∂_𝒟h)T_𝒟w`. -/
lemma hmul_Dd (b : Bool) (U : Config N n) (κ : Fin 4) (h : Site n → ℝ) (w : Site n → Mat) :
    hmul h (Dd b U κ w) = Dd b U κ (hmul h w) - hmul (fun x => h (x + sh b κ) - h x) (Tsh b U κ w) := by
  cases b
  · rw [Dd_false, Dd_false, hmul_Dbw]
    funext x
    have e : x + sh (n := n) false κ = x - unit n κ := by simp only [sh]; simp [sub_eq_add_neg]
    simp only [Pi.sub_apply, hmul, e]
    rfl
  · rw [Dd_true, Dd_true, hmul_Dfw]
    funext x
    have e : x + sh (n := n) true κ = x + unit n κ := by simp only [sh]; simp
    simp only [Pi.sub_apply, hmul, e]
    rfl

lemma Dd_sub (b : Bool) (U : Config N n) (κ : Fin 4) (v w : Site n → Mat) :
    Dd b U κ (v - w) = Dd b U κ v - Dd b U κ w := by
  cases b
  · rw [Dd_false, Dd_false, Dd_false]
    funext x
    simp only [Dbw, Pi.sub_apply, Ad_sub]
    module
  · rw [Dd_true, Dd_true, Dd_true]
    funext x
    simp only [Dfw, Pi.sub_apply, Ad_sub]
    module

/-- `D^*_μf = D^*` of the `1`-form `e_μ ⊗ f`. -/
lemma Dbw_as_Ds1 (U : Config N n) (μ : Fin 4) (f : Site n → Mat) :
    Dbw 1 U μ f = Ds1L a1 U (Pi.single μ f) := by
  have hAd0 : ∀ (W' : (Matrix (Fin N) (Fin N) ℂ)ˣ), Ad W' (0 : Mat) = 0 := fun W' => by
    simpa using Ad_smul W' (0 : ℂ) (0 : Mat)
  funext x
  rw [SequenceOperators.Ds1L_apply]
  simp only [Ds1]
  rw [Finset.sum_eq_single μ (fun ν _ hν => by simp [hν]; simp [Dbw, hAd0])
    (fun h => absurd (Finset.mem_univ μ) h)]
  simp only [Pi.single_eq_same, a1]
  norm_num

end Ops

variable [NeZero N]

section Frame

variable {T : SeqDom} {X : Fin 4 → Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ} {α₁ : ℝ}
  {η : ℝ} {ΩD : Set (Site (SequenceAverages.N0 T))} {δ : ℝ}

set_option maxHeartbeats 6400000 in
/-- **The frame bounds for sources supported in `Δ̃(y'')`**: with
`M = 2C_*(a_{j''}L‖f‖₂ + ‖gg‖₂)`, `‖wG'(f + D^*gg)‖₂ ≤ a_je^{2δ}e^{-δd(y, y'')}‖w‖_∞M` and
`‖w𝒟G'(f + D^*gg)‖₂ ≤ 12Le^{2δ}e^{-δd(y, y'')}‖w‖_∞M`. -/
theorem fr_tilde {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) {y y'' : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq)
    (hy'' : y'' ∈ detB T.toDomSeq) {f : Site (SequenceAverages.N0 T) → Mat}
    {gg : Fin 4 → Site (SequenceAverages.N0 T) → Mat}
    (hfs : ∀ x, (T.L : ℝ) ^ (T.toDomSeq).sc y'' ≤ (dinf x y'' : ℝ) → f x = 0)
    (hgs : ∀ μ x, (T.L : ℝ) ^ (T.toDomSeq).sc y'' ≤ (dinf x y'' : ℝ) → gg μ x = 0)
    (w : Site (SequenceAverages.N0 T) → ℝ) {Hw : ℝ} (hHw : 0 ≤ Hw)
    (hws : ∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y) y → w x = 0) (hwb : ∀ x, |w x| ≤ Hw) :
    Real.sqrt (∑ x, hs2 (hmul w (Gp' T.toDomSeq (cfgX X) W ΩD (f + Ds1L a1 (cfgX X) gg)) x)) ≤
        (T.L : ℝ) ^ (T.toDomSeq).sc y * Real.exp (2 * δ) * Real.exp (-(δ * T.dF y y'')) * Hw *
          (2 * Csc T N * ((T.L : ℝ) ^ (T.toDomSeq).sc y'' * T.L * Real.sqrt (∑ x, hs2 (f x)) +
            Real.sqrt (∑ x, ∑ μ : Fin 4, hs2 (gg μ x)))) ∧
      ∀ (b : Bool) (κ : Fin 4),
        Real.sqrt (∑ x, hs2 (hmul w (Dd b (cfgX X) κ (Gp' T.toDomSeq (cfgX X) W ΩD (f + Ds1L a1 (cfgX X) gg))) x)) ≤
          12 * T.L * (Real.exp (2 * δ) * Real.exp (-(δ * T.dF y y'')) * Hw) *
            (2 * Csc T N * ((T.L : ℝ) ^ (T.toDomSeq).sc y'' * T.L * Real.sqrt (∑ x, hs2 (f x)) +
              Real.sqrt (∑ x, ∑ μ : Fin 4, hs2 (gg μ x)))) := by
  set Mg := Real.sqrt (∑ x, ∑ μ : Fin 4, hs2 (gg μ x))
  have Hb := H.sfbHyp hy'' (f := f) (g := gg) (F := ∑ x, hs (f x)) (G := Mg)
    (Finset.sum_nonneg fun x _ => hs_nonneg (f x)) (Real.sqrt_nonneg _) hfs hgs
    (fun x => Finset.single_le_sum (f := fun x => hs (f x)) (fun x _ => hs_nonneg _) (Finset.mem_univ x))
    (fun ν x => by
      rw [hs]; refine Real.sqrt_le_sqrt ?_
      calc hs2 (gg ν x) ≤ ∑ ν' : Fin 4, hs2 (gg ν' x) :=
            Finset.single_le_sum (f := fun ν' => hs2 (gg ν' x)) (fun _ _ => hs2_nonneg _) (Finset.mem_univ ν)
        _ ≤ ∑ x', ∑ ν' : Fin 4, hs2 (gg ν' x') :=
            Finset.single_le_sum (f := fun x' => ∑ ν' : Fin 4, hs2 (gg ν' x'))
              (fun _ _ => Finset.sum_nonneg fun _ _ => hs2_nonneg _) (Finset.mem_univ x))
  have hδ0 := H.hδ0
  have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
  have hm := Hb.wnorm_t
  simp only [nsq_one] at hm
  set u := Gp' T.toDomSeq (cfgX X) W ΩD (f + Ds1L a1 (cfgX X) gg)
  set M := 2 * Csc T N * ((T.L : ℝ) ^ (T.toDomSeq).sc y'' * T.L * Real.sqrt (∑ x, hs2 (f x)) + Mg)
  have hd := Real.sqrt_nonneg (dN T (eF T (phiY T δ y'') fun (_ : Fin 1) => u))
  have hw := Real.sqrt_nonneg (wN T (eF T (phiY T δ y'') fun (_ : Fin 1) => u))
  have hA : 0 ≤ Real.exp (2 * δ) * Real.exp (-(δ * T.dF y y'')) * Hw := by positivity
  have hconv : ∀ Z : Site (SequenceAverages.N0 T) → Mat,
      ∑ x, hs2 (hmul w Z x) = ∑ x, w x ^ 2 * hs2 (Z x) := fun Z =>
    Finset.sum_congr rfl fun x _ => by simp only [hmul]; rw [hs2_rsmul]
  have hle : ∀ (b : Bool) (κ : Fin 4), ∑ x, hs2 (hmul w (Dd b (cfgX X) κ u) x) ≤
      ∑ x, w x ^ 2 * ∑ ν : Fin 4, hs2 (Dd b (cfgX X) ν u x) := fun b κ =>
    Finset.sum_le_sum fun x _ => by
      simp only [hmul]; rw [hs2_rsmul]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun ν => hs2 (Dd b (cfgX X) ν u x))
        (fun ν _ => hs2_nonneg _) (Finset.mem_univ κ)) (sq_nonneg _)
  refine ⟨?_, fun b κ => ?_⟩
  · have b1 := Hb.l2_values hy hHw hws hwb
    simp only [nsq_one] at b1
    rw [hconv]
    refine b1.trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · cases b
    · have b2 := Hb.l2_grad_bw hy hHw hws hwb
      simp only [nsq_one] at b2
      refine (Real.sqrt_le_sqrt (hle false κ)).trans ?_
      simp only [Dd_false]
      refine b2.trans ?_
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · have b2 := Hb.l2_grad hy hHw hws hwb
      simp only [nsq_one] at b2
      refine (Real.sqrt_le_sqrt (hle true κ)).trans ?_
      simp only [Dd_true]
      refine b2.trans ?_
      have hL : (0 : ℝ) ≤ T.L := by positivity
      have h3 : 3 * T.L * (Real.exp (2 * δ) * Real.exp (-(δ * T.dF y y'')) * Hw) ≤
          12 * T.L * (Real.exp (2 * δ) * Real.exp (-(δ * T.dF y y'')) * Hw) := by nlinarith
      have hM0 : 0 ≤ M := by positivity
      calc _ ≤ 3 * T.L * (Real.exp (2 * δ) * Real.exp (-(δ * T.dF y y'')) * Hw) * M :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right h3 hM0

set_option maxHeartbeats 6400000 in
/-- **The frame bounds of `G'𝒟'f₁`** for `f₁` supported in `Δ(y')`, either kind. -/
theorem fr_GD {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) {y y' : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq)
    (hy' : y' ∈ detB T.toDomSeq) {f1 : Site (SequenceAverages.N0 T) → Mat}
    (hf1 : ∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → f1 x = 0)
    (w : Site (SequenceAverages.N0 T) → ℝ) {Hw : ℝ} (hHw : 0 ≤ Hw)
    (hws : ∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y) y → w x = 0) (hwb : ∀ x, |w x| ≤ Hw)
    (b' : Bool) (ν : Fin 4) :
    Real.sqrt (∑ x, hs2 (hmul w (Gp' T.toDomSeq (cfgX X) W ΩD (Dd b' (cfgX X) ν f1)) x)) ≤
        (T.L : ℝ) ^ (T.toDomSeq).sc y * Real.exp (2 * δ) *
          (Real.exp (δ * (T.L + 2)) * Real.exp (-(δ * T.dF y y'))) * Hw *
          (4 * Csc T N * Real.sqrt (∑ x, hs2 (f1 x))) ∧
      ∀ (b : Bool) (κ : Fin 4),
        Real.sqrt (∑ x, hs2 (hmul w (Dd b (cfgX X) κ (Gp' T.toDomSeq (cfgX X) W ΩD (Dd b' (cfgX X) ν f1))) x)) ≤
          12 * T.L * (Real.exp (2 * δ) * (Real.exp (δ * (T.L + 2)) * Real.exp (-(δ * T.dF y y'))) * Hw) *
            (4 * Csc T N * Real.sqrt (∑ x, hs2 (f1 x))) := by
  have hδ0 := H.hδ0
  have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
  have hAd0 : ∀ (W' : (Matrix (Fin N) (Fin N) ℂ)ˣ), Ad W' (0 : Mat) = 0 := fun W' => by
    simpa using Ad_smul W' (0 : ℂ) (0 : Mat)
  have hS := Real.sqrt_nonneg (∑ x, hs2 (f1 x))
  have hLp : (0 : ℝ) ≤ T.L + 2 := by positivity
  have hsingle : ∀ (f' : Site (SequenceAverages.N0 T) → Mat),
      ∑ x, ∑ μ : Fin 4, hs2 ((Pi.single ν f' : Fin 4 → Site (SequenceAverages.N0 T) → Mat) μ x) =
        ∑ x, hs2 (f' x) := fun f' => by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single ν (fun μ _ hμ => by simp [hμ, hs2, ntr]) (fun h => absurd (Finset.mem_univ ν) h)]
    simp
  obtain ⟨y'', hy'', gg, hgs, hDs, hgn, hE⟩ : ∃ y'' ∈ detB T.toDomSeq,
      ∃ gg : Fin 4 → Site (SequenceAverages.N0 T) → Mat,
      (∀ μ x, (T.L : ℝ) ^ (T.toDomSeq).sc y'' ≤ (dinf x y'' : ℝ) → gg μ x = 0) ∧
      Dd b' (cfgX X) ν f1 = Ds1L a1 (cfgX X) gg ∧
      Real.sqrt (∑ x, ∑ μ : Fin 4, hs2 (gg μ x)) ≤ 2 * Real.sqrt (∑ x, hs2 (f1 x)) ∧
      Real.exp (-(δ * T.dF y y'')) ≤ Real.exp (δ * (T.L + 2)) * Real.exp (-(δ * T.dF y y')) := by
    cases b'
    · refine ⟨y', hy', Pi.single ν f1, fun μ x hx => ?_, by rw [Dd_false, Dbw_as_Ds1], ?_, ?_⟩
      · by_cases hμ : μ = ν
        · subst hμ; simp only [Pi.single_eq_same]
          exact hf1 x fun hm => absurd (dinf_lt_of_blk T hm) (not_lt.2 hx)
        · simp [hμ]
      · rw [hsingle]; linarith
      · exact le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp (mul_nonneg hδ0.le hLp))
    · obtain ⟨y'', hy'', hsupp, hdist, -⟩ := shift_ref T hy' ν
      set f' : Site (SequenceAverages.N0 T) → Mat := fun z => -Ad (cfgX X ν z) (f1 (z + unit _ ν)) with hf'
      refine ⟨y'', hy'', Pi.single ν f', fun μ x hx => ?_, by rw [Dd_true, Dfw_eq_Dbw T, Dbw_as_Ds1], ?_, ?_⟩
      · by_cases hμ : μ = ν
        · subst hμ; simp only [Pi.single_eq_same, f']
          have : x + unit _ μ ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' := fun hm =>
            absurd (hsupp x hm) (not_lt.2 hx)
          rw [hf1 _ this, hAd0, neg_zero]
        · simp [hμ]
      · rw [hsingle]
        have e2 : ∑ x, hs2 (f' x) ≤ 2 ^ 2 * ∑ x, hs2 (f1 x) := by
          calc ∑ x, hs2 (f' x) ≤ ∑ x, 2 ^ 2 * hs2 (f1 (x + unit _ ν)) := by
                refine Finset.sum_le_sum fun x _ => ?_
                simp only [f']
                rw [show -Ad (cfgX X ν x) (f1 (x + unit _ ν)) = (-1 : ℂ) • Ad (cfgX X ν x) (f1 (x + unit _ ν))
                    by simp, RegularAverages.hs2_smul, norm_neg, norm_one, one_pow, one_mul, ← hs_sq, ← hs_sq,
                  ← mul_pow]
                exact pow_le_pow_left₀ (hs_nonneg _) (H.hs_Ad_fw ν x _) 2
            _ = 2 ^ 2 * ∑ x, hs2 (f1 (x + unit _ ν)) := by rw [Finset.mul_sum]
            _ = 2 ^ 2 * ∑ x, hs2 (f1 x) := by rw [sum_shift_site T (fun x => hs2 (f1 x)) (unit _ ν)]
        refine (Real.sqrt_le_sqrt e2).trans (le_of_eq ?_)
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
      · rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have := T.dF_triangle y y'' y'
        nlinarith [mul_le_mul_of_nonneg_left hdist hδ0.le]
  have hfr := fr_tilde H hy hy'' (f := 0) (gg := gg) (fun x _ => rfl) hgs w hHw hws hwb
  simp only [Pi.zero_apply, hs2_zero0, Finset.sum_const_zero, Real.sqrt_zero, mul_zero, zero_add] at hfr
  rw [hDs]
  have hM : 2 * Csc T N * Real.sqrt (∑ x, ∑ μ : Fin 4, hs2 (gg μ x)) ≤
      4 * Csc T N * Real.sqrt (∑ x, hs2 (f1 x)) := by
    nlinarith [mul_le_mul_of_nonneg_left hgn hCs]
  have hM0 : 0 ≤ 2 * Csc T N * Real.sqrt (∑ x, ∑ μ : Fin 4, hs2 (gg μ x)) := by positivity
  refine ⟨hfr.1.trans ?_, fun b κ => (hfr.2 b κ).trans ?_⟩
  · have h1 : (T.L : ℝ) ^ (T.toDomSeq).sc y * Real.exp (2 * δ) * Real.exp (-(δ * T.dF y y'')) * Hw ≤
        (T.L : ℝ) ^ (T.toDomSeq).sc y * Real.exp (2 * δ) *
          (Real.exp (δ * (T.L + 2)) * Real.exp (-(δ * T.dF y y'))) * Hw := by gcongr
    exact mul_le_mul h1 hM hM0 (by positivity)
  · have h1 : 12 * T.L * (Real.exp (2 * δ) * Real.exp (-(δ * T.dF y y'')) * Hw) ≤
        12 * T.L * (Real.exp (2 * δ) * (Real.exp (δ * (T.L + 2)) * Real.exp (-(δ * T.dF y y'))) * Hw) := by
      gcongr
    exact mul_le_mul h1 hM hM0 (by positivity)

set_option maxHeartbeats 6400000 in
/-- **The frame bounds of `G'μ`** for `μ` supported in `Δ(y') - sh`. -/
theorem fr_Gsh {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) {y y' : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq)
    (hy' : y' ∈ detB T.toDomSeq) (b' : Bool) (ν : Fin 4) {mu : Site (SequenceAverages.N0 T) → Mat}
    (hmu : ∀ x, x + sh b' ν ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → mu x = 0)
    (w : Site (SequenceAverages.N0 T) → ℝ) {Hw : ℝ} (hHw : 0 ≤ Hw)
    (hws : ∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y) y → w x = 0) (hwb : ∀ x, |w x| ≤ Hw) :
    Real.sqrt (∑ x, hs2 (hmul w (Gp' T.toDomSeq (cfgX X) W ΩD mu) x)) ≤
        (T.L : ℝ) ^ (T.toDomSeq).sc y * Real.exp (2 * δ) *
          (Real.exp (δ * (T.L + 2)) * Real.exp (-(δ * T.dF y y'))) * Hw *
          (2 * Csc T N * ((T.L : ℝ) ^ (T.toDomSeq).sc y' * (T.L : ℝ) ^ 2 * Real.sqrt (∑ x, hs2 (mu x)))) ∧
      ∀ (b : Bool) (κ : Fin 4),
        Real.sqrt (∑ x, hs2 (hmul w (Dd b (cfgX X) κ (Gp' T.toDomSeq (cfgX X) W ΩD mu)) x)) ≤
          12 * T.L * (Real.exp (2 * δ) * (Real.exp (δ * (T.L + 2)) * Real.exp (-(δ * T.dF y y'))) * Hw) *
            (2 * Csc T N * ((T.L : ℝ) ^ (T.toDomSeq).sc y' * (T.L : ℝ) ^ 2 * Real.sqrt (∑ x, hs2 (mu x)))) := by
  have hδ0 := H.hδ0
  have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
  obtain ⟨y'', hy'', hsupp, hdist, hsc⟩ : ∃ y'' ∈ detB T.toDomSeq,
      (∀ z, z + sh b' ν ∈ Blk T.toDomSeq ((T.toDomSeq).sc y') y' →
        (dinf z y'' : ℝ) < (T.L : ℝ) ^ (T.toDomSeq).sc y'') ∧
      T.dF y'' y' ≤ T.L + 2 ∧ (T.toDomSeq).sc y'' ≤ (T.toDomSeq).sc y' + 1 := by
    cases b'
    · obtain ⟨y'', hy'', hs, hd, hc⟩ := shift_ref_neg T hy' ν
      refine ⟨y'', hy'', fun z hz => hs z ?_, hd, hc⟩
      have e : z + sh (n := SequenceAverages.N0 T) false ν = z - unit _ ν := by
        simp only [sh]; simp [sub_eq_add_neg]
      rwa [e] at hz
    · obtain ⟨y'', hy'', hs, hd, hc⟩ := shift_ref T hy' ν
      exact ⟨y'', hy'', fun z hz => hs z hz, hd, hc⟩
  have hfs'' : ∀ x, (T.L : ℝ) ^ (T.toDomSeq).sc y'' ≤ (dinf x y'' : ℝ) → mu x = 0 := fun x hx => by
    by_contra hne
    have hm : x + sh b' ν ∈ Blk T.toDomSeq ((T.toDomSeq).sc y') y' := by
      by_contra hm; exact hne (hmu x hm)
    exact absurd (hsupp x hm) (not_lt.2 hx)
  have hfr := fr_tilde H hy hy'' (f := mu) (gg := 0) hfs'' (fun μ x _ => rfl) w hHw hws hwb
  simp only [map_zero, add_zero, Pi.zero_apply, hs2_zero0, Finset.sum_const_zero, Real.sqrt_zero] at hfr
  have hL1 : (1 : ℝ) ≤ T.L := by exact_mod_cast (show 1 ≤ T.L by have := T.three_le_L; omega)
  have hE : Real.exp (-(δ * T.dF y y'')) ≤ Real.exp (δ * (T.L + 2)) * Real.exp (-(δ * T.dF y y')) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := T.dF_triangle y y'' y'
    nlinarith [mul_le_mul_of_nonneg_left hdist hδ0.le]
  have hpow : (T.L : ℝ) ^ (T.toDomSeq).sc y'' * T.L ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y' * (T.L : ℝ) ^ 2 := by
    have : (T.L : ℝ) ^ (T.toDomSeq).sc y'' ≤ (T.L : ℝ) ^ ((T.toDomSeq).sc y' + 1) := pow_le_pow_right₀ hL1 hsc
    rw [pow_succ] at this
    nlinarith
  have hS := Real.sqrt_nonneg (∑ x, hs2 (mu x))
  have hM : 2 * Csc T N * ((T.L : ℝ) ^ (T.toDomSeq).sc y'' * T.L * Real.sqrt (∑ x, hs2 (mu x))) ≤
      2 * Csc T N * ((T.L : ℝ) ^ (T.toDomSeq).sc y' * (T.L : ℝ) ^ 2 * Real.sqrt (∑ x, hs2 (mu x))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hS) (by positivity)
  have hM0 : 0 ≤ 2 * Csc T N * ((T.L : ℝ) ^ (T.toDomSeq).sc y'' * T.L * Real.sqrt (∑ x, hs2 (mu x))) := by
    positivity
  refine ⟨hfr.1.trans ?_, fun b κ => (hfr.2 b κ).trans ?_⟩
  · have h1 : (T.L : ℝ) ^ (T.toDomSeq).sc y * Real.exp (2 * δ) * Real.exp (-(δ * T.dF y y'')) * Hw ≤
        (T.L : ℝ) ^ (T.toDomSeq).sc y * Real.exp (2 * δ) *
          (Real.exp (δ * (T.L + 2)) * Real.exp (-(δ * T.dF y y'))) * Hw := by gcongr
    exact mul_le_mul h1 hM hM0 (by positivity)
  · have h1 : 12 * T.L * (Real.exp (2 * δ) * Real.exp (-(δ * T.dF y y'')) * Hw) ≤
        12 * T.L * (Real.exp (2 * δ) * (Real.exp (δ * (T.L + 2)) * Real.exp (-(δ * T.dF y y'))) * Hw) := by
      gcongr
    exact mul_le_mul h1 hM hM0 (by positivity)

/-- **`‖(∂_𝒟h)T_𝒟λ‖₂ ≤ 2m₁‖λ‖₂`**, either kind. -/
lemma l2_Tsh {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) (h : Site (SequenceAverages.N0 T) → ℝ) {m1 : ℝ}
    (hm1 : ∀ μ z, |h (z + unit _ μ) - h z| ≤ m1 ∧ |h (z - unit _ μ) - h z| ≤ m1) (b : Bool) (ν : Fin 4)
    (lam : Site (SequenceAverages.N0 T) → Mat) :
    Real.sqrt (∑ x, hs2 (hmul (fun x => h (x + sh b ν) - h x) (Tsh b (cfgX X) ν lam) x)) ≤
      2 * m1 * Real.sqrt (∑ x, hs2 (lam x)) := by
  cases b
  · have := l2_shift_src_neg H h ν (fun z => (hm1 ν z).1) lam
    have e2 : ∀ x, hmul (fun x => h (x + sh false ν) - h x) (Tsh false (cfgX X) ν lam) x =
        (((h (x - unit _ ν) - h x : ℝ)) : ℂ) • Ad ((cfgX X).val ⟨x, ν, false⟩) (lam (x - unit _ ν)) := fun x => by
      have e : x + sh (n := SequenceAverages.N0 T) false ν = x - unit _ ν := by
        simp only [sh]; simp [sub_eq_add_neg]
      simp only [hmul, Tsh, e, Bool.false_eq_true, ite_false]
    simp only [e2]
    exact this
  · have := l2_shift_src H h ν (fun z => (hm1 ν z).1) lam
    have e2 : ∀ x, hmul (fun x => h (x + sh true ν) - h x) (Tsh true (cfgX X) ν lam) x =
        (((h (x + unit _ ν) - h x : ℝ)) : ℂ) • Ad (cfgX X ν x) (lam (x + unit _ ν)) := fun x => by
      have e : x + sh (n := SequenceAverages.N0 T) true ν = x + unit _ ν := by simp only [sh]; simp
      simp only [hmul, Tsh, e, ite_true]
    simp only [e2]
    exact this

set_option maxHeartbeats 6400000 in
/-- **`lem:walk-units`(iv), `‖g𝒟Fλ‖₂`**, in the frame, either kind. -/
theorem L2_DF {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) (h : Site (SequenceAverages.N0 T) → ℝ) (hh1 : ∀ z, |h z| ≤ 1) {m1 : ℝ}
    (hm1 : ∀ μ z, |h (z + unit _ μ) - h z| ≤ m1 ∧ |h (z - unit _ μ) - h z| ≤ m1) (b : Bool) (κ : Fin 4)
    {y y' : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq) (hy' : y' ∈ detB T.toDomSeq)
    (g : Site (SequenceAverages.N0 T) → ℝ) {Gg : ℝ} (hGg : 0 ≤ Gg)
    (hgs : ∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y) y → g x = 0) (hgb : ∀ x, |g x| ≤ Gg)
    {lam : Site (SequenceAverages.N0 T) → Mat}
    (hsupp : ∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → lam x' = 0) :
    Real.sqrt (∑ x, hs2 (hmul g (Dd b (cfgX X) κ (FL T (cfgX X) W ΩD h lam)) x)) ≤
      (12 * T.L + m1 * (T.L : ℝ) ^ (T.toDomSeq).sc y) *
        (Real.exp (2 * δ) * Real.exp (-(δ * T.dF y y')) * Gg) *
        (Csc T N * Real.exp (2 * δ) * ((T.L : ℝ) ^ (T.toDomSeq).sc y' * Real.sqrt (∑ x, hs2 (lam x)))) := by
  have hs' : ∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → hmul h lam x' = 0 := fun x' hx' => by
    simp only [hmul, hsupp x' hx', smul_zero]
  have hm10 : 0 ≤ m1 := (abs_nonneg _).trans (hm1 0 y).1
  have hδ0 := H.hδ0
  set U := cfgX X
  set u := Gp' T.toDomSeq U W ΩD (hmul h lam) with hu
  set s : Site (SequenceAverages.N0 T) := sh b κ
  set w1 : Site (SequenceAverages.N0 T) → ℝ := fun x => g x * h (x + s)
  set w2 : Site (SequenceAverages.N0 T) → ℝ := fun x => g x * (h (x + s) - h x)
  have hsplit : hmul g (Dd b U κ (FL T U W ΩD h lam)) = hmul w1 (Dd b U κ u) + hmul w2 u := by
    rw [FL_apply, ← hu]
    funext x
    simp only [Pi.add_apply, Dd_hmul, hmul, w1, w2]
    push_cast
    module
  rw [hsplit]
  have hw1 : ∀ x, |w1 x| ≤ Gg := fun x => by
    simp only [w1]; rw [abs_mul]
    nlinarith [hgb x, hh1 (x + s), abs_nonneg (g x), abs_nonneg (h (x + s))]
  have hw2 : ∀ x, |w2 x| ≤ Gg * m1 := fun x => by
    simp only [w2]; rw [abs_mul]
    exact mul_le_mul (hgb x) (hm1_sh h hm1 b κ x) (abs_nonneg _) hGg
  have b1 := fr_grad H hy hy' hs' w1 hGg (fun x hx => by simp only [w1]; rw [hgs x hx, zero_mul]) hw1 b κ
  have b2 := fr_vals H hy hy' hs' w2 (mul_nonneg hGg hm10)
    (fun x hx => by simp only [w2]; rw [hgs x hx, zero_mul]) hw2
  refine (SFBounds.l2_tri T _ _).trans ?_
  have hsrc := l2_hmul_le h hh1 lam
  have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
  have he2 := Real.exp_pos (2 * δ)
  have hE := Real.exp_pos (-(δ * T.dF y y'))
  have haj' : (0 : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y' := by positivity
  have hP : Csc T N * Real.exp (2 * δ) * ((T.L : ℝ) ^ (T.toDomSeq).sc y' *
      Real.sqrt (∑ x, hs2 (hmul h lam x))) ≤
      Csc T N * Real.exp (2 * δ) * ((T.L : ℝ) ^ (T.toDomSeq).sc y' * Real.sqrt (∑ x, hs2 (lam x))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsrc haj') (mul_nonneg hCs he2.le)
  have c1 := mul_le_mul_of_nonneg_left hP (by positivity :
    (0 : ℝ) ≤ 12 * T.L * (Real.exp (2 * δ) * Real.exp (-(δ * T.dF y y')) * Gg))
  have c2 := mul_le_mul_of_nonneg_left hP (by positivity :
    (0 : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y * Real.exp (2 * δ) * Real.exp (-(δ * T.dF y y')) * (Gg * m1))
  calc _ ≤ _ := add_le_add b1 b2
    _ ≤ _ := add_le_add c1 c2
    _ = _ := by ring

set_option maxHeartbeats 12800000 in
/-- **`lem:walk-units`(iv), `‖g𝒟F𝒟'λ‖₂`**, in the frame, differences of either kinds. -/
theorem L2_DFD {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) (h : Site (SequenceAverages.N0 T) → ℝ) (hh1 : ∀ z, |h z| ≤ 1) {m1 : ℝ}
    (hm1 : ∀ μ z, |h (z + unit _ μ) - h z| ≤ m1 ∧ |h (z - unit _ μ) - h z| ≤ m1)
    (b : Bool) (κ : Fin 4) (b' : Bool) (ν : Fin 4)
    {y y' : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq) (hy' : y' ∈ detB T.toDomSeq)
    (g : Site (SequenceAverages.N0 T) → ℝ) {Gg : ℝ} (hGg : 0 ≤ Gg)
    (hgs : ∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y) y → g x = 0) (hgb : ∀ x, |g x| ≤ Gg)
    {lam : Site (SequenceAverages.N0 T) → Mat}
    (hsupp : ∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → lam x' = 0) :
    Real.sqrt (∑ x, hs2 (hmul g (Dd b (cfgX X) κ (FL T (cfgX X) W ΩD h (Dd b' (cfgX X) ν lam))) x)) ≤
      Gg * (Real.exp (2 * δ) * (Real.exp (δ * (T.L + 2)) * Real.exp (-(δ * T.dF y y')))) *
        ((12 * T.L + m1 * (T.L : ℝ) ^ (T.toDomSeq).sc y) *
          (4 * Csc T N * (1 + m1 * (T.L : ℝ) ^ 2 * (T.L : ℝ) ^ (T.toDomSeq).sc y'))) *
        Real.sqrt (∑ x, hs2 (lam x)) := by
  have hm10 : 0 ≤ m1 := (abs_nonneg _).trans (hm1 0 y).1
  have hδ0 := H.hδ0
  have hAd0 : ∀ (W' : (Matrix (Fin N) (Fin N) ℂ)ˣ), Ad W' (0 : Mat) = 0 := fun W' => by
    simpa using Ad_smul W' (0 : ℂ) (0 : Mat)
  set U := cfgX X
  set s : Site (SequenceAverages.N0 T) := sh b κ
  set f1 := hmul h lam with hf1
  set mu := hmul (fun x => h (x + sh b' ν) - h x) (Tsh b' U ν lam) with hmu
  have e1 : hmul h (Dd b' U ν lam) = Dd b' U ν f1 - mu := hmul_Dd b' U ν h lam
  set V1 := Gp' T.toDomSeq U W ΩD (Dd b' U ν f1)
  set V2 := Gp' T.toDomSeq U W ΩD mu
  have hFL : FL T U W ΩD h (Dd b' U ν lam) = hmul h (V1 - V2) := by
    rw [FL_apply, e1, map_sub]
  set w1 : Site (SequenceAverages.N0 T) → ℝ := fun x => g x * h (x + s)
  set w2 : Site (SequenceAverages.N0 T) → ℝ := fun x => g x * (h (x + s) - h x)
  have hsplit : hmul g (Dd b U κ (FL T U W ΩD h (Dd b' U ν lam))) =
      hmul w1 (Dd b U κ V1) - hmul w1 (Dd b U κ V2) + hmul w2 V1 - hmul w2 V2 := by
    rw [hFL]
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, Dd_hmul, Dd_sub, hmul, w1, w2]
    push_cast
    module
  rw [hsplit]
  -- supports and weights
  have hf1s : ∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → f1 x = 0 := fun x hx => by
    simp only [f1, hmul, hsupp x hx, smul_zero]
  have hmus : ∀ x, x + sh b' ν ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → mu x = 0 := fun x hx => by
    simp only [mu, hmul]
    cases b'
    · have e : x + sh (n := SequenceAverages.N0 T) false ν = x - unit _ ν := by
        simp only [sh]; simp [sub_eq_add_neg]
      rw [e] at hx
      simp only [Tsh, Bool.false_eq_true, ite_false, hsupp _ hx, hAd0, smul_zero]
    · have e : x + sh (n := SequenceAverages.N0 T) true ν = x + unit _ ν := by simp only [sh]; simp
      rw [e] at hx
      simp only [Tsh, ite_true, hsupp _ hx, hAd0, smul_zero]
  have hw1 : ∀ x, |w1 x| ≤ Gg := fun x => by
    simp only [w1]; rw [abs_mul]
    nlinarith [hgb x, hh1 (x + s), abs_nonneg (g x), abs_nonneg (h (x + s))]
  have hw2 : ∀ x, |w2 x| ≤ Gg * m1 := fun x => by
    simp only [w2]; rw [abs_mul]
    exact mul_le_mul (hgb x) (hm1_sh h hm1 b κ x) (abs_nonneg _) hGg
  have hw1s : ∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y) y → w1 x = 0 := fun x hx => by
    simp only [w1]; rw [hgs x hx, zero_mul]
  have hw2s : ∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y) y → w2 x = 0 := fun x hx => by
    simp only [w2]; rw [hgs x hx, zero_mul]
  have bA := (fr_GD H hy hy' hf1s w1 hGg hw1s hw1 b' ν).2 b κ
  have bB := (fr_Gsh H hy hy' b' ν hmus w1 hGg hw1s hw1).2 b κ
  have bC := (fr_GD H hy hy' hf1s w2 (mul_nonneg hGg hm10) hw2s hw2 b' ν).1
  have bD := (fr_Gsh H hy hy' b' ν hmus w2 (mul_nonneg hGg hm10) hw2s hw2).1
  -- the triangle inequality
  have t1 := l2_sub_le T (hmul w1 (Dd b U κ V1) - hmul w1 (Dd b U κ V2) + hmul w2 V1) (hmul w2 V2)
  have t2 := SFBounds.l2_tri T (hmul w1 (Dd b U κ V1) - hmul w1 (Dd b U κ V2)) (hmul w2 V1)
  have t3 := l2_sub_le T (hmul w1 (Dd b U κ V1)) (hmul w1 (Dd b U κ V2))
  refine (t1.trans (add_le_add (t2.trans (add_le_add t3 le_rfl)) le_rfl)).trans ?_
  -- the sources
  have hsrc : Real.sqrt (∑ x, hs2 (f1 x)) ≤ Real.sqrt (∑ x, hs2 (lam x)) := l2_hmul_le h hh1 lam
  have hmun : Real.sqrt (∑ x, hs2 (mu x)) ≤ 2 * m1 * Real.sqrt (∑ x, hs2 (lam x)) := l2_Tsh H h hm1 b' ν lam
  set nl := Real.sqrt (∑ x, hs2 (lam x))
  set nf := Real.sqrt (∑ x, hs2 (f1 x))
  set nm := Real.sqrt (∑ x, hs2 (mu x))
  have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
  have he2 := Real.exp_pos (2 * δ)
  have hE := Real.exp_pos (-(δ * T.dF y y'))
  have heL := Real.exp_pos (δ * (T.L + 2))
  have hL : (0 : ℝ) ≤ T.L := by positivity
  have haj : (0 : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y := by positivity
  have haj' : (0 : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y' := by positivity
  have hnl : 0 ≤ nl := Real.sqrt_nonneg _
  have c4f : 4 * Csc T N * nf ≤ 4 * Csc T N * nl := mul_le_mul_of_nonneg_left hsrc (by positivity)
  have c2m : 2 * Csc T N * ((T.L : ℝ) ^ (T.toDomSeq).sc y' * (T.L : ℝ) ^ 2 * nm) ≤
      2 * Csc T N * ((T.L : ℝ) ^ (T.toDomSeq).sc y' * (T.L : ℝ) ^ 2 * (2 * m1 * nl)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmun (by positivity)) (by positivity)
  have hA : 0 ≤ Real.exp (2 * δ) * (Real.exp (δ * (T.L + 2)) * Real.exp (-(δ * T.dF y y'))) := by positivity
  have cA := mul_le_mul_of_nonneg_left c4f (by positivity : (0 : ℝ) ≤ 12 * T.L *
    (Real.exp (2 * δ) * (Real.exp (δ * (T.L + 2)) * Real.exp (-(δ * T.dF y y'))) * Gg))
  have cB := mul_le_mul_of_nonneg_left c2m (by positivity : (0 : ℝ) ≤ 12 * T.L *
    (Real.exp (2 * δ) * (Real.exp (δ * (T.L + 2)) * Real.exp (-(δ * T.dF y y'))) * Gg))
  have cC := mul_le_mul_of_nonneg_left c4f (by positivity : (0 : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y *
    Real.exp (2 * δ) * (Real.exp (δ * (T.L + 2)) * Real.exp (-(δ * T.dF y y'))) * (Gg * m1))
  have cD := mul_le_mul_of_nonneg_left c2m (by positivity : (0 : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y *
    Real.exp (2 * δ) * (Real.exp (δ * (T.L + 2)) * Real.exp (-(δ * T.dF y y'))) * (Gg * m1))
  calc _ ≤ _ := add_le_add (add_le_add (add_le_add bA bB) bC) bD
    _ ≤ _ := add_le_add (add_le_add (add_le_add cA cB) cC) cD
    _ = _ := by ring

end Frame

end WalkLocal
end CoreLean

end
