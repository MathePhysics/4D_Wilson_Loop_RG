module

public import CoreLean.RemSumLocal
public import CoreLean.RemEgT2
public import CoreLean.RemCubeLift

@[expose] public section

/-! # `lem:remainder-local`(i): `𝐏^{(n)}(g; A) = Σ_Y(𝐕_g(Y; A) + 𝐕_J(Y; A))`

The proof of `lem:remainder-local`(i), from the expansions of the cubes. For every cube `□ ∈ K` with the centre `Y_c(□)`,
the cells `σ₀(□)` of its parameters (disjoint from the centre, in the universe `𝒰` of the cells), and the function
`F_□(A, s) = Φ_□(ℋ_n(s; 𝔟(A)))` of the parameters, the terms `t(□, σ) = liftT` of the terms of
`eq:parameter-expansion` (`eq:parameter-localisation`: `F_□(A, 1) = Σ_{σ'}f_{σ'}`). If the terms are holomorphic in `A`
at `0`, `−g⁻²(Σ_□F_□(A, 1) + Σ_yG_y(A) − c₀)` is a function `E_f` (`E_g` up to the constant) which is twice
differentiable at `0` and equals `Ẽ = −½g⁻²uQuad + g⁻²gBracket` on the `𝔤^c`-valued forms of the ball, and the Jacobian
terms sum to `E_J`, then
`𝐏^{(n)}(g; A) = Σ_{Y ⊆ 𝒰}(𝐕_g(Y; A) + 𝐕_J(Y; A))` (`sum_local_terms`).
* `cubeT`, `remainder_local_i_core`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal ParamExp

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The term `t(□, σ)`** of a cube: the term of `eq:parameter-expansion` of the lift of `σ` to the cells of the
parameters, if `σ ⊆ σ₀(□)` and the lift satisfies `P` (all its cells joined to the centre), and `0` otherwise. -/
def cubeT {β : Type*} [DecidableEq β] {W : Type*} (σ₀ : Finset β) (P : Finset σ₀ → Prop) [DecidablePred P]
    (l : List σ₀) (F : W → (σ₀ → ℂ) → ℂ) (σ : Finset β) (A : W) : ℂ :=
  liftT σ₀ P (fun σ' => term l σ' (F A) 0) σ

/-- **`lem:remainder-local`(i) from the expansions of the cubes.** -/
theorem remainder_local_i_core (hG : G.LieInput) (S : SeqDom) (n m₁ : ℕ) (hm : m₁ ≤ S.mM)
    {Ω : Set (Tor (ellT (oldSeq (reblockOf S m₁ hm) n).L (oldSeq (reblockOf S m₁ hm) n).mT))} {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData (S := oldSeq (reblockOf S m₁ hm) n) hG U α₀ a₄ B_H C₆ Ω)
    (hh : 1 ≤ hS S) (hmT : 1 ≤ S.mT) (hj : n < S.k) (hrM : 0 < rM)
    (hW : AnalyticAt ℂ (Wfun hG d) 0 ∧ RetainedPotentialCubic (Wfun hG d))
    (hgood : ∀ y : Site (nn (hS S) S.mT S.k (n + 1)), levelPoint S (n + 1) y ∈ S.Γ (n + 1) →
      GoodAt σ.Vref (up (hS S) S.mT S.k n y) (hS S))
    (g : ℝ) (r : ℝ)
    -- the cells, the cubes and their expansions
    {β κ π ρ : Type*} [DecidableEq β] (𝒰 : Finset β) (K : Finset κ) (Yc : κ → Finset β) (hYc : ∀ k ∈ K, Yc k ⊆ 𝒰)
    (σ₀ : κ → Finset β) (hσ₀ : ∀ k ∈ K, σ₀ k ⊆ 𝒰) (hdis : ∀ k ∈ K, Disjoint (σ₀ k) (Yc k))
    (P : ∀ k, Finset (σ₀ k) → Prop) [∀ k, DecidablePred (P k)] (l : ∀ k, List (σ₀ k))
    (F : ∀ k, Form1 N (nn (hS S) S.mT S.k n) → (σ₀ k → ℂ) → ℂ)
    (hexp : ∀ k ∈ K, ∀ A : Form1 N (nn (hS S) S.mT S.k n), A ∈ lieForms hG → ‖A‖ < r →
      F k A (fun _ => 1) = ∑ σ' ∈ Finset.univ.filter (P k), term (l k) σ' (F k A) 0)
    (hholo : ∀ k σ', AnalyticAt ℂ (fun A => term (l k) σ' (F k A) 0) 0)
    -- the gauge-fixing terms and the Jacobian terms
    (Py : Finset π) (Yy : π → Finset β) (hYy : ∀ y ∈ Py, Yy y ⊆ 𝒰)
    (Gy : π → Form1 N (nn (hS S) S.mT S.k n) → ℂ) (hGa : ∀ y, AnalyticAt ℂ (Gy y) 0)
    (R : Finset ρ) (Yr : ρ → Finset β) (hYr : ∀ r ∈ R, Yr r ⊆ 𝒰) (Jr : ρ → Form1 N (nn (hS S) S.mT S.k n) → ℂ)
    -- `E_g` at the `𝔤^c`-valued `A` in the ball: a function `E_f`, twice differentiable at `0`, which the sums of the
    -- cube terms and the gauge terms give, and which is `Ẽ = −½g⁻²uQuad + g⁻²gBracket` there
    (c₀ : ℂ) (hr : 0 < r) (Ef : Form1 N (nn (hS S) S.mT S.k n) → ℂ) (hEgC : ContDiffAt ℂ 2 Ef 0)
    (hone : ∀ A : Form1 N (nn (hS S) S.mT S.k n), A ∈ lieForms hG → ‖A‖ < r →
      -((g : ℂ) ^ 2)⁻¹ * ((∑ k ∈ K, F k A (fun _ => 1)) + (∑ y ∈ Py, Gy y A) - c₀) = Ef A)
    (hEt : ∀ A : Form1 N (nn (hS S) S.mT S.k n), A ∈ lieForms hG → ‖A‖ < r →
      Ef A = -(1 / 2) * ((g : ℂ) ^ 2)⁻¹ * uQuad hG S n Ω σ U (σ.Cmap ((g : ℂ) • A)) +
        ((g : ℂ) ^ 2)⁻¹ * gBracket hG S n m₁ hm σ U d (σ.Cmap ((g : ℂ) • A)))
    (A : Form1 N (nn (hS S) S.mT S.k n)) (hA : A ∈ lieForms hG) (hAr : ‖A‖ < r)
    (hJ : ∑ q ∈ R, Jr q A = (∑ c ∈ σ.cset, Jc σ hG (σ.Cmap ((g : ℂ) • A)) c) +
        ∑ b ∈ σ.bset, Complex.log (detC hG ((σ.Cmap ((g : ℂ) • A) -
          σ.hmap (Dset σ (a7 (hS S) rM) (σ.Cmap ((g : ℂ) • A)))) b.1 b.2))) :
    fluctRemainder hG S n m₁ hm σ U d g A =
      ∑ Y ∈ 𝒰.powerset, (Vg (g : ℂ) K Yc (fun k => cubeT (σ₀ k) (P k) (l k) (F k)) Py Yy Gy Y A +
        VJ R Yr Jr Y A) := by
  classical
  set t : κ → Finset β → Form1 N (nn (hS S) S.mT S.k n) → ℂ := fun k => cubeT (σ₀ k) (P k) (l k) (F k)
  have ht : ∀ k σ', AnalyticAt ℂ (t k σ') 0 := fun k τ => by
    show AnalyticAt ℂ (fun A => liftT (σ₀ k) (P k) (fun σ' => term (l k) σ' (F k A) 0) τ) 0
    unfold liftT
    split_ifs
    · exact hholo k _
    · exact analyticAt_const
  -- the cube sums
  have hcube : ∀ k ∈ K, ∀ A : Form1 N (nn (hS S) S.mT S.k n), A ∈ lieForms hG → ‖A‖ < r →
      ∑ τ ∈ 𝒰.powerset.filter (fun τ => Disjoint τ (Yc k)), t k τ A = F k A (fun _ => 1) := fun k hk A hA hAr => by
    rw [hexp k hk A hA hAr]
    exact sum_liftF 𝒰 (Yc k) (σ₀ k) (hσ₀ k hk) (hdis k hk) (P k) (fun σ' => term (l k) σ' (F k A) 0)
  set Eg : Form1 N (nn (hS S) S.mT S.k n) → ℂ := fun A => -((g : ℂ) ^ 2)⁻¹ *
    ((∑ k ∈ K, ∑ τ ∈ 𝒰.powerset.filter (fun τ => Disjoint τ (Yc k)), t k τ A) + (∑ y ∈ Py, Gy y A) - c₀)
  -- `E_g = E_f` on the `𝔤^c`-valued forms in the ball
  have hEgEq : ∀ A : Form1 N (nn (hS S) S.mT S.k n), A ∈ lieForms hG → ‖A‖ < r → Eg A = Ef A := fun A hA hAr => by
    show -((g : ℂ) ^ 2)⁻¹ * ((∑ k ∈ K, ∑ τ ∈ 𝒰.powerset.filter (fun τ => Disjoint τ (Yc k)), t k τ A) +
      (∑ y ∈ Py, Gy y A) - c₀) = _
    rw [Finset.sum_congr rfl fun k hk => hcube k hk A hA hAr, hone A hA hAr]
  have hEgA : AnalyticAt ℂ Eg 0 :=
    analyticAt_const.mul (((Finset.analyticAt_fun_sum _ fun k _ => Finset.analyticAt_fun_sum _ fun τ _ =>
      ht k τ).add (Finset.analyticAt_fun_sum _ fun y _ => hGa y)).sub analyticAt_const)
  -- `T₂E_g = T₂E_f` at `A`
  set ι := (lieForms (n := nn (hS S) S.mT S.k n) hG).subtypeL
  have hnear : ∀ᶠ w : ↥(lieForms (n := nn (hS S) S.mT S.k n) hG) in 𝓝 0, Eg (ι w) = Ef (ι w) := by
    filter_upwards [ball_mem_nhds (0 : ↥(lieForms (n := nn (hS S) S.mT S.k n) hG)) hr] with w hw
    rw [mem_ball_zero_iff] at hw
    exact hEgEq (ι w) w.2 hw
  have hT2 : T2 Eg (ι ⟨A, hA⟩) = T2 Ef (ι ⟨A, hA⟩) :=
    T2_congr_on_range ι hEgA.contDiffAt hEgC hnear ⟨A, hA⟩
  have hι : (ι ⟨A, hA⟩ : Form1 N _) = A := rfl
  rw [hι] at hT2
  have hloc : ∀ᶠ w : ↥(lieForms (n := nn (hS S) S.mT S.k n) hG) in 𝓝 0,
      Ef (w : Form1 N _) = -(1 / 2) * ((g : ℂ) ^ 2)⁻¹ *
        uQuad hG S n Ω σ U (σ.Cmap ((g : ℂ) • (w : Form1 N _))) +
        ((g : ℂ) ^ 2)⁻¹ * gBracket hG S n m₁ hm σ U d (σ.Cmap ((g : ℂ) • (w : Form1 N _))) := by
    filter_upwards [ball_mem_nhds (0 : ↥(lieForms (n := nn (hS S) S.mT S.k n) hG)) hr] with w hw
    rw [mem_ball_zero_iff] at hw
    exact hEt w w.2 hw
  have hsub := EgF_sub_T2 hG S n m₁ hm σ U d hh hmT hj hrM hW hgood g Ef hEgC hloc A hA (hEt A hA hAr)
  have hT : Eg A - T2 Eg A = ((g : ℂ) ^ 2)⁻¹ * gBracket hG S n m₁ hm σ U d (σ.Cmap ((g : ℂ) • A)) := by
    rw [hT2, hEgEq A hA hAr]
    exact hsub
  exact sum_local_terms 𝒰 (g : ℂ) K Yc t Py Yy Gy R Yr Jr hYc hYy hYr ht hGa Eg
    (fun A => (∑ c ∈ σ.cset, Jc σ hG (σ.Cmap ((g : ℂ) • A)) c) +
      ∑ b ∈ σ.bset, Complex.log (detC hG ((σ.Cmap ((g : ℂ) • A) -
        σ.hmap (Dset σ (a7 (hS S) rM) (σ.Cmap ((g : ℂ) • A)))) b.1 b.2)))
    (fun A => gBracket hG S n m₁ hm σ U d (σ.Cmap ((g : ℂ) • A))) (fluctRemainder hG S n m₁ hm σ U d g) c₀
    (fun A => rfl) A hJ hT (fluctRemainder_eq_bracket hG S n m₁ hm σ U d g A)

end RetainedUnit
end CoreLean
