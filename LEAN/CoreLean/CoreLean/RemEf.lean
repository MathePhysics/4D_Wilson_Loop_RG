module

public import CoreLean.NearDerivChart
public import CoreLean.RemEgReal
public import CoreLean.RemBracketHolo
public import CoreLean.RemRealForms

@[expose] public section

/-! # `E_g` with the rows projected onto `𝔤^c`

The function `E_f` of `remainder_local_i_core`: `E_g` with the constraint field `𝔟 = ΛB'(A)` replaced by its projection
onto the `𝔤^c`-valued rows, `E_f(A) = −g⁻²(A(e^{ia₀ℋ(P𝔟)}U) − A(U) + 𝐆(B'))`. The critical solution is holomorphic at
the `𝔤^c`-valued data of its chart (`RetainedCriticalSolutionsAnalytic`), so `E_f` is holomorphic at `0` in all
directions; where `𝔟` is `𝔤^c`-valued (at the `𝔤`-valued `A`, `Bprime_mem_lie`), `E_f = E_g`.
* `rowsProj`, `rowsProj_of_mem`, `rowsProj_mem`, `EfF`, `EfF_eq_EgF`, `EfF_analyticAt`, `Et_analyticAt`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The projection of the rows onto the `𝔤^c`-valued rows**, row by row. -/
def rowsProj (hG : G.LieInput) {ι : Type*} : (ι → Mat) →L[ℂ] (ι → Mat) :=
  ContinuousLinearMap.pi fun c => (G.lieCSubmodule hG).subtypeL.comp
    ((RetainedSmallField.lieCProj hG).comp (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => Mat) c))

lemma rowsProj_apply (hG : G.LieInput) {ι : Type*} (b : ι → Mat) (c : ι) :
    rowsProj hG b c = ((RetainedSmallField.lieCProj hG (b c) : G.lieCSubmodule hG) : Mat) := rfl

lemma rowsProj_of_mem (hG : G.LieInput) {ι : Type*} {b : ι → Mat} (hb : ∀ c, b c ∈ G.lieC) : rowsProj hG b = b := by
  funext c
  rw [rowsProj_apply]
  exact RetainedSmallField.lieCProj_coe hG (hb c)

lemma rowsProj_mem (hG : G.LieInput) {ι : Type*} (b : ι → Mat) (c : ι) : rowsProj hG b c ∈ G.lieC := by
  rw [rowsProj_apply]
  exact (RetainedSmallField.lieCProj hG (b c)).2

/-- **`E_f(A) = −g⁻²(A(e^{ia₀ℋ(P𝔟)}U) − A(U) + 𝐆(B'))`**, `𝔟 = ΛB'`, `P` the projection onto the `𝔤^c`-valued rows. -/
def EfF (hG : G.LieInput) (S : SeqDom) (n m₁ : ℕ) (hm : m₁ ≤ S.mM)
    {Ω : Set (Tor (ellT (oldSeq (reblockOf S m₁ hm) n).L (oldSeq (reblockOf S m₁ hm) n).mT))} {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData (S := oldSeq (reblockOf S m₁ hm) n) hG U α₀ a₄ B_H C₆ Ω)
    (g : ℝ) (A : Form1 N (nn (hS S) S.mT S.k n)) : ℂ :=
  let B := σ.Cmap ((g : ℂ) • A)
  let B' := B - σ.hmap (Dset σ (a7 (hS S) rM) B)
  (-((g : ℂ) ^ 2)⁻¹) * (action (AverageHolo.moveC U (aC (oldSeq S n) •
      retainedCriticalSolution d (rowsProj (ι := retainedLayerBonds (oldSeq S n) Ω) hG
        (constraintRowL S n B')))) - action U + gaugeFix S n σ.Vref B')

/-- **`E_f = E_g` where the constraint field is `𝔤^c`-valued.** -/
theorem EfF_eq_EgF (hG : G.LieInput) (S : SeqDom) (n m₁ : ℕ) (hm : m₁ ≤ S.mM)
    {Ω : Set (Tor (ellT (oldSeq (reblockOf S m₁ hm) n).L (oldSeq (reblockOf S m₁ hm) n).mT))} {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData (S := oldSeq (reblockOf S m₁ hm) n) hG U α₀ a₄ B_H C₆ Ω)
    (g : ℝ) (A : Form1 N (nn (hS S) S.mT S.k n))
    (hb : ∀ c, constraintRowL S n (ΩD := Ω) (σ.Cmap ((g : ℂ) • A) -
      σ.hmap (Dset σ (a7 (hS S) rM) (σ.Cmap ((g : ℂ) • A)))) c ∈ G.lieC) :
    EfF hG S n m₁ hm σ U d g A = EgF hG S n m₁ hm σ U d g A := by
  unfold EfF EgF
  dsimp only
  rw [rowsProj_of_mem (ι := retainedLayerBonds (oldSeq S n) Ω) hG hb]


open Classical in
/-- **`E_f` is holomorphic at `0`**, where the critical solution is holomorphic at the `𝔤^c`-valued data of its chart
and the transports of `V^{ref}` from the blocks of `Γ_{n+1}` are good. -/
theorem EfF_analyticAt (hG : G.LieInput) (S : SeqDom) (n m₁ : ℕ) (hm : m₁ ≤ S.mM)
    {Ω : Set (Tor (ellT (oldSeq (reblockOf S m₁ hm) n).L (oldSeq (reblockOf S m₁ hm) n).mT))} {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData (S := oldSeq (reblockOf S m₁ hm) n) hG U α₀ a₄ B_H C₆ Ω)
    (hh : 1 ≤ hS S) (hmT : 1 ≤ S.mT) (hj : n < S.k) (hrM : 0 < rM)
    (hcrit : AnalyticAt ℂ (retainedCriticalSolution d) 0)
    (hgood : ∀ y : Site (nn (hS S) S.mT S.k (n + 1)), levelPoint S (n + 1) y ∈ S.Γ (n + 1) →
      GoodAt σ.Vref (up (hS S) S.mT S.k n y) (hS S)) (g : ℝ) :
    AnalyticAt ℂ (EfF hG S n m₁ hm σ U d g) 0 := by
  set L : Form1 N (nn (hS S) S.mT S.k n) →L[ℂ] Form1 N (nn (hS S) S.mT S.k n) :=
    (LinearMap.toContinuousLinearMap (CmapL σ)).comp ((g : ℂ) • ContinuousLinearMap.id ℂ _)
  have hL : ∀ A, L A = σ.Cmap ((g : ℂ) • A) := fun A => rfl
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : Form1 N (nn (hS S) S.mT S.k n) → Form1 N (nn (hS S) S.mT S.k n),
      Φ = fun A => σ.Cmap ((g : ℂ) • A) - σ.hmap (Dset σ (a7 (hS S) rM) (σ.Cmap ((g : ℂ) • A))) := ⟨_, rfl⟩
  have hDa : AnalyticAt ℂ (fun B => σ.hmap (Dset σ (a7 (hS S) rM) B)) (L 0) := by
    rw [map_zero]; exact hD_analyticOn σ hh hmT hj hrM 0 (mem_ball_self (a7_pos hrM))
  have hΦa : AnalyticAt ℂ Φ 0 := by
    have h1 : AnalyticAt ℂ (fun A => σ.hmap (Dset σ (a7 (hS S) rM) (L A))) 0 :=
      AnalyticAt.comp (g := fun B => σ.hmap (Dset σ (a7 (hS S) rM) B)) (f := L) hDa (L.analyticAt 0)
    rw [hΦdef]
    exact (L.analyticAt 0).sub h1
  have hΦ0 : Φ 0 = 0 := by
    rw [hΦdef]
    simp only [smul_zero]
    rw [show σ.Cmap 0 = 0 from map_zero (CmapL σ), (hD_order_two σ hh hmT hj hrM).1, sub_zero]
  set Λ' : Form1 N (nn (hS S) S.mT S.k n) →L[ℂ]
      (retainedLayerBonds (oldSeq (reblockOf S m₁ hm) n) Ω → Matrix (Fin N) (Fin N) ℂ) :=
    (rowsProj (ι := retainedLayerBonds (oldSeq S n) Ω) hG).comp (constraintRowL S n)
  have hX : AnalyticAt ℂ (fun A => retainedCriticalSolution d (Λ' (Φ A))) 0 :=
    AnalyticAt.comp_of_eq (g := retainedCriticalSolution d) (f := fun A => Λ' (Φ A)) hcrit
      ((Λ'.analyticAt _).comp hΦa) (by simp only [hΦ0, map_zero])
  obtain ⟨Xf, hXf⟩ : ∃ Xf : Form1 N (nn (hS S) S.mT S.k n) → Form1 N (SequenceAverages.N0 (oldSeq S n)),
      Xf = fun A => retainedCriticalSolution d (Λ' (Φ A)) := ⟨_, rfl⟩
  have hXa : AnalyticAt ℂ Xf 0 := by rw [hXf]; exact hX
  have e : EfF hG S n m₁ hm σ U d g = fun A => (-((g : ℂ) ^ 2)⁻¹) *
      (action (AverageHolo.moveC U (aC (oldSeq S n) • Xf A)) - action U + gaugeFix S n σ.Vref (Φ A)) := by
    funext A
    subst hΦdef
    subst hXf
    rfl
  rw [e]
  have hact : AnalyticAt ℂ (fun A => action (AverageHolo.moveC U (aC (oldSeq S n) • Xf A))) 0 := by
    have h := (analyticAt_action_expMul (aC (oldSeq S n)) U (Xf 0)).comp hXa
    simpa only [Function.comp_def, expMul_eq_moveC] using h
  have hgf : AnalyticAt ℂ (fun A => gaugeFix S n σ.Vref (Φ A)) 0 := by
    unfold gaugeFix
    refine Finset.analyticAt_fun_sum _ fun y hy => ?_
    have hyF := (Finset.mem_filter.1 hy).2
    refine gaugeTerm_analyticAt (fun _ => σ.Vref) Φ (p₀ := 0) _ _ (fun x => ?_) (fun x => analyticAt_const)
    have ht : AnalyticAt ℂ (fun B => ((trans (moveC σ.Vref B) (up (hS S) S.mT S.k n y) (hS S) x :
        (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) 0 :=
      trans_moveC_analyticAt (B₀ := 0) (by rw [AverageHolo.moveC_zero]; exact hgood y hyF) x
    exact AnalyticAt.comp_of_eq (g := fun B => ((trans (moveC σ.Vref B) (up (hS S) S.mT S.k n y) (hS S) x :
        (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) (f := Φ) ht hΦa hΦ0
  exact analyticAt_const.mul ((hact.sub analyticAt_const).add hgf)


/-- **`E_f = Ẽ` on the `𝔤^c`-valued forms of a ball** (F598): both are holomorphic at `0` and they agree at the
`𝔤`-valued forms near `0`. -/
theorem EfF_eq_Et (hG : G.LieInput) (S : SeqDom) (n m₁ : ℕ) (hm : m₁ ≤ S.mM)
    {Ω : Set (Tor (ellT (oldSeq (reblockOf S m₁ hm) n).L (oldSeq (reblockOf S m₁ hm) n).mT))} {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData (S := oldSeq (reblockOf S m₁ hm) n) hG U α₀ a₄ B_H C₆ Ω)
    (hh : 1 ≤ hS S) (hmT : 1 ≤ S.mT) (hj : n < S.k) (hrM : 0 < rM)
    (hcrit : AnalyticAt ℂ (retainedCriticalSolution d) 0) (hW : AnalyticAt ℂ (Wfun hG d) 0)
    (hgood : ∀ y : Site (nn (hS S) S.mT S.k (n + 1)), levelPoint S (n + 1) y ∈ S.Γ (n + 1) →
      GoodAt σ.Vref (up (hS S) S.mT S.k n y) (hS S)) (g : ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hreal : ∀ A : Form1 N (nn (hS S) S.mT S.k n), (∀ μ x, A μ x ∈ G.lie) → ‖A‖ < r₀ →
      EfF hG S n m₁ hm σ U d g A = -(1 / 2) * ((g : ℂ) ^ 2)⁻¹ * uQuad hG S n Ω σ U (σ.Cmap ((g : ℂ) • A)) +
        ((g : ℂ) ^ 2)⁻¹ * gBracket hG S n m₁ hm σ U d (σ.Cmap ((g : ℂ) • A))) :
    ∃ r > 0, r ≤ r₀ ∧ ∀ A : Form1 N (nn (hS S) S.mT S.k n), A ∈ lieForms hG → ‖A‖ < r →
      EfF hG S n m₁ hm σ U d g A = -(1 / 2) * ((g : ℂ) ^ 2)⁻¹ * uQuad hG S n Ω σ U (σ.Cmap ((g : ℂ) • A)) +
        ((g : ℂ) ^ 2)⁻¹ * gBracket hG S n m₁ hm σ U d (σ.Cmap ((g : ℂ) • A)) := by
  set L : Form1 N (nn (hS S) S.mT S.k n) →L[ℂ] Form1 N (nn (hS S) S.mT S.k n) :=
    (LinearMap.toContinuousLinearMap (CmapL σ)).comp ((g : ℂ) • ContinuousLinearMap.id ℂ _)
  have hL : ∀ A, L A = σ.Cmap ((g : ℂ) • A) := fun A => rfl
  have hEa := EfF_analyticAt hG S n m₁ hm σ U d hh hmT hj hrM hcrit hgood g
  have hgB : AnalyticAt ℂ (gBracket hG S n m₁ hm σ U d) (L 0) := by
    rw [map_zero]; exact gBracket_analyticAt hG S n m₁ hm σ U d hh hmT hj hrM hW hgood
  have hTa : AnalyticAt ℂ (fun A => -(1 / 2) * ((g : ℂ) ^ 2)⁻¹ * uQuad hG S n Ω σ U (L A) +
      ((g : ℂ) ^ 2)⁻¹ * gBracket hG S n m₁ hm σ U d (L A)) 0 :=
    (analyticAt_const.mul ((uQuad_analyticAt (Ω := Ω) hG S n σ U hh hmT hj hrM (L 0)).comp (L.analyticAt 0))).add
      (analyticAt_const.mul (hgB.comp (L.analyticAt 0)))
  obtain ⟨r₁, hr₁, hE₁⟩ := hEa.exists_ball_analyticOnNhd
  obtain ⟨r₂, hr₂, hE₂⟩ := hTa.exists_ball_analyticOnNhd
  refine ⟨min r₀ (min r₁ r₂), lt_min hr₀ (lt_min hr₁ hr₂), min_le_left _ _, fun A hA hAr => ?_⟩
  have hsub₁ : ball (0 : Form1 N (nn (hS S) S.mT S.k n)) (min r₀ (min r₁ r₂)) ⊆ ball 0 r₁ :=
    ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have hsub₂ : ball (0 : Form1 N (nn (hS S) S.mT S.k n)) (min r₀ (min r₁ r₂)) ⊆ ball 0 r₂ :=
    ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
  have h := eq_of_real_forms hG (r := min r₀ (min r₁ r₂)) (hE₁.mono hsub₁) (hE₂.mono hsub₂)
    (fun A hAl hAb => by
      have hAr' : ‖A‖ < r₀ := lt_of_lt_of_le (mem_ball_zero_iff.1 hAb) (min_le_left _ _)
      rw [hreal A hAl hAr', hL]) A hA (mem_ball_zero_iff.2 hAr)
  exact h

end RetainedUnit
end CoreLean
