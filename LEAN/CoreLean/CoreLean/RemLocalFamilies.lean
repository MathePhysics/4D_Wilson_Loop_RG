module

public import CoreLean.OldTerms
public import CoreLean.RemEf
public import CoreLean.RemPhiCube

@[expose] public section

/-! # The gauge-fixing and Jacobian terms of `lem:remainder-local`

The proof of `lem:remainder-local`: "for `y ∈ Γ_{n+1}` let `G_y(A) ≔ Σ_{x ∈ B¹(y)∖{y}}a((e^{iB'}V^{(n)})(y, x)V^{(n)}(y, x)⁻¹)`,
so that … `Σ_yG_y(A) = 𝐆(Γ_{n+1}, e^{iB'}V^{(n)})`; and for `c ∈ 𝖼(𝒪)` and `b ∈ 𝖻(𝒪)` let `J_c(A)`, `J_b(A)` …
These are holomorphic".
* `Bprime_analyticAt`: `A ↦ B'(gA)` is holomorphic at `0` and vanishes there;
* `gaugeY` (`G_y`, `0` off `Γ_{n+1}`), `sum_gaugeY`, `gaugeY_analyticAt`;
* `jacR` (`J_c` and `J_b` on `c' ⊔ b'`), `sum_jacR`. -/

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

/-- **`A ↦ B'(gA)` is holomorphic at `0` and vanishes there.** -/
theorem Bprime_analyticAt {h m k j : ℕ} {rM : ℝ} (σ : CoordSetting G (r0 h rM) h m k j) (hh : 1 ≤ h) (hm : 1 ≤ m)
    (hj : j < k) (hrM : 0 < rM) (g : ℝ) :
    AnalyticAt ℂ (fun A : Form1 N (nn h m k j) => Bprime σ ((g : ℂ) • A)) 0 ∧ Bprime σ ((g : ℂ) • (0 : Form1 N _)) = 0 := by
  set L : Form1 N (nn h m k j) →L[ℂ] Form1 N (nn h m k j) :=
    (LinearMap.toContinuousLinearMap (CmapL σ)).comp ((g : ℂ) • ContinuousLinearMap.id ℂ _)
  have hL : ∀ A, L A = σ.Cmap ((g : ℂ) • A) := fun A => rfl
  have hDa : AnalyticAt ℂ (fun B => σ.hmap (Dset σ (a7 h rM) B)) (L 0) := by
    rw [map_zero]; exact hD_analyticOn σ hh hm hj hrM 0 (mem_ball_self (a7_pos hrM))
  have e : (fun A : Form1 N (nn h m k j) => Bprime σ ((g : ℂ) • A)) =
      fun A => L A - σ.hmap (Dset σ (a7 h rM) (L A)) := funext fun A => rfl
  refine ⟨?_, ?_⟩
  · rw [e]
    exact (L.analyticAt 0).sub (AnalyticAt.comp (g := fun B => σ.hmap (Dset σ (a7 h rM) B)) (f := L) hDa
      (L.analyticAt 0))
  · show L 0 - σ.hmap (Dset σ (a7 h rM) (L 0)) = 0
    rw [map_zero, (hD_order_two σ hh hm hj hrM).1, sub_zero]

open Classical in
/-- **`G_y(A)`** for the points `y` of `Γ_{n+1}`, `0` at the other points. -/
def gaugeY (S : SeqDom) (n : ℕ) {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (g : ℝ)
    (y : Site (nn (hS S) S.mT S.k (n + 1))) (A : Form1 N (nn (hS S) S.mT S.k n)) : ℂ :=
  if levelPoint S (n + 1) y ∈ S.Γ (n + 1) then
    gaugeTerm σ.Vref (Bprime σ ((g : ℂ) • A)) (up (hS S) S.mT S.k n y) (hS S)
  else 0

open Classical in
/-- **`Σ_yG_y(A) = 𝐆(Γ_{n+1}, e^{iB'}V^{(n)})`.** -/
theorem sum_gaugeY (S : SeqDom) (n : ℕ) {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (g : ℝ)
    (A : Form1 N (nn (hS S) S.mT S.k n)) :
    ∑ y ∈ Finset.univ.filter (fun y : Site (nn (hS S) S.mT S.k (n + 1)) => levelPoint S (n + 1) y ∈ S.Γ (n + 1)),
      gaugeY S n σ g y A = gaugeFix S n σ.Vref (Bprime σ ((g : ℂ) • A)) := by
  unfold gaugeFix
  refine Finset.sum_congr rfl fun y hy => ?_
  simp only [gaugeY, if_pos (Finset.mem_filter.1 hy).2]

open Classical in
/-- **`G_y` is holomorphic at `0`** where the transports of `V^{ref}` from the blocks of `Γ_{n+1}` are good. -/
theorem gaugeY_analyticAt (S : SeqDom) (n : ℕ) {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (hh : 1 ≤ hS S) (hmT : 1 ≤ S.mT) (hj : n < S.k) (hrM : 0 < rM)
    (hgood : ∀ y : Site (nn (hS S) S.mT S.k (n + 1)), levelPoint S (n + 1) y ∈ S.Γ (n + 1) →
      GoodAt σ.Vref (up (hS S) S.mT S.k n y) (hS S)) (g : ℝ) (y : Site (nn (hS S) S.mT S.k (n + 1))) :
    AnalyticAt ℂ (gaugeY S n σ g y) 0 := by
  obtain ⟨hΦa, hΦ0⟩ := Bprime_analyticAt σ hh hmT hj hrM g
  by_cases hy : levelPoint S (n + 1) y ∈ S.Γ (n + 1)
  · have e : gaugeY S n σ g y = fun A => gaugeTerm σ.Vref (Bprime σ ((g : ℂ) • A)) (up (hS S) S.mT S.k n y) (hS S) :=
      funext fun A => if_pos hy
    rw [e]
    refine gaugeTerm_analyticAt (fun _ => σ.Vref) (fun A => Bprime σ ((g : ℂ) • A)) (p₀ := 0) _ _ (fun x => ?_)
      (fun x => analyticAt_const)
    have ht : AnalyticAt ℂ (fun B => ((trans (moveC σ.Vref B) (up (hS S) S.mT S.k n y) (hS S) x :
        (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) 0 :=
      trans_moveC_analyticAt (B₀ := 0) (by rw [AverageHolo.moveC_zero]; exact hgood y hy) x
    exact AnalyticAt.comp_of_eq (g := fun B => ((trans (moveC σ.Vref B) (up (hS S) S.mT S.k n y) (hS S) x :
        (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) (f := fun A => Bprime σ ((g : ℂ) • A)) ht hΦa hΦ0
  · have e : gaugeY S n σ g y = fun _ => 0 := funext fun A => if_neg hy
    rw [e]
    exact analyticAt_const

/-- **The terms of the Jacobian**: `J_c` for `c ∈ c'` and `J_b` for `b ∈ b'`. -/
def jacR (hG : G.LieInput) {h m k j : ℕ} {rM : ℝ} (σ : CoordSetting G (r0 h rM) h m k j) (g : ℝ) :
    (Fin 4 × CoarseL h m k j) ⊕ (Fin 4 × FineL h m k j) → Form1 N (nn h m k j) → ℂ
  | Sum.inl c => fun A => Jc σ hG (σ.Cmap ((g : ℂ) • A)) c
  | Sum.inr b => fun A => Complex.log (detC hG (Bprime σ ((g : ℂ) • A) b.1 b.2))

/-- **`Σ_rJ_r = Σ_cJ_c + Σ_bJ_b`**. -/
theorem sum_jacR (hG : G.LieInput) {h m k j : ℕ} {rM : ℝ} (σ : CoordSetting G (r0 h rM) h m k j) (g : ℝ)
    (A : Form1 N (nn h m k j)) :
    ∑ r ∈ σ.cset.disjSum σ.bset, jacR hG σ g r A =
      (∑ c ∈ σ.cset, Jc σ hG (σ.Cmap ((g : ℂ) • A)) c) +
        ∑ b ∈ σ.bset, Complex.log (detC hG (Bprime σ ((g : ℂ) • A) b.1 b.2)) := by
  rw [Finset.sum_disjSum]
  rfl


open Classical in
/-- **`−g⁻²(Σ_□F_□(A, 1) + Σ_yG_y(A) − c₀) = E_f(A)`**, where the value of the centred cube function at the parameters
`1` is `Φ_□(𝐇|_{Y_c(□)}) − Φ_□(𝐇₀|_{Y_c(□)})` with the critical field `𝐇 = ℋ(PΛB')` and `𝐇₀ = ℋ(0)`
(`prop:parameter-field`(i), `paramField_one_eq_critical`), and `c₀ = A(e^{ia₀𝐇₀}U) − A(U)`. -/
theorem hone_of_one (hG : G.LieInput) (S : SeqDom) (n m₁ : ℕ) (hm : m₁ ≤ S.mM)
    {Ω : Set (Tor (ellT (oldSeq (reblockOf S m₁ hm) n).L (oldSeq (reblockOf S m₁ hm) n).mT))} {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData (S := oldSeq (reblockOf S m₁ hm) n) hG U α₀ a₄ B_H C₆ Ω)
    [NeZero (SequenceAverages.N0 (oldSeq S n))]
    (hM6 : 6 ≤ (oldSeq S n).L ^ (oldSeq S n).mM) (hnk : n ≤ (oldSeq S n).k) (g : ℝ)
    (A : Form1 N (nn (hS S) S.mT S.k n)) (Fone : (Fin 4 → Fin (StepCubes.stepQ (oldSeq S n) n)) → ℂ)
    (Hc H0 : Form1 N (SequenceAverages.N0 (oldSeq S n)))
    (hHc : Hc = retainedCriticalSolution d (rowsProj (ι := retainedLayerBonds (oldSeq S n) Ω) hG
      (constraintRowL S n (Bprime σ ((g : ℂ) • A)))))
    (hF1 : ∀ k, Fone k = DirectAction.phiBox (StepCubes.stepZeta (oldSeq S n) n k) U (a0 (oldSeq S n))
      (WalkFamilies.formP (⋃ c ∈ StepCubes.stepCells (oldSeq S n) n k,
        cell (StepCubes.stepSide (oldSeq S n) n) c) Hc) -
      DirectAction.phiBox (StepCubes.stepZeta (oldSeq S n) n k) U (a0 (oldSeq S n))
      (WalkFamilies.formP (⋃ c ∈ StepCubes.stepCells (oldSeq S n) n k,
        cell (StepCubes.stepSide (oldSeq S n) n) c) H0)) :
    -((g : ℂ) ^ 2)⁻¹ * ((∑ k, Fone k) +
      (∑ y ∈ Finset.univ.filter (fun y : Site (nn (hS S) S.mT S.k (n + 1)) => levelPoint S (n + 1) y ∈ S.Γ (n + 1)),
        gaugeY S n σ g y A) - -(action (AverageHolo.moveC U (PairConcrete.aC (oldSeq S n) • H0)) - action U)) =
      EfF hG S n m₁ hm σ U d g A := by
  rw [Finset.sum_congr rfl fun k _ => hF1 k, Finset.sum_sub_distrib,
    StepCubes.step_phiBox_sum (oldSeq S n) hM6 hnk U Hc, StepCubes.step_phiBox_sum (oldSeq S n) hM6 hnk U H0,
    sum_gaugeY]
  have hE : EfF hG S n m₁ hm σ U d g A = -((g : ℂ) ^ 2)⁻¹ *
      (action (AverageHolo.moveC U (PairConcrete.aC (oldSeq S n) • Hc)) - action U +
        gaugeFix S n σ.Vref (Bprime σ ((g : ℂ) • A))) := by
    rw [hHc]; rfl
  rw [hE]
  ring

end RetainedUnit
end CoreLean
