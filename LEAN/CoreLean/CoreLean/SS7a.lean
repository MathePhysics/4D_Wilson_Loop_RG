module

public import CoreLean.SS5
public import CoreLean.SS6c

@[expose] public section

/-! # `prop:space-stability`(ii), SS7a: the moved pair is holomorphic

Proof of (ii), "The term": "The moved pair is a holomorphic function of `(𝐔, 𝐉, 𝐀, ψ')`: its first entry through `𝔷'`
(Lemma `lem:product`), and its second entry by `eq:moved-pair` and Lemma `lem:current-expansion`(i)." Along a
holomorphic family `w ↦ (𝐔_w, 𝐉_w, 𝐀_w, ψ'_w)` (a parameter `w` in a normed space over `ℂ`, the values of the
configuration, the forms and the `0`-form holomorphic at every bond and site) the differences `D_{U,μ}λ`, `D^*_{U,μ}λ`,
`D_U𝐀`, `D^*_U D_U𝐀`, the configuration `e^{ia₀𝐀}𝐔`, the formal current `𝐅(𝐔, 𝐀) = J(e^{ia₀𝐀}𝐔) − J(𝐔) − D^*_𝐔D_𝐔𝐀`
(`current_family_analyticAt`), and so the second entry `𝐉 + D^*_𝐔D_𝐔𝐀 + D_𝐔ψ' + 𝐅(𝐔, 𝐀)` are holomorphic; the values
of `pairConfig q` and `formValue q.2` at a bond are a coordinate of the pair or a constant; so the coordinates of the
moved pair are holomorphic in `w` (`movedPair_coords_analyticAt`).
* `Dfw_family_analyticAt`, `Dbw_family_analyticAt`, `Ds2_family_analyticAt`, `D1_family_analyticAt`,
  `expMul_family_analyticAt`, `movedSecond_family_analyticAt`, `pairConfig_family_analyticAt`,
  `formValue_family_analyticAt`, `movedPair_coords_analyticAt`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MovedPlaquette

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

section Family

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem Dfw_family_analyticAt (a : ℂ) (U : E → Config N n) (l : E → Form0 N n) {w : E}
    (hU : ∀ μ x, AnalyticAt ℂ (fun w' => (U w' μ x : Mat)) w) (hl : ∀ x, AnalyticAt ℂ (fun w' => l w' x) w)
    (μ : Fin 4) (x : Site n) : AnalyticAt ℂ (fun w' => Dfw a (U w') μ (l w') x) w :=
  (analyticAt_const (v := a⁻¹)).smul ((Ad_family_analyticAt (fun w' => U w' μ x) _ (hU μ x) (hl _)).sub (hl x))

omit [NeZero n] in
theorem Dbw_family_analyticAt (a : ℂ) (U : E → Config N n) (l : E → Form0 N n) {w : E}
    (hU : ∀ μ x, AnalyticAt ℂ (fun w' => (U w' μ x : Mat)) w) (hl : ∀ x, AnalyticAt ℂ (fun w' => l w' x) w)
    (μ : Fin 4) (x : Site n) : AnalyticAt ℂ (fun w' => Dbw a (U w') μ (l w') x) w := by
  have hv : ∀ w', (U w').val ⟨x, μ, false⟩ = (U w' μ (x - unit n μ))⁻¹ := fun w' => by simp [Config.val]
  show AnalyticAt ℂ (fun w' => a⁻¹ • (Ad ((U w').val ⟨x, μ, false⟩) (l w' (x - unit n μ)) - l w' x)) w
  simp only [hv]
  exact (analyticAt_const (v := a⁻¹)).smul ((Ad_family_analyticAt (fun w' => (U w' μ (x - unit n μ))⁻¹) _
    (CoreLean.RetainedUnit.units_inv_analyticAt (fun w' => U w' μ (x - unit n μ)) (hU μ _)) (hl _)).sub (hl x))

omit [NeZero n] in
theorem Ds2_family_analyticAt (a : ℂ) (U : E → Config N n) (F : E → Form2 N n) {w : E}
    (hU : ∀ μ x, AnalyticAt ℂ (fun w' => (U w' μ x : Mat)) w)
    (hF : ∀ μ ν x, AnalyticAt ℂ (fun w' => F w' μ ν x) w) (μ : Fin 4) (x : Site n) :
    AnalyticAt ℂ (fun w' => Ds2 a (U w') (F w') μ x) w := by
  have hterm : ∀ ν, AnalyticAt ℂ (fun w' => if ν ≠ μ then Dbw a (U w') ν (F w' ν μ) x else (0 : Mat)) w :=
    fun ν => by
      by_cases hν : ν ≠ μ
      · simp only [hν, ne_eq, not_false_eq_true, ↓reduceIte]
        exact Dbw_family_analyticAt a U (fun w' => F w' ν μ) hU (fun y => hF ν μ y) ν x
      · simp only [hν, ↓reduceIte]
        exact analyticAt_const
  have hs := Finset.analyticAt_sum (𝕜 := ℂ) Finset.univ (fun ν _ => hterm ν)
  convert hs using 1
  funext w'
  simp only [Ds2, Finset.sum_apply]

omit [NeZero n] in
theorem D1_family_analyticAt (a : ℂ) (U : E → Config N n) (A : E → Form1 N n) {w : E}
    (hU : ∀ μ x, AnalyticAt ℂ (fun w' => (U w' μ x : Mat)) w) (hA : ∀ μ x, AnalyticAt ℂ (fun w' => A w' μ x) w)
    (μ ν : Fin 4) (x : Site n) : AnalyticAt ℂ (fun w' => D1 a (U w') (A w') μ ν x) w :=
  (Dfw_family_analyticAt a U (fun w' => A w' ν) hU (hA ν) μ x).sub
    (Dfw_family_analyticAt a U (fun w' => A w' μ) hU (hA μ) ν x)

omit [NeZero N] [NeZero n] in
theorem expMul_family_analyticAt (a : ℂ) (U : E → Config N n) (A : E → Form1 N n) {w : E}
    (hU : ∀ μ x, AnalyticAt ℂ (fun w' => (U w' μ x : Mat)) w) (hA : ∀ μ x, AnalyticAt ℂ (fun w' => A w' μ x) w)
    (μ : Fin 4) (x : Site n) : AnalyticAt ℂ (fun w' => (expMul a (A w') (U w') μ x : Mat)) w := by
  show AnalyticAt ℂ (fun w' => ((expU ((Complex.I * a) • A w' μ x) * U w' μ x : GLN) : Mat)) w
  simp only [Units.val_mul, expU_val]
  exact ((NormedSpace.exp_analytic (𝕂 := ℂ) _).comp ((analyticAt_const (v := Complex.I * a)).smul (hA μ x))).mul
    (hU μ x)

end Family

variable (S : SeqDom)

theorem movedSecond_family_analyticAt (hG : G.LieInput) (U : E → Config N (SequenceAverages.N0 S))
    (J A : E → Form1 N (SequenceAverages.N0 S)) (ψ : E → Form0 N (SequenceAverages.N0 S)) {w : E}
    (hU : ∀ μ x, AnalyticAt ℂ (fun w' => (U w' μ x : Mat)) w) (hJ : ∀ μ x, AnalyticAt ℂ (fun w' => J w' μ x) w)
    (hA : ∀ μ x, AnalyticAt ℂ (fun w' => A w' μ x) w) (hψ : ∀ x, AnalyticAt ℂ (fun w' => ψ w' x) w)
    (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    AnalyticAt ℂ (fun w' => movedSecond S hG (U w') (J w') (A w') (ψ w') μ x) w := by
  have hDD := Ds2_family_analyticAt (aC S) U (fun w' => D1 (aC S) (U w') (A w')) hU
    (D1_family_analyticAt (aC S) U A hU hA) μ x
  have hD0 := Dfw_family_analyticAt (aC S) U ψ hU hψ μ x
  have hcur := current_family_analyticAt (aC S) hG (fun w' => expMul (aC S) (A w') (U w'))
    (expMul_family_analyticAt (aC S) U A hU hA) μ x
  have hcur0 := current_family_analyticAt (aC S) hG U hU μ x
  exact (((hJ μ x).add hDD).add hD0).add ((hcur.sub hcur0).sub hDD)

variable {S}

omit [NeZero N] in
theorem pairConfig_family_analyticAt {X : Set (Tor (ellT S.L S.mT))} (qf : E → PairOn (N := N) S X) {w : E}
    (hq : ∀ b, AnalyticAt ℂ (fun w' => ((qf w').1 b : Mat)) w) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    AnalyticAt ℂ (fun w' => (pairConfig S (qf w') μ x : Mat)) w := by
  by_cases h : (μ, x) ∈ supportBondSet S (fineSet S X)
  · have e : (fun w' => (pairConfig S (qf w') μ x : Mat)) = fun w' => ((qf w').1 ⟨(μ, x), h⟩ : Mat) :=
      funext fun w' => by
        show ((supportedConfigValue S (fineSet S X) (qf w').1 μ x : GLN) : Mat) = _
        rw [configValue_on S _ h]
    rw [e]; exact hq _
  · have e : (fun w' => (pairConfig S (qf w') μ x : Mat)) = fun _ => (1 : Mat) := funext fun w' => by
      show ((supportedConfigValue S (fineSet S X) (qf w').1 μ x : GLN) : Mat) = 1
      unfold supportedConfigValue
      simp only [h, ↓reduceDIte, Units.val_one]
    rw [e]; exact analyticAt_const

omit [NeZero N] in
theorem formValue_family_analyticAt {X : Set (Tor (ellT S.L S.mT))} (Jf : E → XBonds S X → Mat) {w : E}
    (hJ : ∀ b, AnalyticAt ℂ (fun w' => Jf w' b) w) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    AnalyticAt ℂ (fun w' => formValue S X (Jf w') μ x) w := by
  by_cases h : (μ, x) ∈ supportBondSet S (fineSet S X)
  · have e : (fun w' => formValue S X (Jf w') μ x) = fun w' => Jf w' ⟨(μ, x), h⟩ :=
      funext fun w' => formValue_on S _ h
    rw [e]; exact hJ _
  · have e : (fun w' => formValue S X (Jf w') μ x) = fun _ => (0 : Mat) := funext fun w' => by
      unfold formValue; simp only [h, ↓reduceDIte]
    rw [e]; exact analyticAt_const

/-- **The coordinates of the moved pair are holomorphic along a holomorphic family of `(𝐔, 𝐉, 𝐀, ψ')`.** -/
theorem movedPair_coords_analyticAt (hG : G.LieInput) {X : Set (Tor (ellT S.L S.mT))}
    (qf : E → PairOn (N := N) S X) (Af : E → Form1 N (SequenceAverages.N0 S))
    (ψf : E → Form0 N (SequenceAverages.N0 S)) {w : E} (hq : AnalyticAt ℂ (fun w' => pairCoords S (qf w')) w)
    (hA : ∀ μ x, AnalyticAt ℂ (fun w' => Af w' μ x) w) (hψ : ∀ x, AnalyticAt ℂ (fun w' => ψf w' x) w) :
    AnalyticAt ℂ (fun w' => pairCoords S (movedPair S hG (qf w') (Af w') (ψf w'))) w := by
  have hq1 : ∀ b, AnalyticAt ℂ (fun w' => ((qf w').1 b : Mat)) w := fun b =>
    analyticAt_pi_iff.1 (analyticAt_fst.comp hq) b
  have hq2 : ∀ b, AnalyticAt ℂ (fun w' => (qf w').2 b) w := fun b =>
    analyticAt_pi_iff.1 (analyticAt_snd.comp hq) b
  have hU := pairConfig_family_analyticAt qf hq1
  refine AnalyticAt.prod ?_ ?_
  · rw [analyticAt_pi_iff]
    intro b
    show AnalyticAt ℂ (fun w' => ((expU (Complex.I • (((a0 S : ℝ) : ℂ) • Af w' b.val.1 b.val.2)) *
      pairConfig S (qf w') b.val.1 b.val.2 : GLN) : Mat)) w
    simp only [Units.val_mul, expU_val]
    exact ((NormedSpace.exp_analytic (𝕂 := ℂ) _).comp ((analyticAt_const (v := Complex.I)).smul
      ((analyticAt_const (v := ((a0 S : ℝ) : ℂ))).smul (hA _ _)))).mul (hU _ _)
  · rw [analyticAt_pi_iff]
    intro b
    exact movedSecond_family_analyticAt S hG (fun w' => pairConfig S (qf w')) (fun w' => formValue S X (qf w').2)
      Af ψf hU (formValue_family_analyticAt (fun w' => (qf w').2) hq2) hA hψ b.val.1 b.val.2

end RetainedSmallField
end CoreLean

end
