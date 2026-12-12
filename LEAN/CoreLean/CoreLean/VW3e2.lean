import CoreLean.VW3e1
import CoreLean.RetainedDivergenceFixedVertexAnalytic

/-! # `lem:vertex-walks`, (W2) of the terms of one cube: holomorphy of the vertex forms

The forms `k_μ`, `k₀` of `eq:vertex-weak` and `m̃` of `eq:vertex-algebra` are analytic in the data when the links
and the data are (`vxa_weak_analytic`, `vxa_mTilde`). The chain `vxa_*` is the one of
`RetainedDivergenceFixedVertexAnalytic` (private there), restated here so that it can be used.
* `vxa_bracket`, `vxa_Xv`, `vxa_Yv`, `vxa_kappaT`, `vxa_k0K`, `vxa_kK1`, `vxa_kK2`, `vxa_kpsi`, `vxa_weak_analytic`,
  `vxa_mTilde`. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete SmallFieldBlocks SFBounds RelativeAverage
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N n : ℕ} [NeZero n] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

theorem vxa_bracket {f g : E → Mat} {q : E}
    (hf : AnalyticAt ℂ f q) (hg : AnalyticAt ℂ g q) :
    AnalyticAt ℂ (fun z => brk (f z) (g z)) q :=
  (hf.fun_mul hg).sub (hg.fun_mul hf)

theorem vxa_Xv (a : ℂ) {q : E} {V : E → Config N n} {A : E → Form1 N n}
    {l : E → Form0 N n} (hV : ∀ i x, AnalyticAt ℂ (fun z => (V z i x : Mat)) q)
    (hA : ∀ i x, AnalyticAt ℂ (fun z => A z i x) q)
    (hl : ∀ x, AnalyticAt ℂ (fun z => l z x) q) (i : Fin 4) (x : Site n) :
    AnalyticAt ℂ (fun z => Xv a (V z) (A z) (l z) i x) q :=
  ((hA i x).fun_const_smul (c := 2 * Complex.I)).sub
    ((Dfw_analyticAt_of_links a hV hl i x).fun_const_smul (c := Complex.I))

theorem vxa_Yv (a : ℂ) {q : E} {A : E → Form1 N n} {l : E → Form0 N n}
    (hA : ∀ i x, AnalyticAt ℂ (fun z => A z i x) q)
    (hl : ∀ x, AnalyticAt ℂ (fun z => l z x) q) (i : Fin 4) (x : Site n) :
    AnalyticAt ℂ (fun z => Yv a (A z) (l z) i x) q :=
  ((hA i x).fun_const_smul (c := Complex.I * a)).add ((hl x).fun_const_smul (c := Complex.I))

theorem vxa_kappaT (a : ℂ) {q : E} {V : E → Config N n} {Z : E → Form0 N n}
    (hV : ∀ i x, AnalyticAt ℂ (fun z => (V z i x : Mat)) q)
    (hZ : ∀ x, AnalyticAt ℂ (fun z => Z z x) q) (i j : Fin 4) (x : Site n) :
    AnalyticAt ℂ (fun z => kappaT a (V z) i j (Z z) x) q := by
  let y := x - unit n i - unit n j
  have hP : AnalyticAt ℂ (fun z => (plaq (V z) i j y : Mat)) q := by
    simp only [plaq_eq, Units.val_mul]
    exact (((hV i y).fun_mul (hV j _)).fun_mul (inv_analyticAt (hV i _))).fun_mul (inv_analyticAt (hV j y))
  have hW := (hV j y).fun_mul (hV i (y + unit n j))
  have hSub := (Ad_analyticAt (inv_analyticAt hP) (hZ y)).sub (hZ y)
  exact (Ad_analyticAt (inv_analyticAt hW) hSub).fun_const_smul (c := (a ^ 2)⁻¹)

theorem vxa_k0K (a : ℂ) {q : E} {V : E → Config N n} {A : E → Form1 N n}
    {l : E → Form0 N n} {K : E → Form2 N n}
    (hV : ∀ i x, AnalyticAt ℂ (fun z => (V z i x : Mat)) q)
    (hA : ∀ i x, AnalyticAt ℂ (fun z => A z i x) q)
    (hl : ∀ x, AnalyticAt ℂ (fun z => l z x) q)
    (hK : ∀ i j x, AnalyticAt ℂ (fun z => K z i j x) q) (x : Site n) :
    AnalyticAt ℂ (fun z => k0K a (V z) (A z) (l z) (K z) x) q := by
  unfold k0K
  refine Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ => ?_
  by_cases hij : i = j
  · simp only [hij, ne_self_iff_false, ite_false]
    exact analyticAt_const
  simp only [if_pos hij]
  have hD := Dfw_analyticAt_of_links a hV (hA j) i x
  have hDD (i j : Fin 4) := Dfw_analyticAt_of_links a hV
    (fun y => Dfw_analyticAt_of_links a hV hl j y) i x
  have hCurv : AnalyticAt ℂ (fun z => D1 a (V z) (D0 a (V z) (l z)) i j x) q :=
    (hDD i j).sub (hDD j i)
  have hκ := vxa_kappaT a hV
    (fun y => vxa_bracket ((hl y).fun_const_smul (c := Complex.I)) (hK i j y)) i j x
  exact ((vxa_bracket (hD.fun_const_smul (c := 2 * Complex.I)) (hK i j x)).add
    ((vxa_bracket (hCurv.fun_const_smul (c := -Complex.I)) (hK i j x)).fun_const_smul (c := (1 / 2 : ℂ)))).add
    (hκ.fun_const_smul (c := (1 / 2 : ℂ)))

theorem vxa_kK1 (a : ℂ) {q : E} {V : E → Config N n} {A : E → Form1 N n}
    {l : E → Form0 N n} {K : E → Form2 N n}
    (hV : ∀ i x, AnalyticAt ℂ (fun z => (V z i x : Mat)) q)
    (hA : ∀ i x, AnalyticAt ℂ (fun z => A z i x) q)
    (hl : ∀ x, AnalyticAt ℂ (fun z => l z x) q)
    (hK : ∀ i j x, AnalyticAt ℂ (fun z => K z i j x) q) (i : Fin 4) (x : Site n) :
    AnalyticAt ℂ (fun z => kK1 a (V z) (A z) (l z) (K z) i x) q := by
  unfold kK1
  refine Finset.analyticAt_fun_sum _ fun j _ => ?_
  by_cases hij : i = j
  · simp only [hij, ne_self_iff_false, ite_false]
    exact analyticAt_const
  simp only [if_pos hij]
  exact (vxa_bracket (vxa_Xv a hV hA hl j x) (hK i j x)).add
    (vxa_bracket ((Dfw_analyticAt_of_links a hV (vxa_Xv a hV hA hl j) i x).fun_const_smul
      (c := a)) (hK i j x))

theorem vxa_kK2 (a : ℂ) {q : E} {V : E → Config N n} {A : E → Form1 N n}
    {l : E → Form0 N n} {K : E → Form2 N n}
    (hV : ∀ i x, AnalyticAt ℂ (fun z => (V z i x : Mat)) q)
    (hA : ∀ i x, AnalyticAt ℂ (fun z => A z i x) q)
    (hl : ∀ x, AnalyticAt ℂ (fun z => l z x) q)
    (hK : ∀ i j x, AnalyticAt ℂ (fun z => K z i j x) q) (j : Fin 4) (x : Site n) :
    AnalyticAt ℂ (fun z => kK2 a (V z) (A z) (l z) (K z) j x) q := by
  unfold kK2
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  by_cases hij : i = j
  · simp only [hij, ne_self_iff_false, ite_false]
    exact analyticAt_const
  simp only [if_pos hij]
  let y := x - unit n i
  have hC (z : Site n) := vxa_bracket ((hA j z).fun_const_smul (c := Complex.I)) (hK i j z)
  have hD (z : Site n) := vxa_bracket (Dfw_analyticAt_of_links a hV (vxa_Yv a hA hl j) i z) (hK i j z)
  have hW := inv_analyticAt (hV i y)
  exact ((hD x).add ((Ad_analyticAt hW (hC y)).sub (hC x))).add
    ((Ad_analyticAt hW (hD y)).sub (hD x))

theorem vxa_kpsi (a : ℂ) {q : E} {V : E → Config N n} {A : E → Form1 N n}
    {l ψ : E → Form0 N n} (hV : ∀ i x, AnalyticAt ℂ (fun z => (V z i x : Mat)) q)
    (hA : ∀ i x, AnalyticAt ℂ (fun z => A z i x) q)
    (hl : ∀ x, AnalyticAt ℂ (fun z => l z x) q)
    (hψ : ∀ x, AnalyticAt ℂ (fun z => ψ z x) q) (i : Fin 4) (x : Site n) :
    AnalyticAt ℂ (fun z => kpsi a (V z) (A z) (l z) (ψ z) i x) q := by
  let y := x + unit n i
  have hX := vxa_Xv a hV hA hl i
  have hW := hV i x
  have h₁ := (Ad_analyticAt hW (vxa_bracket (hX y) (hψ y))).neg
  have h₂ := (Ad_analyticAt hW (vxa_bracket
    ((Dbw_analyticAt_of_links a hV hX i y).fun_const_smul (c := a)) (hψ y))).neg
  have hC (z : Site n) := vxa_bracket ((hA i z).fun_const_smul (c := Complex.I)) (hψ z)
  have hD (z : Site n) := vxa_bracket (Dbw_analyticAt_of_links a hV (vxa_Yv a hA hl i) i z) (hψ z)
  exact (((h₁.add h₂).add ((Ad_analyticAt hW (hC y)).sub (hC x))).add (hD x)).add
    ((Ad_analyticAt hW (hD y)).sub (hD x))

theorem vxa_weak_analytic (a : ℂ) {q : E} {V : E → Config N n} {A : E → Form1 N n}
    {l ψ : E → Form0 N n} {K : E → Form2 N n} {p : E → Form1 N n}
    (hV : ∀ i x, AnalyticAt ℂ (fun z => (V z i x : Mat)) q)
    (hA : ∀ i x, AnalyticAt ℂ (fun z => A z i x) q)
    (hl : ∀ x, AnalyticAt ℂ (fun z => l z x) q)
    (hK : ∀ i j x, AnalyticAt ℂ (fun z => K z i j x) q)
    (hψ : ∀ x, AnalyticAt ℂ (fun z => ψ z x) q)
    (hp : ∀ i x, AnalyticAt ℂ (fun z => p z i x) q) :
    AnalyticAt ℂ (fun z => k0V a (V z) (A z) (l z) (K z) (ψ z) (p z)) q ∧
    AnalyticAt ℂ (fun z => kV a (V z) (A z) (l z) (K z) (ψ z) (p z)) q := by
  constructor
  · refine analyticAt_pi_iff.2 fun x => ?_
    have hψ₀ : AnalyticAt ℂ (fun z => k0psi a (V z) (A z) (l z) (ψ z) x) q :=
      Finset.analyticAt_fun_sum _ fun i _ =>
        vxa_bracket (Dbw_analyticAt_of_links a hV (vxa_Xv a hV hA hl i) i x) (hψ x)
    have hp₀ : AnalyticAt ℂ (fun z => ∑ i, brk (Xv a (V z) (A z) (l z) i x) (p z i x)) q :=
      Finset.analyticAt_fun_sum _ fun i _ => vxa_bracket (vxa_Xv a hV hA hl i x) (hp i x)
    exact ((vxa_k0K a hV hA hl hK x).add hψ₀).add hp₀
  · refine analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun x => ?_
    exact (((vxa_kK1 a hV hA hl hK i x).add (vxa_kK2 a hV hA hl hK i x)).add
      (vxa_kpsi a hV hA hl hψ i x)).add (vxa_bracket (vxa_Yv a hA hl i x) (hp i x))

theorem vxa_mTilde (a : ℂ) {q : E} {V : E → Config N n} {l ψ : E → Form0 N n} {K : E → Form2 N n}
    {p J : E → Form1 N n}
    (hV : ∀ i x, AnalyticAt ℂ (fun z => (V z i x : Mat)) q)
    (hl : ∀ x, AnalyticAt ℂ (fun z => l z x) q)
    (hK : ∀ i j x, AnalyticAt ℂ (fun z => K z i j x) q)
    (hψ : ∀ x, AnalyticAt ℂ (fun z => ψ z x) q)
    (hp : ∀ i x, AnalyticAt ℂ (fun z => p z i x) q) (hJ : ∀ i x, AnalyticAt ℂ (fun z => J z i x) q) :
    AnalyticAt ℂ (fun z => mTilde a (V z) (K z) (ψ z) (p z) (J z) (l z)) q := by
  refine analyticAt_pi_iff.2 fun μ => analyticAt_pi_iff.2 fun x => ?_
  have hDl : ∀ ν, AnalyticAt ℂ (fun z => Dbw a (V z) ν (l z) x) q := fun ν => Dbw_analyticAt_of_links a hV hl ν x
  have hDK : ∀ ν, AnalyticAt ℂ (fun z => Dbw a (V z) ν (K z ν μ) x) q := fun ν =>
    Dbw_analyticAt_of_links a hV (fun y => hK ν μ y) ν x
  have hFl := Dfw_analyticAt_of_links a hV hl μ x
  have hFψ := Dfw_analyticAt_of_links a hV hψ μ x
  have hsum : AnalyticAt ℂ (fun z => ∑ ν, (if ν ≠ μ then brk (K z ν μ x) (Dbw a (V z) ν (l z) x) +
      a • brk (Dbw a (V z) ν (K z ν μ) x) (Dbw a (V z) ν (l z) x) else 0)) q := by
    refine Finset.analyticAt_fun_sum _ fun ν _ => ?_
    by_cases h : ν ≠ μ
    · simp only [if_pos h]
      exact (vxa_bracket (hK ν μ x) (hDl ν)).add ((vxa_bracket (hDK ν) (hDl ν)).fun_const_smul (c := a))
    · simp only [if_neg h]
      exact analyticAt_const
  exact ((((vxa_bracket (hp μ x) (hl x)).fun_const_smul (c := 2 * Complex.I)).sub
    (hsum.fun_const_smul (c := 2 * Complex.I))).sub
    (((vxa_bracket (hψ x) hFl).add ((vxa_bracket hFψ hFl).fun_const_smul (c := a))).fun_const_smul
      (c := 2 * Complex.I))).sub ((vxa_bracket hFl (hJ μ x)).fun_const_smul (c := Complex.I * a))

end

end CoreLean.WalkLocal
