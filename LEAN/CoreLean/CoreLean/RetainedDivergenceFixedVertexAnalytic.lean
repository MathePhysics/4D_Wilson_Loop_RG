import CoreLean.RetainedDivergenceFixedSourceChart
import CoreLean.SFDirichletAnalytic

/-! Analyticity of the actual scalar and tensor weak vertex sources. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete SmallFieldBlocks SFBounds RelativeAverage
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N n : ℕ} [NeZero n] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

private theorem vertex_bracket {f g : E → Mat} {q : E}
    (hf : AnalyticAt ℂ f q) (hg : AnalyticAt ℂ g q) :
    AnalyticAt ℂ (fun z => brk (f z) (g z)) q :=
  (hf.fun_mul hg).sub (hg.fun_mul hf)

private theorem vertex_Xv (a : ℂ) {q : E} {V : E → Config N n} {A : E → Form1 N n}
    {l : E → Form0 N n} (hV : ∀ i x, AnalyticAt ℂ (fun z => (V z i x : Mat)) q)
    (hA : ∀ i x, AnalyticAt ℂ (fun z => A z i x) q)
    (hl : ∀ x, AnalyticAt ℂ (fun z => l z x) q) (i : Fin 4) (x : Site n) :
    AnalyticAt ℂ (fun z => Xv a (V z) (A z) (l z) i x) q :=
  ((hA i x).fun_const_smul (c := 2 * Complex.I)).sub
    ((Dfw_analyticAt_of_links a hV hl i x).fun_const_smul (c := Complex.I))

private theorem vertex_Yv (a : ℂ) {q : E} {A : E → Form1 N n} {l : E → Form0 N n}
    (hA : ∀ i x, AnalyticAt ℂ (fun z => A z i x) q)
    (hl : ∀ x, AnalyticAt ℂ (fun z => l z x) q) (i : Fin 4) (x : Site n) :
    AnalyticAt ℂ (fun z => Yv a (A z) (l z) i x) q :=
  ((hA i x).fun_const_smul (c := Complex.I * a)).add ((hl x).fun_const_smul (c := Complex.I))

private theorem vertex_kappaT (a : ℂ) {q : E} {V : E → Config N n} {Z : E → Form0 N n}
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

private theorem vertex_k0K (a : ℂ) {q : E} {V : E → Config N n} {A : E → Form1 N n}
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
  have hκ := vertex_kappaT a hV
    (fun y => vertex_bracket ((hl y).fun_const_smul (c := Complex.I)) (hK i j y)) i j x
  exact ((vertex_bracket (hD.fun_const_smul (c := 2 * Complex.I)) (hK i j x)).add
    ((vertex_bracket (hCurv.fun_const_smul (c := -Complex.I)) (hK i j x)).fun_const_smul (c := (1 / 2 : ℂ)))).add
    (hκ.fun_const_smul (c := (1 / 2 : ℂ)))

private theorem vertex_kK1 (a : ℂ) {q : E} {V : E → Config N n} {A : E → Form1 N n}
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
  exact (vertex_bracket (vertex_Xv a hV hA hl j x) (hK i j x)).add
    (vertex_bracket ((Dfw_analyticAt_of_links a hV (vertex_Xv a hV hA hl j) i x).fun_const_smul
      (c := a)) (hK i j x))

private theorem vertex_kK2 (a : ℂ) {q : E} {V : E → Config N n} {A : E → Form1 N n}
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
  have hC (z : Site n) := vertex_bracket ((hA j z).fun_const_smul (c := Complex.I)) (hK i j z)
  have hD (z : Site n) := vertex_bracket (Dfw_analyticAt_of_links a hV (vertex_Yv a hA hl j) i z) (hK i j z)
  have hW := inv_analyticAt (hV i y)
  exact ((hD x).add ((Ad_analyticAt hW (hC y)).sub (hC x))).add
    ((Ad_analyticAt hW (hD y)).sub (hD x))

private theorem vertex_kpsi (a : ℂ) {q : E} {V : E → Config N n} {A : E → Form1 N n}
    {l ψ : E → Form0 N n} (hV : ∀ i x, AnalyticAt ℂ (fun z => (V z i x : Mat)) q)
    (hA : ∀ i x, AnalyticAt ℂ (fun z => A z i x) q)
    (hl : ∀ x, AnalyticAt ℂ (fun z => l z x) q)
    (hψ : ∀ x, AnalyticAt ℂ (fun z => ψ z x) q) (i : Fin 4) (x : Site n) :
    AnalyticAt ℂ (fun z => kpsi a (V z) (A z) (l z) (ψ z) i x) q := by
  let y := x + unit n i
  have hX := vertex_Xv a hV hA hl i
  have hW := hV i x
  have h₁ := (Ad_analyticAt hW (vertex_bracket (hX y) (hψ y))).neg
  have h₂ := (Ad_analyticAt hW (vertex_bracket
    ((Dbw_analyticAt_of_links a hV hX i y).fun_const_smul (c := a)) (hψ y))).neg
  have hC (z : Site n) := vertex_bracket ((hA i z).fun_const_smul (c := Complex.I)) (hψ z)
  have hD (z : Site n) := vertex_bracket (Dbw_analyticAt_of_links a hV (vertex_Yv a hA hl i) i z) (hψ z)
  exact (((h₁.add h₂).add ((Ad_analyticAt hW (hC y)).sub (hC x))).add (hD x)).add
    ((Ad_analyticAt hW (hD y)).sub (hD x))

private theorem vertex_weak_analytic (a : ℂ) {q : E} {V : E → Config N n} {A : E → Form1 N n}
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
        vertex_bracket (Dbw_analyticAt_of_links a hV (vertex_Xv a hV hA hl i) i x) (hψ x)
    have hp₀ : AnalyticAt ℂ (fun z => ∑ i, brk (Xv a (V z) (A z) (l z) i x) (p z i x)) q :=
      Finset.analyticAt_fun_sum _ fun i _ => vertex_bracket (vertex_Xv a hV hA hl i x) (hp i x)
    exact ((vertex_k0K a hV hA hl hK x).add hψ₀).add hp₀
  · refine analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun x => ?_
    exact (((vertex_kK1 a hV hA hl hK i x).add (vertex_kK2 a hV hA hl hK i x)).add
      (vertex_kpsi a hV hA hl hψ i x)).add (vertex_bracket (vertex_Yv a hA hl i x) (hp i x))

section Physical

variable [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Tensors" => Form2 N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "LogU" => (fun W : Matˣ => LogM (W : Mat))

/-- The actual tensor and scalar coefficients in the gradient divergence
formula are analytic on the physical scalar Green chart. -/
theorem retainedDivergence_fixed_vertex_sources_analytic (hG : G.LieInput) (ΩD : Set Torus)
    (V : E → Cfg) (J v p : E → Forms) (K : E → Tensors) (ψ : E → Scalars) (q : E)
    (hV : ∀ i x, AnalyticAt ℂ (fun z => (V z i x : Mat)) q)
    (hv : AnalyticAt ℂ v q) (hK : AnalyticAt ℂ K q) (hψ : AnalyticAt ℂ ψ q) (hp : AnalyticAt ℂ p q)
    (hg : ∀ f : Scalars, AnalyticAt ℂ
      (fun z => Gp S hG (fun _ => True) LogU (V z) 1 (S.ef ⁻¹' ΩD) f) q)
    (hP : ∀ f : Scalars, AnalyticAt ℂ
      (fun z => PsD S hG (fun _ => True) LogU (V z) 1 (S.ef ⁻¹' ΩD) f) q)
    (hR : ∀ f : Scalars, AnalyticAt ℂ
      (fun z => RsD S hG (fun _ => True) LogU (V z) 1 (S.ef ⁻¹' ΩD) f) q) :
    let d (z : E) := retainedFunctionalData ΩD (V z) (J z)
    AnalyticAt ℂ (fun z => retainedFunctionalGauge hG ΩD (V z) (v z)) q ∧
    AnalyticAt ℂ (fun z => retainedDivergenceVertexTensorL hG (d z) (K z) (v z)) q ∧
    AnalyticAt ℂ (fun z => retainedDivergenceVertexScalarL hG (d z) (K z) (ψ z) (p z) (v z)) q := by
  intro d
  let W := S.ef ⁻¹' ΩD
  let F (z : E) := Gp S hG (fun _ => True) LogU (V z) 1 W
  let R (z : E) := RsD S hG (fun _ => True) LogU (V z) 1 W
  let P (z : E) := PsD S hG (fun _ => True) LogU (V z) 1 W
  let g (z : E) := R z (Ds1L (aC S) (V z) (v z))
  let l (z : E) := F z (g z)
  have hDs : AnalyticAt ℂ (fun z => Ds1L (aC S) (V z) (v z)) q :=
    Ds1L_background_analyticAt hV hv
  have hga : AnalyticAt ℂ g q := analyticAt_linearMap_apply (T := R) hR hDs
  have hl : AnalyticAt ℂ l q := analyticAt_linearMap_apply (T := F) hg hga
  have hKc i j x := analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hK i) j) x
  have hlc := analyticAt_pi_iff.1 hl
  have hψc := analyticAt_pi_iff.1 hψ
  refine ⟨hga,?_,?_⟩
  · refine analyticAt_pi_iff.2 (fun i => analyticAt_pi_iff.2 (fun j => analyticAt_pi_iff.2 (fun x => ?_)))
    exact (vertex_bracket (hKc i j x) (hlc x)).fun_const_smul (c := Complex.I)
  have hk := vertex_weak_analytic (aC S) hV (fun i x => analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hv i) x)
    hlc hKc hψc (fun i x => analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hp i) x)
  let b (z : E) : Scalars := fun x => brk (ψ z x) (l z x)
  let k (z : E) : Scalars :=
    k0V (aC S) (V z) (v z) (l z) (K z) (ψ z) (p z) +
      Ds1L (aC S) (V z) (kV (aC S) (V z) (v z) (l z) (K z) (ψ z) (p z))
  have hb : AnalyticAt ℂ b q := analyticAt_pi_iff.2 fun x => vertex_bracket (hψc x) (hlc x)
  have hka : AnalyticAt ℂ k q := hk.1.add (Ds1L_background_analyticAt hV hk.2)
  have hPb := analyticAt_linearMap_apply (T := P) hP hb
  have hFk := analyticAt_linearMap_apply (T := F) hg hka
  have hRFk := analyticAt_linearMap_apply (T := R) hR hFk
  have he (z : E) :
      retainedDivergenceVertexScalarL hG (d z) (K z) (ψ z) (p z) (v z) =
        (Complex.I / 2) • b z + (Complex.I / 2) • P z (b z) + (1 / 2 : ℂ) • R z (F z (k z)) :=
    retainedDivergenceVertexScalarL_apply hG (d z) (K z) (ψ z) (p z) (v z)
  simp only [he]
  exact ((hb.fun_const_smul (c := Complex.I / 2)).add (hPb.fun_const_smul (c := Complex.I / 2))).add
    (hRFk.fun_const_smul (c := (1 / 2 : ℂ)))

end Physical

end

end CoreLean.WalkLocal
