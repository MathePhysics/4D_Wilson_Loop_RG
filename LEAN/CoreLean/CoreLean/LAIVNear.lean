module

public import CoreLean.LAIVReal
public import CoreLean.NearDerivIV
public import CoreLean.LAIVPi

@[expose] public section

/-! # `prop:localised-action`(iv): the derivative of the box function of a term is continuous in the parameter

BALABAN_CORE.tex, proof of `prop:localised-action`(iv), constituents of the third kind: "For a term
`𝖥 = 𝐄^{(j)}_h(X, ·, z)` the function `𝖥̃_h` of `lem:box-function` is holomorphic and bounded by `E₀e^{−κd_j(X)}` on a
convex open set of data which contains the polydisc `‖B''‖_∞ < 2r` […], and on the real points of this polydisc it is
the value of `𝖥` at the restriction of `(e^{ia₀𝓗(B'')}, J(e^{ia₀𝓗(B'')}))` to `X` (`prop:near-derivatives`), a real
pair of `𝔘^c_j(X; α₀, α₁)`, the form `𝓗(B'')` having its values in `𝔤` for real `B''`
(`thm:background-field`(iii)). By `lem:parameter-continuity` the derivative `D𝖥̃_h` is continuous in `h` and in the
data."

The convex open set is any polydisc `‖B‖ < r` on which the box functions of the family are holomorphic and uniformly
bounded (in the application, that of `prop:near-derivatives`(ii)). By `lem:parameter-continuity` it suffices that they
are continuous in the parameter at the real data of a smaller polydisc `‖B‖ < 2c₂₀min{α₀, α₁}`, on which
`𝐄̃_X = F ∘ 𝓗_𝔤` (`nearTerm_eq`) with the function `F` of the field (`field_term_facts`) and
`‖𝓗_𝔤(B)‖_X ⩽ c₁₅min{α₀, α₁}` (`near_comp_bounds`), the constants being obtained here as in `near_derivatives_ii`. At
a real datum `B` the field `𝓗_𝔤(B)` has its values in `𝔤` (`zoneHK_mem_lie`, the last statement of the moved minimiser of
the chart), so that the pair of `e^{ia₀𝓗_𝔤(B)}` is real (`fieldPair_real`) and lies in `𝔘^c_j(X; α₀, α₁)`
(`field_term_facts`).
* `zoneHK_mem_lie`, `fieldPair_real`, `nearTerm_param`. -/

open Set Filter Metric Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom}

/-- **The field of the chart at real data has its values in `𝔤`** (`thm:background-field`(iii)). -/
theorem zoneHK_mem_lie {hG : G.LieInput} {Q : PairSetting hG S} {Z : Set (Tor (ellT S.L S.mT))} {j : ℕ}
    {hj : j ≤ S.k} (c : ZoneChart S Q Z j hj) {B : LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG}
    (hB : ‖B‖ < Q.P.C_d * cubeEps S Q) (hBr : ∀ cb, ((B cb : G.lieCSubmodule hG) : Mat) ∈ G.lie) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) : ((zoneHK c B μ x : G.lieCSubmodule hG) : Mat) ∈ G.lie := by
  have hBd : ‖dataL hG _ B‖ < Q.P.C_d * cubeEps S Q := by rw [norm_dataL]; exact hB
  obtain ⟨-, -, hAll⟩ := c.move
  obtain ⟨-, -, -, -, -, -, -, -, hre, -⟩ := hAll (dataL hG _ B) hBd (fun cb => (B cb).2)
  have hr := (hre fun cb => by rw [dataL_apply]; exact hBr cb).1 μ x
  have e := congrFun (congrFun (zoneHK_lift c hB) μ) x
  have e' : liftFormL hG (zoneHK c B) μ x = ((zoneHK c B μ x : G.lieCSubmodule hG) : Mat) := rfl
  rw [← e', e]
  exact hr

omit [NeZero N] in
/-- **The pair of `e^{ia₀𝐀}` on `X` is real for a `𝔤`-valued form `𝐀`.** -/
theorem fieldPair_real (hG : G.LieInput) (X : Set (Tor (ellT S.L S.mT)))
    {A : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG}
    (hA : ∀ μ x, ((A μ x : G.lieCSubmodule hG) : Mat) ∈ G.lie) :
    (∀ b, (fieldPair hG X (liftForm hG A)).1 b ∈ G.carrier) ∧ (∀ b, (fieldPair hG X (liftForm hG A)).2 b ∈ G.lie) := by
  have hE : ∀ μ x, expMul (aC S) (liftForm hG A) (fun _ _ => 1) μ x ∈ G.carrier := fun μ x => by
    change expU ((Complex.I * aC S) • liftForm hG A μ x) * 1 ∈ G.carrier
    rw [mul_one, mul_smul]
    exact expU_mem_of_lie (G.smul_mem_lie (hA μ x) (a0 S))
  exact ⟨fun b => hE _ _, fun b => current_mem_lie hG (a0 S) hE _ _⟩

open Classical in
/-- **The derivative of the box function of a term is continuous in the parameter and in the data** on every polydisc
on which the box functions of the family are holomorphic and uniformly bounded (see the module documentation), for a
family of regular terms which is continuous in the parameter at the real pairs of `𝔘^c_j(X; α₀, α₁)`. -/
theorem nearTerm_param (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ : ℝ, 0 < a₆ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {n j : ℕ} (hnk : n ≤ S.k) (_ : 1 ≤ j) (hjn : j ≤ n) {Z X : Set (Tor (ellT S.L S.mT))},
      IsLocDomain S j X → (∀ z ∈ X, ∀ w ∉ Z, gridSide S (S.L ^ S.mM) n / 2 ≤ dist z w) →
    ∀ (c : ZoneChart S Q Z j (hjn.trans hnk)) {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ →
    ∀ {P : Type*} [TopologicalSpace P] (T : P → RegularTerms (S := S) Q j α₀ α₁ E₀ κ), ∀ z ∈ S.TL j ∩ X,
      (∀ q ∈ pairSpace₂ Q j X α₀ α₁, (∀ b, q.1 b ∈ G.carrier) → (∀ b, q.2 b ∈ G.lie) →
        Continuous (fun p => (T p).E X q z)) →
    ∀ {r K : ℝ}, 0 < r → (∀ p, ∀ B, ‖B‖ < r → AnalyticAt ℂ (nearTerm c (T p).E X z) B ∧
        ‖nearTerm c (T p).E X z B‖ ≤ K) →
      ContinuousOn (fun y : P × (LBond (zoneT S Q Z j (hjn.trans hnk)) → G.lieCSubmodule hG) ×
          (LBond (zoneT S Q Z j (hjn.trans hnk)) → G.lieCSubmodule hG) =>
          fderiv ℂ (nearTerm c (T y.1).E X z) y.2.1 y.2.2)
        (univ ×ˢ (ball 0 r ×ˢ univ)) := by
  obtain ⟨a₆, c₁₅, ha₆, hc₁₅, hFT⟩ := field_term_facts G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨c₂₀, C₂₀, hc₂₀, hC₂₀, hCB⟩ := near_comp_bounds R₀ P₀ hP₀ ha₆ hc₁₅
  refine ⟨a₆, ha₆, ?_⟩
  intro S Q hSL hSame hϱ hM hβd n j hnk hj1 hjn Z X hXl hfar c α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a P _ T z hz hE r K hr hhol
  have hj : j ≤ S.k := hjn.trans hnk
  -- the function of the field, for each parameter
  have hF : ∀ p, ∀ A, xNorm hG X j Q.βd A ≤ c₁₅ * min α₀ α₁ →
      AnalyticAt ℂ (fieldTerm hG (T p).E X z) A ∧
        ‖fieldTerm hG (T p).E X z A‖ ≤ E₀ * Real.exp (-κ * linearSize S j X) := fun p A hA => by
    obtain ⟨-, h2, h3, -⟩ := hFT S Q hSL hSame hϱ hM hj hα₀.le hα₁.le hα₀a hα₁a (T p) X hXl z hz A
      (fieldBounds_of_xNormF S hA)
    exact ⟨h2, h3⟩
  have hmn : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  have hr' : 0 < 2 * c₂₀ * min α₀ α₁ := by positivity
  set D : Set (LBond (zoneT S Q Z j (hjn.trans hnk)) → G.lieCSubmodule hG) := ball 0 r with hDd
  set V' : Set (LBond (zoneT S Q Z j (hjn.trans hnk)) → G.lieCSubmodule hG) := ball 0 (2 * c₂₀ * min α₀ α₁)
    with hV'd
  have hDo : IsOpen D := isOpen_ball
  have hDc : Convex ℝ D := convex_ball _ _
  have hD0 : (0 : LBond (zoneT S Q Z j (hjn.trans hnk)) → G.lieCSubmodule hG) ∈ D ∩ V' :=
    ⟨mem_ball_self hr, mem_ball_self hr'⟩
  refine ParameterContinuity.parameter_continuity_data (ι := LBond (zoneT S Q Z j (hjn.trans hnk))) (P := P)
    (F := fun p => nearTerm c (T p).E X z) (K := K) G hG hGc hDo hDc (V' := V') isOpen_ball hD0
    (fun p B hB => (hhol p B (mem_ball_zero_iff.1 hB)).1)
    (fun p B hB => (hhol p B (mem_ball_zero_iff.1 hB)).2) fun B hB hBr => ?_
  -- the real data of the smaller polydisc: the term at a real pair of `𝔘^c_j(X; α₀, α₁)`
  refine continuous_iff_continuousAt.2 fun p => ?_
  obtain ⟨hrad, hX, -, -, -⟩ := hCB S Q hSL hSame hM hβd hnk hj1 hjn hfar c hα₀ hα₁ hα₀a hα₁a _ (hF p)
  have hB' : ‖B‖ < 2 * c₂₀ * min α₀ α₁ := mem_ball_zero_iff.1 hB.2
  have hBC : ‖B‖ < Q.P.C_d * cubeEps S Q := hB'.trans hrad
  have hmem := (hFT S Q hSL hSame hϱ hM hj hα₀.le hα₁.le hα₀a hα₁a (T p) X hXl z hz (zoneHK c B)
    (fieldBounds_of_xNormF S (hX B hB'))).1
  obtain ⟨r1, r2⟩ := fieldPair_real hG X (A := zoneHK c B) fun μ x => zoneHK_mem_lie c hBC hBr μ x
  have hc := hE _ hmem r1 r2
  have e : (fun p => nearTerm c (T p).E X z B) = fun p => (T p).E X (fieldPair hG X (liftForm hG (zoneHK c B))) z :=
    funext fun p => nearTerm_eq c (T p).E X z hBC
  rw [e]
  exact hc.continuousAt

end RetainedSmallField
end CoreLean
