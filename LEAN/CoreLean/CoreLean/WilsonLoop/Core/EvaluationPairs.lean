module

public import CoreLean.DT4a
public import CoreLean.WilsonLoop.Core.BoundaryMoveFn
public import CoreLean.WilsonLoop.Core.ExplicitStep
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# The pairs of the constructions and the pairs of the step

`def:evaluation-pairs` and `lem:step-pairs`(i) (Core, `BALABAN_CORE.tex`).

* `StepRadii`: the numbers `θ`, `β`, `C_J`, `C_α`, `c` and the radii `ρ₀`, `ρ₁`, `ρ₂ = cρ₀`; `StepRadii.IsValid`: the hypotheses of
  `prop:membership-step` with `eq:step-condition`.
* `LayerGauges`: the condition (E2), the gauges on the cubes of the classes.
* `PairData`: a pair on a set `X` with its scale, its sequence of domains, and its gauge field.
* `EvalKind 𝓡`: the pairs which are formed from a class `𝓡` by moves of steps, the kind (iii); a stage satisfies the explicit
  conditions with the radii `ρ⁺`. `EvalPair 𝓡 .strict`, `EvalPair 𝓡 .large`: the sets `𝔈_j(X; θρ)` and `𝔈_j(X; ρ)`.
* `evalPair_move`: `lem:step-pairs`(i), the moved pair over a pair of `𝔈_{n+1}(Y; ρ)` is a pair of `𝔈_j(X; θρ)`.
* `analyticAt_moved`, `movedSecond_current`: the family is holomorphic, and over `(U, J(U))` with `ψ' = 0` it is the pair of
  `e^{ia₀𝐀}U` with its current.

**The class `𝓡`.** The kinds (i), (ii), (iv), and (v) of the definition, the minimisers, the configurations of a chain, and the pairs with a
free field and the twisted pairs over them, belong to later sections of the Core. They enter as the class `𝓡`, which is not specified
here: the sets of the Core are those for the class of the pairs of these four kinds. Section 12 uses the closure under (iii) only.
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The numbers of the sets of pairs: `θ`, `β`, `C_J`, `C_α`, `c`, and the radii `ρ₀`, `ρ₁`; `ρ_{2,i} = cρ_{0,i}`; the numbers `reg` of the regularity of the gauge fields in the layers, and the constant `Kreg` with which their
currents are bounded by these numbers. -/
structure StepRadii where
  θ : ℝ
  β : ℝ
  CJ : ℝ
  Cα : ℝ
  c : ℝ
  ρ₀ : ℕ → ℝ
  ρ₁ : ℕ → ℝ
  reg : ℕ → ℝ
  Kreg : ℝ

namespace StepRadii

/-- The radius `ρ_{2,i}` of the fields of a move. -/
def ρ₂ (ρ : StepRadii) (i : ℕ) : ℝ := ρ.c * ρ.ρ₀ i

/-- The hypotheses of `prop:membership-step` on the numbers, with `eq:step-condition`. -/
structure IsValid (ρ : StepRadii) (N L : ℕ) : Prop where
  half_le : 1 / 2 ≤ ρ.θ
  lt_one : ρ.θ < 1
  β_nonneg : 0 ≤ ρ.β
  β_le : ρ.β ≤ 1 / 4
  one_le_CJ : 1 ≤ ρ.CJ
  one_le_Cα : 1 ≤ ρ.Cα
  c_nonneg : 0 ≤ ρ.c
  ρ₀_nonneg : ∀ i, 0 ≤ ρ.ρ₀ i
  ρ₁_nonneg : ∀ i, 0 ≤ ρ.ρ₁ i
  reg_nonneg : ∀ i, 0 ≤ ρ.reg i
  one_le_Kreg : 1 ≤ ρ.Kreg
  growth₀ : RadiusGrowth ρ.ρ₀
  growth₁ : RadiusGrowth ρ.ρ₁
  ρ₀_le : ∀ i, ρ.ρ₀ i ≤ ρ.Cα * ρ.ρ₁ i
  step : (13 + 3 * (1024 * N)) * ρ.CJ * ρ.Cα * ρ.c ≤ ρ.θ * ρ.β / 4
  small : ∀ i, (L : ℝ) ^ 2 * (ρ.ρ₀ i + ρ.ρ₁ i) ≤ 1 / (512 * Real.sqrt N)

end StepRadii

/-- The two sets of pairs, with the radii `θρ` and `ρ`. -/
inductive PairSize
  | strict
  | large

/-- The factors of the explicit conditions: `θc_{j,i}` for the radii `θρ`, and `c⁺_{j,i}` for the radii `ρ⁺`. -/
def StepRadii.factor (ρ : StepRadii) : PairSize → ℕ → ℕ → ℝ
  | .strict, j, i => ρ.θ * layerFactor ρ.β j i
  | .large, j, i => layerFactorPlus ρ.θ ρ.β j i

/-- The number `ϑ` of (E2): `θ` for the radii `θρ`, and `1` for the radii `ρ⁺`. -/
def StepRadii.gaugeFactor (ρ : StepRadii) : PairSize → ℝ
  | .strict => ρ.θ
  | .large => 1

section Pairs

variable (S : SeqDom)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)

open Classical in
/-- The sites of a set of the torus. -/
def sitesOf (X : Set Torus) : Finset Fine := Finset.univ.filter fun x => S.ef x ∈ X

/-- **The condition (E2)** (`def:pair-space-layers`(ii)): the gauges on the cubes of the classes of the indices `i < j` and on the cubes
of the scale `j` in `Ω_j`, with the bound `(s_□/a_i)B_rr_i`. -/
structure LayerGauges (G : GaugeGroup N) (Br : ℝ) (Ω : ℕ → Set Torus) (j : ℕ) (X : Set Torus) (r : ℕ → ℝ) (U : Cfg) : Prop where
  box_class : ∀ i < j, ∀ B : CoverBox, B.IsClassCube (S.L ^ (S.mM + i)) (fun l => sitesOf S (Ω l)) i →
    HasGaugeOn G (a0 S) U {z | z ∈ B.sites ∧ S.ef (ofs 0 z) ∈ X} (sp S.L S.k i) (B.side * a0 S / sp S.L S.k i * Br * r i)
  box_top : ∀ B : CoverBox, B.IsSizedCube (S.L ^ (S.mM + j)) → (∀ z ∈ B.sites, S.ef (ofs 0 z) ∈ Ω j) →
    HasGaugeOn G (a0 S) U {z | z ∈ B.sites ∧ S.ef (ofs 0 z) ∈ X} (sp S.L S.k j) (B.side * a0 S / sp S.L S.k j * Br * r j)

/-- A pair on a set `X` with its scale, the sequence of its label, and its gauge field. The fields are given on the lattice; only their
values on the bonds of `X` enter the conditions. -/
structure PairData (N : ℕ) where
  j : ℕ
  Ω : ℕ → Set Torus
  X : Set Torus
  Ub : Config N (SequenceAverages.N0 S)
  J : Form1 N (SequenceAverages.N0 S)
  U : Config N (SequenceAverages.N0 S)

variable {S}

/-- The conditions (E1)–(E4) of a pair, with the radii `θρ` or `ρ⁺`. -/
def PairData.IsExplicit {hG : G.LieInput} (Q : PairSetting hG S) (ρ : StepRadii) (s : PairSize) (P : PairData S N) : Prop :=
  LayerGauges S G Q.Br P.Ω P.j P.X (fun i => ρ.gaugeFactor s * ρ.ρ₀ i) P.U ∧
    ∃ A' K ψ p, ExplicitConditions S G Q.βd P.Ω P.j P.X (ρ.factor s P.j) ρ.ρ₀ ρ.ρ₁ ρ.CJ P.Ub P.J P.U A' K ψ p

/-- **The fields of a move at scale `n`** on `X`: the five numbers `eq:shift-domain`, with the differences and the transports of `U`, are
at most `h`. -/
structure IsMoveField {hG : G.LieInput} (Q : PairSetting hG S) (n : ℕ) (X : Set Torus) (U : Cfg) (h : ℝ) (A : Forms)
    (ψ' : Form0 N (SequenceAverages.N0 S)) : Prop where
  form_mem : ∀ μ x, A μ x ∈ G.lieC
  fun_mem : ∀ x, ψ' x ∈ G.lieC
  form : FieldBounds S X n U Q.βd h A
  fun_sup : sp S.L S.k n ^ 2 * sup0On S X ψ' ≤ h
  fun_holder : sp S.L S.k n ^ 2 * holder0On S X n U Q.βd ψ' ≤ h

/-- The moved pair (`eq:moved-pair`) over the restriction to `X` of a pair, for scale `j`. -/
def PairData.move (hG : G.LieInput) (P : PairData S N) (j : ℕ) (Ω : ℕ → Set Torus) (X : Set Torus) (A : Forms)
    (ψ' : Form0 N (SequenceAverages.N0 S)) : PairData S N :=
  ⟨j, Ω, X, MovedPlaquette.move P.Ub A (a0 S), movedSecond S hG P.Ub P.J A ψ', P.U⟩

/-- The sequence of domains of a pair satisfies the separation which the steps use. -/
structure PairData.IsSeparated (P : PairData S N) : Prop where
  zero : P.Ω 0 = Set.univ
  sep : ∀ i < P.j, ∀ y ∈ P.Ω (i + 1), ∀ z, dist y z ≤ 3 * sp S.L S.k (i + 1) → z ∈ P.Ω i

/-- **The kinds of the pairs of the constructions**: the pairs of the class `𝓡`, and the moved pairs over the pairs of the sets with the
radii `ρ`. -/
inductive EvalKind {hG : G.LieInput} (Q : PairSetting hG S) (ρ : StepRadii) (𝓡 : Set (PairData S N)) : PairData S N → Prop
  | root {P : PairData S N} : P ∈ 𝓡 → EvalKind Q ρ 𝓡 P
  | moved {P : PairData S N} {n j : ℕ} {Ω : ℕ → Set Torus} {X : Set Torus} {A : Forms} {ψ' : Form0 N (SequenceAverages.N0 S)} :
      EvalKind Q ρ 𝓡 P → P.IsExplicit Q ρ .large → P.j = n + 1 → j ≤ n → (∀ i ≤ j, Ω i ⊆ P.Ω i) → X ⊆ P.X →
        IsMoveField Q n X P.U (ρ.ρ₂ n) A ψ' → EvalKind Q ρ 𝓡 (P.move hG j Ω X A ψ')

/-- **The sets `𝔈_j(X; θρ)` and `𝔈_j(X; ρ)`** (`def:evaluation-pairs`). -/
structure EvalPair {hG : G.LieInput} (Q : PairSetting hG S) (ρ : StepRadii) (𝓡 : Set (PairData S N)) (s : PairSize)
    (P : PairData S N) : Prop where
  kind : EvalKind Q ρ 𝓡 P
  explicit : P.IsExplicit Q ρ s

/-- **`lem:step-pairs`(i), the membership**: the moved pair over a pair of `𝔈_{n+1}(Y; ρ)`, whose gauge field satisfies (E2) for scale `j`
and `X` with the number `θ`, is a pair of `𝔈_j(X; θρ)`. -/
theorem evalPair_move {hG : G.LieInput} (hComplex : G.carrier ≤ G.complexified) (Q : PairSetting hG S) (hL : 28 ≤ S.L)
    (hM : 1 ≤ S.mM) {ρ : StepRadii} (hρ : ρ.IsValid N S.L) {𝓡 : Set (PairData S N)} {P : PairData S N} (hP : EvalPair Q ρ 𝓡 .large P)
    (hsep : P.IsSeparated) {n j : ℕ} (hn : n + 1 ≤ S.k) (hPj : P.j = n + 1) (hjn : j ≤ n) {Ω : ℕ → Set Torus}
    (hΩ0 : Ω 0 = Set.univ) (hΩ : ∀ i ≤ j, Ω i ⊆ P.Ω i) {X : Set Torus} (hX : X ⊆ P.X)
    (hE2 : LayerGauges S G Q.Br Ω j X (fun i => ρ.θ * ρ.ρ₀ i) P.U) {A : Forms} {ψ' : Form0 N (SequenceAverages.N0 S)}
    (hA : IsMoveField Q n X P.U (ρ.ρ₂ n) A ψ') : EvalPair Q ρ 𝓡 .strict (P.move hG j Ω X A ψ') := by
  refine ⟨.moved hP.kind hP.explicit hPj hjn hΩ hX hA, hE2, ?_⟩
  obtain ⟨-, A', K, ψ, p, hq⟩ := hP.explicit
  rw [hPj] at hq
  have h := explicitConditions_step hG hComplex Q hL hM (Nat.le_of_succ_le hn) hjn hsep.zero hΩ0 (fun i hi => hsep.sep i (by omega)) hΩ hX hρ.half_le
    hρ.lt_one.le hρ.β_nonneg hρ.β_le hρ.ρ₀_nonneg hρ.ρ₁_nonneg hρ.growth₀ hρ.growth₁ le_rfl hρ.one_le_CJ hρ.one_le_Cα hρ.c_nonneg hρ.ρ₀_le
    (hρ.step.trans_eq (sub_zero _).symm) hρ.small hq hA.form_mem hA.form hA.fun_mem hA.fun_sup hA.fun_holder
  simp only [zero_mul, sub_zero] at h
  exact ⟨_, _, _, _, h⟩

/-! ### The family -/

omit [NeZero N] in
/-- The second entry of a moved pair, with the current of the moved configuration. -/
theorem movedSecond_eq (hG : G.LieInput) (Ub : Cfg) (J A : Forms) (ψ' : Form0 N (SequenceAverages.N0 S)) (μ : Fin 4) (x : Fine) :
    movedSecond S hG Ub J A ψ' μ x =
      J μ x + D0 (aC S) Ub ψ' μ x + (current (aC S) hG (expMul (aC S) A Ub) μ x - current (aC S) hG Ub μ x) := by
  simp only [movedSecond, Fcur]
  abel

omit [NeZero N] in
/-- **Over the pair `(U, J(U))` with `ψ' = 0`** the moved pair is the pair of `e^{ia₀𝐀}U` with its current (`eq:current-expansion`). -/
theorem movedSecond_current (hG : G.LieInput) (U : Cfg) (A : Forms) :
    movedSecond S hG U (current (aC S) hG U) A 0 = current (aC S) hG (expMul (aC S) A U) := by
  funext μ x
  rw [movedSecond_zero, add_sub_cancel]

omit [NeZero N] in
/-- **`lem:step-pairs`(i), the family**: the entries of the moved pair are holomorphic functions of a parameter on which the field and the
function depend holomorphically. -/
theorem analyticAt_moved (hG : G.LieInput) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (P : PairData S N) (j : ℕ)
    (Ω : ℕ → Set Torus) (X : Set Torus) {A : E → Forms} {ψ' : E → Form0 N (SequenceAverages.N0 S)} {l : E}
    (hA : AnalyticAt ℂ A l) (hψ : AnalyticAt ℂ ψ' l) (μ : Fin 4) (x : Fine) :
    AnalyticAt ℂ (fun l => (((P.move hG j Ω X (A l) (ψ' l)).Ub μ x : GLN) : Mat)) l ∧
      AnalyticAt ℂ (fun l => (P.move hG j Ω X (A l) (ψ' l)).J μ x) l := by
  have hAμ : ∀ μ x, AnalyticAt ℂ (fun l => A l μ x) l := fun μ x => analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hA μ) x
  have hψx : ∀ x, AnalyticAt ℂ (fun l => ψ' l x) l := fun x => analyticAt_pi_iff.1 hψ x
  have hU : ∀ μ x, AnalyticAt ℂ (fun l => ((expMul (aC S) (A l) P.Ub μ x : GLN) : Mat)) l := fun μ x => by
    have h1 : AnalyticAt ℂ (fun l => NormedSpace.exp ((Complex.I * aC S) • A l μ x)) l :=
      (NormedSpace.exp_analytic (𝕂 := ℂ) _).comp ((hAμ μ x).fun_const_smul (c := Complex.I * aC S))
    exact h1.mul analyticAt_const
  refine ⟨?_, ?_⟩
  · refine (hU μ x).congr (Filter.Eventually.of_forall fun l => ?_)
    show ((expU ((Complex.I * aC S) • A l μ x) * P.Ub μ x : GLN) : Mat) =
      ((expU (Complex.I • ((a0 S : ℂ) • A l μ x)) * P.Ub μ x : GLN) : Mat)
    rw [mul_smul]
  · have hJ := analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_current (aC S) hG hU) μ) x
    have hD : AnalyticAt ℂ (fun l => D0 (aC S) P.Ub (ψ' l) μ x) l := by
      simp only [D0, Dfw, Ad]
      exact (((analyticAt_const.mul (hψx _)).mul analyticAt_const).sub (hψx _)).fun_const_smul
    refine (((analyticAt_const (v := P.J μ x)).add hD).add (hJ.sub (analyticAt_const (v := current (aC S) hG P.Ub μ x)))).congr
      (Filter.Eventually.of_forall fun l => ?_)
    exact (movedSecond_eq hG P.Ub P.J (A l) (ψ' l) μ x).symm

end Pairs

end CoreLean.WilsonLoop

end
