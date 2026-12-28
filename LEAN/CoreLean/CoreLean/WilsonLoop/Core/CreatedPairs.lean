module

public import CoreLean.StepActSpace
public import CoreLean.WilsonLoop.Core.PairLocality
public import CoreLean.WilsonLoop.Core.ShiftedData

@[expose] public section

/-!
# The new terms `𝐑^{(n+1)}` at the pairs with a representative

`prop:step-r-family` and `cor:step-r-invariance` (Core, `BALABAN_CORE.tex`): the new term `𝐑^{(n+1)}(Z, q)` is formed at a quadruple which represents the pair
`q`. A pair has many representatives, with different gauge fields `U` and different forms; the value does not depend on the choice.

* `FluctStep.CreatedInput`: the terms of the operation which a step meets, with the numbers of `prop:step-r-family` and their conditions.
* `FluctStep.CreatedFam`: a holomorphic family of representatives at which the hypotheses on the terms hold.
* `CreatedFam.val`: the value of the new term; `CreatedFam.val_le`: the bound `eq:step-r-bound` and the holomorphy.
* `CreatedFam.val_pair`: the values of two families at pairs `q` and `q^u` agree, for `u = 1`, and for `u` in `G` at real pairs.
-/

open Set
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss
  ConjAlgebra ActStep Contracted Contracted.Grid RetainedVariational LatticePaths RelativeAverage
open CoreLean.WilsonLoop (createdTerm createdPot createdConst CreatedSetting FinerIdx ReadsOn RealInvariant MoveNums BaseForms createdTerm_gauge kappaC kappaC_pos)

variable {N : ℕ} [NeZero N]

section Cast

variable {G : GaugeGroup N} {S : SeqDom} {n : ℕ} {Λ : Finset (scaleGrid S (n + 1)).Idx} {Sb : Set (Bd S n)}
  {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Set Pr} {Gm : Type*} {κ E₀ εV t t' : ℝ}

/-- The data with another expression for the threshold. -/
def FluctData.castT (e : t' = t) (d : FluctData G S n Λ Sb 𝓛 ℂ Gm κ E₀ εV t) : FluctData G S n Λ Sb 𝓛 ℂ Gm κ E₀ εV t' := e ▸ d

omit [NeZero N] in
theorem FluctData.castT_fields (e : t' = t) (d : FluctData G S n Λ Sb 𝓛 ℂ Gm κ E₀ εV t) : (d.castT e).χ = d.χ ∧ (d.castT e).V = d.V := by
  subst e; exact ⟨rfl, rfl⟩

end Cast

namespace FluctStep

variable {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞)
  (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀)
  {F : WalkNums} {Q : PairSetting hG 𝒢.S} {U₀ : Config N (SequenceAverages.N0 𝒢.S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
  (O : StepObjs hG 𝔫.rM F 𝒢.step.lt_k X.hmw X.hC 𝒢.ΩD Q U₀ γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇)

/-- **The terms of the operation which a step meets**, with the numbers of `prop:step-r-family`: the terms `f_i`, `i ∈ T`, with the sets `𝔇_i`; the threshold `t` of
the cut-offs, the constants `ε_W` of the potentials `𝐕_𝐑` and `ε'_V` of the shifted potentials, and the rate `κ_r`. -/
structure CreatedInput where
  T : Finset (FinerIdx 𝒢.step.lt_k.le)
  f : FinerIdx 𝒢.step.lt_k.le → Config N (SequenceAverages.N0 𝒢.S) × Form1 N (SequenceAverages.N0 𝒢.S) → ℂ
  𝔇 : FinerIdx 𝒢.step.lt_k.le → Set (Config N (SequenceAverages.N0 𝒢.S) × Form1 N (SequenceAverages.N0 𝒢.S))
  m : MoveNums
  α : ℝ
  /-- the largest radii of the representatives -/
  b₀ : ℝ
  b₁ : ℝ
  Bb : ℝ
  η : ℝ
  cζ : ℝ
  ϱ : Fin (n + 1) → ℝ
  t : ℝ
  εW : ℝ
  εV' : ℝ
  κr : ℝ
  reads : ∀ i ∈ T, WilsonLoop.Cubes.IsConn i.2 ∧ ReadsOn i.dom (f i)
  inv : ∀ i ∈ T, RealInvariant G i.dom (𝔇 i) (f i)
  t_pos : 0 < t
  t_eq : 5 / 3 * t = 𝔫.εf / 𝒞.g
  /-- the cut-offs are the characteristic functions of the sets `{‖X‖ < t}` -/
  cut : ∀ b, ∀ s, 0 ≤ s → X.cut.χ b (𝒞.g * s) = if s < t then 1 else 0
  cond : ActCond 𝔫.F 𝒢.S 𝔫.cA 𝔫.CA κ εV' (4 / 3 * t)
  shift_le : 𝔫.C₁₀ * 𝔫.εf * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ 𝔫.q ≤ 1 / 2 * εV'
  shift_const : (E₀ + 32 * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ (8 : ℕ) * t ^ 2) * (𝔫.C₁₀ * 𝔫.εf * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ 𝔫.q) ≤ E₀ * (1 / 2 * εV')
  κr_ge : PolymerGrid.kappa2 ≤ κr
  κr_le : κr ≤ 5 / 4 * κ
  small : 2 ^ 11 * epsHm 𝔫.cA E₀ εV' κ 𝒢.S.L ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) t 0 ≤ PolymerGrid.c7 * Real.exp (-3 * κr)
  κ_ge : 5 * (kappaC + 6) ≤ κ
  κp_ge : 2 ^ 10 * κ ≤ κp
  η_le : 2 * η ≤ m.ts
  εW_pos : 0 < εW
  εW_le : εW ≤ 1 / 2 * εV'
  /-- `eq:step-r-constant`, for the terms which a set `Z` contains -/
  εW_ge : ∀ Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx,
    createdConst 𝒢.S m η cζ (∑ j ∈ (T.filter fun i => coarseSet 𝒢.S 𝒢.step.lt_k i.hat ⊆ Z).image Sigma.fst, ϱ j) ≤ E₀ * εW
  /-- the numbers of the form of the step (`exists_fieldNums`) -/
  nums : ∀ (U₁ : Config N (SequenceAverages.N0 (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC)))
    (v : Form1 N (SequenceAverages.N0 (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC)) × Form2 N (SequenceAverages.N0 (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC)) ×
      Form0 N (SequenceAverages.N0 (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC)) × Form1 N (SequenceAverages.N0 (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC)))
    (A : Fd N 𝒢.S n), (∀ μ y, ‖A μ y‖ < 5 / 3 * t) → WilsonLoop.FieldNums O (Quad.move U₁ v) 𝒞.g A Bb
  cΓ : ℝ
  cΓ_le : cΓ ≤ F.cE
  /-- the quadruples of the representatives lie in the domains of the walks of the form (`lem:space-admissible`) -/
  adm : ∀ {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx}, Z ⊆ X.ΛF → ∀ {Br : ℝ} {hBr : 1 ≤ Br} {a₀ a₁ : ℝ}, X.Radii Br a₀ a₁ →
    ∀ {q : PairOn (N := N) 𝒢.S (X.gs Z)} {U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) N}
      {A' : XBonds 𝒢.S (X.gs Z) → Matrix (Fin N) (Fin N) ℂ} {K : Form2 N (SequenceAverages.N0 𝒢.S)} {ψ : Form0 N (SequenceAverages.N0 𝒢.S)}
      {p : Form1 N (SequenceAverages.N0 𝒢.S)}, 𝒢.StepRep Br hBr (X.gs Z) a₀ a₁ q U A' K ψ p →
      ∀ Y : Finset (scaleGrid 𝒢.S n).Idx, coarseSet 𝒢.S 𝒢.step.lt_k Y ⊆ Z →
        Admissible O.hD F.RW (QGamXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX cΓ F.RW n cΓ γ F.β)
          ((walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC).ef ⁻¹' gset 𝒢.S n Y) (X.repQ q U K ψ p)
  /-- the function `𝔟(q; A)` is covariant under the gauge transformations with values in `G` (`exists_rows_transform`) -/
  rows : ∀ {U₁ U' : Config N (SequenceAverages.N0 (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC))}
    {v₁ v' : Form1 N (SequenceAverages.N0 (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC)) × Form2 N (SequenceAverages.N0 (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC)) ×
      Form0 N (SequenceAverages.N0 (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC)) × Form1 N (SequenceAverages.N0 (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC))}
    {A : Fd N 𝒢.S n} {X₁ Z₁ : Finset (scaleGrid 𝒢.S n).Idx} {u : Site (SequenceAverages.N0 𝒢.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}, (∀ x, u x ∈ G.carrier) →
      WilsonLoop.FieldData O U₁ v₁ 𝒞.g A X₁ Z₁ → (∀ μ y, A μ y ∈ G.lie) → (∀ μ y, ‖A μ y‖ < 5 / 3 * t) →
      (Quad.move U' v').EqOn ((Quad.move U₁ v₁).gauge u) ((walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC).ef ⁻¹' gset 𝒢.S n (X₁ ∪ Z₁)) →
      ∀ b : retainedTripleSetRows (S := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC)
        (ZSigma O.hD 𝒢.S.mM n (centreYc 𝒢.S n 𝔫.mw X.hmw X.hC (WilsonLoop.wcells 𝒢.S n 𝔫.mw X.hmw X.hC X₁)) (WilsonLoop.wcells 𝒢.S n 𝔫.mw X.hmw X.hC Z₁)),
        rowsQ 𝒢.S n 𝔫.mw X.hmw X.hC hG O.σ.cset O.σ.bset 𝔫.rM 𝒞.g (Quad.move U' v') (AdF (u ∘ SFCov.ups (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n) A) b.val =
          Ad (u (BlockFormDirichlet.LayerBump.initialFine (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) b.val))
            (rowsQ 𝒢.S n 𝔫.mw X.hmw X.hC hG O.σ.cset O.σ.bset 𝔫.rM 𝒞.g (Quad.move U₁ v₁) A b.val)

variable {X O}

/-- **The terms with `X̂^{∼3} ⊂ Z`**, which are formed at the pairs on `Z`. -/
def CreatedInput.on (I : X.CreatedInput O) (Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx) : Finset (FinerIdx 𝒢.step.lt_k.le) :=
  I.T.filter fun i => coarseSet 𝒢.S 𝒢.step.lt_k i.hat ⊆ Z

theorem CreatedInput.mem_on {I : X.CreatedInput O} {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} {i : FinerIdx 𝒢.step.lt_k.le} :
    i ∈ I.on Z ↔ i ∈ I.T ∧ coarseSet 𝒢.S 𝒢.step.lt_k i.hat ⊆ Z := Finset.mem_filter

theorem CreatedInput.reads_on (I : X.CreatedInput O) (Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx) :
    ∀ i ∈ I.on Z, WilsonLoop.Cubes.IsConn i.2 ∧ ReadsOn i.dom (I.f i) := fun i hi => I.reads i (CreatedInput.mem_on.1 hi).1

/-- The coordinates of the quadruples of a family. -/
def RepFam.coord {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} {m : ℕ} {D : Set (Fin m → ℂ)} (f : X.RepFam Z m D) (z : Fin m → ℂ) :
    QuadCoord hG (S := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) := X.repW (f.q z) f.U (f.A' z) (f.K z) (f.ψ z) (f.p z)

theorem RepFam.coord_analytic {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} {m : ℕ} {D : Set (Fin m → ℂ)} (f : X.RepFam Z m D) : AnalyticOnNhd ℂ f.coord D :=
  fun z hz => ((projQC hG).analyticAt _).comp (repQuad_family_analyticAt 𝒢.S n 𝔫.mw X.hmw X.hC f.q f.U f.A'
    ((f.isOpen.eventually_mem hz).mono fun t ht => (f.rep t ht).rep.rep) _ _ f.p (f.hA z hz)
    (restrK_analyticAt _ (f.hK z hz)) (restrψ_analyticAt _ (f.hψ z hz)) (f.hp z hz))

theorem RepFam.pt_coord {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} {m : ℕ} {D : Set (Fin m → ℂ)} (f : X.RepFam Z m D) {z : Fin m → ℂ} (hz : z ∈ D) :
    pt (T := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) hG (X.Ur f.U) (f.coord z) = f.quad z := X.pt_repW (f.rep z hz)

/-- **A holomorphic family of representatives at which the hypotheses on the terms of the operation hold** (`prop:r-potentials-pairs`(a)–(c)). Over a real pair the
forms of the terms are real. -/
structure CreatedFam (I : X.CreatedInput O) (Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx) (m : ℕ) (D : Set (Fin m → ℂ)) extends X.RepFam Z m D where
  V : (Fin m → ℂ) → Config N (SequenceAverages.N0 𝒢.S)
  B₁ : (Fin m → ℂ) → Form1 N (SequenceAverages.N0 𝒢.S)
  P : (Fin m → ℂ) → FinerIdx 𝒢.step.lt_k.le → BaseForms N 𝒢.S
  setting : CreatedSetting O (X.Ur U) toRepFam.coord 𝒞.g (I.on Z) I.f I.𝔇 V B₁ I.α P I.m κ I.Bb I.η I.cζ I.ϱ Z 𝒢.bs D (5 / 3 * I.t)
  /-- the bound of the rows leaves room for the transformations -/
  rows_le : ∀ z ∈ D, ∀ Y, WilsonLoop.Cubes.IsConn Y → coarseSet 𝒢.S 𝒢.step.lt_k Y ⊆ Z → ∀ A ∈ SmallFd G (S₀ 𝒢.S n 𝒢.bs Y) (5 / 3 * I.t), ∀ i ∈ I.on Z, i.hat ⊆ Y →
    16 * Real.exp (112 * κp) * retainedTripleSetLayerNorm
      (ZSigma O.hD 𝒢.S.mM n (centreYc 𝒢.S n 𝔫.mw X.hmw X.hC (WilsonLoop.wcells 𝒢.S n 𝔫.mw X.hmw X.hC i.hat))
        (WilsonLoop.wcells 𝒢.S n 𝔫.mw X.hmw X.hC (Y \ i.hat))) (fun _ => 1)
        (rowsOf (ZSigma O.hD 𝒢.S.mM n (centreYc 𝒢.S n 𝔫.mw X.hmw X.hC (WilsonLoop.wcells 𝒢.S n 𝔫.mw X.hmw X.hC i.hat))
          (WilsonLoop.wcells 𝒢.S n 𝔫.mw X.hmw X.hC (Y \ i.hat)))
          (rowsQ 𝒢.S n 𝔫.mw X.hmw X.hC hG O.σ.cset O.σ.bset 𝔫.rM 𝒞.g (pt hG (X.Ur U) (toRepFam.coord z)) A)) ≤ c₁₂
  real : ∀ z ∈ D, 𝒢.PairReal (q z) → ∀ i ∈ I.on Z, (P z i).IsReal G
  /-- the pairs moved by the complex fields lie in the sets of the terms (`thm:step-density`(iii)) -/
  moved : ∀ z ∈ D, ∀ i ∈ I.on Z, ∀ H : Form1 N (SequenceAverages.N0 𝒢.S), (∀ ν x, H ν x ∈ G.lieC) → ∀ h < I.m.ts,
    FieldBounds 𝒢.S i.dom n (V z) F.β h H → WilsonLoop.pairMove hG ((P z i).cfg (V z), (P z i).second (V z)) H ∈ I.𝔇 i

theorem CreatedInput.κp_pos (I : X.CreatedInput O) : 0 < κp := by
  have h1 : 0 ≤ kappaC := kappaC_pos.le
  linarith only [I.κ_ge, I.κp_ge, h1]

namespace CreatedFam

variable {I : X.CreatedInput O} {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} {m : ℕ} {D : Set (Fin m → ℂ)} (f : CreatedFam I Z m D)
  (hZ : Z ⊆ X.ΛF) (hZc : (scaleGrid 𝒢.S (n + 1)).Conn Z)

/-- The data with the potentials `𝐕`. -/
def dat : FluctData G 𝒢.S n X.ΛF 𝒢.bs D ℂ PEmpty.{1} κ E₀ (𝔫.C₁₀ * 𝔫.εf * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ 𝔫.q) (5 / 3 * I.t) :=
  (f.toRepFam.data 𝒱 hZ hZc).castT I.t_eq

theorem dat_χ (b) (M : Matrix (Fin N) (Fin N) ℂ) : (f.dat 𝒱 hZ hZc).χ b M = X.cut.χ b (𝒞.g * ‖M‖) :=
  congrFun (congrFun ((f.toRepFam.data 𝒱 hZ hZc).castT_fields I.t_eq).1 b) M

theorem dat_V (Y) (z : Fin m → ℂ) (A : Fd N 𝒢.S n) : (f.dat 𝒱 hZ hZc).V Y z A = (X.Wp 𝒱 Z (f.q z) Y).V A :=
  congrFun (congrFun (congrFun ((f.toRepFam.data 𝒱 hZ hZc).castT_fields I.t_eq).2 Y) z) A

theorem dat_shift (μ : Fd N 𝒢.S n) (hμ : ∀ ν y, μ ν y ∈ G.lie) (hμt : ∀ ν y, ‖μ ν y‖ ≤ 1 / 3 * I.t) :
    (f.dat 𝒱 hZ hZc).ShiftBd μ (1 / 2 * I.εV') := by
  have h1 : 0 ≤ kappaC := kappaC_pos.le
  have hM : 6 ≤ (𝒢.S.L : ℝ) ^ 𝒢.S.mM := by
    have h2 := O.hM
    have h3 : (12 : ℝ) ≤ ((walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC).L : ℝ) ^ (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC).mM := by exact_mod_cast h2
    have h4 : ((𝒢.S.L : ℝ)) ^ 𝔫.mw ≤ (𝒢.S.L : ℝ) ^ 𝒢.S.mM := pow_le_pow_right₀ (by exact_mod_cast 𝒢.S.Lpos) X.hmw
    exact (by norm_num : (6 : ℝ) ≤ 12).trans (h3.trans h4)
  have h0 : 0 ≤ 𝔫.C₁₀ * 𝔫.εf * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ 𝔫.q :=
    mul_nonneg (mul_pos X.C₁₀_pos X.εf_pos).le (pow_nonneg (by linarith only [hM]) _)
  exact (f.dat 𝒱 hZ hZc).shiftBd hG 𝒢.step.lt_k.le hM (by linarith only [I.κ_ge, h1]) h0 I.shift_le I.shift_const hμ hμt

theorem isFurther : IsFurther G X.ΛF 𝒢.bs D κ E₀ I.εW (5 / 3 * I.t) (createdPot O (X.Ur f.U) f.coord 𝒞.g (I.on Z) I.f (I.reads_on Z) Z) :=
  f.setting.isFurther f.isOpen f.coord_analytic (I.reads_on Z) I.κ_ge I.κp_ge I.η_le X.hE I.εW_pos.le (I.εW_ge Z) X.ΛF

/-- **The new term `𝐑^{(n+1)}(Z, q)`** at the pairs of the family (`eq:step-r-family`). -/
def val (z : Fin m → ℂ) : ℂ :=
  createdTerm X.A ((f.dat 𝒱 hZ hZc).addW (f.dat_shift 𝒱 hZ hZc) f.isFurther X.hE I.εW_pos I.εW_le I.cond.εV0) (f.dat 𝒱 hZ hZc) (X.Ur f.U) f.coord Z z

/-- **`eq:step-r-bound`, and the holomorphy** of the new term along the family. -/
theorem val_le : (∀ z ∈ D, ‖f.val 𝒱 hZ hZc z‖ ≤ 2 ^ 13 * PolymerGrid.C7 * epsHm 𝔫.cA E₀ I.εV' κ 𝒢.S.L ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) I.t 0 * (I.εW / I.εV') *
    Real.exp (-((I.κr - PolymerGrid.kappa2) * (scaleGrid 𝒢.S (n + 1)).d Z ∅))) ∧ AnalyticOnNhd ℂ (f.val 𝒱 hZ hZc) D := by
  by_cases hD : D.Nonempty
  swap
  · exact ⟨fun z hz => (hD ⟨z, hz⟩).elim, fun z hz => (hD ⟨z, hz⟩).elim⟩
  obtain ⟨z₀, hz₀⟩ := hD
  exact f.setting.norm_createdTerm_le X.A X.act X.act.2.2.2.1 (X.Ur_mem (f.rep z₀ hz₀).rep.real_mem) X.bs_sub f.isOpen f.coord_analytic (f.dat 𝒱 hZ hZc)
    (fun b M hM => (f.dat_χ 𝒱 hZ hZc b M).trans (I.cut b _ (norm_nonneg M))) I.cond (f.dat_shift 𝒱 hZ hZc) I.κr_ge I.κr_le I.small
    (fun z hz => X.adm_repW hZ f.radii (f.rep z hz)) (I.reads_on Z) I.κ_ge I.κp_ge I.η_le X.hE I.εW_pos I.εW_le (I.εW_ge Z)

/-- **The values of the new term at a pair and at its transform** agree, whatever representatives are chosen: for the trivial transformation, which is the
independence of the representative, and for a gauge transformation with values in `G` at a real pair (`cor:step-r-invariance`(i)). -/
theorem val_pair {m₂ : ℕ} {D₂ : Set (Fin m₂ → ℂ)} (f₂ : CreatedFam I Z m₂ D₂) {z : Fin m → ℂ} (hz : z ∈ D) {z₂ : Fin m₂ → ℂ} (hz₂ : z₂ ∈ D₂)
    {u : Site (SequenceAverages.N0 𝒢.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hu : ∀ x, u x ∈ G.carrier) (hinv : (∀ x, u x = 1) ∨ 𝒢.PairReal (f.q z))
    (h : f₂.q z₂ = gaugePair 𝒢.S u (f.q z)) : f₂.val 𝒱 hZ hZc z₂ = f.val 𝒱 hZ hZc z := by
  have r₁ := f.rep z hz
  have r₂ := f₂.rep z₂ hz₂
  have e₁ : pt (T := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) hG (X.Ur f.U) (f.coord z) = f.quad z := f.pt_coord hz
  have e₂ : pt (T := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) hG (X.Ur f₂.U) (f₂.coord z₂) = f₂.quad z₂ := f₂.pt_coord hz₂
  have k₁ : VOk G (f.quad z) := X.ok_rep r₁
  have k₂ : VOk G (f₂.quad z₂) := X.ok_rep r₂
  have hreal : 𝒢.PairReal (f.q z) → 𝒢.PairReal (f₂.q z₂) := fun hq => by
    rw [h]; exact ⟨fun b => G.carrier.mul_mem (G.carrier.mul_mem (hu _) (supportedConfigValue_isGField 𝒢.S G _ (f.q z).1 hq.1 b.1.1 b.1.2))
        (G.carrier.inv_mem (hu _)),
      fun b => G.Ad_mem_lie (hu _) ((formValue_on (S := 𝒢.S) (f.q z).2 b.2).symm ▸ hq.2 b)⟩
  -- the two quadruples represent the same pair, up to the transformation
  have hU : ∀ μ x, x ∈ RetainedSmallField.fineSet 𝒢.S (X.gs Z) → x + unit _ μ ∈ RetainedSmallField.fineSet 𝒢.S (X.gs Z) →
      (f₂.quad z₂).U μ x = ((f.quad z).gauge u).U μ x := fun μ x h1 h2 =>
    (congrFun (congrFun (congrArg (pairConfig 𝒢.S) h) μ) x).trans (pairConfig_gaugePair (S := 𝒢.S) (f.q z) u (c := (μ, x)) ⟨h1, h2⟩)
  have hJ : ∀ μ x, IsInteriorBond 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) μ x → (f₂.quad z₂).J μ x = ((f.quad z).gauge u).J μ x := fun μ x hI => by
    have e3 : formValue 𝒢.S (X.gs Z) (f₂.q z₂).2 μ x = Ad (u x) (formValue 𝒢.S (X.gs Z) (f.q z).2 μ x) := by
      rw [h]; exact formValue_gaugePair (S := 𝒢.S) (f.q z) u hI.1
    exact (X.J_rep r₂ hI).trans (e3.trans ((congrArg (Ad (u x)) (X.J_rep r₁ hI)).symm.trans
      (congrFun (congrFun (CoreLean.WalkFamilies.J_gauge (f.quad z) u) μ) x).symm))
  have hs : X.A.SamePair Z ((f.quad z).gauge u) (f₂.quad z₂) :=
    ⟨⟨fun μ x => G.complexified.mul_mem (G.complexified.mul_mem (X.lieC (hu _)) (k₁.1 μ x)) (G.complexified.inv_mem (X.lieC (hu _))),
      fun μ ν x => (congrArg (Ad (u x)) (k₁.2 μ ν x)).trans (map_neg (RelativeAverage.AdL (u x)) _)⟩, k₂,
      admissible_QGamXT_gauge hG X.lieC hu (X.adm_rep hZ f.radii r₁).1, (X.adm_rep hZ f₂.radii r₂).1,
      fun μ x h1 h2 => hU μ x (X.Zm_fine Z h1) (X.Zm_fine Z h2), fun μ x hx => hJ μ x (X.Zm_interior Z hx)⟩
  refine createdTerm_gauge X.A X.hRX X.lieC X.bs_sub I.t_pos (f₂.dat 𝒱 hZ hZc) (f.dat 𝒱 hZ hZc) (f₂.dat_shift 𝒱 hZ hZc) (f.dat_shift 𝒱 hZ hZc) (I.reads_on Z) X.hE
    I.εW_pos I.εW_le I.cond.εV0 f₂.isFurther f.isFurther hu (fun b M _ v hv => ?_) (fun Y hY hYZ A hA => ?_) (fun Y hY hYZ A hA => ?_) ?_ ?_
  · rw [dat_χ, dat_χ, SmallPlaquettes.norm_Ad_unitary G hv]
  · -- the potentials of the localised action
    rw [dat_V, dat_V]
    have hYi : 𝒢.YIn (gset 𝒢.S n Y) (X.gs Z) := yIn_of_covers (X := X) hY subset_rfl hYZ
    have hAr : 𝒢.IsRealField 𝒞.g 𝔫.εf A := isRealField_of_small 𝒞.g_pos X.εf_pos subset_rfl (I.t_eq ▸ hA)
    unfold Wp
    rw [ite_eq_left hYi, ite_eq_left hYi, h]
    rcases hinv with h1 | hq
    · obtain rfl : u = fun _ => 1 := funext h1
      have e : AdF ((fun _ => 1) ∘ SFCov.ups (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n) A = A := funext fun μ => funext fun y => Ad_one (A μ y)
      rw [e, gaugePair_one]
    · exact ((((𝒱.clauses 𝒢).2.2.1 𝒞 f.Br f.hBr f.le_Br f.a₀ f.a₁ (f.radii.loc f.hBr) (X.gs Z) (X.zcond hZ hZc) _ hYi).1
        _ _ _ _ _ _ r₁ ((f.args z hz).anti (subset_union_left.trans hYi.2)) A hAr.1).2.2.1 (.inr hq) u hu (hAr.1.adField hu X.lieC)).1
  · -- the potentials of the terms of the operation
    refine f.setting.createdPot_pair f₂.setting I.κp_pos ((by norm_num : 3 ≤ 4).trans X.walks.2.1) (I.reads_on Z) hz hz₂ hu X.lieC
      (hinv.imp_right fun hq => ⟨f.real z hz hq, f₂.real z₂ hz₂ (hreal hq), fun i hi => I.inv i (CreatedInput.mem_on.1 hi).1⟩) (by rw [e₁]; exact k₁) (by rw [e₂]; exact k₂)
      (by rw [e₁, e₂]; exact hU) (by rw [e₁, e₂]; exact hJ) (f.rows_le z hz) (fun Y hY hYZ A hA i hi hiY b => ?_) hY hA
    obtain ⟨mid, hmid⟩ : ∃ mid : Quad (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) N,
      mid = ⟨(f₂.quad z₂).U, ((f.quad z).gauge u).K, ((f.quad z).gauge u).ψ, ((f.quad z).gauge u).p⟩ := ⟨_, rfl⟩
    have hsub : gset 𝒢.S n (i.hat ∪ (Y \ i.hat)) ⊆ X.gs Z := by
      rw [Finset.union_sdiff_of_subset hiY]
      exact subset_union_left.trans (yIn_of_covers (X := X) hY subset_rfl hYZ).2
    have h3 := I.rows (U' := mid.U) (v' := (0, mid.K, mid.ψ, mid.p)) hu ((f.setting.setting z hz Y hY hYZ A hA).data i hi hiY) hA.1 hA.2.2 (by
      rw [quad_eq_move, hmid]
      show Quad.EqOn _ ((pt (T := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) hG (X.Ur f.U) (f.coord z)).gauge u) _
      rw [e₁]
      exact ⟨fun _ _ => rfl, fun μ x h1 h2 => ⟨hU μ x (hsub h1) (hsub h2), rfl⟩, fun _ _ _ _ _ _ _ => rfl⟩) b
    refine Eq.trans ?_ h3
    rw [quad_eq_move, e₂]
    unfold rowsQ
    rw [hmid]
  · rw [e₁]; exact (X.adm_rep hZ f.radii r₁).1
  · rw [e₁, e₂]; exact hs

end CreatedFam

end FluctStep

end WalkFamilies
end CoreLean

end
