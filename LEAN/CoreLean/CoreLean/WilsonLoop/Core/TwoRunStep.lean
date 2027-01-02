module

public import CoreLean.WilsonLoop.Core.CurlAverage
public import CoreLean.WilsonLoop.Core.ParameterFamilySource
public import CoreLean.WilsonLoop.Core.ParameterFamilyTerms
public import CoreLean.WilsonLoop.Core.TwoFormAverageMap
public import CoreLean.WilsonLoop.Core.StraightFaceLift
public import CoreLean.WilsonLoop.Core.TwoRunFamilies
public import CoreLean.WilsonLoop.Core.TwoRunGeometry
public import CoreLean.WilsonLoop.Core.TwoRunMovedAverage

/-!
# A step of two runs

Run B has one more scale than run A. Both make the step from `a_n` to `a_{n+1}` in the torus
setting, at corresponding quadruples, with the operators with parameters of their walk families.

## Main definitions

* `firstFormLift`, `firstFormLiftT`: the maps `𝓛` and `𝓛ᵀ` between the finest lattices of the two
  runs; `Q^{(2)}_1` is `MultiscaleAverages.firstQ2` of `Core/TwoFormAverageMap.lean`.
* `SeqDom.IsLocalShift.sourceMap`, `quadMap`, `rowMap`: the map `Π` on sources in divergence form,
  on quadruples, and on the data of the layers.
* `TwoRunQuadruple`: the corresponding quadruples of a step of two runs over its geometry
  (`TwoRunGeometry`), and `TwoRunData`: the geometry with the quadruples.
* `TwoRunQuadruple.IsCrossAdmissible`: the admissibility of the quadruples at the exponent of the
  other run, a condition of the choice of the families and not of a step.
* `TwoRunFamilies`: the walk families of the operators of the two runs over a geometry, and
  `TwoRunFamilies.IsStepAt`: the operators which they give at a quadruple are those of a step.
* `TwoRunStep`: a step of two runs, with the walk families of its operators.
* `TwoRunStep.IsParameter`: the centres and the parameters of a step.

## Main statements

* `SeqDom.IsLocalShift.sourceMap_one_form`: `Π(0, 0, p') = (0, 0, 𝓛ᵀ p')`.
* `TwoRunStep.average_eq`: `M^{n+1}(U^B) = M^n(Ũ)`.

## Implementation notes

* **The set `Y`.**  The source fixes the set `σ` and has the quadruples on `Y(σ)`.  Here they are
  on a set `Y`, and the centres and parameters are those with `Y(σ) ⊆ Y`.  The source's setting is
  `Y = Y(σ)`, and `prop:two-run-remainder` asks for all centres and parameters in one `Y`.
* **The operators** are those of two families `ParameterFamilies`, at the exponents `β` for run A
  and `β₀` for run B.  A triple with (T1)-(T3) does not determine its operators, so the closeness of
  the families (the conclusion of `prop:two-run-families-second`) is a field.  So are (T1)-(T3) at
  both exponents (Core `def:operator-triple`).
* **The boundary of the parameters.**  The sources have the parameters with `|s(Δ)| ≤ e^{κ₁}`, and
  so has `IsParameterIn`.  The families are given for `|s(Δ)| < e^{κ'}` with a number `κ' > κ₁`
  (`TwoRunNumbers.κfam`), so that the operators are defined at the boundary
  (`TwoRunStep.IsParameter.isDefinedAtA`, `TwoRunStep.IsParameter.isDefinedAtB`).
* **The terms of the families** (`ParameterFamilies.HasWalkTerms`) are those of Core
  `prop:parameter-field`: walk families with first cubes of the radius `0`.  The bounds of the terms
  make the sums of the operators converge.
* **Real values.**  The operators are those of the real versions of the families (Core
  `lem:real-walk-families`(ii)): this is a condition of `TwoRunFamilies.IsStepAt` (`opsRealA`,
  `opsRealB`).  The source entries `(K, ψ, p)` of the quadruples of both runs are real at all sites.
  For run A this is asked (`TwoRunQuadruple.realA`): `𝓛ᵀp` has values in `𝔤` where the averages of
  `U^B` are regular, and the quadruples are not controlled far from `Y`.  Of the configurations only
  `U^B` is asked to be a gauge field at all bonds (`TwoRunQuadruple.gauge`).
* **What is asked beyond the source.**  The source has quadruples on `Y(σ)` and the canonical
  representative of `p`.  Here a quadruple is given at all sites, its source entries are real at
  all sites for both runs, and `p` vanishes far from `Y`.  It is not proved here that every
  quadruple of the source extends to one of this form with the same bounds.
* **Curvature.**  The only condition on the curvature of `U^B` is its size (`curvature`).

## References

* Supplement `def:two-run-step`, `def:two-run-families`, `prop:two-run-families-second`,
  `eq:divergence-source-map`, `eq:two-form-average`, `lem:form-lift`(iv).
* Core `def:parameter-operators`, `prop:parameter-field`, `def:operator-triple`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open ConcretePairing

variable {N : ℕ}

/-! ### The maps between the finest lattices of the two runs -/

namespace MultiscaleAverages

variable {h m k : ℕ}

/-- **The torus lift `𝓛`** of `1`-forms from `T^{(0)}` to `T^{(-1)}` (Supplement
`lem:form-lift`(iv)). -/
def firstFormLift (U : Config N (nn h m (k + 1) 0)) :
    Form1 N (nn h m k 0) →ₗ[ℂ] Form1 N (nn h m (k + 1) 0) :=
  straightLift U (Nat.succ_pos k) ⊤ ∘ₗ (Form1.castₗ (nn_succ_succ h m k 0)).symm.toLinearMap

/-- **The transpose `𝓛ᵀ`** of the torus lift, for the pairings of the two lattices with the weights
`1` and `L⁴` (Supplement `def:two-local-sequences`). -/
def firstFormLiftT (U : Config N (nn h m (k + 1) 0)) :
    Form1 N (nn h m (k + 1) 0) →ₗ[ℂ] Form1 N (nn h m k 0) :=
  transpose (pairForm1 (((2 * h + 1 : ℕ) : ℝ) : ℂ)) (pairForm1 1)
    (pairForm1_nondegenerate (by positivity)) (firstFormLift U)

end MultiscaleAverages

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages WalkBridge WalkLocal
  WalkFamilies WilsonLoop

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "lg" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

namespace Lattices.SeqDom.IsLocalShift

variable {A : SeqDom} (sh : A.IsLocalShift)

/-- **`Ũ = M(U^B)`** on the finest lattice of run A (Supplement `def:two-run-step`(ii)). -/
def averageMap (U : Config N (SequenceAverages.N0 sh.fine)) : Config N (SequenceAverages.N0 A) :=
  firstAverage (h := hS A) (m := A.mT) (k := A.k) (fun _ ↦ True) lg U

/-- **`Q₁`** for the two sequences (Supplement `def:two-local-sequences`(iv)). -/
def fieldMap (U : Config N (SequenceAverages.N0 sh.fine)) :
    Form1 N (SequenceAverages.N0 sh.fine) →ₗ[ℂ] Form1 N (SequenceAverages.N0 A) :=
  firstQ (h := hS A) (m := A.mT) (k := A.k) U

/-- **The map `Π` on sources in divergence form**, `(K, ψ, p) ↦ (Q^{(2)}_1K, Q'_1ψ, 𝓛ᵀp)`
(Supplement `eq:divergence-source-map`). -/
def sourceMap (U : Config N (SequenceAverages.N0 sh.fine))
    (s : Form2 N (SequenceAverages.N0 sh.fine) × Form0 N (SequenceAverages.N0 sh.fine) ×
      Form1 N (SequenceAverages.N0 sh.fine)) :
    Form2 N (SequenceAverages.N0 A) × Form0 N (SequenceAverages.N0 A) ×
      Form1 N (SequenceAverages.N0 A) :=
  (firstQ2 (h := hS A) (m := A.mT) (k := A.k) U s.1,
    SequenceOperators.firstQp (h := hS A) (m := A.mT) (k := A.k) U s.2.1,
    firstFormLiftT (h := hS A) (m := A.mT) (k := A.k) U s.2.2)

/-- The first component of the source map is the two-form average
(Supplement `eq:divergence-source-map`). -/
@[simp]
theorem sourceMap_fst (U : Config N (SequenceAverages.N0 sh.fine))
    (s : Form2 N (SequenceAverages.N0 sh.fine) × Form0 N (SequenceAverages.N0 sh.fine) ×
      Form1 N (SequenceAverages.N0 sh.fine)) :
    (sh.sourceMap U s).1 = firstQ2 (h := hS A) (m := A.mT) (k := A.k) U s.1 := rfl

/-- **`Π(0, 0, p') = (0, 0, 𝓛ᵀp')`** (Supplement `lem:two-run-parameter-operators`). -/
theorem sourceMap_one_form (U : Config N (SequenceAverages.N0 sh.fine))
    (p : Form1 N (SequenceAverages.N0 sh.fine)) :
    sh.sourceMap U (0, 0, p) =
      (0, 0, firstFormLiftT (h := hS A) (m := A.mT) (k := A.k) U p) := by
  refine Prod.ext (funext fun μ ↦ funext fun μ' ↦ ?_) (Prod.ext (map_zero
    (SequenceOperators.firstQp (h := hS A) (m := A.mT) (k := A.k) U)) rfl)
  have h : Q2step (hS A) A.mT (A.k + 1) 0 U 0 μ μ' = 0 := funext fun y ↦
    (Q2step_apply _ _ _ _ _).trans ((congrArg _ meanTransport_zero).trans (smul_zero _))
  exact (congrArg (Form0.castₗ (nn_succ_succ (hS A) A.mT A.k 0)) h).trans (map_zero _)

/-- **The quadruple `𝔮^A = (Ũ, Q^{(2)}_1K, Q'_1ψ, 𝓛ᵀp)`** of run A (Supplement
`def:two-run-step`(ii)). -/
def quadMap (Φ : Quad sh.fine N) : Quad A N where
  U := sh.averageMap Φ.U
  K := (sh.sourceMap Φ.U (Φ.K, Φ.ψ, Φ.p)).1
  ψ := (sh.sourceMap Φ.U (Φ.K, Φ.ψ, Φ.p)).2.1
  p := (sh.sourceMap Φ.U (Φ.K, Φ.ψ, Φ.p)).2.2

theorem isLayerBond_succ (hE : sh.E = Set.univ) {q : ℕ × Tor (ellT A.L A.mT) × Fin 4}
    (hq : SequenceIndex.IsLayerBond A q) :
    SequenceIndex.IsLayerBond sh.fine (q.1 + 1, q.2) := by
  have hΩ (j : ℕ) : sh.fine.Ω (j + 1) = A.Ω j := by
    rcases j.eq_zero_or_pos with rfl | hj
    · rw [sh.fine_Ω_one, hE, A.Ω_zero]
    · exact sh.fine_Ω_succ hj
  have hstep : step sh.fine (q.1 + 1) q.2.2 = step A q.1 q.2.2 :=
    congrArg (fun r : ℝ ↦ fun ν ↦ if ν = q.2.2 then (r : AddCircle (ellT A.L A.mT)) else 0)
      (A.sp_shift q.1)
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hq
  refine ⟨Nat.succ_le_succ h₁, (sh.fine_TL_succ _).symm ▸ h₂, ?_, ?_, ?_⟩
  · rwa [hΩ, hstep]
  · rwa [hΩ]
  · rwa [hΩ, hstep]

/-- **A bond of a layer of run A as a bond of the same layer of run B**, when `Ω^B_1 = 𝕋`
(Supplement `def:two-run-step`). -/
def layerBond (hE : sh.E = Set.univ) (c : LBond A) : LBond sh.fine :=
  ⟨(c.1.1 + 1, c.1.2), sh.isLayerBond_succ hE c.2⟩

/-- **The map `Π` on data**: the identity, read on the common layers (Supplement
`def:two-run-families`). -/
def rowMap (hE : sh.E = Set.univ) (ν : LBond sh.fine → Mat) : LBond A → Mat :=
  fun c ↦ ν (sh.layerBond hE c)

end Lattices.SeqDom.IsLocalShift

namespace WilsonLoop

namespace TwoRunNumbers

variable (ν : TwoRunNumbers)

/-- The families `E` have the numbers `ν`, at the exponent `b`. -/
structure IsNumbersOf {G : GaugeGroup N} {hG : G.LieInput} [NeZero N] {T : SeqDom} {m n : ℕ}
    (E : ParameterFamilies T hG m n ν.κfam) (b : ℝ) : Prop where
  L_eq : T.L = ν.L
  mM_eq : T.mM = ν.mw
  RW_eq : E.RW = ν.RW
  RX_eq : E.RX = ν.RX
  β_eq : E.β = b
  B_eq : E.B = ν.B
  δ_eq : E.δ = ν.δ
  ccube_eq : E.ccube = ν.ccube
  cE_eq : E.cE = ν.cE
  γ_eq : E.γ = ν.γ
  θ_eq : E.θ = ν.θ
  a₃_eq : E.a₃ = ν.a₃
  a₅_eq : E.a₅ = ν.a₅
  c₁₂_eq : E.c₁₂ = ν.c₁₂
  C₁₉_eq : E.C₁₉ = ν.C₁₉

end TwoRunNumbers

/-! ### The step -/

variable [NeZero N] {G : GaugeGroup N}

/-- **The conditions (T1)-(T3)** of Core `def:operator-triple` for the operators with parameters of
the families `E` at the quadruple `Φ`, at the exponent `b`, the constant `B` and the rate `θ`. -/
structure ParameterFamilies.IsTripleAt {hG : G.LieInput} {T : SeqDom} {m n : ℕ} {κ : ℝ}
    (E : ParameterFamilies T hG m n κ) (Yc : Set (Tor (ellT T.L T.mT)))
    (σ : Finset (Tor (ellT T.L T.mT))) (s : Tor (ellT T.L T.mT) → ℂ) (Φ : Quad T N) (b B θ : ℝ) :
    Prop where
  /-- (T1) and (T3). -/
  bounds : RetainedTripleSetOperatorBounds hG (ZSigma E.hD m n Yc σ) Φ.U
    (E.operators Yc σ s Φ) b B θ
  /-- (T2). -/
  hessian : RetainedTripleSetHessian hG (ZSigma E.hD m n Yc σ) Φ.U (E.operators Yc σ s Φ) b B θ

/-- **The terms of `G̃` act on the current of their source** (Core `prop:parameter-field`(ii), the
hypothesis of upstream's `pf_fixedPoints_at`): `K_ι(Φ) 𝔰 = K'_ι(Φ) f_𝔰`, and `K'_ι` reads the bonds
of the last cube only.  So `G̃(s) f_𝔰` is the operator with parameters of the family at `𝔰`. -/
def ParameterFamilies.ActsOnCurrents {hG : G.LieInput} {T : SeqDom} {m n : ℕ} {κ : ℝ}
    (E : ParameterFamilies T hG m n κ) : Prop :=
  ∃ K' : E.IT → Quad T N → Form1 N (SequenceAverages.N0 T) →L[ℂ] Form1 N (SequenceAverages.N0 T),
    (∀ i Φ, E.KT i Φ = (K' i Φ).comp (LinearMap.toContinuousLinearMap (fSource Φ.U))) ∧
    ∀ i Φ (Ω : Set (Site (SequenceAverages.N0 T))),
      (∀ μ x, x ∈ enl (E.ωT i).last.1 0 → x ∈ SequenceOperators.bondsOf Ω μ) →
        (K' i Φ).comp (LinearMap.toContinuousLinearMap (SequenceOperators.piF1 hG Ω)) = K' i Φ

/-- **The centres and the parameters in a set `Y`** (Core `def:parameter-operators`; Supplement
`def:two-run-step`(i)): the centre `Y_c` is a union of cubes of `π_n`, `σ` is a set of cubes
outside the centre, the parameters are at most `e^κ`, and `Y(σ) ⊆ Y`.  The parameters are complex;
the statements which the source has for real parameters ask it. -/
structure IsParameterIn (T : SeqDom) (m n : ℕ) (κ : ℝ) (Y Yc : Set (Tor (ellT T.L T.mT)))
    (σ : Finset (Tor (ellT T.L T.mT))) (s : Tor (ellT T.L T.mT) → ℂ) : Prop where
  /-- The centre is a union of cubes of `π_n`. -/
  centre : IsCellUnion T m n Yc
  /-- The cubes of `σ` carry a parameter. -/
  cells : (σ : Set (Tor (ellT T.L T.mT))) ⊆ paramCubes (S := T) m n Yc
  /-- `|s(Δ)| ≤ e^κ`. -/
  norm_le : ∀ c ∈ σ, ‖s c‖ ≤ Real.exp κ
  /-- `Y(σ) ⊆ Y`. -/
  region_subset : ParameterFamilies.region T m n Yc σ ⊆ Y

/-- **The operators with parameters map values in `𝔤` to values in `𝔤`** at real parameters and a
real quadruple (Core `lem:real-walk-families`(ii), for the families made real there). -/
structure ParameterFamilies.IsRealAt {hG : G.LieInput} {T : SeqDom} {m n : ℕ} {κ : ℝ}
    (E : ParameterFamilies T hG m n κ) (Yc : Set (Tor (ellT T.L T.mT)))
    (σ : Finset (Tor (ellT T.L T.mT))) (s : Tor (ellT T.L T.mT) → ℂ) (Φ : Quad T N) : Prop where
  /-- `H(s)` maps data in `𝔤` to forms in `𝔤`. -/
  lift : ∀ η, (∀ c, η c ∈ G.lie) → ∀ μ x, ((E.operators Yc σ s Φ).H η).val μ x ∈ G.lie
  /-- `H₀(s)` maps data in `𝔤` to forms in `𝔤`. -/
  lift₀ : ∀ η, (∀ c, η c ∈ G.lie) → ∀ μ x, ((E.operators Yc σ s Φ).H₀ η).val μ x ∈ G.lie
  /-- `G̃(s)` maps forms in `𝔤` to forms in `𝔤`. -/
  green : ∀ g, (∀ μ x, g.val μ x ∈ G.lie) →
    ∀ μ x, ((E.operators Yc σ s Φ).green g).val μ x ∈ G.lie

/-- **The entries `(K, ψ, p)` of a quadruple have values in `𝔤`**, and `K` is antisymmetric
(Supplement `def:two-run-step`(ii)). -/
structure IsRealSource (G : GaugeGroup N) {T : SeqDom} (Φ : Quad T N) : Prop where
  /-- `K` has values in `𝔤`. -/
  K_mem : ∀ μ μ' x, Φ.K μ μ' x ∈ G.lie
  /-- `K` is antisymmetric. -/
  K_skew : ∀ μ μ' x, Φ.K μ μ' x = -Φ.K μ' μ x
  /-- `ψ` has values in `𝔤`. -/
  ψ_mem : ∀ x, Φ.ψ x ∈ G.lie
  /-- `p` has values in `𝔤`. -/
  p_mem : ∀ μ x, Φ.p μ x ∈ G.lie

/-- **The corresponding quadruples of a step of two runs** (Supplement `def:two-run-step`(ii), (iv))
over the geometry `Γ`, on its set `Y`: the quadruple `𝔮^B` of run B, and its image `𝔮^A` in run A.
They are admissible at the exponents of the families, `𝔮^A` at `β` and `𝔮^B` at `β₀`.  The source
asks both exponents for both; the other two cases are `TwoRunQuadruple.IsCrossAdmissible`. -/
structure TwoRunQuadruple (G : GaugeGroup N) {ν : TwoRunNumbers} (Γ : TwoRunGeometry ν) where
  /-- The quadruple `𝔮^B = (U^B, K, ψ, p)`. -/
  quadB : Quad Γ.shift.fine N
  /-- `U^B` is a gauge field. -/
  gauge : LatticeKappa.IsGField G quadB.U
  /-- The entries `(K, ψ, p)` of `𝔮^B` have values in `𝔤`. -/
  realB : IsRealSource G quadB
  /-- The entries `(Q^{(2)}_1K, Q'_1ψ, 𝓛ᵀp)` of `𝔮^A` have values in `𝔤`. -/
  realA : IsRealSource G (Γ.shift.quadMap quadB)
  /-- `p` is extended by zero beyond the distance `3a₀` of `Y`. -/
  p_eq_zero : ∀ μ x, (∀ y ∈ Γ.Y, 3 * a0 Γ.A < dist (Γ.shift.fine.ef x) y) → quadB.p μ x = 0
  /-- `𝔮^A` is admissible on `Y`. -/
  admA : WalkFamilies.Admissible Γ.hDA ν.RW
    (QXT (S := Γ.A) (hM := Γ.hM) (hR := Γ.hR) G ν.ccube ν.cE ν.RX ν.γ ν.β)
    (Γ.A.ef ⁻¹' Γ.Y) (Γ.shift.quadMap quadB)
  /-- `𝔮^B` is admissible on `Y`. -/
  admB : WalkFamilies.Admissible Γ.hDB ν.RW
    (QXT (S := Γ.shift.fine) (hM := Γ.hM) (hR := Γ.hR) G ν.ccube ν.cE ν.RX ν.γ ν.β₀)
    (Γ.shift.fine.ef ⁻¹' Γ.Y) quadB
  /-- The bound `γ` of `𝔰 = (K, ψ, p)`. -/
  γ : ℝ
  /-- `‖𝔰‖_{β₀,1} ≤ γ` on `Y`. -/
  source_le : retainedTripleSetSourceNorm (S := Γ.shift.fine) Γ.Y quadB.U (fun _ ↦ 1) ν.β₀
    (quadB.K, quadB.ψ, quadB.p) ≤ γ
  /-- The bound of `p` holds at all bonds. -/
  p_le : ∀ μ x, sp Γ.A.L Γ.A.k Γ.n ^ 3 * ‖quadB.p μ x‖ ≤ γ
  /-- The bound `α` of the curvature. -/
  α : ℝ
  /-- `0 ≤ α`. -/
  α_nonneg : 0 ≤ α
  /-- `α ≤ 1`. -/
  α_le_one : α ≤ 1
  /-- `|U^B(∂p) - 1| ≤ α (a_{-1}/a_n)²` in `Y`. -/
  curvature : BlockHolonomies.PlaqBoundHS quadB.U (Γ.shift.fine.ef ⁻¹' Γ.Y)
    (α * (a0 Γ.shift.fine / sp Γ.A.L Γ.A.k Γ.n) ^ 2)

/-- **The quadruples are admissible also at the exponent of the other run**: `𝔮^A` at `β₀` and
`𝔮^B` at `β`.  With `TwoRunQuadruple.admA` and `TwoRunQuadruple.admB` this is the condition of
Supplement `def:two-run-step`(ii), at both exponents for both runs.  The families of a step are
chosen for such quadruples. -/
structure TwoRunQuadruple.IsCrossAdmissible {G : GaugeGroup N} {ν : TwoRunNumbers}
    {Γ : TwoRunGeometry ν} (q : TwoRunQuadruple G Γ) : Prop where
  /-- `𝔮^A` is admissible on `Y` at the exponent `β₀`. -/
  admA : WalkFamilies.Admissible Γ.hDA ν.RW
    (QXT (S := Γ.A) (hM := Γ.hM) (hR := Γ.hR) G ν.ccube ν.cE ν.RX ν.γ ν.β₀)
    (Γ.A.ef ⁻¹' Γ.Y) (Γ.shift.quadMap q.quadB)
  /-- `𝔮^B` is admissible on `Y` at the exponent `β`. -/
  admB : WalkFamilies.Admissible Γ.hDB ν.RW
    (QXT (S := Γ.shift.fine) (hM := Γ.hM) (hR := Γ.hR) G ν.ccube ν.cE ν.RX ν.γ ν.β)
    (Γ.shift.fine.ef ⁻¹' Γ.Y) q.quadB

/-- **The geometry and the quadruples of a step of two runs** (Supplement `def:two-run-step`): the
data of `TwoRunStep` other than the operators. -/
structure TwoRunData (G : GaugeGroup N) (ν : TwoRunNumbers) extends TwoRunGeometry ν,
  TwoRunQuadruple G toTwoRunGeometry

/-- The set `Y(σ)` is the same for the two runs. -/
theorem region_fine_succ {A : SeqDom} (sh : A.IsLocalShift) (m n : ℕ)
    (Yc : Set (Tor (ellT A.L A.mT))) (σ : Finset (Tor (ellT A.L A.mT))) :
    ParameterFamilies.region sh.fine m (n + 1) Yc σ = ParameterFamilies.region A m n Yc σ := by
  unfold ParameterFamilies.region
  rw [piSide_fine_succ]

/-- **The walk families of the operators with parameters of both runs** over a geometry (Supplement
`def:two-run-step`(iii); Core `def:parameter-operators`), with the numbers `ν`.  They depend on the
geometry and not on the quadruples, at which their terms are read. -/
structure TwoRunFamilies (hG : G.LieInput) {ν : TwoRunNumbers} (Γ : TwoRunGeometry ν) where
  /-- The walk families of run A. -/
  famA : ParameterFamilies Γ.A hG Γ.m Γ.n ν.κfam
  /-- The walk families of run B. -/
  famB : ParameterFamilies Γ.shift.fine hG Γ.m (Γ.n + 1) ν.κfam
  /-- The numbers of the families of run A, at the exponent `β`. -/
  numA : ν.IsNumbersOf famA ν.β
  /-- The numbers of the families of run B, at the exponent `β₀`. -/
  numB : ν.IsNumbersOf famB ν.β₀
  /-- The Dirichlet domain of the families of run A. -/
  ΩDA_eq : famA.ΩD = Γ.ΩD
  /-- The Dirichlet domain of the families of run B. -/
  ΩDB_eq : famB.ΩD = Γ.ΩD
  /-- The families of run A are families of walk terms. -/
  termsA : famA.HasWalkTerms
  /-- The families of run B are families of walk terms. -/
  termsB : famB.HasWalkTerms
  /-- The terms of `G̃` of run A act on currents. -/
  actsA : famA.ActsOnCurrents
  /-- The terms of `G̃` of run B act on currents. -/
  actsB : famB.ActsOnCurrents

/-- **The families give the operators of a step at the quadruples `q`** (Supplement
`prop:two-run-families-second`, `lem:two-run-parameter-operators`; Core `lem:real-walk-families`):
the families of the two runs are close, the operators with parameters satisfy (T1)-(T3) at both
exponents, and they are real at real parameters. -/
structure TwoRunFamilies.IsStepAt {hG : G.LieInput} {ν : TwoRunNumbers} {Γ : TwoRunGeometry ν}
    (F : TwoRunFamilies hG Γ) (q : TwoRunQuadruple G Γ) : Prop where
  /-- The families of `H` are close (`prop:two-run-families-second`). -/
  closeH : AreCloseFamiliesAt Γ.shift (dataKind Γ.shift.fine) (fieldKind1 ν.β)
    (Γ.shift.rowMap Γ.E_eq) (Γ.shift.fieldMap q.quadB.U) Γ.Y F.famA.ωH F.famA.KH F.famB.ωH F.famB.KH
    (Γ.shift.quadMap q.quadB) q.quadB (-1) ν.B
    (ν.Cfam * (a0 Γ.A / sp Γ.A.L Γ.A.k Γ.n) ^ ν.γu) ν.δfam
  /-- The families of `H₀` are close. -/
  closeH₀ : AreCloseFamiliesAt Γ.shift (dataKind Γ.shift.fine) (fieldKind1 ν.β)
    (Γ.shift.rowMap Γ.E_eq) (Γ.shift.fieldMap q.quadB.U) Γ.Y F.famA.ω₀ F.famA.K₀ F.famB.ω₀ F.famB.K₀
    (Γ.shift.quadMap q.quadB) q.quadB (-1) ν.B
    (ν.Cfam * (a0 Γ.A / sp Γ.A.L Γ.A.k Γ.n) ^ ν.γu) ν.δfam
  /-- The families of `G̃` are close on sources in divergence form. -/
  closeG : AreCloseFamiliesAt Γ.shift (divKind ν.β₀) (fieldKind1 ν.β)
    (Γ.shift.sourceMap q.quadB.U) (Γ.shift.fieldMap q.quadB.U) Γ.Y F.famA.ωT F.famA.KT F.famB.ωT
    F.famB.KT (Γ.shift.quadMap q.quadB) q.quadB 1 ν.B
    (ν.Cfam * (a0 Γ.A / sp Γ.A.L Γ.A.k Γ.n) ^ ν.γu) ν.δfam
  /-- (T1)-(T3) for run A at both exponents. -/
  tripleA : ∀ Yc σ s, IsParameterIn Γ.A Γ.m Γ.n ν.κ Γ.Y Yc σ s → ∀ b, b = ν.β ∨ b = ν.β₀ →
    F.famA.IsTripleAt Yc σ s (Γ.shift.quadMap q.quadB) b ν.Bs ν.θ
  /-- (T1)-(T3) for run B at both exponents. -/
  tripleB : ∀ Yc σ s, IsParameterIn Γ.A Γ.m Γ.n ν.κ Γ.Y Yc σ s → ∀ b, b = ν.β ∨ b = ν.β₀ →
    F.famB.IsTripleAt Yc σ s q.quadB b ν.Bs ν.θ
  /-- The operators of run A are real at real parameters. -/
  opsRealA : ∀ Yc σ s, IsParameterIn Γ.A Γ.m Γ.n ν.κ Γ.Y Yc σ s → (∀ c ∈ σ, (s c).im = 0) →
    F.famA.IsRealAt Yc σ s (Γ.shift.quadMap q.quadB)
  /-- The operators of run B are real at real parameters. -/
  opsRealB : ∀ Yc σ s, IsParameterIn Γ.A Γ.m Γ.n ν.κ Γ.Y Yc σ s → (∀ c ∈ σ, (s c).im = 0) →
    F.famB.IsRealAt Yc σ s q.quadB

/-- **A step of two runs** (Supplement `def:two-run-step`): the geometry and the quadruples of
`TwoRunData`, with the walk families of the operators with parameters of both runs, which give the
operators of a step at these quadruples (see the implementation notes). -/
structure TwoRunStep (hG : G.LieInput) (ν : TwoRunNumbers) extends TwoRunData G ν,
  TwoRunFamilies hG toTwoRunGeometry,
  TwoRunFamilies.IsStepAt toTwoRunFamilies toTwoRunQuadruple

/-- The step of families which give the operators at a quadruple. -/
def TwoRunFamilies.toStep {hG : G.LieInput} {ν : TwoRunNumbers} {Γ : TwoRunGeometry ν}
    (F : TwoRunFamilies hG Γ) (q : TwoRunQuadruple G Γ) (h : F.IsStepAt q) : TwoRunStep hG ν where
  toTwoRunGeometry := Γ
  toTwoRunQuadruple := q
  toTwoRunFamilies := F
  toIsStepAt := h

namespace TwoRunStep

variable {hG : G.LieInput} {ν : TwoRunNumbers} (T : TwoRunStep hG ν)

/-- The spacing `a_n` of the step. -/
def spacing : ℝ := sp T.A.L T.A.k T.n

/-- **`ε_n = (a₀/a_n)^{γ_u}`** (Supplement `def:two-run-step`). -/
def ε : ℝ := (a0 T.A / T.spacing) ^ ν.γu

/-- The quadruple `𝔮^A` of run A. -/
def quadA : Quad T.A N := T.shift.quadMap T.quadB

theorem spacing_pos : 0 < T.spacing := Lattices.sp_pos T.A.Lpos _

theorem ε_pos : 0 < T.ε :=
  Real.rpow_pos_of_pos (div_pos (a0_pos T.A) T.spacing_pos) _

/-- The number `γ` is nonnegative. -/
theorem γ_nonneg : 0 ≤ T.γ :=
  (mul_nonneg (pow_nonneg T.spacing_pos.le 3) (norm_nonneg _)).trans (T.p_le 0 0)

/-- At the scale of run B the curvature bound of Supplement `def:two-run-step`(iv)
is nonnegative and meets the smallness condition for the first average and the form lift
in `prop:two-run-gradients` when `4096 √N α ≤ 1`. -/
theorem plaqThreshold_bounds (hα : 4096 * Real.sqrt N * T.α ≤ 1) :
    0 ≤ T.α / ((T.A.L : ℝ) ^ (T.n + 1)) ^ 2 ∧
    4096 * Real.sqrt N * (2 * (hS T.A : ℝ) + 1) ^ 2 *
      (T.α / ((T.A.L : ℝ) ^ (T.n + 1)) ^ 2) ≤ 1 := by
  refine ⟨div_nonneg T.α_nonneg (sq_nonneg _), ?_⟩
  have hL : (2 * (hS T.A : ℝ) + 1) = T.A.L := by exact_mod_cast (SequenceAverages.L_eq T.A).symm
  have hpow : T.A.L ≤ T.A.L ^ (T.n + 1) := Nat.le_self_pow T.n.succ_ne_zero _
  rw [hL, ← mul_div_assoc, div_le_one (by have := T.A.Lpos; positivity), mul_right_comm]
  exact (mul_le_of_le_one_left (sq_nonneg _) hα).trans
    (by exact_mod_cast Nat.pow_le_pow_left hpow 2)

/-- **The centres and the parameters of the step** (Supplement `def:two-run-step`(i)). -/
def IsParameter (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
    (s : Tor (ellT T.A.L T.A.mT) → ℂ) : Prop := IsParameterIn T.A T.m T.n ν.κ T.Y Yc σ s

/-! #### The operators with parameters are defined -/

theorem isDefinedAt_of {T' : SeqDom} {m n : ℕ} {ΩD : Set (Tor (ellT T'.L T'.mT))}
    {hM : 12 ≤ T'.L ^ T'.mM} {hR : 12 * T'.L ≤ T'.R} {hD : GridDirichlet T' hM hR ΩD} {b : ℝ}
    {E : ParameterFamilies T' hG m n ν.κfam} (num : ν.IsNumbersOf E b) (hΩ : E.ΩD = ΩD)
    {Φ : Quad T' N} (hΦ : IsRealSource G Φ) {Y Yc : Set (Tor (ellT T'.L T'.mT))}
    {σ : Finset (Tor (ellT T'.L T'.mT))} {s : Tor (ellT T'.L T'.mT) → ℂ}
    (adm : WalkFamilies.Admissible hD ν.RW
      (QXT (hM := hM) (hR := hR) G ν.ccube ν.cE ν.RX ν.γ b) (T'.ef ⁻¹' Y) Φ)
    (cells : (σ : Set (Tor (ellT T'.L T'.mT))) ⊆ paramCubes (S := T') m n Yc)
    (hs : ∀ c ∈ σ, ‖s c‖ ≤ Real.exp ν.κ)
    (hY : ParameterFamilies.region T' m n Yc σ ⊆ Y) : E.IsDefinedAt Yc σ s Φ where
  cells := cells
  norm_lt c hc := (hs c hc).trans_lt (Real.exp_lt_exp.2 ν.κ_lt_κfam)
  lie := by
    have h (X : Matrix (Fin N) (Fin N) ℂ) (hX : X ∈ G.lie) : X ∈ G.lieC := G.lie_subset_lieC hX
    exact ⟨fun _ _ ↦ h _ G.zero_mem_lie, fun _ _ _ ↦ h _ (hΦ.K_mem _ _ _), fun _ ↦ h _ (hΦ.ψ_mem _),
      fun _ _ ↦ h _ (hΦ.p_mem _ _)⟩
  skew := hΦ.K_skew
  adm := by
    subst hΩ
    rw [← num.RW_eq, ← num.ccube_eq, ← num.cE_eq, ← num.RX_eq, ← num.γ_eq, ← num.β_eq] at adm
    exact adm.mono fun x hx ↦ hY hx

variable {T}

section Parameter

variable {Yc : Set (Tor (ellT T.A.L T.A.mT))} {σ : Finset (Tor (ellT T.A.L T.A.mT))}
  {s : Tor (ellT T.A.L T.A.mT) → ℂ} (h : T.IsParameter Yc σ s)
include h

/-- **The operators with parameters of run A are defined**, also for `|s(Δ)| = e^{κ₁}`: the
families are defined up to `κ' > κ₁`. -/
theorem IsParameter.isDefinedAtA : T.famA.IsDefinedAt Yc σ s T.quadA :=
  isDefinedAt_of T.numA T.ΩDA_eq T.realA T.admA h.cells h.norm_le h.region_subset

/-- **The operators with parameters of run B are defined**, also for `|s(Δ)| = e^{κ₁}`. -/
theorem IsParameter.isDefinedAtB : T.famB.IsDefinedAt Yc σ s T.quadB :=
  isDefinedAt_of T.numB T.ΩDB_eq T.realB T.admB
    ((paramCubes_fine_succ T.shift T.m T.n Yc).symm ▸ h.cells) h.norm_le
    (region_fine_succ T.shift T.m T.n Yc σ ▸ h.region_subset)

end Parameter

variable (T) in
/-- **At the corresponding quadruples the averages to `T^{(n)}` agree**, `M^{n+1}(U^B) = M^n(Ũ)`
(Supplement `prop:two-run-remainder`(i)). -/
theorem average_eq (j : ℕ) :
    (Mpow (hS T.A) T.A.mT (T.A.k + 1) (fun _ ↦ True) lg T.quadB.U (j + 1)).cast
        (nn_succ_succ (hS T.A) T.A.mT T.A.k j) =
      Mpow (hS T.A) T.A.mT T.A.k (fun _ ↦ True) lg T.quadA.U j :=
  Mpow_succ_cast _ _ T.quadB.U j

end TwoRunStep

end WilsonLoop
end CoreLean
