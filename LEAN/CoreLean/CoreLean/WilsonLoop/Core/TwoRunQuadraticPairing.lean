module

public import CoreLean.ParamBackground
public import CoreLean.RetainedTripleSetWeightedCorrections
public import CoreLean.WilsonLoop.Core.PullBackPairs
public import CoreLean.WilsonLoop.Core.SourceMapLocality
public import CoreLean.WilsonLoop.Core.TwoRunRowEquiv

/-!
# The quadratic defect of two runs, tested against a one-form

The residual of Supplement `eq:parameter-residual` contains the difference
`𝓛ᵀΔ^{(2)B}X - Δ^{(2)A}Q₁X` of the quadratic operators of the two runs.  Its pairing with a
`1`-form `δ` of run A is computed here from the currents and the lifts `H(s)` of the two runs,
before the Green operator of run A is applied.

## Main statements

* `Lattices.SeqDom.IsLocalShift.pairForm1_firstFormLiftT`: `⟨𝓛ᵀp, δ⟩_A = ⟨p, 𝓛δ⟩_B` for the
  pairings with the weights `a₀⁴` and `a₋₁⁴`; `TwoRunStep.pairForm1_firstFormLiftT` is the case of
  a step.
* `WalkLocal.pairForm1_retainedTripleSetQuadraticOperator`: the polarisation
  `⟨Δ^{(2)}A, W⟩ = 2⟨H 𝖢^{(2)}(A, W), 𝐉⟩` on the rows of a set, for one sequence.
* `TwoRunStep.exists_layer_datum_eq`: every datum on the whole layers of run A is the restriction
  of one on those of run B, also on the rows of the sets `Z(σ)`.
* `TwoRunStep.exists_rowsA_eq`: the same for a datum given on the rows of run A only.
* `TwoRunStep.exists_retainedTripleSetQuadratic_symm`: the forms `𝖢^{(2)}` of the two runs are
  symmetric on the rows of `Z(σ)`, for `c_□` small.
* `TwoRunStep.pairForm1_quadratic_defect_eq`: the pairing of `δ` with the difference of the two
  quadratic operators.

## Implementation notes

The datum `ν_δ = 𝖢^{(2)A}(Q₁X, δ)` on the rows of run A determines a datum `η` on the
rows of run B by `TwoRunStep.rowEquiv`. The last term of the identity contains
`𝖢^{(2)B}(X, 𝓛δ) - η`. Identifying this difference with `Qᴬr₁^{(2)}(X, 𝓛δ)` as in the
source is a separate step.

## References

* Supplement `prop:two-run-parameter-fields`, `eq:parameter-residual`, `lem:moved-average`,
  `lem:form-lift`, `def:two-local-sequences`.
* Core `def:constraint-field`, `def:operator-triple`.
-/

public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages PairConcrete
  ConcretePairing WalkLocal WalkFamilies

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The transpose of the torus lift -/

/-- **`⟨𝓛ᵀp, δ⟩ = ⟨p, 𝓛δ⟩`** for the pairings of two lattices whose spacings have the ratio `L`
(Supplement `def:two-local-sequences`(ii), `lem:form-lift`(iv)). -/
theorem MultiscaleAverages.pairForm1_firstFormLiftT {h m k : ℕ} (U : Config N (nn h m (k + 1) 0))
    (a : ℂ) (p : Form1 N (nn h m (k + 1) 0)) (δ : Form1 N (nn h m k 0)) :
    pairForm1 (a * ((2 * h + 1 : ℕ) : ℂ)) (firstFormLiftT U p) δ =
      pairForm1 a p (firstFormLift U δ) := by
  obtain ⟨B, rfl⟩ := (Form1.castₗ (nn_succ_succ h m k 0)).surjective δ
  rw [firstFormLiftT_eq]
  refine (pairForm1_cast_cast (nn_succ_succ h m k 0) _ _ B).trans
    ((pairForm1_straightLiftT (V := U) (Nat.succ_pos k) ⊤ a p B).trans ?_)
  simp [firstFormLift]

namespace Lattices.SeqDom.IsLocalShift

variable {A : SeqDom} (sh : A.IsLocalShift)

/-- **`⟨𝓛ᵀp, δ⟩_A = ⟨p, 𝓛δ⟩_B`** for the pairings of the finest lattices of the two runs, with the
weights `a₀⁴` and `a₋₁⁴` (Supplement `def:two-local-sequences`(ii), `lem:form-lift`). -/
theorem pairForm1_firstFormLiftT (U : Config N (SequenceAverages.N0 sh.fine))
    (p : Form1 N (SequenceAverages.N0 sh.fine)) (δ : Form1 N (SequenceAverages.N0 A)) :
    pairForm1 (aC A) (firstFormLiftT (h := hS A) (m := A.mT) (k := A.k) U p) δ =
      pairForm1 (aC sh.fine) p (firstFormLift (h := hS A) (m := A.mT) (k := A.k) U δ) := by
  rw [sh.aC_eq_mul_aC_fine, mul_comm]
  exact MultiscaleAverages.pairForm1_firstFormLiftT (h := hS A) (m := A.mT) (k := A.k) U
    (aC sh.fine) p δ

end Lattices.SeqDom.IsLocalShift

/-! ### The quadratic operator of one sequence -/

/-- **The polarisation of `Δ^{(2)}`** on the rows of a set `Z`,
`⟨Δ^{(2)}A, W⟩ = 2⟨H 𝖢^{(2)}(A, W), 𝐉⟩` (Core `def:operator-triple`, Supplement
`prop:two-run-parameter-fields`).  The symmetry of `𝖢^{(2)}` is assumed at the two forms `A`, `W`
only. -/
theorem WalkLocal.pairForm1_retainedTripleSetQuadraticOperator [NeZero N] {S : SeqDom}
    {G : GaugeGroup N} (hG : G.LieInput) (Z : Set (Tor (ellT S.L S.mT)))
    (V : Config N (SequenceAverages.N0 S)) (J : Form1 N (SequenceAverages.N0 S))
    (op : RetainedTripleSetOperators hG Z) {A W : Form1 N (SequenceAverages.N0 S)}
    (hSym : retainedTripleSetQuadratic Z V A W = retainedTripleSetQuadratic Z V W A) :
    pairForm1 (aC S) (retainedTripleSetQuadraticOperator hG Z V J op A) W =
      2 * pairForm1 (aC S) (retainedTripleSetLift hG Z op (retainedTripleSetQuadratic Z V A W))
        J := by
  refine (symOp_spec A W).trans ?_
  change (2 : ℂ)⁻¹ *
    (2 * pairForm1 (aC S) (retainedTripleSetLift hG Z op (retainedTripleSetQuadratic Z V A W)) J +
      2 * pairForm1 (aC S) (retainedTripleSetLift hG Z op (retainedTripleSetQuadratic Z V W A)) J) =
    _
  rw [← hSym]
  ring

/-! ### The symmetry of the quadratic forms -/

/-- `12L² ≤ M_w` for `L ≥ 12` and `M_w = L^{m_w}` with `m_w ≥ 3` (Core `def:block-size`). -/
theorem Lattices.SeqDom.twelve_mul_sq_le (T : SeqDom) (h₃ : 3 ≤ T.mM) (hL : 12 ≤ T.L) :
    12 * (T.L : ℝ) ^ 2 ≤ ((T.L ^ T.mM : ℕ) : ℝ) := by
  have h : 12 * T.L ^ 2 ≤ T.L ^ T.mM :=
    calc 12 * T.L ^ 2 ≤ T.L * T.L ^ 2 := Nat.mul_le_mul_right _ hL
      _ = T.L ^ 3 := by ring
      _ ≤ T.L ^ T.mM := Nat.pow_le_pow_right T.Lpos h₃
  exact_mod_cast h

/-- **The form `𝖢^{(2)}` is symmetric on the rows of `Z(σ)`** at the quadruples of families with
`c_□` small for `L` and `G` (Core `prop:relative-average`(i), `def:constraint-field`): the
configuration is small there, and the averages of the rows are analytic at `0`. -/
theorem WilsonLoop.ParameterFamilies.exists_retainedTripleSetQuadratic_symm [NeZero N]
    {G : GaugeGroup N} (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) {L : ℕ}
    (hL : 3 ≤ L) :
    ∃ c > 0, ∀ {hG : G.LieInput} {T : SeqDom} {m n : ℕ} {κ : ℝ} (E : ParameterFamilies T hG m n κ),
      T.L = L → 2 ≤ T.mM → 12 * (T.L : ℝ) ^ 2 ≤ ((T.L ^ T.mM : ℕ) : ℝ) →
      0 ≤ E.ccube → E.ccube ≤ c →
      ∀ {Yc : Set (Tor (ellT T.L T.mT))} {σ : Finset (Tor (ellT T.L T.mT))}
        {s : Tor (ellT T.L T.mT) → ℂ} {Φ : Quad T N}, E.IsDefinedAt Yc σ s Φ →
      ∀ Z W, retainedTripleSetQuadratic (ZSigma E.hD m n Yc σ) Φ.U Z W =
        retainedTripleSetQuadratic (ZSigma E.hD m n Yc σ) Φ.U W Z := by
  obtain ⟨c, ε, C₂, C₃, C_Q, C_K, hc, -, -, -, -, -, hRow⟩ :=
    retainedTripleSet_remainder_row_bounds G hGc hconn L hL
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  refine ⟨min (1 / 512) (c / (10 * (L : ℝ) ^ 4)), by positivity, ?_⟩
  intro hG T m n κ E hTL hm h12 h₀ hle Yc σ s Φ hdef
  subst hTL
  have hα : 10 * (T.L : ℝ) ^ 4 * E.ccube ≤ c := by
    have h := hle.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at h
  have hα₁ : (T.L : ℝ) ^ 3 * E.ccube ≤ 10 * (T.L : ℝ) ^ 4 * E.ccube := by
    refine mul_le_mul_of_nonneg_right ?_ h₀
    have : (T.L : ℝ) ^ 3 ≤ (T.L : ℝ) ^ 4 := pow_le_pow_right₀ hL₁ (by norm_num)
    have : (0 : ℝ) ≤ (T.L : ℝ) ^ 4 := by positivity
    linarith
  have hRM : 4 * T.L ≤ T.R * T.L ^ T.mM := by
    have := Nat.mul_le_mul E.hR E.hM
    omega
  have hBg := triple_background E.hD E.hR h12 (hle.trans (min_le_left _ _)) hdef.adm False not_false
  exact retainedTripleSetQuadratic_symm _ _ (hRow T rfl hm hRM _ _ _ _ _ (by positivity)
    (by linarith) (by positivity) (by linarith) hBg)

/-! ### The quadratic operators of two runs -/

namespace WilsonLoop.TwoRunStep

variable [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}
  (T : TwoRunStep hG ν)

/-- **`⟨𝓛ᵀp, δ⟩_A = ⟨p, 𝓛δ⟩_B`** at the configuration `U^B` of a step of two runs (Supplement
`lem:form-lift`, `prop:two-run-parameter-fields`). -/
theorem pairForm1_firstFormLiftT (p : Form1 N (SequenceAverages.N0 T.shift.fine))
    (δ : Form1 N (SequenceAverages.N0 T.A)) :
    pairForm1 (aC T.A)
        (firstFormLiftT (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U p) δ =
      pairForm1 (aC T.shift.fine) p
        (firstFormLift (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U δ) :=
  T.shift.pairForm1_firstFormLiftT T.quadB.U p δ

omit T in
/-- **The forms `𝖢^{(2)}` of the two runs are symmetric on the rows of `Z(σ)`** (Supplement, the
proof of `prop:two-run-parameter-fields`), at every step whose number `c_□` is small for `L` and `G`
and at all its parameters. -/
theorem exists_retainedTripleSetQuadratic_symm (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) :
    ∃ c > 0, ∀ {ν : TwoRunNumbers} (T : TwoRunStep hG ν), ν.L = L → 0 ≤ ν.ccube → ν.ccube ≤ c →
      ∀ {Yc : Set (Tor (ellT T.A.L T.A.mT))} {σ : Finset (Tor (ellT T.A.L T.A.mT))}
        {s : Tor (ellT T.A.L T.A.mT) → ℂ}, T.IsParameter Yc σ s →
      (∀ Z W, retainedTripleSetQuadratic (S := T.A) (T.zA Yc σ) T.quadA.U Z W =
        retainedTripleSetQuadratic (S := T.A) (T.zA Yc σ) T.quadA.U W Z) ∧
      ∀ Z W, retainedTripleSetQuadratic (S := T.shift.fine) (T.zB Yc σ) T.quadB.U Z W =
        retainedTripleSetQuadratic (S := T.shift.fine) (T.zB Yc σ) T.quadB.U W Z := by
  by_cases hL : 3 ≤ L
  swap
  · exact ⟨1, one_pos, fun T h ↦ absurd ((T.L_eq.trans h) ▸ T.A.three_le_L) hL⟩
  obtain ⟨c, hc, H⟩ :=
    ParameterFamilies.exists_retainedTripleSetQuadratic_symm (G := G) hGc hconn hL
  refine ⟨c, hc, fun {ν} T hν h₀ hle {Yc σ s} hs ↦ ?_⟩
  have h₃ := T.termsA.three_le
  have h12 := T.A.twelve_mul_sq_le h₃ T.twelve_le_L
  have hTL := T.L_eq.trans hν
  exact ⟨H T.famA hTL (by omega) h12 (T.numA.ccube_eq ▸ h₀) (T.numA.ccube_eq ▸ hle)
      hs.isDefinedAtA,
    H T.famB hTL (by exact (by omega : 2 ≤ T.A.mM)) h12 (T.numB.ccube_eq ▸ h₀)
      (T.numB.ccube_eq ▸ hle) hs.isDefinedAtB⟩

variable (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
  (s : Tor (ellT T.A.L T.A.mT) → ℂ)

/-- **A datum on the whole layers of run A is one of run B**, and on the rows of the sets `Z(σ)` the
second reads the first (Supplement `prop:two-run-parameter-fields`).  For
`μ = 𝖢^{(2)A}(Q₁X, δ)` this is the datum `ν_δ` of the source, at all rows of run B; it is the only
one, by `Lattices.SeqDom.IsLocalShift.layerBond_bijective`. -/
theorem exists_layer_datum_eq (hs : T.IsParameter Yc σ s) (μ : LBond T.A → Mat) :
    ∃ η : LBond T.shift.fine → Mat, (∀ c, η (T.shift.layerBond T.E_eq c) = μ c) ∧
      T.rowsA Yc σ (rowsOf (T.zB Yc σ) η) = rowsOf (T.zA Yc σ) μ := by
  have hi := T.shift.layerBond_injective T.E_eq
  refine ⟨Function.extend (T.shift.layerBond T.E_eq) μ 0, hi.extend_apply μ 0, ?_⟩
  rw [T.rowsA_rowsOf Yc σ s hs]
  exact funext fun c ↦ hi.extend_apply μ 0 c.val

/-- **Every datum on the rows of `Z(σ)` of run A is read from one of run B**
(Supplement `prop:two-run-parameter-fields`). The vanishing condition is vacuous by
`TwoRunStep.rowEquiv`. For data on the whole layers see `TwoRunStep.exists_layer_datum_eq`. -/
theorem exists_rowsA_eq (hs : T.IsParameter Yc σ s)
    (μ : retainedTripleSetRows (S := T.A) (T.zA Yc σ) → Mat) :
    ∃ η : retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ) → Mat,
      T.rowsA Yc σ η = μ ∧
        ∀ b, (∀ c : retainedTripleSetRows (S := T.A) (T.zA Yc σ),
          T.shift.layerBond T.E_eq c.val ≠ b.val) → η b = 0 := by
  refine ⟨μ ∘ (rowEquiv hs).symm, funext fun c ↦ ?_, fun b hb ↦ ?_⟩
  · rw [T.rowsA_apply Yc σ s hs]
    exact congrArg μ ((rowEquiv hs).symm_apply_apply c)
  · exact (hb _ (layerBond_rowEquiv_symm_apply hs b)).elim

/-- **The quadratic defect of two runs, tested against a `1`-form `δ` of run A** (Supplement, the
proof of `prop:two-run-parameter-fields`):
`⟨δ, 𝓛ᵀΔ^{(2)B}X - Δ^{(2)A}Q₁X⟩_A` is
`2(⟨H^B η, 𝐉^B⟩_B - ⟨H^A ν_δ, 𝐉^A⟩_A) + 2⟨H^B(𝖢^{(2)B}(X, 𝓛δ) - η), 𝐉^B⟩_B` for every datum `η` of
run B which reads `ν_δ = 𝖢^{(2)A}(Q₁X, δ)` in run A.  The datum of the source is `ν_δ` on the whole
layers, which `TwoRunStep.exists_layer_datum_eq` gives for `μ = 𝖢^{(2)A}(Q₁X, δ)`.

The symmetry of the two forms `𝖢^{(2)}` at the pairs `(Q₁X, δ)` and `(X, 𝓛δ)` is assumed here; it
holds for `c_□` small, by `TwoRunStep.exists_retainedTripleSetQuadratic_symm`.  The source has
`Qᴬr₁^{(2)}(X, 𝓛δ)` for the difference `𝖢^{(2)B}(X, 𝓛δ) - η`. -/
theorem pairForm1_quadratic_defect_eq (X : Form1 N (SequenceAverages.N0 T.shift.fine))
    (δ : Form1 N (SequenceAverages.N0 T.A))
    (η : retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ) → Mat)
    (hA : retainedTripleSetQuadratic (S := T.A) (T.zA Yc σ) T.quadA.U
        (T.shift.fieldMap T.quadB.U X) δ =
      retainedTripleSetQuadratic (S := T.A) (T.zA Yc σ) T.quadA.U δ
        (T.shift.fieldMap T.quadB.U X))
    (hB : retainedTripleSetQuadratic (S := T.shift.fine) (T.zB Yc σ) T.quadB.U X
        (firstFormLift (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U δ) =
      retainedTripleSetQuadratic (S := T.shift.fine) (T.zB Yc σ) T.quadB.U
        (firstFormLift (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U δ) X)
    (hη : T.rowsA Yc σ η = retainedTripleSetQuadratic (S := T.A) (T.zA Yc σ) T.quadA.U
      (T.shift.fieldMap T.quadB.U X) δ) :
    pairForm1 (aC T.A) δ
        (firstFormLiftT (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
            (retainedTripleSetQuadraticOperator (S := T.shift.fine) hG (T.zB Yc σ) T.quadB.U
              T.quadB.J (T.opsB Yc σ s) X) -
          retainedTripleSetQuadraticOperator (S := T.A) hG (T.zA Yc σ) T.quadA.U T.quadA.J
            (T.opsA Yc σ s) (T.shift.fieldMap T.quadB.U X)) =
      2 * (pairForm1 (aC T.shift.fine)
            (retainedTripleSetLift (S := T.shift.fine) hG (T.zB Yc σ) (T.opsB Yc σ s) η)
            T.quadB.J -
          pairForm1 (aC T.A)
            (retainedTripleSetLift (S := T.A) hG (T.zA Yc σ) (T.opsA Yc σ s) (T.rowsA Yc σ η))
            T.quadA.J) +
        2 * pairForm1 (aC T.shift.fine)
          (retainedTripleSetLift (S := T.shift.fine) hG (T.zB Yc σ) (T.opsB Yc σ s)
            (retainedTripleSetQuadratic (S := T.shift.fine) (T.zB Yc σ) T.quadB.U X
              (firstFormLift (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U δ) - η))
          T.quadB.J := by
  have eA := pairForm1_retainedTripleSetQuadraticOperator (S := T.A) hG (T.zA Yc σ) T.quadA.U
    T.quadA.J (T.opsA Yc σ s) hA
  have eB := (T.pairForm1_firstFormLiftT _ δ).trans
    (pairForm1_retainedTripleSetQuadraticOperator (S := T.shift.fine) hG (T.zB Yc σ) T.quadB.U
      T.quadB.J (T.opsB Yc σ s) hB)
  rw [map_sub, pairForm1_symm _ δ, pairForm1_symm _ δ, eA, eB, ← hη, map_sub, map_sub,
    LinearMap.sub_apply]
  ring

end WilsonLoop.TwoRunStep

end CoreLean
