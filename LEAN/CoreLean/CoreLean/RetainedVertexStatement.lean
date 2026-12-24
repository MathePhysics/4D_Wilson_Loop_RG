module

public import CoreLean.RetainedLandauDivergenceVertex
public import CoreLean.Transports

@[expose] public section

/-! The physical vertex at a second entry in divergence form. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators SFBounds PairConcrete SequenceSymmetry
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "TwoForms" => Form2 N (SequenceAverages.N0 S)

/-- The supremum over the matrix components based within two fine spacings. -/
def retainedVertexSharp {ι : Type*} [Fintype ι] (x : Fine) (f : ι → Fine → Mat) : ℝ :=
  ↑(((Finset.univ : Finset (ι × Fine)).filter fun t => Blocks.dinf x t.2 ≤ 2).sup
    fun t => ‖f t.1 t.2‖₊)

/-- The two local envelopes of the vertex. -/
def retainedVertexWeights (V : Config N (SequenceAverages.N0 S)) (K : TwoForms) (ψ : Scalars)
    (p A : Forms) (lam lap : Scalars) (x : Fine) : ℝ × ℝ :=
  let P := retainedVertexSharp x p
  let Kb := retainedVertexSharp x (fun ij : Fin 4 × Fin 4 => K ij.1 ij.2)
  let Ψ := retainedVertexSharp x (fun _ : Unit => ψ)
  let A₀ := retainedVertexSharp x A
  let Λ₀ := retainedVertexSharp x (fun _ : Unit => lam)
  let Λ₁ := retainedVertexSharp x (fun i => Dfw (aC S) V i lam)
  let A₁ := retainedVertexSharp x (fun ij : Fin 4 × Fin 4 => Dfw (aC S) V ij.1 (A ij.2))
  let R₀ := retainedVertexSharp x (fun _ : Unit => lap)
  let P₀ := retainedVertexSharp x (fun (ij : Fin 4 × Fin 4) z => (plaq V ij.1 ij.2 z : Mat) - 1)
  (P * (a0 S * A₀ + Λ₀) + (Kb + Ψ) * (A₀ + Λ₁),
    P * (A₀ + Λ₁) + (Kb + Ψ) * (A₁ + R₀ + (a0 S)⁻¹ ^ 2 * P₀ * Λ₀))

/-- A transport along a path of at most two bonds from the output base
to the base of an input value. -/
structure RetainedVertexPath (x z : Fine) where
  bonds : List (Bond (SequenceAverages.N0 S))
  chain : Transports.IsPath x bonds
  destination : bonds.foldl (fun _ b => b.plus) x = z
  length_le : bonds.length ≤ 2
  local_le : Blocks.dinf x z ≤ 2

inductive RetainedVertexInputKind
  | tensor
  | potential
  | vector

inductive RetainedVertexFieldKind
  | scaledField
  | field
  | gauge
  | gaugeDiff
  | fieldDiff
  | remainder

/-- The source-side evaluation of a term, at the base of its site,
bond, or plaquette. -/
def retainedVertexInput (K : TwoForms) (ψ : Scalars) (p : Forms) :
    RetainedVertexInputKind → Fin 4 → Fin 4 → Fine → Mat
  | .tensor, i, j, x => K i j x
  | .potential, _, _, x => ψ x
  | .vector, i, _, x => p i x

/-- The field-side evaluation of a term and its first differences. -/
def retainedVertexField (V : Config N (SequenceAverages.N0 S)) (A : Forms) (lam lap : Scalars) :
    RetainedVertexFieldKind → Fin 4 → Fin 4 → Fine → Mat
  | .scaledField, i, _, x => aC S • A i x
  | .field, i, _, x => A i x
  | .gauge, _, _, x => lam x
  | .gaugeDiff, i, _, x => Dfw (aC S) V i lam x
  | .fieldDiff, i, j, x => Dfw (aC S) V i (A j) x
  | .remainder, _, _, x => lap x

/-- The products in the two local vertex envelopes. The curvature
differences are represented separately by their two transports. -/
def RetainedVertexProduct (zeroth : Bool) : RetainedVertexInputKind → RetainedVertexFieldKind → Prop
  | .vector, .scaledField => zeroth = false
  | .vector, .gauge => zeroth = false
  | .vector, .field => zeroth = true
  | .vector, .gaugeDiff => zeroth = true
  | .tensor, .field | .potential, .field | .tensor, .gaugeDiff | .potential, .gaugeDiff => zeroth = false
  | .tensor, .fieldDiff | .potential, .fieldDiff | .tensor, .remainder | .potential, .remainder => zeroth = true
  | _, _ => False

/-- Ordinary terms are one transported commutator. Curvature terms are
differences of the two paths along a plaquette, expanded into two commutators. -/
inductive RetainedVertexTerm (V : Config N (SequenceAverages.N0 S))
    (K : TwoForms) (ψ : Scalars) (p A : Forms) (lam lap : Scalars) (x : Fine) (zeroth : Bool) :
    Mat → ℕ → Prop
  | ordinary (u : RetainedVertexInputKind) (v : RetainedVertexFieldKind)
      (i j k l : Fin 4) (y z : Fine) (P : RetainedVertexPath x y) (Q : RetainedVertexPath x z)
      (h : RetainedVertexProduct zeroth u v) (c : ℂ) :
      RetainedVertexTerm V K ψ p A lam lap x zeroth
        (c • brk (Ad (V.hol P.bonds) (retainedVertexInput K ψ p u i j y))
          (Ad (V.hol Q.bonds) (retainedVertexField V A lam lap v k l z))) 1
  | forwardCurvature (i j : Fin 4) (z : Fine) (P Q : RetainedVertexPath x z)
      (hP : P.bonds = [⟨x, i, true⟩, ⟨x + unit _ i, j, true⟩])
      (hQ : Q.bonds = [⟨x, j, true⟩, ⟨x + unit _ j, i, true⟩])
      (h : zeroth = true) (c : ℂ) :
      RetainedVertexTerm V K ψ p A lam lap x zeroth
        (c • (aC S ^ 2)⁻¹ • brk (K i j x)
          (Ad (V.hol P.bonds) (lam z) - Ad (V.hol Q.bonds) (lam z))) 2
  | transposeCurvature (i j : Fin 4) (z : Fine) (P Q : RetainedVertexPath x z)
      (hP : P.bonds = [⟨x, i, false⟩, ⟨x - unit _ i, j, false⟩])
      (hQ : Q.bonds = [⟨x, j, false⟩, ⟨x - unit _ j, i, false⟩])
      (h : zeroth = true) (c : ℂ) :
      RetainedVertexTerm V K ψ p A lam lap x zeroth
        (c • (aC S ^ 2)⁻¹ • (Ad (V.hol P.bonds) (brk (K i j z) (lam z)) -
          Ad (V.hol Q.bonds) (brk (K i j z) (lam z)))) 2

/-- A local expansion into at most four hundred commutators. -/
def RetainedVertexLocal (V : Config N (SequenceAverages.N0 S))
    (K : TwoForms) (ψ : Scalars) (p A : Forms) (lam lap : Scalars)
    (x : Fine) (zeroth : Bool) (v : Mat) : Prop :=
  ∃ (T : List (Mat × ℕ)), (∀ t ∈ T, RetainedVertexTerm V K ψ p A lam lap x zeroth t.1 t.2) ∧
    (T.map Prod.fst).sum = v ∧ (T.map Prod.snd).sum ≤ 400

/-- The three local coefficients as bilinear functions of the divergence
data and the input field, with the physical Dirichlet gauge equation. -/
def RetainedVertexAt {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N) : Prop :=
  ∃ (vertex : (TwoForms × Scalars × Forms) →ₗ[ℂ] Forms →ₗ[ℂ] (Forms × Scalars × Forms)),
    ∀ (K : TwoForms) (ψ : Scalars) (p A : Forms),
      (∀ i j x, K j i x = - K i j x) → (∀ i j x, K i j x ∈ G.lieC) →
      (∀ x, ψ x ∈ G.lieC) → (∀ i x, p i x ∈ G.lieC) →
      piF1 hG d.ΩD A = A →
    let J := landauDivergenceCurrent d.U K ψ p
    let δ := {d with J := J}
    let lam := dirichletGaugeFunction S hG d A
    let R := RsD S hG d.inN d.log d.U d.aa d.ΩD
    let P := PsD S hG d.inN d.log d.U d.aa d.ΩD
    let F := Gp S hG d.inN d.log d.U d.aa d.ΩD
    let lap := R (Ds1L (aC S) d.U A)
    let w : Scalars := fun x => brk (ψ x) (lam x)
    let m := (vertex (K, ψ, p) A).1
    let k₀ := (vertex (K, ψ, p) A).2.1
    let k := (vertex (K, ψ, p) A).2.2
    let ψs := (Complex.I / 2) • w + (Complex.I / 2) • P w +
      (1 / 2 : ℂ) • R (F (k₀ + Ds1L (aC S) d.U k))
    dirichletDeltaPi S hG δ A =
      Ds2 (aC S) d.U (fun i j x => Complex.I • brk (K i j x) (lam x)) +
        D0L (aC S) d.U ψs + (1 / 2 : ℂ) • m ∧
    ∀ x : Fine,
      let weight := retainedVertexWeights d.U K ψ p A lam lap x
      (∀ i, ‖m i x‖ ≤ 400 * weight.1 ∧ ‖k i x‖ ≤ 400 * weight.1 ∧
        RetainedVertexLocal d.U K ψ p A lam lap x false (m i x) ∧
        RetainedVertexLocal d.U K ψ p A lam lap x false (k i x)) ∧
      ‖k₀ x‖ ≤ 400 * weight.2 ∧ RetainedVertexLocal d.U K ψ p A lam lap x true (k₀ x)

/-- The fixed-background vertex lemma with the scalar inversion and
retained-average conditions of the propagator theorem. -/
def RetainedVertexTheorem {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N) : Prop :=
  UnitG' S hG d → UnitMD S hG d →
  (∀ f : Scalars, piF0 hG d.ΩD f = f →
    piB S hG d.ΩD (Qpseq S d.inN d.log d.U f) = Qpseq S d.inN d.log d.U f) →
  (∀ i x, d.U i x ∈ G.complexified) →
  (∀ (i : Fin 4) (x : Fine) (Z : Mat), ‖Ad (d.U i x) Z‖ ≤ 2 * ‖Z‖ ∧
    ‖Ad (d.U i x)⁻¹ Z‖ ≤ 2 * ‖Z‖) →
  (∀ (i j : Fin 4) (x : Fine), ‖(plaq d.U i j x : Mat) - 1‖ ≤ 1 / 4) →
  RetainedVertexAt hG d

end

end CoreLean.WalkLocal
