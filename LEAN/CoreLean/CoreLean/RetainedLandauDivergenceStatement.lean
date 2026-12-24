module

public import CoreLean.PairDirichletFirstOrderAnalytic
public import CoreLean.PropagatorsCorComplete
public import CoreLean.DirichletWeightedFieldNorm
public import CoreLean.VertexWeakBound2

@[expose] public section

/-! Statement of the retained Dirichlet divergence-form Landau proposition. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators SFBounds SmallFieldBlocks
  PairConcrete CompressedInverse Transports
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "TwoForms" => Form2 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

/-- A positive weight of the specified rate on determining blocks. -/
def landauWeightOfRate (δ : ℝ) (w : Bp S → ℝ) : Prop :=
  (∀ y, 0 < w y) ∧ ∀ y z, w y ≤ Real.exp (δ * dB S y z) * w z

/-- Block weight extended to fine sites by their determining block. -/
def landauSiteWeight (w : Bp S → ℝ) (x : Fine) : ℝ :=
  w ⟨bc S.toDomSeq x, bc_mem_detB S x⟩

/-- A supremum norm with physical spacing and a determining-block weight. -/
def landauValueNorm {ι : Type*} (w : Bp S → ℝ) (σ : ℝ) (f : ι → Fine → Mat) : ℝ :=
  sSup {t | ∃ i x, t = landauSiteWeight w x * vectorBlockSpacing S x ^ (-σ) * ‖f i x‖}

/-- The maximum of the order minus one value and order minus two gradient norms. -/
def landauFieldNorm (V : Config N (SequenceAverages.N0 S)) (w : Bp S → ℝ) (A : Forms) : ℝ :=
  max (landauValueNorm w (-1) A)
    (landauValueNorm w (-2) (fun i : Fin 4 × Fin 4 => Dfw (aC S) V i.1 (A i.2)))

/-- The local norm over the expanded determining cube, using shortest paths. -/
def landauLocalHolderNorm {ι : Type*} (V : Config N (SequenceAverages.N0 S))
    (w : Bp S → ℝ) (β σ : ℝ) (f : ι → Fine → Mat) : ℝ :=
  ⨆ y : Bp S,
    let j := S.toDomSeq.sc y.1
    let cube : Set Fine := {x | Blocks.dinf y.1 x < S.L ^ j}
    let supValue := sSup {t | ∃ i x, x ∈ cube ∧ t = ‖f i x‖}
    let modulus := sSup {t | ∃ i x x' path, x ∈ cube ∧ x' ∈ cube ∧ x ≠ x' ∧
      Blocks.d1 x x' ≤ S.L ^ j ∧ IsShortest x x' path ∧
      t = ((Blocks.d1 x x' : ℝ) / (S.L : ℝ)^j)^(-β) *
        ‖Ad (V.hol path) (f i x') - f i x‖}
    w y * (a0 S * aB S y)^(-σ) * (supValue + modulus)

/-- The current represented by a two-form divergence, a scalar gradient, and a value source. -/
def landauDivergenceCurrent (V : Config N (SequenceAverages.N0 S))
    (K : TwoForms) (ψ : Scalars) (p : Forms) : Forms :=
  Ds2 (aC S) V K + D0 (aC S) V ψ + p

/-- The scalar part of the vertex of the divergence-form current. -/
def landauDivergencePsi {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N)
    (K : TwoForms) (ψ : Scalars) (p A : Forms) : Scalars :=
  let lam := dirichletGaugeFunction S hG d A
  let w : Scalars := fun x => brk (ψ x) (lam x)
  let k := k0V (aC S) d.U A lam K ψ p +
    Ds1L (aC S) d.U (kV (aC S) d.U A lam K ψ p)
  (Complex.I / 2) • w + (Complex.I / 2) • PsD S hG d.inN d.log d.U d.aa d.ΩD w +
    (1 / 2 : ℂ) • RsD S hG d.inN d.log d.U d.aa d.ΩD
      (Gp S hG d.inN d.log d.U d.aa d.ΩD k)

/-- All three conclusions of the divergence-form Landau proposition
on the physical compressed spaces, with the propagator theorem's
joint smallness and geometry hypotheses. -/
def RetainedLandauDivergenceTheorem {G : GaugeGroup N} (hG : G.LieInput)
    (L : ℕ) (β r B₀ Bβ B'₀ B'β : ℝ) : Prop :=
  0 < β → β < 1 → 0 < r →
  ∃ a : ℝ, 0 < a ∧
  ∃ Bg Bh Bph : ℝ, 0 ≤ Bg ∧ 0 ≤ Bh ∧ 0 ≤ Bph ∧
    let EL := (L : ℝ)^10 * Real.exp (r * (L : ℝ)^4)
    let ΛR := 8 * EL * (1 + Bg)
    let Θ := EL^3 * (1 + Bg) * (1 + ΛR)
    let CV : ℝ := 400
    let Cψ := (1 + 4 * EL * Bg) * (5 + 6 * EL * Bg * CV + 6 * Bph * CV)
    let CK := Θ * (Bg + Bh) * (30 + 80 * (L : ℝ)^2 * EL * Cψ + 2 * CV)
    ∀ S : SeqDom, S.L = L → 21 * S.L ≤ S.R → 2 ≤ S.mM →
      max (S.toContSeq.r1 (1 / 2) (r / 2)) (max (32 * r⁻¹ * Real.log L) ((L : ℝ)^2)) ≤
        ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)), WideDom S (S.ef ⁻¹' ΩD) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
      LatticeKappa.IsGField G U →
      S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
    ∀ (X : Form1 N (SequenceAverages.N0 S)),
      (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → X μ x ∈ G.lieC) →
    ∀ α₁ : ℝ, 0 ≤ α₁ → 32 * (L : ℝ) * α₁ ≤ 1 →
      RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α₁ →
      (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ a →
      RetainedPropagatorConclusion hG ΩD U X r β β B₀ Bβ B'₀ B'β →
    let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
    let D := S.ef ⁻¹' ΩD
    let F₀ := GsD S hG (fun _ => True) logM V 1 D (aC_ne S)
    (∀ j ≤ S.k, LatticePaths.PlaqBound V (S.toDomSeq.Ω j) ((1 / 4 : ℝ) * (a0 S / sp S.L S.k j)^2)) →
    ∀ (K : Form2 N (SequenceAverages.N0 S)) (ψ : Form0 N (SequenceAverages.N0 S))
        (p : Form1 N (SequenceAverages.N0 S)) (γ : ℝ), 0 ≤ γ →
      (∀ μ ν x, K ν μ x = -K μ ν x) →
      (∀ μ ν x, K μ ν x ∈ G.lieC) → (∀ x, ψ x ∈ G.lieC) → (∀ μ x, p μ x ∈ G.lieC) →
      landauLocalHolderNorm V (fun _ => 1) β (-2) (fun i : Fin 4 × Fin 4 => K i.1 i.2) ≤ γ →
      landauLocalHolderNorm V (fun _ => 1) β (-2) (fun (_ : Unit) => ψ) ≤ γ →
      landauValueNorm (fun _ => 1) (-3) p ≤ γ →
    let J := landauDivergenceCurrent V K ψ p
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, D⟩
    (∀ w : Bp S → ℝ, landauWeightOfRate (r / 8) w →
      ∀ A : Form1 N (SequenceAverages.N0 S), piF1 hG D A = A →
        landauFieldNorm V w (F₀ (dirichletDeltaPi S hG d A)) ≤ CK * γ * landauFieldNorm V w A) ∧
    (CK * γ ≤ 1 / 2 →
      IsUnit (ckern (piF1 hG D)
        (DeltaAD S hG (fun _ => True) logM V 1 D (aC_ne S) - dirichletDeltaPi S hG d)) ∧
      (∀ f : Form1 N (SequenceAverages.N0 S),
        HasSum (fun n : ℕ => ((F₀ * dirichletDeltaPi S hG d)^n) (F₀ f))
          (dirichletGpi S hG d f)) ∧
      (∀ f : Form1 N (SequenceAverages.N0 S),
        AnalyticAt ℂ (fun q : Form2 N (SequenceAverages.N0 S) ×
          Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
          dirichletGpi S hG {d with J := landauDivergenceCurrent V q.1 q.2.1 q.2.2} f) (K, ψ, p)) ∧
      ∀ w : Bp S → ℝ, landauWeightOfRate (r / 8) w →
        ∀ f : Form1 N (SequenceAverages.N0 S),
          landauFieldNorm V w (dirichletGpi S hG d f) ≤ 2 * Bg * landauValueNorm w (-3) f) ∧
    ∀ w : Bp S → ℝ, landauWeightOfRate (r / 8) w →
      ∀ A : Form1 N (SequenceAverages.N0 S), piF1 hG D A = A →
      let lam := dirichletGaugeFunction S hG d A
      let Ks := fun (i : Fin 4 × Fin 4) x => Complex.I • brk (K i.1 i.2 x) (lam x)
      let m := mTilde (aC S) V K ψ p J lam
      landauLocalHolderNorm V w β (-2) Ks ≤ 10 * Θ * γ * landauFieldNorm V w A ∧
      landauLocalHolderNorm V w β (-2) (fun (_ : Unit) => landauDivergencePsi hG d K ψ p A) ≤
        Cψ * Θ * γ * landauFieldNorm V w A ∧
      landauValueNorm w (-3) m ≤ 3 * CV * Θ * γ * landauFieldNorm V w A

end

end CoreLean.WalkLocal
