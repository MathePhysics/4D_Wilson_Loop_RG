module

public import CoreLean.RetainedDivergenceFixedPointStatement

@[expose] public section

/-! The physical operators and conclusions for the functions of a triple. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
  BlockFormDirichlet BlockHolonomies ConcretePairing SmallFieldBlocks SFBounds Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Tensors" => Form2 N (SequenceAverages.N0 S)
local notation "Source" => Tensors × Scalars × Forms
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

/-- The zero-extended complex Lie forms of the Dirichlet domain. -/
def retainedTripleFineSpace (hG : G.LieInput) (ΩD : Set Torus) : Submodule ℂ Forms :=
  LinearMap.range (piF1 hG (S.ef ⁻¹' ΩD))

local notation "Space[" hG "," ΩD "]" => retainedTripleFineSpace hG ΩD

/-- Physical compression onto the forms of the Dirichlet domain. -/
def retainedTripleCompress (hG : G.LieInput) (ΩD : Set Torus) : Forms →ₗ[ℂ] Space[hG,ΩD] :=
  (piF1 hG (S.ef ⁻¹' ΩD)).codRestrict (Space[hG,ΩD]) fun A => ⟨A, rfl⟩

/-- The two lifts and the Green operator on the physical fine space. -/
structure RetainedTripleOperators (hG : G.LieInput) (ΩD : Set Torus) where
  H : Rows[ΩD] →ₗ[ℂ] Space[hG,ΩD]
  H₀ : Rows[ΩD] →ₗ[ℂ] Space[hG,ΩD]
  green : Space[hG,ΩD] →ₗ[ℂ] Space[hG,ΩD]

/-- The extension of the physical Lie lift by the layer Lie projection. -/
def retainedTripleLift (hG : G.LieInput) (ΩD : Set Torus) (op : RetainedTripleOperators hG ΩD) :
    Rows[ΩD] →ₗ[ℂ] Forms :=
  (Space[hG,ΩD]).subtype ∘ₗ op.H ∘ₗ piFun hG (retainedLayerBonds S ΩD)

/-- The first-order norm and the Hölder norm of the covariant first differences. -/
def retainedTripleResponseNorm (V : Cfg) (w : Bp S → ℝ) (β : ℝ) (A : Forms) : ℝ :=
  landauFieldNorm V w A + retainedDivergenceOperatorGradientNorm V w β A

/-- The physical divergence source before compression to the Dirichlet domain. -/
def retainedTripleSource (V : Cfg) (s : Source) : Forms :=
  landauDivergenceCurrent V s.1 s.2.1 s.2.2

/-- The physical complex Lie source, with antisymmetry on its two-form. -/
def RetainedTripleLieSource (G : GaugeGroup N) (s : Source) : Prop :=
  (∀ i j x, s.1 i j x ∈ G.lieC) ∧ (∀ i j x, s.1 i j x = -s.1 j i x) ∧
  (∀ x, s.2.1 x ∈ G.lieC) ∧ ∀ i x, s.2.2 i x ∈ G.lieC

/-- The three operator bounds and the linear decomposition of the Hessian on the lift. -/
structure RetainedTripleOperatorBounds (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg)
    (op : RetainedTripleOperators hG ΩD) (β B θ : ℝ) : Prop where
  lift : ∀ w : Bp S → ℝ, landauWeightOfRate θ w → ∀ ν : Rows[ΩD], (∀ c, ν c ∈ G.lieC) →
    retainedTripleResponseNorm V w β (op.H ν).val ≤ B * retainedLinearisingLayerNorm ΩD w ν ∧
    retainedTripleResponseNorm V w β (op.H₀ ν).val ≤ B * retainedLinearisingLayerNorm ΩD w ν
  hessian : ∃ F : Rows[ΩD] →ₗ[ℂ] Source,
    (∀ ν : Rows[ΩD], (∀ c, ν c ∈ G.lieC) →
      RetainedTripleLieSource G (F ν) ∧
      retainedTripleCompress hG ΩD (hessLin (aC S) hG (aC_ne S) V (op.H ν).val) =
        retainedTripleCompress hG ΩD (retainedTripleSource V (F ν))) ∧
    ∀ w : Bp S → ℝ, landauWeightOfRate θ w → ∀ ν : Rows[ΩD], (∀ c, ν c ∈ G.lieC) →
      retainedDivergenceOperatorSourceNorm V w β (F ν).1 (F ν).2.1 (F ν).2.2 ≤
        B * retainedLinearisingLayerNorm ΩD w ν
  response : ∀ w : Bp S → ℝ, landauWeightOfRate θ w → ∀ s : Source, RetainedTripleLieSource G s →
    retainedTripleResponseNorm V w β
      (op.green (retainedTripleCompress hG ΩD (retainedTripleSource V s))).val ≤
        B * retainedDivergenceOperatorSourceNorm V w β s.1 s.2.1 s.2.2

/-- Conditions (S1)–(S4) of the physical pair setting. -/
def RetainedTriplePairBackground (ΩD : Set Torus) (U : Cfg) (X : Forms)
    (P : RetainedPropagatorCorollaryParameters S.L)
    (cPair cAvg c₆ θb ϱ α₀ α₁ εp : ℝ) : Prop :=
  let E := nearD S (S.ef ⁻¹' ΩD)
  RetainedPairSettingGeometry G ΩD U P θb ϱ ∧
  LatticeKappa.IsGField G U ∧ S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) ∧
  0 ≤ α₀ ∧ (S.L : ℝ)^S.mM * α₀ ≤ P.cutoff N cAvg / 2 ∧
  (∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j ∩ E) (εp * (a0 S / sp S.L S.k j)^2)) ∧
  0 ≤ α₁ ∧ (∀ μ x, x ∈ E → X μ x ∈ G.lieC) ∧ RegCovFieldOn S E U X α₁ ∧
  0 ≤ εp ∧ εp ≤ cPair ∧ α₁ ≤ cPair ∧ (S.L : ℝ)^2 * εp ≤ cAvg ∧
  (S.L : ℝ) * α₁ ≤ cAvg ∧ Real.sqrt N * εp + 10 * (S.L : ℝ)^2 * α₁ ≤ c₆ / (S.L : ℝ)^2

/-- The potential formed with the lift of the triple and the actual Hessian. -/
def retainedTriplePotential (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg) (J : Forms)
    (op : RetainedTripleOperators hG ΩD) (D : Forms → Rows[ΩD]) (A : Forms) : ℂ :=
  let H := retainedTripleLift hG ΩD op
  let D₃ := fun W => D W - retainedConstraintQuadratic ΩD V W W
  Vpot (aC S) hG V J H D D₃ (hessOp (aC S) hG V) A

/-- The trace gradient of the triple potential on the physical fine bonds. -/
def retainedTripleGradient (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg) (J : Forms)
    (op : RetainedTripleOperators hG ΩD) (D : Forms → Rows[ΩD]) (A : Space[hG,ΩD]) : Space[hG,ΩD] :=
  retainedTripleCompress hG ΩD (retainedPotentialGradient hG
    (fun W => retainedTriplePotential hG ΩD V J op D W.val) (retainedLieProjection hG A.val))

/-- The Hessian correction obtained from the symmetric quadratic relative average. -/
def retainedTripleQuadraticOperator (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg)
    (J : Forms) (op : RetainedTripleOperators hG ΩD) : Module.End ℂ Forms :=
  let H := retainedTripleLift hG ΩD op
  let ℬ : LinearMap.BilinForm ℂ Forms := (2 : ℂ) •
    ((C2 S (fun _ => True) (fun W : Matˣ => LogM (W : Mat)) V).compr₂
      ((pairForm1 (aC S)).flip J ∘ₗ H ∘ₗ retainedLayerRestrictL ΩD))
  symOp (pairForm1 (aC S)) (pairForm1_nondegenerate (a0_pos S)) ℬ

/-- The actual forced fixed-point map of the triple. -/
def retainedTripleFixedMap (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg) (J : Forms)
    (op : RetainedTripleOperators hG ΩD) (D : Forms → Rows[ΩD])
    (B f A : Space[hG,ΩD]) : Space[hG,ΩD] :=
  -f + op.green (retainedTripleCompress hG ΩD (retainedTripleQuadraticOperator hG ΩD V J op B.val)) -
    op.green (retainedTripleGradient hG ΩD V J op D (A + B))

/-- Recover the physical solution by applying the triple's transformation to the lifted data. -/
def retainedTripleSolution (hG : G.LieInput) (ΩD : Set Torus)
    (op : RetainedTripleOperators hG ΩD) (D : Forms → Rows[ΩD])
    (F : Space[hG,ΩD] → Space[hG,ΩD] → Space[hG,ΩD])
    (ν : Rows[ΩD]) (f : Space[hG,ΩD]) : Space[hG,ΩD] :=
  let B := op.H₀ ν
  let A := F B f + B
  A - op.H (D A.val)

/-- Joint holomorphy of the varying physical pair and the three linear maps. -/
def RetainedTripleParametersAnalytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hG : G.LieInput) (ΩD : Set Torus) (q₀ : E) (X : E → Forms) (s : E → Source)
    (op : E → RetainedTripleOperators hG ΩD) : Prop :=
  AnalyticAt ℂ X q₀ ∧ AnalyticAt ℂ s q₀ ∧
  (∀ ν : Rows[ΩD], AnalyticAt ℂ (fun q => (op q).H ν) q₀ ∧ AnalyticAt ℂ (fun q => (op q).H₀ ν) q₀) ∧
  ∀ A : Space[hG,ΩD], AnalyticAt ℂ (fun q => (op q).green A) q₀

/-- The four triple conclusions on a specified fine space, at a given function `D` of the linearising
step, with the row set, source norm, and physical gradient supplied by the setting. -/
def RetainedTripleFixedPointsForAtD {E Row : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype Row]
    (hG : G.LieInput) (ΩD : Set Torus) (q₀ : E) (V : E → Cfg)
    (H H₀ : E → (Row → Mat) →ₗ[ℂ] Space[hG,ΩD])
    (green : E → Space[hG,ΩD] →ₗ[ℂ] Space[hG,ΩD])
    (C : E → Forms → Row → Mat) (quad : E → Forms → Space[hG,ΩD])
    (grad : E → (Forms → Row → Mat) → Space[hG,ΩD] → Space[hG,ΩD])
    (nb : (Bp S → ℝ) → (Row → Mat) → ℝ)
    (ns : (Bp S → ℝ) → Source → ℝ) (sourceOK : Source → Prop)
    (β B θ γ c₄ κ κ' a₅ C₇ : ℝ) (D : E × Space[hG,ΩD] → (Row → Mat)) : Prop :=
  let n (w : Bp S → ℝ) := landauFieldNorm (V q₀) w
  let nβ (w : Bp S → ℝ) := retainedTripleResponseNorm (V q₀) w β
  let n₀ := n (fun _ => 1)
  let nβ₀ := nβ (fun _ => 1)
  let a₃ := retainedLinearisingRadius S.L c₄ κ κ' B
  (∀ A : Space[hG,ΩD], landauValueNorm (fun _ => 1) (-1) A.val ≤ a₃ →
      AnalyticAt ℂ D (q₀,A) ∧
      (∀ᶠ z in 𝓝 (q₀,A), D z = C z.1 (z.2 - H z.1 (D z)).val) ∧
      (∀ c, D (q₀,A) c ∈ G.lieC) ∧ nb (fun _ => 1) (D (q₀,A)) ≤ a₃ ∧
      ∀ ν : (Row → Mat), (∀ c, ν c ∈ G.lieC) → nb (fun _ => 1) ν ≤ a₃ →
        ν = C q₀ (A - H q₀ ν).val → ν = D (q₀,A)) ∧
    let Dext (q : E) (A : Forms) := D (q, retainedTripleCompress hG ΩD A)
    let Φ (q : E) (B f A : Space[hG,ΩD]) := -f + green q (quad q B.val) -
      green q (grad q (Dext q) (A + B))
    let Ng (z : E × Space[hG,ΩD]) := grad z.1 (Dext z.1) z.2
    ∃ g : E × Space[hG,ΩD] → Source,
      (∀ A : Space[hG,ΩD], n₀ A.val ≤ 4 * a₅ →
        AnalyticAt ℂ g (q₀,A) ∧
        (∀ᶠ z in 𝓝 (q₀,A), retainedTripleCompress hG ΩD (retainedTripleSource (V z.1) (g z)) = Ng z) ∧
        (∀ᶠ z in 𝓝 (q₀,A), sourceOK (g z)) ∧
        ns (fun _ => 1) (g (q₀,A)) ≤ C₇ * n₀ A.val ^ 2 ∧
        ∀ w : Bp S → ℝ, landauWeightOfRate (θ / 2) w → ∀ δ : Space[hG,ΩD],
          ns w (fderiv ℂ (fun A' : Space[hG,ΩD] => g (q₀,A')) A δ) ≤ C₇ * n₀ A.val * n w δ.val) ∧
      ∃ F : E × Space[hG,ΩD] × Space[hG,ΩD] → Space[hG,ΩD],
        (∀ Abar f : Space[hG,ΩD], n₀ Abar.val ≤ a₅ → n₀ f.val ≤ a₅ / 4 →
          let z := (q₀,Abar,f)
          let Φ₀ := Φ q₀ Abar f
          (∀ A : Space[hG,ΩD], n₀ A.val ≤ a₅ → n₀ (Φ₀ A).val ≤ a₅) ∧
          (∀ A A' : Space[hG,ΩD], n₀ A.val ≤ a₅ → n₀ A'.val ≤ a₅ →
            n₀ (Φ₀ A - Φ₀ A').val ≤ 1 / 2 * n₀ (A - A').val) ∧
          n₀ (F z).val ≤ a₅ ∧ Φ₀ (F z) = F z ∧
          (∀ A : Space[hG,ΩD], n₀ A.val ≤ a₅ → Φ₀ A = A → A = F z) ∧
          AnalyticAt ℂ F z ∧
          (∀ᶠ z' in 𝓝 z, Φ z'.1 z'.2.1 z'.2.2 (F z') = F z') ∧
          n₀ (F z).val ≤ 2 * n₀ f.val + C₇ * (γ * n₀ Abar.val + n₀ Abar.val ^ 2) ∧
          nβ₀ (F z + f).val ≤ C₇ * (γ * n₀ Abar.val + n₀ Abar.val ^ 2 + n₀ f.val ^ 2) ∧
          ∀ w : Bp S → ℝ, landauWeightOfRate (θ / 2) w → ∀ δAbar δf : Space[hG,ΩD],
            let dF := fderiv ℂ (fun x : Space[hG,ΩD] × Space[hG,ΩD] => F (q₀,x.1,x.2)) (Abar,f)
            nβ w (dF (δAbar,δf)).val ≤ C₇ * n w δAbar.val + 2 * nβ w δf.val) ∧
        let sol (z : E × (Row → Mat) × Space[hG,ΩD]) :=
          let B := H₀ z.1 z.2.1
          let A := F (z.1,B,z.2.2) + B
          A - H z.1 (Dext z.1 A.val)
        sol (q₀,0,0) = 0 ∧
        ∀ (ν : (Row → Mat)) (f : Space[hG,ΩD]), (∀ c, ν c ∈ G.lieC) →
          B * nb (fun _ => 1) ν ≤ a₅ → n₀ f.val ≤ a₅ / 4 →
          AnalyticAt ℂ sol (q₀,ν,f) ∧ nβ₀ (sol (q₀,ν,f)).val ≤ C₇ * (nb (fun _ => 1) ν + nβ₀ f.val) ∧
          ∀ w : Bp S → ℝ, landauWeightOfRate (θ / 2) w → ∀ (δν : (Row → Mat)) (δf : Space[hG,ΩD]),
            (∀ c, δν c ∈ G.lieC) →
            let dH := fderiv ℂ (fun x : (Row → Mat) × Space[hG,ΩD] => sol (q₀,x.1,x.2)) (ν,f)
            nβ w (dH (δν,δf)).val ≤ C₇ * (nb w δν + nβ w δf.val)

/-- The four triple conclusions on a specified fine space, with the
row set, source norm, and physical gradient supplied by the setting. -/
def RetainedTripleFixedPointsForAt {E Row : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype Row]
    (hG : G.LieInput) (ΩD : Set Torus) (q₀ : E) (V : E → Cfg)
    (H H₀ : E → (Row → Mat) →ₗ[ℂ] Space[hG,ΩD])
    (green : E → Space[hG,ΩD] →ₗ[ℂ] Space[hG,ΩD])
    (C : E → Forms → Row → Mat) (quad : E → Forms → Space[hG,ΩD])
    (grad : E → (Forms → Row → Mat) → Space[hG,ΩD] → Space[hG,ΩD])
    (nb : (Bp S → ℝ) → (Row → Mat) → ℝ)
    (ns : (Bp S → ℝ) → Source → ℝ) (sourceOK : Source → Prop)
    (β B θ γ c₄ κ κ' a₅ C₇ : ℝ) : Prop :=
  ∃ D : E × Space[hG,ΩD] → (Row → Mat),
    RetainedTripleFixedPointsForAtD hG ΩD q₀ V H H₀ green C quad grad nb ns sourceOK β B θ γ c₄ κ κ' a₅ C₇ D

/-- The gradient, contraction, weighted derivatives and reconstructed solution
for the actual functions of one supported triple and its analytic parameters. -/
def RetainedTripleFixedPointsAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg) (q₀ : E)
    (X : E → Forms) (s : E → Source) (op : E → RetainedTripleOperators hG ΩD)
    (β B θ γ c₄ κ κ' a₅ C₇ : ℝ) : Prop :=
  let V (q : E) := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) (X q))
  let J (q : E) := retainedTripleSource (V q) (s q)
  RetainedTripleFixedPointsForAt hG ΩD q₀ V (fun q => (op q).H) (fun q => (op q).H₀)
    (fun q => (op q).green) (fun q => retainedConstraintRemainder ΩD (V q))
    (fun q A => retainedTripleCompress hG ΩD (retainedTripleQuadraticOperator hG ΩD (V q) (J q) (op q) A))
    (fun q => retainedTripleGradient hG ΩD (V q) (J q) (op q))
    (retainedLinearisingLayerNorm ΩD)
    (fun w src => retainedDivergenceOperatorSourceNorm (V q₀) w β src.1 src.2.1 src.2.2)
    (RetainedTripleLieSource G) β B θ γ c₄ κ κ' a₅ C₇

/-- Proposition `prop:triple-fixed-points`. The radius and output bounds
are uniform in the sequence and in the analytic family of physical triples. -/
def RetainedTripleFixedPointsTheorem (hG : G.LieInput) (L : ℕ) (β θ : ℝ) : Prop :=
  ∃ cPair cAvg c₆ cTr CTr : ℝ,
    0 < cPair ∧ 0 < cAvg ∧ 0 < c₆ ∧ 0 < cTr ∧ 0 < CTr ∧
    ∀ B : ℝ, 1 ≤ B →
      ∃ c₄ κ κ' a₅ C₇ : ℝ,
        0 < c₄ ∧ 0 < κ ∧ 0 < κ' ∧ 0 < a₅ ∧ 1 ≤ C₇ ∧
        cTr / B^3 ≤ a₅ ∧ C₇ ≤ CTr * B^7 ∧ 4 * a₅ ≤ retainedLinearisingRadius L c₄ κ κ' B ∧
        ∀ (S : SeqDom), S.L = L →
        ∀ (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
          (P : RetainedPropagatorCorollaryParameters S.L) (θb ϱ α₀ α₁ εp γ : ℝ),
          θ ≤ P.rate / 8 → S.toContSeq.r1 (1 / 2) θ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
          0 ≤ γ → γ ≤ 1 / C₇ →
          ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (q₀ : E),
          ∀ (X : E → Form1 N (SequenceAverages.N0 S))
            (s : E → Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
              Form1 N (SequenceAverages.N0 S)) (op : E → RetainedTripleOperators (S := S) hG ΩD),
            let V (q : E) := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) (X q))
            RetainedTripleParametersAnalytic (S := S) hG ΩD q₀ X s op →
            (∀ᶠ q in 𝓝 q₀,
              RetainedTriplePairBackground (G := G) ΩD U (X q) P cPair cAvg c₆ θb ϱ α₀ α₁ εp ∧
              RetainedPairDivergenceWitness (S := S) G (V q) (retainedTripleSource (V q) (s q))
                β γ (s q).1 (s q).2.1 (s q).2.2 ∧ RetainedTripleOperatorBounds hG ΩD (V q) (op q) β B θ) →
            RetainedTripleFixedPointsAt hG ΩD U q₀ X s op β B θ γ c₄ κ κ' a₅ C₇

end

end CoreLean.WalkLocal
