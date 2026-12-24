module

public import CoreLean.RetainedTripleFixedPointStatement

@[expose] public section

/-! The functions of a triple at a pair given on a set. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
  BlockFormDirichlet BlockHolonomies ConcretePairing SmallFieldBlocks SFBounds
  LatticePaths Transports Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Source" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Forms
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Space[" hG "," Z "]" => retainedTripleFineSpace hG Z
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

/-- The enlargement by four next-scale spacings at each point of the support. -/
def retainedTripleSetEnlargement (Z : Set Torus) : Set Torus :=
  {z | ∃ x ∈ Z, dist z x ≤ 4 * sp S.L S.k (S.toContSeq.D.scale x + 1)}

/-- The cube of side sixteen next-scale spacings centered at a point. -/
def retainedTripleSetCube (x : Torus) : Set Torus :=
  {z | dist z x ≤ 8 * sp S.L S.k (S.toContSeq.D.scale x + 1)}

/-- A layer datum is read at a bond whose first endpoint is in the support. -/
def retainedTripleSetRows (Z : Set Torus) : Set (LBond S) :=
  {c | c.1.2.1 ∈ Z}

noncomputable instance (Z : Set Torus) : Fintype (retainedTripleSetRows Z) := Fintype.ofFinite _

local notation "Rows[" Z "]" => (retainedTripleSetRows Z → Mat)

/-- The data norm using exactly the layer bonds read by a triple on a set. -/
def retainedTripleSetLayerNorm (Z : Set Torus) (w : Bp S → ℝ) (ν : Rows[Z]) : ℝ :=
  sSup {t | ∃ c : retainedTripleSetRows Z, t = retainedAverageLayerWeight S w (-1) c.val * ‖ν c‖}

/-- The local Hölder norm with both endpoints restricted to the given set. -/
def retainedTripleSetHolder {ι : Type} (Y : Set Torus) (V : Cfg) (w : Bp S → ℝ)
    (β σ : ℝ) (f : ι → Fine → Mat) : ℝ :=
  ⨆ y : Bp S,
    let j := S.toDomSeq.sc y.val
    let C : Set Fine := {z | S.ef z ∈ Y ∧ Blocks.dinf y.val z < S.L^j}
    let v := sSup {t | ∃ i x, x ∈ C ∧ t = ‖f i x‖}
    let m := sSup {t | ∃ i x x' path, x ∈ C ∧ x' ∈ C ∧ x ≠ x' ∧
      Blocks.d1 x x' ≤ S.L^j ∧ IsShortest x x' path ∧
      t = ((Blocks.d1 x x' : ℝ) / (S.L : ℝ)^j)^(-β) * ‖Ad (V.hol path) (f i x') - f i x‖}
    w y * (a0 S * aB S y)^(-σ) * (v+m)

/-- The regional pointwise norm of the third source component. -/
def retainedTripleSetValue {ι : Type} (Y : Set Torus) (w : Bp S → ℝ)
    (σ : ℝ) (f : ι → Fine → Mat) : ℝ :=
  sSup {t | ∃ i x, S.ef x ∈ Y ∧ t = landauSiteWeight w x * vectorBlockSpacing S x ^ (-σ) * ‖f i x‖}

/-- The three source norms used by a triple with local pair data. -/
def retainedTripleSetSourceNorm (Y : Set Torus) (V : Cfg) (w : Bp S → ℝ) (β : ℝ) (s : Source) : ℝ :=
  retainedTripleSetHolder Y V w β (-2) (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) +
  retainedTripleSetHolder Y V w β (-2) (fun _ : Unit => s.2.1) +
  retainedTripleSetValue Y w (-3) s.2.2

/-- The zero-extended sources of the proposition. -/
def RetainedTripleSetLieSource (Y : Set Torus) (s : Source) : Prop :=
  RetainedTripleLieSource G s ∧
  ∀ x, S.ef x ∉ Y → (∀ i j, s.1 i j x = 0) ∧ s.2.1 x = 0 ∧ ∀ i, s.2.2 i x = 0

/-- The sequence conditions (S1), with the gauge-trivial branch read on
the given cubes. -/
def RetainedTripleSetGeometry (ΩD : Set Torus) (P : RetainedPropagatorCorollaryParameters S.L)
    (θb ϱ θ : ℝ) : Prop :=
  S.IsWide ΩD ∧ P.size.R_sf ≤ S.R ∧
  max ϱ (max (4 * (S.L : ℝ)^2) (S.toContSeq.r1 (1/2) (θb/2))) ≤ RM ∧
  S.toContSeq.r1 (1/2) θ ≤ RM ∧ 16 ≤ ellT S.L S.mT ∧
  (P.size.m₁ ≤ S.mM ∨ P.size.m_sf ≤ S.mM)

/-- The local representations of the given moved configuration. Each
cube has its own gauge field and complex form. -/
def RetainedTripleSetBackground (Z : Set Torus) (V : Cfg) (εp α₁ : ℝ) (trivial : Prop) : Prop :=
  ∀ x ∈ retainedTripleSetEnlargement Z,
    let C := S.ef ⁻¹' retainedTripleSetCube x
    ∃ (U : Cfg) (X : Forms),
      (∀ i z, z ∈ bondsOf C i → U i z ∈ G.carrier ∧ X i z ∈ G.lieC ∧ V i z = AverageHolo.moveC U X i z) ∧
      (trivial → ∃ u : Fine → Matˣ, (∀ z ∈ C, u z ∈ G.carrier) ∧
        ∀ i z, z ∈ bondsOf C i → U i z = (RelativeAverage.oneC (N := N)).gauge u i z) ∧
      (∀ j ≤ S.k, PlaqBoundHS U (C ∩ S.toDomSeq.Ω j) (εp * (a0 S / sp S.L S.k j)^2)) ∧
      (∀ i z, z ∈ bondsOf C i → (S.L : ℝ)^(S.toDomSeq.sc z) * ‖X i z‖ ≤ α₁) ∧
      ∀ i j z, PlaqIn C j i z →
        let a := (S.L : ℝ)^(S.toDomSeq.sc z)
        a * ‖X i z‖ + a^2 * ‖Ad (U j z) (X i (z + unit _ j)) - X i z‖ ≤ α₁

/-- The given divergence parts are bounded only in the enlarged region. -/
def RetainedTripleSetData (Y : Set Torus) (V : Cfg) (s : Source) (β γ : ℝ) : Prop :=
  (∀ i j x, S.ef x ∈ Y → s.1 i j x ∈ G.lieC ∧ s.1 i j x = -s.1 j i x) ∧
  (∀ x, S.ef x ∈ Y → s.2.1 x ∈ G.lieC) ∧
  (∀ i x, S.ef x ∈ Y → s.2.2 i x ∈ G.lieC) ∧
  retainedTripleSetHolder Y V (fun _ => 1) β (-2) (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) ≤ γ ∧
  retainedTripleSetHolder Y V (fun _ => 1) β (-2) (fun _ : Unit => s.2.1) ≤ γ ∧
  retainedTripleSetValue Y (fun _ => 1) (-3) s.2.2 ≤ γ

/-- The operators act on the supported fine space and read exactly the
specified fine and layer bonds. -/
structure RetainedTripleSetOperators (hG : G.LieInput) (Z : Set Torus) where
  H : Rows[Z] →ₗ[ℂ] Space[hG,Z]
  H₀ : Rows[Z] →ₗ[ℂ] Space[hG,Z]
  green : Space[hG,Z] →ₗ[ℂ] Space[hG,Z]

/-- (T1) and (T3), at the pair on the relevant part of the torus. -/
structure RetainedTripleSetOperatorBounds (hG : G.LieInput) (Z : Set Torus) (V : Cfg)
    (op : RetainedTripleSetOperators hG Z) (β B θ : ℝ) : Prop where
  lift : ∀ w : Bp S → ℝ, landauWeightOfRate θ w → ∀ ν : Rows[Z], (∀ c, ν c ∈ G.lieC) →
    retainedTripleResponseNorm V w β (op.H ν).val ≤ B * retainedTripleSetLayerNorm Z w ν ∧
    retainedTripleResponseNorm V w β (op.H₀ ν).val ≤ B * retainedTripleSetLayerNorm Z w ν
  response : ∀ w : Bp S → ℝ, landauWeightOfRate θ w → ∀ s : Source,
    RetainedTripleSetLieSource (G := G) (retainedTripleSetEnlargement Z) s →
    retainedTripleResponseNorm V w β
      (op.green (retainedTripleCompress hG Z (retainedTripleSource V s))).val ≤
        B * retainedTripleSetSourceNorm (retainedTripleSetEnlargement Z) V w β s

/-- (T2) on the supported fine space with divergence sources on the enlargement. -/
def RetainedTripleSetHessian (hG : G.LieInput) (Z : Set Torus) (V : Cfg)
    (op : RetainedTripleSetOperators hG Z) (β B θ : ℝ) : Prop :=
  ∃ F : Rows[Z] →ₗ[ℂ] Source,
    (∀ ν : Rows[Z], (∀ c, ν c ∈ G.lieC) →
      RetainedTripleSetLieSource (G := G) (retainedTripleSetEnlargement Z) (F ν) ∧
      retainedTripleCompress hG Z (hessLin (aC S) hG (aC_ne S) V (op.H ν).val) =
        retainedTripleCompress hG Z (retainedTripleSource V (F ν))) ∧
    ∀ w : Bp S → ℝ, landauWeightOfRate θ w → ∀ ν : Rows[Z], (∀ c, ν c ∈ G.lieC) →
      retainedTripleSetSourceNorm (retainedTripleSetEnlargement Z) V w β (F ν) ≤
        B * retainedTripleSetLayerNorm Z w ν

/-- The relative constraint remainder on the layer rows read by the operators. -/
def retainedTripleSetRemainder (Z : Set Torus) (V : Cfg) (A : Forms) : Rows[Z] :=
  fun c => (c.val.ac : ℂ)⁻¹ •
    RemainderLink.Cseq S (fun _ => True) (fun W : Matˣ => LogM (W : Mat)) V c.val A

/-- The relative quadratic average on those same rows. -/
def retainedTripleSetQuadratic (Z : Set Torus) (V : Cfg) (A B : Forms) : Rows[Z] :=
  fun c => C2 S (fun _ => True) (fun W : Matˣ => LogM (W : Mat)) V A B c.val

/-- The ambient lift used in the physical trace pairing. -/
def retainedTripleSetLift (hG : G.LieInput) (Z : Set Torus) (op : RetainedTripleSetOperators hG Z) :
    Rows[Z] →ₗ[ℂ] Forms :=
  (Space[hG,Z]).subtype ∘ₗ op.H ∘ₗ piFun hG (retainedTripleSetRows Z)

/-- The potential defined from the actual supported lift and Hessian. -/
def retainedTripleSetPotential (hG : G.LieInput) (Z : Set Torus) (V : Cfg) (J : Forms)
    (op : RetainedTripleSetOperators hG Z) (D : Forms → Rows[Z]) (A : Forms) : ℂ :=
  Vpot (aC S) hG V J (retainedTripleSetLift hG Z op) D
    (fun W => D W - retainedTripleSetQuadratic Z V W W) (hessOp (aC S) hG V) A

/-- The supported trace gradient of that potential. -/
def retainedTripleSetGradient (hG : G.LieInput) (Z : Set Torus) (V : Cfg) (J : Forms)
    (op : RetainedTripleSetOperators hG Z) (D : Forms → Rows[Z]) (A : Space[hG,Z]) : Space[hG,Z] :=
  retainedTripleCompress hG Z (retainedPotentialGradient hG
    (fun W => retainedTripleSetPotential hG Z V J op D W.val) (retainedLieProjection hG A.val))

/-- The Hessian correction of the quadratic average paired against the given current. -/
def retainedTripleSetQuadraticOperator (hG : G.LieInput) (Z : Set Torus) (V : Cfg)
    (J : Forms) (op : RetainedTripleSetOperators hG Z) : Module.End ℂ Forms :=
  let R : (LBond S → Mat) →ₗ[ℂ] Rows[Z] := LinearMap.pi fun c => LinearMap.proj c.val
  let B : LinearMap.BilinForm ℂ Forms := (2 : ℂ) •
    ((C2 S (fun _ => True) (fun W : Matˣ => LogM (W : Mat)) V).compr₂
      ((pairForm1 (aC S)).flip J ∘ₗ retainedTripleSetLift hG Z op ∘ₗ R))
  symOp (pairForm1 (aC S)) (pairForm1_nondegenerate (a0_pos S)) B

/-- The four triple conclusions at a pair given on a set, at a given function `D` of the linearising step. -/
def RetainedTripleSetFixedPointsAtD {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hG : G.LieInput) (Z : Set Torus) (q₀ : E) (V : E → Cfg) (s : E → Source)
    (op : E → RetainedTripleSetOperators hG Z) (β B θ γ c₄ κ κ' a₅ C₇ : ℝ)
    (D : E × Space[hG,Z] → Rows[Z]) : Prop :=
  let J (q : E) := retainedTripleSource (V q) (s q)
  RetainedTripleFixedPointsForAtD hG Z q₀ V (fun q => (op q).H) (fun q => (op q).H₀)
    (fun q => (op q).green) (fun q => retainedTripleSetRemainder Z (V q))
    (fun q A => retainedTripleCompress hG Z (retainedTripleSetQuadraticOperator hG Z (V q) (J q) (op q) A))
    (fun q => retainedTripleSetGradient hG Z (V q) (J q) (op q))
    (retainedTripleSetLayerNorm Z)
    (fun w => retainedTripleSetSourceNorm (retainedTripleSetEnlargement Z) (V q₀) w β)
    (RetainedTripleSetLieSource (G := G) (retainedTripleSetEnlargement Z)) β B θ γ c₄ κ κ' a₅ C₇ D

/-- The four triple conclusions at a pair given on a set, with the values of the linearising step `D` in `𝔤^c` near
the base point and its size at the base point at most the size of its argument (so that `D` is identified, at the
nearby base points, with the function of the same conclusions there). -/
def RetainedTripleSetFixedPointsAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hG : G.LieInput) (Z : Set Torus) (q₀ : E) (V : E → Cfg) (s : E → Source)
    (op : E → RetainedTripleSetOperators hG Z) (β B θ γ c₄ κ κ' a₅ C₇ : ℝ) : Prop :=
  ∃ D : E × Space[hG,Z] → Rows[Z],
    (∀ A : Space[hG,Z], landauValueNorm (fun _ => 1) (-1) A.val ≤ retainedLinearisingRadius S.L c₄ κ κ' B →
      (∀ᶠ z in 𝓝 (q₀,A), ∀ c, D z c ∈ G.lieC) ∧
      retainedTripleSetLayerNorm Z (fun _ => 1) (D (q₀,A)) ≤ landauValueNorm (fun _ => 1) (-1) A.val) ∧
    RetainedTripleSetFixedPointsAtD hG Z q₀ V s op β B θ γ c₄ κ κ' a₅ C₇ D

/-- The upgraded operator constant in the manuscript. -/
def retainedTripleSetConstant (δ₀ c₆ B : ℝ) : ℝ :=
  (4 * Real.exp δ₀ + 252 * (N : ℝ) * Real.sqrt N * S.L * c₆ * retainedAverageWeightLoss S δ₀) * B

/-- `prop:triple-set`, with the regional pair hypotheses and the actual
point-25 gradient, fixed point, derivative and reconstructed solution. -/
def RetainedTripleSetTheorem (hG : G.LieInput) (L : ℕ) (β θ : ℝ) : Prop :=
  ∃ cPair cAvg c₆ cTr CTr : ℝ,
    0 < cPair ∧ 0 < cAvg ∧ 0 < c₆ ∧ 0 < cTr ∧ 0 < CTr ∧
    ∀ B δ₀ : ℝ, 1 ≤ B → θ ≤ δ₀/8 →
      let B' := (4 * Real.exp δ₀ + 252 * (N : ℝ) * Real.sqrt N * L * c₆ *
        ((L : ℝ)^3 * Real.exp (δ₀ * L))) * B
      ∃ c₄ κ κ' a₅ C₇ : ℝ,
        0 < c₄ ∧ 0 < κ ∧ 0 < κ' ∧ 0 < a₅ ∧ 1 ≤ C₇ ∧
        cTr / B'^3 ≤ a₅ ∧ C₇ ≤ CTr * B'^7 ∧
        4 * a₅ ≤ retainedLinearisingRadius L c₄ κ κ' B' ∧
        ∀ (S : SeqDom), S.L = L →
        ∀ (ΩD Z Y : Set (Tor (ellT S.L S.mT))) (P : RetainedPropagatorCorollaryParameters S.L)
          (θb ϱ εp α₁ γ : ℝ),
          RetainedTripleSetGeometry ΩD P θb ϱ θ → Z ⊆ Y →
          (∀ x ∈ retainedTripleSetEnlargement Z, retainedTripleSetCube x ⊆ Y) →
          0 ≤ εp → εp ≤ cPair → 0 ≤ α₁ → α₁ ≤ cPair →
          (S.L : ℝ)^2 * εp ≤ cAvg → (S.L : ℝ)*α₁ ≤ cAvg →
          Real.sqrt N * εp + 10 * (S.L : ℝ)^2 * α₁ ≤ c₆ / (S.L : ℝ)^2 →
          0 ≤ γ → γ ≤ min 1 (1/C₇) →
          ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (q₀ : E)
            (V : E → Config N (SequenceAverages.N0 S))
            (s : E → Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
              Form1 N (SequenceAverages.N0 S))
            (op : E → RetainedTripleSetOperators (S := S) hG Z),
            (∀ i x, x ∈ bondsOf (S.ef ⁻¹' Y) i →
              AnalyticAt ℂ (fun q => ((V q i x : Matˣ) : Mat)) q₀) → AnalyticAt ℂ s q₀ →
            (∀ ν, AnalyticAt ℂ (fun q => (op q).H ν) q₀ ∧ AnalyticAt ℂ (fun q => (op q).H₀ ν) q₀) →
            (∀ A, AnalyticAt ℂ (fun q => (op q).green A) q₀) →
            (∀ᶠ q in 𝓝 q₀,
              RetainedTripleSetBackground (G := G) Z (V q) εp α₁ (¬ P.size.m₁ ≤ S.mM) ∧
              RetainedTripleSetData (G := G) (retainedTripleSetEnlargement Z) (V q) (s q) β γ ∧
              RetainedTripleSetOperatorBounds hG Z (V q) (op q) β B θ) →
            RetainedTripleSetHessian hG Z (V q₀) (op q₀) β B' θ ∧
              RetainedTripleSetFixedPointsAt hG Z q₀ V s op β B' θ γ c₄ κ κ' a₅ C₇

end

end CoreLean.WalkLocal
