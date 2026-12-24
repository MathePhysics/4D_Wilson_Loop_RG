module

public import CoreLean.PairDirichletBackgroundOperatorAnalytic
public import CoreLean.PropagatorsCorTheorem
public import CoreLean.LandauGauge

@[expose] public section

/-! The four conclusions of the theorem on the retained Landau-gauge operators. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators WalkBridge
  ConcretePairing PairConcrete BlockFormDirichlet SFBounds CompressedInverse
  SmallFieldBlocks MultiscaleAverages Transports VecUnits
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "LayerFields" => LBond S → Mat
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "spacing[" y "]" => (a0 S * aB S y)
local notation "decay[" r "," y "," p "]" => Real.exp (-(r * dB S y p))
set_option quotPrecheck false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1
set_option quotPrecheck false in
local notation "data[" V "," J "," ΩD "]" =>
  (⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩ : Data S N)

/-- The Green bounds (iv) and (v), without the covariant Laplacian of
the output. The operator is a corrected supported Green inverse. -/
structure RetainedLandauGreenBounds
    (U V : Config N (SequenceAverages.N0 S)) (F : Module.End ℂ Forms)
    (δ β₀ ε B₀ Bβ B'₀ B'β : ℝ) : Prop where
  pointwise :
    ∀ (y p : Bp S) (x : Fine), x ∈ block[y] → ∀ (b : Bool) (i κ : Fin 4)
      (f : Forms) (M : ℝ), 0 ≤ M → (∀ j z, ‖f j z‖ ≤ M) →
      SuppIn (↑block[p] : Set Fine) f →
      ‖F f i x‖ ≤ (B₀ * decay[δ,y,p]) * (spacing[y] ^ 2 * M) ∧
      ‖vectorSignedDiff b (aC S) V κ (F f) i x‖ ≤ (B₀ * decay[δ,y,p]) * (spacing[y] * M)
  sourcePointwise :
    ∀ (y p : Bp S) (x : Fine), x ∈ block[y] → ∀ (b d : Bool) (i κ : Fin 4)
      (f : Fin 4 → Forms) (M : ℝ), 0 ≤ M → (∀ ν j z, ‖f ν j z‖ ≤ M) →
      let g := F (physicalVectorDivergence d (aC S) V f)
      ((∀ ν, SuppIn (↑block[p] : Set Fine) (f ν)) →
        ‖g i x‖ ≤ (B₀ * decay[δ,y,p]) * (spacing[y] * M)) ∧
      ((∀ ν j z, aB S p ≤ (Blocks.dinf z p.1 : ℝ) → f ν j z = 0) → ∀ H : ℝ, 0 ≤ H →
        (∀ ν j, holderNorm S.L (S.toDomSeq.sc p.1) U ε (fun (_ : Unit) z => f ν j z) ≤ H) →
        ‖vectorSignedDiff b (aC S) V κ g i x‖ ≤ (B'₀ * decay[δ,y,p]) * (H + M))
  outputHolder :
    ∀ (y p : Bp S) (β : ℝ), 0 ≤ β → β ≤ β₀ → ∀ (ζ : Fine → ℝ) (Z₀ Zβ : ℝ),
      0 ≤ Z₀ → 0 ≤ Zβ → BlockHolderCutoff S y β ζ Z₀ Zβ →
      ∀ (b : Bool) (i κ : Fin 4) (f : Forms) (M : ℝ), 0 ≤ M →
        (∀ j z, aB S p ≤ (Blocks.dinf z p.1 : ℝ) → f j z = 0) → (∀ j z, ‖f j z‖ ≤ M) →
        ScalarCutoffHolderBound U V y β
          (fun x => (ζ x : ℂ) • vectorSignedDiff b (aC S) V κ (F f) i x)
          ((Bβ * decay[δ,y,p]) * (spacing[y] * ((Z₀ + Zβ) * M)))
  sourceHolder :
    ∀ (y p : Bp S) (β : ℝ), 0 ≤ β → β ≤ β₀ → ∀ (ζ : Fine → ℝ) (Z₀ Zβ : ℝ),
      0 ≤ Z₀ → 0 ≤ Zβ → BlockHolderCutoff S y β ζ Z₀ Zβ →
      ∀ (b d : Bool) (i κ : Fin 4) (f : Fin 4 → Forms) (M : ℝ), 0 ≤ M →
        (∀ ν j z, aB S p ≤ (Blocks.dinf z p.1 : ℝ) → f ν j z = 0) → (∀ ν j z, ‖f ν j z‖ ≤ M) →
        let g := F (physicalVectorDivergence d (aC S) V f)
        let cut (v : Forms) := fun x => (ζ x : ℂ) • v i x
        ScalarCutoffHolderBound U V y β (cut g)
          ((Bβ * decay[δ,y,p]) * (spacing[y] * ((Z₀ + Zβ) * M))) ∧
        (β + ε ≤ 1 → ∀ H : ℝ, 0 ≤ H →
          (∀ ν j, holderNorm S.L (S.toDomSeq.sc p.1) U (β + ε) (fun (_ : Unit) z => f ν j z) ≤ H) →
          ScalarCutoffHolderBound U V y β (cut (vectorSignedDiff b (aC S) V κ g))
            ((B'β * decay[δ,y,p]) * ((Z₀ + Zβ) * (H + M))))

open scoped Classical in
/-- The physical kernel estimate for an inverse compressed to the retained layer. -/
def RetainedLandauLayerKernelBounds {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ Forms) (δ B : ℝ) : Prop :=
  ∀ (c p : retainedLayerBonds S ΩD) (Z : Mat), Z ∈ G.lieC →
    ‖retainedLayerGreenSolve hG V F (Pi.single p ((↑(p.val.ac ^ 4) : ℂ)⁻¹ • Z)) c‖ ≤
      B * c.val.ac⁻¹ ^ 2 * p.val.ac⁻¹ ^ 4 *
        decay[δ,layerInitialCenter c.val,layerInitialCenter p.val] * ‖Z‖

open scoped Classical in
/-- The pointwise and cutoff Hölder estimates on a physical minimiser kernel. -/
def RetainedLandauMinimiserKernelBounds {G : GaugeGroup N}
    (ΩD : Set (Tor (ellT S.L S.mT))) (U V : Config N (SequenceAverages.N0 S))
    (H : LayerFields →ₗ[ℂ] Forms) (δ B : ℝ) (Bβ : ℝ → ℝ) : Prop :=
  ∀ (y : Bp S) (p : retainedLayerBonds S ΩD) (Z : Mat), Z ∈ G.lieC →
    let W := H (Pi.single p.val ((↑(p.val.ac ^ 4) : ℂ)⁻¹ • Z))
    (∀ (x : Fine), x ∈ block[y] → ∀ (i κ : Fin 4) (b : Bool),
      ‖W i x‖ + spacing[y] * ‖vectorSignedDiff b (aC S) V κ W i x‖ ≤
        B * p.val.ac⁻¹ ^ 4 * decay[δ / 2,y,layerInitialCenter p.val] * ‖Z‖) ∧
    (∀ (β β₀ : ℝ), 0 ≤ β → β ≤ β₀ → β₀ < 1 → ∀ (ζ : Fine → ℝ) (Z₀ Zβ : ℝ),
      0 ≤ Z₀ → 0 ≤ Zβ → BlockHolderCutoff S y β ζ Z₀ Zβ → ∀ (i κ : Fin 4) (b : Bool),
        ScalarCutoffHolderBound U V y β
          (fun x => (ζ x : ℂ) • vectorSignedDiff b (aC S) V κ W i x)
          (Bβ β₀ * spacing[y]⁻¹ * ((Z₀ + Zβ) * p.val.ac⁻¹ ^ 4) *
            decay[δ / 2,y,layerInitialCenter p.val] * ‖Z‖))

/-- The retained gradient, as a linear map between the ambient spaces. -/
def retainedLandauD {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) :
    Scalars →ₗ[ℂ] Forms :=
  piF1 hG (S.ef ⁻¹' ΩD) ∘ₗ D0L (aC S) V ∘ₗ piF0 hG (S.ef ⁻¹' ΩD)

/-- The transpose of the retained gradient. -/
def retainedLandauDs {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) :
    Forms →ₗ[ℂ] Scalars :=
  piF0 hG (S.ef ⁻¹' ΩD) ∘ₗ Ds1L (aC S) V ∘ₗ piF1 hG (S.ef ⁻¹' ΩD)

/-- The layer average, with the retained complexified Lie compression. -/
def retainedLandauQ {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) :
    Forms →ₗ[ℂ] LayerFields :=
  retainedLayerExtendL ΩD ∘ₗ piFun hG (retainedLayerBonds S ΩD) ∘ₗ
    retainedLayerRestrictL ΩD ∘ₗ Qseq S (fun _ => True) logM V ∘ₗ piF1 hG (S.ef ⁻¹' ΩD)

/-- The directions along the retained gauge orbits for either corrected inverse. -/
def RetainedLandauGaugeIdentities {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ Forms) (H : LayerFields →ₗ[ℂ] Forms) : Prop :=
  let d := data[V,(0 : Forms),ΩD]
  let D := retainedLandauD hG ΩD V
  let Ds := retainedLandauDs hG ΩD V
  let R := RsD S hG d.inN d.log d.U d.aa d.ΩD
  let G' := Gp S hG d.inN d.log d.U d.aa d.ΩD
  let Q := retainedLandauQ hG ΩD V
  let Qs := QseqStar S d.inN d.log d.U
  F ∘ₗ D ∘ₗ R = D ∘ₗ G' ∘ₗ R ∧ R ∘ₗ Ds ∘ₗ F ∘ₗ Qs = 0 ∧
    Q ∘ₗ F ∘ₗ D ∘ₗ R = 0 ∧ R ∘ₗ Ds ∘ₗ H = 0

/-- The current identities and the variational conclusion on the retained spaces. -/
def RetainedLandauCurrentClauses {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms) : Prop :=
  let D := S.ef ⁻¹' ΩD
  let d := data[V,J,ΩD]
  let P := piF1 hG D
  let Cπ := dirichletDeltaPi S hG d
  let Fπ := dirichletGpi S hG d
  let F₁ := dirichletG1 hG ΩD V J
  let Hπ := dirichletHpi hG ΩD V J
  let H₁ := dirichletH1 hG ΩD V J
  let Q := Qseq S (fun _ => True) logM V
  let Qs := QseqStar S (fun _ => True) logM V
  let Δ := hessLin (aC S) hG (aC_ne S) V
  let Rd := RsD S hG (fun _ => True) logM V 1 D ∘ₗ Ds1L (aC S) V
  (J = current (aC S) hG V →
    (∀ A B' : Forms, P A = A → P B' = B' →
      pairForm1 (aC S) A ((Δ - Cπ) B') =
        pairForm1 (aC S) (dirichletPcal hG d A) (Δ (dirichletPcal hG d B'))) ∧
    (∀ (A : Forms) (lam : Scalars), P A = A → piF0 hG D lam = lam →
      Qpseq S (fun _ => True) logM V lam = 0 →
      let A' := A - D0L (aC S) V lam
      pairForm1 (aC S) A' ((Δ - Cπ) A') = pairForm1 (aC S) A ((Δ - Cπ) A)) ∧
    RetainedLandauGaugeIdentities hG ΩD V Fπ Hπ ∧
    RetainedLandauGaugeIdentities hG ΩD V F₁ H₁ ∧
    (LatticeKappa.IsGField G V →
      (∀ F' ∈ ({Fπ, F₁} : Set (Module.End ℂ Forms)), ∀ A B' : Forms,
        pairForm1 (aC S) (F' A) B' = pairForm1 (aC S) A (F' B')) ∧
      (∀ F' ∈ ({Fπ, F₁} : Set (Module.End ℂ Forms)), ∀ A : Forms,
        P A = A → (∀ i x, A i x ∈ G.lie) → A ≠ 0 →
        0 < (pairForm1 (aC S) (F' A) A).re) ∧
      (∀ F' ∈ ({Fπ, F₁} : Set (Module.End ℂ Forms)), ∀ ν μ : retainedLayerBonds S ΩD → Mat,
        pairLB S N (Q (F' (Qs (extendLayerData S ν)))) (extendLayerData S μ) =
          pairLB S N (extendLayerData S ν) (Q (F' (Qs (extendLayerData S μ))))) ∧
      (∀ F' ∈ ({Fπ, F₁} : Set (Module.End ℂ Forms)), ∀ ν : retainedLayerBonds S ΩD → Mat,
        (∀ c, ν c ∈ G.lie) → ν ≠ 0 →
        0 < (pairLB S N (Q (F' (Qs (extendLayerData S ν)))) (extendLayerData S ν)).re) ∧
      (∀ ν : retainedLayerBonds S ΩD → Mat, (∀ c, ν c ∈ G.lie) →
        let Hν := Hπ (extendLayerData S ν)
        let energy (A : Forms) := (1 / 2 : ℝ) * (pairForm1 (aC S) A (Δ A)).re
        P Hν = Hν ∧ (∀ i x, Hν i x ∈ G.lie) ∧ Rd Hν = 0 ∧
        (∀ c : retainedLayerBonds S ΩD, Q Hν c.val = ν c) ∧
        ∀ A : Forms, P A = A → (∀ i x, A i x ∈ G.lie) → Rd A = 0 →
          (∀ c : retainedLayerBonds S ΩD, Q A c.val = ν c) →
          A ≠ Hν → energy Hν < energy A)))

open scoped Classical in
/-- The conclusion at a Landau pair, as formulated on the fine and
retained layer spaces of the concrete Dirichlet model. -/
def RetainedLandauOperatorsAt {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
    (X J : Forms) (γ δ B : ℝ) (Bβ : ℝ → ℝ) (Bmix : ℝ → ℝ → ℝ) : Prop :=
  let V (A : Forms) := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) A)
  let d (A K : Forms) := data[V A,K,ΩD]
  let D := S.ef ⁻¹' ΩD
  let P := piF1 hG D
  let Cπ := dirichletDeltaPi S hG (d X J)
  let C₁ := Cπ + dirichletDelta2pi hG ΩD (V X) J
  let T := DeltaAD S hG (fun _ => True) logM (V X) 1 D (aC_ne S)
  let F := GsD S hG (fun _ => True) logM (V X) 1 D (aC_ne S)
  let Fπ := dirichletGpi S hG (d X J)
  let F₁ := dirichletG1 hG ΩD (V X) J
  let Hπ := dirichletHpi hG ΩD (V X) J
  let H₁ := dirichletH1 hG ΩD (V X) J
  let Q := Qseq S (fun _ => True) logM (V X)
  let K (F' : Module.End ℂ Forms) := kerLin (retainedLayerGreenKernel hG (V X) F' (ΩD := ΩD))
  (RetainedPropagatorInvertible hG ΩD (V X) ∧ IsUnit (ckern P (T - Cπ)) ∧
    IsUnit (ckern P (T - C₁)) ∧ IsUnit (K Fπ) ∧ IsUnit (K F₁) ∧
    (∀ A : Forms,
      AnalyticAt ℂ (fun p : Forms × Forms => dirichletGpi S hG (d p.1 p.2) A) (X, J) ∧
      AnalyticAt ℂ (fun p : Forms × Forms => dirichletG1 hG ΩD (V p.1) p.2 A) (X, J) ∧
      AnalyticAt ℂ (fun p : Forms × Forms => dirichletDeltaPi S hG (d p.1 p.2) A) (X, J) ∧
      AnalyticAt ℂ (fun p : Forms × Forms => dirichletDelta2 hG ΩD (V p.1) p.2 A) (X, J)) ∧
    (∀ ν : LayerFields,
      AnalyticAt ℂ (fun p : Forms × Forms => dirichletHpi hG ΩD (V p.1) p.2 ν) (X, J) ∧
      AnalyticAt ℂ (fun p : Forms × Forms => dirichletH1 hG ΩD (V p.1) p.2 ν) (X, J)) ∧
    (∀ A : Forms, HasSum (fun n : ℕ => (F * (Cπ * F)^n) A) (Fπ A) ∧
      HasSum (fun n : ℕ => (F * (C₁ * F)^n) A) (F₁ A))) ∧
  (∀ (y : Bp S) (i : Fin 4) (x : Fine), x ∈ block[y] → ∀ (A : Forms) (M : ℝ), 0 ≤ M →
    (∀ (p : Bp S) j z, dB S y p ≤ 5 * S.L → z ∈ block[p] → ‖A j z‖ ≤ M) →
    ‖dirichletDelta2 hG ΩD (V X) J A i x‖ ≤ B * γ * spacing[y]⁻¹ ^ 2 * M) ∧
  ((∀ β₀ ε : ℝ, 0 ≤ β₀ → β₀ < 1 → 0 < ε → ε ≤ 1 →
      RetainedLandauGreenBounds U (V X) Fπ δ β₀ ε B (Bβ β₀) (Bmix ε 0) (Bmix ε β₀) ∧
      RetainedLandauGreenBounds U (V X) F₁ δ β₀ ε B (Bβ β₀) (Bmix ε 0) (Bmix ε β₀)) ∧
    RetainedLandauLayerKernelBounds hG ΩD (V X) Fπ δ B ∧
    RetainedLandauLayerKernelBounds hG ΩD (V X) F₁ δ B ∧
    RetainedLandauMinimiserKernelBounds (G := G) ΩD U (V X) Hπ δ B Bβ ∧
    RetainedLandauMinimiserKernelBounds (G := G) ΩD U (V X) H₁ δ B Bβ) ∧
  (∀ (ν : retainedLayerBonds S ΩD → Mat), (∀ p, ν p ∈ G.lieC) →
    ∀ c : retainedLayerBonds S ΩD, Q (Hπ (extendLayerData S ν)) c.val = ν c ∧
      Q (H₁ (extendLayerData S ν)) c.val = ν c) ∧
  RetainedLandauCurrentClauses hG ΩD (V X) J

/-- The target theorem, with the geometric thresholds supplied by the
propagator and pair-operator theorems and constants chosen uniformly. -/
def RetainedLandauOperatorsTheorem {G : GaugeGroup N} (hG : G.LieInput)
    (L m₁ R₁ : ℕ) (ϱb ā₀ cPair c₄ cRS cDiv : ℝ) : Prop :=
  ∃ a₂ δ B : ℝ, 0 < a₂ ∧ 0 < δ ∧ 0 ≤ B ∧
    a₂ ≤ ā₀ / 2 ∧ a₂ ≤ 1 / (320 * (L : ℝ)) ∧
    a₂ ≤ cPair / (30 * Real.sqrt N * (L : ℝ)^3) ∧
    a₂ ≤ c₄ / (30 * Real.sqrt N * (L : ℝ)^5) ∧
    a₂ ≤ cRS / (30 * (N : ℝ) * (L : ℝ)^3) ∧ a₂ ≤ cDiv / (4 * (L : ℝ)^3) ∧
    ∃ (Bβ : ℝ → ℝ) (Bmix : ℝ → ℝ → ℝ),
      (∀ β ε : ℝ, 0 ≤ β → β < 1 → 0 < ε → ε ≤ 1 →
        0 ≤ Bβ β ∧ 0 ≤ Bmix ε 0 ∧ 0 ≤ Bmix ε β) ∧
      ∀ S : SeqDom, S.L = L → m₁ ≤ S.mM → R₁ ≤ S.R →
        ϱb ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      ∀ ΩD : Set (Tor (ellT S.L S.mT)), WideDom S (S.ef ⁻¹' ΩD) →
        (∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), GridDirichlet S hM hR ΩD) →
      ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
        LatticeKappa.IsGField G U → S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
      ∀ (X J : Form1 N (SequenceAverages.N0 S)) (α₁ γ : ℝ),
        0 ≤ α₁ → 0 ≤ γ → RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α₁ →
        (∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → X i x ∈ G.lieC) →
        (∀ i x, J i x ∈ G.lieC) →
        (∀ i x, vectorBlockSpacing S x ^ 3 * ‖J i x‖ ≤ γ) →
        (S.L : ℝ)^S.mM * α₀ + α₁ + γ ≤ a₂ →
        RetainedLandauOperatorsAt hG ΩD U X J γ δ B Bβ Bmix

end

end CoreLean.WalkLocal
