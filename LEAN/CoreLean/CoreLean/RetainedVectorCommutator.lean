module

public import CoreLean.RetainedWalkCubeComplete
public import CoreLean.WalkVecDiv
public import CoreLean.VecCommutatorIII
public import CoreLean.VecWalkUnitsOp
public import CoreLean.WalkVectorDirichletAdjoint

@[expose] public section

/-! The vector commutator and the localized vector Green factor. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge SequenceAverages SequenceOperators PairConcrete SFBounds
  SmallFieldBlocks Transports ConcretePairing
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "spacing[" y "]" => (a0 S * aB S y)
set_option quotPrecheck false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1

/-- The commutator with the physical operator Δ + DD* + Q*Q. Its
values in the statement are sampled on the retained bonds. -/
def retainedVectorCommutator {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) (h : Fine → ℝ) : Op :=
  HL h * Asop S hG U - Asop S hG U * HL h

/-- The exact coefficient in both vector commutator bounds. -/
def retainedVectorCommutatorConstant (L N : ℕ) (CΔ C_Q : ℝ) : ℝ :=
  2^9 * (L : ℝ)^2 + (L : ℝ)^2 * CΔ + 2^7 * N * L * C_Q

/-- The supremum of the value norms over the components and sites in a region. -/
def retainedVectorRegionNorm (A : Forms) (X : Set Fine) : ℝ :=
  sSup {s | ∃ ν z, z ∈ X ∧ s = ‖A ν z‖}

/-- The supremum over the two kinds of signed first differences. -/
def retainedVectorRegionDerivativeNorm (U : Config N (SequenceAverages.N0 S))
    (A : Forms) (X : Set Fine) : ℝ :=
  sSup {s | ∃ b κ ν z, z ∈ X ∧ s = ‖signedDiff b (aC S) U κ (A ν) z‖}

/-- The region of the two-spacing stencil on a walk cube. -/
def retainedVectorStencil (j : ℕ) (x : Fine) : Set Fine :=
  {z | Blocks.dinf z x ≤ 2 * S.L * S.L^j}

/-- The sites joined by one signed fine bond. -/
def retainedVectorNeighbours (x : Fine) : Set Fine :=
  {z | ∃ (b : Bool) (κ : Fin 4), z = walkCubeShift b κ x}

/-- Lie-valued vector forms continued by zero off the retained bonds. -/
def retainedVectorSupported {G : GaugeGroup N} (D : Set Fine) (A : Forms) : Prop :=
  (∀ μ x, A μ x ∈ G.lieC) ∧ ∀ μ x, x ∉ bondsOf D μ → A μ x = 0

/-- Pointwise commutator estimate with the stencil support assertion. -/
def RetainedVectorCommutatorPointwise {G : GaugeGroup N} (hG : G.LieInput)
    (D : Set Fine) (U : Config N (SequenceAverages.N0 S))
    (j : ℕ) (h : Fine → ℝ) (Ch CΔ C_Q : ℝ) : Prop :=
  ∀ A : Forms, retainedVectorSupported (G := G) D A → ∀ μ x, x ∈ bondsOf D μ →
    let X := retainedVectorStencil (S := S) j x
    let m := Ch / sM S j
    let C := retainedVectorCommutatorConstant S.L N CΔ C_Q
    ‖retainedVectorCommutator hG U h A μ x‖ ≤ C * m *
        (retainedVectorRegionDerivativeNorm U A X +
          (sp S.L S.k j)⁻¹ * retainedVectorRegionNorm A X) ∧
    ((∀ z ∈ X, h z = 0) → retainedVectorCommutator hG U h A μ x = 0)

/-- The twenty divergence sources and the boundary-corrected remainder. -/
def RetainedVectorCommutatorDivergence {G : GaugeGroup N} (hG : G.LieInput)
    (D : Set Fine) (U : Config N (SequenceAverages.N0 S))
    (j : ℕ) (h : Fine → ℝ) (Ch CΔ C_Q : ℝ) : Prop :=
  ∃ (dir : Fin 4 → Fin 20 → Bool × Fin 4)
    (g : Fin 4 → Fin 20 → Forms →ₗ[ℂ] Scalars) (s : Op),
    ∀ A : Forms, retainedVectorSupported (G := G) D A →
      (∀ μ i z, z ∉ D → g μ i A z = 0) ∧
      (∀ μ i z, ‖g μ i A z‖ ≤
        2 * (Ch / sM S j) * retainedVectorRegionNorm A (retainedVectorNeighbours z)) ∧
      ∀ μ x, x ∈ bondsOf D μ →
        retainedVectorCommutator hG U h A μ x =
          (∑ i : Fin 20, signedDiff (dir μ i).1 (aC S) U (dir μ i).2 (g μ i A) x) + s A μ x ∧
        ‖s A μ x‖ ≤ retainedVectorCommutatorConstant S.L N CΔ C_Q * (Ch / sM S j) *
          (sp S.L S.k (S.toDomSeq.sc x))⁻¹ * retainedVectorRegionNorm A (retainedVectorStencil j x)

/-- The manuscript's common constant for the localized factors. -/
def retainedVectorUnitConstant (L N : ℕ) (Ch δ : ℝ) : ℝ :=
  2^10 * N * (3 * (8 * (L : ℝ) + 2)^4) * Ch^2 * (L : ℝ)^6 *
    Real.exp (34 * L * δ)

def retainedVectorUnitHolder {ι : Type} [Fintype ι]
    (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (y : Bp S) (A : ι → Forms) : ℝ :=
  holderNorm S.L (S.toDomSeq.sc y.1) U β (fun i : ι × Fin 4 => A i.1 i.2) + ‖A‖

def retainedVectorUnitL2 {ι : Type} [Fintype ι] (A : ι → Forms) : ℝ :=
  (a0 S)^2 * Real.sqrt (∑ i, VecUnits.n2 (A i)^2)

def retainedVectorUnitSource {ι : Type} {G : GaugeGroup N}
    (D X : Set Fine) (A : ι → Forms) : Prop :=
  ∀ i, retainedVectorSupported (G := G) D (A i) ∧ VecUnits.SuppIn X (A i)

/-- Symmetry and all the walk-unit assertions on F, at the physical
local vector Green operator. The scalar differences act componentwise. -/
def RetainedVectorFactorEstimates {G : GaugeGroup N}
    (D : Set Fine) (U : Config N (SequenceAverages.N0 S))
    (j : ℕ) (c : Tor (ellT S.L S.mT)) (h : Fine → ℝ) (Glocal : Op)
    (Ch δ β ε B₀ Bβzero Bβ₀ B'₀ B'β₀ : ℝ) : Prop :=
  let F := HL h * Glocal * HL h
  let C := retainedVectorUnitConstant S.L N Ch δ
  let B := B₀ + Bβ₀
  let diff (b : Bool) (κ : Fin 4) (v : Forms) := vectorSignedDiff b (aC S) U κ v
  let lap (v : Forms) := fun ν => Lap (aC S) U (v ν)
  WalkIdentities.IsAdj (pairForm1 (aC S)) Glocal Glocal ∧
  WalkIdentities.IsAdj (pairForm1 (aC S)) F F ∧
  ∀ y y' : Bp S, y.1 ∈ tcube S j c 0 → y'.1 ∈ tcube S j c 0 →
    let qd := Real.exp (-(δ * dB S y y'))
    ∀ (ι : Type) [Fintype ι] (Λ : ι → Forms) (b : Bool) (κ : Fin 4) (b' : Bool) (κ' : Fin 4),
      let DF := fun i : ι => diff b κ (F (Λ i))
      let FD := fun i : ι => F (diff b κ (Λ i))
      let DFD := fun i : ι => diff b κ (F (diff b' κ' (Λ i)))
      (retainedVectorUnitSource (G := G) D (↑block[y'] : Set Fine) Λ →
        (∀ i μ x, x ∈ block[y] →
          ‖DF i μ x‖ ≤ C * B₀ * spacing[y] * qd * ‖Λ‖ ∧
          ‖FD i μ x‖ ≤ C * B₀ * spacing[y] * qd * ‖Λ‖ ∧
          ‖lap (F (Λ i)) μ x‖ ≤ C * B₀ * qd * ‖Λ‖) ∧
        (∀ ζ : Fine → ℝ, (∀ z ∉ walkCubeEnlargedBlock y, ζ z = 0) →
          let M := C * B * spacing[y] *
            (walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ + ‖ζ‖) * qd * ‖Λ‖
          retainedVectorUnitHolder U β y (fun i => HL ζ (DF i)) ≤ M ∧
          retainedVectorUnitHolder U β y (fun i => HL ζ (FD i)) ≤ M) ∧
        ∀ g : Fine → ℝ, (∀ z ∉ (↑block[y] : Set Fine), g z = 0) →
          let M := C * B₀ * ‖g‖ * qd * retainedVectorUnitL2 Λ
          retainedVectorUnitL2 (fun i => HL g (F (Λ i))) ≤ M * spacing[y]^2 ∧
          retainedVectorUnitL2 (fun i => HL g (DF i)) ≤ M * spacing[y] ∧
          retainedVectorUnitL2 (fun i => HL g (FD i)) ≤ M * spacing[y] ∧
          retainedVectorUnitL2 (fun i => HL g (diff b κ (diff b' κ' (F (Λ i))))) ≤ M ∧
          retainedVectorUnitL2 (fun i => HL g (DFD i)) ≤ M ∧
          retainedVectorUnitL2 (fun i => HL g (F (diff b κ (diff b' κ' (Λ i))))) ≤ M) ∧
      (retainedVectorUnitSource (G := G) D (walkCubeEnlargedBlock y') Λ →
        (∀ i μ x, x ∈ block[y] →
          ‖DFD i μ x‖ ≤ C * (B₀ + Bβzero + B'₀ + B'₀) * qd *
            retainedVectorUnitHolder U ε y' Λ) ∧
        (β + ε ≤ 1 → ∀ ζ : Fine → ℝ, (∀ z ∉ walkCubeEnlargedBlock y, ζ z = 0) →
          retainedVectorUnitHolder U β y (fun i => HL ζ (DFD i)) ≤
          C * (B + B'₀ + B'β₀) * (walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ + ‖ζ‖) *
            qd * retainedVectorUnitHolder U (β + ε) y' Λ))

/-- All three clauses at the Dirichlet walk cube and its actual local inverse. -/
def RetainedVectorCommutatorTheorem {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (q : (WalkBridge.toScales S hM hR).Idx) (hqD : (toDomainsDirichlet S hM hR hD).InD q)
    (U : Config N (SequenceAverages.N0 S)) (Ch CΔ C_Q δ β ε B₀ Bβzero Bβ₀ B'₀ B'β₀ : ℝ) : Prop :=
  let hq := inD_of_inDdir S hM hR hD hqD
  let D := S.ef ⁻¹' ΩD
  let T := cubeT hM hR hq hme heM
  let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
  let Glocal := GsD T hG (fun _ => True) logM U 1 (T.ef ⁻¹' Ω) (aC_ne T)
  let h := hWDir S hM hR hD q
  RetainedVectorCommutatorPointwise hG D U q.1 h Ch CΔ C_Q ∧
  RetainedVectorCommutatorDivergence hG D U q.1 h Ch CΔ C_Q ∧
  RetainedVectorFactorEstimates (G := G) D U q.1 (cubeC hM hR (q := q))
    h Glocal Ch δ β ε B₀ Bβzero Bβ₀ B'₀ B'β₀

end

end CoreLean.WalkLocal
