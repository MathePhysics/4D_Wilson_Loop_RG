module

public import CoreLean.AxialFamilies
public import CoreLean.RemainderLink
public import CoreLean.RetainedGaugeTruncation
public import CoreLean.RetainedLandauOperatorsManuscript

@[expose] public section

/-! The fields, transformations, and equations of Section 8 on the retained lattice. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages
open RelativeAverage LatticePaths RegularAverages SequenceOperators BlockPaths
open SFBounds SmallFieldBlocks WalkBridge
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "logUnit" => (fun W : GLN => LogM (W : Mat))

/-- The point of the torus occupied by a site in level coordinates. -/
def levelPoint (S : SeqDom) (j : ℕ)
    (x : Site (nn (hS S) S.mT S.k j)) : Tor (ellT S.L S.mT) :=
  Lattices.emb S.L (S.k - j) S.mT x

/-- The two transport rules of Definition 8.2. -/
inductive TransportRule
  | axial
  | mean

/-- Centre-to-site transport on one block, with the increasing coordinate
order for the axial rule. -/
def blockTransport (t : TransportRule) {n : ℕ} [NeZero n]
    (V : Config N n) (y : Site n) (h : ℕ) (x : Pts h) : GLN :=
  match t with
  | .axial => holG V y h x (suppOrd h x)
  | .mean => trans V y h x

/-- The canonical average at level $j$, using the group mean of Section 4. -/
def averaged (S : SeqDom) (U : Cfg[S]) (j : ℕ) :
    Config N (nn (hS S) S.mT S.k j) :=
  Mpow (hS S) S.mT S.k (fun _ => True) logUnit U j

/-- Transport in each chain block agrees with the reference configuration. -/
def InAxialGauge (S : SeqDom) (t : TransportRule) (U₀ U : Cfg[S]) : Prop :=
  ∀ (y : BPt S) (j : ℕ), j < y.val.1 →
    ∀ z : Site (nn (hS S) S.mT S.k (j + 1)),
      levelPoint S (j + 1) z ∈ S.Δy y.val →
    ∀ x : Pts (hS S),
      blockTransport t (averaged S U j) (up (hS S) S.mT S.k j z) (hS S) x =
        blockTransport t (averaged S U₀ j) (up (hS S) S.mT S.k j z) (hS S) x

/-- The exponential of the mean logarithm over a one-step block. -/
def expMeanLog (S : SeqDom) (W : Pts (hS S) → GLN) : GLN :=
  expU (((S.L : ℂ) ^ 4)⁻¹ • ∑ x, logUnit (W x))

/-- The average \(N^j_{U_0}(u)\) of a transformation relative to its base. -/
def averagedGauge (S : SeqDom) (t : TransportRule) (U₀ : Cfg[S])
    (u : Site (SequenceAverages.N0 S) → GLN) : ∀ j, Site (nn (hS S) S.mT S.k j) → GLN
  | 0 => u
  | j + 1 => fun y =>
    let v := averagedGauge S t U₀ u j
    let z := up (hS S) S.mT S.k j y
    v z * expMeanLog S (fun x =>
      let T := blockTransport t (averaged S U₀ j) z (hS S) x
      (v z)⁻¹ * T * v (ofs z (offP (hS S) x)) * T⁻¹)

/-- Vanishing of the averaged transformation on the determining set. -/
def Admissible (S : SeqDom) (t : TransportRule) (U₀ : Cfg[S])
    (u : Site (SequenceAverages.N0 S) → GLN) : Prop :=
  ∀ y : BPt S, averagedGauge S t U₀ u y.val.1 (crd S y.val.1 y.val.2) = 1

/-- The data determined by the averaged field on the positive layer bonds. -/
def layerData (S : SeqDom) (U : Cfg[S]) (c : LBond S) : GLN :=
  averaged S U c.scale c.val.2.2 (crd S c.scale c.val.2.1)

/-- Regard a layer's bond data as a configuration in its level coordinates.
Only bonds within the exterior endpoint block enter the constraint. -/
def layerConfig (S : SeqDom) (V : LBond S → GLN) (j : ℕ) :
    Config N (nn (hS S) S.mT S.k j) := by
  classical
  exact fun μ x =>
    let q := (j, levelPoint S j x, μ)
    if hq : SequenceIndex.IsLayerBond S q then V ⟨q, hq⟩ else 1

/-- The lower-layer mean factor \(m_j\) at an endpoint. -/
def constraintFactor (S : SeqDom) (t : TransportRule) (V V₀ : LBond S → GLN)
    (j : ℕ) (y : Tor (ellT S.L S.mT)) : GLN := by
  classical
  exact match j with
  | 0 => 1
  | n + 1 =>
    if y ∈ S.Ω (n + 1) then 1 else
      let z := up (hS S) S.mT S.k n (crd S (n + 1) y)
      expMeanLog S (fun x => blockTransport t (layerConfig S V n) z (hS S) x *
        (blockTransport t (layerConfig S V₀ n) z (hS S) x)⁻¹)

/-- The constraint \(\mathsf b(V,V_0)\) on the layer bonds. -/
def constraintField (S : SeqDom) (t : TransportRule)
    (V V₀ : LBond S → GLN) (c : LBond S) : Mat :=
  (Complex.I * (c.ac : ℂ))⁻¹ • logUnit
    ((constraintFactor S t V V₀ c.scale c.val.2.1)⁻¹ * V c *
      constraintFactor S t V V₀ c.scale (S.bend c.scale c.val.2.1 c.val.2.2) * (V₀ c)⁻¹)

/-- The relative average \(\mathsf X(A)=QA+\mathsf C(A)\). -/
def relativeAverage (S : SeqDom) (U₀ : Cfg[S]) (A : Forms[S]) (c : LBond S) : Mat :=
  Qseq S (fun _ => True) logUnit U₀ A c +
    (c.ac : ℂ)⁻¹ • RemainderLink.Cseq S (fun _ => True) logUnit U₀ c A

/-- Section 8 regularity of a real gauge field, including its current. -/
def RegularField {G : GaugeGroup N} (S : SeqDom) (hG : G.LieInput)
    (U : Cfg[S]) (α : ℝ) : Prop :=
  LatticeKappa.IsGField G U ∧
    ∀ j ≤ S.k,
      (∀ μ ν x, μ ≠ ν → PlaqIn (S.ef ⁻¹' S.Ω j) μ ν x →
        hs ((plaq U μ ν x : Mat) - 1) ≤ α * (a0 S / sp S.L S.k j) ^ 2) ∧
      (∀ μ x, S.ef x ∈ S.Ω j → S.ef (x + unit (SequenceAverages.N0 S) μ) ∈ S.Ω j →
        ‖current (PairConcrete.aC S) hG U μ x‖ ≤ α / (sp S.L S.k j) ^ 3)

end

end CoreLean.RetainedGauge
