module

public import CoreLean.RetainedDomainDifferenceComplete
public import CoreLean.WalkDirichletProjectionUniform
public import CoreLean.WalkDirichletProjectionExteriorInput

@[expose] public section

/-! Projection differences for the given and clipped physical operators. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge SmallFieldBlocks SFBounds SequenceOperators
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" T "]" => Site (SequenceAverages.N0 T)
local notation "Form[" T "]" => (Fine[T] → Mat)
local notation "Op[" T "]" => Module.End ℂ Form[T]
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "spacing[" y "]" => (SequenceAverages.a0 S * aB S y)
local notation "gap" => ((S.L : ℝ)^S.mM / (S.L : ℝ)^3)
set_option quotPrecheck false in
local notation "blk[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1

/-- The four choices have orders zero, minus one, minus one, and minus two. -/
def retainedProjectionOrder (l r : Option (Bool × Fin 4)) : ℤ :=
  (projectionSpacingPower l : ℤ) + projectionSpacingPower r - 4

/-- A projection with an optional signed difference on each side. -/
def retainedProjectionVariant (U : Config N (SequenceAverages.N0 S))
    (P : Op[S]) (l r : Option (Bool × Fin 4)) : Op[S] :=
  projectionDifference S U l * P * projectionDifference S U r

/-- The global projection coefficient (B_P). -/
def retainedProjectionCoefficient (L cSum Bsf Cn : ℝ) : ℝ :=
  2^8 * cSum^2 * L^6 * (2304 * Cn * Bsf)^2 * (96 * Bsf)

/-- The local projection coefficient (B_P^square). -/
def retainedProjectionLocalCoefficient (L cSum Bsf : ℝ) : ℝ :=
  2^8 * cSum^2 * L^6 * Bsf^3

/-- The block inverse difference coefficient (K_C). -/
def retainedBlockInverseDifferenceCoefficient (L δ cSum Bsf Cn : ℝ) : ℝ :=
  2^10 * cSum^4 * L^6 * (96 * Bsf) * Bsf *
    (Bsf^2 + retainedDomainDifferenceCoefficient L δ cSum Bsf Cn + (96 * Bsf)^2)

/-- The projection difference coefficient (K_P). -/
def retainedProjectionDifferenceCoefficient (L δ cSum Bsf Cn : ℝ) : ℝ :=
  let B := retainedProjectionCoefficient L cSum Bsf Cn
  let Kd := retainedDomainDifferenceCoefficient L δ cSum Bsf Cn
  let Kc := retainedBlockInverseDifferenceCoefficient L δ cSum Bsf Cn
  2^10 * cSum^3 * L^9 *
    (B + Bsf^3 + Kd * (2304 * Cn * Bsf) * (96 * Bsf) +
      Kc * (2304 * Cn * Bsf) * Bsf + Kd * Bsf^2)

/-- The block bound on physical Lie-algebra-valued sources. -/
def RetainedProjectionSourceBound (G : GaugeGroup N) (P : Op[S])
    (B ρ : ℝ) (p : ℤ) : Prop :=
  ∀ f : Form[S], (∀ z, f z ∈ G.lieC) → ∀ y : Bp S,
    nrmB S (P f) y ≤ B * spacing[y]^p *
      ∑ z : Bp S, Real.exp (-(ρ * dB S y z)) * nrmB S f z

/-- The one-spacing enlargement of the support of the cube cutoff. -/
def retainedProjectionInnerCube (j : ℕ) (c : Tor (ellT S.L S.mT)) : Set Fine[S] :=
  {z | dist (S.ef z) c ≤ 2 / 3 * sM S j + SequenceAverages.a0 S}

open scoped Classical in
/-- The pointwise difference for both inner blocks, and the global
projection alone when either block is exterior. -/
def RetainedProjectionDifferencePointwise (G : GaugeGroup N)
    (U : Config N (SequenceAverages.N0 S)) (P Pq : Op[S])
    (j : ℕ) (c : Tor (ellT S.L S.mT)) (δ Kp : ℝ) : Prop :=
  ∀ (l r : Option (Bool × Fin 4)) (y p : Bp S) (x : Fine[S]), x ∈ blk[y] →
  ∀ (g : Form[S]), (∀ z, g z ∈ G.lieC) → (∀ z ∉ blk[p], g z = 0) →
    ((∀ z ∉ retainedProjectionInnerCube j c, g z = 0) ∨
      x ∈ retainedProjectionInnerCube j c) →
    let A := retainedProjectionVariant U P l r
    let Aq := retainedProjectionVariant U Pq l r
    ‖if y.1 ∈ tcube S j c 0 ∧ p.1 ∈ tcube S j c 0 then (A g x - Aq g x) else A g x‖ ≤
      Kp * Real.exp (-(δ / 2^9 * gap)) * spacing[y]^(retainedProjectionOrder l r) *
      Real.exp (-(δ / 2^9 * dB S y p)) * ‖g‖

/-- The global and local projections and the block inverse in the
three clauses are the physical retained operators. -/
def RetainedProjectionDifferenceClaims {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (U : Config N (SequenceAverages.N0 S)) (δ Bsf Cn : ℝ) : Prop :=
  let D := S.ef ⁻¹' ΩD
  let C := blockSiteInverse hG S D U
  let P := PsD S hG (fun _ => True) logM U 1 D
  let cSum := projectionSummationConstant S δ
  let Bp' := retainedProjectionCoefficient S.L cSum Bsf Cn
  let Bpq := retainedProjectionLocalCoefficient S.L cSum Bsf
  let Kc := retainedBlockInverseDifferenceCoefficient S.L δ cSum Bsf Cn
  let Kp := retainedProjectionDifferenceCoefficient S.L δ cSum Bsf Cn
  (∀ l r, RetainedProjectionSourceBound G (retainedProjectionVariant U P l r)
    Bp' (δ / 2^6) (retainedProjectionOrder l r)) ∧
  ∀ (q : (toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q),
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let Dq := scalarCubeDir (S := S) hM hR hme heM hD q
    let Cq : Op[S] := blockSiteInverse hG T Dq U
    let Pq : Op[T] := PsD T hG (fun _ => True) logM U 1 Dq
    let cen := cubeC hM hR (q := q)
    (∀ l r, RetainedProjectionSourceBound (S := T) G (retainedProjectionVariant (S := T) U Pq l r)
      Bpq (δ / 2) (retainedProjectionOrder l r)) ∧
    (∀ ν : Form[S], (∀ z, ν z ∈ G.lieC) → (∀ z ∉ tcube S q.1 cen 0, ν z = 0) →
      ∀ y : Bp S, y.1 ∈ tcube S q.1 cen 0 →
        ‖C ν y.1 - Cq ν y.1‖ ≤ Kc * Real.exp (-(δ / 2^7 * gap)) * spacing[y]^(-4 : ℤ) *
          ∑ p : Bp S, Real.exp (-(δ / 2^7 * dB S y p)) * nrmD S ν p) ∧
    RetainedProjectionDifferencePointwise G U P Pq q.1 cen δ Kp

end

end CoreLean.WalkLocal
