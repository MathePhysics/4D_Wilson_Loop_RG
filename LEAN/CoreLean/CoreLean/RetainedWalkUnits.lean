module

public import CoreLean.RetainedWalkCube
public import CoreLean.WalkScalarDirichletPropagatorBounds

@[expose] public section

/-! The four norm estimates of the retained scalar walk factors. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge SmallFieldBlocks SmallFieldDecay SequenceAverages
  SequenceOperators Transports CompressedInverse SFBounds PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ} [NeZero N]
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "J" => Form0 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "spacing[" p "]" => (a0 S * aB S p)
set_option quotPrecheck false in
local notation "block[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1

/-- The block-scale Hölder norm with the value norm used for the walk units. -/
def walkUnitHolder (U : Cfg) (y : Bp S) (β : ℝ) (f : J) : ℝ :=
  holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) => f) + ‖f‖

/-- The four clauses of `lem:walk-units`, with the physical scalar inverse,
the scalar precision commutator, and the cutoff of the same walk cube. -/
def RetainedWalkUnitsTheorem {Gg : GaugeGroup N} (hG : Gg.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    {q : (toScales S hM hR).Idx} (hq : (toDomainsDirichlet S hM hR hD).InD q) (U : Cfg)
    (δ Ch β β₀ ε B₀ Bβ₀ Bβ Bε₀ Bεβ : ℝ) : Prop :=
  let c := cubeC hM hR (q := q)
  let H := hCDir (N := N) S hM hR hD q
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let G : Module.End ℂ J :=
    Gp T hG (fun _ => True) logM U 1 (scalarCubeDir (S := S) hM hR hme heM hD q)
  let K := WalksG.Kp (DeltaP S (fun _ => True) logM U 1) H
  let F := H * G * H
  let E := K * G * H
  let E' := H * G * K
  let D := fun b i => signedDiff (T := S) b (aC S) U i
  let Cn := 2^10 * (N : ℝ) * (3 * (8 * (S.L : ℝ) + 2)^4) * Ch^2 * (S.L : ℝ)^6 *
    Real.exp (34 * (S.L : ℝ) * δ)
  let M := (S.L : ℝ)^S.mM
  let supported := fun (f : J) => (∀ z, f z ∈ Gg.lieC) ∧ (∀ z, z ∉ S.ef ⁻¹' ΩD → f z = 0)
  let cutoffNorm := fun (y : Bp S) (ζ : Fine → ℝ) =>
    walkCubeCutoffHolder (S.toDomSeq.sc y.1) β ζ + ‖ζ‖
  0 ≤ β ∧ β ≤ β₀ ∧ β₀ < 1 ∧ 0 < ε ∧ ε ≤ 1 →
  ∀ (y y' : Bp S), y.1 ∈ tcube S q.1 c 0 → y'.1 ∈ tcube S q.1 c 0 →
    ∀ (b b' : Bool) (i i' : Fin 4),
    let decay := Real.exp (-(δ * dB S y y'))
    let Λ := Cn * B₀ * decay
    let Λh := Cn * (B₀ + Bβ) * decay
    let Λm := Cn * (B₀ + Bβ + Bε₀ + Bεβ) * decay
    let Λm₀ := Cn * (B₀ + Bβ₀ + Bε₀ + Bε₀) * decay
    let a := spacing[y]
    let suppBlock := fun (f : J) => ∀ z, z ∉ (block[y'] : Set Fine) → f z = 0
    let suppWide := fun (f : J) => ∀ z, z ∉ walkCubeEnlargedBlock y' → f z = 0
    (∀ (f : J), supported f → suppBlock f → ∀ x ∈ block[y],
      ‖D b i (F f) x‖ ≤ Λ * a * ‖f‖ ∧
      ‖F (D b i f) x‖ ≤ Λ * a * ‖f‖ ∧
      ‖Lap (aC S) U (F f) x‖ ≤ Λ * ‖f‖) ∧
    (∀ (ζ : Fine → ℝ), (∀ z ∉ walkCubeEnlargedBlock y, ζ z = 0) →
      ∀ (f : J), supported f → suppBlock f →
      walkUnitHolder U y β (hmulL ζ (D b i (F f))) ≤ Λh * a * cutoffNorm y ζ * ‖f‖ ∧
      walkUnitHolder U y β (hmulL ζ (F (D b i f))) ≤ Λh * a * cutoffNorm y ζ * ‖f‖ ∧
      walkUnitHolder U y β (hmulL ζ (E' f)) ≤ Λh / M * cutoffNorm y ζ * ‖f‖) ∧
    (∀ (f : J), supported f → suppWide f →
      (∀ x ∈ block[y],
        ‖D b i (F (D b' i' f)) x‖ ≤ Λm₀ * walkUnitHolder U y' ε f ∧
        a * M * ‖E (D b' i' f) x‖ ≤ Λm₀ * walkUnitHolder U y' ε f) ∧
      (β + ε ≤ 1 → ∀ (ζ : Fine → ℝ), (∀ z ∉ walkCubeEnlargedBlock y, ζ z = 0) →
        walkUnitHolder U y β (hmulL ζ (D b i (F (D b' i' f)))) ≤
          Λm * cutoffNorm y ζ * walkUnitHolder U y' (β + ε) f)) ∧
    ∀ (g : Fine → ℝ), (∀ z, z ∉ (block[y] : Set Fine) → g z = 0) →
      ∀ (f : J), supported f → suppBlock f →
      let Λ₂ := Λ * ‖g‖ * physicalScalarBlockL2 y' f
      let W := fun (v : J) => physicalScalarBlockL2 y (hmulL g v)
      W (F f) ≤ Λ₂ * a^2 ∧
      W (D b i (F f)) ≤ Λ₂ * a ∧
      W (F (D b i f)) ≤ Λ₂ * a ∧
      W (D b i (D b' i' (F f))) ≤ Λ₂ ∧
      W (D b i (F (D b' i' f))) ≤ Λ₂ ∧
      W (F (D b i (D b' i' f))) ≤ Λ₂ ∧
      W (E f) ≤ Λ₂ / M ∧
      W (E' f) ≤ Λ₂ / M ∧
      W (E (D b' i' f)) ≤ Λ₂ / (a * M)

set_option maxHeartbeats 900000 in
-- Relate the two compressed operators across the locally reblocked sequence.
/-- The existing scalar compressed inverse and commutator in physical units. -/
theorem retained_walk_unit_operator_bridge {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    {q : (toScales S hM hR).Idx} (hq : (toDomainsDirichlet S hM hR hD).InD q) (U : Cfg) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := scalarCubeDir hM hR hme heM hD q
    let H := hCDir (N := N) S hM hR hD q
    let P := piF0 hG Set.univ
    (∀ f, P (scalarCubeOp hM hR hme heM hD U q f) = scalarCubeOp hM hR hme heM hD U q (P f)) →
    IsUnit (ckern (piD D) (scalarCubeOp hM hR hme heM hD U q)) →
    Gp T hG (fun _ => True) logM U 1 D =
      (aC S)^2 • (P * cinv (piD D) (scalarCubeOp hM hR hme heM hD U q)) ∧
    WalksG.Kp (DeltaP S (fun _ => True) logM U 1) H =
      ((aC S)^2)⁻¹ • WalksG.Kp (DeltaS S.toDomSeq U (Wf S U)) H := by
  intro T D H P hComm hInv
  let Δ : Module.End ℂ J := DeltaS T.toDomSeq U (Wf T U)
  have hOp : scalarCubeOp hM hR hme heM hD U q = Δ := by
    simp only [scalarCubeOp, dite_eq_left hq]
    rfl
  have hComm' : ∀ f, P (Δ f) = Δ (P f) := by simpa only [hOp] using hComm
  have hInv' : IsUnit (ckern (piD D) Δ) := by simpa only [hOp] using hInv
  have hGreen := Gp_eq T hG U D hComm' hInv'
  have hSpacing : aC T = aC S := rfl
  let Q : Module.End ℂ J := Gp' T.toDomSeq U (Wf T U) D
  refine ⟨?_, ?_⟩
  · rw [hOp]
    change Gp T hG (fun _ => True) logM U 1 D = (aC S)^2 • (P * Q)
    rw [← hSpacing]
    exact hGreen
  · rw [DeltaP_eq S U, WalksG.Kp, WalksG.Kp, mul_smul_comm, smul_mul_assoc, smul_sub]

end

end CoreLean.WalkLocal
