module

public import CoreLean.RetainedProjectionDifferenceProducts
public import CoreLean.WalkDirichletProjectionDiff

@[expose] public section

/-! The physical product identity inside a retained cube. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge SmallFieldBlocks SFBounds SequenceOperators
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat
local notation "Op" => Module.End ℂ Form
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

/-- The three interior products use the common retained averages.
The two exterior products use the averages of their own sequence. -/
theorem retained_projection_interior_identity
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (U : Config N (SequenceAverages.N0 S))
    (q : (toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (l r : Option (Bool × Fin 4)) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := S.ef ⁻¹' ΩD
    let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
    let F : Op := Gp S hG (fun _ => True) logM U 1 D
    let Fl : Op := Gp T hG (fun _ => True) logM U 1 Dl
    let C : Op := blockSiteInverse hG S D U
    let Cl : Op := blockSiteInverse hG T Dl U
    let Q : Op := Qd S U
    let Qt : Op := Qsd S U
    let Ql : Op := Qd T U
    let Qlt : Op := Qsd T U
    let J : Op := hmulL (inC hM hR (q := q))
    let P : Op := PsD S hG (fun _ => True) logM U 1 D
    let Pl : Op := PsD T hG (fun _ => True) logM U 1 Dl
    let Dl' : Op := projectionDifference S U l
    let Dr' : Op := projectionDifference S U r
    retainedProjectionVariant U P l r - retainedProjectionVariant U Pl l r =
      (Dl' * (F - Fl)) * (Qt * (J * C * J) * Q) * (F * Dr') +
      (Dl' * Fl) * (Qt * (J * (C - Cl) * J) * Q) * (F * Dr') +
      (Dl' * Fl) * (Qt * (J * Cl * J) * Q) * ((F - Fl) * Dr') +
      (Dl' * F) * (Qt * ((1 - J) * C + J * C * (1 - J)) * Q) * (F * Dr') -
      (Dl' * Fl) * (Qlt * ((1 - J) * Cl + J * Cl * (1 - J)) * Ql) * (Fl * Dr') := by
  intro T D Dl F Fl C Cl Q Qt Ql Qlt J P Pl L R
  have h := projection_difference_dirichlet hG hM hR hme heM hD U q hq
  have hop : P - Pl = (F - Fl) * Qt * (J * C * J) * Q * F +
      Fl * Qt * (J * (C - Cl) * J) * Q * F +
      Fl * Qt * (J * Cl * J) * Q * (F - Fl) +
      F * Qt * ((1 - J) * C + J * C * (1 - J)) * Q * F -
      Fl * Qlt * ((1 - J) * Cl + J * Cl * (1 - J)) * Ql * Fl := h
  have hLR : L * P * R - L * Pl * R = L * (P - Pl) * R := by
    rw [mul_sub, sub_mul]
  change L * P * R - L * Pl * R = _
  rw [hLR, hop]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc]

end

end CoreLean.WalkLocal
