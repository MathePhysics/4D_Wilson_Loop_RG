module

public import CoreLean.WalkVectorDirichletFactors
public import CoreLean.WalkDirichletProjectionDiff

@[expose] public section

/-! # `lem:g-walks`: the summand of `R_G` of one cube

BALABAN_CORE.tex, proof of `lem:g-walks`, "the identity" (l. 9958–9966). For a cube `□` of `𝒟` and a configuration with
links in `G^c`, the summand `W_□G_□h_□` of `R_G` (`WalkIdentities.RG` with `A = A_s`, `Pp = A_s - Δ_D`,
`Pq = A_{s,□} - Δ_□`) applied to a form `J` is
`K(h_□)G_□h_□J + P_{□,1}(h_□)G_□h_□J + D(P - P_□)𝒢_□J`, `𝒢_□ = D^*h_□G_□h_□`, `P_{□,1}(h) = [DP_□D^*, h]`
(`vector_factor_dirichlet`, `a₀` of the local sequence being that of the sequence), and `P - P_□` is the sum of the
five terms of `lem:projection-difference`(iii) (`projection_difference_dirichlet`). The output restriction `χ` of the
core is not used: the five terms are taken with the difference `D` on the left on all bonds, which contains the core's
term `(1 - χ)DP𝒢_□` (the values of `K(h_□)G_□h_□J` and of `h_□` vanishing off `χ`).
* `gwK`, `gwQ`, `gwC`, `gwG`, `gw_split`, `gw_identity`. -/

namespace CoreLean
namespace WalkLocal

open Lattices WalkBridge PartitionUnity SFBounds CompressedInverse SequenceOperators SmallFieldBlocks
  SmallFieldDecay SFBox BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Sites" => Site (SequenceAverages.N0 S) → Mat
local notation "Op" => Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)
local notation "aS" => ((SequenceAverages.a0 S : ℝ) : ℂ)

/-- **`K(h_□)G_□h_□`** with `K(h) = [h, A_s]`. -/
noncomputable def gwK (U : Config N (SequenceAverages.N0 S)) (q : (WalkBridge.toScales S hM hR).Idx) :
    Module.End ℂ Forms :=
  (HL (hWDir S hM hR hD q) * Asop S hG U - Asop S hG U * HL (hWDir S hM hR hD q)) *
    vectorCubeGreen hM hR hme heM hD hG U q * HL (hWDir S hM hR hD q)

/-- **`DP_□D^*`**, the projection term of the local sequence of a cube of `𝒟` (`0` for the other cubes). -/
noncomputable def gwQ (U : Config N (SequenceAverages.N0 S)) (q : (WalkBridge.toScales S hM hR).Idx) :
    Module.End ℂ Forms := by
  classical
  exact if hq : (toDomainsDirichlet S hM hR hD).InD q then
    vectorDirichletDP hG (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U
      (scalarCubeDir (S := S) hM hR hme heM hD q)
  else 0

/-- **`P_{□,1}(h_□)G_□h_□`** with `P_{□,1}(h) = [DP_□D^*, h]`. -/
noncomputable def gwC (U : Config N (SequenceAverages.N0 S)) (q : (WalkBridge.toScales S hM hR).Idx) :
    Module.End ℂ Forms :=
  (gwQ hG hM hR hme heM hD U q * HL (hWDir S hM hR hD q) -
      HL (hWDir S hM hR hD q) * gwQ hG hM hR hme heM hD U q) *
    vectorCubeGreen hM hR hme heM hD hG U q * HL (hWDir S hM hR hD q)

/-- **`𝒢_□ = D^*h_□G_□h_□`**, from forms to `0`-forms. -/
noncomputable def gwG (U : Config N (SequenceAverages.N0 S)) (q : (WalkBridge.toScales S hM hR).Idx) :
    Forms →ₗ[ℂ] Sites :=
  Ds1L aS U ∘ₗ (HL (hWDir S hM hR hD q) * vectorCubeGreen hM hR hme heM hD hG U q * HL (hWDir S hM hR hD q))

/-- **The summand of `R_G`** (core l. 9958): `W_□G_□h_□J = K(h_□)G_□h_□J + P_{□,1}(h_□)G_□h_□J +
D(P - P_□)𝒢_□J`. -/
theorem gw_split (U : Config N (SequenceAverages.N0 S)) (hU : ∀ μ x, U μ x ∈ G.complexified)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q) (J : Forms) :
    let D := S.ef ⁻¹' ΩD
    let C := scalarCubeDir (S := S) hM hR hme heM hD q
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
    let A := Asop S hG U
    let Pl : Op := PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C
    ((WalkIdentities.Wfac A (A - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U q)
        (HL (hWDir S hM hR hD q)) * vectorCubeGreen hM hR hme heM hD hG U q * HL (hWDir S hM hR hD q) :
          Module.End ℂ Forms)) J =
      gwK hG hM hR hme heM hD U q J + gwC hG hM hR hme heM hD U q J +
        D0L aS U ((PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D - Pl)
          (gwG hG hM hR hme heM hD U q J)) := by
  classical
  dsimp only
  let D := S.ef ⁻¹' ΩD
  let C := scalarCubeDir (S := S) hM hR hme heM hD q
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let A := Asop S hG U
  let H : Module.End ℂ Forms := HL (hWDir S hM hR hD q)
  let V := vectorCubeGreen hM hR hme heM hD hG U q (H J)
  let P := vectorDirichletDP hG S U D
  let Q : Module.End ℂ Forms := vectorDirichletDP hG T U C
  have hF := vector_factor_dirichlet hG hM hR hme heM hD U hU q hq J
  have hQ : gwQ hG hM hR hme heM hD U q = Q := by
    unfold gwQ
    exact dite_eq_left hq
  have e1 : (WalkIdentities.Wfac A (A - DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'))
        (vectorCubeProjectionPart hM hR hme heM hD hG U q) H *
        vectorCubeGreen hM hR hme heM hD hG U q * H) J =
      (H (A V) - A (H V)) + (P - Q) (H V) + (Q (H V) - H (Q V)) := by
    rw [mul_apply_eq_comp, mul_apply_eq_comp]
    exact hF
  rw [e1]
  have eK : gwK hG hM hR hme heM hD U q J = H (A V) - A (H V) := rfl
  have eC : gwC hG hM hR hme heM hD U q J = Q (H V) - H (Q V) := by
    unfold gwC
    rw [hQ]
    rfl
  let Pl : Op := PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C
  have eP : (P - Q) (H V) = D0L aS U ((PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D - Pl)
      (gwG hG hM hR hme heM hD U q J)) := by
    rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub]
    rfl
  rw [eK, eC, eP]
  abel

/-- **The identity of `R_G`, one cube** (core l. 9958–9966): the summand is
`K(h_□)G_□h_□J + P_{□,1}(h_□)G_□h_□J + D(T₁ + T₂ + T₃ + T₄ - T₅)𝒢_□J` with the five terms of
`lem:projection-difference`(iii). -/
theorem gw_identity (U : Config N (SequenceAverages.N0 S)) (hU : ∀ μ x, U μ x ∈ G.complexified)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q) (J : Forms) :
    let D := S.ef ⁻¹' ΩD
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
    let F := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    let Fl : Op := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Dl
    let Cb := blockSiteInverse hG S D U
    let Cl : Op := blockSiteInverse hG T Dl U
    let χ : Op := hmulL (inC hM hR (q := q))
    let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
    let A := Asop S hG U
    let Ql : Op := Qd T U
    let Qsl : Op := Qsd T U
    ((WalkIdentities.Wfac A (A - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U q)
        (HL (hWDir S hM hR hD q)) * vectorCubeGreen hM hR hme heM hD hG U q * HL (hWDir S hM hR hD q) :
          Module.End ℂ Forms)) J =
      gwK hG hM hR hme heM hD U q J + gwC hG hM hR hme heM hD U q J +
        D0L aS U (((F - Fl) * Qsd S U * (χ * Cb * χ) * Qd S U * F +
          Fl * Qsd S U * (χ * (Cb - Cl) * χ) * Qd S U * F +
          Fl * Qsd S U * (χ * Cl * χ) * Qd S U * (F - Fl) +
          F * Qsd S U * ((1 - χ) * Cb + χ * Cb * (1 - χ)) * Qd S U * F -
          Fl * Qsl * ((1 - χ) * Cl + χ * Cl * (1 - χ)) * Ql * Fl) (gwG hG hM hR hme heM hD U q J)) := by
  dsimp only
  rw [gw_split hG hM hR hme heM hD U hU q hq J,
    projection_difference_dirichlet hG hM hR hme heM hD U q hq]

end WalkLocal
end CoreLean
