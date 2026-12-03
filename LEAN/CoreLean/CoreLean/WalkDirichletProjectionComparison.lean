import CoreLean.WalkDirichletProjectionExteriorChain
import CoreLean.WalkDirichletProjectionMiddle
import CoreLean.WalkProjIII

/-! The five-term differentiated projection comparison. -/

namespace CoreLean
namespace WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox
  SequenceOperators CompressedInverse BlockCalc
open scoped Matrix.Norms.L2Operator

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat
local notation "Op" => Module.End ℂ Form

open scoped Classical in
omit [NeZero N] in
private theorem projection_restrict_output
    {Xo Yo Yi : Finset (Bp S)} (hYo : Yo ⊆ Xo) {A : Form → Form} {b τ : ℝ}
    (hA : BB (aB S) (dB S) (fun f => hmul (blkI S Xo) (A f))
      (nrmB S) (nrmB S) Xo Yi b (-2) τ) :
    BB (aB S) (dB S) (fun f => hmul (blkI S Yo) (A f))
      (nrmB S) (nrmB S) Yo Yi b (-2) τ := by
  intro f y
  refine ⟨fun hy => by rw [nrmB_blkI, ite_eq_right hy], fun hy => ?_⟩
  rw [nrmB_blkI, ite_eq_left hy]
  have h := (hA f y).2 (hYo hy)
  rwa [nrmB_blkI, ite_eq_left (hYo hy)] at h

open scoped Classical in
set_option maxHeartbeats 4600000 in
-- The exterior contribution of the clipped projection enters with a minus sign.
/-- Assemble the five bounds of the actual mixed-derivative projection
difference with common input and output windows. -/
theorem block_dirichlet_projection_sum_five_terms
    (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (Yo Yi : Finset (Bp S)) (hYo : Yo ⊆ inF hM hR (q := q))
    (κ ν : Fin 4) {b₁ b₂ b₃ b₄ b₅ τ : ℝ} :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := S.ef ⁻¹' ΩD
    let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
    let F := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    let Fl : Op := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Dl
    let C := blockSiteInverse hG S D U
    let Cl : Op := blockSiteInverse hG T Dl U
    let Ql : Op := Qd T U
    let Qsl : Op := Qsd T U
    let J : Op := hmulL (inC hM hR (q := q))
    let P := PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    let Pl : Op := PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Dl
    let A := DfwL S U κ
    let R := DbwL S U ν
    let V₁ : Op := A * (F - Fl) * Qsd S U * (J * C * J) * Qd S U * F * R
    let V₂ : Op := A * Fl * Qsd S U * (J * (C - Cl) * J) * Qd S U * (F * R)
    let V₃ : Op := A * Fl * Qsd S U * (J * Cl * J) * Qd S U * ((F - Fl) * R)
    let V₄ : Op := A * F * Qsd S U * ((1 - J) * C + J * C * (1 - J)) * Qd S U * (F * R)
    let V₅ : Op := A * Fl * Qsl * ((1 - J) * Cl + J * Cl * (1 - J)) * Ql * (Fl * R)
    let win (X : Finset (Bp S)) (V : Op) (f : Form) := hmul (blkI S X) (V (hmul (blkI S Yi) f))
    let I := inF hM hR (q := q)
    BB (aB S) (dB S) (win I V₁) (nrmB S) (nrmB S) I Yi b₁ (-2) τ →
    BB (aB S) (dB S) (win I V₂) (nrmB S) (nrmB S) I Yi b₂ (-2) τ →
    BB (aB S) (dB S) (win I V₃) (nrmB S) (nrmB S) I Yi b₃ (-2) τ →
    BB (aB S) (dB S) (win Yo V₄) (nrmB S) (nrmB S) Yo Yi b₄ (-2) τ →
    BB (aB S) (dB S) (win Yo V₅) (nrmB S) (nrmB S) Yo Yi b₅ (-2) τ →
    BB (aB S) (dB S) (win Yo (A * (P - Pl) * R)) (nrmB S) (nrmB S) Yo Yi
      (b₁ + b₂ + b₃ + b₄ + b₅) (-2) τ := by
  dsimp only
  intro h₁ h₂ h₃ h₄ h₅
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let D := S.ef ⁻¹' ΩD
  let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
  let F := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
  let Fl : Op := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Dl
  let C := blockSiteInverse hG S D U
  let Cl : Op := blockSiteInverse hG T Dl U
  let Ql : Op := Qd T U
  let Qsl : Op := Qsd T U
  let J : Op := hmulL (inC hM hR (q := q))
  let P := PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
  let Pl : Op := PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Dl
  let A := DfwL S U κ
  let R := DbwL S U ν
  let V₁ : Op := A * (F - Fl) * Qsd S U * (J * C * J) * Qd S U * F * R
  let V₂ : Op := A * Fl * Qsd S U * (J * (C - Cl) * J) * Qd S U * (F * R)
  let V₃ : Op := A * Fl * Qsd S U * (J * Cl * J) * Qd S U * ((F - Fl) * R)
  let V₄ : Op := A * F * Qsd S U * ((1 - J) * C + J * C * (1 - J)) * Qd S U * (F * R)
  let V₅ : Op := A * Fl * Qsl * ((1 - J) * Cl + J * Cl * (1 - J)) * Ql * (Fl * R)
  let Wₒ : Op := hmulL (blkI S Yo)
  let Wᵢ : Op := hmulL (blkI S Yi)
  have he : A * (P - Pl) * R = V₁ + V₂ + V₃ + V₄ - V₅ := by
    let X₁ := (F - Fl) * Qsd S U * (J * C * J) * Qd S U * F
    let X₂ := Fl * Qsd S U * (J * (C - Cl) * J) * Qd S U * F
    let X₃ := Fl * Qsd S U * (J * Cl * J) * Qd S U * (F - Fl)
    let X₄ := F * Qsd S U * ((1 - J) * C + J * C * (1 - J)) * Qd S U * F
    let X₅ := Fl * Qsl * ((1 - J) * Cl + J * Cl * (1 - J)) * Ql * Fl
    have hd : P - Pl = X₁ + X₂ + X₃ + X₄ - X₅ :=
      projection_difference_dirichlet hG hM hR hme heM hD U q hq
    calc
      _ = A * X₁ * R + A * X₂ * R + A * X₃ * R + A * X₄ * R - A * X₅ * R := by
        rw [hd]
        simp only [mul_add, add_mul, mul_sub, sub_mul]
      _ = _ := by simp only [X₁, X₂, X₃, X₄, X₅, V₁, V₂, V₃, V₄, V₅, mul_assoc]
  have hp : Wₒ * (A * (P - Pl) * R) * Wᵢ =
      Wₒ * V₁ * Wᵢ + Wₒ * V₂ * Wᵢ + Wₒ * V₃ * Wᵢ + Wₒ * V₄ * Wᵢ - Wₒ * V₅ * Wᵢ := by
    rw [he]
    simp only [mul_add, add_mul, mul_sub, sub_mul]
  have h₁' := projection_restrict_output hYo h₁
  have h₂' := projection_restrict_output hYo h₂
  have h₃' := projection_restrict_output hYo h₃
  have htri (f g : Form) (y : Bp S) := nrmB_add_le f g y
  have hn (f : Form) (y : Bp S) := nrmB_nonneg f y
  have h := BB_add htri hn (BB_add htri hn (BB_add htri hn (BB_add htri hn h₁' h₂') h₃') h₄)
    (BB_neg_nrmB h₅)
  refine BB_congr (fun f => ?_) h
  let w (X : Op) := Wₒ (X (Wᵢ f))
  change w V₁ + w V₂ + w V₃ + w V₄ + -w V₅ = w (A * (P - Pl) * R)
  rw [← sub_eq_add_neg]
  exact (LinearMap.congr_fun hp f).symm

open scoped Classical in
set_option maxHeartbeats 6500000 in
-- The inner difference is assembled after taking both covariant derivatives.
/-- The retained projection difference on interior cube blocks has
order minus two and exponential smallness when an endpoint meets the
cutoff stencil. -/
theorem block_dirichlet_projection_difference_bound (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {α C1 C2 : ℝ} (hC10 : 0 ≤ C1)
    (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C2 * (|a| * |b|))
    (hsum : (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∃ F : ClippedScalarFrame T D U α (dsf0 S), ∀ μ z, z ∈ nearD T D →
        U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (hK : ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piD (scalarCubeDir hM hR hme heM hD q))
        (scalarCubeOp hM hR hme heM hD U q)))
    (hsmall : 48 * (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) *
      (S.toContSeq).c1 (7 / 16) (dsf0 S) < 1)
    (hgroup : ∀ μ x, U μ x ∈ G.complexified)
    (hcomm : ∀ f, piF0 hG Set.univ (DeltaS S.toDomSeq U (Wf S U) f) =
      DeltaS S.toDomSeq U (Wf S U) (piF0 hG Set.univ f))
    (hU : ∀ μ x (Z : Mat), ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWT : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y, ∀ Z : Mat,
        ‖Ad (Wf T U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf T U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hcommT : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ f, piF0 hG Set.univ (DeltaS T.toDomSeq U (Wf T U) f) =
        DeltaS T.toDomSeq U (Wf T U) (piF0 hG Set.univ f))
    (hεT : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) ≤ 7 / 16 * dsf0 S)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hML : 6 * S.L + 12 ≤ S.L ^ S.mM)
    (Yo Yi : Finset (Bp S)) (hYo : Yo ⊆ inF hM hR (q := q)) (hYi : Yi ⊆ inF hM hR (q := q))
    (hside : Yi ⊆ projectionNearF hM hR q ∨ Yo ⊆ projectionNearF hM hR q)
    (κ ν : Fin 4) {bX bXl bC bCl δ cSigma cT : ℝ}
    (hbX : 0 ≤ bX) (hbXl : 0 ≤ bXl) (hbC : 0 ≤ bC) (hbCl : 0 ≤ bCl)
    (hδ : 0 ≤ δ) (hδd : δ ≤ 7 / 64 * dsf0 S)
    (hε : 64 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ δ / 8)
    (hεloc : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      64 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ δ / 8)
    (hsumSigma : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(δ / 8 / 16 * dB S y z)) ≤ cSigma)
    (hsumS : (S.toContSeq).r1 (7 / 64) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hsumT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      (T.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ)) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := S.ef ⁻¹' ΩD
    let C := scalarCubeDir (S := S) hM hR hme heM hD q
    let F := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    let Fl : Op := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C
    let Cg := blockSiteInverse hG S D U

    let c := (S.toContSeq).c1 (7 / 16) (dsf0 S)
    let r := 48 * max 0 (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) * c
    let Bl := SequenceAverages.a0 T ^ 2 * Real.sqrt N * max 0 (scalarValueCoeff T N (dsf0 S))
    let B := SequenceAverages.a0 S ^ 2 * Real.sqrt N *
      (48 * max 0 (scalarValueCoeff S N (dsf0 S)) * c / (1 - r))
    let d := (SequenceAverages.a0 S ^ 2)⁻¹ * Real.sqrt N * 32 * Real.exp (6 * (7 / 16 * dsf0 S))
    let E := Real.exp (-(7 / 32 * dsf0 S * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2)))
    let bL := (SequenceAverages.a0 T ^ 2 * Real.sqrt N) * scalarGradientCoeff T N α (dsf0 S)
    let bG := scalarSourceGradientCoeff S N α C1 C2
    let bD := B * d * Bl * (S.L : ℝ) ^ 2 * E
    let large := (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3
    let r₁ := cT * (S.L : ℝ) ^ 4 * (bXl * (bCl * Real.exp (-(δ / 2 * large))))
    let r₂ := cSigma * (S.L : ℝ) ^ 4 * (blockMiddleCoeff S T N α C1 C2 * bCl)
    let r₃ := cSigma * (S.L : ℝ) ^ 4 * (bX * bCl)
    let bCd := cSigma * (bC * r₁) + cSigma * (bC * r₂) +
      cSigma * (bC * r₃) * Real.exp (-(δ / 16 * large))
    let ρ := δ / 8
    let gap := large / 4
    let bA := SequenceAverages.a0 S ^ 2 * Real.sqrt N *
      (48 * scalarFirstGradientCoeff S N α (dsf0 S) C1 * c / (1 - r))
    let bRlocal := SequenceAverages.a0 T ^ 2 * Real.sqrt N * scalarValueCoeff T N (dsf0 S)
    let b₁ := cSigma * (S.L : ℝ) ^ 3 *
      (2 * (bA * d * Bl * Real.sqrt N * E) * (cSigma * (S.L : ℝ) * (bC * (2 * bG))))
    let b₂ := cSigma * (S.L : ℝ) ^ 3 * (2 * bL * (cSigma * (S.L : ℝ) * (bCd * (2 * bG))))
    let b₃ := cSigma * (S.L : ℝ) ^ 3 * (2 * bL * (cSigma * (S.L : ℝ) * (bCl * (2 * bD))))
    let b₄ := projectionExteriorCoeff S cSigma bA bC bG ρ gap
    let b₅ := projectionExteriorCoeff T cT bL bCl bRlocal ρ gap
    let P := PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    let Pl : Op := PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C
    IsUnit (ckern (piB S hG D) (Mop F (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U)
      (QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U))) →
    IsUnit (ckern (piB T hG C) (Mop Fl (Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U)
      (QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) U))) →
    BB (aB S) (dB S) (blockSiteOp hG S D U) (nrmD S) (nrmD S)
      Finset.univ Finset.univ bX 4 δ →
    BB (aB T) (dB T) (blockSiteOp hG T C U) (nrmD T) (nrmD T)
      Finset.univ Finset.univ bXl 4 (δ / 2) →
    BB (aB S) (dB S) Cg (nrmD S) (nrmD S) Finset.univ Finset.univ bC (-4) (δ / 2) →
    BB (aB T) (dB T) (blockSiteInverse hG T C U) (nrmD T) (nrmD T)
      Finset.univ Finset.univ bCl (-4) δ →
    (∀ y : Bp T, ∑ z : Bp T, Real.exp (-(δ / 8 / 16 * dB T y z)) ≤ cT) →
    BB (aB S) (dB S) (fun f => hmul (blkI S Yo)
      ((DfwL S U κ * (P - Pl) * DbwL S U ν : Op) (hmul (blkI S Yi) f)))
      (nrmB S) (nrmB S) Yo Yi (b₁ + b₂ + b₃ + b₄ + b₅) (-2) (ρ / 8) := by
  dsimp only
  intro hGinv hLinv hX hXl hC hCl hsumLocal
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let D := S.ef ⁻¹' ΩD
  let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
  let F := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
  let Fl : Module.End ℂ (Site (SequenceAverages.N0 T) → Mat) :=
    Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Dl
  let ρ := δ / 8
  let c := (S.toContSeq).c1 (7 / 16) (dsf0 S)
  let k := Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM
  let r := 48 * max 0 k * c
  let bA := SequenceAverages.a0 S ^ 2 * Real.sqrt N *
    (48 * scalarFirstGradientCoeff S N α (dsf0 S) C1 * c / (1 - r))
  let bG := scalarSourceGradientCoeff S N α C1 C2
  let bL := (SequenceAverages.a0 T ^ 2 * Real.sqrt N) * scalarGradientCoeff T N α (dsf0 S)
  let bRlocal := SequenceAverages.a0 T ^ 2 * Real.sqrt N * scalarValueCoeff T N (dsf0 S)
  have hρ : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have hρd : ρ ≤ 7 / 64 * dsf0 S := by dsimp only [ρ]; linarith only [hδ, hδd]
  have hερ : 32 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ ρ := by
    dsimp only [ρ]
    linarith only [hε, hδ]
  have hεS : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ 7 / 64 * dsf0 S := by
    linarith only [hερ, hρ, hρd]
  have hεT' : 4 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ δ / 8 := by
    linarith only [hεloc, hδ]
  have hsG (y : Bp S) : ∑ z : Bp S, Real.exp (-(ρ / 8 * dB S y z)) ≤ cSigma := by
    refine (Finset.sum_le_sum fun z _ => Real.exp_le_exp.mpr ?_).trans (hsumSigma y)
    have := mul_nonneg hρ (dB_nonneg S y z)
    change -(ρ / 8 * dB S y z) ≤ -(ρ / 16 * dB S y z)
    linarith
  have hsT (y : Bp T) : ∑ z : Bp T, Real.exp (-(δ / 8 * dB T y z)) ≤ cT := by
    refine (Finset.sum_le_sum fun z _ => Real.exp_le_exp.mpr ?_).trans (hsumLocal y)
    have := mul_nonneg hδ (dB_nonneg T y z)
    linarith
  have hc : 0 ≤ c := by dsimp only [c, Summation.ContSeq.c1]; positivity
  have hcS : 0 ≤ cSigma := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans
    (hsumSigma ⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩)
  have hcT : 0 ≤ cT := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans
    (hsumLocal ⟨bc T.toDomSeq 0, bc_mem_detB T 0⟩)
  have hr : r < 1 := by
    by_cases hk : 0 ≤ k
    · simpa only [r, max_eq_right hk] using hsmall
    · simp [r, max_eq_left (le_of_not_ge hk)]
  have hgrad := scalarFirstGradientCoeff_nonneg S N α (dsf0 S) C1
  have hbA : 0 ≤ bA := by dsimp only [bA]; positivity
  have hbG : 0 ≤ bG := by dsimp only [bG, scalarSourceGradientCoeff]; positivity
  obtain ⟨frame, hbond⟩ := hframe q hq
  have hbL : 0 ≤ bL := by
    have := (consts_nonneg (N := N) frame.estimate).2
    dsimp only [bL, scalarGradientCoeff]
    positivity
  have hbRl : 0 ≤ bRlocal := by
    have := frame.estimate.Cv_nonneg
    dsimp only [bRlocal, scalarValueCoeff]
    positivity
  have hCgρ := BB_rate_mono (dB_nonneg S) (nrmD_nonneg S) (δ' := ρ)
    (fun y _ => mul_nonneg hbC (zpow_pos (aB_pos S y) _).le)
    (by dsimp only [ρ]; linarith only [hδ]) hC
  have hClρ := BB_rate_mono (dB_nonneg T) (nrmD_nonneg T) (δ' := ρ)
    (fun y _ => mul_nonneg hbCl (zpow_pos (aB_pos T y) _).le)
    (by dsimp only [ρ]; linarith only [hδ]) hCl
  have h₁ := block_dirichlet_projection_first_term_bound hM hR hme heM hD hG U hM3
    hC10 hC1 hC20 hC2 hsum hframe hK hsmall hgroup hcomm hU hWS hWT hcommT hεT
    q hq Yi κ ν hbC hρ hρd hCgρ hερ hsG
  obtain ⟨h₂, h₃⟩ := block_dirichlet_projection_middle_terms_of_scalar_comparison hM hR hme heM hD hG
    U hM3 hC10 hC1 hC20 hC2 hsum hframe hK hsmall hgroup hcomm hU hWS hWT hcommT hεT
    q hq Yi hYi κ ν hbX hbXl hbC hbCl hδ hδd hερ hεT' hsG hsumS hsumT
    hGinv hLinv hX hXl hC hCl hsT
  have hDf (T₀ : SeqDom) (V : Config N (SequenceAverages.N0 T₀)) (f : Site (SequenceAverages.N0 T₀) → Mat) :
      DfwL T₀ V κ f = Dfw 1 V κ f := funext (DfwL_apply T₀ V κ f)
  have hDr (T₀ : SeqDom) (V : Config N (SequenceAverages.N0 T₀)) (f : Site (SequenceAverages.N0 T₀) → Mat) :
      DbwL T₀ V ν f = Dbw 1 V ν f := funext (DbwL_apply T₀ V ν f)
  have hA : BB (aB S) (dB S) (DfwL S U κ * F : Op) (nrmB S) (nrmB S)
      Finset.univ Finset.univ bA 1 (7 / 16 * dsf0 S) := by
    intro f y
    refine ⟨fun hy => (hy (Finset.mem_univ _)).elim, fun _ => ?_⟩
    simpa only [Module.End.mul_apply, hDf, aB, dB, zpow_one, bA, c, r, k, F, D]
      using block_scalar_green_gradient_kernel hG hM hR hme heM hD U hM3 hC10 hC1 hC20
        hC2 hsum hframe hK hsmall hgroup hcomm κ f y
  have hR' : BB (aB S) (dB S) (F * DbwL S U ν : Op) (nrmB S) (nrmB S)
      Finset.univ Finset.univ bG 1 (7 / 64 * dsf0 S) := by
    intro f y
    simpa only [Module.End.mul_apply, hDr, bG, F, D]
      using block_scalar_green_Dbw_kernel hG hM hR hme heM hD U hM3 hC10 hC1 hC20
        hC2 hsum hframe hK hsmall hgroup hcomm hU hWS hWT hcommT hεS hεT ν f y
  have hKT : IsUnit (ckern (piD Dl) (DeltaS T.toDomSeq U (Wf T U))) := by
    have hop : scalarCubeOp hM hR hme heM hD U q = (show Op from DeltaS T.toDomSeq U (Wf T U)) := by
      simp only [scalarCubeOp, dite_eq_left hq]
      rfl
    have hk := hK q hq
    rwa [hop] at hk
  have hAl : BB (aB T) (dB T) (DfwL T U κ * Fl : Module.End ℂ (Site (SequenceAverages.N0 T) → Mat))
      (nrmB T) (nrmB T) Finset.univ Finset.univ bL 1 (7 / 8 * dsf0 S) := by
    intro f y
    rw [show (DfwL T U κ * Fl : Module.End ℂ _) f = Dfw 1 U κ (Fl f) from hDf T U (Fl f)]
    exact (clipped_scalar_green_derivative_bounds hG T Dl U frame hbond hgroup
      (hcommT q hq) hKT κ).1 f y
  have hRl : BB (aB T) (dB T) (Fl * DbwL T U ν : Module.End ℂ (Site (SequenceAverages.N0 T) → Mat))
      (nrmB T) (nrmB T) Finset.univ Finset.univ bRlocal 1 (7 / 8 * dsf0 S) := by
    intro f y
    rw [show (Fl * DbwL T U ν : Module.End ℂ _) f = Fl (Dbw 1 U ν f) from congrArg Fl (hDr T U f)]
    exact (clipped_scalar_green_derivative_bounds hG T Dl U frame hbond hgroup
      (hcommT q hq) hKT ν).2 f y
  have hρa : ρ ≤ 7 / 16 * dsf0 S := by linarith [dsf0_pos S]
  have hρl : ρ ≤ 7 / 8 * dsf0 S := by linarith [dsf0_pos S]
  have gLower {b σ p} {X Y} {A : Form → Form} (hb : 0 ≤ b) (hσ : ρ ≤ σ)
      (h : BB (aB S) (dB S) A (nrmB S) (nrmB S) X Y b p σ) :=
    BB_rate_mono (dB_nonneg S) (fun f y => nrmB_nonneg f y)
      (fun y _ => mul_nonneg hb (zpow_pos (aB_pos S y) _).le) hσ h
  have lLower {b σ p} {X Y} {A : (Site (SequenceAverages.N0 T) → Mat) → (Site (SequenceAverages.N0 T) → Mat)}
      (hb : 0 ≤ b) (hσ : ρ ≤ σ) (h : BB (aB T) (dB T) A (nrmB T) (nrmB T) X Y b p σ) :=
    BB_rate_mono (dB_nonneg T) (fun f y => nrmB_nonneg f y)
      (fun y _ => mul_nonneg hb (zpow_pos (aB_pos T y) _).le) hσ h
  obtain ⟨h₄, h₅⟩ := block_dirichlet_projection_exterior_terms_bound hM hR hme heM hD hG
    U q hq hML hWS (hWT q hq) Yo Yi hYo hYi hside κ ν hbA hbC hbG hbL hbCl hbRl
    hρ hε hεloc hsumSigma hsumLocal (gLower hbA hρa hA) hCgρ (gLower hbG hρd hR')
    (lLower hbL hρl hAl) hClρ (lLower hbRl hρl hRl)
  have hbM : 0 ≤ blockMiddleCoeff S T N α C1 C2 := by
    have hden : 0 < 1 - 48 * max 0 k * c := sub_pos.mpr hr
    have hcs' : 0 ≤ (S.toContSeq).c1 (7 / 64) (dsf0 S) := by unfold Summation.ContSeq.c1; positivity
    have hct' : 0 ≤ (T.toContSeq).c1 (7 / 16) (dsf0 S) := by unfold Summation.ContSeq.c1; positivity
    dsimp only [blockMiddleCoeff]
    positivity
  have lower {b : ℝ} {I : Finset (Bp S)} {A : Form → Form}
      (h : BB (aB S) (dB S) A (nrmB S) (nrmB S) I Yi b (-2) (ρ / 4)) (hb : 0 ≤ b) :
      BB (aB S) (dB S) A (nrmB S) (nrmB S) I Yi b (-2) (ρ / 8) :=
    BB_rate_mono (dB_nonneg S) (fun f y => nrmB_nonneg f y)
      (fun y _ => mul_nonneg hb (zpow_pos (aB_pos S y) _).le)
      (by linarith only [hρ]) h
  have h₁' := lower h₁ (by positivity)
  have h₂' := lower h₂ (by positivity)
  have h₃' := lower h₃ (by positivity)
  have hsumAll := block_dirichlet_projection_sum_five_terms hM hR hme heM hD hG U q hq Yo Yi hYo κ ν
    h₁' h₂' h₃' h₄ h₅
  have hgap : (S.L : ℝ) ^ S.mM / (4 * (S.L : ℝ) ^ 3) = (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 / 4 := by
    rw [div_div, mul_comm ((S.L : ℝ) ^ 3) 4]
  simpa only [hgap] using hsumAll

end WalkLocal
end CoreLean
