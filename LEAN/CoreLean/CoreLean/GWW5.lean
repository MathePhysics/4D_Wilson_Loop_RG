module

public import CoreLean.GWW4

@[expose] public section

/-! # `lem:g-walks`: the identity of `R_G`, one cube, in the operators of the families

BALABAN_CORE.tex, proof of `lem:g-walks`, "the identity" (l. 9958–9966), on a wide Dirichlet domain `Ω_D`: at a configuration whose links and
transports lie in `G^c`, with `Δ'_𝖺(𝐔)`, the local operator of `□`, and the block kernels of the sequence and of the local
sequence of `□` invertible, the summand `W_□G_□h_□J` of `R_G` is
`K(h_□)G_□h_□J + P_{□,1}(h_□)G_□h_□J + D(gwTerms)(𝒢_□J)`, where `gwTerms` is the sum of
* `T₁ = -πG_aZG_{a,□}Q'^*χCχQ'πG_a`,
* `T₂ = πG_{a,□}Q'^*χC(χ_□X_□(1 - χ_□) + R₂ - (1 - χ_□)Xχ_□)C_□χQ'πG_a` (the parts of `ρ₁`, `ρ₂`, `ρ₃`),
* `T₃ = -πG_{a,□}Q'^*χC_□χQ'πG_aZG_{a,□}`,
* `T₄ = πG_aQ'^*((1 - χ)C + χC(1 - χ))Q'πG_a`,
* `-T₅ = -πG_{a,□}Q'^*_□((1 - χ)C_□ + χC_□(1 - χ))Q'_□πG_{a,□}`,
which are products of the factors of the families (G1)–(G12) of the core.
* `gwTerms`, `gw_assemble`, `gw_cube`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SmallFieldBlocks
  SmallFieldDecay SFBounds CompressedInverse WalkIdentities

/-- The assembly of the five terms, for operators on a module. -/
theorem gw_assemble {V : Type*} [AddCommGroup V] [Module ℂ V]
    (F Fl Qs Qd χ Cb Cl Qsl Ql Fa Fq t1 t2 t3 : Module.End ℂ V) (u : V) (hF : F = Fa) (hFl : Fl = Fq)
    (h1 : (Fa - Fq) * Qs * (χ * Cb * χ) * Qd * Fa = t1) (h2 : Fq * Qs * (χ * (Cb - Cl) * χ) * (Qd * Fa) = t2)
    (h3 : (Fq * Qs * (χ * Cl * χ) * Qd * (Fa - Fq)) u = -(t3 u)) :
    ((F - Fl) * Qs * (χ * Cb * χ) * Qd * F + Fl * Qs * (χ * (Cb - Cl) * χ) * Qd * F +
        Fl * Qs * (χ * Cl * χ) * Qd * (F - Fl) + F * Qs * ((1 - χ) * Cb + χ * Cb * (1 - χ)) * Qd * F -
        Fl * Qsl * ((1 - χ) * Cl + χ * Cl * (1 - χ)) * Ql * Fl) u =
      (t1 + t2 - t3 + Fa * Qs * ((1 - χ) * Cb + χ * Cb * (1 - χ)) * Qd * Fa -
        Fq * Qsl * ((1 - χ) * Cl + χ * Cl * (1 - χ)) * Ql * Fq) u := by
  subst hF hFl
  have h2' : Fl * Qs * (χ * (Cb - Cl) * χ) * Qd * F = t2 := by rw [← h2, mul_assoc _ Qd F]
  rw [← h1, ← h2']
  simp only [LinearMap.add_apply, LinearMap.sub_apply, h3]
  abel

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)
local notation "DD" => S.ef ⁻¹' ΩD
local notation "π0" => (piF0 hG Set.univ : Op)

/-- **The five terms** `T₁ + T₂ + T₃ + T₄ - T₅` of a cube `□` of `𝒟`, in the operators of the families. -/
def gwTerms (U : Config N (SequenceAverages.N0 S)) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) :
    Op :=
  let hq' := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hq' hme heM
  let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
  let Ga := Gaop ΩD U
  let Gq := Gqaop hM hR hme heM hD hq U
  let Z := Zop hM hR hme heM hq' U
  let χ : Op := hmulL (inC hM hR (q := q))
  let χ₁ : Op := chiq hM hR q
  let E := blockSiteCorner hG S DD
  let X := blockSiteOp hG S DD U
  let Cb := blockSiteInverse hG S DD U
  let Cl : Op := blockSiteInverse hG T Dl U
  let Xl : Op := blockSiteOp hG T Dl U
  let W := Qd S U * (π0 * Ga)
  let R2 := χ₁ * E * Qd S U * π0 * (Ga * Ga * Z * Gq + Ga * Z * Gq * Gq) * (Qsd S U * E * χ₁)
  let Ql : Op := Qd T U
  let Qsl : Op := Qsd T U;
  -(π0 * Ga * Z * Gq) * Qsd S U * (χ * Cb * χ) * Qd S U * (π0 * Ga) +
    ((π0 * Gq) * Qsd S U * χ * Cb * χ₁ * Xl * (1 - χ₁) * Cl * χ * W +
      (π0 * Gq) * Qsd S U * χ * Cb * R2 * Cl * χ * W -
      (π0 * Gq) * Qsd S U * χ * Cb * (1 - χ₁) * X * χ₁ * Cl * χ * W) -
    (π0 * Gq) * Qsd S U * (χ * Cl * χ) * Qd S U * (π0 * Ga * Z * Gq) +
    (π0 * Ga) * Qsd S U * ((1 - χ) * Cb + χ * Cb * (1 - χ)) * Qd S U * (π0 * Ga) -
    (π0 * Gq) * Qsl * ((1 - χ) * Cl + χ * Cl * (1 - χ)) * Ql * (π0 * Gq)

/-- **The identity of `R_G`, one cube** (core l. 9958–9966), on a wide Dirichlet domain `Ω_D`. -/
theorem gw_cube (U : Config N (SequenceAverages.N0 S)) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hUc : ∀ μ x, U μ x ∈ G.complexified)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S U y x ∈ G.complexified)
    (hWT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y, Wf T U y x ∈ G.complexified)
    (hΔ : IsUnit (CompressedInverse.ckern (piD (S.ef ⁻¹' ΩD)) (DeltaS S.toDomSeq U (Wf S U))))
    (hKT : IsUnit (CompressedInverse.ckern (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U))))
    (hKb : IsUnit (ckern (piB S hG DD) (Mop (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 DD)
      (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U) (QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U))))
    (hKl : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let C := scalarCubeDir (S := S) hM hR hme heM hD q
      IsUnit (ckern (piB T hG C) (Mop (Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C)
        (Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U)
        (QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) U))))
    (J : Form1 N (SequenceAverages.N0 S)) :
    let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 DD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
    let A := Asop S hG U
    ((WalkIdentities.Wfac A (A - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U q)
        (HL (hWDir S hM hR hD q)) * vectorCubeGreen hM hR hme heM hD hG U q * HL (hWDir S hM hR hD q) :
          Module.End ℂ (Form1 N (SequenceAverages.N0 S)))) J =
      gwK hG hM hR hme heM hD U q J + gwC hG hM hR hme heM hD U q J +
        D0L ((SequenceAverages.a0 S : ℝ) : ℂ) U
          (gwTerms hG hM hR hme heM hD U hq (gwG hG hM hR hme heM hD U q J)) := by
  intro Δ A
  have hid := WalkLocal.gw_identity hG hM hR hme heM hD U hUc q hq J
  let hq' := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hq' hme heM
  let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
  let Fl : Op := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Dl
  let Cl : Op := blockSiteInverse hG T Dl U
  let Qsl : Op := Qsd T U
  let Ql : Op := Qd T U
  let χ : Op := hmulL (inC hM hR (q := q))
  let Fq : Op := π0 * Gqaop hM hR hme heM hD hq U
  have hFl : Fl = Fq := by
    change (Gp (cubeT hM hR hq' hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
      (scalarCubeDir (S := S) hM hR hme heM hD q) : Op) = _
    exact (Gp_T_eq hG hM hR hme heM hD hq U hUc hWT hKT).1
  have k1 := gw_T1 hG hM hR hme heM hD U hq hΔ hKT
  have k2 := gw_T2 hG hM hR hme heM hD U hq hUc hWS hWT hΔ hKT hKb hKl
  have k3 := gw_T3 hG hM hR hme heM hD U hq hΔ hKT (Fq * Qsd S U * (χ * Cl * χ) * Qd S U) J
  dsimp only at k1 k2 k3
  have key := gw_assemble (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 DD) Fl
    (Qsd S U) (Qd S U) χ (blockSiteInverse hG S DD U) Cl Qsl Ql (π0 * Gaop ΩD U) Fq _ _ _
    (gwG hG hM hR hme heM hD U q J) (Gp_S_eq hG U hUc hWS hΔ).1 hFl k1 k2 k3
  rw [hid]
  refine congrArg (fun v => gwK hG hM hR hme heM hD U q J + gwC hG hM hR hme heM hD U q J +
    D0L ((SequenceAverages.a0 S : ℝ) : ℂ) U v) (key.trans ?_)
  unfold gwTerms
  dsimp only

end WalkFamilies
end CoreLean

end
