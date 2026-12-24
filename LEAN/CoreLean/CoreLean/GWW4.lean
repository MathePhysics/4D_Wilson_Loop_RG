module

public import CoreLean.GWW3

@[expose] public section

/-! # `lem:g-walks`: the five terms of `D(P - P_□)𝒢_□` in the operators of the families

BALABAN_CORE.tex, proof of `lem:g-walks`, "the identity" (l. 9962–9966), at `Ω_D = 𝕋` and at a configuration whose
links and transports (of the sequence and of the local sequence of `□`) lie in `G^c`, with `Δ'_𝖺(𝐔)`, the local operator
of `□`, and the block kernels of the sequence and of the local sequence invertible. With `G' = πG_a`,
`G'_□ = πG_{a,□}` (`Gp_S_eq`, `Gp_T_eq`), `Z = a₀^{-2}Z_□`, `χ` the indicator of `□`, `χ_□` that of `□̃¹`, `E` the
corner of the data:
* `gw_XY`: `χ_□(X - Y)χ_□ = -χ_□EQ'π(G_aG_aZG_{a,□} + G_aZG_{a,□}G_{a,□})Q'^*Eχ_□` (`ρ₂`);
* `gw_T1`, `gw_T2`, `gw_T3`: the first three terms of `lem:projection-difference`(iii) as products, `T₂` split into
  the parts of `ρ₁`, `ρ₂`, `ρ₃` (`t2_ring`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SmallFieldBlocks
  SmallFieldDecay SFBounds CompressedInverse WalkIdentities

section Ring

variable {R : Type*} [Ring R]

/-- The ring form of `gw_XY`. -/
theorem gw_XY_ring (χ₁ E Qd Qs π Ga Gq Z X Y : R) (hX : X = E * Qd * (π * Ga) * (π * Ga) * Qs * E)
    (hY : Y = E * Qd * (π * Gq) * (π * Gq) * Qs * E) (hPG : π * Ga = Ga * π) (hPGq : π * Gq = Gq * π)
    (hPP : π * π = π) (hdd : (Ga * Ga - Gq * Gq) * (Qs * E * χ₁) = -(Ga * Ga * Z * Gq + Ga * Z * Gq * Gq) * (Qs * E * χ₁)) :
    χ₁ * (X - Y) * χ₁ = -(χ₁ * E * Qd * π * (Ga * Ga * Z * Gq + Ga * Z * Gq * Gq) * (Qs * E * χ₁)) := by
  have eA : π * Ga * (π * Ga) = π * (Ga * Ga) := by
    calc π * Ga * (π * Ga) = π * (Ga * π) * Ga := by noncomm_ring
      _ = (π * π) * Ga * Ga := by rw [← hPG]; noncomm_ring
      _ = π * (Ga * Ga) := by rw [hPP]; noncomm_ring
  have eB : π * Gq * (π * Gq) = π * (Gq * Gq) := by
    calc π * Gq * (π * Gq) = π * (Gq * π) * Gq := by noncomm_ring
      _ = (π * π) * Gq * Gq := by rw [← hPGq]; noncomm_ring
      _ = π * (Gq * Gq) := by rw [hPP]; noncomm_ring
  rw [hX, hY]
  calc χ₁ * (E * Qd * (π * Ga) * (π * Ga) * Qs * E - E * Qd * (π * Gq) * (π * Gq) * Qs * E) * χ₁
      = χ₁ * E * Qd * (π * Ga * (π * Ga)) * (Qs * E * χ₁) -
          χ₁ * E * Qd * (π * Gq * (π * Gq)) * (Qs * E * χ₁) := by noncomm_ring
    _ = χ₁ * E * Qd * π * ((Ga * Ga - Gq * Gq) * (Qs * E * χ₁)) := by rw [eA, eB]; noncomm_ring
    _ = _ := by rw [hdd]; noncomm_ring

/-- The ring form of `gw_T1`. -/
theorem gw_T1_ring (π Ga Gq Z Qs χ Cb Qd : R) (hdd : (Ga - Gq) * (Qs * χ) = -(Ga * Z * Gq) * (Qs * χ)) :
    (π * Ga - π * Gq) * Qs * (χ * Cb * χ) * Qd * (π * Ga) =
      -(π * Ga * Z * Gq) * Qs * (χ * Cb * χ) * Qd * (π * Ga) := by
  calc (π * Ga - π * Gq) * Qs * (χ * Cb * χ) * Qd * (π * Ga) =
        π * ((Ga - Gq) * (Qs * χ)) * (Cb * χ * Qd * (π * Ga)) := by noncomm_ring
    _ = _ := by rw [hdd]; noncomm_ring

/-- The ring form of `gw_T2`: `t2_ring` with `χ_□(X - Y)χ_□ = -R₂`. -/
theorem gw_T2_ring (Fq Qs Cb X E χ χ₁ Cl Xl El Y W R2 : R) (hCX : Cb * X = E) (hEχ₁ : E * χ₁ = χ₁ * E)
    (hχ₁El : χ₁ * El = χ₁ * E) (hElCl : El * Cl = Cl) (hXlCl : Xl * Cl = El) (hχχ₁ : χ * χ₁ = χ)
    (hχ₁χ : χ₁ * χ = χ) (hEχ : E * χ = χ * E) (hY : χ₁ * Y * χ₁ = χ₁ * Xl * χ₁) (hW : E * W = W)
    (hR2 : χ₁ * (X - Y) * χ₁ = -R2) :
    Fq * Qs * (χ * (Cb - Cl) * χ) * W =
      Fq * Qs * χ * Cb * χ₁ * Xl * (1 - χ₁) * Cl * χ * W + Fq * Qs * χ * Cb * R2 * Cl * χ * W -
        Fq * Qs * χ * Cb * (1 - χ₁) * X * χ₁ * Cl * χ * W := by
  have h := t2_ring Cb X E χ χ₁ Cl Xl El Y W hCX hEχ₁ hχ₁El hElCl hXlCl hχχ₁ hχ₁χ hEχ hY hW
  have h2 : χ₁ * (X - Y) * χ₁ * Cl * χ * W = -(R2 * Cl * χ * W) := by
    rw [hR2]; noncomm_ring
  calc Fq * Qs * (χ * (Cb - Cl) * χ) * W = Fq * Qs * (χ * (Cb - Cl) * χ * W) := by noncomm_ring
    _ = Fq * Qs * (χ * Cb * (χ₁ * Xl * (1 - χ₁) * Cl * χ * W) - χ * Cb * (χ₁ * (X - Y) * χ₁ * Cl * χ * W) -
          χ * Cb * ((1 - χ₁) * X * χ₁ * Cl * χ * W)) := by rw [h]
    _ = _ := by rw [h2]; noncomm_ring

end Ring

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)
local notation "DD" => S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "π0" => (piF0 hG Set.univ : Op)

/-- **`ρ₂`**: `χ_□(X - Y)χ_□ = -χ_□EQ'π(G_aG_aZG_{a,□} + G_aZG_{a,□}G_{a,□})Q'^*Eχ_□`. -/
theorem gw_XY (U : Config N (SequenceAverages.N0 S)) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hUc : ∀ μ x, U μ x ∈ G.complexified)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S U y x ∈ G.complexified)
    (hWT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y, Wf T U y x ∈ G.complexified)
    (hΔ : IsUnit (DeltaC S U))
    (hKT : IsUnit (CompressedInverse.ckern (piD (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U)))) :
    let hq' := inD_of_inDdir S hM hR hD hq
    let Ga := Gaop U
    let Gq := Gqaop hM hR hme heM hq' U
    let Z := Zop hM hR hme heM hq' U
    let E := blockSiteCorner hG S DD
    let χ₁ : Op := chiq hM hR q
    χ₁ * (blockSiteOp hG S DD U - blockDirichletMixed hM hR hme heM hD hG U q) * χ₁ =
      -(χ₁ * E * Qd S U * π0 * (Ga * Ga * Z * Gq + Ga * Z * Gq * Gq) * (Qsd S U * E * χ₁)) := by
  intro hq' Ga Gq Z E χ₁
  have hX : blockSiteOp hG S DD U = E * Qd S U * (π0 * Ga) * (π0 * Ga) * Qsd S U * E :=
    blockSiteOp_eq hG U hUc hWS hΔ
  have hY : blockDirichletMixed hM hR hme heM hD hG U q = E * Qd S U * (π0 * Gq) * (π0 * Gq) * Qsd S U * E :=
    blockMixed_eq hG hM hR hme heM hD hq U hUc hWT hKT
  have hPG : π0 * Ga = Ga * π0 := (Gp_S_eq hG U hUc hWS hΔ).2
  have hPGq : π0 * Gq = Gq * π0 := (Gp_T_eq hG hM hR hme heM hq' U hUc hWT hKT).2
  have hPP : π0 * π0 = π0 := LinearMap.ext fun v => piF0_idem hG Set.univ v
  have hdd : (Ga * Ga - Gq * Gq) * (Qsd S U * E * χ₁) =
      -(Ga * Ga * Z * Gq + Ga * Z * Gq * Gq) * (Qsd S U * E * χ₁) :=
    dd_sq_chi1 hG hM hR hme heM hD U hq hΔ hKT
  have key := gw_XY_ring χ₁ E (Qd S U) (Qsd S U) π0 Ga Gq Z (blockSiteOp hG S DD U)
    (blockDirichletMixed hM hR hme heM hD hG U q) hX hY hPG hPGq hPP hdd
  convert key using 3

/-- **`T₁`** (core l. 9966): `(G' - G'_□)Q'^*χCχQ'G' = -πG_aZG_{a,□}Q'^*χCχQ'G'`. -/
theorem gw_T1 (U : Config N (SequenceAverages.N0 S)) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hΔ : IsUnit (DeltaC S U))
    (hKT : IsUnit (CompressedInverse.ckern (piD (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U)))) :
    let hq' := inD_of_inDdir S hM hR hD hq
    let Ga := Gaop U
    let Gq := Gqaop hM hR hme heM hq' U
    let Z := Zop hM hR hme heM hq' U
    let χ : Op := hmulL (inC hM hR (q := q))
    let Cb := blockSiteInverse hG S DD U
    (π0 * Ga - π0 * Gq) * Qsd S U * (χ * Cb * χ) * Qd S U * (π0 * Ga) =
      -(π0 * Ga * Z * Gq) * Qsd S U * (χ * Cb * χ) * Qd S U * (π0 * Ga) := by
  intro hq' Ga Gq Z χ Cb
  have hdd : (Ga - Gq) * (Qsd S U * χ) = -(Ga * Z * Gq) * (Qsd S U * χ) := dd_chi hM hR hme heM hD U hq hΔ hKT
  have key := gw_T1_ring π0 Ga Gq Z (Qsd S U) χ Cb (Qd S U) hdd
  convert key using 3

/-- **`T₂`** (core l. 9966): `G'_□Q'^*χ(C - C_□)χQ'G'` as the parts of `ρ₁`, `ρ₂`, `ρ₃`. -/
theorem gw_T2 (U : Config N (SequenceAverages.N0 S)) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hUc : ∀ μ x, U μ x ∈ G.complexified)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S U y x ∈ G.complexified)
    (hWT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y, Wf T U y x ∈ G.complexified)
    (hΔ : IsUnit (DeltaC S U))
    (hKT : IsUnit (CompressedInverse.ckern (piD (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U))))
    (hKb : IsUnit (ckern (piB S hG DD) (Mop (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 DD)
      (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U) (QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U))))
    (hKl : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let C := scalarCubeDir (S := S) hM hR hme heM hD q
      IsUnit (ckern (piB T hG C) (Mop (Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C)
        (Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U)
        (QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) U)))) :
    let hq' := inD_of_inDdir S hM hR hD hq
    let T := cubeT hM hR hq' hme heM
    let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
    let Ga := Gaop U
    let Gq := Gqaop hM hR hme heM hq' U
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
    (π0 * Gq) * Qsd S U * (χ * (Cb - Cl) * χ) * W =
      (π0 * Gq) * Qsd S U * χ * Cb * χ₁ * Xl * (1 - χ₁) * Cl * χ * W +
        (π0 * Gq) * Qsd S U * χ * Cb * R2 * Cl * χ * W -
        (π0 * Gq) * Qsd S U * χ * Cb * (1 - χ₁) * X * χ₁ * Cl * χ * W := by
  intro hq' T Dl Ga Gq Z χ χ₁ E X Cb Cl Xl W R2
  let El : Op := blockSiteCorner hG T Dl
  have hCX : Cb * X = E := blockSiteInverse_op hG S DD U hKb
  have hEχ₁ : E * χ₁ = χ₁ * E := blockSiteCorner_hmul hG S DD (WalkLocal.chiC hM hR (q := q))
  have hχ₁El : χ₁ * El = χ₁ * E := block_chiq_corner hM hR hme heM hD hG q hq
  have hElCl : El * Cl = Cl := blockSiteCorner_inverse hG T Dl U
  have hXlCl : Xl * Cl = El := blockSiteOp_inverse hG T Dl U hKl
  have hχχ₁ : χ * χ₁ = χ := (inC_chiq hM hR q).1
  have hχ₁χ : χ₁ * χ = χ := (inC_chiq hM hR q).2
  have hEχ : E * χ = χ * E := blockSiteCorner_hmul hG S DD (inC hM hR (q := q))
  have hXl : blockDirichletLocalOp hM hR hme heM hD hG U q = Xl := by
    unfold blockDirichletLocalOp
    exact dite_eq_left hq
  have hY : χ₁ * blockDirichletMixed hM hR hme heM hD hG U q * χ₁ = χ₁ * Xl * χ₁ := by
    rw [← hXl]
    exact block_mixed_chi hM hR hme heM hD hG U q hq
  have hPP : π0 * π0 = π0 := LinearMap.ext fun v => piF0_idem hG Set.univ v
  have h1 : E * Qd S U = π0 * Qd S U := corner_Qd hG S U
  have h2 : Qd S U * π0 = π0 * Qd S U := Qd_pi_comm hG S U hWS
  have hW : E * W = W := by
    calc E * W = (E * Qd S U) * (π0 * Ga) := by simp only [W]; noncomm_ring
      _ = π0 * (Qd S U * π0) * Ga := by rw [h1]; noncomm_ring
      _ = (π0 * π0) * Qd S U * Ga := by rw [h2]; noncomm_ring
      _ = W := by rw [hPP, ← h2]; simp only [W]; noncomm_ring
  have hR2 : χ₁ * (X - blockDirichletMixed hM hR hme heM hD hG U q) * χ₁ = -R2 := by
    have k := gw_XY hG hM hR hme heM hD U hq hUc hWS hWT hΔ hKT
    convert k using 2
  have key := gw_T2_ring (π0 * Gq) (Qsd S U) Cb X E χ χ₁ Cl Xl El
    (blockDirichletMixed hM hR hme heM hD hG U q) W R2 hCX hEχ₁ hχ₁El hElCl hXlCl hχχ₁ hχ₁χ hEχ hY hW hR2
  convert key using 3

/-- **`T₃`** (core l. 9966): `K(G' - G'_□)𝒢_□J = -KπG_aZG_{a,□}𝒢_□J` for every operator `K`. -/
theorem gw_T3 (U : Config N (SequenceAverages.N0 S)) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hΔ : IsUnit (DeltaC S U))
    (hKT : IsUnit (CompressedInverse.ckern (piD (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U)))) (K : Op)
    (J : Form1 N (SequenceAverages.N0 S)) :
    let hq' := inD_of_inDdir S hM hR hD hq
    let Ga := Gaop U
    let Gq := Gqaop hM hR hme heM hq' U
    let Z := Zop hM hR hme heM hq' U
    let u := gwG hG hM hR hme heM hD U q J
    (K * (π0 * Ga - π0 * Gq)) u = -((K * (π0 * Ga * Z * Gq)) u) := by
  intro hq' Ga Gq Z u
  have hdd : (Ga - Gq) u = -(Ga (Z (Gq u))) := dd_gwG hG hM hR hme heM hD U hq hΔ hKT J
  have e : (π0 * Ga - π0 * Gq) u = π0 ((Ga - Gq) u) := by
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, map_sub]
  rw [mul_apply_eq_comp, e, hdd, map_neg, map_neg]
  rfl

end WalkFamilies
end CoreLean

end
