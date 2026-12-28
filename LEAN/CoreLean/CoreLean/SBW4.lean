module

public import CoreLean.SBW3

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: the identity of `R_C`, one cube

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "the identity" (l. 9939–9942), at a wide `Ω_D`: for a cube
`□` of `𝒟` and a configuration whose links and block transports (of the sequence and of the local sequence of `□`) lie
in `G^c`, with `Δ'_𝖺(𝐔)` on `Ω_D` and the local operator of `□` invertible, the summand of `R_CE` is
`(1 - χ_□)𝒜𝒢𝒬_□ - χ_□𝒜𝒢𝒵_□ - χ_□𝒜𝒵'_□ + ℰ_□` with `𝒜 = Q'G_a`, `𝒢 = G_a = a₀²G'_{fine}`,
`𝒬_□ = Q'^*Eh_□C_□h_□E` (`Q1op`), `𝒵_□ = ZG_{a,□}𝒬_□`, `𝒵'_□ = ZG_{a,□}G_{a,□}𝒬_□` (`Z = a₀^{-2}Z_□`, `Zop`), and
`ℰ_□ = [χ_□X_□, h_□]C_□h_□E` (`Ecomm`). `rc_split` with the commutations of `π` (`pi_facts` for the sequence and the
local sequence, `corner_Qd`, `Qd_pi_comm`, `Qsd_pi_comm`, `pi_corner`) and `dd_scaled` for `F = 𝒬_□ν` and
`G_{a,□}𝒬_□ν` (`Qsd_corner_h_supp`, `Gp'_supp`).
* `Gaop`, `Gqaop`, `Zop`, `Q1op`, `Ecomm`, `Gp_S_eq`, `Gp_T_eq`, `rc_term_eq`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SmallFieldBlocks
  SmallFieldDecay SFBounds CompressedInverse WalkIdentities

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)
local notation "a2" => (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2)
local notation "DD" => S.ef ⁻¹' ΩD

variable (ΩD) in
/-- **`𝒢 = G_a = a₀²G'`** with the fine inverse `G' = Δ'_𝖺(𝐔)^{-1}` on `Ω_D`. -/
def Gaop (U : Config N (SequenceAverages.N0 S)) : Op := a2 • Gp' S.toDomSeq U (Wf S U) DD

/-- **`G_{a,□} = a₀²G'_□`** with the fine inverse of the local sequence on its Dirichlet domain. -/
def Gqaop {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (U : Config N (SequenceAverages.N0 S)) : Op :=
  a2 • (Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
    (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U) (scalarCubeDir (S := S) hM hR hme heM hD q) : Op)

/-- **`Z = a₀^{-2}Z_□`.** -/
def Zop {q : Cube S hM hR} (hq' : (WalkBridge.toDomains S hM hR).InD q) (U : Config N (SequenceAverages.N0 S)) : Op :=
  a2⁻¹ • ZqL hM hR hme heM hq' U

/-- **`𝒬_□ = Q'^*Eh_□C_□h_□E`.** -/
def Q1op (q : Cube S hM hR) (U : Config N (SequenceAverages.N0 S)) : Op :=
  Qsd S U * blockSiteCorner hG S DD * hCDir S hM hR hD q * blockDirichletLocalInv hM hR hme heM hD hG U q *
    hCDir S hM hR hD q * blockSiteCorner hG S DD

/-- **`ℰ_□ = [χ_□X_□, h_□]C_□h_□E`.** -/
def Ecomm (q : Cube S hM hR) (U : Config N (SequenceAverages.N0 S)) : Op :=
  (chiq hM hR q * blockDirichletLocalOp hM hR hme heM hD hG U q * hCDir S hM hR hD q -
    hCDir S hM hR hD q * (chiq hM hR q * blockDirichletLocalOp hM hR hme heM hD hG U q)) *
    blockDirichletLocalInv hM hR hme heM hD hG U q * hCDir S hM hR hD q * blockSiteCorner hG S DD

/-- `G' = πG_a` for the sequence (`pi_facts`). -/
lemma Gp_S_eq (U : Config N (SequenceAverages.N0 S)) (hUc : ∀ μ x, U μ x ∈ G.complexified)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S U y x ∈ G.complexified)
    (hΔ : IsUnit (CompressedInverse.ckern (piD DD) (DeltaS S.toDomSeq U (Wf S U)))) :
    Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 DD = piF0 hG Set.univ * Gaop ΩD U ∧
      piF0 hG Set.univ * Gaop ΩD U = Gaop ΩD U * piF0 hG Set.univ := by
  obtain ⟨h1, h2⟩ := pi_facts S hG U DD hUc hWS hΔ
  refine ⟨LinearMap.ext fun v => ?_, LinearMap.ext fun v => ?_⟩
  · rw [h2 v]
    change _ = piF0 hG Set.univ (a2 • Gp' S.toDomSeq U (Wf S U) DD v)
    rw [map_smul]
  · change piF0 hG Set.univ (a2 • Gp' S.toDomSeq U (Wf S U) DD v) =
      a2 • Gp' S.toDomSeq U (Wf S U) DD (piF0 hG Set.univ v)
    rw [map_smul, h1 v]

/-- `G'_□ = πG_{a,□}` for the local sequence (`pi_facts`). -/
lemma Gp_T_eq {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
    (hUc : ∀ μ x, U μ x ∈ G.complexified)
    (hWT : ∀ y ∈ detB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq,
      ∀ x ∈ Blk (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq (((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq).sc y) y,
        Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U y x ∈ G.complexified)
    (hKT : IsUnit (CompressedInverse.ckern (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U)))) :
    (Gp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
        (scalarCubeDir (S := S) hM hR hme heM hD q) : Op) = piF0 hG Set.univ * Gqaop hM hR hme heM hD hq U ∧
      piF0 hG Set.univ * Gqaop hM hR hme heM hD hq U = Gqaop hM hR hme heM hD hq U * piF0 hG Set.univ := by
  obtain ⟨h1, h2⟩ := pi_facts (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG U (scalarCubeDir (S := S) hM hR hme heM hD q) hUc hWT hKT
  refine ⟨LinearMap.ext fun v => ?_, LinearMap.ext fun v => ?_⟩
  · rw [h2 v]
    change _ = piF0 hG Set.univ (a2 • Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U)
      (scalarCubeDir (S := S) hM hR hme heM hD q) v)
    rw [map_smul]
  · change piF0 hG Set.univ (a2 • Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U)
        (scalarCubeDir (S := S) hM hR hme heM hD q) v) =
      a2 • Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U)
        (scalarCubeDir (S := S) hM hR hme heM hD q) (piF0 hG Set.univ v)
    rw [map_smul, h1 v]

/-- `X = EQ'(πG_a)(πG_a)Q'^*E`. -/
lemma blockSiteOp_eq (U : Config N (SequenceAverages.N0 S)) (hUc : ∀ μ x, U μ x ∈ G.complexified)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S U y x ∈ G.complexified)
    (hΔ : IsUnit (CompressedInverse.ckern (piD DD) (DeltaS S.toDomSeq U (Wf S U)))) :
    blockSiteOp hG S DD U = blockSiteCorner hG S DD * Qd S U * (piF0 hG Set.univ * Gaop ΩD U) *
      (piF0 hG Set.univ * Gaop ΩD U) * Qsd S U * blockSiteCorner hG S DD := by
  obtain ⟨hGS, -⟩ := Gp_S_eq hG U hUc hWS hΔ
  change blockSiteKernel hG S DD U (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 DD) = _
  rw [hGS]
  rfl

/-- `Y_□ = EQ'(πG_{a,□})(πG_{a,□})Q'^*E`. -/
lemma blockMixed_eq {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (U : Config N (SequenceAverages.N0 S)) (hUc : ∀ μ x, U μ x ∈ G.complexified)
    (hWT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y, Wf T U y x ∈ G.complexified)
    (hKT : IsUnit (CompressedInverse.ckern (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U)))) :
    blockDirichletMixed hM hR hme heM hD hG U q =
      blockSiteCorner hG S DD * Qd S U * (piF0 hG Set.univ * Gqaop hM hR hme heM hD hq U) *
        (piF0 hG Set.univ * Gqaop hM hR hme heM hD hq U) * Qsd S U *
        blockSiteCorner hG S DD := by
  classical
  obtain ⟨hGT, -⟩ := Gp_T_eq hG hM hR hme heM hD hq U hUc hWT hKT
  unfold blockDirichletMixed
  rw [dif_pos hq]
  change blockSiteKernel hG S DD U (Gp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG (fun _ => True)
    (fun W => LogM (W : Mat)) U 1 (scalarCubeDir (S := S) hM hR hme heM hD q)) = _
  rw [hGT]
  rfl

/-- The clipped cube lies in the cube. -/
lemma scalarCubeDir_subset_cube {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) :
    scalarCubeDir (S := S) hM hR hme heM hD q ⊆ cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM := by
  have hC : scalarCubeDir (S := S) hM hR hme heM hD q =
      S.ef ⁻¹' ΩD ∩ cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM := dite_eq_left hq
  rw [hC]
  exact Set.inter_subset_right

/-- `G_{a,□}` vanishes outside its domain, a part of the ball `cubeD`. -/
lemma Gqaop_supp {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (U : Config N (SequenceAverages.N0 S)) (F : Fine → Mat) {x : Fine}
    (hx : x ∉ cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) :
    Gqaop hM hR hme heM hD hq U F x = 0 := by
  have h0 := Gp'_supp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U
    (scalarCubeDir (S := S) hM hR hme heM hD q) F (x := x) fun h =>
    hx (scalarCubeDir_subset_cube hM hR hme heM hD hq h)
  unfold Gqaop
  rw [LinearMap.smul_apply, Pi.smul_apply]
  exact (congrArg (fun z => a2 • z) h0).trans (smul_zero _)

/-- `G_a` has its values in the functions which vanish off `Ω_D`. -/
lemma piD_Gaop (U : Config N (SequenceAverages.N0 S)) : (piD DD * Gaop ΩD U : Op) = Gaop ΩD U :=
  LinearMap.ext fun v => by
    change piD DD (a2 • Gp' S.toDomSeq U (Wf S U) DD v) = a2 • Gp' S.toDomSeq U (Wf S U) DD v
    rw [map_smul]
    exact congrArg (a2 • ·) (P_cinv (piD_idem (N := N) DD) v)

/-- `G_{a,□}` has its values in the functions which vanish off `Ω_D`. -/
lemma piD_Gqaop {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (U : Config N (SequenceAverages.N0 S)) :
    (piD DD * Gqaop hM hR hme heM hD hq U : Op) = Gqaop hM hR hme heM hD hq U :=
  LinearMap.ext fun v => funext fun x => by
    classical
    change piD DD (Gqaop hM hR hme heM hD hq U v) x = _
    rw [piD_apply]
    by_cases hx : x ∈ DD
    · rw [ite_eq_left hx]
    · have hC : scalarCubeDir (S := S) hM hR hme heM hD q =
          S.ef ⁻¹' ΩD ∩ cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM := dite_eq_left hq
      have h0 := Gp'_supp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U
        (scalarCubeDir (S := S) hM hR hme heM hD q) v (x := x) fun h => hx (hC ▸ h).1
      rw [ite_eq_right hx]
      exact ((congrArg (fun z => a2 • z) h0).trans (smul_zero _)).symm

/-- **`EQ'πX = Q'πX`** for an operator `X` with values in the functions which vanish off a wide `Ω_D`. -/
lemma corner_Qd_pi (hW : WideDom S DD) (U : Config N (SequenceAverages.N0 S))
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S U y x ∈ G.complexified)
    {X : Op} (hX : piD DD * X = X) :
    blockSiteCorner hG S DD * (Qd S U * (piF0 hG Set.univ * X)) = Qd S U * (piF0 hG Set.univ * X) := by
  have hπD : (piF0 hG Set.univ * piD DD : Op) = piD DD * piF0 hG Set.univ :=
    LinearMap.ext fun v => piF0_piD_comm hG DD v
  have hPP : piF0 hG Set.univ * piF0 hG Set.univ = (piF0 hG Set.univ : Op) :=
    LinearMap.ext fun v => piF0_idem hG Set.univ v
  have h : piD DD * (piF0 hG Set.univ * X) = piF0 hG Set.univ * X := by rw [← mul_assoc, ← hπD, mul_assoc, hX]
  have h1 := congrArg (· * (piF0 hG Set.univ * X)) (corner_Qd_wide hG hW U)
  simp only [mul_assoc, h] at h1
  rw [h1, ← mul_assoc, ← Qd_pi_comm hG S U hWS, mul_assoc, ← mul_assoc (piF0 hG Set.univ), hPP]

lemma Q1op_apply (q : Cube S hM hR) (U : Config N (SequenceAverages.N0 S)) (f : Fine → Mat) :
    Q1op hG hM hR hme heM hD q U f = Qsd S U (blockSiteCorner hG S DD (hCDir S hM hR hD q
      (blockDirichletLocalInv hM hR hme heM hD hG U q (hCDir S hM hR hD q (blockSiteCorner hG S DD f))))) := rfl

/-- `𝒬_□ν` vanishes outside the local Dirichlet domain. -/
lemma Q1op_supp {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (U : Config N (SequenceAverages.N0 S)) (f : Fine → Mat) {x : Fine}
    (hx : x ∉ cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) :
    Q1op hG hM hR hme heM hD q U f x = 0 := by
  rw [Q1op_apply]
  exact Qsd_corner_h_supp hG hM hR hme heM hD U hq _ hx

/-- The two instances of `lem:domain-difference`(ii) in the identity of `R_C`. -/
lemma rc_dd {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (U : Config N (SequenceAverages.N0 S)) (hΔ : IsUnit (CompressedInverse.ckern (piD DD) (DeltaS S.toDomSeq U (Wf S U))))
    (hKT : IsUnit (CompressedInverse.ckern (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U)))) :
    let hq' := inD_of_inDdir S hM hR hD hq
    let Ga := Gaop ΩD U
    let Gq := Gqaop hM hR hme heM hD hq U
    let Z := Zop hM hR hme heM hq' U
    let Q₁ := Q1op hG hM hR hme heM hD q U
    (Ga - Gq) * Q₁ = -(Ga * Z * Gq * Q₁) ∧ (Ga - Gq) * Gq * Q₁ = -(Ga * Z * Gq * Gq * Q₁) := by
  intro hq' Ga Gq Z Q₁
  have hd : ∀ F : Fine → Mat, (∀ x, x ∉ cubeD (S := S) hM hR hq' hme heM → F x = 0) →
      (Ga - Gq) F = -(Ga (Z (Gq F))) :=
    fun F hF => dd_scaled hM hR hme heM hD hq U hKT hΔ F hF
  refine ⟨LinearMap.ext fun f => ?_, LinearMap.ext fun f => ?_⟩
  · simp only [Module.End.mul_apply, LinearMap.neg_apply]
    exact hd (Q₁ f) fun x hx => Q1op_supp hG hM hR hme heM hD hq U f hx
  · simp only [Module.End.mul_apply, LinearMap.neg_apply]
    exact hd (Gq (Q₁ f)) fun x hx => Gqaop_supp hM hR hme heM hD hq U _ hx

/-- **The summand of `R_CE`** (core l. 9939–9942): for a cube `□` of `𝒟`,
`RCterm'(X, Y_□, X_□, χ_□, h_□, C_□)E = (1 - χ_□)𝒜𝒢𝒬_□ - χ_□𝒜𝒢𝒵_□ - χ_□𝒜𝒵'_□ + ℰ_□`. -/
theorem rc_term_eq (hW : WideDom S DD) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (U : Config N (SequenceAverages.N0 S)) (hUc : ∀ μ x, U μ x ∈ G.complexified)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S U y x ∈ G.complexified)
    (hWT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y, Wf T U y x ∈ G.complexified)
    (hΔ : IsUnit (CompressedInverse.ckern (piD DD) (DeltaS S.toDomSeq U (Wf S U))))
    (hKT : IsUnit (CompressedInverse.ckern (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U)))) :
    let hq' := inD_of_inDdir S hM hR hD hq
    let 𝒜 : Op := Qd S U * Gaop ΩD U
    let 𝒢 : Op := Gaop ΩD U
    let Q₁ := Q1op hG hM hR hme heM hD q U
    let χ : Op := chiq hM hR q
    RCterm' (blockSiteOp hG S DD U) (blockDirichletMixed hM hR hme heM hD hG U q)
        (blockDirichletLocalOp hM hR hme heM hD hG U q) χ (hCDir S hM hR hD q)
        (blockDirichletLocalInv hM hR hme heM hD hG U q) * blockSiteCorner hG S DD =
      (1 - χ) * 𝒜 * 𝒢 * Q₁ - χ * 𝒜 * 𝒢 * (Zop hM hR hme heM hq' U * Gqaop hM hR hme heM hD hq U * Q₁) -
        χ * 𝒜 * (Zop hM hR hme heM hq' U * Gqaop hM hR hme heM hD hq U * Gqaop hM hR hme heM hD hq U * Q₁) +
        Ecomm hG hM hR hme heM hD q U := by
  classical
  intro hq' 𝒜 𝒢 Q₁ χ
  have hPG := (Gp_S_eq hG U hUc hWS hΔ).2
  have hPGq := (Gp_T_eq hG hM hR hme heM hD hq U hUc hWT hKT).2
  have hPP : piF0 hG Set.univ * piF0 hG Set.univ = (piF0 hG Set.univ : Op) :=
    LinearMap.ext fun v => piF0_idem hG Set.univ v
  -- `Q'` is read on the functions which vanish off `Ω_D`
  have hπD : (piF0 hG Set.univ * piD DD : Op) = piD DD * piF0 hG Set.univ :=
    LinearMap.ext fun v => piF0_piD_comm hG DD v
  have hEQ : blockSiteCorner hG S DD * (Qd S U * piD DD) = Qd S U * piD DD * piF0 hG Set.univ := by
    rw [corner_Qd_wide hG hW U, ← mul_assoc, ← Qd_pi_comm hG S U hWS, mul_assoc, hπD, mul_assoc]
  have hDa := piD_Gaop (ΩD := ΩD) U
  have hDq := piD_Gqaop hM hR hme heM hD hq U
  have hQ : ∀ X : Op, piD DD * X = X →
      blockSiteCorner hG S DD * Qd S U * (piF0 hG Set.univ * X) =
        blockSiteCorner hG S DD * (Qd S U * piD DD) * (piF0 hG Set.univ * X) := fun X hX => by
    have h : piD DD * (piF0 hG Set.univ * X) = piF0 hG Set.univ * X := by
      rw [← mul_assoc, ← hπD, mul_assoc, hX]
    rw [mul_assoc, mul_assoc, mul_assoc, h]
  have h𝒜 : 𝒜 = Qd S U * piD DD * Gaop ΩD U := by rw [mul_assoc, hDa]
  have hdd := rc_dd hG hM hR hme heM hD hq U hΔ hKT
  rw [blockSiteOp_eq hG U hUc hWS hΔ, blockMixed_eq hG hM hR hme heM hD hq U hUc hWT hKT, hQ _ hDa, hQ _ hDq, h𝒜]
  exact rc_split (blockSiteCorner hG S DD) (Qd S U * piD DD) (Qsd S U) (piF0 hG Set.univ) (Gaop ΩD U)
    (Gqaop hM hR hme heM hD hq U) (Zop hM hR hme heM hq' U) (hCDir S hM hR hD q)
    (blockDirichletLocalInv hM hR hme heM hD hG U q) χ (blockDirichletLocalOp hM hR hme heM hD hG U q) Q₁ rfl
    hPP hEQ (Qsd_pi_comm hG S U hWS) (pi_corner hG S DD) hPG hPGq hdd.1 hdd.2

end WalkFamilies
end CoreLean

end
