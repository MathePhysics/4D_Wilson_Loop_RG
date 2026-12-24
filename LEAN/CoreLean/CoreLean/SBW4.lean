module

public import CoreLean.SBW3

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: the identity of `R_C`, one cube

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "the identity" (l. 9939–9942), at `Ω_D = 𝕋`: for a cube
`□` of `𝒟` and a configuration whose links and block transports (of the sequence and of the local sequence of `□`) lie
in `G^c`, with `Δ'_𝖺(𝐔)` and the local operator of `□` invertible, the summand of `R_CE` is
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
variable (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)
local notation "a2" => (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2)
local notation "DD" => S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))

/-- **`𝒢 = G_a = a₀²G'`** with the fine inverse `G' = Δ'_𝖺(𝐔)^{-1}`. -/
def Gaop (U : Config N (SequenceAverages.N0 S)) : Op := a2 • Gp' S.toDomSeq U (Wf S U) DD

/-- **`G_{a,□} = a₀²G'_□`** with the fine inverse of the local sequence on its Dirichlet domain. -/
def Gqaop {q : Cube S hM hR} (hq' : (WalkBridge.toDomains S hM hR).InD q) (U : Config N (SequenceAverages.N0 S)) :
    Op :=
  a2 • (Gp' (cubeT hM hR hq' hme heM).toDomSeq U (Wf (cubeT hM hR hq' hme heM) U)
    (cubeD (S := S) hM hR hq' hme heM) : Op)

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
    (hΔ : IsUnit (DeltaC S U)) :
    Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 DD = piF0 hG Set.univ * Gaop U ∧
      piF0 hG Set.univ * Gaop U = Gaop U * piF0 hG Set.univ := by
  have hT1 : IsUnit (DeltaS S.toDomSeq U (Wf S U)) := hΔ.map ContinuousLinearMap.toLinearMapRingHom
  have hK : IsUnit (CompressedInverse.ckern (piD DD) (DeltaS S.toDomSeq U (Wf S U))) := by
    rw [Set.preimage_univ]
    unfold CompressedInverse.ckern; rw [WalkLocal.piD_univ]; simpa using hT1
  obtain ⟨h1, h2⟩ := pi_facts S hG U DD hUc hWS hK
  refine ⟨LinearMap.ext fun v => ?_, LinearMap.ext fun v => ?_⟩
  · rw [h2 v]
    change _ = piF0 hG Set.univ (a2 • Gp' S.toDomSeq U (Wf S U) DD v)
    rw [map_smul]
  · change piF0 hG Set.univ (a2 • Gp' S.toDomSeq U (Wf S U) DD v) =
      a2 • Gp' S.toDomSeq U (Wf S U) DD (piF0 hG Set.univ v)
    rw [map_smul, h1 v]

/-- `G'_□ = πG_{a,□}` for the local sequence (`pi_facts`). -/
lemma Gp_T_eq {q : Cube S hM hR} (hq' : (WalkBridge.toDomains S hM hR).InD q) (U : Config N (SequenceAverages.N0 S))
    (hUc : ∀ μ x, U μ x ∈ G.complexified)
    (hWT : ∀ y ∈ detB (cubeT hM hR hq' hme heM).toDomSeq,
      ∀ x ∈ Blk (cubeT hM hR hq' hme heM).toDomSeq (((cubeT hM hR hq' hme heM).toDomSeq).sc y) y,
        Wf (cubeT hM hR hq' hme heM) U y x ∈ G.complexified)
    (hKT : IsUnit (CompressedInverse.ckern (piD (cubeD (S := S) hM hR hq' hme heM))
      (DeltaS (cubeT hM hR hq' hme heM).toDomSeq U (Wf (cubeT hM hR hq' hme heM) U)))) :
    (Gp (cubeT hM hR hq' hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
        (cubeD (S := S) hM hR hq' hme heM) : Op) = piF0 hG Set.univ * Gqaop hM hR hme heM hq' U ∧
      piF0 hG Set.univ * Gqaop hM hR hme heM hq' U = Gqaop hM hR hme heM hq' U * piF0 hG Set.univ := by
  obtain ⟨h1, h2⟩ := pi_facts (cubeT hM hR hq' hme heM) hG U (cubeD (S := S) hM hR hq' hme heM) hUc hWT hKT
  refine ⟨LinearMap.ext fun v => ?_, LinearMap.ext fun v => ?_⟩
  · rw [h2 v]
    change _ = piF0 hG Set.univ (a2 • Gp' (cubeT hM hR hq' hme heM).toDomSeq U (Wf (cubeT hM hR hq' hme heM) U)
      (cubeD (S := S) hM hR hq' hme heM) v)
    rw [map_smul]
  · change piF0 hG Set.univ (a2 • Gp' (cubeT hM hR hq' hme heM).toDomSeq U (Wf (cubeT hM hR hq' hme heM) U)
        (cubeD (S := S) hM hR hq' hme heM) v) =
      a2 • Gp' (cubeT hM hR hq' hme heM).toDomSeq U (Wf (cubeT hM hR hq' hme heM) U)
        (cubeD (S := S) hM hR hq' hme heM) (piF0 hG Set.univ v)
    rw [map_smul, h1 v]

/-- `X = EQ'(πG_a)(πG_a)Q'^*E`. -/
lemma blockSiteOp_eq (U : Config N (SequenceAverages.N0 S)) (hUc : ∀ μ x, U μ x ∈ G.complexified)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S U y x ∈ G.complexified)
    (hΔ : IsUnit (DeltaC S U)) :
    blockSiteOp hG S DD U = blockSiteCorner hG S DD * Qd S U * (piF0 hG Set.univ * Gaop U) *
      (piF0 hG Set.univ * Gaop U) * Qsd S U * blockSiteCorner hG S DD := by
  obtain ⟨hGS, -⟩ := Gp_S_eq hG U hUc hWS hΔ
  change blockSiteKernel hG S DD U (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 DD) = _
  rw [hGS]
  rfl

/-- `Y_□ = EQ'(πG_{a,□})(πG_{a,□})Q'^*E`. -/
lemma blockMixed_eq {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (U : Config N (SequenceAverages.N0 S)) (hUc : ∀ μ x, U μ x ∈ G.complexified)
    (hWT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y, Wf T U y x ∈ G.complexified)
    (hKT : IsUnit (CompressedInverse.ckern (piD (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U)))) :
    blockDirichletMixed hM hR hme heM hD hG U q =
      blockSiteCorner hG S DD * Qd S U * (piF0 hG Set.univ * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U) *
        (piF0 hG Set.univ * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U) * Qsd S U *
        blockSiteCorner hG S DD := by
  classical
  obtain ⟨hGT, -⟩ := Gp_T_eq hG hM hR hme heM (inD_of_inDdir S hM hR hD hq) U hUc hWT hKT
  unfold blockDirichletMixed
  rw [dif_pos hq]
  change blockSiteKernel hG S DD U (Gp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG (fun _ => True)
    (fun W => LogM (W : Mat)) U 1 (scalarCubeDir (S := S) hM hR hme heM hD q)) = _
  rw [scalarCubeDir_univ hM hR hme heM hD hq, hGT]
  rfl

/-- `G_{a,□}` vanishes outside its domain. -/
lemma Gqaop_supp {q : Cube S hM hR} (hq' : (WalkBridge.toDomains S hM hR).InD q)
    (U : Config N (SequenceAverages.N0 S)) (F : Fine → Mat) {x : Fine}
    (hx : x ∉ cubeD (S := S) hM hR hq' hme heM) : Gqaop hM hR hme heM hq' U F x = 0 := by
  have h0 := Gp'_supp (cubeT hM hR hq' hme heM) U (cubeD (S := S) hM hR hq' hme heM) F hx
  unfold Gqaop
  rw [LinearMap.smul_apply, Pi.smul_apply]
  exact (congrArg (fun z => a2 • z) h0).trans (smul_zero _)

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
    (U : Config N (SequenceAverages.N0 S)) (hΔ : IsUnit (DeltaC S U))
    (hKT : IsUnit (CompressedInverse.ckern (piD (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U)))) :
    let hq' := inD_of_inDdir S hM hR hD hq
    let Ga := Gaop U
    let Gq := Gqaop hM hR hme heM hq' U
    let Z := Zop hM hR hme heM hq' U
    let Q₁ := Q1op hG hM hR hme heM hD q U
    (Ga - Gq) * Q₁ = -(Ga * Z * Gq * Q₁) ∧ (Ga - Gq) * Gq * Q₁ = -(Ga * Z * Gq * Gq * Q₁) := by
  intro hq' Ga Gq Z Q₁
  have hd : ∀ F : Fine → Mat, (∀ x, x ∉ cubeD (S := S) hM hR hq' hme heM → F x = 0) →
      (Ga - Gq) F = -(Ga (Z (Gq F))) :=
    fun F hF => dd_scaled hM hR hme heM hq' U hKT hΔ F hF
  refine ⟨LinearMap.ext fun f => ?_, LinearMap.ext fun f => ?_⟩
  · simp only [Module.End.mul_apply, LinearMap.neg_apply]
    exact hd (Q₁ f) fun x hx => Q1op_supp hG hM hR hme heM hD hq U f hx
  · simp only [Module.End.mul_apply, LinearMap.neg_apply]
    exact hd (Gq (Q₁ f)) fun x hx => Gqaop_supp hM hR hme heM hq' U _ hx

/-- **The summand of `R_CE`** (core l. 9939–9942): for a cube `□` of `𝒟`,
`RCterm'(X, Y_□, X_□, χ_□, h_□, C_□)E = (1 - χ_□)𝒜𝒢𝒬_□ - χ_□𝒜𝒢𝒵_□ - χ_□𝒜𝒵'_□ + ℰ_□`. -/
theorem rc_term_eq {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (U : Config N (SequenceAverages.N0 S)) (hUc : ∀ μ x, U μ x ∈ G.complexified)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S U y x ∈ G.complexified)
    (hWT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y, Wf T U y x ∈ G.complexified)
    (hΔ : IsUnit (DeltaC S U))
    (hKT : IsUnit (CompressedInverse.ckern (piD (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U)))) :
    let hq' := inD_of_inDdir S hM hR hD hq
    let 𝒜 : Op := Qd S U * Gaop U
    let 𝒢 : Op := Gaop U
    let Q₁ := Q1op hG hM hR hme heM hD q U
    let χ : Op := chiq hM hR q
    RCterm' (blockSiteOp hG S DD U) (blockDirichletMixed hM hR hme heM hD hG U q)
        (blockDirichletLocalOp hM hR hme heM hD hG U q) χ (hCDir S hM hR hD q)
        (blockDirichletLocalInv hM hR hme heM hD hG U q) * blockSiteCorner hG S DD =
      (1 - χ) * 𝒜 * 𝒢 * Q₁ - χ * 𝒜 * 𝒢 * (Zop hM hR hme heM hq' U * Gqaop hM hR hme heM hq' U * Q₁) -
        χ * 𝒜 * (Zop hM hR hme heM hq' U * Gqaop hM hR hme heM hq' U * Gqaop hM hR hme heM hq' U * Q₁) +
        Ecomm hG hM hR hme heM hD q U := by
  classical
  intro hq' 𝒜 𝒢 Q₁ χ
  have hPG := (Gp_S_eq hG U hUc hWS hΔ).2
  have hPGq := (Gp_T_eq hG hM hR hme heM hq' U hUc hWT hKT).2
  have hPP : piF0 hG Set.univ * piF0 hG Set.univ = (piF0 hG Set.univ : Op) :=
    LinearMap.ext fun v => piF0_idem hG Set.univ v
  have hEQ : blockSiteCorner hG S DD * Qd S U = Qd S U * piF0 hG Set.univ := by
    rw [corner_Qd hG S U, Qd_pi_comm hG S U hWS]
  have hdd := rc_dd hG hM hR hme heM hD hq U hΔ hKT
  rw [blockSiteOp_eq hG U hUc hWS hΔ, blockMixed_eq hG hM hR hme heM hD hq U hUc hWT hKT]
  exact rc_split (blockSiteCorner hG S DD) (Qd S U) (Qsd S U) (piF0 hG Set.univ) (Gaop U)
    (Gqaop hM hR hme heM hq' U) (Zop hM hR hme heM hq' U) (hCDir S hM hR hD q)
    (blockDirichletLocalInv hM hR hme heM hD hG U q) χ (blockDirichletLocalOp hM hR hme heM hD hG U q) Q₁ rfl
    hPP hEQ (Qsd_pi_comm hG S U hWS) (pi_corner hG S DD) hPG hPGq hdd.1 hdd.2

end WalkFamilies
end CoreLean

end
