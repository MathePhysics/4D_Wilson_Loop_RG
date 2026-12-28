module

public import CoreLean.GD12
public import CoreLean.GWW5

@[expose] public section

/-! # `lem:g-walks`: the identity of `D_κ gwTerms` as a sum of the products (G4)–(G12)

BALABAN_CORE.tex, proof of `lem:g-walks` (l. 9966–9984): the families (G4)–(G12) are expansions of the sums over `□` of
the operators of the identities. At a configuration in `G^c` with `Δ'_𝖺(𝐔)` invertible, `D_κ` composed with the five
terms of one cube (`gwTerms`) is the sum of the products of the factors of the families:
`-(D_κπG_a)𝒵^P_□Cχ(Q'πG_a) + 𝒜_□Cρ₁(Q'πG_a) + 𝒜_□Cχ_□(Q'πG_a)G_a𝒵^ρ_□(Q'πG_a) + 𝒜_□Cχ_□(Q'πG_a)𝒵^{ρ′}_□(Q'πG_a)
- 𝒜_□C(1 - χ_□)(Q'πG_a)(πG_a)𝒬¹_□(Q'πG_a) - ℬ_□(πG_a)(ZG_{a,□}) + (D_κπG_aQ'^*)(1 - χ)C(Q'πG_a)
+ (D_κπG_aQ'^*)χC(1 - χ)(Q'πG_a) - D_κ𝒯⁵_□`. The proof expands `R₂` and `X = EQ'(πG_a)(πG_a)Q'^*E`
(`blockSiteOp_eq`), and uses `EQ'πG_a = Q'πG_a` (`corner_Qd_pi`), `Q'π = πQ'` (`Qd_pi_comm`), `π² = π` and `χ² = χ`.
* `chiq_compl`, `gwTerms_D`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SmallFieldDecay CompressedInverse WalkIdentities

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)
local notation "DD" => S.ef ⁻¹' ΩD

omit [NeZero N] in
/-- **`1 - χ_□` as a multiplication.** -/
lemma chiq_compl (q : Cube S hM hR) :
    (hmulL (fun z => 1 - WalkLocal.chiC hM hR (q := q) z) : Op) = 1 - chiq hM hR q := by
  refine LinearMap.ext fun f => funext fun x => ?_
  show (((1 - WalkLocal.chiC hM hR (q := q) x : ℝ) : ℂ) • f x) =
    f x - (((WalkLocal.chiC hM hR (q := q) x : ℝ) : ℂ) • f x)
  push_cast
  rw [sub_smul, one_smul]

omit [NeZero N] in
/-- **The identity in a ring**: the operators as atoms, with `χ² = χ`, `π² = π`, `EQ'πG_a = Q'πG_a`, `Q'π = πQ'` and
`X = EQ'(πG_a)(πG_a)Q'^*E`. -/
theorem gw_ring (D π Ga Gq Z Qs Qd χ Cb Cl Xl χ₁ E X Qsl Ql T5 : Op)
    (hχχ : ∀ x, χ * (χ * x) = χ * x) (hππ : ∀ x, π * (π * x) = π * x)
    (hEQ : ∀ x, E * (Qd * (π * (Ga * x))) = Qd * (π * (Ga * x)))
    (hQπ : ∀ x, Qd * (π * x) = π * (Qd * x)) (hX : X = E * Qd * (π * Ga) * (π * Ga) * Qs * E)
    (hT5 : T5 = (π * Gq) * Qsl * ((1 - χ) * Cl + χ * Cl * (1 - χ)) * Ql * (π * Gq)) :
    D * (-(π * Ga * Z * Gq) * Qs * (χ * Cb * χ) * Qd * (π * Ga) +
      ((π * Gq) * Qs * χ * Cb * χ₁ * Xl * (1 - χ₁) * Cl * χ * (Qd * (π * Ga)) +
        (π * Gq) * Qs * χ * Cb * (χ₁ * E * Qd * π * (Ga * Ga * Z * Gq + Ga * Z * Gq * Gq) * (Qs * E * χ₁)) * Cl *
          χ * (Qd * (π * Ga)) -
        (π * Gq) * Qs * χ * Cb * (1 - χ₁) * X * χ₁ * Cl * χ * (Qd * (π * Ga))) -
      (π * Gq) * Qs * (χ * Cl * χ) * Qd * (π * Ga * Z * Gq) +
      (π * Ga) * Qs * ((1 - χ) * Cb + χ * Cb * (1 - χ)) * Qd * (π * Ga) -
      (π * Gq) * Qsl * ((1 - χ) * Cl + χ * Cl * (1 - χ)) * Ql * (π * Gq)) =
    -(D * (π * Ga) * (Z * Gq * Qs * χ) * Cb * χ * (Qd * (π * Ga))) +
      D * (π * Gq) * Qs * χ * Cb * (χ₁ * Xl * (1 - χ₁) * Cl * χ) * (Qd * (π * Ga)) +
      D * (π * Gq) * Qs * χ * Cb * χ₁ * (Qd * (π * Ga)) * Ga * (Z * Gq * (Qs * (E * (χ₁ * Cl * χ)))) *
        (Qd * (π * Ga)) +
      D * (π * Gq) * Qs * χ * Cb * χ₁ * (Qd * (π * Ga)) * (Z * Gq * Gq * (Qs * (E * (χ₁ * Cl * χ)))) *
        (Qd * (π * Ga)) -
      D * (π * Gq) * Qs * χ * Cb * (1 - χ₁) * (Qd * (π * Ga)) * (π * Ga) * (Qs * (E * (χ₁ * Cl * χ))) *
        (Qd * (π * Ga)) -
      D * (π * Gq) * Qs * χ * (χ * Cl * χ * Qd) * (π * Ga) * (Z * Gq) +
      D * (π * Ga) * Qs * (1 - χ) * Cb * (Qd * (π * Ga)) +
      D * (π * Ga) * Qs * χ * Cb * (1 - χ) * (Qd * (π * Ga)) -
      D * T5 := by
  have hEπQ : ∀ x, E * (π * (Qd * (Ga * x))) = π * (Qd * (Ga * x)) := fun x => by
    rw [← hQπ, hEQ, hQπ]
  have hnm : ∀ a b : Op, -a * b = -(a * b) := fun a b => neg_mul a b
  have hmn : ∀ a b : Op, a * -b = -(a * b) := fun a b => mul_neg a b
  subst hX hT5
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, neg_mul, mul_neg, mul_assoc, hχχ, hππ, hQπ,
    hEπQ, hnm, hmn]
  abel

/-- **`D_κ gwTerms` is the sum of the products of the families (G4)–(G12).** -/
theorem gwTerms_D {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hUc : ∀ μ x, U μ x ∈ G.complexified)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S U y x ∈ G.complexified)
    (hΔ : IsUnit (CompressedInverse.ckern (piD (S.ef ⁻¹' ΩD)) (DeltaS S.toDomSeq U (Wf S U)))) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (κ : Fin 4) :
    DdL true U κ * gwTerms hG hM hR hme heM hD U hq =
      -(DdL true U κ * (piF0 hG Set.univ * Gaop ΩD U) * gwZP hme heM hD hq U * blockSiteInverse hG S DD U *
          hmulL (inC hM hR (q := q)) * (Qd S U * (piF0 hG Set.univ * Gaop ΩD U))) +
        gwA hme heM hD hG κ U hq * blockSiteInverse hG S DD U * gwRho1 hG hM hR hme heM hD U q *
          (Qd S U * (piF0 hG Set.univ * Gaop ΩD U)) +
        gwA hme heM hD hG κ U hq * blockSiteInverse hG S DD U * chiq hM hR q *
          (Qd S U * (piF0 hG Set.univ * Gaop ΩD U)) * Gaop ΩD U * gwZR hme heM hD hG hq U *
          (Qd S U * (piF0 hG Set.univ * Gaop ΩD U)) +
        gwA hme heM hD hG κ U hq * blockSiteInverse hG S DD U * chiq hM hR q *
          (Qd S U * (piF0 hG Set.univ * Gaop ΩD U)) * gwZR2 hme heM hD hG hq U *
          (Qd S U * (piF0 hG Set.univ * Gaop ΩD U)) -
        gwA hme heM hD hG κ U hq * blockSiteInverse hG S DD U * (1 - chiq hM hR q) *
          (Qd S U * (piF0 hG Set.univ * Gaop ΩD U)) * (piF0 hG Set.univ * Gaop ΩD U) * gwQ1E hme heM hD hG U q *
          (Qd S U * (piF0 hG Set.univ * Gaop ΩD U)) -
        gwB hme heM hD hG κ U hq * (piF0 hG Set.univ * Gaop ΩD U) *
          (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U * Gqaop hM hR hme heM hD hq U) +
        DdL true U κ * (piF0 hG Set.univ * Gaop ΩD U) * Qsd S U * (1 - hmulL (inC hM hR (q := q))) *
          blockSiteInverse hG S DD U * (Qd S U * (piF0 hG Set.univ * Gaop ΩD U)) +
        DdL true U κ * (piF0 hG Set.univ * Gaop ΩD U) * Qsd S U * hmulL (inC hM hR (q := q)) *
          blockSiteInverse hG S DD U * (1 - hmulL (inC hM hR (q := q))) *
          (Qd S U * (piF0 hG Set.univ * Gaop ΩD U)) -
        DdL true U κ * gwT5op hme heM hD hG U hq := by
  have hχχ : ∀ X : Op, hmulL (inC hM hR (q := q)) * (hmulL (inC hM hR (q := q)) * X) =
      hmulL (inC hM hR (q := q)) * X := fun X => by
    rw [← mul_assoc]
    congr 1
    refine LinearMap.ext fun f => funext fun z => ?_
    show hmul (inC hM hR (q := q)) (hmul (inC hM hR (q := q)) f) z = hmul (inC hM hR (q := q)) f z
    rw [hmul_hmul]
    congr 1
    funext w
    exact inC_idem hM hR w
  have hππ : ∀ X : Op, piF0 hG Set.univ * (piF0 hG Set.univ * X) = piF0 hG Set.univ * X := fun X => by
    refine LinearMap.ext fun f => ?_
    show piF0 hG Set.univ (piF0 hG Set.univ (X f)) = piF0 hG Set.univ (X f)
    exact piF0_idem hG Set.univ (X f)
  have hEQ : ∀ X : Op, blockSiteCorner hG S DD * (Qd S U * (piF0 hG Set.univ * (Gaop ΩD U * X))) =
      Qd S U * (piF0 hG Set.univ * (Gaop ΩD U * X)) := fun X =>
    corner_Qd_pi hG Fact.out U hWS (by rw [← mul_assoc, piD_Gaop])
  have hQπ : ∀ X : Op, Qd S U * (piF0 hG Set.univ * X) = piF0 hG Set.univ * (Qd S U * X) := fun X => by
    rw [← mul_assoc, ← mul_assoc, Qd_pi_comm hG S U hWS]
  obtain ⟨Cl, hCl⟩ : ∃ Cl : Op, Cl = blockSiteInverse hG (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q) U := ⟨_, rfl⟩
  obtain ⟨Xl, hXl⟩ : ∃ Xl : Op, Xl = blockSiteOp hG (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q) U := ⟨_, rfl⟩
  obtain ⟨Qsl, hQsl⟩ : ∃ Qsl : Op, Qsl = Qsd (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U := ⟨_, rfl⟩
  obtain ⟨Ql, hQl⟩ : ∃ Ql : Op, Ql = Qd (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U := ⟨_, rfl⟩
  have hLop : blockDirichletLocalOp hM hR hme heM hD hG U q = Xl := by
    rw [hXl]
    unfold blockDirichletLocalOp
    exact dif_pos hq
  have hLinv : blockDirichletLocalInv hM hR hme heM hD hG U q = Cl := by
    rw [hCl]
    unfold blockDirichletLocalInv
    exact dif_pos hq
  have key := gw_ring (DdL true U κ) (piF0 hG Set.univ) (Gaop ΩD U)
    (Gqaop hM hR hme heM hD hq U) (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U)
    (Qsd S U) (Qd S U) (hmulL (inC hM hR (q := q))) (blockSiteInverse hG S DD U) Cl Xl
    (chiq hM hR q) (blockSiteCorner hG S DD) (blockSiteOp hG S DD U) Qsl Ql (gwT5op hme heM hD hG U hq)
    hχχ hππ hEQ hQπ (blockSiteOp_eq hG U hUc hWS hΔ) (by rw [hQsl, hCl, hQl]; rfl)
  have hRho : gwRho1 hG hM hR hme heM hD U q =
      chiq hM hR q * Xl * (1 - chiq hM hR q) * Cl * hmulL (inC hM hR (q := q)) := by
    unfold gwRho1
    rw [hLop, hLinv, chiq_compl]
  have hQ1E : gwQ1E hme heM hD hG U q =
      Qsd S U * (blockSiteCorner hG S DD * (chiq hM hR q * Cl * hmulL (inC hM hR (q := q)))) := by
    unfold gwQ1E gwQ1EA gwQ1A
    rw [hLinv]
  have hCQ : gwCQ hme heM hD hG U q =
      hmulL (inC hM hR (q := q)) * Cl * hmulL (inC hM hR (q := q)) * Qd S U := by
    unfold gwCQ
    rw [hLinv]
  rw [hRho, gwZR, gwZR2, hQ1E, gwB, hCQ, gwA, gwZP]
  convert key using 3
  rw [hCl, hXl, hQsl, hQl]
  simp only [gwTerms]

end WalkFamilies
end CoreLean

end
