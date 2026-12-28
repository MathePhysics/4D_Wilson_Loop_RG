module

public import CoreLean.GWW2

@[expose] public section

/-! # `lem:g-walks`: the differences of the propagators and of the block inverses

BALABAN_CORE.tex, proof of `lem:g-walks`, "the identity" (l. 9962–9966), on a wide Dirichlet domain `Ω_D`:
* `t2_ring`: `lem:projection-difference`(ii) in a ring: with `ξ = C_□χW`, `CX = E`, `X_□C_□ = E_□`, `χ_□E_□ = χ_□E`,
  `χ_□Yχ_□ = χ_□X_□χ_□` (`Y` the block kernel of the given averages with the local propagator), and `EW = W`,
  `χ(C - C_□)χW = χC(χ_□X_□(1 - χ_□)ξ) - χC(χ_□(X - Y)χ_□ξ) - χC((1 - χ_□)Xχ_□ξ)`, the three terms being
  `-χCρ₁`, `-χCρ₂`, `-χCρ₃`;
* `dd_chi`, `dd_sq_chi1`, `dd_gwG`: `lem:domain-difference`(ii) (`dd_scaled`) on `Q'^*χ`, on `Q'^*Eχ_□` (for
  `G'^2 - G'^2_□`), and on `𝒢_□J`, which vanish outside the local Dirichlet domain (`Qsd_supp_near`, `gwG_supp`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SmallFieldBlocks
  SmallFieldDecay SFBounds CompressedInverse WalkIdentities

section Ring

variable {R : Type*} [Ring R]

/-- **`lem:projection-difference`(ii), the three parts of `ρ`**, in a ring. -/
theorem t2_ring (Cb X E χ χ₁ Cl Xl El Y W : R) (hCX : Cb * X = E) (hEχ₁ : E * χ₁ = χ₁ * E)
    (hχ₁El : χ₁ * El = χ₁ * E) (hElCl : El * Cl = Cl) (hXlCl : Xl * Cl = El) (hχχ₁ : χ * χ₁ = χ)
    (hχ₁χ : χ₁ * χ = χ) (hEχ : E * χ = χ * E) (hY : χ₁ * Y * χ₁ = χ₁ * Xl * χ₁) (hW : E * W = W) :
    χ * (Cb - Cl) * χ * W =
      χ * Cb * (χ₁ * Xl * (1 - χ₁) * Cl * χ * W) - χ * Cb * (χ₁ * (X - Y) * χ₁ * Cl * χ * W) -
        χ * Cb * ((1 - χ₁) * X * χ₁ * Cl * χ * W) := by
  have h1 : χ₁ * Cl = Cb * X * χ₁ * Cl := by
    calc χ₁ * Cl = χ₁ * (El * Cl) := by rw [hElCl]
      _ = (χ₁ * El) * Cl := by rw [mul_assoc]
      _ = (E * χ₁) * Cl := by rw [hχ₁El, hEχ₁]
      _ = Cb * X * χ₁ * Cl := by rw [← hCX]
  have h2 : χ₁ * Xl * Cl * χ * W = χ * W := by
    calc χ₁ * Xl * Cl * χ * W = χ₁ * (Xl * Cl) * χ * W := by noncomm_ring
      _ = (χ₁ * El) * χ * W := by rw [hXlCl, mul_assoc χ₁ El]
      _ = χ₁ * (E * χ) * W := by rw [hχ₁El]; noncomm_ring
      _ = (χ₁ * χ) * (E * W) := by rw [hEχ]; noncomm_ring
      _ = χ * W := by rw [hχ₁χ, hW]
  have h3 : χ * Cl = χ * (Cb * X * χ₁ * Cl) := by
    rw [← h1, ← mul_assoc, hχχ₁]
  have hY' : χ * Cb * (χ₁ * Y * χ₁) * Cl * χ * W = χ * Cb * (χ₁ * Xl * χ₁) * Cl * χ * W := by rw [hY]
  have eR : χ * Cb * (χ₁ * Xl * (1 - χ₁) * Cl * χ * W) - χ * Cb * (χ₁ * (X - Y) * χ₁ * Cl * χ * W) -
        χ * Cb * ((1 - χ₁) * X * χ₁ * Cl * χ * W) =
      χ * Cb * (χ₁ * Xl * Cl * χ * W) - χ * (Cb * X * χ₁ * Cl) * χ * W +
        (χ * Cb * (χ₁ * Y * χ₁) * Cl * χ * W - χ * Cb * (χ₁ * Xl * χ₁) * Cl * χ * W) := by
    noncomm_ring
  rw [eR, hY', sub_self, add_zero, h2, ← h3]
  noncomm_ring

end Ring

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)
local notation "DD" => S.ef ⁻¹' ΩD

omit [NeZero N] in
/-- `χχ_□ = χ = χ_□χ` for the indicators of `□` and of `□̃¹`. -/
lemma inC_chiq (q : Cube S hM hR) :
    (hmulL (inC hM hR (q := q)) : Op) * chiq hM hR q = hmulL (inC hM hR (q := q)) ∧
      (chiq hM hR q : Op) * hmulL (inC hM hR (q := q)) = hmulL (inC hM hR (q := q)) := by
  have hs := sM_pos (S := S) q.1
  have key : ∀ x : Fine, inC hM hR (q := q) x * WalkLocal.chiC hM hR (q := q) x = inC hM hR (q := q) x := by
    intro x
    unfold inC WalkLocal.chiC
    split_ifs with h1 h2 <;> first | (exfalso; linarith) | norm_num
  constructor <;> refine LinearMap.ext fun f => funext fun x => ?_
  · change ((inC hM hR (q := q) x : ℝ) : ℂ) • (((WalkLocal.chiC hM hR (q := q) x : ℝ) : ℂ) • f x) =
      ((inC hM hR (q := q) x : ℝ) : ℂ) • f x
    rw [smul_smul, ← Complex.ofReal_mul, key]
  · change ((WalkLocal.chiC hM hR (q := q) x : ℝ) : ℂ) • (((inC hM hR (q := q) x : ℝ) : ℂ) • f x) =
      ((inC hM hR (q := q) x : ℝ) : ℂ) • f x
    rw [smul_smul, ← Complex.ofReal_mul, mul_comm, key]

/-- **`lem:domain-difference`(ii) on `Q'^*χ`**: `(G_a - G_{a,□})Q'^*χ = -G_aZG_{a,□}Q'^*χ`. -/
theorem dd_chi (U : Config N (SequenceAverages.N0 S)) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hΔ : IsUnit (CompressedInverse.ckern (piD (S.ef ⁻¹' ΩD)) (DeltaS S.toDomSeq U (Wf S U))))
    (hKT : IsUnit (CompressedInverse.ckern (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U)))) :
    let hq' := inD_of_inDdir S hM hR hD hq
    (Gaop ΩD U - Gqaop hM hR hme heM hD hq U) * (Qsd S U * hmulL (inC hM hR (q := q))) =
      -(Gaop ΩD U * Zop hM hR hme heM hq' U * Gqaop hM hR hme heM hD hq U) * (Qsd S U * hmulL (inC hM hR (q := q))) := by
  intro hq'
  have hs := sM_pos (S := S) q.1
  refine LinearMap.ext fun f => ?_
  simp only [mul_apply_eq_comp, LinearMap.neg_apply]
  refine dd_scaled hM hR hme heM hD hq U hKT hΔ _ fun x hx => ?_
  refine Qsd_supp_near hM hR hme heM hD U hq _ (fun y hy => ?_) hx
  change ((inC hM hR (q := q) y : ℝ) : ℂ) • f y = 0
  have : inC hM hR (q := q) y = 0 := ite_eq_right (by linarith)
  rw [this]
  simp

/-- **`lem:domain-difference`(ii) twice on `Q'^*Eχ_□`**:
`(G_a² - G_{a,□}²)Q'^*Eχ_□ = -(G_aG_aZG_{a,□} + G_aZG_{a,□}G_{a,□})Q'^*Eχ_□`. -/
theorem dd_sq_chi1 (U : Config N (SequenceAverages.N0 S)) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hΔ : IsUnit (CompressedInverse.ckern (piD (S.ef ⁻¹' ΩD)) (DeltaS S.toDomSeq U (Wf S U))))
    (hKT : IsUnit (CompressedInverse.ckern (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U)))) :
    let hq' := inD_of_inDdir S hM hR hD hq
    let Ga := Gaop ΩD U
    let Gq := Gqaop hM hR hme heM hD hq U
    let Z := Zop hM hR hme heM hq' U
    let K : Op := Qsd S U * blockSiteCorner hG S DD * chiq hM hR q
    (Ga * Ga - Gq * Gq) * K = -(Ga * Ga * Z * Gq + Ga * Z * Gq * Gq) * K := by
  intro hq' Ga Gq Z K
  have hd : ∀ F : Fine → Mat, (∀ x, x ∉ cubeD (S := S) hM hR hq' hme heM → F x = 0) →
      (Ga - Gq) F = -(Ga (Z (Gq F))) :=
    fun F hF => dd_scaled hM hR hme heM hD hq U hKT hΔ F hF
  refine LinearMap.ext fun f => ?_
  have hKf : K f = Qsd S U (blockSiteCorner hG S DD (chiq hM hR q f)) := rfl
  have hK : ∀ x, x ∉ cubeD (S := S) hM hR hq' hme heM → K f x = 0 := by
    intro x hx
    rw [hKf]
    refine Qsd_supp_near hM hR hme heM hD U hq _ (fun y hy => ?_) hx
    rw [blockSiteCorner_apply]
    have : WalkLocal.chiC hM hR (q := q) y = 0 := ite_eq_right (by linarith)
    change (if y ∈ BD S DD then piProj hG ((((WalkLocal.chiC hM hR (q := q) y : ℝ) : ℂ) • f y)) else 0) = 0
    rw [this]
    split_ifs
    · simpa using proj_smul hG 0 (0 : Mat)
    · rfl
  have hGK : ∀ x, x ∉ cubeD (S := S) hM hR hq' hme heM → Gq (K f) x = 0 :=
    fun x hx => Gqaop_supp hM hR hme heM hD hq U (K f) hx
  have e : (Ga * Ga - Gq * Gq) (K f) = Ga ((Ga - Gq) (K f)) + (Ga - Gq) (Gq (K f)) := by
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, map_sub]
    abel
  simp only [mul_apply_eq_comp, LinearMap.neg_apply, LinearMap.add_apply]
  rw [show (Ga * Ga - Gq * Gq) (K f) = Ga ((Ga - Gq) (K f)) + (Ga - Gq) (Gq (K f)) from e,
    hd _ hK, hd _ hGK, map_neg]
  abel

/-- **`lem:domain-difference`(ii) on `𝒢_□J`**: `(G_a - G_{a,□})𝒢_□J = -G_aZG_{a,□}𝒢_□J`. -/
theorem dd_gwG (U : Config N (SequenceAverages.N0 S)) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hΔ : IsUnit (CompressedInverse.ckern (piD (S.ef ⁻¹' ΩD)) (DeltaS S.toDomSeq U (Wf S U))))
    (hKT : IsUnit (CompressedInverse.ckern (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U))))
    (J : Form1 N (SequenceAverages.N0 S)) :
    let hq' := inD_of_inDdir S hM hR hD hq
    (Gaop ΩD U - Gqaop hM hR hme heM hD hq U) (gwG hG hM hR hme heM hD U q J) =
      -(Gaop ΩD U (Zop hM hR hme heM hq' U (Gqaop hM hR hme heM hD hq U (gwG hG hM hR hme heM hD U q J)))) := by
  intro hq'
  exact dd_scaled hM hR hme heM hD hq U hKT hΔ _ fun x hx => gwG_supp hG hM hR hme heM hD U hq J hx

end WalkFamilies
end CoreLean

end
