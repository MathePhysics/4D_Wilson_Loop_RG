module

public import CoreLean.US12a

@[expose] public section

/-! # `lem:unit-second-entry`, US12b: the family of `𝒫 = I - D_𝐔λ`

BALABAN_CORE.tex, proof of `lem:unit-second-entry`, "The projection `𝒫`": `𝒫 = Σ_□𝒮_□ - Σ_□D_𝐔h²_□λ`, with
`𝒮_□A = h²_□A` (`Sfac1_family`, `Σ_□h²_□ = 1` on the torus), the terms `D_𝐔h²_□` of `lem:local-units`(ii) and the
family of `λ` of `lem:vertex-walks`(i), is a family fields to sources with the exponent `1` (`pcal_family`).
* `sfac1_sum`, `pcal_perS`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators

open scoped Classical

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "DD" => S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))

omit [NeZero N] in
/-- **`Σ_□h²_□A = A`** on the torus. -/
lemma sfac1_sum (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))) (A : F1) :
    ∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}, hmul1L (h2D hD q.1) A = A := by
  funext μ x
  rw [Finset.sum_apply, Finset.sum_apply]
  simp only [hmul1L_apply, h2D, ← Finset.sum_smul]
  rw [← Complex.ofReal_sum, hWDir_sum_D hD (Set.mem_univ _), Complex.ofReal_one, one_smul]

/-- **The family of `𝒫`** on one sequence. -/
theorem pcal_perS {G : GaugeGroup N} (hG : G.LieInput) {hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))}
    {RW : ℕ} (β : ℝ) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {δ : ℝ} (hδ : 0 < δ)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ RM) (hlog : 8 * Real.log S.L ≤ δ * RM)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {P : Quad S N → Prop}
    (hP : ∀ Φ, P Φ → Admissible hD RW 𝔔 Set.univ Φ) {BD BL : ℝ} {ID IL : Type}
    {ωD : ID → RWalk hD RW} {bD : ID → ℝ} {KD : ID → Quad S N → (Fine → Mat) →L[ℂ] F1}
    {ωL : IL → RWalk hD RW} {bL : IL → ℝ} {KL : IL → Quad S N → F1 →L[ℂ] (Fine → Mat)}
    (hDf : IsWalkFamily G (fieldKind β) sourceKind1 𝔔 BD 0 δ ωD bD KD)
    (eD : ∀ Φ, P Φ → IsWalkExpansion KD Φ (LinearMap.toContinuousLinearMap (D0L (PairConcrete.aC S) Φ.U)))
    (hLf : IsWalkFamily G (fieldKind1 β) (fieldLapKind β) 𝔔 BL 1 δ ωL bL KL)
    (eL : ∀ Φ, P Φ → IsWalkExpansion KL Φ (LinearMap.toContinuousLinearMap (lamD hG DD Φ))) :
    FamE hD RW G 𝔔 (fieldKind1 β) sourceKind1 (1 + (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) * countN2 S.L RW * BD * BL)
      1 (δ / 2) P (Sum.elim (walkZ hD RW) (prodW ωD ωL))
      (Sum.elim (fun (q : DCube hD) (_ : Quad S N) => hmul1L (h2D hD q.1))
        (fun (x : ProdIdx ωD ωL) (Φ : Quad S N) => -((KD x.1.1 Φ).comp (KL x.1.2 Φ))))
      (fun Φ => LinearMap.toContinuousLinearMap (pcalD hG DD Φ)) := by
  have hSf := Sfac1_family hD RW (G := G) 𝔔 β (by positivity : (0 : ℝ) ≤ δ / 2) (walkZ hD RW) (fun _ => rfl)
  obtain ⟨b, hK, hx⟩ := pcal_family β hsep hδ hr1 hlog hDf hLf hSf
  refine ⟨b, hK, fun Φ hΦ => ?_⟩
  have hS : IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) (_ : Quad S N) =>
      hmul1L (h2D hD q.1)) Φ (ContinuousLinearMap.id ℂ F1) := fun A => by
    have h := hasSum_fintype (fun q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} =>
      hmul1L (h2D hD q.1) A)
    rw [sfac1_sum hD A] at h
    exact h
  have h := hx Φ (hP Φ hΦ) _ _ _ hS (eD Φ hΦ) (eL Φ hΦ)
  refine IsWalkExpansion.of_eq h (ContinuousLinearMap.ext fun A => ?_)
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    LinearMap.coe_toContinuousLinearMap']
  rfl

end WalkFamilies
end CoreLean

end
