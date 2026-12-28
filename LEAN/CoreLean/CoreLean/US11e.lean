module

public import CoreLean.US5a

@[expose] public section

/-! # `lem:unit-second-entry`, US11e: families ending with the radius `0`

The terms `𝒯^{(1)}_κ` of the transpose of `H₁` end with a term of the family of `𝔰 ↦ G₁f_𝔰`, whose walks end with a
cube of the radius `0` (the walks of `lem:divergence-walks` do, and the products of `lem:walk-expansion-product`(i) end
with the cubes of their right factors, `RWalk.compose_last`); the bound of the second entry at the last cube
(`family_hwb`) needs this radius. `use_i_last` is `use_i_famx` with the family of `𝔰 ↦ (G₁ - G)f_𝔰` ending with the
radius `0`.
* `use_i_last`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SFBounds
  CompressedInverse PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "E3" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

section FamL

variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}
  {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {P : Quad S N → Prop}
  {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
  {κ₁ : ObjKind (N := N) (S := S) E₁} {κ₂ : ObjKind (N := N) (S := S) E₂} {κ₃ : ObjKind (N := N) (S := S) E₃}

end FamL

section Fam

variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}
  {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {P : Quad S N → Prop}

local notation "DD" => S.ef ⁻¹' ΩD

/-- **`use_i_famx` with the last radii**: as `use_i_famx`, with the family of `𝔰 ↦ Gf_𝔰` and that of
`𝔰 ↦ (G₁ - G)f_𝔰` ending with cubes of the radius `0`.

**`lem:unit-second-entry`(i) for families with their expansions**: from the families of `GΔ'_π` (`ℛ`, `p = 0`),
operators `A_{G𝒫}` (`p = 1`) and `A_𝒫` (`p = 1`) with `A_{G𝒫}Δ^{(2)}A_𝒫 = G𝒫^TΔ^{(2)}𝒫`, `Δ^{(2)}` on sources (`p = -2`), `G` and `𝔰 ↦ Gf_𝔰` (`p = 1`), all at the rate `δ`,
and the invertibility of the kernel of `Δ_𝖺` at the quadruples of `P`: if `c₁(½, δ/8)N''θ₁ ≤ ½`, the operator
`Δ_𝖺 - Δ'_π - Δ^{(2)}_π` is invertible there, and there are families of `G₁ - G` and of `𝔰 ↦ (G₁ - G)f_𝔰` with the
exponent `1`, the rate `δ/16` and the constants `c₁(¼, δ/8)LN''·2θ₁·B`. -/
theorem use_i_last (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (β : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hr : ∀ k : ℕ, k ≤ 3 → (S.toContSeq).r1 (1 / 4) (δ / 2 ^ k) ≤ RM ∧ (S.toContSeq).r1 (1 / 2) (δ / 2 ^ k) ≤ RM ∧
      8 * Real.log S.L ≤ δ / 2 ^ k * RM)
    (hP : ∀ Φ, P Φ → Admissible hD RW 𝔔 Set.univ Φ)
    (hK : ∀ Φ, P Φ → IsUnit (ckern (piF1 hG DD) (DeltaAD S hG (fun _ => True) logM Φ.U 1 DD (aC_ne S))))
    {θR BGP BD2 BP BG BF : ℝ} {Rop Agp Apc : Quad S N → F1 →L[ℂ] F1}
    {IRf : Type} {ωRf : IRf → RWalk hD RW} {KRf : IRf → Quad S N → _}
    (hRf : FamE hD RW G 𝔔 (fieldKind1 β) (fieldKind1 β) θR 0 δ P ωRf KRf
      (fun Φ => Rop Φ))
    (hRop : ∀ Φ, P Φ → ∀ A, piF1 hG DD A = A → Rop Φ A = gvD hG ΩD Φ (deltaPiD hG DD Φ A))
    {IGP : Type} {ωGP : IGP → RWalk hD RW} {KGP : IGP → Quad S N → _}
    (hGP : FamE hD RW G 𝔔 sourceKind1 (fieldKind1 β) BGP 1 δ P ωGP KGP
      (fun Φ => Agp Φ))
    {ID2 : Type} {ωD2 : ID2 → RWalk hD RW} {KD2 : ID2 → Quad S N → _}
    (hD2 : FamE hD RW G 𝔔 sourceKind1 sourceKind1 BD2 (-2) δ P ωD2 KD2
      (fun Φ => LinearMap.toContinuousLinearMap (delta2D hG DD Φ)))
    {IPc : Type} {ωPc : IPc → RWalk hD RW} {KPc : IPc → Quad S N → _}
    (hPc : FamE hD RW G 𝔔 (fieldKind1 β) sourceKind1 BP 1 δ P ωPc KPc
      (fun Φ => Apc Φ))
    (hprod : ∀ Φ, P Φ → ∀ A, Agp Φ (delta2D hG DD Φ (Apc Φ A)) =
      gvD hG ΩD Φ (pcalTD hG DD Φ (delta2D hG DD Φ (pcalD hG DD Φ A))))
    {IGf : Type} {ωGf : IGf → RWalk hD RW} {KGf : IGf → Quad S N → _}
    (hGf : FamE hD RW G 𝔔 sourceKind1 (fieldKind1 β) BG 1 δ P ωGf KGf (fun Φ => LinearMap.toContinuousLinearMap (gvD hG ΩD Φ)))
    {IFf : Type} {ωFf : IFf → RWalk hD RW} {KFf : IFf → Quad S N → _}
    (hFf : FamE hD RW G 𝔔 (divKind β) (fieldKind1 β) BF 1 δ P ωFf KFf
      (fun Φ => LinearMap.toContinuousLinearMap (gvD hG ΩD Φ ∘ₗ fSource Φ.U)))
    (hFl : ∀ i, (ωFf i).last.2 = 0) :
    let c := fun (α : ℝ) (k : ℕ) => (S.toContSeq).c1 α (δ / 2 ^ k)
    let θ₁ := θR + c (1 / 4) 1 * S.L * countN2 S.L RW * ((c (1 / 4) 0 * S.L ^ 2 * countN2 S.L RW * BGP * BD2) * BP)
    -- the families: `ℛ^{(1)} = ℛ ∪ G𝒫^TΔ^{(2)}𝒫`, its chains, their products with `G` and `𝔰 ↦ Gf_𝔰`
    let ωR1 := Sum.elim ωRf (prodW (prodW ωGP ωD2) ωPc)
    let KR1 := Sum.elim KRf (prodK (ω := prodW ωGP ωD2) (ω' := ωPc) (prodK (ω := ωGP) (ω' := ωD2) KGP KD2) KPc)
    c (1 / 2) 3 * countN2 S.L RW * θ₁ ≤ 1 / 2 →
    (∀ Φ, P Φ → IsUnit (ckern (piF1 hG DD) (DeltaAD S hG (fun _ => True) logM Φ.U 1 DD (aC_ne S) -
      deltaPiD hG DD Φ - pcalTD hG DD Φ ∘ₗ delta2D hG DD Φ ∘ₗ pcalD hG DD Φ))) ∧
    FamE hD RW G 𝔔 sourceKind1 (fieldKind1 β) (c (1 / 4) 3 * S.L * countN2 S.L RW * (2 * θ₁) * BG) 1 (δ / 16) P
      (prodW (serW ωR1) ωGf) (prodK (ω := serW ωR1) (ω' := ωGf) (serK (ω := ωR1) KR1) KGf)
      (fun Φ => LinearMap.toContinuousLinearMap (g1D hG DD Φ - gvD hG ΩD Φ)) ∧
    FamE hD RW G 𝔔 (divKind β) (fieldKind1 β) (c (1 / 4) 3 * S.L * countN2 S.L RW * (2 * θ₁) * BF) 1 (δ / 16) P
      (prodW (serW ωR1) ωFf) (prodK (ω := serW ωR1) (ω' := ωFf) (serK (ω := ωR1) KR1) KFf)
      (fun Φ => LinearMap.toContinuousLinearMap ((g1D hG DD Φ - gvD hG ΩD Φ) ∘ₗ fSource Φ.U)) ∧
    ∀ i, (prodW (serW ωR1) ωFf i).last.2 = 0 := by
  intro c θ₁ ωR1 KR1 hθ
  have sk1 := sourceKind1_isBlockNorm (N := N) (S := S)
  have fk1 := fieldKind1_isBlockNorm (N := N) (S := S) β
  have dk := divKind_isBlockNorm (N := N) (S := S) β
  have r0 := hr 0 (by norm_num)
  have r1 := hr 1 (by norm_num)
  have r2 := hr 2 (by norm_num)
  have r3 := hr 3 (by norm_num)
  simp only [pow_zero, div_one] at r0
  have e2 : δ / 2 ^ 1 = δ / 2 := by norm_num
  have e4 : δ / 2 ^ 2 = δ / 4 := by norm_num
  have e8 : δ / 2 ^ 3 = δ / 8 := by norm_num
  rw [e2] at r1
  rw [e4] at r2
  rw [e8] at r3
  -- `G𝒫^TΔ^{(2)}`
  have hp2 : 4 * |((-2 : ℤ) : ℝ)| * Real.log S.L ≤ δ * RM := by
    have : |((-2 : ℤ) : ℝ)| = 2 := by norm_num
    rw [this]
    linarith [r0.2.2]
  have f1 := hGP.prod hsep hD2 sk1 sk1 fk1 hδ r0.1 hp2 hP
  -- `G𝒫^TΔ^{(2)}𝒫`
  have hδ2 : 0 < δ / 2 := by positivity
  have hp1 : 4 * |((1 : ℤ) : ℝ)| * Real.log S.L ≤ δ / 2 * RM := by
    simp only [Int.cast_one, abs_one, mul_one]
    linarith [r1.2.2]
  have f2 := (f1.prod hsep (hPc.mono_rate fk1.nonneg (half_le_self hδ.le)) fk1 sk1 fk1 hδ2 r1.1 hp1 hP).congr
    (show _ = c (1 / 4) 1 * S.L * countN2 S.L RW * ((c (1 / 4) 0 * S.L ^ 2 * countN2 S.L RW * BGP * BD2) * BP) by
      simp only [c, e2, pow_zero, div_one, Int.natAbs_one, pow_one]
      ring)
    (show (1 : ℤ) + -2 + 1 = 0 by norm_num) (show δ / 2 / 2 = δ / 4 by ring) fun _ _ => rfl
  -- `ℛ^{(1)} = ℛ ∪ G𝒫^TΔ^{(2)}𝒫`
  have fR := ((hRf.mono_rate fk1.nonneg (by linarith : δ / 4 ≤ δ)).add f2).congr rfl rfl rfl
    (A' := fun Φ => Rop Φ + (Agp Φ).comp ((LinearMap.toContinuousLinearMap (delta2D hG DD Φ)).comp (Apc Φ)))
    fun Φ _ => rfl
  have hR1 : ∀ Φ, P Φ → ∀ A, piF1 hG DD A = A →
      (Rop Φ + (Agp Φ).comp ((LinearMap.toContinuousLinearMap (delta2D hG DD Φ)).comp (Apc Φ))) A =
        gvD hG ΩD Φ (dPert hG DD Φ A) := fun Φ hΦ A hA =>
    (congrArg₂ (· + ·) (hRop Φ hΦ A hA) (hprod Φ hΦ A)).trans (map_add (gvD hG ΩD Φ) _ _).symm
  -- the series
  have hδ4 : 0 < δ / 4 := by positivity
  obtain ⟨hunit, fS⟩ := FamE.series h28 hsep fk1 fR hδ4
    (by rw [show δ / 4 / 2 = δ / 8 by ring]; exact r3.2.1)
    (by rw [show δ / 4 / 2 = δ / 8 by ring]; simpa only [c, e8] using hθ) hP
  -- the products with `G` and `𝔰 ↦ Gf_𝔰`
  have hδ8 : 0 < δ / 8 := by positivity
  have hp1' : 4 * |((1 : ℤ) : ℝ)| * Real.log S.L ≤ δ / 8 * RM := by
    simp only [Int.cast_one, abs_one, mul_one]
    linarith [r3.2.2]
  have fO := (fS.congr rfl rfl (show δ / 4 / 2 = δ / 8 by ring) fun _ _ => rfl).prod hsep
    (hGf.mono_rate sk1.nonneg (by linarith : δ / 8 ≤ δ)) sk1 fk1 fk1 hδ8 r3.1 hp1' hP
  have fO' := (fS.congr rfl rfl (show δ / 4 / 2 = δ / 8 by ring) fun _ _ => rfl).prod hsep
    (hFf.mono_rate dk.nonneg (by linarith : δ / 8 ≤ δ)) dk fk1 fk1 hδ8 r3.1 hp1' hP
  -- the identity
  have key : ∀ Φ, P Φ →
      IsUnit (ckern (piF1 hG DD) (DeltaAD S hG (fun _ => True) logM Φ.U 1 DD (aC_ne S) -
        deltaPiD hG DD Φ - pcalTD hG DD Φ ∘ₗ delta2D hG DD Φ ∘ₗ pcalD hG DD Φ)) ∧
      g1D hG DD Φ - gvD hG ΩD Φ = ((Ring.inverse (ContinuousLinearMap.id ℂ F1 -
        (Rop Φ + (Agp Φ).comp ((LinearMap.toContinuousLinearMap (delta2D hG DD Φ)).comp (Apc Φ)))) -
          ContinuousLinearMap.id ℂ F1 : F1 →L[ℂ] F1) :
          F1 →ₗ[ℂ] F1) * gvD hG ΩD Φ := fun Φ hΦ => by
    obtain ⟨u, hu⟩ := hunit Φ hΦ
    set X := ContinuousLinearMap.id ℂ F1 -
      (Rop Φ + (Agp Φ).comp ((LinearMap.toContinuousLinearMap (delta2D hG DD Φ)).comp (Apc Φ)))
    have hinv : Ring.inverse X = ((u⁻¹ : (F1 →L[ℂ] F1)ˣ) : F1 →L[ℂ] F1) := by
      rw [← hu, Ring.inverse_unit]
    have h1 : X.comp (Ring.inverse X) = ContinuousLinearMap.id ℂ F1 := by
      rw [hinv, ← hu]
      exact u.mul_inv
    have h2 : (Ring.inverse X).comp X = ContinuousLinearMap.id ℂ F1 := by
      rw [hinv, ← hu]
      exact u.inv_mul
    obtain ⟨hU, hg⟩ := g1_eq hG DD Φ (hK Φ hΦ) _ (Ring.inverse X) (hR1 Φ hΦ) h1 h2
    refine ⟨hU, ?_⟩
    rw [hg]
    refine LinearMap.ext fun A => ?_
    change (Ring.inverse X) (gvD hG ΩD Φ A) - gvD hG ΩD Φ A =
      (Ring.inverse X - ContinuousLinearMap.id ℂ F1) (gvD hG ΩD Φ A)
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply]
  refine ⟨fun Φ hΦ => (key Φ hΦ).1, ?_, ?_⟩
  · refine fO.congr (by simp only [c, θ₁, e8, Int.natAbs_one, pow_one, pow_zero, div_one]) (by norm_num)
      (show δ / 8 / 2 = δ / 16 by ring) fun Φ hΦ => ?_
    rw [(key Φ hΦ).2]
    rfl
  · refine ⟨fO'.congr (by simp only [c, θ₁, e8, Int.natAbs_one, pow_one, pow_zero, div_one]) (by norm_num)
      (show δ / 8 / 2 = δ / 16 by ring) fun Φ hΦ => ?_, fun x => by rw [RWalk.compose_last]; exact hFl _⟩
    rw [(key Φ hΦ).2]
    rfl

end Fam

end WalkFamilies
end CoreLean

end
