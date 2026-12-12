import CoreLean.US11d

/-! # `lem:unit-second-entry`, US11e: families ending with the radius `0`

The terms `𝒯^{(1)}_κ` of the transpose of `H₁` end with a term of the family of `𝔰 ↦ G₁f_𝔰`, whose walks end with a
cube of the radius `0` (the walks of `lem:divergence-walks` do, and the products of `lem:walk-expansion-product`(i) end
with the cubes of their right factors, `RWalk.compose_last`); the bound of the second entry at the last cube
(`family_hwb`) needs this radius. `FamXL` records it, with the product (`FamX.prodL`) and the union (`FamXL.add`), and
`use_i_last` is `use_i_famx` with the family of `𝔰 ↦ (G₁ - G)f_𝔰` ending with the radius `0`.
* `FamXL`, `FamXL.toFamX`, `FamX.prodL`, `FamXL.add`, `FamXL.mono_rate`, `FamXL.congr`, `use_i_last`. -/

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


/-- **A family with its expansions whose walks end with a cube of the radius `0`.** -/
def FamXL (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))) (RW : ℕ) (G : GaugeGroup N)
    (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] (κ₁ : ObjKind (N := N) (S := S) E₁)
    (κ₂ : ObjKind (N := N) (S := S) E₂) (B : ℝ) (p : ℤ) (δ : ℝ) (P : Quad S N → Prop)
    (A : Quad S N → E₁ →L[ℂ] E₂) : Prop :=
  ∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad S N → E₁ →L[ℂ] E₂),
    IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K ∧ (∀ i, (ω i).last.2 = 0) ∧ ∀ Φ, P Φ → IsWalkExpansion K Φ (A Φ)

section FamL

variable {hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))} {RW : ℕ}
  {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {P : Quad S N → Prop}
  {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
  {κ₁ : ObjKind (N := N) (S := S) E₁} {κ₂ : ObjKind (N := N) (S := S) E₂} {κ₃ : ObjKind (N := N) (S := S) E₃}

theorem FamXL.toFamX {B : ℝ} {p : ℤ} {δ : ℝ} {A : Quad S N → E₁ →L[ℂ] E₂}
    (h : FamXL hD RW G 𝔔 κ₁ κ₂ B p δ P A) : FamX hD RW G 𝔔 κ₁ κ₂ B p δ P A := by
  obtain ⟨I, ω, b, K, hK, -, hA⟩ := h
  exact ⟨I, ω, b, K, hK, hA⟩

/-- **The product** of a family and a family ending with the radius `0` ends with the radius `0`. -/
theorem FamX.prodL [FiniteDimensional ℂ E₃] (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {B B' : ℝ} {p p' : ℤ}
    {δ : ℝ} {A : Quad S N → E₂ →L[ℂ] E₃} {A' : Quad S N → E₁ →L[ℂ] E₂}
    (h : FamX hD RW G 𝔔 κ₂ κ₃ B p δ P A) (h' : FamXL hD RW G 𝔔 κ₁ κ₂ B' p' δ P A')
    (hκ₁ : κ₁.IsBlockNorm) (hκ₂ : κ₂.IsBlockNorm) (hκ₃ : κ₃.IsBlockNorm) (hδ : 0 < δ)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hp' : 4 * |(p' : ℝ)| * Real.log S.L ≤ δ * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hP : ∀ Φ, P Φ → Admissible hD RW 𝔔 Set.univ Φ) :
    FamXL hD RW G 𝔔 κ₁ κ₃ ((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ p'.natAbs * countN2 S.L RW * B * B')
      (p + p') (δ / 2) P (fun Φ => (A Φ).comp (A' Φ)) := by
  obtain ⟨I, ω, b, K, hK, hA⟩ := h
  obtain ⟨I', ω', b', K', hK', hl', hA'⟩ := h'
  exact ⟨_, _, _, _, prod_family hsep hK hK' hκ₁ hκ₂ hδ hr1 hp',
    fun x => by rw [RWalk.compose_last]; exact hl' _, fun Φ hΦ =>
    prod_expansion hsep hK hK' hκ₁ hκ₂ hκ₃ hδ hr1 hp' Φ (A Φ) (A' Φ) (hP Φ hΦ) (hA Φ hΦ) (hA' Φ hΦ)⟩

/-- **The union** of two families ending with the radius `0`. -/
theorem FamXL.add {B₁ B₂ : ℝ} {p : ℤ} {δ : ℝ} {A₁ A₂ : Quad S N → E₁ →L[ℂ] E₂}
    (h₁ : FamXL hD RW G 𝔔 κ₁ κ₂ B₁ p δ P A₁) (h₂ : FamXL hD RW G 𝔔 κ₁ κ₂ B₂ p δ P A₂) :
    FamXL hD RW G 𝔔 κ₁ κ₂ (B₁ + B₂) p δ P (fun Φ => A₁ Φ + A₂ Φ) := by
  obtain ⟨I, ω, b, K, hK, hl, hA⟩ := h₁
  obtain ⟨I', ω', b', K', hK', hl', hA'⟩ := h₂
  exact ⟨_, _, _, _, hK.sum hK', fun i => by rcases i with i | i; exacts [hl i, hl' i],
    fun Φ hΦ => (hA Φ hΦ).sum (hA' Φ hΦ)⟩

theorem FamXL.mono_rate {B : ℝ} {p : ℤ} {δ δ' : ℝ} {A : Quad S N → E₁ →L[ℂ] E₂}
    (h : FamXL hD RW G 𝔔 κ₁ κ₂ B p δ P A) (hκ₁ : ∀ U f y, 0 ≤ κ₁.blk U f y) (hδ : δ' ≤ δ) :
    FamXL hD RW G 𝔔 κ₁ κ₂ B p δ' P A := by
  obtain ⟨I, ω, b, K, hK, hl, hA⟩ := h
  exact ⟨_, _, _, _, hK.mono_rate hκ₁ hδ, hl, hA⟩

theorem FamXL.congr {B B' : ℝ} {p p' : ℤ} {δ δ' : ℝ} {A A' : Quad S N → E₁ →L[ℂ] E₂}
    (h : FamXL hD RW G 𝔔 κ₁ κ₂ B p δ P A) (hB : B = B') (hp : p = p') (hδ : δ = δ')
    (hA : ∀ Φ, P Φ → A Φ = A' Φ) : FamXL hD RW G 𝔔 κ₁ κ₂ B' p' δ' P A' := by
  obtain ⟨I, ω, b, K, hK, hl, hA0⟩ := h
  subst hB hp hδ
  exact ⟨_, _, _, _, hK, hl, fun Φ hΦ => hA Φ hΦ ▸ hA0 Φ hΦ⟩

end FamL

section Fam

variable {hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))} {RW : ℕ}
  {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {P : Quad S N → Prop}

local notation "DD" => S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))

/-- **`use_i_famx` with the last radii**: as `use_i_famx`, with the family of `𝔰 ↦ Gf_𝔰` and that of
`𝔰 ↦ (G₁ - G)f_𝔰` ending with cubes of the radius `0`.

**`lem:unit-second-entry`(i) for families with their expansions**: from the families of `GΔ'_π` (`ℛ`, `p = 0`),
`G𝒫^T` (`p = 1`), `Δ^{(2)}` on sources (`p = -2`), `𝒫` (`p = 1`), `G` and `𝔰 ↦ Gf_𝔰` (`p = 1`), all at the rate `δ`,
and the invertibility of the kernel of `Δ_𝖺` at the quadruples of `P`: if `c₁(½, δ/8)N''θ₁ ≤ ½`, the operator
`Δ_𝖺 - Δ'_π - Δ^{(2)}_π` is invertible there, and there are families of `G₁ - G` and of `𝔰 ↦ (G₁ - G)f_𝔰` with the
exponent `1`, the rate `δ/16` and the constants `c₁(¼, δ/8)LN''·2θ₁·B`. -/
theorem use_i_last (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (β : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hr : ∀ k : ℕ, k ≤ 3 → (S.toContSeq).r1 (1 / 4) (δ / 2 ^ k) ≤ RM ∧ (S.toContSeq).r1 (1 / 2) (δ / 2 ^ k) ≤ RM ∧
      8 * Real.log S.L ≤ δ / 2 ^ k * RM)
    (hP : ∀ Φ, P Φ → Admissible hD RW 𝔔 Set.univ Φ)
    (hK : ∀ Φ, P Φ → IsUnit (ckern (piF1 hG DD) (DeltaAD S hG (fun _ => True) logM Φ.U 1 DD (aC_ne S))))
    {θR BGP BD2 BP BG BF : ℝ}
    (hRf : FamX hD RW G 𝔔 (fieldKind1 β) (fieldKind1 β) θR 0 δ P
      (fun Φ => LinearMap.toContinuousLinearMap (gvD hG Φ ∘ₗ deltaPiD hG DD Φ)))
    (hGP : FamX hD RW G 𝔔 sourceKind1 (fieldKind1 β) BGP 1 δ P
      (fun Φ => LinearMap.toContinuousLinearMap (gvD hG Φ ∘ₗ pcalTD hG DD Φ)))
    (hD2 : FamX hD RW G 𝔔 sourceKind1 sourceKind1 BD2 (-2) δ P
      (fun Φ => LinearMap.toContinuousLinearMap (delta2D hG DD Φ)))
    (hPc : FamX hD RW G 𝔔 (fieldKind1 β) sourceKind1 BP 1 δ P
      (fun Φ => LinearMap.toContinuousLinearMap (pcalD hG DD Φ)))
    (hGf : FamX hD RW G 𝔔 sourceKind1 (fieldKind1 β) BG 1 δ P (fun Φ => LinearMap.toContinuousLinearMap (gvD hG Φ)))
    (hFf : FamXL hD RW G 𝔔 (divKind β) (fieldKind1 β) BF 1 δ P
      (fun Φ => LinearMap.toContinuousLinearMap (gvD hG Φ ∘ₗ fSource Φ.U))) :
    let c := fun (α : ℝ) (k : ℕ) => (S.toContSeq).c1 α (δ / 2 ^ k)
    let θ₁ := θR + c (1 / 4) 1 * S.L * countN2 S.L RW * ((c (1 / 4) 0 * S.L ^ 2 * countN2 S.L RW * BGP * BD2) * BP)
    c (1 / 2) 3 * countN2 S.L RW * θ₁ ≤ 1 / 2 →
    (∀ Φ, P Φ → IsUnit (ckern (piF1 hG DD) (DeltaAD S hG (fun _ => True) logM Φ.U 1 DD (aC_ne S) -
      deltaPiD hG DD Φ - pcalTD hG DD Φ ∘ₗ delta2D hG DD Φ ∘ₗ pcalD hG DD Φ))) ∧
    FamX hD RW G 𝔔 sourceKind1 (fieldKind1 β) (c (1 / 4) 3 * S.L * countN2 S.L RW * (2 * θ₁) * BG) 1 (δ / 16) P
      (fun Φ => LinearMap.toContinuousLinearMap (g1D hG DD Φ - gvD hG Φ)) ∧
    FamXL hD RW G 𝔔 (divKind β) (fieldKind1 β) (c (1 / 4) 3 * S.L * countN2 S.L RW * (2 * θ₁) * BF) 1 (δ / 16) P
      (fun Φ => LinearMap.toContinuousLinearMap ((g1D hG DD Φ - gvD hG Φ) ∘ₗ fSource Φ.U)) := by
  intro c θ₁ hθ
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
    (A' := fun Φ => LinearMap.toContinuousLinearMap (gvD hG Φ ∘ₗ dPert hG DD Φ)) fun Φ _ => by
      refine ContinuousLinearMap.ext fun A => ?_
      simp only [add_apply, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
        LinearMap.comp_apply, dPert, LinearMap.add_apply, map_add]
  -- the series
  have hδ4 : 0 < δ / 4 := by positivity
  obtain ⟨hunit, fS⟩ := FamX.series h28 hsep fk1 fR hδ4
    (by rw [show δ / 4 / 2 = δ / 8 by ring]; exact r3.2.1)
    (by rw [show δ / 4 / 2 = δ / 8 by ring]; simpa only [c, e8] using hθ) hP
  -- the products with `G` and `𝔰 ↦ Gf_𝔰`
  have hδ8 : 0 < δ / 8 := by positivity
  have hp1' : 4 * |((1 : ℤ) : ℝ)| * Real.log S.L ≤ δ / 8 * RM := by
    simp only [Int.cast_one, abs_one, mul_one]
    linarith [r3.2.2]
  have fO := (fS.congr rfl rfl (show δ / 4 / 2 = δ / 8 by ring) fun _ _ => rfl).prod hsep
    (hGf.mono_rate sk1.nonneg (by linarith : δ / 8 ≤ δ)) sk1 fk1 fk1 hδ8 r3.1 hp1' hP
  have fO' := (fS.congr rfl rfl (show δ / 4 / 2 = δ / 8 by ring) fun _ _ => rfl).prodL hsep
    (hFf.mono_rate dk.nonneg (by linarith : δ / 8 ≤ δ)) dk fk1 fk1 hδ8 r3.1 hp1' hP
  -- the identity
  have key : ∀ Φ, P Φ →
      IsUnit (ckern (piF1 hG DD) (DeltaAD S hG (fun _ => True) logM Φ.U 1 DD (aC_ne S) -
        deltaPiD hG DD Φ - pcalTD hG DD Φ ∘ₗ delta2D hG DD Φ ∘ₗ pcalD hG DD Φ)) ∧
      g1D hG DD Φ - gvD hG Φ = ((Ring.inverse (ContinuousLinearMap.id ℂ F1 -
        LinearMap.toContinuousLinearMap (gvD hG Φ ∘ₗ dPert hG DD Φ)) - ContinuousLinearMap.id ℂ F1 : F1 →L[ℂ] F1) :
          F1 →ₗ[ℂ] F1) * gvD hG Φ := fun Φ hΦ => by
    obtain ⟨u, hu⟩ := hunit Φ hΦ
    set X := ContinuousLinearMap.id ℂ F1 - LinearMap.toContinuousLinearMap (gvD hG Φ ∘ₗ dPert hG DD Φ)
    have hinv : Ring.inverse X = ((u⁻¹ : (F1 →L[ℂ] F1)ˣ) : F1 →L[ℂ] F1) := by
      rw [← hu, Ring.inverse_unit]
    have h1 : X.comp (Ring.inverse X) = ContinuousLinearMap.id ℂ F1 := by
      rw [hinv, ← hu]
      exact u.mul_inv
    have h2 : (Ring.inverse X).comp X = ContinuousLinearMap.id ℂ F1 := by
      rw [hinv, ← hu]
      exact u.inv_mul
    obtain ⟨hU, hg⟩ := g1_eq hG DD Φ (hK Φ hΦ) (Ring.inverse X) h1 h2
    refine ⟨hU, ?_⟩
    rw [hg]
    refine LinearMap.ext fun A => ?_
    change (Ring.inverse X) (gvD hG Φ A) - gvD hG Φ A =
      (Ring.inverse X - ContinuousLinearMap.id ℂ F1) (gvD hG Φ A)
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply]
  refine ⟨fun Φ hΦ => (key Φ hΦ).1, ?_, ?_⟩
  · refine fO.congr (by simp only [c, θ₁, e8, Int.natAbs_one, pow_one, pow_zero, div_one]) (by norm_num)
      (show δ / 8 / 2 = δ / 16 by ring) fun Φ hΦ => ?_
    rw [(key Φ hΦ).2]
    rfl
  · refine fO'.congr (by simp only [c, θ₁, e8, Int.natAbs_one, pow_one, pow_zero, div_one]) (by norm_num)
      (show δ / 8 / 2 = δ / 16 by ring) fun Φ hΦ => ?_
    rw [(key Φ hΦ).2]
    rfl

end Fam

end WalkFamilies
end CoreLean

end
