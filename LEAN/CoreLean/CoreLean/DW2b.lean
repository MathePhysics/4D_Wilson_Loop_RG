import CoreLean.DW2a

/-! # `lem:divergence-walks`: the three families and their union

BALABAN_CORE.tex, proof of `lem:divergence-walks`, "the families" (l. 10101–10103). From families on one `𝔔` at a
rate `δ` of `G` (sources to fields, exponent `1`), of `D_𝐔PD^*_𝐔` (fields to sources, exponent `-1`), and of the units
`𝒰_□` (sources in divergence form to fields, exponent `1`) and `𝒱_□` (to sources, exponent `0`): the products
`W_ω𝒱_□` (`p' = 0`, rate `δ/2`), `𝒫_ι𝒰_□` (`p' = 1`, exponent `0`, rate `δ/2`) and `W_ω𝒫_ι𝒰_□` (`p' = 0`, rate `δ/4`)
by `lem:walk-expansion-product`(i) (`prod_family`, `prod_expansion`; the inputs in divergence form have a block norm,
`divKind_isBlockNorm`), and the union of `𝒰_□`, `W_ω𝒱_□`, `W_ω𝒫_ι𝒰_□` with the exponent `1`, the rate `δ/4` and the
sum of the three constants; where the four families are expansions of `G`, `D_𝐔PD^*_𝐔`, `Σ_□𝒰_□`, `Σ_□𝒱_□`, the
union is an expansion of `Σ𝒰 + GΣ𝒱 + G D_𝐔PD^*_𝐔Σ𝒰`.
* `dw_products`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))} {RW : ℕ}

local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "E3" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
  Form1 N (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

/-- **The three families of `lem:divergence-walks` and their union.** -/
theorem dw_products {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} (β : ℝ)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {δ : ℝ} (hδ : 0 < δ)
    (hr : ∀ k : ℕ, k ≤ 1 → (S.toContSeq).r1 (1 / 4) (δ / 2 ^ k) ≤ RM ∧ 8 * Real.log S.L ≤ δ / 2 ^ k * RM)
    {BG BP BU : ℝ} {IG IP IU IV : Type}
    {ωG : IG → RWalk hD RW} {bG : IG → ℝ} {KG : IG → Quad S N → F1 →L[ℂ] F1}
    {ωP : IP → RWalk hD RW} {bP : IP → ℝ} {KP : IP → Quad S N → F1 →L[ℂ] F1}
    {ωU : IU → RWalk hD RW} {bU : IU → ℝ} {KU : IU → Quad S N → E3 →L[ℂ] F1}
    {ωV : IV → RWalk hD RW} {bV : IV → ℝ} {KV : IV → Quad S N → E3 →L[ℂ] F1}
    (hG : IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 BG 1 δ ωG bG KG)
    (hP : IsWalkFamily G (fieldKind1 β) sourceKind1 𝔔 BP (-1) δ ωP bP KP)
    (hU : IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 BU 1 δ ωU bU KU)
    (hV : IsWalkFamily G (divKind β) sourceKind1 𝔔 BU 0 δ ωV bV KV) :
    let c := fun k : ℕ => (S.toContSeq).c1 (1 / 4) (δ / 2 ^ k) * countN2 S.L RW
    let CG := BU + (c 0 * BG * BU + c 1 * BG * (c 0 * (S.L : ℝ) * BP * BU))
    ∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad S N → E3 →L[ℂ] F1),
      IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 CG 1 (δ / 4) ω b K ∧
      ∀ Φ, Admissible hD RW 𝔔 Set.univ Φ → ∀ (Gop Pop : F1 →L[ℂ] F1) (Uop Vop : E3 →L[ℂ] F1),
        IsWalkExpansion KG Φ Gop → IsWalkExpansion KP Φ Pop → IsWalkExpansion KU Φ Uop →
        IsWalkExpansion KV Φ Vop →
        IsWalkExpansion K Φ (Uop + (Gop.comp Vop + Gop.comp (Pop.comp Uop))) := by
  intro c CG
  have dk := divKind_isBlockNorm (N := N) (S := S) β
  have sk1 := sourceKind1_isBlockNorm (N := N) (S := S)
  have fk1 := fieldKind1_isBlockNorm (N := N) (S := S) β
  have r0 := hr 0 (by norm_num)
  have r1' := hr 1 (by norm_num)
  simp only [pow_zero, div_one, pow_one] at r0 r1'
  have hδ2 : 0 < δ / 2 := half_pos hδ
  -- `W_ω𝒱_□`
  have f1 := prod_family hsep hG hV dk sk1 hδ r0.1 (hp_le (by norm_num) r0.2)
  -- `𝒫_ι𝒰_□`
  have f2 := prod_family hsep hP hU dk fk1 hδ r0.1 (hp_le (by norm_num) r0.2)
  have f2' := f2.congr_params rfl (show (-1 : ℤ) + 1 = 0 by norm_num) rfl
  -- `W_ω𝒫_ι𝒰_□`
  have f3 := prod_family hsep (hG.mono_rate sk1.nonneg (half_le_self hδ.le)) f2' dk sk1 hδ2 r1'.1
    (hp_le (by norm_num) r1'.2)
  have e4 : δ / 2 / 2 = δ / 4 := by ring
  have f1' := (f1.mono_rate dk.nonneg (show δ / 4 ≤ δ / 2 by linarith)).congr_params rfl
    (show (1 : ℤ) + 0 = 1 by norm_num) rfl
  have f3' := f3.congr_params rfl (show (1 : ℤ) + 0 = 1 by norm_num) e4
  have hU' := hU.mono_rate dk.nonneg (show δ / 4 ≤ δ by linarith)
  refine ⟨_, _, _, _, (hU'.sum (f1'.sum f3')).congr_params ?_ rfl rfl, ?_⟩
  · simp only [CG, c, pow_zero, div_one, pow_one, Int.natAbs_zero, Int.natAbs_one]
    ring
  · intro Φ hΦ Gop Pop Uop Vop hxG hxP hxU hxV
    have x1 := prod_expansion hsep hG hV dk sk1 fk1 hδ r0.1 (hp_le (by norm_num) r0.2) Φ Gop Vop hΦ hxG hxV
    have x2 := prod_expansion hsep hP hU dk fk1 sk1 hδ r0.1 (hp_le (by norm_num) r0.2) Φ Pop Uop hΦ hxP hxU
    have x3 := prod_expansion hsep (hG.mono_rate sk1.nonneg (half_le_self hδ.le)) f2' dk sk1 fk1 hδ2 r1'.1
      (hp_le (by norm_num) r1'.2) Φ Gop (Pop.comp Uop) hΦ hxG x2
    exact hxU.sum (x1.sum x3)

end WalkFamilies
end CoreLean

end
