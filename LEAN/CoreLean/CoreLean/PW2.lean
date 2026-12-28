module

public import CoreLean.WalkProdIdx
public import CoreLean.KindsBlockNorm0
public import CoreLean.SBW46
public import CoreLean.WalkEnds0
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `lem:projection-walks`: the six products

BALABAN_CORE.tex, proof of `lem:projection-walks` (l. 10075–10079): the products are formed from the right, `Q'G'`,
`CQ'G'`, `Q'^*CQ'G'`, `P`, then `PD^*_𝐔` and `D_𝐔PD^*_𝐔`, by `lem:walk-expansion-product`(i) (`prod_family`,
`prod_expansion`) with the rate `2^{-(i-1)}δ` at the `i`-th product; the exponents `p'` of the right factors are
`1, 2, -2, -2, 0, -1`, so that `4|p'| log L ≤ 8 log L ≤ 2^{-(i-1)}δR M`. The factors are families on one `𝔔` at the rate
`δ`, the factors of data already as families of sources (`src_in`, `src_out`, `famC_src`).
* `hp_le`, `pw_products`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "F0" => Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

omit [NeZero N] in
/-- `4|p'| log L ≤ δRM` for `|p'| ≤ 2` from `8 log L ≤ δRM`. -/
lemma hp_le {p : ℤ} (hp : |(p : ℝ)| ≤ 2) {d : ℝ} (h8 : 8 * Real.log S.L ≤ d * RM) :
    4 * |(p : ℝ)| * Real.log S.L ≤ d * RM := by
  have hl : 0 ≤ Real.log S.L := Real.log_nonneg (by exact_mod_cast S.Lpos)
  nlinarith [abs_nonneg (p : ℝ)]

/-- **The six products of `lem:projection-walks`.** -/
theorem pw_products {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} (β : ℝ)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {δ : ℝ} (hδ : 0 < δ)
    (hr : ∀ k : ℕ, k ≤ 5 → (S.toContSeq).r1 (1 / 4) (δ / 2 ^ k) ≤ RM ∧ 8 * Real.log S.L ≤ δ / 2 ^ k * RM)
    {BG BQ BC BQs BD BDs : ℝ} {IG IQ IC IQs ID IDs : Type}
    {ωG : IG → RWalk hD RW} {bG : IG → ℝ} {KG : IG → Quad S N → F0 →L[ℂ] F0}
    {ωQ : IQ → RWalk hD RW} {bQ : IQ → ℝ} {KQ : IQ → Quad S N → F0 →L[ℂ] F0}
    {ωC : IC → RWalk hD RW} {bC : IC → ℝ} {KC : IC → Quad S N → F0 →L[ℂ] F0}
    {ωQs : IQs → RWalk hD RW} {bQs : IQs → ℝ} {KQs : IQs → Quad S N → F0 →L[ℂ] F0}
    {ωD : ID → RWalk hD RW} {bD : ID → ℝ} {KD : ID → Quad S N → F0 →L[ℂ] F1}
    {ωDs : IDs → RWalk hD RW} {bDs : IDs → ℝ} {KDs : IDs → Quad S N → F1 →L[ℂ] F0}
    (hG : IsWalkFamily G sourceKind (fieldKind β) 𝔔 BG 1 δ ωG bG KG)
    (hQ : IsWalkFamily G (fieldKind β) sourceKind 𝔔 BQ 1 δ ωQ bQ KQ)
    (hC : IsWalkFamily G sourceKind sourceKind 𝔔 BC (-4) δ ωC bC KC)
    (hQs : IsWalkFamily G sourceKind sourceKind 𝔔 BQs 0 δ ωQs bQs KQs)
    (hDf : IsWalkFamily G (fieldKind β) sourceKind1 𝔔 BD 0 δ ωD bD KD)
    (hDs : IsWalkFamily G (fieldKind1 β) sourceKind 𝔔 BDs 0 δ ωDs bDs KDs) :
    let c := fun k : ℕ => (S.toContSeq).c1 (1 / 4) (δ / 2 ^ k) * countN2 S.L RW
    let CP := c 3 * (S.L : ℝ) ^ 2 * BG * (c 2 * (S.L : ℝ) ^ 2 * BQs * (c 1 * (S.L : ℝ) ^ 2 * BC *
      (c 0 * (S.L : ℝ) * BQ * BG)))
    let CDPD := c 5 * (S.L : ℝ) * BD * (c 4 * CP * BDs)
    (∃ b : ProdIdx ωG (prodW ωQs (prodW ωC (prodW ωQ ωG))) → ℝ,
      IsWalkFamily G sourceKind (fieldKind β) 𝔔 CP (-1) (δ / 2 ^ 4) (prodW ωG (prodW ωQs (prodW ωC (prodW ωQ ωG))))
        b (prodK KG (prodK KQs (prodK KC (prodK KQ KG)))) ∧
      ∀ Φ, Admissible hD RW 𝔔 Set.univ Φ → ∀ (Gop Qop Cop Qsop : F0 →L[ℂ] F0),
        IsWalkExpansion KG Φ Gop → IsWalkExpansion KQ Φ Qop → IsWalkExpansion KC Φ Cop →
        IsWalkExpansion KQs Φ Qsop →
        IsWalkExpansion (prodK (ω := ωG) (ω' := prodW ωQs (prodW ωC (prodW ωQ ωG))) KG
          (prodK KQs (prodK KC (prodK KQ KG)))) Φ (Gop.comp (Qsop.comp (Cop.comp (Qop.comp Gop))))) ∧
    ∃ b : ProdIdx ωD (prodW (prodW ωG (prodW ωQs (prodW ωC (prodW ωQ ωG)))) ωDs) → ℝ,
      IsWalkFamily G (fieldKind1 β) sourceKind1 𝔔 CDPD (-1) (δ / 2 ^ 6)
        (prodW ωD (prodW (prodW ωG (prodW ωQs (prodW ωC (prodW ωQ ωG)))) ωDs)) b
        (prodK KD (prodK (prodK KG (prodK KQs (prodK KC (prodK KQ KG)))) KDs)) ∧
      ∀ Φ, Admissible hD RW 𝔔 Set.univ Φ → ∀ (Gop Qop Cop Qsop : F0 →L[ℂ] F0) (Dop : F0 →L[ℂ] F1)
        (Dsop : F1 →L[ℂ] F0),
        IsWalkExpansion KG Φ Gop → IsWalkExpansion KQ Φ Qop → IsWalkExpansion KC Φ Cop →
        IsWalkExpansion KQs Φ Qsop → IsWalkExpansion KD Φ Dop → IsWalkExpansion KDs Φ Dsop →
        IsWalkExpansion (prodK (ω := ωD) (ω' := prodW (prodW ωG (prodW ωQs (prodW ωC (prodW ωQ ωG)))) ωDs) KD
          (prodK (prodK KG (prodK KQs (prodK KC (prodK KQ KG)))) KDs)) Φ
          (Dop.comp ((Gop.comp (Qsop.comp (Cop.comp (Qop.comp Gop)))).comp Dsop)) := by
  intro c CP CDPD
  have sk := sourceKind_isBlockNorm (N := N) (S := S)
  have sk1 := sourceKind1_isBlockNorm (N := N) (S := S)
  have fk := fieldKind_isBlockNorm (N := N) (S := S) β
  have fk1 := fieldKind1_isBlockNorm (N := N) (S := S) β
  have d1 : δ / 2 ≤ δ := half_le_self hδ.le
  have e : ∀ k : ℕ, δ / 2 ^ (k + 1) = δ / 2 ^ k / 2 := fun k => by rw [pow_succ, div_div]
  have r0 := hr 0 (by norm_num)
  have r1' := hr 1 (by norm_num)
  have r2 := hr 2 (by norm_num)
  have r3 := hr 3 (by norm_num)
  have r4 := hr 4 (by norm_num)
  have r5 := hr 5 (by norm_num)
  have pos : ∀ k : ℕ, 0 < δ / 2 ^ k := fun k => div_pos hδ (by positivity)
  have mr : ∀ k : ℕ, δ / 2 ^ k ≤ δ := fun k => div_le_self hδ.le (one_le_pow₀ (by norm_num))
  simp only [pow_zero, div_one] at r0
  -- step 1: `Q'G'`
  have f1 := prod_family hsep hQ hG sk fk hδ r0.1 (hp_le (by norm_num) r0.2)
  -- step 2: `CQ'G'`
  have f1' := f1.congr_params rfl (show (1 : ℤ) + 1 = 2 by norm_num) (show δ / 2 = δ / 2 ^ 1 by norm_num)
  have f2 := prod_family hsep (hC.mono_rate sourceKind_nonneg (mr 1)) f1' sk sk (pos 1) r1'.1
    (hp_le (by norm_num) r1'.2)
  -- step 3: `Q'^*CQ'G'`
  have f2' := f2.congr_params rfl (show (-4 : ℤ) + 2 = -2 by norm_num) (e 1).symm
  have f3 := prod_family hsep (hQs.mono_rate sourceKind_nonneg (mr 2)) f2' sk sk (pos 2) r2.1
    (hp_le (by norm_num) r2.2)
  -- step 4: `P`
  have f3' := f3.congr_params rfl (show (0 : ℤ) + -2 = -2 by norm_num) (e 2).symm
  have f4 := prod_family hsep (hG.mono_rate sourceKind_nonneg (mr 3)) f3' sk sk (pos 3) r3.1
    (hp_le (by norm_num) r3.2)
  have f4' := f4.congr_params rfl (show (1 : ℤ) + -2 = -1 by norm_num) (e 3).symm
  -- step 5: `PD^*`
  have f5 := prod_family hsep f4' (hDs.mono_rate fk1.nonneg (mr 4)) fk1 sk (pos 4) r4.1
    (hp_le (by norm_num) r4.2)
  have f5' := f5.congr_params rfl (show (-1 : ℤ) + 0 = -1 by norm_num) (e 4).symm
  -- step 6: `DPD^*`
  have f6 := prod_family hsep (hDf.mono_rate fk.nonneg (mr 5)) f5' fk1 fk (pos 5) r5.1
    (hp_le (by norm_num) r5.2)
  have f6' := f6.congr_params rfl (show (0 : ℤ) + -1 = -1 by norm_num) (e 5).symm
  refine ⟨⟨_, f4'.congr_params ?_ rfl rfl, ?_⟩, _, f6'.congr_params ?_ rfl rfl, ?_⟩
  · simp only [CP, c, pow_zero, div_one, pow_one]
    norm_num
    ring
  · intro Φ hΦ Gop Qop Cop Qsop eG eQ eC eQs
    have x1 := prod_expansion hsep hQ hG sk fk sk hδ r0.1 (hp_le (by norm_num) r0.2) Φ Qop Gop hΦ eQ eG
    have x2 := prod_expansion hsep (hC.mono_rate sourceKind_nonneg (mr 1)) f1' sk sk sk (pos 1) r1'.1
      (hp_le (by norm_num) r1'.2) Φ Cop _ hΦ eC x1
    have x3 := prod_expansion hsep (hQs.mono_rate sourceKind_nonneg (mr 2)) f2' sk sk sk (pos 2) r2.1
      (hp_le (by norm_num) r2.2) Φ Qsop _ hΦ eQs x2
    exact prod_expansion hsep (hG.mono_rate sourceKind_nonneg (mr 3)) f3' sk sk fk (pos 3) r3.1
      (hp_le (by norm_num) r3.2) Φ Gop _ hΦ eG x3
  · simp only [CDPD, CP, c, pow_zero, div_one, pow_one]
    norm_num
    ring
  · intro Φ hΦ Gop Qop Cop Qsop Dop Dsop eG eQ eC eQs eD eDs
    have x1 := prod_expansion hsep hQ hG sk fk sk hδ r0.1 (hp_le (by norm_num) r0.2) Φ Qop Gop hΦ eQ eG
    have x2 := prod_expansion hsep (hC.mono_rate sourceKind_nonneg (mr 1)) f1' sk sk sk (pos 1) r1'.1
      (hp_le (by norm_num) r1'.2) Φ Cop _ hΦ eC x1
    have x3 := prod_expansion hsep (hQs.mono_rate sourceKind_nonneg (mr 2)) f2' sk sk sk (pos 2) r2.1
      (hp_le (by norm_num) r2.2) Φ Qsop _ hΦ eQs x2
    have x4 := prod_expansion hsep (hG.mono_rate sourceKind_nonneg (mr 3)) f3' sk sk fk (pos 3) r3.1
      (hp_le (by norm_num) r3.2) Φ Gop _ hΦ eG x3
    have x5 := prod_expansion hsep f4' (hDs.mono_rate fk1.nonneg (mr 4)) fk1 sk fk (pos 4) r4.1
      (hp_le (by norm_num) r4.2) Φ _ Dsop hΦ x4 eDs
    exact prod_expansion hsep (hDf.mono_rate fk.nonneg (mr 5)) f5' fk1 fk sk1 (pos 5) r5.1
      (hp_le (by norm_num) r5.2) Φ Dop _ hΦ eD x5

end WalkFamilies
end CoreLean

end
