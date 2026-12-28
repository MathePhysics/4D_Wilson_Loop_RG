module

public import CoreLean.WalkFamilySum
public import CoreLean.GWG1
public import CoreLean.PW2
public import CoreLean.VW2a

@[expose] public section

/-! # `lem:vertex-walks`(i): the families of `RD^*_𝐔` and of `λ_A = G'RD^*_𝐔A`

BALABAN_CORE.tex, proof of `lem:vertex-walks`(i) (l. 10200–10202). With `R = π₀ - P` (`RsD`) and `Σ_□h_□² = 1`,
`RD^*_𝐔A = π₀D^*_𝐔A - Σ_□𝒮_□PD^*_𝐔A`: the family is the union of `π₀D^*_𝐔h_□²` (the family of `lem:local-units`(ii)
followed by `π₀`, `√N`) and of `-𝒮_□·(PD^*_𝐔)`, the products of the terms (b) (`Sfac_family`, exponent `1`) with the
products of the family of `P` (exponent `-1`) and of `D^*_𝐔h²_□` (`p' = 0`), with `p' = -1`; the exponents add up to
`0`. The family of `λ_A` is the product of that of `G' = G_aπ` (`lem:transposed-walks`(i), followed by `π`), from
sources to fields with their Laplacians with the exponent `1`, and of this one, with `p' = 0`. Where the inputs are
expansions of `D^*_𝐔`, `P`, `Σ_□𝒮_□`, `G_a`, the families are expansions of `πD^* - (Σ𝒮)PD^*` and of `G_aπ` times it.
* `vwRI`, `vwRW`, `vwRK`, `vwLI`, `vwLW`, `vwLK`, `vw_i_products`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM}
  {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "F0" => Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

/-- The indices of the family of `RD^*_𝐔`: those of `π₀D^*_𝐔h²_□` and of `-𝒮_□·PD^*_𝐔h²_□`. -/
abbrev vwRI {ID IP IS : Type} (ωD : ID → RWalk hD RW) (ωP : IP → RWalk hD RW) (ωS : IS → RWalk hD RW) : Type :=
  ID ⊕ ProdIdx ωS (prodW ωP ωD)

/-- The walks of the family of `RD^*_𝐔`. -/
abbrev vwRW {ID IP IS : Type} (ωD : ID → RWalk hD RW) (ωP : IP → RWalk hD RW) (ωS : IS → RWalk hD RW) :
    vwRI ωD ωP ωS → RWalk hD RW :=
  Sum.elim ωD (prodW ωS (prodW ωP ωD))

/-- The terms of the family of `RD^*_𝐔`: `π₀D^*_𝐔h²_□` and `-𝒮_□·PD^*_𝐔h²_□`. -/
abbrev vwRK {ID IP IS : Type} {ωD : ID → RWalk hD RW} {ωP : IP → RWalk hD RW} {ωS : IS → RWalk hD RW}
    (KD : ID → Quad S N → F1 →L[ℂ] F0) (KP : IP → Quad S N → F0 →L[ℂ] F0) (KS : IS → Quad S N → F0 →L[ℂ] F0) :
    vwRI ωD ωP ωS → Quad S N → F1 →L[ℂ] F0 :=
  Sum.elim (fun ι Φ => (piL hG S).comp (KD ι Φ))
    (fun ι Φ => (-ContinuousLinearMap.id ℂ F0).comp (prodK KS (prodK KP KD) ι Φ))

/-- The indices of the family of `λ_A = G_aπ·RD^*_𝐔A`. -/
abbrev vwLI {ID IP IS IG : Type} (ωD : ID → RWalk hD RW) (ωP : IP → RWalk hD RW) (ωS : IS → RWalk hD RW)
    (ωG : IG → RWalk hD RW) : Type :=
  ProdIdx ωG (vwRW ωD ωP ωS)

/-- The walks of the family of `λ_A`. -/
abbrev vwLW {ID IP IS IG : Type} (ωD : ID → RWalk hD RW) (ωP : IP → RWalk hD RW) (ωS : IS → RWalk hD RW)
    (ωG : IG → RWalk hD RW) : vwLI ωD ωP ωS ωG → RWalk hD RW :=
  prodW ωG (vwRW ωD ωP ωS)

/-- The terms of the family of `λ_A`: `G_{a,ι}π` times the terms of `RD^*_𝐔`. -/
abbrev vwLK {ID IP IS IG : Type} {ωD : ID → RWalk hD RW} {ωP : IP → RWalk hD RW} {ωS : IS → RWalk hD RW}
    {ωG : IG → RWalk hD RW} (KD : ID → Quad S N → F1 →L[ℂ] F0) (KP : IP → Quad S N → F0 →L[ℂ] F0)
    (KS : IS → Quad S N → F0 →L[ℂ] F0) (KG : IG → Quad S N → F0 →L[ℂ] F0) :
    vwLI ωD ωP ωS ωG → Quad S N → F1 →L[ℂ] F0 :=
  prodK (fun ι Φ => (KG ι Φ).comp (piL hG S)) (vwRK hG (ωD := ωD) (ωP := ωP) (ωS := ωS) KD KP KS)

/-- **The families of `lem:vertex-walks`(i).** -/
theorem vw_i_products {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} (β : ℝ)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {δ : ℝ} (hδ : 0 < δ)
    (hr : ∀ k : ℕ, k ≤ 2 → (S.toContSeq).r1 (1 / 4) (δ / 2 ^ k) ≤ RM ∧ 8 * Real.log S.L ≤ δ / 2 ^ k * RM)
    {BD BP BS BG : ℝ} {ID IP IS IG : Type}
    {ωD : ID → RWalk hD RW} {bD : ID → ℝ} {KD : ID → Quad S N → F1 →L[ℂ] F0}
    {ωP : IP → RWalk hD RW} {bP : IP → ℝ} {KP : IP → Quad S N → F0 →L[ℂ] F0}
    {ωS : IS → RWalk hD RW} {bS : IS → ℝ} {KS : IS → Quad S N → F0 →L[ℂ] F0}
    {ωG : IG → RWalk hD RW} {bG : IG → ℝ} {KG : IG → Quad S N → F0 →L[ℂ] F0}
    (hDf : IsWalkFamily G (fieldKind1 β) sourceKind 𝔔 BD 0 δ ωD bD KD)
    (hPf : IsWalkFamily G sourceKind (fieldKind β) 𝔔 BP (-1) δ ωP bP KP)
    (hSf : IsWalkFamily G (fieldKind β) sourceKind 𝔔 BS 1 δ ωS bS KS)
    (hGf : IsWalkFamily G sourceKind (fieldLapKind β) 𝔔 BG 1 δ ωG bG KG) :
    let c := fun k : ℕ => (S.toContSeq).c1 (1 / 4) (δ / 2 ^ k) * countN2 S.L RW
    let CR := Real.sqrt N * BD + 1 * (c 1 * (S.L : ℝ) * BS * (c 0 * BP * BD))
    let CL := c 2 * (Real.sqrt N * BG) * CR
    (∃ b : vwRI ωD ωP ωS → ℝ,
      IsWalkFamily G (fieldKind1 β) sourceKind 𝔔 CR 0 (δ / 4) (vwRW ωD ωP ωS) b (vwRK hG (ωD := ωD) (ωP := ωP) (ωS := ωS) KD KP KS) ∧
      ∀ Φ, Admissible hD RW 𝔔 Set.univ Φ → ∀ (Dop : F1 →L[ℂ] F0) (Pop Sop : F0 →L[ℂ] F0),
        IsWalkExpansion KD Φ Dop → IsWalkExpansion KP Φ Pop → IsWalkExpansion KS Φ Sop →
        IsWalkExpansion (vwRK hG (ωD := ωD) (ωP := ωP) (ωS := ωS) KD KP KS) Φ ((piL hG S).comp Dop +
          (-ContinuousLinearMap.id ℂ F0).comp (Sop.comp (Pop.comp Dop)))) ∧
    ∃ b : vwLI ωD ωP ωS ωG → ℝ,
      IsWalkFamily G (fieldKind1 β) (fieldLapKind β) 𝔔 CL 1 (δ / 8) (vwLW ωD ωP ωS ωG) b (vwLK hG (ωD := ωD) (ωP := ωP) (ωS := ωS) (ωG := ωG) KD KP KS KG) ∧
      ∀ Φ, Admissible hD RW 𝔔 Set.univ Φ → ∀ (Dop : F1 →L[ℂ] F0) (Pop Sop Gop : F0 →L[ℂ] F0),
        IsWalkExpansion KD Φ Dop → IsWalkExpansion KP Φ Pop → IsWalkExpansion KS Φ Sop →
        IsWalkExpansion KG Φ Gop →
        IsWalkExpansion (vwLK hG (ωD := ωD) (ωP := ωP) (ωS := ωS) (ωG := ωG) KD KP KS KG) Φ ((Gop.comp (piL hG S)).comp ((piL hG S).comp Dop +
          (-ContinuousLinearMap.id ℂ F0).comp (Sop.comp (Pop.comp Dop)))) := by
  intro c CR CL
  have sk := sourceKind_isBlockNorm (N := N) (S := S)
  have fk := fieldKind_isBlockNorm (N := N) (S := S) β
  have fk1 := fieldKind1_isBlockNorm (N := N) (S := S) β
  have flk := fieldLapKind_isBlockNorm (N := N) (S := S) β
  have r0 := hr 0 (by norm_num)
  have r1' := hr 1 (by norm_num)
  have r2 := hr 2 (by norm_num)
  simp only [pow_zero, div_one, pow_one] at r0 r1'
  have e4 : δ / 2 ^ 2 = δ / 4 := by norm_num
  rw [e4] at r2
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hδ4 : 0 < δ / 4 := by positivity
  -- `PD^*`
  have f1 := prod_family hsep hPf hDf fk1 sk hδ r0.1 (hp_le (by norm_num) r0.2)
  have f1' := f1.congr_params rfl (show (-1 : ℤ) + 0 = -1 by norm_num) rfl
  -- `𝒮·PD^*`
  have hSf' := hSf.mono_rate fk.nonneg (half_le_self hδ.le)
  have f2 := prod_family hsep hSf' f1' fk1 fk hδ2 r1'.1 (hp_le (by norm_num) r1'.2)
  have f2' := f2.congr_params rfl (show (1 : ℤ) + -1 = 0 by norm_num) (show δ / 2 / 2 = δ / 4 by ring)
  -- `-𝒮·PD^*`
  have hneg_blk : ∀ U (g : F0) y, (sourceKind (N := N) (S := S)).blk U ((-ContinuousLinearMap.id ℂ F0) g) y ≤
      1 * (sourceKind (N := N) (S := S)).blk U g y := fun U g y => by
    have e : (-ContinuousLinearMap.id ℂ F0) g = (-1 : ℂ) • g := by
      simp
    rw [e, sk.smul]
    simp
  have hneg_act : ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.complexified) →
      ∀ g : F0, (-ContinuousLinearMap.id ℂ F0) ((sourceKind (N := N) (S := S)).act u g) =
        (sourceKind (N := N) (S := S)).act u ((-ContinuousLinearMap.id ℂ F0) g) := fun u _ g => by
    funext x
    show -(Ad (u x) (g x)) = Ad (u x) (-(g x))
    simp [Ad]
  have f2n := f2'.comp_left (-ContinuousLinearMap.id ℂ F0) zero_le_one hneg_blk sk.nonneg hneg_act
  -- `π₀D^*h²`
  have f0 := (hDf.comp_left (piL hG S) (Real.sqrt_nonneg _) (pi_blk hG) sk.nonneg (pi_act hG)).mono_rate
    fk1.nonneg (show δ / 4 ≤ δ by linarith)
  -- `RD^*`
  have fRD := (f0.sum f2n).congr_params rfl rfl rfl
  -- `λ = G_aπ·RD^*`
  have fGp := (hGf.comp_right (piL hG S) (Real.sqrt_nonneg _) (pi_blk hG) (pi_rest hG) (pi_act hG)).mono_rate
    sk.nonneg (show δ / 4 ≤ δ by linarith)
  have f3 := prod_family hsep fGp fRD fk1 sk hδ4 r2.1 (hp_le (by norm_num) r2.2)
  have f3' := f3.congr_params rfl (show (1 : ℤ) + 0 = 1 by norm_num) (show δ / 4 / 2 = δ / 8 by ring)
  refine ⟨⟨_, fRD.congr_params ?_ rfl rfl, fun Φ hΦ Dop Pop Sop xD xP xS => ?_⟩,
    _, f3'.congr_params ?_ rfl rfl, fun Φ hΦ Dop Pop Sop Gop xD xP xS xG => ?_⟩
  · simp only [CR, c, pow_zero, div_one, pow_one, Int.natAbs_zero, Int.natAbs_neg, Int.natAbs_one]
    ring
  · have x1 := prod_expansion hsep hPf hDf fk1 sk fk hδ r0.1 (hp_le (by norm_num) r0.2) Φ Pop Dop hΦ xP xD
    have x2 := prod_expansion hsep hSf' f1' fk1 fk sk hδ2 r1'.1 (hp_le (by norm_num) r1'.2) Φ Sop (Pop.comp Dop)
      hΦ xS x1
    exact (xD.comp_left (piL hG S)).sum (x2.comp_left (-ContinuousLinearMap.id ℂ F0))
  · simp only [CL, CR, c, pow_zero, div_one, pow_one, Int.natAbs_zero, Int.natAbs_neg, Int.natAbs_one]
    rw [show δ / 2 ^ 2 = δ / 4 by norm_num]
    ring
  · have x1 := prod_expansion hsep hPf hDf fk1 sk fk hδ r0.1 (hp_le (by norm_num) r0.2) Φ Pop Dop hΦ xP xD
    have x2 := prod_expansion hsep hSf' f1' fk1 fk sk hδ2 r1'.1 (hp_le (by norm_num) r1'.2) Φ Sop (Pop.comp Dop)
      hΦ xS x1
    have xRD := (xD.comp_left (piL hG S)).sum (x2.comp_left (-ContinuousLinearMap.id ℂ F0))
    exact prod_expansion hsep fGp fRD fk1 sk flk hδ4 r2.1 (hp_le (by norm_num) r2.2) Φ (Gop.comp (piL hG S)) _
      hΦ (xG.comp_right (piL hG S)) xRD

end WalkFamilies
end CoreLean

end
