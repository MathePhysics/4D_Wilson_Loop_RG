module

public import CoreLean.GD18

@[expose] public section

/-! # `lem:g-walks`: the family of `Σ_□ D_κ gwTerms 𝒢_□`, one direction

BALABAN_CORE.tex, proof of `lem:g-walks` (l. 9966–9984): summed over the cubes of `𝒟`, `D_κ gwTerms 𝒢_□` is the sum of
the products (G4)–(G12) with their signs (`gwTerms_DG_sum`, from `gwTerms_DG`; `C P_𝐁 = C` turns `C ρ₁` into `C P_𝐁 ρ₁`).
The families `gwt1`–`gwt9` all have the exponent `0`; at the common rate `δ/8` their union, with the signs, is a family
from `1`-forms to sources whose sum is `Σ_□ D_κ gwTerms 𝒢_□` at the configurations of `P` (`gw_dir_family`).
* `gwTerms_DG_sum`, `gw_dir_family`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SmallFieldDecay CompressedInverse WalkIdentities
open scoped Classical

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]
variable (G : GaugeGroup N) (hG : G.LieInput) (RW : ℕ) (cw : ℝ) (κ : Fin 4)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "CL" => (Fine → Mat) →L[ℂ] (Fine → Mat)
local notation "DD" => S.ef ⁻¹' ΩD
local notation "cl" => LinearMap.toContinuousLinearMap
local notation "RY" Y => restCLM S N (⋃ y ∈ Y, (blockOf y : Set (Site (SequenceAverages.N0 S))))
set_option quotPrecheck false in
local notation "QD" => {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}
local notation "QW" => Qw (hM := hM) (hR := hR) (N := N) G cw


/-- **`Σ_□ D_κ gwTerms 𝒢_□` as the signed sum of the products (G4)–(G12)**, at links and transports in `G^c` with
`Δ'_𝖺(𝐔)` invertible. -/
theorem gwTerms_DG_sum (hM3 : 3 ≤ S.mM) (hL4 : 4 ≤ S.L) (Φ : Quad S N) (hUc : ∀ μ x, Φ.U μ x ∈ G.complexified)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S Φ.U y x ∈ G.complexified)
    (hΔ : IsUnit (CompressedInverse.ckern (piD (S.ef ⁻¹' ΩD)) (DeltaS S.toDomSeq Φ.U (Wf S Φ.U)))) :
    ∑ q : QD, (cl (DdL true Φ.U κ * gwTerms hG hM hR hme heM hD Φ.U q.2)).comp (cl (gwG hG hM hR hme heM hD Φ.U q.1)) =
      -(∑ q : QD, ((cl (DdL true Φ.U κ * (piF0 hG Set.univ * Gaop ΩD Φ.U))).comp ((cl (gwZP hme heM hD q.2 Φ.U)).comp ((cl (blockSiteInverse hG S DD Φ.U)).comp ((RY (YinC q.1)).comp (cl (Qd S Φ.U * (piF0 hG Set.univ * Gaop ΩD Φ.U))))))).comp (cl (gwG hG hM hR hme heM hD Φ.U q.1))) +
        (∑ q : QD, ((cl (gwA hme heM hD hG κ Φ.U q.2)).comp ((cl (blockSiteInverse hG S DD Φ.U)).comp (((PB S N).comp (cl (gwRho1 hG hM hR hme heM hD Φ.U q.1))).comp (cl (Qd S Φ.U * (piF0 hG Set.univ * Gaop ΩD Φ.U)))))).comp (cl (gwG hG hM hR hme heM hD Φ.U q.1))) +
        (∑ q : QD, ((cl (gwA hme heM hD hG κ Φ.U q.2)).comp ((cl (blockSiteInverse hG S DD Φ.U)).comp ((RY {y : Bp S | WalkLocal.chiC hM hR (q := q.1) y.1 ≠ 0}).comp ((cl (Qd S Φ.U * (piF0 hG Set.univ * Gaop ΩD Φ.U))).comp ((cl (Gaop ΩD Φ.U)).comp ((cl (gwZR hme heM hD hG q.2 Φ.U)).comp (cl (Qd S Φ.U * (piF0 hG Set.univ * Gaop ΩD Φ.U))))))))).comp (cl (gwG hG hM hR hme heM hD Φ.U q.1))) +
        (∑ q : QD, ((cl (gwA hme heM hD hG κ Φ.U q.2)).comp ((cl (blockSiteInverse hG S DD Φ.U)).comp ((RY {y : Bp S | WalkLocal.chiC hM hR (q := q.1) y.1 ≠ 0}).comp ((cl (Qd S Φ.U * (piF0 hG Set.univ * Gaop ΩD Φ.U))).comp ((cl (gwZR2 hme heM hD hG q.2 Φ.U)).comp (cl (Qd S Φ.U * (piF0 hG Set.univ * Gaop ΩD Φ.U)))))))).comp (cl (gwG hG hM hR hme heM hD Φ.U q.1))) -
        (∑ q : QD, ((cl (gwA hme heM hD hG κ Φ.U q.2)).comp ((RY (YinC q.1)).comp ((cl (blockSiteInverse hG S DD Φ.U)).comp ((RY {y : Bp S | WalkLocal.chiC hM hR (q := q.1) y.1 = 0}).comp ((cl (Qd S Φ.U * (piF0 hG Set.univ * Gaop ΩD Φ.U))).comp ((cl (piF0 hG Set.univ * Gaop ΩD Φ.U)).comp ((cl (gwQ1E hme heM hD hG Φ.U q.1)).comp (cl (Qd S Φ.U * (piF0 hG Set.univ * Gaop ΩD Φ.U)))))))))).comp (cl (gwG hG hM hR hme heM hD Φ.U q.1))) -
        (∑ q : QD, (cl (gwB hme heM hD hG κ Φ.U q.2)).comp ((cl (piF0 hG Set.univ * Gaop ΩD Φ.U)).comp (cl (gwZU hme heM hD hG q.2 Φ.U)))) +
        (∑ q : QD, ((cl (DdL true Φ.U κ * (piF0 hG Set.univ * Gaop ΩD Φ.U) * Qsd S Φ.U)).comp ((RY (YoutC q.1)).comp ((cl (blockSiteInverse hG S DD Φ.U)).comp ((ContinuousLinearMap.id ℂ (Fine → Mat)).comp ((cl (Qd S Φ.U * (piF0 hG Set.univ * Gaop ΩD Φ.U))).comp ((RY (YhG q.1)).comp (RY (YhG q.1)))))))).comp (cl (gwG hG hM hR hme heM hD Φ.U q.1))) +
        (∑ q : QD, ((cl (DdL true Φ.U κ * (piF0 hG Set.univ * Gaop ΩD Φ.U) * Qsd S Φ.U)).comp ((RY (YinC q.1)).comp ((cl (blockSiteInverse hG S DD Φ.U)).comp ((RY (YoutC q.1)).comp ((cl (Qd S Φ.U * (piF0 hG Set.univ * Gaop ΩD Φ.U))).comp ((RY (YhG q.1)).comp (RY (YhG q.1)))))))).comp (cl (gwG hG hM hR hme heM hD Φ.U q.1))) -
        (∑ q : QD, cl (gwT5 hme heM hD hG κ Φ.U q.2)) := by
  have hCPB : ∀ X Y : CL, (cl (blockSiteInverse hG S DD Φ.U)).comp (((PB S N).comp X).comp Y) =
      (cl (blockSiteInverse hG S DD Φ.U)).comp (X.comp Y) := fun X Y => by
    ext f x
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, LinearMap.coe_toContinuousLinearMap']
    rw [Cinv_PB]
  rw [Finset.sum_congr rfl fun q _ => gwTerms_DG hme heM hD hM3 hL4 hG Φ.U hUc hWS hΔ q.2 κ]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, hCPB]

/-- The indices of the family of the `κ`-th difference (`gw_dir_family`): those of the nine products and the cubes. -/
abbrev DirIdx {IDk IC IW IGa IPG IE : Type} (ωDk : IDk → RWalk hD RW) (ωZP : QD → RWalk hD RW) (ωC : IC → RWalk hD RW)
    (ωW : IW → RWalk hD RW) (ωGG ωA ωRho : QD → RWalk hD RW) (ωGa : IGa → RWalk hD RW) (ωZR ωZR2 : QD → RWalk hD RW)
    (ωPG : IPG → RWalk hD RW) (ωQ1 ωB ωZU : QD → RWalk hD RW) (ωE : IE → RWalk hD RW) (ωI ωT : QD → RWalk hD RW) : Type :=
  ((((((((s1Idx ωDk ωZP ωC ωW ωGG ⊕ s2Idx ωA ωC ωRho ωW ωGG) ⊕ s3aIdx ωA ωC ωW ωGa ωZR ωW ωGG) ⊕
    s3bIdx ωA ωC ωW ωZR2 ωW ωGG) ⊕ s4Idx ωA ωC ωW ωPG ωQ1 ωW ωGG) ⊕ s5Idx ωB ωPG ωZU) ⊕ s6Idx ωE ωC ωW ωI ωGG) ⊕
    s6Idx ωE ωC ωW ωI ωGG) ⊕ QD)

/-- **The walks of the family of the `κ`-th difference.** -/
abbrev dirW {IDk IC IW IGa IPG IE : Type} (ωDk : IDk → RWalk hD RW) (ωZP : QD → RWalk hD RW) (ωC : IC → RWalk hD RW)
    (ωW : IW → RWalk hD RW) (ωGG ωA ωRho : QD → RWalk hD RW) (ωGa : IGa → RWalk hD RW) (ωZR ωZR2 : QD → RWalk hD RW)
    (ωPG : IPG → RWalk hD RW) (ωQ1 ωB ωZU : QD → RWalk hD RW) (ωE : IE → RWalk hD RW) (ωI ωT : QD → RWalk hD RW) :
    DirIdx hD RW ωDk ωZP ωC ωW ωGG ωA ωRho ωGa ωZR ωZR2 ωPG ωQ1 ωB ωZU ωE ωI ωT → RWalk hD RW :=
  Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim
    (s1W ωDk ωZP ωC ωW ωGG) (s2W ωA ωC ωRho ωW ωGG)) (s3aW ωA ωC ωW ωGa ωZR ωW ωGG))
    (s3bW ωA ωC ωW ωZR2 ωW ωGG)) (s4W ωA ωC ωW ωPG ωQ1 ωW ωGG)) (s5W ωB ωPG ωZU)) (s6W ωE ωC ωW ωI ωGG))
    (s6W ωE ωC ωW ωI ωGG)) ωT

/-- **The terms of the family of the `κ`-th difference.** -/
abbrev dirK {IDk IC IW IGa IPG IE : Type} {ωDk : IDk → RWalk hD RW} {ωZP : QD → RWalk hD RW} {ωC : IC → RWalk hD RW}
    {ωW : IW → RWalk hD RW} {ωGG ωA ωRho : QD → RWalk hD RW} {ωGa : IGa → RWalk hD RW} {ωZR ωZR2 : QD → RWalk hD RW}
    {ωPG : IPG → RWalk hD RW} {ωQ1 ωB ωZU : QD → RWalk hD RW} {ωE : IE → RWalk hD RW} {ωI ωT : QD → RWalk hD RW}
    (Yh : Cube S hM hR → Set (Bp S)) (KDk : IDk → Quad S N → CL) (KC : IC → Quad S N → CL) (KW : IW → Quad S N → CL)
    (KGa : IGa → Quad S N → CL) (KPG : IPG → Quad S N → CL) (KE : IE → Quad S N → CL) :
    DirIdx hD RW ωDk ωZP ωC ωW ωGG ωA ωRho ωGa ωZR ωZR2 ωPG ωQ1 ωB ωZU ωE ωI ωT → Quad S N → Forms →L[ℂ] (Fine → Mat) :=
  Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim
    (fun ι Φ => -s1K (fun q => YinC q.1) KDk (fun q Φ => oneCubeT (hD := hD) (fun q hq U => gwZP hme heM hD hq U) q.1 Φ) KC KW (fun q Φ => oneCubeG hD (fun q _ U => gwG hG hM hR hme heM hD U q) q.1 Φ) ι Φ)
    (s2K (fun q Φ => oneCubeT (hD := hD) (fun q hq U => gwA hme heM hD hG κ U hq) q.1 Φ) KC (fun q Φ => (PB S N).comp (oneCubeT (hD := hD) (fun q _ U => gwRho1 hG hM hR hme heM hD U q) q.1 Φ)) KW (fun q Φ => oneCubeG hD (fun q _ U => gwG hG hM hR hme heM hD U q) q.1 Φ)))
    (s3aK (fun q => {y : Bp S | WalkLocal.chiC hM hR (q := q.1) y.1 ≠ 0}) (fun q Φ => oneCubeT (hD := hD) (fun q hq U => gwA hme heM hD hG κ U hq) q.1 Φ) KC KW KGa (fun q Φ => oneCubeT (hD := hD) (fun q hq U => gwZR hme heM hD hG hq U) q.1 Φ) KW (fun q Φ => oneCubeG hD (fun q _ U => gwG hG hM hR hme heM hD U q) q.1 Φ)))
    (s3bK (fun q => {y : Bp S | WalkLocal.chiC hM hR (q := q.1) y.1 ≠ 0}) (fun q Φ => oneCubeT (hD := hD) (fun q hq U => gwA hme heM hD hG κ U hq) q.1 Φ) KC KW (fun q Φ => oneCubeT (hD := hD) (fun q hq U => gwZR2 hme heM hD hG hq U) q.1 Φ) KW (fun q Φ => oneCubeG hD (fun q _ U => gwG hG hM hR hme heM hD U q) q.1 Φ)))
    (fun ι Φ => -s4K (fun q => YinC q.1) (fun q => {y : Bp S | WalkLocal.chiC hM hR (q := q.1) y.1 = 0}) (fun q Φ => oneCubeT (hD := hD) (fun q hq U => gwA hme heM hD hG κ U hq) q.1 Φ) KC KW KPG (fun q Φ => oneCubeT (hD := hD) (fun q _ U => gwQ1E hme heM hD hG U q) q.1 Φ) KW (fun q Φ => oneCubeG hD (fun q _ U => gwG hG hM hR hme heM hD U q) q.1 Φ) ι Φ))
    (fun ι Φ => -s5K (fun q Φ => oneCubeT (hD := hD) (fun q hq U => gwB hme heM hD hG κ U hq) q.1 Φ) KPG (fun q Φ => oneCubeG hD (fun q hq U => gwZU hme heM hD hG hq U) q.1 Φ) ι Φ))
    (s6K (fun q => some (YoutC q.1)) (fun _ => none) (fun q => YhG q.1) KE KC KW (fun q Φ => oneCubeG hD (fun q _ _ => ((restCLM S N (⋃ y ∈ Yh q, (blockOf y : Set Fine))) :
      (Fine → Mat) →ₗ[ℂ] (Fine → Mat))) q.1 Φ) (fun q Φ => oneCubeG hD (fun q _ U => gwG hG hM hR hme heM hD U q) q.1 Φ)))
    (s6K (fun q => some (YinC q.1)) (fun q => some (YoutC q.1)) (fun q => YhG q.1) KE KC KW (fun q Φ => oneCubeG hD (fun q _ _ => ((restCLM S N (⋃ y ∈ Yh q, (blockOf y : Set Fine))) :
      (Fine → Mat) →ₗ[ℂ] (Fine → Mat))) q.1 Φ) (fun q Φ => oneCubeG hD (fun q _ U => gwG hG hM hR hme heM hD U q) q.1 Φ)))
    (fun ι Φ => -(fun q Φ => oneCubeG hD (fun q hq U => gwT5 hme heM hD hG κ U hq) q.1 Φ) ι Φ)

/-- **(G4)–(G12) of one direction**: a family from `1`-forms to sources with the exponent `0` and the rate `δ/8`, an
expansion of `Σ_□ D_κ gwTerms 𝒢_□` at the configurations of `P`. -/
theorem gw_dir_family (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {δ : ℝ} (hδ : 0 < δ)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlog : 4 * 8 * Real.log S.L ≤ δ / 4 * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr2 : (S.toContSeq).r1 (1 / 4) (δ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr4 : (S.toContSeq).r1 (1 / 4) (δ / 4) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {P : Quad S N → Prop} (hP : ∀ Φ, P Φ → Admissible hD RW (QW) Set.univ Φ)
    (hM3 : 3 ≤ S.mM) (hL4 : 4 ≤ S.L)
    (hPg : ∀ Φ, P Φ → (∀ μ x, Φ.U μ x ∈ G.complexified) ∧
      (∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S Φ.U y x ∈ G.complexified) ∧
      IsUnit (CompressedInverse.ckern (piD (S.ef ⁻¹' ΩD)) (DeltaS S.toDomSeq Φ.U (Wf S Φ.U))))
    {IDk : Type} {ωDk : IDk → RWalk hD RW} {bDk : IDk → ℝ} {KDk : IDk → Quad S N → CL} {BDk : ℝ}
    (hDk : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BDk (1) δ ωDk bDk KDk)
    (hxDk : ∀ Φ, P Φ → IsWalkExpansion KDk Φ (cl (DdL true Φ.U κ * (piF0 hG Set.univ * Gaop ΩD Φ.U))))
    {ωZP : QD → RWalk hD RW} {bZP : QD → ℝ} {BZP : ℝ}
    (hZP : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BZP (0) δ ωZP bZP
      (fun q Φ => oneCubeT (hD := hD) (fun q hq U => gwZP hme heM hD hq U) q.1 Φ))
    {IC : Type} {ωC : IC → RWalk hD RW} {bC : IC → ℝ} {KC : IC → Quad S N → CL} {BC : ℝ}
    (hC : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BC (-4) δ ωC bC KC)
    (hxC : ∀ Φ, P Φ → IsWalkExpansion KC Φ (cl (blockSiteInverse hG S DD Φ.U)))
    {IW : Type} {ωW : IW → RWalk hD RW} {bW : IW → ℝ} {KW : IW → Quad S N → CL} {BW : ℝ}
    (hW : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BW (2) δ ωW bW KW)
    (hxW : ∀ Φ, P Φ → IsWalkExpansion KW Φ (cl (Qd S Φ.U * (piF0 hG Set.univ * Gaop ΩD Φ.U))))
    {ωGG : QD → RWalk hD RW} {bGG : QD → ℝ} {BGG : ℝ}
    (hGG : IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind (QW) BGG (1) δ ωGG bGG
      (fun q Φ => oneCubeG hD (fun q _ U => gwG hG hM hR hme heM hD U q) q.1 Φ))
    {ωA : QD → RWalk hD RW} {bA : QD → ℝ} {BA : ℝ}
    (hA : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BA (1) δ ωA bA
      (fun q Φ => oneCubeT (hD := hD) (fun q hq U => gwA hme heM hD hG κ U hq) q.1 Φ))
    {ωRho : QD → RWalk hD RW} {bRho : QD → ℝ} {BRho : ℝ}
    (hRho : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BRho (0) δ ωRho bRho
      (fun q Φ => (PB S N).comp (oneCubeT (hD := hD) (fun q _ U => gwRho1 hG hM hR hme heM hD U q) q.1 Φ)))
    {IGa : Type} {ωGa : IGa → RWalk hD RW} {bGa : IGa → ℝ} {KGa : IGa → Quad S N → CL} {BGa : ℝ}
    (hGa : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BGa (2) δ ωGa bGa KGa)
    (hxGa : ∀ Φ, P Φ → IsWalkExpansion KGa Φ (cl (Gaop ΩD Φ.U)))
    {ωZR : QD → RWalk hD RW} {bZR : QD → ℝ} {BZR : ℝ}
    (hZR : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BZR (-4) δ ωZR bZR
      (fun q Φ => oneCubeT (hD := hD) (fun q hq U => gwZR hme heM hD hG hq U) q.1 Φ))
    {ωZR2 : QD → RWalk hD RW} {bZR2 : QD → ℝ} {BZR2 : ℝ}
    (hZR2 : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BZR2 (-2) δ ωZR2 bZR2
      (fun q Φ => oneCubeT (hD := hD) (fun q hq U => gwZR2 hme heM hD hG hq U) q.1 Φ))
    {IPG : Type} {ωPG : IPG → RWalk hD RW} {bPG : IPG → ℝ} {KPG : IPG → Quad S N → CL} {BPG : ℝ}
    (hPG : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BPG (2) δ ωPG bPG KPG)
    (hxPG : ∀ Φ, P Φ → IsWalkExpansion KPG Φ (cl (piF0 hG Set.univ * Gaop ΩD Φ.U)))
    {ωQ1 : QD → RWalk hD RW} {bQ1 : QD → ℝ} {BQ1 : ℝ}
    (hQ1 : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BQ1 (-4) δ ωQ1 bQ1
      (fun q Φ => oneCubeT (hD := hD) (fun q _ U => gwQ1E hme heM hD hG U q) q.1 Φ))
    {ωB : QD → RWalk hD RW} {bB : QD → ℝ} {BB : ℝ}
    (hB : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BB (-3) δ ωB bB
      (fun q Φ => oneCubeT (hD := hD) (fun q hq U => gwB hme heM hD hG κ U hq) q.1 Φ))
    {ωZU : QD → RWalk hD RW} {bZU : QD → ℝ} {BZU : ℝ}
    (hZU : IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind (QW) BZU (1) δ ωZU bZU
      (fun q Φ => oneCubeG hD (fun q hq U => gwZU hme heM hD hG hq U) q.1 Φ))
    {IE : Type} {ωE : IE → RWalk hD RW} {bE : IE → ℝ} {KE : IE → Quad S N → CL} {BE : ℝ}
    (hE : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BE (1) δ ωE bE KE)
    (hxE : ∀ Φ, P Φ → IsWalkExpansion KE Φ (cl (DdL true Φ.U κ * (piF0 hG Set.univ * Gaop ΩD Φ.U) * Qsd S Φ.U)))
    (Yh : Cube S hM hR → Set (Bp S)) (hYh : ∀ q : QD, Yh q.1 = YhG q.1)
    {ωI : QD → RWalk hD RW} {bI : QD → ℝ} {BI : ℝ}
    (hI : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BI (0) δ ωI bI
      (fun q Φ => oneCubeG hD (fun q _ _ => ((restCLM S N (⋃ y ∈ Yh q, (blockOf y : Set Fine))) :
        (Fine → Mat) →ₗ[ℂ] (Fine → Mat))) q.1 Φ))
    {ωT : QD → RWalk hD RW} {bT : QD → ℝ} {BT δT : ℝ}
    (hT : IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind (QW) BT 0 δT ωT bT
      (fun q Φ => oneCubeG hD (fun q hq U => gwT5 hme heM hD hG κ U hq) q.1 Φ)) (hδT : δ / 4 / 2 ≤ δT) :
    HasFamE G sourceKind1 sourceKind (QW)
      ((((S.toContSeq).c1 (1 / 4) (δ / 2) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) * (((S.toContSeq).c1 (1 / 4) (δ) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) ^ 3 * (BDk * BZP * BC * BW) * BGG)) +
      (((S.toContSeq).c1 (1 / 4) (δ / 2) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) * (((S.toContSeq).c1 (1 / 4) (δ) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) ^ 3 * (BA * BC * BRho * BW) * BGG)) +
      (((S.toContSeq).c1 (1 / 4) (δ / 2) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) * (((S.toContSeq).c1 (1 / 4) (δ) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) ^ 5 * (BA * BC * BW * BGa * BZR * BW) * BGG)) +
      (((S.toContSeq).c1 (1 / 4) (δ / 2) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) * (((S.toContSeq).c1 (1 / 4) (δ) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) ^ 4 * (BA * BC * BW * BZR2 * BW) * BGG)) +
      (((S.toContSeq).c1 (1 / 4) (δ / 4) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) * (Real.exp (-(δ * (1 * (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3) / 4)) * (((S.toContSeq).c1 (1 / 4) (δ) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) ^ 5 * (BA * BC * BW * BPG * BQ1 * BW)) * BGG)) +
      (((S.toContSeq).c1 (1 / 4) (δ / 2) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) * (((S.toContSeq).c1 (1 / 4) (δ) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) * (BB * BPG) * BZU)) +
      (((S.toContSeq).c1 (1 / 4) (δ / 4) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) * (Real.exp (-(δ * (1 / 8 * (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3) / 4)) * (((S.toContSeq).c1 (1 / 4) (δ) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) ^ 3 * (BE * BC * BW * BI)) * BGG)) +
      (((S.toContSeq).c1 (1 / 4) (δ / 4) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) * (Real.exp (-(δ * (1 / 8 * (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3) / 4)) * (((S.toContSeq).c1 (1 / 4) (δ) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) ^ 3 * (BE * BC * BW * BI)) * BGG)) +
      BT) 0 (δ / 4 / 2) P (dirW hD RW ωDk ωZP ωC ωW ωGG ωA ωRho ωGa ωZR ωZR2 ωPG ωQ1 ωB ωZU ωE ωI ωT)
      (dirK hme heM hD G hG RW κ (ωDk := ωDk) (ωZP := ωZP) (ωC := ωC) (ωW := ωW) (ωGG := ωGG) (ωA := ωA) (ωRho := ωRho) (ωGa := ωGa) (ωZR := ωZR) (ωZR2 := ωZR2) (ωPG := ωPG) (ωQ1 := ωQ1) (ωB := ωB) (ωZU := ωZU) (ωE := ωE) (ωI := ωI) (ωT := ωT) Yh KDk KC KW KGa KPG KE)
      (fun Φ => ∑ q : QD, (cl (DdL true Φ.U κ * gwTerms hG hM hR hme heM hD Φ.U q.2)).comp (cl (gwG hG hM hR hme heM hD Φ.U q.1))) := by
  have ft1 := (((gwt1 hme heM hD G hG RW cw κ h28 hsep hδ hr1 hlog hr2 hr4 hP hDk hxDk hZP hC hxC hW hxW hGG).mono_p1 (by norm_num)).mono_rate1
      (by linarith) : HasFamE G sourceKind1 sourceKind (QW) _ 0 (δ / 4 / 2) P _ _ _)
  have ft2 := (((gwt2 hme heM hD G hG RW cw κ h28 hsep hδ hr1 hlog hr2 hr4 hP hA hC hxC hRho hW hxW hGG).mono_p1 (by norm_num)).mono_rate1
      (by linarith) : HasFamE G sourceKind1 sourceKind (QW) _ 0 (δ / 4 / 2) P _ _ _)
  have ft3a := (((gwt3a hme heM hD G hG RW cw κ h28 hsep hδ hr1 hlog hr2 hr4 hP hA hC hxC hW hxW hGa hxGa hZR hGG).mono_p1 (by norm_num)).mono_rate1
      (by linarith) : HasFamE G sourceKind1 sourceKind (QW) _ 0 (δ / 4 / 2) P _ _ _)
  have ft3b := (((gwt3b hme heM hD G hG RW cw κ h28 hsep hδ hr1 hlog hr2 hr4 hP hA hC hxC hW hxW hZR2 hGG).mono_p1 (by norm_num)).mono_rate1
      (by linarith) : HasFamE G sourceKind1 sourceKind (QW) _ 0 (δ / 4 / 2) P _ _ _)
  have ft4 := (((gwt4 hme heM hD G hG RW cw κ h28 hsep hδ hr1 hlog hr2 hr4 hP hA hC hxC hW hxW hPG hxPG hQ1 hGG).mono_p1 (by norm_num)).mono_rate1
      (by linarith) : HasFamE G sourceKind1 sourceKind (QW) _ 0 (δ / 4 / 2) P _ _ _)
  have ft5 := (((gwt5 hme heM hD G hG RW cw κ h28 hsep hδ hr1 hlog hr2 hr4 hP hB hPG hxPG hZU).mono_p1 (by norm_num)).mono_rate1
      (by linarith) : HasFamE G sourceKind1 sourceKind (QW) _ 0 (δ / 4 / 2) P _ _ _)
  have ft6a := (((gwt6a hme heM hD G hG RW cw κ h28 hsep hδ hr1 hlog hr2 hr4 hP hE hxE hC hxC hW hxW Yh hYh hI hGG).mono_p1 (by norm_num)).mono_rate1
      (by linarith) : HasFamE G sourceKind1 sourceKind (QW) _ 0 (δ / 4 / 2) P _ _ _)
  have ft6b := (((gwt6b hme heM hD G hG RW cw κ h28 hsep hδ hr1 hlog hr2 hr4 hP hE hxE hC hxC hW hxW Yh hYh hI hGG).mono_p1 (by norm_num)).mono_rate1
      (by linarith) : HasFamE G sourceKind1 sourceKind (QW) _ 0 (δ / 4 / 2) P _ _ _)
  have f9 := (gwt9 hme heM hD G hG RW cw κ (P := P) hT).mono_rate1 hδT
  refine ((((((((ft1.neg1.union ft2).union ft3a).union ft3b).union ft4.neg1).union ft5.neg1).union ft6a).union
    ft6b).union f9.neg1).congr rfl fun Φ hΦ => ?_
  obtain ⟨hUc, hWS, hΔ⟩ := hPg Φ hΦ
  rw [gwTerms_DG_sum hme heM hD G hG κ hM3 hL4 Φ hUc hWS hΔ]
  abel

end WalkFamilies
end CoreLean

end
