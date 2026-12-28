module

public import CoreLean.GD17

@[expose] public section

/-! # `lem:g-walks`: the products (G4)–(G12) of one direction as families with expansions

BALABAN_CORE.tex, proof of `lem:g-walks` (l. 9971–9984). With the families of the global factors (`D_κπG_a`, `Q'πG_a`,
`G_a`, `πG_a`, `D_κπG_aQ'^*`, `C`), those of the terms of one cube (`𝒜_□`, `𝒵^P_□`, `P_𝐁ρ₁`, `𝒵^ρ_□`, `𝒵^{ρ′}_□`,
`𝒬¹_□`, `ℬ_□`, `𝒵^u_□`, `𝒢_□`) and the restriction `1_{Y^h(□)}`, all on `𝔔_w(c_w)` at the rate `δ`, the products of
`gwTerms_DG` are families from `1`-forms to sources (`s1_family`–`s6_family`, with `S_c = 8` bounding the partial sums of
the exponents), and each is an expansion of its sum over the cubes of `𝒟` at the configurations of `P`. The separations
are `M_w/L³` between `χ` and `1 - χ_□` (G8) and `M_w/(8L³)` between `1 - χ` and `Y^h(□)` (G10), (G11).
* `gwt1`–`gwt8`. -/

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

omit [NeZero N] in
lemma toCL_coe' (f : (Fine → Mat) →L[ℂ] (Fine → Mat)) :
    LinearMap.toContinuousLinearMap (f : (Fine → Mat) →ₗ[ℂ] (Fine → Mat)) = f :=
  ContinuousLinearMap.ext fun _ => rfl

/-- **(G4)** as a family with an expansion of its sum over the cubes. -/
theorem gwt1 (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {δ : ℝ} (hδ : 0 < δ)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlog : 4 * 8 * Real.log S.L ≤ δ / 4 * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr2 : (S.toContSeq).r1 (1 / 4) (δ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr4 : (S.toContSeq).r1 (1 / 4) (δ / 4) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {P : Quad S N → Prop} (hP : ∀ Φ, P Φ → Admissible hD RW (QW) Set.univ Φ)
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
      (fun q Φ => oneCubeG hD (fun q _ U => gwG hG hM hR hme heM hD U q) q.1 Φ)) :
    HasFamE G sourceKind1 sourceKind (QW) (((S.toContSeq).c1 (1 / 4) (δ / 2) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) * (((S.toContSeq).c1 (1 / 4) (δ) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) ^ 3 * (BDk * BZP * BC * BW) * BGG)) (1 + 0 + -4 + 2 + 1) (δ / 2 / 2) P
      (s1W ωDk ωZP ωC ωW ωGG)
      (s1K (fun q => YinC q.1) KDk (fun q Φ => oneCubeT (hD := hD) (fun q hq U => gwZP hme heM hD hq U) q.1 Φ) KC KW (fun q Φ => oneCubeG hD (fun q _ U => gwG hG hM hR hme heM hD U q) q.1 Φ))
      (fun Φ => ∑ q : QD, ((cl (DdL true Φ.U κ * (piF0 hG Set.univ * Gaop ΩD Φ.U))).comp ((cl (gwZP hme heM hD q.2 Φ.U)).comp ((cl (blockSiteInverse hG S DD Φ.U)).comp ((RY (YinC q.1)).comp (cl (Qd S Φ.U * (piF0 hG Set.univ * Gaop ΩD Φ.U))))))).comp (cl (gwG hG hM hR hme heM hD Φ.U q.1))) := by
  obtain ⟨⟨b', hF⟩, hE⟩ := s1_family G hD RW h28 hsep hδ (by norm_num : (0 : ℝ) ≤ 8) hr1 hlog hr2 hr4 (QW) hDk hZP hC hW hGG (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun q => YinC q.1)
  refine ⟨b', hF, fun Φ hΦ => ?_⟩
  have h := hE Φ _ _ _ (hP Φ hΦ) (hxDk Φ hΦ) (hxC Φ hΦ) (hxW Φ hΦ)
  simpa only [oneCubeT_sub, oneCubeG_sub] using h

/-- **(G5)** as a family with an expansion of its sum over the cubes. -/
theorem gwt2 (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {δ : ℝ} (hδ : 0 < δ)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlog : 4 * 8 * Real.log S.L ≤ δ / 4 * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr2 : (S.toContSeq).r1 (1 / 4) (δ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr4 : (S.toContSeq).r1 (1 / 4) (δ / 4) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {P : Quad S N → Prop} (hP : ∀ Φ, P Φ → Admissible hD RW (QW) Set.univ Φ)
    {ωA : QD → RWalk hD RW} {bA : QD → ℝ} {BA : ℝ}
    (hA : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BA (1) δ ωA bA
      (fun q Φ => oneCubeT (hD := hD) (fun q hq U => gwA hme heM hD hG κ U hq) q.1 Φ))
    {IC : Type} {ωC : IC → RWalk hD RW} {bC : IC → ℝ} {KC : IC → Quad S N → CL} {BC : ℝ}
    (hC : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BC (-4) δ ωC bC KC)
    (hxC : ∀ Φ, P Φ → IsWalkExpansion KC Φ (cl (blockSiteInverse hG S DD Φ.U)))
    {ωRho : QD → RWalk hD RW} {bRho : QD → ℝ} {BRho : ℝ}
    (hRho : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BRho (0) δ ωRho bRho
      (fun q Φ => (PB S N).comp (oneCubeT (hD := hD) (fun q _ U => gwRho1 hG hM hR hme heM hD U q) q.1 Φ)))
    {IW : Type} {ωW : IW → RWalk hD RW} {bW : IW → ℝ} {KW : IW → Quad S N → CL} {BW : ℝ}
    (hW : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BW (2) δ ωW bW KW)
    (hxW : ∀ Φ, P Φ → IsWalkExpansion KW Φ (cl (Qd S Φ.U * (piF0 hG Set.univ * Gaop ΩD Φ.U))))
    {ωGG : QD → RWalk hD RW} {bGG : QD → ℝ} {BGG : ℝ}
    (hGG : IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind (QW) BGG (1) δ ωGG bGG
      (fun q Φ => oneCubeG hD (fun q _ U => gwG hG hM hR hme heM hD U q) q.1 Φ)) :
    HasFamE G sourceKind1 sourceKind (QW) (((S.toContSeq).c1 (1 / 4) (δ / 2) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) * (((S.toContSeq).c1 (1 / 4) (δ) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) ^ 3 * (BA * BC * BRho * BW) * BGG)) (1 + -4 + 0 + 2 + 1) (δ / 2 / 2) P
      (s2W ωA ωC ωRho ωW ωGG)
      (s2K (fun q Φ => oneCubeT (hD := hD) (fun q hq U => gwA hme heM hD hG κ U hq) q.1 Φ) KC (fun q Φ => (PB S N).comp (oneCubeT (hD := hD) (fun q _ U => gwRho1 hG hM hR hme heM hD U q) q.1 Φ)) KW (fun q Φ => oneCubeG hD (fun q _ U => gwG hG hM hR hme heM hD U q) q.1 Φ))
      (fun Φ => ∑ q : QD, ((cl (gwA hme heM hD hG κ Φ.U q.2)).comp ((cl (blockSiteInverse hG S DD Φ.U)).comp (((PB S N).comp (cl (gwRho1 hG hM hR hme heM hD Φ.U q.1))).comp (cl (Qd S Φ.U * (piF0 hG Set.univ * Gaop ΩD Φ.U)))))).comp (cl (gwG hG hM hR hme heM hD Φ.U q.1))) := by
  obtain ⟨⟨b', hF⟩, hE⟩ := s2_family G hD RW h28 hsep hδ (by norm_num : (0 : ℝ) ≤ 8) hr1 hlog hr2 hr4 (QW) hA hC hRho hW hGG (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨b', hF, fun Φ hΦ => ?_⟩
  have h := hE Φ _ _ (hP Φ hΦ) (hxC Φ hΦ) (hxW Φ hΦ)
  simpa only [oneCubeT_sub, oneCubeG_sub] using h

/-- **(G6)** as a family with an expansion of its sum over the cubes. -/
theorem gwt3a (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {δ : ℝ} (hδ : 0 < δ)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlog : 4 * 8 * Real.log S.L ≤ δ / 4 * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr2 : (S.toContSeq).r1 (1 / 4) (δ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr4 : (S.toContSeq).r1 (1 / 4) (δ / 4) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {P : Quad S N → Prop} (hP : ∀ Φ, P Φ → Admissible hD RW (QW) Set.univ Φ)
    {ωA : QD → RWalk hD RW} {bA : QD → ℝ} {BA : ℝ}
    (hA : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BA (1) δ ωA bA
      (fun q Φ => oneCubeT (hD := hD) (fun q hq U => gwA hme heM hD hG κ U hq) q.1 Φ))
    {IC : Type} {ωC : IC → RWalk hD RW} {bC : IC → ℝ} {KC : IC → Quad S N → CL} {BC : ℝ}
    (hC : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BC (-4) δ ωC bC KC)
    (hxC : ∀ Φ, P Φ → IsWalkExpansion KC Φ (cl (blockSiteInverse hG S DD Φ.U)))
    {IW : Type} {ωW : IW → RWalk hD RW} {bW : IW → ℝ} {KW : IW → Quad S N → CL} {BW : ℝ}
    (hW : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BW (2) δ ωW bW KW)
    (hxW : ∀ Φ, P Φ → IsWalkExpansion KW Φ (cl (Qd S Φ.U * (piF0 hG Set.univ * Gaop ΩD Φ.U))))
    {IGa : Type} {ωGa : IGa → RWalk hD RW} {bGa : IGa → ℝ} {KGa : IGa → Quad S N → CL} {BGa : ℝ}
    (hGa : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BGa (2) δ ωGa bGa KGa)
    (hxGa : ∀ Φ, P Φ → IsWalkExpansion KGa Φ (cl (Gaop ΩD Φ.U)))
    {ωZR : QD → RWalk hD RW} {bZR : QD → ℝ} {BZR : ℝ}
    (hZR : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BZR (-4) δ ωZR bZR
      (fun q Φ => oneCubeT (hD := hD) (fun q hq U => gwZR hme heM hD hG hq U) q.1 Φ))
    {ωGG : QD → RWalk hD RW} {bGG : QD → ℝ} {BGG : ℝ}
    (hGG : IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind (QW) BGG (1) δ ωGG bGG
      (fun q Φ => oneCubeG hD (fun q _ U => gwG hG hM hR hme heM hD U q) q.1 Φ)) :
    HasFamE G sourceKind1 sourceKind (QW) (((S.toContSeq).c1 (1 / 4) (δ / 2) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) * (((S.toContSeq).c1 (1 / 4) (δ) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) ^ 5 * (BA * BC * BW * BGa * BZR * BW) * BGG)) (1 + -4 + 2 + 2 + -4 + 2 + 1) (δ / 2 / 2) P
      (s3aW ωA ωC ωW ωGa ωZR ωW ωGG)
      (s3aK (fun q => {y : Bp S | WalkLocal.chiC hM hR (q := q.1) y.1 ≠ 0}) (fun q Φ => oneCubeT (hD := hD) (fun q hq U => gwA hme heM hD hG κ U hq) q.1 Φ) KC KW KGa (fun q Φ => oneCubeT (hD := hD) (fun q hq U => gwZR hme heM hD hG hq U) q.1 Φ) KW (fun q Φ => oneCubeG hD (fun q _ U => gwG hG hM hR hme heM hD U q) q.1 Φ))
      (fun Φ => ∑ q : QD, ((cl (gwA hme heM hD hG κ Φ.U q.2)).comp ((cl (blockSiteInverse hG S DD Φ.U)).comp ((RY {y : Bp S | WalkLocal.chiC hM hR (q := q.1) y.1 ≠ 0}).comp ((cl (Qd S Φ.U * (piF0 hG Set.univ * Gaop ΩD Φ.U))).comp ((cl (Gaop ΩD Φ.U)).comp ((cl (gwZR hme heM hD hG q.2 Φ.U)).comp (cl (Qd S Φ.U * (piF0 hG Set.univ * Gaop ΩD Φ.U))))))))).comp (cl (gwG hG hM hR hme heM hD Φ.U q.1))) := by
  obtain ⟨⟨b', hF⟩, hE⟩ := s3a_family G hD RW h28 hsep hδ (by norm_num : (0 : ℝ) ≤ 8) hr1 hlog hr2 hr4 (QW) hA hC hW hGa hZR hW hGG (fun i _ => by fin_cases i <;> simp [Finset.sum_filter, Fin.sum_univ_six] <;> norm_num) (by norm_num) (fun q => {y : Bp S | WalkLocal.chiC hM hR (q := q.1) y.1 ≠ 0})
  refine ⟨b', hF, fun Φ hΦ => ?_⟩
  have h := hE Φ _ _ _ _ (hP Φ hΦ) (hxC Φ hΦ) (hxW Φ hΦ) (hxGa Φ hΦ) (hxW Φ hΦ)
  simpa only [oneCubeT_sub, oneCubeG_sub] using h

/-- **(G7)** as a family with an expansion of its sum over the cubes. -/
theorem gwt3b (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {δ : ℝ} (hδ : 0 < δ)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlog : 4 * 8 * Real.log S.L ≤ δ / 4 * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr2 : (S.toContSeq).r1 (1 / 4) (δ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr4 : (S.toContSeq).r1 (1 / 4) (δ / 4) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {P : Quad S N → Prop} (hP : ∀ Φ, P Φ → Admissible hD RW (QW) Set.univ Φ)
    {ωA : QD → RWalk hD RW} {bA : QD → ℝ} {BA : ℝ}
    (hA : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BA (1) δ ωA bA
      (fun q Φ => oneCubeT (hD := hD) (fun q hq U => gwA hme heM hD hG κ U hq) q.1 Φ))
    {IC : Type} {ωC : IC → RWalk hD RW} {bC : IC → ℝ} {KC : IC → Quad S N → CL} {BC : ℝ}
    (hC : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BC (-4) δ ωC bC KC)
    (hxC : ∀ Φ, P Φ → IsWalkExpansion KC Φ (cl (blockSiteInverse hG S DD Φ.U)))
    {IW : Type} {ωW : IW → RWalk hD RW} {bW : IW → ℝ} {KW : IW → Quad S N → CL} {BW : ℝ}
    (hW : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BW (2) δ ωW bW KW)
    (hxW : ∀ Φ, P Φ → IsWalkExpansion KW Φ (cl (Qd S Φ.U * (piF0 hG Set.univ * Gaop ΩD Φ.U))))
    {ωZR2 : QD → RWalk hD RW} {bZR2 : QD → ℝ} {BZR2 : ℝ}
    (hZR2 : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BZR2 (-2) δ ωZR2 bZR2
      (fun q Φ => oneCubeT (hD := hD) (fun q hq U => gwZR2 hme heM hD hG hq U) q.1 Φ))
    {ωGG : QD → RWalk hD RW} {bGG : QD → ℝ} {BGG : ℝ}
    (hGG : IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind (QW) BGG (1) δ ωGG bGG
      (fun q Φ => oneCubeG hD (fun q _ U => gwG hG hM hR hme heM hD U q) q.1 Φ)) :
    HasFamE G sourceKind1 sourceKind (QW) (((S.toContSeq).c1 (1 / 4) (δ / 2) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) * (((S.toContSeq).c1 (1 / 4) (δ) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) ^ 4 * (BA * BC * BW * BZR2 * BW) * BGG)) (1 + -4 + 2 + -2 + 2 + 1) (δ / 2 / 2) P
      (s3bW ωA ωC ωW ωZR2 ωW ωGG)
      (s3bK (fun q => {y : Bp S | WalkLocal.chiC hM hR (q := q.1) y.1 ≠ 0}) (fun q Φ => oneCubeT (hD := hD) (fun q hq U => gwA hme heM hD hG κ U hq) q.1 Φ) KC KW (fun q Φ => oneCubeT (hD := hD) (fun q hq U => gwZR2 hme heM hD hG hq U) q.1 Φ) KW (fun q Φ => oneCubeG hD (fun q _ U => gwG hG hM hR hme heM hD U q) q.1 Φ))
      (fun Φ => ∑ q : QD, ((cl (gwA hme heM hD hG κ Φ.U q.2)).comp ((cl (blockSiteInverse hG S DD Φ.U)).comp ((RY {y : Bp S | WalkLocal.chiC hM hR (q := q.1) y.1 ≠ 0}).comp ((cl (Qd S Φ.U * (piF0 hG Set.univ * Gaop ΩD Φ.U))).comp ((cl (gwZR2 hme heM hD hG q.2 Φ.U)).comp (cl (Qd S Φ.U * (piF0 hG Set.univ * Gaop ΩD Φ.U)))))))).comp (cl (gwG hG hM hR hme heM hD Φ.U q.1))) := by
  obtain ⟨⟨b', hF⟩, hE⟩ := s3b_family G hD RW h28 hsep hδ (by norm_num : (0 : ℝ) ≤ 8) hr1 hlog hr2 hr4 (QW) hA hC hW hZR2 hW hGG (fun i _ => by fin_cases i <;> simp [Finset.sum_filter, Fin.sum_univ_five] <;> norm_num) (by norm_num) (fun q => {y : Bp S | WalkLocal.chiC hM hR (q := q.1) y.1 ≠ 0})
  refine ⟨b', hF, fun Φ hΦ => ?_⟩
  have h := hE Φ _ _ _ (hP Φ hΦ) (hxC Φ hΦ) (hxW Φ hΦ) (hxW Φ hΦ)
  simpa only [oneCubeT_sub, oneCubeG_sub] using h

/-- **(G8)** as a family with an expansion of its sum over the cubes. -/
theorem gwt4 (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {δ : ℝ} (hδ : 0 < δ)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlog : 4 * 8 * Real.log S.L ≤ δ / 4 * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr2 : (S.toContSeq).r1 (1 / 4) (δ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr4 : (S.toContSeq).r1 (1 / 4) (δ / 4) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {P : Quad S N → Prop} (hP : ∀ Φ, P Φ → Admissible hD RW (QW) Set.univ Φ)
    {ωA : QD → RWalk hD RW} {bA : QD → ℝ} {BA : ℝ}
    (hA : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BA (1) δ ωA bA
      (fun q Φ => oneCubeT (hD := hD) (fun q hq U => gwA hme heM hD hG κ U hq) q.1 Φ))
    {IC : Type} {ωC : IC → RWalk hD RW} {bC : IC → ℝ} {KC : IC → Quad S N → CL} {BC : ℝ}
    (hC : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BC (-4) δ ωC bC KC)
    (hxC : ∀ Φ, P Φ → IsWalkExpansion KC Φ (cl (blockSiteInverse hG S DD Φ.U)))
    {IW : Type} {ωW : IW → RWalk hD RW} {bW : IW → ℝ} {KW : IW → Quad S N → CL} {BW : ℝ}
    (hW : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BW (2) δ ωW bW KW)
    (hxW : ∀ Φ, P Φ → IsWalkExpansion KW Φ (cl (Qd S Φ.U * (piF0 hG Set.univ * Gaop ΩD Φ.U))))
    {IPG : Type} {ωPG : IPG → RWalk hD RW} {bPG : IPG → ℝ} {KPG : IPG → Quad S N → CL} {BPG : ℝ}
    (hPG : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BPG (2) δ ωPG bPG KPG)
    (hxPG : ∀ Φ, P Φ → IsWalkExpansion KPG Φ (cl (piF0 hG Set.univ * Gaop ΩD Φ.U)))
    {ωQ1 : QD → RWalk hD RW} {bQ1 : QD → ℝ} {BQ1 : ℝ}
    (hQ1 : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BQ1 (-4) δ ωQ1 bQ1
      (fun q Φ => oneCubeT (hD := hD) (fun q _ U => gwQ1E hme heM hD hG U q) q.1 Φ))
    {ωGG : QD → RWalk hD RW} {bGG : QD → ℝ} {BGG : ℝ}
    (hGG : IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind (QW) BGG (1) δ ωGG bGG
      (fun q Φ => oneCubeG hD (fun q _ U => gwG hG hM hR hme heM hD U q) q.1 Φ)) :
    HasFamE G sourceKind1 sourceKind (QW) (((S.toContSeq).c1 (1 / 4) (δ / 4) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) * (Real.exp (-(δ * (1 * (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3) / 4)) * (((S.toContSeq).c1 (1 / 4) (δ) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) ^ 5 * (BA * BC * BW * BPG * BQ1 * BW)) * BGG)) (1 + -4 + 2 + 2 + -4 + 2 + 1) (δ / 4 / 2) P
      (s4W ωA ωC ωW ωPG ωQ1 ωW ωGG)
      (s4K (fun q => YinC q.1) (fun q => {y : Bp S | WalkLocal.chiC hM hR (q := q.1) y.1 = 0}) (fun q Φ => oneCubeT (hD := hD) (fun q hq U => gwA hme heM hD hG κ U hq) q.1 Φ) KC KW KPG (fun q Φ => oneCubeT (hD := hD) (fun q _ U => gwQ1E hme heM hD hG U q) q.1 Φ) KW (fun q Φ => oneCubeG hD (fun q _ U => gwG hG hM hR hme heM hD U q) q.1 Φ))
      (fun Φ => ∑ q : QD, ((cl (gwA hme heM hD hG κ Φ.U q.2)).comp ((RY (YinC q.1)).comp ((cl (blockSiteInverse hG S DD Φ.U)).comp ((RY {y : Bp S | WalkLocal.chiC hM hR (q := q.1) y.1 = 0}).comp ((cl (Qd S Φ.U * (piF0 hG Set.univ * Gaop ΩD Φ.U))).comp ((cl (piF0 hG Set.univ * Gaop ΩD Φ.U)).comp ((cl (gwQ1E hme heM hD hG Φ.U q.1)).comp (cl (Qd S Φ.U * (piF0 hG Set.univ * Gaop ΩD Φ.U)))))))))).comp (cl (gwG hG hM hR hme heM hD Φ.U q.1))) := by
  obtain ⟨⟨b', hF⟩, hE⟩ := s4_family G hD RW h28 hsep hδ (by norm_num : (0 : ℝ) ≤ 8) hr1 hlog hr2 hr4 (QW) hA hC hW hPG hQ1 hW hGG (fun i _ => by fin_cases i <;> simp [Finset.sum_filter, Fin.sum_univ_six] <;> norm_num) (by norm_num) (fun q => YinC q.1) (fun q => {y : Bp S | WalkLocal.chiC hM hR (q := q.1) y.1 = 0}) (by positivity) (fun q y y' hy hy' => far_in_chi0 hD q.2 hy hy')
  refine ⟨b', hF, fun Φ hΦ => ?_⟩
  have h := hE Φ _ _ _ _ (hP Φ hΦ) (hxC Φ hΦ) (hxW Φ hΦ) (hxPG Φ hΦ) (hxW Φ hΦ)
  simpa only [oneCubeT_sub, oneCubeG_sub] using h

/-- **(G9)** as a family with an expansion of its sum over the cubes. -/
theorem gwt5 (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {δ : ℝ} (hδ : 0 < δ)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlog : 4 * 8 * Real.log S.L ≤ δ / 4 * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr2 : (S.toContSeq).r1 (1 / 4) (δ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr4 : (S.toContSeq).r1 (1 / 4) (δ / 4) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {P : Quad S N → Prop} (hP : ∀ Φ, P Φ → Admissible hD RW (QW) Set.univ Φ)
    {ωB : QD → RWalk hD RW} {bB : QD → ℝ} {BB : ℝ}
    (hB : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BB (-3) δ ωB bB
      (fun q Φ => oneCubeT (hD := hD) (fun q hq U => gwB hme heM hD hG κ U hq) q.1 Φ))
    {IPG : Type} {ωPG : IPG → RWalk hD RW} {bPG : IPG → ℝ} {KPG : IPG → Quad S N → CL} {BPG : ℝ}
    (hPG : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BPG (2) δ ωPG bPG KPG)
    (hxPG : ∀ Φ, P Φ → IsWalkExpansion KPG Φ (cl (piF0 hG Set.univ * Gaop ΩD Φ.U)))
    {ωZU : QD → RWalk hD RW} {bZU : QD → ℝ} {BZU : ℝ}
    (hZU : IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind (QW) BZU (1) δ ωZU bZU
      (fun q Φ => oneCubeG hD (fun q hq U => gwZU hme heM hD hG hq U) q.1 Φ)) :
    HasFamE G sourceKind1 sourceKind (QW) (((S.toContSeq).c1 (1 / 4) (δ / 2) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) * (((S.toContSeq).c1 (1 / 4) (δ) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) * (BB * BPG) * BZU)) (-3 + 2 + 1) (δ / 2 / 2) P
      (s5W ωB ωPG ωZU)
      (s5K (fun q Φ => oneCubeT (hD := hD) (fun q hq U => gwB hme heM hD hG κ U hq) q.1 Φ) KPG (fun q Φ => oneCubeG hD (fun q hq U => gwZU hme heM hD hG hq U) q.1 Φ))
      (fun Φ => ∑ q : QD, (cl (gwB hme heM hD hG κ Φ.U q.2)).comp ((cl (piF0 hG Set.univ * Gaop ΩD Φ.U)).comp (cl (gwZU hme heM hD hG q.2 Φ.U)))) := by
  obtain ⟨⟨b', hF⟩, hE⟩ := s5_family G hD RW h28 hsep hδ (by norm_num : (0 : ℝ) ≤ 8) hr1 hlog hr2 hr4 (QW) hB hPG hZU (by norm_num) (by norm_num)
  refine ⟨b', hF, fun Φ hΦ => ?_⟩
  have h := hE Φ _ (hP Φ hΦ) (hxPG Φ hΦ)
  simpa only [oneCubeT_sub, oneCubeG_sub] using h

/-- **(G10)** as a family with an expansion of its sum over the cubes. -/
theorem gwt6a (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {δ : ℝ} (hδ : 0 < δ)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlog : 4 * 8 * Real.log S.L ≤ δ / 4 * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr2 : (S.toContSeq).r1 (1 / 4) (δ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr4 : (S.toContSeq).r1 (1 / 4) (δ / 4) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {P : Quad S N → Prop} (hP : ∀ Φ, P Φ → Admissible hD RW (QW) Set.univ Φ)
    {IE : Type} {ωE : IE → RWalk hD RW} {bE : IE → ℝ} {KE : IE → Quad S N → CL} {BE : ℝ}
    (hE : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BE (1) δ ωE bE KE)
    (hxE : ∀ Φ, P Φ → IsWalkExpansion KE Φ (cl (DdL true Φ.U κ * (piF0 hG Set.univ * Gaop ΩD Φ.U) * Qsd S Φ.U)))
    {IC : Type} {ωC : IC → RWalk hD RW} {bC : IC → ℝ} {KC : IC → Quad S N → CL} {BC : ℝ}
    (hC : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BC (-4) δ ωC bC KC)
    (hxC : ∀ Φ, P Φ → IsWalkExpansion KC Φ (cl (blockSiteInverse hG S DD Φ.U)))
    {IW : Type} {ωW : IW → RWalk hD RW} {bW : IW → ℝ} {KW : IW → Quad S N → CL} {BW : ℝ}
    (hW : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BW (2) δ ωW bW KW)
    (hxW : ∀ Φ, P Φ → IsWalkExpansion KW Φ (cl (Qd S Φ.U * (piF0 hG Set.univ * Gaop ΩD Φ.U))))
    (Yh : Cube S hM hR → Set (Bp S)) (hYh : ∀ q : QD, Yh q.1 = YhG q.1)
    {ωI : QD → RWalk hD RW} {bI : QD → ℝ} {BI : ℝ}
    (hI : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BI (0) δ ωI bI
      (fun q Φ => oneCubeG hD (fun q _ _ => ((restCLM S N (⋃ y ∈ Yh q, (blockOf y : Set Fine))) :
        (Fine → Mat) →ₗ[ℂ] (Fine → Mat))) q.1 Φ))
    {ωGG : QD → RWalk hD RW} {bGG : QD → ℝ} {BGG : ℝ}
    (hGG : IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind (QW) BGG (1) δ ωGG bGG
      (fun q Φ => oneCubeG hD (fun q _ U => gwG hG hM hR hme heM hD U q) q.1 Φ)) :
    HasFamE G sourceKind1 sourceKind (QW) (((S.toContSeq).c1 (1 / 4) (δ / 4) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) * (Real.exp (-(δ * (1 / 8 * (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3) / 4)) * (((S.toContSeq).c1 (1 / 4) (δ) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) ^ 3 * (BE * BC * BW * BI)) * BGG)) (1 + -4 + 2 + 0 + 1) (δ / 4 / 2) P
      (s6W ωE ωC ωW ωI ωGG)
      (s6K (fun q => some (YoutC q.1)) (fun _ => none) (fun q => YhG q.1) KE KC KW (fun q Φ => oneCubeG hD (fun q _ _ => ((restCLM S N (⋃ y ∈ Yh q, (blockOf y : Set Fine))) :
          (Fine → Mat) →ₗ[ℂ] (Fine → Mat))) q.1 Φ) (fun q Φ => oneCubeG hD (fun q _ U => gwG hG hM hR hme heM hD U q) q.1 Φ))
      (fun Φ => ∑ q : QD, ((cl (DdL true Φ.U κ * (piF0 hG Set.univ * Gaop ΩD Φ.U) * Qsd S Φ.U)).comp ((RY (YoutC q.1)).comp ((cl (blockSiteInverse hG S DD Φ.U)).comp ((ContinuousLinearMap.id ℂ (Fine → Mat)).comp ((cl (Qd S Φ.U * (piF0 hG Set.univ * Gaop ΩD Φ.U))).comp ((RY (YhG q.1)).comp (RY (YhG q.1)))))))).comp (cl (gwG hG hM hR hme heM hD Φ.U q.1))) := by
  obtain ⟨⟨b', hF⟩, hE⟩ := s6_family G hD RW h28 hsep hδ (by norm_num : (0 : ℝ) ≤ 8) hr1 hlog hr2 hr4 (QW) hE hC hW hI hGG (fun i _ => by fin_cases i <;> simp [Finset.sum_filter, Fin.sum_univ_four] <;> norm_num) (by norm_num) (fun q => some (YoutC q.1)) (fun _ => none) (fun q => YhG q.1) 1 (by decide) (by positivity) (fun q y y' hy hy' => far_out_hG hD q.2 hy hy')
  refine ⟨b', hF, fun Φ hΦ => ?_⟩
  have h := hE Φ _ _ _ (hP Φ hΦ) (hxE Φ hΦ) (hxC Φ hΦ) (hxW Φ hΦ)
  simpa only [oneCubeT_sub, oneCubeG_sub, restA, hYh, toCL_coe', Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_zero] using h

/-- **(G11)** as a family with an expansion of its sum over the cubes. -/
theorem gwt6b (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {δ : ℝ} (hδ : 0 < δ)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlog : 4 * 8 * Real.log S.L ≤ δ / 4 * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr2 : (S.toContSeq).r1 (1 / 4) (δ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr4 : (S.toContSeq).r1 (1 / 4) (δ / 4) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {P : Quad S N → Prop} (hP : ∀ Φ, P Φ → Admissible hD RW (QW) Set.univ Φ)
    {IE : Type} {ωE : IE → RWalk hD RW} {bE : IE → ℝ} {KE : IE → Quad S N → CL} {BE : ℝ}
    (hE : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BE (1) δ ωE bE KE)
    (hxE : ∀ Φ, P Φ → IsWalkExpansion KE Φ (cl (DdL true Φ.U κ * (piF0 hG Set.univ * Gaop ΩD Φ.U) * Qsd S Φ.U)))
    {IC : Type} {ωC : IC → RWalk hD RW} {bC : IC → ℝ} {KC : IC → Quad S N → CL} {BC : ℝ}
    (hC : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BC (-4) δ ωC bC KC)
    (hxC : ∀ Φ, P Φ → IsWalkExpansion KC Φ (cl (blockSiteInverse hG S DD Φ.U)))
    {IW : Type} {ωW : IW → RWalk hD RW} {bW : IW → ℝ} {KW : IW → Quad S N → CL} {BW : ℝ}
    (hW : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BW (2) δ ωW bW KW)
    (hxW : ∀ Φ, P Φ → IsWalkExpansion KW Φ (cl (Qd S Φ.U * (piF0 hG Set.univ * Gaop ΩD Φ.U))))
    (Yh : Cube S hM hR → Set (Bp S)) (hYh : ∀ q : QD, Yh q.1 = YhG q.1)
    {ωI : QD → RWalk hD RW} {bI : QD → ℝ} {BI : ℝ}
    (hI : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BI (0) δ ωI bI
      (fun q Φ => oneCubeG hD (fun q _ _ => ((restCLM S N (⋃ y ∈ Yh q, (blockOf y : Set Fine))) :
        (Fine → Mat) →ₗ[ℂ] (Fine → Mat))) q.1 Φ))
    {ωGG : QD → RWalk hD RW} {bGG : QD → ℝ} {BGG : ℝ}
    (hGG : IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind (QW) BGG (1) δ ωGG bGG
      (fun q Φ => oneCubeG hD (fun q _ U => gwG hG hM hR hme heM hD U q) q.1 Φ)) :
    HasFamE G sourceKind1 sourceKind (QW) (((S.toContSeq).c1 (1 / 4) (δ / 4) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) * (Real.exp (-(δ * (1 / 8 * (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3) / 4)) * (((S.toContSeq).c1 (1 / 4) (δ) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) ^ 3 * (BE * BC * BW * BI)) * BGG)) (1 + -4 + 2 + 0 + 1) (δ / 4 / 2) P
      (s6W ωE ωC ωW ωI ωGG)
      (s6K (fun q => some (YinC q.1)) (fun q => some (YoutC q.1)) (fun q => YhG q.1) KE KC KW (fun q Φ => oneCubeG hD (fun q _ _ => ((restCLM S N (⋃ y ∈ Yh q, (blockOf y : Set Fine))) :
          (Fine → Mat) →ₗ[ℂ] (Fine → Mat))) q.1 Φ)
        (fun q Φ => oneCubeG hD (fun q _ U => gwG hG hM hR hme heM hD U q) q.1 Φ))
      (fun Φ => ∑ q : QD, ((cl (DdL true Φ.U κ * (piF0 hG Set.univ * Gaop ΩD Φ.U) * Qsd S Φ.U)).comp ((RY (YinC q.1)).comp ((cl (blockSiteInverse hG S DD Φ.U)).comp ((RY (YoutC q.1)).comp ((cl (Qd S Φ.U * (piF0 hG Set.univ * Gaop ΩD Φ.U))).comp ((RY (YhG q.1)).comp (RY (YhG q.1)))))))).comp (cl (gwG hG hM hR hme heM hD Φ.U q.1))) := by
  obtain ⟨⟨b', hF⟩, hE⟩ := s6_family G hD RW h28 hsep hδ (by norm_num : (0 : ℝ) ≤ 8) hr1 hlog hr2 hr4 (QW) hE hC hW hI hGG (fun i _ => by fin_cases i <;> simp [Finset.sum_filter, Fin.sum_univ_four] <;> norm_num) (by norm_num) (fun q => some (YinC q.1)) (fun q => some (YoutC q.1)) (fun q => YhG q.1) 2 (by decide) (by positivity) (fun q y y' hy hy' => far_out_hG hD q.2 hy hy')
  refine ⟨b', hF, fun Φ hΦ => ?_⟩
  have h := hE Φ _ _ _ (hP Φ hΦ) (hxE Φ hΦ) (hxC Φ hΦ) (hxW Φ hΦ)
  simpa only [oneCubeT_sub, oneCubeG_sub, restA, hYh, toCL_coe', Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_zero] using h

/-- **(G12)**: `𝒯⁵_{□,κ}` as a family with an expansion of its sum over the cubes. -/
theorem gwt9 {P : Quad S N → Prop} {ωT : QD → RWalk hD RW} {bT : QD → ℝ} {BT δT : ℝ}
    (hT : IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind (QW) BT 0 δT ωT bT
      (fun q Φ => oneCubeG hD (fun q hq U => gwT5 hme heM hD hG κ U hq) q.1 Φ)) :
    HasFamE G sourceKind1 sourceKind (QW) BT 0 δT P ωT
      (fun q Φ => oneCubeG hD (fun q hq U => gwT5 hme heM hD hG κ U hq) q.1 Φ)
      (fun Φ => ∑ q : QD, cl (gwT5 hme heM hD hG κ Φ.U q.2)) := by
  refine ⟨bT, hT, fun Φ _ f => ?_⟩
  have h := hasSum_fintype (fun q : QD => (oneCubeG hD (fun q hq U => gwT5 hme heM hD hG κ U hq) q.1 Φ) f)
  simpa only [oneCubeG_sub, ContinuousLinearMap.sum_apply] using h

end WalkFamilies
end CoreLean

end
