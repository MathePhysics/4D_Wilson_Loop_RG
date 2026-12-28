module

public import CoreLean.GD20

@[expose] public section

/-! # `lem:g-walks`: the family of the compressed remainder `πR_Gπ`

BALABAN_CORE.tex, proof of `lem:g-walks` (l. 9958–9988). The series of `G` on the retained bonds is
`G = G_0Σ_n(πR_Gπ)^n` (`vector_series_cubes`), with `R_G = Σ_□W_□G_□h_□`. At a configuration at which the identity of one
cube holds for every cube of `𝒟` (`GwGood`: links and transports in `G^c`, `Δ'_𝖺(𝐔)`, the local operators and the block
kernels invertible), `R_G = Σ_{□∈𝒟}(K(h_□)G_□h_□ + P_{□,1}(h_□)G_□h_□ + D gwTerms 𝒢_□)` (`RG_eq_sum`, from `gw_cube`;
`h_□ = 0` off `𝒟`). The family of the right side, followed and preceded by `π` (block norm at most `√N` times, `π`
commuting with the restrictions and the adjoint action), is a family of `πR_Gπ` (`gw_R_family`).
* `GwGood`, `RG_eq_sum`, `HasFamE.pi_left`, `HasFamE.pi_right`, `gw_R_family`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SmallFieldDecay CompressedInverse WalkIdentities
open scoped Classical

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {ΩD : Set (Tor (ellT S.L S.mT))}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "cl" => LinearMap.toContinuousLinearMap
local notation "DD" => S.ef ⁻¹' ΩD

section Pi

variable {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {G : GaugeGroup N} (hG : G.LieInput)
  {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {P : Quad S N → Prop}

/-- **`π` before an explicit family of `1`-forms.** -/
lemma HasFamE.pi_left {B : ℝ} {p : ℤ} {δ : ℝ} {I : Type} {ω : I → RWalk hD RW} {K : I → Quad S N → Forms →L[ℂ] Forms}
    {A : Quad S N → Forms →L[ℂ] Forms} (h : HasFamE G sourceKind1 sourceKind1 𝔔 B p δ P ω K A) :
    HasFamE G sourceKind1 sourceKind1 𝔔 (Real.sqrt N * B) p δ P ω (fun ι Φ => (piL1 hG S ΩD).comp (K ι Φ))
      (fun Φ => (piL1 hG S ΩD).comp (A Φ)) := by
  obtain ⟨b, hf, hx⟩ := h
  exact ⟨_, hf.comp_left (piL1 hG S ΩD) (Real.sqrt_nonneg _) (pi1_blk hG ΩD) src1_nonneg
    (fun u hu J => pi1_act hG ΩD u hu J), fun Φ hΦ => (hx Φ hΦ).comp_left _⟩

/-- **`π` after an explicit family of `1`-forms.** -/
lemma HasFamE.pi_right {B : ℝ} {p : ℤ} {δ : ℝ} {I : Type} {ω : I → RWalk hD RW} {K : I → Quad S N → Forms →L[ℂ] Forms}
    {A : Quad S N → Forms →L[ℂ] Forms} (h : HasFamE G sourceKind1 sourceKind1 𝔔 B p δ P ω K A) :
    HasFamE G sourceKind1 sourceKind1 𝔔 (Real.sqrt N * B) p δ P ω (fun ι Φ => (K ι Φ).comp (piL1 hG S ΩD))
      (fun Φ => (A Φ).comp (piL1 hG S ΩD)) := by
  obtain ⟨b, hf, hx⟩ := h
  exact ⟨_, hf.comp_right (piL1 hG S ΩD) (Real.sqrt_nonneg _) (pi1_blk hG ΩD) (fun X J => pi1_rest hG ΩD X J)
    (fun u hu J => pi1_act hG ΩD u hu J), fun Φ hΦ => (hx Φ hΦ).comp_right _⟩

end Pi

variable {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]
variable {G : GaugeGroup N} (hG : G.LieInput)

set_option quotPrecheck false in
local notation "QD" => {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}
local notation "a0c" => (((SequenceAverages.a0 S : ℝ) : ℂ))

/-- **The configurations of the identity of `R_G`**: links and transports in `G^c`, `Δ'_𝖺(𝐔)` and the block kernel
invertible, and for every cube of `𝒟` the transports of its local sequence in `G^c` and its local operator and block
kernel invertible. -/
def GwGood (U : Config N (SequenceAverages.N0 S)) : Prop :=
  (∀ μ x, U μ x ∈ G.complexified) ∧
  (∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S U y x ∈ G.complexified) ∧
  IsUnit (CompressedInverse.ckern (piD (S.ef ⁻¹' ΩD)) (DeltaS S.toDomSeq U (Wf S U))) ∧
  IsUnit (ckern (piB S hG DD) (Mop (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 DD)
    (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U) (QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U))) ∧
  ∀ (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q),
    (let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y, Wf T U y x ∈ G.complexified) ∧
    IsUnit (CompressedInverse.ckern (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U))) ∧
    (let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let C := scalarCubeDir (S := S) hM hR hme heM hD q
      IsUnit (ckern (piB T hG C) (Mop (Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C)
        (Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U)
        (QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) U))))

/-- **`R_G` as the sum over the cubes of `𝒟`** of `K(h_□)G_□h_□ + P_{□,1}(h_□)G_□h_□ + D gwTerms 𝒢_□`. -/
theorem RG_eq_sum (U : Config N (SequenceAverages.N0 S)) (hU : GwGood hme heM hD hG U) :
    cl (WalkIdentities.RG (Asop S hG U) (Asop S hG U - DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 DD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'))
      (vectorCubeProjectionPart hM hR hme heM hD hG U) (fun q => HL (hWDir S hM hR hD q))
      (vectorCubeGreen hM hR hme heM hD hG U)) =
      ∑ q : QD, (cl (gwK hG hM hR hme heM hD U q.1) + cl (gwC hG hM hR hme heM hD U q.1) +
        (cl (D0L a0c U)).comp ((cl (gwTerms hG hM hR hme heM hD U q.2)).comp
          (cl (gwG hG hM hR hme heM hD U q.1)))) := by
  obtain ⟨hUc, hWS, hΔ, hKb, hcube⟩ := hU
  unfold WalkIdentities.RG
  rw [map_sum, ← Fintype.sum_subtype_add_sum_subtype (fun q => (toDomainsDirichlet S hM hR hD).InD q)]
  have hzero : ∀ q : {q : Cube S hM hR // ¬ (toDomainsDirichlet S hM hR hD).InD q},
      cl (WalkIdentities.Wfac (Asop S hG U) (Asop S hG U - DeltaAD S hG (fun _ => True)
        (fun W => LogM (W : Mat)) U 1 DD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'))
        (vectorCubeProjectionPart hM hR hme heM hD hG U q.1) (HL (hWDir S hM hR hD q.1)) *
          vectorCubeGreen hM hR hme heM hD hG U q.1 * HL (hWDir S hM hR hD q.1)) = 0 := by
    intro q
    have hw : hWDir S hM hR hD q.1 = 0 := by
      funext x
      simp [hWDir, Domains.hpu, q.2]
    have hz : HL (N := N) (hWDir S hM hR hD q.1) = 0 := by
      rw [hw]
      exact LinearMap.ext fun f => funext fun μ => funext fun x => by
        change ((0 : ℝ) : ℂ) • f μ x = 0
        simp
    rw [hz, mul_zero, map_zero]
  rw [Finset.sum_eq_zero fun q _ => hzero q, add_zero]
  refine Finset.sum_congr rfl fun q _ => ContinuousLinearMap.ext fun J => ?_
  obtain ⟨hWT, hKT, hKl⟩ := hcube q.1 q.2
  have h := gw_cube hG hM hR hme heM hD U q.2 hUc hWS hWT hΔ hKT hKb hKl J
  dsimp only at h
  simp only [LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_comp',
    Function.comp_apply]
  rw [h]

/-- **`π1_{Ω_D} = π`**: behind the projection onto the bonds of `Ω_D` the cut of the commutator term is not seen. -/
lemma piL1_gwKc (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR) :
    (piL1 hG S ΩD).comp (cl (gwKc hme heM hD hG U q)) = (piL1 hG S ΩD).comp (cl (gwK hG hM hR hme heM hD U q)) := by
  refine ContinuousLinearMap.ext fun J => funext fun μ => funext fun x => ?_
  show piL1 hG S ΩD (gwKc hme heM hD hG U q J) μ x = piL1 hG S ΩD (gwK hG hM hR hme heM hD U q J) μ x
  rw [piL1_apply, piL1_apply]
  by_cases hx : x ∈ bondsOf (S.ef ⁻¹' ΩD) μ
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, gwKc_of_mem hme heM hD hG U q J μ hx.1]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]

/-- **The family of `πR_Gπ`**, from a family of `Σ_□(K(h_□)G_□h_□ + P_{□,1}(h_□)G_□h_□ + D gwTerms 𝒢_□)` at the
configurations of the identity. -/
theorem gw_R_family {RW : ℕ} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {P : Quad S N → Prop}
    {B δ : ℝ} {I : Type} {ω : I → RWalk hD RW} {K : I → Quad S N → Forms →L[ℂ] Forms}
    (hF : HasFamE G sourceKind1 sourceKind1 𝔔 B 0 δ P ω K (fun Φ => ∑ q : QD, (cl (gwKc hme heM hD hG Φ.U q.1) +
      cl (gwC hG hM hR hme heM hD Φ.U q.1) + (cl (D0L a0c Φ.U)).comp ((cl (gwTerms hG hM hR hme heM hD Φ.U q.2)).comp
        (cl (gwG hG hM hR hme heM hD Φ.U q.1))))))
    (hPg : ∀ Φ, P Φ → GwGood hme heM hD hG Φ.U) :
    HasFamE G sourceKind1 sourceKind1 𝔔 (Real.sqrt N * (Real.sqrt N * B)) 0 δ P ω
      (fun ι Φ => (piL1 hG S ΩD).comp ((K ι Φ).comp (piL1 hG S ΩD))) (fun Φ => cl ((piF1 hG DD *
      WalkIdentities.RG (Asop S hG Φ.U) (Asop S hG Φ.U - DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'))
      (vectorCubeProjectionPart hM hR hme heM hD hG Φ.U) (fun q => HL (hWDir S hM hR hD q))
      (vectorCubeGreen hM hR hme heM hD hG Φ.U)) * piF1 hG DD)) := by
  refine ((hF.pi_right hG).pi_left hG).congr rfl fun Φ hΦ => ?_
  have hcut : (piL1 hG S ΩD).comp (∑ q : QD, (cl (gwKc hme heM hD hG Φ.U q.1) + cl (gwC hG hM hR hme heM hD Φ.U q.1) +
        (cl (D0L a0c Φ.U)).comp ((cl (gwTerms hG hM hR hme heM hD Φ.U q.2)).comp
          (cl (gwG hG hM hR hme heM hD Φ.U q.1))))) =
      (piL1 hG S ΩD).comp (∑ q : QD, (cl (gwK hG hM hR hme heM hD Φ.U q.1) +
        cl (gwC hG hM hR hme heM hD Φ.U q.1) + (cl (D0L a0c Φ.U)).comp
          ((cl (gwTerms hG hM hR hme heM hD Φ.U q.2)).comp (cl (gwG hG hM hR hme heM hD Φ.U q.1))))) := by
    rw [ContinuousLinearMap.comp_finsetSum, ContinuousLinearMap.comp_finsetSum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_add,
      ContinuousLinearMap.comp_add, piL1_gwKc hme heM hD hG Φ.U q.1]
  rw [← ContinuousLinearMap.comp_assoc, hcut, ← RG_eq_sum hme heM hD hG Φ.U (hPg Φ hΦ)]
  refine ContinuousLinearMap.ext fun J => ?_
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, LinearMap.coe_toContinuousLinearMap',
    Module.End.mul_apply, piL1]

end WalkFamilies
end CoreLean

end
