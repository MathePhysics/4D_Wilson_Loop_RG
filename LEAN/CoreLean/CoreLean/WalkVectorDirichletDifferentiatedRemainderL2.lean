import CoreLean.WalkVectorDirichletProjectionExteriorL2
import CoreLean.WalkVectorDirichletProjectionCommutatorL2
import CoreLean.WalkVectorDirichletEllipticL2

/-! Assembly of the block Hilbert–Schmidt bounds for the compressed
vector remainder with a difference on its source. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SFBounds SmallFieldBlocks
  SequenceOperators VecUnits BlockCalc CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms
local notation "block(" y ")" => Blk S.toDomSeq (S.toDomSeq.sc y) y
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

open scoped Classical in
/-- Compressing the bond form costs at most its norm on the retained
sites. On those sites the Lie projection is a Hilbert–Schmidt contraction. -/
theorem n2_restr_piF1_le (D : Set Fine) (Y : Finset Fine) (v : Forms) :
    n2 (restr (↑Y : Set Fine) (piF1 hG D v)) ≤
      n2 (restr (↑(Y.filter fun x => x ∈ D) : Set Fine) v) := by
  rw [n2_restr_finset, n2_restr_finset, Finset.sum_filter]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => ?_)
  by_cases hx : x ∈ D
  · rw [if_pos hx]
    refine Finset.sum_le_sum fun i _ => ?_
    change hs2 ((bondsOf D i).indicator (fun z => piProj hG (v i z)) x) ≤ _
    by_cases hb : x ∈ bondsOf D i
    · rw [Set.indicator_of_mem hb, ← hs_sq, ← hs_sq]
      exact pow_le_pow_left₀ (hs_nonneg _) (hs_proj_le hG _) 2
    · rw [Set.indicator_of_notMem hb]
      simpa [hs2, ntr] using hs2_nonneg (v i x)
  · rw [if_neg hx]
    refine le_of_eq (Finset.sum_eq_zero fun i _ => ?_)
    change hs2 ((bondsOf D i).indicator (fun z => piProj hG (v i z)) x) = 0
    have hn : x ∉ bondsOf D i := fun hb => hx hb.1
    rw [Set.indicator_of_notMem hn]
    simp [hs2, ntr]

open scoped Classical in
set_option maxHeartbeats 2000000 in
-- The three terms use the same field before the output projection.
/-- Assemble the projected vector factor estimate from the three
Hilbert–Schmidt inequalities on its actual field. The elliptic term
only needs to be estimated at the retained output sites. -/
theorem vector_dirichlet_factor_block_l2_of_terms
    (U : Config N (SequenceAverages.N0 S)) (hU : ∀ i x, U i x ∈ G.complexified)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (y : Bp S) (f : Forms) {E B C w : ℝ} :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := S.ef ⁻¹' ΩD
    let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
    let Y := block(y.1)
    let YD := Y.filter fun x => x ∈ D
    let h := hWDir S hM hR hD q
    let H := HL h
    let v := vectorCubeGreen hM hR hme heM hD hG U q (H f)
    let Q : Op := vectorDirichletDP hG T U Dl
    let A := Asop S hG U
    n2 (restr (↑YD : Set Fine) (H (A v) - A (H v))) ≤ E * w →
    n2 (restr (↑Y : Set Fine) ((vectorDirichletDP hG S U D - Q) (H v))) ≤ B * w →
    n2 (restr (↑Y : Set Fine) (projectionCutoffComm Q h v)) ≤ C * w →
    n2 (restr (↑Y : Set Fine) (piF1 hG D (vectorDirichletFactor hM hR hme heM hD hG U q f))) ≤
      (E + B + C) * w := by
  classical
  dsimp only
  intro hE hB hC
  let D := S.ef ⁻¹' ΩD
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let Q : Op := vectorDirichletDP hG T U (scalarCubeDir (S := S) hM hR hme heM hD q)
  let P := vectorDirichletDP hG S U D
  let Y := block(y.1)
  let YD := Y.filter fun x => x ∈ D
  let h := hWDir S hM hR hD q
  let H : Op := HL h
  let v := vectorCubeGreen hM hR hme heM hD hG U q (H f)
  let A := Asop S hG U
  let a := H (A v) - A (H v)
  let b := (P - Q) (H v)
  let c := projectionCutoffComm Q h v
  have hsplit : vectorDirichletFactor hM hR hme heM hD hG U q f = a + b + c :=
    vector_factor_dirichlet hG hM hR hme heM hD U hU q hq f
  rw [hsplit]
  refine (n2_restr_piF1_le hG D Y (a + b + c)).trans ?_
  have hsub : YD ⊆ Y := Finset.filter_subset _ _
  have h_add (u z : Forms) :
      restr (↑YD : Set Fine) (u + z) = restr (↑YD : Set Fine) u + restr (↑YD : Set Fine) z := by
    funext i x
    simp only [restr, Pi.add_apply]
    split_ifs <;> simp
  change n2 (restr (↑YD : Set Fine) (a + b + c)) ≤ _
  rw [h_add, h_add]
  have ha := n2_add (restr (↑YD : Set Fine) a) (restr (↑YD : Set Fine) b)
  have hc := n2_add (restr (↑YD : Set Fine) a + restr (↑YD : Set Fine) b) (restr (↑YD : Set Fine) c)
  refine hc.trans ((add_le_add ha le_rfl).trans ?_)
  refine (add_le_add (add_le_add hE ((n2_restr_mono hsub b).trans hB))
    ((n2_restr_mono hsub c).trans hC)).trans_eq ?_
  ring

set_option maxHeartbeats 1500000 in
-- The local compression absorbs the larger retained-domain projection.
/-- Inserting the global input projection does not change a retained
vector factor, including when the input is a differentiated source. -/
theorem vector_dirichlet_factor_input_pi (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) (f : Forms) :
    vectorDirichletFactor hM hR hme heM hD hG U q (piF1 hG (S.ef ⁻¹' ΩD) f) =
      vectorDirichletFactor hM hR hme heM hD hG U q f := by
  classical
  let D := S.ef ⁻¹' ΩD
  let C := scalarCubeDir (S := S) hM hR hme heM hD q
  let P := piF1 hG D
  let E := piF1 hG C
  let F := vectorCubeGreen hM hR hme heM hD hG U q
  let h := hWDir S hM hR hD q
  let H : Op := HL h
  have hCD : C ⊆ D := by
    dsimp only [C, scalarCubeDir]
    split_ifs
    · exact Set.inter_subset_left
    · exact Set.empty_subset _
  have hEP (v : Forms) : E (P v) = E v :=
    LinearMap.congr_fun (piF1_nested hG hCD).2 v
  have hF (v : Forms) : F (E v) = F v := cinv_P (piF1_idem hG C) v
  have hH : F (H (P f)) = F (H f) := by
    have h := (piF1_hmul hG D h f).symm
    change H (P f) = P (H f) at h
    rw [h, ← hF (P (H f)), hEP, hF]
  unfold vectorDirichletFactor
  simp only [Module.End.mul_apply]
  exact congrArg _ hH

set_option maxHeartbeats 1700000 in
-- Either endpoint of the backward stencil can put the source block in ptsB.
/-- The first cutoff annihilates the differentiated source when its
original block misses the cube's nearest-neighbour stencil. -/
theorem vector_dirichlet_cutoff_source_Dbw_zero_off
    (U : Config N (SequenceAverages.N0 S)) (q : (WalkBridge.toScales S hM hR).Idx)
    (p : Bp S) (hp : p ∉ ptsB hM hR q) (κ : Fin 4)
    (J : Forms) (hJ : SuppIn (↑(block(p.1)) : Set Fine) J) :
    HL (hWDir S hM hR hD q) (vectorDbw (SequenceAverages.a0 S : ℂ) U κ J) = 0 := by
  let h := hWDir S hM hR hD q
  funext i x
  by_cases hx : h x = 0
  · simp [HL_apply, hmul, hx, h]
  · have hn (t : Fine) (ht : Blocks.dinf x t ≤ 1) : t ∉ block(p.1) := by
      intro hb
      have hq : p.1 ∈ ptsQ hM hR (q := q) := Finset.mem_filter.mpr
        ⟨p.2, t, bc_of_mem_blk S.toDomSeq p.2 hb, x, ht, dir_cutoff_ne_zero hM hR hD hx⟩
      exact hp ((mem_ptsB hM hR).mpr hq)
    have hz := hJ i x (hn x (by rw [dinf_self'' S]; omega))
    have hz' := hJ i (x - unit _ κ) (hn _ (by
      have he := SFBounds.dinf_add_unit' S (x - unit _ κ) κ
      rwa [sub_add_cancel] at he))
    simp [HL_apply, hmul, vectorDbw_apply, Dbw, Ad, hz, hz']

set_option maxHeartbeats 2500000 in
-- The contributing cubes are counted at the source block, even for exterior output.
/-- Sum the compressed factor bounds for a physical backward source
difference. The nearest-neighbour support at the source gives the
48-cube factor on every original output block. -/
theorem vector_dirichlet_remainder_source_Dbw_l2_of_factors
    (U : Config N (SequenceAverages.N0 S)) (hM3 : 3 ≤ S.mM)
    (y p : Bp S) (κ : Fin 4) (J : Forms) (hJ : SuppIn (↑(block(p.1)) : Set Fine) J)
    {B σ : ℝ} (hB : 0 ≤ B) :
    let D := S.ef ⁻¹' ΩD
    let P : Op := piF1 hG D
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U
    let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
    let A := Asop S hG U
    let R := P * WalkIdentities.RG A (A - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U) H F * P
    let Jd := vectorDbw (SequenceAverages.a0 S : ℂ) U κ J
    let W := B / ((S.L : ℝ) ^ S.mM * (SequenceAverages.a0 S * aB S y)) *
      Real.exp (-(σ * S.dF y.1 p.1)) * n2 J
    (∀ q, (toDomainsDirichlet S hM hR hD).InD q → p ∈ ptsB hM hR q →
      n2 (restr (↑(block(y.1)) : Set Fine) (P (vectorDirichletFactor hM hR hme heM hD hG U q Jd))) ≤ W) →
    n2 (restr (↑(block(y.1)) : Set Fine) (R Jd)) ≤ 48 * W := by
  classical
  dsimp only
  intro hFactor
  let D := S.ef ⁻¹' ΩD
  let P := piF1 hG D
  let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
  let F := vectorCubeGreen hM hR hme heM hD hG U
  let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  let A := Asop S hG U
  let R := P * WalkIdentities.RG A (A - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U) H F * P
  let Jd := vectorDbw (SequenceAverages.a0 S : ℂ) U κ J
  let W := B / ((S.L : ℝ) ^ S.mM * (SequenceAverages.a0 S * aB S y)) *
    Real.exp (-(σ * S.dF y.1 p.1)) * n2 J
  let Y := block(y.1)
  let Q (q : (WalkBridge.toScales S hM hR).Idx) := vectorDirichletFactor hM hR hme heM hD hG U q
  have hW : 0 ≤ W := by
    have ha := SequenceAverages.a0_pos S
    have hab := aB_pos S y
    have hJ₂ := n2_nonneg J
    dsimp only [W]
    positivity
  have hYz : n2 (restr (↑Y : Set Fine) (0 : Forms)) = 0 := by
    rw [n2_restr_finset]
    simp [hs2, ntr]
  have hCutZero (q : (WalkBridge.toScales S hM hR).Idx) (hz : H q Jd = 0) : Q q Jd = 0 := by
    change WalkIdentities.Wfac A (A - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U q)
      (H q) (F q (H q Jd)) = 0
    rw [hz, map_zero, map_zero]
  have hTerm (q : (WalkBridge.toScales S hM hR).Idx) :
      n2 (restr (↑Y : Set Fine) (P (Q q Jd))) ≤ if p ∈ ptsB hM hR q then W else 0 := by
    by_cases hp : p ∈ ptsB hM hR q
    · rw [if_pos hp]
      by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
      · exact hFactor q hq hp
      · have hz : H q Jd = 0 := by
          funext i x
          change (hWDir S hM hR hD q x : ℂ) • Jd i x = 0
          simp [hWDir, Domains.hpu, hq]
        rw [hCutZero q hz, map_zero, hYz]
        exact hW
    · have hz : H q Jd = 0 := vector_dirichlet_cutoff_source_Dbw_zero_off hM hR hD U q p hp κ J hJ
      rw [if_neg hp, hCutZero q hz, map_zero, hYz]
  have hsum : R Jd = ∑ q, P (Q q Jd) := by
    change P (WalkIdentities.RG A (A - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U)
      H F (P Jd)) = _
    unfold WalkIdentities.RG
    rw [LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    change P (Q q (P Jd)) = P (Q q Jd)
    rw [vector_dirichlet_factor_input_pi hG hM hR hme heM hD U q Jd]
  have hre : restr (↑Y : Set Fine) (R Jd) = ∑ q, restr (↑Y : Set Fine) (P (Q q Jd)) := by
    rw [hsum]
    funext i x
    simp only [restr, Finset.sum_apply]
    split_ifs <;> simp
  change n2 (restr (↑Y : Set Fine) (R Jd)) ≤ 48 * W
  rw [hre]
  refine (Finset.le_sum_of_subadditive (fun v : Forms => n2 v) n2_zero.le n2_add _ _).trans ?_
  refine (Finset.sum_le_sum fun q _ => hTerm q).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hc : (((Finset.univ.filter fun q : (WalkBridge.toScales S hM hR).Idx =>
      p ∈ ptsB hM hR q).card : ℕ) : ℝ) ≤ 48 := by exact_mod_cast card_ptsB_le hM hR hM3 p
  exact mul_le_mul_of_nonneg_right hc hW

end WalkLocal
end CoreLean
