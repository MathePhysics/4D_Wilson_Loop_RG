module

public import CoreLean.SupW21
public import CoreLean.LocalUnitsII
public import CoreLean.WalkAS3

@[expose] public section

/-! # The inputs of the averages for the families of `lem:sup-walks`

BALABAN_CORE.tex, l. 9917 (proof of `lem:sup-walks`, the averages): "the values of the terms vanish outside the support
of the function `h` of their first cube, and they depend on the argument on the support of that of their last cube … By
Lemma `block-average-transports`, whose hypotheses hold at the admissible pairs by Theorem `walks`(iii)". The terms
`fac·𝒟G'_ω` vanish on the blocks of the points of `𝐁` outside `□̃⁴` of the first cube at every configuration
(`supD_hvan`, from `supD_vanish` and `zero_of_blk_zero`) and read their argument through `h` of the last cube, at the
sites whose block centres lie in `□̃⁴` of it (`supD_hread`, from `walkTerm_eq_mul_last` and `bc_mem_enl4`). At a
quadruple admissible for `𝔔_w` on `X(ω)`, the quadruple is small on `□̃⁹` of every cube of radius `0` of `ω`
(`adm_small`), so the transports of the blocks of the points of `𝐁` in `□̃⁴` of the cube at most double the norms
(`adm_W2`, from `Wf_double_small` in the form `hcW`) and the cone conditions hold there (`adm_QG`, from
`qgood_pts_of_cone` and the cone conditions on the cube). -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- A source whose block norm vanishes at `y` vanishes on the block of `y`. -/
lemma zero_of_blk_zero (U : Config N (SequenceAverages.N0 S)) (g : Fine → Mat) {y : Bp S}
    (h : (sourceKind (N := N) (S := S)).blk U g y = 0) {x : Fine} (hx : x ∈ blockOf y) : g x = 0 := by
  have h1 := le_supSet (fun _ : Unit => g) (blockOf y : Set Fine) () (Finset.mem_coe.2 hx)
  have h2 : ‖g x‖ ≤ 0 := h1.trans (le_of_eq h)
  exact norm_le_zero_iff.1 h2

variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

/-- **`fac·𝒟G'_ω` vanishes on the blocks of the points of `𝐁` outside `□̃⁴` of the first cube**, at every
configuration. -/
lemma supD_hvan {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))] (hM₃ : 3 ≤ S.mM) {RW : ℕ}
    (𝒟 : Option (Bool × Fin 4)) (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR)
    (l : List (Cube S hM hR)) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hc : List.IsChain (scalarDirichletAdjacent hM hR hD) (q :: l)) (f : Fine → Mat) (y : Bp S)
    (hy : y.1 ∉ enl (scalarWalk hD RW Fact.out q l hq hc).first.1 4) (x : Fine) (hx : x ∈ blockOf y) :
    LinearMap.toContinuousLinearMap (supFac S 𝒟 • (diffSel U 𝒟 *
      WalksG.walkTerm (DeltaS S.toDomSeq U (Wf S U)) (hCDir (N := N) S hM hR hD)
        (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r)) (scalarCubeOp hM hR hme heM hD U r))
        q l)) f x = 0 := by
  rw [scalarWalk_first] at hy
  exact zero_of_blk_zero U _ (supD_vanish hme heM hD hM₃ U 𝒟 q l f hy) hx

omit [NeZero N] in
/-- **`fac·𝒟G'_ω` reads its argument at the sites whose block centres lie in `□̃⁴` of the last cube.** -/
lemma supD_hread {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))] {RW : ℕ}
    (𝒟 : Option (Bool × Fin 4)) (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR)
    (l : List (Cube S hM hR)) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hc : List.IsChain (scalarDirichletAdjacent hM hR hD) (q :: l)) (g g' : Fine → Mat)
    (h : ∀ x, SmallFieldBlocks.bc S.toDomSeq x ∈ enl (scalarWalk hD RW Fact.out q l hq hc).last.1 4 →
      g x = g' x) :
    LinearMap.toContinuousLinearMap (supFac S 𝒟 • (diffSel U 𝒟 *
      WalksG.walkTerm (DeltaS S.toDomSeq U (Wf S U)) (hCDir (N := N) S hM hR hD)
        (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r)) (scalarCubeOp hM hR hme heM hD U r))
        q l)) g =
    LinearMap.toContinuousLinearMap (supFac S 𝒟 • (diffSel U 𝒟 *
      WalksG.walkTerm (DeltaS S.toDomSeq U (Wf S U)) (hCDir (N := N) S hM hR hD)
        (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r)) (scalarCubeOp hM hR hme heM hD U r))
        q l)) g' := by
  rw [scalarWalk_last] at h
  have hlD := lastCube_inD q l hq hc
  obtain ⟨B, hB⟩ := walkTerm_eq_mul_last (DeltaS S.toDomSeq U (Wf S U)) (hCDir (N := N) S hM hR hD)
    (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r)) (scalarCubeOp hM hR hme heM hD U r)) q l
  have hH : hCDir (N := N) S hM hR hD (WalksG.lastCube q l) g =
      hCDir (N := N) S hM hR hD (WalksG.lastCube q l) g' := by
    funext x
    change (hWDir S hM hR hD (WalksG.lastCube q l) x : ℂ) • g x =
      (hWDir S hM hR hD (WalksG.lastCube q l) x : ℂ) • g' x
    by_cases h0 : hWDir S hM hR hD (WalksG.lastCube q l) x = 0
    · rw [h0, Complex.ofReal_zero, zero_smul, zero_smul]
    · rw [h x (bc_mem_enl4 hD hlD h0)]
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply, mul_apply_eq_comp, hB, hH]

omit [NeZero N] in
/-- **A quadruple admissible for `𝔔_w` on `X(ω)` is small on `□̃⁹` of every cube of radius `0` of `ω`.** -/
lemma adm_small {G : GaugeGroup N} {cw : ℝ} {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD}
    {RW : ℕ} (ω : RWalk hD RW) (Φ : Quad S N)
    (hΦ : Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) ω.X Φ) (z : Cube S hM hR)
    (hz : (z, 0) ∈ ω.cubes) : Φ ∈ QSmall G cw 9 z := by
  obtain ⟨hzD, -⟩ := ω.mem (z, 0) hz
  have hX : enl z (0 + 9) ⊆ ω.X := by
    intro x hx
    simp only [RWalk.X, Set.mem_iUnion]
    exact ⟨(z, 0), hz, hx⟩
  have hQ := hΦ z 0 hzD (Nat.zero_le _) hX
  simp only [Qw, if_pos rfl] at hQ
  exact hQ

omit [NeZero N] in
/-- **The transports of the blocks of the points of `𝐁` in `□̃⁴` of a cube of radius `0` of an admissible walk at most
double the norms**, given `Wf_double_small` in the form `hcW` with `c_w ≤ c_W`. -/
lemma adm_W2 {G : GaugeGroup N} {cw cW : ℝ} (hcwW : cw ≤ cW)
    (hcW : ∀ {j : ℕ} {Q : Set (Site (SequenceAverages.N0 S))} {U0 : Config N (SequenceAverages.N0 S)}
      {B : Form1 N (SequenceAverages.N0 S)} {α α₁ : ℝ}, 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ cW →
      RetainedUnit.SmallWith G S j Q U0 B α α₁ → ∀ U : Config N (SequenceAverages.N0 S),
      (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → U μ x = AverageHolo.moveC U0 B μ x) →
      ∀ y ∈ SmallFieldBlocks.detB S.toDomSeq, S.toDomSeq.sc y ≤ j + 1 →
      (∀ z, Blocks.dinf z y ≤ S.L ^ S.toDomSeq.sc y → z ∈ Q) →
      ∀ (x : Site (SequenceAverages.N0 S)) (Z : Mat),
        ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} (ω : RWalk hD RW) (Φ : Quad S N)
    (hΦ : Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) ω.X Φ) (z : Cube S hM hR)
    (hz : (z, 0) ∈ ω.cubes) :
    ∀ y ∈ SmallFieldBlocks.detB S.toDomSeq, y ∈ enl z 4 → ∀ (x : Fine) (Z : Mat),
      ‖Ad (Wf S Φ.U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S Φ.U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖ := by
  intro y hy hy4 x Z
  obtain ⟨hzD, -⟩ := ω.mem (z, 0) hz
  obtain ⟨α, α₁, hα, hα₁, hlt, U0, B, hUB, hSW⟩ := adm_small ω Φ hΦ z hz
  obtain ⟨hsc, hball, -, -⟩ := near_facts hD hzD hy hy4
  exact hcW hα hα₁ (hlt.le.trans hcwW) hSW Φ.U hUB y hy hsc hball x Z

omit [NeZero N] in
/-- **The cone conditions at the points of `𝐁` in `□̃⁴` of a cube of radius `0` of an admissible walk.** -/
lemma adm_QG {G : GaugeGroup N} {cw : ℝ} {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD}
    {RW : ℕ} (hcone : ∀ (ω : RWalk hD RW) (Φ : Quad S N),
      Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) ω.X Φ →
      ∀ z : Cube S hM hR, (z, 0) ∈ ω.cubes → ConeHyp (hM := hM) (hR := hR) z Φ.U)
    (ω : RWalk hD RW) (Φ : Quad S N) (hΦ : Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) ω.X Φ)
    (z : Cube S hM hR) (hz : (z, 0) ∈ ω.cubes) :
    ∀ y (hy : y ∈ SmallFieldBlocks.detB S.toDomSeq), y ∈ enl z 4 →
      SFCov.QGood1 (hS S) S.mT S.k Φ.U (S.toDomSeq.sc y) 0 (crd S (S.toDomSeq.sc y) (S.ef y)) := by
  intro y hy hy4
  obtain ⟨hzD, -⟩ := ω.mem (z, 0) hz
  exact qgood_pts_of_cone hD hzD (hcone ω Φ hΦ z hz) hy hy4

end CoreLean.WalkFamilies
