module

public import CoreLean.SBW41
public import CoreLean.SBW32
public import CoreLean.SBW31
public import CoreLean.SBW20

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: the family of `𝓘_□`

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "terms of one cube" (l. 9933): "By Lemma `walk-calculus`(i),
with the radius `0` for the first three and `2` for the last two, the five operators form families of walk terms on
`𝔔_w` with these constants." This module holds the common inputs and the first of the five families.
* `CubeIn`: the cone conditions and the three local kernel units of `cube_inputs_adm` at a configuration;
* `cubeT_RM`, `cubeT_mM`, `cubeT_nT`: the conditions on the local sequence `cubeT` (`R_T L^{m_T} = L^e`, `m_T = m'`);
* `qsmall_le`: a quadruple of `QSmall c_w 9 □` with `c_w ≤ c` is small on `□̃⁹` with `α + α₁ ≤ c`;
* `hb_zero`: the zero operator has every block bound with `b ≥ 0`;
* `IE_family`: the family of `𝓘_□E = h_□C_□h_□E` with the radius `0`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SFAnalytic CompressedInverse SequenceSymmetry SmallFieldDecay RelativeAverage
open scoped Classical

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The zero operator has every block bound** with a nonnegative constant, for kinds whose block norm of `0` is `0`. -/
lemma hb_zero {S : SeqDom} {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] (κ₁ : ObjKind (N := N) (S := S) E₁) (κ₂ : ObjKind (N := N) (S := S) E₂)
    (hz : ∀ U y, κ₂.blk U 0 y = 0) (hn : ∀ U f y, 0 ≤ κ₁.blk U f y) {b : ℝ} (hb : 0 ≤ b) (p : ℤ) (δ : ℝ)
    (U : Config N (SequenceAverages.N0 S)) (X : Set (Site (SequenceAverages.N0 S))) :
    HasBlockBound κ₁ κ₂ U ((0 : E₁ →L[ℂ] E₂) : E₁ → E₂) X b p δ := by
  refine ⟨fun f => rfl, fun f y _ => by simp [hz], fun f y _ => ?_⟩
  simp only [ContinuousLinearMap.zero_apply, hz]
  exact mul_nonneg (mul_nonneg hb (zpow_nonneg (vectorBlockSpacing_pos S y.1).le _))
    (Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (hn _ _ _))

omit [NeZero N] in
lemma pointData_zero {S : SeqDom} (U : Config N (SequenceAverages.N0 S)) (y : Bp S) :
    (pointDataKind (N := N) (S := S)).blk U 0 y = 0 := by
  simp [pointDataKind]

omit [NeZero N] in
lemma pointData_nonneg {S : SeqDom} (U : Config N (SequenceAverages.N0 S)) (f : Site (SequenceAverages.N0 S) → Mat)
    (y : Bp S) : 0 ≤ (pointDataKind (N := N) (S := S)).blk U f y :=
  norm_nonneg _

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)
local notation "DD" => S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))

/-- The cone conditions and the three local kernel units of `cube_inputs_adm` at a configuration. -/
def CubeIn {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (U : Config N (SequenceAverages.N0 S)) : Prop :=
  ConeHyp q U ∧
  IsUnit (ckern (piF0 hG (scalarCubeDir (S := S) hM hR hme heM hD q))
    (DeltaP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (fun _ => True) (fun W => LogM (W : Mat)) U 1)) ∧
  IsUnit (ckern (piB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG
      (scalarCubeDir (S := S) hM hR hme heM hD q))
    (Mop (Gp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG (fun _ => True)
        (fun W => LogM (W : Mat)) U 1 (scalarCubeDir (S := S) hM hR hme heM hD q))
      (Qpseq (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (fun _ => True) (fun W => LogM (W : Mat)) U)
      (QpseqStar (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (fun _ => True)
        (fun W => LogM (W : Mat)) U))) ∧
  IsUnit (ckern (piD (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
    (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
      (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U)))

include hme heM in
omit [NeZero N] in
/-- `R_T L^{m_T} = L^e` for the local sequence of a cube. -/
lemma cubeT_RL {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) :
    (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R *
      (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM = S.L ^ e := by
  change S.L ^ (e - m') * S.L ^ m' = S.L ^ e
  rw [← pow_add]
  congr 1
  omega

include hme heM in
omit [NeZero N] in
/-- **`2L ≤ R_T L^{m_T}`** for the local sequence of a cube, `e ≥ 2`. -/
lemma cubeT_RM {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e) :
    2 * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ≤
      (((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R *
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^
          (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM : ℕ) : ℝ) := by
  rw [cubeT_RL hme heM hD hq]
  have hL : 3 ≤ S.L := S.three_le_L
  have h2 : S.L ^ 2 ≤ S.L ^ e := Nat.pow_le_pow_right (by omega) he
  have h3 : 2 * S.L ≤ S.L ^ 2 := by nlinarith
  have : 2 * S.L ≤ S.L ^ e := h3.trans h2
  change 2 * (S.L : ℝ) ≤ ((S.L ^ e : ℕ) : ℝ)
  exact_mod_cast this

include hme heM in
omit [NeZero N] in
/-- `m_T = m'` for the local sequence of a cube, so `2 ≤ m_T` when `2 ≤ m'`. -/
lemma cubeT_mM {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (hm2 : 2 ≤ m') :
    2 ≤ (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM :=
  hm2

include hme heM in
omit [NeZero N] in
/-- The size condition of the torus of the local sequence of a cube, `2 ≤ m'`. -/
lemma cubeT_nT {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (hm2 : 2 ≤ m') :
    ∀ l, 4 * hS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) + 4 ≤
      MultiscaleAverages.nn (hS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mT
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).k l :=
  hn_of_mM _ (cubeT_mM hme heM hD hq hm2)

omit [NeZero N] in
/-- **A quadruple of `QSmall c_w 9 □` with `c_w ≤ c` is small on `□̃⁹` with `α + α₁ ≤ c`.** -/
lemma qsmall_le {G : GaugeGroup N} {cw c : ℝ} (hcw : cw ≤ c) {q : Cube S hM hR} {Φ : Quad S N}
    (hΦ : Φ ∈ QSmall G cw 9 q) :
    ∃ α α₁ : ℝ, 0 ≤ α ∧ 0 ≤ α₁ ∧ α + α₁ ≤ c ∧ smallCfg G q.1 (enl q 9) Φ.U α α₁ := by
  obtain ⟨α, α₁, hα, hα₁, hlt, hs⟩ := hΦ
  exact ⟨α, α₁, hα, hα₁, (hlt.trans_le hcw).le, hs⟩

/-- **The family of `𝓘_□E = h_□C_□h_□E`** with the radius `0`, from the cone conditions and the units and the block
bound at the configurations small on `□̃⁹` with `α + α₁ ≤ c`, for `c_w ≤ c`. -/
theorem IE_family (G : GaugeGroup N) (hG : G.LieInput) (he : 2 ≤ e) (hm2 : 2 ≤ m')
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) (RW : ℕ) {cw c b θ : ℝ} (hcw : cw ≤ c)
    (hb : 0 ≤ b) (hθ : 0 < θ)
    (hIn : ∀ (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
      (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → smallCfg G q.1 (enl q 9) U α α₁ → CubeIn hme heM hD hG hq U)
    (hHB : ∀ (q : Cube S hM hR) (_ : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
      (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → smallCfg G q.1 (enl q 9) U α α₁ →
      HasBlockBound (pointDataKind (N := N) (S := S)) pointDataKind U
        (hCDir S hM hR hD q * blockDirichletLocalInv hM hR hme heM hD hG U q * hCDir S hM hR hD q *
          blockSiteCorner hG S DD : Op) (enl q 4) b (-4) θ) :
    ∃ ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW,
      (∀ q, (ω q).cubes = [(q.1, 0)]) ∧
      IsWalkFamily G pointDataKind pointDataKind (Qw (hM := hM) (hR := hR) (N := N) G cw) b (-4) θ ω (fun _ => b)
        (fun q => oneCubeT (hD := hD) (fun q _ U => (hCDir S hM hR hD q * blockDirichletLocalInv hM hR hme heM hD hG U q *
          hCDir S hM hR hD q * blockSiteCorner hG S DD : Op)) q.1) ∧
      ∀ Φ, Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) Set.univ Φ →
        IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) =>
          oneCubeT (hD := hD) (fun q _ U => (hCDir S hM hR hD q * blockDirichletLocalInv hM hR hme heM hD hG U q *
            hCDir S hM hR hD q * blockSiteCorner hG S DD : Op)) q.1) Φ
          (∑ q ∈ Finset.univ.filter (fun q => (toDomainsDirichlet S hM hR hD).InD q),
            oneCubeT (hD := hD) (fun q _ U => (hCDir S hM hR hD q * blockDirichletLocalInv hM hR hme heM hD hG U q *
              hCDir S hM hR hD q * blockSiteCorner hG S DD : Op)) q Φ) := by
  have hn2 : ∀ l, 4 * hS S + 2 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l := fun l => by have := hnn l; omega
  refine one_cube_family G 0 (Nat.zero_le _) pointDataKind pointDataKind cw b (-4) θ hb hθ
    (pointData_nonneg) (fun _ _ => rfl) (fun _ _ => rfl)
    (hb_zero _ _ pointData_zero pointData_nonneg hb (-4) θ) _ ?_ ?_ ?_ ?_
  · -- locality
    intro q hq U U' hUU
    rw [localInv_loc hme heM hD hG hq he (cubeT_RM hme heM hD hq he) (cubeT_nT hme heM hD hq hm2) U U' hUU]
  · -- holomorphy
    intro q hq U v hΦ f
    obtain ⟨α, α₁, hα, hα₁, hc, hs⟩ := qsmall_le hcw hΦ
    obtain ⟨hQG, hKF, hKM, -⟩ := hIn q hq _ α α₁ hα hα₁ hc hs
    exact IE_analyticAt hme heM hD hG hq he (cubeT_mM hme heM hD hq hm2) U v hQG hKF hKM f
  · -- covariance
    intro q hq Φ u hu hΦ hΦ' f
    obtain ⟨α, α₁, hα, hα₁, hc, hs⟩ := qsmall_le hcw hΦ
    obtain ⟨β, β₁, hβ, hβ₁, hc', hs'⟩ := qsmall_le hcw hΦ'
    exact IE_gauge hme heM hD hG hq he hn2 Φ.U u hu (hIn q hq _ α α₁ hα hα₁ hc hs).1
      (hIn q hq _ β β₁ hβ hβ₁ hc' hs').1 f
  · -- the block bound
    intro q hq Φ hΦ
    obtain ⟨α, α₁, hα, hα₁, hc, hs⟩ := qsmall_le hcw hΦ
    exact hHB q hq Φ.U α α₁ hα hα₁ hc hs

end WalkFamilies
end CoreLean

end
