module

public import CoreLean.RetainedStraddlingRegularity
public import CoreLean.RetainedInteriorParentChain

@[expose] public section

/-! The scaled downward step for the interior-averages chain. -/

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedInteriorAveragesStep

open Lattices SeqDom SequenceAverages MultiscaleAverages LevelsBridge
  LatticePaths LatticeKappa BlockPaths RelativeAverage AxialReference
  RetainedGauge RetainedAxialSmallness RetainedCloseTransports RetainedInteriorStraddling
  RetainedRegionalRegularAverages RetainedStraddlingRegularity RetainedInteriorParentChain

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)

/-- The distance between the two averaged values on a positive level bond. -/
def levelDelta (S : SeqDom) (U₀ U : Cfg[S]) (j : ℕ) (x : Level[S,j]) (ν : Fin 4) : ℝ :=
  ‖((averaged S U j ν x * (averaged S U₀ j ν x)⁻¹ : GLN) : Mat) - 1‖

/-- The bond differences along the upward chain, indexed from its first bond. -/
def chainDelta (S : SeqDom) (U₀ U : Cfg[S]) (n : ℕ) (x : Level[S,n]) (ν : Fin 4)
    (l : ℕ) : ℝ :=
  levelDelta S U₀ U (n + l) (chainSite S n x l) ν

private theorem axial_smallness_local {n : ℕ} [NeZero n] {G : GaugeGroup N}
    {h : ℕ} {cax : ℝ} (hAx : MeanAxialSmallnessAt G h cax)
    (W₀ W : Config N n) (z : Site n) (μ : Fin 4) (a e : ℝ) :
    let L : ℝ := (2 * h + 1 : ℕ)
    let B := twoBlocks z h μ
    4 * h + 4 ≤ n → LocalGaugeField G B W₀ → LocalGaugeField G B W →
    0 ≤ a → a + e ≤ cax →
    BlockHolonomies.PlaqBoundHS W₀ B (a / L ^ 2) →
    BlockHolonomies.PlaqBoundHS W B (a / L ^ 2) →
    (∀ x : Pts h, trans W z h x = trans W₀ z h x) →
    (∀ x : Pts h, trans W (nextCentre z h μ) h x = trans W₀ (nextCentre z h μ) h x) →
    ‖((avgM W z μ h * (avgM W₀ z μ h)⁻¹ : GLN) : Mat) - 1‖ ≤ e →
    ∀ b : Bond n, b.site ∈ B → b.plus ∈ B →
      ‖((W.val b * (W₀.val b)⁻¹ : GLN) : Mat) - 1‖ ≤ 59 * Real.sqrt N * a + e := by
  intro L B hn hW₀ hW ha hSmall hP₀ hP hLeft hRight hRel b hb hb'
  have hBox (x : Site n) (hx : Bm z h x ∨ Bp z h μ x) : x ∈ B := by
    exact ⟨rep z h x, hx.elim inBox_M inBox_P, (StraightExtension.ofs_rep z h x).symm⟩
  have hMean (F : Config N n) : avgM (extend B F) z μ h = avgM F z μ h := by
    apply avgM_local (by omega : 4 * h + 2 ≤ n)
    intro ν x hx hx'
    exact extend_val F ⟨x, ν, true⟩ (hBox x hx) (hBox _ hx')
  have hCurv (F : Config N n) (hF : BlockHolonomies.PlaqBoundHS F B (a / L ^ 2)) :
      BlockHolonomies.PlaqBoundHS (extend B F) B (a / L ^ 2) := by
    intro u v x hx
    rw [extend_plaq F hx]
    exact hF u v x hx
  have H := hAx (extend B W₀) (extend B W) z μ a e hn
    (extend_isGField hW₀) (extend_isGField hW) ha hSmall (hCurv W₀ hP₀) (hCurv W hP)
    (fun x => by
      change trans (extend B W) z h x = trans (extend B W₀) z h x
      rw [extend_trans_of_subset W z h x (left_subset z h μ),
        extend_trans_of_subset W₀ z h x (left_subset z h μ)]
      exact hLeft x)
    (fun x => by
      change trans (extend B W) (nextCentre z h μ) h x =
        trans (extend B W₀) (nextCentre z h μ) h x
      rw [extend_trans_of_subset W _ h x (right_subset z h μ),
        extend_trans_of_subset W₀ _ h x (right_subset z h μ)]
      exact hRight x)
    (by rw [hMean W, hMean W₀]; exact hRel) b hb hb'
  rw [extend_val W b hb hb', extend_val W₀ b hb hb'] at H
  exact H

theorem level_size (S : SeqDom) {j : ℕ} (hj : j < S.k) :
    4 * hS S + 4 ≤ nn (hS S) S.mT S.k j := by
  have hExp : 2 ≤ S.mT + (S.k - j) := by have := S.one_le_mT; omega
  have hPow := Nat.pow_le_pow_right S.Lpos hExp
  have hL := L_eq S
  have h3 := S.three_le_L
  rw [nn, ← L_eq]
  nlinarith only [hL, h3, hPow]
-- Supply the scaled plaquettes on the parent block and the exact next-bond average.
/-- The actual downward estimate on an interior parent chain. The fine
averaging regions lie in the penultimate domain of the chain. -/
theorem retained_interior_chain_step_from_parent [NeZero N] {G : GaugeGroup N}
    (S : SeqDom) (U₀ U : Cfg[S]) {cax α₀ : ℝ}
    (hSmall : MeanAxialSmallnessAt G (hS S) cax)
    (hU₀ : ParentAveragingChart S G U₀ α₀) (hU : ParentAveragingChart S G U α₀)
    (hα₀ : 0 ≤ α₀) (hAx : InAxialGauge S .mean U₀ U)
    {n r : ℕ} (hr : n + r ≤ S.k) (x : Level[S,n]) (ν : Fin 4)
    (hSteps : ∀ i < r, Continues S (n + i) (chainSite S n x i) ν)
    {i : ℕ} (hi : i < r) :
    let δ := chainDelta S U₀ U n x ν
    let a := 2 * (S.L : ℝ) ^ 2 * α₀ * (((S.L : ℝ) ^ 2)⁻¹) ^ (r - 1 - i)
    a + δ (i + 1) ≤ cax →
      δ i ≤ 59 * Real.sqrt N * a + δ (i + 1) := by
  intro δ a hStep
  have hj : n + i < S.k := by omega
  let j := n + i
  let t := chainSite S n x i
  let y := parent S j t
  let z := up (hS S) S.mT S.k j y
  let B := twoBlocks z (hS S) ν
  let W₀ := averaged S U₀ j
  let W := averaged S U j
  let yTop := levelPoint S (n + r) (chainSite S n x r)
  have hParent : levelPoint S (j + 1) y ∈ S.Ω (j + 1) ∧
      levelPoint S (j + 1) (y + unit _ ν) ∈ S.Ω (j + 1) :=
    parent_bond_interior S hj t ν (hSteps i hi)
  have hTop : yTop ∈ S.Ω (n + r) :=
    (parent_chain_origins_interior S hr x ν hSteps (by omega : 0 < r) le_rfl).1
  have hDist : dist (levelPoint S (j + 1) y) yTop ≤
      sp S.L S.k (n + r) - sp S.L S.k (j + 1) :=
    parent_chain_origin_distance S hr x (i := i + 1) (by omega)
  have hMono : sp S.L S.k (j + 1) ≤ sp S.L S.k (n + r) := S.sp_mono (by dsimp [j]; omega)
  have hRoom : dist (levelPoint S (j + 1) y) yTop ≤ 3 / 2 * sp S.L S.k (n + r) := by
    linarith only [hDist,Lattices.sp_pos (k := S.k) S.Lpos (j + 1),hMono]
  have hje : j + 1 ≤ n + r := by dsimp only [j]; omega
  obtain ⟨_, hW₀, hP₀⟩ := hU₀.regular hje hr y ν yTop hTop hRoom
  obtain ⟨_, hW, hP⟩ := hU.regular hje hr y ν yTop hTop hRoom
  have hD : n + r - 1 - j = r - 1 - i := by dsimp only [j]; omega
  have hScale : a / (((2 * hS S + 1 : ℕ) : ℝ) ^ 2) =
      2 * α₀ * (((S.L : ℝ) ^ 2)⁻¹) ^ (n + r - 1 - j) := by
    rw [hD, ← L_eq]
    have hLpos : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
    dsimp [a]
    field_simp [hLpos.ne']
  have hAxl := axis_at_interior_parent S U₀ U hAx hj y hParent.1
  have hAxr := axis_at_interior_parent S U₀ U hAx hj (y + unit _ ν) hParent.2
  have hEnd : nextCentre z (hS S) ν = up (hS S) S.mT S.k j (y + unit _ ν) :=
    SFCov.ofs_up_single _ _ _ _ hj y ν
  have hyR : parent S j (t + unit _ ν) = y + unit _ ν :=
    (parent_neighbour S hj t ν).resolve_left (hSteps i hi).2.2
  have hf₀ : t ∈ block z (hS S) := by
    obtain ⟨v, hv, ht⟩ := parent_offset S hj t
    exact ⟨v, hv, ht⟩
  have hf₁ : t + unit _ ν ∈ block (nextCentre z (hS S) ν) (hS S) := by
    obtain ⟨v, hv, ht⟩ := parent_offset S hj (t + unit _ ν)
    rw [hyR, ← hEnd] at ht
    exact ⟨v, hv, ht⟩
  have hCanon (F : Cfg[S]) : avgM (averaged S F j) z ν (hS S) = averaged S F (j + 1) ν y :=
    (Mcfg_LogM (hS S) S.mT S.k j (averaged S F j) ν y).symm
  have hRel : ‖((avgM W z ν (hS S) * (avgM W₀ z ν (hS S))⁻¹ : GLN) : Mat) - 1‖ ≤
      δ (i + 1) := by
    change ‖((avgM (averaged S U j) z ν (hS S) *
      (avgM (averaged S U₀ j) z ν (hS S))⁻¹ : GLN) : Mat) - 1‖ ≤ _
    rw [hCanon U, hCanon U₀]
    exact le_rfl
  exact axial_smallness_local hSmall W₀ W z ν a (δ (i + 1))
    (level_size S hj) hW₀ hW (by dsimp [a]; positivity) hStep
    (by rw [hScale]; exact hP₀) (by rw [hScale]; exact hP)
    hAxl (by rw [hEnd]; exact hAxr) hRel ⟨t, ν, true⟩
    (left_subset z (hS S) ν hf₀) (right_subset z (hS S) ν hf₁)

/-- The parent-chain step under the whole-torus regularity hypotheses. -/
theorem retained_interior_chain_step [NeZero N] {G : GaugeGroup N}
    (S : SeqDom) (hG : G.LieInput) (U₀ U : Cfg[S]) {ε cax α₀ : ℝ}
    (hReg : RegionalAveragesAt G (hS S) ε) (hSmall : MeanAxialSmallnessAt G (hS S) cax)
    (hU₀ : RegularField S hG U₀ α₀) (hU : RegularField S hG U α₀)
    (hα₀ : 0 ≤ α₀) (hαε : (S.L : ℝ) ^ 2 * α₀ ≤ ε)
    (hRM : 5 * S.L ≤ S.R * S.L ^ S.mM) (hAx : InAxialGauge S .mean U₀ U)
    {n r : ℕ} (hr : n + r ≤ S.k) (x : Level[S,n]) (ν : Fin 4)
    (hSteps : ∀ i < r, Continues S (n + i) (chainSite S n x i) ν)
    {i : ℕ} (hi : i < r) :
    let δ := chainDelta S U₀ U n x ν
    let a := 2 * (S.L : ℝ) ^ 2 * α₀ * (((S.L : ℝ) ^ 2)⁻¹) ^ (r - 1 - i)
    a + δ (i + 1) ≤ cax →
      δ i ≤ 59 * Real.sqrt N * a + δ (i + 1) := by
  have hRM₄ : 4 * S.L ≤ S.R * S.L^S.mM := by omega
  exact retained_interior_chain_step_from_parent S U₀ U hSmall
    (ParentAveragingChart.ofRegular S hG U₀ hReg hU₀ hα₀ hαε hRM₄)
    (ParentAveragingChart.ofRegular S hG U hReg hU hα₀ hαε hRM₄) hα₀ hAx hr x ν hSteps hi

end CoreLean.RetainedInteriorAveragesStep
