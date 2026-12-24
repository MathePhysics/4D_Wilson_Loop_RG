module

public import CoreLean.RetainedVectorCommutatorFrame
public import CoreLean.RetainedVectorCommutatorCutoff
public import CoreLean.RetainedVectorCommutatorPointwise
public import CoreLean.PairDirichletLevelData

@[expose] public section

/-! The pointwise vector commutator at a regular walk field. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge SequenceAverages SequenceOperators PairConcrete SFBounds LatticeKappa
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ} [NeZero N]
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

set_option maxHeartbeats 2300000 in
-- Apply the cutoff and curvature estimates to the same moved field and cube.
/-- Pointwise clause with the physical field and partition. The averaged
row is supplied by the small-level estimates at this field. -/
theorem retained_vector_commutator_pointwise_at_field {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    {q : (toScales S hM hR).Idx} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM) (hmM : 2 ≤ S.mM)
    (hWide : WideDom S (S.ef ⁻¹' ΩD))
    (U₀ : Config N (SequenceAverages.N0 S)) (hU₀ : IsGField G U₀) (A : Forms)
    {α α₀ α₁ c Ch C_Q : ℝ} (hα₀ : 0 ≤ α) (hα : α ≤ 1 / 32)
    (hA : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U₀ A α)
    (h0 : 0 ≤ α₀) (h1 : 0 ≤ α₁) (hc : α₀ + α₁ ≤ c) (hc' : 640 * c ≤ 1)
    (hCh : 0 ≤ Ch) (hC_Q : 16 ≤ C_Q) :
    let P := toDomainsDirichlet S hM hR hD
    let s := sM S q.1
    let U := AverageHolo.moveC U₀ (truncD S (S.ef ⁻¹' ΩD) A)
    (∀ x x' : Fin 4 → ℝ, |P.hpu q x - P.hpu q x'| ≤
      Ch * PartitionUnity.dT (toScales S hM hR).hℓ x x' / s) →
    (∀ x ∈ P.ΩD, ∀ u v : Fin 4 → ℝ, ‖u‖ ≤ a0 S → ‖v‖ ≤ a0 S →
      |P.hpu q (x + u + v) - P.hpu q (x + u) - P.hpu q (x + v) + P.hpu q x| ≤
        Ch * (a0 S)^2 / s^2) →
    SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 5) U α₀ α₁ →
    (∀ (v : Forms) (w : ℕ × Fine × Fin 4), w ∈ QB S →
      ‖Qat S U v w‖ ≤ 2 * (((S.L : ℝ)^w.1)^4)⁻¹ *
        ∑ b ∈ Bq S w.1 w.2.1 w.2.2, ‖v b.2 b.1‖) →
    RetainedVectorCommutatorPointwise hG (S.ef ⁻¹' ΩD) U q.1 (hWDir S hM hR hD q)
      Ch (252 * (N * Real.sqrt N)) C_Q := by
  intro P s U hLip hSecond hSmall hQ
  let h := hWDir S hM hR hD q
  let m := Ch / s
  have ha := a0_pos S
  have hs : 0 < s := sM_pos _
  have hm : 0 ≤ m := div_nonneg hCh hs.le
  have hR₀ : 2 * S.L ≤ S.R * S.L ^ S.mM :=
    (show 2 * S.L ≤ S.R by omega).trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
  have hLip' (x z : Fine) : |h x - h z| ≤ a0 S * m * (Blocks.dinf x z : ℝ) := by
    have H := hLip (WalkBridge.lift S x) (WalkBridge.lift S z)
    rw [dT_lift] at H
    refine H.trans_eq ?_
    dsimp only [m]
    ring
  have hLinks := retained_vector_commutator_links G hWide U₀ hU₀ A hα₀ hα hA
  have hn : 1 < SequenceAverages.N0 S := by
    rw [N0_eq]
    have hpow := Nat.one_le_pow (S.mT + S.k) S.L S.Lpos
    omega
  refine retained_vector_commutator_pointwise_of_inputs hG hM hR hD hq hML hR₀ (hn_of_mM S hmM)
    U hCh (by positivity) hC_Q hLip' ?_ hLinks hQ ?_
  · intro μ x hx b κ b' κ'
    exact retained_vector_cutoff_second hM hR hD q hSecond x hx.1 b b' κ κ'
  · intro B M hM' hVal μ x _ hActive
    have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    have haj : a0 S ≤ sp S.L S.k q.1 := le_mul_of_one_le_left ha.le (one_le_pow₀ hL)
    refine retained_vector_curvature_commutator_bound hG hn U h B μ x haj hm hM' le_rfl hVal hLip'
      (fun ν z Z => (hLinks ν z Z).1) ?_
    intro i k y _ hxy
    obtain ⟨z, hz, hCut⟩ := hActive
    obtain ⟨hy, hi, hk⟩ := retained_vector_plaquette_starts_near hxy
    have hk' := dinf_add_unit (y + unit _ i) k
    have hd := Blocks.dinf_triangle (y + unit _ i + unit _ k) (y + unit _ i) x
    have hik : Blocks.dinf (y + unit _ i + unit _ k) x ≤ 3 := by omega
    have hIn {w : Fine} (hw : Blocks.dinf w x ≤ 3) :=
      retained_vector_commutator_chart_sites hD hML hz hCut hw
    exact retained_vector_commutator_plaquette hG U h0 h1 hSmall hc hc' i k y
      (hIn (hy.trans (by decide))) (hIn (hi.trans (by decide))) (hIn (hk.trans (by decide))) (hIn hik)

set_option maxHeartbeats 2300000 in
-- Instantiating the row and the small-field assumptions matches the ambient sequence.
/-- Clause (i) under the regular wide-domain walk hypotheses, with
uniform partition and smallness coefficients and the enlarged kernel witness. -/
theorem retained_vector_commutator_pointwise_regular
    (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L)
    (C_Q : ℝ) :
    ∃ Ch c_sf a_Q : ℝ, 1 ≤ Ch ∧ 0 < c_sf ∧ 0 < a_Q ∧
      ∀ S : SeqDom, S.L = L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R),
      21 * S.L ≤ S.R → 12 * S.L ^ 2 ≤ S.L ^ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT →
      ∀ {e m' : ℕ}, 2 ≤ e → m' + 1 ≤ e → e + 1 ≤ S.mM →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD), S.IsWide ΩD →
      ∀ (U₀ : Config N (SequenceAverages.N0 S)), IsGField G U₀ →
      ∀ (A : Form1 N (SequenceAverages.N0 S)) {α₀ α₁ cAverage : ℝ},
      0 ≤ α₀ → 0 ≤ α₁ →
      S.toDomSeq.RegWide G S.mM U₀ α₀ (dirichletRegularSites S ΩD) →
      (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) →
      RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U₀ A α₁ →
      (S.L : ℝ)^S.mM * α₀ + α₁ ≤ min a_Q (retainedWalkThreshold S.L c_sf cAverage N) →
      ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      let D := S.ef ⁻¹' ΩD
      let U := AverageHolo.moveC U₀ (truncD S D A)
      RetainedVectorCommutatorPointwise hG D U q.1 (hWDir S hM hR hD q)
        Ch (252 * (N * Real.sqrt N)) (max C_Q 16) := by
  obtain ⟨Ch, hPart⟩ := PartitionUnity.partition_of_unity_ii
  obtain ⟨aQ, haQ, hRows⟩ := Qat_row_bound_of_wide_regular G hGc hconn L hL
  let cs := min (1 / (640 : ℝ)) (1 / (32 * (L : ℝ)))
  let aq := min aQ (1 / 32)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  refine ⟨Ch L, cs, aq, (hPart L).1, lt_min (by norm_num) (by positivity),
    lt_min haQ (by norm_num), ?_⟩
  intro S hSL hM hR hR₀ hML hTor e m' he hme heM ΩD hD hWide U₀ hU₀ A α₀ α₁ cAverage
    hα₀ hα₁ hReg hLie hA hSmall q hq D U
  have hmM : 2 ≤ S.mM := by omega
  have hWd : WideDom S D := retainedFluctuation_wideDom_of_isWide hWide
  have hcs0 : cs ≤ 1 / (32 * (S.L : ℝ)) := by
    rw [hSL]
    exact min_le_right _ _
  have hcs1 : 640 * cs ≤ 1 := by
    have h := min_le_left (1 / (640 : ℝ)) (1 / (32 * (L : ℝ)))
    change cs ≤ 1 / (640 : ℝ) at h
    linarith only [h]
  have hRM : 21 * (S.L : ℝ) * (S.L : ℝ)^S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right (S.L ^ S.mM) hR₀
  have hWalk := retained_walk_small_truncD hM hR hTor hRM he hme heM hD hWide
    G U₀ hU₀ A hα₀ hα₁ hcs0 hReg hLie hA (hSmall.trans (min_le_right _ _))
  let α := 20 * (S.L : ℝ)^3 * (S.L : ℝ)^S.mM * α₀
  let α' := (S.L : ℝ)^2 * α₁
  have h0 : 0 ≤ α := by dsimp only [α]; positivity
  have h1 : 0 ≤ α' := by dsimp only [α']; positivity
  have hc : α + α' ≤ cs := by
    dsimp only [α, α']
    linarith only [hWalk.smallnessLimit, h0, h1]
  have hCut := (hWalk.cubes q hq).2.1
  have hCut' : SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 5) U α α' :=
    hCut.mono (tcube_mono S _ _ (by decide : 5 ≤ 9))
  have hSmall₀ : (S.L : ℝ)^S.mM * α₀ + α₁ ≤ aQ :=
    (hSmall.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hSmall₁ : α₁ ≤ 1 / 32 := by
    have h := (hSmall.trans (min_le_left _ _)).trans (min_le_right _ _)
    have hp : 0 ≤ (S.L : ℝ)^S.mM * α₀ := by positivity
    linarith only [h, hp]
  have hQ := hRows S hSL hR₀ (hn_of_mM S hmM) hWd
    U₀ α₀ hα₀ hU₀ hReg A hLie α₁ hα₁ hA hSmall₀
  have hP := (hPart L).2 (toScales S hM hR) hSL (toDomainsDirichlet S hM hR hD) q
  exact retained_vector_commutator_pointwise_at_field hG hM hR hD hq hML hmM hWd U₀ hU₀ A
    hα₁ hSmall₁ hA h0 h1 hc hcs1 (zero_le_one.trans (hPart L).1) (le_max_right _ _)
    hP.1 hP.2 hCut' hQ

end

end CoreLean.WalkLocal
