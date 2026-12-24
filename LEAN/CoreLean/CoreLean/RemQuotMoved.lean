module

public import CoreLean.RemGoodMoved
public import CoreLean.RemCoreQuot

@[expose] public section

/-! # The quotients of the transports of `e^{iB'}Mⁿ(𝐔)` and `Mⁿ(𝐔)`

The proof of `lem:remainder-local`(iii): the gauge-fixing term `G_y(A) = Σ_x a((e^{iB'}V^{(n)})(y, x)V^{(n)}(y, x)^{-1})`
is bounded by `3(2h + 1)⁴` where the quotients are within `½` of `id` (`norm_gaugeTerm_le`). At a configuration `U`
small on a set containing the box of `y`, `Mⁿ(U) = e^{iX₀}W` on the bonds of the box with a gauge field `W` of small
plaquettes and a small `X₀` (the frame of `goodAt_moved_small`), so the quotient is that of `e^{iB'}e^{iX₀}W` and
`e^{iX₀}W` (`trans_local`), within `½` of `id` by `core_quot` (`quot_moved_small`).
* `quot_moved_small`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge
  RelativeAverage AxialReference LatticePaths RegularAverages BlockPaths MeanTransports

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The quotients of the transports of `e^{iB'}Mⁿ(U)` and `Mⁿ(U)` at `y` are within `½` of `id`** for `U` small on
a set containing the box of `y` and `‖B'‖ ≤ c'` on the bonds of the box. The numbers `c` and `c'` depend on `G` and
`h`. -/
theorem quot_moved_small [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧ ∀ (S : SeqDom), hS S = h → (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      ∀ {n : ℕ}, n ≤ S.k → ∀ {Q : Set (Site (SequenceAverages.N0 S))} {U0 : Config N (SequenceAverages.N0 S)}
        {B : Form1 N (SequenceAverages.N0 S)} {α α₁ : ℝ}, 0 ≤ α → 0 ≤ α₁ → α + α₁ < c →
      SmallWith G S n Q U0 B α α₁ → ∀ U : Config N (SequenceAverages.N0 S),
      (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → U μ x = AverageHolo.moveC U0 B μ x) →
      ∀ y : Site (nn (hS S) S.mT S.k n), (⋃ z ∈ DeltaP y (hS S), blockN S n z) ⊆ Q →
      ∀ B' : Form1 N (nn (hS S) S.mT S.k n), (∀ ρ z, BoxBond y (hS S) 0 ρ z → ‖B' ρ z‖ ≤ c') →
        ∀ x : Pts (hS S), ‖((trans (AverageHolo.moveC (RetainedUnit.Vq (hS S) S.mT S.k U n) B') y (hS S) x *
          (trans (RetainedUnit.Vq (hS S) S.mT S.k U n) y (hS S) x)⁻¹ : GLN) : Mat) - 1‖ ≤ 1 / 2 := by
  obtain ⟨c₁, C, hc₁, hC, hDec⟩ := ulf_decomp G hGc hN h hh
  obtain ⟨cp, hcp, hPl⟩ := ulf_plaq G hGc hN h hh
  obtain ⟨cg, hcg, hcore⟩ := RelativeAverage.core_quot (N := N) h 0
  set K : ℝ := ((2 * h + 1 : ℕ) : ℝ) ^ 2 with hK
  have hK0 : 0 < K := by positivity
  set m : ℝ := min c₁ (min cp (min (cg / 20) (min (cg / (8 * (C + 1))) (1 / (512 * (C + 1)))))) with hm
  have hm0 : 0 < m := lt_min hc₁ (lt_min hcp (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  refine ⟨min (1 / 512) (m / K), min (cg / 8) (1 / 512), lt_min (by norm_num) (by positivity),
    lt_min (by positivity) (by norm_num), ?_⟩
  intro S hSh hlev n hn Q U0 B α α₁ hα hα₁ hsm hSW U hU y hbox B' hB'
  subst hSh
  have hLK : (S.L : ℝ) ^ 2 = K := by rw [hK, L_eq S]
  have h512 : α ≤ 1 / 512 := by
    have := hsm.le.trans (min_le_left _ _); linarith
  have hKs : K * (α + α₁) < m := by
    have := hsm.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ hK0] at this; linarith
  set α' : ℝ := (S.L : ℝ) ^ 2 * α with hα'd
  set α₁' : ℝ := (S.L : ℝ) ^ 2 * α₁ with hα₁'d
  have hs' : α' + α₁' = K * (α + α₁) := by rw [hα'd, hα₁'d, hLK]; ring
  have hα' : 0 ≤ α' := by positivity
  have hα₁' : 0 ≤ α₁' := by positivity
  have hsm1 : α' + α₁' < c₁ := by rw [hs']; exact hKs.trans_le (min_le_left _ _)
  have hsm2 : α' + α₁' < cp := by
    rw [hs']; exact hKs.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hsm3 : α' + α₁' ≤ cg / 20 := by
    rw [hs']; exact hKs.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hsm4 : α' + α₁' ≤ cg / (8 * (C + 1)) := by
    rw [hs']; exact hKs.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hsm5 : α' + α₁' ≤ 1 / (512 * (C + 1)) := by
    rw [hs']; exact hKs.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  obtain ⟨Ug, hUg, hUgQ⟩ := WalkLocalTransports.smallWith_gField hSW
  have hPW := WalkLocalTransports.plaqWith_of_small G (n := n) (Nat.le_succ n) hSW hα hα₁ h512 hUgQ
  have hPg : ∀ κ x, x ∈ Q → x + unit _ κ ∈ Q → U κ x = AverageHolo.moveC Ug B κ x := fun κ x h1 h2 => by
    rw [hU κ x h1 h2]
    simp only [AverageHolo.moveC, hUgQ κ x h1 h2]
  have hblk : ∀ z ∈ DeltaP y (hS S), blockN S n z ⊆ Q := fun z hz w hw => hbox (Set.mem_biUnion hz hw)
  set W : Config N (nn (hS S) S.mT S.k n) := gExt G (RetainedUnit.Vq (hS S) S.mT S.k Ug n) with hWd
  set X0 : Form1 N (nn (hS S) S.mT S.k n) := ulfX S n Ug B with hX0d
  have hdec : ∀ ν z, blockN S n z ⊆ Q → blockN S n (z + unit _ ν) ⊆ Q →
      RetainedUnit.Vq (hS S) S.mT S.k U n ν z = expU (Complex.I • X0 ν z) * W ν z ∧
      ‖X0 ν z‖ ≤ C * α₁' ∧ RetainedUnit.Vq (hS S) S.mT S.k Ug n ν z ∈ G.carrier := by
    intro ν z h1 h2
    obtain ⟨e, hb, hV0⟩ := hDec S rfl n hn Q Ug hUg B α' α₁' hα' hα₁' hsm1 hPW ν z h1 h2
    have hG : RetainedUnit.Vq (hS S) S.mT S.k Ug n ν z ∈ G.carrier := by
      rw [hV0]; exact SFBounds.VBchain_mem _ _ _ G hGc _ hUg n ν z
    have hloc : RetainedUnit.Vq (hS S) S.mT S.k U n ν z =
        RetainedUnit.Vq (hS S) S.mT S.k (AverageHolo.moveC Ug B) n ν z :=
      Vq_local_blocks S hn hlev hPg h1 h2
    refine ⟨?_, hb, hG⟩
    rw [hloc, e, hWd, gExt_eq hG]
  have hP' : ∀ μ' ν' z, LatticePaths.PlaqIn (boxR y (loD (hS S)) (hiD (hS S) 0 0)) μ' ν' z →
      hs (((plaq W μ' ν' z : GLN) : Mat) - 1) ≤ 20 * α' := by
    rintro μ' ν' z ⟨m1, m2, m3, m4⟩
    have h0 := boxR_deltaP m1
    have h1 := boxR_deltaP m2
    have h2 := boxR_deltaP m3
    have h3 := boxR_deltaP m4
    have e3 : z + unit _ ν' + unit _ μ' = z + unit _ μ' + unit _ ν' := add_right_comm _ _ _
    have g1 := (hdec μ' z (hblk _ h0) (hblk _ h1)).2.2
    have g2 := (hdec ν' (z + unit _ μ') (hblk _ h1) (hblk _ h3)).2.2
    have g3 := (hdec μ' (z + unit _ ν') (hblk _ h2) (by rw [e3]; exact hblk _ h3)).2.2
    have g4 := (hdec ν' z (hblk _ h0) (hblk _ h2)).2.2
    rw [hWd, gExt_plaq_eq _ μ' ν' z g1 g2 g3 g4]
    exact hPl S rfl n hn Q Ug hUg B α' α₁' hα' hα₁' hsm2 hPW μ' ν' z (hblk _ h0) (hblk _ h1) (hblk _ h2)
      (hblk _ h3)
  -- the sizes of `X₀` and `B'` on the bonds of the box
  have hC1 : 0 < C + 1 := by linarith only [hC]
  have hCa8 : C * α₁' ≤ cg / 8 := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (C + 1))).1
      (le_trans (show α₁' ≤ α' + α₁' by linarith only [hα']) hsm4)
    nlinarith only [h1, hα₁', hC]
  have hCa512 : C * α₁' ≤ 1 / 512 := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 512 * (C + 1))).1
      (le_trans (show α₁' ≤ α' + α₁' by linarith only [hα']) hsm5)
    nlinarith only [h1, hα₁', hC]
  have hXb : ∀ ρ z, BoxBond y (hS S) 0 ρ z → ‖X0 ρ z‖ ≤ C * α₁' := fun ρ z hz =>
    (hdec ρ z (hblk _ (inBc_deltaP hz.1)) (hblk _ (inBc_deltaP hz.2))).2.1
  have h20 : 20 * α' ≤ cg := by
    have := (le_div_iff₀ (by norm_num : (0 : ℝ) < 20)).1 (le_trans (show α' ≤ α' + α₁' by linarith) hsm3)
    linarith
  have hCa : C * α₁' ≤ cg := hCa8.trans (by linarith)
  have hBb : ∀ ρ z, BoxBond y (hS S) 0 ρ z → ‖B' ρ z‖ ≤ cg := fun ρ z hz =>
    (hB' ρ z hz).trans ((min_le_left _ _).trans (by linarith))
  intro x
  have hq := hcore W (gExt_isG G _).gauge (hlev n) y (20 * α') (C * α₁') (by positivity) (by positivity) h20 hCa hP'
    X0 hXb B' hBb x
  have hn2 : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := by have := hlev n; omega
  have hagV : ∀ ν z, Bm y (hS S) z → Bm y (hS S) (z + unit _ ν) →
      RetainedUnit.Vq (hS S) S.mT S.k U n ν z = AverageHolo.moveC W X0 ν z := fun ν z hz hz' =>
    (hdec ν z (hblk _ (inBc_deltaP (μ := 0) (Or.inl hz))) (hblk _ (inBc_deltaP (μ := 0) (Or.inl hz')))).1
  have hT := trans_local hn2 hagV x
  have hT' := trans_local hn2 (V := AverageHolo.moveC (RetainedUnit.Vq (hS S) S.mT S.k U n) B')
    (V' := AverageHolo.moveC (AverageHolo.moveC W X0) B') (fun ν z hz hz' => by
      simp only [AverageHolo.moveC]
      rw [show RetainedUnit.Vq (hS S) S.mT S.k U n ν z = expU (Complex.I • X0 ν z) * W ν z from hagV ν z hz hz']) x
  rw [hT, hT']
  exact hq

end WalkFamilies
end CoreLean
