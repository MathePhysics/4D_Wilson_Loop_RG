module

public import CoreLean.MinSums9
public import CoreLean.PolarisationChart
public import CoreLean.UnitLatticeIVIso
public import CoreLean.WilsonLoop.Core.LocalRegularTerms
public import CoreLean.WilsonLoop.Core.SmallMinConst

@[expose] public section

/-!
# Small minimal configurations at the earlier scales

Core (`BALABAN_CORE.tex`), `lem:minimal-sums`(ii), as it is used in the proof of `lem:collected-terms`(iii): "up to gauge `U` minimises at small real data at
every earlier scale". For `1 ≤ j ≤ m` and `ε > 0` there is `ε' > 0` such that every minimal configuration of the order `m` for data `e^{iB}`, `‖B‖ ≤ ε'`, is
the transform by a gauge transformation with values in `G` of a minimal configuration of the order `j` for data `e^{iB'}`, `‖B'‖ ≤ ε`
(`IsSmallMinimal.exists_earlier`).
-/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedSmallField RetainedVariational RetainedGauge

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- An isometry of the torus which maps `T^{(m)}` onto itself maps `T^{(j)}`, `j ≤ m`, onto itself. -/
def _root_.CoreLean.RetainedSmallField.TorusIsometry.earlier {S : SeqDom} {j m : ℕ} (hjm : j ≤ m) (r : TorusIsometry S m) : TorusIsometry S j :=
  ⟨r.P, r.t, SignedPerm.TL_anti S hjm r.t_mem⟩

/-- **A small minimal configuration of the order `m` is, up to a gauge transformation with values in `G`, a small minimal configuration of every order
`1 ≤ j ≤ m`** (Core, `lem:minimal-sums`(ii)), with any constant `a > 0` of the regular configurations. -/
theorem IsSmallMinimal.exists_earlier (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN))
    (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (S : SeqDom) (Q : PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀)
    (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hβ : Q.βd ≤ Q.P.βb) {j m : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m)
    (hj : j ≤ S.k) (hm : m ≤ S.k) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ ε' : ℝ, 0 < ε' ∧ ∀ U : Config N (SequenceAverages.N0 S), IsSmallMinimal S hG m hm a ε' U →
      ∃ (U₀ : Config N (SequenceAverages.N0 S)) (w : Site (SequenceAverages.N0 S) → GLN), (∀ x, w x ∈ G.carrier) ∧
        IsSmallMinimal S hG j hj a ε U₀ ∧ U = U₀.gauge w := by
  have haV0 : 0 < Q.P.aV0 := by
    have e : Q.P.aV0 = P₀.aV0 := hSame.2.2.2.1
    rw [e]; exact hP₀.2.2.2.1
  obtain ⟨e₁, he₁, H₁⟩ := smallMin_change_const G hG hGc hconn R₀ P₀ hP₀ S Q hSL hSame hϱ hM hβ (hj1.trans hjm) hm ha haV0
  obtain ⟨e₂, he₂, H₂⟩ := smallMin_change_const G hG hGc hconn R₀ P₀ hP₀ S Q hSL hSame hϱ hM hβ hj1 hj haV0 ha
  suffices h : ∃ ε' : ℝ, 0 < ε' ∧ ∀ U : Config N (SequenceAverages.N0 S), IsSmallMinimal S hG m hm Q.P.aV0 ε' U →
      ∃ (U₀ : Config N (SequenceAverages.N0 S)) (w : Site (SequenceAverages.N0 S) → GLN), (∀ x, w x ∈ G.carrier) ∧
        IsSmallMinimal S hG j hj Q.P.aV0 (min ε e₂) U₀ ∧ U = U₀.gauge w by
    obtain ⟨ε', hε', H⟩ := h
    refine ⟨min ε' e₁, lt_min hε' he₁, fun U hU => ?_⟩
    obtain ⟨U₀, w, hw, hU₀, hUw⟩ := H U (IsSmallMinimal.mono (H₁ _ (min_le_right _ _) U hU) (min_le_left _ _))
    exact ⟨U₀, w, hw, IsSmallMinimal.mono (H₂ _ (min_le_right _ _) U₀ hU₀) (min_le_left _ _), hUw⟩
  replace hε : 0 < min ε e₂ := lt_min hε he₂
  generalize min ε e₂ = ε at hε ⊢
  obtain ⟨a₆, K, κ', ρ₀, ha₆, hK, hκ', hρ₀, H⟩ := minimal_sums_ii G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨cj⟩ := zone_chart_univ hG hGc R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj
  obtain ⟨cm⟩ := zone_chart_univ hG hGc R₀ P₀ hP₀ S Q hSL hSame hϱ hM (hj1.trans hjm) hm
  have hK1 : 0 < K + 1 := by linarith only [hK]
  obtain ⟨b, hb⟩ : ∃ b, b = min (min (κ' * min a₆ a₆) ρ₀) (Q.P.C_d * cubeEps S Q / (K + 1)) := ⟨_, rfl⟩
  have hb0 : 0 < b := by
    have := Q.P.one_le_C_d; have := Q.P.C_d'_pos; have := Q.P.aV1'_pos
    rw [hb]; unfold cubeEps; positivity
  refine ⟨min (b / 2) (ε / (K + 1)), lt_min (by positivity) (by positivity), fun U ⟨B, hB, hBε, hU⟩ => ?_⟩
  set Bm : LBond (zoneT S Q univ m hm) → G.lieCSubmodule hG := fun cb => ⟨B (zoneFullBond S Q hm cb), GaugeGroup.lie_subset_lieC (hB _)⟩ with hBm
  have hn : ‖Bm‖ ≤ min (b / 2) (ε / (K + 1)) :=
    (pi_norm_le_iff_of_nonneg (le_min (by positivity) (by positivity))).2 fun cb => hBε (zoneFullBond S Q hm cb)
  have hdata : (fun c' => expU (Complex.I • dataL hG _ Bm ((zoneFullBond S Q hm).symm c'))) = fun c => expU (Complex.I • B c) := funext fun c' => by
    rw [dataL_apply, hBm]
    exact congrArg (fun z => expU (Complex.I • B z)) (Equiv.apply_symm_apply _ _)
  obtain ⟨⟨w, hw, hUw⟩, Bj, hBj, hBjn, -, hmin, -⟩ := H S Q hSL hSame hϱ hM hβ hj1 hjm hj hm cj cm ha₆ ha₆ le_rfl le_rfl Bm (fun cb => hB _)
    (hb ▸ (hn.trans (min_le_left _ _)).trans_lt (by linarith only [hb0])) U (by rw [hdata]; exact hU)
  refine ⟨zoneE (S := S) cm (dataL hG _ Bm), w, hw, ⟨fun c' => dataL hG _ Bj ((zoneFullBond S Q hj).symm c'), fun c' => hBj _, fun c' => ?_, hmin⟩, hUw⟩
  have h1 : ‖dataL hG _ Bj ((zoneFullBond S Q hj).symm c')‖ ≤ ‖Bj‖ := norm_le_pi_norm Bj _
  have h2 : K * ‖Bm‖ ≤ (K + 1) * (ε / (K + 1)) :=
    mul_le_mul (by linarith only) (hn.trans (min_le_right _ _)) (norm_nonneg _) hK1.le
  rw [mul_div_cancel₀ _ hK1.ne'] at h2
  exact h1.trans (hBjn.trans h2)

end CoreLean.WilsonLoop
