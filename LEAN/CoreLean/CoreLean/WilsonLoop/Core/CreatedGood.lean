module

public import CoreLean.WilsonLoop.Core.CreatedTransport
public import CoreLean.GridGoodReal
public import CoreLean.LAPermGood1
public import CoreLean.AA2b

@[expose] public section

/-!
# The averages of a real pair with a representative are good

`cor:step-r-invariance`(ii) (Core, `BALABAN_CORE.tex`): for the maps with permuted directions the new terms are compared at the real pairs. The configuration of
such a pair has small plaquettes, so that its averages do not depend on the order in which the paths take the directions.

* `StepMap.exists_goodAt`: the condition `GoodAt` at the pairs of the domain, for small numbers `γ`.
-/

open Set
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField LatticePaths
  ActStep Contracted Contracted.Grid RetainedVariational GridMaps BlockFormDirichlet.LayerBump RelativeAverage

variable {N : ℕ} [NeZero N]

/-- **`GoodAt` at the pairs of the domain.** The constant depends on `G` and `L` only. -/
theorem StepMap.exists_goodAt (G : GaugeGroup N) (hGc : IsClosed G.mats) (R₀ : SeqDom) (hh : 1 ≤ hS R₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ {hG : G.LieInput} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
      {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
      {𝒢 𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}
      {𝒞' : StepCouplings ρ 𝒢' α₀ α₁ E₀} {X : FluctStep 𝔫 𝒢 𝒞} {X' : FluctStep 𝔫 𝒢' 𝒞'}
      {𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀}
      {W : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (m : StepMap X X' 𝒱 W), 𝔫.γ ≤ c → 2 * (27 + 𝒢.S.L) * 𝒢.S.L ^ 𝒢.Q.mc ≤ 𝒢.S.L ^ 𝒢.S.mM →
      ∀ {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hZ : Z ⊆ W) {Br : ℝ} {hBr : 1 ≤ Br} {a₀ a₁ : ℝ}, X.Radii Br a₀ a₁ →
      ∀ {q : PairOn (N := N) 𝒢.S (X.gs Z)} {U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) N}
        {A' : XBonds 𝒢.S (X.gs Z) → Matrix (Fin N) (Fin N) ℂ} {K : Form2 N (SequenceAverages.N0 𝒢.S)} {ψ : Form0 N (SequenceAverages.N0 𝒢.S)}
        {p : Form1 N (SequenceAverages.N0 𝒢.S)}, 𝒢.StepRep Br hBr (X.gs Z) a₀ a₁ q U A' K ψ p → 𝒢.PairReal q → m.GoodAt hZ q := by
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  obtain ⟨c₁, hc₁, H₁⟩ := sgoodCOn_of_plaq G hGc hN (hS R₀) hh
  obtain ⟨c₂, hc₂, H₂⟩ := WGrid.bgGood_scale G hGc hN (hS R₀) hh
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
  intro hG P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀ 𝔫 𝒢 𝒢' 𝒞 𝒞' X X' 𝒱 W m hγ hM Z hZ Br hBr a₀ a₁ hR q U A' K ψ p h hq
  by_cases hσ : m.τ.σ = 1
  · exact Or.inl hσ
  have hj : n + 1 ≤ 𝒢.S.k := 𝒢.step.lt_k
  have hShS : hS 𝒢.S = hS R₀ := by change (𝒢.S.L - 1) / 2 = (R₀.L - 1) / 2; rw [𝒢.L_eq]
  have ha0 : a₀ ≤ min c₁ c₂ := by
    have h0 := (gamF_room X.one_le_M X.CA_nonneg hBr hR.pos₀ hR.pos₁ hR.sum le_rfl
      (mul_nonneg X.CA_nonneg (by have := X.one_le_M; positivity))).1.2
    have := hR.pos₀
    linarith only [h0, this, hγ]
  have hF : LatticeKappa.IsGField G (pairConfig 𝒢.S q) := supportedConfigValue_isGField 𝒢.S G _ _ hq.1
  -- the plaquettes of the pair
  have hP : ∀ μ ν x, PlaqIn (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) μ ν x →
      hs (((plaq (pairConfig 𝒢.S q) μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ a₀ * (((𝒢.S.L : ℝ) ^ 2)⁻¹) ^ (n + 1) := by
    intro μ ν x hx
    by_cases hμν : μ = ν
    · subst hμν
      refine (le_of_eq ((congrArg (fun M : (Matrix (Fin N) (Fin N) ℂ)ˣ => hs ((M : Matrix (Fin N) (Fin N) ℂ) - 1))
        (LatticePaths.plaq_self _ _)).trans (by rw [Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]))).trans ?_
      have := hR.pos₀.le
      positivity
    · refine (h.rep.plaq_bound μ ν x hμν hx).trans (le_of_eq ?_)
      congr 1
      have ha := a0_pos 𝒢.S
      show (a0 𝒢.S / sp 𝒢.S.L 𝒢.S.k (n + 1)) ^ 2 = (((𝒢.S.L : ℝ) ^ 2)⁻¹) ^ (n + 1)
      rw [WalkFamilies.sp_eq_a0 (n + 1), div_mul_cancel_right₀ ha.ne', inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm]
  refine Or.inr ⟨hq, fun Y hY => ?_, fun Z₁ hZ₁ x _ => ?_⟩
  · -- the cubes near `Y`
    have hG₂ := H₂ (m.D.restr hZ).W hShS hF hR.pos₀.le (ha0.trans (min_le_right _ _)) (gset 𝒢.S n Y) (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) (n + 1)
      (Nat.le_succ n) hj (fun x hx y hy => ?_) hP
    · exact hG₂.resolve_left hσ
    have hs0 : 0 < gridSide 𝒢.S (𝒢.S.L ^ 𝒢.S.mM) n := gridSide_pos (S := 𝒢.S) _ _
    have hmn : 𝒢.S.mM + n ≤ 𝒢.S.mT + 𝒢.S.k := by have := 𝒢.S.mM_le; omega
    have hell : ellT 𝒢.S.L 𝒢.S.mT = ((2 * 𝒢.S.L ^ (𝒢.S.mT + 𝒢.S.k - (𝒢.S.mM + n)) : ℕ) : ℝ) * gridSide 𝒢.S (𝒢.S.L ^ 𝒢.S.mM) n :=
      ellT_eq_piSide 𝒢.S hmn
    refine gset_mono hY (tilde_gset_sub hj Y (mem_tilde_of_near 𝒢.S hs0 (Nat.mul_pos two_pos (Nat.pow_pos 𝒢.S.Lpos)) hell (isCubeUnion_gset (Nat.le_of_succ_le hj) Y) hx ?_))
    have h1 : 12 * 𝒢.S.L ^ (𝔫.mw + n) < 𝒢.S.L ^ (𝒢.S.mM + n) := by
      have h2 : 80 * 𝒢.S.L ^ (𝔫.mw + 1) ≤ 𝒢.S.L ^ 𝒢.S.mM := (m.D.restr hZ).W.hMw
      have h3 : 𝒢.S.L ^ 𝔫.mw ≤ 𝒢.S.L ^ (𝔫.mw + 1) := Nat.pow_le_pow_right 𝒢.S.Lpos (Nat.le_succ _)
      have h4 : 0 < 𝒢.S.L ^ 𝔫.mw := Nat.pow_pos 𝒢.S.Lpos
      rw [pow_add, pow_add, ← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos 𝒢.S.Lpos)
    have hd : ∀ a b : Site (SequenceAverages.N0 𝒢.S), Blocks.dinf a b ≤ 12 * 𝒢.S.L ^ (𝔫.mw + n) →
        dist (𝒢.S.ef a) (𝒢.S.ef b) < gridSide 𝒢.S (𝒢.S.L ^ 𝒢.S.mM) n := fun a b h => by
      rw [dist_ef_eq, PairTerms.gridSide_eq_a0]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast h.trans_lt h1) (a0_pos 𝒢.S)
    exact hd y x hy
  · refine H₁ (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) hShS (level_size_all 𝒢.S ((two_le_mM hM).trans 𝒢.S.mM_le)) hj hF hR.pos₀.le (ha0.trans (min_le_left _ _))
      (fun μ ν y h1 h2 h3 h4 => ?_) x _ (Nat.succ_le_succ ((walkSeq_sc_le 𝒢.S 𝔫.mw X.hmw X.hC x).trans (Nat.le_succ n)))
    have hs : ((m.D.restr hZ).restr hZ₁).W.inn.X ⊆ RetainedSmallField.fineSet 𝒢.S (X.gs Z) := fun y hy =>
      gset_mono hZ₁ (((m.D.restr hZ).restr hZ₁).W.inner_sub hy)
    exact hP μ ν y ⟨hs h1, hs h2, hs h3, hs h4⟩

end WalkFamilies
end CoreLean

end
