module

public import CoreLean.WilsonLoop.Core.LocalTermsTheorem
public import CoreLean.WilsonLoop.Core.AdmissibleSystemOfNumbers
public import CoreLean.WilsonLoop.Core.AdmissibleDepthBound
public import CoreLean.WilsonLoop.Core.UntreatedRegular

/-!
# The oscillation of a lumped term along a family

Core (`BALABAN_CORE.tex`), `lem:lumped-oscillation`, final estimate and the passage
from the real point to the two parameters of `prop:r-local-terms`(v).
-/

@[expose] public section

open Finset Filter
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open CoreTerm Label

namespace LumpedOscillation

/-- The allowance at one point in `eq:lumped-oscillation`, with `I = C₁₄ M⁵`. -/
def allowance (D : ThresholdData) (A I B x : ℝ) (d : ℕ) : ℝ :=
  2 * A * x ^ (4 * D.r + 1) * d + 2 * I + 1 + B * x ^ (4 * D.r + 1)

private theorem allowance_le {D : ThresholdData} {A I B x b R : ℝ} {d : ℕ}
    (hb : 0 < b) (hx : 1 ≤ x) (hR : x ^ D.r ≤ R)
    (hd : 4 * A / b * d ≤ x) (hc : (2 * |2 * I + 1| + 2 * B) / b ≤ x) :
    2 * allowance D A I B x d ≤ b * (2 * PolymerGrid.D7 * (104 * R) ^ 4 * x ^ 2) := by
  let y := x ^ (4 * D.r + 1)
  have hx₀ := one_pos.trans_le hx
  have hy : 1 ≤ y := Real.one_le_rpow hx (by linarith only [D.two_le_r])
  have hy₀ := one_pos.trans_le hy
  have h₁ : 4 * A * d ≤ x * b := (div_le_iff₀ hb).1 (by rwa [div_mul_eq_mul_div] at hd)
  have h₂ := (div_le_iff₀ hb).1 hc
  have h₃ := (le_abs_self (2 * I + 1)).trans (le_mul_of_one_le_right (abs_nonneg _) hy)
  have h₄ : y * x = (x ^ D.r) ^ 4 * x ^ 2 := by
    unfold y
    rw [Real.rpow_add hx₀, Real.rpow_one, mul_comm 4 D.r, show D.r * 4 = D.r * ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_mul_natCast hx₀.le]
    ring
  calc
    _ ≤ b * (2 * (y * x)) := by
      change 2 * (2 * A * y * d + 2 * I + 1 + B * y) ≤ _
      linarith only [mul_le_mul_of_nonneg_right h₁ hy₀.le,
        mul_le_mul_of_nonneg_right h₂ hy₀.le, h₃]
    _ ≤ _ := by
      rw [h₄, ← mul_assoc 2, ← one_mul ((x ^ D.r) ^ 4), ← mul_assoc 2]
      have hR₀ := (Real.rpow_pos_of_pos hx₀ D.r).le.trans hR
      have hR' := hR.trans (le_mul_of_one_le_left hR₀ (by norm_num : (1 : ℝ) ≤ 104))
      have h7 := PolymerGrid.one_le_D7
      gcongr

/-- The doubled allowance is absorbed by the relic number uniformly in the order,
using the logarithmic bound on the depth and the lower bound on `R_n`. -/
theorem forSmall_allowance (D : ThresholdData) {L : ℕ} (hL : 1 < L)
    {B₀ : ℝ} (hB₀ : 0 < B₀) (A I B : ℝ) :
    ForSmall D fun s C => C.L = L → ∀ n ≤ C.k, ∀ N₀ d, s.IsDepth D C n N₀ d →
      1 ≤ logInv (s.ĝ n) ∧ (d : ℝ) ≤ logInv (s.ĝ n) ∧
      ∀ b : ℝ, B₀ ≤ b → 2 * allowance D A I B (logInv (s.ĝ n)) d ≤ b * relicCount C s.ĝ n := by
  let a := { D with γ := 1 / 2, γ_pos := by norm_num : ThresholdData }.admissibleConstants
  refine forSmall_of_eventually D ?_
  filter_upwards [a.eventually_mul_depth_le_rpow hL 1 one_pos,
    a.eventually_mul_depth_le_rpow hL (4 * A / B₀) one_pos,
    a.eventually_forall_log_ref ((eventually_ge_atTop (1 : ℝ)).and
      (eventually_ge_atTop ((2 * |2 * I + 1| + 2 * B) / B₀)))]
    with γ hd₁ hdepth hlarge S ĝ hs hg hSL n hn N₀ d hd
  obtain ⟨hx, hc⟩ := hlarge hs hg n hn
  have ht := hdepth hs hg hSL n hn
  rw [Real.rpow_one] at ht
  have he : d = S.depth a ĝ n := by
    have h' : (S.stepNumbers ĝ).IsDepth D S.toCubeSystem n (S.depthStart n) (S.depth a ĝ n) :=
      ParameterSystem.isDepth_stepNumbers (a := a) (N₀ := N₀) hd.1.1 (one_pos.trans_le hx)
    obtain ⟨h₀, j, hj, rfl⟩ := hd
    obtain ⟨h₁, k, hk, heq⟩ := h'
    rw [heq, h₀.unique h₁, hj.unique hk]
  have hd' := hd₁ hs hg hSL n hn
  rw [← he, one_mul, Real.rpow_one] at hd'
  refine ⟨by rw [logInv_eq_log_zpow]; exact hx, by rw [logInv_eq_log_zpow]; exact hd', ?_⟩
  intro b hb
  rw [he, relicCount, show (S.stepNumbers ĝ).ĝ = ĝ from rfl, logInv_eq_log_zpow,
    ← inv_pow, ← logInv, logInv_eq_log_zpow]
  refine (allowance_le hB₀ hx (hs.log_rpow_le_R hn) ht hc).trans ?_
  have h7 := PolymerGrid.D7_pos
  exact mul_le_mul_of_nonneg_right hb (by positivity)

/-- Passage from the estimate at a common real point (`eq:lumped-oscillation`) to
the oscillation clause of `prop:r-local-terms`(v), for one treated component.
The value at the real point need not be a value at a parameter of the family. -/
theorem forSmall_lumped_variesBy_of_real_point (D : ThresholdData) {L : ℕ} (hL₀ : 1 < L)
    {B₀ : ℝ} (hB₀ : 0 < B₀) (A I B : ℝ) :
    ForSmall D fun s C => C.L = L → ∀ {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
      (Φ : StepFrame C G) (hL : 28 ≤ C.L) {n : ℕ} {t : FormedTerm C G n}
      {ρ : t.1.label.RChoice} {P : ROperationParams} (𝒯 : StepFrame.OperationTerms t P ρ)
      (X : ρ.treated) (N₀ : ℕ), s.IsDepth D C n N₀ P.depth → B₀ ≤ Φ.c.B₀ →
      Φ.Sp.relicNumber (n, (C.pi n t.1.label.ord_le).unionSites X.1) = relicCount C s.ĝ n →
      let T := (𝒯.lumped X).term
      let Y := {(𝒯.lumped X).cube}
      let 𝒜 := Φ.Sp.relicFamiliesIn n (StepFrame.operationLabel hL t ρ).support (T.support Y)
      (∀ F p, ∀ φ ∈ 𝒜, φ.IsHolomorphic (T.tripleEmbedding Y) →
        Set.MapsTo φ.toFun φ.domain (T.domain Y F p) →
        ∃ z : ℂ, ∀ u ∈ φ.domain,
          ‖T Y (φ.toFun u).1 F p (φ.toFun u).2.1 (φ.toFun u).2.2 - z‖ ≤
            allowance D A I B (logInv (s.ĝ n)) P.depth) →
      T.VariesBy Y 𝒜 (Φ.c.B₀ * Φ.Sp.relicNumber (n, (C.pi n t.1.label.ord_le).unionSites X.1)) := by
  refine (forSmall_allowance D hL₀ hB₀ A I B).mono ?_
  intro s C H hCL N _ G _ Φ hL n t ρ P 𝒯 X N₀ hd hb heq T Y 𝒜 h F p φ hφ ha hm u hu v hv
  obtain ⟨z, hz⟩ := h F p φ hφ ha hm
  rw [heq]
  refine (norm_sub_le_norm_sub_add_norm_sub _ z _).trans ?_
  rw [norm_sub_rev z]
  exact (add_le_add (hz u hu) (hz v hv)).trans
    ((two_mul _).symm.trans_le ((H hCL n t.1.label.ord_le N₀ P.depth hd).2.2 _ hb))

/-- The addition in `eq:lumped-oscillation`. The differences are taken from
the common real point. The cost of the terms away from the old region may
include two factors of the depth. The two outer actions need only the bound
of `exists_bodyOuterErrors_le`, which is uniform after division by `ℓ^(4r+1)`. -/
theorem change_le_allowance {D : ThresholdData} {x A I O B : ℝ} {d : ℕ}
    (hx : 1 ≤ x) (hd : (d : ℝ) ≤ x) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {labels localPart tail outer stages box weights pair near far : ℂ}
    (hl : ‖labels‖ ≤ 2 * A * x ^ (4 * D.r) * (d : ℝ) ^ 2)
    (hw : ‖localPart‖ ≤ 1 / 8) (ht : ‖tail‖ ≤ 1 / 8)
    (ho : ‖outer‖ ≤ 2 * O * x ^ (4 * D.r + 1)) (hs : ‖stages‖ ≤ 1 / 8)
    (hi : ‖box‖ ≤ 2 * I) (hg : ‖weights‖ ≤ 1 / 2)
    (hp : ‖pair‖ ≤ B * x ^ (4 * D.r))
    (hn : ‖near‖ ≤ 1 / 4) (hf : ‖far‖ ≤ 1 / 4) :
    ‖labels + localPart + tail + outer + stages + box + weights - pair + near + far‖ ≤
      allowance D A I (2 * O + B + 1) x d := by
  have hx₀ := one_pos.trans_le hx
  have h1 : 1 ≤ x ^ (4 * D.r + 1) :=
    Real.one_le_rpow hx (by linarith only [D.two_le_r])
  have h2 : ‖labels‖ ≤ 2 * A * x ^ (4 * D.r + 1) * d := by
    refine hl.trans ?_
    rw [Real.rpow_add_one hx₀.ne', sq, ← mul_assoc, ← mul_assoc]
    gcongr
  have h3 : ‖pair‖ ≤ B * x ^ (4 * D.r + 1) :=
    hp.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx
      (le_add_of_nonneg_right zero_le_one)) hB)
  have h4 := (norm_add_le labels localPart).trans (add_le_add h2 hw)
  have h5 := (norm_add_le _ tail).trans (add_le_add h4 ht)
  have h6 := (norm_add_le _ outer).trans (add_le_add h5 ho)
  have h7 := (norm_add_le _ stages).trans (add_le_add h6 hs)
  have h8 := (norm_add_le _ box).trans (add_le_add h7 hi)
  have h9 := (norm_add_le _ weights).trans (add_le_add h8 hg)
  have h10 := (norm_sub_le _ pair).trans (add_le_add h9 h3)
  have h11 := (norm_add_le _ near).trans (add_le_add h10 hn)
  refine ((norm_add_le _ far).trans (add_le_add h11 hf)).trans ?_
  unfold allowance
  linarith only [h1]

end LumpedOscillation

end CoreLean.WilsonLoop

end
