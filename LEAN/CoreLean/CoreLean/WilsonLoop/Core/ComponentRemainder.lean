module

public import CoreLean.WilsonLoop.Core.CutWalks
public import CoreLean.WilsonLoop.Core.PotentialCollection
public import CoreLean.WilsonLoop.Core.UncutWalks

@[expose] public section

/-!
# The remainder of the Gaussian weight as a sum over the domains of the next scale

Core (`BALABAN_CORE.tex`) `lem:component-weight`(iv), the paragraph "The collection": with
`v(Y) = 𝐍^c(Y) + 𝐍^u(Y)`, `ℜ(X) = Σ_{Y : Y' = X} v(Y)`.

* `ActStep.uncutPot_inter`: the potential of `Y` reads the neighbourhoods of the components in `Y` only.
* `ActStep.remainderTerm`: the terms `ℜ(X)`.
* `ActStep.sum_remainderTerm`: at the background their sum is `ℜ(A)`.
* `ActStep.norm_remainderTerm_le`: the bound, with the rate `(23/20)κ` for `κ_a = 4κ/5`.
* `ActStep.remainderTerm_congr`: the term reads the potentials of the sets `Y` with `Y' = X`.
-/

open Finset
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField
open CoreLean.WilsonLoop CoreLean.WilsonLoop.Cubes CoreLean.WilsonLoop.CubeGrid

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

namespace ActStep

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD)

variable {Sb : Set (Bd S n)} {κc : Type*} {comp : LBond (TT) → κc} {Yc : κc → Set (Site (SequenceAverages.N0 (TT)))}

/-- The terms of a walk of `Y` do not change when the neighbourhood of the component is cut down to `Y`. -/
theorem stayK_inter {Y : Finset A.cubes.Idx} {ι : A.outerI Sb} (hι : (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y) (X : κc) :
    A.stayK Sb comp (fun X => Yc X ∩ cubeSet A.cubes Y) X ι = A.stayK Sb comp Yc X ι := by
  have h : (A.outerω Sb ι).X ⊆ Yc X ∩ cubeSet A.cubes Y ↔ (A.outerω Sb ι).X ⊆ Yc X :=
    ⟨fun h => h.trans Set.inter_subset_left, fun h => Set.subset_inter h (hι ▸ (A.outerω Sb ι).X_subset)⟩
  funext Φ
  simp only [stayK, h]

/-- **The potential of `Y` reads the neighbourhoods of the components in `Y` only** (Core, `lem:component-weight`(iv), "The terms of the uncut
walks"). -/
theorem uncutPot_inter (Y : Finset A.cubes.Idx) (Φ : Quad (TT) N) (Ψ : A.outerI Sb → Quad (TT) N)
    (u : A.outerI Sb → Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (f : LBond (TT) → Mat) :
    A.uncutPot Sb comp (fun X => Yc X ∩ cubeSet A.cubes Y) Y Φ Ψ u f = A.uncutPot Sb comp Yc Y Φ Ψ u f := by
  refine congrArg Neg.neg (sum_congr rfl fun c _ => ?_)
  refine congrArg (fun Z => ntr (f c * Z)) (congrArg (fun Z => (-(1 / 2) : ℂ) • Z) (tsum_congr fun ι => ?_))
  simp only [uncutTerm, A.stayK_inter ι.2]

/-- The potentials of the uncut walks vanish unless `Y` is connected. -/
theorem uncutPot_of_not_isConn {Y : Finset A.cubes.Idx} (hY : ¬ Cubes.IsConn Y) (Φ : Quad (TT) N) (Ψ : A.outerI Sb → Quad (TT) N)
    (u : A.outerI Sb → Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (f : LBond (TT) → Mat) :
    A.uncutPot Sb comp Yc Y Φ Ψ u f = 0 := by
  have : IsEmpty {ι // (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y} := ⟨fun ι => hY (ι.2 ▸ (A.outerω Sb ι.1).isConn_dom)⟩
  have h : A.uncutData Sb comp Yc Φ Ψ u f Y = 0 := funext fun c => by
    unfold uncutData
    rw [tsum_empty, smul_zero]; rfl
  unfold uncutPot linPair
  rw [h]
  simp only [Pi.zero_apply, mul_zero, ntr, Matrix.trace_zero, sum_const_zero, neg_zero]

/-- The potentials of the cut walks vanish unless `Y` is connected. -/
theorem cutPot_of_not_isConn {Y : Finset A.cubes.Idx} (hY : ¬ Cubes.IsConn Y) (Φ : Quad (TT) N) (f : LBond (TT) → Mat) :
    A.cutPot Sb comp Yc Y Φ f = 0 := by
  have h : A.cutData Sb comp Yc Φ f Y = 0 := funext fun c => by
    unfold cutData
    rw [walkPot_of_not_isConn (g := A.cubes) (ρ := S.L ^ n) (ω := A.outerω Sb) hY]
    simp only [Pi.zero_apply, smul_zero]
  unfold cutPot linPair
  rw [h]
  simp only [Pi.zero_apply, mul_zero, ntr, Matrix.trace_zero, sum_const_zero, neg_zero]

variable (H : CubeGrid (SequenceAverages.N0 (TT)))

/-- **The terms `ℜ(X)`** (Core, `lem:component-weight`(iv), "The collection"): the sum over the domains `Y` of the scale `n` with `Y' = X` of the
potentials `v(Y)`, on the grid `H` of the next scale. -/
def remainderTerm (v : Finset A.cubes.Idx → ℂ) (X : Finset H.Idx) : ℂ :=
  collectedPotential H (domains A.cubes.num) v X

/-- **`Σ_X ℜ(X) = ℜ(A)` at the background** (Core, `lem:component-weight`(iv)): the terms add up to `½Σ_𝒳⟨A_𝒳, 𝔨_𝒳 A_𝒳⟩ - ½⟨A, SA⟩`. -/
theorem sum_remainderTerm (hH : A.cubes.side ∣ H.side) {Φ : Quad (TT) N} {Ψ : A.outerI Sb → Quad (TT) N} {ε : ℝ}
    {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n} (h : A.Bg Sb Φ σ) (h' : A.Bg (bStarO S n) Φ σ) (hγr : 0 ≤ F.γr)
    (hSb : Sb ⊆ bStarO S n) (hcx : G.carrier ≤ G.complexified) (hε : 0 ≤ ε) (hΨ : A.IsStayMove Sb Yc Φ Ψ ε) {f a : LBond (TT) → Mat}
    (hf : ∀ c, f c ∈ G.lieC) (hfo : restrBonds (A.outerSet Sb) f = f) (ha : IsInnerMean (ΩD := ΩD) hG Sb Φ σ f a) :
    ∑ X ∈ domains H.num, A.remainderTerm H (fun Y => A.cutPot Sb comp Yc Y Φ f + A.uncutPot Sb comp Yc Y Φ Ψ (fun _ _ => 1) f) X =
      1 / 2 * A.weightForm Sb comp Yc Ψ f - 1 / 2 * ∑ c, ntr (f c * (GB hG ΩD Φ σ (bStarO S n) f - GB hG ΩD Φ σ (bStarO S n) a) c) := by
  unfold remainderTerm
  rw [sum_collectedPotential hH fun Y hY => mem_domains.1 hY, A.remainder_eq_sum h h' hγr hSb hcx hε hΨ hf hfo ha]
  refine sum_subset (subset_univ _) fun Y _ hY => ?_
  rw [mem_domains] at hY
  rw [A.cutPot_of_not_isConn hY, A.uncutPot_of_not_isConn hY, add_zero]

/-- **The bound of the terms `ℜ(X)`** (Core, `eq:weight-local-terms`), from a bound of the potentials with the rate `κ_a = 4κ/5`: the rate becomes
`(23/20)κ`. -/
theorem norm_remainderTerm_le (hH : A.cubes.side ∣ H.side) (hL : 49 ≤ H.side / A.cubes.side) {κ ε : ℝ} (hκ : 5 * (kappaC + 1) ≤ κ) (hε : 0 ≤ ε)
    {v : Finset A.cubes.Idx → ℂ} (hv : ∀ Y, Cubes.IsConn Y → ‖v Y‖ ≤ ε * Real.exp (-(4 / 5 * κ) * A.cubes.linSize Y)) {X : Finset H.Idx}
    (hX : Cubes.IsConn X) :
    ‖A.remainderTerm H v X‖ ≤ 2 ^ 9 * (2 ^ (6 * 2 ^ 10) + 1) * ((H.side / A.cubes.side : ℕ) : ℝ) ^ 4 *
      Real.exp (20 * (4 / 5 * κ - kappaC)) * ε * Real.exp (-(23 / 20 * κ) * H.linSize X) := by
  refine (norm_collectedPotential_le hH hL (fun Y hY => mem_domains.1 hY) (by linarith only [hκ, kappaC_pos]) hε (fun Y hY => hv Y (mem_domains.1 hY)) hX).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  exact mul_le_mul_of_nonneg_right (neg_le_neg (rate_le_collectedRate hκ)) (H.linSize_nonneg X)

/-- **The term `ℜ(X)` reads the potentials of the sets `Y` with `Y' = X`**: the locality, the invariance, and the dependence on the second entry
through `𝐉` only pass from the potentials to it. -/
theorem remainderTerm_congr {v v' : Finset A.cubes.Idx → ℂ} {X : Finset H.Idx}
    (h : ∀ Y, Cubes.IsConn Y → activityCentre A.cubes H Y = X → v Y = v' Y) : A.remainderTerm H v X = A.remainderTerm H v' X :=
  sum_congr rfl fun Y hY => h Y (mem_domains.1 (mem_filter.1 hY).1) (mem_filter.1 hY).2

/-- The holomorphy of the terms `ℜ(X)` in a parameter. -/
theorem remainderTerm_analyticAt {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {v : Pr → Finset A.cubes.Idx → ℂ} {X : Finset H.Idx} {l : Pr}
    (h : ∀ Y, Cubes.IsConn Y → activityCentre A.cubes H Y = X → AnalyticAt ℂ (fun l => v l Y) l) :
    AnalyticAt ℂ (fun l => A.remainderTerm H (v l) X) l :=
  Finset.analyticAt_fun_sum _ fun Y hY => h Y (mem_domains.1 (mem_filter.1 hY).1) (mem_filter.1 hY).2

/-- The term `ℜ(X)` vanishes if the potentials of the sets `Y` with `Y' = X` do. -/
theorem remainderTerm_eq_zero {v : Finset A.cubes.Idx → ℂ} {X : Finset H.Idx}
    (h : ∀ Y, Cubes.IsConn Y → activityCentre A.cubes H Y = X → v Y = 0) : A.remainderTerm H v X = 0 :=
  sum_eq_zero fun Y hY => h Y (mem_domains.1 (mem_filter.1 hY).1) (mem_filter.1 hY).2

end ActStep

end CoreLean.WalkFamilies

end
