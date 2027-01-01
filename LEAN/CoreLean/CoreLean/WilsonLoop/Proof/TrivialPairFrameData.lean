module

public import CoreLean.WilsonLoop.Core.StepWorldFrame
public import CoreLean.WilsonLoop.Proof.HistoryConstantDifference
public import CoreLean.WilsonLoop.Proof.TrivialPairNumbers
import CoreLean.WilsonLoop.Core.SecondFamilyTrivial

/-!
# The frame bounds at the trivial pair

[WL] `eq:constant-difference` evaluates the two regular families and the 𝐑-terms at the trivial
pair. `StepFrame.HasTrivialPairData` records what this uses of a frame. Here it is proved for the
frames of the construction, over any reference sequence.

## Main statements

* `StepFrame.HasClass.trivial_mem_regular_and_derived`: the trivial pair belongs to the spaces of
  both regular families.
* `StepFrame.IsFor.hasTrivialPairData`: the record, from the class conditions, the admissible
  numbers and a bound of the collection depths.
* `ThresholdStage.pow_depth_le`: that bound for the frame of a threshold stage, with the constant
  `ThresholdStage.KD`.
* `ThresholdStage.hasTrivialPairData_withSeq`: the record for the frame of a threshold stage.

## Implementation notes

The bounds `|E₀| + |Ec|` and `K⁴ ∑_m (1 + c_g m)^{-(κ₀-4)/2}` do not depend on the order. In
`StepFrame.IsFor.hasTrivialPairData` the number `E₀` is that of the frame, which `StepFrame.IsFor`
does not fix: the bounds are uniform in the torus only if `E₀`, `Ec` and `K` are fixed as well. For
a threshold stage they are: `E₀ = S.E₀`, `Ec = T.E₀c`, and one can take `K = T.KD`.

## References

* [WL] `prop:large-field-weight`, `eq:constant-difference`.
* Core `def:admissible`, `def:collection`, `lem:collection-depth`.
-/

public section

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

namespace StepFrame

variable {Φ : StepFrame C G}

/-- The trivial pair belongs to the spaces of the pairs of the two regular families, on every
union of cubes at every scale ([WL] `eq:constant-difference`). -/
theorem HasClass.trivial_mem_regular_and_derived (h : Φ.HasClass) (j : ℕ) (hj : j ≤ C.k)
    (X : Finset (C.pi j hj).Idx) :
    PairOn.trivial ∈ Φ.Sp.regularPairs Φ.c j hj X ∧ PairOn.trivial ∈ Φ.Sp.derived j hj X := by
  have hrep := h.trivial_rep j hj (C.toTorus ((C.pi j hj).unionSites X))
  have hover := Φ.D₀.pairAt_mem_torusOver_iff (V := 1)
    (q := (1, current (PairConcrete.aC Φ.D₀.toSeqDom) Φ.c.hG 1)) |>.2
    (h.trivial_over j hj (C.toTorus ((C.pi j hj).unionSites X)))
  rw [current_one, DomainSeq.pairAt_trivial] at hover
  refine ⟨h.regular_of_mem j hj X _ ?_, 1, ?_⟩
  · rw [← Φ.D₀.pairAt_trivial, ← current_one (PairConcrete.aC Φ.D₀.toSeqDom) Φ.c.hG]
    exact Set.mem_of_eq_of_mem (Equiv.apply_symm_apply _ _) hrep
  · rw [h.derivedOver_eq]
    exact hover

/-- **The frame bounds at the trivial pair** ([WL] `eq:constant-difference`), for a frame with the
class conditions and admissible numbers. The bound of the depths is assumed here (expected from
Core `lem:collection-depth`). The first bound contains the number `E₀` of the frame. -/
theorem IsFor.hasTrivialPairData {s : StepNumbers} {D : ThresholdData} {κ κ₀ Ec θ h K : ℝ}
    {n : ℕ} (hΦ : Φ.IsFor s κ κ₀ Ec θ h) (hn : n ≤ C.k) (hcl : Φ.HasClass)
    (hs : s.IsAdmissible D C) (hγ : D.γ ≤ 1) (hκ₀ : 6 < κ₀)
    (hdepth : ∀ j, 1 ≤ j → j ≤ n → (C.L : ℝ) ^ Φ.c.collection.depth C j ≤ K / s.ĝ j) :
    Φ.HasTrivialPairData n hn (|Φ.c.E₀| + |Ec|) (K ^ 4 * scaleSum D.cg (κ₀ - 4)) := by
  obtain ⟨hreg, hcoll⟩ := hΦ.trivialPair_regular_collection hn hs hγ hκ₀ hdepth
  refine ⟨?_, hreg, fun j X _ ↦ hcl.trivial_mem_regular_and_derived _ _ X, hcoll⟩
  have hrate : 2 * kappaC + 1 ≤ 17 / 20 * Φ.c.κ := hcl.rate
  linarith only [hrate, kappaC_pos]

end StepFrame

namespace ThresholdStage

variable {κ κ₀ b : ℝ} {S : ActionStage G C.L κ C.eM} {D : ThresholdData}
  (T : ThresholdStage S D κ₀ b) {s : StepNumbers}

/-- The depths of the collection of the frame of a threshold stage satisfy
`L^{D_j} ≤ C_D / ĝ_j` with `C_D = T.KD` (Core `lem:collection-depth`). -/
theorem pow_depth_le (hα : ∀ i ≤ C.k, 0 < s.α₀ i ∧ 0 < s.α₁ i) (op : ℕ → ROperationParams)
    (s₀ : ℝ) {γ : ℝ} {hγ : 0 < γ} (hs : s.IsAdmissible { D with γ := γ, γ_pos := hγ } C)
    (hγ₁ : γ ≤ Real.exp (-(1 / 2))) (hq₀ : 0 ≤ D.q₀) (hq₁ : 0 ≤ D.q₁) {j : ℕ} (hj : j ≤ C.k) :
    (C.L : ℝ) ^ (T.consts s hα op s₀).collection.depth C j ≤ T.KD / s.ĝ j := by
  have h := (T.consts s hα op s₀).collection.pow_depth_le hs hγ₁ hq₀ hq₁ T.f_pos T.cρ_pos hj
    (congrArg (fun i ↦ s.α₀ i / T.f) (min_eq_left hj))
    (congrArg (fun i ↦ s.α₁ i / T.f) (min_eq_left hj)) rfl
  refine h.trans_eq (congrArg (· / s.ĝ j) ?_)
  simp only [CollectionRadii.depthConstant, KD, consts, CubeSystem.M]

/-- **The frame bounds at the trivial pair for the frame of a threshold stage**, over any reference
sequence ([WL] `prop:large-field-weight`, `eq:constant-difference`). The bounds depend on the
stage, `c_g` and `K` only, so they are uniform in the torus and in the order `n ≤ k`. The facts
`T.Facts s` for a small coupling and the size of the torus are those under which the frame has the
class conditions (`ThresholdStage.hasClass`). -/
theorem hasTrivialPairData_withSeq {K : ℝ} {n : ℕ} (op : ℕ → ROperationParams) (s₀ : ℝ)
    (nb : BaseNumbers) (hα : ∀ i ≤ C.k, 0 < s.α₀ i ∧ 0 < s.α₁ i) (F : RelicClasses N C) (ℓr : ℝ)
    (E : DomainSeq C.toScales C.eM C.eM_le_mT 27) (hn : n ≤ C.k) (γ : ℝ) (hγ : 0 < γ)
    (hs : s.IsAdmissible { D with γ := γ, γ_pos := hγ } C) (hγ₁ : γ ≤ Real.exp (-(1 / 2)))
    (hq₀ : 0 ≤ D.q₀) (hq₁ : 0 ≤ D.q₁) (hK : T.KD ≤ K) (hF : T.Facts s)
    (hsize : 20 * C.M * C.L ^ C.k < C.size) {Φ : StepFrame C G}
    (hΦ : Φ = (T.frame s hα F ℓr op s₀ nb).withSeq E) :
    Φ.HasTrivialPairData n hn (|S.E₀| + |T.E₀c|) (K ^ 4 * scaleSum D.cg (κ₀ - 4)) := by
  subst hΦ
  have hcl := T.hasClass (op := op) (s₀ := s₀) (nb := nb) hF hα F ℓr E hsize
  have hfor : ((T.frame s hα F ℓr op s₀ nb).withSeq E).IsFor s κ κ₀ T.E₀c T.cθ T.ch :=
    { T.frame_isFor s hα F ℓr with derivedOver_eq := hcl.derivedOver_eq }
  refine hfor.hasTrivialPairData (D := { D with γ := γ, γ_pos := hγ }) hn hcl hs
    (hγ₁.trans (Real.exp_le_one_iff.2 (by norm_num))) (by linarith only [T.κ₀_gt]) fun j _ hj ↦ ?_
  exact (T.pow_depth_le hα op s₀ hs hγ₁ hq₀ hq₁ (hj.trans hn)).trans
    (div_le_div_of_nonneg_right hK (hs.ĝ_pos j (hj.trans hn)).le)

end ThresholdStage

end CoreLean.WilsonLoop
