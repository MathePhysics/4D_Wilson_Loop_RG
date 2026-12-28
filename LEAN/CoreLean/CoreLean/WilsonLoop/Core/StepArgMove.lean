module

public import CoreLean.WilsonLoop.Core.BoundaryMoveSize

@[expose] public section

/-!
# The arguments of a step give small moves on the blocks of an old term

Core, `lem:boundary-transport`, `prop:boundary-potentials-pairs`. The bounds of the plaquettes and of the vector field of a step's argument, in the units of the sequence of the new label, imply
the hypotheses of the moves on the blocks of the old sequence, whose units are not larger.

* `smallMove_of_bounds`.
-/

open Set

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies RetainedSmallField SequenceOperators

variable {N : ℕ} {G : GaugeGroup N} {S : SeqDom} {n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The unit at a site of `Ω_i` is at least `a_i`. -/
theorem sp_le_vectorBlockSpacing {T : SeqDom} {i : ℕ} {x : Site (SequenceAverages.N0 T)} (hx : T.ef x ∈ T.Ω i) : sp T.L T.k i ≤ vectorBlockSpacing T x := by
  have h1 : i ≤ T.toDomSeq.sc x := (T.toDomSeq.mem_iff x i).1 (T.mem_toDomSeq_Ω.2 hx)
  rw [show vectorBlockSpacing T x = sp T.L T.k (T.toDomSeq.sc x) from mul_comm _ _]
  exact T.sp_mono h1

/-- **The bounds of a step's argument give a small move on the blocks of the old sequence** (`SmallMove`): the plaquettes are bounded near the blocks, and the vector field on them. -/
theorem smallMove_of_bounds {Yt Ys : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)} {A : Form1 N (SequenceAverages.N0 S)} {α ν c : ℝ}
    {𝔅 : Set (BPt (oldSeq S n))} (hRM : 2 * (S.L : ℝ) ≤ (((oldSeq S n).R * S.L ^ S.mM : ℕ) : ℝ)) (hα : 0 ≤ α) (hc : (S.L : ℝ) ^ 2 * α ≤ c) (hν : ν ≤ c) (hc0 : 0 ≤ c)
    (hU : ∀ μ x, U μ x ∈ G.carrier) (hA : ∀ μ x, A μ x ∈ G.lieC) (h0 : (0 : Mat) ∈ G.lieC)
    (hplaq : ∀ μ ν x, μ ≠ ν → PlaqIn (RetainedSmallField.fineSet S Yt) μ ν x → hs (((CoreLean.plaq U μ ν x : Matˣ) : Mat) - 1) ≤ α * (a0 S / vectorBlockSpacing S x) ^ 2)
    (hvec : ∀ μ, ∀ x ∈ RetainedSmallField.fineSet S Ys, vectorBlockSpacing S x * ‖A μ x‖ ≤ ν)
    (hYt : ∀ p ∈ 𝔅, 1 ≤ p.val.1 → ∀ x : Site (SequenceAverages.N0 S), S.ef x ∈ (oldSeq S n).Ω (p.val.1 - 1) → dist (S.ef x) p.val.2 ≤ 2 * sp S.L S.k p.val.1 → S.ef x ∈ Yt)
    (hYs : ∀ x ∈ blockSet (oldSeq S n) 𝔅, S.ef x ∈ Ys) :
    SmallMove G (oldSeq S n) c U A 0 α 𝔅 ∧ ∀ μ, ∀ x ∈ blockSet (oldSeq S n) 𝔅, vectorBlockSpacing (oldSeq S n) x * ‖A μ x‖ ≤ ν := by
  have hvec' : ∀ μ, ∀ x ∈ blockSet (oldSeq S n) 𝔅, vectorBlockSpacing (oldSeq S n) x * ‖A μ x‖ ≤ ν := fun μ x hx =>
    (mul_le_mul_of_nonneg_right (vectorBlockSpacing_oldSeq_le S n x) (norm_nonneg _)).trans (hvec μ x (hYs x hx))
  refine ⟨⟨hα, hc, hU, fun p hp hp1 => ?_, fun μ x => ⟨hA μ x, h0⟩, fun μ x hx _ => ⟨(hvec' μ x hx).trans hν, ?_⟩⟩, hvec'⟩
  · refine determiningBlock_chart_plaquettes_local (oldSeq S n) p hp1 hRM U hα (RetainedSmallField.fineSet S Yt) (fun x hx hd => hYt p hp hp1 x hx hd) fun μ ν x hμν hx => ?_
    have h1 : PlaqIn (RetainedSmallField.fineSet S Yt) μ ν x := ⟨hx.1.1, hx.2.1.1, hx.2.2.1.1, hx.2.2.2.1⟩
    refine (hplaq μ ν x hμν h1).trans (mul_le_mul_of_nonneg_left ?_ hα)
    have h2 : sp S.L S.k (p.val.1 - 1) ≤ vectorBlockSpacing S x := (sp_le_vectorBlockSpacing (T := oldSeq S n) hx.1.2).trans (vectorBlockSpacing_oldSeq_le S n x)
    have h3 : 0 < sp S.L S.k (p.val.1 - 1) := Lattices.sp_pos S.Lpos _
    have h4 := (a0_pos S).le
    exact pow_le_pow_left₀ (div_nonneg h4 (h3.le.trans h2)) (div_le_div_of_nonneg_left h4 h3 h2) 2
  · exact (mul_eq_zero_of_right _ (norm_zero (E := Mat))).le.trans hc0

end CoreLean.WilsonLoop

end
