module

public import CoreLean.RetainedAdmissibleMeanCharts
public import CoreLean.WilsonLoop.Core.MoveGaugeBound

/-!
# An admissible transformation of a small move is that of the gauged move

`lem:admissible-explicit`(iv) (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`): if
`U = (e^{ia₀A}U₀)^u` is in the axial gauge of `U₀` and `u` is admissible, `u` is the explicit
transformation `u_A`.  For the gauged move this says `U = 𝒢(A; U₀)` (`DomainSeq.gaugedMove`, which
is normalised to the axial gauge of its base).  Upstream has the uniqueness where the averages, the
transports and the logarithms are in their charts; here these are discharged for two gauge fields
with small plaquettes and a small form.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.moveGaugeConst`: the bound of the fields and the form, a number
  which depends on `G` and `L` only.

## Main statements

* `CoreLean.RetainedVariational.exists_eq_principalAdmissibleTransformation`: the uniqueness, on
  upstream's sequences.
* `CoreLean.WilsonLoop.DomainSeq.gaugedMove_eq_of_admissible`: `𝒢(A; U₀) = U`, for two fields of
  `𝔘_W(α)`.

## References

* Core, `lem:admissible-explicit`(iii), (iv) and the remark after its proof, `def:gauged-move`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedAdmissiblePair WalkLocal PairConcrete

variable {N : ℕ} [NeZero N]

/-- **An admissible transformation of a small move is the explicit one** (Core,
`lem:admissible-explicit`(iv)): there is `ρ > 0`, depending on `G` and the block size only, such
that for two gauge fields `U₀`, `U` with small plaquettes on the determining blocks and a form `A`
with `a_j |A| ≤ ρ` at the scale `a_j`, an admissible `u` with `U = (e^{ia₀A}U₀)^u` in the axial
gauge of `U₀` is the principal admissible transformation. -/
theorem exists_eq_principalAdmissibleTransformation (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ S : SeqDom, hS S = h →
      ∀ (U₀ U : Config N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → (S.L : ℝ) ^ 2 * α ≤ ρ →
      LatticeKappa.IsGField G U₀ → LatticeKappa.IsGField G U →
      (∀ p : BPt S, 1 ≤ p.val.1 → RetainedGauge.DeterminingBlockPlaquetteChart S p U₀ α) →
      (∀ p : BPt S, 1 ≤ p.val.1 → RetainedGauge.DeterminingBlockPlaquetteChart S p U α) →
      ∀ A : Form1 N (SequenceAverages.N0 S), (∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ ≤ ρ) →
      ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ,
        U = (AverageHolo.moveC U₀ (aC S • A)).gauge u → RetainedGauge.InAxialGauge S .mean U₀ U →
        RetainedGauge.Admissible S .mean U₀ u →
        u = RetainedGauge.principalAdmissibleTransformation S .mean U₀
          (AverageHolo.moveC U₀ (aC S • A)) := by
  obtain ⟨c₄, -, c, C₁, C₂, -, -, hc, -, -, -, -, -, hPair⟩ :=
    retained_admissible_pair_small_fields_of_block_charts G hGc h hh one_pos
  refine ⟨c / 2, by positivity, fun S hS U₀ U α hα hαc hU₀ hU hpl₀ hpl A hA u hUu hax hadm ↦ ?_⟩
  have h0 (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
      vectorBlockSpacing S x * ‖(0 : Form1 N (SequenceAverages.N0 S)) μ x‖ ≤ c / 2 := by
    simp only [Pi.zero_apply, norm_zero, mul_zero]
    positivity
  have hαc' : (S.L : ℝ) ^ 2 * α ≤ c := hαc.trans (half_le_self hc.le)
  have hP := (hPair S hS U₀ 0 A α hα hαc' hU₀ hpl₀ fun μ x ↦ ⟨h0 μ x, hA μ x⟩).1
  have hchart := hP.open_charts
  have hchart' := (hPair S hS U 0 0 α hα hαc' hU hpl fun μ x ↦ ⟨h0 μ x, h0 μ x⟩).1.open_charts
  have hdef := hP.defined
  simp only [smul_zero, RelativeAverage.moveC_zero] at hchart hchart' hdef
  have hgood {n : ℕ} [NeZero n] {V : Config N n} {z : Site n} {k : ℕ}
      (h : RelativeAverage.GoodAt V z k) : RelativeAverage.MeanTransportChartAt V z k :=
    fun x i ↦ ⟨h.1 x i, (h.expsG_le x i).trans (by norm_num)⟩
  -- the transports of the four configurations are defined, so that `u` is the explicit one
  have hu := RetainedGauge.admissibleTransformation_unique_of_covariant S .mean U₀ _ u (hUu ▸ hax)
    hadm (RetainedGauge.admissibleTransformationCovariant_of_charts S .mean U₀ _ u
      fun p j hj y hy ↦ by
        obtain ⟨-, -, -, h₀, h₁, h₂, -⟩ := hchart p j hj
        exact ⟨hgood (h₀ y hy), hgood (h₁ y hy), hUu ▸ hgood ((hchart' p j hj).2.2.2.1 y hy),
          hgood (h₂ y hy)⟩)
  funext x
  have hx := hP.principal x
  simp only [smul_zero, RelativeAverage.moveC_zero] at hx
  rw [hx, RetainedGauge.admissibleTransformation_unique S .mean U₀ _ _ hdef, hu]

end CoreLean.RetainedVariational

namespace CoreLean.WilsonLoop.DomainSeq

open SequenceOperators RetainedVariational PairConcrete WalkLocal

variable {N : ℕ} [NeZero N] (G : GaugeGroup N) [CompactSpace G.carrier]

/-- `exists_eq_principalAdmissibleTransformation` for the gauged move of a field of `𝔘_W(α)`. -/
theorem exists_gaugedMove_eq_of_admissible (L : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      [NeZero R] (D : DomainSeq S e he R) {hG : G.LieInput} {W : Finset (Site S.size)}
      {U₀ U : GField G S.size} {α : ℝ} {A : Form1 N S.size}
      {u : Site (SequenceAverages.N0 D.toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ},
      2 * S.L ≤ R * S.L ^ e → D.HasCollar W → 0 ≤ α → α ≤ ρ →
      SupportField.restrict W U₀ ∈ regularFields D W hG α →
      SupportField.restrict W U ∈ regularFields D W hG α →
      (∀ μ x, vectorBlockSpacing D.toSeqDom x * ‖Form1.cast D.size_eq_N0 A μ x‖ ≤ ρ) →
      U.toConfig.cast D.size_eq_N0 = (AverageHolo.moveC (U₀.toConfig.cast D.size_eq_N0)
        (aC D.toSeqDom • Form1.cast D.size_eq_N0 A)).gauge u →
      RetainedGauge.InAxialGauge D.toSeqDom .mean (U₀.toConfig.cast D.size_eq_N0)
        (U.toConfig.cast D.size_eq_N0) →
      RetainedGauge.Admissible D.toSeqDom .mean (U₀.toConfig.cast D.size_eq_N0) u →
      D.gaugedMove A U₀.toConfig = U.toConfig := by
  by_cases hL : 1 ≤ (L - 1) / 2
  · obtain ⟨c, hc, H⟩ :=
      exists_eq_principalAdmissibleTransformation G G.isClosed_mats ((L - 1) / 2) hL
    have hL₀ : (0 : ℝ) < L := by
      have : 0 < L := by omega
      exact_mod_cast this
    refine ⟨min c (c / L ^ 2), by positivity, ?_⟩
    intro S hS e he R _ D hG W U₀ U α A u hRM hW hα hαρ hU₀ hU hA hUu hax hadm
    have hα' : (S.L : ℝ) ^ 2 * α ≤ c := by
      rw [hS]
      exact (le_div_iff₀' (by positivity)).1 (hαρ.trans (min_le_right _ _))
    have hGF (F : GField G S.size) : LatticeKappa.IsGField G (F.toConfig.cast D.size_eq_N0) := by
      rw [← GField.toConfig_cast]
      exact GField.isGField_toConfig _
    have hu := H D.toSeqDom (hS ▸ rfl) _ _ α hα hα' (hGF U₀) (hGF U)
      (determiningBlockPlaquetteChart_of_mem_regularFields hRM hW hα hU₀)
      (determiningBlockPlaquetteChart_of_mem_regularFields hRM hW hα hU) _
      (fun μ x ↦ (hA μ x).trans (min_le_left _ _)) u hUu hax hadm
    have h : (D.gaugedMove A U₀.toConfig).cast D.size_eq_N0 = U.toConfig.cast D.size_eq_N0 := by
      rw [cast_gaugedMove, hUu, hu]
      rfl
    simpa only [Config.cast_cast, Config.cast_rfl] using congrArg (Config.cast D.size_eq_N0.symm) h
  · exact ⟨1, one_pos, fun {S} hS ↦ absurd S.three_le_L (by omega)⟩

/-- **The bound for the uniqueness of the gauged move** (Core, the numbers of
`lem:admissible-explicit`(iv) and `prop:relative-average-order`): a positive number which depends on
`G` and `L` only; see `gaugedMove_eq_of_admissible`. -/
def moveGaugeConst (L : ℕ) : ℝ := (exists_gaugedMove_eq_of_admissible G L).choose

theorem moveGaugeConst_pos (L : ℕ) : 0 < moveGaugeConst G L :=
  (exists_gaugedMove_eq_of_admissible G L).choose_spec.1

variable {G} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
  {hG : G.LieInput} {W : Finset (Site S.size)} {U₀ U : GField G S.size} {α : ℝ}
  {A : Form1 N S.size} {u : Site (SequenceAverages.N0 D.toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- **A representation by an admissible transformation is the gauged move** (Core,
`lem:admissible-explicit`(iv)): let `U₀` and `U` lie in `𝔘_W(α)`, let `U = (e^{ia₀A}U₀)^u` be in the
axial gauge of `U₀` with an admissible `u`, and let `α` and `a_j |A|`, at the sites of the scale
`a_j`, be at most `moveGaugeConst G L`.  Then `𝒢(A; U₀) = U`.  The base `U₀` need neither be
critical nor in the axial gauge. -/
theorem gaugedMove_eq_of_admissible (hRM : 2 * S.L ≤ R * S.L ^ e) (hW : D.HasCollar W)
    (hα : 0 ≤ α) (hαc : α ≤ moveGaugeConst G S.L)
    (hU₀ : SupportField.restrict W U₀ ∈ regularFields D W hG α)
    (hU : SupportField.restrict W U ∈ regularFields D W hG α)
    (hA : ∀ μ x, vectorBlockSpacing D.toSeqDom x * ‖Form1.cast D.size_eq_N0 A μ x‖ ≤
      moveGaugeConst G S.L)
    (hUu : U.toConfig.cast D.size_eq_N0 = (AverageHolo.moveC (U₀.toConfig.cast D.size_eq_N0)
      (aC D.toSeqDom • Form1.cast D.size_eq_N0 A)).gauge u)
    (hax : RetainedGauge.InAxialGauge D.toSeqDom .mean (U₀.toConfig.cast D.size_eq_N0)
      (U.toConfig.cast D.size_eq_N0))
    (hadm : RetainedGauge.Admissible D.toSeqDom .mean (U₀.toConfig.cast D.size_eq_N0) u) :
    D.gaugedMove A U₀.toConfig = U.toConfig :=
  (exists_gaugedMove_eq_of_admissible G S.L).choose_spec.2 rfl D hRM hW hα hαc hU₀ hU hA hUu hax
    hadm

end CoreLean.WilsonLoop.DomainSeq
