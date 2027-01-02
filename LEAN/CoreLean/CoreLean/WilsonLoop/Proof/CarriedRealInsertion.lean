module

public import CoreLean.WilsonLoop.Proof.BackgroundAveragesRun
public import CoreLean.WilsonLoop.Proof.FullyDressed
import CoreLean.WilsonLoop.Proof.RunInsertionDeviation

/-!
# A carried insertion at the background of a later order — [WL] `prop:carried-real`(i)

[WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`) `prop:carried-real`(i): a group `W` of the deviation
species of an earlier step satisfies `eq:per-insertion` at the background of a later step, and its
insertion vanishes at the reference data.  The background `U_n` of a field of the flat term of
`ϱ_n` is, by `lem:background-averages`, the background of a field of a flat term of every earlier
order `i ≥ 1`.  The insertion is the same function at both orders, and its arguments, the pair of
the background with its current and the outer variables, are the same.  So the inequality of the
earlier form at the earlier field is the inequality of the later form at the later field.

## Main statements

* `ChainRunSetting.TestedField.HasBackgroundAverages.exists_termField`: the average `M^i(U_n)` is
  the block field of a field of the support of a flat term of the order `i`.
* `ChainRunSetting.exists_termField_backgroundField_eq`: this field has the background and the outer
  variables of the given one.
* `DressedLoopForm.insertionAt_eq_of_carried`: an unchanged insertion has the same value at two
  fields with the same background and the same outer variables.
* `DressedLoopForm.IsDressed.perInsertion_le_of_carried`: `eq:per-insertion` passes to a later form
  which has the same insertion, no larger weight and no smaller coefficient.
* `ChainRunSetting.perInsertion_le_of_carried`: the two assertions of `prop:carried-real`(i) for
  two fields of a run with the same background and the same outer variables.

## Implementation notes

* **The carried group.**  A group is its step and its geometry, so a group `W` of a term of the
  order `m` is the group `⟨Fin.castLE h W.1, W.2⟩` of a term of the order `n ≥ m`.  Its step, its
  traversals, its comparison regions and the deviation `Dev_𝔪(W; U)` are those of `W`.
* **What is assumed.**  That the later form has the insertion of the earlier one at the group
  (expected from `def:dressed-loop`(iii)), and the comparison of the weights and the coefficients,
  are hypotheses.  `exists_termField_backgroundField_eq` gives some flat term of the earlier order,
  and does not say that it is the one from which the later term was formed.

## References

* [WL], `prop:carried-real`(i), `lem:background-averages`, `def:dressed-loop`, `eq:per-insertion`.
-/

public section

open scoped Matrix.Norms.L2Operator TensorProduct

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### An unchanged insertion at two terms with the same background -/

namespace DressedLoopForm

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {κ : Type*} [DecidableEq κ] {d : κ → ℕ}
  {γ : κ → List (Bond C.size)} {m n : ℕ} {t : CoreTerm C G m} {t' : CoreTerm C G n}
  {F : DressedLoopForm t γ (d := d)} {H : DressedLoopForm t' γ (d := d)}
  {W : TermGroup C γ t.label.ord_le}

/-- **An unchanged insertion has the same value at two fields with the same background** ([WL]
`prop:carried-real`(i): "the insertion is the same function at both steps"): if the form `H` of a
term of the order `n ≥ m` has at the group `W` the insertion of the form `F` of a term of the order
`m`, and the fields `x'` and `x` have the same background and the same outer variables, then
`Y_W` has the same value at `x'` and at `x`. -/
theorem insertionAt_eq_of_carried (h : m ≤ n) {x : t.Field} {x' : t'.Field}
    (hU : t.backgroundField x = t'.backgroundField x')
    (ho : t.outerVariables x = t'.outerVariables x')
    (hY : ∀ q o, H.insertion ⟨Fin.castLE h W.1, W.2⟩ q o = F.insertion W q o)
    (a : ℂ) (hG : G.LieInput) :
    H.insertionAt a hG x' ⟨Fin.castLE h W.1, W.2⟩ = F.insertionAt a hG x W := by
  have hc : t.backgroundConfig x = t'.backgroundConfig x' := congrArg GField.toConfig hU
  rw [insertionAt, hY, insertionAt, hc, ho]

variable [Fintype κ] {π : ∀ c, UnitaryRep G (d c)} {Λ : ℝ} {c : DressedLoopConstants Λ}
  {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}

/-- **`eq:per-insertion` for an unchanged insertion at a later term** ([WL]
`prop:carried-real`(i)): let `F` be a dressed form of a term of the order `m` and `W` a group of its
deviation species, and let the form `H` of a term of the order `n ≥ m` have at `W` the insertion of
`F`, no larger weight `θ(W)` and no smaller coefficient `b_W`.  At a field `x'` of the later term
with the background and the outer variables of a field `x` of the support of the earlier one,
`e^{θ(W)} ‖Y_W‖ ≤ b_W Dev_𝔪(W; U)` with the weight and the coefficient of `H`, for every traversal
`𝔪` of the step of `W` in its interval. -/
theorem IsDressed.perInsertion_le_of_carried (hF : F.IsDressed π c b a hG) (h : m ≤ n)
    (hW : F.IsDeviationSpecies W) {x : t.Field} {x' : t'.Field} (hx : t.integrand x ≠ 0)
    (hU : t.backgroundField x = t'.backgroundField x')
    (ho : t.outerVariables x = t'.outerVariables x')
    (hY : ∀ q o, H.insertion ⟨Fin.castLE h W.1, W.2⟩ q o = F.insertion W q o)
    (hθ : H.θ ⟨Fin.castLE h W.1, W.2⟩ ≤ F.θ W)
    (hb : F.perInsertionCoeff W ≤ H.perInsertionCoeff ⟨Fin.castLE h W.1, W.2⟩)
    {𝔪 : κ × ℕ} (h𝔪 : 𝔪 ∈ W.2.traversals C.M) :
    Real.exp (H.θ ⟨Fin.castLE h W.1, W.2⟩) *
        ‖H.insertionAt a hG x' ⟨Fin.castLE h W.1, W.2⟩‖ ≤
      H.perInsertionCoeff ⟨Fin.castLE h W.1, W.2⟩ *
        W.insertionDeviation 𝔪 (t'.backgroundField x') := by
  rw [insertionAt_eq_of_carried h hU ho hY, ← hU]
  calc Real.exp (H.θ ⟨Fin.castLE h W.1, W.2⟩) * ‖F.insertionAt a hG x W‖
      ≤ Real.exp (F.θ W) * ‖F.insertionAt a hG x W‖ := by gcongr
    _ ≤ F.perInsertionCoeff W * W.insertionDeviation 𝔪 (t.backgroundField x) :=
      hF.perInsertion_le x hx W hW 𝔪 h𝔪
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (W.2.insertionDeviation_nonneg _ _ _ _)

end DressedLoopForm

namespace ParameterConstants.ChainRunSetting

variable {N L : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {P : ZeroCouplingSetting G L} {PC : ParameterConstants L} {eMc : ℕ} {O : OldTestsConstants}
  {Hc : HistoryPlaquetteConstants}

/-! ### The earlier fields with the background of a flat term -/

/-- **The averages of the background are block fields of the support** ([WL]
`lem:background-averages`: "for every `i ≤ k` the field `V^*_i` is a field of the term without
large-field regions of `ϱ_i`"): for `1 ≤ i ≤ n` there is a field of the support of a flat term of
the order `i` with the block field `V*_i = M^i(U_n)`.  The order `0` is excluded, as `TermField`
has orders at least `1`. -/
theorem TestedField.HasBackgroundAverages.exists_termField {Z : PC.ChainRunSetting G P eMc O Hc}
    {z : Z.TestedField} (h : z.HasBackgroundAverages) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ z.n) :
    ∃ w : Z.TermField, w.n = i ∧ w.term.label.NoLargeFields ∧
      w.term.toBlock w.y = Data.averages Z.runData.c.hr (z.term.backgroundField z.y) w.n := by
  obtain ⟨i₀, hℓ, y, hy, hint, -⟩ := h.exists_field i hi
  exact ⟨⟨i, hi.trans z.n_le, h1, i₀, y, hint⟩, rfl, hℓ, hy⟩

variable (Z : PC.ChainRunSetting G P eMc O Hc) (z : Z.TermField)

/-- **The background of a flat term is the background of a flat term of every earlier order**
([WL] `lem:background-averages`, `prop:carried-real`(i)): let `z` be a field of the support of a
term of the order `n` without large-field regions, with the assertions of `lem:background-averages`
(`PreCouplingConstants.eventually_hasBackgroundAverages` gives them for small `γ`).  For
`1 ≤ i ≤ n` some term of the order `i` without large-field regions has a field of its support with
the same background and the same outer variables. -/
theorem exists_termField_backgroundField_eq (h : z.toTestedField.HasBackgroundAverages)
    (hZ : z.term.label.NoLargeFields) (i : ℕ) (h1 : 1 ≤ i) (hi : i ≤ z.n) :
    ∃ w : Z.TermField, w.n = i ∧ w.term.label.NoLargeFields ∧
      w.term.backgroundField w.y = z.term.backgroundField z.y ∧
      w.term.outerVariables w.y = z.term.outerVariables z.y := by
  obtain ⟨w, hn, hℓ, hw⟩ := h.exists_termField h1 hi
  refine ⟨w, hn, hℓ, ?_,
    (w.outerVariables_eq_zero hℓ _).trans (z.outerVariables_eq_zero hZ _).symm⟩
  rw [w.backgroundField_eq]
  exact z.backgroundField_averages_eq hZ (hn.trans_le hi) hℓ (w.toTestedField.data_self.trans hw)

/-! ### The carried groups -/

variable {κ : Type*} [DecidableEq κ] [Fintype κ] {d : κ → ℕ}
  {γ : κ → List (Bond Z.setting.cubeSystem.size)} {Λ : ℝ}

/-- **The carried groups at the real backgrounds** ([WL] `prop:carried-real`(i)): let `w` and `z`
be fields of the support of terms of a run, of the orders `m ≤ n`, with the same background and the
same outer variables (`exists_termField_backgroundField_eq`).  Let `F` be a form of the strong class
at the term of `w`, and `V` the group of the order `n` given by a group `W` of the deviation species
of `F`.  Then for a form `H` at the term of `z`, `Y_V` vanishes at the reference data, and
`e^{θ(V)} ‖Y_V(U_n, J_n)‖ ≤ b_V Dev_𝔪(V; U_n)` at every traversal `𝔪` of the step at which `W` was
made, in its interval.

Assumed here: the insertion of `H` at `V` is that of `F` at `W` (expected from
`def:dressed-loop`(iii)), `θ_H(V) ≤ θ_F(W)`, and `b_F(W) ≤ b_H(V)` (an equality in
`def:dressed-loop`(ii), where `b_W` is fixed at the step at which `W` was made).  No clause of the
class is assumed of `H`. -/
theorem perInsertion_le_of_carried (w : Z.TermField) (h : w.n ≤ z.n)
    (π : ∀ i, UnitaryRep G (d i)) (c : DressedLoopConstants Λ) (bs : ℕ → DressedLoopBounds)
    (F : FullDressedLoopForm w.term γ (d := d)) (H : DressedLoopForm z.term γ (d := d))
    (W : TermGroup Z.setting.cubeSystem γ w.term.label.ord_le)
    (V : TermGroup Z.setting.cubeSystem γ z.term.label.ord_le)
    (hV : V = ⟨Fin.castLE h W.1, W.2⟩)
    (hF : F.IsFullyDressed π c bs (Z.scales.spacing 0) Z.runData.c.hG)
    (hW : F.IsDeviationSpecies W)
    (hU : w.term.backgroundField w.y = z.term.backgroundField z.y)
    (ho : w.term.outerVariables w.y = z.term.outerVariables z.y)
    (hY : ∀ q o, H.insertion ⟨Fin.castLE h W.1, W.2⟩ q o = F.insertion W q o)
    (hθ : H.θ V ≤ F.θ W) (hb : F.perInsertionCoeff W ≤ H.perInsertionCoeff V) :
    H.insertion V PairOn.trivial 0 = 0 ∧ ∀ p ∈ V.2.traversals Z.setting.cubeSystem.M,
      Real.exp (H.θ V) * ‖H.insertionAt (Z.scales.spacing 0) Z.runData.c.hG z.y V‖ ≤
        H.perInsertionCoeff V * V.insertionDeviation p (z.term.backgroundField z.y) := by
  subst hV
  exact ⟨(hY _ _).trans (hF.insertion_trivial W hW), fun p hp ↦
    hF.isDressed.perInsertion_le_of_carried h hW w.integrand_ne_zero hU ho hY hθ hb hp⟩

end ParameterConstants.ChainRunSetting

end CoreLean.WilsonLoop
