module

public import CoreLean.WilsonLoop.Proof.CommonFlatTerm

/-!
# The flat terms of a run by their terms of origin — [WL] `lem:background-averages`

The step of [WL] `thm:inductive-step` carries to a term of `ϱ_{n+1}` the groups of the dressed loop
on its term of origin in `ϱ_n` (`eq:carried-step`, `ChainRunSetting.parent`).  The estimates of
`prop:carried-real`(i) for these groups need the fields of the new term to lift to that term.  This
file proves the lift for one chain of terms, `i_0, i_1, …, i_k`, each the term of origin of the
next, and determines the children which belong to the chain: those whose fresh term is without
large-field regions, which are all the children without large-field regions of a term of the chain
(`RunData.hasFlatFreshTerm_iff`).

## Main statements

* `ChainRunSetting.IsPositiveAtFlatAverages.of_parent`: if the term of origin is positive at the
  averages of all later flat backgrounds, so is the new term, if its fresh term is flat.
* `ChainRunSetting.exists_chain_isPositiveAtFlatAverages`: the chain of such terms, each the term of
  origin of the next.
* `ChainRunSetting.exists_chain_isCommonFlatTerm`,
  `PreCouplingConstants.eventually_exists_chain_isCommonFlatTerm`: its terms of the orders `1 ≤ k`
  are common flat terms.
* `ChainRunSetting.IsCommonFlatTerm.lift_of_parent`: the fields of a flat term lift to its term of
  origin, if that is a common flat term.

## Implementation notes

There are two kinds of flat terms (`RunData.noLargeFields_parent_or`).  For the first kind the term
of origin is flat, and so is the fresh term.  For the second kind the term of origin and the fresh
term have large-field regions, and the components of the first class cover those of the fresh term.
In the Core the terms of the second kind are summed into the others (`eq:r-exponentiation`); here
they are terms of their own, and nothing is asserted of them: `IsCommonFlatTerm.lift_of_parent`
never applies to them, as its hypothesis makes the term of origin flat.  So a flat term of an order
`n ≤ k` is in the chain, or it or one of its ancestors is of the second kind.

For a term of the first kind whose term of origin is not in the chain,
`TestedField.toBlock_eq_averages_iff` reduces the lift of a later flat field with the background `U`
to one condition: the integrand of the term of origin does not vanish at some field over `M^k(U)`.

## References

* [WL] `lem:background-averages`, `eq:carried-step`, `prop:carried-real`(i), `sec:reference-gas`.
* Core `def:step-regions`(vi), `def:r-operation`, `eq:r-exponentiation`.
-/

@[expose] public section

open Filter

open scoped Topology ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

variable {N L : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

namespace ParameterConstants.ChainRunSetting

variable {P : ZeroCouplingSetting G L} {PC : ParameterConstants L} {eMc : ℕ}
  {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants} {Z : PC.ChainRunSetting G P eMc O Hc}

section Chain

variable [ConnectedSpace G.carrier]

/-- **The positivity at the averages of all later flat backgrounds passes from the term of origin to
every term whose fresh term is without large-field regions** ([WL] `lem:background-averages`,
`eq:carried-step`): there is only one such term (`eq_of_parent_eq`). -/
theorem IsPositiveAtFlatAverages.of_parent {n : ℕ} {hn : n + 1 ≤ Z.k}
    {p : (Z.density (n + 1) hn).Index} (hp : Z.HasFlatFreshTerm hn p)
    (h : IsPositiveAtFlatAverages (Nat.le_of_succ_le hn) (Z.parent hn p)) :
    IsPositiveAtFlatAverages hn p := by
  obtain ⟨p', hp', hf, h'⟩ := h.exists_child
  exact Z.eq_of_parent_eq hn hp hf hp'.symm ▸ h'

variable (Z) in
/-- **The chain of flat terms of a run** ([WL] `lem:background-averages`, `eq:carried-step`): at
every order `n ≤ k` a term of `ϱ^h_n` positive at the averages of all later flat backgrounds, each
the term of origin of the next. -/
theorem exists_chain_isPositiveAtFlatAverages :
    ∃ i : ∀ n (hn : n ≤ Z.k), (Z.density n hn).Index,
      (∀ n hn, IsPositiveAtFlatAverages hn (i n hn)) ∧
      ∀ n (hn : n + 1 ≤ Z.k), Z.parent hn (i (n + 1) hn) = i n (Nat.le_of_succ_le hn) ∧
        Z.HasFlatFreshTerm hn (i (n + 1) hn) := by
  choose g hg hf hpos using fun n (hn : n + 1 ≤ Z.k)
    (i : {i // IsPositiveAtFlatAverages (Nat.le_of_succ_le hn) i}) ↦ i.2.exists_child
  let s : ∀ n (hn : n ≤ Z.k), {i // IsPositiveAtFlatAverages hn i} := fun n ↦
    Nat.rec (fun h0 ↦ ⟨_, (Z.hasCommonPositiveTop_flatAverages 0 h0).choose_spec⟩)
      (fun n ih hn ↦ ⟨g n hn (ih (Nat.le_of_succ_le hn)), hpos n hn _⟩) n
  exact ⟨fun n hn ↦ (s n hn).1, fun n hn ↦ (s n hn).2, fun n hn ↦ ⟨hg n hn _, hf n hn _⟩⟩

variable (Z) in
/-- **The chain of common flat terms** ([WL] `lem:background-averages`, `eq:carried-step`) of a run
whose numbers `ε̂_i` satisfy the hypotheses of Core `lem:old-tests`: at every order `1 ≤ n ≤ k` a
common flat term, each the term of origin of the next. -/
theorem exists_chain_isCommonFlatTerm
    (hε : ∀ i < Z.k, PC.flatDataFactor P.K.B₃ * (Z.runData.c.ε i).toReal ≤ Z.runData.O.c₈ ∧
      ENNReal.ofReal (Z.runData.O.tailBound Z.setting.cubeSystem (i + 1) *
        (PC.flatDataFactor P.K.B₃ * (Z.runData.c.ε i).toReal)) ≤ Z.runData.c.ϑ i) :
    ∃ i : ∀ n (hn : n ≤ Z.k), (Z.density n hn).Index,
      (∀ n hn, 1 ≤ n → IsCommonFlatTerm hn (i n hn)) ∧
      ∀ n (hn : n + 1 ≤ Z.k), Z.parent hn (i (n + 1) hn) = i n (Nat.le_of_succ_le hn) ∧
        Z.HasFlatFreshTerm hn (i (n + 1) hn) :=
  (Z.exists_chain_isPositiveAtFlatAverages).imp fun _ h ↦
    ⟨fun n hn h1 ↦ (h.1 n hn).isCommonFlatTerm hε h1, h.2⟩

end Chain

/-- **The fields of a flat term lift to its term of origin, if that is a common flat term** ([WL]
`lem:background-averages`, `prop:carried-real`(i), `eq:carried-step`): every field of the support of
the new term has the background and the outer variables of a field of the support of the term of
origin.  That the term of origin is a common flat term is assumed here; it is so along the chain of
`exists_chain_isCommonFlatTerm`, and not proved for the other flat terms. -/
theorem IsCommonFlatTerm.lift_of_parent {n : ℕ} {hn : n + 1 ≤ Z.k}
    {i : (Z.density n (Nat.le_of_succ_le hn)).Index}
    (h : IsCommonFlatTerm (Nat.le_of_succ_le hn) i) {p : (Z.density (n + 1) hn).Index}
    (hi : Z.parent hn p = i) (hp : ((Z.density (n + 1) hn).term p).label.NoLargeFields) :
    0 < n → ∀ x, ((Z.density (n + 1) hn).term p).integrand x ≠ 0 →
      ∃ y, ((Z.density n (Nat.le_of_succ_le hn)).term (Z.parent hn p)).integrand y ≠ 0 ∧
        ((Z.density n (Nat.le_of_succ_le hn)).term (Z.parent hn p)).backgroundField y =
          ((Z.density (n + 1) hn).term p).backgroundField x ∧
        ((Z.density n (Nat.le_of_succ_le hn)).term (Z.parent hn p)).outerVariables y =
          ((Z.density (n + 1) hn).term p).outerVariables x := by
  subst hi
  exact fun h0 ↦ h.exists_backgroundField_eq h0 n.le_succ hn hp

end ParameterConstants.ChainRunSetting

namespace PreCouplingConstants

open ParameterConstants ParameterConstants.ChainRunSetting

variable [ConnectedSpace G.carrier] (C : PreCouplingConstants L) (P : ZeroCouplingSetting G L)
  (eMc : ℕ) (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants)

/-- **The chain of common flat terms for small `γ`** ([WL] `lem:background-averages`,
`eq:carried-step`), on every chain run. -/
theorem eventually_exists_chain_isCommonFlatTerm :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ (hg : C.IsSmallCoupling g)
      (Z : (C.toParameterConstants g hg).ChainRunSetting G P eMc O Hc),
      ∃ i : ∀ n (hn : n ≤ Z.k), (Z.density n hn).Index,
        (∀ n hn, 1 ≤ n → IsCommonFlatTerm hn (i n hn)) ∧
        ∀ n (hn : n + 1 ≤ Z.k), Z.parent hn (i (n + 1) hn) = i n (Nat.le_of_succ_le hn) ∧
          Z.HasFlatFreshTerm hn (i (n + 1) hn) := by
  filter_upwards [C.eventually_flatData_le P eMc O Hc] with g h hg Z
  exact Z.exists_chain_isCommonFlatTerm (h hg Z)

end PreCouplingConstants

end CoreLean.WilsonLoop
