module

public import CoreLean.WilsonLoop.Proof.Construction

@[expose] public section

/-!
# Theorem 1.5 of [WL] (Uniform Bound and Limit)

The headline is `CoreLean.WilsonLoop.boundAndLimit`: for a compact connected group `G ⊂ U(N)`
(`[CompactSpace G.carrier]`, `[ConnectedSpace G.carrier]`) with simple Lie algebra, every
`Λ_* ≥ 2`, and every odd blocking factor `L ≥ L₀(Λ_*)` with the explicit `L₀` of [WL]
`eq:blocking-factor-condition` (`blockingThreshold`), there is an RG construction for which [WL]
Theorem 1.5 (`BoundAndLimit`) and the Nonvanishing proposition (`Nonvanishing`) hold.  In it the
constants of the window of the bare coupling are those of [WL] `thm:coupling-flow`,
`b = 2 c ln L - δ'` and `b' = 2 c ln L + δ'` with the one-loop coefficient `c = 11 κ / (48 π²)`
of `G` (`CoreLean.GaugeGroup.oneLoopCoefficient`), and the running couplings and the step
coefficients depend neither on the torus nor on the loops.
`CoreLean.WilsonLoop.existentialBoundAndLimit` derives the construction-free form
`ExistentialBoundAndLimit`.

The construction and its estimates remain to be formalised in
`CoreLean.WilsonLoop.exists_flowData_stepFactors_of_window`, and the one-loop window of the
coefficients at zero coupling, `CoreLean.WilsonLoop.exists_abs_sum_zeroCouplingCoeff_sub_le`, in
the two estimates of symbols from which it is proved,
`CoreLean.WilsonLoop.exists_gaussianTotal_symbol_sub_le` and
`CoreLean.WilsonLoop.exists_gaussianTotal_symbol_sub_oneLoop_le`;
the coupling flow is proved from the properties of its coefficients in
`CoreLean.WilsonLoop.FlowData.couplingFlow`.

## How the statement differs from [WL]

The RG construction is asserted to exist: its running couplings, stopping index and step
coefficients `μ`, `ζ` (`RGConstruction.stepMass`, `RGConstruction.stepCorner`) are data
constrained only by the fields of `RGConstruction` and the conditions of `BoundAndLimit` and
`Nonvanishing`, and not the objects
which [WL] defines from the construction (`def:construction`; for `μ`, `ζ`: `def:step-factor`,
`def:r-coefficients`, `eq:line-coefficient`, `eq:corner-coefficient`).  This weakens the
statement:

* the step coefficients, which in [WL] too depend on the character (through `π` in the
  insertions, `def:step-factor`), are free data, and the number `ḡ₁` and the function `ℓ` of
  the nonvanishing are existential, as in [WL] (`eq:nonvanishing-function`).  The nonvanishing
  applies only at `ḡ ≤ ḡ₁` to ensembles of admissible loops of small diameter with
  `eq:nonvanishing-length`.  For every character `χ`, above a coupling threshold depending on
  `c_χ` (and on `q` and `T/u`) which the witness may choose, `ℓ(c_χ, ḡ) = 0` and the
  nonvanishing does not constrain the coefficients of `χ`; growing coefficients then make the
  bound and the limit trivial for the ensembles whose characters all lie above their thresholds
  (compare `CoreLean.WilsonLoop.boundOnly_trivial`);
* hence the bound and the limit have content character by character, at couplings below a
  threshold which depends on the character, whereas in [WL] `thm:main` the coefficients of every
  character are determined by the one construction, which gives the bound and the limit at every
  `ḡ ∈ (0, γ₀]` and every level `q ≥ q_♯(c_𝒞, ḡ)`.

The difference disappears once `μ` and `ζ` are defined from the construction.
-/

noncomputable section

namespace CoreLean
namespace WilsonLoop

variable {N : ℕ}

variable (G : GaugeGroup N) [CompactSpace G.carrier]

/-- **Theorem 1.5 of [WL]** (Uniform Bound and Limit), with the Nonvanishing proposition of [WL]
for the same construction.  For every `Λ_* ≥ 2` and every odd blocking factor
`L ≥ L₀(Λ_*) = max(2^52, 4 Λ_*² L₀^×)` ([WL] `eq:blocking-factor-condition`) there is an RG
construction whose window is that of [WL] `thm:coupling-flow` for the one-loop coefficient of `G`
and for which the bound, the limit, and the nonvanishing hold.  The group is compact and connected
([WL] `sec:lattice-theory`, the Core's `sec:group`), as the typeclasses `[CompactSpace G.carrier]`
and `[ConnectedSpace G.carrier]`.

The construction is asserted to exist, not defined as in [WL] `def:construction`: its running
couplings and its step coefficients (`def:step-factor`, `def:r-coefficients`) are data.  While
the step coefficients are existential, for each character they can make the bound and the limit
trivial above a coupling threshold depending on the character (and on `q` and `T/u`), for the
ensembles whose characters all lie above their thresholds, because `ḡ₁` and `ℓ` of the
nonvanishing are existential, as in [WL] (`eq:nonvanishing-function`).  The bound and the limit
therefore have content character by character at small coupling, whereas in [WL] `thm:main` the
coefficients of every character are determined by the one construction, which gives them at
every `ḡ ∈ (0, γ₀]` (see the module docstring). -/
theorem boundAndLimit [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    ∃ rg : RGConstruction G L, BoundAndLimit rg Λstar ∧ Nonvanishing rg Λstar := by
  obtain ⟨rg, hflow, hbound, hcomp, hn⟩ :=
    exists_rgConstruction G hsimple Λstar L hΛ hOdd hL
  exact ⟨rg, RGConstruction.boundAndLimit_of hflow hbound hcomp, hn⟩

private theorem MainBound.later {W : ℕ → ℂ} {J₀ J₁ : ℕ} {B : ℝ}
    (h : MainBound W J₀ B) (hJ : J₀ ≤ J₁) : MainBound W J₁ B := by
  refine ⟨fun K hK ↦ h.1 K (hJ.trans hK), ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hJ
  simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using (summable_nat_add_iff d).2 h.2

/-- **The construction-free form of Theorem 1.5 and of the Nonvanishing proposition of [WL]**
(`ExistentialBoundAndLimit`), from `boundAndLimit`, with the later of the two starting cutoffs
for each ensemble. -/
theorem existentialBoundAndLimit [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ExistentialBoundAndLimit G := by
  intro Λstar L _ hΛ hOdd hL
  obtain ⟨rg, ⟨hflow, hb⟩, hn⟩ := boundAndLimit G hsimple Λstar L hΛ hOdd hL
  refine ⟨rg.constants, hflow.hasOneLoopRate, rg.bareCoupling, rg.stoppingIndex,
    fun gbar K ↦ rg.stepMass K gbar, fun gbar K ↦ rg.stepCorner K gbar, fun gbar hg hg' ↦
      ⟨hflow.inWindow hg hg', fun q ↦ rg.level_le_stoppingIndex gbar q hg hg'⟩, fun mT ↦ ?_⟩
  obtain ⟨nv, hn⟩ := hn mT
  refine ⟨nv, fun gbar hg hg' q hq ↦ ?_⟩
  obtain ⟨J₀, B, hb⟩ := hb gbar hg hg' mT q hq
  by_cases hsmall : gbar ≤ (nv q).gbar₁
  · obtain ⟨J₁, hn⟩ := hn gbar hg hg' q hq hsmall
    refine ⟨fun d ↦ max (J₀ d) (J₁ d), B, fun E hE ↦ ⟨?_, ?_⟩⟩
    · intro hlevel
      obtain ⟨hj, hB⟩ := hb E hE hlevel
      have hmax : J₀ E.data ≤ max (J₀ E.data) (J₁ E.data) := le_max_left _ _
      refine ⟨hj.trans_le hmax, ?_⟩
      simpa only [MainBound, RGConstruction.renormExpect_eq, RGConstruction.coefficients] using
        hB.later hmax
    · intro _ hD hlen
      obtain ⟨hlevel, _, hmin⟩ := hn E hE hD hlen
      refine ⟨hlevel, fun K hK ↦ ?_⟩
      have hmax : J₁ E.data ≤ max (J₀ E.data) (J₁ E.data) := le_max_right _ _
      simpa only [RGConstruction.renormExpect_eq, RGConstruction.coefficients] using
        hmin K (hmax.trans hK)
  · refine ⟨J₀, B, fun E hE ↦ ⟨?_, ?_⟩⟩
    · intro hlevel
      obtain ⟨hj, hB⟩ := hb E hE hlevel
      refine ⟨hj, ?_⟩
      simpa only [MainBound, RGConstruction.renormExpect_eq, RGConstruction.coefficients] using hB
    · intro hg₁
      exact (hsmall hg₁).elim

end WilsonLoop
end CoreLean
