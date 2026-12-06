import CoreLean.WilsonLoop.Proof.Construction

/-!
# Theorem 1.5 of [WL] (Uniform Bound and Limit)

The headline is `CoreLean.WilsonLoop.boundAndLimit`: for a compact connected group `G ⊂ U(N)`
with simple Lie algebra, every `Λ_* ≥ 2`, and every odd blocking factor `L ≥ L₀(Λ_*)` with the
explicit `L₀` of [WL] `eq:blocking-factor-condition` (`blockingThreshold`), there is an RG
construction for which [WL] Theorem 1.5 (`BoundAndLimit`) and the Nonvanishing proposition
(`Nonvanishing`) hold.  In it the constants of the window of the bare coupling are those of
[WL] `thm:coupling-flow`, `b = 2 c ln L - δ'` and `b' = 2 c ln L + δ'` with the one-loop
coefficient `c = 11 κ / (48 π²)` of `G` (`CoreLean.GaugeGroup.oneLoopCoefficient`), and the
running couplings and the step coefficients depend neither on the torus nor on the loops.
`CoreLean.WilsonLoop.existentialBoundAndLimit` derives the construction-free form
`ExistentialBoundAndLimit`.

The construction and its estimates remain to be formalised in
`CoreLean.WilsonLoop.exists_flowData_stepCoefficients`; the coupling flow is proved from the
properties of its coefficients in `CoreLean.WilsonLoop.FlowData.couplingFlow`.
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
and for which the bound, the limit, and the nonvanishing hold. -/
theorem boundAndLimit
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    ∃ rg : RGConstruction G L, BoundAndLimit rg Λstar ∧ Nonvanishing rg Λstar := by
  obtain ⟨rg, hflow, hbound, hcomp, hn⟩ :=
    exists_rgConstruction G hconn hsimple Λstar L hΛ hOdd hL
  exact ⟨rg, RGConstruction.boundAndLimit_of hflow hbound hcomp, hn⟩

private theorem MainBound.later {W : ℕ → ℂ} {J₀ J₁ : ℕ} {B : ℝ}
    (h : MainBound W J₀ B) (hJ : J₀ ≤ J₁) : MainBound W J₁ B := by
  refine ⟨fun K hK ↦ h.1 K (hJ.trans hK), ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hJ
  simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using (summable_nat_add_iff d).2 h.2

/-- **The construction-free form of Theorem 1.5 and of the Nonvanishing proposition of [WL]**
(`ExistentialBoundAndLimit`), from `boundAndLimit`, with the later of the two starting cutoffs
for each ensemble. -/
theorem existentialBoundAndLimit
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hsimple : G.IsSimple) :
    ExistentialBoundAndLimit G := by
  intro Λstar L _ hΛ hOdd hL
  obtain ⟨rg, ⟨hrate, hb⟩, hn⟩ := boundAndLimit G hconn hsimple Λstar L hΛ hOdd hL
  refine ⟨rg.constants, hrate, rg.bareCoupling, rg.stoppingIndex, fun gbar K ↦ rg.stepMass K gbar,
    fun gbar K ↦ rg.stepCorner K gbar, fun gbar hg hg' ↦
      ⟨(hb gbar hg hg').2.1, fun q ↦ rg.level_le_stoppingIndex gbar q hg hg'⟩, fun mT ↦ ?_⟩
  obtain ⟨nv, hn⟩ := hn mT
  refine ⟨nv, fun gbar hg hg' q hq ↦ ?_⟩
  obtain ⟨J₀, B, hb⟩ := (hb gbar hg hg').2.2 mT q hq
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
