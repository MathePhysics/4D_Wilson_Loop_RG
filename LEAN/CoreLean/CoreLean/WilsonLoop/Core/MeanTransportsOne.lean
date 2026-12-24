module

public import CoreLean.RelativeAverageRef
public import CoreLean.WilsonLoop.Core.MultiscaleBridge
public import CoreLean.WilsonLoop.Core.SequenceMeanTransports
public import CoreLean.WilsonLoop.Core.UnitConfigAnalytic

@[expose] public section

/-!
# The transports read at the trivial configuration are means

At the trivial configuration `𝐔 = 1` every average `M^j(1)` is trivial (`Mpow_inBall_one`), so
every holonomy is `1`: the quotients of the holonomies and the relative exponents of the blocks
vanish (upstream's `goodAt_oneC`), and the loops of the averages lie in the domain of the average
and of the logarithm series (`loopsGood_oneC`).  So the transports which the operators of a pair
and the form of the unit lattice read at `𝐔 = 1` are means (Core, `def:unit-form`,
`lem:group-mean`), on every sequence, with no condition on its domains
(`UnitFormData.hasMeanTransports_of_U_eq_one`).
For a field with small plaquettes the same holds under the geometric condition `2L ≤ RM`
(`DomainSeq.stepData_hasMeanTransports_of_hasSmallPlaquettes`).

## Main statements

* `CoreLean.WilsonLoop.meanTransportsConeBond_one`, `meanTransportsConeSite_one`: the cone
  conditions hold at `𝐔 = 1` at every level `j ≤ k`.
* `CoreLean.PairConcrete.Data.hasMeanTransports_pairData_one`: the transports read by the
  operators of the pair `(1, 𝐉)` are means.
* `CoreLean.WilsonLoop.UnitFormData.hasMeanTransports_of_U_eq_one`: those read by the form of the
  unit lattice at data with `𝐔 = 1` are means.

## References

* Core, `def:unit-form`, `def:group-mean`, `lem:group-mean`.
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open MultiscaleAverages RelativeAverage

variable {h m k : ℕ} {r : ℝ}

/-- **The cone condition of `Q_j` holds at `𝐔 = 1`** at every bond of every level `j ≤ k`: the
averages of `1` are `1` (`Mpow_inBall_one`), whose transports are means (`goodAt_oneC`) and whose
loops, all of holonomy `1`, lie in the ball of radius `r ≥ 0` and in the domain of the logarithm
series (`loopsGood_oneC`). -/
theorem meanTransportsConeBond_one (hr : 0 ≤ r) :
    ∀ {j : ℕ}, j ≤ k → ∀ κ y, MeanTransportsConeBond h m k (Average.InBall r) Average.logU
      (1 : Config N (nn h m k 0)) j κ y
  | 0, _, _, _ => trivial
  | j + 1, hj, κ, y => by
    have h1 := Mpow_inBall_one (h := h) (m := m) (N := N) (r := r) (show j ≤ k by omega)
    refine ⟨?_, ?_, fun x Γ Γ' ↦ ?_, ?_, fun ρ z _ ↦ meanTransportsConeBond_one hr (by omega) ρ z⟩
    · rw [h1]; exact goodAt_oneC _ _
    · rw [h1]; exact goodAt_oneC _ _
    · rw [h1]
      change Average.InBall r ((oneC : Config N _).hol _)
      rw [hol_oneC, Average.InBall, Units.val_one, sub_self, norm_zero]
      exact hr
    · rw [h1]; exact loopsGood_oneC _ _ _

/-- **The cone condition of `Q'_j` holds at `𝐔 = 1`** at every site of every level `j ≤ k`
(`goodAt_oneC`). -/
theorem meanTransportsConeSite_one :
    ∀ {j : ℕ}, j ≤ k → ∀ y, MeanTransportsConeSite h m k (Average.InBall r) Average.logU
      (1 : Config N (nn h m k 0)) j y
  | 0, _, _ => trivial
  | j + 1, hj, y => by
    refine ⟨?_, fun x ↦ meanTransportsConeSite_one (by omega) _⟩
    rw [Mpow_inBall_one (show j ≤ k by omega)]
    exact goodAt_oneC _ _

end WilsonLoop

namespace PairConcrete

open Lattices WilsonLoop

/-- **The transports read by the operators of the pair `(1, 𝐉)` are means** (Core,
`def:unit-form`, `lem:group-mean`), on every sequence, for every current `𝐉`, constant `𝖺` and
radius `r ≥ 0` (`meanTransportsConeBond_one`, `meanTransportsConeSite_one`). -/
theorem Data.hasMeanTransports_pairData_one {S : SeqDom} {r : ℝ} (hr : 0 ≤ r)
    (J : Form1 N (SequenceAverages.N0 S)) (aa : ℝ) :
    (pairData S r 1 J aa).HasMeanTransports :=
  ⟨fun c ↦ meanTransportsConeBond_one hr c.2.1 _ _, fun y ↦ meanTransportsConeSite_one y.2.1 _⟩

end PairConcrete

namespace WilsonLoop

/-- **The transports read by the form of the unit lattice at `𝐔 = 1` are means** (Core,
`def:unit-form`, `lem:group-mean`): at data with `𝐔 = 1`, `n ≤ k` and radius `r ≥ 0`, those read
by the operators of the pair (`PairConcrete.Data.hasMeanTransports_pairData_one`) and those of the
blocks of `V^{(n)} = M^n(1) = 1` (`unitConfig_one`, `goodAt_oneC`), on every sequence. -/
theorem UnitFormData.hasMeanTransports_of_U_eq_one [NeZero N] {L m : ℕ} [NeZero (L * m)]
    {d : UnitFormData N L m} (hr : 0 ≤ d.r) (hU : d.U = 1) (hn : d.n ≤ d.S.k) :
    d.HasMeanTransports where
  pair := by
    rw [UnitFormData.pair, hU]
    exact PairConcrete.Data.hasMeanTransports_pairData_one hr _ _
  gaugeSites y _ := by
    rw [UnitFormData.config, hU, unitConfig_one hn]
    exact RelativeAverage.goodAt_oneC _ _

end WilsonLoop

end CoreLean
