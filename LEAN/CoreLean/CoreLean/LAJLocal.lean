module

public import CoreLean.WalkFamilies
public import CoreLean.RetainedPairGeometry

@[expose] public section

/-! # The second entry of a quadruple at an interior bond reads the configuration on the bonds of the set

`Φ.J = D^*_UK + D_Uψ + p` at a bond `(μ, x)` reads the configuration at the bonds `(ν, x − e_ν)`, `ν ≠ μ`, and at
`(μ, x)`. If the bond is interior to `W` (`IsInteriorBond`: its ends and the plaquettes through it lie in `W`), all of
these have both ends in `W`. So two quadruples with the same forms whose configurations agree on the bonds of `W` have the
same second entry at the interior bonds of `W` (`quadJ_congr_interior`).
* `quadJ_congr_interior`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices RetainedSmallField

variable {N : ℕ} [NeZero N] {S : SeqDom}

/-- **The second entry at an interior bond reads the configuration on the bonds of the set** (see the module
documentation). -/
theorem quadJ_congr_interior {Φ Φ' : Quad S N} {W : Set (Site (SequenceAverages.N0 S))} {μ : Fin 4}
    {x : Site (SequenceAverages.N0 S)} (hI : IsInteriorBond S W μ x)
    (hU : ∀ ν y, y ∈ W → y + unit _ ν ∈ W → Φ'.U ν y = Φ.U ν y) (hK : Φ'.K = Φ.K) (hψ : Φ'.ψ = Φ.ψ)
    (hp : Φ'.p = Φ.p) : Φ'.J μ x = Φ.J μ x := by
  have h1 : Ds2 (PairConcrete.aC S) Φ'.U Φ.K μ x = Ds2 (PairConcrete.aC S) Φ.U Φ.K μ x := by
    unfold Ds2
    refine Finset.sum_congr rfl fun ν _ => ?_
    split_ifs with hνμ
    · obtain ⟨-, p2⟩ := hI.2 ν hνμ
      have e : Φ'.U ν (x - unit _ ν) = Φ.U ν (x - unit _ ν) := by
        refine hU ν _ p2.1 ?_
        have := p2.2.2.1
        rwa [sub_add_cancel] at this ⊢
      unfold Dbw
      simp only [Config.val, Bond.pos, Bool.false_eq_true, if_false, e]
    · rfl
  have h2 : D0 (PairConcrete.aC S) Φ'.U Φ.ψ μ x = D0 (PairConcrete.aC S) Φ.U Φ.ψ μ x := by
    unfold D0 Dfw
    rw [hU μ x hI.1.1 hI.1.2]
  show Ds2 (PairConcrete.aC S) Φ'.U Φ'.K μ x + D0 (PairConcrete.aC S) Φ'.U Φ'.ψ μ x + Φ'.p μ x =
    Ds2 (PairConcrete.aC S) Φ.U Φ.K μ x + D0 (PairConcrete.aC S) Φ.U Φ.ψ μ x + Φ.p μ x
  rw [hK, hψ, hp, h1, h2]

end WalkFamilies
end CoreLean
