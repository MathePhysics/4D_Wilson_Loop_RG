module

public import CoreLean.RelativeAverageLocal
public import CoreLean.WilsonLoop.Core.UnitForm

@[expose] public section

/-!
# Where the operators read means, the averages are upstream's holomorphic averages

The average `M` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:average`) at a bond
`c` takes the first branch `e^{iβ_c(𝐔)} 𝐔([c])` of `eq:average` on the set `𝒪_c` of the
configurations whose loops of `c` lie in the ball of radius `r_G`, and the second branch
`𝐔([c])` elsewhere.  Upstream's averages (`MultiscaleAverages.Mpow` with the domain `True` and
the series `LogM`) always take the first branch.  The cone condition of the mean transports at a
bond (`MeanTransportsConeBond`, the condition under which the operators of a pair read means,
`def:unit-form`) asks the loops in the domain of the average at the centre of every relative
average of its cone, at every scale below the bond.  This file proves that there the iterated
average `M^j(𝐔)` of the bond is upstream's: by induction on the scale, the average at the bond
takes the first branch (`LoopsIn.avgG_eq_avgM`), and it reads the averages of the scale below only
on the box of the bond (`lem:average`(ii), `RelativeAverage.avgM_local`), whose bonds are in the
cone.

## Main statements

* `CoreLean.WilsonLoop.MeanTransportsConeBond.Mpow_eq_Mpow_LogM`: at a bond whose cone condition
  holds, the iterated average with a domain on which the logarithm is the series `LogM` is
  upstream's holomorphic iterated average.
* `CoreLean.PairConcrete.Data.HasMeanTransports.Mpow_eq_Mpow_LogM`: at a pair whose operators
  read means, the iterated averages of the pair are upstream's at every bond of the layers.
* `CoreLean.WilsonLoop.Mpow_LogM_eq_unitConfig`: at a pair of the Core (`pairData`) whose
  operators read means, upstream's iterated average at a bond of the layer `n` is the value of the
  average `V^{(n)} = M^n(𝐔)` on the unit lattice (`unitConfig`).

## Implementation notes

The cone condition is bond-wise: it asks the loops at the bonds of the box of each relative
average of the cone, which is exactly what the average at the bond reads.  It does not give a
cone of agreement in the sense of `MultiscaleAverages.AgreeCone` (sets of sites closed under the
blocks), and the agreement here is stated at the bond of the cone itself, including its own
scale, where `PairConcrete.Data.AgreesWithHolomorphic` stops below the scale of the layer.

## References

* Core, `def:average`, `eq:average`, `lem:average`(ii), `def:unit-form`.
-/

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open MultiscaleAverages RelativeAverage

namespace WilsonLoop

/-- **At a bond of a cone of mean transports the average is upstream's** (Core, `def:average`,
`lem:average`(ii)): let `log` be the series `LogM` on the domain `inN` of the group mean.  If the
cone condition of `Q_j` holds at the bond `(y, y + e_κ)` of `T^{(j)}`, `j ≤ k`
(`MeanTransportsConeBond`: the loops of every relative average of its cone lie in `inN`, so that
every average below the bond takes the first branch of `eq:average`), then the iterated average
`M^j(𝐔)` with `(inN, log)` at the bond is upstream's holomorphic iterated average (the domain
`True` and the series `LogM`).  For the Core's averages, `inN = Average.InBall r_G` and
`log = Average.logU`. -/
theorem MeanTransportsConeBond.Mpow_eq_Mpow_LogM {h m k : ℕ} {inN : GLN → Prop}
    {log : GLN → Mat} (hlog : ∀ W : GLN, inN W → log W = LogM (W : Mat))
    {U : Config N (nn h m k 0)} :
    ∀ {j : ℕ}, j ≤ k → ∀ {κ : Fin 4} {y : Site (nn h m k j)},
      MeanTransportsConeBond h m k inN log U j κ y →
        Mpow h m k inN log U j κ y = Mpow h m k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) U j κ y
  | 0, _, _, _, _ => rfl
  | j + 1, hj, κ, y, hc => by
    obtain ⟨-, -, hloops, -, hbox⟩ := hc
    change Mcfg h m k inN log j (Mpow h m k inN log U j) κ y =
      Mcfg h m k _ _ j (Mpow h m k _ _ U j) κ y
    rw [Mcfg_apply_eq_avgM_of_loopsIn hloops hlog, Mcfg_LogM]
    exact avgM_local (four_mul_add_two_le_nn h m k j (by omega)) fun ρ z hz hz' ↦
      MeanTransportsConeBond.Mpow_eq_Mpow_LogM hlog (by omega) (hbox ρ z ⟨hz, hz'⟩)

end WilsonLoop

namespace PairConcrete

open Lattices SequenceIndex SequenceAverages WilsonLoop

/-- **Where the operators of a pair read means, its averages at the bonds of the layers are
upstream's** (Core, `def:average`, `def:unit-form`): if the transports read by the operators of a
pair are means (`Data.HasMeanTransports`) and the logarithm of the pair is the series `LogM` on its
domain, then at every bond `c` of a layer `Γ_j` the iterated average `M^j(𝐔)(c)` of the pair is
upstream's holomorphic one (upstream's `SignedPerm.mLB`). -/
theorem Data.HasMeanTransports.Mpow_eq_Mpow_LogM {S : SeqDom} {d : Data S N}
    (hd : d.HasMeanTransports) (hlog : ∀ W : GLN, d.inN W → d.log W = LogM (W : Mat))
    (c : LBond S) :
    Mpow (hS S) S.mT S.k d.inN d.log d.U c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1) =
      Mpow (hS S) S.mT S.k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) d.U c.1.1 c.1.2.2
        (crd S c.1.1 c.1.2.1) :=
  (hd.layerBond c).Mpow_eq_Mpow_LogM hlog c.2.1

end PairConcrete

namespace WilsonLoop

open Lattices SequenceIndex SequenceAverages

variable {S : SeqDom} {r : ℝ} {U : Config N (SequenceAverages.N0 S)}
  {J : Form1 N (SequenceAverages.N0 S)} {aa : ℝ} {L m n : ℕ}

/-- **The average `V^{(n)}` on the unit lattice is upstream's average at the layer `n`** (Core,
`def:average`, `def:unit-form`): at a pair of the Core (`pairData`: the logarithm `Average.logU`,
the series `LogM`, on the ball `Average.InBall r`) whose operators read means
(`PairConcrete.Data.HasMeanTransports`), upstream's holomorphic iterated average `Mⁿ(𝐔)` at a bond
`c = (n, y, μ)` of the layer `n` (upstream's `SignedPerm.mLB`) is the value of
`V^{(n)} = M^n(𝐔)` (`unitConfig`) at the bond, read on the unit lattice along `e`. -/
theorem Mpow_LogM_eq_unitConfig (hd : (pairData S r U J aa).HasMeanTransports)
    (e : nn (hS S) S.mT S.k n = L * m) {c : LBond S} (hc : c.1.1 = n) :
    Mpow (hS S) S.mT S.k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) U c.1.1 c.1.2.2
        (crd S c.1.1 c.1.2.1) =
      unitConfig S r U n e c.1.2.2 ((crd S n c.1.2.1).cast e) := by
  subst hc
  rw [unitConfig, Config.cast_apply_cast]
  exact (hd.Mpow_eq_Mpow_LogM (fun _ _ ↦ rfl) c).symm

end WilsonLoop

end CoreLean
