module

public import CoreLean.WilsonLoop.Core.ConeAveragesCongr
public import CoreLean.WilsonLoop.Core.LocalAverages

@[expose] public section

/-!
# The Core's averages are the holomorphic averages on a cone of loops in the ball

The average `M` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:average`; upstream's
`MultiscaleAverages.Mpow` with the domain `Average.InBall r` and the logarithm `Average.logU`)
takes the first branch of `eq:average` at a bond whose loops lie in the ball of radius `r`, and
there it is upstream's holomorphic average (the domain `True` and the series `LogM`, `Vq`).  This
file states it for the iterated averages on a family of sets of sites closed under the blocks: if
the loops of the holomorphic averages at the bonds of the family lie in the ball, the two iterated
averages agree on the family (`agreeCone_inBall_of_loopsIn`), a cone of agreement in the sense of
`MultiscaleAverages.AgreeCone`, on which the operators `Q_j`, `Q'_j` and `B^{(j)}` of the two
averages agree as well.

The hypothesis is on the holomorphic averages, which the estimates of upstream control
(`prop:regular-averages`, `prop:relative-average-order`); the Core's averages are the unknowns.

## Main statements

* `CoreLean.MultiscaleAverages.agreeCone_inBall_of_loopsIn`: the cone of agreement.

## References

* Core, `def:average`, `eq:average`, `lem:average`(ii).
-/

noncomputable section

namespace CoreLean

namespace MultiscaleAverages

open AverageHolo RelativeAverage AxialReference

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {h m k : ℕ} {r : ℝ} {U : Config N (nn h m k 0)}

/-- **On a family closed under the blocks whose holomorphic loops lie in the ball, the Core's
iterated averages are the holomorphic ones** (Core, `def:average`, `eq:average`, `lem:average`(ii)):
let `X_l` be sets of sites of `T^{(l)}` closed under the blocks below `J ≤ k + 1`
(`IsBlockClosed`).  If, for `l + 1 < J`, the loops of the bonds of `T^{(l+1)}` with both ends in
`X_{l+1}` lie in the ball of radius `r` at the holomorphic average `M^l(U)` (upstream's `Mpow`
with the domain `True` and the series `LogM`), then the holomorphic averages and those of the Core
(the domain `Average.InBall r`, the logarithm `Average.logU`) agree on the bonds of `X_l`, `l < J`:
the family is a cone of agreement of the two averages.  At such a bond the Core's average reads
`M^l(U)` on the bonds of the two blocks, inside `X_l`, where the two agree by induction, and its
loops lie in the ball, where it takes the first branch (`LoopsIn.avgG_eq_avgM`). -/
theorem agreeCone_inBall_of_loopsIn {J : ℕ} (hJ : J ≤ k + 1) {X : ∀ l, Set (Site (nn h m k l))}
    (hX : IsBlockClosed J X)
    (hloops : ∀ l, l + 1 < J → ∀ κ (y : Site (nn h m k (l + 1))), y ∈ X (l + 1) →
      y + unit _ κ ∈ X (l + 1) →
        LoopsIn (Average.InBall r) (Mpow h m k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) U l)
          (up h m k l y) κ h) :
    AgreeCone h m k (fun _ ↦ True) (Average.InBall r) (fun W ↦ LogM (W : Mat)) Average.logU U
      J X := by
  refine ⟨hX, fun l hl ↦ ?_⟩
  induction l with
  | zero => exact fun _ _ ↦ rfl
  | succ l ih =>
    rintro ⟨κ, y⟩ ⟨hy, hy'⟩
    have hlk : l < k := by omega
    have hbox : ∀ z, InBoxB (up h m k l y) h κ z → z ∈ X l :=
      fun _ hz ↦ mem_of_inBoxB_up hlk (hX l (by omega) y hy) (hX l (by omega) _ hy') hz
    change Mcfg h m k _ _ l _ κ y = Mcfg h m k _ _ l _ κ y
    unfold Mcfg
    have e := avgG_congr (four_mul_add_two_le_nn h m k l hlk) (Average.InBall r) Average.logU
      (V := Mpow h m k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) U l)
      (V' := Mpow h m k (Average.InBall r) Average.logU U l)
      fun ν z hz hz' ↦ by
        exact ih (by omega) (ν, z) (Form1.mem_bondsIn.2 ⟨hbox z hz, hbox _ hz'⟩)
    push_cast at e
    rw [← e, (hloops l hl κ y hy hy').avgG_eq_avgM (log := Average.logU) fun _ _ ↦ rfl]
    exact LoopsIn.avgG_eq_avgM loopsIn_true fun _ _ ↦ rfl

end MultiscaleAverages

end CoreLean
