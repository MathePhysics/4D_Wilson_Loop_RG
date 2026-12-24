module

public import CoreLean.DW3
public import CoreLean.GridGWDir2

@[expose] public section

/-! # The family of `lem:divergence-walks` under grid maps

`eq:walk-locality` for the family of `lem:divergence-walks` at `Ω_D = 𝕋` (`dwTW`, `dwTK`): the union of the units
`𝒰_□`, of the products `W_ω𝒱_□` and of the products `W_ω𝒫_ι𝒰_□`, from the families of `G` (`famTransport_gws`), of
`D_𝐔PD^*_𝐔` (`famTransport_pwDPD`) and of the units (`famTransport_luU`, `famTransport_luV`).
* `WGrid.famTransport_dw`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit

variable {N : ℕ}

namespace WGrid

variable (G : WGrid)

/-- **`eq:walk-locality` for the family of `lem:divergence-walks`**, for `R_d + 2P ≤ ρ_B` and `2 ≤ R_W`. -/
theorem famTransport_dw [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput)
    (hρd : ∀ j ≤ G.n, (G.Rd j : ℤ) + 2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) ≤ G.ρB j)
    (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)) {RW : ℕ} (hRW : 2 ≤ RW) :
    FamTransport G.τ G.hk (G.τ.transportSrc G.X) (G.τ.transportF1 (N := N) G.X) 𝔔 (fun w => w.X) (fun w => w.X)
      (dwTW G.hD RW hRW) (dwTK G.hme G.heM G.hD GG hG RW hRW) (dwTW G.hD' RW hRW)
      (dwTK G.hme G.heM' G.hD' GG hG RW hRW) :=
  (G.famTransport_luU hG hρd 𝔔 RW).sumElim
    ((G.famTransport_prodW (G.famTransport_gws hG hρd 𝔔 hRW) (G.famTransport_luV hG hρd 𝔔 RW)).sumElim
      (G.famTransport_prodW (G.famTransport_gws hG hρd 𝔔 hRW)
        (G.famTransport_prodW (G.famTransport_pwDPD 𝔔 RW hG hρd hRW) (G.famTransport_luU hG hρd 𝔔 RW))))

end WGrid

end GridMaps
end CoreLean
