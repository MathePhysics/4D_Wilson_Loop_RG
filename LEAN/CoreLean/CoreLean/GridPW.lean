module

public import CoreLean.PW3
public import CoreLean.GridRC

@[expose] public section

/-! # `eq:walk-locality` for the families of `lem:projection-walks`

`lem:walk-locality` (core l. 11060–11094) for the families of `P` and `D_𝐔PD^*_𝐔` of `pw_seq`: the factors are the family
of `G' = G_aπ` (`famTransport_supKG` composed with `π`, `piL_transport`), the family of `C` followed by `P_𝐁`
(`famTransport_sbi`, `PB_transport`), and the families `Q'h²`, `Q'^*h²`, `D_𝐔h²`, `D^*_𝐔h²` of one cube
(`famTransport_luQd`, `famTransport_luQsd`, `famTransport_luD`, `famTransport_cutDs`); the products are transported by
`famTransport_prodW`.
* `WGrid.famTransport_pwG`, `WGrid.famTransport_pwC`, `WGrid.famTransport_pwP`, `WGrid.famTransport_pwDPD`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge PartitionUnity WalkLocal SmallFieldBlocks

variable {N : ℕ}

namespace WGrid

variable (G : WGrid) [NeZero N] (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)) (RW : ℕ)

/-- **`eq:walk-locality` for the family of `G' = G_aπ`.** -/
theorem famTransport_pwG {GG : GaugeGroup N} (hG : GG.LieInput) :
    FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun ω => ω.X) (fun ω => ω.X) (supWalk G.hD RW) (pwG hG (supKG G.hme G.heM G.hD)) (supWalk G.hD' RW)
      (pwG hG (supKG G.hme G.heM' G.hD')) :=
  (G.famTransport_supKG 𝔔 RW).comp_right (piL hG G.T) (piL hG G.T') fun g => G.piL_transport hG g

/-- **`eq:walk-locality` for the family of `C` followed by `P_𝐁`**, for `R_d + 2P ≤ ρ_B` and `2 ≤ R_W`. -/
theorem famTransport_pwC {GG : GaugeGroup N} (hG : GG.LieInput)
    (hρd : ∀ j ≤ G.n, (G.Rd j : ℤ) + 2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) ≤ G.ρB j) (hRW : 2 ≤ RW) :
    FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun ω => ω.X) (fun ω => ω.X)
      (sbiWalk G.hD (ωA := supWalk G.hD RW) (ωG := supWalk G.hD RW) (ωQ := cubeWalk G.hD RW 0 (Nat.zero_le _))
        (ωZ1 := cubeWalk G.hD RW 2 hRW) (ωZ2 := cubeWalk G.hD RW 2 hRW) (cubeWalk G.hD RW 0 (Nat.zero_le _))
        (cubeWalk G.hD RW 0 (Nat.zero_le _)))
      (pwC (sbiOp hG G.hme G.heM G.hD (supKA G.hme G.heM G.hD) (supKG G.hme G.heM G.hD)))
      (sbiWalk G.hD' (ωA := supWalk G.hD' RW) (ωG := supWalk G.hD' RW) (ωQ := cubeWalk G.hD' RW 0 (Nat.zero_le _))
        (ωZ1 := cubeWalk G.hD' RW 2 hRW) (ωZ2 := cubeWalk G.hD' RW 2 hRW) (cubeWalk G.hD' RW 0 (Nat.zero_le _))
        (cubeWalk G.hD' RW 0 (Nat.zero_le _)))
      (pwC (sbiOp hG G.hme G.heM' G.hD' (supKA G.hme G.heM' G.hD') (supKG G.hme G.heM' G.hD'))) :=
  (G.famTransport_sbi 𝔔 RW hG hρd hRW).comp_left (PB G.T N) (PB G.T' N) fun g => G.PB_transport g

/-- **`eq:walk-locality` for the family of `P = G'Q'^*CQ'G'`**, for `R_d + 2P ≤ ρ_B` and `2 ≤ R_W`. -/
theorem famTransport_pwP {GG : GaugeGroup N} (hG : GG.LieInput)
    (hρd : ∀ j ≤ G.n, (G.Rd j : ℤ) + 2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) ≤ G.ρB j) (hRW : 2 ≤ RW) :
    FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun ω => ω.X) (fun ω => ω.X)
      (pwPW (supWalk G.hD RW)
        (sbiWalk G.hD (ωA := supWalk G.hD RW) (ωG := supWalk G.hD RW) (ωQ := cubeWalk G.hD RW 0 (Nat.zero_le _))
          (ωZ1 := cubeWalk G.hD RW 2 hRW) (ωZ2 := cubeWalk G.hD RW 2 hRW) (cubeWalk G.hD RW 0 (Nat.zero_le _))
          (cubeWalk G.hD RW 0 (Nat.zero_le _))))
      (pwPK hG (supKG G.hme G.heM G.hD) (sbiOp hG G.hme G.heM G.hD (supKA G.hme G.heM G.hD) (supKG G.hme G.heM G.hD)))
      (pwPW (supWalk G.hD' RW)
        (sbiWalk G.hD' (ωA := supWalk G.hD' RW) (ωG := supWalk G.hD' RW) (ωQ := cubeWalk G.hD' RW 0 (Nat.zero_le _))
          (ωZ1 := cubeWalk G.hD' RW 2 hRW) (ωZ2 := cubeWalk G.hD' RW 2 hRW) (cubeWalk G.hD' RW 0 (Nat.zero_le _))
          (cubeWalk G.hD' RW 0 (Nat.zero_le _))))
      (pwPK hG (supKG G.hme G.heM' G.hD')
        (sbiOp hG G.hme G.heM' G.hD' (supKA G.hme G.heM' G.hD') (supKG G.hme G.heM' G.hD'))) :=
  G.famTransport_prodW (G.famTransport_pwG 𝔔 RW hG) (G.famTransport_prodW (G.famTransport_luQsd 𝔔 RW)
    (G.famTransport_prodW (G.famTransport_pwC 𝔔 RW hG hρd hRW)
      (G.famTransport_prodW (G.famTransport_luQd 𝔔 RW) (G.famTransport_pwG 𝔔 RW hG))))

/-- **`eq:walk-locality` for the family of `D_𝐔PD^*_𝐔`**, for `R_d + 2P ≤ ρ_B` and `2 ≤ R_W`. -/
theorem famTransport_pwDPD {GG : GaugeGroup N} (hG : GG.LieInput)
    (hρd : ∀ j ≤ G.n, (G.Rd j : ℤ) + 2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) ≤ G.ρB j) (hRW : 2 ≤ RW) :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (G.τ.transportF1 (N := N) G.X) 𝔔
      (fun ω => ω.X) (fun ω => ω.X)
      (pwDW (supWalk G.hD RW)
        (sbiWalk G.hD (ωA := supWalk G.hD RW) (ωG := supWalk G.hD RW) (ωQ := cubeWalk G.hD RW 0 (Nat.zero_le _))
          (ωZ1 := cubeWalk G.hD RW 2 hRW) (ωZ2 := cubeWalk G.hD RW 2 hRW) (cubeWalk G.hD RW 0 (Nat.zero_le _))
          (cubeWalk G.hD RW 0 (Nat.zero_le _))))
      (pwDK hG (supKG G.hme G.heM G.hD) (sbiOp hG G.hme G.heM G.hD (supKA G.hme G.heM G.hD) (supKG G.hme G.heM G.hD)))
      (pwDW (supWalk G.hD' RW)
        (sbiWalk G.hD' (ωA := supWalk G.hD' RW) (ωG := supWalk G.hD' RW) (ωQ := cubeWalk G.hD' RW 0 (Nat.zero_le _))
          (ωZ1 := cubeWalk G.hD' RW 2 hRW) (ωZ2 := cubeWalk G.hD' RW 2 hRW) (cubeWalk G.hD' RW 0 (Nat.zero_le _))
          (cubeWalk G.hD' RW 0 (Nat.zero_le _))))
      (pwDK hG (supKG G.hme G.heM' G.hD')
        (sbiOp hG G.hme G.heM' G.hD' (supKA G.hme G.heM' G.hD') (supKG G.hme G.heM' G.hD'))) :=
  G.famTransport_prodW (G.famTransport_luD 𝔔 RW)
    (G.famTransport_prodW (G.famTransport_pwP 𝔔 RW hG hρd hRW) (G.famTransport_cutDs 𝔔 RW))

end WGrid

end GridMaps
end CoreLean
