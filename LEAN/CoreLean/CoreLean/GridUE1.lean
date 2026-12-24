module

public import CoreLean.US15f6
public import CoreLean.UFW2b
public import CoreLean.WilsonLoop.Core.UnitGaugeFormSymm
public import CoreLean.GridSOW

@[expose] public section

/-! # The family of `G𝒫^T` of `lem:unit-second-entry` under grid maps

`G𝒫^T = G - (G∘f)∘𝔡` with `𝔡 = A - 𝒞P𝒮A` (`gptK`, `gptdK`), `A = Σ_μ T_μH_μ` (`gptAK`), at the families of the
proof (`useAtIn`): the transposed walk terms `W^T_ω` of `lem:scalar-walk-expansion`(ii) on the reversed walks, the
family of `P` of `lem:projection-walks`, the family of `G` at the reset quadruple, and the family `𝔰 ↦ Gf_𝔰` of
`lem:divergence-walks`. The factors `T_μ = (0, a₀W^T_ωD^*_{𝐔,μ}·, 0)` are the family of `lem:transposed-walks` with the
backward difference (`famTransport_gptT`), the factors `H_μ = πh²_□(·)_μ` are of one cube (`famTransport_gptH`), and
`𝒞_□`, `𝒮_□` are those of `lem:vertex-walks`; the products, unions, and negations are carried by the combinators.
* `WGrid.famTransport_gptT`, `WGrid.famTransport_gptH`, `WGrid.famTransport_gptA`, `WGrid.famTransport_gptd`,
  `WGrid.famTransport_gpt`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks SequenceIndex BlockFormDirichlet.LayerBump MultiscaleAverages
  SequenceAverages PairConcrete

variable {N : ℕ} [NeZero N]

namespace WGrid

variable (G : WGrid) {GG : GaugeGroup N} (hG : GG.LieInput)
  (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)) {RW : ℕ}

/-- **`eq:walk-locality` for the factors `T_μ = (0, a₀W^T_ωD^*_{𝐔,μ}·, 0)`** on the reversed scalar walks. -/
theorem famTransport_gptT (μ : Fin 4) :
    FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (G.τ.transportSrc G.X) 𝔔 (fun ω => ω.X)
      (fun ω => ω.X) (supWalkRev G.hD RW)
      (fun j Φ => embC (LinearMap.toContinuousLinearMap
        (aC G.T • uaW3 G.hD G.hme G.heM j Φ.U * DbwL G.T Φ.U μ)))
      (supWalkRev G.hD' RW)
      (fun j Φ => embC (LinearMap.toContinuousLinearMap
        (aC G.T' • uaW3 G.hD' G.hme G.heM' j Φ.U * DbwL G.T' Φ.U (G.τ.σ μ)))) := by
  have h := (G.famTransport_supT 𝔔 RW (some (true, μ))).comp_left (embS G.T N) (embS G.T' N)
    fun g => G.embS_transport g
  refine h.congr (fun j Φ => ContinuousLinearMap.ext fun f => ?_) (fun j Φ => ContinuousLinearMap.ext fun f => ?_)
  · have hd : DbwL G.T Φ.U μ f = DbwM Φ.U μ f := funext fun x => DbwL_apply _ _ _ _ _
    simp only [embC, embS, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.zero_apply, ContinuousLinearMap.id_apply, LinearMap.coe_toContinuousLinearMap',
      Module.End.mul_apply, LinearMap.smul_apply, hd, permSel_some, supFac, diffSel, reduceCtorEq, if_false, smul_mul_assoc]
  · have hd : DbwL G.T' Φ.U (G.τ.σ μ) f = DbwM Φ.U (G.τ.σ μ) f := funext fun x => DbwL_apply _ _ _ _ _
    simp only [embC, embS, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.zero_apply, ContinuousLinearMap.id_apply, LinearMap.coe_toContinuousLinearMap',
      Module.End.mul_apply, LinearMap.smul_apply, hd, permSel_some, supFac, diffSel, reduceCtorEq, if_false, smul_mul_assoc]

/-- **`eq:walk-locality` for the factors `H_μ = πh²_□(·)_μ`** of one cube. -/
theorem famTransport_gptH (μ : Fin 4) :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (fun f => G.τ.transportL (N := N) G.X f) 𝔔 (fun ω => ω.X)
      (fun ω => ω.X) (walkZ G.hD RW) (fun q (_ : Quad G.T N) => ((1 : ℂ) • piL hG G.T).comp (hprojL G.hD q.1 μ))
      (walkZ G.hD' RW) (fun q (_ : Quad G.T' N) => ((1 : ℂ) • piL hG G.T').comp (hprojL G.hD' q.1 (G.τ.σ μ))) :=
  G.famTransport_onerQ _ _ 𝔔 RW 0 (Nat.zero_le _) (by norm_num) _ _ fun q q' hq' Φ Φ' hok _ _ f => by
    obtain ⟨c', hc'⟩ := q'
    simp only at hq'
    subst hq'
    have hH : hprojL G.hD' (G.cm q.1) (G.τ.σ μ) (G.τ.transportF1 G.X f) = G.τ.transportL G.X (hprojL G.hD q.1 μ f) := by
      refine Eq.trans ?_ (G.h2_transport hok (f μ))
      exact congrArg (hmulL (h2D G.hD' (G.cm q.1))) (GridMap.transportF1_apply G.τ G.X f μ)
    show ((1 : ℂ) • piL hG G.T') (hprojL G.hD' (G.cm q.1) (G.τ.σ μ) (G.τ.transportF1 G.X f)) =
      G.τ.transportL G.X (((1 : ℂ) • piL hG G.T) (hprojL G.hD q.1 μ f))
    rw [one_smul, one_smul, hH, G.piL_transport hG]

/-- **`eq:walk-locality` for the family of `A = Σ_μT_μH_μ`.** -/
theorem famTransport_gptA :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (G.τ.transportSrc G.X) 𝔔 (fun ω => ω.X) (fun ω => ω.X)
      (gptAW G.hD (supWalkRev G.hD RW)) (gptAK hG G.hD (ωT := supWalkRev G.hD RW) (uaW3 G.hD G.hme G.heM))
      (gptAW G.hD' (supWalkRev G.hD' RW)) (gptAK hG G.hD' (ωT := supWalkRev G.hD' RW) (uaW3 G.hD' G.hme G.heM')) :=
  FamTransport.dirs G.τ.σ
    (ω' := fun _ => prodW (supWalkRev G.hD' RW) (walkZ G.hD' RW))
    (K' := fun κ => prodK (fun j Φ => embC (LinearMap.toContinuousLinearMap
        (aC G.T' • uaW3 G.hD' G.hme G.heM' j Φ.U * DbwL G.T' Φ.U κ)))
      (fun q (_ : Quad G.T' N) => ((1 : ℂ) • piL hG G.T').comp (hprojL G.hD' q.1 κ)))
    fun μ => G.famTransport_prodW (G.famTransport_gptT 𝔔 μ) (G.famTransport_gptH hG 𝔔 μ)

/-- **`eq:walk-locality` for the family of `𝔡 = A - 𝒞P𝒮A`**, for `R_d + 2P ≤ ρ_B` and `2 ≤ R_W`. -/
theorem famTransport_gptd (hρd : ∀ j ≤ G.n, (G.Rd j : ℤ) + 2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) ≤ G.ρB j) (hRW : 2 ≤ RW) :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (G.τ.transportSrc G.X) 𝔔 (fun ω => ω.X) (fun ω => ω.X)
      (gptdW G.hD (supWalkRev G.hD RW) (pwPW (supWalk G.hD RW) (sbiWT G.hD RW hRW)))
      (gptdK hG G.hD (ωT := supWalkRev G.hD RW) (ωP := pwPW (supWalk G.hD RW) (sbiWT G.hD RW hRW))
        (uaW3 G.hD G.hme G.heM) (uaKPP hG G.hD G.hme G.heM RW hRW))
      (gptdW G.hD' (supWalkRev G.hD' RW) (pwPW (supWalk G.hD' RW) (sbiWT G.hD' RW hRW)))
      (gptdK hG G.hD' (ωT := supWalkRev G.hD' RW) (ωP := pwPW (supWalk G.hD' RW) (sbiWT G.hD' RW hRW))
        (uaW3 G.hD' G.hme G.heM') (uaKPP hG G.hD' G.hme G.heM' RW hRW)) :=
  (G.famTransport_gptA hG 𝔔).sumElim
    ((G.famTransport_prodW (G.famTransport_vwC 𝔔 RW) (G.famTransport_prodW (G.famTransport_pwP 𝔔 RW hG hρd hRW)
      (G.famTransport_prodW (G.famTransport_vwS 𝔔 RW) (G.famTransport_gptA hG 𝔔)))).neg G.transportSrc_neg)

/-- **`eq:walk-locality` for the family of `G𝒫^T = G - (G∘f)∘𝔡`** (`lem:unit-second-entry`), with `G` at the reset
quadruple (radii at most `2`, read up to `R_W`; the family of `G` is carried for the family of all quadruples, so the
reset needs no condition on `𝔔`). -/
theorem famTransport_gpt (hρd : ∀ j ≤ G.n, (G.Rd j : ℤ) + 2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) ≤ G.ρB j) (hRW : 2 ≤ RW) :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (G.τ.transportF1 (N := N) G.X) 𝔔 (fun ω => ω.X)
      (fun ω => ω.X)
      (gptW G.hD (supWalkRev G.hD RW) (pwPW (supWalk G.hD RW) (sbiWT G.hD RW hRW))
        (fun ι => (gwsW G.hD 2 two_le_two_nat ι).lift hRW) (dwTW G.hD RW hRW))
      (gptK hG G.hD (ωT := supWalkRev G.hD RW) (ωP := pwPW (supWalk G.hD RW) (sbiWT G.hD RW hRW))
        (ωF := dwTW G.hD RW hRW) (uaW3 G.hD G.hme G.heM) (uaKPP hG G.hD G.hme G.heM RW hRW)
        (fun ι Φ => gwsK G.hme G.heM G.hD GG hG 2 two_le_two_nat ι Φ.reset) (dwTK G.hme G.heM G.hD GG hG RW hRW))
      (gptW G.hD' (supWalkRev G.hD' RW) (pwPW (supWalk G.hD' RW) (sbiWT G.hD' RW hRW))
        (fun ι => (gwsW G.hD' 2 two_le_two_nat ι).lift hRW) (dwTW G.hD' RW hRW))
      (gptK hG G.hD' (ωT := supWalkRev G.hD' RW) (ωP := pwPW (supWalk G.hD' RW) (sbiWT G.hD' RW hRW))
        (ωF := dwTW G.hD' RW hRW) (uaW3 G.hD' G.hme G.heM') (uaKPP hG G.hD' G.hme G.heM' RW hRW)
        (fun ι Φ => gwsK G.hme G.heM' G.hD' GG hG 2 two_le_two_nat ι Φ.reset)
        (dwTK G.hme G.heM' G.hD' GG hG RW hRW)) :=
  (G.famTransport_reset ((G.famTransport_gws hG hρd (fun _ _ => Set.univ) two_le_two_nat).lift hRW)
    (𝔔 := 𝔔) fun _ _ _ _ _ _ _ _ => Set.mem_univ _).sumElim
    ((G.famTransport_prodW (G.famTransport_dw hG hρd 𝔔 hRW) (G.famTransport_gptd hG 𝔔 hρd hRW)).neg
      G.transportF1_neg)

end WGrid

end GridMaps
end CoreLean
