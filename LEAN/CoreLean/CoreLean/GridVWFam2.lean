module

public import CoreLean.GridPW
public import CoreLean.GridReset
public import CoreLean.GridVWFam

@[expose] public section

/-! # The families of `lem:vertex-walks` under grid maps

`eq:walk-locality` for the families of `lem:vertex-walks` at `Ω_D = 𝕋`:
(i) the family of `RD^*_𝐔` (`vwTRW`, `vwTRK`): `π₀D^*_𝐔h²_□` and `-𝒮_□·PD^*_𝐔h²_□`, from the families of `D^*_𝐔h²_□`
(`famTransport_cutDs`), of `P` (`famTransport_pwP`) and of `𝒮_□` (`famTransport_vwSq`); the family of
`λ = G_aπ·RD^*_𝐔` (`vwTLW`, `vwTLK`), with the family `a₀²G'_ω` (`famTransport_supKG`);
(ii) the family of `A ↦ 𝔰_A` (`vwTIIW`, `vwTIIK`): `𝓜_□λ`, the second and third groups, and `-𝒞_□P𝒮_□` after them,
with `λ` and `P` evaluated at the reset quadruple. The second group is the row of the transposed terms after the
column of the one-cube terms after `λ` (`famTransport_vwg2K`), the third the row after the column
`(ℒ^{0,A}_□, ℒ^{μ,A}_□, 0)` (`famTransport_vwg3K`); the grouped family follows by products and unions
(`famTransport_vwgK`). The resets need the domains of the reset quadruples (`famTransport_reset`).
* `WGrid.famTransport_vwR`, `WGrid.famTransport_vwL`, `WGrid.famTransport_vwg2K`, `WGrid.famTransport_vwg3K`,
  `WGrid.famTransport_vwgK`, `WGrid.famTransport_vwII`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge LatticePaths Complex PartitionUnity RetainedUnit SmallFieldDecay
  CompressedInverse

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WGrid

variable (G : WGrid)

lemma transportSrc_neg (s : Form2 N (SequenceAverages.N0 G.T) × (Site (SequenceAverages.N0 G.T) → Mat) ×
    Form1 N (SequenceAverages.N0 G.T)) : G.τ.transportSrc G.X (-s) = -G.τ.transportSrc G.X s :=
  Prod.ext (funext fun μ => funext fun ν => map_neg _ _) (Prod.ext (map_neg _ _) (funext fun μ => map_neg _ _))

/-- `-1` commutes with the transport of the `0`-forms. -/
lemma negT (g : Site (SequenceAverages.N0 G.T) → Mat) :
    (-ContinuousLinearMap.id ℂ (Site (SequenceAverages.N0 G.T') → Mat)) (G.τ.transportL G.X g) =
      G.τ.transportL G.X ((-ContinuousLinearMap.id ℂ (Site (SequenceAverages.N0 G.T) → Mat)) g) := by
  simp

/-- `-1` commutes with the transport of the sources. -/
lemma negSrc (s : Form2 N (SequenceAverages.N0 G.T) × (Site (SequenceAverages.N0 G.T) → Mat) ×
    Form1 N (SequenceAverages.N0 G.T)) :
    (-ContinuousLinearMap.id ℂ (Form2 N (SequenceAverages.N0 G.T') × Form0 N (SequenceAverages.N0 G.T') ×
        Form1 N (SequenceAverages.N0 G.T'))) (G.τ.transportSrc G.X s) =
      G.τ.transportSrc G.X ((-ContinuousLinearMap.id ℂ (Form2 N (SequenceAverages.N0 G.T) ×
        Form0 N (SequenceAverages.N0 G.T) × Form1 N (SequenceAverages.N0 G.T))) s) := by
  rw [ContinuousLinearMap.neg_apply, ContinuousLinearMap.neg_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.id_apply, G.transportSrc_neg]

/-- The identity commutes with the transport of the `0`-forms. -/
lemma idT (g : Site (SequenceAverages.N0 G.T) → Mat) :
    (ContinuousLinearMap.id ℂ (Site (SequenceAverages.N0 G.T') → Mat)) (G.τ.transportL G.X g) =
      G.τ.transportL G.X ((ContinuousLinearMap.id ℂ (Site (SequenceAverages.N0 G.T) → Mat)) g) := rfl

variable [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput)
  (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)) {RW : ℕ} (hRW : 2 ≤ RW)

/-- The family `π₀D^*_𝐔h²_□`. -/
theorem famTransport_vwPiD :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun ω => ω.X) (fun ω => ω.X) (walkZ G.hD RW) (fun ι Φ => (piL hG G.T).comp (vwTD G.hD ι Φ))
      (walkZ G.hD' RW) (fun ι Φ => (piL hG G.T').comp (vwTD G.hD' ι Φ)) :=
  (G.famTransport_cutDs 𝔔 RW).comp_left (piL hG G.T) (piL hG G.T') fun g => G.piL_transport hG g

/-- The family of `P` (`vwTPK`). -/
theorem famTransport_vwP (hρd : ∀ j ≤ G.n, (G.Rd j : ℤ) + 2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) ≤ G.ρB j) :
    FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun ω => ω.X) (fun ω => ω.X) (vwTPW G.hD RW hRW) (vwTPK hG G.hme G.heM G.hD RW hRW)
      (vwTPW G.hD' RW hRW) (vwTPK hG G.hme G.heM' G.hD' RW hRW) :=
  G.famTransport_pwP 𝔔 RW hG hρd hRW

/-- The products `𝒮_□·P·D^*_𝐔h²_□`. -/
theorem famTransport_vwSPD (hρd : ∀ j ≤ G.n, (G.Rd j : ℤ) + 2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) ≤ G.ρB j) :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun ω => ω.X) (fun ω => ω.X) (prodW (walkZ G.hD RW) (prodW (vwTPW G.hD RW hRW) (walkZ G.hD RW)))
      (prodK (vwSq G.hD) (prodK (vwTPK hG G.hme G.heM G.hD RW hRW) (vwTD G.hD)))
      (prodW (walkZ G.hD' RW) (prodW (vwTPW G.hD' RW hRW) (walkZ G.hD' RW)))
      (prodK (vwSq G.hD') (prodK (vwTPK hG G.hme G.heM' G.hD' RW hRW) (vwTD G.hD'))) :=
  G.famTransport_prodW (G.famTransport_vwSq 𝔔 RW)
    (G.famTransport_prodW (G.famTransport_vwP hG 𝔔 hRW hρd) (G.famTransport_cutDs 𝔔 RW))

/-- **`eq:walk-locality` for the family of `RD^*_𝐔`** (`lem:vertex-walks`(i)). -/
theorem famTransport_vwR (hρd : ∀ j ≤ G.n, (G.Rd j : ℤ) + 2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) ≤ G.ρB j) :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun ω => ω.X) (fun ω => ω.X) (vwTRW G.hD RW hRW) (vwTRK hG G.hme G.heM G.hD RW hRW) (vwTRW G.hD' RW hRW)
      (vwTRK hG G.hme G.heM' G.hD' RW hRW) := by
  have h1 := G.famTransport_vwPiD hG 𝔔 (RW := RW)
  have h2 := (G.famTransport_vwSPD hG 𝔔 hRW hρd).comp_left
    (-ContinuousLinearMap.id ℂ (Site (SequenceAverages.N0 G.T) → Mat))
    (-ContinuousLinearMap.id ℂ (Site (SequenceAverages.N0 G.T') → Mat)) G.negT
  have h3 := h1.sumElim h2
  exact h3

/-- **`eq:walk-locality` for the family of `λ = G_aπ·RD^*_𝐔`** (`lem:vertex-walks`(i)). -/
theorem famTransport_vwL (hρd : ∀ j ≤ G.n, (G.Rd j : ℤ) + 2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) ≤ G.ρB j) :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun ω => ω.X) (fun ω => ω.X) (vwTLW G.hD RW hRW) (vwTLK hG G.hme G.heM G.hD RW hRW) (vwTLW G.hD' RW hRW)
      (vwTLK hG G.hme G.heM' G.hD' RW hRW) := by
  have h1 := (G.famTransport_supKG 𝔔 RW).comp_right (piL hG G.T) (piL hG G.T') fun g => G.piL_transport hG g
  have h2 := G.famTransport_prodW h1 (G.famTransport_vwR hG 𝔔 hRW hρd)
  exact h2

/-- **`eq:walk-locality` for the family of `A ↦ 𝔰_A`** (`lem:vertex-walks`(ii)), on domains which contain the
resets of the admissible quadruples. -/
theorem famTransport_vwII (hρd : ∀ j ≤ G.n, (G.Rd j : ℤ) + 2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) ≤ G.ρB j)
    (hadm : ∀ Y Φ, WalkFamilies.Admissible G.hD RW 𝔔 Y Φ → WalkFamilies.Admissible G.hD RW 𝔔 Y Φ.reset) :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (G.τ.transportSrc G.X) 𝔔
      (fun ω => ω.X) (fun ω => ω.X) (vwTIIW G.hD RW hRW) (vwTIIK hG G.hme G.heM G.hD RW hRW) (vwTIIW G.hD' RW hRW)
      (vwTIIK hG G.hme G.heM' G.hD' RW hRW) := by
  have hΛ := G.famTransport_reset (G.famTransport_vwL hG 𝔔 hRW hρd) hadm
  have hP := G.famTransport_reset (G.famTransport_vwP hG 𝔔 hRW hρd) hadm
  have hR := G.famTransport_vwRow 𝔔 RW
  have h2 := G.famTransport_prodW hR (G.famTransport_prodW (G.famTransport_vwCol 𝔔 RW hG) hΛ)
  have h3 := G.famTransport_prodW hR (G.famTransport_vwCol3 𝔔 RW hG)
  have hM := G.famTransport_prodW (G.famTransport_vwM 𝔔 RW)
    (hΛ.comp_left (ContinuousLinearMap.id ℂ (Site (SequenceAverages.N0 G.T) → Mat))
      (ContinuousLinearMap.id ℂ (Site (SequenceAverages.N0 G.T') → Mat)) G.idT)
  refine hM.sumElim (FamTransport.sumElim ?h23 ((G.famTransport_prodW (G.famTransport_vwC 𝔔 RW)
    (G.famTransport_prodW hP (G.famTransport_prodW (G.famTransport_vwS 𝔔 RW) ?h23))).comp_left
      (-ContinuousLinearMap.id ℂ (Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
        Form1 N (SequenceAverages.N0 G.T)))
      (-ContinuousLinearMap.id ℂ (Form2 N (SequenceAverages.N0 G.T') × Form0 N (SequenceAverages.N0 G.T') ×
        Form1 N (SequenceAverages.N0 G.T'))) G.negSrc))
  refine (h2.congr (fun ι Φ => ?_) (fun ι Φ => ?_)).sumElim (h3.congr (fun ι Φ => ?_) (fun ι Φ => ?_))
  · refine ContinuousLinearMap.ext fun A => ?_
    simp only [prodK, rowOp, colOp, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.pi_apply, ContinuousLinearMap.id_apply]
  · refine ContinuousLinearMap.ext fun A => ?_
    simp only [prodK, rowOp, colOp, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.pi_apply, ContinuousLinearMap.id_apply]
  · refine ContinuousLinearMap.ext fun A => ?_
    simp only [prodK, rowOp, colOp, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.pi_apply, ContinuousLinearMap.zero_apply, map_zero,
      add_zero]
  · refine ContinuousLinearMap.ext fun A => ?_
    simp only [prodK, rowOp, colOp, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.pi_apply, ContinuousLinearMap.zero_apply, map_zero,
      add_zero]

/-- **`eq:walk-locality` for the family of `A ↦ 𝔰_A`** (`lem:vertex-walks`(ii)) on the domains `𝔔^γ_v`, whose
quadruples have admissible resets (`QvT_reset`). -/
theorem famTransport_vwII_QvT (hρd : ∀ j ≤ G.n, (G.Rd j : ℤ) + 2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) ≤ G.ρB j) {c γ β : ℝ}
    (hγ : 0 < γ) :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (G.τ.transportSrc G.X)
      (QvT (S := G.T) (hM := G.hM) (hR := G.hR) (N := N) GG c γ β)
      (fun ω => ω.X) (fun ω => ω.X) (vwTIIW G.hD RW hRW) (vwTIIK hG G.hme G.heM G.hD RW hRW) (vwTIIW G.hD' RW hRW)
      (vwTIIK hG G.hme G.heM' G.hD' RW hRW) :=
  G.famTransport_vwII hG _ hRW hρd fun _ Φ hΦ q r hq hr hX => QvT_reset c γ β hγ q r Φ (hΦ q r hq hr hX)

end WGrid

end GridMaps
end CoreLean
