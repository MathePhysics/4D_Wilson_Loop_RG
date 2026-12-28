module

public import CoreLean.GridGWFam2

@[expose] public section

/-! # The one-cube families of the family of `G` under grid maps

`eq:walk-locality` for the families of one cube of `lem:g-walks` and `thm:walk-structure` (each indexed by the cubes of
`𝒟`, with the walks `(□, 0)` or `(□, 2)` of the core), from the identities of their terms at the cubes with `CubeOK`
(GridGWFam, GridGWFam2) by `WGrid.famTransport_oner`: `K(h_□)G_□h_□`, `P_{□,1}(h_□)G_□h_□`, `𝒯⁵_{□,κ}`, `𝒵^U_□`,
`𝒜_{□,κ}`, `ℬ_{□,κ}`, `𝒵^P_□`, `𝒬¹_□`, `𝒵^ρ_□`, `𝒵^{ρ'}_□` and `P_𝐁ρ₁`.
* `WGrid.famTransport_gwK`, `WGrid.famTransport_gwC`, `WGrid.famTransport_gwT5`, `WGrid.famTransport_gwZU`,
  `WGrid.famTransport_gwA`, `WGrid.famTransport_gwB`, `WGrid.famTransport_gwZP`, `WGrid.famTransport_gwQ1E`,
  `WGrid.famTransport_gwZR`, `WGrid.famTransport_gwZR2`, `WGrid.famTransport_gwRho1`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks SequenceIndex

variable {N : ℕ}

namespace WGrid

variable (G : WGrid) [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput)
  (hρd : ∀ j ≤ G.n, (G.Rd j : ℤ) + 2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) ≤ G.ρB j)
  (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)) (RW : ℕ)

omit [NeZero N] in
/-- **The cut to the sites of `Ω_D` under the transport on `X`**: `1_{Ω_D'}(τ_*B) = τ_*(1_{Ω_D}B)`, since `τ` carries
the sites of `X` in `Ω_D` to those of `τ(X)` in `Ω_D'`. -/
lemma HL_indD_transport (B : Form1 N (SequenceAverages.N0 G.T)) :
    HL (indD G.T' G.ΩD') (G.τ.transportF1 G.X B) = G.τ.transportF1 G.X (HL (indD G.T G.ΩD) B) := by
  funext ν' y
  obtain ⟨ν, rfl⟩ := G.τ.σ.surjective ν'
  show ((indD G.T' G.ΩD' y : ℝ) : ℂ) • G.τ.transportF1 G.X B (G.τ.σ ν) y =
    G.τ.transportF1 G.X (HL (indD G.T G.ΩD) B) (G.τ.σ ν) y
  rw [GridMap.transportF1_apply, GridMap.transportF1_apply]
  by_cases hy : ∃ x, x ∈ G.X ∩ G.X ∧ G.τ.map x = y
  · obtain ⟨x, ⟨hxX, -⟩, rfl⟩ := hy
    rw [G.τ.transportL_map_mem _ hxX hxX, G.τ.transportL_map_mem _ hxX hxX]
    show _ = ((indD G.T G.ΩD x : ℝ) : ℂ) • B ν x
    have hiff : G.T'.ef (G.τ.map x) ∈ G.ΩD' ↔ G.T.ef x ∈ G.ΩD := G.hDcorr x hxX
    by_cases hx : G.T.ef x ∈ G.ΩD
    · rw [indD_of_mem hx, indD_of_mem (hiff.2 hx)]
    · rw [indD_of_notMem hx, indD_of_notMem (fun h => hx (hiff.1 h))]
  · rw [G.τ.transportL_nmem _ hy, G.τ.transportL_nmem _ hy, smul_zero]

include hρd in
/-- **`eq:walk-locality` for the family of one cube of `1_{Ω_D}K(h_□)G_□h_□`** (walks `(□, 0)`). -/
theorem famTransport_gwK :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (G.τ.transportF1 (N := N) G.X) 𝔔
      (fun ω => ω.X) (fun ω => ω.X) (cubeWalk G.hD RW 0 (Nat.zero_le RW))
      (fun (q : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q}) Φ =>
        oneCubeG G.hD (fun q _ U => gwKc G.hme G.heM G.hD hG U q) q.1 Φ)
      (cubeWalk G.hD' RW 0 (Nat.zero_le RW))
      (fun (q : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q}) Φ =>
        oneCubeG G.hD' (fun q _ U => gwKc G.hme G.heM' G.hD' hG U q) q.1 Φ) :=
  G.famTransport_oner _ _ 𝔔 RW 0 (Nat.zero_le RW) (by norm_num) _ _ fun q q' hq' Φ Φ' hok f => by
    obtain ⟨c', hc'⟩ := q'
    simp only at hq'
    subst hq'
    simp only [oneCubeG, dif_pos q.2, dif_pos hc', LinearMap.coe_toContinuousLinearMap']
    exact (congrArg (HL (indD G.T' G.ΩD')) (G.gwK_transport hG hok (hρd _ hok.2.2.1) f)).trans
      (G.HL_indD_transport _)

include hρd in
/-- **`eq:walk-locality` for the family of one cube of `P_{□,1}(h_□)G_□h_□`** (walks `(□, 2)`). -/
theorem famTransport_gwC (hRW : 2 ≤ RW) :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (G.τ.transportF1 (N := N) G.X) 𝔔
      (fun ω => ω.X) (fun ω => ω.X) (cubeWalk G.hD RW 2 hRW)
      (fun (q : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q}) Φ =>
        oneCubeG G.hD (fun q _ U => gwC hG G.hM G.hR G.hme G.heM G.hD U q) q.1 Φ)
      (cubeWalk G.hD' RW 2 hRW)
      (fun (q : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q}) Φ =>
        oneCubeG G.hD' (fun q _ U => gwC hG G.hM' G.hR' G.hme G.heM' G.hD' U q) q.1 Φ) :=
  G.famTransport_oner _ _ 𝔔 RW 2 hRW (by norm_num) _ _ fun q q' hq' Φ Φ' hok f => by
    obtain ⟨c', hc'⟩ := q'
    simp only at hq'
    subst hq'
    simp only [oneCubeG, dif_pos q.2, dif_pos hc', LinearMap.coe_toContinuousLinearMap']
    exact G.gwC_transport hG hok (hρd _ hok.2.2.1) f

include hρd in
/-- **`eq:walk-locality` for the family of one cube of `𝒯⁵_{□,κ}`** (walks `(□, 2)`). -/
theorem famTransport_gwT5 (hRW : 2 ≤ RW) (κ : Fin 4) :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun ω => ω.X) (fun ω => ω.X) (cubeWalk G.hD RW 2 hRW)
      (fun (q : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q}) Φ =>
        oneCubeG G.hD (fun q hq U => gwT5 G.hme G.heM G.hD hG κ U hq) q.1 Φ)
      (cubeWalk G.hD' RW 2 hRW)
      (fun (q : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q}) Φ =>
        oneCubeG G.hD' (fun q hq U => gwT5 G.hme G.heM' G.hD' hG (G.τ.σ κ) U hq) q.1 Φ) :=
  G.famTransport_oner _ _ 𝔔 RW 2 hRW (by norm_num) _ _ fun q q' hq' Φ Φ' hok f => by
    obtain ⟨c', hc'⟩ := q'
    simp only at hq'
    subst hq'
    simp only [oneCubeG, dif_pos q.2, dif_pos hc', LinearMap.coe_toContinuousLinearMap']
    exact G.gwT5_transport hG hok (hρd _ hok.2.2.1) κ q.2 hc' f

include hρd in
/-- **`eq:walk-locality` for the family of one cube of `𝒵^U_□`** (walks `(□, 2)`). -/
theorem famTransport_gwZU (hRW : 2 ≤ RW) :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun ω => ω.X) (fun ω => ω.X) (cubeWalk G.hD RW 2 hRW)
      (fun (q : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q}) Φ =>
        oneCubeG G.hD (fun q hq U => gwZU G.hme G.heM G.hD hG hq U) q.1 Φ)
      (cubeWalk G.hD' RW 2 hRW)
      (fun (q : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q}) Φ =>
        oneCubeG G.hD' (fun q hq U => gwZU G.hme G.heM' G.hD' hG hq U) q.1 Φ) :=
  G.famTransport_oner _ _ 𝔔 RW 2 hRW (by norm_num) _ _ fun q q' hq' Φ Φ' hok f => by
    obtain ⟨c', hc'⟩ := q'
    simp only at hq'
    subst hq'
    simp only [oneCubeG, dif_pos q.2, dif_pos hc', LinearMap.coe_toContinuousLinearMap']
    exact G.gwZU_transport hG hok (hρd _ hok.2.2.1) q.2 hc' f

include hρd in
/-- **`eq:walk-locality` for the family of one cube of `𝒜_{□,κ}`** (walks `(□, 2)`). -/
theorem famTransport_gwA (hRW : 2 ≤ RW) (κ : Fin 4) :
    FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun ω => ω.X) (fun ω => ω.X) (cubeWalk G.hD RW 2 hRW)
      (fun (q : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q}) Φ =>
        oneCubeT (hD := G.hD) (fun q hq U => gwA G.hme G.heM G.hD hG κ U hq) q.1 Φ)
      (cubeWalk G.hD' RW 2 hRW)
      (fun (q : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q}) Φ =>
        oneCubeT (hD := G.hD') (fun q hq U => gwA G.hme G.heM' G.hD' hG (G.τ.σ κ) U hq) q.1 Φ) :=
  G.famTransport_oner _ _ 𝔔 RW 2 hRW (by norm_num) _ _ fun q q' hq' Φ Φ' hok f => by
    obtain ⟨c', hc'⟩ := q'
    simp only at hq'
    subst hq'
    simp only [oneCubeT, dif_pos q.2, dif_pos hc', LinearMap.coe_toContinuousLinearMap']
    exact G.gwA_transport hG hok (hρd _ hok.2.2.1) κ q.2 hc' f

include hρd in
/-- **`eq:walk-locality` for the family of one cube of `ℬ_{□,κ}`** (walks `(□, 2)`). -/
theorem famTransport_gwB (hRW : 2 ≤ RW) (κ : Fin 4) :
    FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun ω => ω.X) (fun ω => ω.X) (cubeWalk G.hD RW 2 hRW)
      (fun (q : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q}) Φ =>
        oneCubeT (hD := G.hD) (fun q hq U => gwB G.hme G.heM G.hD hG κ U hq) q.1 Φ)
      (cubeWalk G.hD' RW 2 hRW)
      (fun (q : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q}) Φ =>
        oneCubeT (hD := G.hD') (fun q hq U => gwB G.hme G.heM' G.hD' hG (G.τ.σ κ) U hq) q.1 Φ) :=
  G.famTransport_oner _ _ 𝔔 RW 2 hRW (by norm_num) _ _ fun q q' hq' Φ Φ' hok f => by
    obtain ⟨c', hc'⟩ := q'
    simp only at hq'
    subst hq'
    simp only [oneCubeT, dif_pos q.2, dif_pos hc', LinearMap.coe_toContinuousLinearMap']
    exact G.gwB_transport hG hok (hρd _ hok.2.2.1) κ q.2 hc' f

include hρd in
/-- **`eq:walk-locality` for the family of one cube of `𝒵^P_□`** (walks `(□, 2)`). -/
theorem famTransport_gwZP (hRW : 2 ≤ RW) :
    FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun ω => ω.X) (fun ω => ω.X) (cubeWalk G.hD RW 2 hRW)
      (fun (q : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q}) Φ =>
        oneCubeT (hD := G.hD) (fun q hq U => gwZP G.hme G.heM G.hD hq U) q.1 Φ)
      (cubeWalk G.hD' RW 2 hRW)
      (fun (q : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q}) Φ =>
        oneCubeT (hD := G.hD') (fun q hq U => gwZP G.hme G.heM' G.hD' hq U) q.1 Φ) :=
  G.famTransport_oner _ _ 𝔔 RW 2 hRW (by norm_num) _ _ fun q q' hq' Φ Φ' hok f => by
    obtain ⟨c', hc'⟩ := q'
    simp only at hq'
    subst hq'
    simp only [oneCubeT, dif_pos q.2, dif_pos hc', LinearMap.coe_toContinuousLinearMap']
    exact G.gwZP_transport hok (hρd _ hok.2.2.1) q.2 hc' f

/-- **`eq:walk-locality` for the family of one cube of `𝒬¹_□`** (walks `(□, 0)`). -/
theorem famTransport_gwQ1E :
    FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun ω => ω.X) (fun ω => ω.X) (cubeWalk G.hD RW 0 (Nat.zero_le RW))
      (fun (q : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q}) Φ =>
        oneCubeT (hD := G.hD) (fun q _ U => gwQ1E G.hme G.heM G.hD hG U q) q.1 Φ)
      (cubeWalk G.hD' RW 0 (Nat.zero_le RW))
      (fun (q : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q}) Φ =>
        oneCubeT (hD := G.hD') (fun q _ U => gwQ1E G.hme G.heM' G.hD' hG U q) q.1 Φ) :=
  G.famTransport_oner _ _ 𝔔 RW 0 (Nat.zero_le RW) (by norm_num) _ _ fun q q' hq' Φ Φ' hok f => by
    obtain ⟨c', hc'⟩ := q'
    simp only at hq'
    subst hq'
    simp only [oneCubeT, dif_pos q.2, dif_pos hc', LinearMap.coe_toContinuousLinearMap']
    exact G.gwQ1E_transport hG hok f

include hρd in
/-- **`eq:walk-locality` for the family of one cube of `𝒵^ρ_□`** (walks `(□, 2)`). -/
theorem famTransport_gwZR (hRW : 2 ≤ RW) :
    FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun ω => ω.X) (fun ω => ω.X) (cubeWalk G.hD RW 2 hRW)
      (fun (q : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q}) Φ =>
        oneCubeT (hD := G.hD) (fun q hq U => gwZR G.hme G.heM G.hD hG hq U) q.1 Φ)
      (cubeWalk G.hD' RW 2 hRW)
      (fun (q : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q}) Φ =>
        oneCubeT (hD := G.hD') (fun q hq U => gwZR G.hme G.heM' G.hD' hG hq U) q.1 Φ) :=
  G.famTransport_oner _ _ 𝔔 RW 2 hRW (by norm_num) _ _ fun q q' hq' Φ Φ' hok f => by
    obtain ⟨c', hc'⟩ := q'
    simp only at hq'
    subst hq'
    simp only [oneCubeT, dif_pos q.2, dif_pos hc', LinearMap.coe_toContinuousLinearMap']
    exact G.gwZR_transport hG hok (hρd _ hok.2.2.1) q.2 hc' f

include hρd in
/-- **`eq:walk-locality` for the family of one cube of `𝒵^{ρ'}_□`** (walks `(□, 2)`). -/
theorem famTransport_gwZR2 (hRW : 2 ≤ RW) :
    FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun ω => ω.X) (fun ω => ω.X) (cubeWalk G.hD RW 2 hRW)
      (fun (q : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q}) Φ =>
        oneCubeT (hD := G.hD) (fun q hq U => gwZR2 G.hme G.heM G.hD hG hq U) q.1 Φ)
      (cubeWalk G.hD' RW 2 hRW)
      (fun (q : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q}) Φ =>
        oneCubeT (hD := G.hD') (fun q hq U => gwZR2 G.hme G.heM' G.hD' hG hq U) q.1 Φ) :=
  G.famTransport_oner _ _ 𝔔 RW 2 hRW (by norm_num) _ _ fun q q' hq' Φ Φ' hok f => by
    obtain ⟨c', hc'⟩ := q'
    simp only at hq'
    subst hq'
    simp only [oneCubeT, dif_pos q.2, dif_pos hc', LinearMap.coe_toContinuousLinearMap']
    exact G.gwZR2_transport hG hok (hρd _ hok.2.2.1) q.2 hc' f

/-- **`eq:walk-locality` for the family of one cube of `P_𝐁ρ₁`** (walks `(□, 0)`). -/
theorem famTransport_gwRho1 :
    FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun ω => ω.X) (fun ω => ω.X) (cubeWalk G.hD RW 0 (Nat.zero_le RW))
      (fun (q : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q}) Φ =>
        (PB G.T N).comp (oneCubeT (hD := G.hD) (fun q _ U => gwRho1 hG G.hM G.hR G.hme G.heM G.hD U q) q.1 Φ))
      (cubeWalk G.hD' RW 0 (Nat.zero_le RW))
      (fun (q : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q}) Φ =>
        (PB G.T' N).comp (oneCubeT (hD := G.hD') (fun q _ U => gwRho1 hG G.hM' G.hR' G.hme G.heM' G.hD' U q) q.1 Φ)) :=
  G.famTransport_oner _ _ 𝔔 RW 0 (Nat.zero_le RW) (by norm_num) _ _ fun q q' hq' Φ Φ' hok f => by
    obtain ⟨c', hc'⟩ := q'
    simp only at hq'
    subst hq'
    simp only [ContinuousLinearMap.comp_apply, oneCubeT, dif_pos q.2, dif_pos hc',
      LinearMap.coe_toContinuousLinearMap']
    rw [G.gwRho1_transport hG hok f, G.PB_transport]

end WGrid

end GridMaps
end CoreLean
