import CoreLean.GridGWDir

/-! # The products of the directions of the family of `G` under grid maps

The products (G4)–(G12) of one direction of `lem:g-walks` (`s1_family`, …, `s6_family`) are diagonal products of
families followed by the family of `𝒢_□` (`prod_diag_G`). Their transports follow from `WGrid.famTransport_pdgD`: the
factors given as tuples (`famTransport_tup2`, …), the factors of one cube with the walks `(□, r)`, whose cubes are good
when the walks lie in `X` (`cubeWalk_good`) and are carried by `□ ↦ τ□` (`cubeWalk_image`), the restrictions of the
cubes (GridGWDir), and the links (`linked_corr`). The signs of the core are carried by `famTransport_neg`. From the
transports of the directions, those of the family of `R_G`'s summands (`ι_κ` with `a₀^{-1}`) and of the family of `G`
(`G₀` and its products with the chains of `πR_Gπ`, `FamTransport.chains`) follow (`famTransport_rg`, `famTransport_god`).
The restrictions of the products are taken at the good cubes, where the constant configurations satisfy `CubeOK`
(`cubeOK_one`, `restY_good`); the nine products and `𝒯⁵` of a direction give `famTransport_gwsDir`, and with
`famTransport_god` the family of `G` itself (`famTransport_gws`).
* `famTransport_tup2`, `famTransport_tup4`, `famTransport_tup5`, `famTransport_tup6`, `WGrid.famTransport_neg`,
  `WGrid.cubeWalk_good`, `WGrid.cubeWalk_image`, `WGrid.ciota_transport`, `WGrid.piL1_transport`,
  `WGrid.famTransport_s1`, `WGrid.famTransport_s2`, `WGrid.famTransport_s3a`, `WGrid.famTransport_s3b`,
  `WGrid.famTransport_s4`, `WGrid.famTransport_s5`, `WGrid.famTransport_s6`, `WGrid.famTransport_rg`,
  `WGrid.famTransport_god`, `WGrid.cubeOK_one`, `WGrid.restY_good`, `WGrid.famTransport_gwsDir`,
  `WGrid.famTransport_gws`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks SequenceIndex

section Tup

variable {N n : ℕ} {T T' : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {hM' : 12 ≤ T'.L ^ T'.mM}
  {hR' : 12 * T'.L ≤ T'.R} {X : Set (Site (SequenceAverages.N0 T))}
  {ΩD : Set (Tor (ellT T.L T.mT))} {ΩD' : Set (Tor (ellT T'.L T'.mT))} {RW : ℕ}
  {hD : GridDirichlet T hM hR ΩD} {hD' : GridDirichlet T' hM' hR' ΩD'}
  {τ : GridMap T T' n X} {hk : T'.k = T.k} {E₁ E₂ E₁' E₂' : Type*} [NormedAddCommGroup E₁]
  [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₁'] [NormedSpace ℂ E₁']
  [NormedAddCommGroup E₂'] [NormedSpace ℂ E₂'] {T₁ : E₁ → E₁'} {T₂ : E₂ → E₂'}
  {𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)}

/-- **Transports of two families as a tuple.** -/
theorem famTransport_tup2 {I0 I1 I0' I1' : Type} {ω0 : I0 → RWalk hD RW} {ω1 : I1 → RWalk hD RW}
    {K0 : I0 → Quad T N → E₁ →L[ℂ] E₂} {K1 : I1 → Quad T N → E₁ →L[ℂ] E₂}
    {ω0' : I0' → RWalk hD' RW} {ω1' : I1' → RWalk hD' RW}
    {K0' : I0' → Quad T' N → E₁' →L[ℂ] E₂'} {K1' : I1' → Quad T' N → E₁' →L[ℂ] E₂'}
    (h0 : FamTransport τ hk T₁ T₂ 𝔔 (fun w => w.X) (fun w => w.X) ω0 K0 ω0' K0')
    (h1 : FamTransport τ hk T₁ T₂ 𝔔 (fun w => w.X) (fun w => w.X) ω1 K1 ω1' K1') :
    ∀ i, FamTransport τ hk T₁ T₂ 𝔔 (fun w => w.X) (fun w => w.X) (tup2 ω0 ω1 i) (tup2 K0 K1 i) (tup2 ω0' ω1' i)
      (tup2 K0' K1' i) := by
  intro i
  fin_cases i
  exacts [h0, h1]

/-- **Transports of four families as a tuple.** -/
theorem famTransport_tup4 {I0 I1 I2 I3 I0' I1' I2' I3' : Type} {ω0 : I0 → RWalk hD RW} {ω1 : I1 → RWalk hD RW}
    {ω2 : I2 → RWalk hD RW} {ω3 : I3 → RWalk hD RW}
    {K0 : I0 → Quad T N → E₁ →L[ℂ] E₂} {K1 : I1 → Quad T N → E₁ →L[ℂ] E₂} {K2 : I2 → Quad T N → E₁ →L[ℂ] E₂}
    {K3 : I3 → Quad T N → E₁ →L[ℂ] E₂}
    {ω0' : I0' → RWalk hD' RW} {ω1' : I1' → RWalk hD' RW} {ω2' : I2' → RWalk hD' RW} {ω3' : I3' → RWalk hD' RW}
    {K0' : I0' → Quad T' N → E₁' →L[ℂ] E₂'} {K1' : I1' → Quad T' N → E₁' →L[ℂ] E₂'}
    {K2' : I2' → Quad T' N → E₁' →L[ℂ] E₂'} {K3' : I3' → Quad T' N → E₁' →L[ℂ] E₂'}
    (h0 : FamTransport τ hk T₁ T₂ 𝔔 (fun w => w.X) (fun w => w.X) ω0 K0 ω0' K0')
    (h1 : FamTransport τ hk T₁ T₂ 𝔔 (fun w => w.X) (fun w => w.X) ω1 K1 ω1' K1')
    (h2 : FamTransport τ hk T₁ T₂ 𝔔 (fun w => w.X) (fun w => w.X) ω2 K2 ω2' K2')
    (h3 : FamTransport τ hk T₁ T₂ 𝔔 (fun w => w.X) (fun w => w.X) ω3 K3 ω3' K3') :
    ∀ i, FamTransport τ hk T₁ T₂ 𝔔 (fun w => w.X) (fun w => w.X) (tup4 ω0 ω1 ω2 ω3 i) (tup4 K0 K1 K2 K3 i)
      (tup4 ω0' ω1' ω2' ω3' i) (tup4 K0' K1' K2' K3' i) := by
  intro i
  fin_cases i
  exacts [h0, h1, h2, h3]

/-- **Transports of five families as a tuple.** -/
theorem famTransport_tup5 {I0 I1 I2 I3 I4 I0' I1' I2' I3' I4' : Type} {ω0 : I0 → RWalk hD RW}
    {ω1 : I1 → RWalk hD RW} {ω2 : I2 → RWalk hD RW} {ω3 : I3 → RWalk hD RW} {ω4 : I4 → RWalk hD RW}
    {K0 : I0 → Quad T N → E₁ →L[ℂ] E₂} {K1 : I1 → Quad T N → E₁ →L[ℂ] E₂} {K2 : I2 → Quad T N → E₁ →L[ℂ] E₂}
    {K3 : I3 → Quad T N → E₁ →L[ℂ] E₂} {K4 : I4 → Quad T N → E₁ →L[ℂ] E₂}
    {ω0' : I0' → RWalk hD' RW} {ω1' : I1' → RWalk hD' RW} {ω2' : I2' → RWalk hD' RW} {ω3' : I3' → RWalk hD' RW}
    {ω4' : I4' → RWalk hD' RW}
    {K0' : I0' → Quad T' N → E₁' →L[ℂ] E₂'} {K1' : I1' → Quad T' N → E₁' →L[ℂ] E₂'}
    {K2' : I2' → Quad T' N → E₁' →L[ℂ] E₂'} {K3' : I3' → Quad T' N → E₁' →L[ℂ] E₂'}
    {K4' : I4' → Quad T' N → E₁' →L[ℂ] E₂'}
    (h0 : FamTransport τ hk T₁ T₂ 𝔔 (fun w => w.X) (fun w => w.X) ω0 K0 ω0' K0')
    (h1 : FamTransport τ hk T₁ T₂ 𝔔 (fun w => w.X) (fun w => w.X) ω1 K1 ω1' K1')
    (h2 : FamTransport τ hk T₁ T₂ 𝔔 (fun w => w.X) (fun w => w.X) ω2 K2 ω2' K2')
    (h3 : FamTransport τ hk T₁ T₂ 𝔔 (fun w => w.X) (fun w => w.X) ω3 K3 ω3' K3')
    (h4 : FamTransport τ hk T₁ T₂ 𝔔 (fun w => w.X) (fun w => w.X) ω4 K4 ω4' K4') :
    ∀ i, FamTransport τ hk T₁ T₂ 𝔔 (fun w => w.X) (fun w => w.X) (tup5 ω0 ω1 ω2 ω3 ω4 i) (tup5 K0 K1 K2 K3 K4 i)
      (tup5 ω0' ω1' ω2' ω3' ω4' i) (tup5 K0' K1' K2' K3' K4' i) := by
  intro i
  fin_cases i
  exacts [h0, h1, h2, h3, h4]

/-- **Transports of six families as a tuple.** -/
theorem famTransport_tup6 {I0 I1 I2 I3 I4 I5 I0' I1' I2' I3' I4' I5' : Type} {ω0 : I0 → RWalk hD RW}
    {ω1 : I1 → RWalk hD RW} {ω2 : I2 → RWalk hD RW} {ω3 : I3 → RWalk hD RW} {ω4 : I4 → RWalk hD RW}
    {ω5 : I5 → RWalk hD RW}
    {K0 : I0 → Quad T N → E₁ →L[ℂ] E₂} {K1 : I1 → Quad T N → E₁ →L[ℂ] E₂} {K2 : I2 → Quad T N → E₁ →L[ℂ] E₂}
    {K3 : I3 → Quad T N → E₁ →L[ℂ] E₂} {K4 : I4 → Quad T N → E₁ →L[ℂ] E₂} {K5 : I5 → Quad T N → E₁ →L[ℂ] E₂}
    {ω0' : I0' → RWalk hD' RW} {ω1' : I1' → RWalk hD' RW} {ω2' : I2' → RWalk hD' RW} {ω3' : I3' → RWalk hD' RW}
    {ω4' : I4' → RWalk hD' RW} {ω5' : I5' → RWalk hD' RW}
    {K0' : I0' → Quad T' N → E₁' →L[ℂ] E₂'} {K1' : I1' → Quad T' N → E₁' →L[ℂ] E₂'}
    {K2' : I2' → Quad T' N → E₁' →L[ℂ] E₂'} {K3' : I3' → Quad T' N → E₁' →L[ℂ] E₂'}
    {K4' : I4' → Quad T' N → E₁' →L[ℂ] E₂'} {K5' : I5' → Quad T' N → E₁' →L[ℂ] E₂'}
    (h0 : FamTransport τ hk T₁ T₂ 𝔔 (fun w => w.X) (fun w => w.X) ω0 K0 ω0' K0')
    (h1 : FamTransport τ hk T₁ T₂ 𝔔 (fun w => w.X) (fun w => w.X) ω1 K1 ω1' K1')
    (h2 : FamTransport τ hk T₁ T₂ 𝔔 (fun w => w.X) (fun w => w.X) ω2 K2 ω2' K2')
    (h3 : FamTransport τ hk T₁ T₂ 𝔔 (fun w => w.X) (fun w => w.X) ω3 K3 ω3' K3')
    (h4 : FamTransport τ hk T₁ T₂ 𝔔 (fun w => w.X) (fun w => w.X) ω4 K4 ω4' K4')
    (h5 : FamTransport τ hk T₁ T₂ 𝔔 (fun w => w.X) (fun w => w.X) ω5 K5 ω5' K5') :
    ∀ i, FamTransport τ hk T₁ T₂ 𝔔 (fun w => w.X) (fun w => w.X) (tup6 ω0 ω1 ω2 ω3 ω4 ω5 i)
      (tup6 K0 K1 K2 K3 K4 K5 i) (tup6 ω0' ω1' ω2' ω3' ω4' ω5' i) (tup6 K0' K1' K2' K3' K4' K5' i) := by
  intro i
  fin_cases i
  exacts [h0, h1, h2, h3, h4, h5]

end Tup

variable {N : ℕ}

namespace WGrid

variable (G : WGrid)

/-- **`cι_κ` under the transports**, for coefficients `c'`, `c` which agree. -/
lemma ciota_transport {c c' : ℂ} (hc : c' = c) (κ : Fin 4)
    (g : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    (c' • iotaL G.T' N κ) (G.τ.transportL G.X g) = G.τ.transportF1 G.X ((c • iotaL G.T N κ) g) := by
  classical
  funext ν y
  show (c' • (if ν = κ then G.τ.transportL G.X g else 0)) y =
    G.τ.transportL G.X (c • (if ν = κ then g else 0)) y
  rw [hc]
  split_ifs
  · rw [Pi.smul_apply, map_smul, Pi.smul_apply]
  · rw [smul_zero, smul_zero, map_zero]

/-- **`π` on `1`-forms under the transport on `X`.** -/
lemma piL1_transport [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) (A : Form1 N (SequenceAverages.N0 G.T)) :
    piL1 hG G.T' (G.τ.transportF1 G.X A) = G.τ.transportF1 G.X (piL1 hG G.T A) := by
  classical
  have hF1 : ∀ {m : ℕ} [NeZero m] (B : Form1 N m) (μ : Fin 4) (y : Site m),
      SequenceOperators.piF1 hG Set.univ B μ y = piProj hG (B μ y) := fun B μ y => by
    rw [piF1_apply, if_pos ⟨Set.mem_univ _, Set.mem_univ _⟩]
  funext μ y
  show SequenceOperators.piF1 hG Set.univ (G.τ.transportF1 G.X A) μ y =
    G.τ.transportL G.X (SequenceOperators.piF1 hG Set.univ A μ) y
  rw [hF1]
  by_cases hy : ∃ x, x ∈ G.X ∩ G.X ∧ G.τ.map x = y
  · obtain ⟨x, ⟨hxX, -⟩, rfl⟩ := hy
    show piProj hG (G.τ.transportL G.X (A μ) (G.τ.map x)) = _
    rw [G.τ.transportL_map_mem _ hxX hxX, G.τ.transportL_map_mem _ hxX hxX, hF1]
  · show piProj hG (G.τ.transportL G.X (A μ) y) = _
    rw [G.τ.transportL_nmem _ hy, G.τ.transportL_nmem _ hy, piProj_zero]

/-- **The negative of a family** of maps to sites. -/
theorem famTransport_neg {E₁ E₁' : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₁']
    [NormedSpace ℂ E₁'] {T₁ : E₁ → E₁'} {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)} {RW : ℕ}
    {I I' : Type*} {ω : I → RWalk G.hD RW}
    {K : I → Quad G.T N → E₁ →L[ℂ] (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)}
    {ω' : I' → RWalk G.hD' RW}
    {K' : I' → Quad G.T' N → E₁' →L[ℂ] (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ)}
    (h : FamTransport G.τ G.hk T₁ (fun f => G.τ.transportL (N := N) G.X f) 𝔔 (fun w => w.X) (fun w => w.X) ω K ω' K') :
    FamTransport G.τ G.hk T₁ (fun f => G.τ.transportL (N := N) G.X f) 𝔔 (fun w => w.X) (fun w => w.X) ω
      (fun ι Φ => -K ι Φ) ω' (fun ι Φ => -K' ι Φ) := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun ι => ⟨(he ι).1, fun Φ Φ' hΦ hE f => ?_⟩⟩
  rw [ContinuousLinearMap.neg_apply, ContinuousLinearMap.neg_apply]
  exact (congrArg Neg.neg ((he ι).2 Φ Φ' hΦ hE f)).trans (map_neg (G.τ.transportL G.X) _).symm

/-- A cube whose walk `(□, r)` lies in `X` is good. -/
lemma cubeWalk_good {RW r : ℕ} {hr : r ≤ RW}
    {q : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q}}
    (hX : (cubeWalk G.hD RW r hr q).X ⊆ G.X) : G.Good q.1 :=
  G.goodDr (hr := hr) ⟨q, hX⟩

/-- The image of a walk `(□, r)` in `X` is the walk `(τ□, r)`. -/
lemma cubeWalk_image {RW r : ℕ} {hr : r ≤ RW}
    {q : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q}}
    {q' : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q}}
    (hX : (cubeWalk G.hD RW r hr q).X ⊆ G.X)
    (hI : WalkImage G.τ G.hk (cubeWalk G.hD RW r hr q) (cubeWalk G.hD' RW r hr q')) : q'.1 = G.cm q.1 :=
  (G.walk1_image hX hI).1

/-- **`eq:walk-locality` for `s1_family`** (G4): the diagonal products `A₀ · 𝒵^P_□ · C · 1_{Y(□)} · A₃ · 𝒢_□`, with
the factor of one cube on the walks `(□, r₁)` and the family of `𝒢_□` on the walks `(□, r_Z)`. -/
theorem famTransport_s1 [NeZero N] (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)) {RW r₁ rZ : ℕ}
    (hr₁ : r₁ ≤ RW) (hrZ : rZ ≤ RW) {I0 I2 I3 I0' I2' I3' : Type}
    {ω0 : I0 → RWalk G.hD RW} {ω2 : I2 → RWalk G.hD RW} {ω3 : I3 → RWalk G.hD RW}
    {ω0' : I0' → RWalk G.hD' RW} {ω2' : I2' → RWalk G.hD' RW} {ω3' : I3' → RWalk G.hD' RW}
    {K0 : I0 → Quad G.T N → (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)}
    {K1 : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q} → Quad G.T N →
      (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)}
    {K2 : I2 → Quad G.T N → (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)}
    {K3 : I3 → Quad G.T N → (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)}
    {KZ : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q} → Quad G.T N →
      Form1 N (SequenceAverages.N0 G.T) →L[ℂ] (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)}
    {K0' : I0' → Quad G.T' N → (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ)}
    {K1' : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q} → Quad G.T' N →
      (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ)}
    {K2' : I2' → Quad G.T' N → (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ)}
    {K3' : I3' → Quad G.T' N → (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ)}
    {KZ' : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q} → Quad G.T' N →
      Form1 N (SequenceAverages.N0 G.T') →L[ℂ] (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ)}
    (h0 : FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) ω0 K0 ω0' K0')
    (h1 : FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) (cubeWalk G.hD RW r₁ hr₁) K1 (cubeWalk G.hD' RW r₁ hr₁) K1')
    (h2 : FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) ω2 K2 ω2' K2')
    (h3 : FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) ω3 K3 ω3' K3')
    (hZ : FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) (cubeWalk G.hD RW rZ hrZ) KZ (cubeWalk G.hD' RW rZ hrZ) KZ')
    (Y : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q} → Set (WalkLocal.Bp G.T))
    (Y' : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q} → Set (WalkLocal.Bp G.T'))
    (hY : ∀ q (q' : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q}), G.Good q.1 →
      q'.1 = G.cm q.1 → ∀ f, restCLM G.T' N (⋃ y ∈ Y' q', (blockOf y : Set (Site (SequenceAverages.N0 G.T'))))
        (G.τ.transportL G.X f) =
        G.τ.transportL G.X (restCLM G.T N (⋃ y ∈ Y q, (blockOf y : Set (Site (SequenceAverages.N0 G.T)))) f)) :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) (s1W ω0 (cubeWalk G.hD RW r₁ hr₁) ω2 ω3 (cubeWalk G.hD RW rZ hrZ))
      (s1K Y K0 K1 K2 K3 KZ) (s1W ω0' (cubeWalk G.hD' RW r₁ hr₁) ω2' ω3' (cubeWalk G.hD' RW rZ hrZ))
      (s1K Y' K0' K1' K2' K3' KZ') := by
  refine G.famTransport_pdgD 𝔔 (by norm_num) (famTransport_tup4 h0 h1 h2 h3) _ _ 1 (fun x => x) (fun x => x)
    (fun i a q hX hq => ?_) (fun a hX => G.cubeWalk_good (hr := hr₁) hX) (fun i a a' hX hI => ?_)
    (fun a a' hX hI => G.cubeWalk_image (hr := hr₁) hX hI) _ _ (fun a q' hX hq' l f => ?_)
    (fun _ _ _ _ _ _ _ ha hb ha' _ h₁ h₂ => G.linked_corr ha hb ha' h₁ h₂) hZ (fun q hX => G.cubeWalk_good (hr := hrZ) hX)
    (fun q q' hX hI => G.cubeWalk_image (hr := hrZ) hX hI) (fun _ _ _ _ ha hb ha' _ h₁ h₂ => G.linked_corr ha hb ha' h₁ h₂)
  · fin_cases i
    · exact absurd hq (by simp [tup4])
    · obtain rfl := Option.some.inj hq
      exact G.cubeWalk_good (hr := hr₁) hX
    · exact absurd hq (by simp [tup4])
    · exact absurd hq (by simp [tup4])
  · fin_cases i
    · rfl
    · exact congrArg some (G.cubeWalk_image (hr := hr₁) hX hI)
    · rfl
    · rfl
  · fin_cases l
    · rfl
    · rfl
    · rfl
    · exact hY a q' (G.cubeWalk_good (hr := hr₁) hX) hq' f
    · rfl

/-- **`eq:walk-locality` for `s2_family`** (G5): the diagonal products `𝒜_□ · C · P_𝐁ρ₁ · A₃ · 𝒢_□`,
with the factors of one cube on the walks `(□, r)` and the attached family on the walks `(□, r_Z)`. -/
theorem famTransport_s2 [NeZero N] (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)) {RW rZ : ℕ}
    {ra : ℕ} {rb : ℕ} (hra : ra ≤ RW) (hrb : rb ≤ RW) (hrZ : rZ ≤ RW)
    {I1 I1' I3 I3' : Type}
    {K0 : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q} → Quad G.T N →
      (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)}
    {K0' : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q} → Quad G.T' N →
      (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ)}
    {ω1 : I1 → RWalk G.hD RW} {ω1' : I1' → RWalk G.hD' RW}
    {K1 : I1 → Quad G.T N → (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)}
    {K1' : I1' → Quad G.T' N → (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ)}
    {K2 : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q} → Quad G.T N →
      (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)}
    {K2' : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q} → Quad G.T' N →
      (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ)}
    {ω3 : I3 → RWalk G.hD RW} {ω3' : I3' → RWalk G.hD' RW}
    {K3 : I3 → Quad G.T N → (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)}
    {K3' : I3' → Quad G.T' N → (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ)}
    {KZ : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q} → Quad G.T N →
      Form1 N (SequenceAverages.N0 G.T) →L[ℂ] (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)}
    {KZ' : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q} → Quad G.T' N →
      Form1 N (SequenceAverages.N0 G.T') →L[ℂ] (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ)}
    (h0 : FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) (cubeWalk G.hD RW ra hra) K0 (cubeWalk G.hD' RW ra hra) K0')
    (h1 : FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) ω1 K1 ω1' K1')
    (h2 : FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) (cubeWalk G.hD RW rb hrb) K2 (cubeWalk G.hD' RW rb hrb) K2')
    (h3 : FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) ω3 K3 ω3' K3')
    (hZ : FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) (cubeWalk G.hD RW rZ hrZ) KZ (cubeWalk G.hD' RW rZ hrZ) KZ') :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) (s2W (cubeWalk G.hD RW ra hra) ω1 (cubeWalk G.hD RW rb hrb) ω3 (cubeWalk G.hD RW
        rZ hrZ))
      (s2K K0 K1 K2 K3 KZ) (s2W (cubeWalk G.hD' RW ra hra) ω1' (cubeWalk G.hD' RW rb hrb) ω3' (cubeWalk G.hD' RW rZ
        hrZ))
      (s2K K0' K1' K2' K3' KZ') := by
  refine G.famTransport_pdgD 𝔔 (by norm_num) (famTransport_tup4 h0 h1 h2 h3) _ _ 0 (fun x => x) (fun x => x)
    (fun i a q hX hq => ?_) (fun a hX => G.cubeWalk_good (hr := hra) hX) (fun i a a' hX hI => ?_)
    (fun a a' hX hI => G.cubeWalk_image (hr := hra) hX hI) _ _ (fun a q' hX hq' l f => rfl)
    (fun _ _ _ _ _ _ _ ha hb ha' _ h₁ h₂ => G.linked_corr ha hb ha' h₁ h₂) hZ
    (fun q hX => G.cubeWalk_good (hr := hrZ) hX) (fun q q' hX hI => G.cubeWalk_image (hr := hrZ) hX hI)
    (fun _ _ _ _ ha hb ha' _ h₁ h₂ => G.linked_corr ha hb ha' h₁ h₂)
  · fin_cases i
    · obtain rfl := Option.some.inj hq
      exact G.cubeWalk_good (hr := hra) hX
    · exact absurd hq (by simp [tup4])
    · obtain rfl := Option.some.inj hq
      exact G.cubeWalk_good (hr := hrb) hX
    · exact absurd hq (by simp [tup4])
  · fin_cases i
    · exact congrArg some (G.cubeWalk_image (hr := hra) hX hI)
    · rfl
    · exact congrArg some (G.cubeWalk_image (hr := hrb) hX hI)
    · rfl

/-- **`eq:walk-locality` for `s3a_family`** (G6): the diagonal products `𝒜_□ · C · 1_{Y(□)} · A₂ · A₃ · 𝒵^ρ_□ · A₅ ·
  𝒢_□`,
with the factors of one cube on the walks `(□, r)` and the attached family on the walks `(□, r_Z)`. -/
theorem famTransport_s3a [NeZero N] (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)) {RW rZ : ℕ}
    {ra : ℕ} {rb : ℕ} (hra : ra ≤ RW) (hrb : rb ≤ RW) (hrZ : rZ ≤ RW)
    {I1 I1' I2 I2' I3 I3' I5 I5' : Type}
    {K0 : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q} → Quad G.T N →
      (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)}
    {K0' : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q} → Quad G.T' N →
      (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ)}
    {ω1 : I1 → RWalk G.hD RW} {ω1' : I1' → RWalk G.hD' RW}
    {K1 : I1 → Quad G.T N → (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)}
    {K1' : I1' → Quad G.T' N → (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ)}
    {ω2 : I2 → RWalk G.hD RW} {ω2' : I2' → RWalk G.hD' RW}
    {K2 : I2 → Quad G.T N → (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)}
    {K2' : I2' → Quad G.T' N → (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ)}
    {ω3 : I3 → RWalk G.hD RW} {ω3' : I3' → RWalk G.hD' RW}
    {K3 : I3 → Quad G.T N → (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)}
    {K3' : I3' → Quad G.T' N → (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ)}
    {K4 : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q} → Quad G.T N →
      (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)}
    {K4' : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q} → Quad G.T' N →
      (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ)}
    {ω5 : I5 → RWalk G.hD RW} {ω5' : I5' → RWalk G.hD' RW}
    {K5 : I5 → Quad G.T N → (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)}
    {K5' : I5' → Quad G.T' N → (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ)}
    {KZ : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q} → Quad G.T N →
      Form1 N (SequenceAverages.N0 G.T) →L[ℂ] (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)}
    {KZ' : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q} → Quad G.T' N →
      Form1 N (SequenceAverages.N0 G.T') →L[ℂ] (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ)}
    (h0 : FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) (cubeWalk G.hD RW ra hra) K0 (cubeWalk G.hD' RW ra hra) K0')
    (h1 : FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) ω1 K1 ω1' K1')
    (h2 : FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) ω2 K2 ω2' K2')
    (h3 : FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) ω3 K3 ω3' K3')
    (h4 : FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) (cubeWalk G.hD RW rb hrb) K4 (cubeWalk G.hD' RW rb hrb) K4')
    (h5 : FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) ω5 K5 ω5' K5')
    (hZ : FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) (cubeWalk G.hD RW rZ hrZ) KZ (cubeWalk G.hD' RW rZ hrZ) KZ')
    (Y : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q} → Set (WalkLocal.Bp G.T))
    (Y' : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q} → Set (WalkLocal.Bp G.T'))
    (hY : ∀ q (q' : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q}), G.Good q.1 → q'.1
      = G.cm q.1 → ∀ l f,
      restA (fun _ => restCLM G.T' N) ((fun q => ![none, none, some (Y' q), none, none, none, none]) q') l
        (G.τ.transportL G.X f) =
        G.τ.transportL G.X (restA (fun _ => restCLM G.T N) ((fun q => ![none, none, some (Y q), none, none, none,
          none]) q) l f)) :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) (s3aW (cubeWalk G.hD RW ra hra) ω1 ω2 ω3 (cubeWalk G.hD RW rb hrb) ω5 (cubeWalk
        G.hD RW rZ hrZ))
      (s3aK Y K0 K1 K2 K3 K4 K5 KZ) (s3aW (cubeWalk G.hD' RW ra hra) ω1' ω2' ω3' (cubeWalk G.hD' RW rb hrb) ω5'
        (cubeWalk G.hD' RW rZ hrZ))
      (s3aK Y' K0' K1' K2' K3' K4' K5' KZ') := by
  refine G.famTransport_pdgD 𝔔 (by norm_num) (famTransport_tup6 h0 h1 h2 h3 h4 h5) _ _ 0 (fun x => x) (fun x => x)
    (fun i a q hX hq => ?_) (fun a hX => G.cubeWalk_good (hr := hra) hX) (fun i a a' hX hI => ?_)
    (fun a a' hX hI => G.cubeWalk_image (hr := hra) hX hI) _ _ (fun a q' hX hq' l f => hY a q' (G.cubeWalk_good (hr
      := hra) hX) hq' l f)
    (fun _ _ _ _ _ _ _ ha hb ha' _ h₁ h₂ => G.linked_corr ha hb ha' h₁ h₂) hZ
    (fun q hX => G.cubeWalk_good (hr := hrZ) hX) (fun q q' hX hI => G.cubeWalk_image (hr := hrZ) hX hI)
    (fun _ _ _ _ ha hb ha' _ h₁ h₂ => G.linked_corr ha hb ha' h₁ h₂)
  · fin_cases i
    · obtain rfl := Option.some.inj hq
      exact G.cubeWalk_good (hr := hra) hX
    · exact absurd hq (by simp [tup6])
    · exact absurd hq (by simp [tup6])
    · exact absurd hq (by simp [tup6])
    · obtain rfl := Option.some.inj hq
      exact G.cubeWalk_good (hr := hrb) hX
    · exact absurd hq (by simp [tup6])
  · fin_cases i
    · exact congrArg some (G.cubeWalk_image (hr := hra) hX hI)
    · rfl
    · rfl
    · rfl
    · exact congrArg some (G.cubeWalk_image (hr := hrb) hX hI)
    · rfl

/-- **`eq:walk-locality` for `s3b_family`** (G7): the diagonal products `𝒜_□ · C · 1_{Y(□)} · A₂ · 𝒵^{ρ'}_□ · A₄ · 𝒢_□`,
with the factors of one cube on the walks `(□, r)` and the attached family on the walks `(□, r_Z)`. -/
theorem famTransport_s3b [NeZero N] (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)) {RW rZ : ℕ}
    {ra : ℕ} {rb : ℕ} (hra : ra ≤ RW) (hrb : rb ≤ RW) (hrZ : rZ ≤ RW)
    {I1 I1' I2 I2' I4 I4' : Type}
    {K0 : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q} → Quad G.T N →
      (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)}
    {K0' : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q} → Quad G.T' N →
      (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ)}
    {ω1 : I1 → RWalk G.hD RW} {ω1' : I1' → RWalk G.hD' RW}
    {K1 : I1 → Quad G.T N → (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)}
    {K1' : I1' → Quad G.T' N → (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ)}
    {ω2 : I2 → RWalk G.hD RW} {ω2' : I2' → RWalk G.hD' RW}
    {K2 : I2 → Quad G.T N → (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)}
    {K2' : I2' → Quad G.T' N → (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ)}
    {K3 : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q} → Quad G.T N →
      (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)}
    {K3' : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q} → Quad G.T' N →
      (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ)}
    {ω4 : I4 → RWalk G.hD RW} {ω4' : I4' → RWalk G.hD' RW}
    {K4 : I4 → Quad G.T N → (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)}
    {K4' : I4' → Quad G.T' N → (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ)}
    {KZ : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q} → Quad G.T N →
      Form1 N (SequenceAverages.N0 G.T) →L[ℂ] (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)}
    {KZ' : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q} → Quad G.T' N →
      Form1 N (SequenceAverages.N0 G.T') →L[ℂ] (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ)}
    (h0 : FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) (cubeWalk G.hD RW ra hra) K0 (cubeWalk G.hD' RW ra hra) K0')
    (h1 : FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) ω1 K1 ω1' K1')
    (h2 : FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) ω2 K2 ω2' K2')
    (h3 : FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) (cubeWalk G.hD RW rb hrb) K3 (cubeWalk G.hD' RW rb hrb) K3')
    (h4 : FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) ω4 K4 ω4' K4')
    (hZ : FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) (cubeWalk G.hD RW rZ hrZ) KZ (cubeWalk G.hD' RW rZ hrZ) KZ')
    (Y : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q} → Set (WalkLocal.Bp G.T))
    (Y' : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q} → Set (WalkLocal.Bp G.T'))
    (hY : ∀ q (q' : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q}), G.Good q.1 → q'.1
      = G.cm q.1 → ∀ l f,
      restA (fun _ => restCLM G.T' N) ((fun q => ![none, none, some (Y' q), none, none, none]) q') l (G.τ.transportL
        G.X f) =
        G.τ.transportL G.X (restA (fun _ => restCLM G.T N) ((fun q => ![none, none, some (Y q), none, none, none]) q)
          l f)) :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) (s3bW (cubeWalk G.hD RW ra hra) ω1 ω2 (cubeWalk G.hD RW rb hrb) ω4 (cubeWalk G.hD
        RW rZ hrZ))
      (s3bK Y K0 K1 K2 K3 K4 KZ) (s3bW (cubeWalk G.hD' RW ra hra) ω1' ω2' (cubeWalk G.hD' RW rb hrb) ω4' (cubeWalk
        G.hD' RW rZ hrZ))
      (s3bK Y' K0' K1' K2' K3' K4' KZ') := by
  refine G.famTransport_pdgD 𝔔 (by norm_num) (famTransport_tup5 h0 h1 h2 h3 h4) _ _ 0 (fun x => x) (fun x => x)
    (fun i a q hX hq => ?_) (fun a hX => G.cubeWalk_good (hr := hra) hX) (fun i a a' hX hI => ?_)
    (fun a a' hX hI => G.cubeWalk_image (hr := hra) hX hI) _ _ (fun a q' hX hq' l f => hY a q' (G.cubeWalk_good (hr
      := hra) hX) hq' l f)
    (fun _ _ _ _ _ _ _ ha hb ha' _ h₁ h₂ => G.linked_corr ha hb ha' h₁ h₂) hZ
    (fun q hX => G.cubeWalk_good (hr := hrZ) hX) (fun q q' hX hI => G.cubeWalk_image (hr := hrZ) hX hI)
    (fun _ _ _ _ ha hb ha' _ h₁ h₂ => G.linked_corr ha hb ha' h₁ h₂)
  · fin_cases i
    · obtain rfl := Option.some.inj hq
      exact G.cubeWalk_good (hr := hra) hX
    · exact absurd hq (by simp [tup5])
    · exact absurd hq (by simp [tup5])
    · obtain rfl := Option.some.inj hq
      exact G.cubeWalk_good (hr := hrb) hX
    · exact absurd hq (by simp [tup5])
  · fin_cases i
    · exact congrArg some (G.cubeWalk_image (hr := hra) hX hI)
    · rfl
    · rfl
    · exact congrArg some (G.cubeWalk_image (hr := hrb) hX hI)
    · rfl

/-- **`eq:walk-locality` for `s4_family`** (G8): the diagonal products `𝒜_□ · 1_{Y₁(□)} C 1_{Y₂(□)} · A₂ · A₃ · 𝒬¹_□
  · A₅ · 𝒢_□`,
with the factors of one cube on the walks `(□, r)` and the attached family on the walks `(□, r_Z)`. -/
theorem famTransport_s4 [NeZero N] (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)) {RW rZ : ℕ}
    {ra : ℕ} {rb : ℕ} (hra : ra ≤ RW) (hrb : rb ≤ RW) (hrZ : rZ ≤ RW)
    {I1 I1' I2 I2' I3 I3' I5 I5' : Type}
    {K0 : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q} → Quad G.T N →
      (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)}
    {K0' : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q} → Quad G.T' N →
      (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ)}
    {ω1 : I1 → RWalk G.hD RW} {ω1' : I1' → RWalk G.hD' RW}
    {K1 : I1 → Quad G.T N → (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)}
    {K1' : I1' → Quad G.T' N → (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ)}
    {ω2 : I2 → RWalk G.hD RW} {ω2' : I2' → RWalk G.hD' RW}
    {K2 : I2 → Quad G.T N → (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)}
    {K2' : I2' → Quad G.T' N → (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ)}
    {ω3 : I3 → RWalk G.hD RW} {ω3' : I3' → RWalk G.hD' RW}
    {K3 : I3 → Quad G.T N → (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)}
    {K3' : I3' → Quad G.T' N → (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ)}
    {K4 : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q} → Quad G.T N →
      (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)}
    {K4' : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q} → Quad G.T' N →
      (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ)}
    {ω5 : I5 → RWalk G.hD RW} {ω5' : I5' → RWalk G.hD' RW}
    {K5 : I5 → Quad G.T N → (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)}
    {K5' : I5' → Quad G.T' N → (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ)}
    {KZ : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q} → Quad G.T N →
      Form1 N (SequenceAverages.N0 G.T) →L[ℂ] (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)}
    {KZ' : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q} → Quad G.T' N →
      Form1 N (SequenceAverages.N0 G.T') →L[ℂ] (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ)}
    (h0 : FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) (cubeWalk G.hD RW ra hra) K0 (cubeWalk G.hD' RW ra hra) K0')
    (h1 : FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) ω1 K1 ω1' K1')
    (h2 : FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) ω2 K2 ω2' K2')
    (h3 : FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) ω3 K3 ω3' K3')
    (h4 : FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) (cubeWalk G.hD RW rb hrb) K4 (cubeWalk G.hD' RW rb hrb) K4')
    (h5 : FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) ω5 K5 ω5' K5')
    (hZ : FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) (cubeWalk G.hD RW rZ hrZ) KZ (cubeWalk G.hD' RW rZ hrZ) KZ')
    (Y1 : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q} → Set (WalkLocal.Bp G.T))
    (Y1' : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q} → Set (WalkLocal.Bp G.T'))
    (Y2 : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q} → Set (WalkLocal.Bp G.T))
    (Y2' : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q} → Set (WalkLocal.Bp G.T'))
    (hY : ∀ q (q' : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q}), G.Good q.1 → q'.1
      = G.cm q.1 → ∀ l f,
      restA (fun _ => restCLM G.T' N) ((fun q => ![none, some (Y1' q), some (Y2' q), none, none, none, none]) q') l
        (G.τ.transportL G.X f) =
        G.τ.transportL G.X (restA (fun _ => restCLM G.T N) ((fun q => ![none, some (Y1 q), some (Y2 q), none, none,
          none, none]) q) l f)) :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) (s4W (cubeWalk G.hD RW ra hra) ω1 ω2 ω3 (cubeWalk G.hD RW rb hrb) ω5 (cubeWalk
        G.hD RW rZ hrZ))
      (s4K Y1 Y2 K0 K1 K2 K3 K4 K5 KZ) (s4W (cubeWalk G.hD' RW ra hra) ω1' ω2' ω3' (cubeWalk G.hD' RW rb hrb) ω5'
        (cubeWalk G.hD' RW rZ hrZ))
      (s4K Y1' Y2' K0' K1' K2' K3' K4' K5' KZ') := by
  refine G.famTransport_pdgD 𝔔 (by norm_num) (famTransport_tup6 h0 h1 h2 h3 h4 h5) _ _ 0 (fun x => x) (fun x => x)
    (fun i a q hX hq => ?_) (fun a hX => G.cubeWalk_good (hr := hra) hX) (fun i a a' hX hI => ?_)
    (fun a a' hX hI => G.cubeWalk_image (hr := hra) hX hI) _ _ (fun a q' hX hq' l f => hY a q' (G.cubeWalk_good (hr
      := hra) hX) hq' l f)
    (fun _ _ _ _ _ _ _ ha hb ha' _ h₁ h₂ => G.linked_corr ha hb ha' h₁ h₂) hZ
    (fun q hX => G.cubeWalk_good (hr := hrZ) hX) (fun q q' hX hI => G.cubeWalk_image (hr := hrZ) hX hI)
    (fun _ _ _ _ ha hb ha' _ h₁ h₂ => G.linked_corr ha hb ha' h₁ h₂)
  · fin_cases i
    · obtain rfl := Option.some.inj hq
      exact G.cubeWalk_good (hr := hra) hX
    · exact absurd hq (by simp [tup6])
    · exact absurd hq (by simp [tup6])
    · exact absurd hq (by simp [tup6])
    · obtain rfl := Option.some.inj hq
      exact G.cubeWalk_good (hr := hrb) hX
    · exact absurd hq (by simp [tup6])
  · fin_cases i
    · exact congrArg some (G.cubeWalk_image (hr := hra) hX hI)
    · rfl
    · rfl
    · rfl
    · exact congrArg some (G.cubeWalk_image (hr := hrb) hX hI)
    · rfl

/-- **`eq:walk-locality` for `s5_family`** (G9): the diagonal products `ℬ_□ · A₁ · 𝒵^U_□`,
with the factors of one cube on the walks `(□, r)` and the attached family on the walks `(□, r_Z)`. -/
theorem famTransport_s5 [NeZero N] (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)) {RW rZ : ℕ}
    {ra : ℕ} (hra : ra ≤ RW) (hrZ : rZ ≤ RW)
    {I1 I1' : Type}
    {K0 : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q} → Quad G.T N →
      (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)}
    {K0' : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q} → Quad G.T' N →
      (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ)}
    {ω1 : I1 → RWalk G.hD RW} {ω1' : I1' → RWalk G.hD' RW}
    {K1 : I1 → Quad G.T N → (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)}
    {K1' : I1' → Quad G.T' N → (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ)}
    {KZ : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q} → Quad G.T N →
      Form1 N (SequenceAverages.N0 G.T) →L[ℂ] (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)}
    {KZ' : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q} → Quad G.T' N →
      Form1 N (SequenceAverages.N0 G.T') →L[ℂ] (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ)}
    (h0 : FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) (cubeWalk G.hD RW ra hra) K0 (cubeWalk G.hD' RW ra hra) K0')
    (h1 : FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) ω1 K1 ω1' K1')
    (hZ : FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) (cubeWalk G.hD RW rZ hrZ) KZ (cubeWalk G.hD' RW rZ hrZ) KZ') :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) (s5W (cubeWalk G.hD RW ra hra) ω1 (cubeWalk G.hD RW rZ hrZ))
      (s5K K0 K1 KZ) (s5W (cubeWalk G.hD' RW ra hra) ω1' (cubeWalk G.hD' RW rZ hrZ))
      (s5K K0' K1' KZ') := by
  refine G.famTransport_pdgD 𝔔 (by norm_num) (famTransport_tup2 h0 h1) _ _ 0 (fun x => x) (fun x => x)
    (fun i a q hX hq => ?_) (fun a hX => G.cubeWalk_good (hr := hra) hX) (fun i a a' hX hI => ?_)
    (fun a a' hX hI => G.cubeWalk_image (hr := hra) hX hI) _ _ (fun a q' hX hq' l f => rfl)
    (fun _ _ _ _ _ _ _ ha hb ha' _ h₁ h₂ => G.linked_corr ha hb ha' h₁ h₂) hZ
    (fun q hX => G.cubeWalk_good (hr := hrZ) hX) (fun q q' hX hI => G.cubeWalk_image (hr := hrZ) hX hI)
    (fun _ _ _ _ ha hb ha' _ h₁ h₂ => G.linked_corr ha hb ha' h₁ h₂)
  · fin_cases i
    · obtain rfl := Option.some.inj hq
      exact G.cubeWalk_good (hr := hra) hX
    · exact absurd hq (by simp [tup2])
  · fin_cases i
    · exact congrArg some (G.cubeWalk_image (hr := hra) hX hI)
    · rfl

/-- **`eq:walk-locality` for `s6_family`** (G10), (G11): the diagonal products `A₀ · 1_{Y₁(□)} C 1_{Y₂(□)} · A₂ ·
  1_{Y₃(□)} I_□ · 𝒢_□`,
with the factors of one cube on the walks `(□, r)` and the attached family on the walks `(□, r_Z)`. -/
theorem famTransport_s6 [NeZero N] (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)) {RW rZ : ℕ}
    {ra : ℕ} (hra : ra ≤ RW) (hrZ : rZ ≤ RW)
    {I0 I0' I1 I1' I2 I2' : Type}
    {ω0 : I0 → RWalk G.hD RW} {ω0' : I0' → RWalk G.hD' RW}
    {K0 : I0 → Quad G.T N → (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)}
    {K0' : I0' → Quad G.T' N → (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ)}
    {ω1 : I1 → RWalk G.hD RW} {ω1' : I1' → RWalk G.hD' RW}
    {K1 : I1 → Quad G.T N → (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)}
    {K1' : I1' → Quad G.T' N → (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ)}
    {ω2 : I2 → RWalk G.hD RW} {ω2' : I2' → RWalk G.hD' RW}
    {K2 : I2 → Quad G.T N → (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)}
    {K2' : I2' → Quad G.T' N → (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ)}
    {K3 : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q} → Quad G.T N →
      (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)}
    {K3' : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q} → Quad G.T' N →
      (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ)}
    {KZ : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q} → Quad G.T N →
      Form1 N (SequenceAverages.N0 G.T) →L[ℂ] (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)}
    {KZ' : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q} → Quad G.T' N →
      Form1 N (SequenceAverages.N0 G.T') →L[ℂ] (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ)}
    (h0 : FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) ω0 K0 ω0' K0')
    (h1 : FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) ω1 K1 ω1' K1')
    (h2 : FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) ω2 K2 ω2' K2')
    (h3 : FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) (cubeWalk G.hD RW ra hra) K3 (cubeWalk G.hD' RW ra hra) K3')
    (hZ : FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) (cubeWalk G.hD RW rZ hrZ) KZ (cubeWalk G.hD' RW rZ hrZ) KZ')
    (Y1 : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q} → Option (Set (WalkLocal.Bp G.T)))
    (Y1' : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q} → Option (Set (WalkLocal.Bp
      G.T')))
    (Y2 : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q} → Option (Set (WalkLocal.Bp G.T)))
    (Y2' : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q} → Option (Set (WalkLocal.Bp
      G.T')))
    (Y3 : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q} → Set (WalkLocal.Bp G.T))
    (Y3' : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q} → Set (WalkLocal.Bp G.T'))
    (hY : ∀ q (q' : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q}), G.Good q.1 → q'.1
      = G.cm q.1 → ∀ l f,
      restA (fun _ => restCLM G.T' N) ((fun q => ![none, Y1' q, Y2' q, some (Y3' q), none]) q') l (G.τ.transportL G.X
        f) =
        G.τ.transportL G.X (restA (fun _ => restCLM G.T N) ((fun q => ![none, Y1 q, Y2 q, some (Y3 q), none]) q) l f)) :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) (s6W ω0 ω1 ω2 (cubeWalk G.hD RW ra hra) (cubeWalk G.hD RW rZ hrZ))
      (s6K Y1 Y2 Y3 K0 K1 K2 K3 KZ) (s6W ω0' ω1' ω2' (cubeWalk G.hD' RW ra hra) (cubeWalk G.hD' RW rZ hrZ))
      (s6K Y1' Y2' Y3' K0' K1' K2' K3' KZ') := by
  refine G.famTransport_pdgD 𝔔 (by norm_num) (famTransport_tup4 h0 h1 h2 h3) _ _ 3 (fun x => x) (fun x => x)
    (fun i a q hX hq => ?_) (fun a hX => G.cubeWalk_good (hr := hra) hX) (fun i a a' hX hI => ?_)
    (fun a a' hX hI => G.cubeWalk_image (hr := hra) hX hI) _ _ (fun a q' hX hq' l f => hY a q' (G.cubeWalk_good (hr
      := hra) hX) hq' l f)
    (fun _ _ _ _ _ _ _ ha hb ha' _ h₁ h₂ => G.linked_corr ha hb ha' h₁ h₂) hZ
    (fun q hX => G.cubeWalk_good (hr := hrZ) hX) (fun q q' hX hI => G.cubeWalk_image (hr := hrZ) hX hI)
    (fun _ _ _ _ ha hb ha' _ h₁ h₂ => G.linked_corr ha hb ha' h₁ h₂)
  · fin_cases i
    · exact absurd hq (by simp [tup4])
    · exact absurd hq (by simp [tup4])
    · exact absurd hq (by simp [tup4])
    · obtain rfl := Option.some.inj hq
      exact G.cubeWalk_good (hr := hra) hX
  · fin_cases i
    · rfl
    · rfl
    · rfl
    · exact congrArg some (G.cubeWalk_image (hr := hra) hX hI)


/-- **`eq:walk-locality` for the family of `R_G`'s summands** (`gw_RG_family`): the families of `K(h_□)G_□h_□` and
`P_{□,1}(h_□)G_□h_□` and of the four directions followed by `a₀^{-1}ι_κ`, from the transports of the directions. -/
theorem famTransport_rg [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput)
    (hρd : ∀ j ≤ G.n, (G.Rd j : ℤ) + 2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) ≤ G.ρB j)
    (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)) {RW : ℕ} (hRW : 2 ≤ RW)
    {Id Id' : Fin 4 → Type} {ωd : ∀ κ, Id κ → RWalk G.hD RW} {ωd' : ∀ κ, Id' κ → RWalk G.hD' RW}
    {Kd : ∀ κ, Id κ → Quad G.T N → Form1 N (SequenceAverages.N0 G.T) →L[ℂ]
      (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)}
    {Kd' : ∀ κ, Id' κ → Quad G.T' N → Form1 N (SequenceAverages.N0 G.T') →L[ℂ]
      (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ)}
    (hdir : ∀ κ, FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) (ωd κ) (Kd κ) (ωd' κ) (Kd' κ)) :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (G.τ.transportF1 (N := N) G.X) 𝔔 (fun w => w.X)
      (fun w => w.X) (rgW (hD' := G.hD) (RW := RW) ωd (cubeWalk G.hD RW 0 (Nat.zero_le RW)) (cubeWalk G.hD RW 2 hRW))
      (rgK (G := GG) (hme := G.hme) (heM := G.heM) (hD' := G.hD) (hG := hG) Kd)
      (rgW (hD' := G.hD') (RW := RW) ωd' (cubeWalk G.hD' RW 0 (Nat.zero_le RW)) (cubeWalk G.hD' RW 2 hRW))
      (rgK (G := GG) (hme := G.hme) (heM := G.heM') (hD' := G.hD') (hG := hG) Kd') := by
  have hd : ∀ κ, FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (G.τ.transportF1 (N := N) G.X) 𝔔
      (fun w => w.X) (fun w => w.X) (ωd κ)
      (fun ι Φ => ((((SequenceAverages.a0 G.T : ℝ) : ℂ))⁻¹ • iotaL G.T N κ).comp (Kd κ ι Φ)) (ωd' κ)
      (fun ι Φ => ((((SequenceAverages.a0 G.T' : ℝ) : ℂ))⁻¹ • iotaL G.T' N κ).comp (Kd' κ ι Φ)) := fun κ =>
    (hdir κ).comp_left _ _ fun g => G.ciota_transport (by rw [G.a0_eq]) κ g
  exact ((G.famTransport_gwK hG hρd 𝔔 RW).sumElim (G.famTransport_gwC hG hρd 𝔔 RW hRW)).sumElim
    ((((hd 0).sumElim (hd 1)).sumElim (hd 2)).sumElim (hd 3))

/-- **`eq:walk-locality` for the family of `G`** (`gw_G_of_dir`): `G₀` and its products with the chains of the family
of `πR_Gπ`, from the transports of the directions. -/
theorem famTransport_god [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput)
    (hρd : ∀ j ≤ G.n, (G.Rd j : ℤ) + 2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) ≤ G.ρB j)
    (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)) {RW : ℕ} (hRW : 2 ≤ RW)
    {Id Id' : Fin 4 → Type} {ωd : ∀ κ, Id κ → RWalk G.hD RW} {ωd' : ∀ κ, Id' κ → RWalk G.hD' RW}
    {Kd : ∀ κ, Id κ → Quad G.T N → Form1 N (SequenceAverages.N0 G.T) →L[ℂ]
      (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)}
    {Kd' : ∀ κ, Id' κ → Quad G.T' N → Form1 N (SequenceAverages.N0 G.T') →L[ℂ]
      (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ)}
    (hdir : ∀ κ, FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) (ωd κ) (Kd κ) (ωd' κ) (Kd' κ)) :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (G.τ.transportF1 (N := N) G.X) 𝔔 (fun w => w.X)
      (fun w => w.X)
      (godW G.hD (cubeWalk G.hD RW 0 (Nat.zero_le RW)) ωd (cubeWalk G.hD RW 0 (Nat.zero_le RW))
        (cubeWalk G.hD RW 2 hRW))
      (godK G.hme G.heM G.hD hG (ω0 := cubeWalk G.hD RW 0 (Nat.zero_le RW)) (ωd := ωd)
        (ωK := cubeWalk G.hD RW 0 (Nat.zero_le RW)) (ωC := cubeWalk G.hD RW 2 hRW)
        (fun (q : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q}) Φ =>
          oneCubeG G.hD (fun q _ U => gwF G.hM G.hR G.hme G.heM G.hD hG U q) q.1 Φ) Kd)
      (godW G.hD' (cubeWalk G.hD' RW 0 (Nat.zero_le RW)) ωd' (cubeWalk G.hD' RW 0 (Nat.zero_le RW))
        (cubeWalk G.hD' RW 2 hRW))
      (godK G.hme G.heM' G.hD' hG (ω0 := cubeWalk G.hD' RW 0 (Nat.zero_le RW)) (ωd := ωd')
        (ωK := cubeWalk G.hD' RW 0 (Nat.zero_le RW)) (ωC := cubeWalk G.hD' RW 2 hRW)
        (fun (q : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q}) Φ =>
          oneCubeG G.hD' (fun q _ U => gwF G.hM' G.hR' G.hme G.heM' G.hD' hG U q) q.1 Φ) Kd') := by
  have hl : ∀ {I₁ I₂ I₁' I₂' : Type} {ω₁ : I₁ → RWalk G.hD RW} {ω₂ : I₂ → RWalk G.hD RW}
      {ω₁' : I₁' → RWalk G.hD' RW} {ω₂' : I₂' → RWalk G.hD' RW} (a b a' b'), (ω₁ a).X ⊆ G.X → (ω₂ b).X ⊆ G.X →
      (ω₁' a').X ⊆ G.τ.map '' G.X → (ω₂' b').X ⊆ G.τ.map '' G.X → WalkImage G.τ G.hk (ω₁ a) (ω₁' a') →
      WalkImage G.τ G.hk (ω₂ b) (ω₂' b') → ((ω₁ a).Linked (ω₂ b) ↔ (ω₁' a').Linked (ω₂' b')) :=
    fun _ _ _ _ ha hb ha' _ h₁ h₂ => G.linked_corr ha hb ha' h₁ h₂
  -- the family of `πR_Gπ`
  have hR := ((G.famTransport_rg hG hρd 𝔔 hRW hdir).comp_right (piL1 hG G.T) (piL1 hG G.T')
    fun A => G.piL1_transport hG A).comp_left (piL1 hG G.T) (piL1 hG G.T') fun A => G.piL1_transport hG A
  -- its chains
  have hS := FamTransport.chains hR (gwChainW _) (fun _ => rfl) (gwChainW _) (fun _ => rfl)
    (fun j => RWalk.X_of_flatten _ j.1 rfl) (fun j => RWalk.X_of_flatten _ j.1 rfl) (fun _ h => h) hl
  -- `G₀` and its products with the chains
  exact (G.famTransport_gwF hG hρd 𝔔 RW).sumElim (G.famTransport_prodW (G.famTransport_gwF hG hρd 𝔔 RW) hS)

/-- A good cube has `CubeOK` for the constant configurations. -/
lemma cubeOK_one {q : Cube G.T G.hM G.hR} (hq : G.Good q) :
    G.CubeOK (N := N) (fun _ _ => 1) (fun _ _ => 1) q :=
  G.cubeOK_of_region _ _ q hq.1 hq.2 fun _ _ _ _ => rfl

/-- **The restrictions to the blocks of `Y_in`, `Y_out`, `Y^h`, `{χ_□ ≠ 0}`, `{χ_□ = 0}`** at corresponding good cubes. -/
lemma restY_good {q : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q}}
    {q' : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q}} (hg : G.Good q.1)
    (hq' : q'.1 = G.cm q.1) (f : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    (restCLM G.T' N (⋃ y ∈ YinC q'.1, (blockOf y : Set (Site (SequenceAverages.N0 G.T')))) (G.τ.transportL G.X f) =
      G.τ.transportL G.X (restCLM G.T N (⋃ y ∈ YinC q.1, (blockOf y : Set (Site (SequenceAverages.N0 G.T)))) f)) ∧
    (restCLM G.T' N (⋃ y ∈ YoutC q'.1, (blockOf y : Set (Site (SequenceAverages.N0 G.T')))) (G.τ.transportL G.X f) =
      G.τ.transportL G.X (restCLM G.T N (⋃ y ∈ YoutC q.1, (blockOf y : Set (Site (SequenceAverages.N0 G.T)))) f)) ∧
    (restCLM G.T' N (⋃ y ∈ YhG q'.1, (blockOf y : Set (Site (SequenceAverages.N0 G.T')))) (G.τ.transportL G.X f) =
      G.τ.transportL G.X (restCLM G.T N (⋃ y ∈ YhG q.1, (blockOf y : Set (Site (SequenceAverages.N0 G.T)))) f)) ∧
    (restCLM G.T' N (⋃ y ∈ {y : WalkLocal.Bp G.T' | WalkLocal.chiC G.hM' G.hR' (q := q'.1) y.1 ≠ 0},
        (blockOf y : Set (Site (SequenceAverages.N0 G.T')))) (G.τ.transportL G.X f) =
      G.τ.transportL G.X (restCLM G.T N (⋃ y ∈ {y : WalkLocal.Bp G.T | WalkLocal.chiC G.hM G.hR (q := q.1) y.1 ≠ 0},
        (blockOf y : Set (Site (SequenceAverages.N0 G.T)))) f)) ∧
    (restCLM G.T' N (⋃ y ∈ {y : WalkLocal.Bp G.T' | WalkLocal.chiC G.hM' G.hR' (q := q'.1) y.1 = 0},
        (blockOf y : Set (Site (SequenceAverages.N0 G.T')))) (G.τ.transportL G.X f) =
      G.τ.transportL G.X (restCLM G.T N (⋃ y ∈ {y : WalkLocal.Bp G.T | WalkLocal.chiC G.hM G.hR (q := q.1) y.1 = 0},
        (blockOf y : Set (Site (SequenceAverages.N0 G.T)))) f)) := by
  have hok := G.cubeOK_one (N := N) hg
  have hsM' : sM G.T' (G.cm q.1).1 = sM G.T q.1.1 := by
    show ((G.S'.L ^ G.mw : ℕ) : ℝ) * sp G.S'.L G.S'.k q.1.1 = ((G.S.L ^ G.mw : ℕ) : ℝ) * sp G.S.L G.S.k q.1.1
    rw [G.hL, G.hk]
  have hsM := sM_pos (S := G.T) q.1.1
  rw [hq']
  refine ⟨?_, ?_, ?_, G.restChiNe_transport hok f, G.restChiEq_transport hok f⟩
  · show restCLM G.T' N (⋃ y ∈ {y : WalkLocal.Bp G.T' | dist (G.T'.ef y.1) (cubeC G.hM' G.hR' (q := G.cm q.1)) ≤
        sM G.T' (G.cm q.1).1}, (blockOf y : Set (Site (SequenceAverages.N0 G.T')))) (G.τ.transportL G.X f) =
      G.τ.transportL G.X (restCLM G.T N (⋃ y ∈ {y : WalkLocal.Bp G.T | dist (G.T.ef y.1)
        (cubeC G.hM G.hR (q := q.1)) ≤ sM G.T q.1.1}, (blockOf y : Set (Site (SequenceAverages.N0 G.T)))) f)
    rw [hsM']
    exact G.restNear_transport hok _ (by linarith) f
  · show restCLM G.T' N (⋃ y ∈ {y : WalkLocal.Bp G.T' | ¬ dist (G.T'.ef y.1) (cubeC G.hM' G.hR' (q := G.cm q.1)) ≤
        sM G.T' (G.cm q.1).1}, (blockOf y : Set (Site (SequenceAverages.N0 G.T')))) (G.τ.transportL G.X f) =
      G.τ.transportL G.X (restCLM G.T N (⋃ y ∈ {y : WalkLocal.Bp G.T | ¬ dist (G.T.ef y.1)
        (cubeC G.hM G.hR (q := q.1)) ≤ sM G.T q.1.1}, (blockOf y : Set (Site (SequenceAverages.N0 G.T)))) f)
    rw [hsM']
    exact G.restFar_transport hok _ (by linarith) f
  · show restCLM G.T' N (⋃ y ∈ {y : WalkLocal.Bp G.T' | dist (G.T'.ef y.1) (cubeC G.hM' G.hR' (q := G.cm q.1)) ≤
        7 / 8 * sM G.T' (G.cm q.1).1}, (blockOf y : Set (Site (SequenceAverages.N0 G.T')))) (G.τ.transportL G.X f) =
      G.τ.transportL G.X (restCLM G.T N (⋃ y ∈ {y : WalkLocal.Bp G.T | dist (G.T.ef y.1)
        (cubeC G.hM G.hR (q := q.1)) ≤ 7 / 8 * sM G.T q.1.1}, (blockOf y : Set (Site (SequenceAverages.N0 G.T)))) f)
    rw [hsM']
    exact G.restNear_transport hok _ (by linarith) f

/-- **`eq:walk-locality` for the family of the `κ`-th direction of the family of `G`** (`gwsWd`, `gwsKd`): the union
of the nine products (G4)–(G11) and of `𝒯⁵`, with their signs, for `R_d + 2P ≤ ρ_B` and `2 ≤ R_W`. -/
theorem famTransport_gwsDir [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput)
    (hρd : ∀ j ≤ G.n, (G.Rd j : ℤ) + 2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) ≤ G.ρB j)
    (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)) {RW : ℕ} (hRW : 2 ≤ RW) (κ : Fin 4) :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) (gwsWd G.hD RW hRW κ) (gwsKd G.hme G.heM G.hD GG hG RW hRW κ)
      (gwsWd G.hD' RW hRW κ) (gwsKd G.hme G.heM' G.hD' GG hG RW hRW κ) := by
  have z0 := Nat.zero_le RW
  have hD := G.famTransport_supKDpi hG 𝔔 RW κ false
  have hE := G.famTransport_supKDpi hG 𝔔 RW κ true
  have hC := G.famTransport_pwC 𝔔 RW hG hρd hRW
  have hW := G.famTransport_supKApi hG 𝔔 RW
  have hGa := G.famTransport_supKG 𝔔 RW
  have hPG := G.famTransport_supKGpi hG 𝔔 RW
  have hGG := G.famTransport_gwG hG hρd 𝔔 RW
  have hA := G.famTransport_gwA hG hρd 𝔔 RW hRW κ
  have hZP := G.famTransport_gwZP hρd 𝔔 RW hRW
  have hRho := G.famTransport_gwRho1 hG 𝔔 RW
  have hZR := G.famTransport_gwZR hG hρd 𝔔 RW hRW
  have hZR2 := G.famTransport_gwZR2 hG hρd 𝔔 RW hRW
  have hQ1 := G.famTransport_gwQ1E hG 𝔔 RW
  have hB := G.famTransport_gwB hG hρd 𝔔 RW hRW κ
  have hZU := G.famTransport_gwZU hG hρd 𝔔 RW hRW
  have hI := G.famTransport_restYh 𝔔 RW
  have hT := G.famTransport_gwT5 hG hρd 𝔔 RW hRW κ
  have s1 := G.famTransport_s1 𝔔 hRW z0 hD hZP hC hW hGG (fun q => YinC q.1) (fun q => YinC q.1)
    fun q q' hg hq' f => (G.restY_good hg hq' f).1
  have s2 := G.famTransport_s2 𝔔 hRW z0 z0 hA hC hRho hW hGG
  have s3a := G.famTransport_s3a 𝔔 hRW hRW z0 hA hC hW hGa hZR hW hGG
    (fun q => {y : WalkLocal.Bp G.T | WalkLocal.chiC G.hM G.hR (q := q.1) y.1 ≠ 0})
    (fun q => {y : WalkLocal.Bp G.T' | WalkLocal.chiC G.hM' G.hR' (q := q.1) y.1 ≠ 0}) fun q q' hg hq' l f => by
      fin_cases l
      all_goals first
        | rfl
        | exact (G.restY_good hg hq' f).2.2.2.1
  have s3b := G.famTransport_s3b 𝔔 hRW hRW z0 hA hC hW hZR2 hW hGG
    (fun q => {y : WalkLocal.Bp G.T | WalkLocal.chiC G.hM G.hR (q := q.1) y.1 ≠ 0})
    (fun q => {y : WalkLocal.Bp G.T' | WalkLocal.chiC G.hM' G.hR' (q := q.1) y.1 ≠ 0}) fun q q' hg hq' l f => by
      fin_cases l
      all_goals first
        | rfl
        | exact (G.restY_good hg hq' f).2.2.2.1
  have s4 := G.famTransport_s4 𝔔 hRW z0 z0 hA hC hW hPG hQ1 hW hGG (fun q => YinC q.1) (fun q => YinC q.1)
    (fun q => {y : WalkLocal.Bp G.T | WalkLocal.chiC G.hM G.hR (q := q.1) y.1 = 0})
    (fun q => {y : WalkLocal.Bp G.T' | WalkLocal.chiC G.hM' G.hR' (q := q.1) y.1 = 0}) fun q q' hg hq' l f => by
      fin_cases l
      all_goals first
        | rfl
        | exact (G.restY_good hg hq' f).1
        | exact (G.restY_good hg hq' f).2.2.2.2
  have s5 := G.famTransport_s5 𝔔 hRW hRW hB hPG hZU
  have s6a := G.famTransport_s6 𝔔 z0 z0 hE hC hW hI hGG (fun q => some (YoutC q.1)) (fun q => some (YoutC q.1))
    (fun _ => none) (fun _ => none) (fun q => YhG q.1) (fun q => YhG q.1) fun q q' hg hq' l f => by
      fin_cases l
      all_goals first
        | rfl
        | exact (G.restY_good hg hq' f).2.1
        | exact (G.restY_good hg hq' f).2.2.1
  have s6b := G.famTransport_s6 𝔔 z0 z0 hE hC hW hI hGG (fun q => some (YinC q.1)) (fun q => some (YinC q.1))
    (fun q => some (YoutC q.1)) (fun q => some (YoutC q.1)) (fun q => YhG q.1) (fun q => YhG q.1)
    fun q q' hg hq' l f => by
      fin_cases l
      all_goals first
        | rfl
        | exact (G.restY_good hg hq' f).1
        | exact (G.restY_good hg hq' f).2.1
        | exact (G.restY_good hg hq' f).2.2.1
  refine FamTransport.sumElim (FamTransport.sumElim (FamTransport.sumElim (FamTransport.sumElim
    (FamTransport.sumElim (FamTransport.sumElim (FamTransport.sumElim (FamTransport.sumElim ?_ ?_) ?_) ?_) ?_) ?_)
    ?_) ?_) ?_
  · exact G.famTransport_neg s1
  · exact s2
  · exact s3a
  · exact s3b
  · exact G.famTransport_neg s4
  · exact G.famTransport_neg s5
  · exact s6a
  · exact s6b
  · exact G.famTransport_neg hT

/-- **`eq:walk-locality` for the family of `G`** (`thm:walk-structure`, `lem:g-walks`; `gwsW`, `gwsK`), for
`R_d + 2P ≤ ρ_B` and `2 ≤ R_W`. -/
theorem famTransport_gws [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput)
    (hρd : ∀ j ≤ G.n, (G.Rd j : ℤ) + 2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) ≤ G.ρB j)
    (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)) {RW : ℕ} (hRW : 2 ≤ RW) :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (G.τ.transportF1 (N := N) G.X) 𝔔 (fun w => w.X)
      (fun w => w.X) (gwsW G.hD RW hRW) (gwsK G.hme G.heM G.hD GG hG RW hRW) (gwsW G.hD' RW hRW)
      (gwsK G.hme G.heM' G.hD' GG hG RW hRW) :=
  G.famTransport_god hG hρd 𝔔 hRW (G.famTransport_gwsDir hG hρd 𝔔 hRW)

end WGrid

end GridMaps
end CoreLean
