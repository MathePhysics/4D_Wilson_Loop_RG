module

public import CoreLean.GD27
public import CoreLean.GridRC
public import CoreLean.GridDiag

@[expose] public section

/-! # The restrictions to blocks near a cube under grid maps

The restrictions `1_Y` of the products of `lem:g-walks` ((G4)–(G12)) are restrictions to the blocks of the points of
`𝐁` of a set `Y(□)` given by the distance of the point from the centre of `□`: `Y_in(□)` (within `Ma_j`), `Y^h(□)`
(within `⅞Ma_j`), `{χ_□ ≠ 0}` (within `2Ma_j`), and their complements `Y_out(□)`, `{χ_□ = 0}`. A site lies in the blocks
of the points of `𝐁` with a property iff its block centre has it (`mem_iUnion_blockOf`), so the restriction commutes
with the transport on `X` as soon as the property of the block centres is carried by `τ` (`restBlocks_transport`). For
the distance from the centre of a cube with `CubeOK`, at most `2Ma_j`, it is: a block whose centre is so near lies
within `3Ma_j` (`blk_near3`), where `τ` carries the block centres (`block_agree`) and the distances from the centre
(`dist_cubeC_map`); and a site of `X` near the image cube is near the cube (`near_bc_iff`). The families of the
factors of the direction which are not of one cube (`a₀πD_κG'_ω`, `πQ'G_a`, `πG_a`) follow from those of
`lem:sup-walks` (GridSupQ, GridRC) composed with `cπ`.
* `mem_iUnion_blockOf`, `WGrid.restBlocks_transport`, `WGrid.near_bc_iff`, `WGrid.restNear_transport`,
  `WGrid.restFar_transport`, `WGrid.chiC_ne_zero_iff`, `WGrid.restChiNe_transport`, `WGrid.restChiEq_transport`,
  `WGrid.famTransport_restYh`, `WGrid.cpiL_transport`, `WGrid.famTransport_supKDpi`, `WGrid.famTransport_supKApi`,
  `WGrid.famTransport_supKGpi`, `WGrid.famTransport_of_isEmpty`, `WGrid.famTransport_pdgD`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks SequenceIndex

variable {N : ℕ}

/-- **A site lies in the blocks of the points of `𝐁` with a property iff its block centre has the property.** -/
lemma mem_iUnion_blockOf {S : SeqDom} (P : Site (SequenceAverages.N0 S) → Prop) (x : Site (SequenceAverages.N0 S)) :
    x ∈ (⋃ y ∈ {y : WalkLocal.Bp S | P y.1}, (blockOf y : Set (Site (SequenceAverages.N0 S)))) ↔
      P (bc S.toDomSeq x) := by
  constructor
  · intro hx
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 hx
    rw [WalkLocal.bc_of_mem_blk S.toDomSeq y.2 (Finset.mem_coe.1 hxy)]
    exact hy
  · intro hP
    exact Set.mem_iUnion₂.2 ⟨bcB S x, hP, Finset.mem_coe.2 (mem_blockOf_bcB x)⟩

namespace WGrid

variable (G : WGrid)

/-- **The restriction to the blocks of the points of `𝐁` with a property under the transport on `X`**, when `τ`
carries the property of the block centres at the sites of `X`. -/
theorem restBlocks_transport (P : Site (SequenceAverages.N0 G.T) → Prop) (P' : Site (SequenceAverages.N0 G.T') → Prop)
    (hP : ∀ x ∈ G.X, P' (bc G.T'.toDomSeq (G.τ.map x)) ↔ P (bc G.T.toDomSeq x))
    (f : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    restCLM G.T' N (⋃ y ∈ {y : WalkLocal.Bp G.T' | P' y.1}, (blockOf y : Set (Site (SequenceAverages.N0 G.T'))))
        (G.τ.transportL G.X f) =
      G.τ.transportL G.X
        (restCLM G.T N (⋃ y ∈ {y : WalkLocal.Bp G.T | P y.1}, (blockOf y : Set (Site (SequenceAverages.N0 G.T)))) f) := by
  classical
  funext y'
  rw [restCLM_apply]
  by_cases hy : ∃ x, x ∈ G.X ∩ G.X ∧ G.τ.map x = y'
  · obtain ⟨x, ⟨hxX, -⟩, rfl⟩ := hy
    rw [G.τ.transportL_map_mem _ hxX hxX, G.τ.transportL_map_mem _ hxX hxX, restCLM_apply]
    by_cases h1 : P (bc G.T.toDomSeq x)
    · rw [if_pos ((mem_iUnion_blockOf P' _).2 ((hP x hxX).2 h1)), if_pos ((mem_iUnion_blockOf P x).2 h1)]
    · rw [if_neg fun h => h1 ((hP x hxX).1 ((mem_iUnion_blockOf P' _).1 h)),
        if_neg fun h => h1 ((mem_iUnion_blockOf P x).1 h)]
  · rw [G.τ.transportL_nmem f hy, G.τ.transportL_nmem _ hy, ite_self]

/-- **The distance of the block centres from the centre of a cube with `CubeOK`**, up to `2Ma_j`, is carried by `τ` at
the sites of `X`. -/
theorem near_bc_iff {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (r : ℝ) (hr : r ≤ 2 * sM G.T q.1)
    {x : Site (SequenceAverages.N0 G.T)} (hxX : x ∈ G.X) :
    dist (G.T'.ef (bc G.T'.toDomSeq (G.τ.map x))) (cubeC G.hM' G.hR' (q := G.cm q)) ≤ r ↔
      dist (G.T.ef (bc G.T.toDomSeq x)) (cubeC G.hM G.hR (q := q)) ≤ r := by
  have hqn := hq.2.2.1
  have href := hq.2.2.2.1
  have hci := hq.2.2.2.2.1
  have hsM' : sM G.T' (G.cm q).1 = sM G.T q.1 := by
    show ((G.S'.L ^ G.mw : ℕ) : ℝ) * sp G.S'.L G.S'.k q.1 = ((G.S.L ^ G.mw : ℕ) : ℝ) * sp G.S.L G.S.k q.1
    rw [G.hL, G.hk]
  have hsM := sM_pos (S := G.T) q.1
  by_cases hxn : x ∈ enl q 2
  · -- near the cube the block centres are carried
    have h5 := G.P5_le_Rd hq
    have hR0 : (0 : ℤ) ≤ (G.R q.1 : ℤ) := by positivity
    have hρB := G.hρB _ hqn
    have hNB := G.hNB _ hqn
    have hNB' := G.hNB' _ hqn
    have hlev : ((G.T.L ^ (G.T.mM + (q.1 : ℕ)) : ℕ) : ℤ) = ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := rfl
    have hxR : ∀ i, |(x i - ciSite q i).valMinAbs| ≤ (G.Rd q.1 : ℤ) := fun i => by
      have := abs_vma_enl q hxn i
      rw [hlev, show (((2 + 1 : ℕ)) : ℤ) = 3 by norm_num] at this
      omega
    have hsc : G.T'.toDomSeq.sc (G.τ.map x) = G.T.toDomSeq.sc x := G.sc_X hxX
    have hscq : G.T.toDomSeq.sc x ≤ (q.1 : ℕ) + 1 := G.sc_near_le hq fun i => (hxR i).trans (by omega)
    obtain ⟨hbX, hbc, -, -⟩ := G.τ.block_agree G.hk G.hL U U' hxX hsc
      (by show _ ≤ G.mw + G.n + 1; exact hscq.trans (by omega)) (G.R q.1) (G.box_of_near hq hxR)
      (G.hRR _ hqn _ hscq) (by omega) (by omega)
    rw [hbc, G.τ.dist_cubeC_map (hM' := G.hM') (hR' := G.hR') G.hk G.hL rfl q (by omega) href hci hbX]
  · -- far from the cube neither block centre is near
    constructor
    · intro h
      exfalso
      apply hxn
      refine (G.τ.mem_enl_map (hM' := G.hM') (hR' := G.hR') G.hk G.hL rfl q (by omega) href hci 2 hxX).2 ?_
      have h3 := WalkLocal.blk_near3 G.hM' G.hR' (inD_of_inDdir _ G.hM' G.hR' G.hD' hq.2.1)
        (show dist (G.T'.ef (bc G.T'.toDomSeq (G.τ.map x))) (cubeC G.hM' G.hR' (q := G.cm q)) ≤
          2 * sM G.T' (G.cm q).1 by rw [hsM']; linarith) (SFBounds.mem_blk_bc G.T' (G.τ.map x))
      show dist (G.T'.ef (G.τ.map x)) (cubeC G.hM' G.hR' (q := G.cm q)) ≤ (((2 : ℕ) : ℝ) + 1) * sM G.T' (G.cm q).1
      push_cast
      linarith
    · intro h
      exfalso
      apply hxn
      have h3 := WalkLocal.blk_near3 G.hM G.hR (inD_of_inDdir _ G.hM G.hR G.hD hq.1) (h.trans hr)
        (SFBounds.mem_blk_bc G.T x)
      show dist (G.T.ef x) (cubeC G.hM G.hR (q := q)) ≤ (((2 : ℕ) : ℝ) + 1) * sM G.T q.1
      push_cast
      linarith

/-- **The restriction to the blocks of the points of `𝐁` within `r ≤ 2Ma_j` of the centre** of a cube with `CubeOK`
under the transport on `X`. -/
theorem restNear_transport {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (r : ℝ) (hr : r ≤ 2 * sM G.T q.1)
    (f : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    restCLM G.T' N (⋃ y ∈ {y : WalkLocal.Bp G.T' | dist (G.T'.ef y.1) (cubeC G.hM' G.hR' (q := G.cm q)) ≤ r},
        (blockOf y : Set (Site (SequenceAverages.N0 G.T')))) (G.τ.transportL G.X f) =
      G.τ.transportL G.X (restCLM G.T N (⋃ y ∈ {y : WalkLocal.Bp G.T | dist (G.T.ef y.1)
        (cubeC G.hM G.hR (q := q)) ≤ r}, (blockOf y : Set (Site (SequenceAverages.N0 G.T)))) f) :=
  G.restBlocks_transport (fun z => dist (G.T.ef z) (cubeC G.hM G.hR (q := q)) ≤ r)
    (fun z => dist (G.T'.ef z) (cubeC G.hM' G.hR' (q := G.cm q)) ≤ r) (fun _ hx => G.near_bc_iff hq r hr hx) f

/-- **The restriction to the blocks of the points of `𝐁` farther than `r ≤ 2Ma_j` from the centre** of a cube with
`CubeOK` under the transport on `X`. -/
theorem restFar_transport {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (r : ℝ) (hr : r ≤ 2 * sM G.T q.1)
    (f : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    restCLM G.T' N (⋃ y ∈ {y : WalkLocal.Bp G.T' | ¬ dist (G.T'.ef y.1) (cubeC G.hM' G.hR' (q := G.cm q)) ≤ r},
        (blockOf y : Set (Site (SequenceAverages.N0 G.T')))) (G.τ.transportL G.X f) =
      G.τ.transportL G.X (restCLM G.T N (⋃ y ∈ {y : WalkLocal.Bp G.T | ¬ dist (G.T.ef y.1)
        (cubeC G.hM G.hR (q := q)) ≤ r}, (blockOf y : Set (Site (SequenceAverages.N0 G.T)))) f) :=
  G.restBlocks_transport (fun z => ¬ dist (G.T.ef z) (cubeC G.hM G.hR (q := q)) ≤ r)
    (fun z => ¬ dist (G.T'.ef z) (cubeC G.hM' G.hR' (q := G.cm q)) ≤ r)
    (fun _ hx => not_congr (G.near_bc_iff hq r hr hx)) f

/-- `χ_□ ≠ 0` at the sites within `2Ma_j` of the centre. -/
lemma chiC_ne_zero_iff {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {q : Cube S hM hR}
    (z : Site (SequenceAverages.N0 S)) :
    WalkLocal.chiC hM hR (q := q) z ≠ 0 ↔ dist (S.ef z) (cubeC hM hR (q := q)) ≤ 2 * sM S q.1 := by
  unfold WalkLocal.chiC
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => one_ne_zero⟩
  · exact ⟨fun h0 => absurd rfl h0, fun h' => absurd h' h⟩

/-- **The restriction to the blocks of the points of `𝐁` with `χ_□ ≠ 0`** under the transport on `X`. -/
theorem restChiNe_transport {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (f : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    restCLM G.T' N (⋃ y ∈ {y : WalkLocal.Bp G.T' | WalkLocal.chiC G.hM' G.hR' (q := G.cm q) y.1 ≠ 0},
        (blockOf y : Set (Site (SequenceAverages.N0 G.T')))) (G.τ.transportL G.X f) =
      G.τ.transportL G.X (restCLM G.T N (⋃ y ∈ {y : WalkLocal.Bp G.T | WalkLocal.chiC G.hM G.hR (q := q) y.1 ≠ 0},
        (blockOf y : Set (Site (SequenceAverages.N0 G.T)))) f) := by
  have hsM' : sM G.T' (G.cm q).1 = sM G.T q.1 := by
    show ((G.S'.L ^ G.mw : ℕ) : ℝ) * sp G.S'.L G.S'.k q.1 = ((G.S.L ^ G.mw : ℕ) : ℝ) * sp G.S.L G.S.k q.1
    rw [G.hL, G.hk]
  refine G.restBlocks_transport (fun z => WalkLocal.chiC G.hM G.hR (q := q) z ≠ 0)
    (fun z => WalkLocal.chiC G.hM' G.hR' (q := G.cm q) z ≠ 0) (fun x hx => ?_) f
  rw [chiC_ne_zero_iff, chiC_ne_zero_iff, hsM']
  exact G.near_bc_iff hq _ le_rfl hx

/-- **The restriction to the blocks of the points of `𝐁` with `χ_□ = 0`** under the transport on `X`. -/
theorem restChiEq_transport {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (f : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    restCLM G.T' N (⋃ y ∈ {y : WalkLocal.Bp G.T' | WalkLocal.chiC G.hM' G.hR' (q := G.cm q) y.1 = 0},
        (blockOf y : Set (Site (SequenceAverages.N0 G.T')))) (G.τ.transportL G.X f) =
      G.τ.transportL G.X (restCLM G.T N (⋃ y ∈ {y : WalkLocal.Bp G.T | WalkLocal.chiC G.hM G.hR (q := q) y.1 = 0},
        (blockOf y : Set (Site (SequenceAverages.N0 G.T)))) f) := by
  have hsM' : sM G.T' (G.cm q).1 = sM G.T q.1 := by
    show ((G.S'.L ^ G.mw : ℕ) : ℝ) * sp G.S'.L G.S'.k q.1 = ((G.S.L ^ G.mw : ℕ) : ℝ) * sp G.S.L G.S.k q.1
    rw [G.hL, G.hk]
  refine G.restBlocks_transport (fun z => WalkLocal.chiC G.hM G.hR (q := q) z = 0)
    (fun z => WalkLocal.chiC G.hM' G.hR' (q := G.cm q) z = 0) (fun x hx => ?_) f
  show WalkLocal.chiC G.hM' G.hR' (q := G.cm q) _ = 0 ↔ WalkLocal.chiC G.hM G.hR (q := q) _ = 0
  rw [← not_iff_not, ← ne_eq, ← ne_eq, chiC_ne_zero_iff, chiC_ne_zero_iff, hsM']
  exact G.near_bc_iff hq _ le_rfl hx

/-- **`eq:walk-locality` for the family of one cube of the restriction to the blocks of `Y^h(□)`** (walks `(□, 0)`). -/
theorem famTransport_restYh [NeZero N] (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)) (RW : ℕ) :
    FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun ω => ω.X) (fun ω => ω.X) (cubeWalk G.hD RW 0 (Nat.zero_le RW))
      (fun (q : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q}) Φ =>
        oneCubeG G.hD (fun q _ _ => ((restCLM G.T N (⋃ y ∈ YhD G.hD q, (blockOf y : Set (Site (SequenceAverages.N0 G.T)))) :
          (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ]
            (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)))) q.1 Φ)
      (cubeWalk G.hD' RW 0 (Nat.zero_le RW))
      (fun (q : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q}) Φ =>
        oneCubeG G.hD' (fun q _ _ => ((restCLM G.T' N (⋃ y ∈ YhD G.hD' q,
          (blockOf y : Set (Site (SequenceAverages.N0 G.T')))) :
          (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ]
            (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ)))) q.1 Φ) :=
  G.famTransport_oner _ _ 𝔔 RW 0 (Nat.zero_le RW) (by norm_num) _ _ fun q q' hq' Φ Φ' hok f => by
    obtain ⟨c', hc'⟩ := q'
    simp only at hq'
    subst hq'
    simp only [oneCubeG, dif_pos q.2, dif_pos hc', LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.coe_coe]
    have hsM' : sM G.T' (G.cm q.1).1 = sM G.T q.1.1 := by
      show ((G.S'.L ^ G.mw : ℕ) : ℝ) * sp G.S'.L G.S'.k q.1.1 = ((G.S.L ^ G.mw : ℕ) : ℝ) * sp G.S.L G.S.k q.1.1
      rw [G.hL, G.hk]
    have hsM := sM_pos (S := G.T) q.1.1
    rw [show YhD G.hD' (G.cm q.1) = YhG (G.cm q.1) from if_pos hc', show YhD G.hD q.1 = YhG q.1 from if_pos q.2]
    show restCLM G.T' N (⋃ y ∈ {y : WalkLocal.Bp G.T' | dist (G.T'.ef y.1) (cubeC G.hM' G.hR' (q := G.cm q.1)) ≤
        7 / 8 * sM G.T' (G.cm q.1).1}, (blockOf y : Set (Site (SequenceAverages.N0 G.T')))) (G.τ.transportL G.X f) =
      G.τ.transportL G.X (restCLM G.T N (⋃ y ∈ {y : WalkLocal.Bp G.T | dist (G.T.ef y.1)
        (cubeC G.hM G.hR (q := q.1)) ≤ 7 / 8 * sM G.T q.1.1}, (blockOf y : Set (Site (SequenceAverages.N0 G.T)))) f)
    rw [hsM']
    exact G.restNear_transport hok _ (by linarith) f

/-- **`cπ` under the transport on `X`**, for coefficients `c'`, `c` which agree. -/
lemma cpiL_transport [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) {c c' : ℂ} (hc : c' = c)
    (f : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    (c' • piL hG G.T') (G.τ.transportL G.X f) = G.τ.transportL G.X ((c • piL hG G.T) f) := by
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, G.piL_transport hG, map_smul, hc]

/-- **`eq:walk-locality` for the families `a₀πD_κG'_ω` and `a₀πD_κG'_ωQ'^*`** of `lem:sup-walks` (`𝒟 = D_κ`). -/
theorem famTransport_supKDpi [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput)
    (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)) (RW : ℕ) (κ : Fin 4) (rQ : Bool) :
    FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun ω => ω.X) (fun ω => ω.X) (supWalk G.hD RW)
      (fun j Φ => ((((SequenceAverages.a0 G.T : ℝ) : ℂ)) • piL hG G.T).comp (supKD G.hme G.heM G.hD κ rQ j Φ))
      (supWalk G.hD' RW)
      (fun j Φ => ((((SequenceAverages.a0 G.T' : ℝ) : ℂ)) • piL hG G.T').comp (supKD G.hme G.heM' G.hD' (G.τ.σ κ) rQ j Φ)) := by
  have hF : ∀ (S : SeqDom) (κ : Fin 4), supFac S (some (false, κ)) = ((SequenceAverages.a0 S : ℝ) : ℂ) := fun S κ =>
    if_neg (Option.some_ne_none _)
  refine ((G.famTransport_supDQ 𝔔 RW (some (false, κ)) false rQ).congr (fun j Φ => ?_) (fun j Φ => ?_)).comp_left
    _ _ fun g => G.cpiL_transport hG G.a0_eq g
  · rw [hF]
    simp only [Bool.false_eq_true, if_false, one_mul]
  · rw [permSel_some, hF]
    simp only [Bool.false_eq_true, if_false, one_mul]

/-- **`eq:walk-locality` for the family `πQ'G_a`** of `lem:sup-walks`. -/
theorem famTransport_supKApi [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput)
    (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)) (RW : ℕ) :
    FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun ω => ω.X) (fun ω => ω.X) (supWalk G.hD RW)
      (fun j Φ => ((1 : ℂ) • piL hG G.T).comp (supKA G.hme G.heM G.hD j Φ)) (supWalk G.hD' RW)
      (fun j Φ => ((1 : ℂ) • piL hG G.T').comp (supKA G.hme G.heM' G.hD' j Φ)) :=
  (G.famTransport_supKA 𝔔 RW).comp_left _ _ fun g => G.cpiL_transport hG rfl g

/-- **`eq:walk-locality` for the family `πG_a`** of `lem:sup-walks`. -/
theorem famTransport_supKGpi [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput)
    (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)) (RW : ℕ) :
    FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun ω => ω.X) (fun ω => ω.X) (supWalk G.hD RW)
      (fun j Φ => ((1 : ℂ) • piL hG G.T).comp (supKG G.hme G.heM G.hD j Φ)) (supWalk G.hD' RW)
      (fun j Φ => ((1 : ℂ) • piL hG G.T').comp (supKG G.hme G.heM' G.hD' j Φ)) :=
  (G.famTransport_supKG 𝔔 RW).comp_left _ _ fun g => G.cpiL_transport hG rfl g

/-- **A transport between families neither of which has an index whose walk lies in the region.** -/
lemma famTransport_of_isEmpty {E₁ E₂ E₁' E₂' : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₁'] [NormedSpace ℂ E₁'] [NormedAddCommGroup E₂']
    [NormedSpace ℂ E₂'] (T₁ : E₁ → E₁') (T₂ : E₂ → E₂') (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N))
    {RW : ℕ} {I I' : Type*} (ω : I → RWalk G.hD RW) (K : I → Quad G.T N → E₁ →L[ℂ] E₂) (ω' : I' → RWalk G.hD' RW)
    (K' : I' → Quad G.T' N → E₁' →L[ℂ] E₂') (h1 : ∀ ι, ¬ (ω ι).X ⊆ G.X) (h2 : ∀ ι', ¬ (ω' ι').X ⊆ G.τ.map '' G.X) :
    FamTransport G.τ G.hk T₁ T₂ 𝔔 (fun w => w.X) (fun w => w.X) ω K ω' K' :=
  ⟨{ toFun := fun ι => absurd ι.2 (h1 ι.1)
     invFun := fun ι' => absurd ι'.2 (h2 ι'.1)
     left_inv := fun ι => absurd ι.2 (h1 ι.1)
     right_inv := fun ι' => absurd ι'.2 (h2 ι'.1) }, fun ι => absurd ι.2 (h1 ι.1)⟩

/-- **The family of `prod_diag_G` over the cubes of `𝒟`** (`FamTransport.pdg` with the cubes carried by `□ ↦ τ□` on
the good cubes, where it is injective): the diagonal products followed by the family `𝒢_□` of their cube correspond
when the factors, their cubes, the restrictions and the families `𝒢_□` correspond. -/
theorem famTransport_pdgD [NeZero N] (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)) {RW m : ℕ}
    (hm : 1 ≤ m) {I I' : Fin m → Type} {ω : ∀ i, I i → RWalk G.hD RW}
    {K : ∀ i, I i → Quad G.T N → (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)}
    {ω' : ∀ i, I' i → RWalk G.hD' RW}
    {K' : ∀ i, I' i → Quad G.T' N → (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ)}
    (h : ∀ i, FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f)
      𝔔 (fun w => w.X) (fun w => w.X) (ω i) (K i) (ω' i) (K' i))
    (loc : ∀ i, I i → Option {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q})
    (loc' : ∀ i, I' i → Option {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q})
    (i₀ : Fin m) (g : I i₀ → {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q})
    (g' : I' i₀ → {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q})
    (hlocG : ∀ i a q, (ω i a).X ⊆ G.X → loc i a = some q → G.Good q.1)
    (hgG : ∀ a, (ω i₀ a).X ⊆ G.X → G.Good (g a).1)
    (hloc : ∀ i a a', (ω i a).X ⊆ G.X → WalkImage G.τ G.hk (ω i a) (ω' i a') →
      (loc' i a').map Subtype.val = (loc i a).map fun q => G.cm q.1)
    (hg : ∀ a a', (ω i₀ a).X ⊆ G.X → WalkImage G.τ G.hk (ω i₀ a) (ω' i₀ a') → (g' a').1 = G.cm (g a).1)
    (Yq : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q} → Fin (m + 1) →
      Option (Set (WalkLocal.Bp G.T)))
    (Yq' : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q} → Fin (m + 1) →
      Option (Set (WalkLocal.Bp G.T')))
    (hY : ∀ a (q' : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q}),
      (ω i₀ a).X ⊆ G.X → q'.1 = G.cm (g a).1 → ∀ l f,
      restA (fun _ => restCLM G.T' N) (Yq' q') l (G.τ.transportL G.X f) =
        G.τ.transportL G.X (restA (fun _ => restCLM G.T N) (Yq (g a)) l f))
    (hl : ∀ i j : Fin m, j.1 = i.1 + 1 → ∀ a b a' b', (ω i a).X ⊆ G.X → (ω j b).X ⊆ G.X →
      (ω' i a').X ⊆ G.τ.map '' G.X → (ω' j b').X ⊆ G.τ.map '' G.X → WalkImage G.τ G.hk (ω i a) (ω' i a') →
      WalkImage G.τ G.hk (ω j b) (ω' j b') → ((ω i a).Linked (ω j b) ↔ (ω' i a').Linked (ω' j b')))
    {ωZ : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q} → RWalk G.hD RW}
    {ωZ' : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q} → RWalk G.hD' RW}
    {KZ : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q} → Quad G.T N →
      Form1 N (SequenceAverages.N0 G.T) →L[ℂ] (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ)}
    {KZ' : {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q} → Quad G.T' N →
      Form1 N (SequenceAverages.N0 G.T') →L[ℂ] (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ)}
    (hZ : FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) ωZ KZ ωZ' KZ')
    (hZG : ∀ q, (ωZ q).X ⊆ G.X → G.Good q.1)
    (hqZ : ∀ q q', (ωZ q).X ⊆ G.X → WalkImage G.τ G.hk (ωZ q) (ωZ' q') → q'.1 = G.cm q.1)
    (hlZ : ∀ a q a' q', (pdgW0 hm ω loc i₀ g a).X ⊆ G.X → (ωZ q).X ⊆ G.X →
      (pdgW0 hm ω' loc' i₀ g' a').X ⊆ G.τ.map '' G.X → (ωZ' q').X ⊆ G.τ.map '' G.X →
      WalkImage G.τ G.hk (pdgW0 hm ω loc i₀ g a) (pdgW0 hm ω' loc' i₀ g' a') →
      WalkImage G.τ G.hk (ωZ q) (ωZ' q') →
      ((pdgW0 hm ω loc i₀ g a).Linked (ωZ q) ↔ (pdgW0 hm ω' loc' i₀ g' a').Linked (ωZ' q'))) :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun w => w.X) (fun w => w.X) (pdgW hm ω loc i₀ g ωZ) (pdgK Yq K KZ) (pdgW hm ω' loc' i₀ g' ωZ')
      (pdgK Yq' K' KZ') := by
  classical
  by_cases hne : Nonempty {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q}
  · -- the cubes are carried by `□ ↦ τ□` on the good cubes
    let cq : {q : Cube G.T G.hM G.hR // (toDomainsDirichlet _ G.hM G.hR G.hD).InD q} →
        {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q} := fun q =>
      if hq : G.Good q.1 then ⟨G.cm q.1, (G.cm_good hq).1⟩ else Classical.choice hne
    have hcq : ∀ q, G.Good q.1 → (cq q).1 = G.cm q.1 := fun q hq => by
      show (dite (G.Good q.1) (fun hq => (⟨G.cm q.1, (G.cm_good hq).1⟩ :
        {q : Cube G.T' G.hM' G.hR' // (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q})) _).1 = _
      rw [dif_pos hq]
    refine FamTransport.pdg hm h loc loc' i₀ g g' cq {q | G.Good q.1}
      (fun q₁ h₁ q₂ h₂ he => Subtype.ext (G.cm_inj h₁ h₂ ((hcq q₁ h₁).symm.trans
        ((congrArg Subtype.val he).trans (hcq q₂ h₂)))))
      hlocG hgG (fun i a a' hX hI => ?_) (fun a a' hX hI => Subtype.ext ((hg a a' hX hI).trans (hcq _ (hgG a hX)).symm))
      Yq Yq' (fun a hX l f => hY a (cq (g a)) hX (hcq _ (hgG a hX)) l f) hl hZ hZG
      (fun q q' hX hI => Subtype.ext ((hqZ q q' hX hI).trans (hcq q (hZG q hX)).symm)) hlZ
    have e := hloc i a a' hX hI
    cases hla : loc i a with
    | none =>
      rw [hla, Option.map_none] at e
      rw [Option.map_none]
      exact Option.map_eq_none_iff.1 e
    | some q =>
      rw [hla, Option.map_some] at e
      obtain ⟨q'', h1, h2⟩ := Option.map_eq_some_iff.1 e
      rw [h1, Option.map_some]
      exact congrArg some (Subtype.ext (h2.trans (hcq q (hlocG i a q hX hla)).symm))
  · -- there is no cube of `𝒟'`: neither family has an index whose walk lies in the region
    refine G.famTransport_of_isEmpty _ _ 𝔔 _ _ _ _ (fun ι hι => ?_) (fun ι' _ => hne ⟨ι'.1.1 1⟩)
    obtain ⟨e, -⟩ := hZ
    have hq : (ωZ (ι.1.1 1)).X ⊆ G.X :=
      Set.subset_union_right.trans ((attW_X _ _ _ ι).symm.subset.trans hι)
    exact hne ⟨(e ⟨ι.1.1 1, hq⟩).1⟩

end WGrid

end GridMaps
end CoreLean
