module

public import CoreLean.GridWalkScalar

@[expose] public section

/-! # The scalar walk terms under grid maps: the bundled setting

`WGrid` bundles two walk sequences on tori, a grid map between them, the facts on the region of the step, the numbers
`e`, `m'` of the local sequences of the cubes, and the radii `ρ_B ≥ R_d + R` with their bounds. `WGrid.CubeOK` collects
what a cube of the level `n` of `𝒟` needs at a configuration: its image belongs to `𝒟'`, its reference site and the
site below its centre lie in `X`, and the box of the radius `ρ_B` around the latter lies in `X` with the configurations
related by `τ`. -/

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse

/-- **The bundled setting of the scalar walk terms under a grid map.** -/
structure WGrid where
  S : SeqDom
  S' : SeqDom
  n : ℕ
  hn : n < S.k
  hn' : n < S'.k
  hk : S'.k = S.k
  hL : S'.L = S.L
  hjk : n + 1 ≤ S.k
  mw : ℕ
  hmw : mw ≤ (oldSeq S n).mM
  hmw' : mw ≤ (oldSeq S' n).mM
  hC : RetainedBaseCells (oldSeq S n) mw
  hC' : RetainedBaseCells (oldSeq S' n) mw
  hR4 : 4 ≤ S.R
  hR4' : 4 ≤ S'.R
  /-- the block size `M` of the step against `M_w` (from `eq:block-size`, `(20 + 2R_W)LM_w ≤ M`, `R_W ≥ 30`) -/
  hMw : 80 * S.L ^ (mw + 1) ≤ S.L ^ S.mM
  hMw' : 80 * S'.L ^ (mw + 1) ≤ S'.L ^ S'.mM
  /-- `M_w ≥ L⁴` (the core's `M_w = KR₀M₀ ≥ L · 21L²`, def:walk-cubes and thm:walks) -/
  hmw4 : 4 ≤ mw
  hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM
  hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R
  hM' : 12 ≤ (walkSeq S' n mw hmw' hC').L ^ (walkSeq S' n mw hmw' hC').mM
  hR' : 12 * (walkSeq S' n mw hmw' hC').L ≤ (walkSeq S' n mw hmw' hC').R
  /-- the Dirichlet domains of the two settings, wide in the walk sequences -/
  ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))
  ΩD' : Set (Tor (ellT (walkSeq S' n mw hmw' hC').L (walkSeq S' n mw hmw' hC').mT))
  hWd : S.IsWide ΩD
  hWd' : S'.IsWide ΩD'
  hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD
  hD' : GridDirichlet (walkSeq S' n mw hmw' hC') hM' hR' ΩD'
  X : Set (Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
  τ : GridMap (walkSeq S n mw hmw hC) (walkSeq S' n mw hmw' hC') n X
  /-- the domains `Ω_i` of the two walk sequences correspond at the sites of `X` (`lem:walk-locality-layers`) -/
  hcorr : τ.LayersCorr
  /-- the region `𝒪 = Ω_{n+1}` of the two settings corresponds at the sites of `X` -/
  hOcorr : ∀ x ∈ X, S'.ef (τ.map x) ∈ S'.Ω (n + 1) ↔ S.ef x ∈ S.Ω (n + 1)
  /-- the Dirichlet domains correspond at the sites of `X` -/
  hDcorr : ∀ x ∈ X, S'.ef (τ.map x) ∈ ΩD' ↔ S.ef x ∈ ΩD
  /-- and at the forward neighbours of these sites -/
  hDstep : ∀ x ∈ X, ∀ μ : Fin 4, S'.ef (τ.map x + unit _ (τ.σ μ)) ∈ ΩD' ↔ S.ef (x + unit _ μ) ∈ ΩD
  hsm : 8 * S.L ^ (mw + n) < SequenceAverages.N0 (walkSeq S n mw hmw hC)
  hsm' : 8 * S.L ^ (mw + n) < SequenceAverages.N0 (walkSeq S' n mw hmw' hC')
  hsm40 : 40 * S.L ^ (mw + n) < SequenceAverages.N0 (walkSeq S n mw hmw hC)
  hsm40' : 40 * S.L ^ (mw + n) < SequenceAverages.N0 (walkSeq S' n mw hmw' hC')
  e : ℕ
  m' : ℕ
  hme : m' + 1 ≤ e
  heM : e + 1 ≤ (walkSeq S n mw hmw hC).mM
  heM' : e + 1 ≤ (walkSeq S' n mw hmw' hC').mM
  /-- the radii of the proofs for the cubes of the level `j`, in the unit `a₀` -/
  ρB : ℕ → ℕ
  Rd : ℕ → ℕ
  R : ℕ → ℕ
  hρB : ∀ j ≤ n, (Rd j : ℤ) + R j ≤ ρB j
  hρB3 : ∀ j ≤ n, 3 * ((S.L ^ (mw + j) : ℕ) : ℤ) ≤ ρB j
  hρB9 : ∀ j ≤ n, 9 * ((S.L ^ (mw + j) : ℕ) : ℤ) ≤ ρB j
  hρB10 : ∀ j ≤ n, (ρB j : ℤ) + 1 ≤ 10 * ((S.L ^ (mw + j) : ℕ) : ℤ)
  hNB : ∀ j ≤ n, 4 * (ρB j : ℤ) < (SequenceAverages.N0 (walkSeq S n mw hmw hC) : ℤ)
  hNB' : ∀ j ≤ n, 4 * (ρB j : ℤ) < (SequenceAverages.N0 (walkSeq S' n mw hmw' hC') : ℤ)
  hRR : ∀ j ≤ n, ∀ j', j' ≤ j + 1 →
    2 * (Blocks.half S.L j' : ℤ) + (radW (SequenceAverages.hS S) j' : ℤ) + 1 ≤ (R j : ℤ)
  hsmall : ∀ (q : Cube (walkSeq S n mw hmw hC) hM hR) (hj : (q.1 : ℕ) ≤ (walkSeq S n mw hmw hC).k),
    (q.1 : ℕ) ≤ n → (cubeSpec (walkSeq S n mw hmw hC) e m' 0 hme heM q.1 hj (cubeC hM hR (q := q))).ρ 0 +
      ((S.L ^ m' : ℕ) : ℝ) * sp S.L S.k ((q.1 : ℕ) + 1) / 2 ≤ ellT S.L S.mT / 2
  hsmall' : ∀ (q : Cube (walkSeq S n mw hmw hC) hM hR) (hj : (q.1 : ℕ) ≤ (walkSeq S n mw hmw hC).k),
    (q.1 : ℕ) ≤ n → (cubeSpec (walkSeq S n mw hmw hC) e m' 0 hme heM q.1 hj (cubeC hM hR (q := q))).ρ 0 +
      ((S.L ^ m' : ℕ) : ℝ) * sp S.L S.k ((q.1 : ℕ) + 1) / 2 ≤ ellT S'.L S'.mT / 2
  hRd : ∀ (q : Cube (walkSeq S n mw hmw hC) hM hR) (hj : (q.1 : ℕ) ≤ (walkSeq S n mw hmw hC).k),
    (q.1 : ℕ) ≤ n → (cubeSpec (walkSeq S n mw hmw hC) e m' 0 hme heM q.1 hj (cubeC hM hR (q := q))).ρ 0 +
      eta S.L S.k ≤ Rd q.1 * eta S.L S.k
  /-- **the partition of unity corresponds** at the sites of `□̃⁰` of the cubes of `𝒟` whose boxes of the radius
  `ρ_B` lie in `X` (step (a) of the proof of `lem:walk-locality-layers`; it depends on the domains only, which
  correspond on the set `X̂` of the lemma) -/
  hpu : ∀ (q : Cube (walkSeq S n mw hmw hC) hM hR), (toDomainsDirichlet _ hM hR hD).InD q → (q.1 : ℕ) ≤ n →
    (∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (ρB q.1 : ℤ)) →
      LatticePaths.ofs (ciSite (T := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) q) w ∈ X) →
    ∀ z ∈ X, z ∈ enl q 0 → hWDir (walkSeq S' n mw hmw' hC') hM' hR' hD' (τ.cubeMap (hM' := hM') (hR' := hR') hk q)
      (τ.map z) = hWDir (walkSeq S n mw hmw hC) hM hR hD q z
  /-- **the bonds of the layers correspond**: the image `(j, τ(c₋), σ(μ))` of a bond of the layers with its initial site in
  `X` is a bond of the layers of the second walk sequence (the domains correspond on the set `X̂` of
  `lem:walk-locality-layers`, which contains both ends) -/
  hlb : ∀ c : SequenceIndex.LBond (walkSeq S n mw hmw hC),
    BlockFormDirichlet.LayerBump.initialFine (walkSeq S n mw hmw hC) c ∈ X →
    SequenceIndex.IsLayerBond (walkSeq S' n mw hmw' hC')
      (c.1.1, (walkSeq S' n mw hmw' hC').ef (τ.map (BlockFormDirichlet.LayerBump.initialFine
        (walkSeq S n mw hmw hC) c)), τ.σ c.1.2.2)
  /-- the converse: a bond of the layers of the second walk sequence whose initial site is the image of a site `w` of `X`
  is the image of the bond `(j, w, σ⁻¹(μ))` of the first -/
  hlb' : ∀ (c' : SequenceIndex.LBond (walkSeq S' n mw hmw' hC')) (w : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC))),
    w ∈ X → BlockFormDirichlet.LayerBump.initialFine (walkSeq S' n mw hmw' hC') c' = τ.map w →
    SequenceIndex.IsLayerBond (walkSeq S n mw hmw hC) (c'.1.1, (walkSeq S n mw hmw hC).ef w, τ.σ.symm c'.1.2.2)

namespace WGrid

variable (G : WGrid)

/-- The first walk sequence. -/
abbrev T : SeqDom := walkSeq G.S G.n G.mw G.hmw G.hC

instance instWide : Fact (G.S.IsWide G.ΩD) := ⟨G.hWd⟩

instance instWide' : Fact (G.S'.IsWide G.ΩD') := ⟨G.hWd'⟩

instance instWideT : Fact ((walkSeq G.S G.n G.mw G.hmw G.hC).IsWide G.ΩD) := ⟨isWide_oldSeq G.n G.hWd⟩

instance instWideT' : Fact ((walkSeq G.S' G.n G.mw G.hmw' G.hC').IsWide G.ΩD') := ⟨isWide_oldSeq G.n G.hWd'⟩

/-- The second walk sequence. -/
abbrev T' : SeqDom := walkSeq G.S' G.n G.mw G.hmw' G.hC'

/-- The Dirichlet domains are wide in the walk sequences, as sets of fine sites. -/
theorem wideDom : SFBounds.WideDom G.T (G.T.ef ⁻¹' G.ΩD) :=
  WalkLocal.retainedFluctuation_wideDom_of_isWide (isWide_oldSeq G.n G.hWd)

theorem wideDom' : SFBounds.WideDom G.T' (G.T'.ef ⁻¹' G.ΩD') :=
  WalkLocal.retainedFluctuation_wideDom_of_isWide (isWide_oldSeq G.n G.hWd')

/-- The image of a cube. -/
abbrev cm (q : Cube G.T G.hM G.hR) : Cube G.T' G.hM' G.hR' := G.τ.cubeMap (hM' := G.hM') (hR' := G.hR') G.hk q

/-- **What a cube of the walk needs at a pair of configurations.** -/
def CubeOK {N : ℕ} (U : Config N (SequenceAverages.N0 G.T)) (U' : Config N (SequenceAverages.N0 G.T'))
    (q : Cube G.T G.hM G.hR) : Prop :=
  (toDomainsDirichlet _ G.hM G.hR G.hD).InD q ∧ (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD (G.cm q) ∧
    (q.1 : ℕ) ≤ G.n ∧ refSite (N := SequenceAverages.N0 G.T) G.S.L G.mw q.1 q.2 ∈ G.X ∧
    ciSite (T := G.T) (hM := G.hM) (hR := G.hR) q ∈ G.X ∧
    (∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (G.ρB q.1 : ℤ)) →
      ofs (ciSite (T := G.T) (hM := G.hM) (hR := G.hR) q) w ∈ G.X ∧
        G.τ.CorrAt U U' (ofs (ciSite (T := G.T) (hM := G.hM) (hR := G.hR) q) w))

end WGrid

namespace WGrid

variable (G : WGrid)

/-- The ball of `G'_□` maps onto that of the image cube, for a cube with `CubeOK`. -/
lemma ball_map {N : ℕ} {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (hj : (q.1 : ℕ) ≤ G.T.k) :
    ballC q ((cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 hj (cubeC G.hM G.hR (q := q))).ρ 0) ⊆ G.X ∧
      (∀ x ∈ ballC q ((cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 hj (cubeC G.hM G.hR (q := q))).ρ 0),
        G.τ.map x ∈ ballC (hM := G.hM') (hR := G.hR') (G.cm q)
          ((cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 hj (cubeC G.hM G.hR (q := q))).ρ 0)) ∧
      ∀ y ∈ ballC (hM := G.hM') (hR := G.hR') (G.cm q)
          ((cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 hj (cubeC G.hM G.hR (q := q))).ρ 0),
        ∃ x ∈ ballC q ((cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 hj (cubeC G.hM G.hR (q := q))).ρ 0),
          G.τ.map x = y := by
  obtain ⟨-, -, hqn, href, hci, hbig⟩ := hq
  have := G.hρB _ hqn
  have hR0 : (0 : ℤ) ≤ (G.R q.1 : ℤ) := by positivity
  exact G.τ.ballC_map G.hk G.hL rfl q (by omega) href hci (G.Rd q.1) (G.hRd q hj hqn)
    (fun w hw => (hbig w fun i => (hw i).trans (by omega)).1) (by have := G.hNB _ hqn; omega)

/-- The Dirichlet set of a cube of the first setting: the part in `Ω_D` of a ball. -/
def cb (q : Cube G.T G.hM G.hR) (r : ℝ) : Set (Site (SequenceAverages.N0 G.T)) :=
  G.T.ef ⁻¹' G.ΩD ∩ ballC (T := G.T) (hM := G.hM) (hR := G.hR) q r

/-- The Dirichlet set of a cube of the second setting. -/
def cb' (q : Cube G.T' G.hM' G.hR') (r : ℝ) : Set (Site (SequenceAverages.N0 G.T')) :=
  G.T'.ef ⁻¹' G.ΩD' ∩ ballC (T := G.T') (hM := G.hM') (hR := G.hR') q r

lemma cb_ball {q : Cube G.T G.hM G.hR} {r : ℝ} {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.cb q r) :
    x ∈ ballC (T := G.T) (hM := G.hM) (hR := G.hR) q r := hx.2

/-- The Dirichlet set of `G'_□` maps onto that of the image cube, for a cube with `CubeOK`. -/
lemma cb_map {N : ℕ} {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (hj : (q.1 : ℕ) ≤ G.T.k) :
    G.cb q ((cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 hj (cubeC G.hM G.hR (q := q))).ρ 0) ⊆ G.X ∧
      (∀ x ∈ G.cb q ((cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 hj (cubeC G.hM G.hR (q := q))).ρ 0),
        G.τ.map x ∈ G.cb' (G.cm q) ((cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 hj (cubeC G.hM G.hR (q := q))).ρ 0)) ∧
      ∀ y ∈ G.cb' (G.cm q) ((cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 hj (cubeC G.hM G.hR (q := q))).ρ 0),
        ∃ x ∈ G.cb q ((cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 hj (cubeC G.hM G.hR (q := q))).ρ 0),
          G.τ.map x = y :=
  G.τ.clip_map (G.ball_map hq hj) G.hDcorr

/-- **The local operators of a cube with `CubeOK` and of its image agree at the sites of the ball and their
images** on the functions supported in the ball and their transports. -/
theorem cube_pt {N : ℕ} {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (hj : (q.1 : ℕ) ≤ G.T.k) (hj' : (q.1 : ℕ) ≤ G.T'.k)
    {x : Site (SequenceAverages.N0 G.T)} {Ω : Set (Site (SequenceAverages.N0 G.T))}
    (hx : x ∈ ballC q ((cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 hj (cubeC G.hM G.hR (q := q))).ρ 0))
    (v : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    DeltaS ((cubeSpec G.T' G.e G.m' 0 G.hme G.heM' q.1 hj' (cubeC G.hM' G.hR' (q := G.cm q))).toSeqDom).toDomSeq U'
        (SFBounds.Wf (cubeSpec G.T' G.e G.m' 0 G.hme G.heM' q.1 hj' (cubeC G.hM' G.hR' (q := G.cm q))).toSeqDom U')
        (G.τ.transportL Ω
          (piD Ω v))
        (G.τ.map x) =
      DeltaS ((cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 hj (cubeC G.hM G.hR (q := q))).toSeqDom).toDomSeq U
        (SFBounds.Wf (cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 hj (cubeC G.hM G.hR (q := q))).toSeqDom U)
        (piD Ω v) x := by
  have hB := G.ball_map hq hj
  obtain ⟨hInD, -, hqn, href, hci, hbig⟩ := hq
  have hxX := hB.1 hx
  have hjk : (q.1 : ℕ) + 1 ≤ G.T.k := by have := G.hjk; show (q.1 : ℕ) + 1 ≤ G.S.k; omega
  have hsc := cubeSpec_sc_map (hM' := G.hM') (hR' := G.hR') G.τ G.hk G.hL rfl G.hme G.heM G.heM' q (by omega) hjk hj
    hj' href hci hxX
    (fun i _ _ => G.hcorr x hxX i)
    (fun i hi => cubeSpec_small_rho G.hme G.heM hj _ (G.hsmall q hj hqn) i hi)
    (fun i hi => cubeSpec_small_rho G.hme G.heM hj _ (G.hsmall' q hj hqn) i hi)
    (fun i hi μ => cubeSpec_small_off G.hme G.heM q hj (G.hsmall q hj hqn) hx i hi μ)
    (fun i hi μ => cubeSpec_small_off G.hme G.heM q hj (G.hsmall' q hj hqn) hx i hi μ)
  have hscj : ((cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 hj (cubeC G.hM G.hR (q := q))).toSeqDom).toDomSeq.sc x ≤
      (q.1 : ℕ) + 1 := localSc_le _ x
  have hox : ∀ μ, |(x μ - ciSite q μ).valMinAbs| ≤ (G.Rd q.1 : ℤ) := fun μ =>
    abs_vma_le_of_dist q hx (G.hRd q hj hqn) μ
  have := G.hρB _ hqn
  have hR0 : (0 : ℤ) ≤ (G.R q.1 : ℤ) := by positivity
  refine local_DeltaS_pt G.τ G.hk G.hL _ _ U U' _ v hxX hsc (by show _ ≤ G.mw + G.n + 1; omega) (G.R q.1)
    (cubeSpec_sc_le G.hD G.hme G.heM hInD hj)
    (fun w hw => ?_) (G.hRR _ hqn _ (by omega)) (by have := G.hNB _ hqn; omega) (by have := G.hNB' _ hqn; omega)
  have e : ofs x w = ofs (ciSite q) ((fun μ => (x μ - ciSite q μ).valMinAbs) + w) := by
    conv_lhs => rw [ofs_vma (ciSite q) x]
    rw [ofs_ofs]
  rw [e]
  refine hbig _ fun i => ?_
  rw [Pi.add_apply]
  have := hox i
  have := hw i
  exact (abs_add_le _ _).trans (by omega)

end WGrid

namespace WGrid

variable (G : WGrid)

lemma hjT {N : ℕ} {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) : (q.1 : ℕ) ≤ G.T.k := by
  have := hq.2.2.1; have := G.hn; show (q.1 : ℕ) ≤ G.S.k; omega

lemma hjT' {N : ℕ} {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) : (q.1 : ℕ) ≤ G.T'.k := by
  have := hq.2.2.1; have := G.hn'; show (q.1 : ℕ) ≤ G.S'.k; omega

/-- **The compressed kernel of the image cube is invertible.** -/
theorem hK' {N : ℕ} {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (hK : IsUnit (ckern (piD (G.cb q ((cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq)
        (cubeC G.hM G.hR (q := q))).ρ 0)))
      (DeltaS ((cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq) (cubeC G.hM G.hR (q := q))).toSeqDom).toDomSeq U
        (SFBounds.Wf (cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq) (cubeC G.hM G.hR (q := q))).toSeqDom U)))) :
    IsUnit (ckern (piD (G.cb' (G.cm q)
        ((cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq) (cubeC G.hM G.hR (q := q))).ρ 0)))
      (DeltaS ((cubeSpec G.T' G.e G.m' 0 G.hme G.heM' q.1 (G.hjT' hq)
          (cubeC G.hM' G.hR' (q := G.cm q))).toSeqDom).toDomSeq U'
        (SFBounds.Wf (cubeSpec G.T' G.e G.m' 0 G.hme G.heM' q.1 (G.hjT' hq)
          (cubeC G.hM' G.hR' (q := G.cm q))).toSeqDom U'))) := by
  obtain ⟨hBX, hBmap, hB'⟩ := G.cb_map hq (G.hjT hq)
  exact G.τ.ckern_isUnit_map hBX hBmap hB' (fun x hx v => G.cube_pt hq (G.hjT hq) (G.hjT' hq) (G.cb_ball hx) v) hK

/-- The Dirichlet set and the operator of `G'_□` of a cube with `CubeOK`, and of its image. -/
lemma dir_op_eq {N : ℕ} {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) :
    scalarCubeDir G.hM G.hR G.hme G.heM G.hD q =
        G.cb q ((cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq) (cubeC G.hM G.hR (q := q))).ρ 0) ∧
      scalarCubeOp G.hM G.hR G.hme G.heM G.hD U q =
        DeltaS ((cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq) (cubeC G.hM G.hR (q := q))).toSeqDom).toDomSeq U
          (SFBounds.Wf (cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq) (cubeC G.hM G.hR (q := q))).toSeqDom U) ∧
      scalarCubeDir G.hM' G.hR' G.hme G.heM' G.hD' (G.cm q) = G.cb' (G.cm q)
        ((cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq) (cubeC G.hM G.hR (q := q))).ρ 0) ∧
      scalarCubeOp G.hM' G.hR' G.hme G.heM' G.hD' U' (G.cm q) =
        DeltaS ((cubeSpec G.T' G.e G.m' 0 G.hme G.heM' q.1 (G.hjT' hq)
            (cubeC G.hM' G.hR' (q := G.cm q))).toSeqDom).toDomSeq U'
          (SFBounds.Wf (cubeSpec G.T' G.e G.m' 0 G.hme G.heM' q.1 (G.hjT' hq)
            (cubeC G.hM' G.hR' (q := G.cm q))).toSeqDom U') := by
  have hρ' : (cubeSpec G.T' G.e G.m' 0 G.hme G.heM' q.1 (G.hjT' hq) (cubeC G.hM' G.hR' (q := G.cm q))).ρ 0 =
      (cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq) (cubeC G.hM G.hR (q := q))).ρ 0 := by
    have := cubeSpec_rhoI (T := G.T) (T' := G.T') G.hk G.hL rfl G.hme G.heM G.heM' (G.hjT hq) (G.hjT' hq)
      (cubeC G.hM G.hR (q := q)) (cubeC G.hM' G.hR' (q := G.cm q)) (r := 0) 0
    simpa [rhoI] using this
  refine ⟨scalarCubeDir_eq G.hme G.heM G.hD q hq.1 _, scalarCubeOp_eq G.hme G.heM G.hD U q hq.1 _, ?_,
    scalarCubeOp_eq G.hme G.heM' G.hD' U' (G.cm q) hq.2.1 (G.hjT' hq)⟩
  rw [← hρ']
  exact scalarCubeDir_eq G.hme G.heM' G.hD' (G.cm q) hq.2.1 (G.hjT' hq)

/-- The compressed kernels of a cube with `CubeOK` and of its image are invertible together. -/
lemma hK_iff {N : ℕ} {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) :
    IsUnit (ckern (piD (G.cb' (G.cm q)
        ((cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq) (cubeC G.hM G.hR (q := q))).ρ 0)))
      (DeltaS ((cubeSpec G.T' G.e G.m' 0 G.hme G.heM' q.1 (G.hjT' hq)
          (cubeC G.hM' G.hR' (q := G.cm q))).toSeqDom).toDomSeq U'
        (SFBounds.Wf (cubeSpec G.T' G.e G.m' 0 G.hme G.heM' q.1 (G.hjT' hq)
          (cubeC G.hM' G.hR' (q := G.cm q))).toSeqDom U'))) →
    IsUnit (ckern (piD (G.cb q ((cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq)
        (cubeC G.hM G.hR (q := q))).ρ 0)))
      (DeltaS ((cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq) (cubeC G.hM G.hR (q := q))).toSeqDom).toDomSeq U
        (SFBounds.Wf (cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq) (cubeC G.hM G.hR (q := q))).toSeqDom U))) :=
  fun h => by
    obtain ⟨hBX, hBmap, hB'⟩ := G.cb_map hq (G.hjT hq)
    exact G.τ.ckern_isUnit_map_rev hBX hBmap hB' (fun x hx v => G.cube_pt hq (G.hjT hq) (G.hjT' hq) (G.cb_ball hx) v) h

/-- **The set of the grid map lies in the region of the step** `𝒪 = Ω_{n+1}` (the setting of `lem:walk-locality`). -/
def InRegion : Prop := ∀ x ∈ G.X, G.S.ef x ∈ G.S.Ω (G.n + 1)

/-- **The factor `h G h` of a cube with `CubeOK`.** -/
theorem F {N : ℕ} [NeZero N] {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (v : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    hCDir (N := N) _ G.hM' G.hR' G.hD' (G.cm q)
        (cinv (piD (scalarCubeDir G.hM' G.hR' G.hme G.heM' G.hD' (G.cm q)))
          (scalarCubeOp G.hM' G.hR' G.hme G.heM' G.hD' U' (G.cm q))
          (hCDir (N := N) _ G.hM' G.hR' G.hD' (G.cm q) (G.τ.transportL G.X v))) =
      G.τ.transportL G.X (hCDir (N := N) _ G.hM G.hR G.hD q
        (cinv (piD (scalarCubeDir G.hM G.hR G.hme G.heM G.hD q)) (scalarCubeOp G.hM G.hR G.hme G.heM G.hD U q)
          (hCDir (N := N) _ G.hM G.hR G.hD q v))) := by
  by_cases hK : IsUnit (ckern (piD (G.cb q ((cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq)
        (cubeC G.hM G.hR (q := q))).ρ 0)))
      (DeltaS ((cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq) (cubeC G.hM G.hR (q := q))).toSeqDom).toDomSeq U
        (SFBounds.Wf (cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq) (cubeC G.hM G.hR (q := q))).toSeqDom U)))
  · obtain ⟨h1, h2, hqn, href, hci, hbig⟩ := hq
    have hq : G.CubeOK U U' q := ⟨h1, h2, hqn, href, hci, hbig⟩
    exact scalarF_transport G.S G.S' G.hn G.hn' G.hk G.hL G.mw G.hmw G.hmw' G.hC G.hC' G.hR4 G.hR4' G.hD G.hD'
      G.τ G.hcorr G.hDcorr G.hsm G.hsm' G.hme G.heM U U' q h1 h2 hqn G.hjk href hci (G.ρB q.1) (G.Rd q.1) (G.R q.1) hbig
      (G.hρB _ hqn) (G.hpu q h1 hqn fun w hw => (hbig w hw).1) (G.hNB _ hqn) (G.hNB' _ hqn) (G.hjT hq) (G.hjT' hq) (G.hsmall q _ hqn) (G.hsmall' q _ hqn)
      (G.hRd q _ hqn) (fun j' hj => G.hRR _ hqn j' hj) hK (G.hK' hq hK) v
  · obtain ⟨e1, e2, e3, e4⟩ := G.dir_op_eq hq
    have z := (congrArg₂ cinv (congrArg piD e1) e2).trans (cinv_of_not_isUnit hK)
    have z' := (congrArg₂ cinv (congrArg piD e3) e4).trans (cinv_of_not_isUnit (fun h => hK (G.hK_iff hq h)))
    rw [z, z']
    simp only [LinearMap.zero_apply, map_zero]

/-- **The factor `h G K'(h) P_D` of a cube with `CubeOK`.** -/
theorem E {N : ℕ} [NeZero N] {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (v : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    scalarDirichletTransposeFactor G.hM' G.hR' G.hme G.heM' G.hD' U' (G.cm q) (G.τ.transportL G.X v) =
      G.τ.transportL G.X (scalarDirichletTransposeFactor G.hM G.hR G.hme G.heM G.hD U q v) := by
  by_cases hK : IsUnit (ckern (piD (G.cb q ((cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq)
        (cubeC G.hM G.hR (q := q))).ρ 0)))
      (DeltaS ((cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq) (cubeC G.hM G.hR (q := q))).toSeqDom).toDomSeq U
        (SFBounds.Wf (cubeSpec G.T G.e G.m' 0 G.hme G.heM q.1 (G.hjT hq) (cubeC G.hM G.hR (q := q))).toSeqDom U)))
  · obtain ⟨h1, h2, hqn, href, hci, hbig⟩ := hq
    have hq : G.CubeOK U U' q := ⟨h1, h2, hqn, href, hci, hbig⟩
    exact scalarE_transport G.S G.S' G.hn G.hn' G.hk G.hL G.mw G.hmw G.hmw' G.hC G.hC' G.hR4 G.hR4' G.hD G.hD'
      G.τ G.hcorr G.hDcorr G.hsm G.hsm' G.hme G.heM U U' q h1 h2 hqn G.hjk href hci (G.ρB q.1) (G.Rd q.1) (G.R q.1) hbig
      (G.hρB _ hqn) (G.hpu q h1 hqn fun w hw => (hbig w hw).1) (G.hNB _ hqn) (G.hNB' _ hqn) (G.hjT hq) (G.hjT' hq) (G.hsmall q _ hqn) (G.hsmall' q _ hqn)
      (G.hRd q _ hqn) (fun j' hj => G.hRR _ hqn j' hj) hK (G.hK' hq hK) v
  · obtain ⟨e1, e2, e3, e4⟩ := G.dir_op_eq hq
    unfold scalarDirichletTransposeFactor
    simp only []
    have z := (congrArg₂ cinv (congrArg piD e1) e2).trans (cinv_of_not_isUnit hK)
    have z' := (congrArg₂ cinv (congrArg piD e3) e4).trans (cinv_of_not_isUnit (fun h => hK (G.hK_iff hq h)))
    rw [z, z']
    simp only [mul_zero, zero_mul, LinearMap.zero_apply, map_zero]

end WGrid

namespace WGrid

variable (G : WGrid)

/-- The sites near a cube with `CubeOK` lie in `X`, and the configurations are related on the unit boxes. -/
lemma near_box {N : ℕ} {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) {z : Site (SequenceAverages.N0 G.T)} (hz : z ∈ enl q 0) :
    ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 1) → ofs z w ∈ G.X ∧ G.τ.CorrAt U U' (ofs z w) := by
  obtain ⟨-, -, hqn, -, -, hbig⟩ := hq
  intro w hw
  have hoz := abs_vma_enl_zero q hz
  have e : ofs z w = ofs (ciSite q) ((fun μ => (z μ - ciSite q μ).valMinAbs) + w) := by
    conv_lhs => rw [ofs_vma (ciSite q) z]
    rw [ofs_ofs]
  rw [e]
  refine hbig _ fun i => ?_
  rw [Pi.add_apply]
  have h1 := hoz i
  have h2 := hw i
  have h3 := G.hρB3 _ hqn
  have hP : ((G.T.L ^ (G.T.mM + (q.1 : ℕ)) : ℕ) : ℤ) = ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := rfl
  rw [hP] at h1
  have h4 : (1 : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow _ _ G.S.Lpos
  exact (abs_add_le _ _).trans (by omega)

/-- **The terms `fac·G'^T_ω𝒟'` of the walks under a grid map**: for a walk whose cubes have `CubeOK`, the transport
on `X` carries the term of the walk to that of the image walk. -/
theorem supT_term {N : ℕ} [NeZero N] (U : Config N (SequenceAverages.N0 G.T))
    (U' : Config N (SequenceAverages.N0 G.T')) (𝒟' : Option (Bool × Fin 4)) (q : Cube G.T G.hM G.hR)
    (l : List (Cube G.T G.hM G.hR)) (hc : ∀ c ∈ q :: l, G.CubeOK U U' c)
    (v : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    (supFac G.T' (permSel G.τ.σ 𝒟') • (scalarDirichletWalkTLinear G.hM' G.hR' G.hme G.heM' G.hD' U' (G.cm q) (l.map G.cm) *
        diffSel U' (permSel G.τ.σ 𝒟'))) (G.τ.transportL G.X v) =
      G.τ.transportL G.X ((supFac G.T 𝒟' • (scalarDirichletWalkTLinear G.hM G.hR G.hme G.heM G.hD U q l *
        diffSel U 𝒟')) v) := by
  have hq := hc q List.mem_cons_self
  have hsf : supFac G.T' (permSel G.τ.σ 𝒟') = supFac G.T 𝒟' := by
    have he : eta G.T'.L G.T'.k = eta G.T.L G.T.k := by
      show eta G.S'.L G.S'.k = eta G.S.L G.S.k
      rw [G.hL, G.hk]
    unfold supFac SequenceAverages.a0 permSel
    rw [he]
    cases 𝒟' <;> rfl
  simp only [LinearMap.smul_apply, mul_apply_eq_comp]
  rw [hsf, map_smul]
  congr 1
  -- the difference is read through the cut-off of the first cube
  have hd : hCDir (N := N) _ G.hM' G.hR' G.hD' (G.cm q) (diffSel U' (permSel G.τ.σ 𝒟') (G.τ.transportL G.X v)) =
      hCDir (N := N) _ G.hM' G.hR' G.hD' (G.cm q) (G.τ.transportL G.X (diffSel U 𝒟' v)) := by
    funext y
    change ((hWDir _ G.hM' G.hR' G.hD' (G.cm q) y : ℝ) : ℂ) • diffSel U' (permSel G.τ.σ 𝒟') (G.τ.transportL G.X v) y =
      ((hWDir _ G.hM' G.hR' G.hD' (G.cm q) y : ℝ) : ℂ) • G.τ.transportL G.X (diffSel U 𝒟' v) y
    by_cases h0 : hWDir _ G.hM' G.hR' G.hD' (G.cm q) y = 0
    · rw [h0, Complex.ofReal_zero, zero_smul, zero_smul]
    · congr 1
      have hqn := hq.2.2.1
      have hT : SequenceAverages.N0 G.T = SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC) := rfl
      have hT' : SequenceAverages.N0 G.T' = SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC') := rfl
      have hsub : enl q 0 ⊆ G.X := fun z hz => by
        have := (G.near_box hq hz 0 (fun i => by simp)).1
        rwa [ofs_zero] at this
      have hy : y ∈ enl (G.cm q) 0 := hWDir_ne_enl G.hD' (G.cm q) h0
      have hsm4 : 4 * (0 + 1) * G.T.L ^ (G.T.mM + (q.1 : ℕ)) ≤ SequenceAverages.N0 G.T := by
        have := G.hsm
        show 4 * (0 + 1) * G.S.L ^ (G.mw + (q.1 : ℕ)) ≤ _
        have : G.S.L ^ (G.mw + (q.1 : ℕ)) ≤ G.S.L ^ (G.mw + G.n) := Nat.pow_le_pow_right G.S.Lpos (by omega)
        omega
      obtain ⟨z, hz, rfl⟩ := G.τ.enl_image G.hk G.hL rfl q (by omega) 0 hsub hsm4 hy
      have hzX := hsub hz
      rw [G.τ.transportL_map_mem _ hzX hzX]
      have hb := G.near_box hq hz
      have hN := G.hNB _ hqn
      have hN' := G.hNB' _ hqn
      have hρ3 := G.hρB3 _ hqn
      have hL1 : (1 : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow _ _ G.S.Lpos
      refine diffSel_agreeP (G.τ.agreeP_of_box hzX hb (by push_cast; omega) (by push_cast; omega))
        (fun w hw => ?_) 𝒟'
      have hTz : (SequenceAverages.N0 G.T : ℤ) = (SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC) : ℤ) := by
        rw [hT]
      have hTz' : (SequenceAverages.N0 G.T' : ℤ) =
          (SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC') : ℤ) := by rw [hT']
      have hs : ∀ i, 2 * |w i| < (SequenceAverages.N0 G.T : ℤ) := fun i => by have := hw i; omega
      have hs' : ∀ i, 2 * |w i| < (SequenceAverages.N0 G.T' : ℤ) := fun i => by have := hw i; omega
      rw [← G.τ.map_ofs hzX (hb w hw).1 hs hs']
      exact G.τ.transportL_map_mem v (hb w hw).1 (hb w hw).1
  rw [walkTLinear_congr G.hme G.heM' G.hD' U' (G.cm q) (l.map G.cm) hd]
  exact walkTLinear_transport G.hme G.heM G.heM' G.hD G.hD' (G.τ.transportL G.X) U U' G.cm q l
    (G.F hq) (fun c hc' w => G.E (hc c (List.mem_cons_of_mem q hc')) w) (diffSel U 𝒟' v)

end WGrid

end GridMaps
end CoreLean
