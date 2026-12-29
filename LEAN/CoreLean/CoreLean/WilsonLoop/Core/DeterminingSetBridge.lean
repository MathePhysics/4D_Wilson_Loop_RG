module

public import CoreLean.RetainedAdmissibleIdentity
public import CoreLean.RetainedAxialRepresentative
public import CoreLean.WilsonLoop.Core.LayerBondBridge
public import CoreLean.WilsonLoop.Core.MinimalOrbit
public import CoreLean.WilsonLoop.Core.SupportedGaugeBridge

/-!
# The determining set and `𝒢_𝐁` in upstream's terms — `FixesDetermining`

The determining set `𝐁 = ⨆_{j ≤ k} Γ_j` of a sequence of domains (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:regular-fields`) and the group `𝒢_𝐁` of
the gauge transformations equal to `1` on it have two formalisations: ours,
`CoreLean.WilsonLoop.DomainSeq.detGauges` (`u = 1` at the centres of the cubes of `Γ_j`, read on
the lattices `T^{(j)}` of `S.cellNum j` points per side), and upstream's
`CoreLean.RetainedAxialRepresentative.FixesDetermining` (`u = 1` at the fine site
`SFCov.ups j (crd j y)` of every point `(j, y)` of `SeqDom.detSet`, a point `y` of the torus).
This file identifies them for the sequence `D.toSeqDom` (`Core/SeqDomBridge.lean`), and with them
the orbits of `𝒢_𝐁` on the fields on a set `W` with upstream's orbits of supported configurations
(`CoreLean.RetainedVariational.gaugeSupportedConfig` by transformations fixing the determining
set), which is the form of the orbits in upstream's `thm:minimiser` on a support
(`CoreLean.RetainedVariational.RetainedSupportedMinimalOrbitAt`,
`CoreLean.RetainedVariational.RetainedSupportedOrbitComparisonAt`).

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.ups_crd_emb_centre`: the fine site of upstream's point of
  `T^{(j)}` at the centre of a cube of `T^{(j)}` is that centre.
* `CoreLean.WilsonLoop.DomainSeq.mem_detSet_iff`: `(j, y)` is a point of upstream's determining
  set if and only if the cube of `T^{(j)}` centred at `y` lies in the layer `Γ_j`.
* `CoreLean.WilsonLoop.DomainSeq.fixesDetermining_iff`: upstream's `FixesDetermining` says that
  `u = 1` at the centres of the cubes of the layers.
* `CoreLean.WilsonLoop.DomainSeq.fixesDetermining_iff_mem_detGauges`: for a gauge transformation
  of the fine sites, `FixesDetermining` is membership in `𝒢_𝐁`.
* `CoreLean.WilsonLoop.DomainSeq.mem_orbit_detGauges_iff_toSupported`: `U'` lies in the orbit of
  `U` under `𝒢_𝐁` if and only if the supported configuration of `U'` is upstream's gauge
  transform of that of `U` by a transformation with values in `G` fixing the determining set.

## Implementation notes

The fine site of a point `y` of the torus in upstream's lattice is `SFCov.ups j (crd j y)` for
a point of `T^{(j)}`: `crd j y` is its site on the lattice of the scale `j`, and `SFCov.ups j`
the site of the fine lattice at the same point (`CoreLean.RetainedGauge.levelPoint_ups`).  Both
determining sets read the domains `Ω_j` only, so the identification holds for every block size,
in particular for a reblocked sequence (`CoreLean.WilsonLoop.DomainSeq.detGauges_reblock`).

## References

* Core, `def:regular-fields`, `eq:layers`, `thm:minimiser`(ii), `thm:support`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

open Lattices SequenceAverages SequenceIndex RetainedAxialRepresentative RetainedVariational

namespace WilsonLoop

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R)

/-- **The fine site of the centre of a cube of `T^{(j)}`**: upstream's fine site
`SFCov.ups j (crd j y)` of the point `y` of the torus at the centre of a cube of `T^{(j)}` is that
centre, transported to upstream's fine lattice. -/
theorem ups_crd_emb_centre {j : ℕ} (hj : j ≤ S.k) (y : (S.cells j hj).Idx) :
    SFCov.ups (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k j
        (crd D.toSeqDom j (S.emb ((S.cells j hj).centre y))) =
      ((S.cells j hj).centre y).cast D.size_eq_N0 := by
  refine Lattices.emb_injective D.toSeqDom.Lpos (N0_eq _) ?_
  have hT : S.emb ((S.cells j hj).centre y) ∈ D.toSeqDom.TL j :=
    Scales.emb_mem_T_iff.2 (CubeGrid.inLat_centre rfl _)
  refine ((RetainedGauge.levelPoint_ups D.toSeqDom hj _).trans
    (RetainedGauge.levelPoint_crd D.toSeqDom hj hT)).trans ?_
  change _ = D.toSeqDom.ef _
  rw [ef_eq_emb, Site.cast_cast, Site.cast_rfl]

/-- **The points of upstream's determining set** (`SeqDom.detSet`, `eq:layers`): the centre `y`
of a cube of `T^{(j)}`, `j ≤ k`, with its scale `j` is a point of the determining set of
`D.toSeqDom` if and only if the cube lies in the layer `Γ_j` of `D`. -/
theorem mem_detSet_iff {j : ℕ} (hj : j ≤ S.k) (y : (S.cells j hj).Idx) :
    (j, S.emb ((S.cells j hj).centre y)) ∈ D.toSeqDom.detSet ↔ y ∈ D.layer j hj := by
  have hT : S.emb ((S.cells j hj).centre y) ∈ D.toSeqDom.TL j :=
    Scales.emb_mem_T_iff.2 (CubeGrid.inLat_centre rfl _)
  rw [mem_layer, Finset.mem_sdiff, ← emb_mem_toSeqDom_Ω, ← emb_mem_toSeqDom_Ω]
  exact ⟨fun h ↦ ⟨h.2.1.1, h.2.2⟩, fun h ↦ ⟨hj, ⟨h.1, hT⟩, h.2⟩⟩

/-- **`FixesDetermining` in our terms**: a function `u` on upstream's fine sites of `D.toSeqDom`
fixes the determining set (`CoreLean.RetainedAxialRepresentative.FixesDetermining`) if and only
if it equals `1` at the centres of the cubes of the layers `Γ_j`, `j ≤ k`. -/
theorem fixesDetermining_iff (u : Site (SequenceAverages.N0 D.toSeqDom) → GLN) :
    FixesDetermining D.toSeqDom u ↔
      ∀ i (hi : i ≤ S.k), ∀ y ∈ D.layer i hi,
        u (((S.cells i hi).centre y).cast D.size_eq_N0) = 1 := by
  refine ⟨fun h i hi y hy ↦ ?_, fun h ↦ ?_⟩
  · have := h ⟨_, (D.mem_detSet_iff hi y).2 hy⟩
    rwa [D.ups_crd_emb_centre hi y] at this
  · rintro ⟨⟨j, z⟩, hj, hz⟩
    obtain ⟨y, hy⟩ : ∃ y : (S.cells j hj).Idx, S.emb ((S.cells j hj).centre y) = z :=
      ⟨_, emb_centre_crd D hj hz.1.2⟩
    change u (SFCov.ups _ _ _ j (crd D.toSeqDom j z)) = 1
    rw [← hy, D.ups_crd_emb_centre hj y]
    have hmem : (j, z) ∈ D.toSeqDom.detSet := ⟨hj, hz⟩
    rw [← hy] at hmem
    exact h j hj y ((D.mem_detSet_iff hj y).1 hmem)

variable {G : GaugeGroup N}

/-- **`𝒢_𝐁` is upstream's `FixesDetermining`**: a gauge transformation `u` of the fine sites,
read on upstream's fine sites of `D.toSeqDom`, fixes the determining set if and only if
`u ∈ 𝒢_𝐁` (Core, `def:regular-fields`). -/
theorem fixesDetermining_iff_mem_detGauges (u : GaugeTransform G.carrier S.size) :
    FixesDetermining D.toSeqDom (Site.castGauge D.size_eq_N0 ⇑u) ↔ u ∈ D.detGauges G := by
  simp only [fixesDetermining_iff, mem_detGauges]
  refine forall₂_congr fun i hi ↦ forall₂_congr fun y _ ↦ ?_
  rw [Site.castGauge_cast]
  exact OneMemClass.coe_eq_one

/-- A function on upstream's fine sites with values in `G` is a gauge transformation of our fine
sites, transported along `S.size = N₀`. -/
def gaugeOfFine (u : Site (SequenceAverages.N0 D.toSeqDom) → GLN) (hu : ∀ x, u x ∈ G.carrier) :
    GaugeTransform G.carrier S.size :=
  GaugeTransform.ofFun fun x ↦ ⟨u (x.cast D.size_eq_N0), hu _⟩

/-- The transformation `gaugeOfFine u` at a fine site `x` is `u` at the site `x` of upstream's
fine lattice. -/
@[simp]
theorem gaugeOfFine_apply (u : Site (SequenceAverages.N0 D.toSeqDom) → GLN)
    (hu : ∀ x, u x ∈ G.carrier) (x : Site S.size) :
    (D.gaugeOfFine u hu x : GLN) = u (x.cast D.size_eq_N0) :=
  rfl

/-- `gaugeOfFine u` read on upstream's fine sites is `u`. -/
theorem coe_gaugeOfFine_cast (u : Site (SequenceAverages.N0 D.toSeqDom) → GLN)
    (hu : ∀ x, u x ∈ G.carrier) (x : Site (SequenceAverages.N0 D.toSeqDom)) :
    (D.gaugeOfFine u hu (x.cast D.size_eq_N0.symm) : GLN) = u x := by
  rw [gaugeOfFine_apply, Site.cast_cast, Site.cast_rfl]

/-- `gaugeOfFine u` transported back to upstream's fine lattice is `u`. -/
@[simp]
theorem castGauge_gaugeOfFine (u : Site (SequenceAverages.N0 D.toSeqDom) → GLN)
    (hu : ∀ x, u x ∈ G.carrier) : Site.castGauge D.size_eq_N0 ⇑(D.gaugeOfFine u hu) = u :=
  funext (D.coe_gaugeOfFine_cast u hu)

/-- A function on upstream's fine sites with values in `G` which fixes the determining set is an
element of `𝒢_𝐁`. -/
theorem gaugeOfFine_mem_detGauges {u : Site (SequenceAverages.N0 D.toSeqDom) → GLN}
    (hu : ∀ x, u x ∈ G.carrier) (hfix : FixesDetermining D.toSeqDom u) :
    D.gaugeOfFine u hu ∈ D.detGauges G := by
  rwa [← fixesDetermining_iff_mem_detGauges, castGauge_gaugeOfFine]

variable {W : Finset (Site S.size)}

/-- **The orbits of `𝒢_𝐁` are upstream's orbits** (Core, `thm:minimiser`(ii) on a support, in
upstream's form `RetainedSupportedMinimalOrbitAt`): a field `U'` on `W` lies in the orbit of `U`
under `𝒢_𝐁` if and only if the supported configuration of `U'` is upstream's gauge transform
(`gaugeSupportedConfig`) of that of `U` by a function with values in `G` which fixes the
determining set of `D.toSeqDom`. -/
theorem mem_orbit_detGauges_iff_toSupported {U U' : SupportField G W} :
    U' ∈ MulAction.orbit (D.detGauges G) U ↔
      ∃ u : Site (SequenceAverages.N0 D.toSeqDom) → GLN, (∀ x, u x ∈ G.carrier) ∧
        FixesDetermining D.toSeqDom u ∧
        U'.toSupported D.toSeqDom D.size_eq_N0 =
          gaugeSupportedConfig D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) u
            (U.toSupported D.toSeqDom D.size_eq_N0) := by
  rw [mem_orbit_detGauges_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, fun x ↦ (u _).2, (D.fixesDetermining_iff_mem_detGauges u).2 hu,
      U.toSupported_gauge D.toSeqDom D.size_eq_N0 u⟩
  · rintro ⟨u, huG, hfix, h⟩
    refine ⟨D.gaugeOfFine u huG, D.gaugeOfFine_mem_detGauges huG hfix,
      SupportField.toSupported_injective D.toSeqDom D.size_eq_N0 ?_⟩
    rw [U.toSupported_gauge D.toSeqDom D.size_eq_N0 (D.gaugeOfFine u huG), h]
    exact congrArg (gaugeSupportedConfig _ _ · _) (D.castGauge_gaugeOfFine u huG).symm

end DomainSeq

end WilsonLoop

end CoreLean
