module

public import CoreLean.WilsonLoop.Core.FamilyGridCovariance
public import CoreLean.WilsonLoop.Core.FamilyPolarisation
public import CoreLean.WilsonLoop.Core.SymmetryAboutSite
public import CoreLean.WilsonLoop.Core.TwoPointMoments
public import CoreLean.WilsonLoop.Core.ZeroCouplingCovariance

/-!
# The covariance of the kernel of a cell — Core `lem:cell-energy`, (Perm)

The step "The kernel of the cell" of the proof of Core `lem:cell-energy`
(`Continuum Limit Drafts/BALABAN_CORE.tex`) takes the coefficients `K(b, b')` of the second
derivative at `0` of `B ↦ ∑_{z ∈ □} 𝐄(Λ, U_j(e^{iB}), z)`.  Its property (Perm) is the invariance of
`K` under the permutations of the coordinates about the centre `c` of the cell.  This file proves it
for `Λ = Q'_c`, the largest ball about `c` in less than half the torus (`Scales.halfRadius`; the
cube `Q_c` of the Core is larger by one site on each side), from the covariance of the sums under
every symmetry `ρ` of the grid which reflects no coordinate: the sum over the points in `ρ S` of the
terms in `ρ Λ` at `U_j(e^{i ρB})` is the sum over the points in `S` of the terms in `Λ` at
`U_j(e^{iB})`, for `B` near `0`.

## Main definitions

* `IsCellTorus` collects the seven hypotheses on the pair space and the torus minimiser.

## Main statements

* `RegularFamily.IsInvariant.eventually_sum_sumIn_torusMovedMinimiser_fieldEquiv`: the covariance of
  the part of the sum at the minimal configurations.
* `HasNearBounds.coeff_imageBond`,
  `RegularFamily.IsInvariant.partialForm_coeff_imageBond`: the covariance of the coefficients.
* `RegularFamily.IsInvariant.isCellKernel_partialKernel`: **the kernel of a cell**, with (Perm).

## Implementation notes

* **Exact, not up to an error.**  The clause (v) of `def:regular-terms` holds for the domains in
  less than half the torus.  The covariance holds exactly for `Λ` in less than half the torus, as
  `Q'_c` is (`Scales.fitsHalfTorus_siteBox`).  For the sum over all the domains of the points of
  `□`, which the Core takes, it holds up to the terms of the large domains.
* **`Q'_c` is centred at the fixed point.**  A permutation of the coordinates about `c` maps the
  ball `Q'_c` about `c` onto itself (`LatticeSymm.image_siteBox`), and `c`, the centre of a cube of
  `π_j`, is a point of `T^{(j)}` (`CubeGrid.centre_cubeOf_centre`).
* **Real fields.**  The covariance (vi) of the terms holds at the real pairs, so the sums are
  compared at real fields.  They determine the coefficients.

## References

* Core `lem:cell-energy`, `def:regular-terms`(v), (vi), `prop:polarisation`(ii),
  `lem:minimal-sums`(iii).
-/

@[expose] public section

open Set Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

open RetainedSmallField Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge
  MultiscaleAverages

variable {N : ℕ}

/-- The pull-back of a gauge transform: `h(U^u) = (hU)^{u ∘ h}`. -/
theorem LatticeSymm.act_gauge {n : ℕ} [NeZero n] (h : LatticeSymm n) (U : Config N n)
    (u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    AverageHolo.act h.bond (U.gauge u) = (AverageHolo.act h.bond U).gauge (u ∘ h.site) := by
  funext μ x
  simp only [AverageHolo.act, Config.val_gauge, h.bond_plus]
  rfl

variable [NeZero N] {G : GaugeGroup N} {C : CubeSystem} {j : ℕ} {hj : j + 1 ≤ C.k}

/-- The permutation of the bonds of upstream's level about a point is that of our lattice. -/
theorem bondPermAbout_levelBondEquiv (S : SeqDom) {hG : G.LieInput} (Q : PairSetting hG S) {j : ℕ}
    (hj : j ≤ S.k) {n : ℕ} (hn : nn (hS S) S.mT S.k j = n) (σ : Equiv.Perm (Fin 4)) (p : Site n)
    (b : Fin 4 × Site n) :
    bondPermAbout S Q hj σ (p.cast hn.symm) (levelBondEquiv S Q hj hn b) =
      levelBondEquiv S Q hj hn ((LatticeSymm.permAbout σ p).imageBond b) := by
  subst hn
  obtain ⟨μ, y⟩ := b
  have := bondPermAbout_zoneBond (Q := Q) (hj := hj) σ p (y - p) μ
  rw [sub_add_cancel] at this
  refine this.trans ?_
  rw [levelBondEquiv_apply, LatticeSymm.imageBond]
  simp [LatticeSymm.permAbout_site]

/-- **The covariance of the coefficients of two parts of the sum** (Core `lem:cell-energy`, the
proof, (P) and (Perm); `prop:polarisation`(ii)): let `F` and `F'` be the parts of the sum of the
terms with the domains `D` and `D'`, as functions of the real fields near `0`, with the coefficients
`T` and `T'`.  If `F'(hB) = F(B)` near `0` for a symmetry `h` which reflects no coordinate, then
`T'(h b, h b') = T(b, b')`.  The real fields determine the coefficients, as `Tr X² ≠ 0` for
`X ∈ 𝔤`, `X ≠ 0`. -/
theorem HasNearBounds.coeff_imageBond {S : SeqDom} {hG : G.LieInput} {Q : PairSetting hG S} {j : ℕ}
    {hj : j ≤ S.k} {c : ZoneChart S Q univ j hj} {E : TermFamily (N := N) S} {r A κ δ : ℝ}
    (hN : HasNearBounds c E r A κ δ) [Nontrivial (GaugeGroup.LieSpace hG)]
    {D D' : Site (nn (hS S) S.mT S.k j) → Finset (Set (Tor (ellT S.L S.mT)))}
    (hD : ∀ y, D y ⊆ polDomains S hj (levelPoint S j y))
    (hD' : ∀ y, D' y ⊆ polDomains S hj (levelPoint S j y)) {n : ℕ} [NeZero n]
    (hn : nn (hS S) S.mT S.k j = n) {F F' : (Fin 4 × Site n → GaugeGroup.LieSpace hG) → ℂ}
    (hF : ∀ᶠ B in 𝓝 0, F B = partialPhi S c E D (zoneField S Q hj hn B))
    (hF' : ∀ᶠ B in 𝓝 0, F' B = partialPhi S c E D' (zoneField S Q hj hn B))
    {h : LatticeSymm n} (hh : ∀ μ, h.sign μ = true)
    (hcov : ∀ᶠ B in 𝓝 0, F' (h.fieldEquiv (GaugeGroup.LieSpace hG) B) = F B)
    {T T' : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ}
    (hT : HasTraceCoefficients (partialForm S c E D) T)
    (hT' : HasTraceCoefficients (partialForm S c E D') T')
    (b b' : Fin 4 × Site n) :
    T' (levelBondEquiv S Q hj hn (h.imageBond b)) (levelBondEquiv S Q hj hn (h.imageBond b')) =
      T (levelBondEquiv S Q hj hn b) (levelBondEquiv S Q hj hn b') := by
  classical
  obtain ⟨X, hX⟩ := exists_ne (0 : GaugeGroup.LieSpace hG)
  have hsingle : ∀ b, h.fieldEquiv (GaugeGroup.LieSpace hG) (Pi.single b X) =
      Pi.single (h.imageBond b) X := fun b ↦ by
    rw [LatticeSymm.fieldEquiv, permField_single, LatticeSymm.bondPerm_apply,
      LatticeSymm.bondSign_imageBond, LatticeSymm.dirSign_of_sign _ (hh _), Units.val_one, one_smul]
  have hpol : polarisation F' (h.fieldEquiv _ (Pi.single b X)) (h.fieldEquiv _ (Pi.single b' X)) =
      polarisation F (Pi.single b X) (Pi.single b' X) := by
    rw [← polarisation_comp_continuousLinearEquiv]
    exact congrArg (fun p ↦ p (Pi.single b X) (Pi.single b' X)) (polarisation_congr hcov)
  rw [hsingle, hsingle, hN.polarisation_single_eq hD' hn hF' hT',
    hN.polarisation_single_eq hD hn hF hT] at hpol
  refine mul_right_cancel₀ ?_ hpol
  rw [Complex.ofReal_ne_zero]
  exact mul_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne N)) (inner_self_ne_zero.2 hX)

/-- The torus hypotheses for the kernel of a cell (Core `lem:cell-energy`, (P) and (Perm)).
The pair space uses the given derived constants, and the minimiser fits the torus sequence
at the level of the cell. -/
structure IsCellTorus [CompactSpace G.carrier] (P : PairSpaceParams N C G)
    (P₀ : DerivedConstants P.setting.hG C.L) {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L)
    (hr : G.IsLogRadius r) {e : ℕ} (he : e ≤ C.mT) (R : ℕ) [NeZero R] (hj : j + 1 ≤ C.k) :
    Prop where
  good : P₀.Good
  same : P.setting.consts.SameNumbers P₀
  le_L : 28 ≤ C.L
  orbit : K.IsMinimalOrbit hr P.setting.hG
  fits : K.Fits (DomainSeq.torus C.toScales e he R (j + 1) hj)
  le_R : 27 ≤ R
  le_pow : C.L ≤ C.L ^ e

namespace RegularFamily.IsInvariant

variable [CompactSpace G.carrier] [ConnectedSpace G.carrier] {P : PairSpaceParams N C G}
  {P₀ : DerivedConstants P.setting.hG C.L} {r : ℝ} {hr : G.IsLogRadius r} {L : ℕ}
  {K : MinimiserConstants G r L} {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R]
  {E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)}
  {𝔘 : PairSets N (C.pi (j + 1) hj)}
  {k : LatticeSymm (C.pi (j + 1) hj).num}

omit [ConnectedSpace G.carrier] in
/-- **The covariance of a part of the sum at the minimal configurations** (Core `lem:cell-energy`,
the proof, (P) and (Perm)): for a family of the scale `j + 1` which is invariant on sets of pairs
which contain the small fields, a symmetry `k` of the grid `π_{j+1}` which reflects no coordinate,
`ρ` its lift to the torus and `h` the symmetry of `T^{(j+1)}` with the same lift, a set `Λ` in less
than half the torus and any set `S`, `∑_{z ∈ ρS} 𝐄(ρΛ, U_{j+1}(e^{ihB}), z) = ∑_{z ∈ S} 𝐄(Λ,
U_{j+1}(e^{iB}), z)` for the real fields `B` near `0`.

`U_{j+1}(e^{ihB})` is a gauge transform of `ρ⁻¹ U_{j+1}(e^{iB})` (`torusMovedMinimiser_latticeSymm`,
Core `lem:minimal-sums`(iii)), and both are gauge transforms of images of the small configuration of
a chart, whose pairs lie in the sets (`HasSmallFields.eventually_act_zoneE_zoneField_mem`). -/
theorem eventually_sum_sumIn_torusMovedMinimiser_fieldEquiv
    (h𝕋 : IsCellTorus P P₀ K hr he R hj) (hE : E.IsInvariant G 𝔘)
    (h𝔘 : HasSmallFields P.setting.hG (C.spacing 0 : ℂ) 𝔘) (hk : ∀ μ, k.sign μ = true)
    {Λ : Finset (Site C.size)} (hΛ : FitsHalfTorus Λ)
    (S : Finset (Site C.size)) :
    ∀ᶠ B in 𝓝 (0 : Fin 4 × Site (C.cellNum (j + 1)) → GaugeGroup.LieSpace P.setting.hG),
      ∑ z ∈ (C.cells (j + 1) hj).pointsIn (S.image ((C.pi (j + 1) hj).liftSymm k).site),
        E.sumIn (C.spacing 0 : ℂ) P.setting.hG (Λ.image ((C.pi (j + 1) hj).liftSymm k).site)
          (torusMovedMinimiser hr P.setting.hG C.toScales e he R K.a₀v K.a₁v j hj
            ((CubeGrid.refineSymm (C.cells (j + 1) hj) (C.pi (j + 1) hj) k).fieldEquiv
              (GaugeGroup.LieSpace P.setting.hG) B)) z =
      ∑ z ∈ (C.cells (j + 1) hj).pointsIn S, E.sumIn (C.spacing 0 : ℂ) P.setting.hG Λ
        (torusMovedMinimiser hr P.setting.hG C.toScales e he R K.a₀v K.a₁v j hj B) z := by
  classical
  have hd := C.cells_side_dvd_pi hj
  set h := CubeGrid.refineSymm (C.cells (j + 1) hj) (C.pi (j + 1) hj) k with hh
  have hlift : (C.cells (j + 1) hj).liftSymm h = (C.pi (j + 1) hj).liftSymm k :=
    CubeGrid.liftSymm_refineSymm k hd
  obtain ⟨c⟩ := zone_chart_univ P.setting.hG G.isClosed_mats C.seqDom P₀ h𝕋.good C.seqDom
    P.setting.pair rfl h𝕋.same P.setting.layer_ϱb.ge
    (P.setting.pair.two_mul_mul_pow_mc_le (by rw [C.seqDom_L]; exact le_trans (by decide) h𝕋.le_L))
    (Nat.succ_pos j) hj
  filter_upwards [eventually_torusMovedMinimiser_eq_gauge_cast_zoneE
      h𝕋.good h𝕋.same h𝕋.le_L h𝕋.orbit h𝕋.fits h𝕋.le_R h𝕋.le_pow c,
    h𝔘.eventually_act_zoneE_zoneField_mem c 1,
    h𝔘.eventually_act_zoneE_zoneField_mem c ((C.pi (j + 1) hj).liftSymm (.coordPerm k.perm)),
    h𝔘.eventually_act_zoneE_zoneField_mem c ((C.pi (j + 1) hj).liftSymm k)] with B hU h₁ h₂ h₃
  simp only [inv_one, LatticeSymm.act_one] at h₁
  -- the minimal configuration is a gauge transform of the small one
  obtain ⟨w, hw, hU⟩ := hU
  set V := (zoneE c (dataL P.setting.hG _ (zoneField C.seqDom P.setting.pair hj
    (C.toScales.cellNum_eq_nn hj).symm B))).cast C.size_eq_N0.symm
  have hV : LatticeKappa.IsGField G V := isGField_of_eq_gauge hw hU
    (GField.isGField_toConfig _)
  -- and so is the minimal configuration of the image of the field
  obtain ⟨u, -, hu⟩ := torusMovedMinimiser_latticeSymm h𝕋.fits.two_mul_L_le
    (h𝕋.orbit.minimalOrbit_univ h𝕋.fits)
    K.a₁v_pos.le h B
  have hu' : torusMovedMinimiser hr P.setting.hG C.toScales e he R K.a₀v K.a₁v j hj
      (h.fieldEquiv (GaugeGroup.LieSpace P.setting.hG) B) =
        (AverageHolo.act ((C.pi (j + 1) hj).liftSymm k)⁻¹.bond V).gauge
          fun x ↦ u x * w (((C.pi (j + 1) hj).liftSymm k)⁻¹.site x) := by
    refine hu.trans ?_
    rw [hU, hlift, LatticeSymm.act_gauge, Config.gauge_gauge]
    rfl
  rw [hu', hU]
  have hpt : (C.cells (j + 1) hj).pointsIn (S.image ((C.pi (j + 1) hj).liftSymm k).site) =
      ((C.cells (j + 1) hj).pointsIn S).image h.site := by
    ext z
    rw [CubeGrid.mem_pointsIn, LatticeSymm.mem_image_site, LatticeSymm.mem_image_site,
      CubeGrid.mem_pointsIn, ← LatticeSymm.site_inv, ← LatticeSymm.site_inv, CubeGrid.centre_site,
      CubeGrid.liftSymm_inv, hlift]
  rw [hpt, Finset.sum_image fun _ _ _ _ hz ↦ h.site_injective hz]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [hE.sumIn_gauge (by simp) _ (AverageHolo.act_isGField hV _) h₃
      fun x ↦ G.carrier.mul_mem (u x).2 (hw _), hE.sumIn_gauge (by simp) _ hV h₁ hw]
  exact hE.sumIn_act hd (by simp) _ hk hV h₁ h₂ h₃ hΛ (by rw [CubeGrid.centre_site, hlift])

/-! ### The coefficients -/

/-- **The covariance of the coefficients** (Core `lem:cell-energy`, the proof, (P) and (Perm);
`prop:polarisation`(ii)): if `K` and `K'` are the coefficients of the parts of the sum with the
domains in `Λ` and in `ρΛ` and the points in `S` and in `ρS`, then `K'(h b, h b') = K(b, b')` for
the bonds of `T^{(j+1)}`, for a simple group and a set `Λ` in less than half the torus. -/
theorem partialForm_coeff_imageBond (hsimple : G.IsSimple)
    (h𝕋 : IsCellTorus P P₀ K hr he R hj) (hE : E.IsInvariant G 𝔘)
    (h𝔘 : HasSmallFields P.setting.hG (C.spacing 0 : ℂ) 𝔘) (hk : ∀ μ, k.sign μ = true)
    {Λ S : Finset (Site C.size)} (hΛ : FitsHalfTorus Λ)
    {c : ZoneChart C.seqDom P.setting.pair univ (j + 1) hj} {r₁ A κ₁ δ : ℝ}
    (hN : HasNearBounds c E.toTermFamily r₁ A κ₁ δ)
    {T T' : LBond (zoneT C.seqDom P.setting.pair univ (j + 1) hj) →
      LBond (zoneT C.seqDom P.setting.pair univ (j + 1) hj) → ℂ}
    (hT : HasTraceCoefficients (partialForm C.seqDom c E.toTermFamily
        (C.cellDomains hj Λ S)) T)
    (hT' : HasTraceCoefficients (partialForm C.seqDom c E.toTermFamily
        (C.cellDomains hj (Λ.image ((C.pi (j + 1) hj).liftSymm k).site)
          (S.image ((C.pi (j + 1) hj).liftSymm k).site))) T')
    (b b' : Fin 4 × Site (C.cellNum (j + 1))) :
    T' (levelBondEquiv C.seqDom P.setting.pair hj (C.toScales.cellNum_eq_nn hj).symm
          ((CubeGrid.refineSymm (C.cells (j + 1) hj) (C.pi (j + 1) hj) k).imageBond b))
        (levelBondEquiv C.seqDom P.setting.pair hj (C.toScales.cellNum_eq_nn hj).symm
          ((CubeGrid.refineSymm (C.cells (j + 1) hj) (C.pi (j + 1) hj) k).imageBond b')) =
      T (levelBondEquiv C.seqDom P.setting.pair hj (C.toScales.cellNum_eq_nn hj).symm b)
        (levelBondEquiv C.seqDom P.setting.pair hj (C.toScales.cellNum_eq_nn hj).symm b') := by
  have := hsimple.nontrivial_lieSpace P.setting.hG
  have hpart := fun Λ' S' ↦ hE.eventually_sum_sumIn_torusMovedMinimiser_eq_partialPhi
      h𝕋.good h𝕋.same h𝕋.le_L h𝕋.orbit h𝕋.fits h𝕋.le_R h𝕋.le_pow c h𝔘 Λ' S'
  exact hN.coeff_imageBond (fun y ↦ CubeSystem.cellDomains_subset _ _ y)
    (fun y ↦ CubeSystem.cellDomains_subset _ _ y) (C.toScales.cellNum_eq_nn hj).symm
    (hpart Λ S) (hpart _ _) hk
    (hE.eventually_sum_sumIn_torusMovedMinimiser_fieldEquiv h𝕋 h𝔘 hk hΛ S) hT hT' b b'

/-- **The kernel of a cell** (Core `lem:cell-energy`, the proof, "The kernel of the cell"): let `□`
be the cell of the cube `a` of `π_{j+1}`, `c` its centre and `Q'_c` the ball of the radius
`Scales.halfRadius` about `c`, the largest in less than half the torus, and let `T` be the
coefficients of the second derivative of `B ↦ ∑_{z ∈ □} 𝐄(Q'_c, U_{j+1}(e^{iB}), z)` at `0`.  If
they satisfy the Ward identity, are symmetric and decay from `c` (`IsDecayingCoeff`,
`HasNearBounds.exists_isDecayingCoeff`), then the kernel about `c` has the properties (W), (S),
(Perm), (Dec) of `IsCellKernel`.  Here (Perm) holds without an error: the permutations of the
coordinates about `c` map `□` and `Q'_c` onto themselves, and `Q'_c` lies in less than half the
torus. -/
theorem isCellKernel_partialKernel (hsimple : G.IsSimple)
    (h𝕋 : IsCellTorus P P₀ K hr he R hj) (hE : E.IsInvariant G 𝔘)
    (h𝔘 : HasSmallFields P.setting.hG (C.spacing 0 : ℂ) 𝔘)
    {c : ZoneChart C.seqDom P.setting.pair univ (j + 1) hj} {r₁ A κ₁ δ : ℝ}
    (hN : HasNearBounds c E.toTermFamily r₁ A κ₁ δ) (a : (C.pi (j + 1) hj).Idx)
    {T : LBond (zoneT C.seqDom P.setting.pair univ (j + 1) hj) →
      LBond (zoneT C.seqDom P.setting.pair univ (j + 1) hj) → ℂ}
    (hT : HasTraceCoefficients (partialForm C.seqDom c E.toTermFamily
      (C.cellDomains hj
        (siteBox ((C.pi (j + 1) hj).centre a) C.halfRadius) ((C.pi (j + 1) hj).sites a))) T)
    {C₁ ρ : ℝ} (hC₁ : 0 ≤ C₁) (hρ : 0 ≤ ρ)
    (hdec : IsDecayingCoeff T ((C.levelCellEquiv hj).symm
      ((C.cells (j + 1) hj).cubeOf ((C.pi (j + 1) hj).centre a))) C₁ ρ) :
    IsCellKernel (partialKernel T ((C.levelCellEquiv hj).symm
      ((C.cells (j + 1) hj).cubeOf ((C.pi (j + 1) hj).centre a)))) C₁ ρ := by
  refine hdec.isCellKernel_of_perm hC₁ hρ fun σ b b' ↦ ?_
  have hd := C.cells_side_dvd_pi hj
  -- the permutation about the centre maps the cell and `Q'_c` onto themselves
  have hΛ : (siteBox ((C.pi (j + 1) hj).centre a) C.halfRadius).image
      ((C.pi (j + 1) hj).liftSymm (.permAbout σ a)).site =
        siteBox ((C.pi (j + 1) hj).centre a) C.halfRadius := by
    rw [LatticeSymm.image_siteBox, CubeGrid.liftSymm_permAbout, LatticeSymm.permAbout_site_self]
  have hS : ((C.pi (j + 1) hj).sites a).image
      ((C.pi (j + 1) hj).liftSymm (.permAbout σ a)).site = (C.pi (j + 1) hj).sites a := by
    rw [← CubeGrid.unionSites_singleton, ← CubeGrid.unionSites_image_site, Finset.image_singleton,
      LatticeSymm.permAbout_site_self]
  have key := hE.partialForm_coeff_imageBond hsimple h𝕋 h𝔘
    (k := .permAbout σ a) (fun _ ↦ rfl)
      (C.toScales.fitsHalfTorus_siteBox _) hN hT
    (by rw [hΛ, hS]; exact hT)
  obtain ⟨b, rfl⟩ := (levelBondEquiv C.seqDom P.setting.pair hj
    (C.toScales.cellNum_eq_nn hj).symm).surjective b
  obtain ⟨b', rfl⟩ := (levelBondEquiv C.seqDom P.setting.pair hj
    (C.toScales.cellNum_eq_nn hj).symm).surjective b'
  have h := key b b'
  rw [CubeGrid.refineSymm_permAbout hd] at h
  rw [← h]
  exact congrArg₂ T (bondPermAbout_levelBondEquiv _ _ hj _ σ _ b)
    (bondPermAbout_levelBondEquiv _ _ hj _ σ _ b')

end RegularFamily.IsInvariant

/-! ### The families of regular terms -/

namespace RegularFamily.IsRegular

variable [CompactSpace G.carrier] [ConnectedSpace G.carrier] {P : PairSpaceParams N C G}
  {P₀ : DerivedConstants P.setting.hG C.L} {r : ℝ} {hr : G.IsLogRadius r} {L : ℕ}
  {K : MinimiserConstants G r L} {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R]
  {E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)} {α₀ α₁ E₀ κ : ℝ}
  {k : LatticeSymm (C.pi (j + 1) hj).num}

/-- Special case of `RegularFamily.IsInvariant.eventually_sum_sumIn_torusMovedMinimiser_fieldEquiv`.
-/
theorem eventually_sum_sumIn_torusMovedMinimiser_fieldEquiv
    (h𝕋 : IsCellTorus P P₀ K hr he R hj) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hE : E.IsRegular G (fun X ↦ pairSpace P (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀)
      E₀ κ) (hk : ∀ μ, k.sign μ = true) {Λ : Finset (Site C.size)} (hΛ : FitsHalfTorus Λ)
    (S : Finset (Site C.size)) :
    ∀ᶠ B in 𝓝 (0 : Fin 4 × Site (C.cellNum (j + 1)) → GaugeGroup.LieSpace P.setting.hG),
      ∑ z ∈ (C.cells (j + 1) hj).pointsIn (S.image ((C.pi (j + 1) hj).liftSymm k).site),
        E.sumIn (C.spacing 0 : ℂ) P.setting.hG (Λ.image ((C.pi (j + 1) hj).liftSymm k).site)
          (torusMovedMinimiser hr P.setting.hG C.toScales e he R K.a₀v K.a₁v j hj
            ((CubeGrid.refineSymm (C.cells (j + 1) hj) (C.pi (j + 1) hj) k).fieldEquiv
              (GaugeGroup.LieSpace P.setting.hG) B)) z =
      ∑ z ∈ (C.cells (j + 1) hj).pointsIn S, E.sumIn (C.spacing 0 : ℂ) P.setting.hG Λ
        (torusMovedMinimiser hr P.setting.hG C.toScales e he R K.a₀v K.a₁v j hj B) z :=
  hE.isInvariant.eventually_sum_sumIn_torusMovedMinimiser_fieldEquiv h𝕋
    (hasSmallFields_pairSpace h𝕋.good h𝕋.same h𝕋.le_L hj hα₀ hα₁) hk hΛ S

/-- Special case of `RegularFamily.IsInvariant.partialForm_coeff_imageBond`. -/
theorem partialForm_coeff_imageBond (hsimple : G.IsSimple)
    (h𝕋 : IsCellTorus P P₀ K hr he R hj) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hE : E.IsRegular G (fun X ↦ pairSpace P (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀)
      E₀ κ) (hk : ∀ μ, k.sign μ = true) {Λ S : Finset (Site C.size)} (hΛ : FitsHalfTorus Λ)
    {c : ZoneChart C.seqDom P.setting.pair univ (j + 1) hj} {r₁ A κ₁ δ : ℝ}
    (hN : HasNearBounds c E.toTermFamily r₁ A κ₁ δ)
    {T T' : LBond (zoneT C.seqDom P.setting.pair univ (j + 1) hj) →
      LBond (zoneT C.seqDom P.setting.pair univ (j + 1) hj) → ℂ}
    (hT : HasTraceCoefficients (partialForm C.seqDom c E.toTermFamily
        (C.cellDomains hj Λ S)) T)
    (hT' : HasTraceCoefficients (partialForm C.seqDom c E.toTermFamily
        (C.cellDomains hj (Λ.image ((C.pi (j + 1) hj).liftSymm k).site)
          (S.image ((C.pi (j + 1) hj).liftSymm k).site))) T')
    (b b' : Fin 4 × Site (C.cellNum (j + 1))) :
    T' (levelBondEquiv C.seqDom P.setting.pair hj (C.toScales.cellNum_eq_nn hj).symm
          ((CubeGrid.refineSymm (C.cells (j + 1) hj) (C.pi (j + 1) hj) k).imageBond b))
        (levelBondEquiv C.seqDom P.setting.pair hj (C.toScales.cellNum_eq_nn hj).symm
          ((CubeGrid.refineSymm (C.cells (j + 1) hj) (C.pi (j + 1) hj) k).imageBond b')) =
      T (levelBondEquiv C.seqDom P.setting.pair hj (C.toScales.cellNum_eq_nn hj).symm b)
        (levelBondEquiv C.seqDom P.setting.pair hj (C.toScales.cellNum_eq_nn hj).symm b') :=
  hE.isInvariant.partialForm_coeff_imageBond hsimple h𝕋
    (hasSmallFields_pairSpace h𝕋.good h𝕋.same h𝕋.le_L hj hα₀ hα₁) hk hΛ hN hT hT' b b'

/-- Special case of `RegularFamily.IsInvariant.isCellKernel_partialKernel`. -/
theorem isCellKernel_partialKernel (hsimple : G.IsSimple)
    (h𝕋 : IsCellTorus P P₀ K hr he R hj) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hE : E.IsRegular G (fun X ↦ pairSpace P (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀)
      E₀ κ) {c : ZoneChart C.seqDom P.setting.pair univ (j + 1) hj} {r₁ A κ₁ δ : ℝ}
    (hN : HasNearBounds c E.toTermFamily r₁ A κ₁ δ) (a : (C.pi (j + 1) hj).Idx)
    {T : LBond (zoneT C.seqDom P.setting.pair univ (j + 1) hj) →
      LBond (zoneT C.seqDom P.setting.pair univ (j + 1) hj) → ℂ}
    (hT : HasTraceCoefficients (partialForm C.seqDom c E.toTermFamily
      (C.cellDomains hj
        (siteBox ((C.pi (j + 1) hj).centre a) C.halfRadius) ((C.pi (j + 1) hj).sites a))) T)
    {C₁ ρ : ℝ} (hC₁ : 0 ≤ C₁) (hρ : 0 ≤ ρ)
    (hdec : IsDecayingCoeff T ((C.levelCellEquiv hj).symm
      ((C.cells (j + 1) hj).cubeOf ((C.pi (j + 1) hj).centre a))) C₁ ρ) :
    IsCellKernel (partialKernel T ((C.levelCellEquiv hj).symm
      ((C.cells (j + 1) hj).cubeOf ((C.pi (j + 1) hj).centre a)))) C₁ ρ :=
  hE.isInvariant.isCellKernel_partialKernel hsimple h𝕋
    (hasSmallFields_pairSpace h𝕋.good h𝕋.same h𝕋.le_L hj hα₀ hα₁) hN a hT hC₁ hρ hdec

end RegularFamily.IsRegular

end WilsonLoop

end CoreLean
