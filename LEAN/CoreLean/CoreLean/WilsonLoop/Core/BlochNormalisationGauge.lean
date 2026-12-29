module

public import CoreLean.WilsonLoop.Core.CurrentDeterminantGauge
public import CoreLean.WilsonLoop.Core.RealRegimeGauge
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochGaussianIsometry

/-!
# The restrictions of `log Z` to the Bloch blocks are gauge invariant

Supplement `S-prop:current-total`, "The lift": "the functional `𝒥^{(j)}` is invariant under the
gauge transformations with values in `G`".  Its restrictions to the cosets are built from the
restrictions `log Z_O = -log |det (L q)_O| + log ∫_{X_O} e^{-⟨B̃, Γ_O B̃⟩/2} dB̃` of `log Z`
(`UnitFormData.blochLogNormalisation`), and these are invariant under the gauge transformations `u`
with values in `G` whose values `v` at the sites of `T^{(n)}` give conjugations `Ad_v` which commute
with the translations `T_p`:

* the map `ν ↦ (L q_c ν(c))_c` of the central bonds is covariant,
  `(L q)(U^u) Ad_{v(z_c)} = Ad_{v(L c)} (L q)(U)`, `z_c` the first end of the central bond of `c`
  (`UnitFormData.centralMap_gauge`, from `unitQc_gauge`); the two conjugations are isometries which
  commute with `T_p`, so the determinants of the blocks have equal absolute values
  (`Representation.abs_det_blochBlockMap_of_apply_eq`);
* the form `Γ` on the star bonds is conjugated by `Ad_v` (`UnitFormData.starGamma_gauge`, from
  `unitForm_gauge`), so the Gaussian integrals of the blocks agree
  (`Representation.blochGaussianIntegral_of_apply_eq`).

## Main definitions

* `CoreLean.WilsonLoop.UnitFormData.coarseAd`, `UnitFormData.centralAd`: `Ad_{v(L c)}` and
  `Ad_{v(z_c)}` on the `𝔤`-valued `ℓ²` functions on the bonds `𝖼'` of the block lattice, the
  instances of `UnitFormData.siteAd` at the base points `L c` and `z_c`.

## Main statements

* `CoreLean.WilsonLoop.unitQcLie_gauge`: `L q_c(V^v) Ad_{v(z_c)} = Ad_{v(L c)} L q_c(V)` on `𝔤`.
* `CoreLean.WilsonLoop.UnitFormData.centralMap_gauge`, `UnitFormData.starGamma_gauge`.
* `CoreLean.WilsonLoop.UnitFormData.blochLogNormalisation_gauge`: **`log Z_O(U^u) = log Z_O(U)`**.

## References

* Supplement `S-prop:current-total` ("The lift"), `S-sec:symbols` ("Cosets"),
  `S-prop:one-loop-window` (Step 1).
* Core `lem:average`(iii), `thm:unit-lattice`(iv).
-/

@[expose] public section

open Representation

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open GaugeGroup GaugeGroup.LieSpace

/-! ### The map of a central bond -/

section UnitQcLie

variable {G : GaugeGroup N} (hG : G.LieInput) {r : ℝ} {L m : ℕ} [NeZero (L * m)]

/-- **Covariance of `L q_c` on `𝔤`** (Core `lem:average`(iii), `thm:unit-lattice`(iv)): for a gauge
transformation `v` of the unit lattice with values in `G`,
`L q_c(V^v) Ad_{v(z_c)} = Ad_{v(L c)} L q_c(V)` on `𝔤`, `z_c` the first end of the central bond of
`c` (`unitQc_gauge`; `Ad_{v(L c)}` commutes with the projection onto `𝔤`, `proj_Ad`). -/
theorem unitQcLie_gauge (V : Config N (L * m)) {v : Site (L * m) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hv : ∀ x, v x ∈ G.carrier) (c : Fin 4 × Site m) (X : LieSpace hG) :
    unitQcLie hG r L (V.gauge v) c (adIsometry hG (hv (unitCentralBond L c).2) X) =
      adIsometry hG (hv (scaleSite L c.2)) (unitQcLie hG r L V c X) := by
  rw [unitQcLie, unitQcLie, compress_apply, compress_apply, val_adIsometry,
    ← LieSpace.proj_Ad (hv _)]
  congr 1
  change (L : ℂ) • unitQc r L (V.gauge v) c _ = Ad _ ((L : ℂ) • unitQc r L V c _)
  rw [unitQc_gauge V v c _ (hv _), Ad_smul]

end UnitQcLie

namespace UnitFormData

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {L m : ℕ} [NeZero (L * m)]
  (d : UnitFormData N L m)
  {u : Site (SequenceAverages.N0 d.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-! ### The conjugations of the functions on the bonds of the block lattice -/

/-- **`Ad_{v(L c)}` on the functions on the bonds `𝖼'` of the block lattice**, `v` the values of a
gauge transformation `u` of `T^{(0)}` with values in `G` at the sites of `T^{(n)}`
(`UnitFormData.siteGauge`): the conjugation at the first end `L c` of the bond `L c` of the unit
lattice (`siteAd` at the base points `L c`), by which the map of the central bonds is covariant on
the side of its values (`centralMap_gauge`). -/
def coarseAd (hu : ∀ x, u x ∈ G.carrier) :
    LieSpace.L2 hG d.sets.coarse ≃ₗᵢ[ℝ] LieSpace.L2 hG d.sets.coarse :=
  d.siteAd hG (fun c ↦ scaleSite L c.1.2) hu

/-- **`Ad_{v(z_c)}` on the functions on the bonds `𝖼'` of the block lattice**, at the first end
`z_c` of the central bond of `c` (`unitCentralBond`; `siteAd` at the base points `z_c`): the
conjugation by which the map of the central bonds is covariant on the side of its arguments
(`centralMap_gauge`). -/
def centralAd (hu : ∀ x, u x ∈ G.carrier) :
    LieSpace.L2 hG d.sets.coarse ≃ₗᵢ[ℝ] LieSpace.L2 hG d.sets.coarse :=
  d.siteAd hG (fun c ↦ (unitCentralBond L c.1).2) hu

variable {hG d}

omit [NeZero N] [NeZero (L * m)] in
@[simp]
theorem ofLp_coarseAd_apply (hu : ∀ x, u x ∈ G.carrier) (f : LieSpace.L2 hG d.sets.coarse)
    (c : d.sets.coarse) :
    (d.coarseAd hG hu f).ofLp c =
      adHom hG ⟨d.siteGauge u (scaleSite L c.1.2), siteGauge_mem hu _⟩ (f.ofLp c) :=
  rfl

omit [NeZero N] [NeZero (L * m)] in
@[simp]
theorem ofLp_centralAd_apply (hu : ∀ x, u x ∈ G.carrier) (f : LieSpace.L2 hG d.sets.coarse)
    (c : d.sets.coarse) :
    (d.centralAd hG hu f).ofLp c =
      adHom hG ⟨d.siteGauge u (unitCentralBond L c.1).2, siteGauge_mem hu _⟩ (f.ofLp c) :=
  rfl

/-! ### The operators of `log Z` at a gauge transform -/

omit [NeZero N] in
/-- **The map of the central bonds is covariant** (Core `lem:average`(iii)): at the transformed
pair, `(L q)(U^u) Ad_{v(z_c)} = Ad_{v(L c)} (L q)(U)` on the functions on `𝖼'`, `v` the values of
`u` at the sites of `T^{(n)}` (`unitQcLie_gauge`, `config_gauge`). -/
theorem centralMap_gauge (hu : ∀ x, u x ∈ G.carrier) (hn : d.n ≤ d.S.k)
    (f : LieSpace.L2 hG d.sets.coarse) :
    (d.gauge u).centralMap hG (d.centralAd hG hu f) = d.coarseAd hG hu (d.centralMap hG f) := by
  refine WithLp.ofLp_injective 2 (funext fun c ↦ ?_)
  have e := unitQcLie_gauge hG (r := d.r) d.config (siteGauge_mem hu) c.1 (f.ofLp c)
  rw [← config_gauge hu hn] at e
  exact e

/-- **The form `Γ` is covariant** (Core `thm:unit-lattice`(iv)): at a pair at which the transports
read by the form are means, `Γ(U^u) Ad_v = Ad_v Γ(U)` on the star bonds (`starGammaOf_gauge`,
`unitForm_gauge`). -/
theorem starGamma_gauge (hd : d.HasMeanTransports) (hu : ∀ x, u x ∈ G.carrier)
    (hn : d.n ≤ d.S.k) (f : LieSpace.L2 hG d.sets.starBonds) :
    (d.gauge u).starGamma hG (d.starAd hG hu f) = d.starAd hG hu (d.starGamma hG f) :=
  starGammaOf_gauge hu hn (unitForm_gauge hG hd hu hn) f

/-! ### The restrictions of `log Z` at a gauge transform -/

variable [NeZero m] (hS : d.sets.IsTranslationInvariant) {H : Type*} [AddCommGroup H]
  (φ : H →+ Site m) (ψ₀ : AddChar H ℂ)

omit [NeZero N] [NeZero (L * m)] in
/-- **`Ad_{v(L c)}` commutes with the translations `T_p` of the bonds of the block lattice** where
`Ad_v` is invariant under the translations `L φ(T_p)` of the unit lattice
(`isKerIntertwining_siteAd`: `L (c + φ y) = L c + L φ(y)`). -/
theorem isKerIntertwining_coarseAd (hu : ∀ x, u x ∈ G.carrier)
    (hv : d.IsKerInvariantSiteAd hG hu φ ψ₀) :
    (d.sets.coarseRep hS φ (LieSpace hG)).IsKerIntertwining (d.sets.coarseRep hS φ (LieSpace hG))
      ψ₀ ((d.coarseAd hG hu).toLinearEquiv :
        LieSpace.L2 hG d.sets.coarse →ₗ[ℝ] LieSpace.L2 hG d.sets.coarse) :=
  letI := d.sets.coarseAddAction hS φ
  isKerIntertwining_siteAd (π := fun c : d.sets.coarse ↦ scaleSite L c.1.2) (fun g c ↦ by
    change scaleSite L (c.1.2 + φ g) = _
    exact scaleSite_add _ _ _) hv

omit [NeZero N] [NeZero (L * m)] in
/-- **`Ad_{v(z_c)}` commutes with the translations `T_p` of the bonds of the block lattice** where
`Ad_v` is invariant under the translations `L φ(T_p)` of the unit lattice
(`isKerIntertwining_siteAd`: `z_{c + φ y} = z_c + L φ(y)`, `unitCentralBond_translate`). -/
theorem isKerIntertwining_centralAd (hu : ∀ x, u x ∈ G.carrier)
    (hv : d.IsKerInvariantSiteAd hG hu φ ψ₀) :
    (d.sets.coarseRep hS φ (LieSpace hG)).IsKerIntertwining (d.sets.coarseRep hS φ (LieSpace hG))
      ψ₀ ((d.centralAd hG hu).toLinearEquiv :
        LieSpace.L2 hG d.sets.coarse →ₗ[ℝ] LieSpace.L2 hG d.sets.coarse) :=
  letI := d.sets.coarseAddAction hS φ
  isKerIntertwining_siteAd (π := fun c : d.sets.coarse ↦ (unitCentralBond L c.1).2)
    (fun g c ↦ by
      change (unitCentralBond L (c.1.1, c.1.2 + φ g)).2 = _
      exact congrArg Prod.snd (unitCentralBond_translate c.1 _)) hv

variable {hS φ ψ₀} [Fintype H]

/-- **The restriction of `log Z` to a Bloch block is gauge invariant** (Supplement
`S-prop:current-total`, "The lift"): at a pair at which the transports read by the form are means,
for a gauge transformation `u` with values in `G` whose values `v` at the sites of `T^{(n)}` give
an `Ad_v` invariant under the translations `L φ(T_p)`, `log Z_O(U^u, Ad_u J) = log Z_O(U, J)`.
The blocks of the maps of the central bonds at the two pairs are transported by the isometries
`Ad_{v(z_c)}`, `Ad_{v(L c)}` (`centralMap_gauge`), those of `Γ` are conjugate by `Ad_v`
(`starGamma_gauge`), and all three commute with `T_p`. -/
theorem blochLogNormalisation_gauge (hd : d.HasMeanTransports) (hu : ∀ x, u x ∈ G.carrier)
    (hn : d.n ≤ d.S.k)
    (hv : d.IsKerInvariantSiteAd hG hu φ ψ₀)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    (d.gauge u).blochLogNormalisation hG hS φ ψ₀ O = d.blochLogNormalisation hG hS φ ψ₀ O := by
  have hc := d.sets.isUnitary_coarseRep hS φ (E := LieSpace hG)
  have hs := d.sets.isUnitary_starRep hS φ (E := LieSpace hG)
  have hdet := abs_det_blochBlockMap_of_apply_eq (f' := (d.gauge u).centralMap hG)
    (d.centralAd hG hu) (d.coarseAd hG hu) (isKerIntertwining_centralAd hS φ ψ₀ hu hv)
    (isKerIntertwining_coarseAd hS φ ψ₀ hu hv) hc hc (centralMap_gauge hu hn) O
  have hint := blochGaussianIntegral_of_apply_eq (A' := (d.gauge u).starGamma hG)
    (d.starAd hG hu) (isKerIntertwining_starAd hS φ ψ₀ hu hv) hs hs (starGamma_gauge hd hu hn) O
  exact congrArg₂ (fun a b ↦ -Real.log a + Real.log b) hdet hint

end UnitFormData

end WilsonLoop

end CoreLean
