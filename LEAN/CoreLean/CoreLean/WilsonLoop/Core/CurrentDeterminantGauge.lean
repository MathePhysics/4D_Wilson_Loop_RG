module

public import CoreLean.WilsonLoop.Core.CurrentDeterminant
public import CoreLean.WilsonLoop.Core.StepFormCovariance
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochBlockIsometry
public import CoreLean.WilsonLoop.GaugeGroup.AdFixedVectors

/-!
# The determinant of a step with an independent current is gauge invariant

Supplement `S-prop:current-terms`, steps (b)–(c): "`𝓕(U^g, Ad(g) j) = 𝓕(U, j)`", and at `U = 1`,
"`Θ(1) = Ad(u)Θ(1)` for every constant `u`, so each `Θ(1)(b)` is an invariant vector of the simple
Lie algebra, hence zero".

Under a gauge transformation `u` of `T^{(0)}` with values in `G`, the form of the step is
covariant (`stepUnitForm_gauge`), so its operator `Γ(U, j) = C^* Δ^{(k)}(U, j) C` on the star bonds
is conjugated by the isometry `Ad_v` of the `𝔤`-valued `ℓ²` functions, `v` the values of `u` at the
sites of `T^{(n)}` (`UnitFormData.starAd`, `UnitFormData.stepGamma_gauge`).  Where `Ad_v` commutes
with the translations `T_p`, it carries the Bloch blocks of `Γ(U, j)` to those of `Γ(U^u, Ad_u j)`,
and the determinants of the blocks agree (`Representation.det_blochBlockMap_of_apply_eq`):
`𝓕_𝒪(U^u, Ad_u j) = 𝓕_𝒪(U, j)` (`UnitFormData.currentLogDet_gauge`).

At data fixed by the constant gauge transformations (such as `U = 1`, `J = 0`) and along a space
of currents which they preserve, `𝓕_𝒪` is invariant under the isometries `Ad_w` of the currents,
so its gradient `Θ_𝒪` at `0` vanishes for a simple group
(`GaugeGroup.IsSimple.gradient_eq_zero_of_adL2_const_invariant`):
`UnitFormData.currentGradient_eq_zero`.

## Main definitions

* `CoreLean.WilsonLoop.UnitFormData.siteAd hG d π hu`: `Ad_v` on the `𝔤`-valued `ℓ²` functions on
  a set, read at base points `π`; `UnitFormData.starAd`, its instance on the star bonds `𝖻'^*`.
* `CoreLean.WilsonLoop.UnitFormData.IsKerInvariantSiteAd`: `Ad_v` is invariant under the
  translations `L φ(ker ψ₀)`, the condition under which `siteAd` commutes with `T_p`
  (`isKerIntertwining_siteAd`).

## Main statements

* `CoreLean.WilsonLoop.UnitFormData.starGammaOf_gauge`, `stepGamma_gauge`:
  `Γ_{β'} Ad_v = Ad_v Γ_β` for a covariant pair of forms; `Γ(U, j)` is covariant.
* `CoreLean.WilsonLoop.UnitFormData.currentLogDet_gauge`: `𝓕_𝒪(U^u, Ad_u j) = 𝓕_𝒪(U, j)`.
* `CoreLean.WilsonLoop.UnitFormData.currentGradient_eq_zero`: `Θ_𝒪 = 0` at data fixed by the
  constant gauge transformations, for a simple group.

## References

* Supplement `S-prop:current-terms` (steps (b), (c)).
* Core `thm:unit-lattice`(iv).
-/

@[expose] public section

open Representation

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open GaugeGroup GaugeGroup.LieSpace

namespace UnitFormData

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {L m : ℕ} [NeZero (L * m)]
  (d : UnitFormData N L m)
  {u : Site (SequenceAverages.N0 d.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-! ### `Γ` under the gauge transformations -/

/-- **`Ad_v` on the `𝔤`-valued `ℓ²` functions on a set `ι`, read at base points**
`π : ι → T^{(n)}`: `(Ad_v f)(i) = Ad_{v(π i)} f(i)` (`LieSpace.adL2`), `v` the values of a gauge
transformation `u` of `T^{(0)}` with values in `G` at the sites of `T^{(n)}`
(`UnitFormData.siteGauge`).  Its instances are the isometries by which the operators of the data
are covariant: on the star bonds at their first ends (`starAd`), and on the bonds `𝖼'` of the
block lattice at the first ends of their images `L c` and of their central bonds (`coarseAd`,
`centralAd`).  It commutes with the translations `T_p` where `π` is equivariant and `Ad_v` is
invariant (`isKerIntertwining_siteAd`). -/
def siteAd {ι : Type*} [Fintype ι] (π : ι → Site (L * m)) (hu : ∀ x, u x ∈ G.carrier) :
    LieSpace.L2 hG ι ≃ₗᵢ[ℝ] LieSpace.L2 hG ι :=
  adL2 hG fun i ↦ ⟨d.siteGauge u (π i), siteGauge_mem hu _⟩

/-- **`Ad_v` on the functions on the star bonds** `𝖻'^*` with values in `𝔤`:
`(Ad_v f)(b) = Ad_{v(b_-)} f(b)` (`siteAd` at the first ends of the bonds), the isometry by which
the operators on the star bonds are covariant. -/
def starAd (hu : ∀ x, u x ∈ G.carrier) :
    LieSpace.L2 hG d.sets.starBonds ≃ₗᵢ[ℝ] LieSpace.L2 hG d.sets.starBonds :=
  d.siteAd hG (fun b ↦ b.1.2) hu

/-- **`Ad_v` is invariant under the translations `L φ(ker ψ₀)` of the unit lattice**:
`Ad_{v(x + L φ(y))} = Ad_{v(x)}` for `y ∈ ker ψ₀`, `v` the values of `u` at the sites of
`T^{(n)}`.  This is the condition under which the isometries `siteAd` commute with the
translations `T_p` (`isKerIntertwining_siteAd`); it holds for a constant `u`. -/
def IsKerInvariantSiteAd (hu : ∀ x, u x ∈ G.carrier) {H : Type*} [AddCommGroup H]
    (φ : H →+ Site m) (ψ₀ : AddChar H ℂ) : Prop :=
  ∀ y ∈ ψ₀.ker, ∀ x, adHom hG ⟨d.siteGauge u (x + scaleSite L (φ y)), siteGauge_mem hu _⟩ =
    adHom hG ⟨d.siteGauge u x, siteGauge_mem hu _⟩

variable {hG d}

omit [NeZero N] [NeZero (L * m)] in
@[simp]
theorem ofLp_siteAd_apply {ι : Type*} [Fintype ι] (π : ι → Site (L * m)) (hu : ∀ x, u x ∈ G.carrier)
    (f : LieSpace.L2 hG ι) (i : ι) :
    (d.siteAd hG π hu f).ofLp i = adHom hG ⟨d.siteGauge u (π i), siteGauge_mem hu _⟩ (f.ofLp i) :=
  rfl

omit [NeZero N] [NeZero (L * m)] in
@[simp]
theorem ofLp_starAd_apply (hu : ∀ x, u x ∈ G.carrier) (f : LieSpace.L2 hG d.sets.starBonds)
    (b : d.sets.starBonds) :
    (d.starAd hG hu f).ofLp b = adHom hG ⟨d.siteGauge u b.1.2, siteGauge_mem hu _⟩ (f.ofLp b) :=
  rfl

omit [NeZero N] [NeZero (L * m)] in
/-- **`Ad_v` read at equivariant base points commutes with the translations `T_p`**: if the base
points move by `L φ(g)` with the translation by `g` of `ι` and `Ad_v` is invariant under the
translations `L φ(ker ψ₀)` (`IsKerInvariantSiteAd`), then `siteAd` commutes with the translations
by `ker ψ₀` of the `ℓ²` functions on `ι` (`LieSpace.isIntertwiningMap_adL2`). -/
theorem isKerIntertwining_siteAd {ι : Type*} [Fintype ι] {H : Type*} [AddCommGroup H]
    [AddAction H ι] {φ : H →+ Site m} {ψ₀ : AddChar H ℂ} {π : ι → Site (L * m)}
    (hπ : ∀ (g : H) i, π (g +ᵥ i) = π i + scaleSite L (φ g)) {hu : ∀ x, u x ∈ G.carrier}
    (hv : d.IsKerInvariantSiteAd hG hu φ ψ₀) :
    (translationL2 ℝ (LieSpace hG) H ι).IsKerIntertwining (translationL2 ℝ (LieSpace hG) H ι) ψ₀
      ((d.siteAd hG π hu).toLinearEquiv : LieSpace.L2 hG ι →ₗ[ℝ] LieSpace.L2 hG ι) :=
  isIntertwiningMap_adL2 _ fun k i ↦ by
    change adHom hG ⟨d.siteGauge u (π ((Multiplicative.toAdd k).1 +ᵥ i)), _⟩ = _
    simp only [hπ]
    exact hv _ (Multiplicative.toAdd k).2 _

omit [NeZero N] in
/-- **`Γ_β = C^* β C` is covariant for a covariant pair of forms**: if
`β'(Ad_v B, Ad_v B') = β(B, B')`, `v` the values of `u` at the sites of `T^{(n)}`, then
`Γ_{β'} Ad_v = Ad_v Γ_β` on the star bonds, `Γ_{β'}` taken at the transformed data
(`formOperator_map`, `lieQuadForm_gauge`). -/
theorem starGammaOf_gauge (hu : ∀ x, u x ∈ G.carrier) (hn : d.n ≤ d.S.k)
    {β β' : LinearMap.BilinForm ℂ (Form1 N (L * m))}
    (hβ : ∀ B B', β' (AdF1 (d.siteGauge u) B) (AdF1 (d.siteGauge u) B') = β B B')
    (f : LieSpace.L2 hG d.sets.starBonds) :
    (d.gauge u).starGammaOf hG β' (d.starAd hG hu f) = d.starAd hG hu (d.starGammaOf hG β f) :=
  congrArg (WithLp.toLp 2) (formOperator_map (lieAd hG _ (siteGauge_mem hu)) fluctPairing_lieAd
    (lieQuadForm_gauge hG hu hn hβ _) f.ofLp)

/-- **`Γ(U, j)` is covariant** (Supplement `S-prop:current-terms`(b)): at a pair at which the
transports read by the form are means, `Γ(U^u, Ad_u j) Ad_v = Ad_v Γ(U, j)` on the star bonds
(`stepUnitForm_gauge`). -/
theorem stepGamma_gauge (hd : d.HasMeanTransports) (hu : ∀ x, u x ∈ G.carrier)
    (hn : d.n ≤ d.S.k) (j : Form1 N (SequenceAverages.N0 d.S))
    (f : LieSpace.L2 hG d.sets.starBonds) :
    (d.gauge u).stepGamma hG (AdF1 u j) (d.starAd hG hu f) =
      d.starAd hG hu (d.stepGamma hG j f) :=
  starGammaOf_gauge hu hn (stepUnitForm_gauge hG hd hu hn j) f

/-! ### `𝓕_𝒪` under the gauge transformations -/

variable [NeZero m] (hS : d.sets.IsTranslationInvariant) {H : Type*} [AddCommGroup H] [Fintype H]
  (φ : H →+ Site m) (ψ₀ : AddChar H ℂ) (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀))

omit [NeZero N] [NeZero (L * m)] [Fintype H] in
/-- **`Ad_v` commutes with the translations `T_p` of the star bonds** where `Ad_v` is invariant
under them (`LieSpace.isIntertwiningMap_adL2`): for instance for a constant `u`. -/
theorem isKerIntertwining_starAd (hu : ∀ x, u x ∈ G.carrier)
    (hv : d.IsKerInvariantSiteAd hG hu φ ψ₀) :
    (d.sets.starRep hS φ (LieSpace hG)).IsKerIntertwining (d.sets.starRep hS φ (LieSpace hG)) ψ₀
      ((d.starAd hG hu).toLinearEquiv :
        LieSpace.L2 hG d.sets.starBonds →ₗ[ℝ] LieSpace.L2 hG d.sets.starBonds) :=
  letI := d.sets.starAddAction hS φ
  isKerIntertwining_siteAd (fun _ _ ↦ rfl) hv

variable {hS φ ψ₀ O}

/-- **`𝓕_𝒪(U^u, Ad_u j) = 𝓕_𝒪(U, j)`** (Supplement `S-prop:current-terms`(b),
"`𝓕(U^g, Ad(g) j) = 𝓕(U, j)`"): at a pair at which the transports read by the form are means, for
a gauge transformation `u` with values in `G` whose values `v` at the sites of `T^{(n)}` give an
`Ad_v` invariant under the translations `T_p`.  The blocks of `Γ(U^u, Ad_u j)` and of `Γ(U, j)` are
conjugate (`stepGamma_gauge`, `Representation.det_blochBlockMap_of_apply_eq`).

The source's step (b) claims the identity for every gauge transformation `g`, with no condition.
Without the invariance of `Ad_v` under `T_p` the blocks of the two operators are not conjugate in
general (`Ad_v` need not map a Bloch block to itself), so the general claim is not proved here;
that it fails is tentative.  The condition `hv` is the one under which `currentLogDet` is the
source's `𝓕`: the source's `𝓕_𝒪` lives on the coset `X_𝒪`, and `Ad_v` preserves `X_𝒪` exactly
when it commutes with `T_p`; so "every `g`" reads as "every `g` preserving `X_𝒪`".  This covers
the uses of the source: the constant `u` of step (c) ("`Θ(1) = Ad(u)Θ(1)`"), and the
non-constant `g = e^{itω'}` with `ω'` of momentum in `ℤp`, invariant under `T_p`, by which
"`Θ₁` annihilates gradients" (step (c)) and by which `𝒥^{(j)}` is gauge invariant in the proof of
`S-prop:current-total`. -/
theorem currentLogDet_gauge (hd : d.HasMeanTransports) (hu : ∀ x, u x ∈ G.carrier)
    (hn : d.n ≤ d.S.k) (hv : d.IsKerInvariantSiteAd hG hu φ ψ₀)
    (j : LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 d.S))) :
    (d.gauge u).currentLogDet hG hS φ ψ₀ O (adL2 hG (fun b ↦ ⟨u b.2, hu b.2⟩) j) =
      d.currentLogDet hG hS φ ψ₀ O j := by
  have hdet (B B' : Form1 N (SequenceAverages.N0 d.S)) (hB : B' = AdF1 u B) :
      LinearMap.det (blochBlockMap (d.sets.starRep hS φ (LieSpace hG))
        (d.sets.starRep hS φ (LieSpace hG)) ψ₀ ((d.gauge u).stepGamma hG B') O) =
      LinearMap.det (blochBlockMap (d.sets.starRep hS φ (LieSpace hG))
        (d.sets.starRep hS φ (LieSpace hG)) ψ₀ (d.stepGamma hG B) O) := by
    subst hB
    exact det_blochBlockMap_of_apply_eq (d.starAd hG hu) (isKerIntertwining_starAd hS φ ψ₀ hu hv)
      (stepGamma_gauge hd hu hn B) O
  have h0 : (0 : Form1 N (SequenceAverages.N0 d.S)) = AdF1 u 0 := by
    funext μ x
    simp [AdF1, Ad]
  exact congrArg (fun x ↦ -2⁻¹ * x) (congrArg₂ (· - ·)
    (congrArg Real.log (hdet (valForm1L2 hG _ j) _ rfl)) (congrArg Real.log (hdet 0 0 h0)))

/-- **`𝓕_𝒪` is invariant under the constant gauge transformations which fix the data**: if
`U^w = U` and `Ad_w J = J` for `w ∈ G`, then `𝓕_𝒪(U, Ad_w j) = 𝓕_𝒪(U, j)`
(`currentLogDet_gauge`; a constant `Ad_w` commutes with every translation). -/
theorem currentLogDet_adL2_const (hd : d.HasMeanTransports) (hn : d.n ≤ d.S.k) {w : G.carrier}
    (hU : d.U.gauge (fun _ ↦ (w : (Matrix (Fin N) (Fin N) ℂ)ˣ)) = d.U)
    (hJ : AdF1 (fun _ ↦ (w : (Matrix (Fin N) (Fin N) ℂ)ˣ)) d.J = d.J)
    (j : LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 d.S))) :
    d.currentLogDet hG hS φ ψ₀ O (adL2 hG (fun _ ↦ w) j) = d.currentLogDet hG hS φ ψ₀ O j := by
  have h := currentLogDet_gauge (u := fun _ ↦ (w : (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hS := hS)
    (φ := φ) (ψ₀ := ψ₀) (O := O) hd (fun _ ↦ w.2) hn (fun _ _ _ ↦ rfl) j
  -- `rw` cannot move `d.gauge _` to `d` here: `hS` is a proof about `d`; the fields can be moved
  change ({ d with U := d.U.gauge _, J := AdF1 _ d.J } : UnitFormData N L m).currentLogDet hG hS
    φ ψ₀ O _ = _ at h
  rwa [hU, hJ] at h

variable (C : Submodule ℝ (LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 d.S))))

/-- **`Θ_𝒪 = 0` at data fixed by the constant gauge transformations** (Supplement
`S-prop:current-terms`(c): "`Θ(1) = Ad(u)Θ(1)` for every constant `u`, so each `Θ(1)(b)` is an
invariant vector of the simple Lie algebra, hence zero"): for a simple group, at a pair at which
the transports read by the form are means, if `U^w = U` and `Ad_w J = J` for every `w ∈ G` (as at
`U = 1`, `J = 0`), then the gradient `Θ_𝒪` of `𝓕_𝒪` at `0` along a space `C` of currents which the
constant `Ad_w` preserve vanishes.  On `C`, `𝓕_𝒪` is invariant under the isometries `Ad_w`
(`currentLogDet_adL2_const`), so its gradient at `0` vanishes
(`GaugeGroup.IsSimple.gradient_eq_zero_of_adL2_const_invariant`). -/
theorem currentGradient_eq_zero (hsimple : G.IsSimple) (hd : d.HasMeanTransports)
    (hn : d.n ≤ d.S.k)
    (hU : ∀ w : G.carrier, d.U.gauge (fun _ ↦ (w : (Matrix (Fin N) (Fin N) ℂ)ˣ)) = d.U)
    (hJ : ∀ w : G.carrier, AdF1 (fun _ ↦ (w : (Matrix (Fin N) (Fin N) ℂ)ˣ)) d.J = d.J)
    (hC : ∀ w : G.carrier, ∀ c ∈ C, adL2 hG (fun _ ↦ w) c ∈ C) :
    d.currentGradient hG hS φ ψ₀ O C = 0 := by
  rw [currentGradient, hsimple.gradient_eq_zero_of_adL2_const_invariant hC
    fun w c ↦ currentLogDet_adL2_const hd hn (hU w) (hJ w) c, smul_zero]

end UnitFormData

end WilsonLoop

end CoreLean
