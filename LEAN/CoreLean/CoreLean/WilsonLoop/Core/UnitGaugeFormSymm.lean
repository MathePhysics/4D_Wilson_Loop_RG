module

public import CoreLean.WilsonLoop.Core.LatticeSymmSignedPerm
public import CoreLean.WilsonLoop.Core.MeanBaseChange
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.EquivGerm

/-!
# The transports of the blocks under the symmetries of the lattice

A symmetry `h(x) = O x + t` of the block lattice acts on the unit lattice as `k = h.scale L`,
`x ↦ O x + L t`; it maps the block of a site `y` onto the block of `h y`, the point with the
offset `v` from the centre onto the point with the offset `O v`, and the paths of `𝐆(y, x)`
(`def:block-paths`) onto those of `𝐆(h y, O x)` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
the remark after `def:grid-maps`: "`τ` maps `𝐆(y, x)` onto `𝐆(τy, τx)` [...] hence it carries the
mean transports").  So the transports `V(y, x)` of `def:group-mean`(ii) at the pulled-back
configuration `kV` are those of `V` at the images, `(kV)(y, x) = V(h y, O x)`, their linear parts
`B̃(y, x)` of `def:unit-form`(i) are carried by the pull-back `k^*_V` of the forms
(`def:grid-maps`(iii)), and the gauge-fixing form `𝐆^{(2)}` of `eq:unit-gauge-fixing` is
invariant.

Everything is asked at `V` only: the transports from `h y` at `V` are means
(`RelativeAverage.GoodAt`, `Config.HasBlockMeanTransports`), and nothing at `kV`, where Lean's
condition, a bound relative to the first path of each family, need not hold
(`exists_hasBlockMeanTransports_not_permute`).  The condition is open, so it holds at the moved
configurations `e^{iB} V` for `B` near `0`, where the linear parts are derivatives.

## Main statements

* `CoreLean.RetainedSmallField.SignedPerm.Btil_config_of_goodAt`: upstream's `Btil_config`, the
  first order of the transports carried by an isometry `(P, t)` of the torus, from `GoodAt` at the
  source only.
* `CoreLean.WilsonLoop.LatticeSymm.inv_retainedPerm_ptsP`,
  `inv_retainedPerm_ptsP_retainedPerm_ptsP`: the image of the points of a block under `h⁻¹` is
  the inverse of their image under `h`.
* `CoreLean.WilsonLoop.LatticeSymm.scale_inv_site_scaleSite`: `k⁻¹ (L h y) = L y`.
* `CoreLean.WilsonLoop.unitTransport_pullback`: `(kV)(y, x) = V(h y, O x)`.
* `CoreLean.WilsonLoop.unitTransportLin_pullback`: `B̃(kV; y, x)(k^*_V B) = B̃(V; h y, O x)(B)`.
* `CoreLean.WilsonLoop.sum_blockPtsNonCentre_ptsP`: the points of a block other than its centre
  are permuted by `O`.

## References

* Core, `def:block-paths`, `def:group-mean`, `def:unit-form`(i), `eq:unit-gauge-fixing`,
  `def:grid-maps`(iii) and the remark after it.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The first order of the transports under the isometries of the torus -/

namespace RetainedSmallField.SignedPerm

open AverageHolo BlockPaths RelativeAverage

/-- **The first order of the transports is transported, from one side** (`def:unit-form`(i), the
remark after `def:grid-maps`): `B̃_{rV}(ry, Px)(B') = B̃_V(y, x)(B)` for the transport `B'` of `B`
at `V`, when the transports from `y` at `V` are good.  Near `B = 0` the moved configurations
`e^{iB} V` stay good (`eventually_goodAt`), `r(e^{iB} V) = e^{iB'} rV` (`moveC_config`), and the
transports agree there (`trans_config_of_goodAt`); the derivatives at `0` agree along the linear
equivalence `B ↦ B'`, with no differentiability.  Upstream's `Btil_config` asks `GoodAt` at `rV`
as well. -/
theorem Btil_config_of_goodAt (P : SignedPerm) {n : ℕ} [NeZero n] (t y : Site n) (V : Config N n)
    (h : ℕ) (x : Pts h) (hg : GoodAt V y h) (B : Form1 N n) :
    RetainedUnit.Btil (P.config t V) (P.apply y + t) h (P.ptsP x) (RetainedUnit.isoForm P t V B) =
      RetainedUnit.Btil V y h x B := by
  have hfg : RetainedUnit.bFun (P.config t V) (P.apply y + t) h (P.ptsP x) ∘ P.isoFormCLE t V
      =ᶠ[𝓝 0] ContinuousLinearEquiv.refl ℂ Mat ∘ RetainedUnit.bFun V y h x := by
    filter_upwards [eventually_goodAt hg] with B' hB'
    simp only [Function.comp_apply, RetainedUnit.bFun, isoFormCLE_apply, ← moveC_config,
      ContinuousLinearEquiv.refl_apply, P.trans_config_of_goodAt t y _ h x hB',
      P.trans_config_of_goodAt t y V h x hg]
  have hd := ContinuousLinearEquiv.fderiv_apply_of_comp_eventuallyEq_comp _ _ hfg B
  rwa [map_zero] at hd

end RetainedSmallField.SignedPerm

/-! ### The points of the blocks and the sites under a symmetry -/

namespace WilsonLoop.LatticeSymm

open BlockPaths

variable {n : ℕ} (h : LatticeSymm n)

/-- The signed permutation of the symmetry of the finer lattice is that of `h`. -/
@[simp]
theorem retainedPerm_scale [NeZero n] (r : ℕ) : (h.scale r).retainedPerm = h.retainedPerm :=
  rfl

/-- **The image of the points of a block under `h⁻¹`** is upstream's inverse `ptsInv` of their
image under `h`. -/
theorem inv_retainedPerm_ptsP {l : ℕ} (x : Pts l) :
    h⁻¹.retainedPerm.ptsP x = h.retainedPerm.ptsInv x := by
  funext μ
  simp [RetainedSmallField.SignedPerm.ptsP, RetainedSmallField.SignedPerm.ptsInv, sign_inv,
    Equiv.Perm.inv_def]

/-- The image under `h⁻¹` of the image under `h` of a point of a block is the point. -/
@[simp]
theorem inv_retainedPerm_ptsP_retainedPerm_ptsP {l : ℕ} (x : Pts l) :
    h⁻¹.retainedPerm.ptsP (h.retainedPerm.ptsP x) = x := by
  rw [inv_retainedPerm_ptsP]
  exact (h.retainedPerm.ptsEquiv l).left_inv x

/-- **`k⁻¹` maps the centre of the block of `h y` to the centre of the block of `y`**:
`(h.scale r)⁻¹ (r h(y)) = r y`. -/
@[simp]
theorem scale_inv_site_scaleSite [NeZero n] (r : ℕ) [NeZero (r * n)] (y : Site n) :
    (h.scale r)⁻¹.site (scaleSite r (h.site y)) = scaleSite r y := by
  rw [← scale_site_scaleSite, site_inv, invSite_site]

end WilsonLoop.LatticeSymm

/-! ### The transports of the blocks and their linear parts under a symmetry -/

namespace WilsonLoop

open BlockPaths RelativeAverage AverageHolo

variable {m L : ℕ} [NeZero m] [NeZero (L * m)]

/-- **The transports of the blocks are carried by the symmetries** (`def:group-mean`(ii), the
remark after `def:grid-maps`): for a symmetry `h` of the block lattice, acting on the unit lattice
as `k = h.scale L`, `(kV)(y, x) = V(h y, O x)` when the transports of the block of `h y` are means
at `V`; `O x` is the point with the offset `O v` from the centre, `v` that of `x`.  Nothing is
asked at `kV` (`SignedPerm.trans_config_of_goodAt`). -/
theorem unitTransport_pullback (h : LatticeSymm m) {V : Config N (L * m)} {y : Site m}
    (hg : GoodAt V (scaleSite L (h.site y)) (L / 2)) (x : blockPts L) :
    unitTransport L (act (h.scale L).bond V) y x =
      unitTransport L V (h.site y) (h.retainedPerm.ptsP x) := by
  have e := (h.scale L)⁻¹.retainedPerm.trans_config_of_goodAt (h.scale L)⁻¹.shift
    (scaleSite L (h.site y)) V (L / 2) (h.retainedPerm.ptsP x) hg
  rw [LatticeSymm.retainedPerm_apply_add_shift, LatticeSymm.scale_inv_site_scaleSite,
    ← LatticeSymm.retainedPerm_scale h L, LatticeSymm.inv_retainedPerm_ptsP_retainedPerm_ptsP,
    ← LatticeSymm.act_bond_eq_config] at e
  exact e

/-- **The linear parts of the transports are carried by the symmetries** (`def:unit-form`(i),
`def:grid-maps`(iii) and the remark after it): for a symmetry `h` of the block lattice, acting on
the unit lattice as `k = h.scale L`, `B̃(kV; y, x)(k^*_V B) = B̃(V; h y, O x)(B)` when the
transports of the block of `h y` are means at `V` (`SignedPerm.Btil_config_of_goodAt`). -/
theorem unitTransportLin_pullback (h : LatticeSymm m) {V : Config N (L * m)} {y : Site m}
    (hg : GoodAt V (scaleSite L (h.site y)) (L / 2)) (x : blockPts L) (B : Form1 N (L * m)) :
    unitTransportLin L (act (h.scale L).bond V) y x ((h.scale L).formPullback V B) =
      unitTransportLin L V (h.site y) (h.retainedPerm.ptsP x) B := by
  have e := (h.scale L)⁻¹.retainedPerm.Btil_config_of_goodAt (h.scale L)⁻¹.shift
    (scaleSite L (h.site y)) V (L / 2) (h.retainedPerm.ptsP x) hg B
  rw [LatticeSymm.retainedPerm_apply_add_shift, LatticeSymm.scale_inv_site_scaleSite,
    ← LatticeSymm.retainedPerm_scale h L, LatticeSymm.inv_retainedPerm_ptsP_retainedPerm_ptsP,
    ← LatticeSymm.act_bond_eq_config, ← LatticeSymm.formPullback_eq_isoForm] at e
  exact e

/-- **The points of a block other than its centre are permuted by the signed permutations**:
`Σ_{x ≠ y} f(O x) = Σ_{x ≠ y} f(x)` (upstream's `SignedPerm.offP_ptsP_ne_zero`). -/
theorem sum_blockPtsNonCentre_ptsP {M : Type*} [AddCommMonoid M]
    (P : RetainedSmallField.SignedPerm) (f : blockPts L → M) :
    ∑ x ∈ blockPtsNonCentre L, f (P.ptsP x) = ∑ x ∈ blockPtsNonCentre L, f x :=
  Finset.sum_equiv (P.ptsEquiv (L / 2)) (fun x ↦ by
    simp [RetainedSmallField.SignedPerm.ptsEquiv, P.offP_ptsP_ne_zero]) fun _ _ ↦ rfl

end WilsonLoop

end CoreLean

end
