module

public import CoreLean.WilsonLoop.Core.MeanTransport

/-!
# Upstream's two rules of transport as rules of this library — `def:transports`

Core `def:transports` (`Continuum Limit Drafts/BALABAN_CORE.tex`) has two rules `𝔱 ∈ {ax, m}` for
the transports `V_𝔱(y, x)` from the centre `y` of a block of order one to its points.  Upstream has
the two names in the type `CoreLean.RetainedGauge.TransportRule`, and the transport
`CoreLean.RetainedGauge.blockTransport` of each in the coordinates of the offsets from the centre.
In this library a rule is a structure (`CoreLean.WilsonLoop.TransportRule`: a transport with its
covariance and its locality), with the instances `TransportRule.ax` and `TransportRule.mean`.

This file maps the two names to the two instances (`TransportRule.ofRetained`), so that a statement
of the Core "for `𝔱 ∈ {ax, m}`" is one with a quantifier over upstream's type, and states the
transports of `ofRetained t` through upstream's of `t`.

## Main definitions

* `CoreLean.WilsonLoop.TransportRule.ofRetained`: the rule `TransportRule.ax` for upstream's
  `.axial` and `TransportRule.mean` for upstream's `.mean`.

## Main statements

* `CoreLean.RetainedGauge.blockTransport_axial`: upstream's axial transport is the value on the
  staircase path of the increasing order.
* `CoreLean.WilsonLoop.TransportRule.ax_transport_eq_blockTransport`: the rule `ax` is upstream's
  rule `.axial`;
  `CoreLean.WilsonLoop.TransportRule.ofRetained_transport_of_meanDomain`: the rule `ofRetained t`
  is upstream's rule `t` on the domain of the mean;
  `CoreLean.WilsonLoop.TransportRule.ofRetained_transport_ofs_blockCentre`: hence at the points of
  upstream's block of the centre of a block with small plaquettes.
* `CoreLean.WilsonLoop.TransportRule.blockTransport_centreChild_congr`: two fields with small
  plaquettes and equal transports in a block have equal transports in upstream's form.
* `CoreLean.WilsonLoop.TransportRule.ofRetained_transportsOne`: the two rules transport the trivial
  field trivially.

## Implementation notes

* **The domain of the mean.**  Upstream's `.mean` is defined for every field, with the logarithm of
  a matrix; `TransportRule.mean` is the Core's mean on the domain of the mean of the radius `ϱ_m`
  and the rule `ax` off it.  The two agree on that domain only, whence the hypotheses.  The rule
  `ax` is upstream's `.axial` at every field.
* **Homes.**  `Scales.blockCentre_centreChild` belongs to `Core/AxialGauge.lean`, next to
  `Scales.blockCentre_blockCentre`; it is here because that file has many dependents.

## References

* Core, `def:transports`, `def:group-mean`, `def:block-paths`(i).
-/

@[expose] public section

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open LatticePaths LatticeKappa BlockPaths BlockHolonomies RelativeAverage

namespace RetainedGauge

variable {n : ℕ} [NeZero n]

/-- **Upstream's axial transport is the value on the staircase path of the increasing order**
(Core, `def:transports`, the rule `ax`): the coordinates with offset `0` contribute no bonds. -/
theorem blockTransport_axial (V : Config N n) (y : Site n) (h : ℕ) (x : Pts h) :
    blockTransport .axial V y h x = V.hol (stair y (offP h x) [0, 1, 2, 3] 0) := by
  change holG V y h x (suppOrd h x) = _
  rw [holG, stair_ordG]
  exact congrArg V.hol (stair_filter y (offP h x) [0, 1, 2, 3] 0).symm

end RetainedGauge

namespace WilsonLoop

open CubeGrid

namespace Scales

variable {S : Scales} {n : ℕ} (hn : n + 1 ≤ S.k)

/-- The centre of the block of order one of a point of `T^{(n+1)}` is the centre of its own
block. -/
theorem blockCentre_centreChild (y : Site (S.cellNum (n + 1))) :
    S.blockCentre n hn (S.centreChild n hn y) = S.centreChild n hn y :=
  congrArg (S.centreChild n hn) (S.parent_centreChild hn y)

end Scales

namespace TransportRule

variable {G : GaugeGroup N} {S : Scales}

/-- **The rule `ax` is upstream's rule `.axial`** (Core, `def:transports`): the axial transport of
a gauge field of `T^{(n)}` to a point `z` is upstream's `RetainedGauge.blockTransport .axial` from
the centre of the block of order one of `z` to the point `Scales.blockPt` of upstream's block. -/
theorem ax_transport_eq_blockTransport {n : ℕ} (hn : n + 1 ≤ S.k) (V : GField G (S.cellNum n))
    (z : Site (S.cellNum n)) :
    (((ax G S).transport n hn V z : G.carrier) : GLN) =
      RetainedGauge.blockTransport .axial V.toConfig (S.blockCentre n hn z) ((S.L - 1) / 2)
        (S.blockPt hn z) := by
  rw [RetainedGauge.blockTransport_axial, S.offP_blockPt]
  rfl

variable {r : ℝ}

variable (S) in
/-- **The rule of upstream's name** (Core, `def:transports`): the rule `TransportRule.ax` for
upstream's `.axial`, and the rule `TransportRule.mean` of the radius of `hr` for upstream's `.mean`.
A statement of the Core for `𝔱 ∈ {ax, m}` is a statement for `ofRetained S hr hG t`, for all
`t : RetainedGauge.TransportRule`. -/
def ofRetained (hr : G.IsLogRadius r) (hG : G.LieInput) : RetainedGauge.TransportRule →
    TransportRule G S
  | .axial => ax G S
  | .mean => mean S hr hG

variable (hr : G.IsLogRadius r) (hG : G.LieInput)

@[simp]
theorem ofRetained_axial : ofRetained S hr hG .axial = ax G S :=
  rfl

@[simp]
theorem ofRetained_mean : ofRetained S hr hG .mean = mean S hr hG :=
  rfl

/-- **The Core's two rules are those of upstream's names**: a rule is `ax` or `m` iff it is
`ofRetained t` for some `t`.  This turns a hypothesis on an abstract rule into one on `t`. -/
theorem eq_ax_or_eq_mean_iff {𝔱 : TransportRule G S} :
    𝔱 = ax G S ∨ 𝔱 = mean S hr hG ↔ ∃ t, ofRetained S hr hG t = 𝔱 := by
  refine ⟨?_, ?_⟩
  · rintro (rfl | rfl)
    exacts [⟨.axial, rfl⟩, ⟨.mean, rfl⟩]
  · rintro ⟨_ | _, rfl⟩
    exacts [.inl rfl, .inr rfl]

/-- **The Core's two rules transport the trivial field trivially.** -/
theorem ofRetained_transportsOne (t : RetainedGauge.TransportRule) :
    (ofRetained S hr hG t).TransportsOne := by
  cases t
  · exact ax_transportsOne
  · exact mean_transportsOne hr hG

/-- **The Core's two rules are upstream's on the domain of the mean** (Core, `def:transports`): at
every gauge field `V` and every point `z` in the domain of the mean of the Core's radius `ϱ_m`, the
transport of `V` to `z` by the rule `ofRetained t` is upstream's `RetainedGauge.blockTransport t`
from the centre of the block of order one of `z` to the point `Scales.blockPt` of upstream's block.
Off this domain the rule `TransportRule.mean` is `ax`, and upstream's `.mean` is upstream's
choice. -/
theorem ofRetained_transport_of_meanDomain (t : RetainedGauge.TransportRule) {n : ℕ}
    (hn : n + 1 ≤ S.k) {V : GField G (S.cellNum n)} {z : Site (S.cellNum n)}
    (hV : S.MeanDomain hn (GaugeGroup.meanRadiusOf r) V.toConfig z) :
    (((ofRetained S hr hG t).transport n hn V z : G.carrier) : GLN) =
      RetainedGauge.blockTransport t V.toConfig (S.blockCentre n hn z) ((S.L - 1) / 2)
        (S.blockPt hn z) := by
  cases t
  · exact ax_transport_eq_blockTransport hn V z
  · exact mean_transport_of_meanDomain hr hG hn hV

/-- **The transports of the Core's two rules to the points of upstream's block** (Core,
`def:transports`; the proof of `lem:axial-smallness`): the rule `ofRetained t` is upstream's rule
`t` at every point `x` of upstream's block of the centre of a block of order one, for every gauge
field whose plaquettes with corners in the block are at most `α` with `√N · 6h² α ≤ ϱ_m`,
`h = (L - 1)/2`: such a field lies in the domain of the mean at the points of the block
(`Scales.meanDomain_of_plaqBoundHS`). -/
theorem ofRetained_transport_ofs_blockCentre (t : RetainedGauge.TransportRule) {n : ℕ}
    (hn : n + 1 ≤ S.k) {V : GField G (S.cellNum n)} {z : Site (S.cellNum n)} {α : ℝ} (hα : 0 ≤ α)
    (hV : PlaqBoundHS V.toConfig (RegB (S.blockCentre n hn z) ((S.L - 1) / 2)) α)
    (hρ : Real.sqrt N * (6 * (((S.L - 1) / 2 : ℕ) : ℝ) ^ 2 * α) ≤ GaugeGroup.meanRadiusOf r)
    (x : Pts ((S.L - 1) / 2)) :
    (((ofRetained S hr hG t).transport n hn V (ofs (S.blockCentre n hn z) (offP _ x)) :
        G.carrier) : GLN) =
      RetainedGauge.blockTransport t V.toConfig (S.blockCentre n hn z) ((S.L - 1) / 2) x := by
  have hx : ∀ μ, (offP _ x μ).natAbs ≤ (S.L - 1) / 2 := fun μ ↦ by
    have := offP_inM _ x μ
    omega
  have hc := S.blockCentre_ofs_blockCentre hn (z := z) hx
  have h := ofRetained_transport_of_meanDomain hr hG t hn
    (z := ofs (S.blockCentre n hn z) (offP _ x))
    (S.meanDomain_of_plaqBoundHS hn V.isGaugeField_toConfig (hc.symm ▸ hV) hα hρ
      ((GaugeGroup.meanRadiusOf_le_inv_1024 r).trans (by norm_num)))
  rwa [hc, S.blockPt_ofs_blockCentre] at h

/-- **Equal transports in upstream's form** (Core, hypothesis (ii) of `lem:axial-smallness`): let
`y` be a point of `T^{(n+1)}`, and let `V`, `V₀` be gauge fields of `T^{(n)}` whose plaquettes in
the block of `y` are at most `α` with `√N · 6h² α ≤ ϱ_m`, `h = (L - 1)/2`.  If the transports by the
rule `ofRetained t` from `y` to the points of the block agree for `V` and `V₀`, so do upstream's
transports by `t` from the centre of the block. -/
theorem blockTransport_centreChild_congr (t : RetainedGauge.TransportRule) {n : ℕ}
    (hn : n + 1 ≤ S.k) {V V₀ : GField G (S.cellNum n)} (y : Site (S.cellNum (n + 1))) {α : ℝ}
    (hα : 0 ≤ α)
    (hV : PlaqBoundHS V.toConfig (RegB (S.centreChild n hn y) ((S.L - 1) / 2)) α)
    (hV₀ : PlaqBoundHS V₀.toConfig (RegB (S.centreChild n hn y) ((S.L - 1) / 2)) α)
    (hρ : Real.sqrt N * (6 * (((S.L - 1) / 2 : ℕ) : ℝ) ^ 2 * α) ≤ GaugeGroup.meanRadiusOf r)
    (htr : ∀ z : Site (S.cellNum n),
        parent (S.cells n (by omega)) (S.cells (n + 1) hn) z = y →
      (ofRetained S hr hG t).transport n hn V z = (ofRetained S hr hG t).transport n hn V₀ z)
    (x : Pts ((S.L - 1) / 2)) :
    RetainedGauge.blockTransport t V.toConfig (S.centreChild n hn y) ((S.L - 1) / 2) x =
      RetainedGauge.blockTransport t V₀.toConfig (S.centreChild n hn y) ((S.L - 1) / 2) x := by
  have hc := S.blockCentre_centreChild hn y
  have e := fun (W : GField G (S.cellNum n)) (hW : PlaqBoundHS W.toConfig
      (RegB (S.centreChild n hn y) ((S.L - 1) / 2)) α) ↦
    ofRetained_transport_ofs_blockCentre hr hG t hn (V := W) (z := S.centreChild n hn y) hα
      (hc.symm ▸ hW) hρ x
  rw [hc] at e
  have hpar : parent (S.cells n (by omega)) (S.cells (n + 1) hn)
      (ofs (S.centreChild n hn y) (offP _ x)) = y := by
    rw [← hc]
    exact (S.parent_ofs_blockCentre hn fun μ ↦ by
      have := offP_inM _ x μ
      omega).trans (S.parent_centreChild hn y)
  exact (e V hV).symm.trans
    ((congrArg (fun g : G.carrier ↦ (g : GLN)) (htr _ hpar)).trans (e V₀ hV₀))

end TransportRule

end WilsonLoop

end CoreLean
