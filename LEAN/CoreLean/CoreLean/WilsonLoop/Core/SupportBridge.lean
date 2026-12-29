module

public import CoreLean.RetainedBasePairSetting
public import CoreLean.RetainedSupportInner
public import CoreLean.WilsonLoop.Core.FittingSequences
public import CoreLean.WilsonLoop.Core.MinimalOrbit
public import CoreLean.WilsonLoop.Core.RegularDataBridge

/-!
# Our supports as upstream's supports — reblocking, the wide collar, regular data

Upstream states the variational problem on a support of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:support`, `thm:support`) for a sequence
`S : SeqDom` with the block size exactly `M₁ = L^{m₁}` (`S.mM = m₁`) and a set `W` of points of
the torus with the collar `R₂ M₁ a₁` about `Ω₁`
(`CoreLean.RetainedVariational.RetainedSupportWideCollar`); this is the Core's wording ("a
sequence of domains with the block size `M₁`").  Our statements (`CoreLean.WilsonLoop.FitsBlock`,
`CoreLean.WilsonLoop.HoldsOnSupportsAt`) range over the sequences with a block size `M ≥ M₁`
and their supports `DomainSeq.Support` (`Core/SequenceSupport.lean`), a `Finset` of fine sites.
This file provides the bridges between the shapes.

* **Reblocking** (the first remark after `thm:minimiser`): a sequence with the block size
  `M = L^e ≥ M₁ = L^{e'}` and the separation `R` is one with the block size `M₁` and the
  separation `R L^{e - e'}`, with the same domains (`DomainSeq.reblock`, `Core/Sequence.lean`).
  It is upstream's `CoreLean.WalkLocal.retainedBaseReblock` (`DomainSeq.toSeqDom_reblock`).
  Every notion of the variational problem reads a sequence through its domains only, so it is
  unchanged by reblocking (`DomainSeq.isCritical_reblock_iff`, …).
* **The wide collar**: the closed union of the cells of a support for `R₂` has upstream's wide
  collar for every `R₂' < R₂` (`DomainSeq.Support.retainedSupportWideCollar`), and the fine sites
  of that union are the transported support (`DomainSeq.ef_preimage_toTorus`), the set on which
  our fields are upstream's supported configurations (`Core/SupportedConfigBridge.lean`).
* **Upstream's hypotheses**: `CoreLean.WilsonLoop.UpstreamSupportAt` bundles the hypotheses of
  upstream's theorems on a support (the scale factor, the block size, the separation, the wide
  collar), stated for a set of fine sites; `DomainSeq.Support.upstreamSupportAt` gives them for a
  fitting sequence reblocked to `M₁` and the transported support.
* **Regular data**: on a support for `M₁ ≥ L`, our regular data are upstream's
  `SupportedRegularData` (`DomainSeq.Support.isRegularData_iff`, from
  `isRegularData_iff_supportedRegularData`, `Core/RegularDataBridge.lean`).

## Main definitions

* `CoreLean.WilsonLoop.UpstreamSupportAt T L m₁ R₂ X`: `T` and the set `X` of fine sites satisfy
  the hypotheses of upstream's theorems on a support for `L`, `M₁ = L^{m₁}` and `R₂`.

* `CoreLean.WilsonLoop.HoldsOnCollaredAt κ L P`: `P D W` holds for every sequence `D` with the
  scale factor `L` and `κ L ≤ R L^e`, and every set `W` with upstream's collar.

## Main statements

* `CoreLean.WilsonLoop.UpstreamSupportAt.mono`: upstream's hypotheses are monotone in `R₂`.
* `CoreLean.WilsonLoop.DomainSeq.toSeqDom_reblock`: `(D.reblock e' _).toSeqDom` is upstream's
  `retainedBaseReblock D.toSeqDom e' _ _`.
* `CoreLean.WilsonLoop.DomainSeq.isRegularData_reblock_iff`,
  `regularFields_reblock`, `fieldsWithData_reblock`, `isCritical_reblock_iff`,
  `isMinimal_reblock_iff`, `detGauges_reblock`: the variational problem is unchanged.
* `CoreLean.WilsonLoop.DomainSeq.ef_preimage_toTorus`: the fine sites of upstream's lattice in
  the closed union of the cells of `W` are the transported `W`.
* `CoreLean.WilsonLoop.DomainSeq.Support.retainedSupportWideCollar`: upstream's wide collar for
  every `R₂' < R₂`.
* `CoreLean.WilsonLoop.DomainSeq.Support.upstreamSupportAt`: a support for `R₂' > R₂` of a
  sequence which fits `M₁` and `R₂'`, reblocked to `M₁`, satisfies upstream's hypotheses for `R₂`.
* `CoreLean.WilsonLoop.DomainSeq.Support.isRegularData_iff`: on a support for `M₁ ≥ L`, regular
  data are upstream's regular supported data, for `2L ≤ RM` and `ε₁ ≤ α_M`.

## Implementation notes

* **Why `R₂' < R₂`.**  `def:support` asks that `W` contain the points at the distance at most
  `R₂ M₁ a₁` from `Ω₁`, and upstream's `RetainedSupportWideCollar` that the points outside `W`
  lie at a distance greater than `R₂ M₁ a₁`.  On the sites the two agree (the distances of the
  closed unions of cells are integers in units of `a₀`), but our `DistGE` bounds the distance of
  the cells of `Wᶜ` and `Ω₁` only from below (`Scales.le_dist_of_distGE`), which gives upstream's
  strict inequality for every smaller constant.  The statements of the Core and ours choose `R₂`
  (`∃`), so a proof on our supports for `R₂ + 1` from upstream's theorem for `R₂` loses nothing.
* **Definitional equalities.**  `DomainSeq.reblock` keeps the field `Ω`, and our notions read
  `Ω` only, so the invariance lemmas are `rfl`; `toSeqDom_reblock` is `rfl` too.

## References

* Core, `def:sequence`, `def:support`, `thm:minimiser` and the first remark after it,
  `thm:support`.
-/

@[expose] public section

open Set

namespace CoreLean

namespace WilsonLoop

/-- **The hypotheses of upstream's theorems on a support** (Core, `thm:support`, in upstream's
form, e.g. `CoreLean.RetainedVariational.RetainedSupportedCriticalRegularTheorem`): the sequence
`T` has the scale factor `L`, the block size exactly `M₁ = L^{m₁}` and a separation `R ≥ R₂`, and
the set `X` of fine sites is upstream's support `T.ef ⁻¹' W` of a set `W` of points of the torus
with the wide collar `R₂ M₁ a₁` about `Ω₁`.

Upstream's theorems quantify over `W` and read the fine sites `T.ef ⁻¹' W`; stating the hypotheses
for `X` lets a user pass the transported support `Site.cast _ '' W` of our fields
(`CoreLean.WilsonLoop.DomainSeq.Support.upstreamSupportAt`) without rewriting the types of the
configurations on it. -/
structure UpstreamSupportAt (T : Lattices.SeqDom) (L m₁ R₂ : ℕ)
    (X : Set (Site (SequenceAverages.N0 T))) : Prop where
  /-- The scale factor is `L`. -/
  L_eq : T.L = L
  /-- The block size is `M₁ = L^{m₁}`. -/
  mM_eq : T.mM = m₁
  /-- The separation is at least `R₂`. -/
  le_R : R₂ ≤ T.R
  /-- `X` is the set of the fine sites of a set of the torus with the wide collar `R₂ M₁ a₁`. -/
  exists_wideCollar : ∃ W, RetainedVariational.RetainedSupportWideCollar T m₁ R₂ W ∧ T.ef ⁻¹' W = X

namespace UpstreamSupportAt

variable {T : Lattices.SeqDom} {L m₁ R₂ : ℕ} {X : Set (Site (SequenceAverages.N0 T))}

/-- `2L ≤ RM₁` for upstream's hypotheses with `R₂ ≥ 2L`. -/
theorem two_mul_L_le (h : UpstreamSupportAt T L m₁ R₂ X) (hR : 2 * L ≤ R₂) :
    2 * T.L ≤ T.R * T.L ^ T.mM := by
  rw [h.L_eq]
  exact (hR.trans h.le_R).trans (Nat.le_mul_of_pos_right _ (pow_pos (h.L_eq ▸ T.Lpos) _))

/-- **Monotonicity in the separation**: upstream's hypotheses for `R₂` give those for every
`R₂' ≤ R₂` (a wider collar is a collar). -/
theorem mono (h : UpstreamSupportAt T L m₁ R₂ X) {R₂' : ℕ} (hR : R₂' ≤ R₂) :
    UpstreamSupportAt T L m₁ R₂' X := by
  obtain ⟨W, hW, hX⟩ := h.exists_wideCollar
  refine ⟨h.L_eq, h.mM_eq, hR.trans h.le_R, W, fun x hx y hy ↦ ?_, hX⟩
  refine lt_of_le_of_lt ?_ (hW x hx y hy)
  gcongr
  exact (Lattices.sp_pos T.Lpos 1).le

end UpstreamSupportAt

/-- **A property holds on every set with upstream's collar** (the hypotheses under which the
Core's lemmas on the variational problem on a set `W` of fine sites are stated, `def:support`,
`thm:support`, and the form of upstream's theorems on a support): `P D W` holds for every sequence
of domains `D` with the scale factor `L` and `κ L ≤ R L^e`, and every set `W` of fine sites with
the collar of the constraints (`CoreLean.RetainedVariational.SupportCollar`, read on upstream's
fine sites of `D.toSeqDom`).  The Core's standing hypothesis is `κ = 2` (`lem:layer-bonds`);
upstream's covariance of criticality on a support asks `κ = 4`.  The supports of `def:support`
have the collar (`CoreLean.WilsonLoop.DomainSeq.Support.retainedSupportWideCollar`). -/
def HoldsOnCollaredAt (κ L : ℕ) (P : DomainSeq.SupportPred) : Prop :=
  ∀ ⦃S : Scales⦄ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R] (D : DomainSeq S e he R)
    (W : Finset (Site S.size)), S.L = L → κ * S.L ≤ R * S.L ^ e →
    RetainedVariational.SupportCollar D.toSeqDom
      (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) → P D W

namespace HoldsOnCollaredAt

variable {κ L : ℕ} {P P' : DomainSeq.SupportPred}

/-- **Monotonicity**: a property which holds on every set with the collar for `κ L ≤ R L^e`
holds, and so does every weaker property, for every `κ' ≥ κ`. -/
theorem mono (h : HoldsOnCollaredAt κ L P)
    (hP : ∀ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R)
      (W : Finset (Site S.size)), P D W → P' D W)
    {κ' : ℕ} (hκ : κ ≤ κ') : HoldsOnCollaredAt κ' L P' :=
  fun _ _ _ _ _ D W hL hRM hW ↦
    hP D W (h D W hL ((Nat.mul_le_mul_right _ hκ).trans hRM) hW)

/-- Two properties which hold on every set with the collar hold together. -/
theorem and (h : HoldsOnCollaredAt κ L P) (h' : HoldsOnCollaredAt κ L P') :
    HoldsOnCollaredAt κ L fun D W ↦ P D W ∧ P' D W :=
  fun _ _ _ _ _ D W hL hRM hW ↦ ⟨h D W hL hRM hW, h' D W hL hRM hW⟩

end HoldsOnCollaredAt

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) {e' : ℕ}
  (he' : e' ≤ e)

/-- **Our reblocking is upstream's** `CoreLean.WalkLocal.retainedBaseReblock`: the sequence on
the torus of the reblocked sequence is the reblocked sequence on the torus. -/
theorem toSeqDom_reblock [NeZero R] :
    (D.reblock e' he').toSeqDom =
      WalkLocal.retainedBaseReblock D.toSeqDom e' he' (WalkLocal.retained_base_cells he') :=
  rfl

/-! ### The variational problem does not see the block size

Every notion of the variational problem reads a sequence of domains through its domains `Ω_j`
only, so it is the same for a sequence and for its reblocking (`DomainSeq.reblock` keeps `Ω`);
the lemmas of this section are `rfl`. -/

section Problem

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
  (W : Finset (Site S.size)) (hG : G.LieInput)

/-- The bonds of the layer `Γ_j` do not depend on the block size. -/
@[simp]
theorem layerBonds_reblock (j : ℕ) (hj : j ≤ S.k) :
    (D.reblock e' he').layerBonds j hj = D.layerBonds j hj :=
  rfl

/-- The plaquettes of the layer `Γ_j` do not depend on the block size. -/
@[simp]
theorem layerPlaquettes_reblock (j : ℕ) (hj : j ≤ S.k) :
    (D.reblock e' he').layerPlaquettes j hj = D.layerPlaquettes j hj :=
  rfl

/-- The layer `Γ_j` (`eq:layers`) does not depend on the block size. -/
@[simp]
theorem layer_reblock (j : ℕ) (hj : j ≤ S.k) : (D.reblock e' he').layer j hj = D.layer j hj :=
  rfl

/-- Regular data (`def:regular-data`) do not depend on the block size. -/
@[simp]
theorem isRegularData_reblock_iff (V : Data G S) (ε₁ : ℝ) :
    IsRegularData hr (D.reblock e' he') W V ε₁ ↔ IsRegularData hr D W V ε₁ :=
  Iff.rfl

omit [CompactSpace G.carrier] in
/-- The regular fields `𝔘_W(α)` (`def:regular-fields`) do not depend on the block size. -/
@[simp]
theorem regularFields_reblock (α : ℝ) :
    regularFields (D.reblock e' he') W hG α = regularFields D W hG α :=
  rfl

/-- The fields with the data `V`, `𝔙_W(V)` (`def:minimal`), do not depend on the block size. -/
@[simp]
theorem fieldsWithData_reblock (V : Data G S) :
    fieldsWithData hr (D.reblock e' he') W V = fieldsWithData hr D W V :=
  rfl

/-- The constraint set `𝔘_W(α) ∩ 𝔙_W(V)` does not depend on the block size. -/
@[simp]
theorem constraintSet_reblock (α : ℝ) (V : Data G S) :
    constraintSet hr (D.reblock e' he') W hG α V = constraintSet hr D W hG α V :=
  rfl

/-- The minimal fields (`def:minimal`(ii)) do not depend on the block size. -/
@[simp]
theorem isMinimal_reblock_iff (ε₀ : ℝ) (V : Data G S) (U : SupportField G W) :
    IsMinimal hr (D.reblock e' he') W hG ε₀ V U ↔ IsMinimal hr D W hG ε₀ V U :=
  Iff.rfl

/-- The critical fields (`def:minimal`(i)) do not depend on the block size. -/
@[simp]
theorem isCritical_reblock_iff [NeZero R] (ε₀ : ℝ) (V : Data G S) (U : SupportField G W) :
    IsCritical hr (D.reblock e' he') W hG ε₀ V U ↔ IsCritical hr D W hG ε₀ V U :=
  Iff.rfl

omit [CompactSpace G.carrier] in
variable (G) in
/-- The gauge transformations trivial on the determining set, `𝒢_𝐁`, do not depend on the block
size. -/
@[simp]
theorem detGauges_reblock : (D.reblock e' he').detGauges G = D.detGauges G :=
  rfl

end Problem

/-! ### The wide collar -/

variable [NeZero R]

/-- **The fine sites of the closed union of the cells of `W` are the transported `W`**: upstream's
support `D.toSeqDom.ef ⁻¹' W'` of a set `W'` of the torus, for `W'` the closed union of the cells
of `W`, is the set `Site.cast _ '' W` on which our fields on `W` are upstream's supported
configurations (`SupportField.toSupported`). -/
theorem ef_preimage_toTorus (W : Finset (Site S.size)) :
    D.toSeqDom.ef ⁻¹' S.toTorus W = Site.cast D.size_eq_N0 '' (W : Set (Site S.size)) := by
  ext x
  rw [Site.mem_image_cast, Finset.mem_coe, ← Scales.emb_mem_toTorus, ← D.ef_eq_emb]
  rfl

variable {D} in
/-- **A support has upstream's wide collar** (`def:support`): the closed union of the cells of a
support for `M₁ = L^{eM₁}` and `R₂` has the collar of the width `R₂' M₁ a₁` about `Ω₁` of
upstream's `RetainedSupportWideCollar`, for every `R₂' < R₂` (see the implementation notes). -/
theorem Support.retainedSupportWideCollar {eM₁ : ℕ} {heM₁ : eM₁ ≤ S.mT + S.k} {R₂ : ℕ}
    (W : D.Support eM₁ heM₁ R₂) {R₂' : ℕ} (hR : R₂' < R₂) :
    RetainedVariational.RetainedSupportWideCollar D.toSeqDom eM₁ R₂' (S.toTorus W.sites) := by
  intro x hx y hy
  have hd := Scales.le_dist_of_distGE W.distGE_compl (S.compl_toTorus_subset _ hx) hy
  have hpos : 0 < (S.L : ℝ) ^ eM₁ * S.L * Lattices.eta S.L S.k :=
    mul_pos (by have := S.L_pos; positivity) (Lattices.eta_pos S.L_pos)
  have hlt := mul_lt_mul_of_pos_right (show (R₂' : ℝ) < R₂ by exact_mod_cast hR) hpos
  refine lt_of_lt_of_le ?_ hd
  change (R₂' : ℝ) * (S.L : ℝ) ^ eM₁ * Lattices.sp S.L S.k 1 < _
  rw [Lattices.sp_eq_natCast_mul_eta, pow_one]
  push_cast
  linarith

/-! ### Regular data on a support -/

namespace Support

variable {D} {eM₁ : ℕ} {heM₁ : eM₁ ≤ S.mT + S.k} {R₂ : ℕ}

/-- **Regular data on a support are upstream's regular supported data** (Core, `def:regular-data`
on a support, `thm:support`): on a support for `M₁ = L^{eM₁}`, `eM₁ ≥ 1` (the Core has
`M₁ ≥ L²`), of a sequence with `2L ≤ RM`, and for `ε₁ ≤ α_M` (`lem:average-domain`(i)), the data
are regular on the support if and only if upstream's data `V.toLayer` are
`SupportedRegularData` on the transported support. -/
theorem isRegularData_iff {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) (W : D.Support eM₁ heM₁ R₂) (heM₁1 : 1 ≤ eM₁)
    (hRM : 2 * S.L ≤ R * S.L ^ e) {V : Data G S} {ε₁ : ℝ} (hε : ε₁ ≤ avgDomainConst N r S.L) :
    IsRegularData hr D W.sites V ε₁ ↔
      RetainedVariational.SupportedRegularData D.toSeqDom
        (Site.cast D.size_eq_N0 '' (W.sites : Set (Site S.size))) (V.toLayer D) ε₁ :=
  isRegularData_iff_supportedRegularData_of_le_avgDomainConst hr hRM W.Ω_one_subset
    (W.isUnion_grid_one heM₁1) hε

/-- **A support satisfies upstream's hypotheses** (Core, the first remark after `thm:minimiser`,
`def:support`, `thm:support`): for a sequence which fits `M₁ = L^{eM₁}` and `R₂'`, and a support
`W` of it for `M₁` and `R₂'`, the sequence reblocked to `M₁` and the transported support satisfy
the hypotheses of upstream's theorems on a support for `M₁` and every `R₂ < R₂'`. -/
theorem upstreamSupportAt {L : ℕ} (hD : D.FitsBlock L eM₁ R₂) (W : D.Support eM₁ heM₁ R₂)
    {R₂' : ℕ} (hR : R₂' < R₂) :
    UpstreamSupportAt (D.reblock eM₁ hD.eM₁_le).toSeqDom L eM₁ R₂'
      (Site.cast (D.reblock eM₁ hD.eM₁_le).size_eq_N0 '' (W.sites : Set (Site S.size))) where
  L_eq := hD.L_eq
  mM_eq := rfl
  le_R := hR.le.trans hD.le_reblock_R
  exists_wideCollar := ⟨_, (W.reblock hD.eM₁_le).retainedSupportWideCollar hR,
    ef_preimage_toTorus _ _⟩

end Support

/-- `20 M₁ a_k < ℓ_𝕋` for a fitting sequence reblocked to `M₁`, in upstream's form. -/
theorem FitsBlock.ten_mul_lt_toSeqDom_reblock {L eM₁ R₂ : ℕ} {D : DomainSeq S e he R}
    (hD : D.FitsBlock L eM₁ R₂) :
    10 * (D.reblock eM₁ hD.eM₁_le).toSeqDom.L ^ (D.reblock eM₁ hD.eM₁_le).toSeqDom.mM <
      (D.reblock eM₁ hD.eM₁_le).toSeqDom.L ^ (D.reblock eM₁ hD.eM₁_le).toSeqDom.mT :=
  hD.L_eq ▸ hD.ten_mul_lt

end DomainSeq

end WilsonLoop

end CoreLean
