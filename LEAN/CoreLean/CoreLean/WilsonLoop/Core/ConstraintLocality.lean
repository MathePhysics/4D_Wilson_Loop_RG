module

public import CoreLean.WilsonLoop.Core.FieldAverageLocality
public import CoreLean.WilsonLoop.Core.MinimalOrbit
public import CoreLean.WilsonLoop.Core.VariationalCovariance

/-!
# What the constraints `𝔙_W(V)` read of the data, and their invariance under `𝒢_𝐁`

The constraints of the variational problem on a set `W` of fine sites (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:regular-fields`(ii), `def:support`(ii)) are
`M^j(U)(c) = V(c)` at the bonds `c` of the layers `Γ_j` with both ends in `W`, for the field `U`
on `W` continued off `W` by the datum `V₀`.  They read the data `V` only at these bonds and
through the background `V₀` off the bonds of `W`; on a set which contains the blocks of these
bonds (a support), the background does not matter either, by the locality of the iterated
average (`lem:average`(ii), `Core/FieldAverageLocality.lean`).  As the data of a gauge
transformation `u ∈ 𝒢_𝐁` equal the data at the bonds of the layers, `𝔙_W(V^u) = 𝔙_W(V)`: the
step "`u ∈ 𝒢_𝐁`, for which `V^u = V`" of the proof of `lem:problem-covariance`.

## Main definitions

* `CoreLean.WilsonLoop.Data.EqOnLayers`: data which agree at the bonds of the layers with both
  ends in `W`.
* `CoreLean.WilsonLoop.Data.EqOnProblem`: data which agree where the problem on `W` reads them:
  at the bonds of the layers with both ends in `W`, and in their background off the bonds of `W`.

## Main statements

* `CoreLean.WilsonLoop.fieldsWithData_congr`: data which agree where the problem reads them have
  the same constraints `𝔙_W`.
* `CoreLean.WilsonLoop.DomainSeq.ContainsLayerBlocks.fieldAverage_extend_eq`: on a subset of
  `W` which contains the blocks of the bonds of the layers with both ends in it, the average at such
  a bond of a field on `W` does not depend on its continuation off `W`;
  `averages_extend_eqOnLayers`: the same for the data `Data.averages`.
* `CoreLean.WilsonLoop.DomainSeq.ContainsLayerBlocks.fieldsWithData_congr`: on such a set, data
  which agree at the bonds of the layers with both ends in it have the same constraints `𝔙_W`,
  whatever their backgrounds.
* `CoreLean.WilsonLoop.Data.eqOnLayers_gauge_of_mem_detGauges`: for `2L ≤ RM` and `u ∈ 𝒢_𝐁`,
  `V^u` agrees with `V` at the bonds of the layers.
* `CoreLean.WilsonLoop.fieldsWithData_gauge_of_mem_detGauges`: `𝔙_W(V^u) = 𝔙_W(V)` for
  `u ∈ 𝒢_𝐁`.

## Implementation notes

The two congruences `fieldsWithData_congr` and `DomainSeq.ContainsLayerBlocks.fieldsWithData_congr`
are independent: the first asks the backgrounds to agree off the bonds of `W` and nothing of `W`,
the second asks nothing of the backgrounds and that `W` contain the blocks of its layer bonds.
The first serves the covariance of the minimiser in the axial gauge
(`Core/AxialMinimiserCovariance.lean`), the second the invariance under `𝒢_𝐁`, whose elements
need not fix the background.

## References

* Core, `def:regular-fields`(ii), `def:support`(ii), `lem:average`(ii), the proof of
  `lem:problem-covariance`.
-/

@[expose] public section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} {hr : G.IsLogRadius r} {D : DomainSeq S e he R}
  {W : Finset (Site S.size)} {V V' V'' : Data G S}

/-! ### Data which agree where the problem reads them -/

omit [CompactSpace G.carrier] in
/-- **Data which agree at the bonds of the layers in `W`** (Core, `def:regular-fields`(ii),
`def:support`(ii)): `V` and `V'` agree at the bonds of the layers of `D` with both ends in `W`, at
which the constraints `𝔙_W` read the data. -/
structure Data.EqOnLayers (D : DomainSeq S e he R) (W : Finset (Site S.size)) (V V' : Data G S) :
    Prop where
  /-- The data agree on the bonds of the layers with both ends in `W`. -/
  layer : ∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, (S.cells j hj).centre b.2 ∈ W →
    (S.cells j hj).centre (b.2 + unit _ b.1) ∈ W → V j b.1 b.2 = V' j b.1 b.2

namespace Data.EqOnLayers

omit [CompactSpace G.carrier] in
@[refl]
theorem refl (D : DomainSeq S e he R) (W : Finset (Site S.size)) (V : Data G S) :
    V.EqOnLayers D W V :=
  ⟨fun _ _ _ _ _ _ ↦ rfl⟩

omit [CompactSpace G.carrier] in
@[symm]
theorem symm (h : V.EqOnLayers D W V') : V'.EqOnLayers D W V :=
  ⟨fun j hj b hb h1 h2 ↦ (h.layer j hj b hb h1 h2).symm⟩

omit [CompactSpace G.carrier] in
theorem trans (h : V.EqOnLayers D W V') (h' : V'.EqOnLayers D W V'') :
    V.EqOnLayers D W V'' :=
  ⟨fun j hj b hb h1 h2 ↦ (h.layer j hj b hb h1 h2).trans (h'.layer j hj b hb h1 h2)⟩

end Data.EqOnLayers

omit [CompactSpace G.carrier] in
/-- **Data which agree where the variational problem on `W` reads them** (Core,
`def:regular-fields`(ii), `def:support`(ii)): `V` and `V'` agree on the bonds of the layers of `D`
with both ends in `W` (the constraints `𝔙_W`, `Data.EqOnLayers`), and their datum `V₀` agrees off
the bonds of `W` (the background by which a field on `W` is continued).  The minimiser reads the
data only there and through their regularity (`axialMinimiser_congr`). -/
structure Data.EqOnProblem (D : DomainSeq S e he R) (W : Finset (Site S.size)) (V V' : Data G S) :
    Prop extends V.EqOnLayers D W V' where
  /-- The data `V₀` agree off the bonds of `W`. -/
  background : ∀ b ∉ bondsIn W, V.background b.1 b.2 = V'.background b.1 b.2

namespace Data.EqOnProblem

omit [CompactSpace G.carrier] in
@[refl]
theorem refl (D : DomainSeq S e he R) (W : Finset (Site S.size)) (V : Data G S) :
    V.EqOnProblem D W V :=
  ⟨.refl D W V, fun _ _ ↦ rfl⟩

omit [CompactSpace G.carrier] in
@[symm]
theorem symm (h : V.EqOnProblem D W V') : V'.EqOnProblem D W V :=
  ⟨h.toEqOnLayers.symm, fun b hb ↦ (h.background b hb).symm⟩

omit [CompactSpace G.carrier] in
theorem trans (h : V.EqOnProblem D W V') (h' : V'.EqOnProblem D W V'') :
    V.EqOnProblem D W V'' :=
  ⟨h.toEqOnLayers.trans h'.toEqOnLayers, fun b hb ↦ (h.background b hb).trans (h'.background b hb)⟩

end Data.EqOnProblem

/-! ### What the constraints read -/

/-- **The constraints `𝔙_W(V)` read the data only where the problem does** (Core,
`def:regular-fields`(ii), `def:support`(ii)): data which agree on the bonds of the layers with both
ends in `W` and off the bonds of `W` have the same fields with these data. -/
theorem fieldsWithData_congr (h : V.EqOnProblem D W V') :
    fieldsWithData hr D W V = fieldsWithData hr D W V' := by
  ext U
  simp only [fieldsWithData, Set.mem_ofPred_eq, SupportField.extend_congr_background h.background U]
  refine forall₄_congr fun j hj b hb ↦ forall₂_congr fun h1 h2 ↦ ?_
  rw [h.layer j hj b hb h1 h2]

variable (hr) in
/-- **The averages on the layers do not see the continuation off `W`** (Core,
`def:regular-fields`(ii), `def:support`(ii), with `lem:average`(ii)): if `Y ⊆ W` contains the blocks
of the bonds of the layers with both ends in `Y`, the average `M^j` at such a bond of a field on `W`
continued off `W` by any background is the same.  For `Y = W` these are the averages which the
constraints of `𝔙_W(V)` read. -/
theorem DomainSeq.ContainsLayerBlocks.fieldAverage_extend_eq {Y : Finset (Site S.size)}
    (hY : D.ContainsLayerBlocks Y) (hYW : Y ⊆ W) (U : SupportField G W) (B B' : GField G S.size)
    {j : ℕ} {hj : j ≤ S.k} {b : Fin 4 × Site (S.cellNum j)} (hb : b ∈ D.layerBonds j hj)
    (hb₁ : (S.cells j hj).centre b.2 ∈ Y) (hb₂ : (S.cells j hj).centre (b.2 + unit _ b.1) ∈ Y) :
    fieldAverage S hr j hj (U.extend B) b.1 b.2 = fieldAverage S hr j hj (U.extend B') b.1 b.2 :=
  fieldAverage_apply_congr_of_bondCells S hr hj b fun _ _ hx hx' ↦
    SupportField.extend_congr B B' U (mem_bondsIn.2 ⟨hYW (hY j hj b hb hb₁ hb₂ hx),
      hYW (hY j hj b hb hb₁ hb₂ hx')⟩)

variable (hr) in
/-- **The averages of two continuations agree on the layers** (Core, `def:support`(ii),
`lem:average`(ii)): `fieldAverage_extend_eq` for the data `M^j` of the two fields. -/
theorem DomainSeq.ContainsLayerBlocks.averages_extend_eqOnLayers {Y : Finset (Site S.size)}
    (hY : D.ContainsLayerBlocks Y) (hYW : Y ⊆ W) (U : SupportField G W) (B B' : GField G S.size) :
    (Data.averages hr (U.extend B)).EqOnLayers D Y (Data.averages hr (U.extend B')) :=
  ⟨fun j hj b hb h₁ h₂ ↦ by
    rw [Data.averages_apply_of_le hr _ hj, Data.averages_apply_of_le hr _ hj]
    exact hY.fieldAverage_extend_eq hr hYW U B B' hb h₁ h₂⟩

/-- **On a support, `𝔙_W(V)` depends only on the data at the bonds of the layers in `W`** (Core,
`def:regular-fields`(ii), `def:support`(ii)): on a set `W` which contains the blocks of the bonds
of the layers with both ends in it (a support, `DomainSeq.ContainsLayerBlocks`), data which agree
at these bonds (`Data.EqOnLayers`) have the same fields `𝔙_W`, whatever their backgrounds. -/
theorem DomainSeq.ContainsLayerBlocks.fieldsWithData_congr (hW : D.ContainsLayerBlocks W)
    (h : V.EqOnLayers D W V') : fieldsWithData hr D W V = fieldsWithData hr D W V' := by
  ext U
  simp only [fieldsWithData, Set.mem_ofPred_eq]
  refine forall₄_congr fun j hj b hb ↦ forall₂_congr fun hb₁ hb₂ ↦ ?_
  rw [hW.fieldAverage_extend_eq hr subset_rfl U V.background V'.background hb hb₁ hb₂,
    h.layer j hj b hb hb₁ hb₂]

/-! ### The invariance under `𝒢_𝐁` -/

omit [CompactSpace G.carrier] in
/-- **The data at the bonds of the layers are invariant under `𝒢_𝐁`** (Core, the proof of
`lem:problem-covariance`: "`u ∈ 𝒢_𝐁`, for which `V^u = V`"): for `2L ≤ RM` and `u ∈ 𝒢_𝐁`,
`V^u(c) = V(c)` at every bond `c` of a layer, both ends of `c` being centres of cubes of the
determining set (`DomainSeq.apply_centre_eq_one_of_mem_detGauges_of_mem_layerBonds`). -/
theorem Data.gauge_apply_of_mem_detGauges_of_mem_layerBonds (hRM : 2 * S.L ≤ R * S.L ^ e)
    (V : Data G S) {u : GaugeTransform G.carrier S.size} (hu : u ∈ D.detGauges G) {j : ℕ}
    {hj : j ≤ S.k} {b : Fin 4 × Site (S.cellNum j)} (hb : b ∈ D.layerBonds j hj) :
    V.gauge u j b.1 b.2 = V j b.1 b.2 := by
  obtain ⟨h₁, h₂⟩ := DomainSeq.apply_centre_eq_one_of_mem_detGauges_of_mem_layerBonds hRM hu hb
  simp only [Data.gauge, hj, ↓reduceDIte, GField.gauge_eq_smul, GaugeTransform.smul_apply,
    GaugeTransform.ofFun_apply, h₁, h₂, inv_one, one_mul, mul_one]

omit [CompactSpace G.carrier] in
/-- **`V^u = V` on the layers for `u ∈ 𝒢_𝐁`** (Core, the proof of `lem:problem-covariance`): for
`2L ≤ RM` and `u ∈ 𝒢_𝐁`, the data `V^u` and `V` agree at the bonds of the layers
(`Data.EqOnLayers`), for every set `W`. -/
theorem Data.eqOnLayers_gauge_of_mem_detGauges (hRM : 2 * S.L ≤ R * S.L ^ e) (V : Data G S)
    {u : GaugeTransform G.carrier S.size} (hu : u ∈ D.detGauges G) :
    (V.gauge u).EqOnLayers D W V :=
  ⟨fun _ _ _ hb _ _ ↦ V.gauge_apply_of_mem_detGauges_of_mem_layerBonds hRM hu hb⟩

variable (hr) in
/-- **The constraints are invariant under `𝒢_𝐁`** (Core, the last sentence of the proof of
`lem:problem-covariance`: "`u ∈ 𝒢_𝐁`, for which `V^u = V`", on a support by `thm:support`): for a
set `W` which contains the blocks of the bonds of the layers with both ends in it (in particular a
support) and `2L ≤ RM`, `𝔙_W(V^u) = 𝔙_W(V)` for every `u ∈ 𝒢_𝐁`.

The data agree at the bonds of the layers (`Data.eqOnLayers_gauge_of_mem_detGauges`), and the
averages of the bonds with both ends in `W` read the field on `W` only
(`DomainSeq.ContainsLayerBlocks.fieldsWithData_congr`), so the continuation of the field by `V₀`
or by `(V^u)₀` off `W` does not matter.  The torus analogue is
`CoreLean.RetainedGauge.layerData_gauge_fixing_determining`
(`CoreLean/RetainedLandauBoxAxial.lean`), used in the same way in
`CoreLean.RetainedVariational.retained_problem_covariance`. -/
theorem fieldsWithData_gauge_of_mem_detGauges (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hW : D.ContainsLayerBlocks W) (V : Data G S) {u : GaugeTransform G.carrier S.size}
    (hu : u ∈ D.detGauges G) : fieldsWithData hr D W (V.gauge u) = fieldsWithData hr D W V :=
  hW.fieldsWithData_congr (V.eqOnLayers_gauge_of_mem_detGauges hRM hu)

end WilsonLoop

end CoreLean
