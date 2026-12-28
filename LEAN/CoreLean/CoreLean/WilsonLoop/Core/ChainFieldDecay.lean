module

public import CoreLean.WilsonLoop.Core.BoundaryFieldSecond
public import CoreLean.WilsonLoop.Core.BoundaryFieldThird
public import CoreLean.WilsonLoop.Core.BoxWeightLocality
public import CoreLean.WilsonLoop.Core.SiteDistanceBoundary

/-!
# The decay of the fields of the chain away from the treated components — `lem:kept-anchors`

A field with parameters whose constraint field lives on the bonds which begin in a set `T`, and
whose source term, if it has one, decays from `T`, decays from `T` itself: at every site `z`

  `N(H; z) + [H]_β(z) ≤ K e^{-½δ₅ d(z, T)}`

in the norms of `eq:unit-norms`.  This is the first step of the proof of `lem:kept-anchors`(i)
(Core, `Continuum Limit Drafts/BALABAN_CORE.tex`).  For the fields `𝐇₃`, `𝐇'₂`, `𝐇'₁` of the chain
`T` is the union `𝒵` of all treated components, and `d` is the weighted distance of the new
sequence, for all three fields.

The Core uses this bound twice: in `lem:kept-anchors`(i) for the sources `eq:chain-sources` of the
chain far from `𝒵`, and here also for the data of the links of the body on their outer bonds, in the
number `ω'_T` of `prop:lumped-real` (`MinimiserConstants.exists_bondDeviation_outerData_le`).

## The rate

The kernels of `prop:parameter-field`(v), (vii) decay at the rate `δ₅ = θ/2`.

* The constraint field enters through a sum over its bonds, and the sum of `eq:summation` with
  `α = ½` takes half of the rate.  This is the only loss.
* The source term enters through a supremum `sup_{y'} e^{-δ₅ d(y, y')} ‖𝔣‖_{y'}`.  If `𝔣` itself
  decays from `T` at the rate `δ₅`, then so does this supremum, by the triangle inequality, with the
  same constant: a supremum of a product of two decays keeps the rate, where a sum would not.

So the three fields have the same rate `½δ₅`.  In particular nothing is lost from link to link: a
field of the chain enters the later ones only through the pair at which they are formed, and not
through their constraint fields, which vanish off the bonds in `𝒵` for every link, nor through the
source of `𝐇₁`, which lives next to `𝒲₂ ⊂ 𝒵`.

## The hypotheses

The hypotheses on the three fields are among those of `lem:boundary-field-first`,
`lem:boundary-field-second` and `lem:boundary-field-third`, taken near the sites of `V` instead of
the sites near the boundary of the domain.  The smallness of the constraint fields with the room `a`
is the first conclusion of the theorems on these lemmas
(`MinimiserConstants.IsFreeDataConstants.exists_firstField_boundary`,
`Label.AreSmallOld.exists_secondField_boundary_firstConfig`,
`Label.AreSmallOld.exists_unit_thirdField_le`), and all of them hold together at the trivial pair
(`Label.AreSmallOld.firstField_boundary_hypotheses_one` and the two like it).

## Main definitions

* `LocalisedSetting.UnitDecaysFrom`: the bound `N(H; z) + [H]_β(z) ≤ K e^{-δ d(z, T)}`.
* `fieldDecayConst`: the number `K_𝐇 / c₁₂`, which depends on `L` and on the numbers `C₁₉`, `δ₅` of
  `prop:parameter-field` only.

## Main statements

* `DomainSeq.decaysFrom_paramCubeField`, `DomainSeq.decaysFrom_paramCubeSourceField`: the decay in
  the norms of the blocks, from the smallness condition of `prop:parameter-field`(iii), (vii) only.
* `LocalisedSetting.unitDecaysFrom_of_decaysFrom`: from the norms of the blocks to those of
  `eq:unit-norms`.
* `LocalisedSetting.unitDecaysFrom_paramCubeField`,
  `LocalisedSetting.unitDecaysFrom_paramCubeSourceField`: the general statement.
* `Label.AreSmallOld.unitDecaysFrom_firstField`, `.unitDecaysFrom_secondField`,
  `.unitDecaysFrom_thirdField`: the three fields of the chain.
* `LocalisedSetting.UnitDecaysFrom.exp_mul_le`: the weighted suprema of `eq:chain-sources` of such a
  field.

## References

* Core `lem:kept-anchors`(i), `eq:chain-sources`, `prop:parameter-field`(iii), (v), (vii),
  `eq:summation`, `def:chain-fields`, `eq:cut-source-supposition`, `eq:unit-norms`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks Lattices SeqDom SequenceAverages SequenceIndex Transports WalkFamilies
  WalkLocal

open scoped Label

/-! ### The weighted distance near a site -/

/-- **The weighted distance near a site** (Core, `def:distance`): the sites within `c a_m` of a site
`x` of the layer `m` are at a weighted distance of at most `4 c L` from it, if `(c + 1) L ≤ R M`.
Next to `x` the scale is at least `m - 1`.  From upstream's `SeqDom.dF_le_near`. -/
theorem DomainSeq.siteDist_le_of_dinf_le {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R]
    (D : DomainSeq S e he R) {c : ℕ} (hRM : (c + 1) * S.L ≤ R * S.L ^ e) {x y : Site S.size}
    (hxy : dinf x y ≤ c * S.L ^ D.toDomSeq.sc x) : D.siteDist x y ≤ 4 * c * S.L := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have h := D.toSeqDom.dF_le_near (c := c + 1) (by exact_mod_cast hRM) (x.cast D.size_eq_N0)
    (y.cast D.size_eq_N0) (by
      rw [D.sc_toSeqDom_cast, dinf_cast]
      have h₁ : (dinf x y : ℝ) ≤ c * (S.L : ℝ) ^ D.toDomSeq.sc x := by exact_mod_cast hxy
      have h₂ : (0 : ℝ) < (S.L : ℝ) ^ D.toDomSeq.sc x := by positivity
      have h₃ : (D.toSeqDom.L : ℝ) = S.L := rfl
      rw [h₃]
      exact h₁.trans_lt (by linarith))
  rw [D.sc_toSeqDom_cast, show (D.toSeqDom.L : ℝ) = S.L from rfl] at h
  refine h.trans ?_
  have h₁ := D.toSeqDom.d1_le_four_dinf (x.cast D.size_eq_N0) (y.cast D.size_eq_N0)
  rw [dinf_cast] at h₁
  set j := D.toDomSeq.sc x
  have h₂ : (d1 (x.cast D.size_eq_N0) (y.cast D.size_eq_N0) : ℝ) ≤ 4 * (c * (S.L : ℝ) ^ j) := by
    exact_mod_cast h₁.trans (Nat.mul_le_mul_left 4 hxy)
  have h₃ : (S.L : ℝ) ^ j ≤ S.L * (S.L : ℝ) ^ (j - 1) := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ hL₁ (by omega)
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ 4 * (c * (S.L : ℝ) ^ j) := h₂
    _ ≤ 4 * (c * (S.L * (S.L : ℝ) ^ (j - 1))) := by gcongr
    _ = _ := by ring

/-! ### The functions of a sequence, from the smallness of their data -/

namespace ParameterFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {T : SeqDom} {m n : ℕ} {κ : ℝ}
  {E : ParameterFamilies T hG m n κ} {Yc : Set (Tor (ellT T.L T.mT))}
  {σ : Finset (Tor (ellT T.L T.mT))} {s : Tor (ellT T.L T.mT) → ℂ} {Φ : Quad T N}
  {𝔧 : Form1 N (SequenceAverages.N0 T)} {𝔟 : LBond T → Matrix (Fin N) (Fin N) ℂ}
  {a d r ρ : ℝ} {y : Bp T} {D : Bp T → ℝ}

/-- The sequence of a family of functions has a block size of at least `2`. -/
theorem two_le_L (E : ParameterFamilies T hG m n κ) : 2 ≤ T.L := by
  by_contra! h
  have := (E.hM).trans (Nat.pow_le_pow_left (Nat.le_of_lt_succ h) T.mM)
  simp at this

/-- The number `c₁₂` is nonnegative, if there are small data. -/
theorem IsSmallData.c₁₂_nonneg (h : E.IsSmallData Yc σ a 𝔟) (ha : 0 ≤ a) : 0 ≤ E.c₁₂ :=
  (mul_nonneg (by positivity) (retainedTripleSetLayerNorm_nonneg _ _ (fun _ ↦ zero_le_one) _)).trans
    h.le

/-- The number `c₁₂` is nonnegative, if there are small data and a small source. -/
theorem IsSmallSource.c₁₂_nonneg (h : E.IsSmallSource Yc σ s Φ a 𝔧 𝔟) (ha : 0 ≤ a) : 0 ≤ E.c₁₂ :=
  (mul_nonneg (by positivity) (add_nonneg
    (retainedTripleSetLayerNorm_nonneg _ _ (fun _ ↦ zero_le_one) _)
    (landauFieldNorm_nonneg _ _ (fun _ ↦ zero_le_one) _))).trans h.le

/-- Data which are small with the room `a` on the rows of `Z` can be cut off to these rows: the new
data have the size `c₁₂ e^{-112κ}/a` in the units on all rows, and they do not vanish only where the
given ones do not. -/
private theorem exists_rowsOf_eq {Z : Set (Tor (ellT T.L T.mT))} (ha : 0 < a)
    (h : a * Real.exp (112 * κ) * retainedTripleSetLayerNorm Z (fun _ ↦ 1) (rowsOf Z 𝔟) ≤ r) :
    ∃ 𝔟' : LBond T → Matrix (Fin N) (Fin N) ℂ, rowsOf Z 𝔟' = rowsOf Z 𝔟 ∧
      (∀ c, 𝔟' c ≠ 0 → 𝔟 c ≠ 0) ∧ 0 ≤ r / (a * Real.exp (112 * κ)) ∧
        ∀ c, c.ac * ‖𝔟' c‖ ≤ r / (a * Real.exp (112 * κ)) := by
  classical
  have hle := (le_div_iff₀' (mul_pos ha (Real.exp_pos (112 * κ)))).2 h
  have hr := (retainedTripleSetLayerNorm_nonneg Z _ (fun _ ↦ zero_le_one) _).trans hle
  refine ⟨fun c ↦ if c.1.2.1 ∈ Z then 𝔟 c else 0, funext fun c ↦ ite_eq_left c.prop,
    fun c hc h₀ ↦ hc (by simp [h₀]), hr, fun c ↦ ?_⟩
  dsimp only
  split_ifs with hc
  · simpa [retainedAverageLayerWeight, rowsOf] using
      (retainedTripleSetLayerNorm_le _ _ _ hr).1 hle ⟨c, hc⟩
  · simpa using hr

/-- **The function `𝓗°(s; 𝔟)` far from its data, for data which are small with the room `a`** (Core
`prop:parameter-field`(iii), (v), with `eq:summation`): `yNorm_field_le` with the size
`c₁₂ e^{-112κ}/a` of the data on the rows of the function. -/
theorem yNorm_field_le_of_isSmallData (h : E.IsDefinedAt Yc σ s Φ) (ha : 1 ≤ a)
    (h𝔟 : E.IsSmallData Yc σ a 𝔟)
    (hd : ∀ c, c.1.2.1 ∈ region T m n Yc σ → 𝔟 c ≠ 0 → d ≤ dB T (layerInitialCenter c) y) :
    yNorm Φ.U E.β (E.field Yc σ s Φ 𝔟) y ≤ E.C₁₉ *
      (8 * summationC1 T.L (1 / 2) (E.θ / 2) * (E.c₁₂ / a) * Real.exp (-(E.θ / 4 * d))) := by
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hκ := Real.exp_pos (112 * κ)
  have hnorm := retainedTripleSetLayerNorm_nonneg (ZSigma E.hD m n Yc σ) (fun _ ↦ 1)
    (fun _ ↦ zero_le_one) (rowsOf _ 𝔟)
  obtain ⟨𝔟', hrows, h₀, hr, h𝔟'⟩ := exists_rowsOf_eq ha₀ h𝔟.le
  have hfield : E.field Yc σ s Φ 𝔟' = E.field Yc σ s Φ 𝔟 := by
    simp only [field, solution, sourceSolution, hrows]
  rw [← hfield]
  refine (yNorm_field_le h ⟨fun c hc ↦ ?_, ?_⟩ hr (fun c _ ↦ h𝔟' c)
    fun c hc hc₀ ↦ hd c hc (h₀ c hc₀)).trans_eq (by field_simp)
  · rw [show 𝔟' c = 𝔟 c from congrFun hrows ⟨c, hc⟩]
    exact h𝔟.mem c hc
  · rw [hrows]
    refine le_trans ?_ h𝔟.le
    gcongr

/-- **The function `𝓗_𝔧(s; 𝔟)` far from its data and its source, for data which are small with the
room `a`** (Core `prop:parameter-field`(vii), with `eq:summation`): `yNorm_sourceSolution_le` with
the size `c₁₂ e^{-112κ}/a` of the data on the rows of the function. -/
theorem yNorm_sourceSolution_le_of_isSmallSource (h : E.IsDefinedAt Yc σ s Φ) (ha : 1 ≤ a)
    (h𝔟 : E.IsSmallSource Yc σ s Φ a 𝔧 𝔟)
    (hd : ∀ c, c.1.2.1 ∈ region T m n Yc σ → 𝔟 c ≠ 0 → d ≤ dB T (layerInitialCenter c) y)
    (hρ : 0 ≤ ρ) (hD : ∀ y', D y ≤ dB T y' y + D y')
    (h𝔧 : ∀ y', yNorm Φ.U E.β (E.force Yc σ s Φ 𝔧).val y' ≤
      ρ * Real.exp (-(E.θ / 2 * D y'))) :
    yNorm Φ.U E.β (E.sourceSolution Yc σ s Φ 𝔧 𝔟).val y ≤ E.C₁₉ *
      (8 * summationC1 T.L (1 / 2) (E.θ / 2) * (E.c₁₂ / a) * Real.exp (-(E.θ / 4 * d)) +
        Real.exp (112 * κ) * ρ * Real.exp (-(E.θ / 2 * D y))) := by
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hκ := Real.exp_pos (112 * κ)
  have hnorm := retainedTripleSetLayerNorm_nonneg (ZSigma E.hD m n Yc σ) (fun _ ↦ 1)
    (fun _ ↦ zero_le_one) (rowsOf _ 𝔟)
  have hsrc := landauFieldNorm_nonneg Φ.U (fun _ ↦ 1) (fun _ ↦ zero_le_one)
    (E.force Yc σ s Φ 𝔧).val
  obtain ⟨𝔟', hrows, h₀, hr, h𝔟'⟩ := exists_rowsOf_eq ha₀
    ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hsrc) (by positivity)).trans h𝔟.le)
  have hfield : E.sourceSolution Yc σ s Φ 𝔧 𝔟' = E.sourceSolution Yc σ s Φ 𝔧 𝔟 := by
    simp only [sourceSolution, hrows]
  rw [← hfield]
  refine (yNorm_sourceSolution_le h ⟨fun c hc ↦ ?_, ?_⟩ hr (fun c _ ↦ h𝔟' c)
    (fun c hc hc₀ ↦ hd c hc (h₀ c hc₀)) hρ hD h𝔧).trans_eq (by field_simp)
  · rw [show 𝔟' c = 𝔟 c from congrFun hrows ⟨c, hc⟩]
    exact h𝔟.mem c hc
  · rw [hrows]
    refine le_trans ?_ h𝔟.le
    gcongr

end ParameterFamilies

/-! ### The fields on the cubes, in the norms of the blocks -/

namespace DomainSeq

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {C : CubeSystem} {e R n : ℕ}
  {he : e ≤ C.mT} [NeZero R] {D : DomainSeq C.toScales e he R} {hn : n ≤ C.k} {κ : ℝ}
  {E : ParameterFamilies D.toSeqDom hG C.eM n κ} {A₀ B : Finset (C.pi n hn).Idx}
  {s : (C.pi n hn).Idx → ℂ} {F : PairFrame N C.size} {𝔧 : Form1 N C.size}
  {𝔟 : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ} {a ρ : ℝ} {T T' : Finset (Site C.size)}

omit [NeZero N] in
/-- A form which decays from a set decays from every larger set. -/
theorem DecaysFrom.mono {U : Config N (SequenceAverages.N0 D.toSeqDom)} {β δ : ℝ}
    {f : Form1 N (SequenceAverages.N0 D.toSeqDom)} (h : D.DecaysFrom T U β δ ρ f) (hT : T ⊆ T') :
    D.DecaysFrom T' U β δ ρ f := fun y t ht ↦ h y t fun v hv ↦ ht v (hT hv)

omit [NeZero N] in
/-- The weighted distance of a point of the determining set from the first end of a bond of the
layers. -/
private theorem dB_layerInitialCenter (hR : 12 * C.L ≤ R) (c : LBond D.toSeqDom)
    (y : Bp D.toSeqDom) : dB D.toSeqDom (layerInitialCenter c) y = D.toSeqDom.dF y.1
      (((C.cells c.scale c.2.1).centre (D.lbondSite c)).cast D.size_eq_N0) := by
  have hRM : C.L ≤ R * C.L ^ e := by nlinarith [Nat.pow_pos (n := e) C.L_pos]
  rw [dB, (layerInitialCenter_val _ hRM c).trans (D.initialFine_eq_cast_levelEmbedding c)]
  exact D.toSeqDom.dF_comm _ _

/-- **The field `𝓗°(s; 𝔟)` on the cubes decays from its constraint field** (Core, the proof of
`lem:kept-anchors`(i), from `eq:parameter-decay` and `eq:summation`), in the norms of the blocks and
in the frame of the pair.  Let `𝔟` be zero on the bonds of the cubes of the field which do not begin
in `T`, and small with the room `a`: `a e^{112κ}‖𝔟‖ ≤ c₁₂`.  Then the field is at most
`8 C₁₉ c₁(½, δ₅) (c₁₂/a) e^{-½δ₅ d(y, T)}`, `δ₅ = θ/2`. -/
theorem decaysFrom_paramCubeField (h : D.IsCubeFieldDefined E A₀ s F B) (ha : 1 ≤ a)
    (h𝔟 : D.IsSmallCubeData E A₀ s F a 𝔟)
    (hT : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈
      (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s) → 𝔟 c ≠ 0 →
        (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈ T) :
    D.DecaysFrom T (F.config.cast D.size_eq_N0) E.β (E.θ / 4)
      (E.C₁₉ * (8 * summationC1 C.L (1 / 2) (E.θ / 2) * (E.c₁₂ / a)))
      (AdF1 (F.toGauge D)⁻¹ (Form1.cast D.size_eq_N0 (D.paramCubeField E A₀ s F 𝔟))) := by
  intro y t ht
  rw [paramCubeField, Form1.cast_cast, Form1.cast_rfl, ParameterFamilies.framedField,
    ParameterFamilies.AdF1_inv_AdF1]
  refine (ParameterFamilies.yNorm_field_le_of_isSmallData (d := t) h.isDefinedAt ha h𝔟
    fun c hc h₀ ↦ ?_).trans_eq (by rw [mul_assoc E.C₁₉]; rfl)
  rw [dB_layerInitialCenter (R := R) (show 12 * C.L ≤ R from E.hR)]
  exact ht _ (hT c (centre_mem_of_mem_region hc) (ParameterFamilies.ne_zero_of_gaugeRow_ne_zero h₀))

/-- **The function `𝓗_𝔧(s; 𝔟)` on the cubes decays from its constraint field and its source** (Core,
the proof of `lem:kept-anchors`(i), from `eq:parameter-source-decay` and `eq:summation`): as
`decaysFrom_paramCubeField`, with a source term which decays from `T` at the rate `δ₅` with the
number `ρ` (`eq:cut-source-supposition`).  The bound has the summand `C₁₉ e^{112κ} ρ`, and the rate
is `½δ₅` as without a source: the source term enters through a supremum, which keeps all of the rate
`δ₅`. -/
theorem decaysFrom_paramCubeSourceField (h : D.IsCubeFieldDefined E A₀ s F B) (ha : 1 ≤ a)
    (h𝔟 : D.IsSmallCubeSource E A₀ s F a 𝔧 𝔟)
    (hT : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈
      (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s) → 𝔟 c ≠ 0 →
        (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈ T)
    (hρ : 0 ≤ ρ)
    (h𝔧 : D.DecaysFrom T (F.config.cast D.size_eq_N0) E.β (E.θ / 2) ρ (D.cubeForce E A₀ s F 𝔧)) :
    D.DecaysFrom T (F.config.cast D.size_eq_N0) E.β (E.θ / 4)
      (E.C₁₉ * (8 * summationC1 C.L (1 / 2) (E.θ / 2) * (E.c₁₂ / a) + Real.exp (112 * κ) * ρ))
      (AdF1 (F.toGauge D)⁻¹
        (Form1.cast D.size_eq_N0 (D.paramCubeSourceField E A₀ s F 𝔧 𝔟))) := by
  intro y t ht
  have hθ := E.hθ
  have hC := E.hC
  have hself : dB D.toSeqDom y y = 0 := D.toSeqDom.dF_self _
  -- the distances are nonnegative, so that we may take `t ≥ 0`
  set t' := max t 0
  have ht' : ∀ v ∈ T, t' ≤ D.toSeqDom.dF y.1 (v.cast D.size_eq_N0) := fun v hv ↦
    max_le (ht v hv) (D.toSeqDom.dF_nonneg _ _)
  rw [paramCubeSourceField, Form1.cast_cast, Form1.cast_rfl, ParameterFamilies.framedSourceSolution,
    ParameterFamilies.AdF1_inv_AdF1]
  refine (ParameterFamilies.yNorm_sourceSolution_le_of_isSmallSource (d := t)
    (D := fun y' ↦ t' - dB D.toSeqDom y' y) h.isDefinedAt ha h𝔟 (fun c hc h₀ ↦ ?_) hρ
    (fun y' ↦ by rw [hself]; linarith) fun y' ↦ h𝔧 y' _ fun v hv ↦ ?_).trans ?_
  · rw [dB_layerInitialCenter (R := R) (show 12 * C.L ≤ R from E.hR)]
    exact ht _
      (hT c (centre_mem_of_mem_region hc) (ParameterFamilies.ne_zero_of_gaugeRow_ne_zero h₀))
  · have h₁ := D.toSeqDom.dF_triangle y.1 y'.1 (v.cast D.size_eq_N0)
    have h₂ : dB D.toSeqDom y' y = D.toSeqDom.dF y.1 y'.1 := D.toSeqDom.dF_comm _ _
    linarith [ht' v hv]
  · have h₁ : Real.exp (-(E.θ / 2 * (t' - dB D.toSeqDom y y))) ≤ Real.exp (-(E.θ / 4 * t)) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      rw [hself]
      nlinarith [le_max_left t 0, le_max_right t 0]
    rw [mul_assoc E.C₁₉, add_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left h₁ (by positivity))) hC

end DomainSeq

/-! ### The norms `N(H; z) + [H]_β(z)` -/

namespace LocalisedSetting

section Defs

variable {N : ℕ} {S : Scales} {e e' e₁ : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {he₁ : e₁ ≤ S.mT}
  {R R' R₁ : ℕ} [NeZero R₁]

/-- **The field `H` decays from the set `T` at the sites of `V`** (Core, the proof of
`lem:kept-anchors`(i)): at every site `z` of `V`

  `N(H; z) + [H]_β(z) ≤ K e^{-δ d(z, T)}`,

formed with the gauge field `U` and in the units of the sequence `𝔖.D` of the field, for the
weighted distance `d` of a sequence `D₁`, which is another one in general: for the fields of the
chain it is the new sequence.  The distance `d(z, T)` is the largest number `t` with `t ≤ d(z, v)`
for all `v ∈ T`, as in `DomainSeq.DecaysFrom`; for the empty set `T` the field vanishes on `V`. -/
def UnitDecaysFrom (𝔖 : LocalisedSetting he R he' R') (D₁ : DomainSeq S e₁ he₁ R₁)
    (V T : Finset (Site S.size)) (β δ K : ℝ) (U : Config N S.size) (H : Form1 N S.size) : Prop :=
  ∀ z ∈ V, ∀ t : ℝ, (∀ v ∈ T, t ≤ D₁.siteDist z v) →
    unitNorm U H (𝔖.D.spacingAt z) z + 𝔖.unitHolder β U H z ≤ K * Real.exp (-(δ * t))

variable {𝔖 : LocalisedSetting he R he' R'} {D₁ : DomainSeq S e₁ he₁ R₁}
  {V T : Finset (Site S.size)} {β δ K : ℝ} {U : Config N S.size} {H : Form1 N S.size}

/-- The decay with a larger constant. -/
theorem UnitDecaysFrom.mono_const (h : 𝔖.UnitDecaysFrom D₁ V T β δ K U H) {K' : ℝ} (hK : K ≤ K') :
    𝔖.UnitDecaysFrom D₁ V T β δ K' U H := fun z hz t ht ↦
  (h z hz t ht).trans (mul_le_mul_of_nonneg_right hK (Real.exp_nonneg _))

/-- **The sources of the chain far from the treated components** (Core, the proof of
`lem:kept-anchors`(i): "since `½δ_⋆d(x, z) + ½δ₅d(z, 𝒵) ≥ ½δ'd(x, 𝒵)` by the triangle inequality"):
the terms of the weighted suprema `sup_z e^{-δ₂ d₂(x, z)} (N(H; z) + [H]_β(z))` of
`eq:chain-sources`, where `δ₂` stands for the rate `½δ_⋆`, are at most `K e^{-ε d(x, T)}` for
`ε ≤ min(δ₂, δ)`, for a field which decays from `T` at the rate `δ`, and for the weighted distance
`d₂` of a sequence with smaller domains than `D₁`, which is not smaller than `d`. -/
theorem UnitDecaysFrom.exp_mul_le (h : 𝔖.UnitDecaysFrom D₁ V T β δ K U H) (hK : 0 ≤ K) {ε δ₂ : ℝ}
    (hε₀ : 0 ≤ ε) (hε : ε ≤ δ) (hε₂ : ε ≤ δ₂) {e₂ R₂ : ℕ} {he₂ : e₂ ≤ S.mT} [NeZero R₂]
    {D₂ : DomainSeq S e₂ he₂ R₂} (hD₂ : ∀ i, D₂.Ω i ⊆ D₁.Ω i) {x z : Site S.size} (hz : z ∈ V)
    {t : ℝ} (ht : ∀ v ∈ T, t ≤ D₁.siteDist x v) :
    Real.exp (-δ₂ * D₂.siteDist x z) *
      (unitNorm U H (𝔖.D.spacingAt z) z + 𝔖.unitHolder β U H z) ≤ K * Real.exp (-(ε * t)) := by
  have h₁ := h z hz (max (t - D₁.siteDist x z) 0) fun v hv ↦ max_le
    (by linarith [ht v hv, D₁.siteDist_triangle x z v]) (D₁.siteDist_nonneg _ _)
  refine (mul_le_mul_of_nonneg_left h₁ (Real.exp_nonneg _)).trans ?_
  rw [mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK
  have h₂ := DomainSeq.siteDist_le_of_Ω_subset hD₂ x z
  have h₃ := D₁.siteDist_nonneg x z
  have h₄ : ε * D₁.siteDist x z ≤ δ₂ * D₂.siteDist x z :=
    mul_le_mul hε₂ h₂ h₃ (hε₀.trans hε₂)
  have h₅ := mul_le_mul_of_nonneg_right hε (le_max_right (t - D₁.siteDist x z) 0)
  have h₆ := mul_le_mul_of_nonneg_left (le_max_left (t - D₁.siteDist x z) 0) hε₀
  linarith

end Defs

variable {N : ℕ} {C : CubeSystem} {e e' e₁ R R' R₁ : ℕ} {he : e ≤ C.mT} {he' : e' ≤ C.mT}
  {he₁ : e₁ ≤ C.mT} [NeZero R] [NeZero R₁] {𝔖 : LocalisedSetting (S := C.toScales) he R he' R'}
  {D : DomainSeq C.toScales e he R} {D₁ : DomainSeq C.toScales e₁ he₁ R₁}
  {V V' T : Finset (Site C.size)} {U : Config N C.size} {α β : ℝ} {A' H : Form1 N C.size}
  {F : PairFrame N C.size}

/-- **The decay in the norms of the blocks is one in the norms of `eq:unit-norms`** (Core, "The
comparison of the two norms" in the proof of `lem:boundary-field-first`).  Let the transform of `H`
into the frame `F` decay from `T` at the rate `δ` with the constant `b`, in the norms of the blocks
at the configuration of the frame.  Let this configuration be `e^{ia₀A'}U` over a gauge field `U`
near `V`, that is on a set `V'` which contains the sites within `a_m + 1` of every site of `V`, in
its layer `m`, with `a‖A'‖` and `a²‖∇_U A'‖` at most `α ≤ 1` there.  Then `H' = Ad_k⁻¹H` decays from
`T` at the sites of `V` with the constant `(18 + 25000L⁴) e^{δ(8L + 2)} b`, also for the weighted
distance of a sequence with larger domains.  The factor `e^{δ(8L + 2)}` comes from the block norms
near `z` which `[H']_β(z)` reads: their blocks are at a weighted distance of at most `8L + 2`. -/
theorem unitDecaysFrom_of_decaysFrom (h𝔖 : 𝔖.D = D) (hD₁ : ∀ i, D.Ω i ⊆ D₁.Ω i) (hL : 2 ≤ C.L)
    (hR : 3 * C.L ≤ R) (hU : U.IsGaugeField) (hβ₀ : 0 ≤ β) (hβ : β ≤ 1) (hα : α ≤ 1)
    (hF : F.IsOverOn D U α A' V')
    (hV : ∀ z ∈ V, ∀ x, dinf z x ≤ C.L ^ D.toDomSeq.sc z + 1 → x ∈ V') {δ b : ℝ}
    (hb : 0 ≤ b) (h : D.DecaysFrom T (F.config.cast D.size_eq_N0) β δ b
      (AdF1 (F.toGauge D)⁻¹ (Form1.cast D.size_eq_N0 H))) :
    𝔖.UnitDecaysFrom D₁ V T β δ
      ((18 + 25000 * C.L ^ 4) * (Real.exp (δ * (8 * C.L + 2)) * b)) U (AdF1 F.gauge⁻¹ H) := by
  intro z hz t ht
  rw [congrArg (·.spacingAt z) h𝔖]
  refine (𝔖.unit_le_of_yNorm h𝔖 hL (by omega) hU hβ₀ hβ hα
    (fun μ x hx ↦ hF.config_eq x (hV z hz x hx) μ) (fun μ x hx ↦ hF.norm_le x (hV z hz x hx) μ)
    (fun i x hx ↦ hF.norm_gradU_le x (hV z hz x hx) i)
    (b := Real.exp (δ * (8 * C.L + 2)) * b * Real.exp (-(δ * t))) (by positivity)
    fun x hx ↦ ?_).trans_eq (by ring)
  refine (h _ (t - (8 * C.L + 2)) fun v hv ↦ ?_).trans_eq ?_
  · have h₁ : D.toSeqDom.dF (blkPt (x.cast D.size_eq_N0)).1 (v.cast D.size_eq_N0) =
        D.siteDist (SmallFieldBlocks.bc D.toDomSeq x) v :=
      congrArg (D.toSeqDom.dF · (v.cast D.size_eq_N0)) (D.bc_toSeqDom_cast x)
    have h₂ : D.siteDist z x ≤ 4 * (2 : ℕ) * C.L := by
      refine D.siteDist_le_of_dinf_le (hR.trans (Nat.le_mul_of_pos_right _
        (Nat.pow_pos C.L_pos))) (hx.trans ?_)
      have := Nat.pow_pos (n := D.toDomSeq.sc z) C.L_pos
      omega
    push_cast at h₂
    have h₃ := D.siteDist_bc_le x
    have h₄ := D.siteDist_triangle z x v
    have h₅ := D.siteDist_triangle x (SmallFieldBlocks.bc D.toDomSeq x) v
    have h₆ := (ht v hv).trans (DomainSeq.siteDist_le_of_Ω_subset hD₁ z v)
    rw [h₁]
    linarith
  · rw [mul_right_comm, ← Real.exp_add, mul_comm b]
    ring_nf

end LocalisedSetting

/-- **The constant of the decay of the fields of the chain** (Core, the proof of
`lem:kept-anchors`(i)): `K_𝐇 = K c₁₂` with this number `K`, which depends on `L` and on the numbers
`C₁₉` and `δ₅ = θ/2` of `prop:parameter-field` only, hence on `L`, `G` and `β_d`.  The Core has
`2C₁₉(16c₁(½, δ₅) + 1)`; the first two factors here come from the comparison of the norms of the
blocks with those of `eq:unit-norms` (`LocalisedSetting.unitDecaysFrom_of_decaysFrom`). -/
def fieldDecayConst (L : ℕ) (C₁₉ θ : ℝ) : ℝ :=
  (18 + 25000 * L ^ 4) * (Real.exp (θ / 4 * (8 * L + 2)) *
    (C₁₉ * (8 * summationC1 L (1 / 2) (θ / 2) + 1)))

/-- The constant of the decay is nonnegative. -/
theorem fieldDecayConst_nonneg (L : ℕ) {C₁₉ : ℝ} (h : 0 ≤ C₁₉) (θ : ℝ) :
    0 ≤ fieldDecayConst L C₁₉ θ := by
  have := summationC1_nonneg L (1 / 2) (θ / 2)
  unfold fieldDecayConst
  positivity

namespace LocalisedSetting

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {C : CubeSystem}
  {e e' e₁ R R' R₁ n : ℕ} {he : e ≤ C.mT} {he' : e' ≤ C.mT} {he₁ : e₁ ≤ C.mT} [NeZero R]
  [NeZero R₁] {𝔖 : LocalisedSetting (S := C.toScales) he R he' R'}
  {D : DomainSeq C.toScales e he R} {D₁ : DomainSeq C.toScales e₁ he₁ R₁}
  {V V' T : Finset (Site C.size)} {U : Config N C.size} {α κ a ρ : ℝ} {A' 𝔧 : Form1 N C.size}
  {F : PairFrame N C.size} {hn : n ≤ C.k} {E : ParameterFamilies D.toSeqDom hG C.eM n κ}
  {A₀ B : Finset (C.pi n hn).Idx} {s : (C.pi n hn).Idx → ℂ}
  {𝔟 : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}

section Field

variable (h𝔖 : 𝔖.D = D) (hD₁ : ∀ i, D.Ω i ⊆ D₁.Ω i) (hU : U.IsGaugeField) (hβ : E.β ≤ 1)
  (hα : α ≤ 1) (hF : F.IsOverOn D U α A' V')
  (hV : ∀ z ∈ V, ∀ x, dinf z x ≤ C.L ^ D.toDomSeq.sc z + 1 → x ∈ V')
  (h : D.IsCubeFieldDefined E A₀ s F B) (ha : 1 ≤ a)
  (hT : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈
    (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s) → 𝔟 c ≠ 0 →
      (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈ T)
include h𝔖 hD₁ hU hβ hα hF hV h ha hT

/-- **A field with parameters decays from its constraint field** (Core, the proof of
`lem:kept-anchors`(i)).  Let the field `H = 𝓗°(s; 𝔟)` be defined at a frame `F`, with a constraint
field `𝔟` which is small with the room `a ≥ 1`, `a e^{112κ}‖Ad_k⁻¹𝔟‖ ≤ c₁₂`, and which vanishes on
the bonds of the cubes of the field which do not begin in the set `T`.  Let the configuration of the
frame be `e^{ia₀A'}U` over a gauge field `U` near `V`, with `a‖A'‖` and `a²‖∇_U A'‖` at most `1`.
Then at the sites `z` of `V` the field `H' = Ad_k⁻¹H` of the frame satisfies

  `N(H'; z) + [H']_β(z) ≤ K (c₁₂/a) e^{-½δ₅ d(z, T)}`, `δ₅ = θ/2`,

for the weighted distance `d` of any sequence with larger domains than that of the field.

* The constant `K` (`fieldDecayConst`) depends on `L`, `C₁₉` and `δ₅` only.  The size of the data
  enters through `a`: data of size `r₀` in the units have the room `a = c₁₂ e^{-112κ}/r₀`
  (`DomainSeq.IsSmallCubeData.of_le`), so that `K c₁₂/a = K e^{112κ} r₀`.
* The rate is half of the rate `δ₅` of the kernel, because of the sum over the bonds of `𝔟`. -/
theorem unitDecaysFrom_paramCubeField (h𝔟 : D.IsSmallCubeData E A₀ s F a 𝔟) :
    𝔖.UnitDecaysFrom D₁ V T E.β (E.θ / 4) (fieldDecayConst C.L E.C₁₉ E.θ * (E.c₁₂ / a)) U
      (AdF1 F.gauge⁻¹ (D.paramCubeField E A₀ s F 𝔟)) := by
  have hc := summationC1_nonneg C.L (1 / 2) (E.θ / 2)
  have hC := E.hC
  have hc₁₂ := h𝔟.c₁₂_nonneg (zero_le_one.trans ha)
  have hR : 12 * C.L ≤ R := E.hR
  refine (unitDecaysFrom_of_decaysFrom h𝔖 hD₁ E.two_le_L (by omega) hU E.hβ hβ hα hF hV
    (by positivity) (DomainSeq.decaysFrom_paramCubeField h ha h𝔟 hT)).mono_const ?_
  calc _ ≤ (18 + 25000 * (C.L : ℝ) ^ 4) * (Real.exp (E.θ / 4 * (8 * C.L + 2)) * (E.C₁₉ *
        ((8 * summationC1 C.L (1 / 2) (E.θ / 2) + 1) * (E.c₁₂ / a)))) := by gcongr; linarith
    _ = _ := by unfold fieldDecayConst; ring

/-- **A field with parameters and a source decays from its constraint field and its source** (Core,
the proof of `lem:kept-anchors`(i)): as `unitDecaysFrom_paramCubeField` for the function
`H = 𝓗_𝔧(s; 𝔟)`, with a source term which decays from `T` in the frame, at the rate `δ₅` with the
number `ρ` (`eq:cut-source-supposition`):

  `N(H'; z) + [H']_β(z) ≤ K (c₁₂/a + e^{112κ}ρ) e^{-½δ₅ d(z, T)}`.

The rate is the same as without a source, although the kernel and the source term both decay at the
rate `δ₅` only: the source term enters through the supremum over the points of the determining set
in `eq:parameter-source-decay`, and `d(z, y') + d(y', T) ≥ d(z, T)`. -/
theorem unitDecaysFrom_paramCubeSourceField (h𝔟 : D.IsSmallCubeSource E A₀ s F a 𝔧 𝔟)
    (hρ : 0 ≤ ρ)
    (h𝔧 : D.DecaysFrom T (F.config.cast D.size_eq_N0) E.β (E.θ / 2) ρ (D.cubeForce E A₀ s F 𝔧)) :
    𝔖.UnitDecaysFrom D₁ V T E.β (E.θ / 4)
      (fieldDecayConst C.L E.C₁₉ E.θ * (E.c₁₂ / a + Real.exp (112 * κ) * ρ)) U
      (AdF1 F.gauge⁻¹ (D.paramCubeSourceField E A₀ s F 𝔧 𝔟)) := by
  have hc := summationC1_nonneg C.L (1 / 2) (E.θ / 2)
  have hC := E.hC
  have hc₁₂ := h𝔟.c₁₂_nonneg (zero_le_one.trans ha)
  have hR : 12 * C.L ≤ R := E.hR
  refine (unitDecaysFrom_of_decaysFrom h𝔖 hD₁ E.two_le_L (by omega) hU E.hβ hβ hα hF hV
    (by positivity) (DomainSeq.decaysFrom_paramCubeSourceField h ha h𝔟 hT hρ h𝔧)).mono_const ?_
  have h₁ : 0 ≤ E.c₁₂ / a := by positivity
  have h₂ : 0 ≤ summationC1 C.L (1 / 2) (E.θ / 2) * (Real.exp (112 * κ) * ρ) := by positivity
  calc _ ≤ (18 + 25000 * (C.L : ℝ) ^ 4) * (Real.exp (E.θ / 4 * (8 * C.L + 2)) * (E.C₁₉ *
        ((8 * summationC1 C.L (1 / 2) (E.θ / 2) + 1) *
          (E.c₁₂ / a + Real.exp (112 * κ) * ρ)))) := by
        gcongr
        linarith
    _ = _ := by unfold fieldDecayConst; ring

end Field

end LocalisedSetting

/-! ### The three fields of the chain -/

namespace Label.AreSmallOld

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

/-- **The bonds of the constraint fields begin in the treated components** (Core, the proof of
`lem:kept-anchors`(i): the constraint fields "vanish outside `𝒵`"): a bond of the layers with an end
in a set `Λ X` which is farther than `a_n` from the complement of the component `X` begins in
`𝒵`. -/
private theorem centre_mem_treatedRegion {e R : ℕ} {he : e ≤ C.mT} [NeZero R]
    {D : DomainSeq C.toScales e he R} (hD : D.Ω (n + 1) = ∅)
    {Λ : Finset (C.pi n ℓ.ord_le).Idx → Finset (Site C.size)}
    (hΛ : ∀ X ∈ 𝒳, Λ X ⊆ (C.pi n ℓ.ord_le).unionSites X ∧
      DistGE (C.M * C.R n * C.L ^ n) (Λ X) ((C.pi n ℓ.ord_le).unionSites X)ᶜ)
    {c : LBond D.toSeqDom}
    (hc : ∃ X ∈ 𝒳, (c.1.2.2, D.lbondSite c) ∈ C.bondsMeeting c.scale c.2.1 (Λ X)) :
    (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈ ℓ.treatedRegion 𝒳 := by
  obtain ⟨X, hX, hc⟩ := hc
  have hin := DomainSeq.le_of_mem_layerBonds hD (D.mem_layerBonds_lbondSite c)
  exact unionSites_subset_treatedRegion hX (Scales.mem_bondsWithin.1
    (Scales.bondsMeeting_subset_bondsWithin c.2.1 (hΛ X hX).1 (hΛ X hX).2
      ((Nat.pow_le_pow_right C.L_pos hin).trans (C.pow_le_M_mul_R_mul_pow n)) hc)).1

/-- The boxes are far from the complements of the components. -/
private theorem treatedBox_far {P : OperationParams} (h𝒳 : ℓ.AreSmallOld P 𝒳) :
    ∀ X ∈ 𝒳, ℓ.treatedBox P X ⊆ (C.pi n ℓ.ord_le).unionSites X ∧
      DistGE (C.M * C.R n * C.L ^ n) (ℓ.treatedBox P X) ((C.pi n ℓ.ord_le).unionSites X)ᶜ :=
  fun X hX ↦ ⟨(h𝒳 X hX).treatedBox_subset_unionSites, (h𝒳 X hX).distGE_treatedBox_compl.mono
    (Nat.le_mul_of_pos_left _ (by norm_num)) Subset.rfl Subset.rfl⟩

variable [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {κ a α : ℝ}
  {B Y : Finset (C.pi n ℓ.ord_le).Idx} {s : (C.pi n ℓ.ord_le).Idx → ℂ} {F : PairFrame N C.size}
  {V V' : Finset (Site C.size)} {U : Config N C.size} {A' : Form1 N C.size}
  {V₀ : ComplexData N C.toScales} {eW e' R' : ℕ} {he' : e' ≤ C.mT}

section Boxes

variable [CompactSpace G.carrier] {P : ROperationParams}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L}

/-- **The first field of the chain away from the treated components** (Core, the proof of
`lem:kept-anchors`(i)): at the sites `z` near which the argument is `e^{ia₀A'}U` over a gauge field
`U`, with `a‖A'‖` and `a²‖∇_U A'‖` at most `1`,

  `N(𝐇₃; z) + [𝐇₃]_β(z) ≤ K (c₁₂/a) e^{-½δ₅ d(z, 𝒵)}`,

for the union `𝒵` of all treated components and the weighted distance `d` of the new sequence, if
the constraint field is small with the room `a`.  The frame of `𝐇₃` has the transformation `1`; the
statement has the form with a transformation, as for the other two fields. -/
theorem unitDecaysFrom_firstField {hw : eW ≤ C.eM} {𝔫 : StageNumbers C G}
    {ϱ : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s₀ : ℝ}
    {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
    {E : ParameterFamilies newWalkSeq[h𝒳, hL, hw].toSeqDom hG C.eM n κ}
    {𝔖 : LocalisedSetting (hw.trans C.eM_le_mT) (27 * C.L ^ (C.eM - eW)) he' R'}
    (h𝔖 : 𝔖.D = newWalkSeq[h𝒳, hL, hw]) (hU : U.IsGaugeField) (hβ : E.β ≤ 1) (hα : α ≤ 1)
    (hF : F.IsOverOn newWalkSeq[h𝒳, hL, hw] U α A' V')
    (hV : ∀ z ∈ V, ∀ x, dinf z x ≤ C.L ^ newWalkSeq[h𝒳, hL, hw].toDomSeq.sc z + 1 → x ∈ V')
    (h : newWalkSeq[h𝒳, hL, hw].IsCubeFieldDefined E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) s F B) (ha : 1 ≤ a)
    (h𝔟 : newWalkSeq[h𝒳, hL, hw].IsSmallCubeData E (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) s F
      a (h𝒳.firstFieldRows hL 𝔫 ϱ s₀ z hw F.pairConfig)) :
    𝔖.UnitDecaysFrom (h𝒳.chainNewSeq hL) V (ℓ.treatedRegion 𝒳) E.β (E.θ / 4)
      (fieldDecayConst C.L E.C₁₉ E.θ * (E.c₁₂ / a)) U
      (AdF1 F.gauge⁻¹ (h𝒳.firstField hL 𝔫 ϱ s₀ z Y s E F)) := by
  refine LocalisedSetting.unitDecaysFrom_paramCubeField h𝔖 (fun _ ↦ Subset.rfl) hU hβ hα hF hV h ha
    (fun c _ hc ↦ ?_) h𝔟
  refine centre_mem_treatedRegion (chainNewSeq_Ω_succ (h𝒳 := h𝒳) (hL := hL)) (treatedBox_far h𝒳)
    (exists_mem_bondsMeeting_treatedBox ?_)
  by_contra hb
  exact hc (firstFieldRows_eq_zero hb)

omit [CompactSpace G.carrier] in
/-- **The second field of the chain away from the treated components** (Core, the proof of
`lem:kept-anchors`(i)): the field `𝐇'₂ = Ad_{k₃}⁻¹𝐇₂` of the frame decays from the union `𝒵` of all
treated components as `𝐇₃` does, at the rate `½δ₅` and for the weighted distance of the new
sequence.  The first configuration, at which the field is formed, enters through the smallness of
the constraint field only, and this vanishes off the bonds of the boxes. -/
theorem unitDecaysFrom_secondField {𝔟 : BoundaryParams C G} {hw : eW ≤ 𝔟.eMc}
    {E : ParameterFamilies outerWalkSeq[h𝒳, hL, 𝔟, hw].toSeqDom hG C.eM n κ}
    {W : Config N C.size}
    {𝔖 : LocalisedSetting (hw.trans (by have := 𝔟.eMc_add_two_le; have := C.eM_le_mT; omega))
      (27 * C.L ^ (𝔟.eMc - eW)) he' R'}
    (h𝔖 : 𝔖.D = outerWalkSeq[h𝒳, hL, 𝔟, hw]) (hU : U.IsGaugeField) (hβ : E.β ≤ 1) (hα : α ≤ 1)
    (hF : F.IsOverOn outerWalkSeq[h𝒳, hL, 𝔟, hw] U α A' V')
    (hV : ∀ z ∈ V, ∀ x, dinf z x ≤ C.L ^ outerWalkSeq[h𝒳, hL, 𝔟, hw].toDomSeq.sc z + 1 → x ∈ V')
    (h : outerWalkSeq[h𝒳, hL, 𝔟, hw].IsCubeFieldDefined E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) s F B) (ha : 1 ≤ a)
    (h𝔟 : outerWalkSeq[h𝒳, hL, 𝔟, hw].IsSmallCubeData E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) s F a
      (h𝒳.secondFieldRows hL 𝔟 hw V₀ W F.pairConfig)) :
    𝔖.UnitDecaysFrom (h𝒳.chainNewSeq hL) V (ℓ.treatedRegion 𝒳) E.β (E.θ / 4)
      (fieldDecayConst C.L E.C₁₉ E.θ * (E.c₁₂ / a)) U
      (AdF1 F.gauge⁻¹ (h𝒳.secondField hL 𝔟 Y s E V₀ W F)) :=
  have hS := h𝒳.isSourceRegion_outerWalkSeq hL 𝔟 hw
  LocalisedSetting.unitDecaysFrom_paramCubeField h𝔖 hS.subset hU hβ hα hF hV h ha
    (fun _ _ hc ↦ centre_mem_treatedRegion hS.Ω_succ (treatedBox_far h𝒳)
      (exists_mem_bondsMeeting_of_secondFieldRows_ne_zero hc)) h𝔟

end Boxes

/-- **The third field of the chain away from the treated components** (Core, the proof of
`lem:kept-anchors`(i)): the field `𝐇'₁` of the frame `𝒫'₂` decays from the union `𝒵` of all treated
components as the other two do, at the rate `½δ₅` and for the weighted distance of the new sequence,
if its source term `𝔣' = Ad_{𝗄₂}⁻¹G̃(s₁)𝔧` satisfies `eq:cut-source-supposition`,
`‖𝔣'‖_{y,β} ≤ ρ e^{-δ₅d(y, N_𝒲)}`:

  `N(𝐇'₁; z) + [𝐇'₁]_β(z) ≤ K (c₁₂/a + e^{112κ₁}ρ) e^{-½δ₅ d(z, 𝒵)}`.

With the smallness condition of the Core, `e^{112κ₁}(‖𝔟‖ + ρ) ≤ c₁₂`, this is `2K c₁₂` for `a = 1`.
The constraint field lives on the bonds in the sets `X^{∼-1}`, and `N_𝒲` lies in `𝒲₃`.  The Core has
`𝐇'₁ = Ad_{k₂}⁻¹𝐇₁`, which is this field off the boxes, where `𝗄₂ = k₂` (`eq:second-pair-frame`). -/
theorem unitDecaysFrom_thirdField [CompactSpace G.carrier] {P : OperationParams}
    {h𝒳 : ℓ.AreSmallOld P 𝒳} {hL : 28 ≤ C.L} {𝔟 : BoundaryParams C G} {hw : eW ≤ C.eM}
    {E : ParameterFamilies (ℓ.toDomainSeq.reblock eW hw).toSeqDom hG C.eM n κ} {ρ : ℝ}
    {𝔖 : LocalisedSetting (hw.trans C.eM_le_mT) (27 * C.L ^ (C.eM - eW)) he' R'}
    (h𝔖 : 𝔖.D = ℓ.toDomainSeq.reblock eW hw) (hU : U.IsGaugeField) (hβ : E.β ≤ 1) (hα : α ≤ 1)
    (hF : F.IsOverOn (ℓ.toDomainSeq.reblock eW hw) U α A' V')
    (hV : ∀ z ∈ V, ∀ x, dinf z x ≤ C.L ^ (ℓ.toDomainSeq.reblock eW hw).toDomSeq.sc z + 1 → x ∈ V')
    (h : (ℓ.toDomainSeq.reblock eW hw).IsCubeFieldDefined E (ℓ.labelFieldCentre 𝒳 Y) s F B)
    (ha : 1 ≤ a)
    (h𝔟 : (ℓ.toDomainSeq.reblock eW hw).IsSmallCubeSource E (ℓ.labelFieldCentre 𝒳 Y) s F a
      (h𝒳.smoothPairSource 𝔟 hL F.pairConfig (F.pairEntry (C.spacing 0 : ℂ)))
      (ℓ.thirdFieldRows hw 𝒳 V₀ F.pairConfig)) (hρ : 0 ≤ ρ)
    (h𝔧 : (ℓ.toDomainSeq.reblock eW hw).DecaysFrom (ℓ.cutSourceNbhd P 𝒳)
      (F.config.cast (ℓ.toDomainSeq.reblock eW hw).size_eq_N0) E.β (E.θ / 2) ρ
      ((ℓ.toDomainSeq.reblock eW hw).cubeForce E (ℓ.labelFieldCentre 𝒳 Y) s F
        (h𝒳.smoothPairSource 𝔟 hL F.pairConfig (F.pairEntry (C.spacing 0 : ℂ))))) :
    𝔖.UnitDecaysFrom (h𝒳.chainNewSeq hL) V (ℓ.treatedRegion 𝒳) E.β (E.θ / 4)
      (fieldDecayConst C.L E.C₁₉ E.θ * (E.c₁₂ / a + Real.exp (112 * κ) * ρ)) U
      (AdF1 F.gauge⁻¹ (h𝒳.thirdField hL 𝔟 Y s E V₀ F)) := by
  have hsub (i : ℕ) : (ℓ.toDomainSeq.reblock eW hw).Ω i ⊆ (h𝒳.chainNewSeq hL).Ω i := by
    rw [chainNewSeq_Ω]
    exact (h𝒳.Ω_subset_chainOldΩ i).trans (chainOldΩ_subset_chainNewΩ i)
  refine LocalisedSetting.unitDecaysFrom_paramCubeSourceField h𝔖 hsub hU hβ hα hF hV h ha
    (fun c _ hc ↦ ?_) h𝔟 hρ (h𝔧.mono fun v hv ↦ ?_)
  · refine centre_mem_treatedRegion (subset_empty.1 ((hsub _).trans
      (chainNewSeq_Ω_succ (h𝒳 := h𝒳) (hL := hL)).subset)) (fun X _ ↦
        ⟨componentInterior_subset X, ?_⟩) (exists_mem_bondsMeeting_of_thirdFieldRows_ne_zero hc)
    simpa using distGE_componentInterior X 1
  · obtain ⟨X, hX, hvX⟩ := h𝒳.exists_mem_of_mem_cutSourceNbhd
      (Λ := fun X ↦ (C.pi n ℓ.ord_le).unionSites X) (fun X hX ↦
        (h𝒳.oldNbhd_three_subset_componentInterior hX le_rfl).trans (componentInterior_subset X)) hv
    exact unionSites_subset_treatedRegion hX hvX

end Label.AreSmallOld

end CoreLean.WilsonLoop
