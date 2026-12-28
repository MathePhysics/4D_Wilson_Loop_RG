module

public import CoreLean.WilsonLoop.Core.AxialStraightData
public import CoreLean.WilsonLoop.Core.DomainPlaquettes
public import CoreLean.WilsonLoop.Core.JoinSequenceBonds

/-!
# The averages of two configurations on the layers of the sequence of `lem:join-plaquettes`

The proof of `lem:join-plaquettes` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, "The data")
compares the averages `𝖵` and `𝖵̂` of the two configurations `U` and `Û` on the layers of the
sequence `Ω^𝖸_i = Ω_i ∩ Ω_{min{i, i₀}}(𝖸)` (`CoreLean.WilsonLoop.DomainSeq.joinSeq`).  On a bond of
a layer of `Ω^𝖸` with both ends in `𝖸 ∩ W` which is a bond of the layer of the given sequences, they
are the data `V = V̂`.  On the other bonds, the set `S₂`, the ends lie in the collar `𝖪` of `𝖸`, in
the layer `i₀` of both given sequences, where `cor:axial-straight` compares both averages with
those of the straight extension of the common datum `V_{i₀} = V̂_{i₀}`: they deviate by at most
`C_s (α + B₃ ε')`.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.averages_eq_of_mem_layerBonds`: off `S₂` the averages of the two
  configurations agree.
* `CoreLean.WilsonLoop.DomainSeq.exists_bondDeviation_averages_joinSeq_le`: on `S₂` they deviate
  by at most `C_s (α + α')`.

## Implementation notes

The Core asks the given sequences to agree on `𝖸`, `Ω̂_i ∩ 𝖸 = Ω_i ∩ 𝖸`, the support `Ŵ` to contain
`W`, and the collar `𝖪` of the points of `𝖸` within `D a_{i₀}` of `𝖸ᶜ`, `D ≥ 31 M_c + 2`, to lie in
`Ω_{i₀} \ Ω_{i₀+1}`.  Here `𝖸 ∩ W ⊆ Ŵ` is enough, and the collar need only have the width
`t_{i₀} + a_{i₀}`, with the depth `t_{i₀}` of `Ω_{i₀}(𝖸)` (`minimalDepth`; at most `4 M_c a_{i₀}`
for `M₁ ≤ M_c` and `L ≥ 11`, `CoreLean.WilsonLoop.minimalDepth_le_four_mul`).  The set `𝖸` is a
union of blocks of points of `T^{(i₀)}`, as a union of cubes of `π^{M_c}_{i₀}` is.

## References

* Core, `lem:join-plaquettes` and its proof ("The data"), `cor:axial-straight`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R}

/-- **Off `S₂` the averages of the two configurations agree** (Core, the proof of
`lem:join-plaquettes`, "The data": "`𝖵(c) = V(c) = V̂(c) = 𝖵̂(c)`"): let `U ∈ 𝔙_W(V)` and
`U' ∈ 𝔙_{W'}(V')` be fields with the data `V` and `V'` of two sequences `D` and `D'` which agree on
`𝖸`, with `𝖸 ∩ W ⊆ W'`, and let `V = V'` on the bonds of the layers of `D` in `𝖸 ∩ W`.  Then on
such a bond the averages of `U` and `U'` agree. -/
theorem averages_eq_of_mem_layerBonds {e' : ℕ} {he' : e' ≤ S.mT} {R' : ℕ}
    {D' : DomainSeq S e' he' R'} {W W' Y : Finset (Site S.size)} {V V' : Data G S}
    (hr : G.IsLogRadius r) {U : SupportField G W} {U' : SupportField G W'}
    (hU : U ∈ fieldsWithData hr D W V) (hU' : U' ∈ fieldsWithData hr D' W' V')
    (hΩ : ∀ i, D'.Ω i ∩ Y = D.Ω i ∩ Y) (hWW' : Y ∩ W ⊆ W')
    (hV : ∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, b ∈ S.bondsWithin j hj (Y ∩ W) →
      V j b.1 b.2 = V' j b.1 b.2)
    {j : ℕ} {hj : j ≤ S.k} {b : Fin 4 × Site (S.cellNum j)} (hb : b ∈ D.layerBonds j hj)
    (hbYW : b ∈ S.bondsWithin j hj (Y ∩ W)) :
    Data.averages hr (U.extend V.background) j b.1 b.2 =
      Data.averages hr (U'.extend V'.background) j b.1 b.2 := by
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbYW
  have hb' : b ∈ D'.layerBonds j hj := mem_layerBonds_congr (fun i x _ hxb ↦ by
    have hxY : x ∈ Y := by
      rcases hxb with rfl | rfl
      exacts [(mem_inter.1 h₁).1, (mem_inter.1 h₂).1]
    simpa [hxY] using (congrArg (x ∈ ·) (hΩ i)).symm) |>.1 hb
  rw [Data.averages_apply_of_le hr _ hj, Data.averages_apply_of_le hr _ hj,
    hU j hj b hb (mem_inter.1 h₁).2 (mem_inter.1 h₂).2,
    hU' j hj b hb' (hWW' h₁) (hWW' h₂)]
  exact hV j hj b hb hbYW

variable [NeZero N]

variable (hr : G.IsLogRadius r) (hG : G.LieInput) in
/-- **On `S₂` the averages of the two configurations deviate by at most `C_s (α + α')`** (Core,
the proof of `lem:join-plaquettes`, "The data"): there are numbers `C_s ≥ 1` and `c_s > 0`, those
of `cor:axial-straight`, with the following property.  Let `U` and `U'` have data `V` and `V'`
and plaquette bounds `α` and `α'` on the domains of two sequences `D` and `D'`, in
their axial gauges, `0 ≤ α, α' ≤ c_s`, with `Ω₁ ⊆ W`.  Let `D'` agree with `D` on a union `𝖸` of
blocks of points of `T^{(i₀)}`, `𝖸 ∩ W ⊆ W'`, let `V = V'` on the bonds of the layers of `D` in
`𝖸 ∩ W`, and let the points of `𝖸` within a distance `d ≥ t_{i₀} + a_{i₀}` of its complement lie in
the layer `i₀` of `D`.  Then the averages of `U` and `U'` deviate by at most `C_s (α + α')` at the
bonds `c` of the layers `j` of `Ω^𝖸` in `𝖸 ∩ W` which are not bonds of the layers `j` of `D`.

Such a bond has `j < i₀` and both ends within `t_{i₀} + a_{i₀}` of `𝖸ᶜ`
(`mem_bondsWithin_siteNbhd_of_notMem_layerBonds_joinSeq`), in the union of blocks
`𝖸 ∩ W ∩ (Ω_{i₀} \ Ω_{i₀+1})`, which lies in the layers `i₀` of both sequences, and on whose bonds
the data agree. Compare each with the straight extension of the first field’s averages. -/
theorem exists_bondDeviation_averages_joinSeq_le_of_plaquettes :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ ⦃S : Scales⦄ (t t' : RetainedGauge.TransportRule)
      ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ (D : DomainSeq S e he R) ⦃e' : ℕ⦄ ⦃he' : e' ≤ S.mT⦄ ⦃R' : ℕ⦄
      (D' : DomainSeq S e' he' R') ⦃W W' : Finset (Site S.size)⦄, D.Ω 1 ⊆ W →
      ∀ ⦃V V' : Data G S⦄ ⦃α α' : ℝ⦄, 0 ≤ α → α ≤ cs → 0 ≤ α' → α' ≤ cs →
      ∀ U ∈ fieldsWithData hr D W V, D.HasSmallPlaquettesOn W (U.extend V.background) α →
        D.IsAxialGaugeOn W (TransportRule.ofRetained S hr hG t) hr V U →
      ∀ U' ∈ fieldsWithData hr D' W' V', D'.HasSmallPlaquettesOn W' (U'.extend V'.background) α' →
        D'.IsAxialGaugeOn W' (TransportRule.ofRetained S hr hG t') hr V' U' →
      ∀ ⦃eMc M₁ : ℕ⦄ (heMc : eMc ≤ S.mT) (heMc_le : eMc ≤ e) (hR : 27 * S.L ^ eMc ≤ R * S.L ^ e)
        ⦃Y : Finset (Site S.size)⦄ ⦃i₀ : ℕ⦄ (hi₀ : 1 ≤ i₀) (hi₀k : i₀ ≤ S.k)
        (hK : D.JoinCollar eMc M₁ Y i₀), (S.cells i₀ hi₀k).IsUnion Y →
        (∀ i, D'.Ω i ∩ Y = D.Ω i ∩ Y) → Y ∩ W ⊆ W' →
        (∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, b ∈ S.bondsWithin j hj (Y ∩ W) →
          V j b.1 b.2 = V' j b.1 b.2) →
      ∀ ⦃d : ℕ⦄, minimalDepth S eMc M₁ i₀ + S.L ^ i₀ ≤ d →
        D.CollarIn Y i₀ d →
      ∀ j (hj : j ≤ S.k),
        ∀ b ∈ (D.joinSeq eMc M₁ Y i₀ heMc heMc_le hR hi₀ hK).layerBonds j hj,
        b ∈ S.bondsWithin j hj (Y ∩ W) → b ∉ D.layerBonds j hj →
        bondDeviation (Data.averages hr (U.extend V.background) j)
          (Data.averages hr (U'.extend V'.background) j) b ≤ ENNReal.ofReal (Cs * (α + α')) := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ :=
    exists_bondDeviation_fieldAverage_straightExt_le_of_eq hr hG
  refine ⟨Cs, hCs, cs, hcs, fun S t t' e he R D e' he' R' D' W W' hW V V' α α' hα hαc hα' hαc' U
    hU hp hax U' hU' hp' hax' eMc M₁ heMc heMc_le hR Y i₀ hi₀ hi₀k hK hY hΩ hWW' hV d hd hcollar
    j hj b hb hbYW hbD ↦ ?_⟩
  have hji := (exists_end_of_notMem_layerBonds_joinSeq hb (Scales.bondsWithin_mono
    inter_subset_left hbYW) hbD).1
  have hnear := mem_bondsWithin_siteNbhd_of_notMem_layerBonds_joinSeq hi₀k hb
    (Scales.bondsWithin_mono inter_subset_left hbYW) hbD
  -- the union of blocks `𝖸 ∩ W ∩ (Ω_{i₀} \ Ω_{i₀+1})`, in the layers `i₀` of both sequences
  set X : Finset (Site S.size) := Y ∩ (W ∩ (D.Ω i₀ \ D.Ω (i₀ + 1)))
  have hX : ∀ x, x ∈ Y ∩ W → x ∈ siteNbhd Yᶜ (minimalDepth S eMc M₁ i₀ + S.L ^ i₀) → x ∈ X :=
    fun x hx hx' ↦ mem_inter.2 ⟨(mem_inter.1 hx).1, mem_inter.2 ⟨(mem_inter.1 hx).2,
      hcollar x (mem_inter.1 hx).1 (siteNbhd_mono Subset.rfl hd hx')⟩⟩
  have hXW' : X ⊆ W' ∩ (D'.Ω i₀ \ D'.Ω (i₀ + 1)) := fun x hx ↦ by
    obtain ⟨hxY, hxW, hxΩ⟩ := by simpa only [X, mem_inter] using hx
    have h := fun i ↦ congrArg (x ∈ ·) (hΩ i)
    simp only [mem_inter, hxY, and_true, eq_iff_iff] at h
    exact mem_inter.2 ⟨hWW' (mem_inter.2 ⟨hxY, hxW⟩), by rwa [mem_sdiff, h, h, ← mem_sdiff]⟩
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbYW
  obtain ⟨h₁', h₂'⟩ := Scales.mem_bondsWithin.1 hnear
  rw [Data.averages_apply_of_le hr _ hj, Data.averages_apply_of_le hr _ hj]
  have hgrid := hY.inter (D.isUnion_inter_sdiff hW hi₀k)
  let A := fieldAverage S hr i₀ hi₀k (U.extend V.background)
  have hA : EqOnBondsIn ((S.cells i₀ hi₀k).pointsIn X)
      (fieldAverage S hr i₀ hi₀k (U'.extend V'.background)) A := by
    intro c hc
    obtain ⟨hc₁, hc₂⟩ := mem_bondsIn.1 hc
    obtain ⟨hxY, hxW, hxΩ⟩ := by simpa only [X, mem_inter] using CubeGrid.mem_pointsIn.1 hc₁
    obtain ⟨hyY, hyW, hyΩ⟩ := by simpa only [X, mem_inter] using CubeGrid.mem_pointsIn.1 hc₂
    have h := averages_eq_of_mem_layerBonds hr hU hU' hΩ hWW' hV (b := c) (hj := hi₀k)
      (D.mem_layerBonds_of_mem_sdiff hxΩ hyΩ)
      (Scales.mem_bondsWithin.2 ⟨mem_inter.2 ⟨hxY, hxW⟩, mem_inter.2 ⟨hyY, hyW⟩⟩)
    rw [Data.averages_apply_of_le hr _ hi₀k, Data.averages_apply_of_le hr _ hi₀k] at h
    exact h.symm
  have h := H t hi₀k hgrid (U.extend V.background) A hα hαc
    (fun _ _ _ hx ↦ hp _ hi₀k _ _ _ (hx.trans (inter_subset_right.trans
      (inter_subset_inter_left sdiff_subset))))
    (fun x hx n hn ↦ hax x n (hn.trans_eq
      (D.mem_sdiff_iff_eq_sc.1 (mem_inter.1 (mem_inter.1 hx).2).2)))
    (EqOnBondsIn.refl _ _) hji.le b (hX _ h₁ h₁') (hX _ h₂ h₂')
  have h' := H t' hi₀k hgrid (U'.extend V'.background) A hα' hαc'
    (fun _ _ _ hx ↦ hp' _ hi₀k _ _ _ (hx.trans (hXW'.trans (inter_subset_inter_left sdiff_subset))))
    (fun x hx n hn ↦ hax' x n (hn.trans_eq (D'.mem_sdiff_iff_eq_sc.1 (mem_inter.1 (hXW' hx)).2)))
    hA hji.le b (hX _ h₁ h₁') (hX _ h₂ h₂')
  rw [bondDeviation_comm] at h'
  exact (bondDeviation_le_add _ _ _ b).trans ((add_le_add h h').trans_eq
    (by rw [← ENNReal.ofReal_add (by positivity) (by positivity), mul_add]))

variable (hr : G.IsLogRadius r) (hG : G.LieInput) in
/-- The data estimate of `lem:join-plaquettes` for fields in the two constraint sets. -/
theorem exists_bondDeviation_averages_joinSeq_le :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ ⦃S : Scales⦄ (t t' : RetainedGauge.TransportRule)
      ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ (D : DomainSeq S e he R) ⦃e' : ℕ⦄ ⦃he' : e' ≤ S.mT⦄ ⦃R' : ℕ⦄
      (D' : DomainSeq S e' he' R') ⦃W W' : Finset (Site S.size)⦄, D.Ω 1 ⊆ W →
      ∀ ⦃V V' : Data G S⦄ ⦃α α' : ℝ⦄, 0 ≤ α → α ≤ cs → 0 ≤ α' → α' ≤ cs →
      ∀ U ∈ constraintSet hr D W hG α V,
        D.IsAxialGaugeOn W (TransportRule.ofRetained S hr hG t) hr V U →
      ∀ U' ∈ constraintSet hr D' W' hG α' V',
        D'.IsAxialGaugeOn W' (TransportRule.ofRetained S hr hG t') hr V' U' →
      ∀ ⦃eMc M₁ : ℕ⦄ (heMc : eMc ≤ S.mT) (heMc_le : eMc ≤ e) (hR : 27 * S.L ^ eMc ≤ R * S.L ^ e)
        ⦃Y : Finset (Site S.size)⦄ ⦃i₀ : ℕ⦄ (hi₀ : 1 ≤ i₀) (hi₀k : i₀ ≤ S.k)
        (hK : D.JoinCollar eMc M₁ Y i₀), (S.cells i₀ hi₀k).IsUnion Y →
        (∀ i, D'.Ω i ∩ Y = D.Ω i ∩ Y) → Y ∩ W ⊆ W' →
        (∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, b ∈ S.bondsWithin j hj (Y ∩ W) →
          V j b.1 b.2 = V' j b.1 b.2) →
      ∀ ⦃d : ℕ⦄, minimalDepth S eMc M₁ i₀ + S.L ^ i₀ ≤ d →
        D.CollarIn Y i₀ d →
      ∀ j (hj : j ≤ S.k),
        ∀ b ∈ (D.joinSeq eMc M₁ Y i₀ heMc heMc_le hR hi₀ hK).layerBonds j hj,
        b ∈ S.bondsWithin j hj (Y ∩ W) → b ∉ D.layerBonds j hj →
        bondDeviation (Data.averages hr (U.extend V.background) j)
          (Data.averages hr (U'.extend V'.background) j) b ≤ ENNReal.ofReal (Cs * (α + α')) := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_bondDeviation_averages_joinSeq_le_of_plaquettes hr hG
  refine ⟨Cs, hCs, cs, hcs, fun S t t' e he R D e' he' R' D' W W' hW V V' α α' hα hαc hα' hαc' U
    hU hax U' hU' hax' ↦ ?_⟩
  exact H t t' D D' hW hα hαc hα' hαc' U hU.2 (.of_mem_regularFields hα hU.1 _) hax
    U' hU'.2 (.of_mem_regularFields hα' hU'.1 _) hax'

end DomainSeq

end WilsonLoop

end CoreLean
