module

public import CoreLean.WilsonLoop.Core.AxialStraightData
public import CoreLean.WilsonLoop.Core.ChainDomains
public import CoreLean.WilsonLoop.Core.ChainMinimiserSetting
public import CoreLean.WilsonLoop.Core.LabelBackgroundLocality
public import CoreLean.WilsonLoop.Core.LayerGain
public import CoreLean.WilsonLoop.Core.SequenceTruncate
public import CoreLean.WilsonLoop.Core.SmallerSupportExistence
public import CoreLean.WilsonLoop.Core.SupportMovedMinimiser
public import CoreLean.WilsonLoop.Core.TrivialFieldTests

/-!
# A minimiser with trivial data in a set of the layer `n`

Let `U` be a minimal configuration of a sequence of domains, and let its data be `1` on the bonds of
the layers in a set `Y`.  Inside `Y` the field `U` is a gauge transform of `e^{ia₀H}` with a form
`H` which is small **in the unit `a_n` of a coarse layer**, also at the sites where the sequence is
finer.  This is the argument by which the Core proves `eq:cut-trivial`, in the proof of
`prop:chain-regular` ("The configuration `U_{1,2}` next to the surface").  The chain is the case of
`Core/ChainCutTrivial.lean`.

## Main definitions

* `ComparisonConstants.Cc`: the number `C_c = 8 B₆ c₁(½, δ₂)` (Core, before `eq:a-star`).
* `ComparisonConstants.LayerCondition`: the conditions on the block size `M_c` which
  `prop:comparison` and `lem:layer-gain` need (`eq:layer-condition`).
* `MinimiserConstants.HasTrivialDataBound`: the statement above, with its two numbers `C_s`, `a₁`.

## Main statements

* `IsRestrictionComparison.exists_eq_spacingMove_layerGain`: `prop:comparison`(ii) and
  `lem:layer-gain` for two fields whose restrictions to a support are compared.
* `exists_bondDeviation_averages_localisedSeq_le`: the averages of the axial representative of `U`
  on the layers of the sequence localised to `Y` are near `1`, and are `1` except near the
  complement of `Y` (`cor:axial-straight`).
* `ComparisonConstants.eventually_layerCondition`: the conditions hold for every large `M_c`.
* `eq_zero_of_spacingMove_one_apply_eq_one`: a small move of the trivial field which is trivial at a
  bond vanishes there.
* `MinimiserConstants.IsMinimalOrbit.exists_hasTrivialDataBound`: the numbers `C_s`, `a₁` exist.

## Implementation notes

* The regularity constant `a` of the data is a variable; the Core has `a = 2 a_⋆`.  The bound is
  linear in `a`, and the threshold `a₁` depends on the numbers of `thm:minimiser` and
  `prop:comparison` only, not on `M_c`.
* The rate is `δ_⋆ = ¼ δ₂`.  At the sites which are used the exponential is at most `1`: only the
  gain `L⁸ (a_j/a_n)⁵` counts.
* `HasTrivialDataBound` is a definition because the same two numbers serve every sequence of domains
  and every set `Y`, as the constants of `thm:minimiser` do.

## References

* Core: `prop:chain-regular`, `eq:cut-trivial`, `lem:inner-regular`, `lem:layer-gain`,
  `prop:comparison`, `cor:axial-straight`, `eq:layer-condition`, `def:localised-sequence`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Topology

open Finset _root_.CoreLean.GaugeGroup

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {S : Scales}

/-- The averages of the trivial field are trivial (Core, `def:average`).

It belongs with `Data.averages` in `Core/Variational.lean`; it is stated here because that file is
imported by most of the tree. -/
@[simp]
theorem Data.averages_one [NeZero N] : Data.averages hr (1 : GField G S.size) = 1 := by
  funext j
  by_cases hj : j ≤ S.k
  · rw [Data.averages_apply_of_le hr _ hj, fieldAverage_one]
    rfl
  · simp [Data.averages, hj]

omit [CompactSpace G.carrier] in
/-- **A small move of the trivial field which is trivial at a bond vanishes there** (Core, the proof
of `prop:chain-regular`: "`A` vanishes on the bonds with no end in `Ω^c₁`"): if
`(e^{ia₀H})^w = 1` at the bond `(μ, x)`, `w = 1` at its ends and `a₀‖H_μ(x)‖ < π`, then
`H_μ(x) = 0`, because the exponential is injective on this ball (`LieSpace.injOn_expChart`). -/
theorem eq_zero_of_spacingMove_one_apply_eq_one [NeZero N] (hG : G.LieInput) {H : Form1 N S.size}
    {hH : ∀ μ x, H μ x ∈ G.lie} {w : Site S.size → G.carrier} {μ : Fin 4} {x : Site S.size}
    (h : (1 : GField G S.size).spacingMove hH w μ x = 1) (hx : w x = 1) (hx' : w (x + unit _ μ) = 1)
    (hπ : S.spacing 0 * ‖H μ x‖ < Real.pi) : H μ x = 0 := by
  have ha := S.spacing_pos 0
  set X : LieSpace hG :=
    LieSpace.mk (((S.spacing 0 : ℂ) • H) μ x) (smul_mem_lie_of_forall hH _ μ x) with hX
  have hval : LieSpace.val X = (S.spacing 0 : ℂ) • H μ x := LieSpace.val_mk _ _
  have hXπ : X ∈ {X : LieSpace hG | ‖LieSpace.val X‖ < Real.pi} := by
    rwa [Set.mem_ofPred_eq, hval, norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have h0π : (0 : LieSpace hG) ∈ {X : LieSpace hG | ‖LieSpace.val X‖ < Real.pi} := by
    rw [Set.mem_ofPred_eq, map_zero, norm_zero]
    exact Real.pi_pos
  have hexp : LieSpace.expChart X = 1 := by
    have h' : w x * (LieSpace.expChart X * 1) * (w (x + unit _ μ))⁻¹ = 1 := h
    rwa [hx, hx', one_mul, inv_one, mul_one, mul_one] at h'
  have h0 : X = 0 := LieSpace.injOn_expChart hXπ h0π (hexp.trans LieSpace.expChart_zero.symm)
  rw [h0, map_zero] at hval
  exact (smul_eq_zero.1 hval.symm).resolve_left (Complex.ofReal_ne_zero.2 ha.ne')

/-! ### Two minimisers with the gain across the layers -/

section Comparison

variable {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
  {W : Finset (Site S.size)}

/-- **Two fields whose averages are near each other, with the gain across the layers** (Core,
`prop:comparison`(ii) and `lem:layer-gain`).  Let the restrictions of `V` and `U` to `W` be minimal
for their averages (`IsRestrictionComparison`), and let the averages be within `β` of each other on
the layers in `W`.  Then `U` is on `W` a move `(e^{ia₀H}V)^w`, and at a site `x` the left side of
`eq:comparison` in the unit `a_m` is at most `8π L⁸ B₆ c₁(½, δ₂) (a_j/a_m)⁵ e^{-δ_⋆ d} β`, `j` the
layer of `x`, if every path from the block of `x` to a bond in `W` on which the averages differ
meets `Ω_m` and has the weighted length at least `d`.  The gauge transformation `w` is `1` off
`Ω₁`. -/
theorem IsRestrictionComparison.exists_eq_spacingMove_layerGain [NeZero N] {V U : GField G S.size}
    {Q : ComparisonConstants} {ε₁ ε₂ : ℝ} (h₁ : IsRestrictionComparison hG hr D W V Q ε₁)
    (h₂ : IsRestrictionComparison hG hr D W U Q ε₂) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hW : D.HasCollar W) (hc : Q.a₀ ≤ regAvgSmallConst G r S.L)
    (hr1 : D.toSeqDom.toContSeq.r1 (1 / 2) Q.δ₂ ≤ ((R * S.L ^ e : ℕ) : ℝ)) {δs : ℝ} (hδs : 0 ≤ δs)
    (hδ : 4 * δs ≤ Q.δ₂) (hlog : 8 * Real.log S.L ≤ δs * ((R * S.L ^ e : ℕ) : ℝ)) {β : ℝ}
    (hβ₀ : 0 ≤ β) (hβr : β ≤ r) (hβρ : Real.pi / 2 * β ≤ Q.ρ)
    (hdev : (Data.averages hr U).DeviationOnLayersLe D W (Data.averages hr V) β) :
    ∃ (H : Form1 N S.size) (hH : ∀ μ x, H μ x ∈ G.lie) (w : Site S.size → G.carrier),
      SupportField.restrict W U = SupportField.restrict W (V.spacingMove hH w) ∧
      (∀ x ∉ D.Ω 1, w x = 1) ∧
      ∀ (m : ℕ) (x : Site S.size) (d : ℝ),
        (∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, b ∈ S.bondsWithin j hj W →
          Data.averages hr U j b.1 b.2 ≠ Data.averages hr V j b.1 b.2 →
          D.PathsMeet m (SmallFieldBlocks.bc D.toDomSeq x) ((S.cells j hj).centre b.2) ∧
            d ≤ D.siteDist (SmallFieldBlocks.bc D.toDomSeq x) ((S.cells j hj).centre b.2)) →
        comparisonFieldSize V H (S.spacing m) x ≤
          8 * Real.pi * S.L ^ 8 * Q.B₆ * D.toSeqDom.toContSeq.c1 (1 / 2) Q.δ₂ *
            (S.spacing (D.toDomSeq.sc x) / S.spacing m) ^ 5 * Real.exp (-(δs * d)) * β := by
  -- the averages of `U` are `e^{iB}` times those of `V`, and `B = 0` where they agree
  obtain ⟨B, hBeq, hBn, hBd, hB₀⟩ := hdev.exists_eqOnLayers_expMul_bondDeviation hr hG hβ₀ hβr
  have hB_ne : ∀ j (hj : j ≤ S.k) b, B j b ≠ 0 → b ∈ S.bondsWithin j hj W ∧
      Data.averages hr U j b.1 b.2 ≠ Data.averages hr V j b.1 b.2 := fun j hj b hb ↦ by
    refine ⟨by_contra fun h ↦ hb (hB₀ j hj b fun h' ↦ h (Scales.mem_bondsWithin.2 h')),
      fun h ↦ hb ?_⟩
    have := hBd j b
    rw [bondDeviation_congr h rfl, bondDeviation_self, ENNReal.toReal_zero, mul_zero] at this
    exact LieSpace.val_injective (by rw [norm_le_zero_iff.1 this, map_zero])
  -- `U` is a transform of the moved field
  obtain ⟨H₀, hH₀, w₀, hmove₀⟩ := h₂.exists_isComparisonMove hRM hW hc hr1 (B := fun _ _ ↦ 0)
    (fun _ _ ↦ by rw [map_zero, norm_zero]; exact Q.ρ_pos.le)
  obtain ⟨H, hH, w, hmove, hgain⟩ := h₁.exists_isComparisonMove_layerGain hRM hW hc hr1 hδs hδ hlog
    (fun j b ↦ (hBn j b).trans hβρ)
  obtain ⟨u, hu₁, hu⟩ := DomainSeq.mem_orbit_detGauges_iff.1
    (hmove.restrict_mem_orbit (hW.containsLayerBlocks hRM) hmove₀ hBeq)
  refine ⟨H, hH, ⇑u * w, ?_, fun x hx ↦ ?_, fun m x d hx ↦ ?_⟩
  · rw [hu, ← GField.gauge_spacingMove, SupportField.restrict_gauge]
    rfl
  · rw [Pi.mul_apply, DomainSeq.apply_eq_one_of_mem_detGauges hu₁ hx, hmove.gauge_eq_one x hx,
      one_mul]
  · refine (hgain m x d (Real.pi / 2 * β) (fun j hj b hb hBb ↦ ?_) (fun j hj b hb hBb ↦ ?_)
      hBn).trans_eq (by ring)
    · exact (hx j hj b hb (hB_ne j hj b hBb).1 (hB_ne j hj b hBb).2).1
    · exact (hx j hj b hb (hB_ne j hj b hBb).1 (hB_ne j hj b hBb).2).2

end Comparison

/-! ### The averages on the layers of a localised sequence -/

section Localised

variable {e : ℕ} {he : e ≤ S.mT} {R : ℕ}

/-- **A bond of a layer of a localised sequence is one of the given sequence, or near `Yᶜ`** (Core,
the paragraph before `prop:chain-domains`), for the sequence localised to `Y`, of an order `n` with
`Y ∩ Ω_{n+1} = ∅`: a bond in `Y` of its layer `j` which is not a bond of the layer `j` of the given
sequence has `j ≤ n` and both ends within `(4 M_c + 1) a_n` of the complement of `Y`. -/
theorem DomainSeq.mem_layerBonds_or_mem_siteNbhd {D : DomainSeq S e he R} {eMc M₁ : ℕ}
    {Y : Finset (Site S.size)} {heMc : eMc ≤ S.mT} {heMc_le : eMc ≤ e} {hR : 27 ≤ R} {n : ℕ}
    {hn : n ≤ S.k} (hL : 11 ≤ S.L) (hM₁ : M₁ ≤ S.L ^ eMc) (hYn : Disjoint Y (D.Ω (n + 1)))
    {j : ℕ} {hj : j ≤ S.k} {b : Fin 4 × Site (S.cellNum j)}
    (hb : b ∈ (D.localisedSeq eMc M₁ Y heMc heMc_le hR n hn).layerBonds j hj)
    (hbY : b ∈ S.bondsWithin j hj Y) :
    b ∈ D.layerBonds j hj ∨
      j ≤ n ∧ b ∈ S.bondsWithin j hj (siteNbhd Yᶜ ((4 * S.L ^ eMc + 1) * S.L ^ n)) := by
  -- the localised sequence reads the truncation at the order `n` only
  have hT : (D.truncate n).localisedSeq eMc M₁ Y heMc heMc_le hR n hn =
      D.localisedSeq eMc M₁ Y heMc heMc_le hR n hn := DomainSeq.ext (funext fun i ↦ by
    rcases Nat.lt_or_ge n i with hi | hi
    · rw [localisedSeq_Ω_of_lt hi, localisedSeq_Ω_of_lt hi]
    · rw [localisedSeq_Ω_of_le hi, localisedSeq_Ω_of_le hi, truncate_Ω_of_le hi])
  by_cases hbT : b ∈ (D.truncate n).layerBonds j hj
  · refine Or.inl ((mem_layerBonds_congr fun i x _ hx ↦ ?_).1 hbT)
    have hxY : x ∈ Y := by
      rcases hx with rfl | rfl
      exacts [(Scales.mem_bondsWithin.1 hbY).1, (Scales.mem_bondsWithin.1 hbY).2]
    rcases Nat.lt_or_ge n i with hi | hi
    · rw [truncate_Ω_of_lt hi]
      exact iff_of_false (notMem_empty x) fun h ↦ disjoint_left.1 hYn hxY (D.Ω_anti hi h)
    · rw [truncate_Ω_of_le hi]
  · rw [← hT] at hb
    exact Or.inr ⟨le_of_mem_layerBonds (localisedSeq_Ω_of_lt n.lt_succ_self) hb,
      bondsWithin_siteNbhd_of_notMem_layerBonds hL hM₁ (truncate_Ω_of_lt n.lt_succ_self) hb hbT⟩

variable (hr hG) in
/-- **The averages of a field with trivial data in `Y`, on the layers of the sequence localised to
`Y`** (Core, the proof of `prop:chain-regular`, "The configuration `U_{1,2}` next to the surface"):
there are numbers `C_s ≥ 1` and `c_s > 0`, those of `cor:axial-straight`, with the following
property.  Let `U ∈ 𝔘_W(α) ∩ 𝔙_W(V)`, `0 ≤ α ≤ c_s`, be in the axial gauge of a sequence `D` with
`Ω₁ ⊆ W`, let `Y` be a union of blocks of points of `T^{(n)}` with `Y ∩ Ω_{n+1} = ∅` whose points
within `(4 M_c + 1) a_n` of the complement of `Y` lie in `Ω_n`, and let the data `V` be `1` on the
bonds of the layers of `D` in `Y ∩ W`.  Then on the bonds in `Y ∩ W` of the layers of the sequence
localised to `Y`, of the order `n`, the averages of `U` are within `C_s α` of `1`, and they are `1`
except on bonds with both ends within `(4 M_c + 1) a_n` of the complement of `Y`.

On a bond of a layer of `D` the average is the datum.  Any other bond has its ends in blocks of
points of `T^{(n)}` in the layer `n` of `D`, on whose bonds the datum is `1`, and
`cor:axial-straight` compares the averages with those of the straight extension of `1`. -/
theorem exists_bondDeviation_averages_localisedSeq_le [NeZero N] :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ ⦃S : Scales⦄ (t : RetainedGauge.TransportRule) ⦃e : ℕ⦄
      ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ (D : DomainSeq S e he R) ⦃W : Finset (Site S.size)⦄, D.Ω 1 ⊆ W →
      ∀ ⦃V : Data G S⦄ ⦃α : ℝ⦄, 0 ≤ α → α ≤ cs →
      ∀ U ∈ constraintSet hr D W hG α V,
        D.IsAxialGaugeOn W (TransportRule.ofRetained S hr hG t) hr V U →
      ∀ ⦃eMc M₁ : ℕ⦄ (heMc : eMc ≤ S.mT) (heMc_le : eMc ≤ e) (hR : 27 ≤ R) ⦃n : ℕ⦄ (hn : n ≤ S.k)
        ⦃Y : Finset (Site S.size)⦄, 11 ≤ S.L → M₁ ≤ S.L ^ eMc → (S.cells n hn).IsUnion Y →
        Disjoint Y (D.Ω (n + 1)) →
        (∀ x ∈ Y, x ∈ siteNbhd Yᶜ ((4 * S.L ^ eMc + 1) * S.L ^ n) → x ∈ D.Ω n) →
        (∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, b ∈ S.bondsWithin j hj (Y ∩ W) →
          V j b.1 b.2 = 1) →
      ∀ j (hj : j ≤ S.k), ∀ b ∈ (D.localisedSeq eMc M₁ Y heMc heMc_le hR n hn).layerBonds j hj,
        b ∈ S.bondsWithin j hj (Y ∩ W) →
        bondDeviation (Data.averages hr (U.extend V.background) j) 1 b ≤ ENNReal.ofReal (Cs * α) ∧
          (Data.averages hr (U.extend V.background) j b.1 b.2 ≠ 1 →
            b ∈ S.bondsWithin j hj (siteNbhd Yᶜ ((4 * S.L ^ eMc + 1) * S.L ^ n))) := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_bondDeviation_fieldAverage_straightExt_le_of_eq hr hG
  refine ⟨Cs, hCs, cs, hcs, fun S t e he R D W hW V α hα hαc U hU hax eMc M₁ heMc heMc_le hR n hn Y
    hL hM₁ hYu hYn hYnear hV j hj b hb hbYW ↦ ?_⟩
  -- on the bonds of the layers of `D` the averages are the data
  have hdata : ∀ i (hi : i ≤ S.k), ∀ c ∈ D.layerBonds i hi, c ∈ S.bondsWithin i hi (Y ∩ W) →
      Data.averages hr (U.extend V.background) i c.1 c.2 = 1 := fun i hi c hc hcYW ↦ by
    have h := Scales.mem_bondsWithin.1 hcYW
    rw [Data.averages_apply_of_le hr _ hi]
    exact (hU.2 i hi c hc (mem_inter.1 h.1).2 (mem_inter.1 h.2).2).trans (hV i hi c hc hcYW)
  rcases DomainSeq.mem_layerBonds_or_mem_siteNbhd hL hM₁ hYn hb
    (Scales.bondsWithin_mono inter_subset_left hbYW) with hbD | ⟨hjn, hnear⟩
  · have h := hdata j hj b hbD hbYW
    refine ⟨?_, fun h' ↦ absurd h h'⟩
    rw [bondDeviation_congr (V' := 1) h rfl, bondDeviation_self]
    exact zero_le
  refine ⟨?_, fun _ ↦ hnear⟩
  set A : Finset (Site S.size) := Y ∩ (W ∩ (D.Ω n \ D.Ω (n + 1)))
  have hA : ∀ y, (S.cells j hj).centre y ∈ Y ∩ W →
      (S.cells j hj).centre y ∈ siteNbhd Yᶜ ((4 * S.L ^ eMc + 1) * S.L ^ n) →
      (S.cells j hj).centre y ∈ A := fun y hy hy' ↦ by
    obtain ⟨hyY, hyW⟩ := mem_inter.1 hy
    exact mem_inter.2 ⟨hyY, mem_inter.2 ⟨hyW, mem_sdiff.2
      ⟨hYnear _ hyY hy', disjoint_left.1 hYn hyY⟩⟩⟩
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbYW
  obtain ⟨h₁', h₂'⟩ := Scales.mem_bondsWithin.1 hnear
  have := H t hn (hYu.inter (D.isUnion_inter_sdiff hW hn)) (U.extend V.background) 1 hα hαc
    (fun x ν ρ hx ↦ ?_) (fun x hx i hi ↦ ?_) (fun c hc ↦ ?_) hjn b (hA _ h₁ h₁') (hA _ h₂ h₂')
  · rwa [straightExt_one, fieldAverage_one, ← Data.averages_apply_of_le hr _ hj] at this
  · exact plaqDev_extend_le_of_mem_regularFields D hG hα hU.1 _ hn
      ((hx.trans inter_subset_right).trans (inter_subset_inter_left sdiff_subset))
  · exact hax x i (hi.trans_eq (D.mem_sdiff_iff_eq_sc.1
      (mem_inter.1 (mem_inter.1 hx).2).2))
  · obtain ⟨hc₁, hc₂⟩ := mem_bondsIn.1 hc
    obtain ⟨hcY, hcW, hcΩ⟩ := by simpa only [A, mem_inter] using CubeGrid.mem_pointsIn.1 hc₁
    obtain ⟨hcY', hcW', hcΩ'⟩ := by simpa only [A, mem_inter] using CubeGrid.mem_pointsIn.1 hc₂
    rw [← Data.averages_apply_of_le hr _ hn]
    exact hdata n hn c (D.mem_layerBonds.2
      ⟨Or.inl (mem_sdiff.1 hcΩ).1, (mem_sdiff.1 hcΩ).2, (mem_sdiff.1 hcΩ').2⟩)
      (Scales.mem_bondsWithin.2 ⟨mem_inter.2 ⟨hcY, hcW⟩, mem_inter.2 ⟨hcY', hcW'⟩⟩)

end Localised

/-! ### The minimiser next to trivial data -/

/-- **The number `C_c = 8 B₆ c₁(½, δ₂)`** (Core, before `eq:a-star`), with the number
`c₁(α, δ) = 2²¹ L⁸ e^{2αδ} (αδ)⁻⁴` of `lem:summation` for the scale factor `L`
(`Lattices.ContSeq.c1`, `Cc_eq`).

This is the Core's number, and the one in the bound of `U_{1,2}` for the old sequence, that is, in
the `α₀` of the chain (`MinimiserConstants.cutFactor`).  The number
`LocalisedBackgroundConstants.Cc` of `lem:localised-background` is another one: its proof takes
`51 e^{4δ₂}` times this number. -/
def ComparisonConstants.Cc (Q : ComparisonConstants) (L : ℕ) : ℝ :=
  8 * Q.B₆ * (2 ^ 21 * (L : ℝ) ^ 8 * Real.exp (2 * (1 / 2 * Q.δ₂)) * (1 / 2 * Q.δ₂)⁻¹ ^ 4)

/-- `C_c = 8 B₆ c₁(½, δ₂)`, with the number `c₁` of any sequence of domains (`Lattices.ContSeq.c1`),
which depends on its scale factor only. -/
theorem ComparisonConstants.Cc_eq (Q : ComparisonConstants) {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    [NeZero R] (D : DomainSeq S e he R) :
    Q.Cc S.L = 8 * Q.B₆ * D.toSeqDom.toContSeq.c1 (1 / 2) Q.δ₂ :=
  rfl

/-- `C_c ≥ 0`. -/
theorem ComparisonConstants.Cc_nonneg (Q : ComparisonConstants) (L : ℕ) : 0 ≤ Q.Cc L := by
  have := Q.B₆_nonneg
  have := Q.δ₂_pos
  unfold ComparisonConstants.Cc
  positivity

/-- **The conditions on `M_c = L^{eMc}` under which `prop:comparison` and `lem:layer-gain` hold**
for a sequence of the block size `M_c` and the separation `27` (Core, `eq:layer-condition`): the
bound of `prop:comparison`, `27 M_c ≥ r₁(½, δ₂)`, and `27 δ_⋆ M_c ≥ 8 log L` with the rate
`δ_⋆ = ¼ δ₂`.  The Core's rate is `δ_⋆ = ¼ min{δ₀, δ₁, δ₂}`, and its condition implies this one. -/
structure ComparisonConstants.LayerCondition (Q : ComparisonConstants) (L eMc : ℕ) : Prop where
  /-- `27 M_c ≥ ϱ`, the bound of `prop:comparison`. -/
  ϱ_le : Q.ϱ ≤ ((27 * L ^ eMc : ℕ) : ℝ)
  /-- `27 M_c ≥ r₁(½, δ₂)`, the bound of `lem:summation`. -/
  r1_le : RetainedSmallField.blockR1 L (1 / 2) Q.δ₂ ≤ ((27 * L ^ eMc : ℕ) : ℝ)
  /-- `27 δ_⋆ M_c ≥ 8 log L`, for `δ_⋆ = ¼ δ₂`. -/
  log_le : 8 * Real.log L ≤ Q.δ₂ / 4 * ((27 * L ^ eMc : ℕ) : ℝ)

/-- **The conditions hold for every large block size**, at given numbers of `prop:comparison`: these
do not depend on `M_c`. -/
theorem ComparisonConstants.eventually_layerCondition (Q : ComparisonConstants) {L : ℕ}
    (hL : 2 ≤ L) : ∀ᶠ eMc in Filter.atTop, Q.LayerCondition L eMc := by
  have h : Filter.Tendsto (fun eMc : ℕ ↦ ((27 * L ^ eMc : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
    push_cast
    exact (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hL)).const_mul_atTop (by norm_num)
  have hδ := Q.δ₂_pos
  filter_upwards [h.eventually_ge_atTop Q.ϱ,
    h.eventually_ge_atTop (RetainedSmallField.blockR1 L (1 / 2) Q.δ₂),
    (h.const_mul_atTop (show 0 < Q.δ₂ / 4 by positivity)).eventually_ge_atTop
      (8 * Real.log L)] with eMc h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

namespace MinimiserConstants

variable [NeZero N] {L : ℕ}

/-- **A minimiser with trivial data in `Y` is trivial inside `Y`, up to a small field in the unit of
the coarse layer** (Core, the proof of `prop:chain-regular`, "The configuration `U_{1,2}` next to
the surface"), at the numbers `K` of `thm:minimiser` and `Q` of `prop:comparison`, with a number
`C_s` and for data regular with a constant `0 ≤ a ≤ a₁`.

Let `U` be a minimal configuration of a sequence `D` on a support `W` for data `V` regular with `a`.
Let `Y` be a union of cubes of the side `L M_c` and of blocks of points of `T^{(n)}`, with
`Y ∩ Ω_{n+1} = ∅`, whose points within `(4 M_c + 1) a_n` of the complement of `Y` lie in `Ω_n`, and
let `V` be `1` on the bonds of the layers of `D` in `Y ∩ W`.  Then, for a block size `M_c` as in
`eq:layer-condition`, there are a form `H` with values in `𝔤` and a gauge transformation `w` with
`U = (e^{ia₀H})^w` on the bonds in `Y ∩ W`, `w = 1` at the sites off `Ω₁`, `H = 0` on the bonds in
`Y ∩ W` with no end in `Ω₁`, and
`a_n‖H(x)‖ + a_n²‖(∇H)(x)‖ + a_n³‖(D^*DH)(x)‖ + a_n³‖(ΔH)(x)‖ ≤ L⁸ C_c · 4 C_s B₃ a`
at every site `x` in a block of the sequence localised to `Y`, of the order `n`, with its centre in
a set `A`, if the sites next to `A` lie in the domain `Ω'_n` of this sequence and `A` has no points
within `(4 M_c + 1) a_n` of the complement of `Y`.

The number `C_s` is that of `cor:axial-straight` for the averages of
`exists_bondDeviation_averages_localisedSeq_le`.  The number `LocalisedBackgroundConstants.Cs` comes
from the same corollary by another existence statement; no relation between the two is proved.

Here `Ω₁` is the first domain of `D`, not of the localised sequence.  The two clauses on it say that
`w` and `H` continue by `1` and `0` across a part of the boundary of `Y ∩ W` next to which there are
no points of `Ω₁`.  The Core uses this twice: in the proof of `prop:chain-regular`, to join the two
sides of the surface `∂𝒲₂`, and in that of `lem:inner-regular`, to continue the configuration of
`Y_- = 𝒲₂ \ 𝒲₁` by the trivial one outside `𝒲₂`.  The second is the case in which `D` is the inner
part of the cut sequence, `W = 𝒲₂`, and `Y` is the complement of `𝒲₁` in the torus, so that
`Y ∩ W = Y_-` and the sites next to `∂𝒲₂` are far from the complement of `Y`. -/
def HasTrivialDataBound (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput)
    (Q : ComparisonConstants) (Cs a₁ : ℝ) : Prop :=
  ∀ ⦃S : Scales⦄ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R]
    (D : DomainSeq S e he R), K.Fits D → ∀ ⦃heM₁ : K.eM₁ ≤ S.mT + S.k⦄
    (W : D.Support K.eM₁ heM₁ K.R₂) ⦃V : Data G S⦄ ⦃a : ℝ⦄, 0 ≤ a → a ≤ a₁ →
    IsRegularData hr D W.sites V a →
    ∀ ⦃U : SupportField G W.sites⦄, IsMinimal hr D W.sites hG K.a₀v V U →
    -- the localised sequence
    ∀ ⦃eMc M₁ : ℕ⦄ (heMc : eMc ≤ S.mT) (heMc_le : eMc ≤ e) (hR : 27 ≤ R) ⦃n : ℕ⦄ (hn : n ≤ S.k)
      ⦃Y : Finset (Site S.size)⦄ ⦃hg : eMc + 1 ≤ S.mT + S.k⦄, 11 ≤ S.L → 0 < M₁ →
      M₁ ≤ S.L ^ eMc → K.eM₁ ≤ eMc → K.R₂ * S.L ^ K.eM₁ ≤ S.L ^ eMc →
      Q.LayerCondition S.L eMc →
    -- the region
      (S.grid (eMc + 1) hg).IsUnion Y → (S.cells n hn).IsUnion Y →
      Disjoint Y (D.Ω (n + 1)) →
      (∀ x ∈ Y, x ∈ siteNbhd Yᶜ ((4 * S.L ^ eMc + 1) * S.L ^ n) → x ∈ D.Ω n) →
      (∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, b ∈ S.bondsWithin j hj (Y ∩ W.sites) →
        V j b.1 b.2 = 1) →
    ∃ (H : Form1 N S.size) (hH : ∀ μ x, H μ x ∈ G.lie) (w : Site S.size → G.carrier),
      SupportField.restrict (Y ∩ W.sites) (U.extend 1) =
        SupportField.restrict (Y ∩ W.sites) ((1 : GField G S.size).spacingMove hH w) ∧
      (∀ x ∉ D.Ω 1, w x = 1) ∧
      (∀ b ∈ bondsIn (Y ∩ W.sites), b.2 ∉ D.Ω 1 → b.2 + unit _ b.1 ∉ D.Ω 1 → H b.1 b.2 = 0) ∧
      ∀ (A : Finset (Site S.size)) (x : Site S.size),
        (∀ u ∈ A, ∀ v ∉ A, Blocks.dinf u v ≤ 1 →
          v ∈ (D.localisedSeq eMc M₁ Y heMc heMc_le hR n hn).Ω n) →
        Disjoint A (siteNbhd Yᶜ ((4 * S.L ^ eMc + 1) * S.L ^ n)) →
        SmallFieldBlocks.bc (D.localisedSeq eMc M₁ Y heMc heMc_le hR n hn).toDomSeq x ∈ A →
        comparisonFieldSize (1 : GField G S.size) H (S.spacing n) x ≤
          (S.L : ℝ) ^ 8 * Q.Cc S.L * (4 * Cs * K.B₃ * a)

/-- **A minimiser with trivial data in `Y` is trivial inside `Y`, up to a small field**
(`HasTrivialDataBound`; Core, the proof of `prop:chain-regular`): where `thm:minimiser` holds at the
numbers `K` and `prop:comparison` at the numbers `Q`, there are such numbers `C_s ≥ 1` and
`0 < a₁ ≤ a^v_1`.
They do not depend on the block size `M_c`.

The averages of the axial representative of `U` on the layers of the localised sequence are within
`C_s B₃ a` of `1`, and are `1` in `A` (`exists_bondDeviation_averages_localisedSeq_le`); by
`prop:comparison`(i) the restrictions of `U` and of the trivial field to `Y ∩ W` are minimal for
their averages, and `lem:layer-gain` applies with `m = n`: a path from `A` to a bond whose average
is not `1` leaves `A`, hence meets `Ω'_n`.

The gauge transformations of the proof are `1` at the points of the determining set, hence off `Ω₁`.
On a bond of `Y ∩ W` with no end in `Ω₁` the field `U` is its datum `1`, so that `e^{ia₀H} = 1`
there, and `H = 0` because `a₀‖H‖ < π` (`eq_zero_of_spacingMove_one_apply_eq_one`). -/
theorem IsMinimalOrbit.exists_hasTrivialDataBound {K : MinimiserConstants G r L}
    (hK : K.IsMinimalOrbit hr hG) {Q : ComparisonConstants}
    (hQ : Q.ComparesAt hG hr L K.eM₁ K.R₂) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ a₁ : ℝ, 0 < a₁ ∧ a₁ ≤ K.a₁v ∧ K.HasTrivialDataBound hr hG Q Cs a₁ := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_bondDeviation_averages_localisedSeq_le hr hG
  obtain ⟨hac, -, hQ⟩ := hQ
  have hB₃ := K.B₃_nonneg
  -- the smallness of `a`
  obtain ⟨a₁, ha₁, hsmall⟩ : ∃ a₁ : ℝ, 0 < a₁ ∧ ∀ a, 0 ≤ a → a ≤ a₁ →
      a ≤ K.a₁v ∧ K.B₃ * a ≤ cs ∧ K.B₃ * a ≤ Q.a₀ ∧
        (L : ℝ) ^ 2 * (K.B₃ * a) ≤ regAvgSmallConst G r L ∧
        2 * ((L : ℝ) ^ 2 * (K.B₃ * a)) ≤ Q.εMax ∧ Cs * (K.B₃ * a) ≤ r ∧
        Real.pi / 2 * (Cs * (K.B₃ * a)) ≤ Q.ρ ∧
        Real.pi * L ^ 8 * Q.Cc L * (Cs * (K.B₃ * a)) ≤ 1 := by
    have key : ∀ k c : ℝ, 0 < c → ∀ᶠ a in 𝓝 (0 : ℝ), k * a ≤ c := fun k c hc ↦
      ((continuous_const_mul k).tendsto' 0 0 (mul_zero k)).eventually (eventually_le_nhds hc)
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 <|
      (key 1 _ K.a₁v_pos).and <| (key K.B₃ _ hcs).and <| (key K.B₃ _ Q.a₀_pos).and <|
        (key (L ^ 2 * K.B₃) _ (Q.a₀_pos.trans_le hac)).and <|
        (key (2 * (L ^ 2 * K.B₃)) _ Q.εMax_pos).and <| (key (Cs * K.B₃) _ hr.pos).and <|
        (key (Real.pi / 2 * (Cs * K.B₃)) _ Q.ρ_pos).and <|
        key (Real.pi * L ^ 8 * Q.Cc L * (Cs * K.B₃)) _ one_pos
    refine ⟨δ / 2, half_pos hδ, fun a ha₀ ha ↦ ?_⟩
    have := h (y := a) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ha₀]; linarith)
    simpa only [one_mul, mul_assoc] using this
  refine ⟨Cs, hCs, a₁, ha₁, (hsmall a₁ ha₁.le le_rfl).1,
    fun S e he R _ D hD heM₁ W V a ha₀ ha hV U hU eMc M₁ heMc heMc_le hR n hn
      Y hg hL hM₁pos hM₁ he₁ hR₂ hMc hYg hYu hYn hYnear hVY ↦ ?_⟩
  obtain rfl : S.L = L := hD.L_eq
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hsmall a ha₀ ha
  have hα : 0 ≤ K.B₃ * a := mul_nonneg hB₃ ha₀
  -- the localised sequence, with its support `Y ∩ W`
  set D' := D.localisedSeq eMc M₁ Y heMc heMc_le hR n hn with hD'def
  let W' : D'.Support K.eM₁ heM₁ K.R₂ :=
    W.localisedInter hYg (he₁.trans (Nat.le_succ _)) hM₁pos hR₂
  have hD' : K.Fits D' := ⟨rfl, he₁, hR₂.trans (Nat.le_mul_of_pos_left _ (by norm_num)),
    hD.ten_mul_lt⟩
  have hcol : D'.HasCollar (Y ∩ W.sites) := W'.hasCollar hD'.two_le_R₂_mul
  have hblocks : D'.ContainsLayerBlocks (Y ∩ W.sites) := hcol.containsLayerBlocks hD'.two_mul_L_le
  have hDmin := hK.minimiserHyp hD W
  have hD'min := hK.minimiserHyp hD' W'
  -- the representative of `U` in the axial gauge, and the trivial field
  let 𝔱 := TransportRule.ofRetained S hr hG .axial
  let U₀ := axialMinimiser hr D W.sites hG 𝔱 K.a₀v K.a₁v V
  have hU₀ : IsComparisonSetting hG hr D W.sites D' (Y ∩ W.sites) V U₀ Q _ :=
    hK.isComparisonSetting_axialMinimiser hD hD' W W' (DomainSeq.localisedSeq_Ω_subset)
      inter_subset_right 𝔱 ha₀ h₁ h₃ h₄ h₅ hV
  have h1 : IsComparisonSetting hG hr D' (Y ∩ W.sites) D' (Y ∩ W.sites) 1 1 Q
      (2 * ((S.L : ℝ) ^ 2 * (K.B₃ * 0))) := by
    have := hK.isComparisonSetting_axialMinimiser hD' hD' W' W' (fun _ ↦ subset_rfl) subset_rfl 𝔱
      le_rfl K.a₁v_pos.le (by rw [mul_zero]; exact Q.a₀_pos.le)
      (by rw [mul_zero, mul_zero]; exact Q.a₀_pos.le.trans hac)
      (by rw [mul_zero, mul_zero, mul_zero]; exact Q.εMax_pos.le) (isRegularData_one hr D' _)
    rwa [axialMinimiser_one (W := W'.sites) hD'.two_mul_L_le hblocks hD'min.containsΩOneBonds
      hD'min.minimalOrbit K.a₀v_pos.le K.a₁v_pos.le
      (TransportRule.ofRetained_transportsOne hr hG .axial)] at this
  -- the averages of the representative
  have hconstr : U₀ ∈ constraintSet hr D W.sites hG (K.B₃ * a) V :=
    ⟨hDmin.axialMinimiser_mem_regularFields 𝔱 ha₀ h₁ hV,
      (hDmin.isMinimal_axialMinimiser 𝔱 (hV.mono h₁)).1.2⟩
  have havg := H .axial D hDmin.containsΩOneBonds.Ω_one_subset hα h₂ U₀ hconstr
    (hDmin.isAxialGaugeOn_axialMinimiser 𝔱 (hV.mono h₁)) heMc heMc_le hR hn hL hM₁ hYu hYn hYnear
    hVY
  have hext := hblocks.averages_extend_eqOnLayers hr inter_subset_right U₀ 1 V.background
  have hdev : (Data.averages hr (U₀.extend 1)).DeviationOnLayersLe D' (Y ∩ W.sites)
      (Data.averages hr 1) (Cs * (K.B₃ * a)) := fun j hj b hb hb₁ hb₂ ↦ by
    rw [Data.averages_one, bondDeviation_congr (hext.layer j hj b hb hb₁ hb₂) rfl]
    exact (havg j hj b hb (Scales.mem_bondsWithin.2 ⟨hb₁, hb₂⟩)).1
  have hR1 := hQ D' hD' heM₁ W' hMc.ϱ_le h1
  rw [SupportField.extend_one_one] at hR1
  obtain ⟨F, hF, w, (heq : SupportField.restrict (Y ∩ W.sites) _ = _), hw, hgain⟩ :=
    hR1.exists_eq_spacingMove_layerGain (hQ D' hD' heM₁ W' hMc.ϱ_le hU₀) hD'.two_mul_L_le
      hcol hac hMc.r1_le (by have := Q.δ₂_pos; positivity) (by linarith) hMc.log_le
      (by positivity) h₆ h₇ hdev
  -- `U` is a gauge transform of the representative
  obtain ⟨u, hu₁, hu⟩ := DomainSeq.mem_orbit_detGauges_iff.1 <|
    hDmin.minimalOrbit.isMinimal_orbit V a ha₀ h₁ hV U₀ U
      (hDmin.isMinimal_axialMinimiser 𝔱 (hV.mono h₁)) hU
  have huw : ∀ x ∉ D.Ω 1, (⇑u * w) x = 1 := fun x hx ↦ by
    rw [Pi.mul_apply, DomainSeq.apply_eq_one_of_mem_detGauges hu₁ hx,
      hw x fun h ↦ hx (DomainSeq.localisedSeq_Ω_subset _ h), one_mul]
  have hUeq : SupportField.restrict (Y ∩ W.sites) (U.extend 1) =
      SupportField.restrict (Y ∩ W.sites) ((1 : GField G S.size).spacingMove hF (⇑u * w)) := by
    have hres : SupportField.restrict (Y ∩ W.sites) (U.extend 1) =
        (SupportField.restrict (Y ∩ W.sites) (U₀.extend 1)).gauge u := by
      funext b
      have hb := bondsIn_mono (inter_subset_right (s₁ := Y)) b.2
      simp only [SupportField.restrict, SupportField.gauge, SupportField.extend_of_mem 1 _ hb, hu]
    rw [hres, ← GField.gauge_spacingMove, SupportField.restrict_gauge, heq]
    rfl
  refine ⟨F, hF, ⇑u * w, hUeq, huw, fun b hb hb₁ hb₂ ↦ ?_, fun A x hA hAY hx ↦ ?_⟩
  · -- off `Ω₁` the field is its datum `1`, and `e^{ia₀H}` is injective at small `H`
    obtain ⟨μ, x⟩ := b
    have hsc : D'.toDomSeq.sc x = 0 := (D'.mem_sdiff_iff_eq_sc.1 (mem_sdiff.2
      ⟨D'.Ω_zero ▸ mem_univ _, fun h ↦ hb₁ (DomainSeq.localisedSeq_Ω_subset _ h)⟩)).symm
    have hVb : V.EqOnLayers D (Y ∩ W.sites) 1 := ⟨fun j hj b hb hb₁ hb₂ ↦
      hVY j hj b hb (Scales.mem_bondsWithin.2 ⟨hb₁, hb₂⟩)⟩
    have hbW := bondsIn_mono (inter_subset_right (s₁ := Y)) hb
    have hU₁ : U.extend 1 μ x = 1 := by
      rw [SupportField.extend_of_mem _ _ hbW, ← SupportField.extend_of_mem V.background U hbW,
        extend_background_apply_of_notMem_Ω_one hU.1.2 hb₁ hb₂,
        hVb.background_apply_eq hb ⟨hb₁, hb₂⟩, Data.background_apply]
      rfl
    refine eq_zero_of_spacingMove_one_apply_eq_one hG
      ((congrFun hUeq ⟨_, hb⟩).symm.trans hU₁) (huw x hb₁) (huw _ hb₂) ?_
    refine (mul_norm_le_comparisonFieldSize (1 : GField G S.size) F (S.spacing_pos 0).le x
      μ).trans_lt ?_
    refine ((hgain 0 x 0 fun j hj b _ _ _ ↦ ⟨.of_mem (D'.Ω_zero ▸ mem_univ _),
      D'.siteDist_nonneg _ _⟩).trans (le_of_eq ?_)).trans_lt (h₈.trans_lt (by
        linarith [Real.pi_gt_three]))
    rw [hsc, div_self (S.spacing_pos 0).ne', Q.Cc_eq D']
    simp only [mul_zero, neg_zero, Real.exp_zero, one_pow, mul_one]
    ring
  · refine (hgain n x 0 fun j hj b hb hbW hne ↦ ⟨?_, D'.siteDist_nonneg _ _⟩).trans ?_
    · refine DomainSeq.PathsMeet.of_neighbours hA hx fun hbA ↦ disjoint_left.1 hAY hbA ?_
      have hbW' := Scales.mem_bondsWithin.1 hbW
      rw [Data.averages_one, hext.layer j hj b hb hbW'.1 hbW'.2] at hne
      exact (Scales.mem_bondsWithin.1 ((havg j hj b hb hbW).2 hne)).1
    · have hsc : D'.toDomSeq.sc x ≤ n := DomainSeq.le_of_mem_Ω
        (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) (mem_sdiff.1 (D'.mem_sdiff_sc x)).1
      have hratio : (S.spacing (D'.toDomSeq.sc x) / S.spacing n) ^ 5 ≤ 1 :=
        pow_le_one₀ (div_nonneg (S.spacing_pos _).le (S.spacing_pos _).le)
          ((div_le_one (S.spacing_pos n)).2 (S.spacing_monotone hsc))
      have hC : 0 ≤ (S.L : ℝ) ^ 8 * Q.Cc S.L * (Cs * (K.B₃ * a)) := by
        have := Q.Cc_nonneg S.L
        positivity
      rw [mul_zero, neg_zero, Real.exp_zero, mul_one]
      calc _ = Real.pi * ((S.L : ℝ) ^ 8 * Q.Cc S.L * (Cs * (K.B₃ * a))) *
            (S.spacing (D'.toDomSeq.sc x) / S.spacing n) ^ 5 := by rw [Q.Cc_eq D']; ring
        _ ≤ 4 * ((S.L : ℝ) ^ 8 * Q.Cc S.L * (Cs * (K.B₃ * a))) * 1 := by
          have := S.spacing_pos (D'.toDomSeq.sc x)
          have := S.spacing_pos n
          exact mul_le_mul (mul_le_mul_of_nonneg_right Real.pi_le_four hC) hratio (by positivity)
            (mul_nonneg (by norm_num) hC)
        _ = _ := by ring

end MinimiserConstants

end WilsonLoop

end CoreLean
