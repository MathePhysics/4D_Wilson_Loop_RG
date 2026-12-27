module

public import CoreLean.WilsonLoop.Core.LastTestsSupports
public import CoreLean.WilsonLoop.Core.SequenceSiteDistanceLayers
public import CoreLean.WilsonLoop.Core.StepPlaquettes
public import CoreLean.WilsonLoop.Core.WilsonTailCollar

/-!
# The inner plaquettes of the Wilson tail — restriction and distance

## Main statements

* `Label.IsSmallOld.wilsonInner_bond` identifies the data and straight references for (1), for
  arbitrary data which agree on the bonds of the label in `X`.
* `Label.IsSmallOld.wilsonInner_data`: the data of the third link and of the label agree there.
* `Label.wilsonInner_distance` gives the quarter width and the extra layer cost.

## Implementation notes

Restrict the body minimiser to all of `X`. In the second shell we can read the top
data before localising to `X`. For the layer cost use the original label, whose distance
is smaller and whose separation uses `M` in place of `M_c`.

## References

Core, `lem:wilson-tail`(1), `def:chain-pair`(i), `def:label-data`(i),(iii),
`lem:distance`(ii), `prop:chain-domains`(iii).
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean.WilsonLoop.Label

open Blocks

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (𝔟 : BoundaryParams C G)

local notation "W" => CubeGrid.unionSites (C.pi n ℓ.ord_le) X
local notation "Y" => Label.bodyDomain ℓ X 0
local notation "I₁" => Label.componentInterior ℓ X 1
local notation "I₂" => Label.componentInterior ℓ X 2
local notation "D" => Label.labelSeqOn ℓ 𝔟 W
local notation "B" => Label.labelSeqOn ℓ 𝔟 Y
local notation "width" => C.M * C.R n * C.L ^ n

/-- **Room for the lower layers** (Core, `lem:wilson-tail`(1)). -/
private theorem inner_margin (hL : 28 ≤ C.L) :
    32 * (C.L ^ 𝔟.eMc * C.L ^ n) ≤ width := by
  rw [← mul_assoc]
  refine le_trans ?_ (C.two_mul_pow_mul_pow_le_M_mul_R_mul_pow
    (show 𝔟.eMc + 1 < C.eM from 𝔟.eMc_add_two_le) n n)
  rw [pow_succ', ← mul_assoc 2]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

/-- The top minimal domain of the body contains the component (`lem:wilson-tail`(1)). -/
private theorem unionSites_subset_body_minimalDomain (hL : 28 ≤ C.L) :
    W ⊆ minimalDomain C.toScales 𝔟.eMc 𝔟.M₁ Y n := by
  have h := (C.r n ℓ.ord_le).distGE_enlargeSites_compl 2 W
  rw [CubeSystem.r_side] at h
  refine subset_minimalDomain_of_distGE (Nat.add_le_add 𝔟.heMc ℓ.ord_le)
    (h.symm.mono ?_ (compl_subset_compl.2 componentNbhd_two_subset_bodyDomain) Subset.rfl)
  have := inner_margin (n := n) 𝔟 hL
  have hd := minimalDepth_le_four_mul (S := C.toScales) (by omega) 𝔟.M₁_le n
  rw [mul_assoc 4] at hd
  omega

/-- A bond leaving the first shrink misses the second shrink (`lem:wilson-tail`(1)).
The shrinks use the grid `𝗋_n`. -/
private theorem notMem_bondsMeeting_shrink_two {i : ℕ} {hi : i ≤ C.k} (hin : i ≤ n)
    {c : Fin 4 × Site (C.cellNum i)} (ho : c ∉ C.bondsWithin i hi I₁) :
    c ∉ C.bondsMeeting i hi I₂ := by
  have h (x) (hx : x ∈ I₂) (y) (hy : dinf x y ≤ C.L ^ n) : y ∈ I₁ :=
    mem_componentInterior_of_dinf_le hx (hy.trans (C.pow_le_M_mul_R_mul_pow n))
  have hs := (C.cells i hi).dinf_centre_add_unit_le c.2 c.1
  rw [Scales.cells_side] at hs
  have hh := hs.trans (Nat.pow_le_pow_right C.L_pos hin)
  intro hm
  apply ho
  rw [Scales.mem_bondsWithin]
  rcases Scales.mem_bondsMeeting.1 hm with hl | hr
  · exact ⟨h _ hl _ (by simp), h _ hl _ hh⟩
  · exact ⟨h _ hr _ (by rwa [dinf_comm]), h _ hr _ (by simp)⟩

variable {r : ℝ} [CompactSpace G.carrier]

omit [CompactSpace G.carrier] in
/-- **The bonds of the label in the first shrink are kept** (Core, `lem:wilson-tail`(1),(4)): a bond
of the layer `n` of the label within `X^{∼-1}` is one of the label localised to `X`. -/
theorem mem_labelSeqOn_layerBonds_of_componentInterior (hL : 28 ≤ C.L)
    {c : Fin 4 × Site (C.cellNum n)} (hc : c ∈ ℓ.toDomainSeq.layerBonds n ℓ.ord_le)
    (h : c ∈ C.bondsWithin n ℓ.ord_le I₁) : c ∈ (D).layerBonds n ℓ.ord_le := by
  obtain ⟨hl, hr⟩ := Scales.mem_bondsWithin.1 (Scales.bondsWithin_mono
    (componentInterior_subset_minimalDomain (ℓ := ℓ) (X := X) hL 𝔟.M₁_le 𝔟.eMc_add_two_le le_rfl) h)
  rw [DomainSeq.mem_layerBonds, labelSeqOn, DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self n),
    DomainSeq.localisedSeq_Ω_of_le le_rfl]
  exact ⟨(ℓ.toDomainSeq.mem_layerBonds.1 hc).1.imp (fun h ↦ mem_inter.2 ⟨h, hl⟩)
    (fun h ↦ mem_inter.2 ⟨h, hr⟩), by simp⟩

omit [CompactSpace G.carrier] in
/-- **The bonds of the label localised to `X`** (Core, `lem:wilson-tail`(1)): within `X^{∼-1}` they
are bonds of the label, and the others lie in `X ∖ X^{∼-2}`. -/
theorem layerBonds_labelSeqOn_cases (hL : 28 ≤ C.L) {i : ℕ} {hi : i ≤ C.k}
    {c : Fin 4 × Site (C.cellNum i)} (hc : c ∈ (D).layerBonds i hi)
    (hw : c ∈ C.bondsWithin i hi W) :
    (c ∈ C.bondsWithin i hi I₁ ∧ c ∈ ℓ.toDomainSeq.layerBonds i hi) ∨
      (c ∉ C.bondsWithin i hi I₁ ∧ c ∈ C.bondsWithin i hi (W \ I₂)) := by
  by_cases h : c ∈ C.bondsWithin i hi I₁
  · exact .inl ⟨h, DomainSeq.mem_layerBonds_of_localisedSeq (ℓ.Ω_of_lt _ (Nat.lt_succ_self n)) hc
      (Scales.bondsWithin_mono (componentInterior_subset_minimalDomain (ℓ := ℓ) (X := X) hL
        𝔟.M₁_le 𝔟.eMc_add_two_le (le_refl n)) h)⟩
  have ho := notMem_bondsMeeting_shrink_two (ℓ := ℓ) (X := X) (DomainSeq.le_of_mem_layerBonds
    (DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self n)) hc) h
  obtain ⟨hl, hr⟩ := Scales.mem_bondsWithin.1 hw
  exact .inr ⟨h, Scales.mem_bondsWithin.2 ⟨mem_sdiff.2 ⟨hl, fun h ↦ ho (Scales.mem_bondsMeeting.2
    (.inl h))⟩, mem_sdiff.2 ⟨hr, fun h ↦ ho (Scales.mem_bondsMeeting.2 (.inr h))⟩⟩⟩

omit [CompactSpace G.carrier] in
/-- `X ∖ X^{∼-2}` lies in the last domain of the label (Core, `lem:wilson-tail`(1)). -/
private theorem IsSmallOld.unionSites_sdiff_subset_Ω (hX : ℓ.IsSmallOld P X) : W \ I₂ ⊆ ℓ.Ω n := by
  have h : W \ ℓ.Ω n ⊆ I₂ := hX.unionSites_sdiff_Ω_eq_componentInterior_two.subset
  exact fun x hx ↦ by_contra fun ho ↦ (mem_sdiff.1 hx).2
    (h (mem_sdiff.2 ⟨(mem_sdiff.1 hx).1, ho⟩))

omit [CompactSpace G.carrier] in
/-- **The bonds of the label localised to `X` are bonds of the body** (Core, `lem:wilson-tail`(1)),
if they are bonds of the label. -/
theorem mem_layerBonds_labelSeqOn_bodyDomain {i : ℕ} {hi : i ≤ C.k}
    {c : Fin 4 × Site (C.cellNum i)} (hc : c ∈ (D).layerBonds i hi)
    (h : c ∈ ℓ.toDomainSeq.layerBonds i hi) : c ∈ (B).layerBonds i hi := by
  have hsub : (D).Ω i ⊆ (B).Ω i :=
    inter_subset_inter Subset.rfl (minimalSeq_Ω_mono unionSites_subset_bodyDomain i)
  obtain ⟨-, hl, hr⟩ := ℓ.toDomainSeq.mem_layerBonds.1 h
  exact (B).mem_layerBonds.2 ⟨((D).mem_layerBonds.1 hc).1.imp (@hsub _) (@hsub _),
    fun h ↦ hl (DomainSeq.localisedSeq_Ω_subset _ h),
    fun h ↦ hr (DomainSeq.localisedSeq_Ω_subset _ h)⟩

omit [CompactSpace G.carrier] in
/-- **The shell of `X` lies in the last domain of the body** (Core, `lem:wilson-tail`(1)):
`X ∖ X^{∼-2} ⊆ Ω_n(𝖻_X)`. -/
theorem IsSmallOld.unionSites_sdiff_subset_labelSeqOn_Ω (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) :
    W \ I₂ ⊆ (B).Ω n := by
  rw [labelSeqOn, DomainSeq.localisedSeq_Ω_of_le le_rfl]
  exact subset_inter hX.unionSites_sdiff_subset_Ω (sdiff_subset.trans
    (unionSites_subset_body_minimalDomain (ℓ := ℓ) (X := X) 𝔟 hL))

/-- **References and agreement on the layers in `X`** (Core, `lem:wilson-tail`(1)), for arbitrary
data `V` of the body and `V'` of the component.  They agree on the bonds of the label, and at the
new bonds of the localisation to `X` the data `V'` are within `b` of the straight extension of the
top data `V_n`.  So on every inherited bond the two prescribed values agree, and only new bonds can
contribute to the distance estimate. -/
theorem IsSmallOld.wilsonInner_bond (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
    (hr : G.IsLogRadius r) {b : ℝ} {V V' : Data G C.toScales}
    (hold : ∀ i (hi : i ≤ C.k), ∀ c ∈ (D).layerBonds i hi, c ∈ C.bondsWithin i hi W →
      c ∈ ℓ.toDomainSeq.layerBonds i hi → V i c.1 c.2 = V' i c.1 c.2)
    (hnew : ∀ i (hi : i ≤ C.k), ∀ c ∈ (D).layerBonds i hi, c ∈ C.bondsWithin i hi W →
      c ∉ ℓ.toDomainSeq.layerBonds i hi →
      bondDeviation (V' i) (cubeData C hr n ℓ.ord_le (V n) i) c ≤ ENNReal.ofReal b)
    {i : ℕ} {hi : i ≤ C.k} {c : Fin 4 × Site (C.cellNum i)}
    (hc : c ∈ (D).layerBonds i hi) (hw : c ∈ C.bondsWithin i hi W) :
    (c ∈ (B).layerBonds i hi ∧ V i c.1 c.2 = V' i c.1 c.2) ∨
    (c ∉ ℓ.toDomainSeq.layerBonds i hi ∧ c ∈ C.bondsWithin i hi (ℓ.Ω n) ∧
      (B).IsLayerReference hr V hi c (cubeData C hr n ℓ.ord_le (V n) i) ∧
      bondDeviation (V' i) (cubeData C hr n ℓ.ord_le (V n) i) c ≤ ENNReal.ofReal b) := by
  by_cases h : c ∈ ℓ.toDomainSeq.layerBonds i hi
  · exact .inl ⟨mem_layerBonds_labelSeqOn_bodyDomain 𝔟 hc h, hold i hi c hc hw h⟩
  have hz := ((layerBonds_labelSeqOn_cases 𝔟 hL hc hw).resolve_left fun h' ↦ h h'.2).2
  refine .inr ⟨h, Scales.bondsWithin_mono hX.unionSites_sdiff_subset_Ω hz, ?_,
    hnew i hi c hc hw h⟩
  apply DomainSeq.IsLayerReference.straight ℓ.ord_le
    (DomainSeq.le_of_mem_layerBonds (DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self n)) hc)
  rw [labelSeqOn, DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self n), sdiff_empty]
  exact Scales.bondsWithin_mono (hX.unionSites_sdiff_subset_labelSeqOn_Ω 𝔟 hL) hz

/-- **The data of the third link and of the label** (Core, `lem:wilson-tail`(1),
`def:chain-pair`(i), `def:label-data`(i),(iii)) satisfy the hypotheses of
`IsSmallOld.wilsonInner_bond`, for a gauge field `F`: `V` is `V'` on the first shrink, including the
common field on `W_h^{∼1}`, and the averages of `F` elsewhere, and `V'` is the straight extension of
`M^n(F)` off the second shrink. At the new bonds `V'` is equal to the straight extension of `V_n`.
-/
theorem IsSmallOld.wilsonInner_data (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
    (hr : G.IsLogRadius r) {F : GField G C.size} {V V' : Data G C.toScales}
    (hchain : ∀ i (hi : i ≤ C.k), ∀ c ∈ ℓ.toDomainSeq.layerBonds i hi,
      c ∈ C.bondsWithin i hi W → V i c.1 c.2 = if c ∈ C.bondsWithin i hi I₁
        then V' i c.1 c.2 else Data.averages hr F i c.1 c.2)
    (hlabel : ∀ i (hi : i ≤ C.k), ∀ c ∈ (D).layerBonds i hi, c ∈ C.bondsWithin i hi W →
      c ∉ C.bondsMeeting i hi I₂ →
      V' i c.1 c.2 = cubeData C hr n ℓ.ord_le (Data.averages hr F n) i c.1 c.2) :
    (∀ i (hi : i ≤ C.k), ∀ c ∈ (D).layerBonds i hi, c ∈ C.bondsWithin i hi W →
      c ∈ ℓ.toDomainSeq.layerBonds i hi → V i c.1 c.2 = V' i c.1 c.2) ∧
    ∀ i (hi : i ≤ C.k), ∀ c ∈ (D).layerBonds i hi, c ∈ C.bondsWithin i hi W →
      c ∉ ℓ.toDomainSeq.layerBonds i hi →
      V' i c.1 c.2 = cubeData C hr n ℓ.ord_le (V n) i c.1 c.2 := by
  have ho {i : ℕ} {hi : i ≤ C.k} {c : Fin 4 × Site (C.cellNum i)}
      (hc : c ∈ C.bondsWithin i hi (W \ I₂)) : c ∉ C.bondsMeeting i hi I₂ :=
    disjoint_right.1 (Scales.disjoint_bondsMeeting_bondsWithin disjoint_sdiff) hc
  have ht : ℓ.toDomainSeq.Ω (n + 1) = ∅ := ℓ.Ω_of_lt _ (Nat.lt_succ_self n)
  refine ⟨fun i hi c hc hw hl ↦ ?_, fun i hi c hc hw hl ↦ ?_⟩
  · rw [hchain i hi c hl hw]
    split_ifs with h
    · rfl
    have hz := ((layerBonds_labelSeqOn_cases 𝔟 hL hc hw).resolve_left fun h' ↦ h h'.1).2
    obtain rfl : i = n := (DomainSeq.le_of_mem_layerBonds ht hl).eq_or_lt.resolve_right fun hlt ↦
      (ℓ.toDomainSeq.mem_layerBonds.1 hl).2.1 (ℓ.toDomainSeq.Ω_anti hlt
        (hX.unionSites_sdiff_subset_Ω (Scales.mem_bondsWithin.1 hz).1))
    rw [hlabel _ _ c hc hw (ho hz), cubeData_self]
  have hz := ((layerBonds_labelSeqOn_cases 𝔟 hL hc hw).resolve_left fun h' ↦ hl h'.2).2
  have hu : (C.cells n ℓ.ord_le).IsUnion (W \ I₂) :=
    ((hX.isUnion_r.sdiff ((C.r n ℓ.ord_le).isUnion_shrinkSites _ 2)).of_dvd
      (C.pi_side_dvd_r ℓ.ord_le)).of_dvd (C.cells_side_dvd_pi ℓ.ord_le)
  have he : EqOnBondsIn (n := C.cellNum n) ((C.cells n ℓ.ord_le).pointsIn (W \ I₂))
      (Data.averages hr F n) (V n) := by
    intro b hb
    have hb' := Scales.mem_bondsWithin_iff_mem_bondsIn.2 hb
    have hbL : b ∈ ℓ.toDomainSeq.layerBonds n ℓ.ord_le := by
      rw [DomainSeq.mem_layerBonds, ht]
      exact ⟨.inl (hX.unionSites_sdiff_subset_Ω (Scales.mem_bondsWithin.1 hb').1), by simp⟩
    have hw' := Scales.bondsWithin_mono sdiff_subset hb'
    rw [hchain _ _ b hbL hw']
    split_ifs with h'
    · rw [hlabel n ℓ.ord_le b (mem_labelSeqOn_layerBonds_of_componentInterior 𝔟 hL hbL h') hw'
        (ho hb'), cubeData_self]
    · rfl
  rw [hlabel i hi c hc hw (ho hz)]
  exact Data.eqOnBondsUpTo_iff.1 (he.eqOnBondsUpTo_cubeData hr hu) i hi
    (DomainSeq.le_of_mem_layerBonds (DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self n)) hc) c
    (Scales.mem_bondsWithin_iff_mem_bondsIn.1 hz)

section Distance

omit [CompactSpace G.carrier]

variable {p : Site C.size × Fin 4 × Fin 4} {z : Site C.size}

/-- **An inner corner retains its layer** (Core, `lem:wilson-tail`(1)). Its half-width
margin puts it in the last minimal domain of the localisation. -/
theorem sc_le_labelSeqOn_of_wilsonInnerWeight (hL : 28 ≤ C.L)
    (hp : ℓ.wilsonInnerWeight X p ≠ 0) (hz : z ∈ plaqCorners p.1 p.2.1 p.2.2) :
    ℓ.toDomainSeq.toDomSeq.sc z ≤ (D).toDomSeq.sc z := by
  refine ((D).toDomSeq.mem_iff _ _).1 ((D).mem_toDomSeq_Ω.2 ?_)
  rw [labelSeqOn, DomainSeq.localisedSeq_Ω_of_le (ℓ.sc_le z)]
  refine mem_inter.2 ⟨ℓ.le_sc_iff.1 le_rfl, minimalDomain_anti (ℓ.sc_le z) ?_⟩
  refine mem_minimalDomain_of_distGE (Nat.add_le_add 𝔟.heMc ℓ.ord_le) fun y hy v hv ↦ ?_
  obtain rfl := (mem_singleton.1 hv).symm
  have h : width ≤ 2 * dinf z y := by_contra fun h ↦ hp (ite_eq_right fun H ↦ h (H z hz y hy))
  have ht := minimalDepth_le_four_mul (S := C.toScales) (by omega) 𝔟.M₁_le n
  rw [mul_assoc 4] at ht
  rw [dinf_comm y]
  have := inner_margin (n := n) 𝔟 hL
  have := C.one_le_M_mul_R_mul_pow n
  omega

/-- **The extra cost of crossing the layers** (Core, `lem:wilson-tail`(1), `lem:distance`(ii)).
Measure distance in the original label. Its block size `M ≥ 2 M_c` absorbs the loss of
`1/L` in the additive distance bound. Localisation only increases the distance. -/
private theorem inner_layers {x y : Site C.size} {j : ℕ}
    (hx : ℓ.toDomainSeq.toDomSeq.sc x ≤ j + 1) (hy : y ∈ ℓ.Ω n)
    (hd : width ≤ 4 * dinf x y) :
    (C.M : ℝ) * C.R n / 4 + 27 * (C.L : ℝ) ^ 𝔟.eMc * ((n - j - 2 : ℕ) : ℝ) ≤
      (D).siteDist x y := by
  have hxy : x ≠ y := by
    rintro rfl
    rw [dinf_self] at hd
    have := C.one_le_M_mul_R_mul_pow n
    omega
  have h := ℓ.toDomainSeq.dinf_div_pow_add_le_siteDist (A := ({y} : Finset _)ᶜ)
    (j := j + 1) ℓ.ord_le (ℓ.Ω_of_lt _ (Nat.lt_succ_self n))
    (fun _ _ v hv _ ↦ by simpa using (show v = y by simpa using hv).symm ▸ hy)
    (mem_compl.2 (by simpa using hxy)) (by simp : y ∉ ({y} : Finset _)ᶜ)
    (fun h ↦ hx.not_gt (ℓ.le_sc_iff.2 h))
  rw [show n - (j + 1) - 1 = n - j - 2 by omega] at h
  refine le_trans (add_le_add ?_ ?_) (h.trans
    (DomainSeq.siteDist_le_of_Ω_subset (fun _ ↦ DomainSeq.localisedSeq_Ω_subset _) x y))
  · rw [le_div_iff₀ (pow_pos (by exact_mod_cast C.L_pos) _), div_mul_eq_mul_div,
      div_le_iff₀ (by norm_num), mul_comm _ (4 : ℝ)]
    exact_mod_cast hd
  have hL : (2 : ℝ) ≤ C.L := by exact_mod_cast le_trans (by norm_num : 2 ≤ 3) C.three_le_L
  have hhalf : 1 / 2 ≤ 1 - (C.L : ℝ)⁻¹ := by
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hL,
      one_div (C.L : ℝ)]
  have hm : 2 * (C.L : ℝ) ^ 𝔟.eMc ≤ (C.L : ℝ) ^ C.eM := by
    refine (mul_le_mul_of_nonneg_right hL (by positivity)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by linarith) (by have := 𝔟.eMc_add_two_le; omega)
  push_cast
  rw [← mul_assoc (1 - _)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hhalf (show 0 ≤ (C.L : ℝ) ^ C.eM by positivity)]

/-- **Distance to a possible discrepancy of the averages** (Core, `lem:wilson-tail`(1)).
An outer bond lies within `(4 M_c + 1) a_n` of the exterior. The first term pays for
the distance to this strip, the second for the layers below the order `m ≤ n`. -/
theorem wilsonInner_distance (hL : 28 ≤ C.L) (hp : p.2.1 < p.2.2)
    (hw : ℓ.wilsonInnerWeight X p ≠ 0) (hz : z ∈ plaqCorners p.1 p.2.1 p.2.2)
    {j m : ℕ} (hj : ℓ.toDomainSeq.toDomSeq.sc p.1 ≤ j) (hm : m ≤ n)
    {i : ℕ} {hi : i ≤ C.k} {c : Fin 4 × Site (C.cellNum i)}
    (hc : c ∈ (D).layerBonds i hi) (ho : c ∉ ℓ.toDomainSeq.layerBonds i hi)
    (hΩ : c ∈ C.bondsWithin i hi (ℓ.Ω n)) {y : Site (C.cellNum i)} (hy : y ∈ bondEnds c) :
    (C.M : ℝ) * C.R n / 4 + 27 * (C.L : ℝ) ^ 𝔟.eMc * ((m - j - 2 : ℕ) : ℝ) ≤
      (D).siteDist (SmallFieldBlocks.bc (D).toDomSeq z) ((C.cells i hi).centre y) := by
  have hnear := DomainSeq.bondsWithin_siteNbhd_of_notMem_layerBonds (by omega)
    𝔟.M₁_le (ℓ.Ω_of_lt _ (Nat.lt_succ_self n)) hc ho
  have key {A : Finset (Site C.size)} (h : c ∈ C.bondsWithin i hi A) :
      (C.cells i hi).centre y ∈ A := by
    obtain ⟨hl, hr⟩ := Scales.mem_bondsWithin.1 h
    rcases mem_bondEnds.1 hy with rfl | rfl <;> assumption
  obtain ⟨u, hu, hdu⟩ := mem_siteNbhd.1 (key hnear)
  have hsc : (D).toDomSeq.sc z ≤ ℓ.toDomainSeq.toDomSeq.sc z :=
    ℓ.le_sc_iff.2 (DomainSeq.localisedSeq_Ω_subset _ (((D).toDomSeq.mem_iff _ _).2 le_rfl))
  have hx : ℓ.toDomainSeq.toDomSeq.sc (SmallFieldBlocks.bc (D).toDomSeq z) ≤ j + 1 := by
    rw [DomainSeq.bc_toDomSeq_eq_centre_cubeOf, ℓ.toDomainSeq.sc_centre_cubeOf hsc]
    exact (ℓ.toDomainSeq.toDomSeq.sc_le_succ_of_mem_plaqCorners ℓ.one_le_toDomSeq_RM
      hp.ne (mem_plaqCorners_self ..) hz).trans (Nat.succ_le_succ hj)
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Nat.cast_le.2 (show m - j - 2 ≤ n - j - 2 by omega)) (by positivity)))
    (inner_layers (ℓ := ℓ) (X := X) 𝔟 hx (key hΩ) ?_)
  have hd : width ≤ 2 * dinf z u := by_contra fun h ↦ hw (ite_eq_right fun H ↦ h (H z hz u hu))
  have := (SmallFieldBlocks.dinf_bc_lt (D).toDomSeq z).le.trans
    (Nat.pow_le_pow_right C.L_pos (hsc.trans (ℓ.sc_le z)))
  have := dinf_triangle z (SmallFieldBlocks.bc (D).toDomSeq z) u
  have := dinf_triangle (SmallFieldBlocks.bc (D).toDomSeq z) ((C.cells i hi).centre y) u
  have := inner_margin (n := n) 𝔟 hL
  have := Nat.le_mul_of_pos_left (C.L ^ n) (pow_pos C.L_pos 𝔟.eMc)
  rw [add_mul, one_mul, mul_assoc] at hdu
  omega

end Distance

end CoreLean.WilsonLoop.Label
