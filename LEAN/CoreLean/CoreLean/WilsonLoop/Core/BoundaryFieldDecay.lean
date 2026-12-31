module

public import CoreLean.WilsonLoop.Core.BlockNormAtBase
public import CoreLean.WilsonLoop.Core.BodyCentres
public import CoreLean.WilsonLoop.Core.ChainFirstFields
public import CoreLean.WilsonLoop.Core.ChainPairDomains
public import CoreLean.WilsonLoop.Core.ParameterFieldDecay
public import CoreLean.WilsonLoop.Core.ReferenceFieldLemmas
public import CoreLean.WilsonLoop.Core.LinearAverageOne
public import CoreLean.WilsonLoop.Core.MinimalSequenceCollar
public import CoreLean.WilsonLoop.Core.OuterLayerBonds
public import CoreLean.WilsonLoop.Core.SequenceSpacingDistance

/-!
# The fields of the chain near the boundary of their domains

The field of the chain with the domain `Y` is small near the boundary of `Y` (Core
`lem:boundary-field-first`, `lem:boundary-field-second`, `lem:boundary-field-third`): its constraint
field lives on the bonds in a region of every treated component, which is far from the complement of
the component and hence from the boundary of `Y`, and which is surrounded by the layer `n`.  So the
field decays, by the decay of the functions with parameters (`prop:parameter-field`(v), (vii)), and
is the smaller the finer the layer is.  The file has this for a field of any of the three sequences
of the chain, and the bound of the first field.

## Main definitions

* `Label.AreSmallOld.IsSourceRegion`: the regions in the components in which the sources of a field
  of the chain lie, for the sequence of the field.
* `DomainSeq.DecaysFrom`: the decay of a form from a set (`eq:cut-source-supposition`).

## Main statements

* `Label.AreSmallOld.IsSourceRegion.le_siteDist`: "The distance" of the three proofs: a point next
  to a source is at the weighted distance `5M`, and `27M(n - m - 1)`, from a site of the layer `m`
  near the boundary of the domain.
* `DomainSeq.decaysFrom_paramCubeField_of_le`, `.decaysFrom_paramCubeSourceField_of_le` give
  decay from the constraints and the source for any bound on the retained rows.
* `Label.AreSmallOld.IsSourceRegion.yNorm_paramCubeField_le`, `.yNorm_paramCubeSourceField_le`: "The
  bound" of the proofs, in the norms of the blocks, for a field with parameters whose constraint
  field lives on the bonds of the regions, without and with a source.
* `LocalisedSetting.unit_le_of_yNorm`: a bound in the norms of the blocks is one in the norm
  `N(𝐇; y) + [𝐇]_β(y)` of `eq:unit-norms`, formed with the gauge field of a base.
* `Label.AreSmallOld.unit_firstField_le`: **`eq:boundary-field-first`** for the field `𝐇₃` of
  `eq:chain-fields`, from a bound `r₀` of its constraint field.  With `r₀ = 4B₈M⁶ε` it is that of
  the Core.

## Implementation notes

* **The boxes in `Y`.**  The Core's proof has the constraint field vanish off the bonds with an end
  in `Λ_𝒳 ∩ Y₃`, and takes the bound of the boxes from `prop:first-configuration`, for the
  components in `Y₃`.  But the centre of the field consists of the cubes of `Y` which touch a box
  (`def:chain-fields`), and `def:chain-pair` allows components in `Y` which do not meet `Y₃`, on
  whose boxes the constraint field does not vanish.  So the hypothesis on the constraint field is
  asked on the cubes of the field, which lie in `Y`.  A site near `Y₃` is far from the boxes of such
  a component too: a point of `Y₃` near it does not belong to the component.
* **The frame.**  The statements are about the transform `Ad_k⁻¹ 𝐇` of the field by the
  transformation `k` of the frame, at the configuration of the frame.  For the first field of the
  Core `k = 1`; the form with `k` is that of `lem:boundary-field-second`.

## References

* Core `lem:boundary-field-first`, `lem:boundary-field-second`, `lem:boundary-field-third`,
  `def:chain-fields`, `def:chain-pair`, `prop:parameter-field`,
  `eq:unit-norms`, `def:block-size`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Lattices SeqDom SequenceAverages SequenceIndex Transports WalkFamilies WalkLocal

/-! ### The numbers -/

/-- **The numbers of `lem:boundary-field-first`** (Core, "The distance"): the exponential of the
weighted distance `d ≥ 5M`, `d ≥ 27M(k - 1)`, with `k = n - m`. -/
theorem exp_neg_le_four_mul_four_pow {δ M d : ℝ} {k : ℕ} (hδ : 0 ≤ δ) (hδM : 2 ≤ δ * M)
    (h₁ : 5 * M ≤ d) (h₂ : 27 * M * (k - 1) ≤ d) :
    Real.exp (-(δ / 2 * d)) ≤ 4 * Real.exp (-(δ * M)) * (1 / 4) ^ k := by
  rcases k with _ | j
  · rw [pow_zero, mul_one]
    have : Real.exp (-(δ / 2 * d)) ≤ Real.exp (-(δ * M)) := Real.exp_le_exp.2 (by nlinarith)
    linarith [Real.exp_pos (-(δ * M))]
  · have h₃ : δ * M + j * 2 ≤ δ / 2 * d := by
      push_cast at h₂
      have h₄ : δ * (5 * M + 27 * M * j) ≤ δ * (2 * d) :=
        mul_le_mul_of_nonneg_left (by linarith) hδ
      have h₅ : (2 : ℝ) * j ≤ δ * M * j := mul_le_mul_of_nonneg_right hδM j.cast_nonneg
      have h₆ : 0 ≤ (j : ℝ) := j.cast_nonneg
      nlinarith
    have h₄ : Real.exp (-2) ≤ 1 / 4 := by
      rw [Real.exp_neg, ← one_div]
      refine one_div_le_one_div_of_le (by norm_num) ?_
      have := Real.add_one_le_exp (1 : ℝ)
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    calc _ ≤ Real.exp (-(δ * M) + j * (-2)) := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp (-(δ * M)) * Real.exp (-2) ^ j := by rw [Real.exp_add, Real.exp_nat_mul]
      _ ≤ Real.exp (-(δ * M)) * (1 / 4) ^ j := by gcongr
      _ = _ := by ring

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (C.pi n ℓ.ord_le).Idx}
  {y : Site C.size} {r : ℕ}

/-! ### The distance -/

variable {e R : ℕ} {he : e ≤ C.mT} [NeZero R]

/-- **The regions of the sources of a field of the chain** (Core, "The distance" in the proofs of
`lem:boundary-field-first`, `lem:boundary-field-second`, `lem:boundary-field-third`), for the
sequence `D` of the field: a region `Λ X` in every component `X` of `𝒳`, at the distance `7 M a_n`
from the complement of `X`, off which `D` is the new sequence of the chain, while in it the domains
of `D` are smaller.  For the first two fields `Λ X` is the box `Λ_X`, and for the third one the set
`X^{∼-1}` with the operation of `𝗋_n`.

The Core follows a path from a site near the boundary of the domain to a source through a point next
to the region, which lies in the layer `n`.  We compare with the new sequence instead, whose layer
`n` contains all of `X`: its weighted distance is the smaller one
(`DomainSeq.siteDist_le_of_Ω_subset`). -/
structure Label.AreSmallOld.IsSourceRegion (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L)
    (Λ : Finset (C.pi n ℓ.ord_le).Idx → Finset (Site C.size)) (D : DomainSeq C.toScales e he R) :
    Prop where
  /-- The regions are far from the complements of the components. -/
  distGE : ∀ X ∈ 𝒳, DistGE (7 * (C.M * C.L ^ n)) (Λ X) ((C.pi n ℓ.ord_le).unionSites X)ᶜ
  /-- The domains lie in those of the new sequence. -/
  subset : ∀ i, D.Ω i ⊆ (h𝒳.chainNewSeq hL).Ω i
  /-- Off the regions the domains are those of the new sequence. -/
  mem_Ω : ∀ i, ∀ x ∈ (h𝒳.chainNewSeq hL).Ω i, (∀ X ∈ 𝒳, x ∉ Λ X) → x ∈ D.Ω i

namespace Label.AreSmallOld.IsSourceRegion

variable {h𝒳 : ℓ.AreSmallOld P 𝒳} {hL : 28 ≤ C.L}
  {Λ : Finset (C.pi n ℓ.ord_le).Idx → Finset (Site C.size)} {D : DomainSeq C.toScales e he R}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {w x z : Site C.size}

omit [NeZero R] in
/-- The sequence of the field has the order `n`. -/
theorem Ω_succ (hS : h𝒳.IsSourceRegion hL Λ D) : D.Ω (n + 1) = ∅ :=
  subset_empty.1 ((hS.subset _).trans (chainNewSeq_Ω_succ (h𝒳 := h𝒳) (hL := hL)).subset)

omit [NeZero R] in
/-- The layers of the sequence of the field are at most `n`. -/
theorem sc_le (hS : h𝒳.IsSourceRegion hL Λ D) (x : Site C.size) : D.toDomSeq.sc x ≤ n :=
  D.sc_le_of_notMem (by simp [hS.Ω_succ])

omit [NeZero R] in
/-- **The sources are far from the boundary of the domain** (Core `lem:boundary-field-first`, "The
distance"), also those in the components which do not meet the domain: a point near `y` is outside
the component of the source. -/
theorem le_dinf (hS : h𝒳.IsSourceRegion hL Λ D) (hY : Cubes.IsUnionOfComponents 𝒳 Y)
    (hX : X ∈ 𝒳) (hw : w ∈ Λ X) (hy : y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y) r)
    (hy' : y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y)ᶜ r) :
    7 * (C.M * C.L ^ n) ≤ dinf w y + r := by
  obtain ⟨p, hp, hyp⟩ := mem_siteNbhd.1 hy
  obtain ⟨q, hq, hyq⟩ := mem_siteNbhd.1 hy'
  obtain ⟨v, hv, hyv⟩ : ∃ v ∉ (C.pi n ℓ.ord_le).unionSites X, dinf y v ≤ r := by
    by_cases h : (X ∩ Y).Nonempty
    · exact ⟨q, fun h' ↦ mem_compl.1 hq (CubeGrid.unionSites_mono (hY X hX h) h'), hyq⟩
    · exact ⟨p, fun h' ↦ h ⟨_, mem_inter.2
        ⟨CubeGrid.mem_unionSites.1 h', CubeGrid.mem_unionSites.1 hp⟩⟩, hyp⟩
  have h₁ := hS.distGE X hX w hw v (mem_compl.2 hv)
  have h₂ := dinf_triangle w y v
  omega

/-- **The weighted distance of the sources from the boundary of the domain** (Core
`lem:boundary-field-first`, `lem:boundary-field-second`, `lem:boundary-field-third`, "The
distance"): the weighted distance of a point within `a_n` of a source from the point `bc(y)` of the
determining set at a site `y` near the boundary, in the layer `m`, is at least `5M`, and at least
`27M(n - m - 1)` by `lem:distance`(ii). -/
theorem le_siteDist (hS : h𝒳.IsSourceRegion hL Λ D) (hY : Cubes.IsUnionOfComponents 𝒳 Y)
    (hX : X ∈ 𝒳) (hw : w ∈ Λ X) (hwz : dinf w z ≤ C.L ^ n)
    (hy : y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y) r)
    (hy' : y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y)ᶜ r)
    (hr : r + 2 * C.L ^ n ≤ 2 * (C.M * C.L ^ n)) :
    max (5 * C.M : ℝ) (27 * C.M * ((n - D.toDomSeq.sc y : ℕ) - 1)) ≤
      D.siteDist z (SmallFieldBlocks.bc D.toDomSeq y) := by
  set y' := SmallFieldBlocks.bc D.toDomSeq y
  set D' := h𝒳.chainNewSeq hL
  have hn := hS.sc_le y
  have hyy' : dinf y y' ≤ C.L ^ n := by
    have := (dinf_bc_lt (S := D.toSeqDom) (y.cast D.size_eq_N0)).le
    rw [D.bc_toSeqDom_cast, dinf_cast, D.sc_toSeqDom_cast] at this
    exact this.trans (Nat.pow_le_pow_right C.L_pos hn)
  have hL₀ : (0 : ℝ) < (C.L : ℝ) ^ n := pow_pos (by exact_mod_cast C.L_pos) _
  have hp : 0 < C.L ^ n := Nat.pow_pos C.L_pos
  refine le_trans ?_ (D'.siteDist_le_of_Ω_subset hS.subset z y')
  refine max_le ?_ ?_
  · refine le_trans ?_ (D'.dinf_div_pow_le_siteDist (chainNewSeq_Ω_succ (h𝒳 := h𝒳) (hL := hL)) z y')
    rw [le_div_iff₀ hL₀]
    have h₁ := hS.le_dinf hY hX hw hy hy'
    have h₂ := dinf_triangle w z y
    have h₃ := dinf_triangle z y' y
    rw [dinf_comm y' y] at h₃
    have : 5 * (C.M * C.L ^ n) ≤ dinf z y' := by omega
    calc (5 * C.M * C.L ^ n : ℝ) = (5 * (C.M * C.L ^ n) : ℕ) := by push_cast; ring
      _ ≤ _ := by exact_mod_cast this
  · have hzn : n ≤ D'.toDomSeq.sc z := by
      refine (D'.toDomSeq.mem_iff z n).1 (D'.mem_toDomSeq_Ω.2
        (h𝒳.unionSites_subset_chainNewSeq_Ω hL hX (by_contra fun hz ↦ ?_)))
      have h₁ := hS.distGE X hX w hw z (mem_compl.2 hz)
      have h₂ : C.L ^ n ≤ C.M * C.L ^ n := Nat.le_mul_of_pos_left _ (Nat.pow_pos C.L_pos)
      omega
    have hy'n : D'.toDomSeq.sc y' ≤ D.toDomSeq.sc y := by
      rw [← (SmallFieldBlocks.sc_bc D.toDomSeq y : D.toDomSeq.sc y' = _)]
      refine (D.toDomSeq.mem_iff y' _).1 (D.mem_toDomSeq_Ω.2 (hS.mem_Ω _ y'
        (D'.mem_toDomSeq_Ω.1 ((D'.toDomSeq.mem_iff y' _).2 le_rfl)) fun X' hX' hy₀ ↦ ?_))
      have h₁ := hS.le_dinf hY hX' hy₀ hy hy'
      rw [dinf_comm] at h₁
      omega
    have h₁ := (abs_le.1 (D'.abs_sc_sub_sc_le z y')).2
    have hR : (0 : ℝ) < 27 * C.M := by
      have : (0 : ℝ) < C.M := by exact_mod_cast Nat.pow_pos C.L_pos
      positivity
    rw [show ((27 : ℕ) : ℝ) * (C.L : ℝ) ^ C.eM = 27 * C.M by simp [CubeSystem.M]] at h₁
    rw [← le_div_iff₀' hR, Nat.cast_sub hn]
    have h₂ : (n : ℝ) ≤ D'.toDomSeq.sc z := by exact_mod_cast hzn
    have h₃ : (D'.toDomSeq.sc y' : ℝ) ≤ D.toDomSeq.sc y := by exact_mod_cast hy'n
    linarith

/-- **The decay between the sources and the sites near a site `y` at the boundary of the domain**
(Core, "The distance" in the proofs of the three lemmas), at the sites `x` within `a_m + 1` of `y`,
where the scale is at most `m + 1`. -/
theorem exists_exp_le (hS : h𝒳.IsSourceRegion hL Λ D) (hR : 2 ≤ R)
    (hY : Cubes.IsUnionOfComponents 𝒳 Y)
    (hy : y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y) r)
    (hy' : y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y)ᶜ r)
    (hr : r + 4 * C.L ^ n ≤ 2 * (C.M * C.L ^ n)) {δ : ℝ} (hδ : 0 ≤ δ) (hδM : 2 ≤ δ * C.M)
    (hx : dinf y x ≤ C.L ^ D.toDomSeq.sc y + 1) :
    ∃ d : ℝ, (∀ X ∈ 𝒳, ∀ w ∈ Λ X, ∀ z, dinf w z ≤ C.L ^ n →
        d ≤ D.siteDist z (SmallFieldBlocks.bc D.toDomSeq x)) ∧
      Real.exp (-(δ / 2 * d)) ≤ 16 * Real.exp (-(δ * C.M)) * (1 / 4) ^ (n - D.toDomSeq.sc y) := by
  have hp₀ := Nat.pow_pos (n := D.toDomSeq.sc y) C.L_pos
  have hp := Nat.pow_le_pow_right C.L_pos (hS.sc_le y)
  have hmem {A : Finset (Site C.size)} (h : y ∈ siteNbhd A r) :
      x ∈ siteNbhd A (r + 2 * C.L ^ n) := by
    obtain ⟨p, hp', hyp⟩ := mem_siteNbhd.1 h
    refine mem_siteNbhd.2 ⟨p, hp', ?_⟩
    have := dinf_triangle x y p
    rw [dinf_comm x y] at this
    omega
  have hsc : D.toDomSeq.sc x ≤ D.toDomSeq.sc y + 1 := by
    refine D.toDomSeq.sc_le_succ_of_dinf_le (Nat.cast_nonneg _) ?_
    change (dinf y x : ℝ) ≤ ((R * C.L ^ e : ℕ) : ℝ) * (C.L : ℝ) ^ D.toDomSeq.sc y
    have h₂ : C.L ^ D.toDomSeq.sc y + 1 ≤ R * C.L ^ e * C.L ^ D.toDomSeq.sc y :=
      (by omega : _ ≤ 2 * C.L ^ D.toDomSeq.sc y).trans (Nat.mul_le_mul_right _
        (hR.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos C.L_pos))))
    exact_mod_cast hx.trans h₂
  have h₂ : (1 / 4 : ℝ) ^ (n - D.toDomSeq.sc x) ≤ 4 * (1 / 4) ^ (n - D.toDomSeq.sc y) := by
    have h₃ : n - D.toDomSeq.sc y ≤ n - D.toDomSeq.sc x + 1 := by omega
    have h₄ := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) h₃
    rw [pow_succ] at h₄
    linarith
  refine ⟨_, fun X hX w hw z hwz ↦ hS.le_siteDist hY hX hw hwz (hmem hy) (hmem hy') (by omega),
    (exp_neg_le_four_mul_four_pow hδ hδM (le_max_left _ _) (le_max_right _ _)).trans ?_⟩
  calc _ ≤ 4 * Real.exp (-(δ * C.M)) * (4 * (1 / 4) ^ (n - D.toDomSeq.sc y)) := by gcongr
    _ = _ := by ring

end Label.AreSmallOld.IsSourceRegion

omit [NeZero R] in
/-- **The boxes are regions of sources for the new sequence** (Core `lem:boundary-field-first`, "The
distance"), and for every sequence which lies in it and agrees with it off the boxes. -/
theorem Label.AreSmallOld.isSourceRegion_treatedBox (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L)
    {D : DomainSeq C.toScales e he R} (hD : ∀ i, D.Ω i ⊆ (h𝒳.chainNewSeq hL).Ω i)
    (hD' : ∀ x ∉ ℓ.treatedBoxRegion P 𝒳, ∀ i, x ∈ (h𝒳.chainNewSeq hL).Ω i → x ∈ D.Ω i) :
    h𝒳.IsSourceRegion hL (ℓ.treatedBox P) D where
  distGE X hX := (h𝒳 X hX).distGE_treatedBox_compl.mono (by
    have : C.M * C.L ^ n ≤ C.M * C.R n * C.L ^ n :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos C.L_pos))
    omega) Subset.rfl Subset.rfl
  subset := hD
  mem_Ω i x hx h := hD' x (fun h' ↦ by
    obtain ⟨X, hX, hxX⟩ := mem_treatedBoxRegion.1 h'
    exact h X hX hxX) i hx

/-- A bond with an end in `Λ_𝒳` has an end in the box of a component. -/
theorem Label.exists_mem_bondsMeeting_treatedBox {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ C.bondsMeeting i hi (ℓ.treatedBoxRegion P 𝒳)) :
    ∃ X ∈ 𝒳, b ∈ C.bondsMeeting i hi (ℓ.treatedBox P X) := by
  rwa [treatedBoxRegion, Scales.bondsMeeting_biUnion, mem_biUnion] at hb

/-! ### The field near the boundary of the domain -/

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {κ : ℝ}
  {A₀ B : Finset (C.pi n ℓ.ord_le).Idx} {s : (C.pi n ℓ.ord_le).Idx → ℂ} {F : PairFrame N C.size}
  {r₀ : ℝ}

omit [NeZero N] in
/-- The transform of a field by the inverse of the transformation of a frame, on the fine lattice of
a sequence. -/
theorem PairFrame.cast_AdF1_gauge_inv (D : DomainSeq C.toScales e he R) (F : PairFrame N C.size)
    (H : Form1 N C.size) : Form1.cast D.size_eq_N0 (AdF1 F.gauge⁻¹ H) =
      AdF1 (F.toGauge D)⁻¹ (Form1.cast D.size_eq_N0 H) := by
  funext μ x
  obtain ⟨x, rfl⟩ := Site.cast_surjective D.size_eq_N0 x
  simp [Form1.cast_apply_cast, AdF1, PairFrame.toGauge]

/-- **A decay from a set in the weighted distance of a sequence** (Core,
`eq:cut-source-supposition`): `‖f‖_{y,β} ≤ ρ e^{-δ d(y, 𝒩)}` at every point `y` of the determining
set, for the weighted distance `d(y, 𝒩)` of `y` from the set `𝒩`, the largest number `t` with
`t ≤ d(y, v)` for every `v ∈ 𝒩`. -/
def DomainSeq.DecaysFrom (D : DomainSeq C.toScales e he R) (𝒩 : Finset (Site C.size))
    (U : Config N (SequenceAverages.N0 D.toSeqDom)) (β δ ρ : ℝ)
    (f : Form1 N (SequenceAverages.N0 D.toSeqDom)) : Prop :=
  ∀ (y : Bp D.toSeqDom) (t : ℝ),
    (∀ v ∈ 𝒩, t ≤ D.toSeqDom.dF y.1 (v.cast D.size_eq_N0)) →
      yNorm U β f y ≤ ρ * Real.exp (-(δ * t))

/-! ### Decay from the constraints and the source -/

section Decay

open AverageHolo

namespace ParameterFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {T : SeqDom} {m n : ℕ} {κ : ℝ}
  {E : ParameterFamilies T hG m n κ} {Yc : Set (Tor (ellT T.L T.mT))}
  {σ : Finset (Tor (ellT T.L T.mT))} {s : Tor (ellT T.L T.mT) → ℂ} {Φ : Quad T N}
  {𝔧 : Form1 N (SequenceAverages.N0 T)} {𝔟 : LBond T → Matrix (Fin N) (Fin N) ℂ}
  {a d r ρ : ℝ} {y : Bp T} {D : Bp T → ℝ}

/-- Data which are small with the room `a` on the rows of `Z` can be cut off to these rows: the new
data have the size `r e^{-112κ}/a` in the units on all rows, and they do not vanish only where the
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

/-- Decay from the data with a separate bound on their row norm
(Core, `prop:parameter-field`(v), `eq:summation`). -/
theorem yNorm_field_le_of_rowNorm_le (h : E.IsDefinedAt Yc σ s Φ) (ha : 1 ≤ a)
    (h𝔟 : E.IsSmallData Yc σ a 𝔟)
    (hr : a * Real.exp (112 * κ) *
      retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) (rowsOf _ 𝔟) ≤ r)
    (hd : ∀ c, c.1.2.1 ∈ region T m n Yc σ → 𝔟 c ≠ 0 → d ≤ dB T (layerInitialCenter c) y) :
    yNorm Φ.U E.β (E.field Yc σ s Φ 𝔟) y ≤ E.C₁₉ *
      (8 * summationC1 T.L (1 / 2) (E.θ / 2) * (r / a) * Real.exp (-(E.θ / 4 * d))) := by
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hκ := Real.exp_pos (112 * κ)
  have hnorm := retainedTripleSetLayerNorm_nonneg (ZSigma E.hD m n Yc σ) (fun _ ↦ 1)
    (fun _ ↦ zero_le_one) (rowsOf _ 𝔟)
  obtain ⟨𝔟', hrows, h₀, hr, h𝔟'⟩ := exists_rowsOf_eq ha₀ hr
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

/-- Decay from the data and a source with a separate bound on the row norm
(Core, `prop:parameter-field`(vii), `eq:summation`). -/
theorem yNorm_sourceSolution_le_of_rowNorm_le (h : E.IsDefinedAt Yc σ s Φ) (ha : 1 ≤ a)
    (h𝔟 : E.IsSmallSource Yc σ s Φ a 𝔧 𝔟)
    (hr : a * Real.exp (112 * κ) *
      retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) (rowsOf _ 𝔟) ≤ r)
    (hd : ∀ c, c.1.2.1 ∈ region T m n Yc σ → 𝔟 c ≠ 0 → d ≤ dB T (layerInitialCenter c) y)
    (hρ : 0 ≤ ρ) (hD : ∀ y', D y ≤ dB T y' y + D y')
    (h𝔧 : ∀ y', yNorm Φ.U E.β (E.force Yc σ s Φ 𝔧).val y' ≤
      ρ * Real.exp (-(E.θ / 2 * D y'))) :
    yNorm Φ.U E.β (E.sourceSolution Yc σ s Φ 𝔧 𝔟).val y ≤ E.C₁₉ *
      (8 * summationC1 T.L (1 / 2) (E.θ / 2) * (r / a) * Real.exp (-(E.θ / 4 * d)) +
        Real.exp (112 * κ) * ρ * Real.exp (-(E.θ / 2 * D y))) := by
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hκ := Real.exp_pos (112 * κ)
  have hnorm := retainedTripleSetLayerNorm_nonneg (ZSigma E.hD m n Yc σ) (fun _ ↦ 1)
    (fun _ ↦ zero_le_one) (rowsOf _ 𝔟)
  have hsrc := landauFieldNorm_nonneg Φ.U (fun _ ↦ 1) (fun _ ↦ zero_le_one)
    (E.force Yc σ s Φ 𝔧).val
  obtain ⟨𝔟', hrows, h₀, hr, h𝔟'⟩ := exists_rowsOf_eq ha₀ hr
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

namespace DomainSeq

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {C : CubeSystem} {e R n : ℕ}
  {he : e ≤ C.mT} [NeZero R] {D : DomainSeq C.toScales e he R} {hn : n ≤ C.k} {κ : ℝ}
  {E : ParameterFamilies D.toSeqDom hG C.eM n κ} {A₀ B : Finset (C.pi n hn).Idx}
  {s : (C.pi n hn).Idx → ℂ} {F : PairFrame N C.size} {𝔧 : Form1 N C.size}
  {𝔟 : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ} {a ρ : ℝ} {T : Finset (Site C.size)}

/-- The weighted distance from the block of a site to another site in the notation
of `eq:cut-source-supposition`. -/
theorem dF_blkPt_cast (D : DomainSeq C.toScales e he R) (x v : Site C.size) :
    D.toSeqDom.dF (blkPt (x.cast D.size_eq_N0)).1 (v.cast D.size_eq_N0) =
      D.siteDist (SmallFieldBlocks.bc D.toDomSeq x) v :=
  congrArg (D.toSeqDom.dF · (v.cast D.size_eq_N0)) (D.bc_toSeqDom_cast x)

omit [NeZero N] in
/-- The weighted distance of a point of the determining set from the first end of a bond of the
layers. -/
private theorem dB_layerInitialCenter (hR : 12 * C.L ≤ R) (c : LBond D.toSeqDom)
    (y : Bp D.toSeqDom) : dB D.toSeqDom (layerInitialCenter c) y = D.toSeqDom.dF y.1
      (((C.cells c.scale c.2.1).centre (D.lbondSite c)).cast D.size_eq_N0) := by
  have hRM : C.L ≤ R * C.L ^ e := by nlinarith [Nat.pow_pos (n := e) C.L_pos]
  rw [dB, (layerInitialCenter_val _ hRM c).trans (D.initialFine_eq_cast_levelEmbedding c)]
  exact D.toSeqDom.dF_comm _ _

/-- The `retainedTripleSetLayerNorm` of the rows of `Z_Σ` for the constraint data rotated
into the frame `F` (Core, `prop:parameter-field`(iii)). -/
def cubeRowNorm (D : DomainSeq C.toScales e he R)
    (E : ParameterFamilies D.toSeqDom hG C.eM n κ) (A₀ : Finset (C.pi n hn).Idx)
    (s : (C.pi n hn).Idx → ℂ) (F : PairFrame N C.size)
    (𝔟 : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  let Z := ZSigma E.hD C.eM n (D.torusRegion A₀)
    (D.torusCubes (CubeSystem.parameterCubes A₀ s))
  retainedTripleSetLayerNorm Z (fun _ ↦ 1)
    (rowsOf Z (ParameterFamilies.gaugeRow (F.toGauge D)⁻¹ 𝔟))

/-- A bound on all rows of the field bounds its constraint norm
(Core, `prop:parameter-field`(iii)). -/
theorem cubeRowNorm_le {r : ℝ} (hr : 0 ≤ r)
    (h𝔟r : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈
      (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s) →
        c.ac * ‖ParameterFamilies.gaugeRow (F.toGauge D)⁻¹ 𝔟 c‖ ≤ r) :
    D.cubeRowNorm E A₀ s F 𝔟 ≤ r :=
  ParameterFamilies.layerNorm_rowsOf_le _ hr fun c hc ↦
    h𝔟r c (centre_mem_of_mem_region (ParameterFamilies.zSigma_subset_region hc))

variable {y : Bp D.toSeqDom} {t q r : ℝ}

/-- Decay from the first ends of the constraint bonds with any bound on the rows
(Core, `eq:parameter-decay`, `lem:boundary-field-first`, `lem:kept-anchors`(i)). -/
theorem decaysFrom_paramCubeField_of_le (h : D.IsCubeFieldDefined E A₀ s F B) (ha : 1 ≤ a)
    (h𝔟 : D.IsSmallCubeData E A₀ s F a 𝔟)
    (hr : a * Real.exp (112 * κ) * D.cubeRowNorm E A₀ s F 𝔟 ≤ r)
    (ht : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈
      (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s) → 𝔟 c ≠ 0 →
        t ≤ D.toSeqDom.dF y.1
          (((C.cells c.scale c.2.1).centre (D.lbondSite c)).cast D.size_eq_N0)) :
    yNorm (F.config.cast D.size_eq_N0) E.β
      (AdF1 (F.toGauge D)⁻¹ (Form1.cast D.size_eq_N0 (D.paramCubeField E A₀ s F 𝔟))) y ≤
      E.C₁₉ * (8 * summationC1 C.L (1 / 2) (E.θ / 2) * (r / a)) * Real.exp (-(E.θ / 4 * t)) := by
  rw [paramCubeField, Form1.cast_cast, Form1.cast_rfl, ParameterFamilies.framedField,
    ParameterFamilies.AdF1_inv_AdF1]
  refine (ParameterFamilies.yNorm_field_le_of_rowNorm_le (d := t) h.isDefinedAt ha h𝔟 hr
    fun c hc h₀ ↦ ?_).trans_eq (by rw [mul_assoc E.C₁₉]; rfl)
  rw [dB_layerInitialCenter (R := R) (show 12 * C.L ≤ R from E.hR)]
  exact ht c (centre_mem_of_mem_region hc) (ParameterFamilies.ne_zero_of_gaugeRow_ne_zero h₀)

/-- With a source, retain the extra factor `exp(-θ q/4)` if the distance to the source
is at least `(t + q)/2` (Core, `eq:parameter-source-decay`, `lem:boundary-field-third`).
Taking `q = 0` gives the common decay of `lem:kept-anchors`(i). -/
theorem decaysFrom_paramCubeSourceField_of_le (h : D.IsCubeFieldDefined E A₀ s F B) (ha : 1 ≤ a)
    (h𝔟 : D.IsSmallCubeSource E A₀ s F a 𝔧 𝔟)
    (hr : a * Real.exp (112 * κ) * D.cubeRowNorm E A₀ s F 𝔟 ≤ r)
    (ht : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈
      (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s) → 𝔟 c ≠ 0 →
        t ≤ D.toSeqDom.dF y.1
          (((C.cells c.scale c.2.1).centre (D.lbondSite c)).cast D.size_eq_N0))
    (hρ : 0 ≤ ρ)
    (h𝔧 : D.DecaysFrom T (F.config.cast D.size_eq_N0) E.β (E.θ / 2) ρ (D.cubeForce E A₀ s F 𝔧))
    (hq : ∀ v ∈ T, (t + q) / 2 ≤ D.toSeqDom.dF y.1 (v.cast D.size_eq_N0)) :
    yNorm (F.config.cast D.size_eq_N0) E.β
      (AdF1 (F.toGauge D)⁻¹ (Form1.cast D.size_eq_N0 (D.paramCubeSourceField E A₀ s F 𝔧 𝔟))) y ≤
      E.C₁₉ * (8 * summationC1 C.L (1 / 2) (E.θ / 2) * (r / a) +
        Real.exp (112 * κ) * ρ * Real.exp (-(E.θ / 4 * q))) * Real.exp (-(E.θ / 4 * t)) := by
  have hself : dB D.toSeqDom y y = 0 := D.toSeqDom.dF_self _
  rw [paramCubeSourceField, Form1.cast_cast, Form1.cast_rfl, ParameterFamilies.framedSourceSolution,
    ParameterFamilies.AdF1_inv_AdF1]
  refine (ParameterFamilies.yNorm_sourceSolution_le_of_rowNorm_le (d := t)
    (D := fun y' ↦ (t + q) / 2 - dB D.toSeqDom y' y) h.isDefinedAt ha h𝔟 hr (fun c hc h₀ ↦ ?_) hρ
    (fun y' ↦ by rw [hself]; linarith) fun y' ↦ h𝔧 y' _ fun v hv ↦ ?_).trans_eq ?_
  · rw [dB_layerInitialCenter (R := R) (show 12 * C.L ≤ R from E.hR)]
    exact ht c (centre_mem_of_mem_region hc) (ParameterFamilies.ne_zero_of_gaugeRow_ne_zero h₀)
  · have h₁ := D.toSeqDom.dF_triangle y.1 y'.1 (v.cast D.size_eq_N0)
    have h₂ : dB D.toSeqDom y' y = D.toSeqDom.dF y.1 y'.1 := D.toSeqDom.dF_comm _ _
    linarith [hq v hv]
  · rw [hself, sub_zero, mul_assoc E.C₁₉, add_mul, mul_assoc (_ * ρ), ← Real.exp_add]
    congr 4
    ring

end DomainSeq

end Decay

omit [NeZero N] in
/-- **From the norms of the blocks to those of `eq:unit-norms`** (Core, "The comparison of the two
norms" in the proof of `lem:boundary-field-first`): if the block norms of the transform of `H` into
the frame `F`, formed with the configuration of the frame, are at most `b` near `y`, then
`N(Ad_k⁻¹H; y) + [Ad_k⁻¹H]_β(y) ≤ (18 + 25000L⁴) b`, formed with the gauge field `U` of a base,
for the configuration `e^{ia₀A'}U` of the frame, with `a‖A'‖` and `a²‖∇_U A'‖` at most `α ≤ 1` near
`y`.  At a site `y` of the layer `0` nothing is asked of the configuration of the frame, by
`LocalisedSetting.unitNorm_add_unitHolder_le_of_sc_eq_zero`. -/
theorem LocalisedSetting.unit_le_of_yNorm {e' R' : ℕ} {he' : e' ≤ C.mT}
    (𝔖 : LocalisedSetting he R he' R') {D : DomainSeq C.toScales e he R} (h𝔖 : 𝔖.D = D)
    (hL : 2 ≤ C.L) (hR : C.L ≤ R) {U : Config N C.size} {A' H : Form1 N C.size}
    (hU : U.IsGaugeField) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ : β ≤ 1) {α : ℝ} (hα : α ≤ 1)
    (hV : D.toDomSeq.sc y ≠ 0 → ∀ μ x, dinf y x ≤ C.L ^ D.toDomSeq.sc y + 1 →
      F.config μ x = expMul (C.spacing 0 : ℂ) A' U μ x)
    (hA : D.toDomSeq.sc y ≠ 0 → ∀ μ x, dinf y x ≤ C.L ^ D.toDomSeq.sc y + 1 →
      D.spacingAt x * ‖A' μ x‖ ≤ α)
    (hA' : D.toDomSeq.sc y ≠ 0 → ∀ i x, dinf y x ≤ C.L ^ D.toDomSeq.sc y + 1 →
      D.spacingAt x ^ 2 * ‖gradU (C.spacing 0 : ℂ) U A' i x‖ ≤ α) {b : ℝ} (hb : 0 ≤ b)
    (hH : ∀ x : Site C.size, dinf y x ≤ C.L ^ D.toDomSeq.sc y + 1 →
      yNorm (F.config.cast D.size_eq_N0) β
        (AdF1 (F.toGauge D)⁻¹ (Form1.cast D.size_eq_N0 H)) (blkPt (x.cast D.size_eq_N0)) ≤ b) :
    unitNorm U (AdF1 F.gauge⁻¹ H) (D.spacingAt y) y +
      𝔖.unitHolder β U (AdF1 F.gauge⁻¹ H) y ≤ (18 + 25000 * C.L ^ 4) * b := by
  subst h𝔖
  have hRL : C.L ≤ R * C.L ^ e := hR.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos C.L_pos))
  simp only [← PairFrame.cast_AdF1_gauge_inv] at hH
  by_cases h0 : 𝔖.D.toDomSeq.sc y = 0
  · refine (𝔖.unitNorm_add_unitHolder_le_of_sc_eq_zero (V := F.config) (β := β) (β' := β) hU h0 hb
      fun x hx ↦ hH x (by rwa [h0, pow_zero])).trans (mul_le_mul_of_nonneg_right ?_ hb)
    have : (0 : ℝ) ≤ 25000 * (C.L : ℝ) ^ 4 := by positivity
    linarith
  replace hV := hV h0
  replace hA := hA h0
  replace hA' := hA' h0
  have hself : dinf y y ≤ C.L ^ 𝔖.D.toDomSeq.sc y + 1 := by simp
  rw [add_mul]
  exact add_le_add (𝔖.D.unitNorm_le_of_yNorm hα (fun μ ↦ hV μ y hself) (fun μ ↦ hA μ y hself)
    (hH y hself)) (𝔖.unitHolder_le_of_yNorm hL hRL hU hβ₀ hβ hα hb hV hA hA' hH)

namespace Label.AreSmallOld.IsSourceRegion

variable {h𝒳 : ℓ.AreSmallOld P 𝒳} {hL : 28 ≤ C.L}
  {Λ : Finset (C.pi n ℓ.ord_le).Idx → Finset (Site C.size)} {D : DomainSeq C.toScales e he R}
  {E : ParameterFamilies D.toSeqDom hG C.eM n κ} {𝔧 : Form1 N C.size}
  {𝔟 : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ} {𝒩 : Finset (Site C.size)} {x : Site C.size}

section Field

variable (hS : h𝒳.IsSourceRegion hL Λ D) (hY : Cubes.IsUnionOfComponents 𝒳 Y)
  (hθ : 2 ≤ E.θ / 2 * C.M) (h : D.IsCubeFieldDefined E A₀ s F B) (hr₀ : 0 ≤ r₀)
  (h𝔟r : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈
    (C.pi n ℓ.ord_le).unionSites (CubeSystem.fieldCubes A₀ s) →
      c.ac * ‖ParameterFamilies.gaugeRow (F.toGauge D)⁻¹ 𝔟 c‖ ≤ r₀)
  (h𝔟₀ : ∀ c, 𝔟 c ≠ 0 →
    ∃ X ∈ 𝒳, (c.1.2.2, D.lbondSite c) ∈ C.bondsMeeting c.scale c.2.1 (Λ X))
  (hy : y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y) r)
  (hy' : y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y)ᶜ r)
  (hr : r + 4 * C.L ^ n ≤ 2 * (C.M * C.L ^ n))
include hS hY hθ h𝔟₀ hy hy' hr

/-- A common lower bound on the weighted distances to the constraint bonds and to the
regions of the sources, with the exponential estimate of `lem:boundary-field-first`. -/
private theorem exists_exp_le_of_bondsMeeting (hx : dinf y x ≤ C.L ^ D.toDomSeq.sc y + 1) :
    ∃ d : ℝ, (∀ c : LBond D.toSeqDom, 𝔟 c ≠ 0 →
        d ≤ D.toSeqDom.dF (blkPt (x.cast D.size_eq_N0)).1
          (((C.cells c.scale c.2.1).centre (D.lbondSite c)).cast D.size_eq_N0)) ∧
      (∀ X ∈ 𝒳, ∀ v ∈ Λ X, d ≤ D.siteDist v (SmallFieldBlocks.bc D.toDomSeq x)) ∧
      Real.exp (-(E.θ / 4 * d)) ≤
        16 * Real.exp (-(E.θ / 2 * C.M)) * (1 / 4) ^ (n - D.toDomSeq.sc y) := by
  have hR : 12 * C.L ≤ R := E.hR
  have hL₀ := C.L_pos
  obtain ⟨d, hd, he⟩ := hS.exists_exp_le (by omega) hY hy hy' hr (half_pos E.hθ).le hθ hx
  rw [div_div, show (2 * 2 : ℝ) = 4 by norm_num] at he
  refine ⟨d, ?_, fun X hX v hv ↦ hd X hX v hv v (by simp), he⟩
  intro c hc
  have hin := DomainSeq.le_of_mem_layerBonds hS.Ω_succ (D.mem_layerBonds_lbondSite c)
  obtain ⟨X, hX, hcX⟩ := h𝔟₀ c hc
  obtain ⟨w, hw, hzw⟩ := mem_siteNbhd.1
    (Scales.centre_mem_siteNbhd_of_mem_bondsMeeting hcX (Sym2.mem_mk_left _ _))
  rw [D.dF_blkPt_cast, D.siteDist_comm]
  exact hd X hX w hw _ (by rw [dinf_comm]; exact hzw.trans (Nat.pow_le_pow_right C.L_pos hin))

include h hr₀ h𝔟r

/-- **The field near the boundary of the domain, in the norms of the blocks** (Core
`lem:boundary-field-first`, `lem:boundary-field-second`, "The bound"): near a site `y` at the
boundary, in the layer `m`, the block norms of a field with parameters whose constraint field lives
on the bonds with an end in a region of sources and is at most `r₀` in the units, are at most
`128 C₁₉ c₁(½, δ₅) e^{112κ - δ₅M} 4^{-(n-m)} r₀`, with `δ₅ = θ/2`. -/
theorem yNorm_paramCubeField_le (h𝔟 : D.IsSmallCubeData E A₀ s F 1 𝔟)
    (hx : dinf y x ≤ C.L ^ D.toDomSeq.sc y + 1) :
    yNorm (F.config.cast D.size_eq_N0) E.β
      (AdF1 (F.toGauge D)⁻¹ (Form1.cast D.size_eq_N0 (D.paramCubeField E A₀ s F 𝔟)))
      (blkPt (x.cast D.size_eq_N0)) ≤
      Real.exp (112 * κ - E.θ / 2 * C.M) * (1 / 4) ^ (n - D.toDomSeq.sc y) *
        (128 * E.C₁₉ * summationC1 C.L (1 / 2) (E.θ / 2) * r₀) := by
  obtain ⟨d, hd, -, he⟩ := hS.exists_exp_le_of_bondsMeeting hY hθ h𝔟₀ hy hy' hr hx
  have hc := summationC1_nonneg C.L (1 / 2) (E.θ / 2)
  have hC := E.hC
  have hrow := mul_le_mul_of_nonneg_left (D.cubeRowNorm_le (E := E) hr₀ h𝔟r)
    (show 0 ≤ 1 * Real.exp (112 * κ) by positivity)
  refine (D.decaysFrom_paramCubeField_of_le (y := blkPt (x.cast D.size_eq_N0)) h le_rfl
    h𝔟 hrow (fun c _ hc ↦ hd c hc)).trans ?_
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_
  rw [sub_eq_add_neg, Real.exp_add]
  ring

/-- **The field with a source near the boundary of the domain, in the norms of the blocks** (Core
`lem:boundary-field-third`, "The bound"): as `yNorm_paramCubeField_le`, with a source term which
decays from a set `𝒩` in the regions of the sources (`eq:cut-source-supposition`), of the weighted
distance `q` from the sites near `y`. -/
theorem yNorm_paramCubeSourceField_le (h𝔟 : D.IsSmallCubeSource E A₀ s F 1 𝔧 𝔟) {ρ q : ℝ}
    (hρ : 0 ≤ ρ)
    (h𝔧 : D.DecaysFrom 𝒩 (F.config.cast D.size_eq_N0) E.β (E.θ / 2) ρ (D.cubeForce E A₀ s F 𝔧))
    (h𝒩 : ∀ v ∈ 𝒩, ∃ X ∈ 𝒳, v ∈ Λ X)
    (hx : dinf y x ≤ C.L ^ D.toDomSeq.sc y + 1)
    (hq : ∀ v ∈ 𝒩, q ≤ D.siteDist v (SmallFieldBlocks.bc D.toDomSeq x)) :
    yNorm (F.config.cast D.size_eq_N0) E.β
      (AdF1 (F.toGauge D)⁻¹ (Form1.cast D.size_eq_N0 (D.paramCubeSourceField E A₀ s F 𝔧 𝔟)))
      (blkPt (x.cast D.size_eq_N0)) ≤
      Real.exp (112 * κ - E.θ / 2 * C.M) * (1 / 4) ^ (n - D.toDomSeq.sc y) *
        (128 * E.C₁₉ * summationC1 C.L (1 / 2) (E.θ / 2) * r₀ +
          16 * E.C₁₉ * Real.exp (-(E.θ / 4 * q)) * ρ) := by
  obtain ⟨d, hd, hsrc, he⟩ := hS.exists_exp_le_of_bondsMeeting hY hθ h𝔟₀ hy hy' hr hx
  have hc := summationC1_nonneg C.L (1 / 2) (E.θ / 2)
  have hC := E.hC
  have hrow := mul_le_mul_of_nonneg_left (D.cubeRowNorm_le (E := E) hr₀ h𝔟r)
    (show 0 ≤ 1 * Real.exp (112 * κ) by positivity)
  have hdist (v) (hv : v ∈ 𝒩) :
      (d + q) / 2 ≤ D.toSeqDom.dF (blkPt (x.cast D.size_eq_N0)).1 (v.cast D.size_eq_N0) := by
    obtain ⟨X, hX, hvX⟩ := h𝒩 v hv
    rw [D.dF_blkPt_cast, D.siteDist_comm]
    linarith [hsrc X hX v hvX, hq v hv]
  refine (D.decaysFrom_paramCubeSourceField_of_le (y := blkPt (x.cast D.size_eq_N0)) h le_rfl
    h𝔟 hrow (fun c _ hc ↦ hd c hc) hρ h𝔧 hdist).trans ?_
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_
  rw [sub_eq_add_neg, Real.exp_add]
  ring

end Field

end Label.AreSmallOld.IsSourceRegion

/-- `28²M_c ≤ M`, as `M ≥ L²M_c` and `L ≥ 28` (Core `def:block-size`). -/
theorem CubeSystem.pow_eMc_le_M (C : CubeSystem) (hL : 28 ≤ C.L) {eMc : ℕ}
    (heMc : eMc + 2 ≤ C.eM) : 28 ^ 2 * C.L ^ eMc ≤ C.M :=
  (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hL 2)).trans (by
    rw [← pow_add, add_comm]
    exact Nat.pow_le_pow_right C.L_pos heMc)

/-- The radius `7M_c a_n` of the neighbourhood of the boundary of a domain is small against `M a_n`,
as `M ≥ L²M_c`. -/
theorem CubeSystem.seven_mul_add_le (C : CubeSystem) (hL : 28 ≤ C.L) {eMc : ℕ}
    (heMc : eMc + 2 ≤ C.eM) (n : ℕ) :
    7 * (C.L ^ eMc * C.L ^ n) + 4 * C.L ^ n ≤ 2 * (C.M * C.L ^ n) := by
  have h₁ := C.pow_eMc_le_M hL heMc
  have h₂ := Nat.pow_pos (n := eMc) C.L_pos
  have h₄ : 7 * C.L ^ eMc + 4 ≤ 2 * C.M := by omega
  calc _ = (7 * C.L ^ eMc + 4) * C.L ^ n := by ring
    _ ≤ 2 * C.M * C.L ^ n := Nat.mul_le_mul_right _ h₄
    _ = _ := by ring

/-! ### The first field of the chain -/

namespace Label.AreSmallOld

variable [CompactSpace G.carrier] {P : ROperationParams}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {ϱ : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s₀ : ℝ}
  {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Y₃ : Finset (C.pi n ℓ.ord_le).Idx}
  {eW : ℕ} {hw : eW ≤ C.eM}
  {E : ParameterFamilies newWalkSeq[h𝒳, hL, hw].toSeqDom hG C.eM n κ}
  {s₃ : (C.pi n ℓ.ord_le).Idx → ℂ}

/-- **The first field of the chain near the boundary of its domain** (Core
`lem:boundary-field-first`, `eq:boundary-field-first`): at a site `y` within `7M_c a_n` of `Y₃` and
of its complement, in the layer `m` of the new sequence, the field `𝐇₃` satisfies
`N(𝐇₃; y) + [𝐇₃]_β(y) ≤ (18 + 25000L⁴)·128 C₁₉ c₁(½, δ₅) e^{112κ - δ₅M} 4^{-(n-m)} r₀`,
`δ₅ = θ/2`.

* `r₀` bounds the constraint field in the units, on the cubes of the field, those of the centre and
  of the parameters, which lie in `Y`.  By the proof of `prop:first-configuration` it is `4B₈M⁶ε`.
  The bound is asked in `Y` and not in `Y₃` only, as the centre contains the boxes in `Y` of
  components which do not meet `Y₃`.
* `𝐔 = e^{ia₀A'}U` is asked near `y`, with `a‖A'‖` and `a²‖∇_U A'‖` at most `α ≤ 1`.  The Core
  has this at the sites of `Y`, for the sum of the two numbers. -/
theorem unit_firstField_le (hY : Cubes.IsUnionOfComponents 𝒳 Y₃)
    (hθ : 2 ≤ E.θ / 2 * C.M)
    (h : newWalkSeq[h𝒳, hL, hw].IsCubeFieldDefined E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) s₃ F B) (hr₀ : 0 ≤ r₀)
    (hmem : ∀ c : LBond newWalkSeq[h𝒳, hL, hw].toSeqDom,
      (C.cells c.scale c.2.1).centre (newWalkSeq[h𝒳, hL, hw].lbondSite c) ∈
        (C.pi n ℓ.ord_le).unionSites
          (CubeSystem.fieldCubes (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) s₃) →
      ParameterFamilies.gaugeRow (F.toGauge newWalkSeq[h𝒳, hL, hw])⁻¹
        (h𝒳.firstFieldRows hL 𝔫 ϱ s₀ z hw F.pairConfig) c ∈ G.lieC)
    (h𝔟r : ∀ c : LBond newWalkSeq[h𝒳, hL, hw].toSeqDom,
      (C.cells c.scale c.2.1).centre (newWalkSeq[h𝒳, hL, hw].lbondSite c) ∈
        (C.pi n ℓ.ord_le).unionSites
          (CubeSystem.fieldCubes (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) s₃) →
      c.ac * ‖ParameterFamilies.gaugeRow (F.toGauge newWalkSeq[h𝒳, hL, hw])⁻¹
        (h𝒳.firstFieldRows hL 𝔫 ϱ s₀ z hw F.pairConfig) c‖ ≤ r₀)
    (hc₁₂ : Real.exp (112 * κ) * r₀ ≤ E.c₁₂)
    (hy : y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₃)
      (7 * (C.L ^ 𝔫.cubeTest.eMc * C.L ^ n)))
    (hy' : y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₃)ᶜ
      (7 * (C.L ^ 𝔫.cubeTest.eMc * C.L ^ n)))
    {e' R' : ℕ} {he' : e' ≤ C.mT}
    (𝔖 : LocalisedSetting (hw.trans C.eM_le_mT) (27 * C.L ^ (C.eM - eW)) he' R')
    (h𝔖 : 𝔖.D = newWalkSeq[h𝒳, hL, hw]) {U : Config N C.size} {A' : Form1 N C.size}
    (hU : U.IsGaugeField) (hβ : E.β ≤ 1) {α : ℝ} (hα : α ≤ 1)
    (hV : newWalkSeq[h𝒳, hL, hw].toDomSeq.sc y ≠ 0 → ∀ μ x, dinf y x ≤ C.L ^ newWalkSeq[h𝒳, hL, hw].toDomSeq.sc y + 1 →
      F.config μ x = expMul (C.spacing 0 : ℂ) A' U μ x)
    (hA : newWalkSeq[h𝒳, hL, hw].toDomSeq.sc y ≠ 0 → ∀ μ x, dinf y x ≤ C.L ^ newWalkSeq[h𝒳, hL, hw].toDomSeq.sc y + 1 →
      newWalkSeq[h𝒳, hL, hw].spacingAt x * ‖A' μ x‖ ≤ α)
    (hA' : newWalkSeq[h𝒳, hL, hw].toDomSeq.sc y ≠ 0 → ∀ i x, dinf y x ≤ C.L ^ newWalkSeq[h𝒳, hL, hw].toDomSeq.sc y + 1 →
      newWalkSeq[h𝒳, hL, hw].spacingAt x ^ 2 * ‖gradU (C.spacing 0 : ℂ) U A' i x‖ ≤ α) :
    unitNorm U (AdF1 F.gauge⁻¹ (h𝒳.firstField hL 𝔫 ϱ s₀ z Y s₃ E F))
        (newWalkSeq[h𝒳, hL, hw].spacingAt y) y +
        𝔖.unitHolder E.β U (AdF1 F.gauge⁻¹ (h𝒳.firstField hL 𝔫 ϱ s₀ z Y s₃ E F)) y ≤
      (18 + 25000 * C.L ^ 4) * (128 * E.C₁₉ * summationC1 C.L (1 / 2) (E.θ / 2) *
        Real.exp (112 * κ - E.θ / 2 * C.M) *
          (1 / 4) ^ (n - newWalkSeq[h𝒳, hL, hw].toDomSeq.sc y) * r₀) := by
  have hS := h𝒳.isSourceRegion_treatedBox hL (D := newWalkSeq[h𝒳, hL, hw]) (fun _ ↦ Subset.rfl)
    fun _ _ _ hx ↦ hx
  have hR : 12 * C.L ≤ 27 * C.L ^ (C.eM - eW) := E.hR
  have hC := E.hC
  have hc := summationC1_nonneg C.L (1 / 2) (E.θ / 2)
  refine (𝔖.unit_le_of_yNorm h𝔖 (by omega) (by omega) hU E.hβ hβ hα hV hA hA' (by positivity)
    fun x hx ↦ hS.yNorm_paramCubeField_le hY hθ h hr₀ h𝔟r (fun c hc ↦ ?_) hy hy' ?_
      (DomainSeq.IsSmallCubeData.of_le zero_le_one hr₀ hmem h𝔟r (by rwa [one_mul])) hx).trans_eq
        (by ring)
  · by_contra h'
    exact hc (firstFieldRows_eq_zero fun hb ↦ h' (exists_mem_bondsMeeting_treatedBox hb))
  · exact C.seven_mul_add_le hL 𝔫.eMc_add_two_le n

end Label.AreSmallOld

end CoreLean.WilsonLoop
