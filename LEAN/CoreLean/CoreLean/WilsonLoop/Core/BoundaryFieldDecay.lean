module

public import CoreLean.WilsonLoop.Core.BlockNormAtBase
public import CoreLean.WilsonLoop.Core.BodyCentres
public import CoreLean.WilsonLoop.Core.ChainFirstFields
public import CoreLean.WilsonLoop.Core.ParameterFieldDecay
public import CoreLean.WilsonLoop.Core.ReferenceFieldLemmas
public import CoreLean.WilsonLoop.Core.LinearAverageOne
public import CoreLean.WilsonLoop.Core.MinimalSequenceCollar
public import CoreLean.WilsonLoop.Core.SequenceSpacingDistance

/-!
# The first field of the chain near the boundary of its domain

Core `lem:boundary-field-first`: the constraint field of a field of the chain lives on the bonds
with an end in a box, and a box is far from the boundary of the domain `Y₃` and lies in the layer
`n`. So the field is small near the boundary of `Y₃`, by the decay of the functions with parameters
(`prop:parameter-field`(v)), and the smaller the finer the layer is.

## Main statements

* `Label.AreSmallOld.le_dB_of_mem_bondsMeeting`: "The distance" of the proof: a bond with an end in
  a box is at the weighted distance `5M`, and `27M(n - m - 1)`, from a site of the layer `m` near
  the boundary of `Y₃`.
* `Label.AreSmallOld.yNorm_paramCubeField_le`: "The bound" of the proof, in the norms of the blocks,
  for every field with parameters of a sequence whose constraint field lives on the bonds of the
  boxes.
* `Label.AreSmallOld.unit_paramCubeField_le`: this bound in the norm `N(𝐇; y) + [𝐇]_β(y)` of
  `eq:unit-norms`, formed with the gauge field of a base.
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

* Core `lem:boundary-field-first`, `def:chain-fields`, `def:chain-pair`, `prop:parameter-field`,
  `eq:unit-norms`, `def:block-size`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Lattices SeqDom SequenceAverages SequenceIndex Transports WalkFamilies WalkLocal

/-! ### The distance -/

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

/-- A bond with an end in a box of `𝒳` has an end in the box of one component, and lies in it. -/
private theorem Label.AreSmallOld.exists_mem_of_mem_bondsMeeting (h𝒳 : ℓ.AreSmallOld P 𝒳) {i : ℕ}
    {hi : i ≤ C.k} (hin : i ≤ n) {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ C.bondsMeeting i hi (ℓ.treatedBoxRegion P 𝒳)) :
    ∃ X ∈ 𝒳, b ∈ C.bondsMeeting i hi (ℓ.treatedBox P X) ∧
      b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X) := by
  rw [treatedBoxRegion, Scales.bondsMeeting_biUnion, mem_biUnion] at hb
  obtain ⟨X, hX, hbX⟩ := hb
  exact ⟨X, hX, hbX, (h𝒳 X hX).bondsMeeting_treatedBox_subset_bondsWithin hi hin hbX⟩

/-- **The boxes are far from the boundary of the domain** (Core `lem:boundary-field-first`, "The
distance"), also the boxes of the components which do not meet the domain: a point near `y` is
outside the component of the box. -/
theorem Label.AreSmallOld.le_dinf_of_mem_bondsMeeting (h𝒳 : ℓ.AreSmallOld P 𝒳)
    (hY : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y) {i : ℕ} {hi : i ≤ C.k} (hin : i ≤ n)
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ C.bondsMeeting i hi (ℓ.treatedBoxRegion P 𝒳))
    (hy : y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y) r)
    (hy' : y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y)ᶜ r) :
    10 * (C.M * C.L ^ n) ≤ dinf ((C.cells i hi).centre b.2) y + r + C.L ^ n := by
  obtain ⟨X, hX, hbX, -⟩ := h𝒳.exists_mem_of_mem_bondsMeeting hin hb
  obtain ⟨p, hp, hyp⟩ := mem_siteNbhd.1 hy
  obtain ⟨q, hq, hyq⟩ := mem_siteNbhd.1 hy'
  obtain ⟨w, hw, hyw⟩ : ∃ w ∉ (C.pi n ℓ.ord_le).unionSites X, dinf y w ≤ r := by
    by_cases h : (X ∩ Y).Nonempty
    · exact ⟨q, fun h' ↦ mem_compl.1 hq (CubeGrid.unionSites_mono (hY X hX h) h'), hyq⟩
    · exact ⟨p, fun h' ↦ h ⟨_, mem_inter.2
        ⟨CubeGrid.mem_unionSites.1 h', CubeGrid.mem_unionSites.1 hp⟩⟩, hyp⟩
  obtain ⟨x, hx, hbx⟩ : ∃ x ∈ ℓ.treatedBox P X, dinf x ((C.cells i hi).centre b.2) ≤ C.L ^ n := by
    rcases Scales.mem_bondsMeeting.1 hbX with h | h
    · exact ⟨_, h, by simp⟩
    · refine ⟨_, h, (dinf_comm _ _).trans_le ?_⟩
      exact ((C.cells i hi).dinf_centre_add_unit_le b.2 b.1).trans
        (Nat.pow_le_pow_right C.L_pos hin)
  have h₁ := (h𝒳 X hX).distGE_treatedBox_compl x hx w (mem_compl.2 hw)
  have h₂ := (dinf_triangle x ((C.cells i hi).centre b.2) w).trans
    (Nat.add_le_add_left (dinf_triangle _ y w) _)
  have h₃ : C.M * C.L ^ n ≤ C.M * C.R n * C.L ^ n :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _))
  omega

variable {e R : ℕ} {he : e ≤ C.mT} [NeZero R]

/-- **The weighted distance of the boxes from the boundary of the domain** (Core
`lem:boundary-field-first`, "The distance"), for a sequence whose layer `n` contains the components:
it is at least `5M`, and at least `RM_w(n - m - 1)` by `lem:distance`(ii), for a site `y` of the
layer `m`. -/
theorem Label.AreSmallOld.le_dB_of_mem_bondsMeeting (h𝒳 : ℓ.AreSmallOld P 𝒳)
    (hY : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y) {D : DomainSeq C.toScales e he R}
    (hΩ : D.Ω (n + 1) = ∅) (h𝒳Ω : ∀ X ∈ 𝒳, (C.pi n ℓ.ord_le).unionSites X ⊆ D.Ω n)
    (hRM : C.L ≤ R * C.L ^ e) {c : LBond D.toSeqDom}
    (hc : (c.1.2.2, D.lbondSite c) ∈ C.bondsMeeting c.scale c.2.1 (ℓ.treatedBoxRegion P 𝒳))
    (hy : y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y) r)
    (hy' : y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y)ᶜ r)
    (hr : r + 2 * C.L ^ n ≤ 5 * (C.M * C.L ^ n)) :
    5 * C.M ≤ dB D.toSeqDom (layerInitialCenter c) (blkPt (y.cast D.size_eq_N0)) ∧
      R * C.L ^ e * ((n - D.toDomSeq.sc y : ℕ) - 1 : ℝ) ≤
        dB D.toSeqDom (layerInitialCenter c) (blkPt (y.cast D.size_eq_N0)) := by
  have hin := DomainSeq.le_of_mem_layerBonds hΩ (D.mem_layerBonds_lbondSite c)
  set z := (C.cells c.scale c.2.1).centre (D.lbondSite c)
  set y' := SmallFieldBlocks.bc D.toDomSeq y
  have hd : dB D.toSeqDom (layerInitialCenter c) (blkPt (y.cast D.size_eq_N0)) =
      D.siteDist z y' := by
    exact congrArg₂ D.toSeqDom.dF ((layerInitialCenter_val _ hRM c).trans
      (D.initialFine_eq_cast_levelEmbedding c)) (D.bc_toSeqDom_cast y)
  have hn : D.toDomSeq.sc y ≤ n := D.sc_le_of_notMem (by simp [hΩ])
  have hyy' : dinf y y' ≤ C.L ^ n := by
    have := (dinf_bc_lt (S := D.toSeqDom) (y.cast D.size_eq_N0)).le
    rw [D.bc_toSeqDom_cast, dinf_cast, D.sc_toSeqDom_cast] at this
    exact this.trans (Nat.pow_le_pow_right C.L_pos hn)
  have hL : (0 : ℝ) < (C.L : ℝ) ^ n := pow_pos (by exact_mod_cast C.L_pos) _
  rw [hd]
  constructor
  · refine le_trans ?_ (D.dinf_div_pow_le_siteDist hΩ z y')
    rw [le_div_iff₀ hL]
    have h₁ : 10 * (C.M * C.L ^ n) ≤ dinf z y + r + C.L ^ n :=
      h𝒳.le_dinf_of_mem_bondsMeeting (b := (c.1.2.2, D.lbondSite c)) hY hin hc hy hy'
    have h₂ := dinf_triangle z y' y
    rw [dinf_comm y' y] at h₂
    have : 5 * (C.M * C.L ^ n) ≤ dinf z y' := by omega
    calc (5 * C.M * C.L ^ n : ℝ) = (5 * (C.M * C.L ^ n) : ℕ) := by push_cast; ring
      _ ≤ _ := by exact_mod_cast this
  · have hzn : n ≤ D.toDomSeq.sc z := by
      obtain ⟨X, hX, -, hcX⟩ := h𝒳.exists_mem_of_mem_bondsMeeting hin hc
      have h₁ : z ∈ (C.pi n ℓ.ord_le).unionSites X := (Scales.mem_bondsWithin.1 hcX).1
      exact (D.toDomSeq.mem_iff z n).1 (D.mem_toDomSeq_Ω.2 (h𝒳Ω X hX h₁))
    have h₁ := (abs_le.1 (D.abs_sc_sub_sc_le z y')).2
    have h₂ : D.toDomSeq.sc y' = D.toDomSeq.sc y := SmallFieldBlocks.sc_bc D.toDomSeq y
    have hR : (0 : ℝ) < R * (C.L : ℝ) ^ e := mul_pos (by exact_mod_cast NeZero.pos R)
      (pow_pos (by exact_mod_cast C.L_pos) _)
    rw [h₂] at h₁
    rw [← le_div_iff₀' hR, Nat.cast_sub hn]
    have : (n : ℝ) ≤ D.toDomSeq.sc z := by exact_mod_cast hzn
    linarith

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

/-! ### The field near the boundary of the domain -/

section Field

variable (h𝒳 : ℓ.AreSmallOld P 𝒳)
  (hY : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y) {D : DomainSeq C.toScales e he R}
  (hΩ : D.Ω (n + 1) = ∅) (h𝒳Ω : ∀ X ∈ 𝒳, (C.pi n ℓ.ord_le).unionSites X ⊆ D.Ω n)
  (hRM : 27 * C.M ≤ R * C.L ^ e) {E : ParameterFamilies D.toSeqDom hG C.eM n κ}
  (hθ : 2 ≤ E.θ / 2 * C.M) {𝔟 : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}
  (h : D.IsCubeFieldDefined E A₀ s F B) (h𝔟 : D.IsSmallCubeData E A₀ s F 1 𝔟) (hr₀ : 0 ≤ r₀)
  (h𝔟r : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈
    (C.pi n ℓ.ord_le).unionSites (CubeSystem.fieldCubes A₀ s) →
      c.ac * ‖ParameterFamilies.gaugeRow (F.toGauge D)⁻¹ 𝔟 c‖ ≤ r₀)
  (h𝔟₀ : ∀ c, 𝔟 c ≠ 0 →
    (c.1.2.2, D.lbondSite c) ∈ C.bondsMeeting c.scale c.2.1 (ℓ.treatedBoxRegion P 𝒳))
  (hy : y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y) r)
  (hy' : y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y)ᶜ r)
include h𝒳 hY hΩ h𝒳Ω hRM hθ h h𝔟 hr₀ h𝔟r h𝔟₀ hy hy'

/-- **The field near the boundary of the domain, in the norms of the blocks** (Core
`lem:boundary-field-first`, "The bound"): the norm of the block of a site `y` near the boundary, in
the layer `m`, of a field with parameters whose constraint field lives on the bonds with an end in a
box and is at most `r₀` in the units, is at most `32 C₁₉ c₁(½, δ₅) e^{112κ - δ₅M} 4^{-(n-m)} r₀`,
with `δ₅ = θ/2`. -/
theorem Label.AreSmallOld.yNorm_paramCubeField_le
    (hr : r + 2 * C.L ^ n ≤ 5 * (C.M * C.L ^ n)) :
    yNorm (F.config.cast D.size_eq_N0) E.β
      (AdF1 (F.toGauge D)⁻¹ (Form1.cast D.size_eq_N0 (D.paramCubeField E A₀ s F 𝔟)))
      (blkPt (y.cast D.size_eq_N0)) ≤
      32 * E.C₁₉ * summationC1 C.L (1 / 2) (E.θ / 2) * Real.exp (112 * κ - E.θ / 2 * C.M) *
        (1 / 4) ^ (n - D.toDomSeq.sc y) * r₀ := by
  set k := n - D.toDomSeq.sc y
  have hRM' : C.L ≤ R * C.L ^ e := by
    have h₁ : C.L ≤ C.M := Nat.le_self_pow (by have := C.eM₂_add_two_le; omega) _
    exact h₁.trans ((Nat.le_mul_of_pos_left _ (by norm_num)).trans hRM)
  set d : ℝ := max (5 * C.M) (27 * C.M * (k - 1))
  have hd := D.yNorm_paramCubeField_le (d := d) h h𝔟 hr₀ h𝔟r (y := blkPt (y.cast D.size_eq_N0))
    fun c _ hc ↦ by
      obtain ⟨h₁, h₂⟩ := h𝒳.le_dB_of_mem_bondsMeeting hY hΩ h𝒳Ω hRM' (h𝔟₀ c hc) hy hy' hr
      refine max_le h₁ ?_
      rcases Nat.eq_zero_or_pos k with hk | hk
      · rw [hk, Nat.cast_zero]
        nlinarith [C.M.cast_nonneg (α := ℝ)]
      · refine (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 (by exact_mod_cast hk))).trans h₂
        exact_mod_cast hRM
  have he := exp_neg_le_four_mul_four_pow (k := k) (half_pos E.hθ).le hθ (le_max_left _ _)
    (le_max_right _ _ : _ ≤ d)
  rw [div_div, show (2 * 2 : ℝ) = 4 by norm_num] at he
  have hc := summationC1_nonneg C.L (1 / 2) (E.θ / 2)
  have hC := E.hC
  refine hd.trans ?_
  calc _ ≤ E.C₁₉ * Real.exp (112 * κ) * (8 * summationC1 C.L (1 / 2) (E.θ / 2) * r₀ *
        (4 * Real.exp (-(E.θ / 2 * C.M)) * (1 / 4) ^ k)) := by gcongr
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring

/-- The same at a site `x` within `a_m + 1` of `y`, where the scale is at most `m + 1`. -/
theorem Label.AreSmallOld.yNorm_paramCubeField_le_of_dinf_le
    (hr : r + 4 * C.L ^ n ≤ 5 * (C.M * C.L ^ n)) {x : Site C.size}
    (hx : dinf y x ≤ C.L ^ D.toDomSeq.sc y + 1) :
    yNorm (F.config.cast D.size_eq_N0) E.β
      (AdF1 (F.toGauge D)⁻¹ (Form1.cast D.size_eq_N0 (D.paramCubeField E A₀ s F 𝔟)))
      (blkPt (x.cast D.size_eq_N0)) ≤
      128 * E.C₁₉ * summationC1 C.L (1 / 2) (E.θ / 2) * Real.exp (112 * κ - E.θ / 2 * C.M) *
        (1 / 4) ^ (n - D.toDomSeq.sc y) * r₀ := by
  have hLM : C.L ≤ C.M := Nat.le_self_pow (by have := C.eM₂_add_two_le; omega) _
  have hn (x) : D.toDomSeq.sc x ≤ n := D.sc_le_of_notMem (by simp [hΩ])
  have hp₀ := Nat.pow_pos (n := D.toDomSeq.sc y) C.L_pos
  have hp := Nat.pow_le_pow_right C.L_pos (hn y)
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
      (by omega : _ ≤ 2 * C.L ^ D.toDomSeq.sc y).trans (Nat.mul_le_mul_right _ (by
        have := C.L_pos
        omega))
    exact_mod_cast hx.trans h₂
  have h₂ : (1 / 4 : ℝ) ^ (n - D.toDomSeq.sc x) ≤ 4 * (1 / 4) ^ (n - D.toDomSeq.sc y) := by
    have h₃ : n - D.toDomSeq.sc y ≤ n - D.toDomSeq.sc x + 1 := by omega
    have h₄ := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) h₃
    rw [pow_succ] at h₄
    linarith
  have hC := E.hC
  have hc := summationC1_nonneg C.L (1 / 2) (E.θ / 2)
  refine (h𝒳.yNorm_paramCubeField_le hY hΩ h𝒳Ω hRM hθ h h𝔟 hr₀ h𝔟r h𝔟₀ (hmem hy) (hmem hy')
    (by omega)).trans ?_
  calc _ ≤ 32 * E.C₁₉ * summationC1 C.L (1 / 2) (E.θ / 2) * Real.exp (112 * κ - E.θ / 2 * C.M) *
        (4 * (1 / 4) ^ (n - D.toDomSeq.sc y)) * r₀ := by gcongr
    _ = _ := by ring

/-- **The field near the boundary of the domain, in the norms of `eq:unit-norms`** (Core
`lem:boundary-field-first`, "The bound"), formed with the gauge field `U` of a base, for the
configuration `e^{ia₀A'}U` of the frame, with `a‖A'‖` and `a²‖∇_U A'‖` at most `α ≤ 1/(6L³)` near
`y`. -/
theorem Label.AreSmallOld.unit_paramCubeField_le
    (hr : r + 4 * C.L ^ n ≤ 5 * (C.M * C.L ^ n))
    {e' R' : ℕ} {he' : e' ≤ C.mT} (𝔖 : LocalisedSetting he R he' R') (h𝔖 : 𝔖.D = D)
    (hL : 11 ≤ C.L) {U : Config N C.size} {A' : Form1 N C.size} (hU : U.IsGaugeField)
    (hβ : E.β ≤ 1) {α : ℝ} (hα : 6 * (C.L : ℝ) ^ 3 * α ≤ 1)
    (hV : ∀ μ x, dinf y x ≤ C.L ^ D.toDomSeq.sc y + 1 →
      F.config μ x = expMul (C.spacing 0 : ℂ) A' U μ x)
    (hA : ∀ μ x, dinf y x ≤ C.L ^ D.toDomSeq.sc y + 1 → D.spacingAt x * ‖A' μ x‖ ≤ α)
    (hA' : ∀ i x, dinf y x ≤ C.L ^ D.toDomSeq.sc y + 1 →
      D.spacingAt x ^ 2 * ‖gradU (C.spacing 0 : ℂ) U A' i x‖ ≤ α) :
    unitNorm U (AdF1 F.gauge⁻¹ (D.paramCubeField E A₀ s F 𝔟)) (D.spacingAt y) y +
        𝔖.unitHolder E.β U (AdF1 F.gauge⁻¹ (D.paramCubeField E A₀ s F 𝔟)) y ≤
      (3 + 10 * C.L ^ 4) * (128 * E.C₁₉ * summationC1 C.L (1 / 2) (E.θ / 2) *
        Real.exp (112 * κ - E.θ / 2 * C.M) * (1 / 4) ^ (n - D.toDomSeq.sc y) * r₀) := by
  subst h𝔖
  have hRL : 2 * C.L ≤ R * C.L ^ e := by
    have : C.L ≤ C.M := Nat.le_self_pow (by have := C.eM₂_add_two_le; omega) _
    omega
  have hC := E.hC
  have hc := summationC1_nonneg C.L (1 / 2) (E.θ / 2)
  have key (x : Site C.size) (hx : dinf y x ≤ C.L ^ 𝔖.D.toDomSeq.sc y + 1) :=
    h𝒳.yNorm_paramCubeField_le_of_dinf_le hY hΩ h𝒳Ω hRM hθ h h𝔟 hr₀ h𝔟r h𝔟₀ hy hy' hr hx
  simp only [← PairFrame.cast_AdF1_gauge_inv] at key
  have hself : dinf y y ≤ C.L ^ 𝔖.D.toDomSeq.sc y + 1 := by simp
  have hL3 : (1 : ℝ) ≤ (C.L : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast C.L_pos)
  have hα0 : 0 ≤ α := (mul_nonneg (𝔖.D.spacingAt_pos y).le (norm_nonneg _)).trans (hA 0 y hself)
  have hα' : α ≤ 1 / 32 := by
    have h11 : (11 : ℝ) ≤ C.L := by exact_mod_cast hL
    have : (11 : ℝ) ^ 3 ≤ (C.L : ℝ) ^ 3 := by gcongr
    nlinarith
  rw [add_mul]
  refine add_le_add (𝔖.D.unitNorm_le_of_yNorm hα' (fun μ ↦ hV μ y hself) (fun μ ↦ hA μ y hself)
    (key y hself)) (𝔖.unitHolder_le_of_yNorm hL hRL hU E.hβ hβ hα0 hα (by positivity) hV hA hA'
      key)

end Field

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
`N(𝐇₃; y) + [𝐇₃]_β(y) ≤ (3 + 10L⁴)·128 C₁₉ c₁(½, δ₅) e^{112κ - δ₅M} 4^{-(n-m)} r₀`, `δ₅ = θ/2`.

* `r₀` bounds the constraint field in the units, on the cubes of the field, those of the centre and
  of the parameters, which lie in `Y`.  By the proof of `prop:first-configuration` it is `4B₈M⁶ε`.
  The bound is asked in `Y` and not in `Y₃` only, as the centre contains the boxes in `Y` of
  components which do not meet `Y₃`.
* `𝐔 = e^{ia₀A'}U` is asked near `y`, with `a‖A'‖` and `a²‖∇_U A'‖` at most `α ≤ 1/(6L³)`.  The
  Core asks `L²n' < c_E` in `eq:argument-admissible`, with the number `c_E` of the local domains,
  for the numbers `n' = α` of `A'`.  This gives `α ≤ 1/(6L³)` if `c_E ≤ 1/(6L)`, which
  `ParameterFamilies` does not record. -/
theorem unit_firstField_le (hY : ∀ X ∈ 𝒳, (X ∩ Y₃).Nonempty → X ⊆ Y₃)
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
    (hU : U.IsGaugeField) (hβ : E.β ≤ 1) {α : ℝ} (hα : 6 * (C.L : ℝ) ^ 3 * α ≤ 1)
    (hV : ∀ μ x, dinf y x ≤ C.L ^ newWalkSeq[h𝒳, hL, hw].toDomSeq.sc y + 1 →
      F.config μ x = expMul (C.spacing 0 : ℂ) A' U μ x)
    (hA : ∀ μ x, dinf y x ≤ C.L ^ newWalkSeq[h𝒳, hL, hw].toDomSeq.sc y + 1 →
      newWalkSeq[h𝒳, hL, hw].spacingAt x * ‖A' μ x‖ ≤ α)
    (hA' : ∀ i x, dinf y x ≤ C.L ^ newWalkSeq[h𝒳, hL, hw].toDomSeq.sc y + 1 →
      newWalkSeq[h𝒳, hL, hw].spacingAt x ^ 2 * ‖gradU (C.spacing 0 : ℂ) U A' i x‖ ≤ α) :
    unitNorm U (AdF1 F.gauge⁻¹ (h𝒳.firstField hL 𝔫 ϱ s₀ z Y s₃ E F))
        (newWalkSeq[h𝒳, hL, hw].spacingAt y) y +
        𝔖.unitHolder E.β U (AdF1 F.gauge⁻¹ (h𝒳.firstField hL 𝔫 ϱ s₀ z Y s₃ E F)) y ≤
      (3 + 10 * C.L ^ 4) * (128 * E.C₁₉ * summationC1 C.L (1 / 2) (E.θ / 2) *
        Real.exp (112 * κ - E.θ / 2 * C.M) *
          (1 / 4) ^ (n - newWalkSeq[h𝒳, hL, hw].toDomSeq.sc y) * r₀) := by
  refine h𝒳.unit_paramCubeField_le (D := newWalkSeq[h𝒳, hL, hw]) hY
    (chainNewSeq_Ω_succ (h𝒳 := h𝒳) (hL := hL))
    (fun X hX ↦ h𝒳.unionSites_subset_chainNewSeq_Ω hL hX)
    (DomainSeq.reblock_mul_pow C.toScales hw 27).ge hθ h
    (DomainSeq.IsSmallCubeData.of_le zero_le_one hr₀ hmem h𝔟r (by rwa [one_mul])) hr₀ h𝔟r
    (fun c hc ↦ ?_) hy hy' ?_ 𝔖 h𝔖 (by omega) hU hβ hα hV hA hA'
  · by_contra h'
    exact hc (firstFieldRows_eq_zero h')
  · have h₁ : C.L ^ 2 * C.L ^ 𝔫.cubeTest.eMc ≤ C.M := by
      rw [← pow_add, add_comm]
      exact Nat.pow_le_pow_right C.L_pos 𝔫.eMc_add_two_le
    have h₂ : 28 ^ 2 ≤ C.L ^ 2 := Nat.pow_le_pow_left hL 2
    have h₃ := Nat.pow_pos (n := 𝔫.cubeTest.eMc) C.L_pos
    have h₄ : 7 * C.L ^ 𝔫.cubeTest.eMc + 4 ≤ 5 * C.M := by nlinarith
    calc _ = (7 * C.L ^ 𝔫.cubeTest.eMc + 4) * C.L ^ n := by ring
      _ ≤ 5 * C.M * C.L ^ n := Nat.mul_le_mul_right _ h₄
      _ = _ := by ring

end Label.AreSmallOld

end CoreLean.WilsonLoop
