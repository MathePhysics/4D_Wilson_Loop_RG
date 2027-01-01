module

public import CoreLean.LR5
public import CoreLean.WilsonLoop.Core.MovedFamilies
public import CoreLean.WilsonLoop.Core.MovedFamilyInterface

/-!
# The base of a regular family on `X'⁺`

In the proof of Supplement `lem:moved-families`, the moved pairs at the scale `j` on `X' ⊆ X`
are formed on `X'⁺` from the base `V = e^{ia₋₁A'}U` of a regular family of the scale `n + 1 > j`
on `X`. The Core estimates of `prop:space-stability` ask the base to satisfy the conditions
(i)–(iii) of Core `def:pair-space` with the second entry `0`.

## Main statements

* `RetainedSmallField.PairBox.of_cthickening`: a box of cubes of `π_j` whose image lies within
  `r < Ma_j/2` of a union `X` of cubes of `π_j` lies in `X`.
* `RetainedSmallField.hs_plaq_expMul_sub_one_le_of_plaqIn`: Core `cor:moved-plaquette` for a gauge
  field on the bonds of a set `X` and the numbers of the form on `X`.
* `RetainedSmallField.boxGauge_restrictSupport_of_finer`: the gauges of the boxes at a finer scale
  (Core `lem:restriction`), for the restrictions of one configuration to two sets.
* `IsLocalShift.pairBox_of_plusDomain`: a box of grid cubes whose image lies in `X⁺` lies in `X`.
* `IsLocalShift.IsRegularFamily.pairConditions_plusDomain`: the base on `X'⁺` satisfies the
  conditions (i)–(iii) at the scale `j` with the second entry `0`.

## Implementation notes

The centre of a cube of the box is a grid point within `6a₀ < Ma_j/2` of a cube of `X`, hence the
centre of that cube. The gauges of the boxes come from the representative of the family on `X` by
`lem:restriction` at a finer scale; the plaquettes of the base from `cor:moved-plaquette` on `X'⁺`,
where the representative of the family is not given.

The scale `j` of run A is the scale index `j + 1` of run B (`s.fine`).

## References

Supplement `lem:moved-families`, `def:regular-families`. Core `def:pair-space`,
`lem:restriction`, `cor:moved-plaquette`.
-/

@[expose] public section

noncomputable section

open Set Metric
open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceOperators MultiscaleAverages RetainedSmallField
  RetainedGauge RetainedVariational PairConcrete LatticePaths WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### Boxes of grid cubes near a union of grid cubes -/

namespace RetainedSmallField

variable {S : SeqDom}

/-- Beyond the scale of the torus the cubes of the grid are larger than the period. -/
theorem ellT_le_gridSide {j : ℕ} (h : S.mT + S.k < S.mM + j) :
    ellT S.L S.mT ≤ gridSide S (S.L ^ S.mM) j := by
  have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hL₁ : (1 : ℝ) ≤ S.L := by linarith only [hL]
  have hpow : (S.L : ℝ) ^ (S.mT + S.k + 1) ≤ (S.L : ℝ) ^ (S.mM + j) := pow_le_pow_right₀ hL₁ h
  have hk : (0 : ℝ) < (S.L : ℝ) ^ S.k := by positivity
  rw [gridSide, sp, eta, ellT, ← div_eq_mul_inv, ← mul_div_assoc, le_div_iff₀ hk]
  push_cast
  rw [← pow_add, mul_assoc, ← pow_add]
  refine le_trans ?_ hpow
  rw [pow_succ, mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith only [hL]) (by positivity)

/-- A cube of the grid `π_j` whose centre lies within `r < Ma_j/2` of a union `X` of cubes of `π_j`
is a cube of `X`. When `Ma_j` exceeds the period, every cube is the torus. -/
theorem cell_subset_of_mem_cthickening {j : ℕ} {X : Set (Tor (ellT S.L S.mT))}
    (hX : IsCubeUnion S (gridSide S (S.L ^ S.mM) j) X) {r : ℝ}
    (hr : r < gridSide S (S.L ^ S.mM) j / 2) {y : Tor (ellT S.L S.mT)}
    (hy : y ∈ Lat (ellT S.L S.mT) (gridSide S (S.L ^ S.mM) j)) (hyX : y ∈ cthickening r X) :
    cell (gridSide S (S.L ^ S.mM) j) y ⊆ X := by
  have hs := gridSide_pos S S.mM j
  obtain ⟨z, hz, hyz⟩ := mem_thickening_iff.1
    (cthickening_subset_thickening' (half_pos hs) hr X hyX)
  rw [dist_comm, dist_eq_norm] at hyz
  by_cases h : S.mM + j ≤ S.mT + S.k
  · exact cell_subset_of_near S hs (by have := S.Lpos; positivity) (ellT_eq_gridSide S h) hX hy
      hz hyz
  · obtain ⟨C, hC, rfl⟩ := hX
    obtain ⟨c, hc, -⟩ := mem_iUnion₂.1 hz
    intro w _
    refine mem_iUnion₂.2 ⟨c, hc, mem_cell.2 ?_⟩
    refine (pi_norm_le_iff_of_nonneg (half_pos hs).le).2 fun ν ↦ ?_
    have hT : 0 < ellT S.L S.mT := by
      have : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
      unfold ellT
      positivity
    refine (AddCircle.norm_le_half_period _ hT.ne').trans ?_
    rw [abs_of_pos hT]
    exact div_le_div_of_nonneg_right (ellT_le_gridSide (by omega)) zero_le_two

/-- A point of a box of grid cubes lies in a cube of the box, whose centre is a grid point and a
point of the box. -/
theorem exists_centre_of_mem_coverBox {j : ℕ} {B : CoverGridBox} {z : Fin 4 → ℝ}
    (hz : z ∈ minimalOrbitCoverBox (a0 S) B (boxWidth S j) 0) :
    ∃ c ∈ minimalOrbitCoverBox (a0 S) B (boxWidth S j) 0,
      minimalOrbitCoverProjection S c ∈ Lat (ellT S.L S.mT) (gridSide S (S.L ^ S.mM) j) ∧
      minimalOrbitCoverProjection S z ∈
        cell (gridSide S (S.L ^ S.mM) j) (minimalOrbitCoverProjection S c) := by
  have hg := gridSide_pos S S.mM j
  rw [gridSide_eq_boxWidth] at hg ⊢
  have hrow (μ : Fin 4) : ∃ c : ℤ, B.firstCell μ ≤ c ∧ c ≤ B.firstCell μ + B.cells μ - 1 ∧
      |z μ - a0 S * boxWidth S j * c| ≤ a0 S * boxWidth S j / 2 := by
    obtain ⟨h₁, h₂⟩ := hz μ
    have hpos := B.cells_pos μ
    refine exists_row_index hg (by omega) ?_ ?_ <;> push_cast at h₁ h₂ ⊢ <;> linarith
  choose c hc₁ hc₂ hc₃ using hrow
  refine ⟨fun μ ↦ a0 S * boxWidth S j * c μ, fun μ ↦ ?_, fun μ ↦ ⟨c μ, ?_⟩, mem_cell.2 ?_⟩
  · have e₁ : (B.firstCell μ : ℝ) ≤ c μ := by exact_mod_cast hc₁ μ
    have e₂ : (c μ : ℝ) ≤ B.firstCell μ + B.cells μ - 1 := by exact_mod_cast hc₂ μ
    have h₁ := mul_le_mul_of_nonneg_left e₁ hg.le
    have h₂ := mul_le_mul_of_nonneg_left e₂ hg.le
    push_cast
    constructor <;> linarith
  · exact congrArg (fun t : ℝ ↦ (t : AddCircle (ellT S.L S.mT)))
      (mul_comm (a0 S * boxWidth S j) (c μ : ℝ))
  · rw [← dist_eq_norm]
    exact minimiser_coverProjection_dist_le S _ _ (half_pos hg).le hc₃

/-- **A box of the condition (i) of Core `def:pair-space` for the points within `r < Ma_j/2` of a
union `X` of cubes of `π_j`** is a box of the condition (i) for `X`. -/
theorem PairBox.of_cthickening {j : ℕ} {X : Set (Tor (ellT S.L S.mT))}
    (hX : IsCubeUnion S (gridSide S (S.L ^ S.mM) j) X) {r : ℝ}
    (hr : r < gridSide S (S.L ^ S.mM) j / 2) {B : CoverGridBox}
    (hB : PairBox S (cthickening r X) j B) : PairBox S X j B := by
  refine ⟨hB.1, fun z hz ↦ ?_⟩
  obtain ⟨c, hc, hcL, hzc⟩ := exists_centre_of_mem_coverBox hz
  exact cell_subset_of_mem_cthickening hX hr hcL (hB.2 c hc) hzc

/-- **The gauges of the boxes of `X` at a finer scale** (Core `lem:restriction`), for the
restrictions of one configuration `U` of the torus to two sets `Y` and `Z` containing `X`. -/
theorem boxGauge_restrictSupport_of_finer [NeZero N] {X Y Z : Set (Tor (ellT S.L S.mT))}
    (hXY : X ⊆ Y) (hXZ : X ⊆ Z) {j j' : ℕ} (hjj : j < j') (hj'k : j' ≤ S.k)
    (hY : IsCubeUnion S (gridSide S (S.L ^ S.mM) j') Y) {Br α₀ α₀' : ℝ} (hBr : 0 ≤ Br)
    (hα₀ : 0 ≤ α₀) (hα : 3 * (sp S.L S.k j / sp S.L S.k j') * α₀ ≤ α₀')
    {U : Config N (SequenceAverages.N0 S)}
    (h : ∀ B, PairBox S Y j' B → BoxGauge (G := G) S
      (supportedConfigValue S (fineSet S Y) (restrictSupport S (fineSet S Y) U)) j' B
      (boxSide S j' B / sp S.L S.k j' * Br * α₀)) (B : CoverGridBox) (hB : PairBox S X j B) :
    BoxGauge (G := G) S
      (supportedConfigValue S (fineSet S Z) (restrictSupport S (fineSet S Z) U)) j B
      (boxSide S j B / sp S.L S.k j * Br * α₀') := by
  have hbox := box_gauge_finer S hXY hjj hj'k hY (mul_nonneg hBr hα₀)
    (U' := supportedConfigValue S (fineSet S Z) (restrictSupport S (fineSet S Z) U))
    (fun μ x hx ↦ (support_config_value_on S _ U μ x ⟨hXZ hx.1, hXZ hx.2⟩).trans
      (support_config_value_on S _ U μ x ⟨hXY hx.1, hXY hx.2⟩).symm) h B hB
  have hside := (gridSide_pos S S.mM j).le.trans (boxSide_bounds S hB).1
  have hK := mul_le_mul_of_nonneg_left hα
    (mul_nonneg (div_nonneg hside (Lattices.sp_pos (k := S.k) S.Lpos j).le) hBr)
  exact boxGauge_of_sub S subset_rfl (fun _ _ _ _ ↦ rfl) (fun _ ht ↦ ht.trans hK)
    (fun _ ht ↦ ht.trans hK) hbox

/-- The form `0` on the bonds of `X`, extended by `0`. -/
@[simp] theorem formValue_zero (X : Set (Tor (ellT S.L S.mT))) :
    formValue S X (0 : XBonds S X → Mat) = 0 := by
  funext μ x
  simp [formValue]

/-- **The plaquettes of `e^{ia₀A'}U` on `X`** (Core `cor:moved-plaquette`), for a configuration `U`
with values in `G` on the bonds of `X`, with the numbers of `A'` on `X`: a plaquette of `U` of at
most `α(a₀/a_j)²` gives one of at most `(α + 10ρ)(a₀/a_j)²`. -/
theorem hs_plaq_expMul_sub_one_le_of_plaqIn [NeZero N] {j : ℕ} {X : Set (Tor (ellT S.L S.mT))}
    {U : Config N (SequenceAverages.N0 S)} {A' : Form1 N (SequenceAverages.N0 S)} {α ρ : ℝ}
    (hU : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, U μ x ∈ G.carrier)
    (hαN : √N * α ≤ 1 / 512) (hρ : ρ ≤ 1 / 512)
    (hsup : sp S.L S.k j * sup1On S X A' ≤ ρ)
    (hgrad : sp S.L S.k j ^ 2 * supGradOn S X U A' ≤ ρ)
    {μ ν : Fin 4} {x : Site (SequenceAverages.N0 S)} (hx : PlaqIn (fineSet S X) μ ν x)
    (hp : hs ((plaq U μ ν x : Mat) - 1) ≤ α * (a0 S / sp S.L S.k j) ^ 2) :
    hs ((plaq (expMul (aC S) A' U) μ ν x : Mat) - 1) ≤
      (α + 10 * ρ) * (a0 S / sp S.L S.k j) ^ 2 := by
  have hsp := (Lattices.sp_pos (k := S.k) S.Lpos j).le
  have hρ₀ : 0 ≤ ρ := (mul_nonneg hsp (supOn_nonneg fun _ ↦ norm_nonneg _)).trans hsup
  have hα : 0 ≤ α := nonneg_of_mul_nonneg_left ((hs_nonneg _).trans hp)
    (pow_pos (div_pos (a0_pos S) (Lattices.sp_pos S.Lpos j)) 2)
  obtain ⟨h₀, hμ, hν, hμν⟩ := hx
  have hνμ : x + unit _ ν + unit _ μ ∈ fineSet S X := by rwa [add_right_comm]
  have hAd {κ : Fin 4} (hκ : x ∈ bondsOf (fineSet S X) κ) (Z : Mat) :
      ‖Ad (U κ x) Z‖ ≤ 2 * ‖Z‖ := by
    rw [G.opNorm_Ad (hU κ x hκ)]
    linarith only [norm_nonneg Z]
  have hA {κ : Fin 4} {y : Site (SequenceAverages.N0 S)} (hy : y ∈ bondsOf (fineSet S X) κ) :
      sp S.L S.k j * ‖A' κ y‖ ≤ ρ :=
    (mul_le_mul_of_nonneg_left (norm_le_sup1On S A' hy) hsp).trans hsup
  have hD {κ ι : Fin 4} (hy : PlaqIn (fineSet S X) κ ι x) :
      sp S.L S.k j ^ 2 * ‖Transports.gradU (aC S) U A' (κ, ι) x‖ ≤ 2 * ρ :=
    ((mul_le_mul_of_nonneg_left (le_supOn
      (P := fun q : Fin 4 × Fin 4 × Site _ ↦ PlaqIn (fineSet S X) q.1 q.2.1 q.2.2)
      (f := fun q ↦ ‖Transports.gradU (aC S) U A' (q.1, q.2.1) q.2.2‖) (a := (κ, ι, x)) hy)
      (pow_nonneg hsp 2)).trans hgrad).trans (by linarith only [hρ₀])
  have h := MovedPlaquette.moved_plaquette_cfg NeZero.one_le U A' μ ν x (a0_pos S) (a0_le_sp j) hα
    hρ₀ (hAd ⟨h₀, hμ⟩) (hAd ⟨h₀, hν⟩) hp (hA ⟨h₀, hμ⟩) (hA ⟨hμ, hμν⟩) (hA ⟨hν, hνμ⟩)
    (hA ⟨h₀, hν⟩) (hD ⟨h₀, hμ, hν, hμν⟩) (hD ⟨h₀, hν, hμ, hνμ⟩) hαN hρ
  rw [← expMul_ofReal] at h
  refine (le_of_eq_of_le (congrArg hs (sub_add_sub_cancel _ _ _).symm) (hs_add_le _ _)).trans
    ((add_le_add (h.1.trans h.2) hp).trans_eq (by ring))

end RetainedSmallField

namespace Lattices.SeqDom.IsLocalShift

variable [NeZero N] {hG : G.LieInput} {A : SeqDom} {s : A.IsLocalShift}
  {QA : PairSetting hG A} {QB : PairSetting hG s.fine}
  {Lt : Form1 N (SequenceAverages.N0 s.fine) →ₗ[ℂ] Form1 N (SequenceAverages.N0 A)}

/-- A box of cubes of the grid of the scale `j + 1` of run B whose image lies in `X⁺` lies in
`X`, for a domain `X` of the scale `j ≥ 1` of run A and `L ≥ 28` (the collar `6a₀` is thinner
than a cube, of side at least `a_j ≥ 28a₀`). For `j = 0` and small `L^{m_M}` a cube next to `X`
can lie in `X⁺`. -/
theorem pairBox_of_plusDomain (s : A.IsLocalShift) {j : ℕ} (hj : 1 ≤ j) (hL : 28 ≤ A.L)
    {X : Set (Tor (ellT A.L A.mT))} (hX : IsLocDomain A j X) {B : RetainedGauge.CoverGridBox}
    (hB : PairBox s.fine (plusDomain A X) (j + 1) B) : PairBox s.fine X (j + 1) B := by
  refine PairBox.of_cthickening (S := s.fine) (r := 6 * a0 A) (s.isCubeUnion_fine_of_isLocDomain hX)
    ?_ hB
  have ha := a0_pos A
  have hL' : (28 : ℝ) ≤ A.L := by exact_mod_cast hL
  have hM : (1 : ℝ) ≤ ((A.L ^ A.mM : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ A.Lpos
  have hsp : 28 * a0 A ≤ sp A.L A.k j :=
    mul_le_mul_of_nonneg_right (hL'.trans (le_self_pow₀ (by linarith only [hL']) (by omega))) ha.le
  change 6 * a0 A < gridSide s.fine (A.L ^ A.mM) (j + 1) / 2
  rw [gridSide_fine, gridSide]
  linarith only [ha, hsp, mul_le_mul_of_nonneg_right hM (by linarith only [ha, hsp] :
    0 ≤ sp A.L A.k j)]

/-- **The base of a regular family on `X'⁺`** satisfies the conditions (i)–(iii) of
`def:pair-space` at the scale `j` with the second entry `0` (Supplement `lem:moved-families`,
the base of the moved pairs). -/
theorem IsRegularFamily.pairConditions_plusDomain {n j : ℕ} {X X' : Set (Tor (ellT A.L A.mT))}
    {α₀' α₁' αr α₀X α₁X : ℝ} {U : Config N (SequenceAverages.N0 s.fine)}
    {F : ℂ → BaseForms N s.fine} (h : s.IsRegularFamily QA QB Lt (n + 1) X α₀' α₁' αr U F)
    (hX : IsLocDomain A (n + 1) X) (hX' : IsLocDomain A j X') (hXX : X' ⊆ X) (hj₁ : 1 ≤ j)
    (hj : j ≤ n) (hn : n + 1 ≤ A.k) (hL : 28 ≤ A.L)
    (h₀ : 3 * (sp A.L A.k j / sp A.L A.k (n + 1)) * α₀' ≤ α₀X)
    (h₀' : (sp A.L A.k j / sp A.L A.k (n + 1)) ^ 2 * αr +
      10 * (sp A.L A.k j / sp A.L A.k (n + 1)) * α₁' ≤ α₀X)
    (h₁ : sp A.L A.k j / sp A.L A.k (n + 1) * α₁' ≤ α₁X)
    (hsm : Real.sqrt N * α₀X ≤ 1 / 512) (hα₁ : 512 * α₁X ≤ 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 4) :
    PairConditions QB (j + 1) (plusDomain A X') α₀X α₁X 0
      (restrictPair s.fine (plusDomain A X') ((F z).cfg U) 0)
      (restrictSupport s.fine (fineSet s.fine (plusDomain A X')) U)
      (restrictForm s.fine (plusDomain A X') (F z).A) := by
  have hp : plusDomain A X' ⊆ plusDomain A X := cthickening_subset_of_subset _ hXX
  have hf := preimage_mono (f := s.fine.ef) hp
  have hP := h.point hz
  have hα₀' : 0 ≤ α₀' := hP.rep.second_size.1
  have hα₁' : 0 ≤ α₁' := (mul_nonneg (Lattices.sp_pos s.fine.Lpos _).le
    (supOn_nonneg fun _ ↦ norm_nonneg _)).trans hP.form_sup
  have hr₀ : 0 ≤ sp A.L A.k j / sp A.L A.k (n + 1) :=
    (div_pos (Lattices.sp_pos A.Lpos _) (Lattices.sp_pos A.Lpos _)).le
  have hr₁ : sp A.L A.k j / sp A.L A.k (n + 1) ≤ 1 :=
    (div_le_one (Lattices.sp_pos A.Lpos _)).2 (A.sp_mono (by omega))
  have hρ := mul_nonneg hr₀ hα₁'
  obtain ⟨hsup, hgrad⟩ := hP.restrict_bounds hXX j
  have hgrad' := hgrad.trans (mul_le_mul_of_nonneg_right (sq_le hr₀ hr₁) hα₁')
  -- the configurations and the form on the bonds of `X'⁺`
  have hcfg := support_config_value_on s.fine (fineSet s.fine (plusDomain A X')) U
  have hform : ∀ μ x, x ∈ bondsOf (fineSet s.fine (plusDomain A X')) μ →
      formValue s.fine (plusDomain A X') (restrictForm s.fine (plusDomain A X') (F z).A) μ x =
        (F z).A μ x := fun μ x hx ↦ formValue_on s.fine _ hx
  -- the boxes of `X'` from those of `X`, by `lem:restriction` at a finer scale
  have hboxes := boxGauge_restrictSupport_of_finer (S := s.fine) (α₀' := α₀X) hXX
    (subset_plusDomain A X') (by omega : j + 1 < n + 1 + 1) (by rw [fine_k]; omega)
    (s.isCubeUnion_fine_of_isLocDomain hX)
    (zero_le_one.trans QB.one_le_Br) hα₀' (by simpa only [fine_L, fine_k, sp_shift] using h₀)
    hP.rep.real_boxes
  have hplaq {μ ν x} (hne : μ ≠ ν) (hx : PlaqIn (fineSet s.fine (plusDomain A X')) μ ν x) :=
    h.plaq_restrict hXX j hne hx
  exact
    { second_mem := fun _ ↦ G.lie_subset_lieC G.zero_mem_lie
      rep := fun _ ↦ rfl
      real_mem := fun b ↦ h.real_mem _ _ ⟨hf b.2.1, hf b.2.2⟩
      real_plaq := fun μ ν x hne hx ↦ by
        rw [plaq_restrict_eq (S := s.fine) _ _ hx]
        refine (hplaq hne hx).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
        linarith only [h₀', hρ]
      real_boxes := fun B hB ↦ hboxes B (s.pairBox_of_plusDomain hj₁ hL hX' hB)
      form_mem := fun b ↦ h.form_mem z hz _ _ ⟨hf b.2.1, hf b.2.2⟩
      form_sup := (mul_le_mul_of_nonneg_left (sup1On_restrict s.fine subset_rfl hform)
        (Lattices.sp_pos s.fine.Lpos _).le).trans (hsup.trans h₁)
      form_grad := (mul_le_mul_of_nonneg_left (supGradOn_restrict s.fine subset_rfl hcfg hform)
        (sq_nonneg _)).trans (hgrad'.trans h₁)
      plaq_bound := fun μ ν x hne hx ↦ by
        rw [pairConfig, restrictPair, plaq_restrict_eq (S := s.fine) _ _ hx]
        refine (hs_plaq_expMul_sub_one_le_of_plaqIn
          (fun μ x hx ↦ h.real_mem μ x ⟨hf hx.1, hf hx.2⟩)
          ((mul_le_mul_of_nonneg_left (by linarith only [h₀', hρ]) (Real.sqrt_nonneg _)).trans hsm)
          (by linarith only [h₁, hα₁]) hsup hgrad' hx (hplaq hne hx)).trans
          (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
        linarith only [h₀']
      second_size := by
        change IsOfSize s.fine hG _ _ _ _ _ (formValue s.fine (plusDomain A X') 0)
        rw [formValue_zero]
        exact isOfSize_zero hG _ _ _ _ le_rfl }

end Lattices.SeqDom.IsLocalShift

end CoreLean
