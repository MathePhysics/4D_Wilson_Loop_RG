module

public import CoreLean.StepPlaquettesArith
public import CoreLean.WilsonLoop.Core.BoxTests
public import CoreLean.WilsonLoop.Core.CollarLayers
public import CoreLean.WilsonLoop.Core.LabelDataOrdersAction
public import CoreLean.WilsonLoop.Core.WilsonTailFree

/-!
# The label and box minimisers on the collar — `lem:wilson-tail`(5)

## Main statements

* `MinimiserConstants.exists_norm_wilsonCollar_layer_sub_le` estimates the fifth bracket in one
  layer, and `Label.norm_wilsonCollar_le_of_layers` sums such bounds, for arbitrary configurations.
* `MinimiserConstants.exists_norm_wilsonCollar_sub_le_sum` estimates the fifth bracket by a sum
  over the sites of the shells of `X`, with the gain of the weighted distance across the layers.
* `MinimiserConstants.exists_norm_wilsonCollar_sub_le_pow`: the sum is at most `C(L M R_n)⁴`, so
  that the bracket is exponentially small in `M R_n`, uniformly in `n`.
* `MinimiserConstants.exists_norm_wilsonCollar_sub_le`: the form of the Core, with the count `𝒩_𝖻`.

## Implementation notes

Keep the two outer shells of `X` on the grid `𝗋_n`. The label has layer `n` there before
localisation. Both localisations retain the lower layers at the outer edge of `X`. The
only new bonds of the restriction lie near the *inner* edge of the two shells.

The form of the Core has the factor `𝒩_𝖻 e^{-δ₂MR_n/8}`.  When the layers are those of the sequences
localised to `X`, the count `𝒩_𝖻` contains the fine layers next to the complement of `X` and is at
least `(M L^n)³` (`Label.IsSmallOld.pow_three_le_wilsonCount`, `Core/CollarCount.lean`), so that the
factor is not small uniformly in `n`.  The first theorem therefore keeps the gain of the
weighted distance across the layers (`Core/CollarLayers.lean`), and the second one sums it.

## References

Core, `lem:wilson-tail`(5), `def:label-data`(i),(iii), `def:box-pair`, `lem:reduced-regions`(ii).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks SupportField _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

local notation "W" => CubeGrid.unionSites (C.pi n ℓ.ord_le) X
local notation "I" => Label.componentInterior ℓ X 2
local notation "Z" => W \ I
local notation "width" => C.M * C.R n * C.L ^ n

namespace Label

/-- **The inner edge of the two shells** (Core, `lem:wilson-tail`(5)). Discarded cubes
are two shell widths from the exterior, so even the far corner of a collar plaquette
is more than one width from them. -/
theorem IsSmallOld.wilsonCollar_margin (hX : ℓ.IsSmallOld P X)
    {p : Site C.size × Fin 4 × Fin 4} (hp : p.2.1 < p.2.2) (hw : ℓ.wilsonCollarWeight X p ≠ 0) :
    ℓ.wilsonCollarWeight X p = 1 ∧ p.1 ∉ ℓ.oldNbhd X (P.oldOrder n) 0 ∧
    ∀ z ∈ plaqCorners p.1 p.2.1 p.2.2, z ∈ Z ∧ (∀ y ∈ I, width < dinf y z) ∧
      ∃ y ∉ W, 2 * dinf z y ≤ width + 2 := by
  obtain ⟨hW, ho, hi⟩ :=
    hX.mem_sdiff_of_indicator_sub_wilsonInnerWeight_ne_zero (p := p) id hp hw
  refine ⟨by simp [wilsonCollarWeight, hW, hi], ho, fun z hz ↦ ?_⟩
  have hd := distGE_componentInterior (ℓ := ℓ) X 2
  obtain ⟨v, hv, hzv⟩ := exists_dinf_le_of_wilsonInnerWeight_eq_zero hp.ne hi hz
  have far (y) (hy : y ∈ I) : width < dinf y z := by
    have := hd y hy v (mem_compl.2 hv)
    have := dinf_triangle y z v
    have := C.two_mul_pow_le_M_mul_R_mul_pow n n
    have := pow_pos C.L_pos n
    omega
  exact ⟨mem_sdiff.2 ⟨hW hz, fun h ↦ by simpa using far z h⟩, far, v, hv, hzv⟩

/-- `(a₀/a_{j-1})⁴ ≤ L⁴ (a₀/a_j)⁴`. -/
private theorem spacing_div_pred_pow_le (j : ℕ) :
    (C.spacing 0 / C.spacing (j - 1)) ^ 4 ≤
      (C.L : ℝ) ^ 4 * (C.spacing 0 / C.spacing j) ^ 4 := by
  have hl : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  have hs := C.spacing_pos
  rw [← mul_pow]
  apply pow_le_pow_left₀ (div_nonneg (hs 0).le (hs _).le)
  have h := C.spacing_monotone (show j ≤ j - 1 + 1 by omega)
  rw [Scales.spacing_succ] at h
  rw [← mul_div_assoc, div_le_div_iff₀ (hs _) (hs _)]
  nlinarith [mul_le_mul_of_nonneg_left h (hs 0).le]

/-- **Counting at the lower corner scale** (Core, `lem:wilson-tail`(1),(5)). The loss of at
most one layer between corners costs at most a factor `L⁴`, independent of the cut. -/
theorem sum_spacing_pred_le (j : Site C.size → ℕ) {Y Y' : Finset (Site C.size)} (hY : Y ⊆ Y') :
    ∑ x ∈ Y, (C.spacing 0 / C.spacing (j x - 1)) ^ 4 ≤
      (C.L : ℝ) ^ 4 * ∑ x ∈ Y', (C.spacing 0 / C.spacing (j x)) ^ 4 := by
  rw [mul_sum]
  exact le_trans (sum_le_sum_of_subset_of_nonneg hY fun _ _ _ ↦ by positivity)
    (sum_le_sum fun x _ ↦ spacing_div_pred_pow_le (j x))

/-- A decay of the rate `27 δ₂ M_c / 4` over `m` layers beats `L^{4m}` under the condition on `M_c`
of `def:minimal-sequence`: the square root of upstream's `StepPlaquettesArith.rate`. -/
private theorem exp_neg_quarter_mul_le_inv_pow {L : ℕ} (hL : 0 < L) {δ₂ : ℝ} {e : ℕ}
    (hδ : 32 * Real.log L ≤ 27 * δ₂ * (L : ℝ) ^ e) (m : ℕ) :
    Real.exp (-(δ₂ / 4 * (27 * (L : ℝ) ^ e * m))) ≤ ((L : ℝ) ^ (4 * m))⁻¹ := by
  have hl : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h := StepPlaquettesArith.rate (δ₂ := δ₂) (δs := δ₂ / 4) (Mc := (L : ℝ) ^ e) m hl
    (by linarith) (by positivity) (by linarith)
  refine le_of_sq_le_sq ?_ (by positivity)
  calc _ = Real.exp (-(1 / 2) * δ₂ * (27 * (L : ℝ) ^ e * m)) := by
        rw [← Real.exp_nat_mul]
        ring_nf
    _ ≤ ((L : ℝ) ^ (16 * m))⁻¹ := h
    _ ≤ ((L : ℝ) ^ (4 * m * 2))⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hl (by omega))
    _ = _ := by rw [inv_pow, ← pow_mul]

variable (ℓ P X) in
/-- The sites of the two outer shells `X ∖ X^{∼-2}` of the component outside the old region
(Core, `lem:wilson-tail`(5)): they contain the base points of the plaquettes of `χ_coll`. -/
def collarSites : Finset (Site C.size) :=
  Z \ ℓ.oldNbhd X (P.oldOrder n) 0

/-- **Summing the fifth bracket** (Core, `lem:wilson-tail`(5)), for arbitrary configurations: bounds
in the layers `l ≤ n` of a layer function `σ` with the factor
`e^{-δ/2 (MR_n/4 + ½ 27M_c(n - l - 2))}` give the bound by a sum over the sites of the shells. -/
theorem norm_wilsonCollar_le_of_layers {U U' : Config N C.size} {σ : Site C.size → ℕ}
    (hσ : ∀ x, σ x ≤ n) (j : Site C.size → ℕ) {A δ : ℝ} {eMc : ℕ}
    (H : ∀ l : ℕ, ‖plaquetteAction (fun p ↦ if σ p.1 = l then ℓ.wilsonCollarWeight X p else 0) U -
        plaquetteAction (fun p ↦ if σ p.1 = l then ℓ.wilsonCollarWeight X p else 0) U'‖ ≤
      A * (∑ x ∈ (ℓ.collarSites P X).filter (fun x ↦ σ x = l),
        (C.spacing 0 / C.spacing (j x)) ^ 4) *
          Real.exp (-(δ / 2 * ((C.M : ℝ) * C.R n / 4 +
            27 * (C.L : ℝ) ^ eMc / 2 * ((n - l - 2 : ℕ) : ℝ))))) :
    ‖plaquetteAction (ℓ.wilsonCollarWeight X) U - plaquetteAction (ℓ.wilsonCollarWeight X) U'‖ ≤
      A * (∑ x ∈ ℓ.collarSites P X, (C.spacing 0 / C.spacing (j x)) ^ 4 *
        Real.exp (-(δ / 4 * (27 * (C.L : ℝ) ^ eMc * ((n - σ x - 2 : ℕ) : ℝ))))) *
          Real.exp (-(δ * C.M * C.R n / 8)) := by
  classical
  rw [plaquetteAction_eq_sum_fiber _ _ (s := fun p ↦ σ p.1) (fun p ↦ hσ p.1),
    plaquetteAction_eq_sum_fiber _ _ (s := fun p ↦ σ p.1) (fun p ↦ hσ p.1), ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun l _ ↦ H l).trans_eq ?_)
  rw [← sum_fiberwise_of_maps_to (g := σ) (t := range (n + 1)) fun x _ ↦
    mem_range.2 (Nat.lt_succ_of_le (hσ x)), mul_sum, sum_mul]
  refine sum_congr rfl fun l _ ↦ ?_
  have hl : ∑ x ∈ (ℓ.collarSites P X).filter (fun x ↦ σ x = l),
      (C.spacing 0 / C.spacing (j x)) ^ 4 *
        Real.exp (-(δ / 4 * (27 * (C.L : ℝ) ^ eMc * ((n - σ x - 2 : ℕ) : ℝ)))) =
      (∑ x ∈ (ℓ.collarSites P X).filter (fun x ↦ σ x = l),
        (C.spacing 0 / C.spacing (j x)) ^ 4) *
          Real.exp (-(δ / 4 * (27 * (C.L : ℝ) ^ eMc * ((n - l - 2 : ℕ) : ℝ)))) := by
    rw [sum_mul]
    exact sum_congr rfl fun x hx ↦ by rw [(mem_filter.1 hx).2]
  rw [hl, show δ / 2 * ((C.M : ℝ) * C.R n / 4 + 27 * (C.L : ℝ) ^ eMc / 2 * ((n - l - 2 : ℕ) : ℝ)) =
      δ / 4 * (27 * (C.L : ℝ) ^ eMc * ((n - l - 2 : ℕ) : ℝ)) + δ * C.M * C.R n / 8 by ring,
    neg_add, Real.exp_add]
  ring

/-- **The decay across the layers beats their count** (Core, `def:minimal-sequence`), for sites `Y` of the component and `32 log L ≤ 27 δM_c`. -/
theorem IsSmallOld.sum_layer_decay_le (hX : ℓ.IsSmallOld P X) {δ : ℝ} {eMc : ℕ} (hδ : 32 * Real.log C.L ≤ 27 * δ * (C.L : ℝ) ^ eMc) {Y : Finset (Site C.size)} (hY : Y ⊆ (C.pi n ℓ.ord_le).unionSites X) (σ : Site C.size → ℕ) :
    ∑ x ∈ Y, (C.spacing 0 / C.spacing (σ x)) ^ 4 * Real.exp (-(δ / 4 * (27 * (C.L : ℝ) ^ eMc * ((n - σ x - 2 : ℕ) : ℝ)))) ≤ C.L ^ 8 * (100 * (C.L * C.M * C.R n)) ^ 4 :=
  (sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (exp_neg_quarter_mul_le_inv_pow C.L_pos hδ _) (by positivity)).trans (hX.sum_spacing_pow_mul_inv_le hY σ)

/-- **The sum over the fine layers of the shells** (Core, `lem:wilson-tail`(5),
`def:minimal-sequence`): for `32 log L ≤ 27 δM_c` the decay across the layers beats their count, and
the sum of `norm_wilsonCollar_le_of_layers` is at most `L⁸ (100 L M R_n)⁴`. -/
theorem IsSmallOld.sum_collarSites_layer_decay_le (hX : ℓ.IsSmallOld P X) {δ : ℝ} {eMc : ℕ}
    (hδ : 32 * Real.log C.L ≤ 27 * δ * (C.L : ℝ) ^ eMc) (σ : Site C.size → ℕ) :
    ∑ x ∈ ℓ.collarSites P X, (C.spacing 0 / C.spacing (σ x)) ^ 4 *
        Real.exp (-(δ / 4 * (27 * (C.L : ℝ) ^ eMc * ((n - σ x - 2 : ℕ) : ℝ)))) ≤
      C.L ^ 8 * (100 * (C.L * C.M * C.R n)) ^ 4 :=
  hX.sum_layer_decay_le hδ (sdiff_subset.trans sdiff_subset) σ

end Label

namespace MinimiserConstants

open Label


/-- **The restriction preserves corner layers and separates new bonds** (Core,
`lem:wilson-tail`(5), `lem:distance`). Only the cut at the inner edge matters here. The path from a
corner of a collar plaquette to a new bond crosses the layers between the two and the shell which
lies in the last domain of the restriction (`Label.le_siteDist_of_collar`). -/
private theorem collar_distance (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L)
    {z : Site C.size} (hd : ∀ y ∈ I, width < dinf y z) (hz' : ∃ y ∉ W, 2 * dinf z y ≤ width + 2) :
    (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le W).toDomSeq.sc z ≤
      (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le Z).toDomSeq.sc z ∧
    ∀ i (hi : i ≤ C.k) (y : Site (C.cellNum i)), ∀ u ∈ W \ (Z),
      dinf u ((C.cells i hi).centre y) ≤ 4 * (C.L ^ 𝔟.eMc * C.L ^ n) + C.L ^ n →
      (C.M : ℝ) * C.R n / 4 + 27 * (C.L : ℝ) ^ 𝔟.eMc / 2 *
          ((n - (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le Z).toDomSeq.sc z - 1 : ℕ) : ℝ) ≤
        (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le Z).siteDist
        (SmallFieldBlocks.bc (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le Z).toDomSeq z)
        ((C.cells i hi).centre y) := by
  let D := 𝔟.toCubeTestParams.freeSeq n ℓ.ord_le W
  let S := 𝔟.toCubeTestParams.freeSeq n ℓ.ord_le Z
  have hm : 32 * (C.L ^ 𝔟.eMc * C.L ^ n) ≤ width := by
    rw [← mul_assoc]
    refine le_trans ?_ (C.two_mul_pow_mul_pow_le_M_mul_R_mul_pow
      (show 𝔟.eMc + 1 < C.eM from 𝔟.eMc_add_two_le) n n)
    rw [pow_succ', ← mul_assoc 2]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have far (u) (hu : u ∈ W \ (Z)) := hd u (by_contra fun h ↦
    (mem_sdiff.1 hu).2 (mem_sdiff.2 ⟨(mem_sdiff.1 hu).1, h⟩))
  constructor
  · have hz : z ∈ D.Ω (D.toDomSeq.sc z) := (D.toDomSeq.mem_iff _ _).2 le_rfl
    have hn := DomainSeq.le_of_mem_Ω minimalSeq_Ω_succ hz
    refine (S.toDomSeq.mem_iff _ _).1 (S.mem_toDomSeq_Ω.2 ?_)
    rw [minimalSeq_Ω_of_le hn] at hz ⊢
    refine subset_minimalDomain_of_distGE_sdiff (singleton_subset_iff.2 hz) ?_
      (mem_singleton_self _)
    intro u hu v hv
    obtain rfl := mem_singleton.1 hv
    have h := (minimalDepth_le_four_mul (S := C.toScales) (by omega) 𝔟.M₁_le _).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos hn))
    rw [mul_assoc 4] at h
    have := far u hu
    omega
  intro i hi y u hu hy
  have hdI := distGE_componentInterior (ℓ := ℓ) X 2
  have huI : u ∈ I := by_contra fun h ↦
    (mem_sdiff.1 hu).2 (mem_sdiff.2 ⟨(mem_sdiff.1 hu).1, h⟩)
  have hLn := pow_pos C.L_pos n
  have hMn := Nat.le_mul_of_pos_left (C.L ^ n) (pow_pos C.L_pos 𝔟.eMc)
  have key := le_siteDist_of_collar (ℓ := ℓ) (X := X) (D := S) (z := z)
    (u := (C.cells i hi).centre y) hL minimalSeq_Ω_succ (fun v hv h₁ h₂ ↦ ?_) hz' fun w hw ↦ ?_
  · refine le_trans (add_le_add le_rfl ?_) key
    have hl : (2 : ℝ) ≤ C.L := by exact_mod_cast (by omega : 2 ≤ C.L)
    have hinv : (C.L : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos hl
    push_cast
    have h₀ : 0 ≤ 27 * (C.L : ℝ) ^ 𝔟.eMc * ((n - S.toDomSeq.sc z - 1 : ℕ) : ℝ) := by positivity
    nlinarith
  · -- the shell lies in the last domain of the restriction
    obtain ⟨w, hw, hvw⟩ := h₂
    rw [minimalSeq_Ω_of_le le_rfl]
    refine subset_minimalDomain_of_distGE_sdiff (X := W) (singleton_subset_iff.2 ?_) ?_
      (mem_singleton_self _)
    · refine mem_minimalDomain_of_distGE (Nat.add_le_add 𝔟.heMc ℓ.ord_le) fun x hx v' hv' ↦ ?_
      obtain rfl := mem_singleton.1 hv'
      have h := minimalDepth_le_four_mul (S := C.toScales) (by omega) 𝔟.M₁_le n
      have := h₁ x (mem_compl.1 hx)
      rw [mul_assoc 4] at h
      rw [dinf_comm]
      omega
    · intro x hx v' hv'
      obtain rfl := mem_singleton.1 hv'
      have h := minimalDepth_le_four_mul (S := C.toScales) (by omega) 𝔟.M₁_le n
      have := hdI x (by_contra fun h ↦ (mem_sdiff.1 hx).2
        (mem_sdiff.2 ⟨(mem_sdiff.1 hx).1, h⟩)) w (mem_compl.2 hw)
      have := dinf_triangle x v' w
      rw [mul_assoc 4] at h
      omega
  · have := hdI u huI w (mem_compl.2 hw)
    have := dinf_triangle u ((C.cells i hi).centre y) w
    omega

variable [CompactSpace G.carrier] {r : ℝ}

/-- **The fifth bracket of the Wilson tail in one layer** (Core, `lem:wilson-tail`(5)).
The data `V` of the label and `V'` of the box are arbitrary data which agree on the bonds of the
label localised to `X` off the second shrink on `𝗋_n`. In `def:label-data`(i),(iii) and
`def:box-pair` both are there the straight continuation of one field on `T^{(n)}`
(`Label.WilsonTailDataAgree.collarBonds`).
The minimiser of the label lives on `X ∩ W⁺`, which contains the tested plaquettes, as these lie in
`Ω_n`; that of the box lives on `X`.
For the plaquettes of `χ_coll` based in the layer `l` of the sequence of the box, the path from the
outer collar to the changed bonds crosses the layers between `l` and `n`, so the bound has the decay
`e^{-δ₂/2 (MR_n/4 + ½ 27M_c(n - l - 2))}`. The constants depend only on those of the minimisers,
and `A` also on those of their comparison. -/
theorem exists_norm_wilsonCollar_layer_sub_le [NeZero N] (hr : G.IsLogRadius r) (hG : G.LieInput)
    {L : ℕ} (K : MinimiserConstants G r L) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ Q : LocalisedBackgroundConstants, ∃ A : ℝ, 0 ≤ A ∧
    ∀ {C : CubeSystem} (𝔟 : BoundaryParams C G) {Kd : BackgroundFieldNumbers},
      K.IsMinimalOrbit hr hG → K.TwoMinimisersComparison hr hG 𝔟.eMc Kd Q →
    ∀ {aStar b : ℝ}, K.IsWilsonTailNumbers Q Kd C 𝔟.eMc 𝔟.M₁ Cs cs aStar b →
    ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx},
      ℓ.IsSmallOld P X →
    ∀ {V V' : Data G C.toScales},
      (∀ i (hi : i ≤ C.k), ∀ c ∈ (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X)).layerBonds i hi,
        c ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X) →
        c ∉ C.bondsMeeting i hi (ℓ.componentInterior X 2) →
        V' i c.1 c.2 = V i c.1 c.2) →
      ℓ.IsWilsonTailData X hr hG aStar b (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X))
        (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X))
        (ℓ.componentSupport X) ((C.pi n ℓ.ord_le).unionSites X)
        V V' →
    ∀ {U U' : GField G C.size} {t t' : RetainedGauge.TransportRule},
      IsMinimal hr (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X))
        (ℓ.componentSupport X) hG K.a₀v V (restrict (ℓ.componentSupport X) U) →
      IsMinimal hr (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X))
        ((C.pi n ℓ.ord_le).unionSites X) hG K.a₀v V'
        (restrict ((C.pi n ℓ.ord_le).unionSites X) U') →
      (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X)).IsAxialGaugeOn
        (ℓ.componentSupport X) (TransportRule.ofRetained C.toScales hr hG t) hr V
        (restrict (ℓ.componentSupport X) U) →
      (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).IsAxialGaugeOn
        ((C.pi n ℓ.ord_le).unionSites X) (TransportRule.ofRetained C.toScales hr hG t') hr
        V' (restrict ((C.pi n ℓ.ord_le).unionSites X) U') →
    ∀ (j : Site C.size → ℕ), (∀ x ∈ (C.pi n ℓ.ord_le).unionSites X,
      j x ≤ (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le
        ((C.pi n ℓ.ord_le).unionSites X)).toDomSeq.sc x) →
    ∀ l : ℕ,
      ‖plaquetteAction (fun p ↦ if (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le
          ((C.pi n ℓ.ord_le).unionSites X)).toDomSeq.sc p.1 = l then ℓ.wilsonCollarWeight X p
            else 0) U.toConfig -
        plaquetteAction (fun p ↦ if (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le
          ((C.pi n ℓ.ord_le).unionSites X)).toDomSeq.sc p.1 = l then ℓ.wilsonCollarWeight X p
            else 0) U'.toConfig‖ ≤
        A * (aStar + b) ^ 2 * (∑ x ∈ (ℓ.collarSites P X).filter (fun x ↦
          (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le
            ((C.pi n ℓ.ord_le).unionSites X)).toDomSeq.sc x = l),
              (C.spacing 0 / C.spacing (j x)) ^ 4) *
          Real.exp (-(Q.δ₂ / 2 * ((C.M : ℝ) * C.R n / 4 +
            27 * (C.L : ℝ) ^ 𝔟.eMc / 2 * ((n - l - 2 : ℕ) : ℝ)))) := by
  classical
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_abs_action_sub_le_of_restrict hr hG
  refine ⟨Cs, hCs, cs, hcs, fun Q ↦ ?_⟩
  obtain ⟨A, hA, hbr⟩ := exists_wilsonBracket_le K Q
  refine ⟨A * (L : ℝ) ^ 4, by positivity, ?_⟩
  intro C 𝔟 Kd hK hcomp a b hnum n ℓ P X hX V V'
    hlabel hdata U U' t t' hU hU' hax hax' j hj l
  obtain rfl := hnum.L_eq
  let W₀ := (C.pi n ℓ.ord_le).unionSites X
  let I₀ := ℓ.componentInterior X 2
  let Z₀ := W₀ \ I₀
  let T := 𝔟.toCubeTestParams
  let D := T.freeSeq n ℓ.ord_le W₀
  let B := ℓ.labelSeqOn 𝔟 W₀
  let S := T.freeSeq n ℓ.ord_le Z₀
  have hZ : Z₀ ⊆ W₀ := sdiff_subset
  have hZI : Disjoint Z₀ I₀ := disjoint_left.2 fun _ h ↦ (mem_sdiff.1 h).2
  have hu : (C.pi n ℓ.ord_le).IsUnion Z₀ :=
    (hX.isUnion_r.sdiff ((C.r n ℓ.ord_le).isUnion_shrinkSites _ 2)).of_dvd
      (C.pi_side_dvd_r ℓ.ord_le)
  have hΩ : Z₀ ⊆ ℓ.toDomainSeq.Ω n := by
    have h : W₀ \ ℓ.Ω n ⊆ I₀ := hX.unionSites_sdiff_Ω_eq_componentInterior_two.subset
    exact fun x hx ↦ by_contra fun ho ↦ disjoint_left.1 hZI hx (h (mem_sdiff.2 ⟨hZ hx, ho⟩))
  have hD (i) : S.Ω i ⊆ D.Ω i := minimalSeq_Ω_mono hZ i
  have hB (i) : S.Ω i ⊆ B.Ω i :=
    subset_inter (minimalSeq_Ω_subset_of_subset hΩ i) (hD i)
  have hcut (u) (hu : u ∈ W₀ \ Z₀) (y) (hy : y ∉ W₀) : C.M * C.R n * C.L ^ n < dinf u y := by
    have hd := distGE_componentInterior (ℓ := ℓ) X 2
    have h : u ∈ I₀ := by_contra fun ho ↦
      (mem_sdiff.1 hu).2 (mem_sdiff.2 ⟨(mem_sdiff.1 hu).1, ho⟩)
    have := hd u h y (mem_compl.2 hy)
    have := C.one_le_M_mul_R_mul_pow n
    omega
  have hnew {i : ℕ} {hi : i ≤ C.k} {c : Fin 4 × Site (C.cellNum i)}
      (hc : c ∈ S.layerBonds i hi) (ho : c ∉ D.layerBonds i hi) :=
    top_of_notMem_layerBonds_of_cut (ℓ := ℓ) (X := X) hZ hcut
      hnum.le_L hnum.eMc_le_eM₂ 𝔟.M₁_le hc ho
  -- On the inherited bonds, both data are read without a further continuation.
  have hcB {i : ℕ} {hi : i ≤ C.k} {c : Fin 4 × Site (C.cellNum i)}
      (hc : c ∈ S.layerBonds i hi) (hcD : c ∈ D.layerBonds i hi) : c ∈ B.layerBonds i hi := by
    have hsub : B.Ω (i + 1) ⊆ D.Ω (i + 1) := DomainSeq.localisedSeq_Ω_subset_minimalSeq _
    obtain ⟨-, hl, hr⟩ := D.mem_layerBonds.1 hcD
    exact B.mem_layerBonds.2 ⟨(S.mem_layerBonds.1 hc).1.imp (@hB i _) (@hB i _),
      fun h ↦ hl (hsub h), fun h ↦ hr (hsub h)⟩
  have ho {i : ℕ} {hi : i ≤ C.k} {c : Fin 4 × Site (C.cellNum i)}
      (hc : c ∈ C.bondsWithin i hi Z₀) : c ∉ C.bondsMeeting i hi I₀ :=
    disjoint_right.1 (Scales.disjoint_bondsMeeting_bondsWithin hZI.symm) hc
  have hcells := hu.of_dvd (C.cells_side_dvd_pi ℓ.ord_le)
  have heq {i : ℕ} {hi : i ≤ C.k} {c : Fin 4 × Site (C.cellNum i)}
      (hc : c ∈ B.layerBonds i hi) (hz : c ∈ C.bondsWithin i hi Z₀) :
      V' i c.1 c.2 = V i c.1 c.2 :=
    hlabel i hi c hc (Scales.bondsWithin_mono hZ hz) (ho hz)
  have hMc := hnum.R₂_mul_M₁_le
  have fits (E : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27) : K.Fits E :=
    K.fits_of_le rfl 𝔟.heMc hMc (by norm_num) le_rfl E
  have he := (K.eM₁_le_of_mul_le hMc).trans (𝔟.heMc.trans (Nat.le_add_right _ C.k))
  let Y := T.freeSeqSupport (heM₁ := he) K.R₂_pos hnum.M₁_pos hMc hnum.eMc_le_eM₂
    (CubeGrid.isUnion_unionSites X)
  let YB := hnum.supportPlusOn ℓ (CubeGrid.isUnion_unionSites X) he
  have hZB : Z₀ ⊆ YB.sites := subset_inter hZ (hΩ.trans
    ((ℓ.toDomainSeq.Ω_anti (Nat.one_le_of_lt hX.oldOrder_lt)).trans
      ℓ.hasCollar_supportPlus.Ω_one_subset))
  let R := T.freeSeqSupport (heM₁ := he) K.R₂_pos hnum.M₁_pos hMc hnum.eMc_le_eM₂ hu
  let w := ℓ.wilsonCollarWeight X
  let Pl := univ.filter fun p : Site C.size × Fin 4 × Fin 4 ↦ p.2.1 < p.2.2 ∧ w p ≠ 0
  have hp (p) (h : p ∈ Pl) := hX.wilsonCollar_margin (p := p)
    (mem_filter.1 h).2.1 (mem_filter.1 h).2.2
  have hPl : Pl ⊆ plaquettesIn Z₀ := fun p h ↦ mem_plaquettesIn.2
    ⟨(mem_filter.1 h).2.1, fun z hz ↦ ((hp p h).2.2 z hz).1⟩
  have hd (p) (h : p ∈ Pl) (z) (hz : z ∈ plaqCorners p.1 p.2.1 p.2.2) :=
    collar_distance (ℓ := ℓ) (X := X) 𝔟 hnum.le_L ((hp p h).2.2 z hz).2.1 ((hp p h).2.2 z hz).2.2
  let wl := fun p : Site C.size × Fin 4 × Fin 4 ↦ if D.toDomSeq.sc p.1 = l then w p else 0
  have hwl (p) (h : p ∈ Pl.filter fun p ↦ D.toDomSeq.sc p.1 = l) : wl p = 1 :=
    (ite_eq_left (mem_filter.1 h).2).trans (hp p (mem_filter.1 h).1).1
  change ‖plaquetteAction wl U.toConfig - plaquetteAction wl U'.toConfig‖ ≤ _
  have hle := H hK hcomp hnum.Cs_le hnum.aStar_nonneg hnum.two_mul_le_a₁v
    hnum.two_mul_B₃_mul_le hnum.operationClass hdata.nonneg hnum.le_aCirc hnum.le_radius
    R YB Y (fits S) le_rfl le_rfl (fits B) (fits D) hB hD hZB hZ
    hdata.regular_left hdata.regular_right hU hU' hax hax' (fun i hi c hc hz ↦ ?_)
    ((filter_subset (fun p ↦ D.toDomSeq.sc p.1 = l) Pl).trans hPl) (w := wl) (w₀ := 1)
    (fun p h ↦ zero_le_one.trans_eq (hwl p h).symm) (fun p h ↦ (hwl p h).le)
    (j := fun x ↦ j x - 1) (fun p h z hz ↦ ?_)
    (d := (C.M : ℝ) * C.R n / 4 + 27 * (C.L : ℝ) ^ 𝔟.eMc / 2 * ((n - l - 2 : ℕ) : ℝ))
    (fun p h z hz i hi c hc hZc hne y hy ↦ ?_)
  · have cut := plaquetteAction_ite_of_mem (N := N)
      (Pl := Pl.filter fun p ↦ D.toDomSeq.sc p.1 = l) (w := wl) fun p h hw ↦ by
        have hl : D.toDomSeq.sc p.1 = l := by_contra fun hl ↦ hw (ite_eq_right hl)
        exact mem_filter.2 ⟨mem_filter.2
          ⟨mem_univ _, h, fun h₀ ↦ hw ((ite_eq_left hl).trans h₀)⟩, hl⟩
    rw [cut, cut, mul_one] at hle
    have hsub : (Pl.filter fun p ↦ D.toDomSeq.sc p.1 = l).image Prod.fst ⊆
        (ℓ.collarSites P X).filter fun x ↦ D.toDomSeq.sc x = l := by
      intro x hx
      obtain ⟨p, h, rfl⟩ := mem_image.1 hx
      obtain ⟨h, hl⟩ := mem_filter.1 h
      exact mem_filter.2 ⟨mem_sdiff.2 ⟨((hp p h).2.2 _ (mem_plaqCorners_self ..)).1,
        (hp p h).2.1⟩, hl⟩
    have hact := norm_inv_sq_mul_plaquetteAction_sub_le 1 hle
    have hbound := hbr (m := C.M) (R := C.R n) hnum.aStar_nonneg hdata.nonneg (by positivity)
      (mul_le_mul_of_nonneg_right (sum_spacing_pred_le (C := C) j hsub) (Real.exp_pos
        (-(Q.δ₂ / 2 * (27 * (C.L : ℝ) ^ 𝔟.eMc / 2 * ((n - l - 2 : ℕ) : ℝ))))).le) 1
    simp only [one_pow, inv_one, Complex.ofReal_one, one_mul, mul_one] at hbound hact
    rw [mul_add (Q.δ₂ / 2), neg_add, Real.exp_add] at hact ⊢
    rw [show Q.δ₂ * C.M * C.R n / 8 = Q.δ₂ / 2 * (C.M * C.R n / 4) by ring] at hbound
    refine (hact.trans_eq ?_).trans (hbound.trans_eq ?_) <;> ring
  · by_cases hcD : c ∈ D.layerBonds i hi
    · have hb := hcB hc hcD
      refine ⟨_, _, .datum hb, .datum hcD, ?_⟩
      rw [bondDeviation_congr (heq hb hz) rfl, bondDeviation_self]
      exact zero_le
    -- A newly exposed bond reads both straight continuations on the same top cells.
    obtain ⟨hin, ht, -⟩ := hnew hc hcD
    have hct : c ∈ C.bondsWithin i hi (Z₀ ∩ D.Ω n) := by
      rw [minimalSeq_Ω_of_le le_rfl]
      obtain ⟨hl, hr⟩ := Scales.mem_bondsWithin.1 ht
      obtain ⟨hz₁, hz₂⟩ := Scales.mem_bondsWithin.1 hz
      exact Scales.mem_bondsWithin.2 ⟨mem_inter.2 ⟨hz₁, hl⟩, mem_inter.2 ⟨hz₂, hr⟩⟩
    have hsub : Z₀ ∩ D.Ω n ⊆ B.Ω n := inter_subset_inter hΩ Subset.rfl
    have hBt : B.Ω (n + 1) = ∅ := DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self n)
    refine DomainSeq.exists_isLayerReference_of_top hr hBt minimalSeq_Ω_succ
      hcells.inter_minimalSeq_Ω hsub inter_subset_right (fun c h ↦ ?_) hin.le hct
    refine heq ?_ (Scales.bondsWithin_mono inter_subset_left h)
    rw [DomainSeq.mem_layerBonds, hBt]
    exact ⟨Or.inl (Scales.mem_bondsWithin.1 (Scales.bondsWithin_mono hsub h)).1, by simp⟩
  · replace h := (mem_filter.1 h).1
    have hx := hZ (((hp p h).2.2 _ (mem_plaqCorners_self ..)).1)
    exact (Nat.sub_le_iff_le_add.2 ((hj _ hx).trans
      (D.sc_le_plaqMinLayer_add_one (p := p) (mem_filter.1 h).2.1.ne))).trans
        ((D.plaqMinLayer_le_sc hz).trans (hd p h z hz).1)
  · by_cases hcD : c ∈ D.layerBonds i hi
    · obtain ⟨hx, hy'⟩ := Scales.mem_bondsWithin.1 (Scales.bondsWithin_mono hZ hZc)
      have hb := hcB hc hcD
      have bD := Y.containsLayerBlocks (fits D).two_mul_L_le (fits D).two_le_R₂_mul
      have bB := YB.containsLayerBlocks (fits B).two_mul_L_le (fits B).two_le_R₂_mul
      have heD := (bD.averages_eqOnLayers_of_restrict_mem hU'.1.2).layer i hi c hcD hx hy'
      obtain ⟨hxB, hyB⟩ := Scales.mem_bondsWithin.1 (Scales.bondsWithin_mono hZB hZc)
      have heB := (bB.averages_eqOnLayers_of_restrict_mem hU.1.2).layer i hi c hb hxB hyB
      exact (hne (heD.trans ((heq hb hZc).trans heB.symm))).elim
    obtain ⟨u, hu, huy⟩ := (hnew hc hcD).2.2 y hy
    obtain ⟨h, hl⟩ := mem_filter.1 h
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
      ((hd p h z hz).2 i hi y u hu huy)
    have h₁ := (D.toDomSeq.mem_iff z _).1 (hD _ ((S.toDomSeq.mem_iff z _).2 le_rfl))
    have h₂ := D.sc_le_succ_of_mem_plaqCorners (mem_filter.1 h).2.1.ne
      (mem_plaqCorners_self ..) hz
    exact_mod_cast (by omega : n - l - 2 ≤ n - S.toDomSeq.sc z - 1)

/-- **The fifth bracket of the Wilson tail as a sum over the sites of the component** (Core,
`lem:wilson-tail`(5)).
The data `V` of the label and `V'` of the box are arbitrary data which agree on the bonds of the
label localised to `X` off the second shrink on `𝗋_n`. In `def:label-data`(i),(iii) and
`def:box-pair` both are there the straight continuation of one field on `T^{(n)}`
(`Label.WilsonTailDataAgree.collarBonds`).
The minimiser of the label lives on `X ∩ W⁺`, which contains the tested plaquettes, as these lie in
`Ω_n`; that of the box lives on `X`.
The count allows the layer of either localisation on `X` or any lower index.
A site of a layer `i` of the sequence of the box has the factor `exp(-¼ δ₂ · 27 M_c (n - i - 2))`:
the path from the outer collar to the changed bonds crosses the layers between `i` and `n`. The
constants depend only on those of the minimisers, and `A` also on those of their comparison. -/
theorem exists_norm_wilsonCollar_sub_le_sum [NeZero N] (hr : G.IsLogRadius r) (hG : G.LieInput)
    {L : ℕ} (K : MinimiserConstants G r L) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ Q : LocalisedBackgroundConstants, ∃ A : ℝ, 0 ≤ A ∧
    ∀ {C : CubeSystem} (𝔟 : BoundaryParams C G) {Kd : BackgroundFieldNumbers},
      K.IsMinimalOrbit hr hG → K.TwoMinimisersComparison hr hG 𝔟.eMc Kd Q →
    ∀ {aStar b : ℝ}, K.IsWilsonTailNumbers Q Kd C 𝔟.eMc 𝔟.M₁ Cs cs aStar b →
    ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx},
      ℓ.IsSmallOld P X →
    ∀ {V V' : Data G C.toScales},
      (∀ i (hi : i ≤ C.k), ∀ c ∈ (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X)).layerBonds i hi,
        c ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X) →
        c ∉ C.bondsMeeting i hi (ℓ.componentInterior X 2) →
        V' i c.1 c.2 = V i c.1 c.2) →
      ℓ.IsWilsonTailData X hr hG aStar b (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X))
        (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X))
        (ℓ.componentSupport X) ((C.pi n ℓ.ord_le).unionSites X)
        V V' →
    ∀ {U U' : GField G C.size} {t t' : RetainedGauge.TransportRule},
      IsMinimal hr (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X))
        (ℓ.componentSupport X) hG K.a₀v V (restrict (ℓ.componentSupport X) U) →
      IsMinimal hr (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X))
        ((C.pi n ℓ.ord_le).unionSites X) hG K.a₀v V'
        (restrict ((C.pi n ℓ.ord_le).unionSites X) U') →
      (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X)).IsAxialGaugeOn
        (ℓ.componentSupport X) (TransportRule.ofRetained C.toScales hr hG t) hr V
        (restrict (ℓ.componentSupport X) U) →
      (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).IsAxialGaugeOn
        ((C.pi n ℓ.ord_le).unionSites X) (TransportRule.ofRetained C.toScales hr hG t') hr
        V' (restrict ((C.pi n ℓ.ord_le).unionSites X) U') →
    ∀ (j : Site C.size → ℕ), (∀ x ∈ (C.pi n ℓ.ord_le).unionSites X,
      j x ≤ (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le
        ((C.pi n ℓ.ord_le).unionSites X)).toDomSeq.sc x) →
    ∀ g : ℝ,
      ‖((g ^ 2)⁻¹ : ℝ) * (plaquetteAction (ℓ.wilsonCollarWeight X) U.toConfig -
        plaquetteAction (ℓ.wilsonCollarWeight X) U'.toConfig)‖ ≤
        A * (g ^ 2)⁻¹ * (∑ x ∈ ℓ.collarSites P X,
          (C.spacing 0 / C.spacing (j x)) ^ 4 * Real.exp (-(Q.δ₂ / 4 * (27 * (C.L : ℝ) ^ 𝔟.eMc *
            ((n - (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le
              ((C.pi n ℓ.ord_le).unionSites X)).toDomSeq.sc x - 2 : ℕ) : ℝ))))) *
            (aStar + b) ^ 2 * Real.exp (-(Q.δ₂ * C.M * C.R n / 8)) := by
  classical
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_norm_wilsonCollar_layer_sub_le hr hG K
  refine ⟨Cs, hCs, cs, hcs, fun Q ↦ ?_⟩
  obtain ⟨A, hA, H⟩ := H Q
  refine ⟨A, hA, ?_⟩
  intro C 𝔟 Kd hK hcomp a b hnum n ℓ P X hX V V' hlabel hdata U U' t t' hU hU' hax hax' j hj g
  have hσ (x) : (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le
      ((C.pi n ℓ.ord_le).unionSites X)).toDomSeq.sc x ≤ n :=
    DomainSeq.le_of_mem_Ω minimalSeq_Ω_succ ((DomainSeq.toDomSeq _).mem_iff _ _ |>.2 le_rfl)
  have hle := norm_wilsonCollar_le_of_layers hσ j
    (H 𝔟 hK hcomp hnum hX hlabel hdata hU hU' hax hax' j hj)
  rw [norm_mul, Complex.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by ring)

/-- **The fifth bracket of the Wilson tail** (Core, `lem:wilson-tail`(5)).
The data `V` of the label and `V'` of the box are arbitrary data which agree on the bonds of the
label localised to `X` off the second shrink on `𝗋_n`. In `def:label-data`(i),(iii) and
`def:box-pair` both are there the straight continuation of one field on `T^{(n)}`
(`Label.WilsonTailDataAgree.collarBonds`).
The minimiser of the label lives on `X ∩ W⁺`, which contains the tested plaquettes, as these lie in
`Ω_n`; that of the box lives on `X`.
The count allows the layer of either localisation on `X` or any lower index. -/
theorem exists_norm_wilsonCollar_sub_le [NeZero N] (hr : G.IsLogRadius r) (hG : G.LieInput)
    {L : ℕ} (K : MinimiserConstants G r L) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ Q : LocalisedBackgroundConstants, ∃ A : ℝ, 0 ≤ A ∧
    ∀ {C : CubeSystem} (𝔟 : BoundaryParams C G) {Kd : BackgroundFieldNumbers},
      K.IsMinimalOrbit hr hG → K.TwoMinimisersComparison hr hG 𝔟.eMc Kd Q →
    ∀ {aStar b : ℝ}, K.IsWilsonTailNumbers Q Kd C 𝔟.eMc 𝔟.M₁ Cs cs aStar b →
    ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx},
      ℓ.IsSmallOld P X →
    ∀ {V V' : Data G C.toScales},
      (∀ i (hi : i ≤ C.k), ∀ c ∈ (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X)).layerBonds i hi,
        c ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X) →
        c ∉ C.bondsMeeting i hi (ℓ.componentInterior X 2) →
        V' i c.1 c.2 = V i c.1 c.2) →
      ℓ.IsWilsonTailData X hr hG aStar b (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X))
        (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X))
        (ℓ.componentSupport X) ((C.pi n ℓ.ord_le).unionSites X)
        V V' →
    ∀ {U U' : GField G C.size} {t t' : RetainedGauge.TransportRule},
      IsMinimal hr (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X))
        (ℓ.componentSupport X) hG K.a₀v V (restrict (ℓ.componentSupport X) U) →
      IsMinimal hr (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X))
        ((C.pi n ℓ.ord_le).unionSites X) hG K.a₀v V'
        (restrict ((C.pi n ℓ.ord_le).unionSites X) U') →
      (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X)).IsAxialGaugeOn
        (ℓ.componentSupport X) (TransportRule.ofRetained C.toScales hr hG t) hr V
        (restrict (ℓ.componentSupport X) U) →
      (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).IsAxialGaugeOn
        ((C.pi n ℓ.ord_le).unionSites X) (TransportRule.ofRetained C.toScales hr hG t') hr
        V' (restrict ((C.pi n ℓ.ord_le).unionSites X) U') →
    ∀ (j : Site C.size → ℕ), (∀ x ∈ (C.pi n ℓ.ord_le).unionSites X,
      j x ≤ (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le
        ((C.pi n ℓ.ord_le).unionSites X)).toDomSeq.sc x) →
    ∀ g : ℝ,
      ‖((g ^ 2)⁻¹ : ℝ) * (plaquetteAction (ℓ.wilsonCollarWeight X) U.toConfig -
        plaquetteAction (ℓ.wilsonCollarWeight X) U'.toConfig)‖ ≤
        A * (g ^ 2)⁻¹ * ℓ.wilsonCount P X j * (aStar + b) ^ 2 *
          Real.exp (-(Q.δ₂ * C.M * C.R n / 8)) := by
  classical
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_norm_wilsonCollar_sub_le_sum hr hG K
  refine ⟨Cs, hCs, cs, hcs, fun Q ↦ ?_⟩
  obtain ⟨A, hA, H⟩ := H Q
  refine ⟨A, hA, ?_⟩
  intro C 𝔟 Kd hK hcomp a b hnum n ℓ P X hX V V' hlabel hdata U U' t t'
    hU hU' hax hax' j hj g
  refine (H 𝔟 hK hcomp hnum hX hlabel hdata hU hU' hax hax' j hj g).trans ?_
  have hδ := Q.δ₂_pos
  unfold wilsonCount
  gcongr ?_ * _ * _
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (sum_le_sum fun x _ ↦ mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2
    (neg_nonpos.2 (by positivity)))).trans ?_
  exact sum_le_sum_of_subset_of_nonneg
    (sdiff_subset_sdiff (sdiff_subset.trans (ℓ.unionSites_subset_componentNbhd X)) Subset.rfl)
    fun _ _ _ ↦ by positivity

/-- **The fifth bracket of the Wilson tail, uniformly in the scale** (Core, `lem:wilson-tail`(5)):
the sum over the fine layers next to the complement of `X` is at most `C (L M R_n)⁴`, as the decay
rate beats the growth `L⁴` of the count from one layer to the next.  The condition for this,
`32 log L ≤ 27 δ₂ M_c`, is `27 δ_⋆ M_c ≥ 8 log L` of `def:minimal-sequence` with `δ_⋆ = δ₂/4`.  So
the bracket is at most `A g⁻² (L M R_n)⁴ (a_⋆ + b)² e^{-δ₂ M R_n / 8}`, with a constant which
depends only on those of the minimisers and of their comparison, not on `n`. -/
theorem exists_norm_wilsonCollar_sub_le_pow [NeZero N] (hr : G.IsLogRadius r) (hG : G.LieInput)
    {L : ℕ} (K : MinimiserConstants G r L) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ Q : LocalisedBackgroundConstants, ∃ A : ℝ, 0 ≤ A ∧
    ∀ {C : CubeSystem} (𝔟 : BoundaryParams C G) {Kd : BackgroundFieldNumbers},
      K.IsMinimalOrbit hr hG → K.TwoMinimisersComparison hr hG 𝔟.eMc Kd Q →
    ∀ {aStar b : ℝ}, K.IsWilsonTailNumbers Q Kd C 𝔟.eMc 𝔟.M₁ Cs cs aStar b →
      32 * Real.log C.L ≤ 27 * Q.δ₂ * (C.L : ℝ) ^ 𝔟.eMc →
    ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx},
      ℓ.IsSmallOld P X →
    ∀ {V V' : Data G C.toScales},
      (∀ i (hi : i ≤ C.k), ∀ c ∈ (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X)).layerBonds i hi,
        c ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X) →
        c ∉ C.bondsMeeting i hi (ℓ.componentInterior X 2) →
        V' i c.1 c.2 = V i c.1 c.2) →
      ℓ.IsWilsonTailData X hr hG aStar b (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X))
        (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X))
        (ℓ.componentSupport X) ((C.pi n ℓ.ord_le).unionSites X)
        V V' →
    ∀ {U U' : GField G C.size} {t t' : RetainedGauge.TransportRule},
      IsMinimal hr (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X))
        (ℓ.componentSupport X) hG K.a₀v V (restrict (ℓ.componentSupport X) U) →
      IsMinimal hr (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X))
        ((C.pi n ℓ.ord_le).unionSites X) hG K.a₀v V'
        (restrict ((C.pi n ℓ.ord_le).unionSites X) U') →
      (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X)).IsAxialGaugeOn
        (ℓ.componentSupport X) (TransportRule.ofRetained C.toScales hr hG t) hr V
        (restrict (ℓ.componentSupport X) U) →
      (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).IsAxialGaugeOn
        ((C.pi n ℓ.ord_le).unionSites X) (TransportRule.ofRetained C.toScales hr hG t') hr
        V' (restrict ((C.pi n ℓ.ord_le).unionSites X) U') →
    ∀ g : ℝ,
      ‖((g ^ 2)⁻¹ : ℝ) * (plaquetteAction (ℓ.wilsonCollarWeight X) U.toConfig -
        plaquetteAction (ℓ.wilsonCollarWeight X) U'.toConfig)‖ ≤
        A * (g ^ 2)⁻¹ * (C.L * C.M * C.R n) ^ 4 * (aStar + b) ^ 2 *
          Real.exp (-(Q.δ₂ * C.M * C.R n / 8)) := by
  classical
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_norm_wilsonCollar_sub_le_sum hr hG K
  refine ⟨Cs, hCs, cs, hcs, fun Q ↦ ?_⟩
  obtain ⟨A, hA, H⟩ := H Q
  refine ⟨A * ((L : ℝ) ^ 8 * 100 ^ 4), by positivity, ?_⟩
  intro C 𝔟 Kd hK hcomp a b hnum hδL n ℓ P X hX V V' hlabel hdata U U' t t' hU hU' hax hax' g
  obtain rfl := hnum.L_eq
  refine (H 𝔟 hK hcomp hnum hX hlabel hdata hU hU' hax hax' _ (fun _ _ ↦ le_rfl) g).trans ?_
  have key := hX.sum_collarSites_layer_decay_le hδL
    (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).toDomSeq.sc
  calc _ ≤ A * (g ^ 2)⁻¹ * (C.L ^ 8 * (100 * (C.L * C.M * C.R n)) ^ 4) * (a + b) ^ 2 *
        Real.exp (-(Q.δ₂ * C.M * C.R n / 8)) := by gcongr
    _ = _ := by ring

end MinimiserConstants

end CoreLean.WilsonLoop
