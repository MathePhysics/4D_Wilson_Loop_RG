module

public import CoreLean.StepPlaquettesArith
public import CoreLean.WilsonLoop.Core.BoxTests
public import CoreLean.WilsonLoop.Core.CollarLayers
public import CoreLean.WilsonLoop.Core.LabelDataOrdersAction
public import CoreLean.WilsonLoop.Core.PlaquetteActionOnWeight
public import CoreLean.WilsonLoop.Core.WilsonTailBox
public import CoreLean.WilsonLoop.Core.WilsonTailCubes
public import CoreLean.WilsonLoop.Core.WilsonTailRestriction

/-!
# Two minimal configurations near the complement of a component

Let `D = {Ω_i(X)}` be the minimal sequence of a small and old component `X`, and `B` a sequence
whose domains lie in those of `D` and contain them outside `X^{∼-k}`.  Let `U` and `U'` be the
minimal configurations of `B` on a support `W₁ ⊇ X ∖ X^{∼-k}`, such as `X` or `X ∩ W⁺`, and of `D`
on `X`, for regular data which agree outside `X^{∼-k}`.  Near
the complement of `X` the two are exponentially close in `M R_n`, by `lem:two-minimisers`(ii).  This
file compares their actions with a weight supported there.

The Core uses this twice: for the label and the box on the outer shells of `X` in
`lem:wilson-tail`(5) (`k = 2`, `Core/WilsonTailCollar.lean`), and for the last stage of the label
and the box off the weight `ζ_X` in `prop:lumped-real`, "The local part", (5).

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.exists_norm_shell_layer_sub_le`: the bound for the
  plaquettes based in one layer of `D`, with the decay across the layers between it and `n`.
* `CoreLean.WilsonLoop.Label.norm_plaquetteAction_sub_le_of_layers`,
  `CoreLean.WilsonLoop.Label.IsSmallOld.sum_layer_decay_le`: the sum over the layers, and its bound
  `L⁸ (100 L M R_n)⁴`.
* `CoreLean.WilsonLoop.MinimiserConstants.exists_norm_shell_sub_le`: the bound
  `A g⁻² (L M R_n)⁴ a_⋆² e^{-δ₂ M R_n / 8}`, uniformly in `n`.

## Implementation notes

Both configurations are compared on the restriction of `D` to `X ∖ X^{∼-k}`.  Its domains lie in
those of `B` and of `D`, and its only new bonds lie near the inner edge of `X ∖ X^{∼-k}`.  A path
from a corner of a plaquette of the weight to such a bond crosses the layers between the two and a
shell which lies in the last domain (`Label.le_siteDist_of_shell`).

`lem:two-minimisers`(ii) is a hypothesis, `MinimiserConstants.TwoMinimisersComparison`.

## References

* Core, `lem:wilson-tail`(5), `prop:lumped-real` (the proof, "The local part", (5)),
  `lem:two-minimisers`(ii), `lem:distance`(ii), `lem:layer-gain`, `def:minimal-sequence`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks SupportField _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

local notation "width" => C.M * C.R n * C.L ^ n

namespace Label

/-! ### The sum over the layers -/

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

/-- **Summing over the layers** (Core, `lem:wilson-tail`(5)), for any weight and any two
configurations: bounds in the layers `l ≤ n` of a layer function `σ` with the factor
`e^{-½δ(¼R + ½ 27M(n - l - 2))}` give the bound by a sum over the sites of a set `T`. -/
theorem norm_plaquetteAction_sub_le_of_layers {U U' : Config N C.size}
    {w : Site C.size × Fin 4 × Fin 4 → ℝ} {T : Finset (Site C.size)} {σ : Site C.size → ℕ}
    (hσ : ∀ x, σ x ≤ n) (j : Site C.size → ℕ) {A δ M R : ℝ}
    (H : ∀ l : ℕ, ‖plaquetteAction (fun p ↦ if σ p.1 = l then w p else 0) U -
        plaquetteAction (fun p ↦ if σ p.1 = l then w p else 0) U'‖ ≤
      A * (∑ x ∈ T.filter (fun x ↦ σ x = l), (C.spacing 0 / C.spacing (j x)) ^ 4) *
        Real.exp (-(δ / 2 * (R / 4 + 27 * M / 2 * ((n - l - 2 : ℕ) : ℝ))))) :
    ‖plaquetteAction w U - plaquetteAction w U'‖ ≤
      A * (∑ x ∈ T, (C.spacing 0 / C.spacing (j x)) ^ 4 *
        Real.exp (-(δ / 4 * (27 * M * ((n - σ x - 2 : ℕ) : ℝ))))) * Real.exp (-(δ * R / 8)) := by
  classical
  rw [plaquetteAction_eq_sum_fiber _ _ (s := fun p ↦ σ p.1) (fun p ↦ hσ p.1),
    plaquetteAction_eq_sum_fiber _ _ (s := fun p ↦ σ p.1) (fun p ↦ hσ p.1), ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun l _ ↦ H l).trans_eq ?_)
  rw [← sum_fiberwise_of_maps_to (g := σ) (t := range (n + 1)) fun x _ ↦
    mem_range.2 (Nat.lt_succ_of_le (hσ x)), mul_sum, sum_mul]
  refine sum_congr rfl fun l _ ↦ ?_
  have hl : ∑ x ∈ T.filter (fun x ↦ σ x = l), (C.spacing 0 / C.spacing (j x)) ^ 4 *
        Real.exp (-(δ / 4 * (27 * M * ((n - σ x - 2 : ℕ) : ℝ)))) =
      (∑ x ∈ T.filter (fun x ↦ σ x = l), (C.spacing 0 / C.spacing (j x)) ^ 4) *
          Real.exp (-(δ / 4 * (27 * M * ((n - l - 2 : ℕ) : ℝ)))) := by
    rw [sum_mul]
    exact sum_congr rfl fun x hx ↦ by rw [(mem_filter.1 hx).2]
  rw [hl, show δ / 2 * (R / 4 + 27 * M / 2 * ((n - l - 2 : ℕ) : ℝ)) =
      δ / 4 * (27 * M * ((n - l - 2 : ℕ) : ℝ)) + δ * R / 8 by ring, neg_add, Real.exp_add]
  ring

/-- **The sum over the fine layers of a component** (Core, `lem:wilson-tail`(5),
`def:minimal-sequence`): for `32 log L ≤ 27 δM_c` the decay across the layers beats their count, and
the sum of `norm_plaquetteAction_sub_le_of_layers` is at most `L⁸ (100 L M R_n)⁴`, for any set of
sites of `X`. -/
theorem IsSmallOld.sum_layer_decay_le (hX : ℓ.IsSmallOld P X)
    {T : Finset (Site C.size)} (hT : T ⊆ (C.pi n ℓ.ord_le).unionSites X) {δ : ℝ} {eMc : ℕ}
    (hδ : 32 * Real.log C.L ≤ 27 * δ * (C.L : ℝ) ^ eMc) (σ : Site C.size → ℕ) :
    ∑ x ∈ T, (C.spacing 0 / C.spacing (σ x)) ^ 4 *
        Real.exp (-(δ / 4 * (27 * (C.L : ℝ) ^ eMc * ((n - σ x - 2 : ℕ) : ℝ)))) ≤
      C.L ^ 8 * (100 * (C.L * C.M * C.R n)) ^ 4 :=
  (sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
    (exp_neg_quarter_mul_le_inv_pow C.L_pos hδ _) (by positivity)).trans
      (hX.sum_spacing_pow_mul_inv_le hT σ)

end Label

namespace MinimiserConstants

open Label

/-! ### The comparison -/

/-- **The restriction to the sites outside `X^{∼-k}` preserves corner layers and separates new
bonds** (Core, `lem:wilson-tail`(5), `lem:distance`): for a corner `z` at a distance of at most
`m/2` sides of the cubes of `𝗋_n` from the complement of `X`, `m + 3 ≤ 2k`.  The path from `z` to a
new bond crosses the layers between the two and a collar in the last domain of the restriction
(`Label.le_siteDist_of_shell`). -/
private theorem shell_distance (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L) {k m : ℕ}
    (hkm : m + 3 ≤ 2 * k) {z : Site C.size}
    (hz : ∃ y ∉ (C.pi n ℓ.ord_le).unionSites X, 2 * dinf z y ≤ m * width + 2) :
    (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).toDomSeq.sc z ≤
      (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X \
        ℓ.componentInterior X k)).toDomSeq.sc z ∧
    ∀ i (hi : i ≤ C.k) (y : Site (C.cellNum i)), ∀ u ∈ (C.pi n ℓ.ord_le).unionSites X \
        ((C.pi n ℓ.ord_le).unionSites X \ ℓ.componentInterior X k),
      dinf u ((C.cells i hi).centre y) ≤ 4 * (C.L ^ 𝔟.eMc * C.L ^ n) + C.L ^ n →
      (C.M : ℝ) * C.R n / 4 + 27 * (C.L : ℝ) ^ 𝔟.eMc / 2 *
          ((n - (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X \
            ℓ.componentInterior X k)).toDomSeq.sc z - 1 : ℕ) : ℝ) ≤
        (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X \
          ℓ.componentInterior X k)).siteDist
        (SmallFieldBlocks.bc (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le
          ((C.pi n ℓ.ord_le).unionSites X \ ℓ.componentInterior X k)).toDomSeq z)
        ((C.cells i hi).centre y) := by
  let W := (C.pi n ℓ.ord_le).unionSites X
  let D := 𝔟.toCubeTestParams.freeSeq n ℓ.ord_le W
  let S := 𝔟.toCubeTestParams.freeSeq n ℓ.ord_le (W \ ℓ.componentInterior X k)
  have hm : 32 * (C.L ^ 𝔟.eMc * C.L ^ n) ≤ width := by
    rw [← mul_assoc]
    refine le_trans ?_ (C.two_mul_pow_mul_pow_le_M_mul_R_mul_pow
      (show 𝔟.eMc + 1 < C.eM from 𝔟.eMc_add_two_le) n n)
    rw [pow_succ', ← mul_assoc 2]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have hkw : m * width + 3 * width ≤ 2 * (k * width) := by
    rw [← add_mul, ← mul_assoc 2]
    exact Nat.mul_le_mul_right _ hkm
  have hdI := distGE_componentInterior (ℓ := ℓ) X k
  have mem (u) (hu : u ∈ W \ (W \ ℓ.componentInterior X k)) : u ∈ ℓ.componentInterior X k :=
    by_contra fun h ↦ (mem_sdiff.1 hu).2 (mem_sdiff.2 ⟨(mem_sdiff.1 hu).1, h⟩)
  have hLn := pow_pos C.L_pos n
  have hMn := Nat.le_mul_of_pos_left (C.L ^ n) (pow_pos C.L_pos 𝔟.eMc)
  constructor
  · obtain ⟨w, hw, hzw⟩ := hz
    have hz : z ∈ D.Ω (D.toDomSeq.sc z) := (D.toDomSeq.mem_iff _ _).2 le_rfl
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
    have := hdI u (mem u hu) w (mem_compl.2 hw)
    have := dinf_triangle u v w
    omega
  intro i hi y u hu hy
  have key := le_siteDist_of_shell (ℓ := ℓ) (X := X) (D := S) (z := z) (m := m)
    (u := (C.cells i hi).centre y) hL minimalSeq_Ω_succ (fun v hv h₁ h₂ ↦ ?_) hz fun w hw ↦ ?_
  · refine le_trans (add_le_add le_rfl ?_) key
    have hl : (2 : ℝ) ≤ C.L := by exact_mod_cast (by omega : 2 ≤ C.L)
    have hinv : (C.L : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos hl
    push_cast
    have h₀ : 0 ≤ 27 * (C.L : ℝ) ^ 𝔟.eMc * ((n - S.toDomSeq.sc z - 1 : ℕ) : ℝ) := by positivity
    nlinarith
  · -- the collar lies in the last domain of the restriction
    obtain ⟨w, hw, hvw⟩ := h₂
    have h := minimalDepth_le_four_mul (S := C.toScales) (by omega) 𝔟.M₁_le n
    rw [mul_assoc 4] at h
    rw [add_mul, one_mul, mul_assoc 2] at hvw
    rw [minimalSeq_Ω_of_le le_rfl]
    refine subset_minimalDomain_of_distGE_sdiff (X := W) (singleton_subset_iff.2 ?_) ?_
      (mem_singleton_self _)
    · refine mem_minimalDomain_of_distGE (Nat.add_le_add 𝔟.heMc ℓ.ord_le) fun x hx v' hv' ↦ ?_
      obtain rfl := mem_singleton.1 hv'
      have := h₁ x (mem_compl.1 hx)
      rw [add_mul, one_mul, mul_assoc 2] at this
      rw [dinf_comm]
      omega
    · intro x hx v' hv'
      obtain rfl := mem_singleton.1 hv'
      have := hdI x (mem x hx) w (mem_compl.2 hw)
      have := dinf_triangle x v' w
      omega
  · have := hdI u (mem u hu) w (mem_compl.2 hw)
    have := dinf_triangle u ((C.cells i hi).centre y) w
    rw [add_mul, one_mul]
    omega

variable [CompactSpace G.carrier] {r : ℝ}

/-- **Two minimisers near the complement of `X`, in one layer** (Core, `lem:wilson-tail`(5) and
`prop:lumped-real`, "The local part", (5)).  Let `D` be the sequence `{Ω_i(X)}` of
`def:minimal-sequence`, and `B` a sequence with `Ω_i(B) ⊂ Ω_i(D)` which contains the domains of `D`
outside `X^{∼-k}`, with a support `W₁` which contains `X \ X^{∼-k}`, such as `X` or `X ∩ W⁺`.  Let
`V`, `V'` be data which are regular with `2a_⋆` on `W₁` for `B` and on `X` for `D`, and which agree
on the bonds of `B` within `X` with no end in `X^{∼-k}`; and let `U`, `U'` be their minimal
configurations in the axial gauge on `W₁` and on `X`.  Let `w` be a weight with values in `[0, 1]` which vanishes
unless the corners of the plaquette are in `X` and at a distance of at most `m/2` sides `M R_n a_n`
from the complement of `X` (one step more is allowed), `m + 3 ≤ 2k`.  Then the weighted actions of
`U` and `U'` over the plaquettes based in the layer `l` of `D` differ by at most

`A a_⋆² ∑_x (a₀/a_{j(x)})⁴ e^{-½δ₂(¼MR_n + ½ 27M_c(n - l - 2))}`,

as the path to the bonds where the averages differ crosses the layers between `l` and `n`.  The
constants depend only on those of the minimisers, and `A` also on those of their comparison. -/
theorem exists_norm_shell_layer_sub_le [NeZero N] (hr : G.IsLogRadius r) (hG : G.LieInput)
    {L : ℕ} (K : MinimiserConstants G r L) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ Q : LocalisedBackgroundConstants, ∃ A : ℝ, 0 ≤ A ∧
    ∀ {C : CubeSystem} (𝔟 : BoundaryParams C G) {Kd : BackgroundFieldNumbers},
      K.IsMinimalOrbit hr hG → K.TwoMinimisersComparison hr hG 𝔟.eMc Kd Q →
    ∀ {aStar : ℝ}, K.IsWilsonTailNumbers Q Kd C 𝔟.eMc 𝔟.M₁ Cs cs aStar 0 →
    ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx},
      ℓ.IsSmallOld P X →
    ∀ {k m : ℕ}, m + 3 ≤ 2 * k →
    ∀ {B : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27},
      (∀ i, B.Ω i ⊆ (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).Ω i) →
      (∀ i ≤ n, (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).Ω i \
        ℓ.componentInterior X k ⊆ B.Ω i) →
    ∀ {W₁ : Finset (Site C.size)},
      (∀ heM₁ : K.eM₁ ≤ C.mT + C.k, ∃ Y : B.Support K.eM₁ heM₁ K.R₂, Y.sites = W₁) →
      (C.pi n ℓ.ord_le).unionSites X \ ℓ.componentInterior X k ⊆ W₁ →
    ∀ {V V' : Data G C.toScales},
      (∀ i (hi : i ≤ C.k), ∀ c ∈ B.layerBonds i hi,
        c ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X) →
        c ∉ C.bondsMeeting i hi (ℓ.componentInterior X k) → V' i c.1 c.2 = V i c.1 c.2) →
      IsRegularData hr B W₁ V (2 * aStar) →
      IsRegularData hr (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X))
        ((C.pi n ℓ.ord_le).unionSites X) V' (2 * aStar) →
    ∀ {U U' : GField G C.size} {t t' : RetainedGauge.TransportRule},
      IsMinimal hr B W₁ hG K.a₀v V (restrict W₁ U) →
      IsMinimal hr (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X))
        ((C.pi n ℓ.ord_le).unionSites X) hG K.a₀v V'
        (restrict ((C.pi n ℓ.ord_le).unionSites X) U') →
      B.IsAxialGaugeOn W₁ (TransportRule.ofRetained C.toScales hr hG t) hr V (restrict W₁ U) →
      (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).IsAxialGaugeOn
        ((C.pi n ℓ.ord_le).unionSites X) (TransportRule.ofRetained C.toScales hr hG t') hr
        V' (restrict ((C.pi n ℓ.ord_le).unionSites X) U') →
    ∀ {w : Site C.size × Fin 4 × Fin 4 → ℝ} {T : Finset (Site C.size)}, (∀ p, 0 ≤ w p) →
      (∀ p, w p ≤ 1) →
      (∀ p, p.2.1 < p.2.2 → w p ≠ 0 → p.1 ∈ T ∧ ∀ z ∈ plaqCorners p.1 p.2.1 p.2.2,
        z ∈ (C.pi n ℓ.ord_le).unionSites X ∧ ∃ y ∉ (C.pi n ℓ.ord_le).unionSites X,
          2 * dinf z y ≤ m * (C.M * C.R n * C.L ^ n) + 2) →
    ∀ (j : Site C.size → ℕ), (∀ x ∈ (C.pi n ℓ.ord_le).unionSites X,
      j x ≤ (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le
        ((C.pi n ℓ.ord_le).unionSites X)).toDomSeq.sc x) →
    ∀ l : ℕ,
      ‖plaquetteAction (fun p ↦ if (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le
          ((C.pi n ℓ.ord_le).unionSites X)).toDomSeq.sc p.1 = l then w p else 0) U.toConfig -
        plaquetteAction (fun p ↦ if (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le
          ((C.pi n ℓ.ord_le).unionSites X)).toDomSeq.sc p.1 = l then w p else 0) U'.toConfig‖ ≤
        A * aStar ^ 2 * (∑ x ∈ T.filter (fun x ↦ (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le
            ((C.pi n ℓ.ord_le).unionSites X)).toDomSeq.sc x = l),
              (C.spacing 0 / C.spacing (j x)) ^ 4) *
          Real.exp (-(Q.δ₂ / 2 * ((C.M : ℝ) * C.R n / 4 +
            27 * (C.L : ℝ) ^ 𝔟.eMc / 2 * ((n - l - 2 : ℕ) : ℝ)))) := by
  classical
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_abs_action_sub_le_of_restrict hr hG
  refine ⟨Cs, hCs, cs, hcs, fun Q ↦ ?_⟩
  obtain ⟨A, hA, hbr⟩ := exists_wilsonBracket_le K Q
  refine ⟨A * (L : ℝ) ^ 4, by positivity, ?_⟩
  intro C 𝔟 Kd hK hcomp a hnum n ℓ P X hX k m hkm B hBD hZB W₁ hYB hZW₁ V V'
    hlabel hV hV' U U' t t' hU hU' hax hax' w T hw₀ hw₁ hw j hj l
  obtain rfl := hnum.L_eq
  let W₀ := (C.pi n ℓ.ord_le).unionSites X
  let I₀ := ℓ.componentInterior X k
  let Z₀ := W₀ \ I₀
  let τ := 𝔟.toCubeTestParams
  let D := τ.freeSeq n ℓ.ord_le W₀
  let S := τ.freeSeq n ℓ.ord_le Z₀
  have hZ : Z₀ ⊆ W₀ := sdiff_subset
  have hZI : Disjoint Z₀ I₀ := disjoint_left.2 fun _ h ↦ (mem_sdiff.1 h).2
  have hu : (C.pi n ℓ.ord_le).IsUnion Z₀ :=
    (hX.isUnion_r.sdiff ((C.r n ℓ.ord_le).isUnion_shrinkSites _ k)).of_dvd
      (C.pi_side_dvd_r ℓ.ord_le)
  have hwid := C.one_le_M_mul_R_mul_pow n
  have hkw : m * (C.M * C.R n * C.L ^ n) + 3 * (C.M * C.R n * C.L ^ n) ≤
      2 * (k * (C.M * C.R n * C.L ^ n)) := by
    rw [← add_mul, ← mul_assoc 2]
    exact Nat.mul_le_mul_right _ hkm
  have hD (i) : S.Ω i ⊆ D.Ω i := minimalSeq_Ω_mono hZ i
  have hB (i) : S.Ω i ⊆ B.Ω i := fun x hx ↦ by
    have hi := S.le_of_mem_Ω minimalSeq_Ω_succ hx
    rcases Nat.eq_zero_or_pos i with rfl | hi₀
    · simp [B.Ω_zero]
    refine hZB i hi (mem_sdiff.2 ⟨hD i hx, disjoint_left.1 hZI ?_⟩)
    rw [minimalSeq_Ω_of_le hi] at hx
    exact minimalDomain_subset hi₀ hx
  have hcut (u) (hu : u ∈ W₀ \ Z₀) (y) (hy : y ∉ W₀) : C.M * C.R n * C.L ^ n < dinf u y := by
    have h : u ∈ I₀ := by_contra fun ho ↦
      (mem_sdiff.1 hu).2 (mem_sdiff.2 ⟨(mem_sdiff.1 hu).1, ho⟩)
    have := distGE_componentInterior (ℓ := ℓ) X k u h y (mem_compl.2 hy)
    omega
  have hnew {i : ℕ} {hi : i ≤ C.k} {c : Fin 4 × Site (C.cellNum i)}
      (hc : c ∈ S.layerBonds i hi) (ho : c ∉ D.layerBonds i hi) :=
    top_of_notMem_layerBonds_of_cut (ℓ := ℓ) (X := X) hZ hcut
      hnum.le_L hnum.eMc_le_eM₂ 𝔟.M₁_le hc ho
  -- On the inherited bonds, both data are read without a further continuation.
  have hcB {i : ℕ} {hi : i ≤ C.k} {c : Fin 4 × Site (C.cellNum i)}
      (hc : c ∈ S.layerBonds i hi) (hcD : c ∈ D.layerBonds i hi) : c ∈ B.layerBonds i hi := by
    obtain ⟨-, hl, hr⟩ := D.mem_layerBonds.1 hcD
    exact B.mem_layerBonds.2 ⟨(S.mem_layerBonds.1 hc).1.imp (@hB i _) (@hB i _),
      fun h ↦ hl (hBD _ h), fun h ↦ hr (hBD _ h)⟩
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
  let Y := τ.freeSeqSupport (heM₁ := he) K.R₂_pos hnum.M₁_pos hMc hnum.eMc_le_eM₂
    (CubeGrid.isUnion_unionSites X)
  obtain ⟨YB, rfl⟩ := hYB he
  let R := τ.freeSeqSupport (heM₁ := he) K.R₂_pos hnum.M₁_pos hMc hnum.eMc_le_eM₂ hu
  let Pl := univ.filter fun p : Site C.size × Fin 4 × Fin 4 ↦ p.2.1 < p.2.2 ∧ w p ≠ 0
  have hp (p) (h : p ∈ Pl) := hw p (mem_filter.1 h).2.1 (mem_filter.1 h).2.2
  have hPl : Pl ⊆ plaquettesIn Z₀ := fun p h ↦ mem_plaquettesIn.2
    ⟨(mem_filter.1 h).2.1, fun z hz ↦ by
      obtain ⟨hzW, y, hy, hzy⟩ := (hp p h).2 z hz
      refine mem_sdiff.2 ⟨hzW, fun hzI ↦ ?_⟩
      have := distGE_componentInterior (ℓ := ℓ) X k z hzI y (mem_compl.2 hy)
      omega⟩
  have hd (p) (h : p ∈ Pl) (z) (hz : z ∈ plaqCorners p.1 p.2.1 p.2.2) :=
    shell_distance (ℓ := ℓ) (X := X) 𝔟 hnum.le_L hkm ((hp p h).2 z hz).2
  let wl := fun p : Site C.size × Fin 4 × Fin 4 ↦ if D.toDomSeq.sc p.1 = l then w p else 0
  have hwl (p) (h : p ∈ Pl.filter fun p ↦ D.toDomSeq.sc p.1 = l) : wl p = w p :=
    ite_eq_left (mem_filter.1 h).2
  change ‖plaquetteAction wl U.toConfig - plaquetteAction wl U'.toConfig‖ ≤ _
  have hle := H hK hcomp hnum.Cs_le hnum.aStar_nonneg hnum.two_mul_le_a₁v
    hnum.two_mul_B₃_mul_le hnum.operationClass le_rfl hnum.le_aCirc hnum.le_radius
    R YB Y (fits S) le_rfl le_rfl (fits B) (fits D) hB hD hZW₁ hZ
    hV hV' hU hU' hax hax' (fun i hi c hc hz ↦ ?_)
    ((filter_subset (fun p ↦ D.toDomSeq.sc p.1 = l) Pl).trans hPl) (w := wl) (w₀ := 1)
    (fun p h ↦ (hw₀ p).trans_eq (hwl p h).symm) (fun p h ↦ (hwl p h).trans_le (hw₁ p))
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
        T.filter fun x ↦ D.toDomSeq.sc x = l := by
      intro x hx
      obtain ⟨p, h, rfl⟩ := mem_image.1 hx
      obtain ⟨h, hl⟩ := mem_filter.1 h
      exact mem_filter.2 ⟨(hp p h).1, hl⟩
    have hact := norm_inv_sq_mul_plaquetteAction_sub_le 1 hle
    have hbound := hbr (m := C.M) (R := C.R n) hnum.aStar_nonneg le_rfl (by positivity)
      (mul_le_mul_of_nonneg_right (sum_spacing_pred_le (C := C) j hsub) (Real.exp_pos
        (-(Q.δ₂ / 2 * (27 * (C.L : ℝ) ^ 𝔟.eMc / 2 * ((n - l - 2 : ℕ) : ℝ))))).le) 1
    simp only [one_pow, inv_one, Complex.ofReal_one, one_mul, mul_one, add_zero] at hbound hact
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
    have hsub : Z₀ ∩ D.Ω n ⊆ B.Ω n := fun x hx ↦ hZB n le_rfl
      (mem_sdiff.2 ⟨(mem_inter.1 hx).2, (mem_sdiff.1 (mem_inter.1 hx).1).2⟩)
    have hBt : B.Ω (n + 1) = ∅ := subset_empty.1 ((hBD _).trans_eq minimalSeq_Ω_succ)
    refine DomainSeq.exists_isLayerReference_of_top hr hBt minimalSeq_Ω_succ
      hcells.inter_minimalSeq_Ω hsub inter_subset_right (fun c h ↦ ?_) hin.le hct
    refine heq ?_ (Scales.bondsWithin_mono inter_subset_left h)
    rw [DomainSeq.mem_layerBonds, hBt]
    exact ⟨Or.inl (Scales.mem_bondsWithin.1 (Scales.bondsWithin_mono hsub h)).1, by simp⟩
  · replace h := (mem_filter.1 h).1
    have hx := ((hp p h).2 _ (mem_plaqCorners_self ..)).1
    exact (Nat.sub_le_iff_le_add.2 ((hj _ hx).trans
      (D.sc_le_plaqMinLayer_add_one (p := p) (mem_filter.1 h).2.1.ne))).trans
        ((D.plaqMinLayer_le_sc hz).trans (hd p h z hz).1)
  · by_cases hcD : c ∈ D.layerBonds i hi
    · obtain ⟨hx, hy'⟩ := Scales.mem_bondsWithin.1 (Scales.bondsWithin_mono hZ hZc)
      have hb := hcB hc hcD
      have bD := Y.containsLayerBlocks (fits D).two_mul_L_le (fits D).two_le_R₂_mul
      have bB := YB.containsLayerBlocks (fits B).two_mul_L_le (fits B).two_le_R₂_mul
      have heD := (bD.averages_eqOnLayers_of_restrict_mem hU'.1.2).layer i hi c hcD hx hy'
      obtain ⟨hxB, hyB⟩ := Scales.mem_bondsWithin.1 (Scales.bondsWithin_mono hZW₁ hZc)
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

/-- **Two minimisers near the complement of `X`, uniformly in the scale** (Core,
`lem:wilson-tail`(5) and `prop:lumped-real`, "The local part", (5)): in the setting of
`exists_norm_shell_layer_sub_le`, for a weight `w` with values in `[0, 1]` which vanishes unless the
corners of the plaquette are in `X` and at a distance of at most `m/2` sides `M R_n a_n` from the
complement of `X`, `m + 3 ≤ 2k`,

`g⁻² |A(w, U) - A(w, U')| ≤ A g⁻² (L M R_n)⁴ a_⋆² e^{-δ₂ M R_n / 8}`.

The constants `C_s`, `c_s` depend only on `G`, `r_G`, `L` and the numbers `K` of `thm:minimiser`,
and `A` also on the constants `Q` of `lem:two-minimisers`; none depends on `n`, on the depths
`k`, `m`, on the weight or on `X`.  The condition `32 log L ≤ 27 δ₂ M_c` is that of
`def:minimal-sequence`: the decay across the layers beats the growth `L⁴` of the count from one
layer to the next. -/
theorem exists_norm_shell_sub_le [NeZero N] (hr : G.IsLogRadius r) (hG : G.LieInput)
    {L : ℕ} (K : MinimiserConstants G r L) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ Q : LocalisedBackgroundConstants, ∃ A : ℝ, 0 ≤ A ∧
    ∀ {C : CubeSystem} (𝔟 : BoundaryParams C G) {Kd : BackgroundFieldNumbers},
      K.IsMinimalOrbit hr hG → K.TwoMinimisersComparison hr hG 𝔟.eMc Kd Q →
    ∀ {aStar : ℝ}, K.IsWilsonTailNumbers Q Kd C 𝔟.eMc 𝔟.M₁ Cs cs aStar 0 →
      32 * Real.log C.L ≤ 27 * Q.δ₂ * (C.L : ℝ) ^ 𝔟.eMc →
    ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx},
      ℓ.IsSmallOld P X →
    ∀ {k m : ℕ}, m + 3 ≤ 2 * k →
    ∀ {B : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27},
      (∀ i, B.Ω i ⊆ (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).Ω i) →
      (∀ i ≤ n, (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).Ω i \
        ℓ.componentInterior X k ⊆ B.Ω i) →
    ∀ {W₁ : Finset (Site C.size)},
      (∀ heM₁ : K.eM₁ ≤ C.mT + C.k, ∃ Y : B.Support K.eM₁ heM₁ K.R₂, Y.sites = W₁) →
      (C.pi n ℓ.ord_le).unionSites X \ ℓ.componentInterior X k ⊆ W₁ →
    ∀ {V V' : Data G C.toScales},
      (∀ i (hi : i ≤ C.k), ∀ c ∈ B.layerBonds i hi,
        c ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X) →
        c ∉ C.bondsMeeting i hi (ℓ.componentInterior X k) → V' i c.1 c.2 = V i c.1 c.2) →
      IsRegularData hr B W₁ V (2 * aStar) →
      IsRegularData hr (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X))
        ((C.pi n ℓ.ord_le).unionSites X) V' (2 * aStar) →
    ∀ {U U' : GField G C.size} {t t' : RetainedGauge.TransportRule},
      IsMinimal hr B W₁ hG K.a₀v V (restrict W₁ U) →
      IsMinimal hr (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X))
        ((C.pi n ℓ.ord_le).unionSites X) hG K.a₀v V'
        (restrict ((C.pi n ℓ.ord_le).unionSites X) U') →
      B.IsAxialGaugeOn W₁ (TransportRule.ofRetained C.toScales hr hG t) hr V (restrict W₁ U) →
      (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).IsAxialGaugeOn
        ((C.pi n ℓ.ord_le).unionSites X) (TransportRule.ofRetained C.toScales hr hG t') hr
        V' (restrict ((C.pi n ℓ.ord_le).unionSites X) U') →
    ∀ {w : Site C.size × Fin 4 × Fin 4 → ℝ}, (∀ p, 0 ≤ w p) → (∀ p, w p ≤ 1) →
      (∀ p, p.2.1 < p.2.2 → w p ≠ 0 → ∀ z ∈ plaqCorners p.1 p.2.1 p.2.2,
        z ∈ (C.pi n ℓ.ord_le).unionSites X ∧ ∃ y ∉ (C.pi n ℓ.ord_le).unionSites X,
          2 * dinf z y ≤ m * (C.M * C.R n * C.L ^ n) + 2) →
    ∀ g : ℝ,
      ‖((g ^ 2)⁻¹ : ℝ) * (plaquetteAction w U.toConfig - plaquetteAction w U'.toConfig)‖ ≤
        A * (g ^ 2)⁻¹ * (C.L * C.M * C.R n) ^ 4 * aStar ^ 2 *
          Real.exp (-(Q.δ₂ * C.M * C.R n / 8)) := by
  classical
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_norm_shell_layer_sub_le hr hG K
  refine ⟨Cs, hCs, cs, hcs, fun Q ↦ ?_⟩
  obtain ⟨A, hA, H⟩ := H Q
  refine ⟨A * ((L : ℝ) ^ 8 * 100 ^ 4), by positivity, ?_⟩
  intro C 𝔟 Kd hK hcomp a hnum hδL n ℓ P X hX k m hkm B hBD hZB W₁ hYB hZW₁ V V' hlabel hV hV' U
    U' t t' hU hU' hax hax' w hw₀ hw₁ hw g
  obtain rfl := hnum.L_eq
  let σ := (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).toDomSeq.sc
  have hσ (x) : σ x ≤ n :=
    DomainSeq.le_of_mem_Ω minimalSeq_Ω_succ ((DomainSeq.toDomSeq _).mem_iff _ _ |>.2 le_rfl)
  have hle := norm_plaquetteAction_sub_le_of_layers hσ σ
    (H 𝔟 hK hcomp hnum hX hkm hBD hZB hYB hZW₁ hlabel hV hV' hU hU' hax hax' hw₀ hw₁
      (fun p hp h ↦ ⟨(hw p hp h _ (mem_plaqCorners_self ..)).1, hw p hp h⟩) σ fun _ _ ↦ le_rfl)
  have key := hX.sum_layer_decay_le Subset.rfl hδL σ
  rw [norm_mul, Complex.norm_of_nonneg (by positivity)]
  calc _ ≤ (g ^ 2)⁻¹ * (A * a ^ 2 * (C.L ^ 8 * (100 * (C.L * C.M * C.R n)) ^ 4) *
        Real.exp (-(Q.δ₂ * (C.M * C.R n) / 8))) := by
        refine mul_le_mul_of_nonneg_left (hle.trans ?_) (by positivity)
        gcongr
    _ = _ := by rw [← mul_assoc Q.δ₂]; ring

end MinimiserConstants

end CoreLean.WilsonLoop
