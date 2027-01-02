module

public import CoreLean.WilsonLoop.Core.TwoRunCurlPairing
public import CoreLean.WilsonLoop.Core.TwoRunFlatGauge
public import CoreLean.WilsonLoop.Core.TwoRunValuePairing
import CoreLean.WilsonLoop.Core.ParameterLineariseTranspose
import CoreLean.WilsonLoop.Core.SourceNormSite
import CoreLean.WilsonLoop.Core.TwoRunFieldA
import CoreLean.WilsonLoop.Core.TwoRunLiftPairing
import CoreLean.WilsonLoop.Core.TwoRunNeighbouringFields
import CoreLean.WilsonLoop.Core.TwoRunResidualData
import CoreLean.WilsonLoop.Core.TwoRunScalarPairing

/-!
# The currents of two runs paired with a lift from one row

## Main statements

* `IsFlatGauge.isTensorFormNear_zero` represents the zero form in a flat gauge by the zero
  tensor and the zero remainder.
* `exists_weightedNormB_lift_single_le` bounds the weighted response of run B to a datum
  at one row, with the weight centred at its initial block.
* `exists_pair_current_sub_le` bounds the difference of the pairings defining `μ₂`
  on this datum by `C εₙ γ aₙ ‖Z‖`.

## Implementation notes

Compare the currents first against a fine field and its average. The three entries of the
coarse source are exactly the images of the fine entries. This leaves the difference of
the lifts paired with the coarse current.

## References

Supplement `def:two-run-step`, `eq:divergence-source-map`, `prop:two-run-gradients`,
`eq:gradient-representation`, `eq:two-run-gradient-triple`.
-/

public section

namespace CoreLean.WilsonLoop.TwoRunStep

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages WalkLocal
  WalkFamilies PairConcrete ConcretePairing SequenceOperators
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- In a flat gauge the zero form has the representation of Supplement `eq:tensor-form`
with zero tensor and zero remainder on every smaller ball, for flatness bound one. -/
theorem IsFlatGauge.isTensorFormNear_zero {T : TwoRunStep hG ν}
    {x₀ : Site (SequenceAverages.N0 T.A)} {R R' δ B η : ℝ}
    {u : Site (SequenceAverages.N0 T.shift.fine) → Matˣ}
    (h : T.IsFlatGauge x₀ R δ u) (hR : R' ≤ R) (hδ : δ ≤ 1) (hB : 0 ≤ B) (hη : 0 ≤ η) :
    T.IsTensorFormNear 0 (u ∘ T.fineBase) 0 0 x₀ R' 1 B η where
  mem x := h.mem (T.fineBase x)
  flat ρ x hx := by
    obtain ⟨hmem, hle⟩ := h.coarse ρ x (hx.trans hR)
    exact ⟨hmem, hle.trans (mul_le_mul_of_nonneg_right hδ
      (div_nonneg (a0_pos _).le T.spacing_pos.le))⟩
  tensor_mem _ _ _ := (G.lieCSubmodule hG).zero_mem
  tensor_le _ _ _ := by simpa using mul_nonneg hB (a0_pos T.A).le
  value_mem _ _ _ := (G.lieCSubmodule hG).zero_mem
  value_le _ _ _ := by simpa using mul_nonneg hB hη
  eq _ x _ := by
    have h₀ : Ds1 (aC T.A) 1 0 x = (0 : Mat) := congrFun (map_zero (Ds1L (aC T.A) 1)) x
    exact (BlockAverageTransports.Ad_zero _).trans (h₀.symm.trans (add_zero _).symm)

variable (hG ν) in
/-- The weighted norm of the lift in run B of an arbitrary matrix at one row, by (T1)
at `β₀` in Supplement `prop:two-run-gradients`. The weight grows from the initial block. -/
theorem exists_weightedNormB_lift_single_le :
    ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
      (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ),
      T.IsParameter Yc σ s →
      ∀ [DecidableEq (retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ))]
        (row : retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ)) (Z : Mat),
        T.weightedNormB (layerInitialCenter row.val) (retainedTripleSetLift (S := T.shift.fine) hG
          (T.zB Yc σ) (T.opsB Yc σ s) (Pi.single row Z)) ≤ C * (T.spacing * ‖Z‖) := by
  refine ⟨|ν.Bs| * √N, by positivity, ?_⟩
  intro T Yc σ s hs _ row Z
  have hw := retainedLinearisingLocalWeight ν.θ ν.θ_pos.le (layerInitialCenter row.val)
  have hπ := retainedTripleSetLayerNorm_pi_le (S := T.shift.fine) hG (T.zB Yc σ) _
    hw.1 (Pi.single row Z)
  have hrow := retainedTripleSetLayerNorm_single_le (T.zB Yc σ) ν.θ row Z
  have hac : row.val.ac = T.spacing := (T.isFullB.ac_eq _).trans (T.A.sp_shift T.n)
  rw [hac] at hrow
  have hop := (T.tripleB Yc σ s hs ν.β₀ (Or.inr rfl)).bounds
  refine (hop.lift _ hw (piFun hG _ (Pi.single row Z)) (fun _ ↦ proj_mem hG _)).1.trans ?_
  rw [mul_assoc |ν.Bs|]
  exact mul_le_mul (le_abs_self _) (hπ.trans (mul_le_mul_of_nonneg_left hrow
    (Real.sqrt_nonneg _))) (retainedTripleSetLayerNorm_nonneg _ _ (fun y ↦ (hw.1 y).le) _)
    (abs_nonneg _)

variable (hG ν) in
/-- The zero defect of the value entry of the current has tensor form on the balls
used for the value pairing in Supplement `prop:two-run-gradients`. -/
private theorem exists_tensorFormNear_zero (hGc : IsClosed G.mats) :
    ∃ c > 0, ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ x₀, (∃ p ∈ T.zB Yc σ, dist (T.A.ef x₀) p ≤ T.spacing) →
        ∃ v Υ q, T.IsTensorFormNear 0 v Υ q x₀ (7 / 4 * T.spacing) 1 T.γ (a0 T.A / T.spacing) := by
  obtain ⟨c, hc, C, hC, H⟩ := exists_isFlatGauge hG ν hGc
  refine ⟨min c (1 / (C + 1)), by positivity, ?_⟩
  rintro T hT Yc σ s hs x₀ ⟨p, hp, hd⟩
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp hT
  have ht := T.spacing_pos
  obtain ⟨u, hu⟩ := H T h₁ Yc σ s hs x₀ ⟨p, hp, by linarith⟩
  have hδ : C * T.α ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at h₂
    linarith [T.α_nonneg]
  exact ⟨_, _, _, hu.isTensorFormNear_zero (by linarith) hδ T.γ_nonneg
    (div_nonneg (a0_pos _).le ht.le)⟩

variable (hG ν) in
/-- All three entries of the projected source in Supplement `eq:divergence-source-map`
are bounded in their respective units within `4a₀` of the fine support. -/
private theorem exists_source_bounds_near_zB :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ μ μ' x, (∃ p ∈ T.zB Yc σ, dist (T.A.ef x) p ≤ 4 * a0 T.A) →
        T.spacing ^ 2 * ‖T.quadA.K μ μ' x‖ ≤ C * T.γ ∧
        T.spacing ^ 2 * ‖T.quadA.ψ x‖ ≤ C * T.γ ∧
        T.spacing ^ 3 * ‖T.quadA.p μ x‖ ≤ C * T.γ := by
  obtain ⟨c, hc, C, hC, H⟩ := exists_sourceNorm_sourceMap_le_on hG ν
  refine ⟨c, hc, C, hC, ?_⟩
  intro T hT Yc σ s hs
  let YA := {x | ∃ p ∈ T.zB Yc σ, dist x p ≤ 4 * a0 T.A}
  have hsrc : retainedTripleSetSourceNorm (S := T.A) YA T.quadA.U (fun _ ↦ 1) ν.β
      (T.quadA.K, T.quadA.ψ, T.quadA.p) ≤ C * T.γ := by
    refine (H T hT (T.quadB.K, T.quadB.ψ, T.quadB.p) YA T.Y subset_rfl ?_).trans
      (mul_le_mul_of_nonneg_left T.source_le hC)
    -- The source map reads a further five layer spacings around the coarse sites.
    rintro x z ⟨p, hp, hx⟩ hz
    exact hs.fine_mem_of_dist_zB hp ((dist_triangle _ (T.A.ef x) _).trans (by
      linarith only [hx, hz, T.thirteen_mul_a0_le_spacing, T.spacing_pos]))
  intro μ μ' x hx
  obtain ⟨hK, hψ, hp⟩ := norm_le_sourceNorm (β := ν.β) T.vectorBlockSpacing_A YA
    T.quadA.U T.quadA.K T.quadA.ψ T.quadA.p (x := x) hx
  exact ⟨(hK μ μ').trans hsrc, hψ.trans hsrc, (hp μ).trans hsrc⟩

variable (hG ν) in
/-- Compare the two currents against a supported field and its average
(Supplement `prop:two-run-gradients`, the three terms for `μ₂`). -/
private theorem exists_pair_fieldMap_current_sub_le (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ (y₀ : Bp T.shift.fine), ∀ w ∈ retainedTripleFineSpace (S := T.shift.fine) hG (T.zB Yc σ),
        ‖pairForm1 (aC T.shift.fine) w T.quadB.J -
          pairForm1 (aC T.A) (T.shift.fieldMap T.quadB.U w) T.quadA.J‖ ≤
          C * T.ε * T.γ * T.weightedNormB y₀ w := by
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ := exists_pair_curl_sub_le hG ν
  obtain ⟨c₂, hc₂, C₂, hC₂, H₂⟩ := exists_pair_scalar_sub_le hG ν hGc
  obtain ⟨c₃, hc₃, C₃, hC₃, H₃⟩ := exists_pair_value_sub_le hG ν hGc
  obtain ⟨c₄, hc₄, H₄⟩ := exists_tensorFormNear_zero hG ν hGc
  refine ⟨min (min c₁ c₂) (min c₃ c₄), by positivity, C₁ + C₂ + C₃, by positivity, ?_⟩
  intro T hT Yc σ s hs y₀ w hw
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ : (_ ∧ _) ∧ _ ∧ _ := by simpa only [le_min_iff] using hT
  have hsite (z : Site (SequenceAverages.N0 T.shift.fine))
      (hz : ∃ p ∈ T.zB Yc σ, dist (T.shift.fine.ef z) p ≤ 8 * a0 T.A) :
      (∀ μ μ', T.spacing ^ 2 * ‖T.quadB.K μ μ' z‖ ≤ T.γ) ∧
        T.spacing ^ 2 * ‖T.quadB.ψ z‖ ≤ T.γ := by
    obtain ⟨p, hp, hd⟩ := hz
    have hY := hs.fine_mem_of_dist_zB hp
      (hd.trans (by linarith only [T.thirteen_mul_a0_le_spacing, T.spacing_pos]))
    obtain ⟨hK, hψ, -⟩ := norm_le_sourceNorm (β := ν.β₀) T.vectorBlockSpacing_B T.Y
      T.quadB.U T.quadB.K T.quadB.ψ T.quadB.p hY
    exact ⟨fun μ μ' ↦ (hK μ μ').trans T.source_le, hψ.trans T.source_le⟩
  have hγ := T.γ_nonneg
  have hcurl := H₁ T h₁ Yc σ s hs y₀ w hw T.quadB.K T.quadA.K hγ
    (fun μ μ' ↦ T.realB.K_skew μ' μ) (fun μ μ' ↦ T.realA.K_skew μ' μ)
    (fun μ μ' z hz ↦ (hsite z hz).1 μ μ') (by
      intro μ μ' x _
      rw [T.sourceMap_fst_eq_quadA_K, sub_self, norm_zero, mul_zero]
      exact mul_nonneg T.ε_pos.le hγ)
  have hscalar := H₂ T h₂ Yc σ s hs y₀ w hw T.quadB.ψ hγ (fun z hz ↦ (hsite z hz).2)
  have hvalue := H₃ T h₃ Yc σ s hs y₀ w hw T.quadB.p 0 hγ
    (fun μ z _ ↦ T.p_le μ z) (H₄ T h₄ Yc σ s hs)
  rw [sub_zero] at hvalue
  have hε := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left T.a0_div_spacing_le_ε hC₃) hγ) (T.weightedNormB_nonneg y₀ w)
  rw [T.quadB.J_eq, T.quadA.J_eq]
  simp only [map_add, add_mul]
  rw [add_sub_add_comm, add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add hcurl hscalar)) (hvalue.trans hε))

open scoped Classical in
variable (hG ν) in
/-- The difference of the pairings defining `μ₂` in Supplement `eq:gradient-representation`,
tested on a datum at one row as in the proof of `prop:two-run-gradients`. The datum of
run A is read via `rowsA`. The estimate holds for complex parameters and small `α`. -/
theorem exists_pair_current_sub_le (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ (row : retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ)) (Z : Mat),
        ‖pairForm1 (aC T.shift.fine) (retainedTripleSetLift (S := T.shift.fine) hG (T.zB Yc σ)
              (T.opsB Yc σ s) (Pi.single row Z)) T.quadB.J -
          pairForm1 (aC T.A) (retainedTripleSetLift (S := T.A) hG (T.zA Yc σ)
              (T.opsA Yc σ s) (T.rowsA Yc σ (Pi.single row Z))) T.quadA.J‖ ≤
          C * T.ε * T.γ * (T.spacing * ‖Z‖) := by
  classical
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ := exists_pair_fieldMap_current_sub_le hG ν hGc
  obtain ⟨c₂, hc₂, C₂, hC₂, H₂⟩ := exists_pair_lift_sub_le hG ν hGc
  obtain ⟨c₃, hc₃, C₃, hC₃, H₃⟩ := exists_source_bounds_near_zB hG ν
  obtain ⟨C₄, hC₄, H₄⟩ := exists_weightedNormB_lift_single_le hG ν
  refine ⟨min c₁ (min c₂ c₃), by positivity, C₁ * C₄ + C₂ * C₃, by positivity, ?_⟩
  intro T hT Yc σ s hs row Z
  obtain ⟨h₁, h₂, h₃⟩ : _ ∧ _ ∧ _ := by simpa only [le_min_iff] using hT
  let w := retainedTripleSetLift (S := T.shift.fine) hG (T.zB Yc σ) (T.opsB Yc σ s)
    (Pi.single row Z)
  have hw : w ∈ retainedTripleFineSpace (S := T.shift.fine) hG (T.zB Yc σ) :=
    ((T.opsB Yc σ s).H (piFun hG _ (Pi.single row Z))).property
  have hcurrent := (H₁ T h₁ Yc σ s hs (layerInitialCenter row.val) w hw).trans
    (mul_le_mul_of_nonneg_left (H₄ T Yc σ s hs row Z)
      (mul_nonneg (mul_nonneg hC₁ T.ε_pos.le) T.γ_nonneg))
  have hlift := H₂ T h₂ Yc σ s hs T.quadA.K T.quadA.ψ T.quadA.p
    (H₃ T h₃ Yc σ s hs) row Z
  rw [map_sub, LinearMap.sub_apply] at hlift
  rw [← sub_add_sub_cancel _ (pairForm1 (aC T.A) (T.shift.fieldMap T.quadB.U w) T.quadA.J)]
  exact (norm_add_le _ _).trans ((add_le_add hcurrent hlift).trans_eq (by ring))

end CoreLean.WilsonLoop.TwoRunStep
