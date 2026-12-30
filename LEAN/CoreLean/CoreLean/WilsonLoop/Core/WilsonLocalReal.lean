module

public import CoreLean.WilsonLoop.Core.BoxOldAction
public import CoreLean.WilsonLoop.Core.BoxShellWeight
public import CoreLean.WilsonLoop.Core.WilsonTailBox

/-!
# The local Wilson part at a real pair

"The local part" in the proof of `prop:lumped-real` (Core, `BALABAN_CORE.tex`): the local Wilson part `W^loc_X(U; f)` is at most `-A(g''⁻² χ_{W_h}, U_{h,1/2}(F))` up to the errors of the steps (1) to (6). The fields are the configurations `c^{(0)}`, `c^{(N)}` of the label,
the field `U_{h,1/2}(F)` of the old region, and the background `U^r_0` of the box.

* `Label.IsSmallOld.boxShellActionWeight_add_le`: step (3), `ζ + (1 - ζ_X) ≤ 1 - χ_{W_h}`.
* `Label.IsSmallOld.re_localWilsonPartInner_le`: the steps (1) to (6) joined, for the local part in which the change of the coupling is taken on the inner plaquettes (`Label.localWilsonPartInner`), the one of the estimate of the tail.
-/

@[expose] public section

open Finset

open scoped Classical

noncomputable section

namespace CoreLean.WilsonLoop.Label.IsSmallOld

open Blocks GaugeGroup

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- **The plaquettes based in `W_h` lie in `X`, and there `ζ = 0`, `ζ_X = 1`** (Core, the proof of `prop:lumped-real`, "The local part", (3)). -/
theorem weights_of_mem_oldNbhd (hX : ℓ.IsSmallOld P X) {p : Site C.size × Fin 4 × Fin 4} (hp : p.2.1 ≠ p.2.2) (h : p.1 ∈ ℓ.oldNbhd X (P.oldOrder n) 0) :
    ℓ.boxShellActionWeight P X p = 0 ∧ ℓ.boxActionWeight X p = 1 ∧ plaqCorners p.1 p.2.1 p.2.2 ⊆ (C.pi n ℓ.ord_le).unionSites X := by
  have h₁ := hX.boxOldActionWeight_eq_one hp (mem_plaqCorners_self _ _ _) (oldNbhd_mono (by norm_num) h)
  have h₂ := hX.boxActionWeight_eq_one_of_subset_reducedRegion (plaqCorners_subset_reducedRegion (h₁.trans_ne one_ne_zero))
  refine ⟨by rw [boxShellActionWeight, h₁, sub_self, mul_zero], h₂, fun c hc ↦ ?_⟩
  by_contra hcX
  refine one_ne_zero (h₂.symm.trans (boxActionWeight_eq_zero_of_dinf_le hc hcX ?_))
  rw [dinf_self, Nat.cast_zero]
  positivity

/-- **Step (3)** (Core, the proof of `prop:lumped-real`, "The local part"): `ζ + (1 - ζ_X) ≤ 1 - χ_{W_h}` on the plaquettes. -/
theorem boxShellActionWeight_add_le (hX : ℓ.IsSmallOld P X) {p : Site C.size × Fin 4 × Fin 4} (hp : p.2.1 ≠ p.2.2) :
    ℓ.boxShellActionWeight P X p + (1 - ℓ.boxActionWeight X p) ≤ if p.1 ∈ ℓ.oldNbhd X (P.oldOrder n) 0 then 0 else 1 := by
  split_ifs with h
  · obtain ⟨h₁, h₂, -⟩ := hX.weights_of_mem_oldNbhd hp h
    rw [h₁, h₂, sub_self, add_zero]
  · have h₁ := (boxActionWeight_mem_Icc (ℓ := ℓ) (X := X) p).1
    have h₂ := (boxOldActionWeight_mem_Icc (ℓ := ℓ) (P := P) (X := X) (p := p)).1
    have h₃ := mul_nonneg h₁ h₂
    rw [boxShellActionWeight]
    linarith only [h₃]

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The action in `W_h` as a sum over the plaquettes of `X`.** -/
theorem re_weightedAction_oldNbhd (hX : ℓ.IsSmallOld P X) (w : Site C.size → ℝ) (U : GField G C.size) :
    (weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator w) U.toConfig).re =
      ∑ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), (if p.1 ∈ ℓ.oldNbhd X (P.oldOrder n) 0 then w p.1 else 0) * ((plaqDev U p : ℝ) ^ 2 / 2) := by
  rw [← re_plaquetteAction_ite_eq_sum _ (fun p hp ↦ (mem_plaquettesIn.1 hp).1), plaquetteAction_ite_of_mem fun p hp hne ↦ ?_]
  · refine congrArg (fun ζ ↦ (plaquetteAction ζ U.toConfig).re) (funext fun p ↦ ?_)
    by_cases h : p.1 ∈ ℓ.oldNbhd X (P.oldOrder n) 0 <;> simp [h]
  · have h : p.1 ∈ ℓ.oldNbhd X (P.oldOrder n) 0 := by
      by_contra h
      exact hne (ite_eq_right h)
    exact mem_plaquettesIn.2 ⟨hp, (hX.weights_of_mem_oldNbhd hp.ne h).2.2⟩

/-- **The local part** (Core, the proof of `prop:lumped-real`): let `U`, `U'` be the configurations `c^{(0)}_X`, `c^{(N)}_X`, `V` the field `U_{h,1/2}(F)`, and `U₀` the background `U^r_0` of the box, with
(1) `A_X(U') ≤ A_X(U)`; (2) the actions of `U` and `U'` in `W_h` differ from that of `V` by at most `ω₁`; (4) `g_n⁻² (A(ζ_X, U₀) - A(ζ, U')) ≤ η`; (5) the actions of `U'` and `U₀` with the weight `1 - ζ_X` differ by at most `ω₅`, with the factor `g_n⁻²`;
(6) the actions of `U` and `V` in `W_h` with the weight `g''⁻²` differ by at most `ω`. If the plaquettes of `χ_in` off `W_h` are for `U` at most `t (a₀/a_j)²`, then `W^loc_X ≤ -A(g''⁻² χ_{W_h}, V) + ω + 2 g_n⁻² ω₁ + η + ω₅ + 3 (N + 1) β 𝒩_𝖻 t²`. -/
theorem re_localWilsonPartInner_le (hX : ℓ.IsSmallOld P X) (hsep : ℓ.Separated) {φ : ℕ → Site C.size → ℝ} (hφ : ℓ.AreCutoffs φ) {g : ℕ → ℝ} {β t : ℝ} (hβ : ∀ i, P.oldOrder n ≤ i → i ≤ n → |(g (i - 1) ^ 2)⁻¹ - (g i ^ 2)⁻¹| ≤ β)
    (j : Site C.size → ℕ) {U U' V U₀ : GField G C.size} {ω ω₁ ω₅ η : ℝ}
    (ht : ∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), p.1 ∉ ℓ.oldNbhd X (P.oldOrder n) 0 → ℓ.wilsonInnerWeight X p ≠ 0 → (plaqDev U p : ℝ) ≤ t * (C.spacing 0 / C.spacing (j p.1)) ^ 2)
    (h₁ : (plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) 1 U'.toConfig).re ≤ (plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) 1 U.toConfig).re)
    (h₂ : ‖weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator 1) U.toConfig - weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator 1) V.toConfig‖ ≤ ω₁)
    (h₂' : ‖weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator 1) U'.toConfig - weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator 1) V.toConfig‖ ≤ ω₁)
    (h₄ : (g n ^ 2)⁻¹ * (plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) (ℓ.boxActionWeight X) U₀.toConfig).re - (g n ^ 2)⁻¹ * (plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) (ℓ.boxShellActionWeight P X) U'.toConfig).re ≤ η)
    (h₅ : (g n ^ 2)⁻¹ * |(plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) (fun p ↦ 1 - ℓ.boxActionWeight X p) U'.toConfig).re - (plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) (fun p ↦ 1 - ℓ.boxActionWeight X p) U₀.toConfig).re| ≤ ω₅)
    (h₆ : ‖weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator (invCouplingSq g φ n)) U.toConfig - weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator (invCouplingSq g φ n)) V.toConfig‖ ≤ ω) :
    (ℓ.localWilsonPartInner X g φ U.toConfig U₀.toConfig).re ≤
      -(weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator (invCouplingSq g φ n)) V.toConfig).re + ω + 2 * ((g n ^ 2)⁻¹ * ω₁) + η + ω₅ + 3 * (P.depth + 1) * β * ℓ.wilsonCount P X j * t ^ 2 := by
  -- the coupling off `W_h`
  have h₇ := hX.norm_plaquetteAction_coupling_le hsep hφ hβ (t := t) j (fun p ↦ if p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X) ∧ p.1 ∉ ℓ.oldNbhd X (P.oldOrder n) 0 ∧ ℓ.wilsonInnerWeight X p ≠ 0 then 1 else 0) U fun p _ hne ↦ by
    obtain ⟨hp, hpW, hpi⟩ : p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X) ∧ p.1 ∉ ℓ.oldNbhd X (P.oldOrder n) 0 ∧ ℓ.wilsonInnerWeight X p ≠ 0 := by
      by_contra h
      exact hne (ite_eq_right h)
    exact ⟨mem_sdiff.2 ⟨unionSites_subset_componentNbhd ℓ X ((mem_plaquettesIn.1 hp).2 (mem_plaqCorners_self _ _ _)), hpW⟩, ite_eq_left ⟨hp, hpW, hpi⟩, ht p hp hpW hpi⟩
  replace h₇ := (Complex.abs_re_le_norm _).trans h₇
  replace h₂ := (Complex.abs_re_le_norm _).trans h₂
  replace h₂' := (Complex.abs_re_le_norm _).trans h₂'
  replace h₆ := (Complex.abs_re_le_norm _).trans h₆
  rw [Complex.sub_re, hX.re_weightedAction_oldNbhd, hX.re_weightedAction_oldNbhd] at h₂ h₂' h₆
  rw [show ((fun p : Site C.size × Fin 4 × Fin 4 ↦ invCouplingSq g φ n p.1 - (g n ^ 2)⁻¹) * fun p ↦ if p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X) ∧ p.1 ∉ ℓ.oldNbhd X (P.oldOrder n) 0 ∧ ℓ.wilsonInnerWeight X p ≠ 0 then (1 : ℝ) else 0) =
      fun p ↦ if p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X) then (invCouplingSq g φ n p.1 - (g n ^ 2)⁻¹) * (if p.1 ∈ ℓ.oldNbhd X (P.oldOrder n) 0 then 0 else ℓ.wilsonInnerWeight X p) else 0 from
    funext fun p ↦ by rcases wilsonInnerWeight_eq_zero_or_one (ℓ := ℓ) (X := X) p with h₀ | h₀ <;> by_cases h : p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X) <;> by_cases h' : p.1 ∈ ℓ.oldNbhd X (P.oldOrder n) 0 <;> simp [h, h', h₀],
    re_plaquetteAction_ite_eq_sum _ fun p hp ↦ (mem_plaquettesIn.1 hp).1] at h₇
  rw [re_plaquetteActionOn_eq_sum, re_plaquetteActionOn_eq_sum] at h₁ h₄ h₅
  rw [hX.re_weightedAction_oldNbhd, localWilsonPartInner, Complex.add_re, Complex.neg_re, Complex.re_ofReal_mul, re_plaquetteActionOn_eq_sum, re_plaquetteActionOn_eq_sum]
  have hc : 0 ≤ (g n ^ 2)⁻¹ := by positivity
  -- step (3)
  have h₃ : ∑ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), ℓ.boxShellActionWeight P X p * ((plaqDev U' p : ℝ) ^ 2 / 2) + ∑ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), (1 - ℓ.boxActionWeight X p) * ((plaqDev U' p : ℝ) ^ 2 / 2) ≤
      ∑ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), (1 : Site C.size × Fin 4 × Fin 4 → ℝ) p * ((plaqDev U' p : ℝ) ^ 2 / 2) -
        ∑ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), (if p.1 ∈ ℓ.oldNbhd X (P.oldOrder n) 0 then (1 : Site C.size → ℝ) p.1 else 0) * ((plaqDev U' p : ℝ) ^ 2 / 2) := by
    rw [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_le_sum fun p hp ↦ ?_
    have h := mul_le_mul_of_nonneg_right (hX.boxShellActionWeight_add_le (mem_plaquettesIn.1 hp).1.ne) (by positivity : 0 ≤ (plaqDev U' p : ℝ) ^ 2 / 2)
    split_ifs at h ⊢ <;> simp only [Pi.one_apply] <;> linarith only [h]
  -- the action of `U` split at `W_h` and at the coupling
  have h₈ : ∑ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), ((g n ^ 2)⁻¹ + (invCouplingSq g φ n p.1 - (g n ^ 2)⁻¹) * ℓ.wilsonInnerWeight X p) * ((plaqDev U p : ℝ) ^ 2 / 2) =
      ∑ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), (if p.1 ∈ ℓ.oldNbhd X (P.oldOrder n) 0 then invCouplingSq g φ n p.1 else 0) * ((plaqDev U p : ℝ) ^ 2 / 2) +
        ∑ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), (invCouplingSq g φ n p.1 - (g n ^ 2)⁻¹) * (if p.1 ∈ ℓ.oldNbhd X (P.oldOrder n) 0 then 0 else ℓ.wilsonInnerWeight X p) * ((plaqDev U p : ℝ) ^ 2 / 2) +
          (g n ^ 2)⁻¹ * (∑ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), (1 : Site C.size × Fin 4 × Fin 4 → ℝ) p * ((plaqDev U p : ℝ) ^ 2 / 2) -
            ∑ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), (if p.1 ∈ ℓ.oldNbhd X (P.oldOrder n) 0 then (1 : Site C.size → ℝ) p.1 else 0) * ((plaqDev U p : ℝ) ^ 2 / 2)) := by
    rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun p hp ↦ ?_
    split_ifs with h
    · rw [hX.wilsonInnerWeight_eq_one_of_mem_oldNbhd (mem_plaquettesIn.1 hp).1 h, Pi.one_apply, Pi.one_apply]
      ring
    · rw [Pi.one_apply]
      ring
  have h₉ : ∑ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), (1 : Site C.size × Fin 4 × Fin 4 → ℝ) p * ((plaqDev U₀ p : ℝ) ^ 2 / 2) =
      ∑ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), ℓ.boxActionWeight X p * ((plaqDev U₀ p : ℝ) ^ 2 / 2) + ∑ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), (1 - ℓ.boxActionWeight X p) * ((plaqDev U₀ p : ℝ) ^ 2 / 2) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [Pi.one_apply]
    ring
  rw [h₈, h₉]
  have k₁ := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₃ h₁) (add_le_add (le_of_abs_le h₂) (neg_le_of_abs_le h₂'))) hc
  have k₂ := mul_le_mul_of_nonneg_left (neg_le_of_abs_le (le_refl |∑ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), (1 - ℓ.boxActionWeight X p) * ((plaqDev U' p : ℝ) ^ 2 / 2) - ∑ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), (1 - ℓ.boxActionWeight X p) * ((plaqDev U₀ p : ℝ) ^ 2 / 2)|)) hc
  have k₃ := neg_le_of_abs_le h₆
  have k₄ := neg_le_of_abs_le h₇
  linarith only [k₁, k₂, k₃, k₄, h₄, h₅]

end CoreLean.WilsonLoop.Label.IsSmallOld

end
