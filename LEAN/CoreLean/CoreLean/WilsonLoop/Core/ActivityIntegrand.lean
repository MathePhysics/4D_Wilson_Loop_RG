module

public import CoreLean.WilsonLoop.Core.ActivityTerm
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Group.DoubleSum
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.ExpSubOne

/-!
# The integrand of an activity: `lem:activity-term`, step D

The terms `f_{𝐃,P,𝔠}` of the activities (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`lem:activity-term`) are conditioned Gaussian integrals of the integrand `𝔠 𝖬_𝐃 𝒳`
(`FluctuationData.factorTerm`).  The step D of the proof bounds it, where the field is below the
threshold on `Y₀(𝐃)`, by a Gaussian exponential with a small exponent.  With `γ₂ = c_A M⁻⁴`,
`α₄ = c_A E₀ M⁻⁸` and `R_Y = α₄/(E₀ ε_V) e^{4/5 κ d_n(Y)} ≥ 1`,

`‖𝔠(A) 𝖬_𝐃(A) 𝒳(A)‖ ≤ X_sup K_𝔠 Π_{Y ∈ 𝐃} (4e^{α₄}/R_Y) e^{½(8c_dom + 1)γ₂ ‖A‖²}`,

`‖A‖² = Σ_{b ∈ S₀(Z₀)} |A(b)|²`.

## Main statements

* `FluctuationData.IsData.norm_potential_le_sum_norm_sq`: below the threshold,
  `|𝐕(Y; A)| ≤ ½ ε_V e^{-2κ(d_n(Y) + #Y)} #bonds Σ_b |A(b)|² + E₀ ε_V e^{-4/5 κ d_n(Y)}`.
* `FluctuationGeometry.IsCoreGeometry.sum_exp_mul_sum_bondsIn_le`: `eq:domain-sum` for a density
  `f ≥ 0` on the bonds, `Σ_{Y ∈ 𝐃} e^{-κ d_n(Y)} Σ_{b ⊂ Y} f(b) ≤ c_dom Σ_{b ⊂ X} f(b)`, if the
  domains `Y ∈ 𝐃` lie in `X`.
* `IsActivitySetting.norm_factorTerm_le`: **the bound of the integrand** (step D).
* `IsActivitySetting.differentiableOn_factorTerm`: the integrand is holomorphic in the parameters,
  at every field.

## Implementation notes

* **The constant of the integrand** is `activityBound` with `Z₀ = ∅`, which is
  `X_sup K_𝔠 Π_{Y ∈ 𝐃} 4e^{α₄}/R_Y`; the bound of the lemma is this constant times `e^{#(Z₀)}`
  (`activityBound_eq_mul_exp`).
* **The Mayer factors.**  The Core bounds `𝖬_𝐃` by Cauchy's estimate on the circles
  `|τ(Y)| = R_Y`, which gives the factors `4/R_Y`; here `𝖬_𝐃 = Π_Y (e^{𝐕(Y)} - 1)` and
  `|e^z - 1| ≤ e^{R|z|}/R` for `R ≥ 1` (`Complex.norm_exp_sub_one_le_exp_mul_div`), which gives
  `1/R_Y`, with the same exponent `Σ_Y R_Y |𝐕(Y; A)|`.

## References

* Core, `lem:activity-term` (the proof, step D), `eq:activity-term-general`, `eq:mayer-term`,
  `eq:data-potential-bounds`, `eq:domain-sum`.
-/

@[expose] public section

open MeasureTheory Finset

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The potentials and the domains -/

/-- **The bound of a potential by the squares of the field** (Core, the proof of
`lem:activity-term`, step D, from `eq:data-potential-bounds`): where `ν(A(b)) < t` on the bonds of
`Y`, `|𝐕(Y; λ, A)| ≤ ½ ε_V e^{-2κ(d_n(Y) + #Y)} #bonds Σ_b |A(b)|² + E₀ ε_V e^{-(4/5) κ d_n(Y)}`,
the sum over the bonds of `Y`. -/
theorem FluctuationData.IsData.norm_potential_le_sum_norm_sq {T F P ι 𝔊 : Type*} {E : 𝔊 → Type*}
    [∀ G, NormedAddCommGroup (E G)] [∀ G, NormedSpace ℂ (E G)] [∀ G, MeasurableSpace (E G)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [NormedAddCommGroup P]
    [NormedSpace ℂ P] {D : FluctuationData T F P ι 𝔊 E} {Y : DomainGeometry T ι}
    {ν : Seminorm ℝ F} {𝓛 : Set P} {κ E₀ εV t : ℝ} (hD : D.IsData Y ν 𝓛 κ E₀ εV t)
    (hν : ∀ X, ν X ≤ ‖X‖) (y : ι) {l : P} (hl : l ∈ 𝓛) {A : T → F}
    (hA : ∀ b ∈ Y.bonds y, ν (A b) < t) :
    ‖D.potential y l A‖ ≤ 1 / 2 * (εV * Real.exp (-(2 * κ * (Y.size y + Y.numCubes y))) *
        (#(Y.bonds y) * ∑ b ∈ Y.bonds y, ‖A b‖ ^ 2)) +
      E₀ * εV * Real.exp (-(4 / 5 * κ * Y.size y)) := by
  obtain ⟨K, hK, hV⟩ := hD.potential_decomposition y l hl A hA
  have hεV := hD.εV_nonneg
  set c := εV * Real.exp (-(2 * κ * (Y.size y + Y.numCubes y)))
  have hc : 0 ≤ c := by positivity
  have hsum : ‖∑ b ∈ Y.bonds y, ∑ b' ∈ Y.bonds y, K b b' (A b) (A b')‖ ≤
      c * (#(Y.bonds y) * ∑ b ∈ Y.bonds y, ‖A b‖ ^ 2) :=
    norm_sum_sum_le_card_mul_sum_sq _ hc fun b _ b' _ ↦ (hK b b' _ _).trans <| by
      rw [mul_assoc c, mul_assoc c]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hν _) (hν _) (apply_nonneg ν _)
        (norm_nonneg _)) hc
  refine (norm_le_insert' _ ((1 / 2 : ℂ) * ∑ b ∈ Y.bonds y, ∑ b' ∈ Y.bonds y,
    K b b' (A b) (A b'))).trans (add_le_add ?_ hV)
  rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  exact mul_le_mul_of_nonneg_left hsum (by norm_num)

namespace FluctuationGeometry

variable {T ι 𝔊 Q : Type*} [Fintype T] [DecidableEq Q] {K : FluctuationGeometry T ι 𝔊 Q} {M : ℝ}

/-- In a geometry with at most `8M⁴k` bonds in `k` cubes, every bond has an end in a cube: no bond
lies in the empty union. -/
theorem IsBondBounded.endCubes_nonempty (h : K.IsBondBounded M) (b : T) :
    (K.endCubes b).Nonempty := by
  by_contra hb
  have h0 : (#(K.bondsIn ∅) : ℝ) ≤ 0 := by simpa using h ∅
  have hmem : b ∈ K.bondsIn ∅ := mem_bondsIn.2 (not_nonempty_iff_eq_empty.1 hb).subset
  exact absurd (card_pos.2 ⟨b, hmem⟩) (by exact_mod_cast h0.not_gt)

/-- **`eq:domain-sum` for a density on the bonds** (Core, the proof of `lem:activity-term`,
step D): for domains `Y ∈ 𝐃` in the union `X` of cubes and `f ≥ 0`,
`Σ_{Y ∈ 𝐃} e^{-κ d_n(Y)} Σ_{b ⊂ Y} f(b) ≤ c_dom Σ_{b ⊂ X} f(b)`, the domains which contain a bond
containing a cube of its ends. -/
theorem IsCoreGeometry.sum_exp_mul_sum_bondsIn_le [Fintype ι] {κ C : ℝ}
    (h : K.IsCoreGeometry M κ C) {𝒟 : Finset ι} {X : Finset Q}
    (hX : ∀ y ∈ 𝒟, K.domainCubes y ⊆ X) {f : T → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ y ∈ 𝒟, Real.exp (-(κ * K.size y)) * ∑ b ∈ K.bondsIn (K.domainCubes y), f b ≤
      C * ∑ b ∈ K.bondsIn X, f b := by
  classical
  calc _ = ∑ b ∈ K.bondsIn X, ∑ y ∈ 𝒟 with b ∈ K.bondsIn (K.domainCubes y),
        Real.exp (-(κ * K.size y)) * f b := by
        simp_rw [mul_sum]
        refine sum_comm' fun y b ↦ ?_
        simp only [mem_filter]
        exact ⟨fun ⟨hy, hb⟩ ↦ ⟨⟨hy, hb⟩, bondsIn_mono (hX y hy) hb⟩, fun ⟨hy, _⟩ ↦ hy⟩
    _ ≤ ∑ b ∈ K.bondsIn X, C * f b := sum_le_sum fun b _ ↦ by
        rw [← sum_mul]
        obtain ⟨q, hq⟩ := h.isBondBounded.endCubes_nonempty b
        refine mul_le_mul_of_nonneg_right ?_ (hf b)
        refine (sum_le_sum_of_subset_of_nonneg (fun y hy ↦ ?_)
          fun _ _ _ ↦ (Real.exp_pos _).le).trans (h.isDomainSummable q)
        exact mem_filter.2 ⟨mem_univ y, mem_bondsIn.1 (mem_filter.1 hy).2 hq⟩
    _ = _ := (mul_sum ..).symm

end FluctuationGeometry

/-! ### The integrand -/

/-- The bound of `lem:activity-term` is the constant of the integrand times `e^{#(Z₀)}`. -/
theorem activityBound_eq_mul_exp {T ι 𝔊 Q : Type*} (K : FluctuationGeometry T ι 𝔊 Q)
    (𝒟 : Finset ι) (Z₀ : Finset Q) (κ E₀ εV M Xsup K𝔠 cA : ℝ) :
    activityBound K 𝒟 Z₀ κ E₀ εV M Xsup K𝔠 cA =
      activityBound K 𝒟 ∅ κ E₀ εV M Xsup K𝔠 cA * Real.exp #Z₀ := by
  simp only [activityBound, card_empty, Nat.cast_zero, Real.exp_zero]
  ring

namespace IsActivitySetting

variable {T F P ι 𝔊 E' Q : Type*} {E : 𝔊 → Type*} [Fintype T] [Fintype ι] [Fintype 𝔊]
  [DecidableEq Q] [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [∀ G, MeasurableSpace (E G)] [NormedAddCommGroup E']
  [NormedSpace ℂ E'] {K : FluctuationGeometry T ι 𝔊 Q} {m : ContinuousMultilinearMap ℂ E E'}
  {𝓛 : Set P} {κ E₀ εV t κ₁ δI M Xsup cA CA K𝔠 γ : ℝ} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace F] {D : FluctuationData T F P ι 𝔊 E} {ν : Seminorm ℝ F}
  (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA) {l : P} (hl : l ∈ 𝓛)
  {𝒟 : Finset ι} {Z₀ : Finset Q} {A : T → F} {𝔠 : (T → F) → ℂ}
include hS

/-- **`κ ≥ 1`** in the setting of `lem:activity-term`, as `κ₂ ≥ 2¹⁰`. -/
theorem one_le_κ : 1 ≤ κ := by
  have h := hS.kappa2_le
  have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  rw [PolymerGrid.kappa2] at h
  linarith

/-- **`R_Y ≥ 1`** (Core, `lem:activity-term`; it has `R_Y ≥ 2`): `2 ε_V M⁸ ≤ c_A` and
`d_n(Y) ≥ 0`. -/
theorem one_le_radius (y : ι) :
    1 ≤ cA * E₀ / M ^ 8 / (E₀ * εV) * Real.exp (4 / 5 * κ * K.size y) := by
  have hE₀ := hS.E₀_pos
  have hεV := hS.εV_pos
  have hM := hS.M_pos
  have hκ := hS.one_le_κ
  have hd : 0 ≤ K.size y := hS.nonnegSize y
  refine one_le_mul_of_one_le_of_one_le ?_ (Real.one_le_exp (by positivity))
  rw [div_div, one_le_div (by positivity)]
  have h1 : 0 < εV * M ^ 8 := by positivity
  nlinarith [hS.εV_le, mul_le_mul_of_nonneg_left hS.εV_le hE₀.le]

include hl

/-- **The exponent of a Mayer factor** (Core, `lem:activity-term`, step D): below the threshold,
`R_Y |𝐕(Y; A)| ≤ 4 c_A M⁻⁴ e^{-κ d_n(Y)} Σ_{b ⊂ Y} |A(b)|² + α₄`. -/
theorem radius_mul_norm_potential_le (y : ι)
    (hA : ∀ b ∈ K.bondsIn (K.domainCubes y), ν (A b) < t) :
    cA * E₀ / M ^ 8 / (E₀ * εV) * Real.exp (4 / 5 * κ * K.size y) * ‖D.potential y l A‖ ≤
      4 * (cA / M ^ 4) * (Real.exp (-(κ * K.size y)) *
        ∑ b ∈ K.bondsIn (K.domainCubes y), ‖A b‖ ^ 2) + cA * E₀ / M ^ 8 := by
  have hE₀ := hS.E₀_pos
  have hεV := hS.εV_pos
  have hM := hS.M_pos
  have hcA := hS.cA_pos
  have hκ := hS.one_le_κ
  have hd : 0 ≤ K.size y := hS.nonnegSize y
  have hV := hS.isData.norm_potential_le_sum_norm_sq hS.le_norm y hl hA
  have hcard := hS.isBondBounded (K.domainCubes y)
  simp only [FluctuationGeometry.toDomainGeometry_bonds,
    FluctuationGeometry.toDomainGeometry_size, FluctuationGeometry.toDomainGeometry_numCubes] at hV
  set d := K.size y
  set S := ∑ b ∈ K.bondsIn (K.domainCubes y), ‖A b‖ ^ 2
  have hS0 : 0 ≤ S := by positivity
  set N : ℝ := (#(K.domainCubes y) : ℝ)
  have hN : 0 ≤ N := by positivity
  -- the number of cubes is absorbed by the decay in it
  have hNexp : N * Real.exp (-(2 * κ * (d + N))) * Real.exp (4 / 5 * κ * d) ≤
      Real.exp (-(κ * d)) := by
    have h1 : N ≤ Real.exp N := by linarith [Real.add_one_le_exp N]
    rw [mul_assoc, ← Real.exp_add]
    refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_nonneg (by linarith : 0 ≤ κ) hd, mul_le_mul_of_nonneg_right hκ hN]
  refine (mul_le_mul_of_nonneg_left hV (by positivity)).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (le_of_eq ?_)
  · calc _ ≤ cA * E₀ / M ^ 8 / (E₀ * εV) * Real.exp (4 / 5 * κ * d) *
          (1 / 2 * (εV * Real.exp (-(2 * κ * (d + N))) * (8 * M ^ 4 * N * S))) := by gcongr
      _ = 4 * (cA / M ^ 4) *
          (N * Real.exp (-(2 * κ * (d + N))) * Real.exp (4 / 5 * κ * d) * S) := by
          field_simp
          ring
      _ ≤ _ := by gcongr
  · rw [Real.exp_neg]
    field_simp

/-- **The bound of the Mayer term** (Core, `lem:activity-term`, step D): where the field is below
the threshold on the domains of `𝐃`, which lie in `Z₀`,
`|𝖬_𝐃(A)| ≤ Π_{Y ∈ 𝐃} (e^{α₄}/R_Y) e^{4 c_dom c_A M⁻⁴ ‖A‖²}`. -/
theorem norm_mayerTerm_le (h𝒟 : ∀ y ∈ 𝒟, K.domainCubes y ⊆ Z₀)
    (hA : ∀ y ∈ 𝒟, ∀ b ∈ K.bondsIn (K.domainCubes y), ν (A b) < t) :
    ‖D.mayerTerm l 𝒟 A‖ ≤ (∏ y ∈ 𝒟, Real.exp (cA * E₀ / M ^ 8) /
        (cA * E₀ / M ^ 8 / (E₀ * εV) * Real.exp (4 / 5 * κ * K.size y))) *
      Real.exp (4 * PolymerGrid.D7 * (cA / M ^ 4) * ∑ b ∈ K.bondsIn Z₀, ‖A b‖ ^ 2) := by
  have hM := hS.M_pos
  have hcA := hS.cA_pos
  rw [FluctuationData.mayerTerm_eq_prod, norm_prod]
  calc _ ≤ ∏ y ∈ 𝒟, Real.exp (cA * E₀ / M ^ 8) /
          (cA * E₀ / M ^ 8 / (E₀ * εV) * Real.exp (4 / 5 * κ * K.size y)) *
            Real.exp (4 * (cA / M ^ 4) * (Real.exp (-(κ * K.size y)) *
              ∑ b ∈ K.bondsIn (K.domainCubes y), ‖A b‖ ^ 2)) := by
        refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun y hy ↦ ?_
        have hR := hS.one_le_radius y
        have hV := hS.radius_mul_norm_potential_le hl y (hA y hy)
        refine (Complex.norm_exp_sub_one_le_exp_mul_div hR _).trans ?_
        generalize cA * E₀ / M ^ 8 / (E₀ * εV) * Real.exp (4 / 5 * κ * K.size y) = R at hR hV ⊢
        rw [div_mul_eq_mul_div, ← Real.exp_add]
        exact div_le_div_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (by linarith)
    _ = (∏ y ∈ 𝒟, Real.exp (cA * E₀ / M ^ 8) /
          (cA * E₀ / M ^ 8 / (E₀ * εV) * Real.exp (4 / 5 * κ * K.size y))) *
            Real.exp (4 * (cA / M ^ 4) * ∑ y ∈ 𝒟, Real.exp (-(κ * K.size y)) *
              ∑ b ∈ K.bondsIn (K.domainCubes y), ‖A b‖ ^ 2) := by
        rw [prod_mul_distrib, ← Real.exp_sum, mul_sum]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (prod_nonneg fun y _ ↦
          div_nonneg (Real.exp_pos _).le (zero_le_one.trans (hS.one_le_radius y)))
        refine (mul_le_mul_of_nonneg_left (hS.sum_exp_mul_sum_bondsIn_le h𝒟
          fun b ↦ sq_nonneg ‖A b‖) (by positivity)).trans_eq (by ring)

/-- **The bound of the integrand by the factor `𝔠`** (Core, `lem:activity-term`, the proof, steps D
and F): for a factor `𝔠(A)` which vanishes unless the field is below the threshold on `Y₀(𝐃) ⊆ Z₀`,
`‖𝔠(A) 𝖬_𝐃(A) 𝒳(A)‖ ≤ |𝔠(A)| X_sup Π_{Y ∈ 𝐃} (4e^{α₄}/R_Y) e^{4 c_dom c_A M⁻⁴ ‖A‖²}`, the norm over
the bonds of `Z₀`. -/
theorem norm_factorTerm_le_norm_mul
    (h𝔠 : (∃ b ∈ K.bondsIn (K.baseUnion 𝒟), t ≤ ν (A b)) → 𝔠 A = 0) (hZ₀ : K.baseUnion 𝒟 ⊆ Z₀) :
    ‖D.factorTerm m l 𝔠 𝒟 A‖ ≤ ‖𝔠 A‖ * (activityBound K 𝒟 ∅ κ E₀ εV M Xsup 1 cA *
      Real.exp (4 * PolymerGrid.D7 * (cA / M ^ 4) * ∑ b ∈ K.bondsIn Z₀, ‖A b‖ ^ 2)) := by
  have hR := fun y ↦ zero_le_one.trans (hS.one_le_radius y)
  by_cases hA : ∃ b ∈ K.bondsIn (K.baseUnion 𝒟), t ≤ ν (A b)
  · simp [FluctuationData.factorTerm_def, h𝔠 hA]
  push Not at hA
  have hmarked : ‖m fun G ↦ D.marked G l A‖ ≤ Xsup :=
    hS.norm_marked_le l hl A fun G b hb ↦ hA b (FluctuationGeometry.bondsIn_mono
      ((K.markedCubes_subset_markedUnion (mem_univ G)).trans
        (K.markedUnion_subset_baseUnion 𝒟)) (hS.isMarkedOn G ▸ hb))
  have hmayer := hS.norm_mayerTerm_le hl (𝒟 := 𝒟) (Z₀ := Z₀) (A := A)
    (fun y hy ↦ (K.domainCubes_subset_baseUnion hy).trans hZ₀)
    fun y hy b hb ↦ hA b (FluctuationGeometry.bondsIn_mono (K.domainCubes_subset_baseUnion hy) hb)
  have hprod : ∏ y ∈ 𝒟, Real.exp (cA * E₀ / M ^ 8) /
        (cA * E₀ / M ^ 8 / (E₀ * εV) * Real.exp (4 / 5 * κ * K.size y)) ≤
      ∏ y ∈ 𝒟, 4 * Real.exp (cA * E₀ / M ^ 8) /
        (cA * E₀ / M ^ 8 / (E₀ * εV) * Real.exp (4 / 5 * κ * K.size y)) :=
    prod_le_prod₀ (fun y _ ↦ div_nonneg (Real.exp_pos _).le (hR y)) fun y _ ↦
      div_le_div_of_nonneg_right (by linarith [Real.exp_pos (cA * E₀ / M ^ 8)]) (hR y)
  have hmayer' := hmayer.trans (mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le)
  rw [FluctuationData.factorTerm_def, norm_smul, norm_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul hmayer' hmarked (norm_nonneg _)
    ((norm_nonneg _).trans hmayer')).trans_eq ?_) (norm_nonneg _)
  simp only [activityBound, card_empty, Nat.cast_zero, Real.exp_zero]
  ring

/-- **The bound of the integrand** (Core, `lem:activity-term`, the proof, step D): for a factor `𝔠`
of `eq:activity-term-general` with `γ₂ = c_A M⁻⁴`, and `Y₀(𝐃) ⊆ Z₀`,
`‖𝔠(A) 𝖬_𝐃(A) 𝒳(A)‖ ≤ X_sup K_𝔠 Π_{Y ∈ 𝐃} (4e^{α₄}/R_Y) e^{½(8c_dom + 1)c_A M⁻⁴ ‖A‖²}` at every
field `A`, the norm over the bonds of `Z₀`. -/
theorem norm_factorTerm_le (h𝔠 : K.IsActivityFactor ν 𝒟 Z₀ t (cA / M ^ 4) K𝔠 𝔠)
    (hZ₀ : K.baseUnion 𝒟 ⊆ Z₀) (A : T → F) :
    ‖D.factorTerm m l 𝔠 𝒟 A‖ ≤ activityBound K 𝒟 ∅ κ E₀ εV M Xsup K𝔠 cA *
      Real.exp ((8 * PolymerGrid.D7 + 1) * (cA / M ^ 4) *
        (∑ b ∈ K.bondsIn Z₀, ‖A b‖ ^ 2) / 2) := by
  have hC := activityBound_nonneg K 𝒟 ∅ (κ := κ) (M := M) (hS.Xsup_nonneg hl) zero_le_one
    hS.cA_pos.le hS.E₀_pos.le hS.εV_pos.le
  refine (hS.norm_factorTerm_le_norm_mul hl (h𝔠.eq_zero_of_le A) hZ₀).trans ?_
  refine (mul_le_mul_of_nonneg_right (h𝔠.norm_le A)
    (mul_nonneg hC (Real.exp_pos _).le)).trans_eq ?_
  set S := ∑ b ∈ K.bondsIn Z₀, ‖A b‖ ^ 2
  have he : Real.exp ((8 * PolymerGrid.D7 + 1) * (cA / M ^ 4) * S / 2) =
      Real.exp (1 / 2 * (cA / M ^ 4) * S) *
        Real.exp (4 * PolymerGrid.D7 * (cA / M ^ 4) * S) := by
    rw [← Real.exp_add]
    ring_nf
  rw [he, ← mul_one K𝔠, activityBound_mul]
  ring

omit hl in
/-- **The integrand is holomorphic in the parameters** (Core, `lem:activity-term`: "holomorphic in
`(s, λ)`"), at every field `A`: where `𝔠(A) ≠ 0` the field is below the threshold on `Y₀(𝐃)`, and
there the potentials and the marked factors are holomorphic (`def:fluctuation-data`(ii),(iii)). -/
theorem differentiableOn_factorTerm (h𝔠 : K.IsActivityFactor ν 𝒟 Z₀ t γ K𝔠 𝔠) (A : T → F) :
    DifferentiableOn ℂ (fun l ↦ D.factorTerm m l 𝔠 𝒟 A) 𝓛 := by
  simp only [FluctuationData.factorTerm_def, FluctuationData.mayerTerm_eq_prod]
  by_cases hA : ∃ b ∈ K.bondsIn (K.baseUnion 𝒟), t ≤ ν (A b)
  · simp [h𝔠.eq_zero_of_le A hA]
  push Not at hA
  have hV : ∀ y ∈ 𝒟, DifferentiableOn ℂ (fun l ↦ Complex.exp (D.potential y l A) - 1) 𝓛 :=
    fun y hy ↦ (hS.isData.differentiableOn_potential y A fun b hb ↦ hA b
      (FluctuationGeometry.bondsIn_mono (K.domainCubes_subset_baseUnion hy) hb)).cexp.sub_const 1
  have hX : DifferentiableOn ℂ (fun l G ↦ D.marked G l A) 𝓛 :=
    differentiableOn_pi.2 fun G ↦ hS.isData.differentiableOn_marked G A fun b hb ↦
      hA b (FluctuationGeometry.bondsIn_mono ((K.markedCubes_subset_markedUnion (mem_univ G)).trans
        (K.markedUnion_subset_baseUnion 𝒟)) (hS.isMarkedOn G ▸ hb))
  have hm : Differentiable ℂ m := fun x ↦ by
    classical exact (m.hasFDerivAt x).differentiableAt
  have hprod : DifferentiableOn ℂ
      (fun l ↦ ∏ y ∈ 𝒟, (Complex.exp (D.potential y l A) - 1)) 𝓛 := fun l hl ↦ by
    classical exact (HasFDerivWithinAt.finsetProd fun y hy ↦
      (hV y hy l hl).hasFDerivWithinAt).differentiableWithinAt
  exact (hprod.const_mul (𝔠 A)).fun_smul (hm.comp_differentiableOn hX)

end IsActivitySetting

end CoreLean.WilsonLoop
