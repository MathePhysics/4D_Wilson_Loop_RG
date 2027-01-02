module

public import CoreLean.WilsonLoop.Proof.StepNumberPair

/-!
# Box constants of two runs at the late orders — Supplement `prop:two-run-stopping`

The Gaussian part of the constant of a box in Core `eq:box-denominator` depends on the coupling only
through the bonds off the tree. Its change between two runs therefore costs at most a multiple of
`ĝ_i² |δ_i|` per free bond, where `δ_i` is the difference of the inverse squared couplings. This
file sums the change over the boxes of each order and over the late orders.

## Main statements

* `ComparisonScales.exists_eventually_sum_boxGaussianLog_le`: both runs in one cube system.
* `ComparisonScales.exists_eventually_sum_boxGaussianLog_le_of_shift`: run B in its own cube system,
  with its orders shifted by one.

## Implementation notes

The boxes of an order form any finite family, and the geometry enters only through the count of
their free bonds. The box of a label of order `i` is read at the coupling of the order `i`, without
the shift of the step numbers. Boxes present in only one run and the geometric counts remain
separate.

## References

Core `prop:box-denominator`, `eq:box-denominator`, `def:treated-components`, `def:admissible`.
[WL] `lem:shared-parameters`. Supplement `eq:comparison-scales`, `lem:young-constants`,
`eq:coupling-backward`, `prop:two-run-stopping`.
-/

public section

open Filter Finset

namespace CoreLean.WilsonLoop

open GaugeGroup

namespace ComparisonScales

variable (S : ComparisonScales)
  {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] (hG : G.LieInput)

/-- **The Gaussian box constants of two runs at the late orders** (Supplement, the constants in the
proof of `prop:two-run-stopping`: "for box constants only the bonds outside the tree enter"; Core
`eq:box-denominator`). For large `K` the differences of the constants of the boxes `𝒳 i` of the
labels `ℓ i`, at the orders `l ≤ i < n ≤ K + 1`, `K ≤ 4 l`, sum to at most `B (1 + E + Z) A V w`.
Both couplings are read in one cube system with the same boxes and trees. The families `𝒳 i` are
arbitrary; in the source they are the treated components (Core `def:treated-components`). The
constant depends on neither the cube system nor the boxes.

Assumed here are the backward and second-family bounds as in
`exists_eventually_sq_add_sq_mul_abs_le` (expected from `eq:coupling-backward`,
`lem:young-constants` and `sec:family-comparison`), positivity and the common reference bound of the
couplings (Core `def:admissible`(i)), and the count of the free bonds of the boxes of the order `i`
by `m_i ≤ A vol_i`, with total volume at most `V` (expected from the geometry in
`prop:two-run-stopping`). -/
theorem exists_eventually_sum_boxGaussianLog_le (hS : 0 ≤ S.logPower)
    {c p t Cu Cz Cδ E₀ : ℝ} (hc : 0 < c) (A₀ : ℝ) (hp : 0 ≤ p) (ht : 0 < t) (ht' : t < 1)
    (hu : 0 ≤ Cu) (hz : 0 ≤ Cz) (hd : 0 ≤ Cδ) (h₀ : 0 ≤ E₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ K : ℕ in atTop, ∀ {E Z : ℝ}, 0 ≤ E → 0 ≤ Z →
      ∀ {J l n : ℕ} {g u z e m vol : ℕ → ℝ} {gbar A V : ℝ} {C : CubeSystem}
        (𝔫A 𝔫B : StageNumbers C G),
      IsCouplingSlope g K c gbar → 2 * J ≤ K →
      HasSecondComparisonBounds g J K S.aStar Cu Cz u z →
      (∀ i, 0 < i → i ≤ K →
        e i ≤ E * comparisonWeight (S.logFactor K) t (S.comparisonRate K) g i) →
      (∀ j ∈ Icc J K, z j ≤ Z * S.comparisonRate K) →
      (∀ i ≤ K, |1 / 𝔫B.g i ^ 2 - 1 / 𝔫A.g i ^ 2| ≤
        Cδ * ∑ j ∈ Ioc i K, (E₀ * e j + u j * z j)) →
      K ≤ 4 * l → n ≤ K + 1 →
      0 ≤ A → (∀ i ∈ Ico l n, m i ≤ A * vol i) → ∑ i ∈ Ico l n, vol i ≤ V →
      (∀ i ∈ Ico l n, 0 < 𝔫A.g i ∧ 0 < 𝔫B.g i ∧
        𝔫A.g i ^ 2 ≤ 3 / 2 * g i ^ 2 ∧ 𝔫B.g i ^ 2 ≤ 3 / 2 * g i ^ 2) →
      ∀ (ℓ : ∀ i : Ico l n, Label C i) (P : Ico l n → ROperationParams)
        (𝒳 : ∀ i : Ico l n, Finset (Finset (C.pi i (ℓ i).ord_le).Idx))
        (R : ∀ i : Ico l n, Finset (C.pi i (ℓ i).ord_le).Idx → SignedPerm (Fin 4)),
      (∀ i : Ico l n, (∑ X ∈ 𝒳 i, #((ℓ i).boxFreeBonds (P i) X (R i X)) : ℝ) ≤ m i) →
      ∑ i : Ico l n, ∑ X ∈ 𝒳 i,
          |(ℓ i).boxGaussianLog (P i) X 𝔫B (R i X) hG -
            (ℓ i).boxGaussianLog (P i) X 𝔫A (R i X) hG| ≤
        B * (1 + E + Z) * A * V * S.comparisonRate K := by
  obtain ⟨B, hB, hsum⟩ :=
    S.exists_eventually_sum_le_of_le_mul_positionCost hS hc A₀ hp ht ht' hu hz hd h₀
  refine ⟨Module.finrank ℝ (LieSpace hG) * B, by positivity, ?_⟩
  filter_upwards [hsum] with K hK
  intro E Z hE hZ J l n g u z e m vol gbar A V C 𝔫A 𝔫B h hJ hX he hlate hδ hl hn hA hvol hV
    hg ℓ P 𝒳 R hcount
  have hdim : (0 : ℝ) ≤ Module.finrank ℝ (LieSpace hG) := Nat.cast_nonneg _
  have hm (i : ℕ) (hi : i ∈ Ico l n) : 0 ≤ m i :=
    (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _).trans (hcount ⟨i, hi⟩)
  have key := hK (m := fun i ↦ Module.finrank ℝ (LieSpace hG) * m i)
    (vol := vol) (A := Module.finrank ℝ (LieSpace hG) * A)
    hE hZ (fun i ↦ ∑ X ∈ 𝒳 i, |(ℓ i).boxGaussianLog (P i) X 𝔫B (R i X) hG -
      (ℓ i).boxGaussianLog (P i) X 𝔫A (R i X) hG|) h hJ hX he hlate hδ hl hn
    (by positivity) (fun i hi ↦ mul_nonneg hdim (hm i hi))
    (fun i hi ↦ by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hvol i hi) hdim) hV ?_
  · refine key.trans_eq (by ring)
  · intro i
    obtain ⟨ha, hb, ha', hb'⟩ := hg i i.2
    have hδ₀ : 0 ≤ g i ^ 2 * |1 / 𝔫B.g i ^ 2 - 1 / 𝔫A.g i ^ 2| := by positivity
    calc
      _ ≤ ∑ X ∈ 𝒳 i, (#((ℓ i).boxFreeBonds (P i) X (R i X)) : ℝ) *
            (Module.finrank ℝ (LieSpace hG) *
              (g i ^ 2 * |1 / 𝔫B.g i ^ 2 - 1 / 𝔫A.g i ^ 2|)) :=
        sum_le_sum fun X _ ↦ (ℓ i).abs_boxGaussianLog_sub_le hG (P i) X 𝔫A 𝔫B (R i X)
          ha hb ha' hb'
      _ = Module.finrank ℝ (LieSpace hG) *
            (∑ X ∈ 𝒳 i, (#((ℓ i).boxFreeBonds (P i) X (R i X)) : ℝ)) *
            (g i ^ 2 * |1 / 𝔫B.g i ^ 2 - 1 / 𝔫A.g i ^ 2|) := by
        rw [mul_sum, sum_mul]
        exact sum_congr rfl fun _ _ ↦ by ring
      _ ≤ Module.finrank ℝ (LieSpace hG) * m i *
            ((g i ^ 2 + couplingThreshold A₀ p (g i) ^ 2) *
              |1 / 𝔫B.g i ^ 2 - 1 / 𝔫A.g i ^ 2|) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hcount i) hdim)
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (abs_nonneg _))
          hδ₀ (mul_nonneg hdim (hm i i.2))

/-- **The Gaussian box constants of two runs at the late orders, run B in its own cube system**
(Supplement `prop:two-run-stopping`; [WL] `lem:shared-parameters`). The box of run B at the order
`i + 1` is the lift of the box of run A at the order `i`, and its constant is taken at the coupling
of run B at the order `i + 1`. Assumed here are the matching of the labels, an active operation and
equal depths, as in `Label.AgreeShifted.boxFreeBonds_map`, and the bounds of
`exists_eventually_sum_boxGaussianLog_le` with this shift. The free bonds are counted in run A. -/
theorem exists_eventually_sum_boxGaussianLog_le_of_shift (hS : 0 ≤ S.logPower)
    {c p t Cu Cz Cδ E₀ : ℝ} (hc : 0 < c) (A₀ : ℝ) (hp : 0 ≤ p) (ht : 0 < t) (ht' : t < 1)
    (hu : 0 ≤ Cu) (hz : 0 ≤ Cz) (hd : 0 ≤ Cδ) (h₀ : 0 ≤ E₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ K : ℕ in atTop, ∀ {E Z : ℝ}, 0 ≤ E → 0 ≤ Z →
      ∀ {J l n : ℕ} {g u z e m vol : ℕ → ℝ} {gbar A V : ℝ} {C C' : CubeSystem}
        (hC : C.IsShift C') (𝔫A : StageNumbers C G) (𝔫B : StageNumbers C' G),
      IsCouplingSlope g K c gbar → 2 * J ≤ K →
      HasSecondComparisonBounds g J K S.aStar Cu Cz u z →
      (∀ i, 0 < i → i ≤ K →
        e i ≤ E * comparisonWeight (S.logFactor K) t (S.comparisonRate K) g i) →
      (∀ j ∈ Icc J K, z j ≤ Z * S.comparisonRate K) →
      (∀ i ≤ K, |1 / 𝔫B.g (i + 1) ^ 2 - 1 / 𝔫A.g i ^ 2| ≤
        Cδ * ∑ j ∈ Ioc i K, (E₀ * e j + u j * z j)) →
      K ≤ 4 * l → n ≤ K + 1 →
      0 ≤ A → (∀ i ∈ Ico l n, m i ≤ A * vol i) → ∑ i ∈ Ico l n, vol i ≤ V →
      (∀ i ∈ Ico l n, 0 < 𝔫A.g i ∧ 0 < 𝔫B.g (i + 1) ∧
        𝔫A.g i ^ 2 ≤ 3 / 2 * g i ^ 2 ∧ 𝔫B.g (i + 1) ^ 2 ≤ 3 / 2 * g i ^ 2) →
      ∀ (ℓ : ∀ i : Ico l n, Label C i) (ℓ' : ∀ i : Ico l n, Label C' (i + 1)),
      (∀ i, (ℓ i).AgreeShifted (ℓ' i)) →
      ∀ (P P' : Ico l n → ROperationParams),
      (∀ i, (P i).toOperationParams.IsActive C i) → (∀ i, (P' i).depth = (P i).depth) →
      ∀ (𝒳 : ∀ i : Ico l n, Finset (Finset (C.pi i (ℓ i).ord_le).Idx))
        (R : ∀ i : Ico l n, Finset (C.pi i (ℓ i).ord_le).Idx → SignedPerm (Fin 4)),
      (∀ i : Ico l n, (∑ X ∈ 𝒳 i, #((ℓ i).boxFreeBonds (P i) X (R i X)) : ℝ) ≤ m i) →
      ∑ i : Ico l n, ∑ X ∈ 𝒳 i,
          |(ℓ' i).boxGaussianLog (P' i)
              (X.map (hC.isLift_pi (ℓ i).ord_le (ℓ' i).ord_le).cubeEquiv.toEmbedding) 𝔫B
              (R i X) hG -
            (ℓ i).boxGaussianLog (P i) X 𝔫A (R i X) hG| ≤
        B * (1 + E + Z) * A * V * S.comparisonRate K := by
  obtain ⟨B, hB, hsum⟩ := S.exists_eventually_sum_boxGaussianLog_le hG hS hc A₀ hp ht ht' hu hz
    hd h₀
  refine ⟨B, hB, ?_⟩
  filter_upwards [hsum] with K hK
  intro E Z hE hZ J l n g u z e m vol gbar A V C C' hC 𝔫A 𝔫B h hJ hX he hlate hδ hl hn hA
    hvol hV hg ℓ ℓ' hℓ P P' ha hdep 𝒳 R hcount
  refine le_of_eq_of_le (sum_congr rfl fun i _ ↦ sum_congr rfl fun X _ ↦ ?_)
    (hK hE hZ 𝔫A { 𝔫A with g := fun i ↦ 𝔫B.g (i + 1) } h hJ hX he hlate hδ hl hn hA hvol hV hg
      ℓ P 𝒳 R hcount)
  simp only [Label.boxGaussianLog, (hℓ i).boxFreeBonds_map hC (ha i) (hdep i), card_map]

end ComparisonScales

end CoreLean.WilsonLoop
