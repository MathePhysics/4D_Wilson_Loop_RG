module

public import CoreLean.DA4
public import CoreLean.Differences
public import CoreLean.DomainSum
public import CoreLean.RetainedUnitCurrent
public import CoreLean.WilsonLoop.Core.WalkPotentials

@[expose] public section

/-!
# The pairings of two families of local data

The combinatorial part of the proof of `lem:tail-potentials` (Core, `BALABAN_CORE.tex`): two families `P₁(Y)`, `P₂(Y)` of data which live on the
unions `Y` of cubes are paired by the trace, and the pairings are ordered by the unions of their two domains.

* `linPair f P Y = -∑_c tr f(c)P(Y; c)`, `norm_linPair_le`, `linPair_analyticAt`, `linPair_gauge`, `linPair_real`.
* `quadPair P₁ P₂ Y = -∑_{Y₁ ∪ Y₂ = Y}∑_c tr P₁(Y₁; c)P₂(Y₂; c)`, `sum_quadPair`, `norm_quadPair_le`, `quadPair_analyticAt`, `quadPair_gauge`,
  `quadPair_real`.
-/

open Finset
open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedUnit CoreLean.WilsonLoop
  CoreLean.WilsonLoop.Cubes CoreLean.WilsonLoop.CubeGrid

variable {S : SeqDom} {g : CubeGrid (SequenceAverages.N0 S)} {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The pairing of a function with the data of a union.** -/
def linPair (f : LBond S → Mat) (P : Finset g.Idx → LBond S → Mat) (Y : Finset g.Idx) : ℂ := -∑ c, ntr (f c * P Y c)

/-- **The pairings of two families whose domains have the union `Y`.** -/
def quadPair (P₁ P₂ : Finset g.Idx → LBond S → Mat) (Y : Finset g.Idx) : ℂ :=
  -∑ q ∈ (univ : Finset (Finset g.Idx × Finset g.Idx)).filter (fun q => q.1 ∪ q.2 = Y), ∑ c, ntr (P₁ q.1 c * P₂ q.2 c)

/-- The data of the unions `Y' ⊂ Y` vanish unless `Y'` is connected and the bond starts in it. -/
def IsPlaced (P : Finset g.Idx → LBond S → Mat) (Y : Finset g.Idx) : Prop := ∀ Y' ⊆ Y, ∀ c, P Y' c ≠ 0 → IsConn Y' ∧ cm c ∈ cubeSet g Y'

theorem sum_linPair (f : LBond S → Mat) (P : Finset g.Idx → LBond S → Mat) : ∑ Y, linPair f P Y = -∑ c, ntr (f c * (∑ Y, P Y) c) := by
  unfold linPair
  rw [sum_neg_distrib, sum_comm]
  exact congrArg _ (sum_congr rfl fun c _ => by rw [Finset.sum_apply, mul_sum, ntr_sum])

theorem sum_quadPair (P₁ P₂ : Finset g.Idx → LBond S → Mat) :
    ∑ Y, quadPair P₁ P₂ Y = -∑ c, ntr ((∑ Y, P₁ Y) c * (∑ Y, P₂ Y) c) := by
  unfold quadPair
  rw [sum_neg_distrib, sum_fiberwise, ← univ_product_univ, sum_product, neg_inj]
  calc ∑ Y₁, ∑ Y₂, ∑ c, ntr (P₁ Y₁ c * P₂ Y₂ c) = ∑ Y₁, ∑ c, ∑ Y₂, ntr (P₁ Y₁ c * P₂ Y₂ c) := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ c, ∑ Y₁, ∑ Y₂, ntr (P₁ Y₁ c * P₂ Y₂ c) := sum_comm
    _ = _ := sum_congr rfl fun c _ => by
        rw [Finset.sum_apply, Finset.sum_apply, sum_mul_sum, ntr_sum]
        exact sum_congr rfl fun _ _ => (ntr_sum _ _).symm

/-! ### The covariance and the reality -/

theorem ntr_Ad_mul_Ad (W : (Matrix (Fin N) (Fin N) ℂ)ˣ) (X Y : Mat) : ntr (Ad W X * Ad W Y) = ntr (X * Y) := by
  rw [ntr_Ad_mul, ← Ad_mul, inv_mul_cancel, Ad_one]

theorem linPair_gauge (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) {f : LBond S → Mat} {P P' : Finset g.Idx → LBond S → Mat}
    {Y : Finset g.Idx} (h : ∀ c, P' Y c = Ad (u (cm c)) (P Y c)) : linPair (fun c => Ad (u (cm c)) (f c)) P' Y = linPair f P Y :=
  congrArg Neg.neg (sum_congr rfl fun c _ => (congrArg (fun Z => ntr (Ad (u (cm c)) (f c) * Z)) (h c)).trans (ntr_Ad_mul_Ad _ _ _))

theorem quadPair_gauge (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) {P₁ P₂ P₁' P₂' : Finset g.Idx → LBond S → Mat}
    {Y : Finset g.Idx} (h₁ : ∀ Y' ⊆ Y, ∀ c, P₁' Y' c = Ad (u (cm c)) (P₁ Y' c)) (h₂ : ∀ Y' ⊆ Y, ∀ c, P₂' Y' c = Ad (u (cm c)) (P₂ Y' c)) :
    quadPair P₁' P₂' Y = quadPair P₁ P₂ Y :=
  congrArg Neg.neg (sum_congr rfl fun q hq => sum_congr rfl fun c _ => by
    have hq' := (mem_filter.1 hq).2
    rw [h₁ _ (hq' ▸ subset_union_left), h₂ _ (hq' ▸ subset_union_right), ntr_Ad_mul_Ad])

/-- The trace of a product of two Hermitean matrices is real. -/
theorem conj_ntr_mul {X Y : Mat} (hX : Xᴴ = X) (hY : Yᴴ = Y) : starRingEnd ℂ (ntr (X * Y)) = ntr (X * Y) := by
  rw [← ntr_conjTranspose, Matrix.conjTranspose_mul, hX, hY, ntr_mul_comm]

theorem linPair_real {f : LBond S → Mat} {P : Finset g.Idx → LBond S → Mat} {Y : Finset g.Idx} (hf : ∀ c, (f c)ᴴ = f c)
    (hP : ∀ c, (P Y c)ᴴ = P Y c) : starRingEnd ℂ (linPair f P Y) = linPair f P Y := by
  unfold linPair
  rw [map_neg, map_sum]
  exact congrArg _ (sum_congr rfl fun c _ => conj_ntr_mul (hf c) (hP c))

theorem quadPair_real {P₁ P₂ : Finset g.Idx → LBond S → Mat} {Y : Finset g.Idx} (h₁ : ∀ Y' ⊆ Y, ∀ c, (P₁ Y' c)ᴴ = P₁ Y' c)
    (h₂ : ∀ Y' ⊆ Y, ∀ c, (P₂ Y' c)ᴴ = P₂ Y' c) : starRingEnd ℂ (quadPair P₁ P₂ Y) = quadPair P₁ P₂ Y := by
  unfold quadPair
  rw [map_neg, map_sum]
  refine congrArg _ (sum_congr rfl fun q hq => ?_)
  have hq' := (mem_filter.1 hq).2
  rw [map_sum]
  exact sum_congr rfl fun c _ => conj_ntr_mul (h₁ _ (hq' ▸ subset_union_left) c) (h₂ _ (hq' ▸ subset_union_right) c)

/-! ### The holomorphy -/

section

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {w₀ : W}

theorem analyticAt_ntr_mul {f f' : W → Mat} (h : AnalyticAt ℂ f w₀) (h' : AnalyticAt ℂ f' w₀) : AnalyticAt ℂ (fun w => ntr (f w * f' w)) w₀ :=
  AnalyticAt.comp (g := ntrL (N := N)) (f := fun w => f w * f' w) (ContinuousLinearMap.analyticAt _ _) (h.fun_mul h')

theorem linPair_analyticAt {f : W → LBond S → Mat} {P : W → Finset g.Idx → LBond S → Mat} {Y : Finset g.Idx}
    (hf : ∀ c, AnalyticAt ℂ (fun w => f w c) w₀) (hP : ∀ c, AnalyticAt ℂ (fun w => P w Y c) w₀) :
    AnalyticAt ℂ (fun w => linPair (f w) (P w) Y) w₀ :=
  (Finset.analyticAt_fun_sum _ fun c _ => analyticAt_ntr_mul (hf c) (hP c)).fun_neg

theorem quadPair_analyticAt {P₁ P₂ : W → Finset g.Idx → LBond S → Mat} {Y : Finset g.Idx}
    (h₁ : ∀ Y' ⊆ Y, ∀ c, AnalyticAt ℂ (fun w => P₁ w Y' c) w₀) (h₂ : ∀ Y' ⊆ Y, ∀ c, AnalyticAt ℂ (fun w => P₂ w Y' c) w₀) :
    AnalyticAt ℂ (fun w => quadPair (P₁ w) (P₂ w) Y) w₀ :=
  (Finset.analyticAt_fun_sum _ fun _ hq => Finset.analyticAt_fun_sum _ fun c _ =>
    analyticAt_ntr_mul (h₁ _ ((mem_filter.1 hq).2 ▸ subset_union_left) c) (h₂ _ ((mem_filter.1 hq).2 ▸ subset_union_right) c)).fun_neg

end

/-! ### The bounds -/

variable [NeZero N] {R : Set (LBond S)} {nb : ℝ}

/-- `#Y ≤ 2⁹e^{d(Y)}` for a connected union. -/
theorem card_le_exp_linSize {Y : Finset g.Idx} (hY : IsConn Y) : (#Y : ℝ) ≤ 2 ^ 9 * Real.exp (g.linSize Y) :=
  (card_le_two_pow_nine_mul g hY).trans (mul_le_mul_of_nonneg_left (by
    rw [add_comm]; exact Real.add_one_le_exp _) (by norm_num))

/-- **The bound of the pairing with a function** (`eq:tail-potentials-bound`): if at most `n_b#Y` bonds of `R` start in `Y`, the function vanishes off
`R`, and the data are at most `Ce^{-(κ+1)d(Y)}`, the pairing is at most `2⁹n_bCte^{-κd(Y)}`. -/
theorem norm_linPair_le (hnb0 : 0 ≤ nb) (hnb : ∀ Y : Finset g.Idx, ((univ.filter fun c => c ∈ R ∧ cm c ∈ cubeSet g Y).card : ℝ) ≤ nb * #Y)
    {f : LBond S → Mat} {P : Finset g.Idx → LBond S → Mat} {Y : Finset g.Idx} (hP : IsPlaced P Y) (hfR : ∀ c ∉ R, f c = 0) {t C κ : ℝ} (ht0 : 0 ≤ t)
    (hC : 0 ≤ C) (ht : ∀ c, cm c ∈ cubeSet g Y → ‖f c‖ ≤ t) (hb : ∀ c, ‖P Y c‖ ≤ C * Real.exp (-((κ + 1) * g.linSize Y))) :
    ‖linPair f P Y‖ ≤ 2 ^ 9 * nb * C * t * Real.exp (-(κ * g.linSize Y)) := by
  unfold linPair
  rw [norm_neg]
  by_cases hY : IsConn Y
  swap
  · rw [sum_eq_zero fun c _ => by
      rw [not_not.1 (mt (hP Y subset_rfl c) fun h => hY h.1), mul_zero, ← mul_zero (0 : Mat), ntr, mul_zero, Matrix.trace_zero, mul_zero], norm_zero]
    positivity
  have h1 : ∀ c, ‖ntr (f c * P Y c)‖ ≤ if c ∈ R ∧ cm c ∈ cubeSet g Y then t * (C * Real.exp (-((κ + 1) * g.linSize Y))) else 0 := fun c => by
    split_ifs with h
    · exact (norm_ntr_le_mul _ _).trans (mul_le_mul (ht c h.2) (hb c) (norm_nonneg _) ht0)
    · refine (norm_ntr_le_mul _ _).trans (le_of_eq ?_)
      rcases not_and_or.1 h with h | h
      · rw [hfR c h, norm_zero, zero_mul]
      · rw [not_not.1 (mt (hP Y subset_rfl c) fun h' => h h'.2), norm_zero, mul_zero]
  calc ‖∑ c, ntr (f c * P Y c)‖ ≤ ∑ c, if c ∈ R ∧ cm c ∈ cubeSet g Y then t * (C * Real.exp (-((κ + 1) * g.linSize Y))) else 0 :=
        (norm_sum_le _ _).trans (sum_le_sum fun c _ => h1 c)
    _ = (univ.filter fun c => c ∈ R ∧ cm c ∈ cubeSet g Y).card * (t * (C * Real.exp (-((κ + 1) * g.linSize Y)))) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ nb * (2 ^ 9 * Real.exp (g.linSize Y)) * (t * (C * Real.exp (-((κ + 1) * g.linSize Y)))) :=
        mul_le_mul_of_nonneg_right ((hnb Y).trans (mul_le_mul_of_nonneg_left (card_le_exp_linSize hY) hnb0)) (by positivity)
    _ = 2 ^ 9 * nb * C * t * (Real.exp (g.linSize Y) * Real.exp (-((κ + 1) * g.linSize Y))) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

/-- The sum over the domains of a cube. -/
theorem sum_exp_linSize_le {κ : ℝ} (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) ≤ κ) (k : g.Idx) (𝓕 : Finset (Finset g.Idx))
    (h𝓕 : ∀ Y ∈ 𝓕, k ∈ Y ∧ IsConn Y) : ∑ Y ∈ 𝓕, Real.exp (-(κ * g.linSize Y)) ≤ 2 ^ (6 * 2 ^ 10) + 1 := by
  refine le_trans (le_of_eq (sum_congr rfl fun Y hY => ?_))
    (RetainedSmallField.finset_domain_sum (s := g.side) (by exact_mod_cast g.side_pos) hκ k 𝓕 h𝓕)
  rw [linSize_eq_size g (h𝓕 Y hY).2, neg_mul]

/-- **The bound of the pairings of two families** (`eq:tail-outer-bound`): if the data are at most `C_ie^{-(κ+1+κ₀)d(Y)}`, the pairings at `Y` are at
most `2⁹n_bD₀²C₁C₂e^{3(κ+1)}e^{-κd(Y)}`. -/
theorem norm_quadPair_le (hnb0 : 0 ≤ nb) (hnb : ∀ Y : Finset g.Idx, ((univ.filter fun c => c ∈ R ∧ cm c ∈ cubeSet g Y).card : ℝ) ≤ nb * #Y)
    {P₁ P₂ : Finset g.Idx → LBond S → Mat} {Y : Finset g.Idx} (h₁ : IsPlaced P₁ Y) (h₂ : IsPlaced P₂ Y) (hR : ∀ Y' ⊆ Y, ∀ c ∉ R, P₂ Y' c = 0)
    {C₁ C₂ κ κ₀ : ℝ} (hκ0 : 0 ≤ κ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) ≤ κ₀)
    (hb₁ : ∀ Y' ⊆ Y, ∀ c, ‖P₁ Y' c‖ ≤ C₁ * Real.exp (-((κ + 1 + κ₀) * g.linSize Y')))
    (hb₂ : ∀ Y' ⊆ Y, ∀ c, ‖P₂ Y' c‖ ≤ C₂ * Real.exp (-((κ + 1 + κ₀) * g.linSize Y'))) :
    ‖quadPair P₁ P₂ Y‖ ≤ 2 ^ 9 * nb * (2 ^ (6 * 2 ^ 10) + 1) ^ 2 * (C₁ * C₂) * Real.exp (3 * (κ + 1)) * Real.exp (-(κ * g.linSize Y)) := by
  set D₀ : ℝ := 2 ^ (6 * 2 ^ 10) + 1 with hD₀
  have hD0 : 0 ≤ D₀ := by rw [hD₀]; positivity
  set 𝓠 := (univ : Finset (Finset g.Idx × Finset g.Idx)).filter fun q => q.1 ∪ q.2 = Y with h𝓠
  -- the domains of a bond
  set 𝓕 : LBond S → Finset (Finset g.Idx) := fun c => univ.filter fun Y' => g.cubeOf (cm c) ∈ Y' ∧ IsConn Y' with h𝓕
  set E : ℝ := C₁ * C₂ * Real.exp (3 * (κ + 1)) * Real.exp (-((κ + 1) * g.linSize Y)) with hE
  have hE0 : 0 ≤ E := by positivity
  have hz : ∀ q ∈ 𝓠, ∀ c, ¬ (c ∈ R ∧ q.1 ∈ 𝓕 c ∧ q.2 ∈ 𝓕 c) → ntr (P₁ q.1 c * P₂ q.2 c) = 0 := fun q hq c h => by
    have hq' := (mem_filter.1 hq).2
    have h0 : P₁ q.1 c * P₂ q.2 c = 0 := by
      by_contra h0
      have a1 := h₁ _ (hq' ▸ subset_union_left) _ (left_ne_zero_of_mul h0)
      have a2 := h₂ _ (hq' ▸ subset_union_right) _ (right_ne_zero_of_mul h0)
      exact h ⟨not_not.1 fun hc => right_ne_zero_of_mul h0 (hR _ (hq' ▸ subset_union_right) c hc), mem_filter.2 ⟨mem_univ _, a1.2, a1.1⟩, mem_filter.2 ⟨mem_univ _, a2.2, a2.1⟩⟩
    rw [h0, ntr, Matrix.trace_zero, mul_zero]
  unfold quadPair
  rw [norm_neg]
  by_cases hY : IsConn Y
  swap
  · rw [sum_eq_zero fun q hq => sum_eq_zero fun c _ => hz q hq c fun h => hY ?_, norm_zero]
    · positivity
    · have a1 := (mem_filter.1 h.2.1).2
      have a2 := (mem_filter.1 h.2.2).2
      rw [← (mem_filter.1 hq).2]
      exact a1.2.union a2.2 ⟨_, mem_inter.2 ⟨a1.1, a2.1⟩⟩
  -- one term
  have h1 : ∀ q ∈ 𝓠, ∀ c, q.1 ∈ 𝓕 c → q.2 ∈ 𝓕 c →
      ‖ntr (P₁ q.1 c * P₂ q.2 c)‖ ≤ E * (Real.exp (-(κ₀ * g.linSize q.1)) * Real.exp (-(κ₀ * g.linSize q.2))) := fun q hq c a1 a2 => by
    have hq' := (mem_filter.1 hq).2
    have b1 := (mem_filter.1 a1).2
    have b2 := (mem_filter.1 a2).2
    have h3 := linSize_union_le b1.2 b2.2 ⟨_, mem_inter.2 ⟨b1.1, b2.1⟩⟩
    rw [hq'] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ κ + 1 by linarith only [hκ0])
    refine ((norm_ntr_le_mul _ _).trans (mul_le_mul (hb₁ _ (hq' ▸ subset_union_left) c) (hb₂ _ (hq' ▸ subset_union_right) c) (norm_nonneg _)
      (by positivity))).trans ?_
    calc C₁ * Real.exp (-((κ + 1 + κ₀) * g.linSize q.1)) * (C₂ * Real.exp (-((κ + 1 + κ₀) * g.linSize q.2)))
        = C₁ * C₂ * Real.exp (-((κ + 1 + κ₀) * g.linSize q.1) + -((κ + 1 + κ₀) * g.linSize q.2)) := by rw [Real.exp_add]; ring
      _ ≤ C₁ * C₂ * Real.exp (3 * (κ + 1) + -((κ + 1) * g.linSize Y) + (-(κ₀ * g.linSize q.1) + -(κ₀ * g.linSize q.2))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith only [h4])) (by positivity)
      _ = _ := by rw [Real.exp_add, Real.exp_add, Real.exp_add, hE]; ring
  -- the sum over the pairs for a bond
  have h2 : ∀ c, ‖∑ q ∈ 𝓠, ntr (P₁ q.1 c * P₂ q.2 c)‖ ≤ if c ∈ R ∧ cm c ∈ cubeSet g Y then E * D₀ ^ 2 else 0 := fun c => by
    split_ifs with hc
    · have a : ∑ q ∈ 𝓠, ‖ntr (P₁ q.1 c * P₂ q.2 c)‖ ≤
          ∑ q ∈ 𝓕 c ×ˢ 𝓕 c, E * (Real.exp (-(κ₀ * g.linSize q.1)) * Real.exp (-(κ₀ * g.linSize q.2))) := by
        rw [← sum_filter_add_sum_filter_not 𝓠 fun q => q.1 ∈ 𝓕 c ∧ q.2 ∈ 𝓕 c,
          sum_eq_zero (s := 𝓠.filter fun q => ¬ (q.1 ∈ 𝓕 c ∧ q.2 ∈ 𝓕 c)) fun q hq => by
            rw [hz q (mem_filter.1 hq).1 c fun h => (mem_filter.1 hq).2 h.2, norm_zero], add_zero]
        refine (sum_le_sum fun q hq => h1 q (mem_filter.1 hq).1 c (mem_filter.1 hq).2.1 (mem_filter.1 hq).2.2).trans
          (sum_le_sum_of_subset_of_nonneg (fun q hq => mem_product.2 (mem_filter.1 hq).2) fun q _ _ => by positivity)
      refine ((norm_sum_le _ _).trans a).trans ?_
      have b := sum_exp_linSize_le hκ (g.cubeOf (cm c)) (𝓕 c) fun Y' hY' => (mem_filter.1 hY').2
      rw [← mul_sum, sum_product]
      show E * (∑ Y₁ ∈ 𝓕 c, ∑ Y₂ ∈ 𝓕 c, Real.exp (-(κ₀ * g.linSize Y₁)) * Real.exp (-(κ₀ * g.linSize Y₂))) ≤ _
      rw [← sum_mul_sum, sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul b b (sum_nonneg fun _ _ => (Real.exp_pos _).le) hD0) hE0
    · rw [sum_eq_zero fun q hq => hz q hq c fun h => hc ⟨h.1, ?_⟩, norm_zero]
      show g.cubeOf (cm c) ∈ Y
      rw [← (mem_filter.1 hq).2]
      exact mem_union_left _ (mem_filter.1 h.2.1).2.1
  rw [sum_comm]
  calc ‖∑ c, ∑ q ∈ 𝓠, ntr (P₁ q.1 c * P₂ q.2 c)‖ ≤ ∑ c, if c ∈ R ∧ cm c ∈ cubeSet g Y then E * D₀ ^ 2 else 0 :=
        (norm_sum_le _ _).trans (sum_le_sum fun c _ => h2 c)
    _ = (univ.filter fun c => c ∈ R ∧ cm c ∈ cubeSet g Y).card * (E * D₀ ^ 2) := by rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ nb * (2 ^ 9 * Real.exp (g.linSize Y)) * (E * D₀ ^ 2) :=
        mul_le_mul_of_nonneg_right ((hnb Y).trans (mul_le_mul_of_nonneg_left (card_le_exp_linSize hY) hnb0)) (by positivity)
    _ = 2 ^ 9 * nb * D₀ ^ 2 * (C₁ * C₂) * Real.exp (3 * (κ + 1)) * (Real.exp (g.linSize Y) * Real.exp (-((κ + 1) * g.linSize Y))) := by
        rw [hE]; ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

end CoreLean.WalkFamilies

end
