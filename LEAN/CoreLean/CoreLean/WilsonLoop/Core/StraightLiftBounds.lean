module

public import CoreLean.WilsonLoop.Core.StraightFaceLift

/-!
# The corrected straight lift on adjacent lattices

## Main definitions and results

* `straightLiftT` is the transpose for the coarse and fine pairings.
* `faceN_gauge` and `exists_norm_faceN_sub_le_of_gauge` transfer the diagonal estimate
  from a separate gauge on each box.
* `Qstep_straightStepT_one_apply` computes the product at the trivial configuration.

## Implementation notes

We test covariance against arbitrary forms using the invariant bilinear pairing.
Counting the two off-centre weights first leaves only a scalar identity in the stencil.

## References

Supplement, `lem:average-square`, `lem:form-lift`, `eq:lift-defect`.
Core, `prop:relative-average`(ii), `eq:straight-average`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Matrix
open Finset

noncomputable section

namespace CoreLean.MultiscaleAverages

open RelativeAverage BlockPaths LatticePaths AxialReference ConcretePairing AverageHolo
  RegularAverages RetainedUnit BlockHolonomies LatticeKappa Blocks

variable {N h m k j : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => nn h m k j
local notation "Coarse" => nn h m k (j + 1)
local notation "Lc" => ((2 * h + 1 : ℕ) : ℂ)

variable (V : Config N (nn h m k j))

/-! ### Covariance under changes of gauge -/

variable (u : Site (nn h m k j) → (Matrix (Fin N) (Fin N) ℂ)ˣ)

/-- The straight average is covariant for every change of gauge (Core,
`eq:straight-average`, Supplement, `lem:average-square`). -/
theorem straightStep_gauge (B : Form1 N Fine) :
    straightStep (V.gauge u) (AdF1 u B) =
      AdF1 (u ∘ up h m k j) (straightStep V B) := by
  funext μ y
  rw [straightStep_apply]
  change Lc⁻¹ • Q0L (V.gauge u) (up h m k j y) μ h (AdF u B) =
    Ad (u (up h m k j y)) (Lc⁻¹ • Q0L V (up h m k j y) μ h B)
  rw [Q0L_gauge, Ad_smul]

/-- Covariance passes to the straight transpose by invariance of the two pairings
(Supplement, `lem:average-square`). -/
theorem straightStepT_gauge (Z : Form1 N Coarse) :
    straightStepT (V.gauge u) (AdF1 (u ∘ up h m k j) Z) = AdF1 u (straightStepT V Z) := by
  apply sub_eq_zero.1
  apply (pairForm1_nondegenerate one_pos).1
  intro B
  obtain ⟨A, rfl⟩ : ∃ A, AdF1 u A = B := by
    refine ⟨AdF1 u⁻¹ B, funext fun μ ↦ funext fun z ↦ ?_⟩
    simp only [AdF1, Pi.inv_apply, ← Ad_mul, mul_inv_cancel, Ad_one]
  rw [map_sub, LinearMap.sub_apply, pairForm1_straightStepT, straightStep_gauge,
    SFBounds.pairForm1_AdF1, SFBounds.pairForm1_AdF1, pairForm1_straightStepT, sub_self]

variable (μ : Fin 4) (y : Site (nn h m k (j + 1))) (hj : j < k) (hn : 4 * h + 4 ≤ nn h m k j)
  (hu : ∀ z, IsU (u z)) (hg : GoodAt V (up h m k j y) h)
  (hg' : GoodAt V (cPlus (up h m k j y) μ h) h) (hl : LoopsGood V (up h m k j y) μ h)

include hn hu hg hg' hl in
/-- A unitary change of gauge conjugates the diagonal block at the initial site.
Only the two block means and the loops at this bond must be in their charts
(Core, `prop:relative-average`(ii), Supplement, `lem:form-lift`(i)). -/
theorem faceN_gauge (W : Mat) :
    faceN (V.gauge u) μ y hj (Ad (u (up h m k j y)) W) =
      Ad (u (up h m k j y)) (faceN V μ y hj W) := by
  let Z : Form1 N Coarse := fun _ _ ↦ W
  have e := Qstep_crossMask_straightStepT (V.gauge u) μ y hj hn (AdF1 (u ∘ up h m k j) Z)
  have he (B : Form1 N Fine) : crossMask hj (AdF1 u B) = AdF u (crossMask hj B) := by
    funext ν z
    by_cases hz : CrossesBlock hj ν z
    · simp only [crossMask_apply, Form1.cutOff_apply_of_mem hz, AdF1, AdF]
    · simp [crossMask_apply, Form1.cutOff_apply_of_notMem hz, AdF, Ad]
  have hb (z) (X : Mat) : ‖Ad (u z) X‖ ≤ 2 * ‖X‖ := by
    rw [SupportCont.opNorm_Ad_unitary (hu z)]
    exact le_mul_of_one_le_left (norm_nonneg _) one_le_two
  rw [straightStepT_gauge, he, Qstep_apply, Qlin_gauge u hg hg' hl (hb _) (hb _)] at e
  exact e.symm

include hn hu hg hg' hl in
/-- The norm in Supplement `lem:form-lift`(i) is independent of the cube gauge. -/
theorem norm_faceN_sub_gauge :
    ‖Lc • faceN (V.gauge u) μ y hj - 1‖ = ‖Lc • faceN V μ y hj - 1‖ := by
  let g := u (up h m k j y)
  have hi (X : Mat) : ‖Ad g X‖ = ‖X‖ := SupportCont.opNorm_Ad_unitary (hu _) X
  have he (X : Mat) : ‖(Lc • faceN (V.gauge u) μ y hj - 1) (Ad g X)‖ =
      ‖(Lc • faceN V μ y hj - 1) X‖ := by
    change ‖Lc • faceN (V.gauge u) μ y hj (Ad g X) - Ad g X‖ =
      ‖Lc • faceN V μ y hj X - X‖
    rw [faceN_gauge V u μ y hj hn hu hg hg' hl, ← Ad_smul, ← Ad_sub, hi]
  apply le_antisymm <;> refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun X ↦ ?_
  · have hx : Ad g (Ad g⁻¹ X) = X := by rw [← Ad_mul, mul_inv_cancel, Ad_one]
    rw [← hx, he, hi]
    exact ContinuousLinearMap.le_opNorm _ _
  · rw [← he, ← hi X]
    exact ContinuousLinearMap.le_opNorm _ _

/-- Supplement `lem:form-lift`(i), (iv). Each bond can use its own cube gauge. Small
plaquettes in that gauge also put the local relative average in its charts. -/
theorem exists_norm_faceN_sub_le_of_gauge (N h : ℕ) :
    ∃ c C₁ : ℝ, 0 < c ∧ 0 ≤ C₁ ∧ ∀ {m k j : ℕ} (hj : j < k), 4 * h + 4 ≤ nn h m k j →
      ∀ (V : Config N (nn h m k j)) (μ : Fin 4) (y : Site (nn h m k (j + 1)))
        (u : Site (nn h m k j) → (Matrix (Fin N) (Fin N) ℂ)ˣ) {α ω : ℝ},
      (∀ z, IsU (u z)) → (∀ ν z, BoxBond (up h m k j y) h μ ν z → IsU (V.gauge u ν z)) →
      0 ≤ α → 0 ≤ ω → ω ≤ c → 2 ^ 10 * Lr h * α ≤ 1 → 2 ^ 6 * Lr h * C₁ * ω ≤ 1 →
      (∀ ν z, BoxBond (up h m k j y) h μ ν z →
        ∃ A : Matrix (Fin N) (Fin N) ℂ, V.gauge u ν z = expU (Complex.I • A) ∧ ‖A‖ ≤ α) →
      (∀ ρ ν z, PlaqIn (boxR (up h m k j y) (loD h) (hiD h μ μ)) ρ ν z →
        hs ((plaq (V.gauge u) ρ ν z : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ ω) →
      ‖((2 * h + 1 : ℕ) : ℂ) • faceN V μ y hj - 1‖ ≤ 1 / 8 := by
  obtain ⟨c, C, hc, hC, hbound⟩ := exists_norm_faceN_sub_le N h
  choose d hd good using core_good (N := N) h
  refine ⟨min c (univ.inf' univ_nonempty d), C,
    lt_min hc ((lt_inf'_iff _).2 fun μ _ ↦ hd μ), hC, ?_⟩
  intro m k j hj hn V μ y u α ω hu hV hα hω hsmall ha hw hA hP
  obtain ⟨W, he, hW, hPW⟩ := exists_config_eq_on_boxBond (by omega) IsU.one hV hP
  have hchart := good μ W hW hn (up h m k j y) ω 0 hω le_rfl
    ((le_min_iff.mp hsmall).2.trans (inf'_le d (mem_univ μ))) (hd μ).le hPW 0
    (fun _ _ _ ↦ by simp)
  rw [RelativeAverage.moveC_zero] at hchart
  obtain ⟨hg, hg', hl, -⟩ := hchart
  have eq : faceN V μ y hj = faceN (W.gauge (fun z ↦ (u z)⁻¹)) μ y hj := by
    refine faceN_congr V μ y hj hn fun ν z hz ↦ ?_
    conv_lhs => rw [← RelativeAverage.gauge_gauge_inv V u]
    exact congrArg (fun g ↦ (u z)⁻¹ * g * ((u (z + unit _ ν))⁻¹)⁻¹) (he ν z hz)
  rw [eq, norm_faceN_sub_gauge W _ μ y hj hn (fun z ↦ (hu z).inv) hg hg' hl,
    ← faceN_congr (V.gauge u) μ y hj hn he]
  obtain ⟨hb, hb'⟩ := hbound hj hn (V.gauge u) μ y hV hα hω (le_min_iff.mp hsmall).1 ha hw hA hP
  exact hb.trans hb'

/-- Transpose of the corrected lift for the fine and coarse pairings
(Supplement, `lem:form-lift`(ii), (iv)). -/
def straightLiftT (hj : j < k) (D : Site Coarse → Prop) :
    Form1 N Fine →ₗ[ℂ] Form1 N Coarse :=
  stepTranspose Lc⁻¹ (straightLift V hj D)

/-- The lift has target to source spacing ratio `1/L` (Supplement, `lem:form-lift`(ii)). -/
theorem pairForm1_straightLiftT (hj : j < k) (D : Site Coarse → Prop) (a : ℂ)
    (g : Form1 N Fine) (X : Form1 N Coarse) :
    pairForm1 (a * Lc) (straightLiftT V hj D g) X = pairForm1 a g (straightLift V hj D X) := by
  have hL : Lc ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [straightLiftT, pairForm1_stepTranspose, mul_inv_cancel_right₀ hL]

/-! ### The product at the trivial configuration -/

/-- The two off-centre counts of Supplement `lem:form-lift` are equal by reflection.
We count the lower one by fixing the backward shift. -/
theorem card_triples (L : ℕ) :
    #{p : Fin L × Fin L × Fin L | L + p.2.2.val ≤ p.1.val + p.2.1.val} =
      #{p : Fin L × Fin L × Fin L | p.1.val + p.2.1.val < p.2.2.val} ∧
    6 * #{p : Fin L × Fin L × Fin L | p.1.val + p.2.1.val < p.2.2.val} = L * (L ^ 2 - 1) := by
  constructor
  · rw [card_filter, card_filter]
    refine Fintype.sum_equiv (Fin.revPerm.prodCongr (Fin.revPerm.prodCongr Fin.revPerm)) _ _
      fun ⟨p, i, t⟩ ↦ ?_
    simp only [Equiv.prodCongr_apply, Prod.map_apply, Fin.revPerm_apply, Fin.val_rev]
    split_ifs <;> omega
  have hslice (t : ℕ) (ht : t < L) :
      (∑ p ∈ range L, ∑ i ∈ range L, if p + i < t then 1 else 0) * 2 = (t + 1) * t := by
    have hf (p : ℕ) : {i ∈ range L | p + i < t} = range (t - p) := by
      ext i
      simp only [mem_filter, mem_range]
      omega
    simp only [← card_filter, hf, card_range]
    rw [← sum_subset (range_mono ht : range (t + 1) ⊆ range L)
      (fun i _ hi ↦ Nat.sub_eq_zero_of_le (by simp only [mem_range] at hi; omega))]
    simpa using congrArg (· * 2) (sum_range_reflect (fun i ↦ i) (t + 1)) |>.trans
      (sum_range_id_mul_two (t + 1))
  have hc : (∑ t ∈ range L, (t + 1) * t) * 3 + L = L ^ 3 := by
    clear hslice
    induction L with
    | zero => simp
    | succ n ih => rw [sum_range_succ]; nlinarith
  rw [card_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  conv_lhs => arg 2; arg 2; ext; rw [sum_comm]
  rw [sum_comm]
  trans 6 * ∑ t ∈ range L, ∑ p ∈ range L, ∑ i ∈ range L, if p + i < t then 1 else 0
  · congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [← Fin.sum_univ_eq_sum_range]
  have hs := sum_congr (s₁ := range L) rfl fun t ht ↦ hslice t (mem_range.1 ht)
  rw [← sum_mul] at hs
  rw [Nat.mul_sub, mul_one, ← pow_succ', ← hc, Nat.add_sub_cancel, ← hs]
  ring

/-- The block of a backward shift from a line of `y` (Supplement, `lem:form-lift`,
the product at the trivial configuration). -/
theorem blockIndex_line_sub (hj : j < k) (μ : Fin 4) (y : Site Coarse) (x : Pts h)
    {i t : ℕ} (hi : i < 2 * h + 1) (ht : t < 2 * h + 1) :
    blockIndex hj (ofs (up h m k j y) (offP h x) + i • unit _ μ - t • unit _ μ) =
      if 2 * h + 1 + t ≤ (x μ).val + i then y + unit _ μ
      else if (x μ).val + i < t then y - unit _ μ else y := by
  let v := offP h x + Pi.single μ ((i : ℤ) - t)
  have hv : ofs (up h m k j y) (offP h x) + i • unit _ μ - t • unit _ μ =
      ofs (up h m k j y) v := by
    unfold v
    rw [ofs_add_single, sub_smul, natCast_zsmul, natCast_zsmul,
      add_sub_assoc]
  rw [hv]
  have key (w : Site Coarse) (d : ℤ)
      (he : up h m k j w = ofs (up h m k j y) (Pi.single μ d))
      (hd : -(h : ℤ) ≤ (x μ).val - (h : ℤ) + i - t - d ∧
        (x μ).val - (h : ℤ) + i - t - d ≤ h) :
      blockIndex hj (ofs (up h m k j y) v) = w := by
    have hm : InM h (v - Pi.single μ d) := by
      intro ν
      by_cases hν : ν = μ
      · subst ν
        simp only [v, Pi.sub_apply, Pi.add_apply, Pi.single_eq_same, offP]
        omega
      · simpa [v, Pi.single_eq_of_ne hν] using offP_inM h x ν
    have hb := blockIndex_ofs_of_inM hj w hm
    rwa [he, LatticePaths.ofs_ofs, add_sub_cancel] at hb
  have hx := (x μ).isLt
  split_ifs
  · exact key _ ((2 * h + 1 : ℕ) : ℤ) (cPlus_up hj y μ).symm (by push_cast; omega)
  · refine key _ (-((2 * h + 1 : ℕ) : ℤ)) ?_ (by push_cast; omega)
    have e := cPlus_up hj (y - unit _ μ) μ
    rw [sub_add_cancel, cPlus] at e
    rw [← e, LatticePaths.ofs_ofs, ← Pi.single_add, add_neg_cancel, Pi.single_zero, ofs_zero]
  · exact key _ 0 (by rw [Pi.single_zero, ofs_zero]) (by omega)

/-- Sum the stencil over the longitudinal triples before normalising
(Supplement, proof of `lem:form-lift`). -/
theorem sum_straight_triples {L : ℕ} (A B C : Mat) :
    (∑ p : Fin L × Fin L × Fin L,
      if L + p.2.2.val ≤ p.1.val + p.2.1.val then B
      else if p.1.val + p.2.1.val < p.2.2.val then C else A) =
      (L : ℂ) ^ 3 • A + (((L : ℂ) ^ 3 - L) / 6) • ((B - A) + (C - A)) := by
  have he (p : Fin L × Fin L × Fin L) :
      (if L + p.2.2.val ≤ p.1.val + p.2.1.val then B
        else if p.1.val + p.2.1.val < p.2.2.val then C else A) =
      A + ((if L + p.2.2.val ≤ p.1.val + p.2.1.val then B - A else 0) +
        (if p.1.val + p.2.1.val < p.2.2.val then C - A else 0)) := by
    split_ifs <;> first | omega | abel
  obtain ⟨heq, hc⟩ := card_triples L
  rw [Nat.mul_sub, mul_one, ← pow_succ'] at hc
  have hle : L ≤ L ^ 3 := Nat.le_self_pow (by decide) L
  have hc' : (#{p : Fin L × Fin L × Fin L | p.1.val + p.2.1.val < p.2.2.val} : ℂ) =
      ((L : ℂ) ^ 3 - L) / 6 := by
    apply (eq_div_iff (by norm_num : (6 : ℂ) ≠ 0)).2
    rw [mul_comm, ← Nat.cast_pow, ← Nat.cast_sub hle]
    exact_mod_cast hc
  simp only [he, sum_add_distrib, ← sum_filter, sum_const, heq, card_univ, Fintype.card_prod,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, hc', Nat.cast_mul, smul_add, pow_succ,
    pow_zero, one_mul, mul_assoc]

/-- The three-term stencil of Supplement `lem:form-lift`, in second-difference form
(`eq:lift-defect` at the identity). -/
theorem Qstep_straightStepT_one_apply (hj : j < k) (X : Form1 N Coarse) (μ : Fin 4)
    (y : Site Coarse) :
    Qstep h m k j 1 (straightStepT 1 X) μ y = X μ y +
      ((Lc ^ 2 - 1) / (6 * Lc ^ 2)) •
        ((X μ (y + unit _ μ) - X μ y) + (X μ (y - unit _ μ) - X μ y)) := by
  let L := 2 * h + 1
  have hL : Lc ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hT : straightStepT (1 : Config N Fine) = QstepT h m k j 1 := by
    rw [straightStepT, straightStep_one]
    rfl
  let f (p i t : Fin L) := if L + t.val ≤ p.val + i.val then X μ (y + unit _ μ)
    else if p.val + i.val < t.val then X μ (y - unit _ μ) else X μ y
  have hline (x : Pts h) :
      (∑ i ∈ range (2 * h + 1), QstepT h m k j 1 X μ (ofs (up h m k j y) (offP h x) +
        i • unit _ μ)) =
      Lc⁻¹ • ∑ i : Fin L, ∑ t : Fin L, f (x μ) i t := by
    rw [← Fin.sum_univ_eq_sum_range, smul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [QstepT_one_apply hj, ← Fin.sum_univ_eq_sum_range]
    congr 1
    refine sum_congr rfl fun t _ ↦ ?_
    rw [blockIndex_line_sub hj μ y x i.isLt t.isLt]
    unfold f
    split_ifs <;> rfl
  have hsum (g : Fin L → Mat) : (∑ x : Pts h, g (x μ)) = Lc ^ 3 • ∑ p, g p := by
    rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ ↦ Fin L) μ), Fintype.sum_prod_type]
    simp [Fin.insertNthEquiv_apply, ← Nat.cast_smul_eq_nsmul ℂ, smul_sum, L]
  rw [Qstep_one_apply_sum, hT, sum_product, Nat.cast_pow]
  rw [sum_congr rfl (fun x _ ↦ hline x), ← smul_sum, hsum (fun p ↦ ∑ i, ∑ t, f p i t)]
  have e := sum_straight_triples (L := L) (X μ y) (X μ (y + unit _ μ)) (X μ (y - unit _ μ))
  simp only [Fintype.sum_prod_type] at e
  unfold f
  rw [e, smul_smul, smul_smul, smul_add, smul_smul, smul_smul]
  congr 1
  · convert one_smul ℂ (X μ y) using 2
    dsimp [L]
    field_simp
  · congr 1
    dsimp [L]
    field_simp

end CoreLean.MultiscaleAverages
