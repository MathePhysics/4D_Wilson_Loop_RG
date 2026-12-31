module

public import CoreLean.WilsonLoop.Core.CurvatureDefectComm
import CoreLean.WilsonLoop.Core.DivergenceRelations

/-!
# The gradient kernel and linear remainder of a plaquette reader

## Main definitions and results

* `norm_valKernel_le` and `norm_valKernel_single_le` give the local weight of the kernel
  in Supplement `lem:curvature-term`, including the test used by `norm_pairRep_le`.
* `valRem` is the linear remainder in `valDiff_eq_valKernel_add_valRem`.
  The bound `exists_norm_valRem_le` is uniform in both lattice sizes and the spacing.

## Implementation notes

Compare directly to the mean along the lines in the axial gauge of the plaquette box.
This uses the straight average estimate from the proof of `lem:divergence-relations`.
The path sum telescopes up to one transport error per step. Pair each block point
with its reflection to bound the mean path length by four coarse spacings.

## References

Supplement `eq:two-form-average`, `lem:divergence-relations`, `lem:curvature-term`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Matrix
open Finset

noncomputable section

namespace CoreLean

open RelativeAverage BlockPaths LatticePaths AverageHolo RegularAverages BlockHolonomies
  WilsonLoop Transports RetainedUnit

variable {N n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

omit [NeZero n] in
/-- Restriction to a plaquette uses only bonds with both ends in the given set
(Supplement `lem:curvature-term`). -/
theorem LatticePaths.PlaqIn.plaqRestrict_eq {X : Type*} {R : Set (Site n)}
    {μ ν : Fin 4} {z : Site n} (hz : PlaqIn R μ ν z) {A B : Fin 4 → Site n → X}
    (h : ∀ ρ x, x ∈ R → x + unit _ ρ ∈ R → A ρ x = B ρ x) (i : Fin 4) :
    plaqRestrict A μ ν z i = plaqRestrict B μ ν z i := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := hz
  fin_cases i
  · simpa using h μ z h₀ h₁
  · simpa using h ν _ h₁ h₃
  · simpa using h μ _ h₂ (by rwa [add_right_comm])
  · simpa using h ν z h₀ h₂

omit [NeZero n] in
/-- The sum of the transported signed differences in Supplement `lem:curvature-term`. -/
theorem pathKernel_apply (a : ℂ) (U : Config N n) (u : Site n → GLN) (κ : Fin 4)
    (γ : List (Bond n)) (G : Fin 4 × Fin 4 → Form0 N n) :
    pathKernel a U u κ γ G = (γ.map fun b ↦ Ad (u b.site) (bondGrad a U G κ b)).sum := rfl

/-- Each signed step of the reader consumes one fine spacing in the kernel bound
of Supplement `lem:curvature-term`. -/
theorem norm_bondGrad_le {U : Config N n} (hU : U.IsGaugeField) (a : ℂ)
    {G : Fin 4 × Fin 4 → Form0 N n} {κ : Fin 4} {b : Bond n} {P : ℝ}
    (hs : ‖G (b.dir, κ) b.site‖ ≤ P) (ht : ‖G (b.dir, κ) b.plus‖ ≤ P) :
    ‖bondGrad a U G κ b‖ ≤ ‖a‖ * P := by
  unfold bondGrad
  split_ifs
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left hs (norm_nonneg _)
  · rw [norm_neg, norm_smul, SupportCont.opNorm_Ad_unitary (val_unitary U hU b)]
    exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)

omit [NeZero n] in
/-- A path whose signed steps agree with differences of `f` up to `D` per step
telescopes up to its length times `D` (Supplement `lem:curvature-term`). -/
theorem norm_pathKernel_sub_le {a : ℂ} {U : Config N n} {u : Site n → GLN} {κ : Fin 4}
    {G : Fin 4 × Fin 4 → Form0 N n} {f : Form0 N n} {D : ℝ}
    {γ : List (Bond n)} {x : Site n} (hc : Chain x γ)
    (hb : ∀ b ∈ γ, ‖Ad (u b.site) (bondGrad a U G κ b) - (f b.plus - f b.site)‖ ≤ D) :
    ‖pathKernel a U u κ γ G - (f (endpt x γ) - f x)‖ ≤ γ.length * D := by
  induction γ generalizing x with
  | nil => simp [pathKernel_apply, endpt]
  | cons b γ ih =>
    obtain ⟨rfl, hc⟩ := hc
    have h := norm_add_le_of_le (hb b (by simp))
      (ih hc (fun c h ↦ hb c (List.mem_cons_of_mem _ h)))
    rw [List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm (_ * D)]
    refine le_trans (le_of_eq (congrArg norm ?_)) h
    simp only [pathKernel_apply, List.map_cons, List.sum_cons, endpt]
    abel

namespace MultiscaleAverages

variable {h m k j s t : ℕ} {μ ν : Fin 4}

-- The two offsets relative to their block points have room for one more step in the
-- component direction. This keeps both ends of the bond carrying the form in the box.
private theorem readerOffset_bounds (hμν : μ ≠ ν) (i : Fin 4) (w x : Pts h)
    (hs : s < 2 * h + 1) (ht : t < 2 * h + 1) {r : ℕ} (hr : r < 2 * h + 1) (σ : Fin 4) :
    ∀ v ∈ ({readerOffset w μ ν i s t σ - offP h w σ,
      lineOffset x μ ν i r σ - offP h x σ} : Set ℤ),
      0 ≤ v ∧ v + (Pi.single (plaqDir μ ν i) 1 : Fin 4 → ℤ) σ ≤
        if σ = μ ∨ σ = ν then 2 * (h : ℤ) + 1 else 0 := by
  have hνμ := hμν.symm
  by_cases hσ : σ = μ
  · subst σ
    fin_cases i <;> simp [readerOffset, lineOffset, hμν] <;> omega
  by_cases hσ' : σ = ν
  · subst σ
    fin_cases i <;> simp [readerOffset, lineOffset, hνμ] <;> omega
  fin_cases i <;> simp [readerOffset, lineOffset, hσ, hσ']

private theorem norm_readerMean_le {F : Pts h → ℕ → Mat} {D : ℝ}
    (hF : ∀ x, ∀ r < 2 * h + 1,
      ‖F x r + F (fun σ ↦ (x σ).rev) r‖ ≤ 8 * Lr h * D) :
    ‖(((2 * h + 1) ^ 5 : ℕ) : ℂ)⁻¹ • ∑ x, ∑ r ∈ range (2 * h + 1), F x r‖ ≤
      4 * Lr h * D := by
  let e : Equiv.Perm (Pts h) := Equiv.piCongrRight fun _ ↦ Fin.revPerm
  have he : (∑ x, ∑ r ∈ range (2 * h + 1), F (e x) r) =
      ∑ x, ∑ r ∈ range (2 * h + 1), F x r :=
        Equiv.sum_comp e (fun a ↦ ∑ r ∈ range (2 * h + 1), F a r)
  have hsum := norm_sum_le_of_le univ fun x _ ↦ norm_sum_le_of_le (range (2 * h + 1))
    fun r hr ↦ hF x r (mem_range.mp hr)
  change ‖∑ x, ∑ r ∈ range (2 * h + 1), (F x r + F (e x) r)‖ ≤ _ at hsum
  simp only [sum_add_distrib, he, ← two_smul ℝ, norm_smul, Real.norm_of_nonneg (by norm_num :
    (0 : ℝ) ≤ 2), sum_const, card_univ, card_range, nsmul_eq_mul] at hsum
  have hcard : Fintype.card (Pts h) = (2 * h + 1) ^ 4 := by simp [Pts]
  rw [hcard, Nat.cast_pow] at hsum
  rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (by positivity), Nat.cast_pow]
  unfold Lr at *
  linarith

private theorem ofs_lineOffset (hj : j < k) (y : Site (nn h m k (j + 1))) (μ ν i : Fin 4)
    (x : Pts h) (r : ℕ) :
    ofs (up h m k j y) (lineOffset x μ ν i r) =
      ofs (up h m k j (y + plaqSite _ μ ν i)) (offP h x) + r • unit _ (plaqDir μ ν i) := by
  rw [lineOffset, ofs_add_single, natCast_zsmul, add_comm (offP h x), ← ofs_ofs]
  have he (ρ : Fin 4) : (2 * h + 1 : ℤ) • (Pi.single ρ 1 : Fin 4 → ℤ) =
      Pi.single ρ ((2 * h + 1 : ℕ) : ℤ) := by
    ext σ
    simp [Pi.single_apply, mul_ite]
  fin_cases i <;> simp [he, ← cPlus_up hj, cPlus, ofs_zero]

private theorem readerPath_mem (y : Site n) (hμν : μ ≠ ν) (i : Fin 4) (w x : Pts h)
    (hs : s < 2 * h + 1) (ht : t < 2 * h + 1) {r : ℕ} (hr : r < 2 * h + 1)
    {b : Bond n} (hb : b ∈ readerPath y μ ν i w s t x r) :
    ∀ z ∈ ({b.site, b.plus} : Set (Site n)), z ∈ boxR y (loD h) (hiD h μ ν) ∧
      z + unit _ (plaqDir μ ν i) ∈ boxR y (loD h) (hiD h μ ν) := by
  let p := readerOffset w μ ν i s t
  let q := lineOffset x μ ν i r
  obtain ⟨v, v', hv, hv', he, he'⟩ :=
    mem_stair y (q - p) [0, 1, 2, 3] p (by decide) b hb
  have inside (u) (hu : Partial p (q - p) [0, 1, 2, 3] u) (σ : Fin 4) :
      loD h σ ≤ u σ ∧ u σ + (Pi.single (plaqDir μ ν i) 1 : Fin 4 → ℤ) σ ≤ hiD h μ ν σ := by
    have hw := offP_inM h w σ
    have hx := offP_inM h x σ
    have hp := readerOffset_bounds hμν i w x hs ht hr σ (p σ - offP h w σ) (Or.inl rfl)
    have hq := readerOffset_bounds hμν i w x hs ht hr σ (q σ - offP h x σ) (Or.inr rfl)
    have ht' := (hu σ).2 (by fin_cases σ <;> simp)
    simp only [LatticePaths.Btw, Pi.sub_apply] at ht'
    unfold loD hiD
    split_ifs at hp hq ⊢ <;> omega
  have mem (u) (hu : Partial p (q - p) [0, 1, 2, 3] u) :
      ofs y u ∈ boxR y (loD h) (hiD h μ ν) ∧
      ofs y u + unit _ (plaqDir μ ν i) ∈ boxR y (loD h) (hiD h μ ν) := by
    refine ⟨⟨u, fun σ ↦ ?_, rfl⟩, ⟨u + Pi.single (plaqDir μ ν i) 1, fun σ ↦ ?_, by
      rw [ofs_add_single, one_smul]⟩⟩ <;>
      have := inside u hu σ <;> simp only [Pi.add_apply, Pi.single_apply] at * <;>
      split_ifs at * <;> omega
  rintro z (rfl | hz)
  · rw [he]
    exact mem v hv
  · change z = b.plus at hz
    rw [hz, he']
    exact mem v' hv'

-- Reflection cancels the displacement of the line's base point. Per coordinate the
-- two distances cost at most 2h, plus 2L in each of the two plaquette directions.
private theorem length_readerPath_add (y : Site n) (hμν : μ ≠ ν) (i : Fin 4) (w x : Pts h)
    (hs : s < 2 * h + 1) (ht : t < 2 * h + 1) {r : ℕ} (hr : r < 2 * h + 1) :
    (readerPath y μ ν i w s t x r).length +
      (readerPath y μ ν i w s t (fun σ ↦ (x σ).rev) r).length ≤ 8 * (2 * h + 1) := by
  let d (a : Pts h) := lineOffset a μ ν i r - readerOffset w μ ν i s t
  let x' : Pts h := fun σ ↦ (x σ).rev
  have len (a : Pts h) : (readerPath y μ ν i w s t a r).length =
      ∑ σ, (d a σ).natAbs := by
    rw [readerPath, length_stair, Fin.sum_univ_four]
    simp [d, add_assoc]
  rw [len, len, ← sum_add_distrib]
  have hd (σ : Fin 4) : (d x σ).natAbs + (d x' σ).natAbs ≤
      2 * h + (if σ = μ then 2 * (2 * h + 1) else 0) +
        (if σ = ν then 2 * (2 * h + 1) else 0) := by
    have hw := offP_inM h w σ
    have hx := offP_inM h x σ
    have hp := readerOffset_bounds hμν i w x hs ht hr σ _ (Or.inl rfl)
    have hq := readerOffset_bounds hμν i w x hs ht hr σ _ (Or.inr rfl)
    have he : d x' σ = d x σ - 2 * offP h x σ := by
      simp only [d, x', lineOffset, Pi.sub_apply, Pi.add_apply, offP, Fin.val_rev]
      omega
    rw [he]
    change (lineOffset x μ ν i r σ - readerOffset w μ ν i s t σ).natAbs + _ ≤ _
    simp only [d, Pi.sub_apply, Pi.single_apply] at *
    split_ifs at * <;> omega
  refine (sum_le_sum fun σ _ ↦ hd σ).trans ?_
  simp [sum_add_distrib]
  omega

variable {V : Config N (nn h m k j)} {V' : Config N (nn h m k (j + 1))}
  {y : Site (nn h m k (j + 1))} {a : ℂ} {w : Pts h}

-- Subtract an ordinary difference along each step before summing. With B = 0 this
-- bounds the kernel itself. With B the gauged form it bounds the transport error.
private theorem norm_valKernel_sub_le (hj : j < k) (hμν : μ ≠ ν)
    (w : Pts h) (hs : s < 2 * h + 1) (ht : t < 2 * h + 1)
    (G : Fin 4 × Fin 4 → Form0 N (nn h m k j)) (B : Form1 N (nn h m k j)) (i : Fin 4)
    {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ b : Bond (nn h m k j),
      (∀ z ∈ ({b.site, b.plus} : Set _), z ∈ boxR (up h m k j y) (loD h) (hiD h μ ν) ∧
        z + unit _ (plaqDir μ ν i) ∈ boxR (up h m k j y) (loD h) (hiD h μ ν)) →
      ‖Ad (uG V (up h m k j y) h b.site) (bondGrad a V G (plaqDir μ ν i) b) -
        (B (plaqDir μ ν i) b.plus - B (plaqDir μ ν i) b.site)‖ ≤ D) :
    ‖valKernel a V y μ ν w s t G i - (plaqOrientation i : ℂ) •
      (plaqRestrict (Qstep h m k j 1 B) μ ν y i -
        plaqRestrict B μ ν (readerSite y μ ν w s t) i)‖ ≤ 4 * Lr h * D := by
  let z := up h m k j y
  let κ := plaqDir μ ν i
  let f := B κ
  let p := readerOffset w μ ν i s t
  let g (x : Pts h) (r : ℕ) := readerPath z μ ν i w s t x r
  have hstart : ofs z p = readerSite y μ ν w s t + plaqSite _ μ ν i := by
    unfold p readerOffset
    rw [← ofs_ofs, ofs_sq]
    rfl
  let F (x : Pts h) (r : ℕ) := pathKernel a V (uG V z h) κ (g x r) G -
    (f (ofs z (lineOffset x μ ν i r)) - f (ofs z p))
  have hF (x : Pts h) (r : ℕ) (hr : r < 2 * h + 1) : ‖F x r‖ ≤ (g x r).length * D := by
    obtain ⟨hc, he⟩ := chain_endpt_stair z (lineOffset x μ ν i r - p) [0, 1, 2, 3] p
    rw [offs_perm _ (List.Perm.refl _), add_sub_cancel] at he
    unfold F
    rw [← he]
    exact norm_pathKernel_sub_le hc fun b hb' ↦ hb b (readerPath_mem z hμν i w x hs ht hr hb')
  have hmean := norm_readerMean_le (F := F) (D := D) fun x r hr ↦ by
    refine (norm_add_le_of_le (hF x r hr) (hF _ r hr)).trans ?_
    rw [← add_mul]
    gcongr
    exact_mod_cast length_readerPath_add z hμν i w x hs ht hr
  have hsign : ‖(plaqOrientation i : ℂ)‖ = 1 := by fin_cases i <;> simp [plaqOrientation]
  have hconst : (((2 * h + 1) ^ 5 : ℕ) : ℂ)⁻¹ • (∑ _x : Pts h, ∑ _r ∈ range (2 * h + 1),
      f (ofs z p)) = f (ofs z p) := by
    rw [sum_const, card_univ, sum_const, card_range, ← mul_smul, ← Nat.cast_smul_eq_nsmul ℂ]
    rw [show Fintype.card (Pts h) = (2 * h + 1) ^ 4 by simp [Pts], ← pow_succ,
      inv_smul_smul₀ (Nat.cast_ne_zero.mpr (by positivity))]
  rw [valKernel_apply, ← smul_sub, norm_smul, hsign, one_mul]
  simp only [F, sum_sub_distrib, smul_sub, hconst] at hmean
  simp only [plaqRestrict, Qstep_one_apply_sum, sum_product]
  simpa only [hstart, z, ofs_lineOffset hj] using hmean

/-- The fine plaquette of a reader lies in the box of the coarse plaquette. -/
theorem plaqIn_readerSite (hμν : μ ≠ ν) {y : Site (nn h m k (j + 1))} (w : Pts h)
    (hs : s < 2 * h + 1) (ht : t < 2 * h + 1) :
    PlaqIn (boxR (up h m k j y) (loD h) (hiD h μ ν)) μ ν (readerSite y μ ν w s t) :=
  plaqIn_translate hμν (offP_inM h w) hs ht

/-- The gradient kernel of Supplement `lem:curvature-term` has weight at most `4a₀`.
Only values on the box of the coarse plaquette are needed. -/
theorem norm_valKernel_le (hj : j < k) (hV : V.IsGaugeField) (hμν : μ ≠ ν)
    (a : ℂ) (w : Pts h) (hs : s < 2 * h + 1) (ht : t < 2 * h + 1)
    {G : Fin 4 × Fin 4 → Form0 N (nn h m k j)} {P : ℝ}
    (hG : ∀ q z, z ∈ boxR (up h m k j y) (loD h) (hiD h μ ν) → ‖G q z‖ ≤ P) :
    ‖valKernel a V y μ ν w s t G‖ ≤ 4 * Lr h * (‖a‖ * P) := by
  have hL := Lr_pos h
  have hP : 0 ≤ P := (norm_nonneg _).trans (hG 0 _ (plaqIn_readerSite hμν w hs ht).1)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  have hb (b : Bond (nn h m k j)) (h₁ : b.site ∈ boxR (up h m k j y) (loD h) (hiD h μ ν))
      (h₂ : b.plus ∈ boxR (up h m k j y) (loD h) (hiD h μ ν)) :
      ‖bondGrad a V G (plaqDir μ ν i) b‖ ≤ ‖a‖ * P :=
    norm_bondGrad_le hV a (hG _ _ h₁) (hG _ _ h₂)
  have H := norm_valKernel_sub_le (a := a) (V := V) (y := y) hj hμν w hs ht G 0 i
    (D := ‖a‖ * P) (by positivity) fun b h ↦ by
      simpa [uG, SupportCont.opNorm_Ad_unitary (hol_unitary' V hV _)] using
        hb b (h _ (by simp)).1 (h _ (by simp)).1
  simpa [plaqRestrict] using H

open scoped Classical in
/-- The single-site test for the transpose in Supplement `lem:curvature-term`. -/
theorem norm_valKernel_single_le (hj : j < k) (hV : V.IsGaugeField) (hμν : μ ≠ ν)
    (a : ℂ) (y : Site (nn h m k (j + 1))) (w : Pts h)
    (hs : s < 2 * h + 1) (ht : t < 2 * h + 1) (q : Fin 4 × Fin 4)
    (z : Site (nn h m k j)) (Y : Mat) :
    ‖valKernel a V y μ ν w s t (Pi.single q (Pi.single z Y))‖ ≤
      if z ∈ boxR (up h m k j y) (loD h) (hiD h μ ν) then 4 * Lr h * (‖a‖ * ‖Y‖) else 0 := by
  split_ifs with hz
  · refine norm_valKernel_le hj hV hμν a w hs ht ?_
    intro p x _
    by_cases hp : p = q <;> by_cases hx : x = z <;> simp [hp, hx]
  · have H := norm_valKernel_le (y := y) (G := Pi.single q (Pi.single z Y))
      hj hV hμν a w hs ht (P := 0) fun p x hx ↦ by
        have hne : x ≠ z := fun he ↦ hz (he ▸ hx)
        by_cases hp : p = q <;> simp [hp, hne]
    simpa using H

/-- The kernel at the gradient of a form does not see the form off the bonds of the box
(Supplement `lem:curvature-term`): every step of a reader path has both ends in the box. -/
theorem valKernel_gradU_eq_zero (ha : a ≠ 0) (hμν : μ ≠ ν) {T : Form1 N (nn h m k j)}
    (hT : ∀ ρ z, z ∈ boxR (up h m k j y) (loD h) (hiD h μ ν) →
      z + unit _ ρ ∈ boxR (up h m k j y) (loD h) (hiD h μ ν) → T ρ z = 0)
    (w : Pts h) (hs : s < 2 * h + 1) (ht : t < 2 * h + 1) :
    valKernel a V y μ ν w s t (gradU a V T) = 0 := by
  funext i
  rw [valKernel_apply, Pi.zero_apply]
  refine smul_eq_zero_of_right _ (smul_eq_zero_of_right _ (sum_eq_zero fun x _ ↦
    sum_eq_zero fun r hr ↦ ?_))
  rw [pathKernel_apply]
  refine List.sum_eq_zero fun Z hZ ↦ ?_
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hZ
  have hm := readerPath_mem (up h m k j y) hμν i w x hs ht (mem_range.1 hr) hb
  have h₀ := hm b.site (by simp)
  have h₁ := hm b.plus (by simp)
  rw [bondGrad_gradU ha, bondDiff, hT _ _ h₀.1 h₀.2, hT _ _ h₁.1 h₁.2]
  simp [Ad]

/-- Bond values entering the commutator in Supplement `lem:curvature-term`. -/
theorem valDiff_apply (T : Form1 N (nn h m k j)) (z : Site (nn h m k j)) (i : Fin 4) :
    valDiff V V' T μ ν y z i = pexp (Qstep h m k j V T) V' μ ν y i -
      Ad (uG V (up h m k j y) h z) (pexp T V μ ν z i) := rfl

/-- The linear remainder in the value comparison of Supplement `lem:curvature-term`.
Both the spacing and the reader are fixed before the test field is supplied. -/
def valRem (a : ℂ) (V : Config N (nn h m k j)) (V' : Config N (nn h m k (j + 1)))
    (y : Site (nn h m k (j + 1))) (μ ν : Fin 4) (w : Pts h) (s t : ℕ) :
    Form1 N (nn h m k j) →ₗ[ℂ] Fin 4 → Mat where
  toFun T := valDiff V V' T μ ν y (readerSite y μ ν w s t) -
    valKernel a V y μ ν w s t (gradULinearMap a V T)
  map_add' T S := by
    funext i
    simp only [map_add, valDiff_apply, Pi.sub_apply, Pi.add_apply, pexp_add, Ad_add]
    abel
  map_smul' c T := by
    funext i
    simp only [map_smul, RingHom.id_apply, valDiff_apply, Pi.sub_apply, Pi.smul_apply, pexp_smul,
      Ad_smul, smul_sub]

/-- Evaluation rule for the difference in `commRestFun_apply` (Supplement
`lem:curvature-term`). -/
theorem valRem_apply (T : Form1 N (nn h m k j)) :
    valRem a V V' y μ ν w s t T = valDiff V V' T μ ν y (readerSite y μ ν w s t) -
      valKernel a V y μ ν w s t (gradU a V T) := by
  simp only [valRem, LinearMap.coe_mk, AddHom.coe_mk, gradULinearMap_apply]

/-- Exact linear comparison at a reader of `eq:two-form-average` (Supplement
`lem:curvature-term`). The identity requires no smallness or support condition. -/
theorem valDiff_eq_valKernel_add_valRem (a : ℂ) (T : Form1 N (nn h m k j)) :
    valDiff V V' T μ ν y (readerSite y μ ν w s t) =
      valKernel a V y μ ν w s t (gradU a V T) + valRem a V V' y μ ν w s t T := by
  rw [valRem_apply, add_sub_cancel]

private theorem norm_pexp_sub_le {U : Config N n} {u : Site n → GLN} {x : Site n}
    {A B : Form1 N n} {d D M : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1 / 2) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hμ : ‖((U.gauge u μ x) : Mat) - 1‖ ≤ d) (hν : ‖((U.gauge u ν x) : Mat) - 1‖ ≤ d)
    (hA : ∀ i, ‖plaqRestrict (AdF1 u A) μ ν x i - plaqRestrict B μ ν x i‖ ≤ D)
    (hB : ∀ ρ z, ‖B ρ z‖ ≤ M) (i : Fin 4) :
    ‖Ad (u x) (pexp A U μ ν x i) - (plaqOrientation i : ℂ) • plaqRestrict B μ ν x i‖ ≤
      4 * d * (M + D) + D := by
  have h₀ := le_add_of_nonneg_left (show 0 ≤ 4 * d * (M + D) by positivity) (a := D)
  have had (P : GLN) (hp : ‖(P : Mat) - 1‖ ≤ d) (j : Fin 4) :
      ‖Ad P (plaqRestrict (AdF1 u A) μ ν x j) - plaqRestrict B μ ν x j‖ ≤
        4 * d * (M + D) + D := by
    have hn : ‖plaqRestrict (AdF1 u A) μ ν x j‖ ≤ M + D :=
      (norm_le_norm_add_norm_sub' _ _).trans (add_le_add (hB _ _) (hA j))
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add ((norm_Ad_sub_le_of_norm_sub_one_le P _ hp hd').trans ?_) (hA j))
    gcongr
  have he := congrFun (SFCov.pexp_gauge A U u μ ν x) i
  rw [← he]
  fin_cases i
  · simpa [pexp, plaqOrientation] using (hA 0).trans h₀
  · simpa [pexp, plaqOrientation] using had _ hμ 1
  · simpa [pexp, plaqOrientation, Ad_neg, neg_add_eq_sub, norm_sub_rev] using had _ hν 2
  · simpa [pexp, plaqOrientation, neg_add_eq_sub, norm_sub_rev] using (hA 3).trans h₀

private theorem norm_bondGrad_sub_le {U : Config N n} {u : Site n → GLN} {b : Bond n}
    {T B : Form1 N n} {κ : Fin 4} {d M : ℝ} (ha : a ≠ 0) (hd : 0 ≤ d) (hd' : d ≤ 1 / 4)
    (hW : ∀ ρ z, z ∈ ({b.site, b.plus} : Set _) → z + unit _ ρ ∈ ({b.site, b.plus} : Set _) →
      ‖((U.gauge u ρ z) : Mat) - 1‖ ≤ d)
    (hB : ∀ z ∈ ({b.site, b.plus} : Set _), B κ z = Ad (u z) (T κ z)) (hM : ‖B κ b.plus‖ ≤ M) :
    ‖Ad (u b.site) (bondGrad a U (gradU a U T) κ b) - (B κ b.plus - B κ b.site)‖ ≤
      8 * d * M := by
  rw [bondGrad_gradU ha, bondDiff, Ad_sub, ← hB b.site (by simp), sub_sub_sub_cancel_right,
    ← Ad_gauge _ _ (u b.plus), ← Config.val_gauge, ← hB b.plus (by simp)]
  have h : ‖Ad ((U.gauge u).val b) (B κ b.plus) - B κ b.plus‖ ≤ 8 * d * ‖B κ b.plus‖ := by
    cases b with
    | mk x ρ pos =>
      cases pos
      · exact norm_Ad_inv_sub_le_of_norm_sub_one_le _ _
          (hW ρ (x - unit _ ρ) (by simp [Bond.plus]) (by simp)) hd'
      · refine (norm_Ad_sub_le_of_norm_sub_one_le _ _ (hW ρ x (by simp) (by simp [Bond.plus]))
          (by linarith)).trans ?_
        gcongr
        norm_num
  exact h.trans (mul_le_mul_of_nonneg_left hM (by positivity))

private theorem exists_norm_pexp_Qstep_sub_le (N h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ}, 4 * h + 4 ≤ nn h m k j →
      ∀ {W : Config N (nn h m k j)} {U : Config N (nn h m k (j + 1))}
        {u : Site (nn h m k (j + 1)) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
        {A : Form1 N (nn h m k (j + 1))}
        {B : Form1 N (nn h m k j)} {d M : ℝ} {y : Site (nn h m k (j + 1))} {μ ν : Fin 4},
      0 ≤ d → d ≤ c → 0 ≤ M →
      (∀ ρ z, ‖(W ρ z : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ d) → (∀ ρ z, ‖B ρ z‖ ≤ M) →
      U.gauge u μ y = avgM W (up h m k j y) μ h →
      U.gauge u ν y = avgM W (up h m k j y) ν h →
      (∀ i, plaqRestrict (AdF1 u A) μ ν y i = plaqRestrict (Qstep h m k j W B) μ ν y i) →
      ∀ i, ‖Ad (u y) (pexp A U μ ν y i) -
        (plaqOrientation i : ℂ) • plaqRestrict (Qstep h m k j 1 B) μ ν y i‖ ≤ C * d * M := by
  obtain ⟨c, C, hc, hC, hQ⟩ := exists_norm_Qstep_sub_Qstep_one_le N h
  have hL := Lr_pos h
  refine ⟨min c (1 / (1024 * Lr h)), 160 * Lr h * (1 + C * c) + C,
    by positivity, by positivity, ?_⟩
  intro m k j hn W U u A B d M y μ ν hd hdc hM hW hB hμ hν hA i
  obtain ⟨hdc, hdL⟩ := le_min_iff.mp hdc
  rw [le_div_iff₀ (by positivity), mul_comm] at hdL
  have hμ' := (norm_avgM_sub_one_le (up h m k j y) μ hW hdL).2
  have hν' := (norm_avgM_sub_one_le (up h m k j y) ν hW hdL).2
  rw [← hμ] at hμ'
  rw [← hν] at hν'
  have hdiff (l : Fin 4) : ‖plaqRestrict (AdF1 u A) μ ν y l -
      plaqRestrict (Qstep h m k j 1 B) μ ν y l‖ ≤ C * d * M := by
    rw [hA]
    exact hQ hn hdc hM hW hB _ _
  refine (norm_pexp_sub_le (by positivity) (by linarith) (by positivity) hM hμ' hν'
    hdiff (norm_Qstep_one_apply_le hB) i).trans ?_
  calc
    _ ≤ 4 * (40 * (Lr h * d)) * (M + C * c * M) + C * d * M := by gcongr
    _ = _ := by ring

/-- Uniform local estimate for the linear remainder in Supplement `lem:curvature-term`.
Only the two coarse transports based at `y` need to agree with the average. -/
theorem exists_norm_valRem_le (N h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ}, j < k → 4 * h + 4 ≤ nn h m k j →
      ∀ {V : Config N (nn h m k j)} {V' : Config N (nn h m k (j + 1))}, V.IsGaugeField →
      ∀ {a : ℂ} {ω M : ℝ} {μ ν : Fin 4} {y : Site (nn h m k (j + 1))}
        {T : Form1 N (nn h m k j)}, a ≠ 0 → μ ≠ ν → 0 ≤ ω → ω ≤ c →
      PlaqBoundHS V (boxR (up h m k j y) (loD h) (hiD h μ ν)) ω →
      V' μ y = avgM V (up h m k j y) μ h → V' ν y = avgM V (up h m k j y) ν h →
      (∀ ρ z, z ∈ boxR (up h m k j y) (loD h) (hiD h μ ν) →
        z + unit _ ρ ∈ boxR (up h m k j y) (loD h) (hiD h μ ν) → ‖T ρ z‖ ≤ M) →
      ∀ w : Pts h, ∀ s < 2 * h + 1, ∀ t < 2 * h + 1, ‖valRem a V V' y μ ν w s t T‖ ≤
        C * ω * M := by
  obtain ⟨c, C, hc, hC, hQ⟩ := exists_norm_pexp_Qstep_sub_le N h
  obtain ⟨c', hc', hsmall⟩ :=
    exists_axialGauge_threshold N h (lt_min hc (by norm_num : (0 : ℝ) < 1 / 4))
  have hL := Lr_pos h
  refine ⟨c', (C + 4 + 32 * Lr h) * ((8 * h + 2 : ℕ) * Real.sqrt N), hc', by positivity, ?_⟩
  intro m k j hj hn V V' hV a ω M μ ν y T ha hμν hω hωc hP hμ hν hT w s hs t ht
  have hM : 0 ≤ M := (norm_nonneg _).trans
    (hT μ _ (plaqIn_readerSite hμν w hs ht).1 (plaqIn_readerSite hμν w hs ht).2.1)
  let R := boxR (up h m k j y) (loD h) (hiD h μ ν)
  let u := uG V (up h m k j y) h
  let u' := fun z ↦ u (up h m k j z)
  let d : ℝ := (8 * h + 2 : ℕ) * (Real.sqrt N * ω)
  have hd : 0 ≤ d := by unfold d; positivity
  obtain ⟨hdc, hreg⟩ := hsmall ω hω hωc
  obtain ⟨hdc, hd'⟩ := le_min_iff.mp hdc
  obtain ⟨W, B, hW, hW₁, hB, hB₁⟩ := exists_axialGauge_form hn hV hω hP hM
    (fun ρ ↦ {z | z ∈ R ∧ z + unit _ ρ ∈ R}) fun ρ z hz ↦ hT ρ z hz.1 hz.2
  -- Compare the coarse plaquette to the straight average in the axial gauge.
  have hu (z) : (u z : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    hol_unitary' V hV _
  have hu' : u' y = 1 := uG_base V hn _
  have hy : PlaqIn {z | RegB (up h m k j z) h ⊆ R} μ ν y :=
    regB_corners_subset_boxR hj hμν y
  have edge (ρ) (he : V' ρ y = avgM V (up h m k j y) ρ h)
      (hz : RegB (up h m k j (y + unit _ ρ)) h ⊆ R) :
      V'.gauge u' ρ y = avgM W (up h m k j y) ρ h := by
    rw [Config.gauge, he, avgM_eq_of_gauge (by omega) hW hy.1 (cPlus_up hj y ρ ▸ hz),
      cPlus_up hj]
  have avg (ρ z) (hz : RegB (up h m k j z) h ⊆ R)
      (hz' : RegB (up h m k j (z + unit _ ρ)) h ⊆ R) :
      AdF1 u' (Qstep h m k j V T) ρ z = Qstep h m k j W B ρ z :=
    (Qlin_eq_of_gauge (by omega) hV hu hreg hP hW hz (cPlus_up hj z ρ ▸ hz')
      (B := B) (A := T) fun ρ z h₄ h₅ ↦ hB ρ z ⟨h₄, h₅⟩).symm
  have coarse := hQ hn (A := Qstep h m k j V T) hd hdc hM hW₁ hB₁
    (edge μ hμ hy.2.1) (edge ν hν hy.2.2.1) (hy.plaqRestrict_eq avg)
  -- The fine plaquette in the same gauge.
  let z := readerSite y μ ν w s t
  have hz : PlaqIn R μ ν z := plaqIn_translate hμν (offP_inM h w) hs ht
  have gaugeBound (ρ x) (hx : x ∈ R) (hx' : x + unit _ ρ ∈ R) :
      ‖(V.gauge u ρ x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ d := by
    rw [hW ρ x hx hx']
    exact hW₁ _ _
  have fine (i : Fin 4) := norm_pexp_sub_le (A := T) (B := B) hd (by unfold d; linarith)
    (D := 0) le_rfl hM (gaugeBound μ z hz.1 hz.2.1) (gaugeBound ν z hz.1 hz.2.2.1) (by
      intro l
      rw [hz.plaqRestrict_eq (A := AdF1 u T) (B := B)
        (fun ρ x hx hx' ↦ (hB ρ x ⟨hx, hx'⟩).symm), sub_self, norm_zero]) hB₁ i
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  have path := norm_valKernel_sub_le (a := a) (V := V) (y := y) hj hμν w hs ht
    (gradU a V T) B i (D := 8 * d * M) (by positivity) fun b hb ↦ by
      refine norm_bondGrad_sub_le ha hd hd' (u := u) ?_ (fun x hx ↦ hB _ x (hb x hx)) (hB₁ _ _)
      intro ρ x hx hx'
      exact gaugeBound ρ x (hb x hx).1 (hb _ hx').1
  have co := coarse i
  rw [hu', Ad_one] at co
  rw [valRem_apply, Pi.sub_apply, valDiff_apply]
  refine le_trans (le_of_eq (congrArg norm ?_))
    ((norm_sub_le_of_le (norm_sub_le_of_le co (fine i)) path).trans_eq ?_)
  · rw [smul_sub]
    abel
  · unfold d
    ring

end MultiscaleAverages

end CoreLean
