module

public import CoreLean.WilsonLoop.Core.MovedFamilyAssembly
import CoreLean.CubeAsm2
import CoreLean.LAStepTop
import CoreLean.WilsonLoop.Core.CurrentRemainderOn
import CoreLean.WilsonLoop.Core.ExplicitCover
import CoreLean.WilsonLoop.Core.Formations
import CoreLean.WilsonLoop.Core.TrivialPairMembership

/-!
# The moved forms of a regular family at one point

The proof of Supplement `lem:moved-families` at one parameter `z`, for a form `B` on `X'⁺`:
the forms of the moved pairs on `X'⁺` and their pull-backs on `X'`, the image `Y''` of the
moved form under the first average, and property (ii) of `def:regular-families` for the moved
forms.

## Main statements

* `IsLocalShift.divergenceFormsOn_plusDomain_of_sub`: the forms of a second entry moved by an
  increment of known size, on `X'⁺` at the scale `j` (`eq:moved-forms`).
* `IsLocalShift.divergenceFormsOn_pullForms_of_sub`: their pull-backs on `X'`
  (`lem:regular-averages`(i)).
* `IsLocalShift.IsRegularFamily.hasCurvatureMoveBound`: the increment of the forms
  (`eq:moved-forms`) at any exponent, from the base on `X'⁺`.
* `IsLocalShift.IsRegularFamily.isRegularPoint_curvatureMove`: the moved forms at one point are a
  point of a regular family of the scale `j` on `X'`, and `Y_U(A'') - Y_U(A')` has the three
  numbers `7Cρ`.

## References

Supplement `lem:moved-families`, `def:regular-families`, `eq:moved-forms`, `eq:pull-back`,
`lem:regular-averages`, `lem:product-field`. Core `prop:space-stability`.
-/

@[expose] public section

noncomputable section

open Set Metric
open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceOperators MultiscaleAverages RetainedSmallField
  RetainedVariational PairConcrete LatticePaths WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

namespace Lattices.SeqDom.IsLocalShift

variable [NeZero N] {hG : G.LieInput} {A : SeqDom} {s : A.IsLocalShift}
  {QA : PairSetting hG A} {QB : PairSetting hG s.fine}
  {R : SeqDom} {P : DerivedConstants hG R.L} {a₆ c₁₅ C c : ℝ}
  {n j : ℕ} {X X' : Set (Tor (ellT A.L A.mT))} {α₀ α₁ αr α₀' α₁' ρ β γ γ' : ℝ}
  {U : Config N (SequenceAverages.N0 s.fine)} {F : ℂ → BaseForms N s.fine}

/-! ### The forms of the moved pairs and their pull-backs -/

/-- **The forms of a moved second entry on `X'⁺`** (Supplement `lem:moved-families`,
`eq:moved-forms`): forms of the second entry of `F₀` of the size `γ` on `X⁺` at the scale `n`,
and forms of the increment `F' - F₀` of the size `γ'` on `X'⁺` at the scale `j ≤ n`, give forms
of the second entry of `F'` of the size `(a_j/a_n)γ + γ'` on `X'⁺`. -/
theorem divergenceFormsOn_plusDomain_of_sub (hβ : 0 ≤ β) (hXX : X' ⊆ X) (hjn : j ≤ n)
    {F₀ F' : BaseForms N s.fine}
    (hF : DivergenceFormsOn s.fine hG β (plusDomain A X) U (n + 1) γ (F₀.second U) F₀.K F₀.ψ F₀.p)
    (hD : DivergenceFormsOn s.fine hG β (plusDomain A X') U (j + 1) γ'
      (F'.second U - F₀.second U) (F'.K - F₀.K) (F'.ψ - F₀.ψ) (F'.p - F₀.p)) :
    DivergenceFormsOn s.fine hG β (plusDomain A X') U (j + 1)
      (sp A.L A.k j / sp A.L A.k n * γ + γ') (F'.second U) F'.K F'.ψ F'.p :=
  (DivergenceFormsOn.restrict_scale (S := s.fine) hβ (cthickening_subset_of_subset _ hXX)
    (by omega) (le_of_eq (by rw [sp_fine_succ, sp_fine_succ])) hF).of_sub hD

omit [NeZero N] in
/-- The second entry of the pull-back of `F'` minus that of `F₀` is the second entry of the
pull-back of the forms `F' - F₀` (Supplement `eq:pull-back`: `Π` is linear). -/
theorem pullForms_second_sub (U : Config N (SequenceAverages.N0 s.fine))
    (Lt : Form1 N (SequenceAverages.N0 s.fine) →ₗ[ℂ] Form1 N (SequenceAverages.N0 A))
    (F₀ F' : BaseForms N s.fine) (V : Config N (SequenceAverages.N0 A)) :
    (s.pullForms U Lt F').second V - (s.pullForms U Lt F₀).second V =
      Ds2 (aC A) V (firstQ2 U (F'.K - F₀.K)) + D0 (aC A) V (firstQp U (F'.ψ - F₀.ψ)) +
        Lt (F'.p - F₀.p) := by
  have hK : Ds2 (aC A) V (firstQ2 U (F'.K - F₀.K)) =
      Ds2 (aC A) V (firstQ2 U F'.K) - Ds2 (aC A) V (firstQ2 U F₀.K) := by
    exact (congrArg (Ds2 (aC A) V) (map_sub (firstQ2 U) _ _)).trans (Ds2_sub _ _ _ _)
  have hψ : D0 (aC A) V (firstQp U (F'.ψ - F₀.ψ)) =
      D0 (aC A) V (firstQp U F'.ψ) - D0 (aC A) V (firstQp U F₀.ψ) := by
    exact (congrArg (D0 (aC A) V) (map_sub (firstQp U) _ _)).trans (map_sub (D0L (aC A) V) _ _)
  funext μ x
  simp only [BaseForms.second, pullForms_K, pullForms_ψ, pullForms_p, Pi.add_apply, Pi.sub_apply]
  rw [hK, hψ, map_sub]
  simp only [Pi.sub_apply]
  abel

/-- **The pull-backs of the moved forms on `X'`** (Supplement `lem:moved-families`, from
`lem:regular-averages`(i)): forms of the pulled-back second entry of `F₀` of the size `γ` on `X`
at the scale `n`, and forms of the increment `F' - F₀` of the size `γ'` on `X'⁺` at the scale
`j ≤ n`, give forms of the pulled-back second entry of `F'` of the size `(a_j/a_n)γ + 2Cγ'` on
`X'`. -/
theorem divergenceFormsOn_pullForms_of_sub (hR : RegularAverageConstants G A.L C c)
    (hset : IsRegularAverageSetting G s j X' U αr) (hαrc : αr ≤ c)
    (hαrN : Real.sqrt N * αr ≤ 1 / 512) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hXX : X' ⊆ X) (hjn : j ≤ n) {F₀ F' : BaseForms N s.fine}
    (hF : DivergenceFormsOn A hG β X (s.twoRunAverage U) n γ
      ((s.pullForms U (s.torusLiftT U) F₀).second (s.twoRunAverage U))
      (s.pullForms U (s.torusLiftT U) F₀).K (s.pullForms U (s.torusLiftT U) F₀).ψ
      (s.pullForms U (s.torusLiftT U) F₀).p)
    (hD : DivergenceFormsOn s.fine hG β (plusDomain A X') U (j + 1) γ'
      (F'.second U - F₀.second U) (F'.K - F₀.K) (F'.ψ - F₀.ψ) (F'.p - F₀.p)) :
    DivergenceFormsOn A hG β X' (s.twoRunAverage U) j (sp A.L A.k j / sp A.L A.k n * γ + 2 * C * γ')
      ((s.pullForms U (s.torusLiftT U) F').second (s.twoRunAverage U))
      (s.pullForms U (s.torusLiftT U) F').K (s.pullForms U (s.torusLiftT U) F').ψ
      (s.pullForms U (s.torusLiftT U) F').p := by
  refine (hF.restrict_scale hβ.1.le hXX hjn le_rfl).of_sub ?_
  have hK : (s.pullForms U (s.torusLiftT U) F').K - (s.pullForms U (s.torusLiftT U) F₀).K =
      firstQ2 U (F'.K - F₀.K) := by
    rw [pullForms_K, pullForms_K]
    exact (map_sub _ _ _).symm
  have hψ : (s.pullForms U (s.torusLiftT U) F').ψ - (s.pullForms U (s.torusLiftT U) F₀).ψ =
      firstQp U (F'.ψ - F₀.ψ) := by
    rw [pullForms_ψ, pullForms_ψ]
    exact (map_sub _ _ _).symm
  have hp : (s.pullForms U (s.torusLiftT U) F').p - (s.pullForms U (s.torusLiftT U) F₀).p =
      s.torusLiftT U (F'.p - F₀.p) := by
    rw [pullForms_p, pullForms_p, map_sub]
  rw [pullForms_second_sub, hK, hψ, hp]
  exact divergenceFormsOn_pullForms s hR hG hset hαrc hαrN hβ hD

/-! ### The increment of the forms -/

omit [NeZero N] in
/-- The restriction of the form zero reads zero everywhere. -/
theorem formValue_restrictPair_zero {S : SeqDom} (Y : Set (Tor (ellT S.L S.mT)))
    (V : Config N (SequenceAverages.N0 S)) : formValue S Y (restrictPair S Y V 0).2 = 0 := by
  funext μ x
  simp only [restrictPair, restrictForm, formValue, Pi.zero_apply, dite_eq_ite, ite_self]

omit [NeZero N] in
/-- `a_j/a_n ≤ 1/L` for `j < n`. -/
theorem sp_div_sp_le_inv (S : SeqDom) {j n : ℕ} (hjn : j < n) :
    sp S.L S.k j / sp S.L S.k n ≤ 1 / S.L := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hp : (S.L : ℝ) ^ j * S.L ≤ (S.L : ℝ) ^ n := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ hL hjn
  rw [sp_ratio S.L S.k j n S.Lpos, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact hp

/-- **The increment of the forms** (Supplement `lem:moved-families`, `eq:moved-forms`) at the
exponent `β` of the norms, for `ρ ≤ α₁/14`: the base `F z` on `X'⁺` satisfies the conditions
(i)–(iii) of `def:pair-space` with the second entry `0` at any exponent, with the numbers
`3rα₀' + r²α_r + 10rα₁'` and `rα₁'`, `r = a_j/a_{n+1} ≤ 1/28`. -/
theorem IsRegularFamily.hasCurvatureMoveBound [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    {Lt : Form1 N (SequenceAverages.N0 s.fine) →ₗ[ℂ] Form1 N (SequenceAverages.N0 A)}
    (h : s.IsRegularFamily QA QB Lt (n + 1) X α₀' α₁' αr U F) (hX : IsLocDomain A (n + 1) X)
    (hX' : IsLocDomain A j X') (hXX : X' ⊆ X) (hj₁ : 1 ≤ j) (hjn : j ≤ n) (hnk : n + 1 ≤ A.k)
    (hL : 28 ≤ A.L) (hα₀' : 0 ≤ α₀') (hα₁' : 0 ≤ α₁') (hαr₀ : 0 ≤ αr)
    (hα₀ : α₀ ≤ spaceStabilityC13 N / 2) (hα₁ : α₁ ≤ spaceStabilityC13 N / 2)
    (hαr : αr + 11 * α₁ ≤ spaceStabilityC13 N)
    (h₀ : 6 * (sp A.L A.k j / sp A.L A.k (n + 1)) * α₀' ≤ α₀)
    (h₁ : 14 * (sp A.L A.k j / sp A.L A.k (n + 1)) * α₁' ≤ α₁) (hρ : 0 ≤ ρ) (hρ₁ : 14 * ρ ≤ α₁)
    (hβ : β ∈ Ioo (0 : ℝ) 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 4)
    {B : Form1 N (SequenceAverages.N0 s.fine)}
    (hBm : ∀ μ, ∀ x ∈ bondsOf (fineSet s.fine (plusDomain A X')) μ, B μ x ∈ G.lieC)
    (hB : FieldBounds s.fine (plusDomain A X') (j + 1) U β ρ B) :
    (F z).HasCurvatureMoveBound (S := s.fine) hG (plusDomain A X') (j + 1) U β ρ B := by
  have hr₀ : 0 ≤ sp A.L A.k j / sp A.L A.k (n + 1) :=
    (div_pos (Lattices.sp_pos A.Lpos _) (Lattices.sp_pos A.Lpos _)).le
  have hr : sp A.L A.k j / sp A.L A.k (n + 1) ≤ 1 / 28 :=
    (sp_div_sp_le_inv A (by omega)).trans (one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast hL))
  have hr₂ : (sp A.L A.k j / sp A.L A.k (n + 1)) ^ 2 * αr ≤ (1 / 28) ^ 2 * αr :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr₀ hr 2) hαr₀
  have hc₁₃ := spaceStabilityC13_le (N := N)
  have hsN := sqrt_mul_spaceStabilityC13_le (N := N)
  have hs : 0 ≤ (sp A.L A.k j / sp A.L A.k (n + 1)) ^ 2 * αr +
      10 * (sp A.L A.k j / sp A.L A.k (n + 1)) * α₁' :=
    add_nonneg (mul_nonneg (pow_nonneg hr₀ 2) hαr₀)
      (mul_nonneg (mul_nonneg (by norm_num) hr₀) hα₁')
  have hsm : Real.sqrt N * (3 * (sp A.L A.k j / sp A.L A.k (n + 1)) * α₀' +
      ((sp A.L A.k j / sp A.L A.k (n + 1)) ^ 2 * αr +
        10 * (sp A.L A.k j / sp A.L A.k (n + 1)) * α₁')) ≤ 1 / 512 := by
    refine (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)).trans hsN
    linarith only [h₀, h₁, hr₂, hα₀, hα₁, hαr, spaceStabilityC13_pos (N := N)]
  have hρs : 512 * Real.sqrt N * ρ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (show ρ ≤ spaceStabilityC13 N by
      linarith only [hρ₁, hα₁, hαr, hρ]) (Real.sqrt_nonneg N)
    linarith only [this, hsN]
  have hq := (h.pairConditions_plusDomain hX hX' hXX hj₁ hjn hnk hL (le_add_of_nonneg_right hs)
    (le_add_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) hr₀) hα₀')) le_rfl hsm
    (by linarith only [h₁, hα₁, hc₁₃]) hz).withExponent hβ.1 hβ.2
    ((formValue_restrictPair_zero _ _).symm ▸ isOfSize_zero hG β _ _ _ le_rfl)
  simpa only [PairSetting.withExponent_βd] using
    BaseForms.hasCurvatureMoveBound_of_pairConditions hG (by rw [fine_k]; omega) (F z) U hq hsm
      (by linarith only [h₁, hα₁, hc₁₃]) hρ hρs B hBm
      (by simpa only [PairSetting.withExponent_βd] using hB)

/-! ### The moved forms at one point -/

omit [NeZero N] in
/-- The consequences of `ρ ≤ c_mf min(α₀, α₁)` (`movedFamilyRadius_bounds`) used for the moved
forms: `14ρ ≤ α₁`, `ρ ≤ c₁₅ min(α₀, α₁)` and `C'₂₂ρ ≤ α₀/4`. -/
theorem le_of_movedFamilyRadius (hC : 1 ≤ C) (hρ : 0 ≤ ρ)
    (hρC : 14 * C * ρ ≤ min (c₁₅ * min α₀ α₁ / 2) α₁)
    (hρD : 2 * C * movedFormsConstant N * ρ ≤ α₀ / 2) :
    14 * ρ ≤ α₁ ∧ ρ ≤ c₁₅ * min α₀ α₁ ∧ movedFormsConstant N * ρ ≤ α₀ / 4 :=
  have hD : 0 ≤ movedFormsConstant N := add_nonneg spaceStabilityC22_pos.le (by positivity)
  ⟨by nlinarith only [hρC, min_le_right (c₁₅ * min α₀ α₁ / 2) α₁, hρ, hC],
    by nlinarith only [hρC, min_le_left (c₁₅ * min α₀ α₁ / 2) α₁, hρ, hC],
    by nlinarith only [hρD, hC, mul_nonneg hD hρ]⟩

/-- `Y_U(A'') - Y_U(A')` with the three numbers `6Cρ + ` the remainder is within `7Cρ` when
`4(2σ + 4ρ) ≤ 1` (Supplement `lem:moved-families`, the image under `P`). -/
theorem fieldBounds_firstMovedField_sub_le (hR : RegularAverageConstants G A.L C c)
    (hset : IsRegularAverageSetting G s j X' U αr) (hαrc : αr ≤ c) (hβ : β ∈ Ioo (0 : ℝ) 1)
    {A' Z : Form1 N (SequenceAverages.N0 s.fine)} {σ : ℝ} (hρ : 0 ≤ ρ)
    (hA' : sp A.L A.k j * sup1On s.fine (plusDomain A X') A' +
      sp A.L A.k j ^ 2 * supGradOn s.fine (plusDomain A X') U A' ≤ σ)
    (hZ : FieldBounds s.fine (plusDomain A X') (j + 1) U β (2 * ρ) Z)
    (hsmall : 2 * σ + 4 * ρ ≤ c) (hs : 4 * (2 * σ + 4 * ρ) ≤ 1) :
    FieldBounds A X' j (s.twoRunAverage U) β (7 * C * ρ)
      (firstMovedField U (aC s.fine) (A' + Z) - firstMovedField U (aC s.fine) A') := by
  refine (fieldBounds_firstMovedField_sub s hR hset hαrc hβ hA' hZ hsmall).of_le ?_
  have hsp := Lattices.sp_pos (k := A.k) A.Lpos j
  have hx₁ : (a0 A / sp A.L A.k j) ^ (1 - β) ≤ 1 :=
    Real.rpow_le_one (div_nonneg (a0_pos (S := A)).le hsp.le)
      ((div_le_one hsp).2 (a0_le_sp j)) (by linarith only [hβ.2])
  have hσ : 0 ≤ σ := le_trans (add_nonneg (mul_nonneg hsp.le (supOn_nonneg fun _ ↦ norm_nonneg _))
    (mul_nonneg (sq_nonneg _) (supOn_nonneg fun _ ↦ norm_nonneg _))) hA'
  have hm : (a0 A / sp A.L A.k j) ^ (1 - β) * (4 * (2 * σ + 4 * ρ)) ≤ 1 :=
    (mul_le_mul hx₁ hs (by linarith only [hσ, hρ]) zero_le_one).trans_eq (one_mul 1)
  have hCρ : 0 ≤ C * ρ := mul_nonneg (zero_le_one.trans hR.one_le) hρ
  linarith only [mul_le_mul_of_nonneg_left hm hCρ]

/-! ### Scale bounds for the moved forms -/

omit [NeZero N] in
/-- The spacing ratio in Supplement `lem:moved-families` lies in `[0, 1/28]`, including at
`j = n`. -/
theorem sp_div_sp_succ_mem_Icc (A : SeqDom) {j n : ℕ} (hL : 28 ≤ A.L) (hjn : j ≤ n) :
    sp A.L A.k j / sp A.L A.k (n + 1) ∈ Icc (0 : ℝ) (1 / 28) :=
  ⟨(div_pos (Lattices.sp_pos A.Lpos _) (Lattices.sp_pos A.Lpos _)).le,
    (sp_div_sp_le_inv A (Nat.lt_succ_of_le hjn)).trans
      (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hL))⟩

omit [NeZero N] in
/-- In Supplement `lem:moved-families` the rescaled bounds for the field and its gradient
are both at most `r α₁'`, which is at most `α₁/14`. -/
private theorem movedFamily_scale_bounds {r : ℝ} (hr : r ∈ Icc (0 : ℝ) (1 / 28))
    (hα₁' : 0 ≤ α₁') (h₁ : 14 * r * α₁' ≤ α₁) :
    r * α₁' ≤ α₁ / 14 ∧ r ^ 2 * α₁' ≤ r * α₁' :=
  ⟨by linarith only [h₁],
    mul_le_mul_of_nonneg_right (sq_le hr.1 (hr.2.trans (by norm_num))) hα₁'⟩

/-- The base of a regular family on the smaller domain and the two smallness bounds used
for the pull-back in Supplement `lem:moved-families` and `lem:regular-averages`. -/
private theorem IsRegularFamily.regularAverageSetting_of_moved_conditions
    {Lt : Form1 N (SequenceAverages.N0 s.fine) →ₗ[ℂ] Form1 N (SequenceAverages.N0 A)}
    (h : s.IsRegularFamily QA QB Lt n X α₀' α₁' αr U F)
    (hα₁ : 0 ≤ α₁) (hαr₀ : 0 ≤ αr) (hαr : αr + 11 * α₁ ≤ min (spaceStabilityC13 N) c)
    (hXX : X' ⊆ X) (hX' : IsLocDomain A j X') (hj₁ : 1 ≤ j) (hjn : j ≤ n) (hnk : n ≤ A.k) :
    IsRegularAverageSetting G s j X' U αr ∧ αr ≤ c ∧ Real.sqrt N * αr ≤ 1 / 512 := by
  have hsmall : αr ≤ min (spaceStabilityC13 N) c :=
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) hα₁)).trans hαr
  obtain ⟨h₁₃, hc⟩ := le_min_iff.mp hsmall
  exact ⟨h.isRegularAverageSetting hαr₀ hXX hX' hj₁ hjn hnk, hc,
    (mul_le_mul_of_nonneg_left h₁₃ (Real.sqrt_nonneg _)).trans sqrt_mul_spaceStabilityC13_le⟩

/-- For an old field bound `τ ≤ α₁/14`, the moved field bound `τ + 2ρ` and the smallness
conditions for the remainder at `σ = 2τ` in Supplement `lem:moved-families`. -/
private theorem movedFamily_field_bounds {τ : ℝ} (hτ : τ ≤ α₁ / 14) (hρ₁ : 14 * ρ ≤ α₁)
    (hα₁ : 0 ≤ α₁) (hc : α₁ ≤ c / 11) (h₁₃ : α₁ ≤ spaceStabilityC13 N / 2) :
    τ + 2 * ρ ≤ α₁ ∧ 2 * (2 * τ) + 4 * ρ ≤ c ∧ 4 * (2 * (2 * τ) + 4 * ρ) ≤ 1 := by
  have hs : 2 * (2 * τ) + 4 * ρ ≤ α₁ := by linarith only [hτ, hρ₁, hα₁]
  exact ⟨by linarith only [hτ, hρ₁, hα₁], by linarith only [hs, hc, hα₁],
    by linarith only [hs, h₁₃, spaceStabilityC13_le (N := N)]⟩

/-- **The moved forms at one point** (Supplement `lem:moved-families` at a parameter `z`, for a
form `B` on `X'⁺` with values in `𝔤^c` and three numbers at most `ρ`): the moved forms are a point
of a regular family of the scale `j` on `X'` (property (ii) of `def:regular-families`); their pair
on `X'` is the moved pair `eq:moved-pair`; `A'' - A'` has the three numbers `2ρ` and
`Y_U(A'') - Y_U(A')` the three numbers `7Cρ`; and the increment of the forms has the size
`C'₂₂ρ` (`eq:moved-forms`). The numbers `ρ` are those of the constant `c_mf`
(`movedFamilyRadius_bounds`). -/
theorem IsRegularFamily.isRegularPoint_curvatureMove [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hS : SpaceStabilityConstants hG R P a₆ c₁₅)
    (ha₆ : a₆ ≤ spaceStabilityC13 N / 2) (hR : RegularAverageConstants G A.L C c)
    (hV : RegularAverageValues G A.L c) (hAL : A.L = R.L) (hL : 28 ≤ A.L)
    (hPA : QA.P.SameNumbers P) (hPB : QB.P.SameNumbers P)
    (hβAB : QA.βd = QB.βd) (hϱA : QA.P.ϱ ≤ QA.layer.ϱb) (hϱB : QB.P.ϱ ≤ QB.layer.ϱb)
    (hmA : 2 * (27 + A.L) * A.L ^ QA.mc ≤ A.L ^ A.mM)
    (hmB : 2 * (27 + A.L) * A.L ^ QB.mc ≤ A.L ^ A.mM)
    (hα₀ : α₀ ∈ Icc 0 a₆) (hα₁ : α₁ ∈ Icc 0 a₆) (hα₀' : 0 ≤ α₀') (hα₁' : 0 ≤ α₁')
    (hαr₀ : 0 ≤ αr) (hαr : αr + 11 * α₁ ≤ min (spaceStabilityC13 N) c) (hj₁ : 1 ≤ j)
    (hjn : j ≤ n)
    (hnk : n + 1 ≤ A.k) (h₀ : 6 * (sp A.L A.k j / sp A.L A.k (n + 1)) * α₀' ≤ α₀)
    (h₁ : 14 * (sp A.L A.k j / sp A.L A.k (n + 1)) * α₁' ≤ α₁)
    (hX : IsLocDomain A (n + 1) X) (hX' : IsLocDomain A j X') (hXX : X' ⊆ X)
    (h : s.IsRegularFamily QA QB (s.torusLiftT U) (n + 1) X α₀' α₁' αr U F)
    (hρ : 0 ≤ ρ) (hρC : 14 * C * ρ ≤ min (c₁₅ * min α₀ α₁ / 2) α₁)
    (hρD : 2 * C * movedFormsConstant N * ρ ≤ α₀ / 2) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 4)
    {B : Form1 N (SequenceAverages.N0 s.fine)}
    (hBm : ∀ μ, ∀ x ∈ bondsOf (fineSet s.fine (plusDomain A X')) μ, B μ x ∈ G.lieC)
    (hB : FieldBounds s.fine (plusDomain A X') (j + 1) U QB.βd ρ B) :
    s.IsRegularPoint QA QB (s.torusLiftT U) j X' α₀ α₁ U ((F z).curvatureMove hG U B) ∧
    ((F z).curvatureMove hG U B).pairOn X' U =
      restrictPair s.fine X' (expMul (aC s.fine) B ((F z).cfg U))
        (movedSecond s.fine hG ((F z).cfg U) ((F z).second U) B 0) ∧
    FieldBounds s.fine (plusDomain A X') (j + 1) U QB.βd (2 * ρ)
      (((F z).curvatureMove hG U B).A - (F z).A) ∧
    FieldBounds A X' j (s.twoRunAverage U) QA.βd (7 * C * ρ)
      ((s.pullForms U (s.torusLiftT U) ((F z).curvatureMove hG U B)).A -
        (s.pullForms U (s.torusLiftT U) (F z)).A) ∧
    (F z).HasCurvatureMoveBound (S := s.fine) hG (plusDomain A X') (j + 1) U QB.βd ρ B := by
  obtain ⟨hr₁, hr₂⟩ := movedFamily_scale_bounds (sp_div_sp_succ_mem_Icc A hL hjn) hα₁' h₁
  obtain ⟨hset, hαrc, hαrN⟩ :=
    h.regularAverageSetting_of_moved_conditions hα₁.1 hαr₀ hαr hXX hX' hj₁ (hjn.trans n.le_succ) hnk
  have hc₁₃ := spaceStabilityC13_le (N := N)
  have hC := hR.one_le
  obtain ⟨hρ₁, hρc, hρD'⟩ := le_of_movedFamilyRadius hC hρ hρC hρD
  have hα₁c : α₁ ≤ c / 11 := by linarith only [hαr.trans (min_le_right _ _), hαr₀]
  have hα₁₃ := hα₁.2.trans ha₆
  obtain ⟨hsize, hsmall, hs⟩ := movedFamily_field_bounds hr₁ hρ₁ hα₁.1 hα₁c hα₁₃
  have hβB : QB.βd ∈ Ioo (0 : ℝ) 1 := ⟨QB.βd_pos, QB.βd_lt_one⟩
  have hβA : QA.βd ∈ Ioo (0 : ℝ) 1 := ⟨QA.βd_pos, QA.βd_lt_one⟩
  -- The moved pair of run B and the increment of the forms.
  obtain ⟨hpair, hMm, hMb⟩ := h.moved_pair hXX hjn hnk hα₁' h₁
    (hα₁₃.trans (half_le_self (spaceStabilityC13_pos (N := N)).le)) hρ hρ₁ hz
    ⟨hβB.1.le, hβB.2.le⟩ hBm hB
  have hM : (F z).HasCurvatureMoveBound (S := s.fine) hG (plusDomain A X') (j + 1) U QB.βd ρ B :=
    h.hasCurvatureMoveBound hX hX' hXX hj₁ hjn hnk hL hα₀' hα₁' hαr₀ (hα₀.2.trans ha₆) hα₁₃
      (hαr.trans (min_le_left _ _)) h₀ h₁ hρ hρ₁ hβB hz hBm hB
  -- The numbers of `A''` on `X'⁺`.
  obtain ⟨hFs, hFg⟩ := (h.point hz).restrict_bounds hXX j
  have hFg' := hFg.trans hr₂
  have hMs := (sup1On_le_add hFs hMb.sup).trans hsize
  have hMg := (supGradOn_le_add hFg' hMb.grad).trans hsize
  -- The forms of the moved pairs and their pull-backs.
  have hDB : DivergenceFormsOn s.fine hG QB.βd (plusDomain A X') U (j + 1) (α₀ / 2)
      (((F z).curvatureMove hG U B).second U) ((F z).curvatureMove hG U B).K
      ((F z).curvatureMove hG U B).ψ ((F z).curvatureMove hG U B).p :=
    (divergenceFormsOn_plusDomain_of_sub QB.βd_pos.le hXX (n := n + 1) (by omega) (h.forms z hz)
      hM).mono_size (by linarith only [hα₀.1, h₀, hρD'])
  have hM' : (F z).HasCurvatureMoveBound (S := s.fine) hG (plusDomain A X') (j + 1) U QA.βd ρ B :=
    hβAB ▸ hM
  have hDA : DivergenceFormsOn A hG QA.βd X' (s.twoRunAverage U) j α₀
      ((s.pullForms U (s.torusLiftT U) ((F z).curvatureMove hG U B)).second (s.twoRunAverage U))
      (s.pullForms U (s.torusLiftT U) ((F z).curvatureMove hG U B)).K
      (s.pullForms U (s.torusLiftT U) ((F z).curvatureMove hG U B)).ψ
      (s.pullForms U (s.torusLiftT U) ((F z).curvatureMove hG U B)).p :=
    (divergenceFormsOn_pullForms_of_sub hR hset hαrc hαrN hβA hXX (n := n + 1) (by omega)
      (h.pullBack_forms z hz) hM').mono_size (by linarith only [hα₀.1, h₀, hρD])
  -- `Y_U(A'') - Y_U(A')`.
  have hY : FieldBounds A X' j (s.twoRunAverage U) QA.βd (7 * C * ρ)
      ((s.pullForms U (s.torusLiftT U) ((F z).curvatureMove hG U B)).A -
        (s.pullForms U (s.torusLiftT U) (F z)).A) := by
    have hA' := (add_le_add hFs hFg').trans_eq (two_mul _).symm
    rw [sp_fine_succ] at hA'
    have h7 := fieldBounds_firstMovedField_sub_le hR hset hαrc hβA (A' := (F z).A)
      (Z := ((F z).curvatureMove hG U B).A - (F z).A) hρ hA' (hβAB ▸ hMb) hsmall hs
    rwa [add_sub_cancel] at h7
  refine ⟨⟨hMm, ?_, hMs, hMg, hDB, ?_, hDA⟩, hpair, hMb, hY, hM⟩
  · -- Run B.
    exact h.rep_of_cfg_eq hS hAL hPB hϱB hmB hX hXX hjn hnk (by omega) hα₀ hα₁ hα₀' h₀
      (by linarith only [hα₁.1, h₁]) hz hBm hρc hB
      (fun μ x hx ↦ congrFun (congrArg Prod.fst hpair) ⟨(μ, x), hx⟩) (fun _ _ _ ↦ rfl)
      (hDB.mono_size (by linarith only [hα₀.1]))
  · -- Run A.
    refine h.pullBack_rep_of_forms hS hAL hPA hϱA hmA hV hX hset hαrc hXX hjn hnk
      (by omega) hα₀ hα₁ hα₀' h₀ (by linarith only [hα₁.1, h₁])
      (by linarith only [hα₁.1, hα₁₃, hc₁₃]) hz hMm ?_
      (by linarith only [hα₁.1, hρC, min_le_right (c₁₅ * min α₀ α₁ / 2) α₁, hα₁₃, hc₁₃])
      (by linarith only [hα₀.1, hα₁.1, hρC, min_le_left (c₁₅ * min α₀ α₁ / 2) α₁,
        mul_nonneg (zero_le_one.trans hC) hρ]) hY hDB hDA
    rw [sp_fine_succ] at hMs hMg
    exact (add_le_add hMs hMg).trans (by linarith only [hα₁.1, hα₁c])

/-! ### The moved family -/

/-- **The moved family** (Supplement `lem:moved-families`, the family): for a family of forms
`B` on `X'⁺`, holomorphic with values in `𝔤^c` on `|z| < 4`, with the three numbers at most `ρ`,
and real with the Hölder number at the exponent `β_b = (1 + β_d)/2` at most `ρ` at the real
points, the moved forms are a regular family of the scale `j` on `X'`; at the real points the
increment of the forms has the size `C'₂₂ρ` at the exponent `β_b`. -/
theorem IsRegularFamily.isRegularFamily_curvatureMove [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hS : SpaceStabilityConstants hG R P a₆ c₁₅)
    (ha₆ : a₆ ≤ spaceStabilityC13 N / 2) (hR : RegularAverageConstants G A.L C c)
    (hV : RegularAverageValues G A.L c) (hAL : A.L = R.L) (hL : 28 ≤ A.L)
    (hPA : QA.P.SameNumbers P) (hPB : QB.P.SameNumbers P)
    (hβAB : QA.βd = QB.βd) (hϱA : QA.P.ϱ ≤ QA.layer.ϱb) (hϱB : QB.P.ϱ ≤ QB.layer.ϱb)
    (hmA : 2 * (27 + A.L) * A.L ^ QA.mc ≤ A.L ^ A.mM)
    (hmB : 2 * (27 + A.L) * A.L ^ QB.mc ≤ A.L ^ A.mM)
    (hα₀ : α₀ ∈ Icc 0 a₆) (hα₁ : α₁ ∈ Icc 0 a₆) (hα₀' : 0 ≤ α₀') (hα₁' : 0 ≤ α₁')
    (hαr₀ : 0 ≤ αr) (hαr : αr + 11 * α₁ ≤ min (spaceStabilityC13 N) c) (hj₁ : 1 ≤ j)
    (hjn : j ≤ n) (hnk : n + 1 ≤ A.k) (h₀ : 6 * (sp A.L A.k j / sp A.L A.k (n + 1)) * α₀' ≤ α₀)
    (h₁ : 14 * (sp A.L A.k j / sp A.L A.k (n + 1)) * α₁' ≤ α₁)
    (hX : IsLocDomain A (n + 1) X) (hX' : IsLocDomain A j X') (hXX : X' ⊆ X)
    (h : s.IsRegularFamily QA QB (s.torusLiftT U) (n + 1) X α₀' α₁' αr U F)
    (hρ : 0 ≤ ρ) (hρC : 14 * C * ρ ≤ min (c₁₅ * min α₀ α₁ / 2) α₁)
    (hρD : 2 * C * movedFormsConstant N * ρ ≤ α₀ / 2) {B : ℂ → Form1 N (SequenceAverages.N0 s.fine)}
    (hBa : ∀ z ∈ ball (0 : ℂ) 4, ∀ μ, ∀ x ∈ bondsOf (fineSet s.fine (plusDomain A X')) μ,
      AnalyticAt ℂ (fun w ↦ B w μ x) z ∧ B z μ x ∈ G.lieC)
    (hBb : ∀ z ∈ ball (0 : ℂ) 4, FieldBounds s.fine (plusDomain A X') (j + 1) U QB.βd ρ (B z))
    (hBr : ∀ t ∈ Icc (-2 : ℝ) 2, (∀ μ, ∀ x ∈ bondsOf (fineSet s.fine (plusDomain A X')) μ,
      B t μ x ∈ G.lie) ∧ sp A.L A.k j ^ 2 *
        holderGradOn s.fine (plusDomain A X') (j + 1) U ((1 + QB.βd) / 2) (B t) ≤ ρ) :
    s.IsRegularFamily QA QB (s.torusLiftT U) j X' α₀ α₁ αr U
      (fun z ↦ (F z).curvatureMove hG U (B z)) ∧
    ∀ t ∈ Icc (-2 : ℝ) 2, (F t).HasCurvatureMoveBound (S := s.fine) hG
      (plusDomain A X') (j + 1) U ((1 + QB.βd) / 2) ρ (B t) := by
  have hr : sp s.fine.L s.fine.k (j + 1) / sp s.fine.L s.fine.k (n + 1 + 1) =
      sp A.L A.k j / sp A.L A.k (n + 1) := by
    rw [sp_fine_succ, sp_fine_succ]
  obtain ⟨hr₁, hr₂⟩ := movedFamily_scale_bounds (sp_div_sp_succ_mem_Icc A hL hjn) hα₁' h₁
  obtain ⟨hset, hαrc, hαrN⟩ :=
    h.regularAverageSetting_of_moved_conditions hα₁.1 hαr₀ hαr hXX hX' hj₁ (hjn.trans n.le_succ) hnk
  obtain ⟨hρ₁, -, hρD'⟩ := le_of_movedFamilyRadius hR.one_le hρ hρC hρD
  have hα₁₃ := hα₁.2.trans ha₆
  have hc₁₃ := spaceStabilityC13_le (N := N)
  have hreal : sp A.L A.k j / sp A.L A.k (n + 1) * (α₁' / 2) + 2 * ρ ≤ α₁ / 2 := by
    linarith only [hα₁.1, hr₁, hρ₁]
  have hp : plusDomain A X' ⊆ plusDomain A X := cthickening_subset_of_subset _ hXX
  have hball (t : ℝ) (ht : t ∈ Icc (-2 : ℝ) 2) : (t : ℂ) ∈ ball (0 : ℂ) 4 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
  have hpt (z : ℂ) (hz : z ∈ ball (0 : ℂ) 4) :=
    h.isRegularPoint_curvatureMove hS ha₆ hR hV hAL hL hPA hPB hβAB hϱA hϱB hmA hmB hα₀ hα₁ hα₀'
      hα₁' hαr₀ hαr hj₁ hjn hnk h₀ h₁ hX hX' hXX hρ hρC hρD hz
      (fun μ x hx ↦ (hBa z hz μ x hx).2) (hBb z hz)
  have hβb : (1 + QB.βd) / 2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith only [QB.βd_pos], by linarith only [QB.βd_lt_one]⟩
  have hMb (t : ℝ) (ht : t ∈ Icc (-2 : ℝ) 2) : (F t).HasCurvatureMoveBound (S := s.fine) hG
      (plusDomain A X') (j + 1) U ((1 + QB.βd) / 2) ρ (B t) :=
    h.hasCurvatureMoveBound hX hX' hXX hj₁ hjn hnk hL hα₀' hα₁' hαr₀ (hα₀.2.trans ha₆) hα₁₃
      (hαr.trans (min_le_left _ _)) h₀ h₁ hρ hρ₁ hβb (hball t ht)
      (fun μ x hx ↦ (hBa t (hball t ht) μ x hx).2)
      ⟨(hBb t (hball t ht)).sup, (hBb t (hball t ht)).grad, by
        rw [sp_fine_succ]; exact (hBr t ht).2⟩
  -- The smallness of `B` and `A'` in Core `lem:logarithm`.
  have hBs (z : ℂ) (hz : z ∈ ball (0 : ℂ) 4) :
      sp s.fine.L s.fine.k (j + 1) * sup1On s.fine (plusDomain A X') (B z) ≤ 1 / 32 :=
    (hBb z hz).sup.trans (by linarith only [hρ₁, hα₁₃, hc₁₃])
  have hFs (z : ℂ) (hz : z ∈ ball (0 : ℂ) 4) :
      sp s.fine.L s.fine.k (j + 1) * sup1On s.fine (plusDomain A X') (F z).A ≤ 1 / 32 :=
    ((h.point hz).restrict_bounds hXX j).1.trans (by linarith only [hr₁, hα₁₃, hc₁₃])
  refine ⟨IsRegularFamily.of_point hset.mem_carrier hset.plaq_le
    (fun z hz ↦ formsAnalyticAt_curvatureMove hG (FormsAnalyticAt.mono_set (h.analyticAt z hz) hp)
      (fun μ x hx ↦ (hBa z hz μ x hx).1) (hBs z hz) (hFs z hz))
    (fun z hz ↦ (hpt z hz).1)
    (fun t ht ↦ formsReal_curvatureMove hG hset.mem_carrier (FormsReal.mono_set (h.real t ht) hp)
      (hBr t ht).1 (hBs t (hball t ht)) (hFs t (hball t ht)))
    (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun t ht ↦ ?_), hMb⟩
  · have hF := sp_mul_sup1On_le_of_subset (S := s.fine) hp (j + 1) (n + 1 + 1)
      (h.real_form_sup t ht)
    rw [hr] at hF
    have hM := sup1On_le_add hF (hpt t (hball t ht)).2.2.1.sup
    exact hM.trans hreal
  · have hF := sp_sq_mul_supGradOn_le_of_subset (S := s.fine) hp (j + 1) (n + 1 + 1)
      (h.real_form_grad t ht)
    rw [hr] at hF
    have hM := supGradOn_le_add hF (hpt t (hball t ht)).2.2.1.grad
    exact hM.trans (by linarith only [hr₂, hreal])
  · exact (divergenceFormsOn_plusDomain_of_sub hβb.1.le hXX (n := n + 1) (by omega)
      (h.real_forms t ht) (hMb t ht)).mono_size (by linarith only [hα₀.1, h₀, hρD'])
  · obtain ⟨-, -, -, -, hM⟩ := hpt t (hball t ht)
    exact (divergenceFormsOn_pullForms_of_sub hR hset hαrc hαrN ⟨QA.βd_pos, QA.βd_lt_one⟩ hXX
      (n := n + 1) (by omega) (h.real_pullForms t ht) (hβAB ▸ hM)).mono_size
      (by linarith only [hα₀.1, h₀, hρD])

end Lattices.SeqDom.IsLocalShift

end CoreLean
