module

public import CoreLean.NC7c

@[expose] public section

/-! # `lem:near-cancellation`, Step 7 (part 4): the bilinear term as `T` plus the errors

Proof of `lem:near-cancellation`, Step 7: "Since `B` vanishes outside the bonds of `Q`, `eq:near-cancellation-kernel`
writes it as `T + Σ_{b,c}ε(b, c)tr(δB(b)B(c))`, where the second sum is at most `Cϑ(C_Φ/r)²Φ⁰R⁴h²αα'`. Let `δB_μ(y)` and
`B_ν(w)` be the values at the bonds `⟨y, y + e_μ⟩` and `⟨w, w + e_ν⟩` of `Q`, and zero at the other points of `ℤ⁴`;
then `T = Σ_{μ,ν}Σ_{y,z∈ℤ⁴}K_{μν}(z)tr(δB_μ(y)B_ν(y + z))`."

The sum over the edges of a function which vanishes outside the bonds of `Q` is the sum over the directions `ν` and the
first ends `w ∈ boxQ2 q (4R)` (`sum_edges`). Then `D²𝔚(0)[δB, B] = Σ_{μ,ν}(T_{μν} + E_{μν})` (`bilinear_split`) with
`T_{μν} = Σ_zK_{μν}(z)P_{δB_μ,B_ν}(z)` (`T_reindex`) and
`E_{μν} = Σ_{y,w}ε_z(μ, ν, y, w)tr(δB_μ(y)B_ν(w))`, `|E_{μν}| ≤ (2R + 5)⁴ϑA·hα'·hα·m_{2δ}(0)` (`eps_part`).
* `first_mem_box4`, `sum_edges`, `T_reindex`, `εz`, `Bz_of_inCube`, `Bz_of_not`, `bilinear_split`, `exp_shift_sum`,
  `eps_part`. -/

open Metric Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedNear

open NearCancellationR VanishingMoments

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {q : P} {R : ℝ} {Ed : Type*} [Fintype Ed]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (Γ : NCGraph q R Ed)

omit [Fintype Ed] in
lemma first_mem_box4 (b : BondQ q R) : b.1.1 ∈ boxQ2 q (4 * R) := by
  rw [mem_boxQ2]
  intro i
  have := b.2.1 i
  simp only [lpt_apply] at this
  linarith only [this]

open Classical in
/-- **The sum over the edges as a sum over the bonds of `Q`.** -/
theorem sum_edges {E : Type*} [AddCommMonoid E] (f : Ed → E) (hf : ∀ c, (∀ b, Γ.bond b ≠ c) → f c = 0) :
    ∑ c, f c = ∑ ν, ∑ w ∈ boxQ2 q (4 * R),
      (if h : InCube q (4 * R) (w, ν) then f (Γ.bond ⟨(w, ν), h⟩) else 0) := by
  have h1 : ∑ c, f c = ∑ c ∈ Finset.univ.filter (fun c => ∃ b, Γ.bond b = c), f c := by
    refine (Finset.sum_filter_of_ne fun c _ hc => ?_).symm
    by_contra hnb
    push Not at hnb
    exact hc (hf c hnb)
  have h2 : ∑ p ∈ (Finset.univ ×ˢ boxQ2 q (4 * R)).filter (fun p : Fin 4 × Z4 => InCube q (4 * R) (p.2, p.1)),
      (if h : InCube q (4 * R) (p.2, p.1) then f (Γ.bond ⟨(p.2, p.1), h⟩) else 0) =
      ∑ c ∈ Finset.univ.filter (fun c => ∃ b, Γ.bond b = c), f c := by
    refine Finset.sum_bij (fun p hp => Γ.bond ⟨(p.2, p.1), (Finset.mem_filter.1 hp).2⟩)
      (fun p hp => Finset.mem_filter.2 ⟨Finset.mem_univ _, _, rfl⟩) (fun p₁ hp₁ p₂ hp₂ h => ?_) (fun c hc => ?_)
      (fun p hp => dite_eq_left_of_eq_true (eq_true (Finset.mem_filter.1 hp).2))
    · have h' := congrArg Subtype.val (Γ.bond_inj h)
      simp only [Prod.mk.injEq] at h'
      exact Prod.ext h'.2 h'.1
    · obtain ⟨b', rfl⟩ := (Finset.mem_filter.1 hc).2
      exact ⟨(b'.1.2, b'.1.1), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, first_mem_box4 b'⟩,
        b'.2⟩, rfl⟩
  rw [h1, ← h2, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun w _ => ?_
  by_cases h : InCube q (4 * R) (w, ν)
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, dite_eq_right_of_eq_false (eq_false h)]


omit [Fintype Ed] in
/-- **`T` as a double sum.** -/
lemma T_reindex (K : Z4 → ℂ) {f g : Z4 → Mat} (S : Finset Z4) (hf : ∀ y ∉ S, f y = 0) (hg : ∀ w ∉ S, g w = 0) :
    ∑ y ∈ S, ∑ w ∈ S, K (w - y) * ntr (f y * g w) = ∑' z, K z * PM f g z := by
  have hP : ∀ z, PM f g z = ∑ y ∈ S, ntr (f y * g (y + z)) := fun z => by
    unfold PM
    exact tsum_eq_sum fun y hy => by rw [hf y hy, ntr_zero_mul']
  simp only [hP, Finset.mul_sum]
  have hs : ∀ y ∈ S, Summable fun z => K z * ntr (f y * g (y + z)) := fun y _ =>
    summable_of_ne_finset_zero (s := S.image fun w => w - y) fun z hz => by
      have : y + z ∉ S := fun h => hz (Finset.mem_image.2 ⟨y + z, h, by abel⟩)
      rw [hg _ this, mul_zero]; simp [ntr]
  rw [Summable.tsum_finsetSum hs]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← (Equiv.addLeft y).tsum_eq (fun w => K (w - y) * ntr (f y * g w)) |>.symm.trans (tsum_congr fun z => ?_)]
  · exact (tsum_eq_sum fun w hw => by rw [hg w hw, mul_zero]; simp [ntr]).symm
  · simp only [Equiv.coe_addLeft, add_sub_cancel_left]

open Classical in
/-- The error `ε(b, c)` at the points of `ℤ⁴`, zero if `⟨y, y + e_μ⟩` or `⟨w, w + e_ν⟩` is not a bond of `Q`. -/
def εz (ε : BondQ q R → BondQ q R → ℂ) (μ ν : Fin 4) (y w : Z4) : ℂ :=
  if h : InCube q (4 * R) (y, μ) ∧ InCube q (4 * R) (w, ν) then ε ⟨(y, μ), h.1⟩ ⟨(w, ν), h.2⟩ else 0

omit [Fintype Ed] in
lemma Bz_of_inCube (B : V hG Ed) {y : Z4} {μ : Fin 4} (h : InCube q (4 * R) (y, μ)) :
    Bz Γ B y μ = ((B (Γ.bond ⟨(y, μ), h⟩) : gc hG) : Mat) := by
  classical
  unfold Bz; rw [dite_eq_left_of_eq_true (eq_true h)]

omit [Fintype Ed] in
lemma Bz_of_not (B : V hG Ed) {y : Z4} {μ : Fin 4} (h : ¬ InCube q (4 * R) (y, μ)) : Bz Γ B y μ = 0 := by
  classical
  unfold Bz; rw [dite_eq_right_of_eq_false (eq_false h)]

open Classical in
/-- **The bilinear term as `T` plus the errors.** -/
theorem bilinear_split [DecidableEq Ed] {ι : Type*} [Fintype ι] {Wf : ι → V hG Ed → ℂ}
    {K : Fin 4 → Fin 4 → Z4 → ℂ} {ε : BondQ q R → BondQ q R → ℂ}
    (hker : ∀ b c : BondQ q R, lpt b.1.1 ∈ cube q R → ∀ X' Y' : gc hG,
      fderiv ℂ (fderiv ℂ (Wsum Wf)) 0 (Pi.single (Γ.bond b) X') (Pi.single (Γ.bond c) Y') =
        (K b.1.2 c.1.2 (c.1.1 - b.1.1) + ε b c) * ntr ((X' : Mat) * (Y' : Mat)))
    {B δB : V hG Ed} (hB0 : ∀ c, (∀ b, Γ.bond b ≠ c) → B c = 0) (hδB0 : ∀ c, (∀ b, Γ.bond b ≠ c) → δB c = 0)
    (hQ2 : ∀ b : BondQ q R, lpt b.1.1 ∉ cube q R → δB (Γ.bond b) = 0) :
    fderiv ℂ (fderiv ℂ (Wsum Wf)) 0 δB B = ∑ μ, ∑ ν,
      (∑' z, K μ ν z * PM (fun y => Bz Γ δB y μ) (fun w => Bz Γ B w ν) z +
        ∑ y ∈ boxQ2 q (4 * R), ∑ w ∈ boxQ2 q (4 * R), εz ε μ ν y w * ntr (Bz Γ δB y μ * Bz Γ B w ν)) := by
  set Bl := fderiv ℂ (fderiv ℂ (Wsum Wf)) (0 : V hG Ed) with hBl
  -- the edges of the first argument
  have h1 : Bl δB B = ∑ c, Bl (Pi.single c (δB c)) B := by
    conv_lhs => rw [← Finset.univ_sum_single δB]
    simp only [map_sum, FunLike.coe_sum, Finset.sum_apply]
  have h2 := sum_edges Γ (fun c => Bl (Pi.single c (δB c)) B) fun c hc => by
    simp [hδB0 c hc]
  -- the edges of the second argument
  have h3 : ∀ x : gc hG, ∀ c : Ed, Bl (Pi.single c x) B = ∑ ν, ∑ w ∈ boxQ2 q (4 * R),
      (if h : InCube q (4 * R) (w, ν) then Bl (Pi.single c x) (Pi.single (Γ.bond ⟨(w, ν), h⟩)
        (B (Γ.bond ⟨(w, ν), h⟩))) else 0) := fun x c => by
    have e : Bl (Pi.single c x) B = ∑ c', Bl (Pi.single c x) (Pi.single c' (B c')) := by
      conv_lhs => rw [← Finset.univ_sum_single B]
      rw [map_sum]
    rw [e]
    exact sum_edges Γ (fun c' => Bl (Pi.single c x) (Pi.single c' (B c'))) fun c' hc' => by
      simp only [hB0 c' hc', Pi.single_zero, map_zero]
  -- the values off the box vanish
  have hout : ∀ (F : V hG Ed) (μ : Fin 4) (y : Z4), y ∉ boxQ2 q (4 * R) → Bz Γ F y μ = 0 := fun F μ y hy =>
    Bz_of_not Γ F fun h => hy (first_mem_box4 (q := q) (R := R) ⟨(y, μ), h⟩)
  -- the term of a pair of bonds
  have hterm : ∀ μ y, (if h : InCube q (4 * R) (y, μ) then
      Bl (Pi.single (Γ.bond ⟨(y, μ), h⟩) (δB (Γ.bond ⟨(y, μ), h⟩))) B else 0) =
      ∑ ν, ∑ w ∈ boxQ2 q (4 * R), (K μ ν (w - y) + εz ε μ ν y w) * ntr (Bz Γ δB y μ * Bz Γ B w ν) := by
    intro μ y
    by_cases h : InCube q (4 * R) (y, μ)
    · rw [dite_eq_left_of_eq_true (eq_true h), h3]
      refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun w _ => ?_
      by_cases h' : InCube q (4 * R) (w, ν)
      · rw [dite_eq_left_of_eq_true (eq_true h')]
        by_cases hy : lpt y ∈ cube q R
        · rw [hker ⟨(y, μ), h⟩ ⟨(w, ν), h'⟩ hy, Bz_of_inCube Γ δB h, Bz_of_inCube Γ B h']
          simp only [εz, dite_eq_left_of_eq_true (eq_true (And.intro h h'))]
        · have h0 : δB (Γ.bond ⟨(y, μ), h⟩) = 0 := hQ2 ⟨(y, μ), h⟩ hy
          rw [Bz_of_inCube Γ δB h, h0]
          simp [ntr]
      · rw [dite_eq_right_of_eq_false (eq_false h'), Bz_of_not Γ B h']
        simp [ntr]
    · rw [dite_eq_right_of_eq_false (eq_false h), Bz_of_not Γ δB h]
      simp [ntr]
  rw [h1, h2]
  simp only [hterm]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => ?_
  simp only [add_mul, Finset.sum_add_distrib]
  rw [T_reindex (K μ ν) (boxQ2 q (4 * R)) (hout δB μ) (hout B ν)]


omit [Fintype Ed] in
/-- `Σ_{w∈S}e^{−δ|w − y|₁} ≤ m_{2δ}(0)`. -/
lemma exp_shift_sum {δ : ℝ} (hδ : 0 < δ) (S : Finset Z4) (y : Z4) :
    ∑ w ∈ S, Real.exp (-δ * n1 (w - y)) ≤ momC (2 * δ) 0 := by
  have hs := summable_mono_exp 0 (show (0 : ℝ) < 2 * δ / 2 by positivity)
  have e : ∑ w ∈ S, Real.exp (-δ * n1 (w - y)) =
      ∑ z ∈ S.image (fun w => w - y), |mono 0 z| * Real.exp (-(2 * δ / 2) * n1 z) := by
    rw [Finset.sum_image fun a _ b _ h => sub_left_injective h]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [show |mono 0 (w - y)| = 1 by simp [mono], one_mul, show 2 * δ / 2 = δ by ring]
  rw [e]
  exact hs.sum_le_tsum _ fun _ _ => by positivity

omit [Fintype Ed] in
/-- **The errors of the kernel.** -/
theorem eps_part (hR : 2 ≤ R) {δ A ϑ : ℝ} (hδ : 0 < δ) (hϑA : 0 ≤ ϑ * A) {ε : BondQ q R → BondQ q R → ℂ}
    (hεb : ∀ b c : BondQ q R, lpt b.1.1 ∈ cube q R → ‖ε b c‖ ≤ ϑ * A * Real.exp (-δ * n1 (c.1.1 - b.1.1)))
    {h α α' β : ℝ} {B δB : V hG Ed} (hB : DataBounds Γ h α β B) (hδB : DataBounds Γ h α' β δB) (hha : 0 ≤ h * α)
    (hha' : 0 ≤ h * α') (hQ2 : ∀ b : BondQ q R, lpt b.1.1 ∉ cube q R → δB (Γ.bond b) = 0) (μ ν : Fin 4) :
    ‖∑ y ∈ boxQ2 q (4 * R), ∑ w ∈ boxQ2 q (4 * R), εz ε μ ν y w * ntr (Bz Γ δB y μ * Bz Γ B w ν)‖ ≤
      (2 * R + 5) ^ 4 * (ϑ * A) * (h * α') * (h * α) * momC (2 * δ) 0 := by
  have hc0 : 0 ≤ ϑ * A * (h * α') * (h * α) := by positivity
  have hterm : ∀ y w, ‖εz ε μ ν y w * ntr (Bz Γ δB y μ * Bz Γ B w ν)‖ ≤
      if y ∈ boxQ2 q R then ϑ * A * (h * α') * (h * α) * Real.exp (-δ * n1 (w - y)) else 0 := by
    intro y w
    by_cases h0 : Bz Γ δB y μ = 0
    · rw [h0]; simp [ntr]; split_ifs <;> positivity
    have hy : InCube q (4 * R) (y, μ) := by
      by_contra hc; exact h0 (Bz_of_not Γ δB hc)
    have hyQ : lpt y ∈ cube q R := by
      by_contra hc; apply h0; rw [Bz_of_inCube Γ δB hy, hQ2 ⟨(y, μ), hy⟩ hc]; rfl
    have hyb : y ∈ boxQ2 q R := by
      rw [mem_boxQ2]; intro i; have := hyQ i; simp only [lpt_apply] at this; linarith only [this]
    rw [ite_eq_left hyb]
    by_cases hw : InCube q (4 * R) (w, ν)
    · have he : εz ε μ ν y w = ε ⟨(y, μ), hy⟩ ⟨(w, ν), hw⟩ := by
        simp only [εz, dite_eq_left_of_eq_true (eq_true (And.intro hy hw))]
      rw [he, norm_mul]
      have h1 := hεb ⟨(y, μ), hy⟩ ⟨(w, ν), hw⟩ hyQ
      have h2 := (norm_ntr_mul_op _ _).trans (mul_le_mul (Bz_norm Γ hδB hha' y μ) (Bz_norm Γ hB hha w ν)
        (norm_nonneg _) hha')
      calc _ ≤ ϑ * A * Real.exp (-δ * n1 (w - y)) * (h * α' * (h * α)) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · rw [Bz_of_not Γ B hw]; simp [ntr]; positivity
  refine (norm_sum_le _ _).trans ?_
  have hy : ∀ y, ‖∑ w ∈ boxQ2 q (4 * R), εz ε μ ν y w * ntr (Bz Γ δB y μ * Bz Γ B w ν)‖ ≤
      if y ∈ boxQ2 q R then ϑ * A * (h * α') * (h * α) * momC (2 * δ) 0 else 0 := fun y => by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun w _ => hterm y w).trans ?_)
    split_ifs
    · rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (exp_shift_sum hδ _ y) hc0
    · simp
  refine (Finset.sum_le_sum fun y _ => hy y).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (((boxQ2 q (4 * R)).filter (· ∈ boxQ2 q R)).card : ℝ) ≤ (2 * R + 5) ^ 4 := by
    refine le_trans ?_ (card_boxQ2 q (by linarith only [hR]))
    exact_mod_cast Finset.card_le_card fun y hy => (Finset.mem_filter.1 hy).2
  have := mul_le_mul_of_nonneg_right hcard (mul_nonneg hc0 (momC_nonneg (2 * δ) 0))
  linarith only [this]

end RetainedNear
end CoreLean

end
