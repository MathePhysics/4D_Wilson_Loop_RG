module

public import CoreLean.CubicGradient
public import CoreLean.WilsonLoop.Core.CurlAverage

/-!
# The curl of an average: the transposes

The transposed half of the lemma on the curl of an average (Supplement,
`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`, `lem:curl-average`). With `R` the remainder of
`D_{M(V)} Q(V) = Q^{(2)}(V) D_V + R`, for the pairings of the two lattices,

`Q(V)ᵀ D_{M(V)}ᵀ Z = D_Vᵀ Q^{(2)}(V)ᵀ Z + Rᵀ Z`, `‖(Rᵀ Z)(b)‖ ≤ 24 N L⁴ C ω a⁻¹ sup ‖Z‖`,

the supremum over the plaquettes whose boxes contain the bond `b`; and `Q^{(2)}(V)ᵀ` is a mean of
transported values.

## Main definitions

* `CoreLean.MultiscaleAverages.Q2stepT`: `Q^{(2)}(V)ᵀ`, as an explicit mean over `L²` plaquettes.

## Main statements

* `CoreLean.MultiscaleAverages.pair2_Q2stepT`: `⟨Q^{(2)}(V)ᵀF, G⟩ = ⟨F, Q^{(2)}(V)G⟩`.
* `CoreLean.MultiscaleAverages.norm_Q2stepT_apply_le`: the mean does not increase the supremum.
* `CoreLean.MultiscaleAverages.pairForm1_curlRemainderT`: the operator bounded below is the
  transpose of the remainder.
* `CoreLean.MultiscaleAverages.exists_norm_QstepT_Ds2_sub_Ds2_Q2stepT_le`: the bound of `Rᵀ`.

## Implementation notes

* **Duality.** `(Rᵀ Z)(b)` is tested with a form carried by `b`, as in
  `norm_QstepT_sub_QstepT_one_le` for `Q(V)ᵀ`. The average, the curl and `Q^{(2)}` at a plaquette
  `p'` read only the bonds of the box of `p'` (`curlRemainder_eq_zero`), and a site lies in the
  boxes of at most four plaquettes of each of the six planes (`mem_plaqReaders`).
* `Dᵀ` is upstream's `Ds2`, the adjoint of the curl on antisymmetric `2`-forms (`pair2_D1`), so `Z`
  is antisymmetric.

## References

* Supplement, `lem:curl-average`, `eq:two-form-average`.
* Core, `eq:pairing`, `lem:covariance`(i).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Matrix
open Finset

noncomputable section

namespace CoreLean

open RelativeAverage BlockPaths LatticePaths AxialReference AverageHolo RegularAverages
  BlockHolonomies RetainedUnit WilsonLoop ConcretePairing

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The curl vanishes on any plaquette whose four bonds carry zero values. -/
theorem D1_eq_zero_of_plaqIn {n : ℕ} (a : ℂ) (U : Config N n) {A : Form1 N n}
    {μ ν : Fin 4} {x : Site n} {R : Set (Site n)} (hp : PlaqIn R μ ν x)
    (hA : ∀ ρ z, z ∈ R → z + unit _ ρ ∈ R → A ρ z = 0) : D1 a U A μ ν x = 0 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hp
  simp only [D1, Dfw, hA _ _ h₁ h₂, hA _ _ h₁ h₃, hA _ _ h₂ h₄,
    hA _ _ h₃ (by rwa [add_right_comm]), BlockAverageTransports.Ad_zero, sub_self, smul_zero]

/-- Subtraction in the first argument of the two-form pairing. -/
theorem pair2_sub_left {n : ℕ} [NeZero n] (a : ℂ) (F F' G : Form2 N n) :
    pair2 a (F - F') G = pair2 a F G - pair2 a F' G := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ F', pair2_add_left, pair2_smul_left, neg_one_mul,
    sub_eq_add_neg]

/-- Subtraction in the second argument of the two-form pairing. -/
theorem pair2_sub_right {n : ℕ} [NeZero n] (a : ℂ) (F G G' : Form2 N n) :
    pair2 a F (G - G') = pair2 a F G - pair2 a F G' := by
  rw [pair2_comm, pair2_sub_left, pair2_comm a G, pair2_comm a G']

namespace MultiscaleAverages

variable {h m k j : ℕ}

/-! ### The transpose of the average of a `2`-form -/

/-- **`Q^{(2)}(V)ᵀ`** (Supplement, `lem:curl-average`): the mean of the `L²` values
`Ad_{V(γ)}⁻¹ F(p')`, with `p' = p_{μν}(y)`, `y` the block of `z - s e_μ - t e_ν` for `s, t < L`, and
`γ` the axial path from the centre of this block to `z`. -/
def Q2stepT (hj : j < k) (V : Config N (nn h m k j)) (F : Form2 N (nn h m k (j + 1))) :
    Form2 N (nn h m k j) := fun μ ν z ↦
  (((2 * h + 1 : ℕ) : ℂ) ^ 2)⁻¹ • ∑ s ∈ range (2 * h + 1), ∑ t ∈ range (2 * h + 1),
    Ad (uG V (up h m k j (blockIndex hj (z - s • unit _ μ - t • unit _ ν))) h z)⁻¹
      (F μ ν (blockIndex hj (z - s • unit _ μ - t • unit _ ν)))

/-- **The readers of the fine plaquettes** (Supplement, `eq:two-form-average`): the pairs of a
coarse plaquette `p_{μν}(y)`, a point `x` of the block of `y` and a shift `(s, t)` of the square
`□_x` enumerate the fine sites `z` together with the shifts, through `z = x + s e_μ + t e_ν`. -/
theorem sum_readers_eq {M : Type*} [AddCommMonoid M] (hj : j < k) (μ ν : Fin 4)
    (f : Site (nn h m k j) → ℕ → ℕ → M) :
    ∑ y, ∑ x : Pts h, ∑ s ∈ range (2 * h + 1), ∑ t ∈ range (2 * h + 1),
      f (ofs (up h m k j y) (offP h x)) s t =
    ∑ z, ∑ s ∈ range (2 * h + 1), ∑ t ∈ range (2 * h + 1),
      f (z - s • unit _ μ - t • unit _ ν) s t := by
  rw [← Fintype.sum_prod_type' fun (y : Site (nn h m k (j + 1))) (x : Pts h) ↦
      ∑ s ∈ range (2 * h + 1), ∑ t ∈ range (2 * h + 1),
        f (ofs (up h m k j y) (offP h x)) s t,
    (blockDec_bijective h m k j hj).sum_comp fun w ↦
      ∑ s ∈ range (2 * h + 1), ∑ t ∈ range (2 * h + 1), f w s t, sum_comm,
    sum_comm (s := univ)]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [sum_comm, sum_comm (s := univ)]
  refine sum_congr rfl fun t _ ↦ ?_
  simp only [sub_sub]
  exact ((Equiv.subRight (s • unit _ μ + t • unit _ ν)).sum_comp fun w ↦ f w s t).symm

/-- **Every fine plaquette is read `L²` times** (Supplement, the proof of `lem:curl-average`):
the sum over the readers is `L²` times the sum over the fine sites. -/
theorem sum_readers_translate {M : Type*} [AddCommMonoid M] (hj : j < k) (μ ν : Fin 4)
    (g : Site (nn h m k j) → M) :
    ∑ y, ∑ x : Pts h, ∑ s ∈ range (2 * h + 1), ∑ t ∈ range (2 * h + 1),
      g (ofs (up h m k j y) (offP h x) + s • unit _ μ + t • unit _ ν) =
    ((2 * h + 1) ^ 2) • ∑ z, g z := by
  rw [sum_readers_eq hj μ ν fun w s t ↦ g (w + s • unit _ μ + t • unit _ ν)]
  have e (z : Site (nn h m k j)) (s t : ℕ) :
      z - s • unit _ μ - t • unit _ ν + s • unit _ μ + t • unit _ ν = z := by abel
  simp only [e, sum_const, card_range, smul_sum, smul_smul, sq]

/-- The transpose of the average of a `2`-form, in one plane. -/
theorem pair0_Q2stepT (hj : j < k) (V : Config N (nn h m k j)) (a : ℂ)
    (F : Form2 N (nn h m k (j + 1))) (G : Form2 N (nn h m k j)) (μ ν : Fin 4) :
    pair0 a (Q2stepT hj V F μ ν) (G μ ν) =
      pair0 (a * (2 * h + 1 : ℕ)) (F μ ν) (Q2step h m k j V G μ ν) := by
  have hL : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  -- the term of the site `w` of a block and of the shifts `s`, `t`
  let f (w : Site (nn h m k j)) (s t : ℕ) : ℂ := ntr (F μ ν (blockIndex hj w) *
    Ad (uG V (up h m k j (blockIndex hj w)) h (w + s • unit _ μ + t • unit _ ν))
      (G μ ν (w + s • unit _ μ + t • unit _ ν)))
  have h₁ (y : Site (nn h m k (j + 1))) : ntr (F μ ν y * Q2step h m k j V G μ ν y) =
      (((2 * h + 1 : ℕ) : ℂ) ^ 6)⁻¹ * ∑ x : Pts h, ∑ s ∈ range (2 * h + 1),
        ∑ t ∈ range (2 * h + 1), f (ofs (up h m k j y) (offP h x)) s t := by
    have hc : (Fintype.card (Pts h) : ℂ) = ((2 * h + 1 : ℕ) : ℂ) ^ 4 := by simp [Pts]
    simp only [Q2step_apply, meanTransport, mul_smul_comm, ntr_smul, mul_sum, ntr_sum, f,
      blockIndex_ofs, hc, ← mul_assoc]
    rw [← mul_inv, ← pow_add]
  have h₂ (z : Site (nn h m k j)) : ntr (Q2stepT hj V F μ ν z * G μ ν z) =
      (((2 * h + 1 : ℕ) : ℂ) ^ 2)⁻¹ * ∑ s ∈ range (2 * h + 1), ∑ t ∈ range (2 * h + 1),
        f (z - s • unit _ μ - t • unit _ ν) s t := by
    simp only [Q2stepT, smul_mul_assoc, ntr_smul, sum_mul, ntr_sum, f]
    congr 1
    refine sum_congr rfl fun s _ ↦ sum_congr rfl fun t _ ↦ ?_
    have e : z - s • unit _ μ - t • unit _ ν + s • unit _ μ + t • unit _ ν = z := by abel
    rw [e, ntr_Ad_mul, inv_inv]
  simp only [pair0, h₁, h₂, ← mul_sum, sum_readers_eq hj μ ν]
  field_simp

/-- **`⟨Q^{(2)}(V)ᵀF, G⟩ = ⟨F, Q^{(2)}(V)G⟩`** for the pairings at the spacings `a` and `La`. -/
theorem pair2_Q2stepT (hj : j < k) (V : Config N (nn h m k j)) (a : ℂ)
    (F : Form2 N (nn h m k (j + 1))) (G : Form2 N (nn h m k j)) :
    pair2 a (Q2stepT hj V F) G = pair2 (a * (2 * h + 1 : ℕ)) F (Q2step h m k j V G) := by
  simp only [pair2, pair0_Q2stepT]

/-- `Q^{(2)}(V)ᵀ` preserves the antisymmetry of a `2`-form. -/
theorem Q2stepT_swap (hj : j < k) (V : Config N (nn h m k j)) {F : Form2 N (nn h m k (j + 1))}
    {μ ν : Fin 4} (hF : F ν μ = fun y ↦ -F μ ν y) :
    Q2stepT hj V F ν μ = fun z ↦ -Q2stepT hj V F μ ν z := by
  funext z
  simp only [Q2stepT]
  rw [sum_comm, ← smul_neg]
  simp only [← sum_neg_distrib, hF, Ad_neg, sub_right_comm]

/-- **`Q^{(2)}(V)ᵀ` is a mean** (Supplement, `lem:curl-average`): at a plaquette `p = p_{μν}(z)` it
is at most the supremum of the values at the plaquettes `p'` whose averages read `p`. -/
theorem norm_Q2stepT_apply_le (hj : j < k) {V : Config N (nn h m k j)} (hV : V.IsGaugeField)
    {F : Form2 N (nn h m k (j + 1))} {μ ν : Fin 4} (hμν : μ ≠ ν) {z : Site (nn h m k j)} {M : ℝ}
    (hF : ∀ y, PlaqIn (boxR (up h m k j y) (loD h) (hiD h μ ν)) μ ν z → ‖F μ ν y‖ ≤ M) :
    ‖Q2stepT hj V F μ ν z‖ ≤ M := by
  rw [Q2stepT, ← sum_product', ← Nat.cast_pow]
  refine norm_inv_smul_sum_le (by positivity) (by simp [sq]) fun p hp ↦ ?_
  obtain ⟨hs, ht⟩ := mem_product.1 hp
  set w := z - p.1 • unit _ μ - p.2 • unit _ ν with hw
  have hu := hol_unitary' V hV
    (stair (up h m k j (blockIndex hj w)) (AxialReference.rep (up h m k j (blockIndex hj w)) h z)
      [0, 1, 2, 3] 0)
  rw [← SupportCont.opNorm_Ad_unitary hu, ← uG, ← Ad_mul, mul_inv_cancel, Ad_one]
  refine hF _ ?_
  obtain ⟨x, hx⟩ := exists_eq_ofs_blockIndex hj w
  have := plaqIn_translate (y₀ := up h m k j (blockIndex hj w)) hμν (offP_inM h x)
    (mem_range.1 hs) (mem_range.1 ht)
  have e : w + p.1 • unit _ μ + p.2 • unit _ ν = z := by rw [hw]; abel
  rwa [← hx, e] at this

/-! ### The locality of the remainder -/

/-- The average at a coarse bond whose two blocks lie in `R` does not see a form which vanishes on
the bonds of `R`. -/
theorem Qstep_apply_eq_zero_of_regB (hj : j < k) (V : Config N (nn h m k j))
    {A : Form1 N (nn h m k j)} {R : Set (Site (nn h m k j))}
    (hA : ∀ ρ z, z ∈ R → z + unit _ ρ ∈ R → A ρ z = 0) {κ : Fin 4} {z : Site (nn h m k (j + 1))}
    (h₀ : RegB (up h m k j z) h ⊆ R) (h₁ : RegB (up h m k j (z + unit _ κ)) h ⊆ R) :
    Qstep h m k j V A κ z = 0 := by
  rw [← cPlus_up hj] at h₁
  exact Qstep_apply_eq_zero hj V fun ρ w hw ↦
    hA ρ w (mem_of_inBox h₀ h₁ hw.1) (mem_of_inBox h₀ h₁ hw.2)

/-- **The remainder reads only the bonds of the box**: both sides of `eq:curl-average` vanish at
`p' = p_{μν}(y)` if `A` vanishes on the bonds of the box of `p'`. -/
theorem curlRemainder_eq_zero (hj : j < k) (V : Config N (nn h m k j))
    (V' : Config N (nn h m k (j + 1))) (a b : ℂ) {A : Form1 N (nn h m k j)} {μ ν : Fin 4}
    (hμν : μ ≠ ν) {y : Site (nn h m k (j + 1))}
    (hA : ∀ ρ z, z ∈ boxR (up h m k j y) (loD h) (hiD h μ ν) →
      z + unit _ ρ ∈ boxR (up h m k j y) (loD h) (hiD h μ ν) → A ρ z = 0) :
    D1 b V' (Qstep h m k j V A) μ ν y - Q2step h m k j V (D1 a V A) μ ν y = 0 := by
  have hQ (κ z) := Qstep_apply_eq_zero_of_regB (κ := κ) (z := z) hj V hA
  obtain ⟨hR₀, hRμ, hRν, hRμν⟩ := regB_corners_subset_boxR hj hμν y
  have h₂ : Q2step h m k j V (D1 a V A) μ ν y = 0 := by
    rw [Q2step_apply, meanTransport, sum_eq_zero fun x _ ↦ sum_eq_zero fun s hs ↦
      sum_eq_zero fun t ht ↦ ?_, smul_zero, smul_zero]
    rw [D1_eq_zero_of_plaqIn a V (plaqIn_translate (y₀ := up h m k j y) hμν (offP_inM h x)
      (mem_range.1 hs) (mem_range.1 ht)) hA, BlockAverageTransports.Ad_zero]
  rw [h₂, D1, Dfw, Dfw, hQ μ y hR₀ hRμ, hQ ν y hR₀ hRν, hQ ν _ hRμ hRμν,
    hQ μ _ hRν (by rwa [add_right_comm])]
  simp [Ad]

/-! ### The transpose of the remainder -/

/-- **The transpose of `eq:curl-average`**: `Q(V)ᵀ D_{V'}ᵀ Z - D_Vᵀ Q^{(2)}(V)ᵀ Z` is the transpose
of the remainder `D_{V'} Q(V) - Q^{(2)}(V) D_V`, on antisymmetric `2`-forms. -/
theorem pairForm1_curlRemainderT (hj : j < k) (V : Config N (nn h m k j))
    (V' : Config N (nn h m k (j + 1))) (a : ℂ) {Z : Form2 N (nn h m k (j + 1))}
    (hZ : ∀ μ ν, μ ≠ ν → Z ν μ = fun y ↦ -Z μ ν y) (A : Form1 N (nn h m k j)) :
    pairForm1 a (QstepT h m k j V (Ds2 (a * (2 * h + 1 : ℕ)) V' Z) - Ds2 a V (Q2stepT hj V Z)) A =
      pair2 (a * (2 * h + 1 : ℕ)) Z (fun μ ν y ↦
        D1 (a * (2 * h + 1 : ℕ)) V' (Qstep h m k j V A) μ ν y -
          Q2step h m k j V (D1 a V A) μ ν y) := by
  have h₁ {n : ℕ} [NeZero n] (b : ℂ) (B B' : Form1 N n) : pairForm1 b B B' = pair1 b B B' := by
    simp only [pairForm1_apply', wpair_apply, pair1, pair0]
  rw [map_sub, LinearMap.sub_apply, pairForm1_QstepT, pairForm1_symm, h₁, ← pair2_D1 _ _ _ _ hZ,
    pairForm1_symm, h₁, ← pair2_D1 _ _ _ _ fun μ ν hμν ↦ Q2stepT_swap hj V (hZ μ ν hμν),
    pair2_comm a, pair2_Q2stepT, pair2_comm _ (D1 _ V' _), ← pair2_sub_right]
  rfl

/-- **The curl of an average, for the transposes** (Supplement, `lem:curl-average`). There are
numbers `c > 0` and `C`, which depend on `N` and `L = 2h + 1` only, with the following property. Let
`b = (s, μ)` be a bond of `T^{(j)}`, of the spacing `a`. Suppose that for every plaquette `p'` of
`T^{(j+1)}` whose box contains `b`, the plaquettes of the gauge field `V` in this box are at most
`ω ≤ c`, `V'` is equal to `M(V)` on the two bonds of `p'` at its first corner, and `‖Z(p')‖ ≤ M`.
Then `‖(Q(V)ᵀ D_{V'}ᵀ Z)(b) - (D_Vᵀ Q^{(2)}(V)ᵀ Z)(b)‖ ≤ 24 N L⁴ C ω |a|⁻¹ M`. The numbers
come from `exists_norm_D1_Qstep_sub_Q2step_le`. -/
theorem exists_norm_QstepT_Ds2_sub_Ds2_Q2stepT_le (N h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ} (hj : j < k), 4 * h + 4 ≤ nn h m k j →
      ∀ {V : Config N (nn h m k j)}, V.IsGaugeField → ∀ {V' : Config N (nn h m k (j + 1))}
        {Z : Form2 N (nn h m k (j + 1))} {μ : Fin 4} {s : Site (nn h m k j)} {a : ℂ} {ω M : ℝ},
      a ≠ 0 → 0 ≤ ω → ω ≤ c → 0 ≤ M → (∀ κ ν, κ ≠ ν → Z ν κ = fun y ↦ -Z κ ν y) →
      (∀ κ ν y, κ < ν → s ∈ boxR (up h m k j y) (loD h) (hiD h κ ν) →
        s + unit _ μ ∈ boxR (up h m k j y) (loD h) (hiD h κ ν) →
        PlaqBoundHS V (boxR (up h m k j y) (loD h) (hiD h κ ν)) ω ∧
          V' κ y = avgM V (up h m k j y) κ h ∧ V' ν y = avgM V (up h m k j y) ν h ∧
          ‖Z κ ν y‖ ≤ M) →
      ‖QstepT h m k j V (Ds2 (a * (2 * h + 1 : ℕ)) V' Z) μ s - Ds2 a V (Q2stepT hj V Z) μ s‖ ≤
        24 * N * (2 * h + 1 : ℕ) ^ 4 * C * ω * ‖a‖⁻¹ * M := by
  classical
  obtain ⟨c, C, hc, hC, hR⟩ := exists_norm_D1_Qstep_sub_Q2step_le N h
  refine ⟨c, C, hc, hC, ?_⟩
  intro m k j hj hn V hV V' Z μ s a ω M ha hω hωc hM hZ H
  set b : ℂ := a * (2 * h + 1 : ℕ) with hb
  have key : ‖(QstepT h m k j V (Ds2 b V' Z) - Ds2 a V (Q2stepT hj V Z)) μ s‖ ≤
      N * ((2 * h + 1 : ℕ) ^ 4 * (24 * (C * ω * ‖a‖⁻¹ * M))) := by
    refine norm_le_of_forall_norm_ntr_mul_le fun X ↦ ?_
    set r : Form2 N (nn h m k (j + 1)) := fun κ ν y ↦
      D1 b V' (Qstep h m k j V (single1 μ s X)) κ ν y -
        Q2step h m k j V (D1 a V (single1 μ s X)) κ ν y with hr
    -- each plaquette contributes only if its box contains `b`
    have hterm (κ ν : Fin 4) (hκν : κ < ν) (y : Site (nn h m k (j + 1))) :
        ‖ntr (Z κ ν y * r κ ν y)‖ ≤
          if y ∈ plaqReaders hj s κ ν then C * ω * ‖a‖⁻¹ * M * ‖X‖ else 0 := by
      by_cases hs : s ∈ boxR (up h m k j y) (loD h) (hiD h κ ν) ∧
          s + unit _ μ ∈ boxR (up h m k j y) (loD h) (hiD h κ ν)
      · obtain ⟨hP, hκ, hν, hZy⟩ := H κ ν y hκν hs.1 hs.2
        rw [ite_eq_left (mem_plaqReaders hj hκν.ne hs.1)]
        refine (RetainedNear.norm_ntr_mul_op _ _).trans
          ((mul_le_mul hZy (hR hj hn hV a hκν.ne hω hωc (norm_nonneg X) hP hκ hν
            fun ρ z _ _ ↦ norm_single1_apply_le μ s X ρ z) (norm_nonneg _) hM).trans_eq (by ring))
      · have h0 : r κ ν y = 0 := curlRemainder_eq_zero hj V V' a b hκν.ne fun ρ z hz hz' ↦
          (single1_apply ..).trans (ite_eq_right fun ⟨hρ, hz₀⟩ ↦
            hs ⟨hz₀ ▸ hz, hρ ▸ hz₀ ▸ hz'⟩)
        rw [h0, mul_zero, ntr, Matrix.trace_zero, mul_zero, norm_zero]
        split_ifs <;> positivity
    have e := pairForm1_curlRemainderT hj V V' a hZ (single1 μ s X)
    rw [pairForm1_symm, pairForm1_single1, ← hb, ← hr] at e
    have e' : ntr (X * (QstepT h m k j V (Ds2 b V' Z) - Ds2 a V (Q2stepT hj V Z)) μ s) =
        ((2 * h + 1 : ℕ) : ℂ) ^ 4 *
          ∑ κ, ∑ ν, if κ < ν then ∑ y, ntr (Z κ ν y * r κ ν y) else 0 := by
      refine mul_left_cancel₀ (pow_ne_zero 4 ha) (e.trans ?_)
      simp only [pair2, pair0, ← mul_sum, ← mul_ite_zero, hb, mul_pow, mul_assoc]
    have hplane (κ ν : Fin 4) : ‖if κ < ν then ∑ y, ntr (Z κ ν y * r κ ν y) else 0‖ ≤
        if κ < ν then 4 * (C * ω * ‖a‖⁻¹ * M * ‖X‖) else 0 := by
      split_ifs with hκν
      · refine (norm_sum_le_of_le _ fun y _ ↦ hterm κ ν hκν y).trans ?_
        rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_four) (by positivity)
      · rw [norm_zero]
    rw [e', norm_mul, norm_pow, Complex.norm_natCast, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_sum_le_of_le _ fun κ _ ↦ norm_sum_le_of_le _ fun ν _ ↦ hplane κ ν).trans_eq ?_
    simp only [Fin.sum_univ_four, Fin.isValue, Fin.reduceLT, ite_true, ite_false]
    ring
  exact key.trans_eq (by ring)

end MultiscaleAverages

end CoreLean
