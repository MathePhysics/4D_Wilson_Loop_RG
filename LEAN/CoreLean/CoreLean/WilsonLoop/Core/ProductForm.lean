module

public import CoreLean.HolderTelescope
public import CoreLean.NearDataPsi
public import CoreLean.WilsonLoop.Core.GaugeFieldValues
public import CoreLean.WilsonLoop.Core.MovedPairConfig
public import CoreLean.WilsonLoop.Core.ProductLipschitz
public import CoreLean.WilsonLoop.Core.ReferenceField

/-!
# The norms in a unit of the form of a product

The form `𝔷` of a product `e^{ia₀𝐀}e^{ia₀A'} = e^{ia₀𝔷}` (`movedForm`, `lem:product`) in the norms
of `eq:unit-norms`: the norm `N(𝔷; x)` in a unit `a`, and the increments of its first differences
along the shortest paths.  The proofs of the Core use them in "By Lemma `lem:product` … the
logarithm of the product is the sum of the three fields up to terms which, with their first
differences, are at most the sum" and "The commutators of the product are products of fields which
are bounded with their first differences in the unit and whose first differences have this modulus"
(the proof of `prop:second-configuration`, before `eq:box-frame-field` and before
`eq:box-frame-holder`; `lem:chain-link`, `lem:move-sources`(ii)).

## Main statements

For a gauge field `U` with values in `G`, a unit `a ≥ a₀`, and fields whose norms `N(·; p)` are at
most `m` at the sites `p` between `x` and `z`:

* `norm_transport_sub_le`, `mul_norm_transport_sub_le`: a field changes by at most
  `m (|z - x|₁ a₀ / a)` along a shortest path; `norm_transport_sub_le_of_mem` asks for the bound at
  the bonds of a set `X` which contains the path.
* `unitNorm_movedForm_le_one_add_mul`: `N(𝔷; x) ≤ (1 + 64 s)(N(𝐀; x) + N(A'; x))` for norms at most
  `s ≤ 1/8`; `unitNorm_movedForm_le` is the case of the norms at most `1/512`, with the constant 2.
* `sq_mul_gradIncrement_movedForm_le`: the increments of the first differences of `𝔷` are at most 20
  times those of `𝐀` and `A'`, up to `7680 m² (|z - x|₁ a₀ / a)`.
* `unitNorm_le_of_eq_expU`, `sq_mul_gradIncrement_le_of_eq_expU`: the norms of the form `A` of the
  gauge field `U = e^{ia₀A}` itself, from those with the trivial gauge field.

## References

* Core `lem:product`, `eq:unit-norms`, `eq:adjoint-lipschitz`, and the proof of
  `prop:second-configuration`, "The gauge of the base in a box".
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticePaths LatticeKappa

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : Scales} {G : GaugeGroup N} {U : Config N S.size} {A A' c : Form1 N S.size} {a m : ℝ}
  {x z : Site S.size}

/-! ### The components of the norms -/

theorem mul_norm_le_unitNorm (ha : 0 ≤ a) (ν : Fin 4) : a * ‖c ν x‖ ≤ unitNorm U c a x :=
  (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun μ ↦ c μ x) ν) ha).trans
    (le_add_of_nonneg_right (by positivity))

theorem sq_mul_norm_gradU_le_unitNorm (ha : 0 ≤ a) (i : Fin 4 × Fin 4) :
    a ^ 2 * ‖gradU (S.spacing 0 : ℂ) U c i x‖ ≤ unitNorm U c a x :=
  (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i ↦ gradU (S.spacing 0 : ℂ) U c i x) i)
    (sq_nonneg a)).trans (le_add_of_nonneg_left (by positivity))

/-- A bound of the components bounds the norm `N(c; x)`. -/
theorem unitNorm_le_add (ha : 0 ≤ a) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : ∀ ν, a * ‖c ν x‖ ≤ p) (h' : ∀ i, a ^ 2 * ‖gradU (S.spacing 0 : ℂ) U c i x‖ ≤ q) :
    unitNorm U c a x ≤ p + q := by
  refine add_le_add ?_ ?_
  · rcases ha.eq_or_lt with rfl | ha
    · simpa
    · rw [← le_div_iff₀' ha]
      exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν ↦ (le_div_iff₀' ha).2 (h ν)
  · rcases ha.eq_or_lt with rfl | ha
    · simpa
    · rw [← le_div_iff₀' (by positivity)]
      exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦
        (le_div_iff₀' (by positivity)).2 (h' i)

/-- `a₀ (∇_U c)_{μν}(x) = Ad_{U(b)} c_ν(x + e_μ) - c_ν(x)`. -/
theorem spacing_smul_gradU (μ ν : Fin 4) :
    (S.spacing 0 : ℂ) • gradU (S.spacing 0 : ℂ) U c (μ, ν) x =
      Ad (U μ x) (c ν (x + unit _ μ)) - c ν x := by
  rw [gradU, Dfw, smul_inv_smul₀ (by exact_mod_cast (S.spacing_pos 0).ne')]

theorem norm_Ad_sub_eq (μ ν : Fin 4) :
    ‖Ad (U μ x) (c ν (x + unit _ μ)) - c ν x‖ =
      S.spacing 0 * ‖gradU (S.spacing 0 : ℂ) U c (μ, ν) x‖ := by
  rw [← spacing_smul_gradU, norm_smul, Complex.norm_real, Real.norm_of_nonneg (S.spacing_pos 0).le]

/-- The field at the other end of a bond is bounded by the norm at the first end. -/
theorem mul_norm_add_unit_le (hU : IsGField G U) (ha : S.spacing 0 ≤ a) (μ ν : Fin 4) :
    a * ‖c ν (x + unit _ μ)‖ ≤ unitNorm U c a x := by
  have h₀ := S.spacing_pos 0
  have ha' := h₀.trans_le ha
  have h := norm_le_insert' (Ad (U μ x) (c ν (x + unit _ μ))) (c ν x)
  rw [G.opNorm_Ad (hU μ x), norm_Ad_sub_eq] at h
  refine (mul_le_mul_of_nonneg_left h ha'.le).trans ?_
  rw [mul_add, ← mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun μ ↦ c μ x) ν) ha'.le) ?_
  exact mul_le_mul (by nlinarith) (norm_le_pi_norm (fun i ↦ gradU (S.spacing 0 : ℂ) U c i x) (μ, ν))
    (norm_nonneg _) (by positivity)

/-! ### The change of a field along a shortest path -/

/-- **The change of a function on the sites along a shortest path in `X`** from `x` to `z` is at
most `|z - x|₁` times the bound of its covariant differences at the bonds of `X` whose two ends are
not farther from `x` than `z`. -/
theorem norm_transport_sub_le_of_mem (hU : IsGField G U) {X : Finset (Site S.size)}
    {γ : List (Bond S.size)} (hγ : IsShortest x z γ) (hX : ∀ b ∈ γ, b.site ∈ X ∧ b.plus ∈ X)
    {f : Site S.size → Mat} {δ : ℝ}
    (h : ∀ b ∈ bondsIn X, d1 x b.2 ≤ d1 x z → d1 x (b.2 + unit _ b.1) ≤ d1 x z →
      ‖Ad (U b.1 b.2) (f (b.2 + unit _ b.1)) - f b.2‖ ≤ δ) :
    ‖Ad (U.hol γ) (f z) - f x‖ ≤ d1 x z * δ := by
  have hbond : ∀ b ∈ γ, ‖bondDiff U f b‖ ≤ δ := fun b hb ↦ by
    obtain ⟨h₁, h₂⟩ := between_of_shortest hγ b hb
    obtain ⟨hs, hp⟩ := hX b hb
    obtain ⟨p, μ, s⟩ := b
    cases s with
    | true =>
      simpa [bondDiff, Config.val, Bond.plus] using
        h (μ, p) (mem_bondsIn.2 ⟨hs, hp⟩) (by simpa using Nat.le.intro h₁)
          (by simpa [Bond.plus] using Nat.le.intro h₂)
    | false =>
      have e : bondDiff U f ⟨p, μ, false⟩ = -Ad (U μ (p - unit _ μ))⁻¹
          (Ad (U μ (p - unit _ μ)) (f (p - unit _ μ + unit _ μ)) - f (p - unit _ μ)) := by
        simp [bondDiff, Config.val, Bond.plus, Ad_sub, ← Ad_mul, Ad_one]
      rw [e, norm_neg, G.opNorm_Ad (G.carrier.inv_mem (hU _ _))]
      exact h (μ, p - unit _ μ) (mem_bondsIn.2 ⟨hp, by simpa using hs⟩)
        (by simpa [Bond.plus] using Nat.le.intro h₂) (by simpa using Nat.le.intro h₁)
  have ht := telescope_le U f (C := 1) γ x 1 hγ.1 fun π _ Z ↦ by
    rw [Ad_one, G.opNorm_Ad (hU.hol_mem π), one_mul]
  rw [Ad_one, hγ.2.1, one_mul] at ht
  have hsum := List.sum_le_length_nsmul (γ.map fun b ↦ ‖bondDiff U f b‖) δ fun t ht ↦ by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ht
    exact hbond b hb
  rw [List.length_map, hγ.2.2, nsmul_eq_mul] at hsum
  exact ht.trans hsum

/-- **The change of a function on the sites along a shortest path** from `x` to `z` is at most
`|z - x|₁` times the bound of its covariant differences at the sites which are not farther from `x`
than `z`. -/
theorem norm_transport_sub_le (hU : IsGField G U) {γ : List (Bond S.size)}
    (hγ : IsShortest x z γ) {f : Site S.size → Mat} {δ : ℝ}
    (h : ∀ p, d1 x p ≤ d1 x z → ∀ μ, ‖Ad (U μ p) (f (p + unit _ μ)) - f p‖ ≤ δ) :
    ‖Ad (U.hol γ) (f z) - f x‖ ≤ d1 x z * δ :=
  norm_transport_sub_le_of_mem hU hγ (X := univ) (fun _ _ ↦ ⟨mem_univ _, mem_univ _⟩)
    fun b _ hb _ ↦ h b.2 hb b.1

/-- **A field changes by at most `m (|z - x|₁ a₀ / a)` along a shortest path** from `x` to `z`, in
the unit `a`, if `N(c; p) ≤ m` at the sites `p` which are not farther from `x` than `z`. -/
theorem mul_norm_transport_sub_le (hU : IsGField G U) (ha : 0 < a) {γ : List (Bond S.size)}
    (hγ : IsShortest x z γ) (hm : ∀ p, d1 x p ≤ d1 x z → unitNorm U c a p ≤ m) (ν : Fin 4) :
    a * ‖Ad (U.hol γ) (c ν z) - c ν x‖ ≤ m * (S.spacing 0 * d1 x z / a) := by
  refine (mul_le_mul_of_nonneg_left (norm_transport_sub_le hU hγ (f := c ν)
    (δ := S.spacing 0 * (m / a ^ 2)) fun p hp μ ↦ ?_) ha.le).trans_eq (by field_simp)
  rw [norm_Ad_sub_eq]
  refine mul_le_mul_of_nonneg_left ?_ (S.spacing_pos 0).le
  rw [le_div_iff₀' (by positivity)]
  exact (sq_mul_norm_gradU_le_unitNorm ha.le _).trans (hm p hp)

/-! ### The form of a product -/

/-- **The norm of the form of a product, up to the size `1/8`** (`lem:product` in the unit `a`):
`N(𝔷; x) ≤ (1 + 64 s)(N(𝐀; x) + N(A'; x))` if both norms are at most `s ≤ 1/8`. -/
theorem unitNorm_movedForm_le_one_add_mul (hU : IsGField G U) (ha : S.spacing 0 ≤ a) {s : ℝ}
    (hs : s ≤ 1 / 8) (h : unitNorm U A a x ≤ s) (h' : unitNorm U A' a x ≤ s) :
    unitNorm U (movedForm (S.spacing 0) A A') a x ≤
      (1 + 64 * s) * (unitNorm U A a x + unitNorm U A' a x) := by
  have h₀ := S.spacing_pos 0
  have ha' := h₀.trans_le ha
  have hs₀ : 0 ≤ s := (unitNorm_nonneg ha'.le).trans h
  have small {M : Mat} (hM : a * ‖M‖ ≤ s) : S.spacing 0 * ‖M‖ ≤ s :=
    (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans hM
  have hA (ν : Fin 4) := small ((mul_norm_le_unitNorm (U := U) ha'.le ν).trans h)
  have hA' (ν : Fin 4) := small ((mul_norm_le_unitNorm (U := U) ha'.le ν).trans h')
  -- the error of `lem:product` at two pairs of matrices of the sizes `s / a₀`
  have key {X Y X' Y' : Mat} (hX : S.spacing 0 * ‖X‖ ≤ s) (hY : S.spacing 0 * ‖Y‖ ≤ s)
      (hX' : S.spacing 0 * ‖X'‖ ≤ s) (hY' : S.spacing 0 * ‖Y'‖ ≤ s) :
      ‖((S.spacing 0 : ℝ) : ℂ)⁻¹ • psi ((S.spacing 0 : ℂ) • X') ((S.spacing 0 : ℂ) • Y') -
        ((S.spacing 0 : ℝ) : ℂ)⁻¹ • psi ((S.spacing 0 : ℂ) • X) ((S.spacing 0 : ℂ) • Y)‖ ≤
      (1 + 64 * s) * (‖X' - X‖ + ‖Y' - Y‖) := by
    have k := norm_inv_smul_psi_sub_sub_sub_le h₀ (hX.trans hs) (hY.trans hs) (hX'.trans hs)
      (hY'.trans hs)
    have k₁ := norm_le_insert' (_ - _ - (X' - X)) (Y' - Y) |>.trans (add_le_add_right k _)
    have k₂ := norm_le_insert' (_ - _) (X' - X) |>.trans (add_le_add_right k₁ _)
    have k₃ := mul_le_mul_of_nonneg_right hY' (norm_nonneg (X' - X))
    have k₄ := mul_le_mul_of_nonneg_right hX (norm_nonneg (Y' - Y))
    refine k₂.trans ?_
    linarith
  refine (unitNorm_le_add ha'.le
    (p := (1 + 64 * s) * (a * ‖fun μ ↦ A μ x‖ + a * ‖fun μ ↦ A' μ x‖))
    (q := (1 + 64 * s) * (a ^ 2 * ‖fun i ↦ gradU (S.spacing 0 : ℂ) U A i x‖ +
      a ^ 2 * ‖fun i ↦ gradU (S.spacing 0 : ℂ) U A' i x‖)) (by positivity) (by positivity)
    (fun ν ↦ ?_) fun ⟨μ, ν⟩ ↦ ?_).trans_eq (by simp only [unitNorm]; ring)
  · have k := key (X := 0) (Y := 0) (by simpa) (by simpa) (hA ν) (hA' ν)
    rw [smul_zero, psi_zero_right (by simp), smul_zero, sub_zero, sub_zero, sub_zero] at k
    refine (mul_le_mul_of_nonneg_left (k.trans (mul_le_mul_of_nonneg_left (add_le_add
      (norm_le_pi_norm (fun μ ↦ A μ x) ν) (norm_le_pi_norm (fun μ ↦ A' μ x) ν)) (by positivity)))
      ha'.le).trans_eq (by ring)
  · have k := key (hA ν) (hA' ν)
      (X' := Ad (U μ x) (A ν (x + unit _ μ))) (Y' := Ad (U μ x) (A' ν (x + unit _ μ)))
      (by rw [G.opNorm_Ad (hU μ x)]; exact small ((mul_norm_add_unit_le hU ha μ ν).trans h))
      (by rw [G.opNorm_Ad (hU μ x)]; exact small ((mul_norm_add_unit_le hU ha μ ν).trans h'))
    rw [← Ad_smul, ← Ad_smul, ← Ad_psi, ← Ad_smul, ← movedForm_apply, ← movedForm_apply,
      norm_Ad_sub_eq, norm_Ad_sub_eq, norm_Ad_sub_eq, ← mul_add, mul_left_comm,
      mul_le_mul_iff_right₀ h₀] at k
    refine (mul_le_mul_of_nonneg_left (k.trans (mul_le_mul_of_nonneg_left (add_le_add
      (norm_le_pi_norm (fun i ↦ gradU (S.spacing 0 : ℂ) U A i x) (μ, ν))
      (norm_le_pi_norm (fun i ↦ gradU (S.spacing 0 : ℂ) U A' i x) (μ, ν))) (by positivity)))
      (sq_nonneg a)).trans_eq (by ring)

/-- **The norm of the form of a product** (`lem:product` in the unit `a`):
`N(𝔷; x) ≤ 2 (N(𝐀; x) + N(A'; x))`. -/
theorem unitNorm_movedForm_le (hU : IsGField G U) (ha : S.spacing 0 ≤ a)
    (h : unitNorm U A a x ≤ 1 / 512) (h' : unitNorm U A' a x ≤ 1 / 512) :
    unitNorm U (movedForm (S.spacing 0) A A') a x ≤
      2 * (unitNorm U A a x + unitNorm U A' a x) := by
  have h₀ := (S.spacing_pos 0).le.trans ha
  refine (unitNorm_movedForm_le_one_add_mul hU ha (by norm_num) h h').trans
    (mul_le_mul_of_nonneg_right (by norm_num)
      (add_nonneg (unitNorm_nonneg h₀) (unitNorm_nonneg h₀)))

/-- The increments of the first differences along a shortest path from a site to itself vanish. -/
theorem gradIncrement_of_d1_eq_zero {γ : List (Bond S.size)} (hγ : IsShortest x z γ)
    (h : d1 x z = 0) : gradIncrement U c x z γ = 0 := by
  obtain rfl : γ = [] := List.eq_nil_of_length_eq_zero (hγ.2.2.trans h)
  obtain rfl : x = z := hγ.2.1
  simp [gradIncrement, Config.hol, Ad_one, ← Pi.zero_def]

/-- The four corners `c_ν(x)`, `Ad c_ν(x + e_μ)`, `Ad c_ν(z)`, `Ad c_ν(z + e_μ)` of an increment of
the first differences, transported to `x`: their size, the sides of the square, and its second
difference. -/
private theorem corners (hU : IsGField G U) (ha : S.spacing 0 ≤ a) {γ : List (Bond S.size)}
    (hγ : IsShortest x z γ) (hd : 1 ≤ d1 x z) (hm' : m ≤ 1 / 128)
    (hm : ∀ p, d1 x p ≤ d1 x z → unitNorm U c a p ≤ m) (μ ν : Fin 4) :
    (S.spacing 0 * ‖c ν x‖ ≤ 1 / 128 ∧ S.spacing 0 * ‖Ad (U μ x) (c ν (x + unit _ μ))‖ ≤ 1 / 128 ∧
      S.spacing 0 * ‖Ad (U.hol γ) (c ν z)‖ ≤ 1 / 128 ∧
      S.spacing 0 * ‖Ad (U.hol γ) (Ad (U μ z) (c ν (z + unit _ μ)))‖ ≤ 1 / 128) ∧
    (‖Ad (U μ x) (c ν (x + unit _ μ)) - c ν x‖ ≤ S.spacing 0 * (m / a ^ 2) ∧
      ‖Ad (U.hol γ) (Ad (U μ z) (c ν (z + unit _ μ))) - Ad (U.hol γ) (c ν z)‖ ≤
        S.spacing 0 * (m / a ^ 2) ∧
      ‖Ad (U.hol γ) (Ad (U μ z) (c ν (z + unit _ μ))) - Ad (U μ x) (c ν (x + unit _ μ))‖ ≤
        3 * d1 x z * (S.spacing 0 * (m / a ^ 2))) ∧
    ‖Ad (U.hol γ) (Ad (U μ z) (c ν (z + unit _ μ))) - Ad (U μ x) (c ν (x + unit _ μ)) -
        Ad (U.hol γ) (c ν z) + c ν x‖ ≤ S.spacing 0 * gradIncrement U c x z γ := by
  have h₀ := S.spacing_pos 0
  have ha' := h₀.trans_le ha
  have hx : unitNorm U c a x ≤ m := hm x (by simp [d1, cd_zero])
  have hz : unitNorm U c a z ≤ m := hm z le_rfl
  have hm₀ : 0 ≤ m := (unitNorm_nonneg ha'.le).trans hx
  have small {M : Mat} (hM : a * ‖M‖ ≤ m) : S.spacing 0 * ‖M‖ ≤ 1 / 128 :=
    (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans (hM.trans hm')
  have side {p : Site S.size} (hp : unitNorm U c a p ≤ m) :
      ‖Ad (U μ p) (c ν (p + unit _ μ)) - c ν p‖ ≤ S.spacing 0 * (m / a ^ 2) := by
    rw [norm_Ad_sub_eq]
    refine mul_le_mul_of_nonneg_left ?_ h₀.le
    rw [le_div_iff₀' (by positivity)]
    exact (sq_mul_norm_gradU_le_unitNorm ha'.le _).trans hp
  have s₁ := side hx
  have s₂ : ‖Ad (U.hol γ) (Ad (U μ z) (c ν (z + unit _ μ))) - Ad (U.hol γ) (c ν z)‖ ≤
      S.spacing 0 * (m / a ^ 2) := by
    rw [← Ad_sub, G.opNorm_Ad (hU.hol_mem γ)]
    exact side hz
  have s₃ : ‖Ad (U.hol γ) (c ν z) - c ν x‖ ≤ d1 x z * (S.spacing 0 * (m / a ^ 2)) := by
    have := mul_norm_transport_sub_le hU ha' hγ hm ν
    rw [← le_div_iff₀' ha'] at this
    exact this.trans_eq (by field_simp)
  have hd' : (1 : ℝ) ≤ d1 x z := by exact_mod_cast hd
  refine ⟨⟨small ((mul_norm_le_unitNorm ha'.le ν).trans hx), ?_, ?_, ?_⟩, ⟨s₁, s₂, ?_⟩, ?_⟩
  · rw [G.opNorm_Ad (hU _ _)]
    exact small ((mul_norm_add_unit_le hU ha μ ν).trans hx)
  · rw [G.opNorm_Ad (hU.hol_mem γ)]
    exact small ((mul_norm_le_unitNorm ha'.le ν).trans hz)
  · rw [G.opNorm_Ad (hU.hol_mem γ), G.opNorm_Ad (hU _ _)]
    exact small ((mul_norm_add_unit_le hU ha μ ν).trans hz)
  · have e : Ad (U.hol γ) (Ad (U μ z) (c ν (z + unit _ μ))) - Ad (U μ x) (c ν (x + unit _ μ)) =
        (Ad (U.hol γ) (Ad (U μ z) (c ν (z + unit _ μ))) - Ad (U.hol γ) (c ν z)) +
          (Ad (U.hol γ) (c ν z) - c ν x) - (Ad (U μ x) (c ν (x + unit _ μ)) - c ν x) := by abel
    rw [e]
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add s₂ s₃))
      s₁).trans ?_)
    have : 0 ≤ S.spacing 0 * (m / a ^ 2) := by positivity
    nlinarith
  · have e : Ad (U.hol γ) (Ad (U μ z) (c ν (z + unit _ μ))) - Ad (U μ x) (c ν (x + unit _ μ)) -
        Ad (U.hol γ) (c ν z) + c ν x = (S.spacing 0 : ℂ) •
          (Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U c (μ, ν) z) -
            gradU (S.spacing 0 : ℂ) U c (μ, ν) x) := by
      rw [smul_sub, ← Ad_smul, spacing_smul_gradU, spacing_smul_gradU, Ad_sub]
      abel
    rw [e, norm_smul, Complex.norm_real, Real.norm_of_nonneg h₀.le]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i ↦ Ad (U.hol γ)
      (gradU (S.spacing 0 : ℂ) U c i z) - gradU (S.spacing 0 : ℂ) U c i x) (μ, ν)) h₀.le

/-- **The first differences of the form of a product along a shortest path** (`lem:product`, the
second difference of `Ψ`, in the unit `a`): their increments are at most 20 times those of the two
fields, up to a term with the modulus `|z - x|₁ a₀ / a`. -/
theorem sq_mul_gradIncrement_movedForm_le (hU : IsGField G U) (ha : S.spacing 0 ≤ a)
    (hm' : m ≤ 1 / 128) {γ : List (Bond S.size)} (hγ : IsShortest x z γ)
    (h : ∀ p, d1 x p ≤ d1 x z → unitNorm U A a p ≤ m)
    (h' : ∀ p, d1 x p ≤ d1 x z → unitNorm U A' a p ≤ m) :
    a ^ 2 * gradIncrement U (movedForm (S.spacing 0) A A') x z γ ≤
      20 * (a ^ 2 * gradIncrement U A x z γ + a ^ 2 * gradIncrement U A' x z γ) +
        7680 * m ^ 2 * (S.spacing 0 * d1 x z / a) := by
  have h₀ := S.spacing_pos 0
  have ha' := h₀.trans_le ha
  have hm₀ : 0 ≤ m := (unitNorm_nonneg ha'.le).trans (h x (by simp [d1, cd_zero]))
  have i₁ : 0 ≤ gradIncrement U A x z γ := gradIncrement_nonneg
  have i₂ : 0 ≤ gradIncrement U A' x z γ := gradIncrement_nonneg
  rcases Nat.eq_zero_or_pos (d1 x z) with hd | hd
  · rw [gradIncrement_of_d1_eq_zero hγ hd, mul_zero]
    positivity
  rw [← le_div_iff₀' (by positivity)]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ⟨μ, ν⟩ ↦ ?_
  obtain ⟨⟨a₁, a₂, a₃, a₄⟩, ⟨b₁, b₂, b₃⟩, b₄⟩ := corners hU ha hγ hd hm' h μ ν
  obtain ⟨⟨a₁', a₂', a₃', a₄'⟩, ⟨b₁', b₂', b₃'⟩, b₄'⟩ := corners hU ha hγ hd hm' h' μ ν
  have pair {X Y : Mat} {q : ℝ} (hX : S.spacing 0 * ‖X‖ ≤ q) (hY : S.spacing 0 * ‖Y‖ ≤ q) :
      S.spacing 0 * ‖(X, Y)‖ ≤ q := by
    rw [Prod.norm_def, mul_max_of_nonneg _ _ h₀.le]
    exact max_le hX hY
  have key := NearDataPsi.psi_scaled_second_diff h₀ (pair a₁ a₁') (pair a₂ a₂') (pair a₃ a₃')
    (pair a₄ a₄')
  have e : Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U (movedForm (S.spacing 0) A A') (μ, ν) z) -
      gradU (S.spacing 0 : ℂ) U (movedForm (S.spacing 0) A A') (μ, ν) x =
      (S.spacing 0 : ℂ)⁻¹ • (S.spacing 0 : ℂ)⁻¹ •
        (psi ((S.spacing 0 : ℂ) • Ad (U.hol γ) (Ad (U μ z) (A ν (z + unit _ μ))))
            ((S.spacing 0 : ℂ) • Ad (U.hol γ) (Ad (U μ z) (A' ν (z + unit _ μ)))) -
          psi ((S.spacing 0 : ℂ) • Ad (U μ x) (A ν (x + unit _ μ)))
            ((S.spacing 0 : ℂ) • Ad (U μ x) (A' ν (x + unit _ μ))) -
          psi ((S.spacing 0 : ℂ) • Ad (U.hol γ) (A ν z))
            ((S.spacing 0 : ℂ) • Ad (U.hol γ) (A' ν z)) +
          psi ((S.spacing 0 : ℂ) • A ν x) ((S.spacing 0 : ℂ) • A' ν x)) := by
    simp only [gradU, Dfw, movedForm_apply, Ad_smul, Ad_sub, Ad_psi, smul_sub, smul_add]
    abel
  refine (congrArg norm e).trans_le ?_
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h₀.le, inv_mul_le_iff₀ h₀]
  refine (show _ ≤ _ from key).trans ?_
  set g := S.spacing 0 * (m / a ^ 2)
  have hg : 0 ≤ g := by positivity
  have n₁ : max ‖(Ad (U μ x) (A ν (x + unit _ μ)), Ad (U μ x) (A' ν (x + unit _ μ))) -
      (A ν x, A' ν x)‖ ‖(Ad (U.hol γ) (Ad (U μ z) (A ν (z + unit _ μ))),
        Ad (U.hol γ) (Ad (U μ z) (A' ν (z + unit _ μ)))) -
          (Ad (U.hol γ) (A ν z), Ad (U.hol γ) (A' ν z))‖ ≤ g :=
    max_le (max_le b₁ b₁') (max_le b₂ b₂')
  have n₂ : ‖(Ad (U.hol γ) (Ad (U μ z) (A ν (z + unit _ μ))),
      Ad (U.hol γ) (Ad (U μ z) (A' ν (z + unit _ μ)))) -
        (Ad (U μ x) (A ν (x + unit _ μ)), Ad (U μ x) (A' ν (x + unit _ μ)))‖ ≤ 3 * d1 x z * g :=
    max_le b₃ b₃'
  have n₃ : ‖(Ad (U.hol γ) (Ad (U μ z) (A ν (z + unit _ μ))),
      Ad (U.hol γ) (Ad (U μ z) (A' ν (z + unit _ μ)))) -
        (Ad (U μ x) (A ν (x + unit _ μ)), Ad (U μ x) (A' ν (x + unit _ μ))) -
          (Ad (U.hol γ) (A ν z), Ad (U.hol γ) (A' ν z)) + (A ν x, A' ν x)‖ ≤
      S.spacing 0 * (gradIncrement U A x z γ + gradIncrement U A' x z γ) :=
    max_le (b₄.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right i₂) h₀.le))
      (b₄'.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left i₁) h₀.le))
  calc _ ≤ 2560 * S.spacing 0 * g * (3 * d1 x z * g) +
        20 * (S.spacing 0 * (gradIncrement U A x z γ + gradIncrement U A' x z γ)) := by gcongr
    _ = S.spacing 0 * (20 * (gradIncrement U A x z γ + gradIncrement U A' x z γ) +
          7680 * (m / a) ^ 2 * d1 x z * (S.spacing 0 / a) ^ 2) := by
        simp only [g]
        field_simp
        ring
    _ ≤ S.spacing 0 * (20 * (gradIncrement U A x z γ + gradIncrement U A' x z γ) +
          7680 * (m / a) ^ 2 * d1 x z * (S.spacing 0 / a)) := by
        have : (S.spacing 0 / a) ^ 2 ≤ S.spacing 0 / a :=
          pow_le_of_le_one (by positivity) ((div_le_one ha').2 ha) two_ne_zero
        gcongr
    _ = _ := by
        field_simp

/-! ### The form of the gauge field itself -/

section Self

variable {t : ℝ}

/-- `a₀⁻¹ (Ad_{e^{ia₀A(b)}} - 1) A_ν(b_+)` is the difference of the covariant and of the plain first
differences of the form `A` of `U = e^{ia₀A}`. -/
private theorem gradU_eq_add_efun {μ ν : Fin 4}
    (hUA : U μ x = expU ((Complex.I * (S.spacing 0 : ℂ)) • A μ x)) :
    gradU (S.spacing 0 : ℂ) U A (μ, ν) x = gradU (S.spacing 0 : ℂ) 1 A (μ, ν) x +
      SpaceStability.efun (S.spacing 0) (A μ x) (A ν (x + unit _ μ)) := by
  simp only [gradU, Dfw, SpaceStability.efun, hUA, Pi.one_apply, Ad_one, mul_smul,
    Complex.coe_smul, ← Complex.ofReal_inv, ← smul_add]
  congr 1
  abel

/-- **The norm of the form of a gauge field** `U = e^{ia₀A}` with `U` itself as the background, from
that with the trivial gauge field (`eq:adjoint-lipschitz`). -/
theorem unitNorm_le_of_eq_expU (G : GaugeGroup N) (ha : S.spacing 0 ≤ a)
    (hUA : ∀ μ, U μ x = expU ((Complex.I * (S.spacing 0 : ℂ)) • A μ x))
    (h : unitNorm 1 A a x ≤ t) (ht : t ≤ 1 / 32) : unitNorm U A a x ≤ 2 * t := by
  have h₀ := S.spacing_pos 0
  have ha' := h₀.trans_le ha
  have ht₀ : 0 ≤ t := (unitNorm_nonneg ha'.le).trans h
  have hb : ∀ i, a ^ 2 * ‖gradU (S.spacing 0 : ℂ) U A i x‖ ≤
      a ^ 2 * ‖fun i ↦ gradU (S.spacing 0 : ℂ) 1 A i x‖ + t := fun ⟨μ, ν⟩ ↦ by
    have k₁ := (mul_norm_le_unitNorm (U := 1) (c := A) (x := x) ha'.le μ).trans h
    have k₂ := (mul_norm_add_unit_le (IsGField.one (G := G)) ha μ ν (c := A) (x := x)).trans h
    rw [gradU_eq_add_efun (hUA μ)]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg a)).trans ?_
    rw [mul_add]
    refine add_le_add (mul_le_mul_of_nonneg_left (norm_le_pi_norm
      (fun i ↦ gradU (S.spacing 0 : ℂ) 1 A i x) (μ, ν)) (sq_nonneg a)) ?_
    refine (mul_le_mul_of_nonneg_left (SpaceStability.efun_bound h₀
      ((mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans (k₁.trans ht)) _)
        (sq_nonneg a)).trans ?_
    calc _ = 8 * ((a * ‖A μ x‖) * (a * ‖A ν (x + unit _ μ)‖)) := by ring
      _ ≤ 8 * (t * t) := by gcongr
      _ ≤ t := by nlinarith
  refine (unitNorm_le_add ha'.le (p := a * ‖fun μ ↦ A μ x‖) (by positivity) (by positivity)
    (fun ν ↦ mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun μ ↦ A μ x) ν) ha'.le) hb).trans ?_
  rw [← add_assoc, two_mul]
  exact add_le_add_left h t

/-- The transport along a path changes a matrix by at most `6 t (|γ| a₀ / a)` times its norm, if the
form of the gauge field is at most `t / a` on the path. -/
private theorem norm_Ad_hol_sub_le_of_eq_expU (hU : IsGField G U) (ha : S.spacing 0 ≤ a)
    (ht : t ≤ 1 / 32) {γ : List (Bond S.size)} (hγ : IsShortest x z γ)
    (hUA : ∀ p, d1 x p ≤ d1 x z → ∀ μ,
      U μ p = expU ((Complex.I * (S.spacing 0 : ℂ)) • A μ p) ∧ a * ‖A μ p‖ ≤ t) (Y : Mat) :
    ‖Ad (U.hol γ) Y - Y‖ ≤ 6 * t * (S.spacing 0 * d1 x z / a) * ‖Y‖ := by
  have h₀ := S.spacing_pos 0
  have ha' := h₀.trans_le ha
  refine (norm_transport_sub_le hU hγ (f := fun _ ↦ Y) (δ := 6 * (S.spacing 0 * (t / a)) * ‖Y‖)
    fun p hp μ ↦ ?_).trans_eq (by ring)
  obtain ⟨e, hA⟩ := hUA p hp μ
  have hn : ‖(S.spacing 0 : ℂ) • A μ p‖ = S.spacing 0 * ‖A μ p‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h₀.le]
  have hs := (mul_le_mul_of_nonneg_right ha (norm_nonneg (A μ p))).trans (hA.trans ht)
  rw [e, mul_smul]
  refine (norm_Ad_exp_sub_le (hn.trans_le hs) Y).trans ?_
  rw [hn]
  have := (le_div_iff₀' ha').2 hA
  gcongr

/-- **The first differences of the form of a gauge field along a shortest path**, with the gauge
field `U = e^{ia₀A}` itself as the background, from those with the trivial gauge field: "the
transports by `e^{ia₀A}` and the commutator with `A` in the covariant difference being Lipschitz
continuous in the unit" (Core, before `eq:box-frame-holder`). -/
theorem sq_mul_gradIncrement_le_of_eq_expU (hU : IsGField G U) (ha : S.spacing 0 ≤ a)
    (ht : t ≤ 1 / 128) {γ : List (Bond S.size)} (hγ : IsShortest x z γ)
    (hUA : ∀ p, d1 x p ≤ d1 x z → ∀ μ,
      U μ p = expU ((Complex.I * (S.spacing 0 : ℂ)) • A μ p))
    (h : ∀ p, d1 x p ≤ d1 x z → unitNorm 1 A a p ≤ t) :
    a ^ 2 * gradIncrement U A x z γ ≤ a ^ 2 * gradIncrement 1 A x z γ +
      64 * t ^ 2 * (S.spacing 0 * d1 x z / a) := by
  have h₀ := S.spacing_pos 0
  have ha' := h₀.trans_le ha
  have h1 : IsGField G (1 : Config N S.size) := .one
  have hx₀ : d1 x x ≤ d1 x z := by simp [d1, cd_zero]
  have ht₀ : 0 ≤ t := (unitNorm_nonneg ha'.le).trans (h x hx₀)
  have i₁ : 0 ≤ gradIncrement 1 A x z γ := gradIncrement_nonneg
  rcases Nat.eq_zero_or_pos (d1 x z) with hd | hd
  · rw [gradIncrement_of_d1_eq_zero hγ hd, mul_zero]
    positivity
  rw [← le_div_iff₀' (by positivity)]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ⟨μ, ν⟩ ↦ ?_
  have hone : (1 : Config N S.size).hol γ = 1 := AxialReference.hol_one γ fun b _ ↦ by
    obtain ⟨p, κ, s⟩ := b
    cases s <;> simp [Config.val]
  obtain ⟨-, ⟨-, -, b₃⟩, -⟩ := corners h1 ha hγ hd ht h μ ν
  have b₁ := mul_norm_transport_sub_le h1 ha' hγ h μ
  simp only [hone, Pi.one_apply, Ad_one] at b₁ b₃
  have hA (p : Site S.size) (hp : d1 x p ≤ d1 x z) (κ : Fin 4) : a * ‖A κ p‖ ≤ t :=
    (mul_norm_le_unitNorm ha'.le κ).trans (h p hp)
  have small (p : Site S.size) (hp : d1 x p ≤ d1 x z) : S.spacing 0 * ‖A μ p‖ ≤ 1 / 32 :=
    ((mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans (hA p hp μ)).trans (by linarith)
  -- the transport along the path
  have c₁ := norm_Ad_hol_sub_le_of_eq_expU hU ha (by linarith) hγ
    (fun p hp μ ↦ ⟨hUA p hp μ, hA p hp μ⟩) (gradU (S.spacing 0 : ℂ) U A (μ, ν) z)
  have c₂ : a ^ 2 * ‖gradU (S.spacing 0 : ℂ) U A (μ, ν) z‖ ≤ 2 * t :=
    (sq_mul_norm_gradU_le_unitNorm ha'.le _).trans
      (unitNorm_le_of_eq_expU G ha (hUA z le_rfl) (h z le_rfl) (by linarith))
  -- the commutators with `A` in the covariant differences
  have c₃ := SpaceStability.efun_lipschitz h₀ (small x hx₀) (small z le_rfl)
    (A ν (x + unit _ μ)) (A ν (z + unit _ μ))
  have c₄ : a * ‖A ν (x + unit _ μ)‖ ≤ t := (mul_norm_add_unit_le h1 ha μ ν).trans (h x hx₀)
  have c₅ : ‖Ad ((1 : Config N S.size).hol γ) (gradU (S.spacing 0 : ℂ) 1 A (μ, ν) z) -
      gradU (S.spacing 0 : ℂ) 1 A (μ, ν) x‖ ≤ gradIncrement 1 A x z γ :=
    norm_le_pi_norm (fun i ↦ Ad ((1 : Config N S.size).hol γ)
      (gradU (S.spacing 0 : ℂ) 1 A i z) - gradU (S.spacing 0 : ℂ) 1 A i x) (μ, ν)
  rw [hone, Ad_one] at c₅
  have e : Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U A (μ, ν) z) -
      gradU (S.spacing 0 : ℂ) U A (μ, ν) x =
      (Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U A (μ, ν) z) -
          gradU (S.spacing 0 : ℂ) U A (μ, ν) z) +
        (gradU (S.spacing 0 : ℂ) 1 A (μ, ν) z - gradU (S.spacing 0 : ℂ) 1 A (μ, ν) x) +
        (SpaceStability.efun (S.spacing 0) (A μ z) (A ν (z + unit _ μ)) -
          SpaceStability.efun (S.spacing 0) (A μ x) (A ν (x + unit _ μ))) := by
    rw [gradU_eq_add_efun (hUA x hx₀ μ), gradU_eq_add_efun (hUA z le_rfl μ)]
    abel
  refine (congrArg norm e).trans_le ?_
  rw [le_div_iff₀' (by positivity)]
  set ρ := S.spacing 0 * d1 x z / a with hρ
  have hρ₀ : 0 ≤ ρ := by positivity
  have d₁ : a ^ 2 * ‖Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U A (μ, ν) z) -
      gradU (S.spacing 0 : ℂ) U A (μ, ν) z‖ ≤ 12 * t ^ 2 * ρ := by
    calc _ ≤ a ^ 2 * (6 * t * ρ * ‖gradU (S.spacing 0 : ℂ) U A (μ, ν) z‖) := by gcongr
      _ = 6 * t * ρ * (a ^ 2 * ‖gradU (S.spacing 0 : ℂ) U A (μ, ν) z‖) := by ring
      _ ≤ 6 * t * ρ * (2 * t) := by gcongr
      _ = _ := by ring
  have d₂ : a * ‖A ν (z + unit _ μ) - A ν (x + unit _ μ)‖ ≤ 3 * t * ρ := by
    refine (mul_le_mul_of_nonneg_left b₃ ha'.le).trans_eq ?_
    rw [hρ]
    field_simp
  have d₃ : a ^ 2 * ‖SpaceStability.efun (S.spacing 0) (A μ z) (A ν (z + unit _ μ)) -
      SpaceStability.efun (S.spacing 0) (A μ x) (A ν (x + unit _ μ))‖ ≤ 32 * t ^ 2 * ρ := by
    calc _ ≤ a ^ 2 * (8 * ‖A μ z‖ * ‖A ν (z + unit _ μ) - A ν (x + unit _ μ)‖ +
          8 * ‖A μ z - A μ x‖ * ‖A ν (x + unit _ μ)‖) := by gcongr
      _ = 8 * ((a * ‖A μ z‖) * (a * ‖A ν (z + unit _ μ) - A ν (x + unit _ μ)‖)) +
          8 * ((a * ‖A μ z - A μ x‖) * (a * ‖A ν (x + unit _ μ)‖)) := by ring
      _ ≤ 8 * (t * (3 * t * ρ)) + 8 * ((t * ρ) * t) := by
        have := hA z le_rfl μ
        gcongr
      _ = _ := by ring
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _))
    (sq_nonneg a)).trans ?_
  have d₄ := mul_le_mul_of_nonneg_left c₅ (sq_nonneg a)
  have : 0 ≤ t ^ 2 * ρ := by positivity
  nlinarith

end Self

end CoreLean.WilsonLoop

end
