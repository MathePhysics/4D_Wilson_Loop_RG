module

public import CoreLean.RetainedPairGeometry
public import CoreLean.WilsonLoop.Core.AdmissibleParams
public import CoreLean.WilsonLoop.Core.ProductForm

/-!
# The field of an ordered product of moves — Core `lem:factor-field`(ii)

## Main definitions and statements

* `factorField` folds the forms by `movedForm` in the order of the matrix product.
* `factorField_of_sum_le` bounds the field and its first differences in a common unit.
* `IsFactorField` records the value, exponential, smallness and norm conditions on `X`.
* `isFactorField_factorField` and `StepNumbers.IsAdmissible.isFactorField_factorField` give
  the exponential identity and the sum of the two supremum norms in `eq:factor-field`, with
  constant `factorFieldConst`.

## Implementation notes

The list of indices is in multiplication order, so the first move is at the right.
Only the scalar estimate groups terms by scale. The bound holds in any order.
We use the two cross terms of `eq:product-lipschitz` separately. This keeps the error
proportional to the size of the new factor, even for a long product. The norms use only
bonds and plaquettes of `X`, with no assumption on the fields outside.

## References

Core `lem:product`, `eq:product-lipschitz`, `lem:factor-field`, `eq:factor-field`,
`def:admissible`, `def:norms`(i).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open LatticePaths

variable {N m : ℕ} {ι : Type*}

/-- The logarithm in `lem:factor-field`(ii), with the indices listed from left to right
in the product of exponentials. For moves numbered in time order use `[m, …, 1]`. -/
def factorField (a : ℝ) (A : ι → Form1 N m) (l : List ι) : Form1 N m :=
  l.foldr (fun j B ↦ movedForm a (A j) B) 0

@[simp] theorem factorField_nil (a : ℝ) (A : ι → Form1 N m) : factorField a A [] = 0 := rfl

@[simp] theorem factorField_cons (a : ℝ) (A : ι → Form1 N m) (j : ι) (l : List ι) :
    factorField a A (j :: l) = movedForm a (A j) (factorField a A l) := rfl

/-! ### A common unit for all the factors -/

/-- `eq:product-lipschitz` with separate bounds for the factors. Taking the initial pair
to be zero estimates the field. Taking the two ends of a bond estimates its difference. -/
private theorem scaled_psi_sub_le {X Y X' Y' : Matrix (Fin N) (Fin N) ℂ}
    {a d r s : ℝ} (ha : 0 < a) (hd : 0 ≤ d) (hr : r ≤ 1 / 8) (hs : s ≤ 1 / 8)
    (hX : a * ‖X‖ ≤ r) (hY : a * ‖Y‖ ≤ s) (hX' : a * ‖X'‖ ≤ r) (hY' : a * ‖Y'‖ ≤ s)
    (hx : d * ‖X' - X‖ ≤ r) (hy : d * ‖Y' - Y‖ ≤ s) :
    d * ‖(a : ℂ)⁻¹ • psi ((a : ℂ) • X') ((a : ℂ) • Y') -
      (a : ℂ)⁻¹ • psi ((a : ℂ) • X) ((a : ℂ) • Y)‖ ≤ r + s + 128 * r * s := by
  have h := norm_inv_smul_psi_sub_sub_sub_le ha (hX.trans hr) (hY.trans hs)
    (hX'.trans hr) (hY'.trans hs)
  have h₁ := (norm_le_insert' (_ - _ - (X' - X)) (Y' - Y)).trans (add_le_add_right h _)
  have h₂ := (norm_le_insert' (_ - _) (X' - X)).trans (add_le_add_right h₁ _)
  have hr₀ := (by positivity : 0 ≤ a * ‖X‖).trans hX
  have hs₀ := (by positivity : 0 ≤ a * ‖Y'‖).trans hY'
  refine (mul_le_mul_of_nonneg_left h₂ hd).trans ?_
  linarith only [hx, hy, mul_le_mul hY' hx (by positivity) hs₀, mul_le_mul hX hy
    (by positivity) hr₀]

variable {S : Scales} {G : GaugeGroup N} {X : Finset (Site S.size)} {U : Config N S.size}
  {i : ℕ} {r s : ℝ} {B B' : Form1 N S.size}

/-- The bound on the bonds in the finest unit, as needed for `lem:product`. -/
theorem IsFieldOfSize.spacing_zero_mul_norm_le (h : IsFieldOfSize S U X i r B)
    (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn X) : S.spacing 0 * ‖B b.1 b.2‖ ≤ r :=
  (mul_le_mul_of_nonneg_right (S.spacing_monotone i.zero_le) (norm_nonneg (B b.1 b.2))).trans
    (h.A_le b hb)

/-- One step of `lem:factor-field`(ii). The two occurrences of the field in a difference
are on opposite bonds of a plaquette in `X`. Only its transport bond needs to be in `G`. -/
theorem IsFieldOfSize.movedForm (h : IsFieldOfSize S U X i r B)
    (h' : IsFieldOfSize S U X i s B') (hU : ∀ b ∈ bondsIn X, U b.1 b.2 ∈ G.carrier)
    (hr : r ≤ 1 / 8) (hs : s ≤ 1 / 8) :
    IsFieldOfSize S U X i (r + s + 128 * r * s) (movedForm (S.spacing 0) B B') := by
  have ha := S.spacing_pos 0
  have hi := S.spacing_pos i
  constructor
  · rintro ⟨ν, x⟩ hb
    have h₁ := h.spacing_zero_mul_norm_le (ν, x) hb
    have h₂ := h'.spacing_zero_mul_norm_le (ν, x) hb
    have k := scaled_psi_sub_le (X := 0) (Y := 0) ha hi.le hr hs
      (by simpa using (by positivity : 0 ≤ S.spacing 0 * ‖B ν x‖).trans h₁)
      (by simpa using (by positivity : 0 ≤ S.spacing 0 * ‖B' ν x‖).trans h₂)
      h₁ h₂ (by simpa using h.A_le (ν, x) hb) (by simpa using h'.A_le (ν, x) hb)
    rw [smul_zero, psi_zero_right (by simp), smul_zero, sub_zero] at k
    exact k
  · intro x μ ν hx
    obtain ⟨hx₀, hxμ, hxν, hxμν⟩ := plaqCorners_subset_iff.1 hx
    have hb : (ν, x) ∈ bondsIn X := mem_bondsIn.2 ⟨hx₀, hxν⟩
    have hb' : (ν, x + unit _ μ) ∈ bondsIn X := mem_bondsIn.2 ⟨hxμ, hxμν⟩
    have hu : U μ x ∈ G.carrier := hU (μ, x) (mem_bondsIn.2 ⟨hx₀, hxμ⟩)
    have hd (A : Form1 N S.size) :
        S.spacing i ^ 2 / S.spacing 0 * ‖Ad (U μ x) (A ν (x + unit _ μ)) - A ν x‖ =
          S.spacing i ^ 2 * ‖Dfw (S.spacing 0 : ℂ) U μ (A ν) x‖ := by
      rw [norm_Ad_sub_eq (c := A), ← mul_assoc, div_mul_cancel₀ _ ha.ne']
      rfl
    rw [← hd, movedForm_apply, movedForm_apply, Ad_smul, Ad_psi, Ad_smul, Ad_smul]
    exact scaled_psi_sub_le (X' := Ad (U μ x) (B ν (x + unit _ μ)))
      (Y' := Ad (U μ x) (B' ν (x + unit _ μ))) ha (by positivity) hr hs
      (h.spacing_zero_mul_norm_le (ν, x) hb) (h'.spacing_zero_mul_norm_le (ν, x) hb)
      (by rw [G.opNorm_Ad hu]; exact h.spacing_zero_mul_norm_le (ν, x + unit _ μ) hb')
      (by rw [G.opNorm_Ad hu]; exact h'.spacing_zero_mul_norm_le (ν, x + unit _ μ) hb')
      ((hd B).trans_le (h.grad_le x μ ν hx)) ((hd B').trans_le (h'.grad_le x μ ν hx))

variable {A : ι → Form1 N S.size} {l : List ι}

/-- The iteration in `lem:factor-field`(ii) in the unit `aᵢ`. If the sum of the common bounds
for the two components is at most `1/256`, both components of the product are at most twice
the sum. The field and exponential identities hold on every bond of `X`, including boundary
bonds. The first differences use precisely the plaquettes with all their corners in `X`. -/
theorem factorField_of_sum_le [NeZero N] (hG : G.LieInput)
    (hU : ∀ b ∈ bondsIn X, U b.1 b.2 ∈ G.carrier) {p : ι → ℝ}
    (hp : ∀ j ∈ l, 0 ≤ p j) (hs : (l.map p).sum ≤ 1 / 256)
    (hA : ∀ j ∈ l, IsFieldOfSize S U X i (p j) (A j))
    (hC : ∀ j ∈ l, ∀ b ∈ bondsIn X, A j b.1 b.2 ∈ G.lieC) :
    IsFieldOfSize S U X i (2 * (l.map p).sum) (factorField (S.spacing 0) A l) ∧
    ∀ b ∈ bondsIn X, factorField (S.spacing 0) A l b.1 b.2 ∈ G.lieC ∧
      expU ((Complex.I * S.spacing 0) • factorField (S.spacing 0) A l b.1 b.2) =
        (l.map fun j ↦ expU ((Complex.I * S.spacing 0) • A j b.1 b.2)).prod := by
  induction l with
  | nil =>
    refine ⟨IsFieldOfSize.zero (by simp), fun b _ ↦ ⟨GaugeGroup.lie_subset_lieC G.zero_mem_lie,
      by simp⟩⟩
  | cons j l ih =>
    simp only [List.forall_mem_cons, List.map_cons, List.sum_cons] at hp hs hA hC
    have ht : 0 ≤ (l.map p).sum := List.sum_nonneg (List.forall_mem_map.2 hp.2)
    have ht' : (l.map p).sum ≤ 1 / 256 := (le_add_of_nonneg_left hp.1).trans hs
    have hj : p j ≤ 1 / 256 := (le_add_of_nonneg_right ht).trans hs
    obtain ⟨hB, he⟩ := ih hp.2 ht' hA.2 hC.2
    refine ⟨(hA.1.movedForm hB hU (by linarith) (by linarith)).mono_const ?_, ?_⟩
    · rw [List.map_cons, List.sum_cons]
      linarith only [mul_le_mul_of_nonneg_left ht' hp.1]
    · intro b hb
      obtain ⟨hmem, heq⟩ := he b hb
      obtain ⟨he', hm, -⟩ := RetainedSmallField.psi_bond hG (S.spacing_pos 0)
        ((hA.1.spacing_zero_mul_norm_le b hb).trans (by linarith))
        ((hB.spacing_zero_mul_norm_le b hb).trans (by linarith)) (hC.1 b hb) hmem
      refine ⟨hm, he'.trans ?_⟩
      rw [heq, List.map_cons, List.prod_cons]

/-- Changing the unit in `lem:factor-field`(ii) gains `L^{-(g-i)}` on both components.
The differences themselves stay at the fine spacing. -/
theorem IsFieldOfSize.of_scale_le {g : ℕ} (h : IsFieldOfSize S U X g r B) (hi : i ≤ g) :
    IsFieldOfSize S U X i (((S.L : ℝ)⁻¹) ^ (g - i) * r) B := by
  have hg := S.spacing_pos g
  have ht : S.spacing i / S.spacing g = ((S.L : ℝ)⁻¹) ^ (g - i) := by
    rw [S.spacing_div_spacing, inv_pow, ← zpow_natCast, ← zpow_neg]
    congr 1
    omega
  rw [← ht, div_mul_eq_mul_div]
  constructor
  · intro b hb
    rw [le_div_iff₀ hg, mul_assoc, mul_comm ‖_‖]
    exact mul_le_mul_of_nonneg_left (h.A_le b hb) (S.spacing_pos i).le
  · intro x μ ν hx
    rw [le_div_iff₀ hg]
    calc
      _ = S.spacing i * (S.spacing i * S.spacing g *
          ‖Dfw (S.spacing 0 : ℂ) U μ (B ν) x‖) := by ring
      _ ≤ S.spacing i * (S.spacing g * S.spacing g *
          ‖Dfw (S.spacing 0 : ℂ) U μ (B ν) x‖) := by
        have := S.spacing_pos i
        gcongr
        exact S.spacing_monotone hi
      _ ≤ _ := by
        rw [← sq]
        exact mul_le_mul_of_nonneg_left (h.grad_le x μ ν hx) (S.spacing_pos i).le

/-! ### Summing the bounds over the scales -/

/-- The constant `ĉ` of `eq:factor-field`. The series converges by
`CoreLean.FactorField.summable_hat` since a blocking factor is at least three. -/
def factorFieldConst (L β₀ : ℝ) : ℝ :=
  8 * (1 + β₀) * ∑' s : ℕ, Real.sqrt (s + 1) * (2 / L) ^ s

variable {n : ℕ} {β₀ c : ℝ} {ρ : ℕ → ℝ}

/-- The multiplicity step in `lem:factor-field`(ii). Sum over the distinct offsets
`g - i` and charge each at most twice. -/
private theorem sum_scale_bounds_le {gs : List ℕ} (hi : ∀ g ∈ gs, i ≤ g)
    (hm : ∀ g, gs.count g ≤ 2) {f F : ℕ → ℝ}
    (hf : ∀ g ∈ gs, 0 ≤ f g) (h : ∀ g ∈ gs, f g ≤ F (g - i)) :
    (gs.map f).sum ≤ 2 * ∑ s ∈ gs.toFinset.image (· - i), F s := by
  have hinj : Set.InjOn (fun g ↦ g - i) (gs.toFinset : Set ℕ) := by
    intro g hg k hk he
    have := hi g (List.mem_toFinset.mp hg)
    have := hi k (List.mem_toFinset.mp hk)
    change g - i = k - i at he
    omega
  rw [sum_list_map_count, sum_image hinj, mul_sum]
  refine sum_le_sum fun g hg ↦ ?_
  have hg' := List.mem_toFinset.mp hg
  rw [nsmul_eq_mul]
  exact mul_le_mul (by exact_mod_cast hm g) (h g hg') (hf g hg') zero_le_two

/-- The two estimates for the sum of the sizes in `lem:factor-field`(ii). A geometric
series gives the absolute smallness, and the square-root tail gives the decay in `n - i`. -/
private theorem factorField_sum_le {gs : List ℕ} {L : ℝ} (hL : 3 ≤ L) (hβ : 0 ≤ β₀)
    (hc : 0 ≤ c) (hc' : c ≤ 1 / 1024) (hi : i ≤ n) (hn : ∀ g ∈ gs, n ≤ g)
    (hm : ∀ g, gs.count g ≤ 2) (hr : ∀ g ∈ gs, ρ g ∈ Set.Icc 0 1) (hi₀ : 0 ≤ ρ i)
    (hρ : ∀ g ∈ gs, i < g → ρ g ≤ (1 + β₀) * Real.sqrt ((g : ℝ) - i) * ρ i) :
    (gs.map fun g ↦ L⁻¹ ^ (g - i) * (c * ρ g)).sum ≤ 1 / 256 ∧
    4 * (gs.map fun g ↦ L⁻¹ ^ (g - i) * (c * ρ g)).sum ≤
      factorFieldConst L β₀ * c * (1 / 2) ^ (n - i) * ρ i := by
  have hig (g) (hg : g ∈ gs) := hi.trans (hn g hg)
  have h₀ (g) (hg : g ∈ gs) : 0 ≤ L⁻¹ ^ (g - i) * (c * ρ g) := by
    have := (hr g hg).1
    positivity
  set T := gs.toFinset.image (· - i)
  constructor
  · refine (sum_scale_bounds_le (F := fun s ↦ (1 / 1024) * (1 / 3) ^ s) hig hm h₀ ?_).trans ?_
    · intro g hg
      rw [mul_comm]
      exact mul_le_mul (mul_le_of_le_one_right hc (hr g hg).2 |>.trans hc')
        (pow_le_pow_left₀ (by positivity) (by rw [one_div]; exact inv_anti₀ (by norm_num) hL) _)
        (by positivity) (by norm_num)
    · have ht := (summable_geometric_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num)
        (by norm_num)).sum_le_tsum T (fun _ _ ↦ by positivity)
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at ht
      rw [← mul_sum]
      linarith only [ht]
  · have hterm (g) (hg : g ∈ gs) :
        ρ g ≤ (1 + β₀) * Real.sqrt (↑(g - i) + 1) * ρ i := by
      rcases (hig g hg).eq_or_lt with rfl | hlt
      · simp only [tsub_self, Nat.cast_zero, zero_add, Real.sqrt_one, mul_one]
        exact le_mul_of_one_le_left hi₀ (by linarith)
      · refine (hρ g hg hlt).trans ?_
        rw [Nat.cast_sub hlt.le]
        gcongr
        linarith
    have ht := FactorField.tail_sum hL (n - i) T (by
      intro t ht
      obtain ⟨g, hg, rfl⟩ := mem_image.1 ht
      exact Nat.sub_le_sub_right (hn g (List.mem_toFinset.1 hg)) i)
    have hsum := sum_scale_bounds_le (F := fun s ↦
        (c * (1 + β₀) * ρ i) * (Real.sqrt (s + 1) * L⁻¹ ^ s)) hig hm h₀
      fun g hg ↦ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hterm g hg) hc)
        (pow_nonneg (by positivity) (g - i))).trans_eq (by ring)
    rw [← mul_sum] at hsum
    refine (mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 4)).trans ?_
    unfold factorFieldConst
    calc
      _ ≤ 4 * (2 * ((c * (1 + β₀) * ρ i) *
          ((1 / 2) ^ (n - i) * ∑' s : ℕ, Real.sqrt (s + 1) * (2 / L) ^ s))) := by gcongr
      _ = _ := by ring

/-! ### The product at every finer scale -/

/-- The conclusions of `lem:factor-field`(ii) for a field `B` with bounds `R i` in the
units `aᵢ`, `i ≤ n`. The equality is before multiplication by the initial configuration,
so applies to any such configuration. -/
structure IsFactorField (G : GaugeGroup N) (U : Config N S.size) (X : Finset (Site S.size))
    (A : ι → Form1 N S.size) (l : List ι) (n : ℕ) (R : ℕ → ℝ) (B : Form1 N S.size) : Prop where
  /-- The values of the field are in the complexified Lie algebra. -/
  mem : ∀ b ∈ bondsIn X, B b.1 b.2 ∈ G.lieC
  /-- The exponential on each bond is the ordered product. -/
  exp_eq : ∀ b ∈ bondsIn X, expU ((Complex.I * S.spacing 0) • B b.1 b.2) =
    (l.map fun j ↦ expU ((Complex.I * S.spacing 0) • A j b.1 b.2)).prod
  /-- The field is small enough for another application of `isMoveFieldProduct_movedForm`. -/
  small : ∀ b ∈ bondsIn X, S.spacing 0 * ‖B b.1 b.2‖ ≤ 1 / 32
  /-- The sum of the two separate suprema in `eq:factor-field`. -/
  bound : ∀ i ≤ n,
    S.spacing i * RetainedSmallField.supOn (· ∈ bondsIn X) (fun b ↦ ‖B b.1 b.2‖) +
      S.spacing i ^ 2 * RetainedSmallField.supOn
        (fun q : Fin 4 × Fin 4 × Site S.size ↦ plaqCorners q.2.2 q.1 q.2.1 ⊆ X)
        (fun q ↦ ‖Dfw (S.spacing 0 : ℂ) U q.1 (B q.2.1) q.2.2‖) ≤ R i

/-- **The field of a product of moves** (Core `lem:factor-field`(ii), `eq:factor-field`).
The indices in `l` are in product order. Each scale occurs at most twice. The estimate
works in any order and needs only `L ≥ 3` and `β₀ ≥ 0`. The configuration `U` is required
to be a gauge field only on the bonds of `X`. -/
theorem isFactorField_factorField [NeZero N] (hG : G.LieInput)
    (hU : ∀ b ∈ bondsIn X, U b.1 b.2 ∈ G.carrier)
    (hβ : 0 ≤ β₀) (hc : 0 ≤ c) (hc' : c ≤ 1 / 1024) {g : ι → ℕ}
    (hn : ∀ j ∈ l, n ≤ g j) (hm : ∀ k, (l.map g).count k ≤ 2)
    (hr : ∀ j ∈ l, ρ (g j) ∈ Set.Icc 0 1) (hr₀ : ∀ i ≤ n, 0 ≤ ρ i)
    (hρ : ∀ i ≤ n, ∀ j ∈ l, i < g j →
      ρ (g j) ≤ (1 + β₀) * Real.sqrt ((g j : ℝ) - i) * ρ i)
    (hA : ∀ j ∈ l, IsFieldOfSize S U X (g j) (c * ρ (g j)) (A j))
    (hC : ∀ j ∈ l, ∀ b ∈ bondsIn X, A j b.1 b.2 ∈ G.lieC) :
    IsFactorField G U X A l n (fun i ↦ factorFieldConst S.L β₀ * c * (1 / 2) ^ (n - i) * ρ i)
      (factorField (S.spacing 0) A l) := by
  have step (i : ℕ) (hi : i ≤ n) := by
    have hL : 3 ≤ (S.L : ℝ) := by exact_mod_cast S.three_le_L
    have hsum := factorField_sum_le hL hβ hc hc' hi (by simpa using hn) hm
      (by simpa using hr) (hr₀ i hi) (by simpa using hρ i hi)
    simp only [List.map_map, Function.comp_def] at hsum
    let p := fun j ↦ (S.L : ℝ)⁻¹ ^ (g j - i) * (c * ρ (g j))
    have hp (j) (hj : j ∈ l) : 0 ≤ p j :=
      mul_nonneg (by positivity) (mul_nonneg hc (hr j hj).1)
    have hp₀ : 0 ≤ (l.map p).sum := List.sum_nonneg (List.forall_mem_map.2 hp)
    exact And.intro hp₀ (And.intro hsum (factorField_of_sum_le hG hU hp hsum.1
      (fun j hj ↦ (hA j hj).of_scale_le (hi.trans (hn j hj))) hC))
  obtain ⟨-, ⟨hs, -⟩, hB, he⟩ := step 0 n.zero_le
  refine
    { mem := fun b hb ↦ (he b hb).1
      exp_eq := fun b hb ↦ (he b hb).2
      small := fun b hb ↦ (hB.A_le b hb).trans (by linarith only [hs])
      bound := ?_ }
  intro i hi
  obtain ⟨hp, ⟨-, hsum⟩, hsize, -⟩ := step i hi
  have ha := S.spacing_pos i
  set t := (l.map fun j ↦ (S.L : ℝ)⁻¹ ^ (g j - i) * (c * ρ (g j))).sum
  refine (add_le_add (b := 2 * t) (d := 2 * t) ?_ ?_).trans ?_
  · rw [← le_div_iff₀' ha]
    exact (RetainedSmallField.supOn_le_iff (by positivity)).2 fun b hb ↦
      (le_div_iff₀' ha).2 (hsize.A_le b hb)
  · rw [← le_div_iff₀' (sq_pos_of_pos ha)]
    exact (RetainedSmallField.supOn_le_iff (by positivity)).2 fun ⟨μ, ν, x⟩ hx ↦
      (le_div_iff₀' (sq_pos_of_pos ha)).2 (hsize.grad_le x μ ν hx)
  · linarith only [hsum]

/-- **The field of a product for the admissible radii** `ρ₀ = α₀/f` (Core
`lem:factor-field`(i) and (ii), `def:admissible`). The upper bound `α₀ ≤ f` is needed
only at the scales used in the product. -/
theorem StepNumbers.IsAdmissible.isFactorField_factorField [NeZero N] {C : CubeSystem}
    {D : ThresholdData} {s : StepNumbers} (h : s.IsAdmissible D C)
    (hγ : D.γ < 1) (hq : 0 ≤ D.q₀) {f : ℝ} (hf : 0 < f)
    (hc : 0 ≤ c) (hc' : c ≤ 1 / 1024) {g : ι → ℕ}
    (hn : n ≤ C.k) (hg : ∀ j ∈ l, g j ∈ Set.Icc n C.k) (hm : ∀ k, (l.map g).count k ≤ 2)
    (hα : ∀ j ∈ l, s.α₀ (g j) ≤ f) {U : Config N C.size} {X : Finset (Site C.size)}
    (hG : G.LieInput) (hU : ∀ b ∈ bondsIn X, U b.1 b.2 ∈ G.carrier)
    {A : ι → Form1 N C.size}
    (hA : ∀ j ∈ l, IsFieldOfSize C.toScales U X (g j) (c * (s.α₀ (g j) / f)) (A j))
    (hC : ∀ j ∈ l, ∀ b ∈ bondsIn X, A j b.1 b.2 ∈ G.lieC) :
    IsFactorField G U X A l n
      (fun i ↦ factorFieldConst C.L D.β₀ * c * (1 / 2) ^ (n - i) * (s.α₀ i / f))
      (factorField (C.spacing 0) A l) := by
  have h₀ (i : ℕ) (hi : i ≤ C.k) : 0 ≤ s.α₀ i / f := by
    have hgi := h.ĝ_pos i hi
    have hlog : 0 ≤ logInv (s.ĝ i) := by
      rw [logInv_eq]
      linarith only [Real.log_nonpos hgi.le ((h.ĝ_le i hi).trans hγ.le)]
    rw [h.α₀_eq i hi]
    have := D.Cα₀_pos
    positivity
  refine WilsonLoop.isFactorField_factorField (ρ := fun i ↦ s.α₀ i / f) hG hU D.β₀_pos.le hc hc'
    (fun j hj ↦ (hg j hj).1) hm
    (fun j hj ↦ ⟨h₀ _ (hg j hj).2, (div_le_one hf).2 (hα j hj)⟩)
    (fun i hi ↦ h₀ i (hi.trans hn)) ?_ hA hC
  intro i hi j hj hij
  have hr := h.radius_le hγ D.Cα₀_pos.le hq hij (hg j hj).2
  rw [← h.α₀_eq _ (hg j hj).2, ← h.α₀_eq i (hi.trans hn)] at hr
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hr hf.le

-- The constant radius one allows two moves at scale one and one at scale two,
-- even at the largest allowed c. Test on the full torus with the identity background.
example [NeZero N] (G : GaugeGroup N) (hG : G.LieInput) (S : Scales) :
    IsFactorField (S := S) G 1 univ (fun _ : ℕ ↦ 0) [1, 1, 2] 1
      (fun i ↦ factorFieldConst S.L (1 / 4) * (1 / 1024) * (1 / 2) ^ (1 - i) * 1)
      (factorField (S.spacing 0) (fun _ : ℕ ↦ 0) [1, 1, 2]) := by
  refine isFactorField_factorField (S := S) (g := id) (ρ := fun _ ↦ 1) (c := 1 / 1024)
    (β₀ := 1 / 4) hG (fun _ _ ↦ G.carrier.one_mem) (by norm_num) (by norm_num) le_rfl
    (by simp) ?_ (by simp) (by simp) ?_
    (fun _ _ ↦ IsFieldOfSize.zero (by norm_num))
    (fun _ _ _ _ ↦ GaugeGroup.lie_subset_lieC G.zero_mem_lie)
  · intro k
    by_cases h : k = 1
    · simp [h]
    by_cases h' : k = 2
    · simp [h']
    simp [Ne.symm h, Ne.symm h']
  · intro i _ j _ hij
    simp only [id_eq] at hij ⊢
    have h : (1 : ℝ) ≤ Real.sqrt ((j : ℝ) - i) := by
      apply Real.one_le_sqrt.2
      rw [le_sub_iff_add_le, add_comm]
      exact_mod_cast Nat.succ_le_of_lt hij
    linarith

end CoreLean.WilsonLoop

end
