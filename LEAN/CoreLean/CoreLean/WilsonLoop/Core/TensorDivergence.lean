module

public import CoreLean.LocalDerivative
public import CoreLean.WilsonLoop.Core.DivergenceForm
public import CoreLean.WilsonLoop.Core.FreeHodge
public import CoreLean.WilsonLoop.Core.TensorPartition
public import CoreLean.WilsonLoop.GaugeGroup.AdUnitary

/-!
# Divergences of small tensors on one cell

## Main definitions

`CutoffPair` describes the two functions used on one cell. `CellBound` controls a
component and its transported Hölder differences. `SecondEntryForms.IsFormFrom`
records the equation and value spaces at all bonds starting in the domain.

## Main statements

* `exists_covariantForms_of_tensor` combines two product rules with the free Hodge estimate.
* `norm_pairing_le` uses finite sums, independently of the propagator.
* `SecondEntryForms.IsFormFrom.isFormOf` restricts the equation to interior bonds.
  The descent to the torus and summation are in `TensorDivergenceDomain`.

## Implementation notes

`covDfw` and `covDbw` use an arbitrary bond field on the cover.
The coarse spacing on the cover is one. The first cutoff need only have bounded
differences on the stencils being tested. The torus statement uses physical units.

## References

Supplement `lem:tensor-divergence`, `eq:tensor-form` and Core `def:local-divergence-form`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open LatticePaths

local notation "Λ" => (Fin 4 → ℤ)

variable {ε κ B η α β : ℝ} {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace TensorDivergence

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {χ : Λ → ℝ} {x : Λ} {M : ℝ}

private theorem norm_cutoff_le {t : ℝ} (ht : ‖t‖ ≤ 1) (y : V) : ‖t • y‖ ≤ ‖y‖ :=
  (norm_smul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ht)

/-- The shifted product terms in the first cutoff (Supplement `lem:tensor-divergence`). -/
def tensorRemainder (ε : ℝ) (χ : Λ → ℝ) (s : Finset (Fin 4)) (T : Fin 4 → Λ → V)
    (p : V) (x : Λ) : V :=
  χ x • p - ∑ i ∈ s, dbw ε i χ x • T i (x - e4 i)

/-- Backward product rule with the shifted tensor value, including the error bound
(Supplement `lem:tensor-divergence`). -/
theorem cutoff_tensor (s : Finset (Fin 4)) (T : Fin 4 → Λ → V) (p : V)
    (hc : ‖χ x‖ ≤ 1) (hd : ∀ i ∈ s, ‖dbw ε i χ x‖ ≤ κ)
    (hT : ∀ i ∈ s, ‖T i (x - e4 i)‖ ≤ M) :
    χ x • ((∑ i ∈ s, dbw ε i (T i) x) + p) =
        (∑ i ∈ s, dbw ε i (χ • T i) x) + tensorRemainder ε χ s T p x ∧
      ‖tensorRemainder ε χ s T p x‖ ≤ ‖p‖ + s.card * (κ * M) := by
  unfold tensorRemainder
  constructor
  · have e (i : Fin 4) : dbw ε i (χ • T i) x =
        χ x • dbw ε i (T i) x + dbw ε i χ x • T i (x - e4 i) := by
      simp only [dbw, Pi.smul_apply', smul_eq_mul]
      module
    simp only [e, sum_add_distrib, smul_add, smul_sum]
    abel
  · refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact norm_cutoff_le hc _
    refine (norm_sum_le_of_le s (n := fun _ ↦ κ * M) ?_).trans_eq (by simp [nsmul_eq_mul])
    intro i hi
    exact (norm_smul_le _ _).trans (mul_le_mul (hd i hi) (hT i hi)
      (norm_nonneg _) ((norm_nonneg _).trans (hd i hi)))

/-- The second cutoff also contributes a forward difference of the cutoff times
the shifted zero-form (Supplement `lem:tensor-divergence`). -/
def formRemainder (ε : ℝ) (θ : Λ → ℝ) (μ : Fin 4) (K : Fin 4 → Fin 4 → Λ → V)
    (ψ : Λ → V) (p : V) (x : Λ) : V :=
  tensorRemainder ε θ (univ.erase μ) (fun i ↦ K i μ) p x - dfw ε μ θ x • ψ (x + e4 μ)

/-- Second cutoff of `D*K + Dψ + p = χg` (Supplement `lem:tensor-divergence`).
Here `θ` is one wherever `χ` is nonzero. There are three backward errors and one
forward error. With `K = freeCurl ε X`, `ψ = freeDiv ε X`, take `A = 2D`, `P = 4D`
for a bound `D` of the differences of `X`. -/
theorem cutoff_forms (μ : Fin 4) (K : Fin 4 → Fin 4 → Λ → V) (ψ : Λ → V) (p g : V)
    {θ : Λ → ℝ} {A P : ℝ} (hθ : χ x ≠ 0 → θ x = 1) (hc : ‖θ x‖ ≤ 1)
    (hd : ∀ i, ‖dbw ε i θ x‖ ≤ κ) (hf : ‖dfw ε μ θ x‖ ≤ κ)
    (hK : ∀ i ≠ μ, ‖K i μ (x - e4 i)‖ ≤ A) (hψ : ‖ψ (x + e4 μ)‖ ≤ P)
    (he : χ x • g = freeDs2 ε K μ x + dfw ε μ ψ x + p) :
    χ x • g = freeDs2 ε (fun i j ↦ θ • K i j) μ x + dfw ε μ (θ • ψ) x +
        formRemainder ε θ μ K ψ p x ∧
      ‖formRemainder ε θ μ K ψ p x‖ ≤ ‖p‖ + 3 * (κ * A) + κ * P := by
  obtain ⟨hr, hb⟩ := cutoff_tensor (univ.erase μ) (fun i ↦ K i μ) p hc (fun i _ ↦ hd i)
    (fun i hi ↦ hK i (mem_erase.mp hi).1)
  unfold formRemainder
  constructor
  · have e : dfw ε μ (θ • ψ) x = θ x • dfw ε μ ψ x + dfw ε μ θ x • ψ (x + e4 μ) := by
      simp only [dfw, Pi.smul_apply', smul_eq_mul]
      module
    have hfix : χ x • g = θ x • (χ x • g) := by
      by_cases h : χ x = 0
      · simp [h]
      simp [hθ h]
    rw [hfix, he, freeDs2_eq_sum_erase, freeDs2_eq_sum_erase, e,
      add_right_comm _ (dfw ε μ ψ x), smul_add, hr]
    abel
  · refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · simpa [card_erase_of_mem] using hb
    exact (norm_smul_le _ _).trans (mul_le_mul hf hψ (norm_nonneg _)
      ((norm_nonneg _).trans hf))

/-- Cost of replacing a flat difference by a transported one, in either orientation
(Supplement `lem:tensor-divergence`). -/
theorem norm_ad_error_le {W : GLN} (hu : IsU W) (hw : ‖(W : Mat) - 1‖ ≤ α * ε)
    (hε : 0 < ε) (Z : Mat) : ‖ε⁻¹ • (Ad W Z - Z)‖ ≤ 2 * α * ‖Z‖ := by
  have h := norm_Ad_sub_Ad_le hu IsU.one Z
  rw [Ad_one, Units.val_one] at h
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ ε⁻¹ * (2 * (α * ε) * ‖Z‖) := by
      refine mul_le_mul_of_nonneg_left (h.trans ?_) (by positivity)
      gcongr
    _ = _ := by field_simp

/-- Covariant forward difference for an arbitrary bond field on the cover
(Core `eq:forward-difference`, Supplement `lem:tensor-divergence`). -/
def covDfw (ε : ℝ) (U : Fin 4 → Λ → GLN) (μ : Fin 4) (f : Λ → Mat) (x : Λ) : Mat :=
  ε⁻¹ • (Ad (U μ x) (f (x + e4 μ)) - f x)

/-- Covariant backward difference on the cover (Core `eq:backward-difference`).
The positive bond starts one step before the evaluation site. -/
def covDbw (ε : ℝ) (U : Fin 4 → Λ → GLN) (μ : Fin 4) (f : Λ → Mat) (x : Λ) : Mat :=
  ε⁻¹ • (Ad (U μ (x - e4 μ))⁻¹ (f (x - e4 μ)) - f x)

/-- The backward transport correction in Supplement `lem:tensor-divergence`. -/
theorem covDbw_eq_dbw_add (ε : ℝ) (U : Fin 4 → Λ → GLN) (i : Fin 4) (f : Λ → Mat) (x : Λ) :
    covDbw ε U i f x = dbw ε i f x +
      ε⁻¹ • (Ad (U i (x - e4 i))⁻¹ (f (x - e4 i)) - f (x - e4 i)) := by
  rw [covDbw, dbw, ← smul_add]
  congr 1
  abel

/-- The forward transport correction in Supplement `lem:tensor-divergence` (ii). -/
theorem norm_covDfw_sub_dfw_le {U : Fin 4 → Λ → GLN} {i : Fin 4}
    (hu : IsU (U i x)) (hw : ‖(U i x : Mat) - 1‖ ≤ α * ε) (hε : 0 < ε) (f : Λ → Mat) :
    ‖covDfw ε U i f x - dfw ε i f x‖ ≤ 2 * α * ‖f (x + e4 i)‖ := by
  rw [covDfw, dfw, ← smul_sub, sub_sub_sub_cancel_right]
  exact norm_ad_error_le hu hw hε _

variable {n : ℕ} [NeZero n]

/-- Projection of a backward step around any site (Core `eq:backward-difference`). -/
theorem ofs_sub_single_one (y : Site n) (z : Λ) (i : Fin 4) :
    ofs y (z - e4 i) = ofs y z - unit n i := by
  rw [eq_sub_iff_add_eq, ← one_smul ℤ (unit n i), ← ofs_add_single, sub_add_cancel]

/-- Projection of a backward step in Supplement `lem:tensor-divergence`. -/
theorem ofs_sub_e4 (z : Λ) (i : Fin 4) :
    ofs (0 : Site n) (z - e4 i) = ofs 0 z - unit n i :=
  ofs_sub_single_one 0 z i

omit [NeZero n] in
/-- Read Core `def:differences` (i) through a lift respecting the forward bond.
For `cubeLift`, the hypotheses are `ofs_cubeLift` and `cubeLift_add_unit`. -/
theorem D0_lift (ε : ℝ) (U : Config N n) (ψ : Λ → Mat) (l : Site n → Λ)
    (y : Site n) (μ : Fin 4) (hy : ofs 0 (l y) = y)
    (hl : l (y + unit n μ) = l y + e4 μ) :
    D0 ε U (ψ ∘ l) μ y = covDfw ε (fun i z ↦ U i (ofs 0 z)) μ ψ (l y) := by
  simp only [D0, Dfw, Function.comp_apply, covDfw, hy, hl, ← Complex.ofReal_inv,
    Complex.coe_smul]

/-- Read Core `def:differences` (ii) through a lift respecting the three backward bonds
in Supplement `lem:tensor-divergence`. -/
theorem Ds2_lift (ε : ℝ) (U : Config N n) (K : Fin 4 → Fin 4 → Λ → Mat)
    (l : Site n → Λ) (y : Site n) (μ : Fin 4) (hy : ofs 0 (l y) = y)
    (hl : ∀ i ≠ μ, l (y - unit n i) = l y - e4 i) :
    Ds2 ε U (fun i j ↦ K i j ∘ l) μ y =
      ∑ i, if i ≠ μ then covDbw ε (fun j z ↦ U j (ofs 0 z)) i (K i μ) (l y) else 0 := by
  refine sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · simp only [Dbw, Config.val, Bool.false_eq_true, ↓reduceIte, Function.comp_apply,
      hl i hi, covDbw, ofs_sub_e4, hy, ← Complex.ofReal_inv, Complex.coe_smul]
  · rfl

/-- Summation by parts on the cover for a finitely supported source column
(Supplement `lem:tensor-divergence` (ii)). -/
theorem sum_mul_dbw (s : Finset Λ) (φ T : Λ → Mat) (i : Fin 4) (ε : ℝ)
    (hs : ∀ x, T x ≠ 0 → x ∈ s ∧ x + e4 i ∈ s) :
    ∑ x ∈ s, φ x * dbw ε i T x = ∑ x ∈ s, dfw ε i φ x * T x := by
  simp only [dbw, dfw, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul,
    ← smul_sum, sum_sub_distrib]
  congr 2
  refine sum_bij_ne_zero (fun x _ _ ↦ x - e4 i) ?_ ?_ ?_ ?_
  · exact fun x _ h ↦ (hs _ (right_ne_zero_of_mul h)).1
  · exact fun _ _ _ _ _ _ h ↦ sub_left_injective h
  · intro y _ hy
    refine ⟨y + e4 i, (hs _ (right_ne_zero_of_mul hy)).2, ?_, add_sub_cancel_right _ _⟩
    simpa using hy
  · intro x _ _
    rw [sub_add_cancel]

/-- Supplement `lem:tensor-divergence` (ii), one cell and one component, before
multiplication by the volume element. Only the support of the cutoff and its forward
neighbours need be summed. The covariant gradient is in the frame of this cell. -/
theorem norm_pairing_le [NeZero N] (s : Finset Λ) (φ g p : Λ → Mat)
    (T : Fin 4 → Λ → Mat) (U : Fin 4 → Λ → GLN) (hε : 0 < ε) (hB : 0 ≤ B)
    (hs : ∀ x, χ x ≠ 0 → x ∈ s ∧ ∀ i, x + e4 i ∈ s)
    (hc : ∀ x ∈ s, ‖χ x‖ ≤ 1) (hd : ∀ x ∈ s, ∀ i, ‖dbw ε i χ x‖ ≤ κ)
    (hu : ∀ x ∈ s, ∀ i, IsU (U i x) ∧ ‖(U i x : Mat) - 1‖ ≤ α * ε)
    (hT : ∀ i x, ‖T i x‖ ≤ B * ε) (hp : ∀ x ∈ s, ‖p x‖ ≤ B * η)
    (he : ∀ x, χ x ≠ 0 → g x = freeDiv ε T x + p x) :
    ‖∑ x ∈ s, ntr (φ x * (χ x • g x))‖ ≤
      ∑ x ∈ s, ((∑ i, (‖covDfw ε U i φ x‖ +
        2 * α * ‖φ (x + e4 i)‖) * (B * ε)) +
        ‖φ x‖ * (B * η + 4 * (κ * (B * ε)))) := by
  have hcut (x) (hx : x ∈ s) := cutoff_tensor univ T (p x) (hc x hx)
    (fun i _ ↦ hd x hx i) (fun i _ ↦ hT i (x - e4 i))
  let r := fun x ↦ tensorRemainder ε χ univ T (p x) x
  have eq : ∑ x ∈ s, φ x * (χ x • g x) =
      ∑ x ∈ s, ((∑ i, dfw ε i φ x * (χ • T i) x) + φ x * r x) := by
    have h (x) (hx : x ∈ s) : χ x • g x =
        (∑ i, dbw ε i (χ • T i) x) + r x := by
      rw [← (hcut x hx).1]
      by_cases hχ : χ x = 0
      · simp [hχ]
      rw [he x hχ, freeDiv]
    rw [sum_congr rfl (fun x hx ↦ congrArg (φ x * ·) (h x hx))]
    simp only [mul_add, Finset.mul_sum, sum_add_distrib]
    rw [sum_comm, sum_comm (s := s)]
    congr 1
    refine sum_congr rfl fun i _ ↦ sum_mul_dbw s φ (χ • T i) i ε fun x hx ↦ ?_
    have hχ : χ x ≠ 0 := fun hz ↦ hx (by simp [hz])
    exact ⟨(hs _ hχ).1, (hs _ hχ).2 i⟩
  rw [← ntr_sum, eq]
  refine (norm_ntr_le_opNorm _).trans (norm_sum_le_of_le _ fun x hx ↦ ?_)
  refine (norm_add_le _ _).trans (add_le_add (norm_sum_le_of_le _ fun i _ ↦ ?_) ?_)
  · refine (norm_mul_le _ _).trans (le_trans (b := ‖dfw ε i φ x‖ * (B * ε))
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) ?_)
    · exact (norm_cutoff_le (hc x hx) _).trans (hT i x)
    · have h := norm_covDfw_sub_dfw_le (hu x hx i).1 (hu x hx i).2 hε φ
      exact mul_le_mul_of_nonneg_right ((norm_le_norm_add_norm_sub _ _).trans
        (add_le_add le_rfl h)) (by positivity)
  · refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (hcut x hx).2.trans ?_
    simpa using add_le_add (hp x hx) (le_refl (4 * (κ * (B * ε))))

/-- Supplement `lem:tensor-divergence`, transport along a shortest path. The list is of
the oriented bond variables themselves. Only its length and the bond bounds matter. -/
theorem norm_Ad_list_prod_sub_le {γ : List GLN} (hγ : ∀ W ∈ γ, IsU W ∧ ‖(W : Mat) - 1‖ ≤ α * ε)
    (hα : 0 ≤ α) (hε : 0 ≤ ε) (hβ : β ≤ 1) (hd : ε * γ.length ≤ 1) (Z Y : Mat) :
    ‖Ad γ.prod Z - Y‖ ≤ ‖Z - Y‖ + 2 * α * ‖Z‖ * (ε * γ.length) ^ β := by
  have h : IsU γ.prod ∧ ‖(γ.prod : Mat) - 1‖ ≤ γ.length * (α * ε) := by
    clear hd
    induction γ with
    | nil => exact ⟨IsU.one, by simp⟩
    | cons W γ ih =>
      obtain ⟨hw, hw'⟩ := hγ W List.mem_cons_self
      obtain ⟨hu, hu'⟩ := ih fun V hV ↦ hγ V (List.mem_cons_of_mem _ hV)
      rw [List.prod_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]
      exact ⟨hw.mul hu, (norm_mul_sub_one_le hw).trans (add_le_add hw' hu')⟩
  have hp := Real.self_le_rpow_of_le_one (by positivity) hd hβ
  have ha := norm_Ad_sub_Ad_le h.1 IsU.one Z
  rw [Ad_one, Units.val_one] at ha
  rw [add_comm]
  refine (norm_sub_le_norm_sub_add_norm_sub _ Z _).trans (add_le_add_left ?_ _)
  calc
    _ ≤ 2 * (γ.length * (α * ε)) * ‖Z‖ := ha.trans (by gcongr; exact h.2)
    _ = 2 * α * ‖Z‖ * (ε * γ.length) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

/-- Supplement `lem:tensor-divergence`, the four corrections to the remainder at a
single bond. The three backward bonds and the forward bond are read from `U`.
The subspace must be preserved by these transports, as are both Lie algebras. -/
theorem covariant_forms (S : Submodule ℝ Mat) (μ : Fin 4) (K : Fin 4 → Fin 4 → Λ → S) (ψ : Λ → S)
    (p : S) (g : Mat) (U : Fin 4 → Λ → GLN) {A P : ℝ}
    (hα : 0 ≤ α) (hε : 0 < ε)
    (hu : IsU (U μ x) ∧ ‖(U μ x : Mat) - 1‖ ≤ α * ε ∧ ∀ Z ∈ S, Ad (U μ x) Z ∈ S)
    (hw : ∀ i ≠ μ, IsU (U i (x - e4 i))⁻¹ ∧
      ‖(↑((U i (x - e4 i))⁻¹ : GLN) : Mat) - 1‖ ≤ α * ε ∧
      ∀ Z ∈ S, Ad (U i (x - e4 i))⁻¹ Z ∈ S)
    (hK : ∀ i ≠ μ, ‖K i μ (x - e4 i)‖ ≤ A) (hψ : ‖ψ (x + e4 μ)‖ ≤ P)
    (he : g = ↑(freeDs2 ε K μ x + dfw ε μ ψ x + p : S)) :
    ∃ r : S, g = (∑ i, if i ≠ μ then covDbw ε U i (fun z ↦ K i μ z) x else 0) +
      covDfw ε U μ (fun z ↦ ψ z) x + (r : Mat) ∧
      ‖r‖ ≤ ‖p‖ + 3 * (2 * α * A) + 2 * α * P := by
  let E := fun i ↦ ε⁻¹ • (Ad (U i (x - e4 i))⁻¹ (K i μ (x - e4 i)) - (K i μ (x - e4 i) : Mat))
  let F := ε⁻¹ • (Ad (U μ x) (ψ (x + e4 μ)) - (ψ (x + e4 μ) : Mat))
  let s := univ.erase μ
  have hE : ∑ i ∈ s, E i ∈ S := S.sum_mem fun i hi ↦ S.smul_mem _
    (S.sub_mem ((hw i (mem_erase.mp hi).1).2.2 _ (K i μ _).property) (K i μ _).property)
  have hF : F ∈ S := S.smul_mem _ (S.sub_mem (hu.2.2 _ (ψ _).property) (ψ _).property)
  refine ⟨p - ⟨_, hE⟩ - ⟨_, hF⟩, ?_, ?_⟩
  · rw [he, freeDs2_eq_sum_erase, ← sum_filter, filter_ne']
    simp only [covDbw_eq_dbw_add, sum_add_distrib, Submodule.coe_sub, Submodule.coe_add,
      Submodule.coe_sum, F, E, covDfw, dbw, dfw, Submodule.coe_smul, smul_sub, s]
    abel
  · have hsum : ‖∑ i ∈ s, E i‖ ≤ 3 * (2 * α * A) := by
      refine (norm_sum_le_of_le _ (n := fun _ ↦ 2 * α * A) ?_).trans_eq
        (by simp [s, card_erase_of_mem, nsmul_eq_mul])
      intro i hi
      have h := (mem_erase.mp hi).1
      exact (norm_ad_error_le (hw i h).1 (hw i h).2.1 hε _).trans
        (mul_le_mul_of_nonneg_left (hK i h) (by positivity))
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add le_rfl hsum)) ?_)
    exact (norm_ad_error_le hu.1 hu.2.1 hε _).trans (mul_le_mul_of_nonneg_left hψ (by positivity))

/-- The two numbers for a component in Supplement `lem:tensor-divergence`, in the unit
`aⱼ`. The list may be any list of small transports of the length of a shortest path. -/
def CellBound (ε β α D : ℝ) (f : Λ → Mat) : Prop :=
  (∀ x, ‖f x‖ ≤ D) ∧ ∀ x z, ε * l1 z ≤ 1 → ∀ γ : List GLN, (γ.length : ℝ) = l1 z →
    (∀ W ∈ γ, IsU W ∧ ‖(W : Mat) - 1‖ ≤ α * ε) →
      ‖Ad γ.prod (f (x + z)) - f x‖ ≤ D * (ε * l1 z) ^ β

/-- The second cutoff and shortest-path transports cost `κ + 2α` times the supremum
in the Hölder bound (Supplement `lem:tensor-divergence`). -/
theorem cellBound_cutoff {S : Submodule ℝ Mat} {f : Λ → S} {D : ℝ}
    (hε : 0 < ε) (hβ : β ≤ 1) (hα : 0 ≤ α) (hκ : 0 ≤ κ)
    (hc : ∀ x, ‖χ x‖ ≤ 1) (hd : ∀ i x, ‖dfw ε i χ x‖ ≤ κ)
    (hs : ∀ x, ‖f x‖ ≤ M) (hh : ∀ x z, ‖f (x + z) - f x‖ ≤ M * (ε * l1 z) ^ β)
    (hD : (1 + κ + 2 * α) * M ≤ D) :
    CellBound (N := N) ε β α D (fun x ↦ (χ • f) x) := by
  have hM := (norm_nonneg _).trans (hs 0)
  have h (x) : ‖(χ • f) x‖ ≤ M := (norm_cutoff_le (hc x) _).trans (hs x)
  refine ⟨fun x ↦ (h x).trans ((le_mul_of_one_le_left hM (by linarith)).trans hD), ?_⟩
  intro x z hz γ hl hγ
  have ht := norm_Ad_list_prod_sub_le hγ hα hε.le hβ (by rwa [hl])
    ((χ • f) (x + z)) ((χ • f) x)
  rw [hl, ← Submodule.coe_sub] at ht
  have := l1_nonneg z
  have hd₀ := mul_nonneg hε.le (l1_nonneg z)
  have he : (χ • f) (x + z) - (χ • f) x =
      χ x • (f (x + z) - f x) + (χ (x + z) - χ x) • f (x + z) := by
    simp only [Pi.smul_apply', smul_sub, sub_smul]
    abel
  refine ht.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hD (Real.rpow_nonneg hd₀ _)))
  rw [he]
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  simp only [Submodule.norm_coe, norm_smul]
  have hlip := (norm_sub_le_l1 hε hd x z).trans
    (mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_le_one hd₀ hz hβ) hκ)
  calc
    _ ≤ 1 * (M * (ε * l1 z) ^ β) + ((ε * l1 z) ^ β * κ) * M +
        2 * α * M * (ε * l1 z) ^ β := by
      gcongr
      · exact hc x
      · exact hh x z
      · exact hs _
      · exact h _
    _ = _ := by ring

/-- The two cutoffs of one cell (Supplement `lem:tensor-divergence`). The backward
differences of `χ` are tested only on `Ω`. The bounds for `θ` hold on the whole cover. -/
structure CutoffPair (ε : ℝ) (Ω : Set Λ) where
  /-- The weight applied to the tensor. -/
  χ : Λ → ℝ
  /-- The cutoff applied to the two forms. -/
  θ : Λ → ℝ
  /-- Bound for backward differences of the weight on the patch. -/
  κ : ℝ
  /-- Global bound for forward differences of the second cutoff. -/
  κ₁ : ℝ
  κ_nonneg : 0 ≤ κ
  κ₁_nonneg : 0 ≤ κ₁
  norm_χ_le : ∀ x, ‖χ x‖ ≤ 1
  norm_dbw_le : ∀ x ∈ Ω, ∀ i, ‖dbw ε i χ x‖ ≤ κ
  norm_θ_le : ∀ x, ‖θ x‖ ≤ 1
  θ_eq_one : ∀ x, χ x ≠ 0 → θ x = 1
  norm_dfw_le : ∀ i x, ‖dfw ε i θ x‖ ≤ κ₁

variable {Ω : Set Λ}

/-- Common bound for the five sizes of one cell in coarse units
(Supplement `lem:tensor-divergence`). -/
def tensorDivConst (c : CutoffPair ε Ω) (α β B η : ℝ) : ℝ :=
  (8 + 4 * c.κ + (80 * c.κ₁ + 160) * CS β) * (1 + α) * B * (ε ^ (1 - β) + η)

/-- The constant absorbs both the transported Hölder bound and the sum of the
errors of the two cutoffs and four transports (Supplement `lem:tensor-divergence`). -/
theorem le_tensorDivConst (c : CutoffPair ε Ω) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hβ : 0 < β) (hβ' : β < 1) (hα : 0 ≤ α) (hB : 0 ≤ B) (hη : 0 ≤ η)
    {d : ℝ} (hd : d = 8 * CS β * B * ε ^ (1 - β)) :
    (1 + c.κ₁ + 2 * α) * (4 * d) ≤ tensorDivConst c α β B η ∧
      8 * B * ε + (B * η + 4 * (c.κ * (B * ε))) +
        3 * (c.κ₁ * (2 * d)) + c.κ₁ * (4 * d) +
        3 * (2 * α * (2 * d)) + 2 * α * (4 * d) ≤ tensorDivConst c α β B η := by
  have hC := (LocalLaplacian.CS_pos hβ hβ').le
  have hκ := c.κ_nonneg
  have hκ₁ := c.κ₁_nonneg
  have hmesh := Real.self_le_rpow_of_le_one hε.le hε' (sub_le_self 1 hβ.le)
  refine ⟨?_, le_trans (b := 8 * B * ε ^ (1 - β) + (B * η + 4 * (c.κ * (B * ε ^ (1 - β)))) +
    3 * (c.κ₁ * (2 * d)) + c.κ₁ * (4 * d) + 3 * (2 * α * (2 * d)) + 2 * α * (4 * d))
    (by gcongr) ?_⟩
  all_goals
    rw [hd, tensorDivConst, ← sub_nonneg]
    ring_nf
    positivity

omit [NormedSpace ℝ V] in
private theorem norm_cell_remainder_le {X p q v r : V} {κ₁ d : ℝ}
    (hX : ‖X‖ ≤ 8 * B * ε) (hp : ‖p‖ ≤ B * η)
    (hq : ‖q‖ ≤ ‖p‖ + 4 * (κ * (B * ε)))
    (hv : ‖v‖ ≤ ‖X + q‖ + 3 * (κ₁ * (2 * d)) + κ₁ * (4 * d))
    (hr : ‖r‖ ≤ ‖v‖ + 3 * (2 * α * (2 * d)) + 2 * α * (4 * d)) :
    ‖r‖ ≤ 8 * B * ε + (B * η + 4 * (κ * (B * ε))) +
      3 * (κ₁ * (2 * d)) + κ₁ * (4 * d) + 3 * (2 * α * (2 * d)) + 2 * α * (4 * d) := by
  have hq' := hq.trans (add_le_add_left hp _)
  have hxq := (norm_add_le X q).trans (add_le_add hX hq')
  refine hr.trans ?_
  gcongr
  exact hv.trans (by gcongr)

/-- Supplement `lem:tensor-divergence`, one function of the partition, through the
covariant forms. Work in any invariant real subspace of the matrices (automatically
closed). Only the first cutoff can jump outside the stencils based in `Ω`. -/
theorem exists_covariantForms_of_tensor (S : Submodule ℝ Mat) (Ω : Set Λ)
    (U : Fin 4 → Λ → GLN) (g : Fin 4 → Λ → Mat) (T : Fin 4 → Fin 4 → Λ → S)
    (p : Fin 4 → Λ → S) (c : CutoffPair ε Ω)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hβ : 0 < β) (hβ' : β < 1)
    (hα : 0 ≤ α) (hB : 0 ≤ B) (hη : 0 ≤ η)
    (hU : ∀ x ∈ Ω, ∀ i, ∀ W ∈ ({U i x, (U i (x - e4 i))⁻¹} : Set GLN),
      IsU W ∧ ‖(W : Mat) - 1‖ ≤ α * ε ∧ ∀ Z ∈ S, Ad W Z ∈ S)
    (hT : ∀ i μ x, ‖T i μ x‖ ≤ B * ε) (hp : ∀ μ x, x ∈ Ω → ‖p μ x‖ ≤ B * η)
    (he : ∀ μ x, x ∈ Ω → c.χ x ≠ 0 → g μ x = ↑(freeDiv ε (fun i ↦ T i μ) x + p μ x : S)) :
    ∃ (K : Fin 4 → Fin 4 → Λ → S) (ψ : Λ → S) (r : Fin 4 → Λ → S),
      (∀ i μ, K i μ = -K μ i) ∧ (∀ x, c.θ x = 0 → ψ x = 0 ∧ ∀ i μ, K i μ x = 0) ∧
      (∀ i μ, CellBound (N := N) ε β α (tensorDivConst c α β B η) (fun x ↦ K i μ x)) ∧
      CellBound (N := N) ε β α (tensorDivConst c α β B η) (fun x ↦ ψ x) ∧
      ∀ μ x, x ∈ Ω → ‖r μ x‖ ≤ tensorDivConst c α β B η ∧ c.χ x • g μ x =
        (∑ i, if i ≠ μ then covDbw ε U i (fun z ↦ K i μ z) x else 0) +
          covDfw ε U μ (fun z ↦ ψ z) x + (r μ x : Mat) := by
  obtain ⟨X, hX, hsup, hdif, hhol⟩ :=
    exists_divergenceForms_of_bounded (T := fun i μ ↦ c.χ • T i μ) hε hβ hβ'
      (fun i μ x ↦ (norm_cutoff_le (c.norm_χ_le x) _).trans (hT i μ x))
  let d := 8 * CS β * B * ε ^ (1 - β)
  have hK (i μ x) : ‖freeCurl ε X i μ x‖ ≤ 2 * d :=
    (norm_sub_le _ _).trans ((add_le_add (hdif true i μ x) (hdif true μ i x)).trans_eq
      (two_mul d).symm)
  have hψ (x) : ‖freeDiv ε X x‖ ≤ 4 * d :=
    (norm_sum_le_of_le univ (fun i _ ↦ hdif false i i x)).trans_eq (by simp [d, nsmul_eq_mul])
  have ht (x) (y : S) := norm_cutoff_le (c.norm_θ_le x) y
  let q := fun μ x ↦ tensorRemainder ε c.χ univ (fun i ↦ T i μ) (p μ x) x
  have hq (μ x) (hx : x ∈ Ω) := cutoff_tensor univ (fun i ↦ T i μ) (p μ x)
    (c.norm_χ_le x) (fun i _ ↦ c.norm_dbw_le x hx i) (fun i _ ↦ hT i μ _)
  let v := fun μ x ↦ formRemainder ε c.θ μ (freeCurl ε X) (freeDiv ε X) (X μ x + q μ x) x
  have hv (μ x) (hx : x ∈ Ω) :=
    cutoff_forms μ (freeCurl ε X) (freeDiv ε X) (X μ x + q μ x)
      (freeDiv ε (fun i ↦ T i μ) x + p μ x) (c.θ_eq_one x) (c.norm_θ_le x)
      (fun i ↦ by rw [dbw_eq_neg_dfw, norm_neg]; exact c.norm_dfw_le i _) (c.norm_dfw_le μ x)
      (fun i _ ↦ hK i μ _) (hψ _) (by
        rw [← add_assoc, ← hX μ x]
        exact (hq μ x hx).1)
  choose! r hr using fun μ x (hx : x ∈ Ω) ↦
    covariant_forms S μ (fun i j ↦ c.θ • freeCurl ε X i j) (c.θ • freeDiv ε X) (v μ x)
      (c.χ x • g μ x) U hα hε
      (hU x hx μ _ (Set.mem_insert _ _)) (fun i _ ↦ hU x hx i _ (by simp))
      (fun i _ ↦ (ht _ _).trans (hK i μ _)) ((ht _ _).trans (hψ _)) (by
        rw [← (hv μ x hx).1, Submodule.coe_smul]
        by_cases h : c.χ x = 0
        · simp [h]
        rw [he μ x hx h])
  obtain ⟨hD, hR⟩ := le_tensorDivConst c hε hε' hβ hβ' hα hB hη (d := d) rfl
  refine ⟨fun i μ ↦ c.θ • freeCurl ε X i μ, c.θ • freeDiv ε X, r, ?_, ?_, ?_, ?_, ?_⟩
  · intro i μ
    simp only [freeCurl_swap ε X i μ, smul_neg]
  · intro x hx
    simp [Pi.smul_apply', hx]
  · intro i μ
    refine cellBound_cutoff hε hβ'.le hα c.κ₁_nonneg c.norm_θ_le c.norm_dfw_le
      (hK i μ) ?_ (le_trans ?_ hD)
    · intro x z
      rw [freeCurl, freeCurl, sub_sub_sub_comm, mul_assoc, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hhol true i μ _ _) (hhol true μ i _ _))
    · have hd : 0 ≤ d := (norm_nonneg _).trans (hdif true i μ 0)
      have hκ₁ := c.κ₁_nonneg
      gcongr
      norm_num
  · refine cellBound_cutoff hε hβ'.le hα c.κ₁_nonneg c.norm_θ_le c.norm_dfw_le hψ ?_ hD
    intro x z
    rw [freeDiv, freeDiv, ← sum_sub_distrib, mul_assoc]
    exact (norm_sum_le_of_le univ (fun i _ ↦ hhol false i i x z)).trans_eq
      (by simp [d, nsmul_eq_mul])
  · intro μ x hx
    have hq' := (hq μ x hx).2
    simp only [card_univ, Fintype.card_fin, Nat.cast_ofNat] at hq'
    exact ⟨(norm_cell_remainder_le (hsup μ x) (hp μ x hx) hq' (hv μ x hx).2
      (hr μ x hx).2).trans hR, (hr μ x hx).1⟩

end TensorDivergence

/-- The sites of `N(q)` in Supplement `lem:tensor-divergence` (iii). Only cells of the
domain are retained among those touching `q`, including `q` itself. -/
def CubeGrid.tensorPatch {n : ℕ} [NeZero n] (d : CubeGrid n) (X : Finset (Site n))
    (q : d.Idx) : Finset (Site n) :=
  d.unionSites (d.inner X ∩ Cubes.enlarge {q})

/-- Supplement `eq:tensor-form` on one patch, with the full tensor (no symmetry).
The values in `E` will be either real or complex Lie algebra elements. The frame is
only read in the one-site neighbourhood and can be extended by the identity. -/
def HasTensorFrame (G : GaugeGroup N) (E : Set Mat) {S : Scales} (j : ℕ)
    (V : Config N S.size) (g : Form1 N S.size) (Y : Finset (Site S.size)) (α B η : ℝ) : Prop :=
  ∃ (u : Site S.size → G.carrier) (T : Form2 N S.size) (p : Form1 N S.size),
    (∀ b ∈ bondsIn (siteNbhd Y 1),
      ‖(V.gauge (fun x ↦ u x) b.1 b.2 : Mat) - 1‖ ≤ α * S.spacing 0 / S.spacing j) ∧
    (∀ ρ μ x, T ρ μ x ∈ E ∧ S.spacing j ^ 3 * ‖T ρ μ x‖ ≤ B * S.spacing 0) ∧
    ∀ x ∈ Y, ∀ μ, p μ x ∈ E ∧ S.spacing j ^ 3 * ‖p μ x‖ ≤ B * η ∧
      Ad (u x) (g μ x) = Ds1 (S.spacing 0) 1 (fun ρ ↦ T ρ μ) x + p μ x

/-- The tensor form of Supplement `eq:tensor-form` on a patch reads the configuration at the bonds
which begin within one site of the patch. -/
theorem HasTensorFrame.congr {G : GaugeGroup N} {α B η : ℝ}
    {E : Set (Matrix (Fin N) (Fin N) ℂ)} {C : Scales} {j : ℕ}
    {V V' : Config N C.size} {g : Form1 N C.size} {Y : Finset (Site C.size)}
    (h : HasTensorFrame G E j V g Y α B η) (hV : ∀ x ∈ siteNbhd Y 1, ∀ μ, V μ x = V' μ x) :
    HasTensorFrame G E j V' g Y α B η := by
  obtain ⟨u, T, p, hu, hT⟩ := h
  refine ⟨u, T, p, fun b hb ↦ ?_, hT⟩
  have he := hV b.2 (mem_bondsIn.1 hb).1 b.1
  simpa only [Config.gauge, he] using hu b hb

/-- Equation and value spaces in Supplement `lem:tensor-divergence` (iii) for every bond
starting in `X`. Backward values of `K` and forward values of `ψ` may lie in the outer
layer. `exists_forms_of_tensorDivergence` separately bounds `p` at all these first ends. -/
structure SecondEntryForms.IsFormFrom {n : ℕ} [NeZero n] (F : SecondEntryForms N n)
    (E : Set Mat) (a : ℂ) (V : Config N n) (X : Finset (Site n)) (g : Form1 N n) : Prop where
  K_mem : ∀ x ∈ siteNbhd X 1, ∀ μ ν, F.K μ ν x ∈ E
  K_antisymm : ∀ x ∈ siteNbhd X 1, ∀ μ ν, F.K ν μ x = -F.K μ ν x
  ψ_mem : ∀ x ∈ siteNbhd X 1, F.ψ x ∈ E
  p_mem : ∀ x ∈ X, ∀ μ, F.p μ x ∈ E
  /-- The equation holds even when the second end lies outside `X`. -/
  eq : ∀ x ∈ X, ∀ μ, g μ x = Ds2 a V F.K μ x + D0 a V F.ψ μ x + F.p μ x

/-- Restrict the equation of Supplement `lem:tensor-divergence` (iii) to the interior
bonds of Core `def:local-divergence-form`. No size bound is needed. -/
theorem SecondEntryForms.IsFormFrom.isFormOf {G : GaugeGroup N} {E : Set Mat}
    {n : ℕ} [NeZero n] {a : ℂ} {V : Config N n} {X : Finset (Site n)}
    {F : SecondEntryForms N n} {g : Form1 N n}
    (h : F.IsFormFrom E a V X g) (hE : E ⊆ G.lieC) :
    F.IsFormOf G a V X (fun b ↦ g b.val.1 b.val.2) := by
  have hm {b} (hb : b ∈ innerBondsIn X) := (mem_bondsIn.1 (innerBondsIn_subset_bondsIn X hb)).1
  exact {
    K_mem := fun _ _ _ hp ↦ hE (h.K_mem _ (subset_siteNbhd _ 1
      (plaqCorners_subset_iff.mp hp).1) _ _)
    K_antisymm := fun _ _ _ hp ↦ h.K_antisymm _ (subset_siteNbhd _ 1
      (plaqCorners_subset_iff.mp hp).1) _ _
    ψ_mem := fun _ hx ↦ hE (h.ψ_mem _ (subset_siteNbhd _ 1 hx))
    p_mem := fun _ hb ↦ hE (h.p_mem _ (hm hb) _)
    eq := fun _ hb ↦ h.eq _ (hm hb) _ }

/-- The common bound in Supplement `lem:tensor-divergence` (iii), with
`C_dv = 2²² (1 + C_S(β))` as in the proof. -/
def tensorDivergenceSize (S : Scales) (j : ℕ) (β α B η : ℝ) : ℝ :=
  2 ^ 22 * (1 + CS β) * (1 + α) * B * ((S.spacing 0 / S.spacing j) ^ (1 - β) + η)

end CoreLean.WilsonLoop
