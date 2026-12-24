/-
The commutator `K(h) = [h, Δ(𝐔) + DD^* + Q^*𝖺Q]` on `1`-forms as the sum of its parts (BALABAN_CORE.tex, the proof of
`lem:vector-commutator`: "`((Δ(𝐔) + DD^*)A)_μ = Σ_{ν≠μ}D^*_νD_νA_μ - Σ_{ν≠μ}D^*_νD_μA_ν + Σ_νD_μD^*_νA_ν + (Δ'(𝐔)A)_μ`
… So `K(h_□)` is the sum of the commutators of `h` with ten products `𝒟₁𝒟₂` of two differences which act on a
component `u` of `A`, with signs, of `[h, Δ'(𝐔)]`, and of `[h, Q^*𝖺Q]`"): on the forms of the concrete layer, with
`Δ(𝐔) = Ds2 ∘ D1 + Δ'(𝐔)` (`hessOp`), `DD^* = D0 ∘ Ds1`, and any linear operator `O` in the place of `Q^*𝖺Q`; the
multiplication by `h` acts on the components.

* `commDD`, `mulF1`, `D_zero`, `D_finsum`; `Kvec_decomp`, `Kvec_bound`.
-/
module

public import CoreLean.WalkVecCurv
public import CoreLean.WalkVecComm

@[expose] public section

open Matrix Complex
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkCommutators

variable {N : ℕ} (a : ℂ)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `[h, 𝒟₁𝒟₂]u = h𝒟₁𝒟₂u - 𝒟₁𝒟₂(hu)`. -/
def commDD {X : Type*} (S₁ S₂ : Shift N X) (h : X → ℂ) (u : X → Mat) : X → Mat :=
  mulF h (S₁.D a (S₂.D a u)) - S₁.D a (S₂.D a (mulF h u))

/-- The multiplication of a `1`-form by a function, on the components. -/
def mulF1 {n : ℕ} (h : Site n → ℂ) (A : Form1 N n) : Form1 N n := fun ν => mulF h (A ν)

lemma D_zero {X : Type*} (S : Shift N X) : S.D a (0 : X → Mat) = 0 := by
  funext z
  show a⁻¹ • (Ad (S.W z) 0 - 0) = 0
  simp [Ad]

lemma D_finsum {X ι : Type*} (S : Shift N X) (s : Finset ι) (f : ι → X → Mat) :
    S.D a (∑ i ∈ s, f i) = ∑ i ∈ s, S.D a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [D_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Shift.D_add, ih]

variable {n : ℕ} [NeZero n] {G : GaugeGroup N}

/-- **`K(h)` on `1`-forms as the sum of its parts**: the ten commutators with the products of two differences, the
curvature commutator, and the commutator with `O`. -/
theorem Kvec_decomp [NeZero N] (hG : G.LieInput) (U : Config N n) (O : Form1 N n →ₗ[ℂ] Form1 N n)
    (h : Site n → ℂ) (A : Form1 N n) (μ : Fin 4) (x : Site n) :
    h x • (hessOp a hG U A μ x + D0 a U (Ds1 a U A) μ x + O A μ x) -
        (hessOp a hG U (mulF1 h A) μ x + D0 a U (Ds1 a U (mulF1 h A)) μ x + O (mulF1 h A) μ x) =
      (∑ ν, if ν ≠ μ then commDD a (sBw U ν) (sFw U ν) h (A μ) x - commDD a (sBw U ν) (sFw U μ) h (A ν) x
        else 0) +
      ∑ ν, commDD a (sFw U μ) (sBw U ν) h (A ν) x +
      (h x • hessOp' a hG U A μ x - hessOp' a hG U (mulF1 h A) μ x) +
      (h x • O A μ x - O (mulF1 h A) μ x) := by
  -- the parts of `Δ(𝐔)` and of `DD^*`
  have hH : ∀ B : Form1 N n, hessOp a hG U B μ x =
      (∑ ν, if ν ≠ μ then (sBw U ν).D a ((sFw U ν).D a (B μ)) x - (sBw U ν).D a ((sFw U μ).D a (B ν)) x else 0) +
        hessOp' a hG U B μ x := fun B => by
    show (∑ ν, if ν ≠ μ then Dbw a U ν (D1 a U B ν μ) x else 0) + hessOp' a hG U B μ x = _
    congr 1
    refine Finset.sum_congr rfl fun ν _ => ?_
    split_ifs
    · show (sBw U ν).D a (fun z => (sFw U ν).D a (B μ) z - (sFw U μ).D a (B ν) z) x = _
      rw [show (fun z => (sFw U ν).D a (B μ) z - (sFw U μ).D a (B ν) z) =
        (sFw U ν).D a (B μ) - (sFw U μ).D a (B ν) from rfl, Shift.D_sub]
      rfl
    · rfl
  have hD : ∀ B : Form1 N n, D0 a U (Ds1 a U B) μ x = ∑ ν, (sFw U μ).D a ((sBw U ν).D a (B ν)) x := fun B => by
    show (sFw U μ).D a (fun x => ∑ ν, (sBw U ν).D a (B ν) x) x = _
    rw [show (fun x => ∑ ν, (sBw U ν).D a (B ν) x) = ∑ ν, (sBw U ν).D a (B ν) from by
      funext z; rw [Finset.sum_apply], D_finsum, Finset.sum_apply]
  rw [hH, hH, hD, hD]
  simp only [commDD, Pi.sub_apply, mulF1]
  have hm : ∀ (S₁ S₂ : Shift N (Site n)) (u : Site n → Mat), mulF h (S₁.D a (S₂.D a u)) x =
      h x • S₁.D a (S₂.D a u) x := fun _ _ _ => rfl
  simp only [hm, smul_add, Finset.smul_sum, smul_ite, smul_sub, smul_zero]
  rw [Finset.sum_sub_distrib]
  have r1 : (∑ ν, if ν ≠ μ then h x • (sBw U ν).D a ((sFw U ν).D a (A μ)) x -
          (sBw U ν).D a ((sFw U ν).D a (mulF h (A μ))) x -
        (h x • (sBw U ν).D a ((sFw U μ).D a (A ν)) x - (sBw U ν).D a ((sFw U μ).D a (mulF h (A ν))) x) else 0) =
      (∑ ν, if ν ≠ μ then h x • (sBw U ν).D a ((sFw U ν).D a (A μ)) x -
        h x • (sBw U ν).D a ((sFw U μ).D a (A ν)) x else 0) -
      (∑ ν, if ν ≠ μ then (sBw U ν).D a ((sFw U ν).D a (mulF h (A μ))) x -
        (sBw U ν).D a ((sFw U μ).D a (mulF h (A ν))) x else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    split_ifs <;> abel
  rw [r1]
  abel

/-- **`lem:vector-commutator`(i) from the bounds of the parts**: if the ten commutators with the products of two
differences are at most `B` at `x`, the curvature commutator at most `C_c`, and the commutator with `O` at most `C_q`,
then `‖(K(h)A)_μ(x)‖ ≤ 10B + C_c + C_q`. -/
theorem Kvec_bound [NeZero N] (hG : G.LieInput) (U : Config N n) (O : Form1 N n →ₗ[ℂ] Form1 N n)
    (h : Site n → ℂ) (A : Form1 N n) (μ : Fin 4) (x : Site n) {B Cc Cq : ℝ}
    (hB1 : ∀ ν, ν ≠ μ → ‖commDD a (sBw U ν) (sFw U ν) h (A μ) x‖ ≤ B ∧
      ‖commDD a (sBw U ν) (sFw U μ) h (A ν) x‖ ≤ B)
    (hB2 : ∀ ν, ‖commDD a (sFw U μ) (sBw U ν) h (A ν) x‖ ≤ B)
    (hCc : ‖h x • hessOp' a hG U A μ x - hessOp' a hG U (mulF1 h A) μ x‖ ≤ Cc)
    (hCq : ‖h x • O A μ x - O (mulF1 h A) μ x‖ ≤ Cq) :
    ‖h x • (hessOp a hG U A μ x + D0 a U (Ds1 a U A) μ x + O A μ x) -
        (hessOp a hG U (mulF1 h A) μ x + D0 a U (Ds1 a U (mulF1 h A)) μ x + O (mulF1 h A) μ x)‖ ≤
      10 * B + Cc + Cq := by
  rw [Kvec_decomp]
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB2 μ)
  have s1 : ‖∑ ν, if ν ≠ μ then commDD a (sBw U ν) (sFw U ν) h (A μ) x - commDD a (sBw U ν) (sFw U μ) h (A ν) x
      else 0‖ ≤ 6 * B := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ ν, ‖if ν ≠ μ then commDD a (sBw U ν) (sFw U ν) h (A μ) x - commDD a (sBw U ν) (sFw U μ) h (A ν) x
          else 0‖ ≤ ∑ ν, if ν ≠ μ then 2 * B else 0 := Finset.sum_le_sum fun ν _ => by
          split_ifs with hν
          · obtain ⟨b1, b2⟩ := hB1 ν hν
            exact (norm_sub_le _ _).trans (by linarith)
          · rw [norm_zero]
      _ = 6 * B := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          have : (Finset.univ.filter fun ν : Fin 4 => ν ≠ μ).card = 3 := by
            rw [Finset.filter_ne' Finset.univ μ, Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl
          rw [this]; push_cast; ring
  have s2 : ‖∑ ν, commDD a (sFw U μ) (sBw U ν) h (A ν) x‖ ≤ 4 * B := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun ν _ => hB2 ν).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  calc _ ≤ ‖∑ ν, if ν ≠ μ then commDD a (sBw U ν) (sFw U ν) h (A μ) x - commDD a (sBw U ν) (sFw U μ) h (A ν) x
          else 0‖ + ‖∑ ν, commDD a (sFw U μ) (sBw U ν) h (A ν) x‖ +
        ‖h x • hessOp' a hG U A μ x - hessOp' a hG U (mulF1 h A) μ x‖ +
        ‖h x • O A μ x - O (mulF1 h A) μ x‖ :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ 6 * B + 4 * B + Cc + Cq := by gcongr
    _ = 10 * B + Cc + Cq := by ring

end WalkCommutators
end CoreLean

end
