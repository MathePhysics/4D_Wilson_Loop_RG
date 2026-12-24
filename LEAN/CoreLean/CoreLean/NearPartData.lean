module

public import CoreLean.NearPartBonds
public import CoreLean.RetainedNearSetting

@[expose] public section

/-! # `lem:near-part-space`: the data of the cube on the graph

BALABAN_CORE.tex (`959793639893`), proof of `lem:near-part-space`, "The sizes of the data": "Let `B_Q` and `δB_Q` be the
restrictions of `B(t)` and `δB(t)` to `Q^{(j)}_b`, and `B_o ≔ B(t) − B_Q`, `δB_o ≔ δB(t) − δB_Q` … By
Lemma `lem:near-data-differences` … the data `B_Q` and `δB_Q` satisfy `eq:near-cancellation-data` with
`α ≔ C_ndα_*`, `α' ≔ C_ndα'₂`, and `β ≔ β_d` … The function `δB_Q` vanishes at the bonds whose first end is not in
`□`."

* `liftGc`, `restrQ`: a function on the layer bonds with values in `𝔤^c`, as an element of `V`, and its restriction
  to the bonds of `Q` (the edges `Γ.bond b`);
* `dataBounds_of`: bounds of `lem:near-data-differences` at the layer bonds `(j, y₀ + a_jy, ν)`, `|y − q|_∞ ⩽ 4R`,
  give `eq:near-cancellation-data` for the restriction;
* `restrQ_far`: the restriction vanishes at the bonds of `Q` at which the function vanishes. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational StepCubes WalkLocal PairConcrete
  SequenceOperators LatticePaths RetainedGauge BlockFormDirichlet RetainedNear

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- A function with values in `Mat` as a function with values in `𝔤^c` (zero where it is not in `𝔤^c`). -/
def liftGc (hG : G.LieInput) {E : Type*} (F : E → Mat) : E → gc hG :=
  fun c => if h : F c ∈ G.lieC then ⟨F c, h⟩ else 0

omit [NeZero N] in
lemma liftGc_val (hG : G.LieInput) {E : Type*} {F : E → Mat} {c : E} (h : F c ∈ G.lieC) :
    ((liftGc hG F c : gc hG) : Mat) = F c := by
  unfold liftGc; rw [dite_eq_left_of_eq_true (eq_true h)]

open Classical in
/-- **The restriction to the bonds of `Q`.** -/
def restrQ {hG : G.LieInput} {q : P} {R : ℝ} {Ed : Type*} (Γ : NCGraph q R Ed) (B : V hG Ed) : V hG Ed :=
  fun c => if ∃ b, Γ.bond b = c then B c else 0

omit [NeZero N] in
lemma restrQ_bond {hG : G.LieInput} {q : P} {R : ℝ} {Ed : Type*} (Γ : NCGraph q R Ed) (B : V hG Ed) (b : BondQ q R) :
    restrQ Γ B (Γ.bond b) = B (Γ.bond b) := by
  unfold restrQ; rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨b, rfl⟩)]

omit [NeZero N] in
lemma restrQ_out {hG : G.LieInput} {q : P} {R : ℝ} {Ed : Type*} (Γ : NCGraph q R Ed) (B : V hG Ed) (c : Ed)
    (hc : ∀ b, Γ.bond b ≠ c) : restrQ Γ B c = 0 := by
  unfold restrQ; rw [ite_eq_right_of_eq_false _ _ (eq_false (by rintro ⟨b, hb⟩; exact hc b hb))]

variable {S : SeqDom} {hG : G.LieInput}

/-- `R ⩾ 54`. -/
lemma ngR_ge_54 (Q : PairSetting hG S) (n j : ℕ) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) :
    (54 : ℝ) ≤ ngR S n j := by
  have h1 : ((2 * (27 + S.L) * S.L ^ Q.mc : ℕ) : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hM
  push_cast at h1
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hLc : (1 : ℝ) ≤ (S.L : ℝ) ^ Q.mc := one_le_pow₀ hL1
  have hLn : (S.L : ℝ) ^ S.mM ≤ ngR S n j := by
    unfold ngR; exact pow_le_pow_right₀ hL1 (Nat.le_add_right _ _)
  nlinarith

lemma near5 {R : ℝ} (hR : 2 ≤ R) {y : Fin 4 → ℤ} (hy : ∀ i, |(y i : ℝ) - 1 / 2| ≤ 4 * R) (μ μ' : Fin 4) :
    (∀ i, |(y i : ℝ) - 1 / 2| ≤ 5 * R) ∧ (∀ i, |((y + ev μ) i : ℝ) - 1 / 2| ≤ 5 * R) ∧
      (∀ i, |((y + ev μ') i : ℝ) - 1 / 2| ≤ 5 * R) ∧ (∀ i, |((y + ev μ + ev μ') i : ℝ) - 1 / 2| ≤ 5 * R) := by
  have hev : ∀ (ρ i : Fin 4), (0 : ℝ) ≤ ((ev ρ i : ℤ) : ℝ) ∧ ((ev ρ i : ℤ) : ℝ) ≤ 1 := fun ρ i => by
    by_cases h : i = ρ
    · subst h; simp [ev]
    · simp [ev, Pi.single_eq_of_ne h]
  refine ⟨fun i => by linarith [hy i], fun i => ?_, fun i => ?_, fun i => ?_⟩
  · have := hev μ i; have := hy i
    simp only [Pi.add_apply, Int.cast_add]
    rw [abs_le] at *; constructor <;> linarith
  · have := hev μ' i; have := hy i
    simp only [Pi.add_apply, Int.cast_add]
    rw [abs_le] at *; constructor <;> linarith
  · have := hev μ i; have := hev μ' i; have := hy i
    simp only [Pi.add_apply, Int.cast_add]
    rw [abs_le] at *; constructor <;> linarith

/-- **`eq:near-cancellation-data` for the restriction to the bonds of `Q`** from the bounds at the layer bonds. -/
theorem dataBounds_of (Q : PairSetting hG S) {n : ℕ} (hnk : n ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ}
    (hjn : j ≤ n) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hℓ : 32 * (ngR S n j * sp S.L S.k j) ≤ ellT S.L S.mT)
    (F : LBond (zoneT S Q (cube0 S n k) j (hjn.trans hnk)) → Mat) (hF : ∀ c, F c ∈ G.lieC) (x α β : ℝ)
    (H : ∀ (y : Fin 4 → ℤ) (ν μ μ' : Fin 4) h1 h2 h3 h4, (∀ i, |(y i : ℝ) - 1 / 2| ≤ 4 * ngR S n j) →
      ‖F (eBond Q hnk k hjn hM y ν h1)‖ ≤ x * α ∧
      ‖F (eBond Q hnk k hjn hM (y + ev μ) ν h2) - F (eBond Q hnk k hjn hM y ν h1)‖ ≤ x ^ 2 * α ∧
      ‖F (eBond Q hnk k hjn hM (y + ev μ + ev μ') ν h4) - F (eBond Q hnk k hjn hM (y + ev μ) ν h2) -
        F (eBond Q hnk k hjn hM (y + ev μ') ν h3) + F (eBond Q hnk k hjn hM y ν h1)‖ ≤ x ^ (2 + β) * α) :
    DataBounds (nearGraph (k := k) Q hnk hjn hM hℓ) x α β (restrQ (nearGraph (k := k) Q hnk hjn hM hℓ) (liftGc hG F)) := by
  have hR : 2 ≤ ngR S n j := by linarith [ngR_ge_54 Q n j hM]
  -- the value at a bond of `Q`
  have hval : ∀ (y : Fin 4 → ℤ) (ν : Fin 4) (hin : InCube nq (4 * ngR S n j) (y, ν)),
      Bz (nearGraph (k := k) Q hnk hjn hM hℓ) (restrQ (nearGraph (k := k) Q hnk hjn hM hℓ) (liftGc hG F)) y ν =
        F (eBond Q hnk k hjn hM y ν (near5 hR (inCube_bound hin).1 ν ν).1) := fun y ν hin => by
    unfold Bz
    rw [dite_eq_left_of_eq_true (eq_true hin)]
    unfold restrQ
    split_ifs with h2
    · rw [liftGc_val hG (hF _)]; rfl
    · exact absurd ⟨_, rfl⟩ h2
  refine ⟨fun c hc => restrQ_out _ _ c hc, fun y ν hin => ?_, fun y ν e hin1 hin2 => ?_,
    fun y ν e e' hin1 hin2 hin3 hin4 => ?_⟩
  · rw [hval y ν hin]
    obtain ⟨h1, h2, h3, h4⟩ := near5 hR (inCube_bound hin).1 ν ν
    exact (H y ν ν ν h1 h2 h3 h4 (inCube_bound hin).1).1
  · rw [hval y ν hin1, hval (y + ev e) ν hin2]
    obtain ⟨h1, h2, h3, h4⟩ := near5 hR (inCube_bound hin1).1 e e
    exact (H y ν e e h1 h2 h3 h4 (inCube_bound hin1).1).2.1
  · rw [hval y ν hin1, hval (y + ev e) ν hin2, hval (y + ev e') ν hin3, hval (y + ev e + ev e') ν hin4]
    obtain ⟨h1, h2, h3, h4⟩ := near5 hR (inCube_bound hin1).1 e e'
    exact (H y ν e e' h1 h2 h3 h4 (inCube_bound hin1).1).2.2

/-- **The restriction vanishes at the bonds of `Q` at which the function vanishes.** -/
theorem restrQ_zero (Q : PairSetting hG S) {n : ℕ} (hnk : n ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ}
    (hjn : j ≤ n) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hℓ : 32 * (ngR S n j * sp S.L S.k j) ≤ ellT S.L S.mT)
    (F : LBond (zoneT S Q (cube0 S n k) j (hjn.trans hnk)) → Mat) (b : BondQ nq (ngR S n j))
    (hb : F (nBond Q hnk k hjn hM b) = 0) :
    restrQ (nearGraph (k := k) Q hnk hjn hM hℓ) (liftGc hG F) ((nearGraph (k := k) Q hnk hjn hM hℓ).bond b) = 0 := by
  rw [restrQ_bond]
  have h0 : F (nBond Q hnk k hjn hM b) ∈ G.lieC := hb ▸ (G.lieCSubmodule hG).zero_mem
  refine Subtype.ext ?_
  change ((liftGc hG F (nBond Q hnk k hjn hM b) : gc hG) : Mat) = ((0 : gc hG) : Mat)
  rw [liftGc_val hG h0]
  exact hb

end RetainedSmallField
end CoreLean

end
