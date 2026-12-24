/-
`eq:vertex-weak` of BALABAN_CORE.tex, the pairing with `D^*K` for an antisymmetric `2`-form `K`: the eight commutators of
`D_μΞ_ν` (`Dfw_XiW`) paired with `K_{μν}` and summed over `μ ≠ ν`; the second differences of `λ₂` and the `λ₂`-part of
those of `λ₁` are antisymmetrised by `K_{νμ} = -K_{μν}` into `eq:curvature-commutator` (`pair0_curv`), the products
`aD_μD_νλ₁` are differences of two values of `D_νλ₁` (`pair0_aDfw`), and the rest are moved onto `λ₁`, `D_μλ₁`, `D_νλ₁` by
`ntr([P, Q]R) = ntr(P[Q, R])`:
`⟨Ξ, D^*K⟩ = ⟨λ₁, k₀^K⟩ + Σ_κ⟨D_κλ₁, k_κ^K⟩` (`vertex_K`).

* `od` (the sum over `μ ≠ ν`), `od_add`, `od_congr`, `od_antisym`, `od_swap`; `k0K`, `kK1`, `kK2`; `vertex_K`.
-/
module

public import CoreLean.VertexWeakK

@[expose] public section

open Matrix Complex
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ} [NeZero n] (a : ℂ)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The sum over the pairs `μ ≠ ν`. -/
def od (g : Fin 4 → Fin 4 → ℂ) : ℂ := ∑ μ, ∑ ν, if μ ≠ ν then g μ ν else 0

lemma od_add (g h : Fin 4 → Fin 4 → ℂ) : od (fun μ ν => g μ ν + h μ ν) = od g + od h := by
  unfold od
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  split_ifs <;> simp

lemma od_congr {g h : Fin 4 → Fin 4 → ℂ} (hgh : ∀ μ ν, μ ≠ ν → g μ ν = h μ ν) : od g = od h := by
  unfold od
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  split_ifs with hne
  · exact hgh μ ν hne
  · rfl

lemma od_swap (g : Fin 4 → Fin 4 → ℂ) : od (fun μ ν => g ν μ) = od g := by
  unfold od
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  by_cases h : μ = ν
  · simp [h]
  · rw [if_pos (Ne.symm h), if_pos h]

/-- **The antisymmetrisation**: `Σ_{μ≠ν}g = Σ_{μ≠ν}½(g_{μν} + g_{νμ})`. -/
lemma od_antisym (g : Fin 4 → Fin 4 → ℂ) : od g = od (fun μ ν => (1 / 2 : ℂ) * (g μ ν + g ν μ)) := by
  have h1 : od (fun μ ν => (1 / 2 : ℂ) * (g μ ν + g ν μ)) =
      od (fun μ ν => (1 / 2 : ℂ) * g μ ν) + od (fun μ ν => (1 / 2 : ℂ) * g ν μ) := by
    rw [← od_add]; congr 1; funext μ ν; ring
  rw [h1, od_swap (fun μ ν => (1 / 2 : ℂ) * g μ ν)]
  have h2 : od (fun μ ν => (1 / 2 : ℂ) * g μ ν) + od (fun μ ν => (1 / 2 : ℂ) * g μ ν) =
      od (fun μ ν => (1 / 2 : ℂ) * g μ ν + (1 / 2 : ℂ) * g μ ν) := (od_add _ _).symm
  rw [h2]
  exact od_congr fun μ ν _ => by ring

/-- `pair0 l (fun x => if c then f x else 0) = if c then pair0 l f else 0`. -/
lemma pair0_ite (l f : Form0 N n) (c : Prop) [Decidable c] :
    pair0 a l (fun x => if c then f x else 0) = if c then pair0 a l f else 0 := by
  split_ifs
  · rfl
  · unfold pair0; simp [ntr]

lemma pair0_smul_right' (c : ℂ) (l f : Form0 N n) : pair0 a l (fun x => c • f x) = c * pair0 a l f := by
  unfold pair0
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_smul, ntr_smul]; ring

lemma pair0_od (l : Form0 N n) (f : Fin 4 → Fin 4 → Form0 N n) :
    pair0 a l (fun x => ∑ μ, ∑ ν, if μ ≠ ν then f μ ν x else 0) = od (fun μ ν => pair0 a l (f μ ν)) := by
  unfold od
  rw [pair0_sum_right]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [pair0_sum_right]
  refine Finset.sum_congr rfl fun ν _ => ?_
  exact pair0_ite a l (f μ ν) (μ ≠ ν)

/-- The contributions of `D^*K` to `k₀`. -/
def k0K (U : Config N n) (A : Form1 N n) (l₂ : Form0 N n) (K : Form2 N n) : Form0 N n := fun x =>
  ∑ μ, ∑ ν, if μ ≠ ν then
    brk ((2 * I) • Dfw a U μ (A ν) x) (K μ ν x) + (1 / 2 : ℂ) • brk (-I • D1 a U (D0 a U l₂) μ ν x) (K μ ν x) +
      (1 / 2 : ℂ) • kappaT a U μ ν (fun z => brk (I • l₂ z) (K μ ν z)) x else 0

/-- The contributions of `D^*K` to `k_κ` with `κ` the first index. -/
def kK1 (U : Config N n) (A : Form1 N n) (l₂ : Form0 N n) (K : Form2 N n) (κ : Fin 4) : Form0 N n := fun x =>
  ∑ ν, if κ ≠ ν then brk (Xv a U A l₂ ν x) (K κ ν x) + brk (a • Dfw a U κ (Xv a U A l₂ ν) x) (K κ ν x) else 0

/-- The contributions of `D^*K` to `k_κ` with `κ` the second index. -/
def kK2 (U : Config N n) (A : Form1 N n) (l₂ : Form0 N n) (K : Form2 N n) (κ : Fin 4) : Form0 N n := fun x =>
  ∑ μ, if μ ≠ κ then
    brk (Dfw a U μ (Yv a A l₂ κ) x) (K μ κ x) +
      (Ad (U μ (x - unit n μ))⁻¹ (brk (I • A κ (x - unit n μ)) (K μ κ (x - unit n μ))) - brk (I • A κ x) (K μ κ x)) +
      (Ad (U μ (x - unit n μ))⁻¹ (brk (Dfw a U μ (Yv a A l₂ κ) (x - unit n μ)) (K μ κ (x - unit n μ))) -
        brk (Dfw a U μ (Yv a A l₂ κ) x) (K μ κ x)) else 0

/-- The eight pairings of `D_μΞ_ν` with `K_{μν}`. -/
lemma pair_DfwXiW (ha : a ≠ 0) (U : Config N n) (A : Form1 N n) (l₁ l₂ : Form0 N n) (K : Form2 N n) (μ ν : Fin 4) :
    pair0 a (Dfw a U μ (XiW a U A l₁ l₂ ν)) (K μ ν) =
      pair0 a (Dfw a U μ l₁) (fun x => brk (Xv a U A l₂ ν x) (K μ ν x)) +
      pair0 a l₁ (fun x => brk ((2 * I) • Dfw a U μ (A ν) x) (K μ ν x)) +
      pair0 a l₁ (fun x => brk (-I • Dfw a U μ (Dfw a U ν l₂) x) (K μ ν x)) +
      pair0 a (Dfw a U μ l₁) (fun x => brk (a • Dfw a U μ (Xv a U A l₂ ν) x) (K μ ν x)) +
      pair0 a (Dfw a U ν l₁) (fun x => Ad (U μ (x - unit n μ))⁻¹ (brk (I • A ν (x - unit n μ)) (K μ ν (x - unit n μ))) -
        brk (I • A ν x) (K μ ν x)) +
      pair0 a (fun x => Dfw a U μ (Dfw a U ν l₁) x) (fun x => brk (I • l₂ x) (K μ ν x)) +
      pair0 a (Dfw a U ν l₁) (fun x => brk (Dfw a U μ (Yv a A l₂ ν) x) (K μ ν x)) +
      pair0 a (Dfw a U ν l₁) (fun x => Ad (U μ (x - unit n μ))⁻¹
        (brk (Dfw a U μ (Yv a A l₂ ν) (x - unit n μ)) (K μ ν (x - unit n μ))) -
          brk (Dfw a U μ (Yv a A l₂ ν) x) (K μ ν x)) := by
  have e : Dfw a U μ (XiW a U A l₁ l₂ ν) = fun x => Dfw a U μ (XiW a U A l₁ l₂ ν) x := rfl
  rw [e, funext (Dfw_XiW a ha U A l₁ l₂ μ ν)]
  simp only [pair0_add_left']
  rw [pair0_brk_left a (Dfw a U μ l₁), pair0_brk_left a l₁, pair0_brk_left a l₁, pair0_brk_left a (Dfw a U μ l₁),
    pair0_brk_left a (fun x => a • Dfw a U μ (Dfw a U ν l₁) x), pair0_aDfw a ha,
    pair0_brk_left a (fun x => Dfw a U μ (Dfw a U ν l₁) x), pair0_brk_left a (Dfw a U ν l₁),
    pair0_brk_left a (fun x => a • Dfw a U μ (Dfw a U ν l₁) x), pair0_aDfw a ha]

/-- **The pairing with `D^*K`** for an antisymmetric `K`. -/
theorem vertex_K (ha : a ≠ 0) (U : Config N n) (A : Form1 N n) (l₁ l₂ : Form0 N n) (K : Form2 N n)
    (hK : ∀ μ ν x, K ν μ x = -K μ ν x) :
    pair1 a (XiW a U A l₁ l₂) (Ds2 a U K) =
      pair0 a l₁ (k0K a U A l₂ K) + ∑ κ, pair0 a (Dfw a U κ l₁) (fun x => kK1 a U A l₂ K κ x + kK2 a U A l₂ K κ x) := by
  rw [pair1_Ds2']
  change od (fun μ ν => pair0 a (Dfw a U μ (XiW a U A l₁ l₂ ν)) (K μ ν)) = _
  simp only [pair_DfwXiW a ha]
  simp only [od_add]
  -- the antisymmetrised terms
  have h3 : od (fun μ ν => pair0 a l₁ (fun x => brk (-I • Dfw a U μ (Dfw a U ν l₂) x) (K μ ν x))) =
      od (fun μ ν => (1 / 2 : ℂ) * pair0 a l₁ (fun x => brk (-I • D1 a U (D0 a U l₂) μ ν x) (K μ ν x))) := by
    rw [od_antisym]
    refine od_congr fun μ ν _ => ?_
    congr 1
    rw [← pair0_add_right']
    congr 1
    funext x
    rw [hK μ ν x]
    simp only [D1, D0, brk, smul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul,
      Matrix.mul_neg, smul_neg]
    abel
  have h6 : od (fun μ ν => pair0 a (fun x => Dfw a U μ (Dfw a U ν l₁) x) (fun x => brk (I • l₂ x) (K μ ν x))) =
      od (fun μ ν => (1 / 2 : ℂ) * pair0 a l₁ (kappaT a U μ ν (fun z => brk (I • l₂ z) (K μ ν z)))) := by
    rw [od_antisym]
    refine od_congr fun μ ν _ => ?_
    congr 1
    rw [← pair0_curv]
    have e1 : (fun x => brk (I • l₂ x) (K ν μ x)) = fun x => -brk (I • l₂ x) (K μ ν x) := by
      funext x; rw [hK μ ν x]; simp [brk]; abel
    rw [e1]
    unfold pair0
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [D1, D0, Matrix.sub_mul, ntr_sub, Matrix.mul_neg, ntr_neg]
    ring
  rw [h3, h6]
  -- the terms of `k₀`
  have hk0 : pair0 a l₁ (k0K a U A l₂ K) =
      od (fun μ ν => pair0 a l₁ (fun x => brk ((2 * I) • Dfw a U μ (A ν) x) (K μ ν x))) +
      od (fun μ ν => (1 / 2 : ℂ) * pair0 a l₁ (fun x => brk (-I • D1 a U (D0 a U l₂) μ ν x) (K μ ν x))) +
      od (fun μ ν => (1 / 2 : ℂ) * pair0 a l₁ (kappaT a U μ ν (fun z => brk (I • l₂ z) (K μ ν z)))) := by
    unfold k0K
    rw [pair0_od, ← od_add, ← od_add]
    refine od_congr fun μ ν _ => ?_
    rw [pair0_add_right', pair0_add_right', pair0_smul_right', pair0_smul_right']
  -- the terms of `k_κ`
  have hk1 : ∑ κ, pair0 a (Dfw a U κ l₁) (kK1 a U A l₂ K κ) =
      od (fun μ ν => pair0 a (Dfw a U μ l₁) (fun x => brk (Xv a U A l₂ ν x) (K μ ν x))) +
      od (fun μ ν => pair0 a (Dfw a U μ l₁) (fun x => brk (a • Dfw a U μ (Xv a U A l₂ ν) x) (K μ ν x))) := by
    rw [← od_add]
    unfold od kK1
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [pair0_sum_right]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [pair0_ite, pair0_add_right']
  have hk2 : ∑ κ, pair0 a (Dfw a U κ l₁) (kK2 a U A l₂ K κ) =
      od (fun μ ν => pair0 a (Dfw a U ν l₁) (fun x => brk (Dfw a U μ (Yv a A l₂ ν) x) (K μ ν x))) +
      od (fun μ ν => pair0 a (Dfw a U ν l₁) (fun x => Ad (U μ (x - unit n μ))⁻¹
        (brk (I • A ν (x - unit n μ)) (K μ ν (x - unit n μ))) - brk (I • A ν x) (K μ ν x))) +
      od (fun μ ν => pair0 a (Dfw a U ν l₁) (fun x => Ad (U μ (x - unit n μ))⁻¹
        (brk (Dfw a U μ (Yv a A l₂ ν) (x - unit n μ)) (K μ ν (x - unit n μ))) -
          brk (Dfw a U μ (Yv a A l₂ ν) x) (K μ ν x))) := by
    rw [← od_add, ← od_add]
    unfold od kK2
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [pair0_sum_right]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [pair0_ite, pair0_add_right', pair0_add_right']
  have hsplit : ∑ κ, pair0 a (Dfw a U κ l₁) (fun x => kK1 a U A l₂ K κ x + kK2 a U A l₂ K κ x) =
      ∑ κ, pair0 a (Dfw a U κ l₁) (kK1 a U A l₂ K κ) + ∑ κ, pair0 a (Dfw a U κ l₁) (kK2 a U A l₂ K κ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun κ _ => pair0_add_right' a _ _ _
  rw [hk0, hsplit, hk1, hk2]
  ring

end CoreLean

end
