module

public import CoreLean.StepCubeZeta
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

/-! # `def:step-cubes`: the partition on a circle

The one-dimensional content of `Σ_□ζ_□ = 1` (`eq:cube-partition`): on a circle of length `p = qs`, `q ≥ 2`, with the
`q` corners `c_k = s(k + ½)` of the grid of spacing `s`, `Σ_k ζ₀(rep(t − c_k)/s) = 1`, where `rep` is the
representative in `[−p/2, p/2)` (`zeta0_circle`). Proof: `Σ_{m ∈ ℤ} ζ₀(t/s − ½ − m) = 1` (`zeta0_hasSum`); the integers
`m = nq + k` split by their residue `k` (`Int.divModEquiv`), and for a fixed residue only the representative term is
nonzero, since the other terms are at a distance of at least `q − q/2 ≥ 1 > ⅔` from `0` (`zeta0_fibre`).
On the torus `(ℝ/qsℤ)⁴`, `ζ_□ = Π_ν ζ₀(rep(z_ν − s(k_ν + ½))/s)` for the corners `s(k + ½)`, `k ∈ (ℤ/q)⁴`, and
`Σ_□ζ_□ = Π_ν Σ_k ζ₀(…) = 1` (`cubeZeta_sum`).
* `rep`, `rep_mem`, `coe_rep`, `rep_coe`, `zeta0_fibre`, `fibreEquiv`, `fibreEquiv_apply`, `zeta0_circle`, `cubeZeta`, `cubeZeta_nonneg`,
  `cubeZeta_le_one`, `cubeZeta_sum`, `cubeZeta_sum'`, `cubeZeta_support`. -/

noncomputable section

namespace CoreLean
namespace StepCubes

/-- The representative in `[−p/2, p/2)` of a point of the circle of length `p`. -/
def rep (p : ℝ) [Fact (0 < p)] (z : AddCircle p) : ℝ := (AddCircle.equivIco p (-(p / 2)) z : ℝ)

theorem rep_mem (p : ℝ) [Fact (0 < p)] (z : AddCircle p) : -(p / 2) ≤ rep p z ∧ rep p z < p / 2 := by
  obtain ⟨h1, h2⟩ := (AddCircle.equivIco p (-(p / 2)) z).2
  refine ⟨h1, ?_⟩
  show ((AddCircle.equivIco p (-(p / 2)) z : ℝ)) < p / 2
  linarith only [h2]

theorem coe_rep (p : ℝ) [Fact (0 < p)] (z : AddCircle p) : ((rep p z : ℝ) : AddCircle p) = z :=
  AddCircle.coe_equivIco

/-- The representative of `x` differs from `x` by a multiple of `p`. -/
theorem rep_coe (p : ℝ) [Fact (0 < p)] (x : ℝ) : ∃ n : ℤ, rep p (x : AddCircle p) = x - n * p := by
  have h2 : ((x - rep p (x : AddCircle p) : ℝ) : AddCircle p) = 0 := by
    rw [AddCircle.coe_sub, coe_rep, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff p).1 h2
  exact ⟨n, by rw [zsmul_eq_mul] at hn; linarith only [hn]⟩

/-- **The fibre of a residue**: `Σ_n ζ₀(x/s − qn) = ζ₀(rep(x)/s)` on the circle of length `qs`, `q ≥ 2`. -/
theorem zeta0_fibre {q : ℕ} (hq : 2 ≤ q) {s : ℝ} (hs : 0 < s) [Fact (0 < (q : ℝ) * s)] (x : ℝ) :
    HasSum (fun n : ℤ => zeta0 (x / s - q * n)) (zeta0 (rep ((q : ℝ) * s) (x : AddCircle ((q : ℝ) * s)) / s)) := by
  obtain ⟨n₀, hn₀⟩ := rep_coe ((q : ℝ) * s) x
  have hq0 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have e : zeta0 (rep ((q : ℝ) * s) (x : AddCircle ((q : ℝ) * s)) / s) = zeta0 (x / s - q * n₀) := by
    rw [hn₀]; congr 1; field_simp
  rw [e]
  refine hasSum_single n₀ fun n hn => zeta0_eq_zero ?_
  obtain ⟨hr1, hr2⟩ := rep_mem ((q : ℝ) * s) (x : AddCircle ((q : ℝ) * s))
  have eq : x / s - q * n = rep ((q : ℝ) * s) (x : AddCircle ((q : ℝ) * s)) / s + q * ((n₀ - n : ℤ) : ℝ) := by
    rw [hn₀]; push_cast; field_simp; ring
  rw [eq]
  have hd : (1 : ℝ) ≤ |((n₀ - n : ℤ) : ℝ)| := by
    have : (1 : ℤ) ≤ |n₀ - n| := Int.one_le_abs (sub_ne_zero.2 (Ne.symm hn))
    exact_mod_cast this
  have hrs : |rep ((q : ℝ) * s) (x : AddCircle ((q : ℝ) * s)) / s| ≤ q / 2 := by
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, abs_le]
    constructor <;> nlinarith only [hr1, hr2, hs]
  have hqd : (q : ℝ) ≤ |(q : ℝ) * ((n₀ - n : ℤ) : ℝ)| := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ q)]
    nlinarith only [hd, hq0]
  have htri := abs_sub_abs_le_abs_sub ((q : ℝ) * ((n₀ - n : ℤ) : ℝ))
    (-(rep ((q : ℝ) * s) (x : AddCircle ((q : ℝ) * s)) / s))
  rw [abs_neg, sub_neg_eq_add, add_comm] at htri
  linarith only [htri, hqd, hrs, hq0]

/-- The equivalence `(k, n) ↦ nq + k` of `ℤ/q × ℤ` with `ℤ`. -/
def fibreEquiv (q : ℕ) [NeZero q] : Fin q × ℤ ≃ ℤ :=
  ((Int.divModEquiv q).trans (Equiv.prodComm ℤ (Fin q))).symm

theorem fibreEquiv_apply (q : ℕ) [NeZero q] (k : Fin q) (n : ℤ) :
    fibreEquiv q (k, n) = n * q + ((k : ℕ) : ℤ) := rfl

/-- **`Σ_k ζ₀(rep(t − s(k + ½))/s) = 1`** on the circle of length `qs`, `q ≥ 2`. -/
theorem zeta0_circle {q : ℕ} (hq : 2 ≤ q) {s : ℝ} (hs : 0 < s) [Fact (0 < (q : ℝ) * s)] (t : ℝ) :
    ∑ k : Fin q, zeta0 (rep ((q : ℝ) * s) ((t - s * ((k : ℕ) + 1 / 2) : ℝ) : AddCircle ((q : ℝ) * s)) / s) = 1 := by
  have : NeZero q := ⟨by omega⟩
  -- the sum over `ℤ` in the coordinates `(k, n)`, `m = nq + k`
  have hgE : HasSum (fun p : Fin q × ℤ => zeta0 (t / s - 1 / 2 - ((fibreEquiv q p : ℤ) : ℝ))) 1 :=
    ((fibreEquiv q).hasSum_iff (f := fun m : ℤ => zeta0 (t / s - 1 / 2 - (m : ℝ)))).2 (zeta0_hasSum _)
  have hval : ∀ (k : Fin q) (n : ℤ), zeta0 (t / s - 1 / 2 - ((fibreEquiv q (k, n) : ℤ) : ℝ)) =
      zeta0 ((t - s * ((k : ℕ) + 1 / 2)) / s - q * n) := fun k n => by
    rw [fibreEquiv_apply]
    congr 1
    push_cast
    field_simp
    ring
  have hfib : ∀ k : Fin q, HasSum (fun n : ℤ => zeta0 (t / s - 1 / 2 - ((fibreEquiv q (k, n) : ℤ) : ℝ)))
      (zeta0 (rep ((q : ℝ) * s) ((t - s * ((k : ℕ) + 1 / 2) : ℝ) : AddCircle ((q : ℝ) * s)) / s)) := fun k => by
    rw [show (fun n : ℤ => zeta0 (t / s - 1 / 2 - ((fibreEquiv q (k, n) : ℤ) : ℝ))) =
        fun n : ℤ => zeta0 ((t - s * ((k : ℕ) + 1 / 2)) / s - q * n) from funext fun n => hval k n]
    exact zeta0_fibre hq hs _
  exact (hasSum_fintype _).unique (hgE.prod_fiberwise hfib)

/-- **`ζ_□`** of the cube with the corner index `k`: `Π_ν ζ₀(rep(z_ν − s(k_ν + ½))/s)` (`eq:cube-partition`), on the
torus `(ℝ/pℤ)⁴`. -/
def cubeZeta (p s : ℝ) [Fact (0 < p)] {q : ℕ} (k : Fin 4 → Fin q) (z : Fin 4 → AddCircle p) : ℝ :=
  ∏ ν, zeta0 (rep p (z ν - ((s * ((k ν : ℕ) + 1 / 2) : ℝ) : AddCircle p)) / s)

theorem cubeZeta_nonneg (p s : ℝ) [Fact (0 < p)] {q : ℕ} (k : Fin 4 → Fin q) (z : Fin 4 → AddCircle p) :
    0 ≤ cubeZeta p s k z :=
  Finset.prod_nonneg fun _ _ => zeta0_nonneg _

theorem cubeZeta_le_one (p s : ℝ) [Fact (0 < p)] {q : ℕ} (k : Fin 4 → Fin q) (z : Fin 4 → AddCircle p) :
    cubeZeta p s k z ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => zeta0_nonneg _) fun _ _ => zeta0_le_one _

/-- **`Σ_□ζ_□ = 1`** on the torus of side `qs`, `q ≥ 2`. -/
theorem cubeZeta_sum {q : ℕ} (hq : 2 ≤ q) {s : ℝ} (hs : 0 < s) [Fact (0 < (q : ℝ) * s)]
    (z : Fin 4 → AddCircle ((q : ℝ) * s)) : ∑ k : Fin 4 → Fin q, cubeZeta ((q : ℝ) * s) s k z = 1 := by
  unfold cubeZeta
  rw [← Fintype.prod_sum (fun ν (j : Fin q) =>
    zeta0 (rep ((q : ℝ) * s) (z ν - ((s * ((j : ℕ) + 1 / 2) : ℝ) : AddCircle ((q : ℝ) * s))) / s))]
  refine Finset.prod_eq_one fun ν _ => ?_
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (z ν)
  have e : ∀ j : Fin q, (z ν - ((s * ((j : ℕ) + 1 / 2) : ℝ) : AddCircle ((q : ℝ) * s))) =
      ((t - s * ((j : ℕ) + 1 / 2) : ℝ) : AddCircle ((q : ℝ) * s)) := fun j => by
    rw [AddCircle.coe_sub, ← ht]
  simp only [e]
  exact zeta0_circle hq hs t

/-- `Σ_□ζ_□ = 1` on a torus of side `p = qs`, `q ≥ 2`, stated for the side `p`. -/
theorem cubeZeta_sum' {p : ℝ} [Fact (0 < p)] {q : ℕ} (hq : 2 ≤ q) {s : ℝ} (hs : 0 < s) (hp : p = q * s)
    (z : Fin 4 → AddCircle p) : ∑ k : Fin 4 → Fin q, cubeZeta p s k z = 1 := by
  subst hp
  exact cubeZeta_sum hq hs z

/-- **The support of `ζ_□`**: if `ζ_□(z) ≠ 0`, every coordinate of `z` is within `⅔s` of the corner. -/
theorem cubeZeta_support (p s : ℝ) [Fact (0 < p)] {q : ℕ} (hs : 0 < s) (k : Fin 4 → Fin q)
    (z : Fin 4 → AddCircle p) (h : cubeZeta p s k z ≠ 0) (ν : Fin 4) :
    |rep p (z ν - ((s * ((k ν : ℕ) + 1 / 2) : ℝ) : AddCircle p))| < 2 / 3 * s := by
  by_contra hle
  push Not at hle
  apply h
  refine Finset.prod_eq_zero (Finset.mem_univ ν) (zeta0_eq_zero ?_)
  rw [abs_div, abs_of_pos hs, le_div_iff₀ hs]
  exact hle

end StepCubes
end CoreLean

end
