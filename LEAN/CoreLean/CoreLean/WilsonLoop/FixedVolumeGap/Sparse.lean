module

public import CoreLean.WilsonLoop.FixedVolumeGap.FluxUnique
public import CoreLean.WilsonLoop.FixedVolumeGap.Gibbs
public import CoreLean.WilsonLoop.FixedVolumeGap.SparseBound
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# The sparse event has probability tending to one

[FV] §4 (upstream's `drafts/FINITE_VOLUME_MASS_GAP.tex`, `lem:sparse`, fv:228–235, and the union
bound of fv:239): a plaquette is *marked* when `s(U(∂p)) ≥ δ`; for any `k` distinct plaquettes the
probability that all are marked is at most `e^{-c β_K k}` for large `β_K` (`lem:sparse`, by the
chessboard estimate of [I]).  A union bound over the boxes of a fixed radius and the sets of `k`
plaquettes in them then shows that the probability that some box of radius `R` contains `k`
marks tends to zero as `K → ∞`, once `c β_K k` beats `d log (R / h_K)`: [FV] chooses `k_*` "so
large that `c β_K k_* - 4 log (R/h_K) → ∞`", which a coupling `β_K ≥ a K - C` allows, the number
of sites being `(R/h_K)^4 = (2 L^{m_T + K})^4`.

## Main statements

* `CoreLean.WilsonLoop.exists_torusGibbs_forall_isMarked_le` ([FV] `lem:sparse`): the
  probability that `k` given plaquettes are all marked is at most `e^{-c β k}`.
* `CoreLean.WilsonLoop.torusGibbs_not_isSparse_le`: the union bound, for every lattice.
* `CoreLean.WilsonLoop.exists_tendsto_torusGibbs_not_isSparse`: on the lattices of side
  `2 L^{m_T + K}` and for couplings `β_K ≥ a K - C`, `a > 0`, there is a bound `k` on the marks
  such that, for every radius `R`, the probability that the field is not sparse
  (`TorusField.IsSparse δ R k`) tends to zero.

## Implementation notes

`lem:sparse` is stated for every dimension `d` and every periodic lattice whose sides are even
multiples of `L`, which covers both the rectangles `X_l` and the comparison cubes of [FV] (whose
sides are even multiples of `L h_K` in physical units), and for every large coupling `β ≥ β₀`:
the source's "for sufficiently large `K`" enters only through `β_K`.  We take `c = δ / (2 A M²)`
with `A = max 1 (d.choose 2)` and `M = 2^d`. The maximum covers dimensions zero and one,
where there are no plaquettes.
-/

@[expose] public section

open MeasureTheory Filter Topology Finset

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {d : ℕ} {n : Fin d → ℕ}

namespace TorusSite

variable [∀ i, NeZero (n i)]

/-- **A box of radius `R` has at most `(2R + 1)^d` sites**: a site within `R` of `y` is fixed by
the signed representatives of `x - y`, which lie in `[-R, R]`. -/
theorem card_filter_isWithin_le (R : ℕ) (y : TorusSite n) :
    #{x | IsWithin R x y} ≤ (2 * R + 1) ^ d := by
  classical
  let f : TorusSite n → Fin d → ℤ := fun x i ↦ (x i - y i).valMinAbs
  have hf : Set.InjOn f {x | IsWithin R x y} := fun x _ x' _ h ↦ funext fun i ↦ by
    have := congrArg (fun v : Fin d → ℤ ↦ (v i : ZMod (n i))) h
    simpa [f, ZMod.coe_valMinAbs] using this
  calc #{x | IsWithin R x y}
      ≤ #(Fintype.piFinset fun _ : Fin d ↦ Icc (-R : ℤ) R) := by
        refine card_le_card_of_injOn f (fun x hx ↦ ?_) (by simpa using hf)
        rw [mem_coe, mem_filter] at hx
        rw [mem_coe, Fintype.mem_piFinset]
        intro i
        have h := hx.2 i
        rw [mem_Icc]
        dsimp only [f]
        constructor <;> omega
    _ = (2 * R + 1) ^ d := by
        rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
        congr 1
        omega

/-- **The plaquettes `p_{μν}(x)`, `μ < ν`, based within `R` of `y`.** -/
def plaquettesNear (R : ℕ) (y : TorusSite n) : Finset (Fin d × Fin d × TorusSite n) :=
  {p | p.1 < p.2.1 ∧ IsWithin R p.2.2 y}

theorem mem_plaquettesNear {R : ℕ} {y : TorusSite n} {p : Fin d × Fin d × TorusSite n} :
    p ∈ plaquettesNear R y ↔ p.1 < p.2.1 ∧ IsWithin R p.2.2 y := by
  simp [plaquettesNear]

/-- A box of radius `R` has at most `d² (2R + 1)^d` plaquettes. -/
theorem card_plaquettesNear_le (R : ℕ) (y : TorusSite n) :
    #(plaquettesNear R y) ≤ d * d * (2 * R + 1) ^ d := by
  classical
  calc #(plaquettesNear R y)
      ≤ #((univ : Finset (Fin d)) ×ˢ (univ : Finset (Fin d)) ×ˢ
          ({x | IsWithin R x y} : Finset (TorusSite n))) :=
        card_le_card fun p hp ↦ by simp [(mem_plaquettesNear.1 hp).2]
    _ ≤ d * d * (2 * R + 1) ^ d := by
        rw [card_product, card_product, card_univ, Fintype.card_fin, mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (card_filter_isWithin_le R y))

end TorusSite

namespace TorusField

variable {N : ℕ} {G : GaugeGroup N} [∀ i, NeZero (n i)]

/-- **Off the sparse event, some box contains `k` marked plaquettes**: if the field is not sparse
for the radius `R` and the bound `k`, there are a site `y` and `k` plaquettes based within `R` of
`y`, all marked. -/
theorem exists_forall_isMarked_of_not_isSparse {δ : ℝ} {R k : ℕ} {U : TorusField G n}
    (h : ¬ U.IsSparse δ R k) : ∃ y, ∃ P ⊆ TorusSite.plaquettesNear R y, #P = k ∧
      ∀ p ∈ P, U.IsMarked δ p.1 p.2.1 p.2.2 := by
  classical
  simp only [IsSparse, not_forall, not_lt] at h
  obtain ⟨y, hy⟩ := h
  set Q := (TorusSite.plaquettesNear R y).filter fun p ↦ U.IsMarked δ p.1 p.2.1 p.2.2
  have hQ : {p ∈ U.marks δ | TorusSite.IsWithin R p.2.2 y} = ↑Q := by
    ext p
    simp [Q, TorusSite.mem_plaquettesNear, mem_marks, and_assoc, and_comm, and_left_comm]
  rw [hQ, Set.ncard_coe_finset] at hy
  obtain ⟨P, hPQ, hP⟩ := exists_subset_card_eq hy
  exact ⟨y, P, hPQ.trans (filter_subset _ _), hP, fun p hp ↦ (mem_filter.1 (hPQ hp)).2⟩

end TorusField

variable {N : ℕ} (G : GaugeGroup N) [CompactSpace G.carrier]

/-- **[FV] `lem:sparse`** (fv:228–235): for every threshold `δ > 0` and every `L ≥ 1` there are
`c > 0` and `β₀` such that, for every coupling `β ≥ β₀` and every periodic lattice whose sides are
even multiples of `L`, the probability under the Gibbs measure that `k` given distinct plaquettes
are all marked (`s(U(∂p)) ≥ δ`) is at most `e^{-c β k}`.

[FV]'s proof: group the plaquettes by orientation, by the lower vertex modulo `L` and by the
parity of the cell indices; some group has at least `k / (6 L⁴ 2⁴)` plaquettes in distinct cells
of side `L`, all with the same placement under the reflections.  The fully reflected event costs
at most `e^{-δ β V}` in unnormalised mass (`V` cells), the empty integral is at least
`exp (-C L⁴ V (1 + log β))` (restrict all bonds to balls of radius `β^{-1/2}` about `1`), and the
mixed chessboard inequality of [I] `sec:cluster-averages` gives the bound. Reflection positivity
and this inequality are proved in `FixedVolumeGap/TorusReflection.lean`.

Since `2 j L = 2 (j L) · 1`, the case `L = 1` (every lattice with even sides) implies all the
others, and the parameter `L` only records [FV]'s cells.  That case is not covered by [FV]'s
placement of the residue in the interior of the cells, which needs cells of at least two sites:
for cells of one site the reflections are through planes of sites, under which the Wilson action
is also reflection positive ([WL] `lem:lattice-reflection-positivity`).

We use site reflections and closed unit cells, so the constant is independent of `L`.
In [FV] the simplicity of the group implies `NeZero N` (`GaugeGroup.IsSimple.neZero`).
At `N = 0` the trace vanishes, so even a single plaquette is marked with probability one
at `δ = 1` on the two by two torus. -/
theorem exists_torusGibbs_forall_isMarked_le [NeZero N] {δ : ℝ} (hδ : 0 < δ) (L : ℕ) [NeZero L] :
    ∃ c > 0, ∃ β₀ : ℝ, ∀ β, β₀ ≤ β → ∀ (n : Fin d → ℕ) [∀ μ, NeZero (n μ)],
      (∀ μ, ∃ j, n μ = 2 * j * L) → ∀ P : Finset (Fin d × Fin d × TorusSite n),
        (∀ p ∈ P, p.1 < p.2.1) →
        torusGibbs G n β {U | ∀ p ∈ P, U.IsMarked δ p.1 p.2.1 p.2.2} ≤
          ENNReal.ofReal (Real.exp (-(c * β * #P))) := by
  let B := max 1 (d.choose 2) * 2 ^ d
  have hB : 0 < B := by unfold B; positivity
  let q := δ / 2 ^ d / 2
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨β₀, hβ₀⟩ := eventually_atTop.1
    (eventually_torusGibbs_forall_mem_isMarked_plaqBase_le G d hδ)
  refine ⟨q / B, by positivity, max 0 β₀, fun β hβ n _ hn P hp ↦ ?_⟩
  obtain ⟨hb, hb'⟩ := max_le_iff.mp hβ
  have he : ∀ μ, Even (n μ) := by
    intro μ
    obtain ⟨j, hj⟩ := hn μ
    exact even_iff_two_dvd.mpr ⟨j * L, hj.trans (mul_assoc _ _ _)⟩
  rcases P.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨i, j, hij, t, S, hcard, hS⟩ :=
    TorusSite.exists_card_le_mul_card_of_plaqBase_mem P hne hp
  refine (measure_mono ?_).trans ((hβ₀ β hb' n he hij t S).trans ?_)
  · intro U hU x hx
    exact hU (i, j, TorusSite.plaqBase i j t x) (hS x hx).1
  have hcount : (#P : ℝ) ≤ B * (#S : ℝ) := by
    have hle : d.choose 2 * 2 ^ d ≤ B := Nat.mul_le_mul_right _ (le_max_right _ _)
    exact_mod_cast hcard.trans (Nat.mul_le_mul_right _ hle)
  apply ENNReal.ofReal_le_ofReal
  rw [Real.exp_le_exp, neg_le_neg_iff]
  calc
    _ ≤ q / B * β * (B * (#S : ℝ)) := mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = q * β * #S := by field_simp

variable {G}

/-- **The union bound for the sparse event** ([FV] fv:237–239): if any `k` plaquettes are all
marked with probability at most `e^{-c β k}`, then the probability that some box of radius `R`
contains `k` marked plaquettes is at most `|X| (d² (2R + 1)^d)^k e^{-c β k}`, `|X|` the number of
sites: there are `|X|` boxes, and at most `(d² (2R + 1)^d)^k` sets of `k` plaquettes in each. -/
theorem torusGibbs_not_isSparse_le [∀ i, NeZero (n i)] {δ c β : ℝ}
    (hmark : ∀ P : Finset (Fin d × Fin d × TorusSite n), (∀ p ∈ P, p.1 < p.2.1) →
      torusGibbs G n β {U | ∀ p ∈ P, U.IsMarked δ p.1 p.2.1 p.2.2} ≤
        ENNReal.ofReal (Real.exp (-(c * β * #P)))) (R k : ℕ) :
    torusGibbs G n β {U | ¬ U.IsSparse δ R k} ≤
      ((Fintype.card (TorusSite n) * (d * d * (2 * R + 1) ^ d) ^ k : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal (Real.exp (-(c * β * k))) := by
  classical
  have hsub : {U : TorusField G n | ¬ U.IsSparse δ R k} ⊆
      ⋃ y, ⋃ P ∈ (TorusSite.plaquettesNear R y).powersetCard k,
        {U | ∀ p ∈ P, U.IsMarked δ p.1 p.2.1 p.2.2} := fun U hU ↦ by
    obtain ⟨y, P, hP, hk, hm⟩ := TorusField.exists_forall_isMarked_of_not_isSparse hU
    simp only [Set.mem_iUnion]
    exact ⟨y, P, mem_powersetCard.2 ⟨hP, hk⟩, hm⟩
  refine (measure_mono hsub).trans <| (measure_iUnion_fintype_le _ _).trans ?_
  have hy (y : TorusSite n) : torusGibbs G n β (⋃ P ∈ (TorusSite.plaquettesNear R y).powersetCard k,
      {U | ∀ p ∈ P, U.IsMarked δ p.1 p.2.1 p.2.2}) ≤
      ((d * d * (2 * R + 1) ^ d) ^ k : ℕ) * ENNReal.ofReal (Real.exp (-(c * β * k))) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    calc ∑ P ∈ (TorusSite.plaquettesNear R y).powersetCard k,
          torusGibbs G n β {U | ∀ p ∈ P, U.IsMarked δ p.1 p.2.1 p.2.2}
        ≤ ∑ _P ∈ (TorusSite.plaquettesNear R y).powersetCard k,
            ENNReal.ofReal (Real.exp (-(c * β * k))) := by
          refine sum_le_sum fun P hP ↦ ?_
          obtain ⟨hPy, hPk⟩ := mem_powersetCard.1 hP
          refine (hmark P fun p hp ↦ (TorusSite.mem_plaquettesNear.1 (hPy hp)).1).trans_eq ?_
          rw [hPk]
      _ ≤ ((d * d * (2 * R + 1) ^ d) ^ k : ℕ) * ENNReal.ofReal (Real.exp (-(c * β * k))) := by
          rw [sum_const, card_powersetCard, nsmul_eq_mul]
          gcongr
          exact (Nat.choose_le_pow _ _).trans
            (Nat.pow_le_pow_left (TorusSite.card_plaquettesNear_le R y) k)
  refine (sum_le_sum fun y _ ↦ hy y).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul, Nat.cast_mul]
  ring

/-- **The sparse event has probability tending to one** ([FV] fv:237–239, with `lem:sparse`): on
the lattices `X_K` whose sides are all `2 L^{m_T + K}` (the cube `C_R` in lattice units at the
cutoff `K`, in any dimension `d`) and for couplings growing at least linearly, `β_K ≥ a K - C`
with `a > 0` (the tuning of [W]: `β_K` lies between two positive multiples of `K`, fv:42), there
is a bound `k` on the marks such that, for every radius `R`, the probability that some box of
radius `R` contains `k` marked plaquettes tends to zero.  [FV] chooses `k_*` with
`c β_K k_* - 4 log (R / h_K) → ∞`; here `k` is chosen with `c a k > L^d ≥ d log L`, so that the
union bound `(2 L^{m_T + K})^d (d² (2R + 1)^d)^k e^{-c β_K k}` (`torusGibbs_not_isSparse_le`)
decays geometrically in `K`. -/
theorem exists_tendsto_torusGibbs_not_isSparse [NeZero N] {δ : ℝ} (hδ : 0 < δ) (L mT : ℕ) [NeZero L]
    {n : ℕ → Fin d → ℕ} [∀ K i, NeZero (n K i)] (hn : ∀ K i, n K i = 2 * L ^ (mT + K))
    {β : ℕ → ℝ} {a C : ℝ} (ha : 0 < a) (hβ : ∀ K, a * K - C ≤ β K) :
    ∃ k : ℕ, ∀ R : ℕ, Tendsto (fun K ↦ torusGibbs G (n K) (β K) {U | ¬ U.IsSparse δ R k})
      atTop (𝓝 0) := by
  obtain ⟨c, hc, β₀, hmark⟩ := exists_torusGibbs_forall_isMarked_le G (d := d) hδ L
  obtain ⟨k, hk⟩ := exists_nat_gt ((L : ℝ) ^ d / (c * a))
  have hca : 0 < c * a := mul_pos hc ha
  rw [div_lt_iff₀ hca] at hk
  refine ⟨k, fun R ↦ ?_⟩
  set M : ℕ := (d * d * (2 * R + 1) ^ d) ^ k
  set q : ℝ := (L : ℝ) ^ d * Real.exp (-(c * a * k))
  have hq₀ : 0 ≤ q := by positivity
  have hq : q < 1 := by
    have h₁ := Real.add_one_le_exp (c * a * k)
    simp only [q, Real.exp_neg]
    rw [← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    nlinarith
  set A : ℝ := 2 ^ d * (L : ℝ) ^ (d * mT) * M * Real.exp (c * C * k)
  have hlim : Tendsto (fun K ↦ ENNReal.ofReal (A * q ^ K)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq).const_mul A)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop (max 1 ⌈(β₀ + C) / a⌉₊)] with K hK
  have hK₁ : 1 ≤ mT + K := le_add_left (le_of_max_le_left hK)
  have hββ₀ : β₀ ≤ β K := by
    have h := (Nat.ceil_le.1 (le_of_max_le_right hK))
    rw [div_le_iff₀ ha] at h
    linarith [hβ K]
  have hside (i : Fin d) : ∃ j, n K i = 2 * j * L :=
    ⟨L ^ (mT + K - 1), by rw [hn, mul_assoc, ← pow_succ, Nat.sub_add_cancel hK₁]⟩
  refine (torusGibbs_not_isSparse_le (hmark (β K) hββ₀ (n K) hside) R k).trans ?_
  have hcard : Fintype.card (TorusSite (n K)) = (2 * L ^ (mT + K)) ^ d := by
    simp [TorusSite, Fintype.card_pi, ZMod.card, hn]
  rw [hcard, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hexp : Real.exp (-(c * β K * k)) ≤ Real.exp (c * C * k) * Real.exp (-(c * a * k)) ^ K := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_left (hβ K) (by positivity : (0 : ℝ) ≤ c * k)
    nlinarith
  calc ((((2 * L ^ (mT + K)) ^ d * M : ℕ) : ℝ)) * Real.exp (-(c * β K * k))
      ≤ (((2 * L ^ (mT + K)) ^ d * M : ℕ) : ℝ) *
          (Real.exp (c * C * k) * Real.exp (-(c * a * k)) ^ K) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = A * q ^ K := by
        simp only [A, q]
        push_cast
        ring

end WilsonLoop

end CoreLean
