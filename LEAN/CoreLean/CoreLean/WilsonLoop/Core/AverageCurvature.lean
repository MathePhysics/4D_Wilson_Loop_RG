module

public import CoreLean.WilsonLoop.Core.AveragePlaquettes
public import CoreLean.RelativeAverageReduce
public import CoreLean.SupportContinuation

/-!
# The curvature of the average is a mean of the curvatures of the field

For a gauge field `X` on the lattice `T^{(-1)}` with `L` times as many sites per side as `T^{(0)}`,
this file compares the curvature of the average `M(X)` at a plaquette `p' = p_{μν}(y)` of `T^{(0)}`
with the mean of the curvatures of `X`, transported to `y` along the axial paths, over the `L⁴`
translates of `p'` (Supplement, `Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`,
`lem:average-curvature`): the difference is of the second order in the plaquettes of `X`.

## Main definitions

* `CoreLean.WilsonLoop.meanTransport`: the mean `L⁻⁴ Σ_x Σ_{p ⊂ p'_x} Ad_{X(τ_{p₋})} f(p₋)` of a
  function `f` of the sites, transported to `y₀` along the axial paths `τ_z`.
* `CoreLean.WilsonLoop.meanCurv`: the mean curvature `F̄_X(p')` of `eq:mean-curvature`.

## Main statements

* `CoreLean.WilsonLoop.exists_norm_plaqAvg_sub_meanTransport_le`: for the chart average,
  `‖M(X)(∂p') - 1 - L⁻⁴ Σ_x Σ_p Ad_{X(τ)}(X(∂p) - 1)‖ ≤ 2²⁴ N L⁴ α²` for `α L² ≤ c`.
* `CoreLean.WilsonLoop.exists_norm_curv_blockAverage_sub_meanCurv_le`: `lem:average-curvature`,
  `a² ‖F(M(X))(p') - F̄_X(p')‖ ≤ C L⁴ α²`.

## Implementation notes

* **The proof** is that of the source.  In the gauge `V = X^u`, `u(z) = X(τ_z)`, the field is
  `e^{iA}` on the box `Δ(p')` of the four blocks, the average of the exponentials is linear in `A`
  up to the second order (upstream's `RegularAverages.avgB_lin`), and the linear part telescopes to
  the plaquettes (`lin_cancel`, `stokes_sq`).  The first statement is the matrix form of upstream's
  `RegularAverages.regular_averages_i`, which bounds the norm only; upstream does not expose the
  steps of its proof, so its argument is repeated.  The curvature `π Im` is real
  linear in `X(∂p) - 1` for a unitary `X(∂p)`, so the second statement follows by applying `π Im`.
* **No smallness.**  The source assumes `α ≤ c₂ L⁻²`.  For larger `α` the bound holds by the trivial
  estimates of both terms, with a larger constant, so the hypothesis is dropped.
* The constant depends on `G` and on the radius `r` of the logarithm which defines the average.

## References

* Supplement, `eq:mean-curvature`, `lem:average-curvature`; Core, `prop:regular-averages`(i),
  `def:current`(i).
-/

@[expose] public section

open Matrix NormedSpace

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} {n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open LatticePaths LatticeKappa BlockPaths BlockHolonomies AverageHolo RegularAverages

/-! ### The mean over the translates of a plaquette -/

section Mean

variable [NeZero n] {ι : Type} [Fintype ι]

/-- **The transported mean over the translates of a plaquette**: for a function `f` of the first
corners of the plaquettes in the directions `μ, ν`, the sum over the `L²` plaquettes of the
translate of `p_{μν}(y₀)`, of the side `L`, by `off x`, averaged over `x`, each value being
transported to `y₀` by `Ad_{U(τ_z)}` along the axial path `τ_z` (Supplement,
`eq:mean-curvature`, without the powers of the spacings; `CoreLean.RegularAverages.uG`). -/
def meanTransport (U : Config N n) (y₀ : Site n) (μ ν : Fin 4) (h L : ℕ) (off : ι → Fin 4 → ℤ)
    (f : Site n → Mat) : Mat :=
  (Fintype.card ι : ℂ)⁻¹ • ∑ x, ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L,
    Ad (uG U y₀ h (ofs y₀ (off x) + i • unit n μ + j • unit n ν))
      (f (ofs y₀ (off x) + i • unit n μ + j • unit n ν))

variable {U : Config N n} {y₀ : Site n} {μ ν : Fin 4} {h L : ℕ} {off : ι → Fin 4 → ℤ}
  {f : Site n → Matrix (Fin N) (Fin N) ℂ}

/-- A mean over `ι` of sums over `L²` pairs is at most `L²` times a bound of the terms. -/
theorem norm_card_inv_smul_sum_le {F : ι → ℕ → ℕ → Mat} {b : ℝ} (hb : 0 ≤ b)
    (hF : ∀ x, ∀ i < L, ∀ j < L, ‖F x i j‖ ≤ b) :
    ‖(Fintype.card ι : ℂ)⁻¹ • ∑ x, ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, F x i j‖ ≤
      (L : ℝ) ^ 2 * b := by
  have h₁ : ‖∑ x, ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, F x i j‖ ≤
      (Fintype.card ι : ℝ) * ((L : ℝ) ^ 2 * b) := by
    refine (norm_sum_le_of_le _ fun x _ ↦ norm_sum_le_of_le _ fun i hi ↦
      norm_sum_le_of_le _ fun j hj ↦
        hF x i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj)).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | h0
  · rw [h0, Nat.cast_zero, _root_.inv_zero, zero_mul]
    positivity
  · rwa [inv_mul_le_iff₀ (by exact_mod_cast h0)]

omit [NeZero n] in
/-- **The transported mean is a mean**: `L⁻² meanTransport f` lies within `ω` of a matrix `Z` if
each transported value `Ad_{U(τ_z)} f(z)` at the first corner `z` of a plaquette of a translate
does. -/
theorem norm_inv_sq_smul_meanTransport_sub_le [Nonempty ι] (hL : 0 < L) {Z : Mat} {ω : ℝ}
    (hf : ∀ x, ∀ i < L, ∀ j < L,
      ‖Ad (uG U y₀ h (ofs y₀ (off x) + i • unit n μ + j • unit n ν))
          (f (ofs y₀ (off x) + i • unit n μ + j • unit n ν)) - Z‖ ≤ ω) :
    ‖((L : ℂ) ^ 2)⁻¹ • meanTransport U y₀ μ ν h L off f - Z‖ ≤ ω := by
  have hL0 : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  have hL1 : (L : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.2 hL.ne')
  have hcard : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_pos.ne'
  have e : ((L : ℂ) ^ 2)⁻¹ • meanTransport U y₀ μ ν h L off f - Z =
      ((L : ℂ) ^ 2)⁻¹ • ((Fintype.card ι : ℂ)⁻¹ • ∑ x, ∑ i ∈ Finset.range L,
        ∑ j ∈ Finset.range L, (Ad (uG U y₀ h (ofs y₀ (off x) + i • unit n μ + j • unit n ν))
          (f (ofs y₀ (off x) + i • unit n μ + j • unit n ν)) - Z)) := by
    simp only [meanTransport, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      Finset.card_univ, smul_sub]
    rw [← Nat.cast_smul_eq_nsmul ℂ (Fintype.card _), inv_smul_smul₀ hcard, smul_smul L L Z,
      ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_mul, ← sq, inv_smul_smul₀ hL1]
  have hω : 0 ≤ ω := (norm_nonneg _).trans (hf (Classical.arbitrary ι) 0 hL 0 hL)
  rw [e, norm_smul, norm_inv, norm_pow, Complex.norm_natCast, inv_mul_le_iff₀ hL0]
  exact norm_card_inv_smul_sum_le hω hf

omit [NeZero n] in
/-- The transported mean is linear in the function. -/
theorem meanTransport_smul (c : ℂ) :
    meanTransport U y₀ μ ν h L off (fun z ↦ c • f z) = c • meanTransport U y₀ μ ν h L off f := by
  simp only [meanTransport, Ad_smul, ← Finset.smul_sum]
  exact smul_comm _ _ _

omit [NeZero n] in
/-- The transported mean of the zero function vanishes. -/
@[simp]
theorem meanTransport_zero : meanTransport U y₀ μ ν h L off (fun _ ↦ 0) = 0 := by
  simp [meanTransport, Ad]

/-- The plaquettes of the translates of `p_{μν}(y₀)` have their corners in the box `Δ(p')`. -/
theorem plaqIn_translate (hμν : μ ≠ ν) {m : Fin 4 → ℤ} (hm : AxialReference.InM h m) {i j : ℕ}
    (hi : i < 2 * h + 1) (hj : j < 2 * h + 1) :
    PlaqIn (boxR y₀ (loD h) (hiD h μ ν)) μ ν (ofs y₀ m + i • unit n μ + j • unit n ν) := by
  rw [← ofs_sq y₀ m μ ν i j]
  have hw : ∀ a b : ℤ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → LatticePaths.InBox (loD h) (hiD h μ ν)
      (m + Pi.single μ (i : ℤ) + Pi.single ν (j : ℤ) + Pi.single μ a + Pi.single ν b) :=
    fun _ _ h1 h2 h3 h4 ↦ sq_inD rfl hμν hm hi hj h1 h2 h3 h4
  exact ⟨⟨_, hw 0 0 le_rfl zero_le_one le_rfl zero_le_one, by simp⟩,
    ⟨_, hw 1 0 zero_le_one le_rfl le_rfl zero_le_one, by simp [ofs1]⟩,
    ⟨_, hw 0 1 le_rfl zero_le_one zero_le_one le_rfl, by simp [ofs1]⟩,
    ⟨_, hw 1 1 zero_le_one le_rfl zero_le_one le_rfl, by rw [ofs1, ofs1]⟩⟩

/-- **The trivial bound of the transported mean** by `L²` times a bound of the function on the
plaquettes with corners in `Δ(p')`. -/
theorem norm_meanTransport_le (hU : IsGField G U) (hμν : μ ≠ ν)
    (hoff : ∀ x, AxialReference.InM h (off x)) {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ z, PlaqIn (boxR y₀ (loD h) (hiD h μ ν)) μ ν z → ‖f z‖ ≤ b) :
    ‖meanTransport U y₀ μ ν h (2 * h + 1) off f‖ ≤ ((2 * h + 1 : ℕ) : ℝ) ^ 2 * b := by
  refine norm_card_inv_smul_sum_le hb fun x i hi j hj ↦ ?_
  rw [uG, GaugeGroup.opNorm_Ad (hU.hol_mem _)]
  exact hf _ (plaqIn_translate hμν (hoff x) hi hj)

end Mean

/-! ### The chart average -/

section Chart

variable [NeZero n] {U : Config N n} {y₀ : Site n} {μ ν : Fin 4} {h : ℕ}

/-- **The axial gauge is good on the box of a plaquette**: for a gauge field with plaquettes at most
`β` on the box `Δ(p')`, in the gauge `V = U^u`, `u(z) = U(τ_z)`, `V(b) = e^{iA_b}` with
`‖A_b‖ ≤ 2(8h+2)β` on the bonds of the box (upstream's `gauge_bound`, `good_of_ends`). -/
theorem good_gauge_uG (hU : U.IsGaugeField) (hn : 4 * h + 4 ≤ n) {β : ℝ} (hβ : 0 ≤ β)
    (hP : PlaqBound U (boxR y₀ (loD h) (hiD h μ ν)) β) (hsmall : ((8 * h + 2 : ℕ) : ℝ) * β ≤ 1 / 2)
    (t : Bond n) (v v' : Fin 4 → ℤ) (hv : LatticePaths.InBox (loD h) (hiD h μ ν) v)
    (hv' : LatticePaths.InBox (loD h) (hiD h μ ν) v') (hs : t.site = ofs y₀ v)
    (hp : t.plus = ofs y₀ v') :
    Good (U.gauge (uG U y₀ h)) (Aof (U.gauge (uG U y₀ h))) (2 * (((8 * h + 2 : ℕ) : ℝ) * β)) t :=
  good_of_ends _ hn y₀ μ ν hsmall
    (fun m ρ hm hm' ↦ gauge_bound U hU hn y₀ μ ν hβ hP m ρ hm hm') t hv hv' hs hp

/-- **The plaquettes in the axial gauge are linear in `A` to the first order**:
`‖V(∂p) - 1 - iA(∂p)‖ ≤ (4a)²`, for the plaquettes `p` of the translates of `p'`. -/
theorem norm_plaq_sub_Apath_le {V : Config N n} {A : Bond n → Mat} {a : ℝ} (hμν : μ ≠ ν)
    (gd : ∀ (t : Bond n) (v v' : Fin 4 → ℤ), LatticePaths.InBox (loD h) (hiD h μ ν) v →
      LatticePaths.InBox (loD h) (hiD h μ ν) v' → t.site = ofs y₀ v → t.plus = ofs y₀ v' →
        Good V A a t)
    (ha : 4 * a ≤ 1) {m : Fin 4 → ℤ} (hm : AxialReference.InM h m) {i j : ℕ}
    (hi : i < 2 * h + 1) (hj : j < 2 * h + 1) :
    ‖((plaq V μ ν (ofs y₀ m + i • unit n μ + j • unit n ν) : GLN) : Mat) - 1 -
        Complex.I • Apath A (plaqPath μ ν (ofs y₀ m + i • unit n μ + j • unit n ν))‖ ≤
      (4 * a) ^ 2 := by
  rw [← ofs_sq y₀ m μ ν i j]
  set z := ofs y₀ (m + Pi.single μ (i : ℤ) + Pi.single ν (j : ℤ))
  have hgood : ∀ t ∈ plaqPath μ ν z, Good V A a t :=
    plaq_good gd _ fun _ _ h1 h2 h3 h4 ↦ sq_inD rfl hμν hm hi hj h1 h2 h3 h4
  have hlen : ((plaqPath μ ν z).length : ℝ) = 4 := by simp [plaqPath]
  have hl := hol_lin V A (plaqPath μ ν z) (fun t ht ↦ (hgood t ht).1)
    (fun t ht ↦ (hgood t ht).2) (by rwa [hlen])
  rw [hlen] at hl
  exact hl.1

variable {ι : Type} [Fintype ι] {P : ι → Type} [∀ x, Fintype (P x)]

/-- **The plaquette of the average is linear in `A` to the first order**:
`‖M(V)(∂p') - 1 - iΘ‖ ≤ 4568 (6La)²`, with `Θ` the mean over the translates of `p'` of the sums of
`A(∂p)` over their plaquettes, for a field with `V(b) = e^{iA_b}`, `‖A_b‖ ≤ a`, on the box of `p'`
(the proof of Core, `prop:regular-averages`(i)). -/
theorem norm_plaqAvg_sub_le {r : ℝ} (hch : ChartR G r) {V : Config N n} (hV : IsGField G V)
    {A : Bond n → Mat} (hA : ∀ b, A b.rev = -A b) {a : ℝ} (ha : 0 ≤ a) (hμν : μ ≠ ν)
    (gd : ∀ (t : Bond n) (v v' : Fin 4 → ℤ), LatticePaths.InBox (loD h) (hiD h μ ν) v →
      LatticePaths.InBox (loD h) (hiD h μ ν) v' → t.site = ofs y₀ v → t.plus = ofs y₀ v' →
        Good V A a t)
    (off : ι → Fin 4 → ℤ) (ord : ∀ x, P x → List (Fin 4)) (hι : 0 < Fintype.card ι)
    (hP : ∀ x, 0 < Fintype.card (P x)) (hoff : ∀ x, AxialReference.InM h (off x))
    (hord : ∀ x Γ, (ord x Γ).Perm [0, 1, 2, 3])
    (hs : ((6 * (2 * h + 1) : ℕ) : ℝ) * a ≤ 1 / 512)
    (hsr : 2 * (((6 * (2 * h + 1) : ℕ) : ℝ) * a) ≤ r) :
    ‖((plaqAvg G V y₀ μ ν (2 * h + 1) off ord : GLN) : Mat) - 1 -
        Complex.I • ((Fintype.card ι : ℂ)⁻¹ • ∑ x, ∑ i ∈ Finset.range (2 * h + 1),
          ∑ j ∈ Finset.range (2 * h + 1),
            Apath A (plaqPath μ ν (ofs y₀ (off x) + i • unit n μ + j • unit n ν)))‖ ≤
      4568 * (((6 * (2 * h + 1) : ℕ) : ℝ) * a) ^ 2 := by
  generalize hL : 2 * h + 1 = L at hs hsr ⊢
  set s : ℝ := ((6 * L : ℕ) : ℝ) * a with hsdef
  have hs0 : 0 ≤ s := by positivity
  -- the four coarse bonds of `∂p'`
  have c0 : IsCorner L μ ν 0 := ⟨Or.inl rfl, Or.inl rfl, fun _ _ _ ↦ rfl⟩
  have cμ : IsCorner L μ ν (Pi.single μ (L : ℤ)) := by
    simpa using corner_shift hμν c0 (Or.inl rfl) rfl
  have cν : IsCorner L μ ν (Pi.single ν (L : ℤ)) := by
    simpa using corner_shift hμν c0 (Or.inr rfl) rfl
  have key : ∀ {c : Fin 4 → ℤ}, IsCorner L μ ν c → ∀ {κ : Fin 4}, κ = μ ∨ κ = ν → c κ = 0 →
      ∀ y, y = ofs y₀ c → ∃ Z : Mat, avgB G V y κ L off ord = expU (Complex.I • Z) ∧
        ‖Z - LIN A y κ L off ord‖ ≤ 1042 * s ^ 2 ∧ ‖Z‖ ≤ 5 * s := fun hc _ hκ hcκ y hy ↦ by
    obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := bond_hyps hL hμν gd hc hκ hcκ y hy off ord hoff hord
    exact avgB_lin hch V hV A hA a (6 * L) y _ L off ord hι hP g₁ g₂ g₃ g₄ g₅ ha hs hsr
  obtain ⟨Z₁, e₁, l₁, b₁⟩ := key c0 (Or.inl rfl) rfl y₀ (ofs_zero y₀).symm
  obtain ⟨Z₂, e₂, l₂, b₂⟩ := key cμ (Or.inr rfl) (Pi.single_eq_of_ne hμν.symm _) _ rfl
  obtain ⟨Z₃, e₃, l₃, b₃⟩ := key cν (Or.inl rfl) (Pi.single_eq_of_ne hμν _) _ rfl
  obtain ⟨Z₄, e₄, l₄, b₄⟩ := key c0 (Or.inr rfl) rfl y₀ (ofs_zero y₀).symm
  -- the product of the four exponentials
  have hW : ((plaqAvg G V y₀ μ ν L off ord : GLN) : Mat) =
      ([Complex.I • Z₁, Complex.I • Z₂, -(Complex.I • Z₃), -(Complex.I • Z₄)].map exp).prod := by
    simp only [plaqAvg, e₁, e₂, e₃, e₄, expU_inv, Units.val_mul, expU_val, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
  have hnorms : (([Complex.I • Z₁, Complex.I • Z₂, -(Complex.I • Z₃),
      -(Complex.I • Z₄)]).map norm).sum ≤ 20 * s := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, norm_neg, norm_smul,
      Complex.norm_I, one_mul, add_zero]
    linarith
  have hE := (prod_exp_small _ hnorms (by linarith)).1
  have hsum : ([Complex.I • Z₁, Complex.I • Z₂, -(Complex.I • Z₃), -(Complex.I • Z₄)]).sum =
      Complex.I • (Z₁ + Z₂ - Z₃ - Z₄) := by
    simp only [List.sum_cons, List.sum_nil, add_zero, smul_sub, smul_add]
    abel
  rw [hsum, ← hW] at hE
  -- the linear parts telescope to the plaquettes
  have hΘ : (Fintype.card ι : ℂ)⁻¹ • ∑ x, ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L,
        Apath A (plaqPath μ ν (ofs y₀ (off x) + i • unit n μ + j • unit n ν)) =
      LIN A y₀ μ L off ord + LIN A (ofs y₀ (Pi.single μ (L : ℤ))) ν L off ord -
        LIN A (ofs y₀ (Pi.single ν (L : ℤ))) μ L off ord - LIN A y₀ ν L off ord := by
    rw [lin_cancel, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ congrArg _ ?_
    have shift (κ : Fin 4) : ofs (ofs y₀ (Pi.single κ (L : ℤ))) (off x) =
        ofs y₀ (off x) + (L : ℤ) • unit n κ := by
      rw [ofs_ofs, add_comm (Pi.single κ _) (off x), ofs_add_single]
    rw [shift μ, shift ν]
    exact (stokes_sq A hA μ ν (ofs y₀ (off x)) L).symm
  rw [hΘ]
  set Θ := LIN A y₀ μ L off ord + LIN A (ofs y₀ (Pi.single μ (L : ℤ))) ν L off ord -
    LIN A (ofs y₀ (Pi.single ν (L : ℤ))) μ L off ord - LIN A y₀ ν L off ord with hΘdef
  have hZΘ : ‖Complex.I • (Z₁ + Z₂ - Z₃ - Z₄) - Complex.I • Θ‖ ≤ 4 * (1042 * s ^ 2) := by
    rw [← smul_sub, norm_smul, Complex.norm_I, one_mul, hΘdef]
    have e : Z₁ + Z₂ - Z₃ - Z₄ - (LIN A y₀ μ L off ord +
        LIN A (ofs y₀ (Pi.single μ (L : ℤ))) ν L off ord -
        LIN A (ofs y₀ (Pi.single ν (L : ℤ))) μ L off ord - LIN A y₀ ν L off ord) =
      (Z₁ - LIN A y₀ μ L off ord) + (Z₂ - LIN A (ofs y₀ (Pi.single μ (L : ℤ))) ν L off ord) -
        (Z₃ - LIN A (ofs y₀ (Pi.single ν (L : ℤ))) μ L off ord) -
        (Z₄ - LIN A y₀ ν L off ord) := by abel
    rw [e]
    exact (norm_sub_le_of_le (norm_sub_le_of_le (norm_add_le_of_le l₁ l₂) l₃) l₄).trans_eq
      (by ring)
  calc _ ≤ (20 * s) ^ 2 + 4 * (1042 * s ^ 2) :=
        (norm_sub_le_norm_sub_add_norm_sub _ (Complex.I • (Z₁ + Z₂ - Z₃ - Z₄)) _).trans
          (add_le_add hE hZΘ)
    _ = 4568 * s ^ 2 := by ring

variable (G) in
/-- **The plaquette of the average is a transported mean of the plaquettes** (the matrix form of
Core, `prop:regular-averages`(i), in the proof of Supplement, `lem:average-curvature`): there is
`c > 0`, depending on `G` only, such that for a gauge field `U` whose plaquettes with corners in the
box `Δ(p')` of `p' = p_{μν}(y₀)` are at most `α` with `α L² ≤ c`, `L = 2h+1`,
`‖M(U)(∂p') - 1 - L⁻⁴ Σ_x Σ_{p ⊂ p'_x} Ad_{U(τ_{p₋})}(U(∂p) - 1)‖ ≤ 2²⁴ N L⁴ α²`.  Upstream's
`RegularAverages.regular_averages_i` is the bound which follows for the norm of
`M(U)(∂p') - 1`, with a larger constant.  The argument of that theorem is repeated here and in
`norm_plaqAvg_sub_le` (the smallness, the four coarse bonds, the product of the four exponentials),
since upstream states only the final bound and does not expose these steps. -/
theorem exists_norm_plaqAvg_sub_meanTransport_le (hG : IsClosed G.mats) (hN : 1 ≤ N) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ} [NeZero n] (U : Config N n), IsGField G U →
      ∀ (h : ℕ), 4 * h + 4 ≤ n → ∀ (y₀ : Site n) (μ ν : Fin 4), μ ≠ ν →
      ∀ {ι : Type} [Fintype ι] {P : ι → Type} [∀ x, Fintype (P x)] (off : ι → Fin 4 → ℤ)
        (ord : ∀ x, P x → List (Fin 4)), 0 < Fintype.card ι → (∀ x, 0 < Fintype.card (P x)) →
      (∀ x, AxialReference.InM h (off x)) → (∀ x Γ, (ord x Γ).Perm [0, 1, 2, 3]) →
      ∀ α : ℝ, 0 ≤ α → α * ((2 * h + 1 : ℕ) : ℝ) ^ 2 ≤ c →
      (∀ μ' ν' z, PlaqIn (boxR y₀ (loD h) (hiD h μ ν)) μ' ν' z →
        hs (((plaq U μ' ν' z : GLN) : Mat) - 1) ≤ α) →
      ‖((plaqAvg G U y₀ μ ν (2 * h + 1) off ord : GLN) : Mat) - 1 -
          meanTransport U y₀ μ ν h (2 * h + 1) off fun z ↦ ((plaq U μ ν z : GLN) : Mat) - 1‖ ≤
        2 ^ 24 * N * ((2 * h + 1 : ℕ) : ℝ) ^ 4 * α ^ 2 := by
  obtain ⟨r, hr0, hr1, hch⟩ := GaugeGroup.chart_ii (G := G) hG
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hN)
  refine ⟨min r (1 / 2) / (2 ^ 14 * Real.sqrt N), by positivity, ?_⟩
  intro n _ U hU h hn y₀ μ ν hμν ι _ P _ off ord hι hP hoff hord α hα hαc hplq
  -- the smallness: `q = √N α L² ≤ min(r, 1/2)/2¹⁴`
  set L : ℝ := ((2 * h + 1 : ℕ) : ℝ) with hLdef
  have hLr : L = 2 * h + 1 := by rw [hLdef]; push_cast; ring
  have hL1 : 1 ≤ L := by rw [hLr]; linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
  set q : ℝ := Real.sqrt N * α * L ^ 2 with hq
  have hq0 : 0 ≤ q := by positivity
  have hqc : q ≤ min r (1 / 2) / 2 ^ 14 := by
    rw [hq, mul_assoc]
    refine (mul_le_mul_of_nonneg_left hαc hsN.le).trans_eq ?_
    field_simp
  have hqr : q ≤ r / 2 ^ 14 := hqc.trans (by have := min_le_left r (1 / 2); linarith)
  have hqh : q ≤ 1 / 2 ^ 15 := hqc.trans (by have := min_le_right r (1 / 2); linarith)
  have hq2 : q ^ 2 = N * α ^ 2 * L ^ 4 := by
    rw [hq, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  -- the axial gauge
  set β : ℝ := Real.sqrt N * α with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hPB : PlaqBound U (boxR y₀ (loD h) (hiD h μ ν)) β := fun μ' ν' z _ hz ↦
    (opNorm_le_sqrt_mul_hs _).trans
      (mul_le_mul_of_nonneg_left (hplq μ' ν' z hz) (Real.sqrt_nonneg _))
  set u := uG U y₀ h with hudef
  have hu : ∀ z, u z ∈ G.carrier := fun z ↦ hU.hol_mem _
  set V := U.gauge u with hV
  have hVG : IsGField G V := fun ρ z ↦
    G.carrier.mul_mem (G.carrier.mul_mem (hu z) (hU ρ z)) (G.carrier.inv_mem (hu _))
  set a : ℝ := 2 * (((8 * h + 2 : ℕ) : ℝ) * β) with ha
  have ha0 : 0 ≤ a := by positivity
  have hδ : ((8 * h + 2 : ℕ) : ℝ) * β ≤ 4 * L * β :=
    mul_le_mul_of_nonneg_right (by rw [hLr]; push_cast; linarith) hβ0
  have haL : a * L ≤ 8 * q := by
    calc a * L ≤ 2 * (4 * L * β) * L := by rw [ha]; gcongr
      _ = 8 * q := by rw [hq, hβ]; ring
  have ha8 : a ≤ 8 * q := (le_mul_of_one_le_right ha0 hL1).trans haL
  have gd := good_gauge_uG (μ := μ) (ν := ν) (y₀ := y₀) hU.gauge hn hβ0 hPB (by linarith)
  have hs : ((6 * (2 * h + 1) : ℕ) : ℝ) * a ≤ 48 * q := by
    have e : ((6 * (2 * h + 1) : ℕ) : ℝ) * a = 6 * (a * L) := by rw [hLr]; push_cast; ring
    rw [e]; linarith
  have hs0 : 0 ≤ ((6 * (2 * h + 1) : ℕ) : ℝ) * a := by positivity
  have h₁ := norm_plaqAvg_sub_le (y₀ := y₀) hch hVG (Aof_rev V) ha0 hμν gd off ord hι hP hoff hord
    (by linarith) (by linarith)
  -- the transported plaquettes are those of `V`
  have hUV : plaqAvg G U y₀ μ ν (2 * h + 1) off ord = plaqAvg G V y₀ μ ν (2 * h + 1) off ord := by
    rw [hV, plaqAvg_gauge U u hu y₀ μ ν _ off ord hord, hudef,
      RelativeAverage.uG_base U hn, one_mul, inv_one, mul_one]
  have hAd (z : Site n) : Ad (u z) (((plaq U μ ν z : GLN) : Mat) - 1) =
      ((plaq V μ ν z : GLN) : Mat) - 1 := by
    rw [hV, plaq_gauge]; simp [Ad, Matrix.mul_sub, Matrix.sub_mul]
  have h₂ : ‖Complex.I • ((Fintype.card ι : ℂ)⁻¹ • ∑ x, ∑ i ∈ Finset.range (2 * h + 1),
        ∑ j ∈ Finset.range (2 * h + 1),
          Apath (Aof V) (plaqPath μ ν (ofs y₀ (off x) + i • unit n μ + j • unit n ν))) -
      meanTransport U y₀ μ ν h (2 * h + 1) off (fun z ↦ ((plaq U μ ν z : GLN) : Mat) - 1)‖ ≤
      L ^ 2 * (4 * a) ^ 2 := by
    rw [meanTransport, smul_comm Complex.I, ← smul_sub, Finset.smul_sum]
    simp only [Finset.smul_sum (r := Complex.I), ← Finset.sum_sub_distrib]
    refine norm_card_inv_smul_sum_le (by positivity) fun x i hi j hj ↦ ?_
    rw [← hudef, hAd, norm_sub_rev]
    exact norm_plaq_sub_Apath_le hμν gd (by linarith) (hoff x) hi hj
  rw [hUV]
  calc _ ≤ 4568 * (((6 * (2 * h + 1) : ℕ) : ℝ) * a) ^ 2 + L ^ 2 * (4 * a) ^ 2 :=
        (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ h₂)
    _ ≤ 4568 * (48 * q) ^ 2 + 16 * (8 * q) ^ 2 := by
        rw [show L ^ 2 * (4 * a) ^ 2 = 16 * (a * L) ^ 2 by ring]
        gcongr
    _ ≤ 2 ^ 24 * q ^ 2 := by linarith [sq_nonneg q]
    _ = 2 ^ 24 * N * L ^ 4 * α ^ 2 := by rw [hq2]; ring

end Chart

/-! ### The curvature -/

section Curvature

/-- **`π Im`, as a real linear map**: `Z ↦ π((Z - Z^*)/(2i))`.  For a unitary `W` it maps `W - 1` to
`π Im W` (`piIm_sub_one`), the curvature without the factor `a⁻²` (Core, `def:current`(i)). -/
def piIm (hG : G.LieInput) : Mat →ₗ[ℝ] Mat where
  toFun Z := piProj hG ((1 / (2 * Complex.I) : ℂ) • (Z - Zᴴ))
  map_add' Z Z' := by
    rw [conjTranspose_add, add_sub_add_comm, smul_add, proj_add]
  map_smul' c Z := by
    rw [conjTranspose_smul, star_trivial, ← smul_sub, smul_comm, RingHom.id_apply,
      ← Complex.coe_smul c, proj_smul, Complex.coe_smul]

theorem piIm_apply (hG : G.LieInput) (Z : Mat) :
    piIm hG Z = piProj hG ((1 / (2 * Complex.I) : ℂ) • (Z - Zᴴ)) := rfl

/-- `π Im W` is the value of `piIm` at `W - 1`, for a unitary `W`. -/
theorem piIm_sub_one (hG : G.LieInput) {W : GLN} (hW : (W : Mat) ∈ unitaryGroup (Fin N) ℂ) :
    piIm hG ((W : Mat) - 1) = piProj hG (imW W) := by
  rw [piIm_apply, imW, inv_coe_unitary hW, conjTranspose_sub, conjTranspose_one,
    sub_sub_sub_cancel_right]

/-- `‖π Im Z‖ ≤ √N ‖Z‖` (Core, `lem:norms`(iv)). -/
theorem norm_piIm_le [NeZero N] (hG : G.LieInput) (Z : Mat) :
    ‖piIm hG Z‖ ≤ Real.sqrt N * ‖Z‖ := by
  refine (opNorm_proj_le hG _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  have h₁ : ‖Z - Zᴴ‖ ≤ 2 * ‖Z‖ := by
    refine (norm_sub_le _ _).trans_eq ?_
    rw [l2_opNorm_conjTranspose]
    ring
  have h₂ : ‖(1 / (2 * Complex.I) : ℂ)‖ = 1 / 2 := by simp
  rw [norm_smul, h₂]
  linarith

/-- `π Im` commutes with `Ad_u`, `u ∈ G`. -/
theorem piIm_Ad (hG : G.LieInput) {u : GLN} (hu : u ∈ G.carrier) (Z : Mat) :
    piIm hG (Ad u Z) = Ad u (piIm hG Z) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Subsingleton.elim _ _
  have : NeZero N := ⟨hN.ne'⟩
  have h₁ : (Ad u Z)ᴴ = Ad u Zᴴ := by
    simp only [Ad, inv_coe_unitary (G.unitary u hu), conjTranspose_mul,
      conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [piIm_apply, piIm_apply, h₁, ← Ad_sub, ← Ad_smul,
    proj_Ad_of_mem_lieCStabilizer hG (GaugeGroup.carrier_le_lieCStabilizer hu)]

/-- `π Im` commutes with the transported mean. -/
theorem piIm_meanTransport [NeZero n] {ι : Type} [Fintype ι] (hG : G.LieInput) {U : Config N n}
    (hU : IsGField G U) (y₀ : Site n) (μ ν : Fin 4) (h L : ℕ) (off : ι → Fin 4 → ℤ)
    (f : Site n → Mat) :
    piIm hG (meanTransport U y₀ μ ν h L off f) =
      meanTransport U y₀ μ ν h L off fun z ↦ piIm hG (f z) := by
  rw [meanTransport, map_inv_natCast_smul (piIm hG) ℂ ℂ]
  simp only [map_sum, piIm_Ad hG (hU.hol_mem _), meanTransport, uG]

variable [NeZero n] [CompactSpace G.carrier] {r : ℝ}

/-- **The mean curvature `F̄_X(p')`** (Supplement, `eq:mean-curvature`) of a gauge field `X` of the
lattice with `L n` sites per side at the plaquette `p' = p_{μν}(y)` of the lattice with `n` sites
per side and the spacing `a`: `L⁻⁶ Σ_{x ∈ B(y)} Σ_{p ⊂ p'_x} Ad_{X(τ_{p₋})} F(X)(p)`, with the
curvature `F(X)` at the spacing `a / L`; there are `L⁴` points `x` in the block
(`meanTransport`). -/
def meanCurv (a : ℂ) (hG : G.LieInput) (L : ℕ) [NeZero (L * n)] (X : Config N (L * n)) :
    Form2 N n :=
  fun μ ν y ↦ ((L : ℂ) ^ 2)⁻¹ •
    meanTransport X (scaleSite L y) μ ν (L / 2) L (offP (L / 2)) (curv (a / L) hG X μ ν)

/-- The two curvatures in terms of `π Im`: the powers of the spacings cancel. -/
theorem mul_norm_curv_sub_meanCurv [NeZero N] (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ}
    [NeZero L] (X : GField G (L * n)) (a : ℂ) (y : Site n) (μ ν : Fin 4) :
    ‖a‖ ^ 2 * ‖curv a hG (blockAverage G hr L X).toConfig μ ν y -
        meanCurv a hG L X.toConfig μ ν y‖ ≤
      ‖piIm hG (((plaq (blockAverage G hr L X).toConfig μ ν y : GLN) : Mat) - 1) -
        meanTransport X.toConfig (scaleSite L y) μ ν (L / 2) L (offP (L / 2))
          (fun z ↦ piIm hG (((plaq X.toConfig μ ν z : GLN) : Mat) - 1))‖ := by
  have hu {m : ℕ} [NeZero m] (Y : GField G m) (z : Site m) :
      piIm hG (((plaq Y.toConfig μ ν z : GLN) : Mat) - 1) =
        piProj hG (imW (plaq Y.toConfig μ ν z)) :=
    piIm_sub_one hG (plaq_mem_unitary Y.isGField_toConfig.gauge μ ν z)
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hc : curv (a / L) hG X.toConfig μ ν =
      fun z ↦ ((a / L) ^ 2)⁻¹ • piProj hG (imW (plaq X.toConfig μ ν z)) := rfl
  simp only [hu, meanCurv, hc, meanTransport_smul, smul_smul]
  have e : ((L : ℂ) ^ 2)⁻¹ * ((a / L) ^ 2)⁻¹ = (a ^ 2)⁻¹ := by
    rw [← mul_inv, ← mul_pow, mul_div_cancel₀ _ hL]
  rw [e, curv, ← smul_sub, norm_smul, norm_inv, norm_pow, ← mul_assoc]
  exact mul_le_of_le_one_left (norm_nonneg _) (mul_inv_le_one)

/-- **The curvature of the average** (Supplement, `lem:average-curvature`): there is a constant
`C`, depending on `G` and the radius `r` of the average only, such that for every odd `L`, every
gauge field `X` on the lattice with `L n` sites per side, `2L + 2 ≤ L n`, and every plaquette
`p' = p_{μν}(y)` of the lattice with `n` sites per side, if the plaquettes of `X` with corners in
the box `Δ(p')`, the union of the blocks of the corners of `p'`, are at most `α`, then
`a² ‖F(M(X))(p') - F̄_X(p')‖ ≤ C L⁴ α²`.  The source assumes `α ≤ c₂ L⁻²` as well. -/
theorem exists_norm_curv_blockAverage_sub_meanCurv_le [NeZero N] (hr : G.IsLogRadius r)
    (hG : G.LieInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} [NeZero n] {L : ℕ} [NeZero L], Odd L → 2 * L + 2 ≤ L * n →
      ∀ (X : GField G (L * n)) (a : ℂ) (y : Site n) (μ ν : Fin 4) {α : ℝ}, 0 ≤ α →
      (∀ μ' ν' z, PlaqIn (boxR (scaleSite L y) (loD (L / 2)) (hiD (L / 2) μ ν)) μ' ν' z →
        hs (((plaq X.toConfig μ' ν' z : GLN) : Mat) - 1) ≤ α) →
      ‖a‖ ^ 2 * ‖curv a hG (blockAverage G hr L X).toConfig μ ν y -
          meanCurv a hG L X.toConfig μ ν y‖ ≤ C * (L : ℝ) ^ 4 * α ^ 2 := by
  obtain ⟨c₁, hc₁, H⟩ := exists_norm_plaqAvg_sub_meanTransport_le G G.isClosed_mats
    (NeZero.one_le (n := N))
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  have hr0 := hr.pos
  obtain ⟨c, hcdef⟩ : ∃ c, c = min c₁ (r / (4 * Real.sqrt N)) := ⟨_, rfl⟩
  have hc : 0 < c := hcdef ▸ lt_min hc₁ (by positivity)
  refine ⟨Real.sqrt N * (2 ^ 24 * N) + (2 * Real.sqrt N / c ^ 2 + N / c), by positivity, ?_⟩
  intro n _ L _ hL hn X a y μ ν α hα hP
  obtain ⟨h, rfl⟩ := hL
  have hh : (2 * h + 1) / 2 = h := by omega
  refine (mul_norm_curv_sub_meanCurv hr hG X a y μ ν).trans ?_
  rw [hh]
  rw [hh] at hP
  set y₀ := scaleSite (2 * h + 1) y
  set M := plaq (blockAverage G hr (2 * h + 1) X).toConfig μ ν y with hMdef
  set F : Site ((2 * h + 1) * n) → Mat := fun z ↦ ((plaq X.toConfig μ ν z : GLN) : Mat) - 1
  rcases eq_or_ne μ ν with rfl | hμν
  · simp only [hMdef, plaq_self, Units.val_one, sub_self, map_zero, meanTransport_zero,
      norm_zero]
    positivity
  have hX : IsGField G X.toConfig := X.isGField_toConfig
  have hoff : ∀ x : Pts h, AxialReference.InM h (offP h x) := offP_inM h
  set x : ℝ := α * ((2 * h + 1 : ℕ) : ℝ) ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  suffices hmain : ‖piIm hG ((M : Mat) - 1) -
      meanTransport X.toConfig y₀ μ ν h (2 * h + 1) (offP h) (fun z ↦ piIm hG (F z))‖ ≤
      (Real.sqrt N * (2 ^ 24 * N) + (2 * Real.sqrt N / c ^ 2 + N / c)) * x ^ 2 from
    hmain.trans_eq (by rw [hx]; ring)
  rw [← piIm_meanTransport hG hX]
  rcases le_or_gt x c with hxc | hxc
  · -- small plaquettes: the matrix form
    have hsmall : Real.sqrt N * (4 * ((2 * h + 1 : ℕ) : ℝ) ^ 2 * α) ≤ r := by
      have h₁ : x ≤ r / (4 * Real.sqrt N) := hxc.trans (hcdef ▸ min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h₁
      rw [hx] at h₁
      linarith
    have h₂ := H X.toConfig hX h (by omega) y₀ μ ν hμν (offP h) (ordG h) Fintype.card_pos
      (fun _ ↦ card_ords_pos _) hoff (ordG_perm h) α hα (hxc.trans (hcdef ▸ min_le_left _ _)) hP
    rw [← plaq_blockAverage_eq_plaqAvg hr X hα hsmall y hμν hP] at h₂
    rw [← map_sub]
    refine (norm_piIm_le hG _).trans ((mul_le_mul_of_nonneg_left h₂ hsN.le).trans ?_)
    have h₃ : 0 ≤ (2 * Real.sqrt N / c ^ 2 + N / c) * x ^ 2 := by positivity
    calc _ = Real.sqrt N * (2 ^ 24 * N) * x ^ 2 := by rw [hx]; ring
      _ ≤ _ := by rw [add_mul]; linarith
  · -- large plaquettes: the trivial bounds
    have hM : ‖(M : Mat) - 1‖ ≤ 2 := by
      have hu : (M : Mat) ∈ unitaryGroup (Fin N) ℂ := plaq_mem_unitary
        (GField.isGField_toConfig (blockAverage G hr (2 * h + 1) X)).gauge μ ν y
      refine (norm_sub_le _ _).trans ?_
      have h₁ : ‖(M : Mat)‖ ≤ 1 := (CStarRing.norm_of_mem_unitary hu).le
      have h₂ : ‖(1 : Mat)‖ ≤ 1 := CStarRing.norm_one.le
      linarith
    have hF : ∀ z, PlaqIn (boxR y₀ (loD h) (hiD h μ ν)) μ ν z → ‖F z‖ ≤ Real.sqrt N * α :=
      fun z hz ↦ (opNorm_le_sqrt_mul_hs _).trans
        (mul_le_mul_of_nonneg_left (hP μ ν z hz) (Real.sqrt_nonneg _))
    have h₁ := norm_meanTransport_le hX hμν hoff (by positivity) hF
    have h₂ : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (Nat.cast_nonneg N)
    have h₃ : 1 ≤ x / c := (one_le_div hc).2 hxc.le
    have h₄ : 1 ≤ (x / c) ^ 2 := one_le_pow₀ h₃
    calc _ ≤ Real.sqrt N * 2 + Real.sqrt N * (((2 * h + 1 : ℕ) : ℝ) ^ 2 * (Real.sqrt N * α)) :=
          norm_sub_le_of_le ((norm_piIm_le hG _).trans (mul_le_mul_of_nonneg_left hM hsN.le))
            ((norm_piIm_le hG _).trans (mul_le_mul_of_nonneg_left h₁ hsN.le))
      _ = 2 * Real.sqrt N * 1 + N * x * 1 := by
        rw [hx]
        linear_combination ((2 * h + 1 : ℕ) : ℝ) ^ 2 * α * h₂
      _ ≤ 2 * Real.sqrt N * (x / c) ^ 2 + N * x * (x / c) := by gcongr
      _ = (2 * Real.sqrt N / c ^ 2 + N / c) * x ^ 2 := by ring
      _ ≤ _ := by
        rw [add_mul (Real.sqrt N * (2 ^ 24 * N))]
        exact le_add_of_nonneg_left (by positivity)

end Curvature

end WilsonLoop

end CoreLean
