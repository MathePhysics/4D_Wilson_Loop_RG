module

public import CoreLean.NearStep6
public import CoreLean.NearSumDs
public import CoreLean.RegularAverages
public import CoreLean.CurrentRemainder
public import CoreLean.WilsonLoop.Lattice.TrivialPlaquettes
public import CoreLean.GU1
public import CoreLean.AA2b

@[expose] public section

/-! # `prop:near-pairs`, NP25: the plaquettes of `e^{ia₀𝐗}` to the first order

Proof of `prop:near-pairs`, "The interpolation in `τ`": "`Φ_p(𝐗) ≔ e^{ia₀𝐗}(∂p) − id`, a holomorphic function of the
values of `a₀𝐗` on the four bonds of `p`, whose linear part is `𝐗 ↦ ia₀²(D_id𝐗)(p)` and whose remainder of the second
order is at most `Ca₀²‖𝐗‖_p²` for `a₀‖𝐗‖_p ⩽ 1/32`".

`e^{ia₀𝐗}(∂p) = e^{Y₁}e^{Y₂}e^{−Y₃}e^{−Y₄}` with `Y₁ = ia₀𝐗_μ(x)`, `Y₂ = ia₀𝐗_ν(x + e_μ)`, `Y₃ = ia₀𝐗_μ(x + e_ν)`,
`Y₄ = ia₀𝐗_ν(x)` (`plaq_eq`), so `‖Φ_p(𝐗) − (Y₁ + Y₂ − Y₃ − Y₄)‖ ⩽ (|a₀|Σ_i‖𝐗(b_i)‖)²` for `|a₀|Σ_i‖𝐗(b_i)‖ ⩽ 1`
(`prod_exp_small`): `plaq_move_one_expansion`.
* `plaqLin`, `plaq_move_one_expansion`. -/

open Set
open NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal StepCubes
  SmallFieldBlocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-- The linear part `ia₀(𝐗_μ(x) + 𝐗_ν(x + e_μ) − 𝐗_μ(x + e_ν) − 𝐗_ν(x))` of `e^{ia₀𝐗}(∂p_{μν}(x)) − id`. -/
def plaqLin {m : ℕ} (a : ℂ) (X : Form1 N m) (μ ν : Fin 4) (x : Site m) : Mat :=
  (Complex.I * a) • (X μ x + X ν (x + unit m μ) - X μ (x + unit m ν) - X ν x)

omit [NeZero N] in
/-- **The plaquettes of `e^{ia₀𝐗}` to the first order** (see the module documentation). -/
theorem plaq_move_one_expansion {m : ℕ} [NeZero m] (a : ℂ) (X : Form1 N m) (μ ν : Fin 4) (x : Site m)
    (h1 : ‖a‖ * (‖X μ x‖ + ‖X ν (x + unit m μ)‖ + ‖X μ (x + unit m ν)‖ + ‖X ν x‖) ≤ 1) :
    ‖((plaq (AverageHolo.moveC RelativeAverage.oneC (a • X)) μ ν x : GLN) : Mat) - 1 - plaqLin a X μ ν x‖ ≤
      (‖a‖ * (‖X μ x‖ + ‖X ν (x + unit m μ)‖ + ‖X μ (x + unit m ν)‖ + ‖X ν x‖)) ^ 2 := by
  set Y₁ := (Complex.I * a) • X μ x with hY₁
  set Y₂ := (Complex.I * a) • X ν (x + unit m μ) with hY₂
  set Y₃ := (Complex.I * a) • X μ (x + unit m ν) with hY₃
  set Y₄ := (Complex.I * a) • X ν x with hY₄
  have hb : ∀ κ y, AverageHolo.moveC (RelativeAverage.oneC : Config N m) (a • X) κ y =
      expU ((Complex.I * a) • X κ y) := fun κ y => by
    apply Units.ext
    simp only [AverageHolo.moveC, Pi.smul_apply, expU_val, RelativeAverage.oneC, mul_one, smul_smul]
  have hP : ((plaq (AverageHolo.moveC RelativeAverage.oneC (a • X)) μ ν x : GLN) : Mat) =
      ([Y₁, Y₂, -Y₃, -Y₄].map exp).prod := by
    rw [plaq_eq, hb, hb, hb, hb]
    simp only [Units.val_mul, expU_val, expU_inv_val, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, mul_assoc]
    rfl
  have hnI : ‖Complex.I * a‖ = ‖a‖ := by rw [norm_mul, Complex.norm_I, one_mul]
  have hT : ([Y₁, Y₂, -Y₃, -Y₄].map norm).sum ≤
      ‖a‖ * (‖X μ x‖ + ‖X ν (x + unit m μ)‖ + ‖X μ (x + unit m ν)‖ + ‖X ν x‖) := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, norm_neg, hY₁, hY₂, hY₃, hY₄, norm_smul,
      hnI]
    linarith
  have h := (RegularAverages.prod_exp_small [Y₁, Y₂, -Y₃, -Y₄] hT h1).1
  have hsum : [Y₁, Y₂, -Y₃, -Y₄].sum = plaqLin a X μ ν x := by
    simp only [List.sum_cons, List.sum_nil, add_zero, plaqLin, smul_sub, smul_add, hY₁, hY₂, hY₃, hY₄]
    abel
  rw [hP, ← hsum]
  exact h

omit [NeZero N] in
/-- The linear part is linear. -/
theorem plaqLin_add_smul {m : ℕ} (a : ℂ) (X Y : Form1 N m) (t : ℂ) (μ ν : Fin 4) (x : Site m) :
    plaqLin a (t • X + Y) μ ν x = t • plaqLin a X μ ν x + plaqLin a Y μ ν x := by
  simp only [plaqLin, Pi.add_apply, Pi.smul_apply, smul_add, smul_sub, smul_comm t (Complex.I * a)]
  abel

omit [NeZero N] in
/-- **The linear part by the gradient at `id`**: `𝐗_μ(x) + 𝐗_ν(x + e_μ) − 𝐗_μ(x + e_ν) − 𝐗_ν(x) =
a(D_μ𝐗_ν − D_ν𝐗_μ)(x)`, so `‖plaqLin a 𝐗‖ ⩽ 2|a|²‖∇_id𝐗(x)‖`. -/
theorem norm_plaqLin_le_grad {m : ℕ} [NeZero m] {a : ℂ} (ha : a ≠ 0) (X : Form1 N m) (μ ν : Fin 4)
    (x : Site m) :
    ‖plaqLin a X μ ν x‖ ≤ 2 * ‖a‖ ^ 2 * ‖gradX a (RelativeAverage.oneC : Config N m) x X‖ := by
  set g := gradX a (RelativeAverage.oneC : Config N m) x X with hg
  have hD : ∀ κ ι : Fin 4, a • Dfw a (RelativeAverage.oneC : Config N m) κ (X ι) x =
      X ι (x + unit m κ) - X ι x := fun κ ι => by
    simp only [Dfw, RelativeAverage.oneC, Ad_one, smul_smul, mul_inv_cancel₀ ha, one_smul]
  have e : plaqLin a X μ ν x = (Complex.I * a) • (a • (g (μ, ν) - g (ν, μ))) := by
    rw [hg, gradX_apply, smul_sub, hD μ ν, hD ν μ]
    simp only [plaqLin]
    congr 1
    abel
  have h1 : ‖g (μ, ν)‖ ≤ ‖g‖ := norm_le_pi_norm g (μ, ν)
  have h2 : ‖g (ν, μ)‖ ≤ ‖g‖ := norm_le_pi_norm g (ν, μ)
  rw [e, norm_smul, norm_smul, norm_mul, Complex.norm_I, one_mul]
  calc ‖a‖ * (‖a‖ * ‖g (μ, ν) - g (ν, μ)‖) ≤ ‖a‖ * (‖a‖ * (‖g‖ + ‖g‖)) := by
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add h1 h2)
    _ = 2 * ‖a‖ ^ 2 * ‖g‖ := by ring

omit [NeZero N] in
/-- **The interpolation inequality**: if `P₁ = L + R₁ + E₁` and `Φ = τL + R + E` with `τ ∈ [0, 1]`, then
`|Φ| ⩽ |P₁| + |R₁| + |E₁| + |R| + |E|` (Hilbert–Schmidt norm). -/
theorem interp_hs (P₁ L R₁ E₁ R E Φ : Mat) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (h1 : P₁ = L + R₁ + E₁)
    (hτ : Φ = (τ : ℂ) • L + R + E) : hs Φ ≤ hs P₁ + hs R₁ + hs E₁ + hs R + hs E := by
  have hL : L = P₁ - R₁ - E₁ := by rw [h1]; abel
  have hLn : hs L ≤ hs P₁ + hs R₁ + hs E₁ := by
    rw [hL]
    exact (RegularAverages.hs_sub_le' _ _).trans (by linarith [RegularAverages.hs_sub_le' P₁ R₁])
  have hτL : hs ((τ : ℂ) • L) ≤ hs L := by
    rw [RegularAverages.hs_smul, Complex.norm_real, Real.norm_of_nonneg hτ0]
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) hτ1
  rw [hτ]
  calc hs ((τ : ℂ) • L + R + E) ≤ hs ((τ : ℂ) • L + R) + hs E := hs_add_le _ _
    _ ≤ hs ((τ : ℂ) • L) + hs R + hs E := by linarith [hs_add_le ((τ : ℂ) • L) R]
    _ ≤ _ := by linarith

omit [NeZero N] in
/-- **The interpolation inequality for the operator norm** (as `interp_hs`). -/
theorem interp_norm (P₁ L R₁ E₁ R E Φ : Mat) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (h1 : P₁ = L + R₁ + E₁)
    (hτ : Φ = (τ : ℂ) • L + R + E) : ‖Φ‖ ≤ ‖P₁‖ + ‖R₁‖ + ‖E₁‖ + ‖R‖ + ‖E‖ := by
  have hL : L = P₁ - R₁ - E₁ := by rw [h1]; abel
  have hLn : ‖L‖ ≤ ‖P₁‖ + ‖R₁‖ + ‖E₁‖ := by
    rw [hL]
    exact (norm_sub_le _ _).trans (by linarith [norm_sub_le P₁ R₁])
  have hτL : ‖(τ : ℂ) • L‖ ≤ ‖L‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ0]
    exact mul_le_of_le_one_left (norm_nonneg _) hτ1
  rw [hτ]
  calc ‖(τ : ℂ) • L + R + E‖ ≤ ‖(τ : ℂ) • L + R‖ + ‖E‖ := norm_add_le _ _
    _ ≤ ‖(τ : ℂ) • L‖ + ‖R‖ + ‖E‖ := by linarith [norm_add_le ((τ : ℂ) • L) R]
    _ ≤ _ := by linarith

/-- **The plaquettes of `e^{ia₀𝐡_τ}` by interpolation** (`prop:near-pairs`, "The interpolation in `τ`", the plaquettes):
if `𝐡_τ = τℓ + 𝐫_τ` on the bonds based at the points of `R`, and at those points `a_j‖ℓ‖ ⩽ Λ`, `a_j‖𝐫_τ‖ ⩽ Ρ`,
`a_j²‖∇_id𝐫_τ‖ ⩽ Ρ` (`τ ∈ [0, 1]`), with `4a₀(Λ + Ρ) ⩽ a_j`, then at a plaquette with its corners in `R`
`|e^{ia₀𝐡_τ}(∂p) − id| ⩽ |e^{ia₀𝐡₁}(∂p) − id| + 2(2(a₀/a_j)²Ρ + (4a₀(Λ + Ρ)/a_j)²)`
(`plaq_move_one_expansion` at `τ` and at `1`, `norm_plaqLin_le_grad`, `interp_hs`). -/
theorem interp_plaq_abstract {m : ℕ} [NeZero m] {a₀ aj : ℝ} (ha₀ : 0 < a₀) (haj : 0 < aj)
    (h : ℝ → Form1 N m) (ℓ : Form1 N m) (r : ℝ → Form1 N m) (R : Set (Site m)) {Λ Ρ : ℝ} (hΛ : 0 ≤ Λ) (hΡ : 0 ≤ Ρ)
    (hrep : ∀ τ κ z, z ∈ R → h τ κ z = (τ : ℂ) • ℓ κ z + r τ κ z)
    (hℓ : ∀ z ∈ R, aj * ‖evalX z ℓ‖ ≤ Λ)
    (hr : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → ∀ z ∈ R, aj * ‖evalX z (r τ)‖ ≤ Ρ)
    (hgr : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → ∀ z ∈ R,
      aj ^ 2 * ‖gradX ((a₀ : ℝ) : ℂ) (RelativeAverage.oneC : Config N m) z (r τ)‖ ≤ Ρ)
    (hsmall : 4 * a₀ * (Λ + Ρ) ≤ aj)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (μ ν : Fin 4) (x : Site m) (hp : PlaqIn R μ ν x) :
    hs ((plaq (AverageHolo.moveC RelativeAverage.oneC (((a₀ : ℝ) : ℂ) • h τ)) μ ν x : Mat) - 1) ≤
      hs ((plaq (AverageHolo.moveC RelativeAverage.oneC (((a₀ : ℝ) : ℂ) • h 1)) μ ν x : Mat) - 1) +
        2 * (2 * (a₀ / aj) ^ 2 * Ρ + (4 * a₀ * (Λ + Ρ) / aj) ^ 2) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  set a : ℂ := ((a₀ : ℝ) : ℂ) with hadef
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr ha₀.ne'
  have hna : ‖a‖ = a₀ := by rw [hadef, Complex.norm_real, Real.norm_of_nonneg ha₀.le]
  obtain ⟨hx, hxμ, hxν, hxμν⟩ := hp
  -- the values of `𝐡_t` on the four bonds
  have hval : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ κ z, z ∈ R → ‖h t κ z‖ ≤ (Λ + Ρ) / aj := fun t ht0 ht1 κ z hz => by
    rw [hrep t κ z hz]
    have h1 : ‖ℓ κ z‖ ≤ Λ / aj := by
      rw [le_div_iff₀ haj, mul_comm]
      exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm (evalX z ℓ) κ) haj.le).trans (hℓ z hz)
    have h2 : ‖r t κ z‖ ≤ Ρ / aj := by
      rw [le_div_iff₀ haj, mul_comm]
      exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm (evalX z (r t)) κ) haj.le).trans (hr t ht0 ht1 z hz)
    calc ‖(t : ℂ) • ℓ κ z + r t κ z‖ ≤ ‖(t : ℂ) • ℓ κ z‖ + ‖r t κ z‖ := norm_add_le _ _
      _ ≤ 1 * (Λ / aj) + Ρ / aj := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht0]
          gcongr
      _ = (Λ + Ρ) / aj := by ring
  -- the expansion at `t`
  have hexp : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ‖((plaq (AverageHolo.moveC RelativeAverage.oneC (a • h t)) μ ν x : Mat) - 1) -
        ((t : ℂ) • plaqLin a ℓ μ ν x + plaqLin a (r t) μ ν x)‖ ≤ (4 * a₀ * (Λ + Ρ) / aj) ^ 2 := fun t ht0 ht1 => by
    have hsum : ‖a‖ * (‖h t μ x‖ + ‖h t ν (x + unit m μ)‖ + ‖h t μ (x + unit m ν)‖ + ‖h t ν x‖) ≤
        4 * a₀ * (Λ + Ρ) / aj := by
      rw [hna]
      have := add_le_add (add_le_add (add_le_add (hval t ht0 ht1 μ x hx) (hval t ht0 ht1 ν _ hxμ))
        (hval t ht0 ht1 μ _ hxν)) (hval t ht0 ht1 ν x hx)
      calc a₀ * (‖h t μ x‖ + ‖h t ν (x + unit m μ)‖ + ‖h t μ (x + unit m ν)‖ + ‖h t ν x‖)
          ≤ a₀ * ((Λ + Ρ) / aj + (Λ + Ρ) / aj + (Λ + Ρ) / aj + (Λ + Ρ) / aj) :=
            mul_le_mul_of_nonneg_left this ha₀.le
        _ = 4 * a₀ * (Λ + Ρ) / aj := by ring
    have hle1 : 4 * a₀ * (Λ + Ρ) / aj ≤ 1 := by rw [div_le_one haj]; exact hsmall
    have hE := plaq_move_one_expansion a (h t) μ ν x (hsum.trans hle1)
    have hlin : plaqLin a (h t) μ ν x = (t : ℂ) • plaqLin a ℓ μ ν x + plaqLin a (r t) μ ν x := by
      rw [← plaqLin_add_smul]
      simp only [plaqLin, Pi.add_apply, Pi.smul_apply]
      rw [hrep t μ x hx, hrep t ν _ hxμ, hrep t μ _ hxν, hrep t ν x hx]
    have h0 : 0 ≤ ‖a‖ * (‖h t μ x‖ + ‖h t ν (x + unit m μ)‖ + ‖h t μ (x + unit m ν)‖ + ‖h t ν x‖) := by positivity
    rw [← hlin]
    exact hE.trans (pow_le_pow_left₀ h0 hsum 2)
  -- the linear parts of `𝐫_t`
  have hlr : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ‖plaqLin a (r t) μ ν x‖ ≤ 2 * (a₀ / aj) ^ 2 * Ρ := fun t ht0 ht1 => by
    refine (norm_plaqLin_le_grad ha (r t) μ ν x).trans ?_
    rw [hna]
    have := hgr t ht0 ht1 x hx
    have e : 2 * (a₀ / aj) ^ 2 * Ρ = 2 * a₀ ^ 2 * (Ρ / aj ^ 2) := by field_simp
    rw [e]
    gcongr
    rw [le_div_iff₀ (by positivity), mul_comm]; exact this
  -- the interpolation
  obtain ⟨E₁, hE₁⟩ : ∃ E, E = ((plaq (AverageHolo.moveC RelativeAverage.oneC (a • h 1)) μ ν x : Mat) - 1) -
      (((1 : ℝ) : ℂ) • plaqLin a ℓ μ ν x + plaqLin a (r 1) μ ν x) := ⟨_, rfl⟩
  obtain ⟨Eτ, hEτ⟩ : ∃ E, E = ((plaq (AverageHolo.moveC RelativeAverage.oneC (a • h τ)) μ ν x : Mat) - 1) -
      ((τ : ℂ) • plaqLin a ℓ μ ν x + plaqLin a (r τ) μ ν x) := ⟨_, rfl⟩
  have hint := interp_hs ((plaq (AverageHolo.moveC RelativeAverage.oneC (a • h 1)) μ ν x : Mat) - 1)
    (plaqLin a ℓ μ ν x) (plaqLin a (r 1) μ ν x) E₁ (plaqLin a (r τ) μ ν x) Eτ
    ((plaq (AverageHolo.moveC RelativeAverage.oneC (a • h τ)) μ ν x : Mat) - 1) hτ0 hτ1
    (by rw [hE₁, Complex.ofReal_one, one_smul]; abel) (by rw [hEτ]; abel)
  have b1 := (hs_le_opNorm hN (plaqLin a (r 1) μ ν x)).trans (hlr 1 zero_le_one le_rfl)
  have b2 : hs E₁ ≤ (4 * a₀ * (Λ + Ρ) / aj) ^ 2 := by
    rw [hE₁]; exact (hs_le_opNorm hN _).trans (hexp 1 zero_le_one le_rfl)
  have b3 := (hs_le_opNorm hN (plaqLin a (r τ) μ ν x)).trans (hlr τ hτ0 hτ1)
  have b4 : hs Eτ ≤ (4 * a₀ * (Λ + Ρ) / aj) ^ 2 := by
    rw [hEτ]; exact (hs_le_opNorm hN _).trans (hexp τ hτ0 hτ1)
  linarith only [hint, b1, b2, b3, b4]

omit [NeZero N] in
/-- `e^{iaA}id = e^{ia₀A}` in the two notations. -/
theorem expMul_oneC {m : ℕ} (a : ℂ) (A : Form1 N m) :
    expMul a A (RelativeAverage.oneC : Config N m) = AverageHolo.moveC RelativeAverage.oneC (a • A) := by
  funext μ x
  simp only [expMul, AverageHolo.moveC, Pi.smul_apply, smul_smul]

/-- **The currents of `e^{ia₀𝐡_τ}` by interpolation** (`prop:near-pairs`, "The interpolation in `τ`", the current):
`J(e^{ia₀𝐗}) = D^*D𝐗 + 𝐅(id, 𝐗)` (`current_remainder` at the trivial configuration, whose current vanishes), with
`𝐡_τ = τℓ + 𝐫_τ`, `𝐫_τ ≔ 𝐡_τ − τℓ`; so `a_j³‖J(e^{ia₀𝐡_τ})(b)‖ ⩽ a_j³‖J(e^{ia₀𝐡₁})(b)‖ + 2(Ρ' + a_j³𝐅₀)`, where
`a_j³‖(D^*D𝐫_τ)(b)‖ ⩽ Ρ'` and `𝐅₀ = 512N((M₀ + a₀M₁)M₁ + M₀³)` bounds the remainder by the bounds `M₀`, `M₁` of `𝐡_τ`
and of its differences on the star of `b` (`interp_norm`). -/
theorem interp_current_abstract {m : ℕ} [NeZero m] (hG : G.LieInput) {a₀ aj : ℝ} (ha₀ : 0 < a₀) (haj : 0 < aj)
    (h : ℝ → Form1 N m) (ℓ : Form1 N m) (μ : Fin 4) (x : Site m) {M₀ M₁ Ρ' : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hsm : a₀ * M₀ ≤ 1 / (48 * Real.sqrt N))
    (hlie : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ κ z, h t κ z ∈ G.lieC)
    (hAm : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit m ν} : Finset (Site m)),
      ‖h t ν y‖ ≤ M₀ ∧ ‖h t μ y‖ ≤ M₀ ∧ ‖h t μ (y + unit m ν)‖ ≤ M₀ ∧ ‖h t ν (y + unit m μ)‖ ≤ M₀)
    (hDm : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit m ν} : Finset (Site m)),
      ‖Dfw ((a₀ : ℝ) : ℂ) (RelativeAverage.oneC : Config N m) ν (h t μ) y‖ ≤ M₁ ∧
        ‖Dfw ((a₀ : ℝ) : ℂ) (RelativeAverage.oneC : Config N m) μ (h t ν) y‖ ≤ M₁)
    (hDν : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ ν, ν ≠ μ →
      ‖Dfw ((a₀ : ℝ) : ℂ) (RelativeAverage.oneC : Config N m) ν (h t ν) (x - unit m ν)‖ ≤ M₁)
    (hds : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → aj ^ 3 * ‖Ds2 ((a₀ : ℝ) : ℂ) (RelativeAverage.oneC : Config N m)
      (D1 ((a₀ : ℝ) : ℂ) (RelativeAverage.oneC : Config N m) (h t - (t : ℂ) • ℓ)) μ x‖ ≤ Ρ')
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    aj ^ 3 * ‖current ((a₀ : ℝ) : ℂ) hG (AverageHolo.moveC RelativeAverage.oneC (((a₀ : ℝ) : ℂ) • h τ)) μ x‖ ≤
      aj ^ 3 * ‖current ((a₀ : ℝ) : ℂ) hG (AverageHolo.moveC RelativeAverage.oneC (((a₀ : ℝ) : ℂ) • h 1)) μ x‖ +
        2 * (Ρ' + aj ^ 3 * (512 * N * ((M₀ + a₀ * M₁) * M₁ + M₀ ^ 3))) := by
  set a : ℂ := ((a₀ : ℝ) : ℂ) with hadef
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr ha₀.ne'
  have hna : ‖a‖ = a₀ := by rw [hadef, Complex.norm_real, Real.norm_of_nonneg ha₀.le]
  set U1 : Config N m := RelativeAverage.oneC with hU1
  have hU1c : ∀ κ z, U1 κ z ∈ G.complexified := fun _ _ => G.complexified.one_mem
  have hplaq1 : ∀ ν y, plaq U1 ν μ y = 1 := fun ν y => LevelsBridge.plaq_oneC ν μ y
  have hJ1 : current a hG U1 μ x = 0 := WilsonLoop.current_apply_eq_zero_of_six a hG fun ν _ => ⟨hplaq1 ν x, hplaq1 ν _⟩
  have hAd1 : ∀ Z : Mat, ‖Ad (1 : GLN) Z‖ ≤ 2 * ‖Z‖ := fun Z => by
    rw [Ad_one]; linarith [norm_nonneg Z]
  -- the remainder at `t`
  have hrem : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ‖current a hG (AverageHolo.moveC U1 (a • h t)) μ x - Ds2 a U1 (D1 a U1 (h t)) μ x‖ ≤
        512 * N * ((M₀ + a₀ * M₁) * M₁ + M₀ ^ 3) := fun t ht0 ht1 => by
    have hP : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit m ν} : Finset (Site m)), hs (((plaq U1 ν μ y : GLN) : Mat) - 1) ≤ 0 :=
      fun ν _ y _ => by rw [hplaq1, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
    have h0 : (0 : ℝ) ≤ 1 / (48 * Real.sqrt N) := by positivity
    have R := current_remainder a hG ha U1 hU1c (h t) (hlie t ht0 ht1) μ x hM₀ hM₁ h0 (by rw [hna]; exact hsm)
      hP (hAm t ht0 ht1) (fun ν _ y _ Z => ⟨hAd1 Z, hAd1 Z⟩) (fun ν _ Z => by
        have e : U1.val ⟨x, ν, false⟩ = 1 := by simp [Config.val, hU1, RelativeAverage.oneC]
        rw [e]; exact hAd1 Z)
      (hDm t ht0 ht1) (hDν t ht0 ht1)
    rw [expMul_oneC, hJ1, sub_zero, hna, mul_zero, add_zero] at R
    exact R
  -- the linear parts
  have hlin : ∀ t : ℝ, Ds2 a U1 (D1 a U1 (h t)) μ x =
      (t : ℂ) • Ds2 a U1 (D1 a U1 ℓ) μ x + Ds2 a U1 (D1 a U1 (h t - (t : ℂ) • ℓ)) μ x := fun t => by
    have e : h t = (t : ℂ) • ℓ + (h t - (t : ℂ) • ℓ) := by abel
    have := congrFun (congrArg (dsX a U1 x) e) μ
    rw [map_add, map_smul] at this
    simpa only [dsX_apply, Pi.add_apply, Pi.smul_apply] using this
  -- the interpolation
  obtain ⟨F₁, hF₁⟩ : ∃ F, F = current a hG (AverageHolo.moveC U1 (a • h 1)) μ x - Ds2 a U1 (D1 a U1 (h 1)) μ x :=
    ⟨_, rfl⟩
  obtain ⟨Fτ, hFτ⟩ : ∃ F, F = current a hG (AverageHolo.moveC U1 (a • h τ)) μ x - Ds2 a U1 (D1 a U1 (h τ)) μ x :=
    ⟨_, rfl⟩
  have hint := interp_norm (current a hG (AverageHolo.moveC U1 (a • h 1)) μ x) (Ds2 a U1 (D1 a U1 ℓ) μ x)
    (Ds2 a U1 (D1 a U1 (h 1 - ((1 : ℝ) : ℂ) • ℓ)) μ x) F₁ (Ds2 a U1 (D1 a U1 (h τ - (τ : ℂ) • ℓ)) μ x) Fτ
    (current a hG (AverageHolo.moveC U1 (a • h τ)) μ x) hτ0 hτ1
    (by rw [hF₁, hlin 1]; simp only [Complex.ofReal_one, one_smul]; abel) (by rw [hFτ, hlin τ]; abel)
  have b1 := hds 1 zero_le_one le_rfl
  have b3 := hds τ hτ0 hτ1
  have b2 : ‖F₁‖ ≤ 512 * N * ((M₀ + a₀ * M₁) * M₁ + M₀ ^ 3) := by rw [hF₁]; exact hrem 1 zero_le_one le_rfl
  have b4 : ‖Fτ‖ ≤ 512 * N * ((M₀ + a₀ * M₁) * M₁ + M₀ ^ 3) := by rw [hFτ]; exact hrem τ hτ0 hτ1
  have ha3 : 0 < aj ^ 3 := by positivity
  have hm := mul_le_mul_of_nonneg_left hint ha3.le
  rw [mul_add, mul_add, mul_add, mul_add] at hm
  have c2 := mul_le_mul_of_nonneg_left b2 ha3.le
  have c4 := mul_le_mul_of_nonneg_left b4 ha3.le
  linarith only [hm, c2, c4, b1, b3]

/-- **The fine points of `□^{∼4}` have the scale `j` in `𝖲_j`** (as `sc_near`, on `□^{∼4}`). -/
theorem sc_near4 {hG : G.LieInput} (S : SeqDom) (Q : PairSetting hG S) {n : ℕ} (hn : n + 1 ≤ S.k)
    (k : Fin 4 → Fin (stepQ S n)) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) {j : ℕ} (hj : j ≤ S.k)
    (hjn : j ≤ n + 1) (x : Site (SequenceAverages.N0 S)) (hx : S.ef x ∈ cube4 S n k) :
    (nearT S Q n k j hj).toDomSeq.sc x = j := by
  have h4 := cube4_subset_top S (by omega) k Q.m₁_le hM hx
  have hD := (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)).Ω_anti hjn
  rw [minimalSeq_Ω hn Q.mc_le le_rfl, minimalSeq_Ω hn Q.mc_le hjn] at hD
  have htop := hD h4
  have hmem : ∀ i, x ∈ (nearT S Q n k j hj).toDomSeq.Ω i ↔
      S.ef x ∈ (if i ≤ j then minimalDomain S Q.P.m₁ Q.mc (cube0 S n k) i else ∅) := fun _ => Iff.rfl
  refine le_antisymm ?_ (((nearT S Q n k j hj).toDomSeq.mem_iff x j).1 ((hmem _).2 (by rw [if_pos le_rfl]; exact htop)))
  by_contra hlt
  have h := (hmem _).1 ((nearT S Q n k j hj).toDomSeq.mem_sc x)
  rw [if_neg (by omega)] at h
  exact Set.notMem_empty _ h

/-- **The points near `□^{∼2}`**: for a fine point `y` within `3a₀` of a point of `□^{∼2}`, the centre of its block in
`𝖲_j` lies in `□^{∼3}` and has the scale `j`, and the points within `3a₀` of `y` lie in `□^{∼4}`
(`dist_bc_lt`, `mem_tilde_of_near`, `M a_n ⩾ 27a_j`). -/
theorem near_geom {hG : G.LieInput} (S : SeqDom) (Q : PairSetting hG S) {n : ℕ} (hn : n + 1 ≤ S.k)
    (k : Fin 4 → Fin (stepQ S n)) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) {j : ℕ} (hj : j ≤ S.k)
    (hjn : j ≤ n) (y z : Site (SequenceAverages.N0 S)) (hz : S.ef z ∈ cube2 S n k)
    (hyz : dist (S.ef y) (S.ef z) ≤ 3 * a0 S) :
    S.ef (bc (nearT S Q n k j hj).toDomSeq y) ∈ cube3 S n k ∧
      (∀ w, dist (S.ef w) (S.ef y) ≤ 3 * a0 S → S.ef w ∈ cube4 S n k) ∧
      (nearT S Q n k j hj).toDomSeq.sc (bc (nearT S Q n k j hj).toDomSeq y) = j := by
  have hs : 0 < gridSide S (S.L ^ S.mM) n := gridSide_pos S S.mM n
  have hpE := WalkFamilies.ellT_eq_grid S (by omega : n ≤ S.k)
  have hM0 : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + n)) := by have := S.Lpos; positivity
  obtain ⟨y0, hy0, he⟩ := isScaleCube_stepCube S n k
  have hU2 : IsCubeUnion S (gridSide S (S.L ^ S.mM) n) (cube2 S n k) := by
    unfold cube2; rw [he]
    exact isCubeUnion_tildeIter S (isCubeUnion_scaleCube S (gridSide_pos S S.mM n) y0 hy0) 2
  have e3 : cube3 S n k = tilde S (gridSide S (S.L ^ S.mM) n) (cube2 S n k) :=
    Function.iterate_succ_apply' _ _ _
  have e4 : cube4 S n k = tilde S (gridSide S (S.L ^ S.mM) n) (cube3 S n k) :=
    Function.iterate_succ_apply' _ _ _
  -- the sizes: `a₀ ⩽ a_j ⩽ a_n` and `27a_n ⩽ Ma_n`
  have ha0 := a0_pos S
  have hspj : a0 S ≤ sp S.L S.k j := by
    show eta S.L S.k ≤ (S.L : ℝ) ^ j * eta S.L S.k
    exact le_mul_of_one_le_left (eta_pos (k := S.k) S.Lpos).le (one_le_pow₀ (by exact_mod_cast S.Lpos))
  have hspn : sp S.L S.k j ≤ sp S.L S.k n := sp_mono (S := S) hjn
  have hM27 : (27 : ℝ) ≤ (S.L : ℝ) ^ S.mM := by
    have h1 : 27 ≤ S.L ^ S.mM := by
      have := Nat.pow_le_pow_right S.Lpos (Nat.zero_le Q.mc)
      nlinarith only [hM, this]
    exact_mod_cast h1
  have hspn0 := Lattices.sp_pos (k := S.k) S.Lpos n
  have hgrid : 27 * sp S.L S.k n ≤ gridSide S (S.L ^ S.mM) n := by
    unfold gridSide; push_cast
    exact mul_le_mul_of_nonneg_right hM27 (Lattices.sp_pos S.Lpos n).le
  -- `y` lies in `□^{∼3}`, hence in `□^{∼4}`
  have hy3 : S.ef y ∈ cube3 S n k := by
    rw [e3]; exact mem_tilde_of_near S hs hM0 hpE hU2 hz (by linarith only [hyz, hspj, hspn, hgrid, hspn0])
  have hy4 : S.ef y ∈ cube4 S n k := tildeIter_mono S _ (stepCube S n k) (by norm_num : 3 ≤ 4) hy3
  have hsc := sc_near4 S Q hn k hM hj (by omega) y hy4
  -- the centre of the block of `y`
  have hbc := WalkFamilies.dist_bc_lt (nearT S Q n k j hj) y
  rw [hsc] at hbc
  have hbc' : dist (S.ef (bc (nearT S Q n k j hj).toDomSeq y)) (S.ef y) < sp S.L S.k j := by
    have e : (S.L : ℝ) ^ j * a0 (nearT S Q n k j hj) = sp S.L S.k j := by
      rfl
    rw [← e]; exact hbc
  have hb3 : S.ef (bc (nearT S Q n k j hj).toDomSeq y) ∈ cube3 S n k := by
    rw [e3]
    refine mem_tilde_of_near S hs hM0 hpE hU2 hz ?_
    calc dist (S.ef (bc (nearT S Q n k j hj).toDomSeq y)) (S.ef z)
        ≤ dist (S.ef (bc (nearT S Q n k j hj).toDomSeq y)) (S.ef y) + dist (S.ef y) (S.ef z) := dist_triangle _ _ _
      _ < _ := by linarith only [hbc', hyz, hspj, hspn, hgrid, hspn0]
  refine ⟨hb3, fun w hw => ?_, ?_⟩
  · rw [e4]
    refine mem_tilde_of_near S hs hM0 hpE (cube3_isCubeUnion S n k) hy3 ?_
    linarith only [hw, hspj, hspn, hgrid, hspn0]
  · exact sc_near4 S Q hn k hM hj (by omega) _ (tildeIter_mono S _ (stepCube S n k) (by norm_num : 3 ≤ 4) hb3)

open Classical in
/-- `Π(tB) = tΠB`. -/
theorem nearPi_smul {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {n : ℕ} {k : Fin 4 → Fin (stepQ S n)}
    {j : ℕ} {hj : j ≤ S.k} (c : NearChart S Q n k j hj) (t : ℂ) (B : LBond (nearT S Q n k j hj) → Mat) :
    nearPi c (t • B) = t • nearPi c B := by
  funext cb
  simp only [nearPi, retainedSupportExteriorData, Pi.sub_apply, Pi.smul_apply]
  split_ifs
  · rw [sub_self, sub_self, smul_zero]
  · rw [sub_zero, sub_zero]

/-- **On the bonds of `□^{∼4}`, `e^{ia₀𝓗(B)}` is `e^{ia₀φ(ΠB)}`** (`nearH_eq_inner`). -/
theorem nearE_eq_moveφ {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hR : 22 + 5 * Q.P.R₁ ≤ Q.P.R₂) {n : ℕ} (hn : n + 1 ≤ S.k)
    (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} {hj : j ≤ S.k} (c : NearChart S Q n k j hj)
    (B : LBond (nearT S Q n k j hj) → Mat) (μ : Fin 4) (x : Site (SequenceAverages.N0 S))
    (hx : S.ef x ∈ cube4 S n k) (hx' : S.ef (x + unit _ μ) ∈ cube4 S n k) :
    nearE (S := S) c B μ x =
      AverageHolo.moveC RelativeAverage.oneC (((a0 S : ℝ) : ℂ) • nearφ c (nearPi c B)) μ x := by
  have hone : supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
      (nearOne S Q n k j hj) = RelativeAverage.oneC := supportedConfigValue_baseOne _ _
  have hH := nearH_eq_inner Q hM hR hn k c B μ x hx hx'
  unfold nearE
  rw [hone]
  show expU (Complex.I • (aC S • nearH c B μ x)) * RelativeAverage.oneC μ x =
    expU (Complex.I • (((a0 S : ℝ) : ℂ) • nearφ c (nearPi c B) μ x)) * RelativeAverage.oneC μ x
  rw [hH]

end RetainedSmallField
end CoreLean

end
