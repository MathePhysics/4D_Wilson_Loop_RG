module

public import CoreLean.WilsonLoop.Core.AverageCurvature
public import CoreLean.WilsonLoop.Core.AverageLift
public import CoreLean.WilsonLoop.Core.AverageSquare

/-!
# The curl of an average

For a configuration `V` of `T^{(j)}` with small plaquettes, the curl of the average `Q(V)A` of a
`1`-form is the average of its curl, up to the curvature (Supplement,
`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`, `lem:curl-average`):

`D_{M(V)} Q(V)A = Q^{(2)}(V) D_V A + R A`, `‖(R A)(p')‖ ≤ C ω a⁻¹ sup ‖A‖`,

with `a` the spacing of `T^{(j)}`, `ω` a bound of the plaquettes of `V` in the box of `p'`, and the
supremum over the bonds of this box.

## Main definitions

* `CoreLean.MultiscaleAverages.Q2step`: the average `Q^{(2)}(V)` of a `2`-form
  (`eq:two-form-average`).

## Main statements

* `CoreLean.MultiscaleAverages.D1_one_Qstep_one`: the identity at the trivial configuration.
* `CoreLean.MultiscaleAverages.exists_norm_D1_Qstep_sub_Q2step_le`: **`lem:curl-average`**.

## Implementation notes

* **The paths.** `Q^{(2)}(V)` transports the value at a plaquette `p` along the axial path from the
  centre of the block to the first corner of `p`, as the mean of the curvature
  (`CoreLean.WilsonLoop.meanTransport`, `eq:mean-curvature`) does. The path of the Supplement goes
  through the point `x`; the two transports differ by the holonomy of a closed path in the box, so
  that the difference of the two means is part of the remainder.
* **The proof** is that of the Supplement, with Lipschitz bounds in place of the lemma of Schwarz.
  In the axial gauge of the box, `V` agrees there with a configuration `W` within `C ω` of `1`
  (`exists_axialGauge`), and the transports of `Q^{(2)}` disappear. Both sides are then within
  `C ω sup ‖A‖` of their values at `W = 1`, where they agree by the theorem of Stokes
  (upstream's `RetainedUnit.circ_tstep`).

## References

* Supplement, `lem:curl-average`, `eq:two-form-average`, `eq:curl-average`.
* Core, `prop:relative-average`(ii), (v), (vii), `lem:covariance`(ii), `lem:axial-box`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Matrix
open Finset

noncomputable section

namespace CoreLean

open RelativeAverage BlockPaths LatticePaths AxialReference AverageHolo RegularAverages
  BlockHolonomies RetainedUnit WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The axial gauge on the box of a plaquette -/

section Box

variable {n : ℕ} [NeZero n] {h : ℕ} {y : Site n} {μ ν : Fin 4}

/-- The adjoint action of a matrix near `1` is near the identity. -/
theorem norm_Ad_sub_le_of_norm_sub_one_le (P : Matrix.GeneralLinearGroup (Fin N) ℂ)
    (Z : Matrix (Fin N) (Fin N) ℂ) {a : ℝ} (hP : ‖(P : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ a)
    (ha : a ≤ 1 / 2) : ‖Ad P Z - Z‖ ≤ 4 * a * ‖Z‖ := by
  have ha₀ : 0 ≤ a := (norm_nonneg _).trans hP
  have h₁ := norm_inv_le P (hP.trans_lt (by linarith))
  have h₂ : ‖((P⁻¹ : GLN) : Mat)‖ ≤ 2 := by
    nlinarith [norm_nonneg ((P⁻¹ : GLN) : Mat), hP.trans ha]
  calc _ ≤ 2 * ‖(P : Mat) - 1‖ * ‖Z‖ * ‖((P⁻¹ : GLN) : Mat)‖ := norm_Ad_sub_le P Z
    _ ≤ 2 * a * ‖Z‖ * 2 := by gcongr
    _ = 4 * a * ‖Z‖ := by ring

/-- A site of the box of a plaquette, by its offset. -/
theorem mem_boxR_iff (hn : 4 * h + 4 ≤ n) {z : Site n} :
    z ∈ boxR y (loD h) (hiD h μ ν) ↔ InRp y h μ ν z := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    have := rep_ofs y h (v := v) fun σ ↦ by have := inD_range hv σ; omega
    rw [InRp, this]
    exact hv
  · exact fun hz ↦ ⟨_, hz, (StraightExtension.ofs_rep y h z).symm⟩

/-- **The axial gauge on the box of a plaquette** (Core, `lem:axial-box`): if the plaquettes of `U`
in the box are at most `ω`, then `U^u`, `u(z) = U(τ_z)`, agrees on the bonds of the box with a
configuration within `(8h + 2) √N ω` of `1`. -/
theorem exists_axialGauge (hn : 4 * h + 4 ≤ n) {U : Config N n} (hU : U.IsGaugeField) {ω : ℝ}
    (hω : 0 ≤ ω) (hP : PlaqBoundHS U (boxR y (loD h) (hiD h μ ν)) ω) :
    ∃ W : Config N n, (∀ ρ z, z ∈ boxR y (loD h) (hiD h μ ν) →
        z + unit n ρ ∈ boxR y (loD h) (hiD h μ ν) → U.gauge (uG U y h) ρ z = W ρ z) ∧
      ∀ ρ z, ‖(W ρ z : Mat) - 1‖ ≤ (8 * h + 2 : ℕ) * (Real.sqrt N * ω) := by
  classical
  have hβ : 0 ≤ Real.sqrt N * ω := by positivity
  have hP' : PlaqBound U (boxR y (loD h) (hiD h μ ν)) (Real.sqrt N * ω) := fun _ _ _ _ hz ↦
    (opNorm_le_sqrt_mul_hs _).trans
      (mul_le_mul_of_nonneg_left (hP _ _ _ hz) (Real.sqrt_nonneg _))
  refine ⟨fun ρ z ↦ if z ∈ boxR y (loD h) (hiD h μ ν) ∧ z + unit n ρ ∈ boxR y (loD h) (hiD h μ ν)
    then U.gauge (uG U y h) ρ z else 1, fun ρ z hz hz' ↦ (ite_eq_left ⟨hz, hz'⟩).symm,
    fun ρ z ↦ ?_⟩
  dsimp only
  split_ifs with hz
  · have h₁ := (mem_boxR_iff hn).1 hz.1
    have h₂ : InRp y h μ ν (z + unit n ρ) := (mem_boxR_iff hn).1 hz.2
    rw [InRp, rep_add_unit_R hn h₁] at h₂
    have := gauge_bound U hU hn y μ ν hβ hP' _ ρ h₁ h₂
    rwa [StraightExtension.ofs_rep] at this
  · rw [Units.val_one, sub_self, norm_zero]
    positivity

/-- **The axial gauge on the box of a plaquette, with a form**: if moreover `‖A‖ ≤ M` on the
bonds of a set `S`, there is with `W` a form `B` with `‖B‖ ≤ M` on every bond and `B = Ad_u A` on
`S`. -/
theorem exists_axialGauge_form (hn : 4 * h + 4 ≤ n) {U : Config N n} (hU : U.IsGaugeField)
    {ω M : ℝ} (hω : 0 ≤ ω) (hP : PlaqBoundHS U (boxR y (loD h) (hiD h μ ν)) ω) (hM : 0 ≤ M)
    (S : Fin 4 → Set (Site n)) {A : Form1 N n} (hA : ∀ ρ, ∀ z ∈ S ρ, ‖A ρ z‖ ≤ M) :
    ∃ (W : Config N n) (B : Form1 N n), (∀ ρ z, z ∈ boxR y (loD h) (hiD h μ ν) →
        z + unit n ρ ∈ boxR y (loD h) (hiD h μ ν) → U.gauge (uG U y h) ρ z = W ρ z) ∧
      (∀ ρ z, ‖(W ρ z : Mat) - 1‖ ≤ (8 * h + 2 : ℕ) * (Real.sqrt N * ω)) ∧
      (∀ ρ, ∀ z ∈ S ρ, B ρ z = Ad (uG U y h z) (A ρ z)) ∧ ∀ ρ z, ‖B ρ z‖ ≤ M := by
  classical
  obtain ⟨W, hW, hW₁⟩ := exists_axialGauge hn hU hω hP
  refine ⟨W, fun ρ z ↦ if z ∈ S ρ then Ad (uG U y h z) (A ρ z) else 0, hW, hW₁,
    fun ρ z hz ↦ ite_eq_left hz, fun ρ z ↦ ?_⟩
  dsimp only
  split_ifs with hz
  · rw [uG, SupportCont.opNorm_Ad_unitary (hol_unitary' U hU _)]
    exact hA ρ z hz
  · rwa [norm_zero]

/-- **The smallness of the plaquettes in the axial gauge**: for a small `ω` the bound of
`exists_axialGauge` is at most `c`, and the averages of the block are regular
(`goodAt_of_plaqBoundHS`). The number `c'` depends on `N`, `h` and `c` only. -/
theorem exists_axialGauge_threshold (N h : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ ω, 0 ≤ ω → ω ≤ c' →
      (8 * h + 2 : ℕ) * (Real.sqrt N * ω) ≤ c ∧ 4096 * Real.sqrt N * (2 * h + 1) ^ 2 * ω ≤ 1 := by
  set K : ℝ := (8 * h + 2 : ℕ) * Real.sqrt N with hK
  have hK₀ : 0 ≤ K := by positivity
  refine ⟨min (c / (K + 1)) (1 / (4096 * Real.sqrt N * (2 * h + 1) ^ 2 + 1)), by positivity,
    fun ω hω hωc ↦ ⟨?_, ?_⟩⟩
  · have := (le_div_iff₀ (by positivity)).1 (hωc.trans (min_le_left _ _))
    rw [← mul_assoc, ← hK]
    linarith
  · have := (le_div_iff₀ (by positivity)).1 (hωc.trans (min_le_right _ _))
    linarith

variable {κ : Fin 4} {R : Set (Site n)} {U W : Config N n}
  {u : Site n → Matrix.GeneralLinearGroup (Fin N) ℂ}

/-- **The average in a gauge**: if `U^u = W` on the bonds of a set which contains the two blocks of
the bond `(y, κ)`, then `M(W)(c) = u(c_-) M(U)(c) u(c_+)⁻¹`. -/
theorem avgM_eq_of_gauge (hn : 4 * h + 2 ≤ n)
    (hW : ∀ ρ z, z ∈ R → z + unit n ρ ∈ R → U.gauge u ρ z = W ρ z) (h₀ : RegB y h ⊆ R)
    (h₁ : RegB (cPlus y κ h) h ⊆ R) :
    avgM W y κ h = u y * avgM U y κ h * (u (cPlus y κ h))⁻¹ := by
  rw [← avgM_gauge]
  exact avgM_local hn fun ρ x hx hx' ↦
    (hW ρ x (mem_of_inBox h₀ h₁ hx) (mem_of_inBox h₀ h₁ hx')).symm

/-- **The linear part of the average in a gauge**: if moreover the plaquettes of the gauge field `U`
in the set are at most `ω` with `2^{12} √N L² ω ≤ 1`, and `B = Ad_u A` on its bonds, then
`Q(W)B = Ad_{u(c_-)} Q(U)A` at the bond `(y, κ)`. -/
theorem Qlin_eq_of_gauge (hn : 4 * h + 2 ≤ n) (hU : U.IsGaugeField)
    (hu : ∀ z, (u z : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ) {ω : ℝ}
    (hω : 4096 * Real.sqrt N * (2 * h + 1) ^ 2 * ω ≤ 1) (hP : PlaqBoundHS U R ω)
    (hW : ∀ ρ z, z ∈ R → z + unit n ρ ∈ R → U.gauge u ρ z = W ρ z) (h₀ : RegB y h ⊆ R)
    (h₁ : RegB (cPlus y κ h) h ⊆ R) {A B : Form1 N n}
    (hB : ∀ ρ z, z ∈ R → z + unit n ρ ∈ R → B ρ z = Ad (u z) (A ρ z)) :
    Qlin W y κ h B = Ad (u y) (Qlin U y κ h A) := by
  have hu₁ (z) (X : Mat) : ‖Ad (u z) X‖ ≤ 2 * ‖X‖ := by
    rw [SupportCont.opNorm_Ad_unitary (hu z)]
    linarith [norm_nonneg X]
  rw [← Qlin_gauge u (goodAt_of_plaqBoundHS hU (hP.mono h₀ le_rfl) hω)
    (goodAt_of_plaqBoundHS hU (hP.mono h₁ le_rfl) hω)
    (loopsGood_of_plaqBoundHS hU (hP.mono (Set.union_subset h₀ h₁) le_rfl) (by nlinarith))
    (hu₁ _) (hu₁ _)]
  exact Qlin_congr hn
    (fun ρ x hx ↦ (hW ρ x (mem_of_inBox h₀ h₁ hx.1) (mem_of_inBox h₀ h₁ hx.2)).symm)
    fun ρ x hx ↦ hB ρ x (mem_of_inBox h₀ h₁ hx.1) (mem_of_inBox h₀ h₁ hx.2)

end Box

/-! ### The average of a `2`-form -/

namespace MultiscaleAverages

variable {h m k j : ℕ}

/-- **The average of a `2`-form** (Supplement, `eq:two-form-average`): `(Q^{(2)}(V)F)(p')` is the
mean over the `L^6` pairs of a point `x` of the block and a plaquette `p` of the translate `□_x` of
`p'` of the values `Ad_{V(γ_p)} F(p)`, with `γ_p` the axial path from the centre of the block to the
first corner of `p` (see the implementation notes for the choice of the path). -/
def Q2step (h m k j : ℕ) (V : Config N (nn h m k j)) (F : Form2 N (nn h m k j)) :
    Form2 N (nn h m k (j + 1)) := fun μ ν y ↦
  (((2 * h + 1 : ℕ) : ℂ) ^ 2)⁻¹ •
    meanTransport V (up h m k j y) μ ν h (2 * h + 1) (offP h) (F μ ν)

theorem Q2step_apply (V : Config N (nn h m k j)) (F : Form2 N (nn h m k j)) (μ ν : Fin 4)
    (y : Site (nn h m k (j + 1))) :
    Q2step h m k j V F μ ν y = (((2 * h + 1 : ℕ) : ℂ) ^ 2)⁻¹ •
      meanTransport V (up h m k j y) μ ν h (2 * h + 1) (offP h) (F μ ν) := rfl

/-- The curl at the trivial configuration and the spacing `1` is the circulation. -/
theorem D1_one_one {n : ℕ} [NeZero n] (A : Form1 N n) (μ ν : Fin 4) (z : Site n) :
    D1 1 1 A μ ν z = circ A μ ν z := by
  simp only [D1, Dfw, circ, Pi.one_apply, Ad_one, _root_.inv_one, one_smul]
  abel

/-- The curl at the spacing `a`. -/
theorem D1_eq_inv_smul {n : ℕ} [NeZero n] (a : ℂ) (U : Config N n) (A : Form1 N n) (μ ν : Fin 4)
    (z : Site n) : D1 a U A μ ν z = a⁻¹ • D1 1 U A μ ν z := by
  simp only [D1, Dfw, _root_.inv_one, one_smul, smul_sub]

/-- **The covariance of the curl at one plaquette** (Core, `lem:covariance`(ii)), for a gauge
transformation `u` of the four corners. -/
theorem D1_one_eq_Ad {n : ℕ} [NeZero n] {V W : Config N n} {A B : Form1 N n}
    (u : Site n → Matrix.GeneralLinearGroup (Fin N) ℂ) {μ ν : Fin 4} {z : Site n}
    (hWμ : W μ z = u z * V μ z * (u (z + unit n μ))⁻¹)
    (hWν : W ν z = u z * V ν z * (u (z + unit n ν))⁻¹)
    (hBμ : B μ z = Ad (u z) (A μ z)) (hBν : B ν z = Ad (u z) (A ν z))
    (hBμ' : B μ (z + unit n ν) = Ad (u (z + unit n ν)) (A μ (z + unit n ν)))
    (hBν' : B ν (z + unit n μ) = Ad (u (z + unit n μ)) (A ν (z + unit n μ))) :
    D1 1 W B μ ν z = Ad (u z) (D1 1 V A μ ν z) := by
  simp only [D1, Dfw, _root_.inv_one, one_smul, Ad_sub, hWμ, hWν, hBμ, hBν, hBμ', hBν', ← Ad_mul,
    inv_mul_cancel_right]

/-- **The curl of the average at the trivial configuration** (Supplement, the first step of the
proof of `lem:curl-average`; the theorem of Stokes, upstream's `RetainedUnit.circ_tstep`). -/
theorem D1_one_Qstep_one (hj : j < k) (A : Form1 N (nn h m k j)) (μ ν : Fin 4)
    (y : Site (nn h m k (j + 1))) :
    D1 1 1 (Qstep h m k j 1 A) μ ν y = ((2 * h + 1 : ℕ) : ℂ)⁻¹ • (Fintype.card (Pts h) : ℂ)⁻¹ •
      ∑ x : Pts h, ∑ s ∈ range (2 * h + 1), ∑ t ∈ range (2 * h + 1),
        D1 1 1 A μ ν (ofs (up h m k j y) (offP h x) + s • unit _ μ + t • unit _ ν) := by
  have hL : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have e : Qstep h m k j 1 A = ((2 * h + 1 : ℕ) : ℂ)⁻¹ • tstep h m k j A := by
    funext κ z
    rw [Pi.smul_apply, Pi.smul_apply, tstep, ← Qlin_oneC, Qstep_apply,
      smul_apply, inv_smul_smul₀ hL, oneC_eq_one]
  simp only [D1_one_one]
  rw [e, circ, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
    Pi.smul_apply, ← smul_add, ← smul_sub, ← smul_sub, ← circ, circ_tstep h m k j hj]
  congr 3
  simp [Pts]

/-! ### Near the trivial configuration -/

/-- The curl at a configuration near `1` is near that at `1`. -/
theorem norm_D1_one_sub_le {n : ℕ} [NeZero n] {W : Config N n} {B : Form1 N n} {μ ν : Fin 4}
    {z : Site n} {a M : ℝ} (ha₀ : 0 ≤ a) (ha : a ≤ 1 / 2) (hμ : ‖(W μ z : Mat) - 1‖ ≤ a)
    (hν : ‖(W ν z : Mat) - 1‖ ≤ a) (hB : ‖B ν (z + unit n μ)‖ ≤ M)
    (hB' : ‖B μ (z + unit n ν)‖ ≤ M) : ‖D1 1 W B μ ν z - D1 1 1 B μ ν z‖ ≤ 8 * a * M := by
  have e : D1 1 W B μ ν z - D1 1 1 B μ ν z =
      (Ad (W μ z) (B ν (z + unit n μ)) - B ν (z + unit n μ)) -
        (Ad (W ν z) (B μ (z + unit n ν)) - B μ (z + unit n ν)) := by
    simp only [D1, Dfw, _root_.inv_one, one_smul, Pi.one_apply, Ad_one]
    abel
  rw [e]
  refine (norm_sub_le_of_le ((norm_Ad_sub_le_of_norm_sub_one_le _ _ hμ ha).trans
    (mul_le_mul_of_nonneg_left hB (by positivity)))
    ((norm_Ad_sub_le_of_norm_sub_one_le _ _ hν ha).trans
      (mul_le_mul_of_nonneg_left hB' (by positivity)))).trans_eq ?_
  ring

/-- A matrix near `1` is `e^{iX}` with a small `X`, here with the logarithm `Apos` for `X`; for some
`X` this is `exists_eq_expU_of_norm_sub_one_le`. -/
theorem eq_expU_Apos_and_norm_le {n : ℕ} [NeZero n] {W : Config N n} {ρ : Fin 4} {z : Site n}
    {a : ℝ} (hW : ‖(W ρ z : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ a) (ha : a ≤ 1 / 2) :
    W ρ z = expU (Complex.I • Apos W ρ z) ∧ ‖Apos W ρ z‖ ≤ 2 * a := by
  refine ⟨Units.ext (by rw [expU_val, I_smul_Apos, exp_LogM (hW.trans_lt (by linarith))]), ?_⟩
  rw [Apos, norm_smul, one_div, norm_inv, Complex.norm_I, _root_.inv_one, one_mul]
  exact (norm_LogM_le (hW.trans ha)).trans (by linarith)

/-- **`Q(W) - Q(1)` for a configuration near `1`**: at most `C a sup ‖B‖` if `W` is within `a` of
`1` on every bond (Core, `prop:relative-average`(vii)). -/
theorem exists_norm_Qstep_sub_Qstep_one_le (N h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ}, 4 * h + 4 ≤ nn h m k j →
      ∀ {W : Config N (nn h m k j)} {B : Form1 N (nn h m k j)} {a M : ℝ}, a ≤ c → 0 ≤ M →
      (∀ ρ z, ‖(W ρ z : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ a) → (∀ ρ z, ‖B ρ z‖ ≤ M) →
      ∀ κ y, ‖Qstep h m k j W B κ y - Qstep h m k j 1 B κ y‖ ≤ C * a * M := by
  obtain ⟨c, C, hc, hC, hQ⟩ := exists_norm_Qlin_sub_Qlin_one_le N h
  refine ⟨min (c / 2) (1 / 2), 2 * C, by positivity, by positivity, ?_⟩
  intro m k j hn W B a M hac hM hW hB κ y
  have ha : 0 ≤ a := (norm_nonneg _).trans (hW 0 0)
  have h₁ : 2 * a ≤ c := by linarith [hac.trans (min_le_left _ _)]
  exact (hQ hn W (fun ρ x ↦ Apos W ρ x) B (up h m k j y) κ (δ := 2 * a) (by positivity) h₁ hM
    (fun ρ x _ ↦ eq_expU_Apos_and_norm_le (hW ρ x) (hac.trans (min_le_right _ _)))
    fun ρ x _ ↦ hB ρ x).trans_eq (by ring)

/-- **The curl of the average near the trivial configuration**: for `W` within `a` of `1` on every
bond, `D_{M(W)}Q(W)B - D_1 Q(1)B` is at most `C a sup ‖B‖`. -/
theorem exists_norm_D1_Qstep_sub_le (N h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ}, 4 * h + 4 ≤ nn h m k j →
      ∀ {W : Config N (nn h m k j)} {W' : Config N (nn h m k (j + 1))} {B : Form1 N (nn h m k j)}
        {μ ν : Fin 4} {y : Site (nn h m k (j + 1))} {a M : ℝ}, 0 ≤ a → a ≤ c → 0 ≤ M →
      (∀ ρ z, ‖(W ρ z : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ a) → (∀ ρ z, ‖B ρ z‖ ≤ M) →
      W' μ y = avgM W (up h m k j y) μ h → W' ν y = avgM W (up h m k j y) ν h →
      ‖D1 1 W' (Qstep h m k j W B) μ ν y - D1 1 1 (Qstep h m k j 1 B) μ ν y‖ ≤ C * a * M := by
  obtain ⟨c, C, hc, hC, hQ⟩ := exists_norm_Qstep_sub_Qstep_one_le N h
  have hL := Lr_pos h
  refine ⟨min c (1 / (1024 * Lr h)), 4 * C + 320 * Lr h * (1 + C * c),
    lt_min (by positivity) (by positivity), by positivity, ?_⟩
  intro m k j hn W W' B μ ν y a M ha hac hM hW hB hμ hν
  have hac₁ : a ≤ c := hac.trans (min_le_left _ _)
  have hac₂ : 1024 * Lr h * a ≤ 1 := by
    have := hac.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have hL1 : (1 : ℝ) ≤ Lr h := by exact_mod_cast (by omega : 1 ≤ 2 * h + 1)
  have ha₂ : a ≤ 1 / 1024 := by nlinarith
  -- the averages of `B`
  have hq := hQ hn hac₁ hM hW hB
  have hq₁ (κ : Fin 4) (z : Site (nn h m k (j + 1))) :
      ‖Qstep h m k j W B κ z‖ ≤ (1 + C * c) * M := by
    calc _ ≤ ‖Qstep h m k j 1 B κ z‖ + ‖Qstep h m k j W B κ z - Qstep h m k j 1 B κ z‖ :=
          norm_le_norm_add_norm_sub' _ _
      _ ≤ M + C * c * M := by
          refine add_le_add (norm_Qstep_one_apply_le hB κ z) ((hq κ z).trans ?_)
          gcongr
      _ = _ := by ring
  -- the averages of `W`
  have hM' (κ : Fin 4) :
      ‖(avgM W (up h m k j y) κ h : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 40 * (Lr h * a) :=
    (norm_avgM_sub_one_le _ κ hW hac₂).2
  have h₁ : ‖D1 1 W' (Qstep h m k j W B) μ ν y - D1 1 1 (Qstep h m k j W B) μ ν y‖ ≤
      8 * (40 * (Lr h * a)) * ((1 + C * c) * M) :=
    norm_D1_one_sub_le (by positivity) (by linarith) (hμ ▸ hM' μ) (hν ▸ hM' ν) (hq₁ _ _) (hq₁ _ _)
  have h₂ : ‖D1 1 1 (Qstep h m k j W B) μ ν y - D1 1 1 (Qstep h m k j 1 B) μ ν y‖ ≤
      4 * (C * a * M) := by
    have e : D1 1 1 (Qstep h m k j W B) μ ν y - D1 1 1 (Qstep h m k j 1 B) μ ν y =
        (Qstep h m k j W B μ y - Qstep h m k j 1 B μ y) +
          (Qstep h m k j W B ν (y + unit _ μ) - Qstep h m k j 1 B ν (y + unit _ μ)) -
          (Qstep h m k j W B μ (y + unit _ ν) - Qstep h m k j 1 B μ (y + unit _ ν)) -
          (Qstep h m k j W B ν y - Qstep h m k j 1 B ν y) := by
      simp only [D1_one_one, circ]
      abel
    rw [e]
    refine (norm_sub_le_of_le (norm_sub_le_of_le (norm_add_le_of_le (hq _ _) (hq _ _)) (hq _ _))
      (hq _ _)).trans_eq ?_
    ring
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  ring

/-! ### The curl of an average -/

/-- **The reduction to the axial gauge** (Supplement, the second step of the proof of
`lem:curl-average`): if the plaquettes of `V` in the box of `p' = p_{μν}(y)` are at most `ω`, with
`2^{12} √N L² ω ≤ 1`, and `‖A‖ ≤ M` on the bonds of the box, there are a configuration `W` within
`(8h + 2) √N ω` of `1` and a form `B` with `‖B‖ ≤ M` for which both sides of `eq:curl-average`, at
the spacing `1`, are those of `V` and `A`, and the transports of the mean are trivial. -/
theorem exists_curl_eq_axialGauge (hj : j < k) (hn : 4 * h + 4 ≤ nn h m k j)
    {V : Config N (nn h m k j)} (hV : V.IsGaugeField) {V' : Config N (nn h m k (j + 1))}
    {A : Form1 N (nn h m k j)} {μ ν : Fin 4} {y : Site (nn h m k (j + 1))} {ω M : ℝ} (hμν : μ ≠ ν)
    (hω : 0 ≤ ω) (hωc : 4096 * Real.sqrt N * (2 * h + 1) ^ 2 * ω ≤ 1) (hM : 0 ≤ M)
    (hP : PlaqBoundHS V (boxR (up h m k j y) (loD h) (hiD h μ ν)) ω)
    (hμ : V' μ y = avgM V (up h m k j y) μ h) (hν : V' ν y = avgM V (up h m k j y) ν h)
    (hA : ∀ ρ z, z ∈ boxR (up h m k j y) (loD h) (hiD h μ ν) →
      z + unit _ ρ ∈ boxR (up h m k j y) (loD h) (hiD h μ ν) → ‖A ρ z‖ ≤ M) :
    ∃ (W : Config N (nn h m k j)) (W' : Config N (nn h m k (j + 1))) (B : Form1 N (nn h m k j)),
      (∀ ρ z, ‖(W ρ z : Mat) - 1‖ ≤ (8 * h + 2 : ℕ) * (Real.sqrt N * ω)) ∧
      (∀ ρ z, ‖B ρ z‖ ≤ M) ∧ W' μ y = avgM W (up h m k j y) μ h ∧
      W' ν y = avgM W (up h m k j y) ν h ∧
      D1 1 V' (Qstep h m k j V A) μ ν y = D1 1 W' (Qstep h m k j W B) μ ν y ∧
      meanTransport V (up h m k j y) μ ν h (2 * h + 1) (offP h) (D1 1 V A μ ν) =
        (Fintype.card (Pts h) : ℂ)⁻¹ • ∑ x : Pts h, ∑ s ∈ range (2 * h + 1),
          ∑ t ∈ range (2 * h + 1),
            D1 1 W B μ ν (ofs (up h m k j y) (offP h x) + s • unit _ μ + t • unit _ ν) := by
  set R := boxR (up h m k j y) (loD h) (hiD h μ ν)
  set u := uG V (up h m k j y) h
  obtain ⟨W, B, hW, hW₁, hB', hB₁⟩ := exists_axialGauge_form hn hV hω hP hM
    (fun ρ ↦ {z | z ∈ R ∧ z + unit _ ρ ∈ R}) fun ρ z hz ↦ hA ρ z hz.1 hz.2
  have hu (z) : (u z : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := hol_unitary' V hV _
  have hB {ρ z} (hz : z ∈ R) (hz' : z + unit _ ρ ∈ R) : B ρ z = Ad (u z) (A ρ z) :=
    hB' ρ z ⟨hz, hz'⟩
  -- the bonds of `T^{(j+1)}` whose two blocks lie in the box
  have hQ (κ z) (h₀ : RegB (up h m k j z) h ⊆ R) (h₁ : RegB (up h m k j (z + unit _ κ)) h ⊆ R) :
      Qstep h m k j W B κ z = Ad (u (up h m k j z)) (Qstep h m k j V A κ z) :=
    Qlin_eq_of_gauge (by omega) hV hu hωc hP hW h₀ (cPlus_up hj z κ ▸ h₁) fun _ _ ↦ hB
  have hM₁ (κ z) (h₀ : RegB (up h m k j z) h ⊆ R) (h₁ : RegB (up h m k j (z + unit _ κ)) h ⊆ R) :
      avgM W (up h m k j z) κ h = u (up h m k j z) * avgM V (up h m k j z) κ h *
        (u (up h m k j (z + unit _ κ)))⁻¹ := by
    rw [← cPlus_up hj] at h₁ ⊢
    exact avgM_eq_of_gauge (by omega) hW h₀ h₁
  -- the corners of `p'`
  obtain ⟨hR₀, hRμ, hRν, hRμν⟩ := regB_corners_subset_boxR hj hμν y
  have hu₀ : u (up h m k j y) = 1 := uG_base V hn _
  refine ⟨W, fun κ z ↦ avgM W (up h m k j z) κ h, B, hW₁, hB₁, rfl, rfl, ?_, ?_⟩
  · rw [D1_one_eq_Ad (V := V') (A := Qstep h m k j V A) (fun z ↦ u (up h m k j z))
      ((hM₁ μ y hR₀ hRμ).trans (by rw [hμ])) ((hM₁ ν y hR₀ hRν).trans (by rw [hν]))
      (hQ μ y hR₀ hRμ) (hQ ν y hR₀ hRν)
      (hQ μ _ hRν (by rwa [add_right_comm])) (hQ ν _ hRμ hRμν), hu₀, Ad_one]
  · rw [meanTransport]
    congr 1
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun s hs ↦ sum_congr rfl fun t ht ↦ ?_
    obtain ⟨h₁, h₂, h₃, h₄⟩ := plaqIn_translate (y₀ := up h m k j y) hμν (offP_inM h x)
      (mem_range.1 hs) (mem_range.1 ht)
    exact (D1_one_eq_Ad u (hW _ _ h₁ h₂).symm (hW _ _ h₁ h₃).symm (hB h₁ h₂) (hB h₁ h₃)
      (hB h₃ (by rwa [add_right_comm])) (hB h₂ h₄)).symm

/-- **The curl of an average** (Supplement, `lem:curl-average`, `eq:curl-average`). There are
numbers `c > 0` and `C`, which depend on `N` and `L = 2h + 1` only, with the following property. Let
`V` be a gauge field of `T^{(j)}`, of the spacing `a`, whose plaquettes in the box of the plaquette
`p' = p_{μν}(y)` of `T^{(j+1)}` are at most `ω ≤ c`, and let `V'` be equal to the average `M(V)` on
the two bonds of `p'` at `y`. If `‖A‖ ≤ M` on the bonds of the box, then `‖(D_{V'}Q(V)A)(p') -
(Q^{(2)}(V)D_V A)(p')‖ ≤ C ω |a|⁻¹ M`. -/
theorem exists_norm_D1_Qstep_sub_Q2step_le (N h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ}, j < k → 4 * h + 4 ≤ nn h m k j →
      ∀ {V : Config N (nn h m k j)}, V.IsGaugeField → ∀ {V' : Config N (nn h m k (j + 1))}
        {A : Form1 N (nn h m k j)} {μ ν : Fin 4} {y : Site (nn h m k (j + 1))} (a : ℂ) {ω M : ℝ},
      μ ≠ ν → 0 ≤ ω → ω ≤ c → 0 ≤ M →
      PlaqBoundHS V (boxR (up h m k j y) (loD h) (hiD h μ ν)) ω →
      V' μ y = avgM V (up h m k j y) μ h → V' ν y = avgM V (up h m k j y) ν h →
      (∀ ρ z, z ∈ boxR (up h m k j y) (loD h) (hiD h μ ν) →
        z + unit _ ρ ∈ boxR (up h m k j y) (loD h) (hiD h μ ν) → ‖A ρ z‖ ≤ M) →
      ‖D1 (a * (2 * h + 1 : ℕ)) V' (Qstep h m k j V A) μ ν y -
          Q2step h m k j V (D1 a V A) μ ν y‖ ≤ C * ω * ‖a‖⁻¹ * M := by
  obtain ⟨c, C, hc, hC, hD⟩ := exists_norm_D1_Qstep_sub_le N h
  have hL₀ : (0 : ℝ) < (2 * h + 1 : ℕ) := by positivity
  have hL₁ : (1 : ℝ) ≤ (2 * h + 1 : ℕ) := by exact_mod_cast Nat.succ_pos (2 * h)
  obtain ⟨c', hc', hω'⟩ := exists_axialGauge_threshold N h (lt_min hc one_half_pos)
  set K : ℝ := (8 * h + 2 : ℕ) * Real.sqrt N with hK
  have hK₀ : 0 ≤ K := by positivity
  refine ⟨c', (C + 8 * (2 * h + 1 : ℕ)) * K, hc', by positivity, ?_⟩
  intro m k j hj hn V hV V' A μ ν y a ω M hμν hω hωc hM hP hμ hν hA
  obtain ⟨hω₀, hω₃⟩ := hω' ω hω hωc
  rw [← mul_assoc, ← hK] at hω₀
  have hω₁ : K * ω ≤ c := hω₀.trans (min_le_left _ _)
  have hω₂ : K * ω ≤ 1 / 2 := hω₀.trans (min_le_right _ _)
  obtain ⟨W, W', B, hW, hB, hW'μ, hW'ν, e₁, e₂⟩ :=
    exists_curl_eq_axialGauge hj hn hV hμν hω hω₃ hM hP hμ hν hA
  rw [← mul_assoc, ← hK] at hW
  -- the two sides at the spacing `1`
  have key : ‖D1 1 V' (Qstep h m k j V A) μ ν y - ((2 * h + 1 : ℕ) : ℂ)⁻¹ •
      meanTransport V (up h m k j y) μ ν h (2 * h + 1) (offP h) (D1 1 V A μ ν)‖ ≤
        (C + 8 * (2 * h + 1 : ℕ)) * K * ω * M := by
    have h₁ := hD hn (by positivity) hω₁ hM hW hB hW'μ hW'ν
    have h₂ := norm_card_inv_smul_sum_le (ι := Pts h) (L := 2 * h + 1) (b := 8 * (K * ω) * M)
      (F := fun x s t ↦
        D1 1 W B μ ν (ofs (up h m k j y) (offP h x) + s • unit _ μ + t • unit _ ν) -
          D1 1 1 B μ ν (ofs (up h m k j y) (offP h x) + s • unit _ μ + t • unit _ ν))
      (by positivity) fun x s _ t _ ↦
        norm_D1_one_sub_le (by positivity) hω₂ (hW _ _) (hW _ _) (hB _ _) (hB _ _)
    rw [D1_one_Qstep_one hj] at h₁
    simp only [sum_sub_distrib, smul_sub] at h₂
    rw [e₁, e₂]
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add h₁ (d := (2 * h + 1 : ℕ) * (8 * (K * ω) * M)) ?_).trans_eq (by ring))
    rw [← smul_sub, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hL₀, norm_sub_rev]
    exact h₂.trans_eq (by ring)
  have e : D1 (a * (2 * h + 1 : ℕ)) V' (Qstep h m k j V A) μ ν y -
      Q2step h m k j V (D1 a V A) μ ν y = (a * (2 * h + 1 : ℕ))⁻¹ •
        (D1 1 V' (Qstep h m k j V A) μ ν y - ((2 * h + 1 : ℕ) : ℂ)⁻¹ •
          meanTransport V (up h m k j y) μ ν h (2 * h + 1) (offP h) (D1 1 V A μ ν)) := by
    have e' : D1 a V A μ ν = fun z ↦ a⁻¹ • D1 1 V A μ ν z := funext (D1_eq_inv_smul a V A μ ν)
    rw [D1_eq_inv_smul (a * _), Q2step_apply, e', meanTransport_smul, smul_sub, smul_smul,
      smul_smul]
    congr 2
    rw [mul_inv, sq, mul_inv]
    ring
  rw [e, norm_smul, norm_inv, norm_mul, Complex.norm_natCast, mul_inv]
  calc _ ≤ ‖a‖⁻¹ * 1 * ((C + 8 * (2 * h + 1 : ℕ)) * K * ω * M) := by
        gcongr
        exact inv_le_one_of_one_le₀ hL₁
    _ = _ := by ring

end MultiscaleAverages

end CoreLean
