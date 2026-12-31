module

public import CoreLean.WilsonLoop.Core.CellKernelForm
public import CoreLean.WilsonLoop.Core.CellKernelMoments
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.ExpPolynomial
public import CoreLean.WilsonLoop.Proof.FamilyMoments

/-!
# The kernel of a cell of a family less its counterterm — Core `lem:cell-energy`

The end of the step "The moments" of the proof of Core `lem:cell-energy`
(`Continuum Limit Drafts/BALABAN_CORE.tex`): the moments `T_{μκ,νλ}` of the kernel of a cell of
`𝐄 − β 𝒜` are at most `C E₀ (e^{−δ N} + e^{−δ N_r})`, `N = ℓ_𝕋/a_{j+1}`, `N_r = ℓ_r/a_{j+1}`, since
`β` is a coefficient of `𝐄` (`DensityConstants.exists_norm_polarisationMoment_subAction_le`).

## Main statements

* `DensityConstants.exists_isCellKernel_subAction`: the kernel, with the properties (W), (S),
  (Perm), (Dec) of `IsCellKernel`, and the bound of its moments.
* `DensityConstants.exists_norm_partialForm_affine_le`: the second derivative of the part of the
  cell at real data `B` which are affine near the centre of the cell, with the slope `b`, is at most
  `C E₀ (e^{−δ N} + e^{−δ N_r}) b²`.

## Implementation notes

* The Core's bound of these moments has the powers `M⁸ N⁸` and `M¹⁰`.  Here `M` is among the
  constants, and the power of `N` is absorbed by a smaller rate.

## References

* Core `lem:cell-energy`, the proof, "The kernel of the cell", "The moments", "The data of
  the affine field".
-/

@[expose] public section

open Filter Set
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open RetainedSmallField MultiscaleAverages SequenceAverages Lattices SequenceIndex RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- A power is absorbed by half of the rate. -/
private theorem add_two_pow_mul_exp_neg_le (p : ℕ) {ε n : ℝ} (hε : 0 < ε) (hn : 0 ≤ n) :
    (n + 2) ^ p * Real.exp (-(2 * ε * n)) ≤
      2 ^ p * (p.factorial / ε ^ p * Real.exp ε) * Real.exp (-(ε * n)) := by
  have h₁ : (n + 2) ^ p ≤ 2 ^ p * (1 + n) ^ p := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have h₂ := mul_le_mul_of_nonneg_left (Real.one_add_pow_mul_exp_neg_le p hε hn)
    (show (0 : ℝ) ≤ 2 ^ p by positivity)
  have h₃ : Real.exp (-(2 * ε * n)) = Real.exp (-(ε * n)) * Real.exp (-(ε * n)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [h₃, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  exact (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans ((mul_assoc _ _ _).trans_le h₂)

namespace DensityConstants

/-- Put the moment, boundary and polynomial tail estimates at the same decay rate
(Core `lem:cell-energy`, "The moments"). -/
private theorem cellKernel_error_le {n ℓ u ρ δm δT m E₀ Cm C_G A₁ : ℝ} (N : ℕ)
    (hn : 0 ≤ n) (hℓ : 0 ≤ ℓ) (hρ : 0 < ρ) (hCm : 0 ≤ Cm) (hC_G : 0 < C_G)
    (hA₁ : 0 ≤ A₁) (hE₀ : 0 ≤ E₀) (hu : u / 4 - 3 = 1 / (4 * m) * n - 3)
    (hδ₁ : δT ≤ δm) (hδ₂ : δT ≤ 1 / (4 * m)) (hδ₃ : δT ≤ ρ / 4) :
    m ^ 4 * (Cm * E₀ * (Real.exp (-δm * n) + Real.exp (-δm * ℓ)) +
      N * kernelDecayConst ρ * (A₁ * E₀ * Real.exp (-(u / 4 - 3))) * expMoment 4 2 (ρ / 2)) +
      10 * (n + 2) ^ 13 * (C_G * m ^ 4 * A₁ * E₀ * Real.exp (-ρ * (n / 2 - 2))) ≤
    (m ^ 4 * (Cm + N * (kernelDecayConst ρ * expMoment 4 2 (ρ / 2)) * A₁ * Real.exp 3) +
      10 * (2 ^ 13 * ((13 : ℕ).factorial / (ρ / 4) ^ 13 * Real.exp (ρ / 4))) *
        (C_G * m ^ 4 * A₁ * Real.exp (2 * ρ))) * E₀ *
          (Real.exp (-δT * n) + Real.exp (-δT * ℓ)) := by
  set M₄ := m ^ 4
  have hM₄ : 0 ≤ M₄ := by positivity
  set D := kernelDecayConst ρ * expMoment 4 2 (ρ / 2)
  have hD : 0 ≤ D := mul_nonneg (kernelDecayConst_nonneg _) (expMoment_nonneg _ _)
  set S := 2 ^ 13 * ((13 : ℕ).factorial / (ρ / 4) ^ 13 * Real.exp (ρ / 4))
  set X := Real.exp (-δT * n)
  set Y := Real.exp (-δT * ℓ)
  have hX : 0 ≤ X := (Real.exp_pos _).le
  have hY : 0 ≤ Y := (Real.exp_pos _).le
  have e₁ := Real.exp_neg_mul_le_exp_neg_mul hδ₁ hn
  have e₂ := Real.exp_neg_mul_le_exp_neg_mul hδ₁ hℓ
  have e₃ : Real.exp (-(u / 4 - 3)) ≤ Real.exp 3 * X := by
    rw [hu, neg_sub, sub_eq_add_neg, Real.exp_add, ← neg_mul]
    exact mul_le_mul_of_nonneg_left (Real.exp_neg_mul_le_exp_neg_mul hδ₂ hn) (Real.exp_pos _).le
  have e₄ : (n + 2) ^ 13 * Real.exp (-ρ * (n / 2 - 2)) ≤ S * (Real.exp (2 * ρ) * X) := by
    have h₂ := add_two_pow_mul_exp_neg_le 13 (ε := ρ / 4) (by positivity) hn
    have h₃ : Real.exp (-ρ * (n / 2 - 2)) =
        Real.exp (2 * ρ) * Real.exp (-(2 * (ρ / 4) * n)) := by
      rw [← Real.exp_add]
      ring_nf
    have h₄ : Real.exp (-(ρ / 4 * n)) ≤ X :=
      by rw [← neg_mul]; exact Real.exp_neg_mul_le_exp_neg_mul hδ₃ hn
    have h₅ := h₂.trans (mul_le_mul_of_nonneg_left h₄ (by positivity))
    rw [h₃, mul_left_comm, mul_left_comm S]
    exact mul_le_mul_of_nonneg_left h₅ (Real.exp_pos _).le
  have t₁ := mul_le_mul_of_nonneg_left (add_le_add e₁ e₂) (mul_nonneg hCm hE₀)
  have t₂ := mul_le_mul_of_nonneg_left e₃ (show 0 ≤ N * D * (A₁ * E₀) by positivity)
  have t₃ := mul_le_mul_of_nonneg_left e₄ (show 0 ≤ 10 * (C_G * M₄ * A₁ * E₀) by positivity)
  have t₄ := mul_le_mul_of_nonneg_left (add_le_add t₁ t₂) (show 0 ≤ M₄ by positivity)
  have s₁ : 0 ≤ M₄ * (N * D * A₁ * Real.exp 3) * E₀ * Y := by positivity
  have s₂ : 0 ≤ 10 * S * (C_G * M₄ * A₁ * Real.exp (2 * ρ)) * E₀ * Y := by positivity
  linear_combination t₄ + t₃ + s₁ + s₂

/-- **The kernel of a cell of a family less its counterterm, and its moments** (Core
`lem:cell-energy`, the proof, "The kernel of the cell" and "The moments"): for a simple group there
are numbers `C_K`, `C_T` and `ρ, δ_T > 0`, which depend on `L`, the numbers `P₀`, the block size
`M`, `α₀`, `α₁`, `κ` and `K₉` only, such that for every covariant family `𝐄` of regular terms with
the bound `E₀`, every coefficient `β` of it with the reference length `ℓ_r` and every cell `a`, the
second derivative of the part of the cell of `𝐄 − β 𝒜` has a kernel about the centre of the cell
with the properties (W), (S), (Perm), (Dec) of `IsCellKernel`, with the constant `C_K E₀` and the
rate `ρ`, whose moments `∑_{x,y} n_κ(x) n_λ(y) K_{μν}(x, y)` are at most
`C_T E₀ (e^{−δ_T ℓ_𝕋/a_{j+1}} + e^{−δ_T ℓ_r/a_{j+1}})`. -/
theorem exists_isCellKernel_subAction (hsimple : G.IsSimple) {L : ℕ} (hL : 28 ≤ L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good) (eM : ℕ) {α₀ α₁ κ : ℝ}
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) + 3 ≤ κ) (K₉ : ℝ) :
    ∃ CK ≥ (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ CT ≥ (0 : ℝ), ∃ δT > (0 : ℝ),
      ∀ C : CubeSystem, C.L = L → C.eM = eM →
      ∀ (c : DensityConstants C G), c.minimiser.IsMinimalOrbit c.hr c.hG →
      ∀ Pp : PairSpaceParams N C G, Pp.setting.consts.SameNumbers P₀ → Pp.βd ≤ P₀.βb →
      ∀ {j : ℕ} (hj : j + 1 ≤ C.k) (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj))
        {E₀ : ℝ},
        E.IsRegular G (fun X ↦ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀)
          E₀ κ → c.IsCovariantFamily hj E →
      ∀ {ℓr β : ℝ}, 0 ≤ ℓr → c.IsRefCoeff K₉ ℓr hj E E₀ β →
      ∀ (z : ZoneChart C.seqDom Pp.setting.pair univ (j + 1) hj) (a : (C.pi (j + 1) hj).Idx),
        ∃ T : LBond (zoneT C.seqDom Pp.setting.pair univ (j + 1) hj) →
            LBond (zoneT C.seqDom Pp.setting.pair univ (j + 1) hj) → ℂ,
          HasTraceCoefficients (partialForm C.seqDom z (E.subAction β).toTermFamily
            (C.cellDomains hj
              (siteBox ((C.pi (j + 1) hj).centre a) C.halfRadius) ((C.pi (j + 1) hj).sites a))) T ∧
          IsCellKernel (partialKernel T (C.cellPoint hj a)) (CK * E₀) ρ ∧
          ∀ μ κ' ν l, ‖pairMoment (partialKernel T (C.cellPoint hj a)) μ κ' ν l‖ ≤
            CT * E₀ * (Real.exp (-δT * C.cellNum (j + 1)) +
              Real.exp (-δT * (ℓr / C.L ^ (j + 1)))) := by
  by_cases hodd : Odd L
  swap
  · exact ⟨0, le_rfl, 1, one_pos, 0, le_rfl, 1, one_pos, fun C hC ↦ absurd (hC ▸ C.odd_L) hodd⟩
  have hM : (0 : ℝ) < (L : ℝ) ^ eM := pow_pos (by exact_mod_cast (by omega : 0 < L)) _
  obtain ⟨Cm, hCm, δm, hδm, Hm⟩ :=
    exists_norm_polarisationMoment_subAction_le hsimple hL hP₀ eM hα₀ hα₁ K₉
  obtain ⟨α, hα, -, A, hA, Hreg⟩ :=
    exists_isRegular_subAction hL hP₀ eM hα₀ hα₁ (κ := κ) (by linarith) K₉
  obtain ⟨a₀, c₀, C₀, ha₀, hc₀, hC₀, Hnear⟩ := exists_hasNearBounds_toTermFamily (G := G) _
    (SeqDom.torus L hodd (by omega)) P₀ hP₀
  obtain ⟨C_G, hC_G, HT⟩ := RegularFamily.IsRegular.exists_norm_pairMoment_partialKernel_le hsimple
    G.lieInput_of_compactSpace
  set ρ := min (P₀.δ / 2) ((L : ℝ) ^ eM)⁻¹ / 2
  have hρ : 0 < ρ := half_pos (lt_min (half_pos P₀.δ_pos) (inv_pos.2 hM))
  set A₁ := (C₀ / min (min α α₁) a₀) ^ 2 * A
  have hA₁ : 0 ≤ A₁ := by positivity
  set D := kernelDecayConst ρ * expMoment 4 2 (ρ / 2)
  have hD : 0 ≤ D := mul_nonneg (kernelDecayConst_nonneg _) (expMoment_nonneg _ _)
  set S := 2 ^ 13 * ((13 : ℕ).factorial / (ρ / 4) ^ 13 * Real.exp (ρ / 4))
  set δT := min δm (min (1 / (4 * (L : ℝ) ^ eM)) (ρ / 4))
  have hδT : 0 < δT := lt_min hδm (lt_min (by positivity) (by positivity))
  set M₄ := ((L : ℝ) ^ eM) ^ 4
  refine ⟨C_G * M₄ * A₁, by positivity, ρ, hρ, M₄ * (Cm + N * D * A₁ * Real.exp 3) +
    10 * S * (C_G * M₄ * A₁ * Real.exp (2 * ρ)), by positivity, δT, hδT, ?_⟩
  intro C hCL hCM c hc Pp hPp hβd j hj E E₀ hE hcov ℓr β hℓ hβ z a
  subst hCL
  have : NeZero c.minimiser.R₂ := ⟨c.minimiser.R₂_pos.ne'⟩
  have h21 := c.minimiser.twentyOne_mul_le_R₂
  have hLe : C.L ≤ C.L ^ c.eMc :=
    ((by omega : C.L ≤ c.minimiser.R₂).trans (Nat.le_mul_of_pos_right _ c.minimiser.M₁_pos)).trans
      c.R₂_mul_M₁_le
  have hE₀ := hE.nonneg fun _ ↦ ⟨_, PairOn.trivial_mem_pairSpace hα₀.le hα₁.le hα₀.le⟩
  have hCM' : (C.M : ℝ) = (C.L : ℝ) ^ eM := by simp [CubeSystem.M, hCM]
  have hE' := Hreg C rfl hCM c hc Pp hPp hβd hj E hE hℓ hβ
  have hNB := Hnear Pp rfl hPp hL hβd hj z _ hα hα₁ hE'
  have hF : ∀ s, c.familyTotal hj (E.subAction β) ∘
      permField (GaugeGroup.LieSpace c.hG) (translateBond s) 1 =ᶠ[𝓝 0]
        c.familyTotal hj (E.subAction β) := fun s ↦ by
    rw [← LatticeSymm.fieldEquiv_translation]
    exact hcov.subAction hc β _
  have hm := Hm C rfl hCM c hc Pp hPp hβd hj E (by linarith) hE hcov hℓ hβ
  have h𝕋 : IsCellTorus Pp P₀ c.minimiser c.hr c.heMc c.minimiser.R₂ hj :=
    { good := hP₀
      same := hPp
      le_L := hL
      orbit := hc
      fits := c.fits_torus hj
      le_R := by omega
      le_pow := hLe }
  obtain ⟨T, hT, hK, hmom⟩ := HT h𝕋 hα hα₁ hE' hNB hκ hρ
    (by simp only [ρ]; linarith [min_le_left (P₀.δ / 2) ((C.L : ℝ) ^ eM)⁻¹]) (by
      rw [hCM', mul_div_cancel₀ _ two_ne_zero]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le).trans_eq
        (inv_mul_cancel₀ hM.ne')) hF hm a
  have hconst : C_G * (C.M : ℝ) ^ 4 * ((C₀ / min (min α α₁) a₀) ^ 2 * (A * E₀)) =
      C_G * M₄ * A₁ * E₀ := by
    rw [hCM']
    ring
  refine ⟨T, hT, hconst ▸ hK, fun μ κ' ν l ↦ (hmom μ κ' ν l).trans ?_⟩
  rw [hconst, hCM']
  set n : ℝ := ((C.cellNum (j + 1) : ℕ) : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hnum : (((C.pi (j + 1) hj).num : ℕ) : ℝ) / 4 - 3 = 1 / (4 * (C.L : ℝ) ^ eM) * n - 3 := by
    have h : n = C.L ^ eM * ((C.pi (j + 1) hj).num : ℝ) := by
      rw [← hCM', ← Nat.cast_mul, ← C.cellNum_eq_M_mul_num_pi hj]
    rw [h]
    field_simp
  rw [show (C₀ / min (min α α₁) a₀) ^ 2 * (A * E₀) = A₁ * E₀ by rw [← mul_assoc]]
  exact cellKernel_error_le N hn (by positivity) hρ hCm hC_G hA₁ hE₀ hnum
    (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _))

/-- **The energy of a cell at data which are affine near its centre** (Core `lem:cell-energy`, the
proof, "The data of the affine field"): for a simple group there are numbers `C_b` and `δ_b > 0`,
which depend on `L`, the numbers `P₀`, the block size `M`, `α₀`, `α₁`, `κ` and `K₉` only, such that
for every covariant family `𝐄` of regular terms with the bound `E₀`, every coefficient `β` of it
with the reference length `ℓ_r`, every cell `a` with the centre `p` and all real data `B` with
`‖B‖ ≤ N b`, `N = ℓ_𝕋/a_{j+1}`, and

`B_μ(p + x) = g_μ + ∑_κ n_κ(x) F_{κμ}`, `‖g_μ‖ ≤ N b`, `‖F_{κμ}‖ ≤ b`,

for the `x` with `|n(x)|_∞ ≤ N/16`, the second derivative at `0` of the part of the cell of
`𝐄 − β 𝒜` is at `(B, B)` at most `C_b E₀ (e^{−δ_b N} + e^{−δ_b ℓ_r/a_{j+1}}) b²`. -/
theorem exists_norm_partialForm_affine_le (hsimple : G.IsSimple) {L : ℕ} (hL : 28 ≤ L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good) (eM : ℕ) {α₀ α₁ κ : ℝ}
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) + 3 ≤ κ) (K₉ : ℝ) :
    ∃ Cb ≥ (0 : ℝ), ∃ δb > (0 : ℝ),
      ∀ C : CubeSystem, C.L = L → C.eM = eM →
      ∀ (c : DensityConstants C G), c.minimiser.IsMinimalOrbit c.hr c.hG →
      ∀ Pp : PairSpaceParams N C G, Pp.setting.consts.SameNumbers P₀ → Pp.βd ≤ P₀.βb →
      ∀ {j : ℕ} (hj : j + 1 ≤ C.k) (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj))
        {E₀ : ℝ},
        E.IsRegular G (fun X ↦ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀)
          E₀ κ → c.IsCovariantFamily hj E →
      ∀ {ℓr β : ℝ}, 0 ≤ ℓr → c.IsRefCoeff K₉ ℓr hj E E₀ β →
      ∀ (z : ZoneChart C.seqDom Pp.setting.pair univ (j + 1) hj) (a : (C.pi (j + 1) hj).Idx)
        {B : Fin 4 × Site (nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (j + 1)) →
          GaugeGroup.LieSpace Pp.setting.hG}
        {g : Fin 4 → GaugeGroup.LieSpace Pp.setting.hG}
        {F : Fin 4 → Fin 4 → GaugeGroup.LieSpace Pp.setting.hG} {b : ℝ},
        (∀ e, ‖B e‖ ≤ C.cellNum (j + 1) * b) → (∀ μ, ‖g μ‖ ≤ C.cellNum (j + 1) * b) →
        (∀ κ' μ, ‖F κ' μ‖ ≤ b) →
        (∀ μ x, (∀ i, |(Polarisation.nc x i : ℝ)| ≤ C.cellNum (j + 1) / 16) →
          B (μ, x + C.cellPoint hj a) = g μ + ∑ κ', (Polarisation.nc x κ' : ℝ) • F κ' μ) →
        ‖partialForm C.seqDom z (E.subAction β).toTermFamily (C.cellDomains hj
            (siteBox ((C.pi (j + 1) hj).centre a) C.halfRadius) ((C.pi (j + 1) hj).sites a))
            (zoneField C.seqDom Pp.setting.pair hj rfl B)
            (zoneField C.seqDom Pp.setting.pair hj rfl B)‖ ≤
          Cb * E₀ * (Real.exp (-δb * C.cellNum (j + 1)) +
            Real.exp (-δb * (ℓr / C.L ^ (j + 1)))) * b ^ 2 := by
  obtain ⟨CK, hCK, ρ, hρ, CT, hCT, δT, hδT, H⟩ :=
    exists_isCellKernel_subAction hsimple hL hP₀ eM hα₀ hα₁ hκ K₉
  set S₁ := 2 ^ 14 * ((14 : ℕ).factorial / (ρ / 4) ^ 14 * Real.exp (ρ / 4))
  set S₂ := 2 ^ 10 * ((10 : ℕ).factorial / (ρ / 32) ^ 10 * Real.exp (ρ / 32))
  refine ⟨N * (256 * CT + 1152 * (CK * (Real.exp (2 * ρ) * S₁)) + 576 * (CK * S₂)), by positivity,
    min δT (ρ / 32), lt_min hδT (by positivity), ?_⟩
  intro C hCL hCM c hc Pp hPp hβd j hj E E₀ hE hcov ℓr β hℓ hβ z a B g F b hB hg hF hBa
  obtain ⟨T, hT, hK, hmom⟩ := H C hCL hCM c hc Pp hPp hβd hj E hE hcov hℓ hβ z a
  have hE₀ := hE.nonneg fun _ ↦ ⟨_, PairOn.trivial_mem_pairSpace hα₀.le hα₁.le hα₀.le⟩
  have hn := (C.toScales.cellNum_eq_nn hj).symm
  have hn' : ((nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (j + 1) : ℕ) : ℝ) = C.cellNum (j + 1) :=
    congrArg _ hn
  have heven : Even (nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (j + 1)) :=
    hn ▸ (even_two_mul _ : Even (C.cellNum (j + 1)))
  rw [hT _ _, sum_sum_mul_trace_zoneField_eq T (C.cellPoint hj a), norm_mul, Complex.norm_natCast]
  have key := hK.norm_innerKernelForm_self_le heven hρ.le hmom
    (B := fun μ x ↦ B (μ, x + C.cellPoint hj a)) (g := g) (F := F) (b := b)
    (s := C.cellNum (j + 1) / 16) (by rw [hn']; exact fun μ x ↦ hB _) (by rwa [hn']) hF hBa
  rw [hn'] at key
  refine (mul_le_mul_of_nonneg_left key N.cast_nonneg).trans ?_
  -- the exponentials
  set n : ℝ := ((C.cellNum (j + 1) : ℕ) : ℝ)
  have hn₀ : 0 ≤ n := Nat.cast_nonneg _
  have hC₀ : 0 < C.L := hCL ▸ (by omega : 0 < L)
  have hℓ' : 0 ≤ ℓr / (C.L : ℝ) ^ (j + 1) := by positivity
  set δ := min δT (ρ / 32)
  have hδ₁ : δ ≤ δT := min_le_left _ _
  have hδ₂ : δ ≤ ρ / 32 := min_le_right _ _
  set X := Real.exp (-δ * n)
  set Y := Real.exp (-δ * (ℓr / C.L ^ (j + 1)))
  have hY : 0 ≤ Y := (Real.exp_pos _).le
  have e₁ : Real.exp (-δT * n) ≤ X := Real.exp_neg_mul_le_exp_neg_mul hδ₁ hn₀
  have e₂ : Real.exp (-δT * (ℓr / C.L ^ (j + 1))) ≤ Y :=
    Real.exp_neg_mul_le_exp_neg_mul hδ₁ hℓ'
  have e₃ : (n + 2) ^ 14 * Real.exp (-ρ * (n / 2 - 2)) ≤ Real.exp (2 * ρ) * S₁ * X := by
    have h₃ : Real.exp (-ρ * (n / 2 - 2)) =
        Real.exp (2 * ρ) * Real.exp (-(2 * (ρ / 4) * n)) := by
      rw [← Real.exp_add]
      ring_nf
    rw [h₃, mul_left_comm, mul_assoc (Real.exp (2 * ρ)) S₁]
    refine mul_le_mul_of_nonneg_left
      ((add_two_pow_mul_exp_neg_le 14 (ε := ρ / 4) (by positivity) hn₀).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))) (Real.exp_pos _).le
    nlinarith
  have e₄ : n ^ 10 * Real.exp (-ρ * (n / 16)) ≤ S₂ * X := by
    rw [show -ρ * (n / 16) = -(2 * (ρ / 32) * n) by ring]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn₀ (by linarith : n ≤ n + 2) 10)
      (Real.exp_pos _).le).trans
        ((add_two_pow_mul_exp_neg_le 10 (ε := ρ / 32) (by positivity) hn₀).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)))
    nlinarith
  have t₁ := mul_le_mul_of_nonneg_left (add_le_add e₁ e₂)
    (show 0 ≤ N * b ^ 2 * 256 * (CT * E₀) by positivity)
  have t₂ := mul_le_mul_of_nonneg_left e₃
    (show 0 ≤ N * b ^ 2 * 1152 * (CK * E₀) by positivity)
  have t₃ := mul_le_mul_of_nonneg_left e₄
    (show 0 ≤ N * b ^ 2 * 576 * (CK * E₀) by positivity)
  have s₁ : 0 ≤ N * b ^ 2 * 1152 * (CK * E₀) * (Real.exp (2 * ρ) * S₁) * Y := by positivity
  have s₂ : 0 ≤ N * b ^ 2 * 576 * (CK * E₀) * S₂ * Y := by positivity
  linear_combination t₁ + t₂ + t₃ + s₁ + s₂

end DensityConstants

end WilsonLoop

end CoreLean
