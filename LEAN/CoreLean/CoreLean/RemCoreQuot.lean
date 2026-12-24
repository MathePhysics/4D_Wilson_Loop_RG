module

public import CoreLean.RelativeAverageLevels
public import CoreLean.RelativeAverageG
public import CoreLean.RelativeAverageCov
public import CoreLean.RelativeAverageLocal

@[expose] public section

/-! # The quotients of the transports of a moved configuration

The proof of `lem:remainder-local`(iii): the gauge-fixing term `G_y(A) = Σ_x a(𝐔'(y, x)𝐔(y, x)⁻¹)` of a moved
configuration `𝐔' = e^{iB}𝐔` is bounded where the quotients of the transports are within `½` of `id`
(`norm_gaugeTerm_le`). For `𝐔 = e^{iA'}U` with a gauge field `U` of small plaquettes on the box and `A'`, `B` small on
the bonds of the box: after the gauge transformation `u = uG U y h` (unitary), `𝐔 = U_X^{u⁻¹}` on the box with a small
`X` (`reduce_box_supp`), so `𝐔' = (e^{iB₀}U_X)^{u⁻¹}` there, `B₀` the restriction of `Ad_uB` to the box
(`moveC_gauge`); the transports read the box only (`trans_local`) and are covariant (`trans_gauge`), so the quotient is
`Ad_{u(y)⁻¹}` of the quotient at `(X, B₀)`, which `uniform_condG` puts within `½` of `id` (`core_quot`).
* `core_quot`. -/

open Matrix NormedSpace Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RelativeAverage

open LatticePaths LatticeKappa RegularAverages BlockPaths AverageHolo MeanTransports AxialReference

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The quotients of the transports of a moved configuration are within `½` of `id`**, for a gauge field with small
plaquettes on the box and small `A'`, `B` on the bonds of the box. -/
theorem core_quot (h : ℕ) (μ : Fin 4) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {n : ℕ} [NeZero n] (U : Config N n), U.IsGaugeField → 4 * h + 4 ≤ n → ∀ (y : Site n) (α₀ α₁ : ℝ),
        0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ c → α₁ ≤ c →
        (∀ μ' ν' z, PlaqIn (boxR y (loD h) (hiD h μ μ)) μ' ν' z →
          hs (((plaq U μ' ν' z : GLN) : Mat) - 1) ≤ α₀) →
        ∀ A' : Fin 4 → Site n → Mat, (∀ ρ z, BoxBond y h μ ρ z → ‖A' ρ z‖ ≤ α₁) →
        ∀ B : Fin 4 → Site n → Mat, (∀ ρ z, BoxBond y h μ ρ z → ‖B ρ z‖ ≤ c) → ∀ x : Pts h,
          ‖((trans (moveC (moveC U A') B) y h x * (trans (moveC U A') y h x)⁻¹ : GLN) : Mat) - 1‖ ≤ 1 / 2 := by
  obtain ⟨ci, hci, hpol⟩ := uniform_polydisc (N := N) h μ
  obtain ⟨cq, hcq, hcond⟩ := uniform_condG (N := N) (ρ := 1 / 2) (by norm_num) h μ
  set K := redK N h
  have hK4 : 4 ≤ K := four_le_redK N h
  have hKpos : 0 < K := by linarith
  set m := min ci cq with hm
  have hm0 : 0 < m := lt_min hci hcq
  set c := min (1 / (8 * K)) (m / (2 * K)) with hc_def
  have hc1 : c ≤ 1 / (8 * K) := min_le_left _ _
  have hc2 : c ≤ m / (2 * K) := min_le_right _ _
  have hc0 : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨c, hc0, ?_⟩
  intro n _ U hU hn y α₀ α₁ hα₀ hα₁ hα₀c hα₁c hplq A' hA B hB x
  classical
  have hn2 : 4 * h + 2 ≤ n := by omega
  obtain ⟨X, hXc, -, hag, -, -⟩ := reduce_box_supp hU hn y μ hα₀ hα₁ hα₀c hα₁c hc1 hplq A' hA
  set u := uG U y h with hud
  have hu : ∀ z, ((u z : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ := fun z => hol_unitary' U hU _
  -- the sizes
  have hKc : K * c ≤ m / 2 := by
    calc K * c ≤ K * (m / (2 * K)) := mul_le_mul_of_nonneg_left hc2 hKpos.le
      _ = m / 2 := by field_simp
  have hcm : c < m := by
    have : c ≤ m / 8 := hc2.trans (by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
    linarith
  have hXm : ‖X‖ < m := hXc.trans_lt (by linarith)
  set B₀ := restrictF (AdF u B) (InBoxB y h μ) with hB₀d
  have hB₀ : ‖B₀‖ < m := by
    refine (norm_restrictF_box_le hc0.le fun ρ z hb => ?_).trans_lt hcm
    simp only [AdF]
    rw [SupportCont.opNorm_Ad_unitary (hu z)]
    exact hB ρ z hb
  have hC := hpol y X B₀ (hXm.trans_le (min_le_left _ _)) (hB₀.trans_le (min_le_left _ _))
  have hQ := (hcond y X B₀ (hXm.trans_le (min_le_right _ _)) (hB₀.trans_le (min_le_right _ _))).t0 x
  -- `𝐔 = U_X^{u⁻¹}` and `𝐔' = (e^{iB₀}U_X)^{u⁻¹}` on the bonds of the box
  set ui : Site n → GLN := fun z => (u z)⁻¹ with huid
  have hV : ∀ ρ z, BoxBond y h μ ρ z → moveC U A' ρ z = (UX (N := N) X).gauge ui ρ z := by
    intro ρ z hb
    have e := hag ρ z hb
    simp only [Config.gauge] at e ⊢
    rw [← e]
    simp only [huid]
    group
  have hV' : ∀ ρ z, BoxBond y h μ ρ z → moveC (moveC U A') B ρ z = (moveC (UX (N := N) X) B₀).gauge ui ρ z := by
    intro ρ z hb
    have e1 : B₀ ρ z = Ad (u z) (B ρ z) := by rw [hB₀d, restrictF_box_apply _ hb]; rfl
    have e2 : expU (Complex.I • Ad (u z) (B ρ z)) = u z * expU (Complex.I • B ρ z) * (u z)⁻¹ := by
      rw [← Ad_smul, expU_Ad]
    have e := hag ρ z hb
    simp only [Config.gauge] at e
    simp only [moveC, Config.gauge, e1, e2, huid]
    rw [← e]
    group
    simp only [moveC, mul_assoc]
  have hloc : ∀ ν z, Bm y h z → Bm y h (z + unit n ν) → BoxBond y h μ ν z := fun ν z h1 h2 => ⟨Or.inl h1, Or.inl h2⟩
  have hT : trans (moveC U A') y h x = trans ((UX (N := N) X).gauge ui) y h x :=
    trans_local hn2 (fun ν z h1 h2 => hV ν z (hloc ν z h1 h2)) x
  have hT' : trans (moveC (moveC U A') B) y h x = trans ((moveC (UX (N := N) X) B₀).gauge ui) y h x :=
    trans_local hn2 (fun ν z h1 h2 => hV' ν z (hloc ν z h1 h2)) x
  have hui : ((ui y : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ := SupportCont.unitary_inv (hu y)
  have hAd2 : ∀ Z : Mat, ‖Ad (ui y) Z‖ ≤ 2 * ‖Z‖ := fun Z => by
    rw [SupportCont.opNorm_Ad_unitary hui]; linarith [norm_nonneg Z]
  rw [hT, hT', trans_gauge _ ui y h x hAd2 (fun i => hC.g0.expsG_le x i),
    trans_gauge _ ui y h x hAd2 (fun i => hC.gA0.expsG_le x i)]
  -- the quotient is `Ad_{u(y)⁻¹}` of the quotient at `(X, B₀)`
  set T' := trans (moveC (UX (N := N) X) B₀) y h x
  set T := trans (UX (N := N) X) y h x
  set w := ui (ofs y (offP h x))
  have e : ui y * T' * w⁻¹ * (ui y * T * w⁻¹)⁻¹ = ui y * (T' * T⁻¹) * (ui y)⁻¹ := by group
  rw [e]
  have e2 : ((ui y * (T' * T⁻¹) * (ui y)⁻¹ : GLN) : Mat) - 1 = Ad (ui y) (((T' * T⁻¹ : GLN) : Mat) - 1) := by
    simp only [Ad, Units.val_mul, mul_sub, sub_mul, mul_one, Units.mul_inv]
  rw [e2, SupportCont.opNorm_Ad_unitary hui]
  exact hQ

end RelativeAverage
end CoreLean
