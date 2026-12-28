module

public import CoreLean.OldTermsLinear
public import CoreLean.OldTermsAdd
public import CoreLean.StepSchwarz

/-! # The couplings with the families `𝐄 + s𝐄_c`

BALABAN_CORE.tex, `thm:collected-step`: the second family `𝐄_c^{(j)}` with the numbers `β^c_j` enters the fluctuation integral of the first family
`𝐄^{(j)}`, `β_j` with a parameter `s`.

* `StepCouplings.line`: the couplings with the families `𝐄^{(j)} + s𝐄_c^{(j)}` and the numbers `β_j + sβ^c_j`, for a real `s`, on one class of pairs.
* `line_ref`: the numbers `β_j + sβ^c_j` are coefficients of these families, by `isRefCoefficient_add`.
* `line_isLine`: the relation of `Ep_schwarz` for the parameters `0`, `1`, and `a⁻¹`.
* `line_cont`: these couplings are continuous in `s`. -/

@[expose] public section

open Set Filter Topology Metric
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths AverageHolo
  SequenceOperators RetainedSmallField RelativeAverage

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {ρ : RefNumbers} {α₀ α₁ E₀ Ec E₁ : ℝ}

/-- **The numbers `β_j + aβ^c_j` are coefficients of the families `𝐄^{(j)} + a𝐄_c^{(j)}`**, `a ≠ 0`. -/
def LineRef (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (𝒞c : StepCouplings ρ 𝒢 α₀ α₁ Ec) (hd : ∀ j, (𝒞c.T j).dom = (𝒞.T j).dom) : Prop :=
  ∀ a : ℝ, a ≠ 0 → ∀ j, 1 ≤ j → j ≤ n → ∀ hj : j ≤ 𝒢.S.k, ∃ c : ZoneChart 𝒢.S 𝒢.Q univ j hj,
    Cover.IsRefCoefficient ρ.a₆ ρ.C₂₀ ρ.δ₆ ρ.Ct ρ.Cs 𝒢.S 𝒢.Q hj c ((𝒞.T j).add ((𝒞c.T j).scale a rfl) (hd j)) ((𝒞.β j + a * 𝒞c.β j) / N) 𝒞.ℓr

/-- **The couplings with the families `𝐄^{(j)} + a𝐄_c^{(j)}` and the numbers `β_j + aβ^c_j`**, with the coupling `g` of the first. -/
def StepCouplings.line (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (𝒞c : StepCouplings ρ 𝒢 α₀ α₁ Ec) (hE₀ : 0 < E₀) (hEc : 0 ≤ Ec)
    (hd : ∀ j, (𝒞c.T j).dom = (𝒞.T j).dom) (href : LineRef 𝒞 𝒞c hd) (a : ℝ) (hE : E₀ + |a| * Ec ≤ E₁) : StepCouplings ρ 𝒢 α₀ α₁ E₁ where
  g := 𝒞.g
  g_pos := 𝒞.g_pos
  T j := ((𝒞.T j).add ((𝒞c.T j).scale a rfl) (hd j)).weaken hE
  β j := 𝒞.β j + a * 𝒞c.β j
  ℓr := 𝒞.ℓr
  ℓr_ge := 𝒞.ℓr_ge
  ref j h1 hn hj := by
    have hpos : 0 < E₀ + |a| * Ec := add_pos_of_pos_of_nonneg hE₀ (mul_nonneg (abs_nonneg a) hEc)
    by_cases ha : a = 0
    · obtain ⟨c, h⟩ := 𝒞.ref j h1 hn hj
      have h2 := IsRefCoefficient.weaken hE₀ h ((le_add_of_nonneg_right (mul_nonneg (abs_nonneg a) hEc)).trans hE)
      have e : (fun X q z => (𝒞.T j).E X q z + (a : ℂ) * (𝒞c.T j).E X q z) = (𝒞.T j).E := by
        funext X q z
        rw [ha, Complex.ofReal_zero, zero_mul, add_zero]
      refine ⟨c, h2.1, fun P hP => ?_⟩
      rw [ha, zero_mul, add_zero]
      exact h2.2 P fun B₁ B₂ => (congrArg (fun E => polForm 𝒢.S c E B₁ B₂) e).symm.trans (hP B₁ B₂)
    · exact (href a ha j h1 hn hj).imp fun _ h => IsRefCoefficient.weaken hpos h hE

/-- **The coefficients of the sums**, in the setting of `prop:polarisation`. -/
theorem line_ref (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hsimple : SimpleLie hG) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) :
    ∃ a₆ : ℝ, 0 < a₆ ∧ ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
      {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {ρ : RefNumbers} {α₀ α₁ E₀ Ec : ℝ}
      (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (𝒞c : StepCouplings ρ 𝒢 α₀ α₁ Ec) (hd : ∀ j, (𝒞c.T j).dom = (𝒞.T j).dom),
      P₀.ϱ ≤ ν.layer.ϱb → 2 * (27 + R₀.L) * R₀.L ^ ν.mc ≤ R₀.L ^ mM → ν.βd ≤ P₀.βb → 0 < α₀ → 0 < α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ → 0 < E₀ →
      2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ → 𝒞c.ℓr = 𝒞.ℓr → LineRef 𝒞 𝒞c hd := by
  obtain ⟨a₆, ha₆, H⟩ := isRefCoefficient_add G hG hGc hconn hsimple R₀ P₀ hP₀
  refine ⟨a₆, ha₆, ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM 𝒢 ρ α₀ α₁ E₀ Ec 𝒞 𝒞c hd hϱ hM hβd hα₀ hα₁ hα₀a hα₁a hE₀ hκ hℓ a ha j h1 hn hj
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hϱ', hβb⟩ := id 𝒢.numbers.P_eq
  obtain ⟨c, h⟩ := 𝒞.ref j h1 hn hj
  obtain ⟨c', h'⟩ := 𝒞c.ref j h1 hn hj
  rw [hℓ] at h'
  refine ⟨c, ?_⟩
  have h2 := H 𝒢.S 𝒢.Q 𝒢.L_eq 𝒢.numbers.P_eq (by rw [hϱ', 𝒢.numbers.layer_eq]; exact hϱ)
    (by rw [𝒢.L_eq, 𝒢.numbers.mc_eq, 𝒢.mM_eq]; exact hM) (by rw [hβb, 𝒢.numbers.βd_eq]; exact hβd) h1 hj c c' hα₀ hα₁ hα₀a hα₁a hE₀ hκ
    (𝒞.T j) ((𝒞c.T j).scale a rfl) (hd j) h (IsRefCoefficient.scale h' ha rfl)
  rwa [← mul_div_assoc, ← add_div] at h2

section Facts

variable (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (𝒞c : StepCouplings ρ 𝒢 α₀ α₁ Ec) (hE₀ : 0 < E₀) (hEc : 0 ≤ Ec)
  (hd : ∀ j, (𝒞c.T j).dom = (𝒞.T j).dom) (href : LineRef 𝒞 𝒞c hd)

/-- **The couplings at the parameters `0`, `1`, and `a⁻¹`.** -/
theorem line_isLine {a : ℝ} (ha : a ≠ 0) (h0 : E₀ + |(0 : ℝ)| * Ec ≤ E₁) (h1 : E₀ + |(1 : ℝ)| * Ec ≤ E₁) (h2 : E₀ + |a⁻¹| * Ec ≤ E₁) :
    (𝒞.line 𝒞c hE₀ hEc hd href 0 h0).Line (𝒞.line 𝒞c hE₀ hEc hd href 1 h1) (𝒞.line 𝒞c hE₀ hEc hd href a⁻¹ h2) a where
  g₁ := rfl
  g₂ := rfl
  dom₁ _ := rfl
  dom₂ _ := rfl
  E j _ _ X q z _ := by
    show (𝒞.T j).E X q z + ((1 : ℝ) : ℂ) * (𝒞c.T j).E X q z = (𝒞.T j).E X q z + ((0 : ℝ) : ℂ) * (𝒞c.T j).E X q z +
      (a : ℂ) * ((𝒞.T j).E X q z + ((a⁻¹ : ℝ) : ℂ) * (𝒞c.T j).E X q z - ((𝒞.T j).E X q z + ((0 : ℝ) : ℂ) * (𝒞c.T j).E X q z))
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha
    rw [Complex.ofReal_inv, Complex.ofReal_zero, Complex.ofReal_one, zero_mul, add_zero, add_sub_cancel_left, mul_inv_cancel_left₀ haC, one_mul]
  β j _ _ := by
    show 𝒞.β j + 1 * 𝒞c.β j = 𝒞.β j + 0 * 𝒞c.β j + a * (𝒞.β j + a⁻¹ * 𝒞c.β j - (𝒞.β j + 0 * 𝒞c.β j))
    rw [zero_mul, add_zero, add_sub_cancel_left, mul_inv_cancel_left₀ ha, one_mul]

/-- **The couplings are continuous in the parameter.** -/
theorem line_cont {I : Set ℝ} (hI : ∀ s : I, E₀ + |(s : ℝ)| * Ec ≤ E₁) :
    Couplings.Cont 𝒢 fun s : I => 𝒞.line 𝒞c hE₀ hEc hd href s (hI s) :=
  ⟨continuous_const, fun _ _ _ => continuous_const.add (continuous_subtype_val.mul continuous_const),
    fun _ _ _ _ _ _ _ _ _ _ _ => continuous_const.add ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const), fun _ _ _ => rfl⟩

end Facts

end RetainedUnit
end CoreLean

end
