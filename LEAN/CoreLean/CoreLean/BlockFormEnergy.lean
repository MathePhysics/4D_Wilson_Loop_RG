/-
`prop:block-form` of BALABAN_CORE.tex, the energy of the test field ("Now `⟨f, Δ_𝖺f⟩ = ⟨f, Δ(U)f⟩ + ⟨D^*_Uf, RD^*_Uf⟩ +
Σ_ca_c²|(Qf)(c)|²` … With \eqref{eq:test-field} we obtain `⟨f, Δ_𝖺f⟩ ≤ C_⋆𝗆`"), in abstract form:

* `neighbour_form` (the bound of `⟨f, Δ'(U)f⟩`): for nonnegative numbers `x_b`, weights `w_b`, sets `𝒩(b)` of at most `n`
  bonds, each bond in at most `n` of them, `w_b ≤ ρw_{b'}` for `b' ∈ 𝒩(b)`, and a coefficient `κ` with `κ(1 + ρ)n ≤ 2`:
  `Σ_bw_bx_bκΣ_{b'∈𝒩(b)}x_{b'} ≤ Σ_bw_bx_b²` (by `x_bx_{b'} ≤ ½(x_b² + x_{b'}²)`);
* `test_field_energy`: from `⟨f, Δ(U)f⟩ = ‖D_Uf‖² + ⟨f, Δ'f⟩` (`lem:hessian`), `‖D_Uf‖² ≤ 2‖∇_Uf‖²`,
  `|⟨f, Δ'f⟩| ≤ Σa₀⁴a_{j(b)}^{-2}|f(b)|²`, `⟨D^*f, RD^*f⟩ ≤ 4‖∇_Uf‖²`, `Σa_c²|Qf|² ≤ (9/4)𝗆`, and `cor:test-field`(i)
  (`Σa₀⁴a^{-2}|f|² ≤ 2C_φ²S`, `‖∇f‖² ≤ 128C_φ²S`, `S ≤ (1 + C_{1b})²𝗆`): `⟨f, Δ_𝖺f⟩ ≤ 2¹⁰C_φ²(1 + C_{1b})²𝗆 = C_⋆𝗆`.
-/
module

public import CoreLean.BlockForm

@[expose] public section

open Finset

noncomputable section

namespace CoreLean
namespace BlockForm

/-- **The bound of a form coupling neighbouring bonds.** -/
theorem neighbour_form {ι : Type*} [Fintype ι] [DecidableEq ι] (w x : ι → ℝ) (nb : ι → Finset ι) {n : ℕ} {ρ κ : ℝ}
    (hw : ∀ b, 0 ≤ w b) (hx : ∀ b, 0 ≤ x b) (hρ : 0 ≤ ρ) (hκ : 0 ≤ κ)
    (hcard : ∀ b, (nb b).card ≤ n) (hcard' : ∀ b', (univ.filter fun b => b' ∈ nb b).card ≤ n)
    (hwr : ∀ b, ∀ b' ∈ nb b, w b ≤ ρ * w b') (hsmall : κ * (1 + ρ) * n ≤ 2) :
    ∑ b, w b * x b * (κ * ∑ b' ∈ nb b, x b') ≤ ∑ b, w b * x b ^ 2 := by
  -- `x_bx_{b'} ≤ ½(x_b² + x_{b'}²)`
  have hpt : ∀ b, ∀ b' ∈ nb b, w b * x b * x b' ≤ (1 / 2) * (w b * x b ^ 2) + (1 / 2) * (ρ * (w b' * x b' ^ 2)) := by
    intro b b' hb'
    have h1 : w b * (x b * x b') ≤ w b * ((1 / 2) * (x b ^ 2 + x b' ^ 2)) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (x b - x b')]) (hw b)
    have h2 : w b * x b' ^ 2 ≤ ρ * w b' * x b' ^ 2 := mul_le_mul_of_nonneg_right (hwr b b' hb') (sq_nonneg _)
    calc w b * x b * x b' = w b * (x b * x b') := by ring
      _ ≤ w b * ((1 / 2) * (x b ^ 2 + x b' ^ 2)) := h1
      _ = (1 / 2) * (w b * x b ^ 2) + (1 / 2) * (w b * x b' ^ 2) := by ring
      _ ≤ (1 / 2) * (w b * x b ^ 2) + (1 / 2) * (ρ * w b' * x b' ^ 2) := by linarith
      _ = (1 / 2) * (w b * x b ^ 2) + (1 / 2) * (ρ * (w b' * x b' ^ 2)) := by ring
  have hS1 : ∑ b, w b * x b * (κ * ∑ b' ∈ nb b, x b') =
      κ * ∑ b, ∑ b' ∈ nb b, w b * x b * x b' := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ => ?_
    ring
  rw [hS1]
  have hS2 : ∑ b, ∑ b' ∈ nb b, w b * x b * x b' ≤
      ∑ b, ∑ b' ∈ nb b, ((1 / 2) * (w b * x b ^ 2) + (1 / 2) * (ρ * (w b' * x b' ^ 2))) :=
    Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun b' hb' => hpt b b' hb'
  have hA : ∑ b, ∑ b' ∈ nb b, (1 / 2) * (w b * x b ^ 2) ≤ (1 / 2) * n * ∑ b, w b * x b ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have : ((nb b).card : ℝ) ≤ n := by exact_mod_cast hcard b
    have h0 : 0 ≤ w b * x b ^ 2 := mul_nonneg (hw b) (sq_nonneg _)
    nlinarith
  have hB : ∑ b, ∑ b' ∈ nb b, (1 / 2) * (ρ * (w b' * x b' ^ 2)) ≤ (1 / 2) * ρ * n * ∑ b, w b * x b ^ 2 := by
    have e : ∑ b, ∑ b' ∈ nb b, (1 / 2) * (ρ * (w b' * x b' ^ 2)) =
        ∑ b', ((univ.filter fun b => b' ∈ nb b).card : ℝ) * ((1 / 2) * (ρ * (w b' * x b' ^ 2))) := by
      have e1 : ∀ b, ∑ b' ∈ nb b, (1 / 2) * (ρ * (w b' * x b' ^ 2)) =
          ∑ b', if b' ∈ nb b then (1 / 2) * (ρ * (w b' * x b' ^ 2)) else 0 := fun b => by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      simp only [e1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [e, Finset.mul_sum]
    refine Finset.sum_le_sum fun b' _ => ?_
    have : ((univ.filter fun b => b' ∈ nb b).card : ℝ) ≤ n := by exact_mod_cast hcard' b'
    have h0 : 0 ≤ (1 / 2) * (ρ * (w b' * x b' ^ 2)) := by
      have := mul_nonneg (hw b') (sq_nonneg (x b')); positivity
    have : ((univ.filter fun b => b' ∈ nb b).card : ℝ) * ((1 / 2) * (ρ * (w b' * x b' ^ 2))) ≤
        n * ((1 / 2) * (ρ * (w b' * x b' ^ 2))) := mul_le_mul_of_nonneg_right this h0
    linarith
  have hS0 : 0 ≤ ∑ b, w b * x b ^ 2 := Finset.sum_nonneg fun b _ => mul_nonneg (hw b) (sq_nonneg _)
  simp only [Finset.sum_add_distrib] at hS2
  have : ∑ b, ∑ b' ∈ nb b, w b * x b * x b' ≤ (1 / 2) * (1 + ρ) * n * ∑ b, w b * x b ^ 2 := by nlinarith
  calc κ * ∑ b, ∑ b' ∈ nb b, w b * x b * x b' ≤ κ * ((1 / 2) * (1 + ρ) * n * ∑ b, w b * x b ^ 2) :=
        mul_le_mul_of_nonneg_left this hκ
    _ = (κ * (1 + ρ) * n) / 2 * ∑ b, w b * x b ^ 2 := by ring
    _ ≤ 1 * ∑ b, w b * x b ^ 2 := mul_le_mul_of_nonneg_right (by linarith) hS0
    _ = ∑ b, w b * x b ^ 2 := one_mul _

/-- **The energy of the test field.** -/
theorem test_field_energy {E Dsq dp nab T2 T3 W S m Cφ C1 : ℝ} (hφ : 1 ≤ Cφ) (hC1 : 0 ≤ C1) (hm : 0 ≤ m)
    (hE : E = Dsq + dp + T2 + T3) (hD : Dsq ≤ 2 * nab) (hdp : |dp| ≤ W) (h2 : T2 ≤ 4 * nab) (h3 : T3 ≤ 9 / 4 * m)
    (hW : W ≤ 2 * Cφ ^ 2 * S) (hnab : nab ≤ 128 * Cφ ^ 2 * S) (hS : S ≤ (1 + C1) ^ 2 * m) :
    E ≤ 2 ^ 10 * Cφ ^ 2 * (1 + C1) ^ 2 * m := by
  have hW0 : 0 ≤ W := (abs_nonneg _).trans hdp
  have hC : 0 < Cφ ^ 2 := by positivity
  have hS0 : 0 ≤ S := by nlinarith
  have hdp' : dp ≤ W := (le_abs_self dp).trans hdp
  have h1 : E ≤ (6 * 128 + 2) * Cφ ^ 2 * S + 9 / 4 * m := by nlinarith
  have h2' : (6 * 128 + 2) * Cφ ^ 2 * S ≤ (6 * 128 + 2) * Cφ ^ 2 * ((1 + C1) ^ 2 * m) :=
    mul_le_mul_of_nonneg_left hS (by positivity)
  have hk := energy_constant hφ hC1
  have h4 : ((6 * 128 + 2) * Cφ ^ 2 * (1 + C1) ^ 2 + 9 / 4) * m ≤ 2 ^ 10 * Cφ ^ 2 * (1 + C1) ^ 2 * m :=
    mul_le_mul_of_nonneg_right hk hm
  nlinarith

end BlockForm
end CoreLean

end
