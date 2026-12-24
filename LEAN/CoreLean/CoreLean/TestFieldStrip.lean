/-
`cor:test-field`(i) of BALABAN_CORE.tex, the term of a bond `c` in `(D_{U,κ}(𝓕ν)_μ)(x)` ("`λ` bounds a strip of at most `9a_c/a₀`
plaquettes of `Ω_{j(c)-1}` …, `U(λ)` is a product of conjugates of the holonomies of these plaquettes and of their inverses,
and `|U(λ) - id| ≤ 9L²ε_pa₀/a_c`. Since `|(Ad_W - 1)Z| ≤ 2√N|W - id||Z|` … and since `18√NL²ε_p ≤ 1`, the term is at most
`2C_φa_c^{-1}|ν(c)|`"):

* `hs_prod_sub_one_le`: `|W₁⋯W_m - id| ≤ Σ|W_k - id|` for unitary matrices (`hs_mul_sub_one_le`, `lem:norms`(ii));
* `strip_holonomy`: `m ≤ 9a_c/a₀` factors, each `|W_k - id| ≤ L²ε_p(a₀/a_c)²`: `|U(λ) - id| ≤ 9L²ε_pa₀/a_c`;
* `term_bound`: `|φ(b') - φ(b)|/a₀·|ν| + |φ(b)|/a₀·2√N·9L²ε_p(a₀/a_c)|ν| ≤ 2C_φa_c^{-1}|ν|` from `lem:bumps`(ii)
  (`|φ| ≤ C_φ`, `|φ(b') - φ(b)| ≤ C_φa₀/a_c`) and `18√NL²ε_p ≤ 1`.
-/
module

public import CoreLean.CubeGauge

@[expose] public section

open Matrix

noncomputable section

namespace CoreLean
namespace TestFieldStrip

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`|W₁⋯W_m - id| ≤ Σ|W_k - id|`** for unitary matrices. -/
theorem hs_prod_sub_one_le (l : List Mat) (hl : ∀ W ∈ l, W ∈ unitaryGroup (Fin N) ℂ) :
    hs (l.prod - 1) ≤ (l.map fun W => hs (W - 1)).sum := by
  induction l with
  | nil => simp [hs, hs2, ntr]
  | cons W l ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons]
    have hprod : l.prod ∈ unitaryGroup (Fin N) ℂ := by
      have : ∀ W ∈ l, W ∈ unitaryGroup (Fin N) ℂ := fun W hW => hl W (List.mem_cons_of_mem _ hW)
      clear ih hl
      induction l with
      | nil => exact one_mem _
      | cons V l ih' =>
        rw [List.prod_cons]
        exact mul_mem (this V List.mem_cons_self) (ih' fun U hU => this U (List.mem_cons_of_mem _ hU))
    have h := hs_mul_sub_one_le W l.prod hprod
    have := ih fun V hV => hl V (List.mem_cons_of_mem _ hV)
    linarith

/-- **The holonomy of the strip.** -/
theorem strip_holonomy (l : List Mat) (hl : ∀ W ∈ l, W ∈ unitaryGroup (Fin N) ℂ) {L εp a0 ac : ℝ} (ha0 : 0 < a0)
    (hac : 0 < ac) (hlen : (l.length : ℝ) ≤ 9 * ac / a0) (hW : ∀ W ∈ l, hs (W - 1) ≤ L ^ 2 * εp * (a0 / ac) ^ 2)
    (hε : 0 ≤ L ^ 2 * εp) : hs (l.prod - 1) ≤ 9 * L ^ 2 * εp * (a0 / ac) := by
  refine (hs_prod_sub_one_le l hl).trans ?_
  have h1 : (l.map fun W => hs (W - 1)).sum ≤ l.length * (L ^ 2 * εp * (a0 / ac) ^ 2) := by
    have := List.sum_le_card_nsmul (l.map fun W => hs (W - 1)) (L ^ 2 * εp * (a0 / ac) ^ 2)
      (fun x hx => by
        obtain ⟨W, hW', rfl⟩ := List.mem_map.1 hx
        exact hW W hW')
    simpa [nsmul_eq_mul] using this
  refine h1.trans ?_
  have hX : 0 ≤ L ^ 2 * εp * (a0 / ac) ^ 2 := by positivity
  calc (l.length : ℝ) * (L ^ 2 * εp * (a0 / ac) ^ 2) ≤ 9 * ac / a0 * (L ^ 2 * εp * (a0 / ac) ^ 2) :=
        mul_le_mul_of_nonneg_right hlen hX
    _ = 9 * L ^ 2 * εp * (a0 / ac) := by field_simp

/-- **The term of a bond in the differences of `𝓕ν`.** -/
theorem term_bound {Cφ a0 ac sN L εp dφ φb nν t1 t2 : ℝ} (ha0 : 0 < a0) (hac : 0 < ac) (hCφ : 0 ≤ Cφ)
    (hν : 0 ≤ nν) (hsN : 0 ≤ sN) (hdφ : |dφ| ≤ Cφ * a0 / ac) (hφb : |φb| ≤ Cφ)
    (h1 : t1 ≤ |dφ| / a0 * nν) (h2 : t2 ≤ |φb| / a0 * (2 * sN * (9 * L ^ 2 * εp * (a0 / ac))) * nν)
    (hsmall : 18 * sN * L ^ 2 * εp ≤ 1) (hε : 0 ≤ L ^ 2 * εp) :
    t1 + t2 ≤ 2 * Cφ * ac⁻¹ * nν := by
  have e1 : |dφ| / a0 * nν ≤ Cφ * ac⁻¹ * nν := by
    have : |dφ| / a0 ≤ Cφ * ac⁻¹ := by
      rw [div_le_iff₀ ha0]; calc |dφ| ≤ Cφ * a0 / ac := hdφ
        _ = Cφ * ac⁻¹ * a0 := by ring
    exact mul_le_mul_of_nonneg_right this hν
  have e2 : |φb| / a0 * (2 * sN * (9 * L ^ 2 * εp * (a0 / ac))) * nν ≤ Cφ * ac⁻¹ * nν := by
    have hq : |φb| / a0 * (2 * sN * (9 * L ^ 2 * εp * (a0 / ac))) = |φb| * (18 * sN * L ^ 2 * εp) * ac⁻¹ := by
      field_simp
      ring
    rw [hq]
    have : |φb| * (18 * sN * L ^ 2 * εp) ≤ Cφ := by
      have h0 : 0 ≤ 18 * sN * L ^ 2 * εp := by
        have : 0 ≤ sN * (L ^ 2 * εp) := mul_nonneg hsN hε
        nlinarith
      calc |φb| * (18 * sN * L ^ 2 * εp) ≤ Cφ * 1 := mul_le_mul hφb hsmall h0 hCφ
        _ = Cφ := mul_one _
    have hi : 0 ≤ ac⁻¹ := inv_nonneg.2 hac.le
    nlinarith [mul_le_mul_of_nonneg_right this (mul_nonneg hi hν)]
  linarith

end TestFieldStrip
end CoreLean

end
