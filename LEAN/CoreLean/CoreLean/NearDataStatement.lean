module

public import CoreLean.NearDataMain
public import CoreLean.NearDataArith

@[expose] public section

/-! # `lem:near-data-differences`: the statement

BALABAN_CORE.tex (`7b1bc7ee4571`), `lem:near-data-differences`, the three bounds `eq:near-data-differences`
(see `NearDataMain` for the proof and the reading of the hypotheses): there are `c_nd > 0` and `C_nd ⩾ 0`, depending on
`L` (through `h₀`), `G` and the exponent `β`, such that for the minimal sequence of `□₀` of an order `1 ⩽ j ⩽ n`, a form
`𝐀` with values in `𝔤^c` and `eq:near-field` (the number `α`, the exponent `β`), a gauge form `𝔥` with values in `𝔤^c` and
the bounds `eq:cube-gauge` on `□^{∼4}` and `‖𝔥‖_{∞,*} ⩽ γ` (`γ = C₁₇M(1 + 2b)α'₀` at the gauge of `prop:cube-gauge`, with
`β = β_d ⩽ β_b`), `α_* ≔ α + γ ⩽ c_nd`, and the four layer bonds `c, c + e, c + e', c + e + e'` of the scale `j`
(`e = a_je_μ`, `e' = a_je_ν`) whose first end `p` lies within `Ma_n − 7a_j` of `□^{∼3}`:
`‖B(c)‖ ⩽ C_nd(a_j/a_n)α_*`, `‖B(c + e) − B(c)‖ ⩽ C_nd(a_j/a_n)²α_*`, and
`‖B(c + e + e') − B(c + e) − B(c + e') + B(c)‖ ⩽ C_nd(a_j/a_n)^{2+β}α_*`.
* `near_data_differences`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational StepCubes WalkLocal PairConcrete
  SequenceOperators LatticePaths RetainedGauge BlockFormDirichlet NearDataPsi

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`lem:near-data-differences`, `eq:near-data-differences`** (see the module documentation). -/
theorem near_data_differences (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (h₀ : ℕ) (hh : 1 ≤ h₀)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) :
    ∃ c_nd C_nd : ℝ, 0 < c_nd ∧ 0 ≤ C_nd ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), hS S = h₀ → 2 ≤ Q.P.R₂ →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.P.ϱ ≤ Q.layer.ϱb → 2 ≤ S.mT →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) (j : ℕ) (hj : j ≤ S.k), 1 ≤ j → j ≤ n →
    ∀ (h A : Form1 N (SequenceAverages.N0 S)), (∀ μ x, A μ x ∈ G.lieC) → (∀ μ x, h μ x ∈ G.lieC) →
    ∀ {α γ : ℝ}, 0 ≤ α → 0 ≤ γ → α + γ ≤ c_nd →
      -- `eq:near-field`
      sp S.L S.k n * sup1On S (cube0 S n k) A ≤ α →
      sp S.L S.k n ^ 2 * supGradOn S (cube0 S n k) (fun _ _ => 1) A ≤ α →
      sp S.L S.k n ^ 2 * holderGradOn S (cube0 S n k) n (fun _ _ => 1) β A ≤ α →
      -- `eq:cube-gauge` and `‖𝔥‖_{∞,*}`
      sp S.L S.k (n + 1) * sup1On S (cube4 S n k) h ≤ γ →
      sp S.L S.k (n + 1) ^ 2 * supGradOn S (cube4 S n k) (fun _ _ => 1) h ≤ γ →
      sp S.L S.k (n + 1) ^ 2 * holderGradOn S (cube4 S n k) (n + 1) (fun _ _ => 1) β h ≤ γ →
      landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (fun _ _ => 1)
        (fun _ => 1) h ≤ γ →
    ∀ (c₁ c₂ c₃ c₄ : LBond (nearT S Q n k j hj)) (μ ν : Fin 4),
      c₁.scale = j → c₂.scale = j → c₃.scale = j → c₄.scale = j →
      c₂.val.2.2 = c₁.val.2.2 → c₃.val.2.2 = c₁.val.2.2 → c₄.val.2.2 = c₁.val.2.2 →
      c₂.val.2.1 = c₁.val.2.1 + (nearT S Q n k j hj).ef ((S.L ^ j) • unit (SequenceAverages.N0 (nearT S Q n k j hj)) μ) →
      c₃.val.2.1 = c₁.val.2.1 + (nearT S Q n k j hj).ef ((S.L ^ j) • unit (SequenceAverages.N0 (nearT S Q n k j hj)) ν) →
      c₄.val.2.1 = c₁.val.2.1 + (nearT S Q n k j hj).ef ((S.L ^ j) • unit (SequenceAverages.N0 (nearT S Q n k j hj)) μ +
        (S.L ^ j) • unit (SequenceAverages.N0 (nearT S Q n k j hj)) ν) →
      (∃ z₀ ∈ cube3 S n k, dist c₁.val.2.1 z₀ + 7 * sp S.L S.k j < gridSide S (S.L ^ S.mM) n) →
      ‖nearB Q n k j hj h A c₁‖ ≤ C_nd * (sp S.L S.k j / sp S.L S.k n) * (α + γ) ∧
      ‖nearB Q n k j hj h A c₂ - nearB Q n k j hj h A c₁‖ ≤ C_nd * (sp S.L S.k j / sp S.L S.k n) ^ 2 * (α + γ) ∧
      ‖nearB Q n k j hj h A c₄ - nearB Q n k j hj h A c₂ - nearB Q n k j hj h A c₃ + nearB Q n k j hj h A c₁‖ ≤
        C_nd * (sp S.L S.k j / sp S.L S.k n) ^ (2 + β) * (α + γ) := by
  obtain ⟨s₀, C, hs₀, hC, hraw⟩ := near_data_raw G hG hGc h₀ hh
  refine ⟨min (s₀ / 10) (1 / 128), 2904 * C, lt_min (by positivity) (by norm_num), by positivity, ?_⟩
  intro S Q hSh hR₂2 hM hϱ hmT n hn k j hj hj1 hjn h A hAl hhl α γ hα hγ hαγ hA0 hA1 hA2 hh0 hh1 hh2 hland
    c₁ c₂ c₃ c₄ μ ν hs1 hs2 hs3 hs4 hμ2 hμ3 hμ4 hp2 hp3 hp4 hgeo
  have ha := a0_pos S
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  have hspn1 := Lattices.sp_pos (k := S.k) S.Lpos (n + 1)
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hαγ1 : α + γ ≤ 1 / 128 := hαγ.trans (min_le_right _ _)
  have hαγs : α + γ ≤ s₀ / 10 := hαγ.trans (min_le_left _ _)
  have hα1 : α ≤ 1 / 128 := by linarith only [hαγ1, hγ]
  have hγ1 : γ ≤ 1 / 128 := by linarith only [hαγ1, hα]
  have ha0n : a0 S ≤ sp S.L S.k n := by
    have := sp_mono (S := S) (Nat.zero_le n)
    simpa [sp, SequenceAverages.a0] using this
  have hjn' : sp S.L S.k j ≤ sp S.L S.k n := sp_mono (S := S) hjn
  have hnn1 : sp S.L S.k n ≤ sp S.L S.k (n + 1) := sp_mono (S := S) (Nat.le_succ n)
  have ha0j : a0 S ≤ sp S.L S.k j := by
    have := sp_mono (S := S) (Nat.zero_le j)
    simpa [sp, SequenceAverages.a0] using this
  -- `A(𝐀)` has values in `𝔤^c` on the bonds of `□₀`
  have H : NearYHyp (G := G) Q n hn k h A := by
    refine ⟨hAl, hhl, fun μ' x hx => ?_, hland.trans (by linarith only [hγ1])⟩
    have h1 := norm_le_sup1On S (X := cube0 S n k) A hx
    have h2 : sup1On S (cube0 S n k) A ≤ α / sp S.L S.k n := by rw [le_div_iff₀ hspn]; linarith only [hA0]
    have h3 : a0 S * (α / sp S.L S.k n) ≤ α := by
      rw [mul_div_assoc', div_le_iff₀ hspn]; nlinarith only [ha0n, hα, ha]
    nlinarith only [h1, h2, h3, hα1, ha]
  -- `a_jD₀ ⩽ s₀`
  have hDs : sp S.L S.k j * (9 * (α / sp S.L S.k n) + γ / sp S.L S.k (n + 1)) ≤ s₀ := by
    have h1 : γ / sp S.L S.k (n + 1) ≤ γ / sp S.L S.k n := div_le_div_of_nonneg_left hγ hspn hnn1
    have h2 : sp S.L S.k j * (9 * (α / sp S.L S.k n) + γ / sp S.L S.k n) ≤ 9 * (α + γ) := by
      rw [show sp S.L S.k j * (9 * (α / sp S.L S.k n) + γ / sp S.L S.k n) =
        sp S.L S.k j / sp S.L S.k n * (9 * α + γ) by field_simp]
      have hx1 : sp S.L S.k j / sp S.L S.k n ≤ 1 := (div_le_one hspn).2 hjn'
      have hx0 : 0 ≤ sp S.L S.k j / sp S.L S.k n := by positivity
      nlinarith only [hx1, hx0, hα, hγ]
    have h3 : sp S.L S.k j * (9 * (α / sp S.L S.k n) + γ / sp S.L S.k (n + 1)) ≤
        sp S.L S.k j * (9 * (α / sp S.L S.k n) + γ / sp S.L S.k n) :=
      mul_le_mul_of_nonneg_left (by linarith only [h1]) hspj.le
    linarith only [h3, h2, hαγs, hs₀]
  obtain ⟨b1, b2, b3⟩ := hraw S Q hSh hR₂2 hM hϱ hmT n hn k j hj hj1 hjn h A H hα hγ hβ0 hα1 hγ1 hA0 hA1 hA2
    hh0 hh1 hh2 c₁ c₂ c₃ c₄ μ ν hs1 hs2 hs3 hs4 hμ2 hμ3 hμ4 hp2 hp3 hp4 hgeo hDs
  -- the arithmetic
  have hm : ((S.L ^ j : ℕ) : ℝ) * a0 S = sp S.L S.k j := by
    rw [WalkFamilies.sp_eq_a0 (S := S) j]; push_cast; ring
  have hLn : (0 : ℝ) < (S.L : ℝ) ^ n := pow_pos (by exact_mod_cast S.Lpos) n
  have hLn1 : (S.L : ℝ) ^ n ≤ (S.L : ℝ) ^ (n + 1) :=
    pow_le_pow_right₀ (by exact_mod_cast S.Lpos) (Nat.le_succ n)
  have hx : ((S.L ^ j : ℕ) : ℝ) / (S.L : ℝ) ^ n = sp S.L S.k j / sp S.L S.k n := by
    rw [WalkFamilies.sp_eq_a0 (S := S) j, WalkFamilies.sp_eq_a0 (S := S) n]
    push_cast
    field_simp
  obtain ⟨f1, f2, f3⟩ := NearDataArith.near_data_arith (a := sp S.L S.k j) (an := sp S.L S.k n)
    (an1 := sp S.L S.k (n + 1)) (a0 := a0 S) (m := ((S.L ^ j : ℕ) : ℝ)) (Ln := (S.L : ℝ) ^ n)
    (Ln1 := (S.L : ℝ) ^ (n + 1)) (C := C) (α := α) (γ := γ) (β := β) ha ha0j hjn' hnn1 hm (by positivity) hLn hLn1 hx hC
    hα hγ (by linarith only [hαγ1]) hβ0 hβ2
  exact ⟨b1.trans f1, b2.trans f2, b3.trans f3⟩

end RetainedSmallField
end CoreLean

end
