/-
`lem:average-kernels` of BALABAN_CORE.tex, continued: constants uniform in the direction of the bond.

Part 5 of the declarations of `RelativeAverageKernels`, which imports all parts; the parts are a linear chain in the
original order.
-/
module

public import CoreLean.RelativeAverageKernelsHolo

@[expose] public section

open Matrix NormedSpace Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RelativeAverage

open LatticePaths LatticeKappa RegularAverages BlockPaths AverageHolo MeanTransports AxialReference
  AxialStraightLattice BoxGeometry StraightExtension

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Constants uniform in the direction of the bond -/

/-- **(v) and (vi) of `prop:relative-average` with constants uniform in `μ`** (a minimum and maxima over the four
directions of the constants of `relative_average_box`). -/
theorem relative_average_box_uniform (h : ℕ) :
    ∃ c C₀ C₁ C₂ C₃ : ℝ, 0 < c ∧ 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
      ∀ (μ : Fin 4) {n : ℕ} [NeZero n] (U : Config N n), U.IsGaugeField → 4 * h + 4 ≤ n → ∀ (y : Site n)
        [DecidablePred (InBoxB y h μ)] (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ c → α₁ ≤ c →
        (∀ μ' ν' z, PlaqIn (boxR y (loD h) (hiD h μ μ)) μ' ν' z →
          hs (((plaq U μ' ν' z : GLN) : Mat) - 1) ≤ α₀) →
        ∀ A' : Fin 4 → Site n → Mat, (∀ ρ z, BoxBond y h μ ρ z → ‖A' ρ z‖ ≤ α₁) →
        ∀ B : Fin 4 → Site n → Mat,
          ‖((2 * h + 1 : ℕ) : ℂ) • Qlin (moveC U A') y μ h B - Q0L (moveC U A') y μ h B‖ ≤
            C₀ * (α₀ + α₁) * ‖restrictF B (InBoxB y h μ)‖ ∧
          ‖((2 * h + 1 : ℕ) : ℂ) • Qlin (moveC U A') y μ h B‖ ≤ C₁ * ‖restrictF B (InBoxB y h μ)‖ ∧
          (‖restrictF B (InBoxB y h μ)‖ < c →
            ‖Crem (moveC U A') B y μ h‖ ≤ C₂ * ‖restrictF B (InBoxB y h μ)‖ ^ 2 ∧
            ∀ δ, ‖fderiv ℂ (fun B' => Crem (moveC U A') B' y μ h) B δ‖ ≤
              C₃ * ‖restrictF B (InBoxB y h μ)‖ * ‖restrictF δ (InBoxB y h μ)‖) := by
  choose cb C0 C1 C2 C3 hcb hC0 hC1 hC2 hC3 hbox using fun μ : Fin 4 => relative_average_box (N := N) h μ
  set c := Finset.univ.inf' Finset.univ_nonempty cb
  set C₀ := Finset.univ.sup' Finset.univ_nonempty C0
  set C₁ := Finset.univ.sup' Finset.univ_nonempty C1
  set C₂ := Finset.univ.sup' Finset.univ_nonempty C2
  set C₃ := Finset.univ.sup' Finset.univ_nonempty C3
  have hc : ∀ μ, c ≤ cb μ := fun μ => Finset.inf'_le _ (Finset.mem_univ μ)
  have h0 : ∀ μ, C0 μ ≤ C₀ := fun μ => Finset.le_sup' _ (Finset.mem_univ μ)
  have h1 : ∀ μ, C1 μ ≤ C₁ := fun μ => Finset.le_sup' _ (Finset.mem_univ μ)
  have h2 : ∀ μ, C2 μ ≤ C₂ := fun μ => Finset.le_sup' _ (Finset.mem_univ μ)
  have h3 : ∀ μ, C3 μ ≤ C₃ := fun μ => Finset.le_sup' _ (Finset.mem_univ μ)
  refine ⟨c, C₀, C₁, C₂, C₃, (Finset.lt_inf'_iff _).2 fun μ _ => hcb μ, (hC0 0).trans (h0 0),
    (hC1 0).trans (h1 0), (hC2 0).trans (h2 0), (hC3 0).trans (h3 0), ?_⟩
  intro μ n _ U hU hn y _ α₀ α₁ hα₀ hα₁ hα₀c hα₁c hplq A' hA B
  obtain ⟨e1, e2, e3⟩ := hbox μ U hU hn y α₀ α₁ hα₀ hα₁ (hα₀c.trans (hc μ)) (hα₁c.trans (hc μ)) hplq A' hA B
  have hR := norm_nonneg (restrictF B (InBoxB y h μ))
  refine ⟨e1.trans ?_, e2.trans (mul_le_mul_of_nonneg_right (h1 μ) hR), fun hB => ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h0 μ) (by positivity)) hR
  · obtain ⟨f1, f2⟩ := e3 (hB.trans_le (hc μ))
    refine ⟨f1.trans (mul_le_mul_of_nonneg_right (h2 μ) (by positivity)), fun δ => (f2 δ).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h3 μ) hR) (norm_nonneg _)

/-- **(vii) of `prop:relative-average` for `Q` with constants uniform in `μ`**. -/
theorem relative_average_vii_box_uniform (h : ℕ) :
    ∃ c C₁ : ℝ, 0 < c ∧ 0 ≤ C₁ ∧
      ∀ (μ : Fin 4) {n : ℕ} [NeZero n] (U : Config N n), U.IsGaugeField → 4 * h + 4 ≤ n → ∀ (y : Site n)
        [DecidablePred (InBoxB y h μ)] (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ c → α₁ ≤ c →
        (∀ μ' ν' z, PlaqIn (boxR y (loD h) (hiD h μ μ)) μ' ν' z →
          hs (((plaq U μ' ν' z : GLN) : Mat) - 1) ≤ α₀) →
        ∀ A'₁ A'₂ : Fin 4 → Site n → Mat, (∀ ρ z, BoxBond y h μ ρ z → ‖A'₁ ρ z‖ ≤ α₁) →
        (∀ ρ z, BoxBond y h μ ρ z → ‖A'₂ ρ z‖ ≤ α₁) → ∀ B : Fin 4 → Site n → Mat,
          ‖((2 * h + 1 : ℕ) : ℂ) • Qlin (moveC U A'₁) y μ h B - ((2 * h + 1 : ℕ) : ℂ) • Qlin (moveC U A'₂) y μ h B‖
            ≤ C₁ * ‖restrictF (A'₁ - A'₂) (InBoxB y h μ)‖ * ‖restrictF B (InBoxB y h μ)‖ := by
  choose c7 C7 hc7 hC7 h7 using fun μ : Fin 4 => relative_average_vii_box (N := N) h μ
  set c := Finset.univ.inf' Finset.univ_nonempty c7
  set C₁ := Finset.univ.sup' Finset.univ_nonempty C7
  have hc : ∀ μ, c ≤ c7 μ := fun μ => Finset.inf'_le _ (Finset.mem_univ μ)
  have hC : ∀ μ, C7 μ ≤ C₁ := fun μ => Finset.le_sup' _ (Finset.mem_univ μ)
  refine ⟨c, C₁, (Finset.lt_inf'_iff _).2 fun μ _ => hc7 μ, (hC7 0).trans (hC 0), ?_⟩
  intro μ n _ U hU hn y _ α₀ α₁ hα₀ hα₁ hα₀c hα₁c hplq A'₁ A'₂ hA₁ hA₂ B
  refine (h7 μ U hU hn y α₀ α₁ hα₀ hα₁ (hα₀c.trans (hc μ)) (hα₁c.trans (hc μ)) hplq A'₁ A'₂ hA₁ hA₂ B).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC μ) (norm_nonneg _)) (norm_nonneg _)

/-- **(vi) of `prop:relative-average` for the site factors with constants uniform in `μ` and in the end**. -/
theorem relative_average_site_uniform (h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ (μ : Fin 4) (b : Bool) {n : ℕ} [NeZero n] (U : Config N n), U.IsGaugeField → 4 * h + 4 ≤ n →
        ∀ (y : Site n) (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ c → α₁ ≤ c →
        (∀ μ' ν' z, PlaqIn (boxR y (loD h) (hiD h μ μ)) μ' ν' z →
          hs (((plaq U μ' ν' z : GLN) : Mat) - 1) ≤ α₀) →
        ∀ A' : Fin 4 → Site n → Mat, (∀ ρ z, BoxBond y h μ ρ z → ‖A' ρ z‖ ≤ α₁) →
        ∀ (B : Fin 4 → Site n → Mat) [DecidablePred (Bm (ofs y (endW h μ b)) h)],
          ‖restrictF B (Bm (ofs y (endW h μ b)) h)‖ < c →
          ‖sExp (moveC U A') B (ofs y (endW h μ b)) h‖ ≤ C * ‖restrictF B (Bm (ofs y (endW h μ b)) h)‖ := by
  choose cs Cs hcs hCs hsite using fun p : Fin 4 × Bool =>
    relative_average_site (N := N) h p.1 (w := endW h p.1 p.2)
      (by simp only [endW]; split_ifs; exacts [Or.inr rfl, Or.inl rfl])
  set c := Finset.univ.inf' Finset.univ_nonempty cs
  set C := Finset.univ.sup' Finset.univ_nonempty Cs
  have hc : ∀ p, c ≤ cs p := fun p => Finset.inf'_le _ (Finset.mem_univ p)
  have hC : ∀ p, Cs p ≤ C := fun p => Finset.le_sup' _ (Finset.mem_univ p)
  refine ⟨c, C, (Finset.lt_inf'_iff _).2 fun p _ => hcs p, (hCs (0, false)).trans (hC _), ?_⟩
  intro μ b n _ U hU hn y α₀ α₁ hα₀ hα₁ hα₀c hα₁c hplq A' hA B _ hB
  refine (hsite (μ, b) U hU hn y α₀ α₁ hα₀ hα₁ (hα₀c.trans (hc _)) (hα₁c.trans (hc _)) hplq A' hA B
    (hB.trans_le (hc _))).trans ?_
  exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)


/-- **(vii) of `prop:relative-average` for `Q'` with constants uniform in `μ`**. -/
theorem relative_average_vii_Q'_uniform (h : ℕ) :
    ∃ c C₁ : ℝ, 0 < c ∧ 0 ≤ C₁ ∧
      ∀ (μ : Fin 4) {n : ℕ} [NeZero n] (U : Config N n), U.IsGaugeField → 4 * h + 4 ≤ n → ∀ (y : Site n)
        [DecidablePred (InBoxB y h μ)] (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ c → α₁ ≤ c →
        (∀ μ' ν' z, PlaqIn (boxR y (loD h) (hiD h μ μ)) μ' ν' z →
          hs (((plaq U μ' ν' z : GLN) : Mat) - 1) ≤ α₀) →
        ∀ A'₁ A'₂ : Fin 4 → Site n → Mat, (∀ ρ z, BoxBond y h μ ρ z → ‖A'₁ ρ z‖ ≤ α₁) →
        (∀ ρ z, BoxBond y h μ ρ z → ‖A'₂ ρ z‖ ≤ α₁) → ∀ lam : Site n → Mat,
          ‖blockAvg (moveC U A'₁) lam y h - blockAvg (moveC U A'₂) lam y h‖ ≤
            C₁ * ‖restrictF (A'₁ - A'₂) (InBoxB y h μ)‖ * ‖lam‖ := by
  choose cq Cq hcq hCq hq using fun μ : Fin 4 => relative_average_vii_Q' (N := N) h μ
  set c := Finset.univ.inf' Finset.univ_nonempty cq
  set C₁ := Finset.univ.sup' Finset.univ_nonempty Cq
  have hc : ∀ μ, c ≤ cq μ := fun μ => Finset.inf'_le _ (Finset.mem_univ μ)
  have hC : ∀ μ, Cq μ ≤ C₁ := fun μ => Finset.le_sup' _ (Finset.mem_univ μ)
  refine ⟨c, C₁, (Finset.lt_inf'_iff _).2 fun μ _ => hcq μ, (hCq 0).trans (hC 0), ?_⟩
  intro μ n _ U hU hn y _ α₀ α₁ hα₀ hα₁ hα₀c hα₁c hplq A'₁ A'₂ hA₁ hA₂ lam
  refine (hq μ U hU hn y α₀ α₁ hα₀ hα₁ (hα₀c.trans (hc μ)) (hα₁c.trans (hc μ)) hplq A'₁ A'₂ hA₁ hA₂ lam).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC μ) (norm_nonneg _)) (norm_nonneg _)

/-- **`𝓜_𝐔(B)(c)` within `1` of `id`, with a constant uniform in `μ`**. -/
theorem relAvg_near_uniform (h : ℕ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (μ : Fin 4) {n : ℕ} [NeZero n] (U : Config N n), U.IsGaugeField → 4 * h + 4 ≤ n → ∀ (y : Site n)
        [DecidablePred (InBoxB y h μ)] (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ c → α₁ ≤ c →
        (∀ μ' ν' z, PlaqIn (boxR y (loD h) (hiD h μ μ)) μ' ν' z →
          hs (((plaq U μ' ν' z : GLN) : Mat) - 1) ≤ α₀) →
        ∀ A' : Fin 4 → Site n → Mat, (∀ ρ z, BoxBond y h μ ρ z → ‖A' ρ z‖ ≤ α₁) →
        ∀ B : Fin 4 → Site n → Mat, ‖restrictF B (InBoxB y h μ)‖ < c →
          ‖((relAvg (moveC U A') B y μ h : GLN) : Mat) - 1‖ < 1 := by
  choose cr hcr hnear using fun μ : Fin 4 => relAvg_near (N := N) h μ
  set c := Finset.univ.inf' Finset.univ_nonempty cr
  have hc : ∀ μ, c ≤ cr μ := fun μ => Finset.inf'_le _ (Finset.mem_univ μ)
  refine ⟨c, (Finset.lt_inf'_iff _).2 fun μ _ => hcr μ, ?_⟩
  intro μ n _ U hU hn y _ α₀ α₁ hα₀ hα₁ hα₀c hα₁c hplq A' hA B hB
  exact hnear μ U hU hn y α₀ α₁ hα₀ hα₁ (hα₀c.trans (hc μ)) (hα₁c.trans (hc μ)) hplq A' hA B (hB.trans_le (hc μ))

end RelativeAverage
end CoreLean

end
