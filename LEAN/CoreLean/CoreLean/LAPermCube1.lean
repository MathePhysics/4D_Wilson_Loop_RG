module

public import CoreLean.LACubeReal
public import CoreLean.LACubeGeom
public import CoreLean.LACubeParts
public import CoreLean.LACubeScale
public import CoreLean.LAScaleSmall
public import Mathlib.Topology.UniformSpace.Ascoli

@[expose] public section

/-! # The box terms of `𝖪_□` at real fields

BALABAN_CORE.tex, `lem:permuted-grid-maps`, through `eq:cube-box-real`. For the data of a cube with a `𝔤`-valued field `𝓗` and a
`𝔤`-valued form `A'`, every contributing term `τ` of `𝖪_□` has the box term
`𝖼^{Z_τ}_τ = ∫₀¹ ∂_r F^{Z_τ}(e^{ia₀(t + rζ_□)𝓗}𝐔)|_{r = 0} dt`, where the configurations with `|r| ≤ 1` are small on `Z_τ` in a gauge,
with one number `ρ min{1, α₀, α₁}` for all terms (`cube_terms_box_real`, `cube_terms_box_real_action`, with the geometry of
`KCube_differentiable`).
* `cube_real_facts`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]

/-- **The box terms of `𝖪_□` at real fields** (see the module documentation). -/
theorem cube_real_facts (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ a ρ₀ Cct : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < ρ₀ ∧ 0 < Cct ∧ ∀ (D : CubeTermsData hG R₀ P₀ c₀),
      (∀ b, D.A' b ∈ G.lie) → (∀ μ x, D.H μ x ∈ G.lie) →
    ∀ {n : ℕ} (hn : n + 1 ≤ D.S.k), 27 ≤ D.S.R → D.S.Ω (n + 2) = ∅ → 15 ≤ D.S.L →
    ∀ (OD : OldTermData D.S n) (hDm : D.m < n + 1) (hgood : IsGood D.S D.m D.k),
      D.ζ = zetaSite (S := D.S) (n := n) (some ⟨⟨D.m, hDm⟩, ⟨D.k, hgood⟩⟩) →
    ∀ (E : ℕ → TermFamily (N := N) D.S)
      (cZ : ∀ (τ : OldTerm D.S) (hj : τ.scale ≤ D.S.k), ZoneChart D.S D.Q (box D.S n τ) τ.scale hj),
    ∀ {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
      (∀ j, 1 ≤ j → j ≤ n → ∃ (E₀ κ : ℝ) (T : OldFamily (S := D.S) D.Q j α₀ α₁ E₀ κ), E j = T.E) →
      1 ≤ (D.S.L : ℝ) ^ OD.Nt * min α₀ α₁ →
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ → Cct * (D.η + D.γ₀) ≤ ρ →
    ∀ (τ : OldTerm D.S) (hτ : InKCube OD ⟨D.m, hDm⟩ ⟨D.k, hgood⟩ τ),
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, |r| ≤ 1 →
        ∃ v B, SmallInGauge D.Q (box D.S n τ) τ.scale hτ.2.2.1 (ρ * min 1 (min α₀ α₁))
          (expMul (aC D.S) (fun ν y => ((t + r * D.ζ y : ℝ) : ℂ) • D.H ν y)
            (pairConfig D.S (cubeMkPair D.m D.k D.A' D.U D.J))) v B) ∧
      boxInt D.Q (box D.S n τ) hτ.2.2.1 (boxFn E τ hτ.2.2.1 (cZ τ hτ.2.2.1)) D.h
          (cubeAp D.S D.m D.k D.Θ D.H) (cubeFieldA D.S D.Θ D.ζ D.H) =
        ∫ t in (0 : ℝ)..1, deriv (fun r : ℝ => boxF D.Q (box D.S n τ) τ.scale hτ.2.2.1 (ρ * min 1 (min α₀ α₁))
          (boxFn E τ hτ.2.2.1 (cZ τ hτ.2.2.1)) (expMul (aC D.S) (fun ν y => ((t + r * D.ζ y : ℝ) : ℂ) • D.H ν y)
            (pairConfig D.S (cubeMkPair D.m D.k D.A' D.U D.J)))) 0 := by
  obtain ⟨c₀₁, a₁, C₁, r₁, c', hc₀₁, ha₁, hC₁, hr₁, hc', hB1⟩ := cube_terms_box_real G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨c₀₂, a₂, C₂, r₂, hc₀₂, ha₂, hC₂, hr₂, hB2⟩ := cube_terms_box_real_action G hG hGc hconn hN R₀ hL11 P₀ hP₀
  refine ⟨min c₀₁ c₀₂, min a₁ a₂, min 1 (min c' (min r₁ r₂)), 2 * max C₁ C₂, lt_min hc₀₁ hc₀₂, lt_min ha₁ ha₂,
    lt_min one_pos (lt_min hc' (lt_min hr₁ hr₂)), mul_pos two_pos (lt_max_of_lt_left hC₁), ?_⟩
  intro D hA'r hHr n hn hR hΩ hL OD hDm hgood hDζ E cZ α₀ α₁ hα₀ hα₁ hα₀a hα₁a hreg hNt ρ hρ hρ₀ hCρ τ hc
  obtain ⟨hτ, hbox, hjk, hz⟩ := hc
  have hm0 : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  have hM0 : 0 < min 1 (min α₀ α₁) := lt_min one_pos hm0
  have hw : 0 ≤ D.η + D.γ₀ := by
    have := D.hη.le
    have : 0 ≤ D.γ₀ := by unfold CubeTermsData.γ₀; have := D.S.Lpos; have := D.hα₀'; have := D.hC₁₇; positivity
    linarith
  -- the geometry of the term
  obtain ⟨-, hcubes⟩ := term_geometry_iv hn hR hΩ hL OD hτ hbox
  obtain ⟨hlvm0, hZ4, -, -⟩ := hcubes ⟨D.m, hDm⟩ ⟨D.k, hgood⟩
    (by obtain ⟨x, hx, hne⟩ := hz; exact ⟨D.S.ef x, hx, hne⟩)
  have hsc := cubeTerm_scale hn hR hΩ hL OD hτ hbox ⟨D.m, hDm⟩ ⟨D.k, hgood⟩ hz
  have hlv := hbox.1
  have hlvn := (level_spec (S := D.S) n τ.set).1
  have hlvm : level D.S n τ.set = D.m ∨ level D.S n τ.set = D.m + 1 := hlvm0
  obtain ⟨hj1, hjn⟩ := OldTerm.scale_mem hτ
  have hjm : τ.scale ≤ D.m := by have : τ.scale + OD.Nt ≤ D.m := hsc; omega
  have hjlv : τ.scale ≤ level D.S n τ.set - 1 := by omega
  have hlvm' : level D.S n τ.set - 1 ≤ D.m := by omega
  have hlvk : level D.S n τ.set - 1 ≤ D.S.k := by have := D.hm; omega
  have hZc : IsCubeUnion D.S (gridSide D.S (D.S.L ^ D.S.mM) (level D.S n τ.set - 1)) (box D.S n τ) :=
    Zl_isCubeUnion D.S _ _
  -- the sizes
  have hspm := Lattices.sp_pos (k := D.S.k) D.S.Lpos D.m
  have hrat0 : 0 ≤ sp D.S.L D.S.k τ.scale / sp D.S.L D.S.k D.m :=
    (div_pos (Lattices.sp_pos (k := D.S.k) D.S.Lpos _) hspm).le
  have hrat : sp D.S.L D.S.k τ.scale / sp D.S.L D.S.k D.m ≤ min 1 (min α₀ α₁) := by
    refine le_min ((div_le_one hspm).2 (Lattices.SeqDom.sp_mono D.S hjm)) ?_
    have h := box_scale_small D.S (C := 1) (w := 1) hsc hm0 hNt (by norm_num)
    rwa [one_mul, mul_one] at h
  have hsz : ∀ C : ℝ, 0 < C → C ≤ max C₁ C₂ → C * (D.η + D.γ₀) ≤ 1 ∧
      C * (sp D.S.L D.S.k τ.scale / sp D.S.L D.S.k D.m) * (D.η + D.γ₀) < ρ * min 1 (min α₀ α₁) ∧
      C * (sp D.S.L D.S.k τ.scale / sp D.S.L D.S.k D.m) * (D.η + D.γ₀) ≤ min α₀ α₁ := fun C hC hCm => by
    have h1 : C * (D.η + D.γ₀) ≤ ρ / 2 := by
      have := mul_le_mul_of_nonneg_right hCm hw
      linarith only [this, hCρ]
    have hρ1 : ρ ≤ 1 := hρ₀.trans (min_le_left _ _)
    have h2 : C * (sp D.S.L D.S.k τ.scale / sp D.S.L D.S.k D.m) * (D.η + D.γ₀) ≤ ρ / 2 * min 1 (min α₀ α₁) := by
      rw [mul_right_comm]
      exact mul_le_mul h1 hrat hrat0 (by linarith only [hρ])
    have h3 := mul_pos hρ hM0
    have h4 : ρ / 2 * min 1 (min α₀ α₁) ≤ 1 * min 1 (min α₀ α₁) :=
      mul_le_mul_of_nonneg_right (by linarith only [hρ1, hρ]) hM0.le
    exact ⟨by linarith only [h1, hρ1, hρ], by linarith only [h2, h3],
      h2.trans (h4.trans (by rw [one_mul]; exact min_le_right _ _))⟩
  have hr1 : ρ * min 1 (min α₀ α₁) ≤ ρ := mul_le_of_le_one_right hρ.le (min_le_left _ _)
  have hρr := hρ₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  cases τ with
  | triple j X z =>
    obtain ⟨-, -, hzZ, hXl, hzX, -⟩ := hτ
    obtain ⟨E₀, κ, T, hET⟩ := hreg j hj1 hjn
    have hfar := Zl_far' D.S hjlv hlvk hXl
    have hzXT : z ∈ D.S.TL j ∩ X := ⟨(OD.Zs_sub j hzZ).1, hzX⟩
    obtain ⟨h1, h2, h3⟩ := hsz C₁ hC₁ (le_max_left _ _)
    have hd := hB1 (D.relax (min_le_left c₀₁ c₀₂)) hA'r hHr hj1 hjm hjlv hlvm' hZc hZ4 (cZ (.triple j X z) hjk) hXl hfar hα₀ hα₁
      (hα₀a.trans (min_le_left _ _)) (hα₁a.trans (min_le_left _ _)) T z hzXT h1 h3 _ h2
      (hr1.trans (hρr.trans (min_le_left _ _)))
      (mul_le_mul (hρ₀.trans ((min_le_right _ _).trans (min_le_left _ _))) (min_le_right _ _) hM0.le hc'.le)
    have hE : boxFn E (.triple j X z) hjk (cZ (.triple j X z) hjk) =
        nearTerm (cZ (.triple j X z) hjk) T.E X z := by
      show nearTerm (cZ (.triple j X z) hjk) (E j) X z = _
      rw [hET]
    rw [hE]
    exact ⟨fun t ht r hr => ⟨_, _, hd.1 t ht r hr⟩, hd.2⟩
  | pair j z =>
    obtain ⟨-, -, hzL, -⟩ := hτ
    have hfar := actSet_box_far D.S hjlv hlvk D.hM6 hzL
    obtain ⟨h1, h2, h3⟩ := hsz C₂ hC₂ (le_max_right _ _)
    have hd := hB2 (D.relax (min_le_right c₀₁ c₀₂)) hA'r hHr hj1 hjm hjlv hlvm' hZc hZ4 (cZ (.pair j z) hjk) z hfar hα₀ hα₁
      (hα₀a.trans (min_le_right _ _)) (hα₁a.trans (min_le_right _ _)) h1 h3 _ h2
      (hr1.trans (hρr.trans (min_le_right _ _)))
    exact ⟨fun t ht r hr => ⟨_, _, hd.1 t ht r hr⟩, hd.2⟩

end RetainedSmallField
end CoreLean

end
