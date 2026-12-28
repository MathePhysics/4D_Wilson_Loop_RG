module

public import CoreLean.WilsonLoop.Core.CreatedNumbers

@[expose] public section

/-!
# The numbers of the new `𝐑`-terms for small couplings

Core (`BALABAN_CORE.tex`), `lem:step-r-constants`, `eq:step-r-constants-hypotheses`, and the proof of `thm:step-density`, "The conditions which hold for small `γ`".

* `CreatedStage`: the constants which are chosen before `γ`; `CreatedStage.Fits`: a step with these constants, the threshold `ε^f = (5/3)ϑ_n`, and the coupling `g_n`.
* `CreatedInput.radiiLe_of`: the conditions on the radii.
* `CreatedStage.exists_gamma`: **for small `γ` every step has the numbers `CreatedNums`**, and the new terms have the bound `½ϱ_{n+1}`.
-/

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss
  ConjAlgebra ActStep Contracted Contracted.Grid RetainedVariational LatticePaths RelativeAverage
open CoreLean.WilsonLoop (FinerIdx MoveNums createdConst kappaC kappaC_pos ThresholdData StepNumbers CubeSystem createdStar)

/-- **The constants which are chosen before `γ`**: the numbers of the walks and of the activities of a step, the rates, the constant `E₀` and the radii `ᾱ_i` of
the regular terms, the factor `f_R` of the spaces of the `𝐑`-terms, the numbers `f`, `c`, `B_r`, `C_Λ` of the pairs of the constructions, the constants of the source,
and the numbers `a`, `b` of the count of the scales, `N_s ≤ a + b log ĝ_n^{-2}`. -/
structure CreatedStage where
  F : WalkNums
  L : ℕ
  mM : ℕ
  q : ℕ
  κ : ℝ
  κp : ℝ
  κ₀ : ℝ
  E₀ : ℝ
  cA : ℝ
  CA : ℝ
  C₁₀ : ℝ
  csp : ℝ
  cG : ℝ
  γF : ℝ
  C₁₈ : ℝ
  α₀ : ℝ
  α₁ : ℝ
  fR : ℝ
  f : ℝ
  c : ℝ
  Br : ℝ
  C₁₉ : ℝ
  c₁₂ : ℝ
  CB : ℝ
  CΛ : ℝ
  a : ℝ
  b : ℝ
  r₀ : ℝ
  rs : ℝ
  one_le_L : 1 ≤ L
  κ_ge : 5 * (kappaC + 6) ≤ κ
  κp_ge : 2 ^ 10 * κ ≤ κp
  κ₀_pos : 0 < κ₀
  one_le_E₀ : 1 ≤ E₀
  cA_pos : 0 < cA
  C₁₀_pos : 0 < C₁₀
  gam_pos : 0 < gamF CA L ((L : ℝ) ^ mM) cG γF csp
  C₁₈_pos : 0 < C₁₈
  α₀_pos : 0 < α₀
  α₁_pos : 0 < α₁
  fR_pos : 0 < fR
  f_pos : 0 < f
  c_pos : 0 < c
  one_le_Br : 1 ≤ Br
  C₁₉_pos : 0 < C₁₉
  c₁₂_pos : 0 < c₁₂
  CB_pos : 0 < CB
  CΛ_nonneg : 0 ≤ CΛ
  one_le_a : 1 ≤ a
  b_nonneg : 0 ≤ b
  r₀_pos : 0 < r₀
  rs_pos : 0 < rs

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}

/-- **A step with the constants `K`**, with the threshold `ε^f = (5/3)ϑ`, the coupling `g`, and sharp cut-offs. -/
structure CreatedStage.Fits (K : CreatedStage) (X : FluctStep 𝔫 𝒢 𝒞) (ϑ g : ℝ) : Prop where
  L_eq : 𝒢.S.L = K.L
  mM_eq : 𝒢.S.mM = K.mM
  L₀_eq : R₀.L = K.L
  mM₀_eq : mM = K.mM
  κ_eq : κ = K.κ
  E₀_eq : E₀ = K.E₀
  α₀_eq : α₀ = K.α₀
  α₁_eq : α₁ = K.α₁
  cA_eq : 𝔫.cA = K.cA
  CA_eq : 𝔫.CA = K.CA
  C₁₀_eq : 𝔫.C₁₀ = K.C₁₀
  q_eq : 𝔫.q = K.q
  csp_eq : 𝔫.csp = K.csp
  cG_eq : 𝔫.F.cGam' = K.cG
  γF_eq : 𝔫.γ = K.γF
  C₁₈_eq : 𝔫.C₁₈ = K.C₁₈
  εf_eq : 𝔫.εf = 5 / 3 * ϑ
  g_eq : 𝒞.g = g
  sharp : X.Sharp
  βd_eq : 𝒢.Q.βd = K.F.β
  Lω : (𝒢.S.L : ℝ) ^ 4 * WilsonLoop.layerOmega 𝒢.S 𝔫.mw K.F ≤ 1 / 2

namespace FluctStep

variable {X : FluctStep 𝔫 𝒢 𝒞} {F : WalkNums} {Q : PairSetting hG 𝒢.S} {U₀ : Config N (SequenceAverages.N0 𝒢.S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
  {O : StepObjs hG 𝔫.rM F 𝒢.step.lt_k X.hmw X.hC 𝒢.ΩD Q U₀ γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}

/-- **The conditions on the radii** `2a₀`, `2a₁` for the moves with the numbers `createdMoves`. -/
theorem CreatedInput.radiiLe_of {I : X.CreatedInput O} {M Br a₀ a₁ ρ₂ Λ : ℝ} (hm : I.m = createdMoves 𝒢.S.L ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) Br a₀ a₁ ρ₂ Λ)
    (h0 : 0 ≤ a₀) (hα : I.α = 2 * max a₀ a₁ / 𝒢.S.L) (hb₀ : 2 * a₀ ≤ I.b₀) (hb₁ : 2 * a₁ ≤ I.b₁) : I.RadiiLe Br (2 * a₀) (2 * a₁) := by
  have hL : (0 : ℝ) < 𝒢.S.L := by exact_mod_cast 𝒢.S.Lpos
  have h1 : (𝒢.S.L : ℝ) * I.m.tJ = 5 * max a₀ a₁ := by rw [hm]; exact mul_div_cancel₀ _ hL.ne'
  have h2 : (𝒢.S.L : ℝ) * I.α = 2 * max a₀ a₁ := by rw [hα]; exact mul_div_cancel₀ _ hL.ne'
  have h3 : (𝒢.S.L : ℝ) * I.m.tA = 12 * (𝒢.S.L : ℝ) ^ 𝒢.S.mM * Br * a₀ := by rw [hm]; exact mul_div_cancel₀ _ hL.ne'
  have h4 := le_max_left a₀ a₁
  have h5 := le_max_right a₀ a₁
  exact ⟨by rw [h1]; linarith only [h0, h4], by rw [h1]; linarith only [h0, h4, h5], by rw [h2]; linarith only [h4], by rw [h2]; linarith only [h5], hb₀, hb₁,
    by rw [h3]; exact le_of_eq (by ring)⟩

end FluctStep

/-- **`lem:step-r-constants` for the steps**: for small `γ` every step with the constants `K` of an admissible system of parameters has the numbers of the new terms
for the radii `a_i = ½f_Rα_{i,n+1}`, and the new terms are at most `½ĝ_{n+1}^{κ₀}` if the old ones at the scale `j` are at most `ĝ_j^{κ₀}`. -/
theorem CreatedStage.exists_gamma (K : CreatedStage) (D : ThresholdData) (hp₀ : 0 ≤ D.p₀) (hq : D.p₀ + 2 < D.q₀) (hq₁ : D.q₁ = D.q₀) :
    ∃ γ₅ : ℝ, 0 < γ₅ ∧ γ₅ < 1 ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γ₅ → ∀ {s : StepNumbers} {C : CubeSystem}, s.IsAdmissible { D with γ := γ, γ_pos := hγ } C →
      ∀ {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
        {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
        {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞), n < C.k → K.Fits X (s.ϑ n) (s.g n) →
      ∀ {a₀ a₁ : ℝ}, a₀ = K.fR / 2 * s.α₀ (n + 1) → a₁ = K.fR / 2 * s.α₁ (n + 1) →
        5 / 3 * (3 / 5 * (𝔫.εf / 𝒞.g)) * |𝒞.g| ≤ K.rs ∧ X.SpaceRadii K.Br a₀ a₁ ∧
        ∀ {Λ : ℝ}, 0 < Λ → ∀ {m : MoveNums}, m = createdMoves 𝒢.S.L ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) K.Br a₀ a₁ (K.c * (s.α₀ n / K.f)) Λ →
          Real.exp m.tA - 1 ≤ K.r₀ ∧ 4 * max a₁ a₀ < 𝒢.S.L * m.tJ ∧
          ∀ {T : Finset (FinerIdx 𝒢.step.lt_k.le)} {Ns : ℕ} {ϱ : Fin (n + 1) → ℝ}, 1 ≤ Ns → (Ns : ℝ) ≤ K.a + K.b * WilsonLoop.logInv (s.ĝ n) →
            (∀ i ∈ T, n < (i.1 : ℕ) + Ns) → (T.Nonempty → ∃ i ∈ T, Λ ≤ K.CΛ / (K.c * (s.α₀ i.1 / K.f))) → (∀ j, 0 ≤ ϱ j) → (∀ i ∈ T, ϱ i.1 ≤ s.ĝ i.1 ^ K.κ₀) →
            ∃ ν' : X.CreatedNums K.F K.κp K.c₁₂ K.C₁₉ T m (K.CB * (5 / 3 * (3 / 5 * (𝔫.εf / 𝒞.g)) * |𝒞.g|)) (3 / 5 * (𝔫.εf / 𝒞.g)) ϱ,
              ν'.α = 2 * max a₀ a₁ / 𝒢.S.L ∧ ν'.b₀ = 2 * a₀ ∧ ν'.b₁ = 2 * a₁ ∧ ν'.κr = 5 / 4 * κ ∧
              2 ^ 13 * PolymerGrid.C7 * epsHm 𝔫.cA E₀ ν'.εV' κ 𝒢.S.L ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) (3 / 5 * (𝔫.εf / 𝒞.g)) 0 * (ν'.εW / ν'.εV') ≤
                1 / 2 * s.ĝ (n + 1) ^ K.κ₀ := by
  obtain ⟨F, L, mM, q, κ, κp, κ₀, E₀, cA, CA, C₁₀, csp, cG, γF, C₁₈, α₀, α₁, fR, f, c, Br, C₁₉, c₁₂, CB, CΛ, a, b, r₀, rs, hL1, hκ, hκp, hκ₀, hE, hcA, hC₁₀, hgam, hC₁₈,
    hα₀, hα₁, hfR, hf, hc, hBr, hC₁₉, hc₁₂, hCB, hCΛ, ha, hb, hr₀, hrs⟩ := K
  obtain ⟨cζ, hcζ, hζ⟩ := stepZeta_bounds
  have hC₀ := D.Cα₀_pos
  have hC₁ := D.Cα₁_pos
  have hA₁ := D.A₁_pos
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hL0 : (0 : ℝ) < L := zero_lt_one.trans_le hLR
  have hE0 : 0 < E₀ := zero_lt_one.trans_le hE
  have hBr0 : 0 < Br := zero_lt_one.trans_le hBr
  have hC7 : 0 < PolymerGrid.C7 := PolymerGrid.C7_pos
  have hD7 := PolymerGrid.D7_pos
  obtain ⟨M, hM⟩ : ∃ M, M = (L : ℝ) ^ mM := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := hM ▸ one_le_pow₀ hLR
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  rw [← hM] at hgam
  -- the constants of the inequalities
  obtain ⟨Cr, hCr⟩ : ∃ x, x = createdRatio cA E₀ κ L M (1 / (2 * (C₁₀ * M ^ q))) := ⟨_, rfl⟩
  have hCr0 : 0 < Cr := by rw [hCr]; exact createdRatio_pos hcA hL0 hM0 (by positivity)
  obtain ⟨c1, hc1⟩ : ∃ x : ℝ, x = 2 ^ 21 * (L : ℝ) ^ 8 * Real.exp (2 * (1 / 2 * (F.δ / 4 / 2))) * (1 / 2 * (F.δ / 4 / 2))⁻¹ ^ 4 := ⟨_, rfl⟩
  have hc10 : 0 < c1 := by have := F.δ_pos; rw [hc1]; positivity
  obtain ⟨Kη, hKη⟩ : ∃ x : ℝ, x = 2 * (L : ℝ) ^ 3 * (20 * C₁₉ * c1 * Real.exp (112 * κp) * (CB * (5 / 3))) := ⟨_, rfl⟩
  have hKη0 : 0 < Kη := by rw [hKη]; positivity
  obtain ⟨Kα, hKα⟩ : ∃ x : ℝ, x = D.Cα₁ / D.Cα₀ := ⟨_, rfl⟩
  have hKα0 : 0 < Kα := by rw [hKα]; positivity
  obtain ⟨Ca, hCa⟩ : ∃ x : ℝ, x = (60 + 24 * M * Br) * (fR * (1 + Kα)) * (f / c) + 1 := ⟨_, rfl⟩
  have hCa0 : 0 < Ca := by rw [hCa]; positivity
  obtain ⟨Cs, hCs⟩ : ∃ x : ℝ, x = createdStar cζ E₀ CΛ (2 ^ 22 * M) Ca (Kη * D.A₁) 1 f c D.Cα₀ := ⟨_, rfl⟩
  have hCs0 : 0 < Cs := by rw [hCs]; unfold createdStar; positivity
  obtain ⟨Kv, hKv⟩ : ∃ x : ℝ, x = C₁₀ * (5 / 3) * M ^ q := ⟨_, rfl⟩
  have hKv0 : 0 < Kv := by rw [hKv]; positivity
  obtain ⟨εm, hεm0, hεm1, hεm2⟩ : ∃ x : ℝ, 0 < x ∧ 2 ^ 11 * (Cr * x) ≤ PolymerGrid.c7 * Real.exp (-(15 / 4 * κ)) ∧ 2 * x * M ^ (8 : ℕ) ≤ cA := by
    have h7 := PolymerGrid.c7_pos
    refine ⟨min (PolymerGrid.c7 * Real.exp (-(15 / 4 * κ)) / (2 ^ 11 * Cr)) (cA / (2 * M ^ (8 : ℕ))), by positivity, ?_, ?_⟩
    · rw [← mul_assoc]; exact (le_div_iff₀' (by positivity)).1 (min_le_left _ _)
    · rw [show ∀ x : ℝ, 2 * x * M ^ (8 : ℕ) = 2 * M ^ (8 : ℕ) * x from fun x => by ring]; exact (le_div_iff₀' (by positivity)).1 (min_le_right _ _)
  obtain ⟨gm, hgm⟩ : ∃ x : ℝ, x = gamF CA L M cG γF csp := ⟨_, rfl⟩
  rw [← hgm] at hgam
  obtain ⟨τT, hτT, t1, t2, t3⟩ : ∃ x : ℝ, 0 < x ∧ x ≤ 1 / 256 ∧ x ≤ 1 / (2 ^ 22 * M) ∧ x ≤ Real.log (1 + r₀) := by
    have h1 : 0 < Real.log (1 + r₀) := Real.log_pos (by linarith only [hr₀])
    refine ⟨min (1 / 256) (min (1 / (2 ^ 22 * M)) (Real.log (1 + r₀))), by positivity, ?_⟩
    simp only [min_le_iff, le_refl, true_or, or_true, and_self]
  obtain ⟨τ, hτ, τ1, τ2, τ3, τ4, τ5, τ6, τ7, τ8, τ9, τ10, τ11, τ12, τ13⟩ : ∃ x : ℝ, 0 < x ∧ x ≤ 3 / 5 * rs ∧ x ≤ 3 / 5 * c₁₂ / (16 * Real.exp (112 * κp) * CB) ∧ x ≤ εm / (8 * Kv) ∧
      x ≤ εm / (256 * M ^ 8 * Kv) ∧ x ≤ εm * (2 ^ 12 * PolymerGrid.C7 * Cr) ∧ x ≤ 1 / (4 * Cr * Cs) ∧ x ≤ c / (4 * f * Kη) ∧ x ≤ τT / ((30 + 12 * M * Br) * fR + c / f) ∧
      x ≤ 1 / (6 * L ^ 2 * fR) ∧ x ≤ gm / ((Br + 1) * fR) ∧ x ≤ L * α₀ / (7 * fR) ∧ x ≤ L * α₁ / (3 * fR) ∧ x ≤ α₁ / (5 * C₁₈ * M * fR) := by
    refine ⟨min (3 / 5 * rs) (min (3 / 5 * c₁₂ / (16 * Real.exp (112 * κp) * CB)) (min (εm / (8 * Kv)) (min (εm / (256 * M ^ 8 * Kv)) (min (εm * (2 ^ 12 * PolymerGrid.C7 * Cr))
      (min (1 / (4 * Cr * Cs)) (min (c / (4 * f * Kη)) (min (τT / ((30 + 12 * M * Br) * fR + c / f)) (min (1 / (6 * L ^ 2 * fR)) (min (gm / ((Br + 1) * fR))
        (min (L * α₀ / (7 * fR)) (min (L * α₁ / (3 * fR)) (α₁ / (5 * C₁₈ * M * fR))))))))))))), by positivity, ?_⟩
    simp only [min_le_iff, le_refl, true_or, or_true, and_self]
  obtain ⟨γ₅, hγ₅, hγ1, H⟩ := WilsonLoop.exists_gamma_sizes D hp₀ hq hq₁ ha hb hκ₀ hτ
  refine ⟨γ₅, hγ₅, hγ1, ?_⟩
  intro γ hγ hγ5 s C hs N _ G hG R₀ P₀ ν κ' mm aV0 aV1 B₃ εBF cloc k n mM' ρ α₀' α₁' E₀' 𝔫 𝒢 𝒞 X hn hK a₀ a₁ ha₀ ha₁
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, hS, hβ, hω⟩ := hK
  obtain ⟨⟨p1, p2, p3, p4⟩, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩ := H γ hγ hγ5 hs hn
  dsimp only at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 hβ hω ha₀ ha₁ ⊢
  subst e5 e6 e7 e8
  have eL : (𝒢.S.L : ℝ) = L := by rw [e1]
  have eM : (𝒢.S.L : ℝ) ^ 𝒢.S.mM = M := by rw [e1, e2, hM]
  have hx := hs.ĝ_pos n hn.le
  have hg : 0 < s.g n := hx.trans_le (hs.ĝ_le_g n hn.le)
  have ht : 3 / 5 * (𝔫.εf / 𝒞.g) = s.ϑ n / s.g n := by rw [e17, e18]; ring
  have hB : 5 / 3 * (3 / 5 * (𝔫.εf / 𝒞.g)) * |𝒞.g| = 5 / 3 * s.ϑ n := by rw [ht, e18, abs_of_pos hg]; field_simp
  have hC18 : 0 < 5 * C₁₈ * M * fR := by positivity
  -- the radii of the pairs
  have a0 : 0 < a₀ := by rw [ha₀]; positivity
  have a1 : 0 < a₁ := by rw [ha₁]; positivity
  have b0 : a₀ ≤ fR / 2 * τ := by rw [ha₀]; exact mul_le_mul_of_nonneg_left s7 (by positivity)
  have b1 : a₁ ≤ fR / 2 * τ := by rw [ha₁]; exact mul_le_mul_of_nonneg_left s8 (by positivity)
  have bm : max a₀ a₁ ≤ fR / 2 * τ := max_le b0 b1
  have bn : max a₀ a₁ ≤ fR * (1 + Kα) * s.α₀ n := by
    have h1 : a₀ ≤ fR * s.α₀ n := by rw [ha₀]; linarith only [mul_le_mul_of_nonneg_left s2 (half_pos hfR).le]
    have h2 : a₁ = Kα * a₀ := by rw [ha₁, ha₀, s3, hKα]; ring
    have h3 := mul_le_mul_of_nonneg_left h1 hKα0.le
    have h4 : 0 ≤ Kα * (fR * s.α₀ n) := by positivity
    have h5 : 0 ≤ fR * s.α₀ n := by positivity
    exact max_le (by linarith only [h1, h4]) (by rw [h2]; linarith only [h3, h5])
  refine ⟨by rw [hB]; linarith only [s4, τ1], ⟨a0, a1, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [e10, e14, e15, e13, eM, eL, ← hgm]
    have h1 := (le_div_iff₀' (by positivity)).1 τ10
    have h2 := mul_le_mul_of_nonneg_left b0 hBr0.le
    linarith only [h1, h2, b1, hgam]
  · rw [e3]
    have h1 := (le_div_iff₀' (by positivity)).1 τ11
    have h2 : 0 < (L : ℝ) * α₀' := by positivity
    linarith only [h1, b0, h2]
  · rw [e3]
    have h1 := (le_div_iff₀' (by positivity)).1 τ12
    have h2 : 0 < (L : ℝ) * α₁' := by positivity
    linarith only [h1, b1, h2]
  · rw [e16, e3, e4, ← hM]
    have h1 := (le_div_iff₀' (by positivity)).1 τ13
    have h2 := mul_le_mul_of_nonneg_left b0 (show 0 ≤ 5 * C₁₈ * M by positivity)
    linarith only [h1, h2, hα₁]
  -- the numbers of the moves
  intro Λ hΛ m hm
  obtain ⟨ρ₂, hρ₂⟩ : ∃ x, x = c * (s.α₀ n / f) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ₂ := by rw [hρ₂]; positivity
  rw [← hρ₂, eM, eL] at hm
  have mT : m.T = 12 * (5 * max a₀ a₁ / L) + 2 * (12 * M * Br * a₀ / L) + ρ₂ := by rw [hm]; rfl
  have mA : m.tA = 12 * M * Br * a₀ / L := by rw [hm]; rfl
  have mJ : m.tJ = 5 * max a₀ a₁ / L := by rw [hm]; rfl
  have ms : m.ts = ρ₂ / 2 := by rw [hm]; rfl
  have mΛ : m.Λ = Λ := by rw [hm]; rfl
  have hmx : 0 < max a₀ a₁ := a0.trans_le (le_max_left _ _)
  have j1 : 0 < 5 * max a₀ a₁ / L := by positivity
  have j2 : 0 < 12 * M * Br * a₀ / L := by positivity
  have hTu : m.T ≤ (60 + 24 * M * Br) * max a₀ a₁ + ρ₂ := by
    have h1 : 5 * max a₀ a₁ / L ≤ 5 * max a₀ a₁ := div_le_self (by positivity) hLR
    have h2 : 12 * M * Br * a₀ / L ≤ 12 * M * Br * max a₀ a₁ :=
      (div_le_self (by positivity) hLR).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
    rw [mT]
    linarith only [h1, h2]
  have hT1 : m.T ≤ τT := by
    have h1 := mul_le_mul_of_nonneg_left bm (show 0 ≤ 60 + 24 * M * Br by positivity)
    have h2 : ρ₂ ≤ c / f * τ := by rw [hρ₂, show c * (s.α₀ n / f) = c / f * s.α₀ n by ring]; exact mul_le_mul_of_nonneg_left s6 (by positivity)
    have h3 := (le_div_iff₀' (by positivity)).1 τ8
    linarith only [hTu, h1, h2, h3]
  have hTa : m.T ≤ Ca * ρ₂ := by
    have h1 := mul_le_mul_of_nonneg_left bn (show 0 ≤ 60 + 24 * M * Br by positivity)
    have h2 : (60 + 24 * M * Br) * (fR * (1 + Kα)) * (f / c) * ρ₂ = (60 + 24 * M * Br) * (fR * (1 + Kα) * s.α₀ n) := by rw [hρ₂]; field_simp
    rw [hCa, add_mul, h2, one_mul]
    linarith only [hTu, h1]
  have hT0 : 0 < m.T := by rw [mT]; positivity
  refine ⟨?_, ?_, ?_⟩
  · have h1 : m.tA ≤ Real.log (1 + r₀) := by
      refine le_trans ?_ (hT1.trans t3)
      rw [mT, mA]; linarith only [j1, j2, hρ0]
    have h2 := Real.exp_le_exp.2 h1
    rw [Real.exp_log (by linarith only [hr₀])] at h2
    linarith only [h2]
  · rw [eL, mJ, mul_div_cancel₀ _ hL0.ne', max_comm]
    linarith only [hmx]
  -- the numbers of the terms
  intro T Ns ϱ hNs hNab hT hΛT hϱ hϱT
  have hgood : m.GoodPair := by rw [hm]; exact createdMoves_good hL0 hM0.le hBr0.le a0 hρ0 hΛ (by rw [← hm]; exact hT1.trans t1)
  obtain ⟨y, hy⟩ : ∃ y, y = s.ĝ (n + 1) ^ κ₀ := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; exact Real.rpow_pos_of_pos (hs.ĝ_pos (n + 1) hn) _
  rw [← hy] at s11 ⊢
  obtain ⟨Bb, hBb⟩ : ∃ x, x = CB * (5 / 3 * (3 / 5 * (𝔫.εf / 𝒞.g)) * |𝒞.g|) := ⟨_, rfl⟩
  have hBb' : Bb = CB * (5 / 3) * s.ϑ n := by rw [hBb, hB]; ring
  rw [← hBb]
  obtain ⟨η, hη⟩ : ∃ x, x = 2 * (𝒢.S.L : ℝ) ^ 3 * WilsonLoop.FieldNums.η₀ X.hmw X.hC F κp C₁₉ Bb := ⟨_, rfl⟩
  have hηv : η = Kη * s.ϑ n := by
    have h1 : (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC).toContSeq.c1 (1 / 2) (F.δ / 4 / 2) = c1 := by rw [hc1, ← eL]; rfl
    rw [hη]
    unfold WilsonLoop.FieldNums.η₀
    rw [h1, hBb', hKη, eL]
    ring
  have hη0 : 0 < η := by rw [hηv]; positivity
  have hηs : 2 * η ≤ m.ts := by
    have h1 := (le_div_iff₀' (by positivity)).1 τ7
    have h2 := mul_le_mul_of_nonneg_left s9 (show 0 ≤ 2 * Kη by positivity)
    have h3 : 2 * Kη * τ ≤ c / (2 * f) := by rw [le_div_iff₀' (by positivity)]; linarith only [h1]
    have h4 := mul_le_mul_of_nonneg_right h3 p2.le
    have h5 : c / (2 * f) * s.α₀ n = ρ₂ / 2 := by rw [hρ₂]; field_simp
    rw [ms, hηv]
    linarith only [h2, h4, h5]
  obtain ⟨σ, hσ⟩ : ∃ x, x = createdConst 𝒢.S m η cζ (∑ j ∈ T.image Sigma.fst, ϱ j) / E₀' := ⟨_, rfl⟩
  have hσ0 : 0 ≤ σ := by
    rw [hσ]
    refine div_nonneg ?_ hE0.le
    unfold createdConst
    have h1 := WilsonLoop.finerConst_nonneg (Λ := m.Λ) (lam := WilsonLoop.finerLam 𝒢.S) (T := m.T) (c := (𝒢.S.L : ℝ) ^ 𝒢.S.mM / 2)
    have h2 : 0 ≤ ∑ j ∈ T.image Sigma.fst, ϱ j := Finset.sum_nonneg fun j _ => hϱ j
    have h3 : 0 ≤ η / m.ts := div_nonneg hη0.le (by linarith only [hη0, hηs])
    positivity
  have hlam : WilsonLoop.finerLam 𝒢.S = 2 ^ 22 * M := by unfold WilsonLoop.finerLam; rw [eM]
  have hσ1 : 2 ^ 13 * PolymerGrid.C7 * σ ≤ y / (4 * Cr) := by
    have h1 := WilsonLoop.created_const_le (S := 𝒢.S) (E₀ := E₀') (Ca := Ca) (Cb := Kη * D.A₁) (Cc := 1) (CΛ := CΛ) (εH := 1) (εV' := 1) (εW := σ) (ϱ := ϱ) (m := m) (η := η) (cζ := cζ)
      hs (hγ5.trans_lt hγ1) (by linarith only [hp₀, hq] : 0 ≤ D.q₀) hn hf hc hNs (J := T.image Sigma.fst)
      (fun j hj => by obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj; exact hT i hi) hκ₀.le (fun j _ => hϱ j)
      (fun j hj => by obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj; exact hϱT i hi) hT0.le (by rw [← hρ₂]; exact hTa)
      (by rw [hlam]; have h2 := (le_div_iff₀' (by positivity)).1 (hT1.trans t2); exact h2) (by rw [← hρ₂, ms]; linarith only []) hη0.le (by rw [hηv, s1]; exact le_of_eq (by ring))
      one_pos zero_le_one (by norm_num) hE0 hCa0.le hCΛ hcζ.le (by rw [mΛ]; exact hΛ.le)
      (fun ⟨j, hj⟩ => by
        obtain ⟨i, hi, -⟩ := Finset.mem_image.1 hj
        obtain ⟨i', hi', h2⟩ := hΛT ⟨i, hi⟩
        exact ⟨i'.1, Finset.mem_image_of_mem _ hi', by rw [mΛ]; exact h2⟩) hσ
    rw [mul_one, div_one, hlam, ← hCs, ← hy] at h1
    refine h1.trans ?_
    have h2 : (0 : ℝ) ≤ WilsonLoop.logInv (s.ĝ n) ^ (D.p₀ - D.q₀) := by
      refine Real.rpow_nonneg ?_ _
      rw [WilsonLoop.logInv_eq]
      linarith only [Real.log_neg hx (((hs.ĝ_le n hn.le).trans hγ5).trans_lt hγ1)]
    have h3 : (Ns : ℝ) ^ 2 * WilsonLoop.logInv (s.ĝ n) ^ (D.p₀ - D.q₀) ≤ 1 / (4 * Cr * Cs) :=
      ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hNab 2) h2).trans s10).trans τ6
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hCs0.le hy0.le)
    calc Cs * (Ns : ℝ) ^ 2 * WilsonLoop.logInv (s.ĝ n) ^ (D.p₀ - D.q₀) * y = Cs * y * ((Ns : ℝ) ^ 2 * WilsonLoop.logInv (s.ĝ n) ^ (D.p₀ - D.q₀)) := by ring
      _ ≤ Cs * y * (1 / (4 * Cr * Cs)) := h4
      _ = y / (4 * Cr) := by field_simp
  obtain ⟨δ, hδ⟩ : ∃ x, x = y / (2 ^ 15 * PolymerGrid.C7 * Cr) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : 2 ^ 13 * PolymerGrid.C7 * δ = y / (4 * Cr) := by rw [hδ]; field_simp; norm_num
  have hσδ : σ ≤ δ := le_of_mul_le_mul_left (hσ1.trans_eq hδ1.symm) (by positivity)
  have hδ2 : 4 * δ ≤ εm / 2 := by
    have h1 := s11.trans τ5
    rw [hδ, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [h1]
  have hεV : 𝔫.C₁₀ * 𝔫.εf * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ 𝔫.q = Kv * s.ϑ n := by rw [e11, e17, eM, e12, hKv]; ring
  have hV : 2 * (Kv * s.ϑ n * (1 + 32 * M ^ (8 : ℕ) * (s.ϑ n / s.g n) ^ 2)) + 2 * (σ + δ) ≤ εm := by
    have h1 := (le_div_iff₀' (by positivity)).1 (s4.trans τ3)
    have h2 := (le_div_iff₀' (by positivity)).1 (s5.trans τ4)
    linarith only [h1, h2, hσδ, hδ2]
  have hVr : 0 ≤ Cr := hCr0.le
  have hM6 : 6 ≤ 𝒢.S.L ^ 𝒢.S.mM := by
    have h1 : 1 ≤ 𝒢.S.mM := le_trans (by have := X.walks.2.1; omega) X.hmw
    have h2 : 𝒢.S.L ≤ 𝒢.S.L ^ 𝒢.S.mM := Nat.le_self_pow (by omega) _
    have := X.L49
    omega
  obtain ⟨ν', n1, n2, n3, n4, n5⟩ := FluctStep.exists_createdNums_of (X := X) hS hE (F := F) (κp := κp) (c₁₂ := c₁₂) (C₁₉ := C₁₉) (T := T) (m := m) (Bb := Bb) (ϱ := ϱ)
    (α := 2 * max a₀ a₁ / 𝒢.S.L) (b₀ := 2 * a₀) (b₁ := 2 * a₁) (cζ := cζ) (δ := δ) (η := η) (Cr := Cr) hκ hκp hβ hω (by rw [eL]; positivity)
    (by
      rw [eL]
      have h1 := (le_div_iff₀' (by positivity)).1 τ9
      have h2 := mul_le_mul_of_nonneg_left bm (show 0 ≤ 12 * (L : ℝ) ^ 2 by positivity)
      calc 6 * (L : ℝ) ^ 3 * (2 * max a₀ a₁ / L) = 12 * (L : ℝ) ^ 2 * max a₀ a₁ := by field_simp; ring
        _ ≤ 1 := by linarith only [h1, h2])
    hgood (by rw [ms]; positivity) hϱ hη hη0 hηs hcζ.le (hζ 𝒢.S 𝒢.step.lt_k.le hM6)
    (by
      have h1 := (le_div_iff₀' (by positivity)).1 (s4.trans τ2)
      rw [hBb']
      linarith only [h1])
    hδ0 (by rw [e9, e11, e12, eM, eL]; exact hCr) rfl hσ hσ0 rfl
    (by
      rw [hεV, eM, ht]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV hVr) (by norm_num)).trans hεm1)
    (by
      rw [hεV, eM, ht, e9]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV zero_le_two) (by positivity)).trans hεm2)
  refine ⟨ν', n1, n2, n3, n4, n5.trans ?_⟩
  have h1 := mul_le_mul_of_nonneg_left hσ1 hVr
  have h2 : Cr * (y / (4 * Cr)) = y / 4 := by field_simp
  rw [hδ1, h2]
  linarith only [h1, h2]

end WalkFamilies
end CoreLean

end
