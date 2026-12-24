module

public import CoreLean.SS6n

@[expose] public section

/-! # `prop:space-stability`(ii), SS6o: the condition (iv) of the moved pair at one order

Proof of (ii), "A disc of configurations" to "The lemma of Schwarz": for `1 ≤ m ≤ j` and a union `Z ⊂ X` of cubes of
`π_{m−1}` (a union of cubes of `π^{M_c}_{j'}`, `j' = m_M − m_c + m − 1 ≥ 1`, `gridSide_eq_mc`), the disc
`H_τ = A' + τ(𝔷' − A')` has `a_m‖H_τ‖ ≤ λ_m(½α₁ + 2|τ|ρ) < α₁` on `Z` for `|τ| < R = α₁/(4λ_mρ)`, `λ_m = a_m/a_j`
(`moved_rep_difference`); its configurations `e^{ia₀H_τ}U` agree on the bonds of `X` with `𝐔` at `τ = 0` and with the
moved configuration at `τ = 1`. The derived minimiser of the moved configuration is defined (`union_derived_def`), and by
`union_disc_bound` with `c₀ = ½α₀` (the plaquettes of `U` are at most `½α₀(a₀/a_j)² ≤ ½α₀(a₀/a_m)²`), `c₁ = α₁`, and the
bound of `𝐔` itself (the condition (iv) of the pair with `½α₀`), its plaquettes and current on `Z^{∼−2}` are at most
`λ_mα₀(a₀/a_m)²` and `λ_mα₀`: the changes `16Nλ_m(β + 10ρ_B)ρ(a₀/a_m)²/α₁` and
`16λ_mρ(β + ρ_B + 512N(2ρ_B(ρ_B + β) + ρ_B³))/α₁` are at most `½λ_mα₀(a₀/a_m)²` and `½λ_mα₀` (`stability_arith`, with
`β = B₃L²α₀`, `ρ_B = C_mmKLα₁`).
* `mc_lt_mM`, `moved_order_bound`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

theorem mc_lt_mM (S : SeqDom) {mc : ℕ} (hM : 2 * (27 + S.L) * S.L ^ mc ≤ S.L ^ S.mM) : mc < S.mM := by
  by_contra h
  push_neg at h
  have h1 : S.L ^ S.mM ≤ S.L ^ mc := Nat.pow_le_pow_right S.Lpos h
  have h2 : 0 < S.L ^ mc := pow_pos S.Lpos _
  nlinarith

/-- **The condition (iv) of the moved pair at the order `m` on `Z`** (see the module documentation). -/
theorem moved_order_bound (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c K r C cD : ℝ, 0 < c ∧ 0 ≤ K ∧ 0 < r ∧ 0 < C ∧ 0 < cD ∧ ∀ (S : SeqDom) (Q : PairSetting hG S),
      S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {j : ℕ} {X : Set (Tor (ellT S.L S.mT))} {α₀ α₁ ρ : ℝ} {q : PairOn (N := N) S X}
      {U : SupportedConfig S (fineSet S X) N} {A' : XBonds S X → Mat},
      PairSpaceRep Q j X (α₀ / 2) (α₁ / 2) (α₀ / 2) q U A' →
    ∀ (A : Form1 N (SequenceAverages.N0 S)), (∀ μ x, A μ x ∈ G.lieC) → ∀ (ψ' : Form0 N (SequenceAverages.N0 S)),
      (∀ b, (movedPair S hG q A ψ').1 b = expU ((Complex.I * aC S) • movedRepForm S A' A b) * U b) →
      (∀ b, movedRepForm S A' A b ∈ G.lieC) →
      0 ≤ α₀ → 0 < ρ → sp S.L S.k j * sup1On S X A ≤ ρ →
      (8 + 2 * (13 + 3 * (1024 * (N : ℝ))) + 64 * (1 + 2560 * (N : ℝ)) *
        (Q.P.B₃ * (S.L : ℝ) ^ 2 + Q.P.Cmm * (K * (S.L : ℝ)))) * ρ ≤ α₀ →
      (8 + 2 * (13 + 3 * (1024 * (N : ℝ))) + 64 * (1 + 2560 * (N : ℝ)) *
        (Q.P.B₃ * (S.L : ℝ) ^ 2 + Q.P.Cmm * (K * (S.L : ℝ)))) * ρ ≤ α₁ →
      256 * (α₁ / 2) ≤ 1 → 32 * ρ ≤ 1 →
      (S.L : ℝ) ^ 2 * (α₀ / 2) ≤ min c cD → (S.L : ℝ) * α₁ ≤ min c cD →
      2 * ((S.L : ℝ) ^ 2 * (α₀ / 2)) ≤ Q.P.aV1 →
      Real.sqrt N * (Q.P.B₃ * (2 * ((S.L : ℝ) ^ 2 * (α₀ / 2)))) ≤ 1 / 512 →
      Q.P.B₃ * (2 * ((S.L : ℝ) ^ 2 * (α₀ / 2))) ≤ 1 / (48 * Real.sqrt N) →
      (S.L : ℝ) ^ 2 * (Q.P.B₃ * (2 * ((S.L : ℝ) ^ 2 * (α₀ / 2)))) ≤ 2 * r →
      Q.P.Cmm * (K * ((S.L : ℝ) * α₁)) ≤ 1 / 512 → Q.P.Cmm * (K * ((S.L : ℝ) * α₁)) ≤ 1 / (48 * Real.sqrt N) →
      (S.L : ℝ) * (Q.P.Cmm * (K * ((S.L : ℝ) * α₁))) ≤ r / 2 →
      C * ((S.L : ℝ) * (Q.P.Cmm * (K * ((S.L : ℝ) * α₁)))) ≤ 1 / 8 →
    ∀ m (_ : 1 ≤ m) (_ : m ≤ j) (hmk : m ≤ S.k) (Z : Set (Tor (ellT S.L S.mT))), Z ⊆ X →
      IsCubeUnion S (gridSide S (S.L ^ S.mM) (m - 1)) Z →
      DerivedHypotheses S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z (supportedConfigValue S (fineSet S X) U)
        (pairConfig S (movedPair S hG q A ψ')) ∧
      (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) (m - 1)) 2 Z)) μ ν x →
        hs ((plaq (derivedMinimiser S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z (supportedConfigValue S (fineSet S X) U)
          (pairConfig S (movedPair S hG q A ψ'))) μ ν x : Mat) - 1) ≤
          sp S.L S.k m / sp S.L S.k j * α₀ * (a0 S / sp S.L S.k m) ^ 2) ∧
      (∀ μ x, x ∈ bondsOf (fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) (m - 1)) 2 Z)) μ →
        sp S.L S.k m ^ 3 * ‖current (aC S) hG (derivedMinimiser S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z
          (supportedConfigValue S (fineSet S X) U) (pairConfig S (movedPair S hG q A ψ'))) μ x‖ ≤
          sp S.L S.k m / sp S.L S.k j * α₀) := by
  obtain ⟨c, K, r, C, hc, hK, hr, hC, hDB⟩ := union_disc_bound G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨cD, hcD, hDD⟩ := union_derived_def G hG hGc R₀ P₀ hP₀
  refine ⟨c, K, r, C, cD, hc, hK, hr, hC, hcD, ?_⟩
  intro S Q hSL hSame hϱ hM j X α₀ α₁ ρ q U A' hq A hAl ψ' hrep' hzl hα₀ hρ hA1 hD₀ hD₁ hα256 hρ32 hc₀c hc₁c haV
    hsm hhs hβr hρs hm0s hρr hρC m hm1 hmj hmk Z hZX hZc
  -- the numbers
  have hsj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hsm' := Lattices.sp_pos (k := S.k) S.Lpos m
  have hmjsp : sp S.L S.k m ≤ sp S.L S.k j := by
    unfold sp; gcongr
    all_goals first | exact (eta_pos S.Lpos).le | exact_mod_cast S.Lpos | omega
  have hCmm : 0 ≤ Q.P.Cmm := Q.P.B₆_nonneg.trans Q.P.B₆_le
  have hB₃ : 0 ≤ Q.P.B₃ := by
    have h := hP₀.2.2.2.2.2.1
    rw [hSame.2.2.2.2.2.1]; linarith only [h]
  have hL0 : (0 : ℝ) ≤ S.L := by positivity
  have hDpos : 0 < 8 + 2 * (13 + 3 * (1024 * (N : ℝ))) + 64 * (1 + 2560 * (N : ℝ)) *
      (Q.P.B₃ * (S.L : ℝ) ^ 2 + Q.P.Cmm * (K * (S.L : ℝ))) := by positivity
  have hα₁ : 0 < α₁ := lt_of_lt_of_le (mul_pos hDpos hρ) hD₁
  obtain ⟨hPm, hPs, hPt8, -⟩ := stability_arith (n := (N : ℝ)) (B := Q.P.B₃ * (S.L : ℝ) ^ 2)
    (E := Q.P.Cmm * (K * (S.L : ℝ))) (by positivity) (by positivity) (by positivity) hα₀ hα₁.le hρ.le rfl hD₀ hD₁
  -- the grid of `Z`
  have hmcM := mc_lt_mM S hM
  have hZ' : IsCubeUnion S (gridSide S (S.L ^ Q.mc) (S.mM - Q.mc + (m - 1))) Z := by
    rw [← gridSide_eq_mc S hmcM.le]; exact hZc
  have hj'1 : 1 ≤ S.mM - Q.mc + (m - 1) := by omega
  have hj'k : Q.mc + (S.mM - Q.mc + (m - 1)) ≤ S.mT + S.k := by have := S.mM_le; omega
  -- the real part and the disc
  have hUbG : LatticeKappa.IsGField G (supportedConfigValue S (fineSet S X) U) := by
    intro μ x
    unfold supportedConfigValue
    split_ifs
    · exact hq.real_mem _
    · exact G.carrier.one_mem
  have hZXf : fineSet S Z ⊆ fineSet S X := preimage_mono hZX
  have hbZX : ∀ μ x, x ∈ bondsOf (fineSet S Z) μ → x ∈ bondsOf (fineSet S X) μ := fun μ x hx =>
    ⟨hZXf hx.1, hZXf hx.2⟩
  have hPl : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S Z) μ ν x →
      hs ((plaq (supportedConfigValue S (fineSet S X) U) μ ν x : Mat) - 1) ≤ α₀ / 2 * (a0 S / sp S.L S.k m) ^ 2 :=
    fun μ ν x hμν hP => (hq.real_plaq μ ν x hμν (plaqIn_mono S hZXf hP)).trans
      (sq_ratio_mono S (l := m) (by linarith only [hα₀]) hmjsp)
  set fA : Form1 N (SequenceAverages.N0 S) := formValue S X A' with hfA
  set fz : Form1 N (SequenceAverages.N0 S) := formValue S X (movedRepForm S A' A) with hfz
  have hdiff := moved_rep_difference hG S A' hq.form_mem A hAl hq.form_sup hA1 hα256 hρ32
  have hfAb : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → sp S.L S.k j * ‖fA μ x‖ ≤ α₁ / 2 := fun μ x hx =>
    (mul_le_mul_of_nonneg_left (le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) =>
      q.2 ∈ bondsOf (fineSet S X) q.1) (f := fun q => ‖fA q.1 q.2‖) (a := (μ, x)) hx) hsj.le).trans hq.form_sup
  have hfAl : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → fA μ x ∈ G.lieC := fun μ x hx => by
    rw [hfA, formValue_on S A' hx]; exact hq.form_mem _
  have hfzl : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → fz μ x ∈ G.lieC := fun μ x hx => by
    rw [hfz, formValue_on S _ hx]; exact hzl _
  set lam : ℝ := sp S.L S.k m / sp S.L S.k j with hlam
  have hlam0 : 0 < lam := div_pos hsm' hsj
  have hlam1 : lam ≤ 1 := (div_le_one hsj).2 hmjsp
  have hspm : sp S.L S.k m = lam * sp S.L S.k j := by rw [hlam]; field_simp
  set R : ℝ := α₁ / (4 * lam * ρ) with hRdef
  have hR1 : 1 < R := by
    rw [hRdef, lt_div_iff₀ (by positivity)]
    have : 8 * ρ ≤ α₁ := hPt8
    nlinarith only [this, hlam1, hlam0, hρ]
  have hRpos : 0 < R := by linarith only [hR1]
  have hRρ : lam * R * ρ = α₁ / 4 := by rw [hRdef]; field_simp
  -- the family
  let H : ℂ → Form1 N (SequenceAverages.N0 S) := fun τ => fA + τ • (fz - fA)
  have hHan : ∀ τ : ℂ, ‖τ‖ < R → AnalyticAt ℂ H τ := fun τ _ =>
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hHv : ∀ τ : ℂ, ∀ μ x, H τ μ x = fA μ x + τ • (fz μ x - fA μ x) := fun τ μ x => rfl
  have hHb : ∀ τ : ℂ, ‖τ‖ < R → ∀ μ x, x ∈ bondsOf (fineSet S Z) μ →
      H τ μ x ∈ G.lieC ∧ sp S.L S.k m * ‖H τ μ x‖ ≤ α₁ := by
    intro τ hτ μ x hx
    have hxX := hbZX μ x hx
    rw [hHv]
    refine ⟨(G.lieCSubmodule hG).add_mem (hfAl μ x hxX)
      ((G.lieCSubmodule hG).smul_mem τ ((G.lieCSubmodule hG).sub_mem (hfzl μ x hxX) (hfAl μ x hxX))), ?_⟩
    have h1 := norm_add_le (fA μ x) (τ • (fz μ x - fA μ x))
    rw [norm_smul] at h1
    have h2 := hfAb μ x hxX
    have h3 := hdiff μ x hxX
    have h4 : sp S.L S.k j * (‖τ‖ * ‖fz μ x - fA μ x‖) ≤ R * (2 * ρ) := by
      have e : sp S.L S.k j * (‖τ‖ * ‖fz μ x - fA μ x‖) = ‖τ‖ * (sp S.L S.k j * ‖fz μ x - fA μ x‖) := by ring
      rw [e]
      exact mul_le_mul hτ.le h3 (by positivity) hRpos.le
    have h5 : sp S.L S.k m * ‖fA μ x + τ • (fz μ x - fA μ x)‖ ≤
        lam * (sp S.L S.k j * ‖fA μ x‖ + sp S.L S.k j * (‖τ‖ * ‖fz μ x - fA μ x‖)) := by
      rw [hspm, mul_assoc, ← mul_add]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hsj.le |>.trans_eq (by ring)) hlam0.le
    have h6 : lam * (sp S.L S.k j * ‖fA μ x‖ + sp S.L S.k j * (‖τ‖ * ‖fz μ x - fA μ x‖)) ≤
        lam * (α₁ / 2) + lam * R * (2 * ρ) := by
      rw [mul_assoc lam R]
      have := add_le_add h2 h4
      have := mul_le_mul_of_nonneg_left this hlam0.le
      linarith only [this]
    have h7 : lam * (α₁ / 2) ≤ α₁ / 2 := by nlinarith only [hlam1, hα₁]
    have e8 : lam * R * (2 * ρ) = α₁ / 2 := by rw [show lam * R * (2 * ρ) = 2 * (lam * R * ρ) by ring, hRρ]; ring
    linarith only [h5, h6, h7, e8]
  have h0R : ‖(0 : ℂ)‖ < R := by rw [norm_zero]; exact hRpos
  have h1R : ‖(1 : ℂ)‖ < R := by rw [norm_one]; exact hR1
  -- the ends of the disc on the bonds of `X`
  have hend1 : ∀ μ x, x ∈ bondsOf (fineSet S X) μ →
      pairConfig S (movedPair S hG q A ψ') μ x = AverageHolo.moveC (supportedConfigValue S (fineSet S X) U)
        (aC S • H 1) μ x := fun μ x hx => by
    show supportedConfigValue S (fineSet S X) (movedPair S hG q A ψ').1 μ x = _
    rw [configValue_on S _ hx, hrep']
    simp only [AverageHolo.moveC, Pi.smul_apply, hHv, one_smul, add_sub_cancel, configValue_on S U hx]
    rw [hfz, formValue_on S _ hx, smul_smul]
  have hend0 : ∀ μ x, x ∈ bondsOf (fineSet S X) μ →
      pairConfig S q μ x = AverageHolo.moveC (supportedConfigValue S (fineSet S X) U) (aC S • H 0) μ x :=
    fun μ x hx => by
      show supportedConfigValue S (fineSet S X) q.1 μ x = _
      rw [configValue_on S _ hx, hq.rep]
      simp only [AverageHolo.moveC, Pi.smul_apply, hHv, zero_smul, add_zero, configValue_on S U hx]
      rw [hfA, formValue_on S _ hx, smul_smul]
  have hZf : SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z ⊆ fineSet S X :=
    fun y hy => hZX hy
  have eV1 := restrictSupport_congr_of_subset hZf hend1
  have eV0 := restrictSupport_congr_of_subset hZf hend0
  have eW1 : derivedMinimiser S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z (supportedConfigValue S (fineSet S X) U)
      (pairConfig S (movedPair S hG q A ψ')) = derivedMinimiser S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z
      (supportedConfigValue S (fineSet S X) U)
      (AverageHolo.moveC (supportedConfigValue S (fineSet S X) U) (aC S • H 1)) :=
    derivedMinimiser_congr S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z rfl eV1
  have eW0 : derivedMinimiser S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z (supportedConfigValue S (fineSet S X) U)
      (pairConfig S q) = derivedMinimiser S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z
      (supportedConfigValue S (fineSet S X) U)
      (AverageHolo.moveC (supportedConfigValue S (fineSet S X) U) (aC S • H 0)) :=
    derivedMinimiser_congr S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z rfl eV0
  -- the bound of `𝐔` itself
  obtain ⟨-, -, hW0⟩ := hq.derived m hm1 hmj hmk Z hZX hZc
  obtain ⟨hW0P, hW0J⟩ := hW0 _ (Or.inl rfl)
  rw [eW0] at hW0P hW0J
  -- the change along the disc
  obtain ⟨hDP, hDJ⟩ := hDB S Q hSL hSame hϱ hM m hm1 hmk (S.mM - Q.mc + (m - 1)) hj'1 hj'k Z hZ'
    (supportedConfigValue S (fineSet S X) U) hUbG (α₀ / 2) α₁ (by linarith only [hα₀]) hα₁
    (hc₀c.trans (min_le_left _ _)) (hc₁c.trans (min_le_left _ _)) haV hsm hhs hβr hρs hm0s hρr hρC hPl R hR1 H
    hHan hHb
  have hN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (Nat.cast_nonneg N)
  refine ⟨?_, fun μ ν x hμν hx => ?_, fun μ x hx => ?_⟩
  · -- the derived minimiser is defined
    have h := hDD S Q hSL hSame hϱ hM m hmk (S.mM - Q.mc + (m - 1)) hj'1 hj'k Z hZ'
      (supportedConfigValue S (fineSet S X) U) (H 1) (α₀ / 2) α₁ (by linarith only [hα₀]) hα₁
      (hc₀c.trans (min_le_right _ _)) (hc₁c.trans (min_le_right _ _)) hUbG hPl (fun μ x hx => (hHb 1 h1R μ x hx).2)
    unfold DerivedHypotheses at h ⊢
    rw [eV1]; exact h
  · rw [eW1]
    have h1 := hDP μ ν x hμν hx
    have h0 := hW0P μ ν x hμν hx
    have hq20 : 0 ≤ (a0 S / sp S.L S.k m) ^ 2 := sq_nonneg _
    -- the change is at most `½λ_mα₀(a₀/a_m)²`
    have hT : 2 * (Real.sqrt N * (2 * Real.sqrt N * ((Q.P.B₃ * (2 * ((S.L : ℝ) ^ 2 * (α₀ / 2))) +
        10 * (Q.P.Cmm * (K * ((S.L : ℝ) * α₁)))) * (a0 S / sp S.L S.k m) ^ 2))) / R ≤
        lam * (α₀ / 2) * (a0 S / sp S.L S.k m) ^ 2 := by
      rw [div_le_iff₀ hRpos]
      refine le_of_mul_le_mul_right ?_ hρ
      have e : 2 * (Real.sqrt N * (2 * Real.sqrt N * ((Q.P.B₃ * (2 * ((S.L : ℝ) ^ 2 * (α₀ / 2))) +
          10 * (Q.P.Cmm * (K * ((S.L : ℝ) * α₁)))) * (a0 S / sp S.L S.k m) ^ 2))) * ρ =
          16 * (Real.sqrt N * Real.sqrt N) * (Q.P.B₃ * (S.L : ℝ) ^ 2 * α₀ + 10 * (Q.P.Cmm * (K * (S.L : ℝ)) * α₁)) *
            ρ * ((a0 S / sp S.L S.k m) ^ 2 / 4) := by ring
      have k2 : lam * (α₀ / 2) * (a0 S / sp S.L S.k m) ^ 2 * R * ρ =
          α₀ * α₁ / 2 * ((a0 S / sp S.L S.k m) ^ 2 / 4) := by
        rw [show lam * (α₀ / 2) * (a0 S / sp S.L S.k m) ^ 2 * R * ρ =
          α₀ / 2 * (a0 S / sp S.L S.k m) ^ 2 * (lam * R * ρ) by ring, hRρ]
        ring
      rw [e, hN, k2]
      exact mul_le_mul_of_nonneg_right hPm (div_nonneg hq20 (by norm_num))
    have e4 : sp S.L S.k m / sp S.L S.k j * α₀ * (a0 S / sp S.L S.k m) ^ 2 =
        lam * (α₀ / 2) * (a0 S / sp S.L S.k m) ^ 2 + lam * (α₀ / 2) * (a0 S / sp S.L S.k m) ^ 2 := by
      rw [hlam]; ring
    have e5 : sp S.L S.k m / sp S.L S.k j * (α₀ / 2) * (a0 S / sp S.L S.k m) ^ 2 =
        lam * (α₀ / 2) * (a0 S / sp S.L S.k m) ^ 2 := by rw [hlam]
    rw [e4]
    rw [e5] at h0
    linarith only [h1, h0, hT]
  · rw [eW1]
    have h1 := hDJ μ x hx
    have h0 := hW0J μ x hx
    obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = Q.P.B₃ * (2 * ((S.L : ℝ) ^ 2 * (α₀ / 2))) := ⟨_, rfl⟩
    obtain ⟨ρB, hρB⟩ : ∃ ρB : ℝ, ρB = Q.P.Cmm * (K * ((S.L : ℝ) * α₁)) := ⟨_, rfl⟩
    rw [← hβ, ← hρB] at h1
    have hβ0 : 0 ≤ β := by rw [hβ]; exact mul_nonneg hB₃ (by positivity)
    have hρB0 : 0 ≤ ρB := by rw [hρB]; exact mul_nonneg hCmm (mul_nonneg hK (by positivity))
    have hsN : 1 ≤ Real.sqrt N := by
      rw [Real.one_le_sqrt]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
    have hβ1 : β ≤ 1 := by
      have h48 : 1 / (48 * Real.sqrt N) ≤ 1 := by
        rw [div_le_one (by linarith only [hsN])]; linarith only [hsN]
      rw [hβ]; linarith only [hhs, h48]
    have hρB1 : ρB ≤ 1 := by rw [hρB]; linarith only [hρs]
    -- `β + ρ_B + 512N(2ρ_B(ρ_B + β) + ρ_B³) ≤ β + (1 + 2560N)ρ_B`
    have hpoly : β + ρB + 512 * N * (2 * ρB * (ρB + β) + ρB ^ 3) ≤ β + (1 + 2560 * (N : ℝ)) * ρB := by
      have a1 : 2 * ρB * (ρB + β) ≤ 4 * ρB := by nlinarith only [hρB0, hρB1, hβ1]
      have a2 : ρB ^ 3 ≤ ρB := by
        have h := mul_le_mul_of_nonneg_left (pow_le_one₀ hρB0 hρB1 : ρB ^ 2 ≤ 1) hρB0
        have e : ρB ^ 3 = ρB * ρB ^ 2 := by ring
        linarith only [h, e]
      have a3 := mul_le_mul_of_nonneg_left (add_le_add a1 a2) (by positivity : (0 : ℝ) ≤ 512 * N)
      linarith only [a3]
    have hT : 2 * (2 * (β + ρB + 512 * N * (2 * ρB * (ρB + β) + ρB ^ 3))) / R ≤ lam * (α₀ / 2) := by
      rw [div_le_iff₀ hRpos]
      refine le_of_mul_le_mul_right ?_ hρ
      have k1 := mul_le_mul_of_nonneg_right hpoly hρ.le
      have k2 : lam * (α₀ / 2) * R * ρ = α₀ * α₁ / 8 := by
        rw [show lam * (α₀ / 2) * R * ρ = α₀ / 2 * (lam * R * ρ) by ring, hRρ]; ring
      have k3 : 32 * ρ * (Q.P.B₃ * (S.L : ℝ) ^ 2 * α₀ + (1 + 2560 * (N : ℝ)) * (Q.P.Cmm * (K * (S.L : ℝ)) * α₁)) =
          32 * (β + (1 + 2560 * (N : ℝ)) * ρB) * ρ := by rw [hβ, hρB]; ring
      rw [k2]
      rw [k3] at hPs
      linarith only [k1, hPs]
    have e4 : sp S.L S.k m / sp S.L S.k j * α₀ = lam * (α₀ / 2) + lam * (α₀ / 2) := by rw [hlam]; ring
    have e5 : sp S.L S.k m / sp S.L S.k j * (α₀ / 2) = lam * (α₀ / 2) := by rw [hlam]
    rw [e4]
    rw [e5] at h0
    linarith only [h1, h0, hT]

end RetainedSmallField
end CoreLean

end
