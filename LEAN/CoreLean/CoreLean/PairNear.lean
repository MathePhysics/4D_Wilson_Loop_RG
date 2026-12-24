module

public import CoreLean.SS6p

@[expose] public section

/-! # The condition (iv) of `def:pair-space` near a pair

BALABAN_CORE.tex, proofs of `thm:fluctuation-integral` and `lem:pair-terms`: the pairs near a pair of a space, with the same
real part, satisfy the conditions with constants "which exceed the given ones by a factor as close to one as we please". For
(i)–(iii) these are bounds of continuous functions. For (iv) it is the lemma of Schwarz along the disc
`H_τ = A' + τ(A₂ - A')`, `|τ| < R`, of `union_disc_bound`: the change of the derived configurations is at most `D/R` with `D`
depending on the constants only, and `R → ∞` as `A₂ → A'`.
* `derived_near`. -/

open Set Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages BlockPaths WalkLocal

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The condition (iv) near a pair** (see the module documentation). -/
theorem derived_near (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a : ℝ, 0 < a ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {j : ℕ} {X : Set (Tor (ellT S.L S.mT))} {α₀ α₁ γ₀ : ℝ} {q : PairOn (N := N) S X}
      {U : SupportedConfig S (fineSet S X) N} {A' : XBonds S X → Mat},
      PairSpaceRep Q j X α₀ α₁ γ₀ q U A' → α₀ ≤ a → 2 * α₁ ≤ a → ∀ δ : ℝ, 0 < δ →
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (A₂ : XBonds S X → Mat) (q₂ : PairOn (N := N) S X), (∀ b, A₂ b ∈ G.lieC) →
      (∀ b, ‖A₂ b - A' b‖ ≤ ρ) → (∀ b, q₂.1 b = expU ((Complex.I * aC S) • A₂ b) * U b) →
      DerivedBounds S Q.P Q.mc Q.mc_le Q.m₁_le j X (α₀ + δ) (supportedConfigValue S (fineSet S X) U)
        (pairConfig S q₂) := by
  obtain ⟨c, K, r, C, hc, hK, hr, hC, hDB⟩ := union_disc_bound G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨cD, hcD, hDD⟩ := union_derived_def G hG hGc R₀ P₀ hP₀
  obtain ⟨-, -, -, -, haV1, hB₃1, -⟩ := hP₀
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  -- the bound `a` of the constants
  have hev : ∀ k b : ℝ, 0 < b → ∀ᶠ a in 𝓝[>] (0 : ℝ), k * a ≤ b := fun k b hb => by
    have h1 : Tendsto (fun a : ℝ => k * a) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Continuous fun a : ℝ => k * a := by fun_prop
      have h3 := h2.tendsto 0
      rw [mul_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    exact (h1.eventually_lt_const hb).mono fun _ h => h.le
  have hpos : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨a, ha, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    (hpos.and
      ((hev ((R₀.L : ℝ) ^ 2) c hc).and ((hev (R₀.L : ℝ) c hc).and ((hev (2 * (R₀.L : ℝ) ^ 2) P₀.aV1 haV1).and
      ((hev (Real.sqrt N * (P₀.B₃ * (2 * (R₀.L : ℝ) ^ 2))) (1 / 512) (by norm_num)).and
      ((hev (P₀.B₃ * (2 * (R₀.L : ℝ) ^ 2)) (1 / (48 * Real.sqrt N)) (by positivity)).and
      ((hev ((R₀.L : ℝ) ^ 2 * (P₀.B₃ * (2 * (R₀.L : ℝ) ^ 2))) (2 * r) (by positivity)).and
      ((hev (P₀.Cmm * (K * R₀.L)) (1 / 512) (by norm_num)).and
      ((hev (P₀.Cmm * (K * R₀.L)) (1 / (48 * Real.sqrt N)) (by positivity)).and
      ((hev ((R₀.L : ℝ) * (P₀.Cmm * (K * R₀.L))) (r / 2) (by positivity)).and
      ((hev (C * ((R₀.L : ℝ) * (P₀.Cmm * (K * R₀.L)))) (1 / 8) (by norm_num)).and
      ((hev ((R₀.L : ℝ) ^ 2) cD hcD).and (hev (R₀.L : ℝ) cD hcD))))))))))))).exists
  have ha0 : 0 < a := ha
  refine ⟨a, ha0, ?_⟩
  intro S Q hSL hSame hϱ hM j X α₀ α₁ γ₀ q U A' hq hα₀ hα₁ δ hδ
  have eL : (S.L : ℝ) = R₀.L := by exact_mod_cast hSL
  have eaV1 : Q.P.aV1 = P₀.aV1 := hSame.2.2.2.2.1
  have eB₃ : Q.P.B₃ = P₀.B₃ := hSame.2.2.2.2.2.1
  have eCmm : Q.P.Cmm = P₀.Cmm := hSame.2.2.2.2.2.2.2.2.2.2.1
  have hsj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hs0 := Lattices.sp_pos (k := S.k) S.Lpos 0
  have hB₃ : 0 ≤ Q.P.B₃ := by rw [eB₃]; linarith only [hB₃1]
  have hCmm : 0 ≤ Q.P.Cmm := Q.P.B₆_nonneg.trans Q.P.B₆_le
  have hspm : ∀ {i i' : ℕ}, i ≤ i' → sp S.L S.k i ≤ sp S.L S.k i' := fun h => by
    unfold sp; gcongr
    all_goals first | exact (eta_pos S.Lpos).le | exact_mod_cast S.Lpos | omega
  -- the bounds of the change
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = Q.P.B₃ * (2 * ((S.L : ℝ) ^ 2 * a)) := ⟨_, rfl⟩
  obtain ⟨ρB, hρB⟩ : ∃ ρB : ℝ, ρB = Q.P.Cmm * (K * ((S.L : ℝ) * a)) := ⟨_, rfl⟩
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  have hρB0 : 0 ≤ ρB := by rw [hρB]; positivity
  obtain ⟨D₁, hD₁⟩ : ∃ D₁ : ℝ, D₁ = 2 * (Real.sqrt N * (2 * Real.sqrt N * (β + 10 * ρB))) := ⟨_, rfl⟩
  obtain ⟨D₂, hD₂⟩ : ∃ D₂ : ℝ, D₂ = 2 * (2 * (β + ρB + 512 * N * (2 * ρB * (ρB + β) + ρB ^ 3))) := ⟨_, rfl⟩
  have hD₁0 : 0 ≤ D₁ := by rw [hD₁]; positivity
  have hD₂0 : 0 ≤ D₂ := by rw [hD₂]; positivity
  -- the radius of the disc and the distance of the forms
  obtain ⟨l₀, hl₀⟩ : ∃ l₀ : ℝ, l₀ = sp S.L S.k 0 / sp S.L S.k j := ⟨_, rfl⟩
  have hl₀0 : 0 < l₀ := by rw [hl₀]; exact div_pos hs0 hsj
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = min (1 / 2) (l₀ * δ / (D₁ + D₂ + 1)) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; exact lt_min (by norm_num) (by positivity)
  have ht1 : t ≤ 1 / 2 := by rw [ht]; exact min_le_left _ _
  have ht2 : (D₁ + D₂) * t ≤ l₀ * δ := by
    have h := min_le_right (1 / 2) (l₀ * δ / (D₁ + D₂ + 1))
    rw [← ht, le_div_iff₀ (by positivity)] at h
    linarith only [h, ht0]
  have htD₁ : D₁ * t ≤ l₀ * δ := by linarith only [ht2, mul_nonneg hD₂0 ht0.le]
  have htD₂ : D₂ * t ≤ l₀ * δ := by linarith only [ht2, mul_nonneg hD₁0 ht0.le]
  refine ⟨a * t / (2 * sp S.L S.k j), by positivity, ?_⟩
  intro A₂ q₂ hA₂ hdist hrep m hm1 hmj hmk Z hZX hZc
  have hsm := Lattices.sp_pos (k := S.k) S.Lpos m
  obtain ⟨hU0, hUU, hW0⟩ := hq.derived m hm1 hmj hmk Z hZX hZc
  -- the grid of `Z`
  have hmcM := mc_lt_mM S hM
  have hZ' : IsCubeUnion S (gridSide S (S.L ^ Q.mc) (S.mM - Q.mc + (m - 1))) Z := by
    rw [← gridSide_eq_mc S hmcM.le]; exact hZc
  have hj'1 : 1 ≤ S.mM - Q.mc + (m - 1) := by omega
  have hj'k : Q.mc + (S.mM - Q.mc + (m - 1)) ≤ S.mT + S.k := by have := S.mM_le; omega
  have hUbG : LatticeKappa.IsGField G (supportedConfigValue S (fineSet S X) U) := by
    intro μ x
    unfold supportedConfigValue
    split_ifs
    · exact hq.real_mem _
    · exact G.carrier.one_mem
  have hZXf : fineSet S Z ⊆ fineSet S X := preimage_mono hZX
  have hbZX : ∀ μ x, x ∈ bondsOf (fineSet S Z) μ → x ∈ bondsOf (fineSet S X) μ := fun μ x hx => ⟨hZXf hx.1, hZXf hx.2⟩
  have hPl : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S Z) μ ν x →
      hs ((plaq (supportedConfigValue S (fineSet S X) U) μ ν x : Mat) - 1) ≤ a * (a0 S / sp S.L S.k m) ^ 2 :=
    fun μ ν x hμν hP => ((hq.real_plaq μ ν x hμν (plaqIn_mono S hZXf hP)).trans
      (mul_le_mul_of_nonneg_right hα₀ (sq_nonneg _))).trans (sq_ratio_mono S (l := m) ha0.le (hspm hmj))
  -- the disc
  let fA : Form1 N (SequenceAverages.N0 S) := formValue S X A'
  let fz : Form1 N (SequenceAverages.N0 S) := formValue S X A₂
  let H : ℂ → Form1 N (SequenceAverages.N0 S) := fun τ => fA + τ • (fz - fA)
  have hHv : ∀ τ : ℂ, ∀ μ x, H τ μ x = fA μ x + τ • (fz μ x - fA μ x) := fun τ μ x => rfl
  have hR0 : (0 : ℝ) < 1 / t := by positivity
  have hR1 : (1 : ℝ) < 1 / t := by rw [lt_div_iff₀ ht0]; linarith only [ht1]
  have hHan : ∀ τ : ℂ, ‖τ‖ < 1 / t → AnalyticAt ℂ H τ := fun τ _ =>
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hHb : ∀ τ : ℂ, ‖τ‖ < 1 / t → ∀ μ x, x ∈ bondsOf (fineSet S Z) μ →
      H τ μ x ∈ G.lieC ∧ sp S.L S.k m * ‖H τ μ x‖ ≤ a := by
    intro τ hτ μ x hx
    have hxX := hbZX μ x hx
    have eA : fA μ x = A' ⟨(μ, x), hxX⟩ := formValue_on S A' hxX
    have ez : fz μ x = A₂ ⟨(μ, x), hxX⟩ := formValue_on S A₂ hxX
    have k1 : sp S.L S.k j * ‖fA μ x‖ ≤ α₁ :=
      (mul_le_mul_of_nonneg_left (le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) =>
        q.2 ∈ bondsOf (fineSet S X) q.1) (f := fun q => ‖fA q.1 q.2‖) (a := (μ, x)) hxX) hsj.le).trans hq.form_sup
    have k2 : ‖fz μ x - fA μ x‖ ≤ a * t / (2 * sp S.L S.k j) := by rw [eA, ez]; exact hdist _
    rw [hHv]
    refine ⟨(G.lieCSubmodule hG).add_mem (by rw [eA]; exact hq.form_mem _) ((G.lieCSubmodule hG).smul_mem τ
      ((G.lieCSubmodule hG).sub_mem (by rw [ez]; exact hA₂ _) (by rw [eA]; exact hq.form_mem _))), ?_⟩
    have k3 : ‖τ‖ * ‖fz μ x - fA μ x‖ ≤ 1 / t * (a * t / (2 * sp S.L S.k j)) :=
      mul_le_mul hτ.le k2 (norm_nonneg _) hR0.le
    have k4 : sp S.L S.k j * (1 / t * (a * t / (2 * sp S.L S.k j))) = a / 2 := by field_simp
    have k5 := norm_add_le (fA μ x) (τ • (fz μ x - fA μ x))
    rw [norm_smul] at k5
    have k6 := mul_le_mul_of_nonneg_left k3 hsj.le
    have k7 := mul_le_mul_of_nonneg_left k5 hsj.le
    have k8 := mul_le_mul_of_nonneg_right (hspm hmj) (norm_nonneg (fA μ x + τ • (fz μ x - fA μ x)))
    rw [k4] at k6
    rw [mul_add] at k7
    linarith only [k1, k6, k7, k8, hα₁]
  have h1R : ‖(1 : ℂ)‖ < 1 / t := by rw [norm_one]; exact hR1
  -- the ends of the disc on the bonds of `X`
  have hend : ∀ (τ : ℂ) (A₃ : XBonds S X → Mat) (q₃ : PairOn (N := N) S X), H τ = formValue S X A₃ →
      (∀ b, q₃.1 b = expU ((Complex.I * aC S) • A₃ b) * U b) → ∀ μ x, x ∈ bondsOf (fineSet S X) μ →
      pairConfig S q₃ μ x = AverageHolo.moveC (supportedConfigValue S (fineSet S X) U) (aC S • H τ) μ x :=
    fun τ A₃ q₃ hH₃ hq₃ μ x hx => by
      show supportedConfigValue S (fineSet S X) q₃.1 μ x = _
      rw [configValue_on S _ hx, hq₃, hH₃]
      simp only [AverageHolo.moveC, Pi.smul_apply, configValue_on S U hx]
      rw [formValue_on S _ hx, smul_smul]
  have hZf : SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z ⊆ fineSet S X := fun y hy => hZX hy
  have eV1 := restrictSupport_congr_of_subset hZf (hend 1 A₂ q₂ (by
    show fA + (1 : ℂ) • (fz - fA) = fz; rw [one_smul, add_sub_cancel]) hrep)
  have eV0 := restrictSupport_congr_of_subset hZf (hend 0 A' q (by
    show fA + (0 : ℂ) • (fz - fA) = fA; rw [zero_smul, add_zero]) hq.rep)
  have eW1 := derivedMinimiser_congr S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z
    (U := supportedConfigValue S (fineSet S X) U) rfl eV1
  have eW0 := derivedMinimiser_congr S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z
    (U := supportedConfigValue S (fineSet S X) U) rfl eV0
  obtain ⟨hW0P, hW0J⟩ := hW0 _ (Or.inl rfl)
  rw [eW0] at hW0P hW0J
  rw [← eL] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  rw [← eB₃] at h4 h5 h6
  rw [← eCmm] at h7 h8 h9 h10
  rw [← eaV1] at h3
  obtain ⟨hDP, hDJ⟩ := hDB S Q hSL hSame hϱ hM m hm1 hmk (S.mM - Q.mc + (m - 1)) hj'1 hj'k Z hZ'
    (supportedConfigValue S (fineSet S X) U) hUbG a a ha0.le ha0 h1 h2 (by linarith only [h3]) (by linarith only [h4])
    (by linarith only [h5]) (by linarith only [h6]) (by linarith only [h7]) (by linarith only [h8]) (by linarith only [h9])
    (by linarith only [h10]) hPl (1 / t) hR1 H hHan hHb
  rw [← hβ, ← hρB] at hDP hDJ
  -- `l₀ ≤ a_m/a_j`
  have hlm : l₀ * δ ≤ sp S.L S.k m / sp S.L S.k j * δ := by
    rw [hl₀]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hspm (Nat.zero_le m)) hsj.le) hδ.le
  refine ⟨?_, hUU, fun W hW => ?_⟩
  · have h := hDD S Q hSL hSame hϱ hM m hmk (S.mM - Q.mc + (m - 1)) hj'1 hj'k Z hZ'
      (supportedConfigValue S (fineSet S X) U) (H 1) a a ha0.le ha0 h11 h12 hUbG hPl (fun μ x hx => (hHb 1 h1R μ x hx).2)
    unfold DerivedHypotheses at h ⊢
    rw [eV1]; exact h
  · rcases hW with rfl | rfl
    · rw [eW1]
      refine ⟨fun μ ν x hμν hx => ?_, fun μ x hx => ?_⟩
      · have k1 := hDP μ ν x hμν hx
        have k0 := hW0P μ ν x hμν hx
        have hq20 : 0 ≤ (a0 S / sp S.L S.k m) ^ 2 := sq_nonneg _
        have e : 2 * (Real.sqrt N * (2 * Real.sqrt N * ((β + 10 * ρB) * (a0 S / sp S.L S.k m) ^ 2))) / (1 / t) =
            D₁ * t * (a0 S / sp S.L S.k m) ^ 2 := by rw [hD₁, div_div_eq_mul_div, div_one]; ring
        rw [e] at k1
        have k2 := mul_le_mul_of_nonneg_right (htD₁.trans hlm) hq20
        have e2 : sp S.L S.k m / sp S.L S.k j * (α₀ + δ) * (a0 S / sp S.L S.k m) ^ 2 =
            sp S.L S.k m / sp S.L S.k j * α₀ * (a0 S / sp S.L S.k m) ^ 2 +
              sp S.L S.k m / sp S.L S.k j * δ * (a0 S / sp S.L S.k m) ^ 2 := by ring
        rw [e2]
        linarith only [k0, k1, k2]
      · have k1 := hDJ μ x hx
        have k0 := hW0J μ x hx
        have e : 2 * (2 * (β + ρB + 512 * N * (2 * ρB * (ρB + β) + ρB ^ 3))) / (1 / t) = D₂ * t := by
          rw [hD₂, div_div_eq_mul_div, div_one]
        rw [e] at k1
        have k2 := htD₂.trans hlm
        rw [mul_add]
        linarith only [k0, k1, k2]
    · have hm := (hq.derived.mono (by linarith only [hδ] : α₀ ≤ α₀ + δ)) m hm1 hmj hmk Z hZX hZc
      exact hm.2.2 _ (Or.inr rfl)

end RetainedSmallField
end CoreLean
