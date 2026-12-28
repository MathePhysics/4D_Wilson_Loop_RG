/-
The operators of the activities at a step exist (`def:fluctuation-activities`(iii) of BALABAN_CORE.tex): the structure
`ActStep` from `unit_step`.

* `exists_actStep`: numbers `F`, then for every block size `M_w ≥ M_w⁰` of the walks a bound `γ_U` of the number `γ` of the
  local domains and a bound `M₀` of the block size, such that every step with `M ≥ M₀` has the structure.
-/
module

public import CoreLean.StepUnitConst
public import CoreLean.LAStepYFam
public import CoreLean.StepActOps

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing

variable {N : ℕ} [NeZero N]

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

/-- **The structure `ActStep` exists at every step** with a large block size, the family of the second entry having the
constant `C_Iγ` with a number `C_I` which does not depend on `γ` (see the module documentation). -/
theorem exists_actStep_rate {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) (h28 : 28 ≤ R₀.L) :
    ∃ rMax : ℝ, 0 < rMax ∧ ∀ β : ℝ, 0 < β → β < 1 → ∀ rM : ℝ, 0 < rM → rM ≤ rMax → ∀ cJ : ℝ, 0 < cJ →
    ∃ (F : ActNums) (mw₀ : ℕ), F.RW = 200 * R₀.L ∧ F.RX = 50 * R₀.L ∧ F.β = β ∧ 0 < F.cGam' ∧ F.cGam' ≤ F.cGam ∧
      F.cGam ≤ F.cE ∧ F.cE ≤ F.ccube ∧ F.ccube ≤ 1 / 256 ∧ 0 < F.aw ∧ 1 ≤ F.γr ∧ F.cGam ≤ cJ ∧
    ∀ mw : ℕ, mw₀ ≤ mw → ∃ (γU M₀ CI : ℝ), 0 < γU ∧ 0 ≤ CI ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γU →
    ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → ∀ hj : n + 1 ≤ S.k, 10 * S.L ^ S.mM < S.L ^ S.mT → 27 ≤ S.R →
      S.Ω (n + 2) = ∅ → M₀ ≤ (S.L : ℝ) ^ S.mM →
    ∀ (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw) (ΩD : Set (Tor (ellT S.L S.mT)))
      [Fact (S.IsWide ΩD)], (∀ hM hR, GridDirichlet (TT) hM hR ΩD) → ActStep hG rM F hj hmw hC ΩD γ (CI * γ) := by
  have hL1 : 1 < R₀.L := by omega
  have hL0 : (0 : ℝ) < R₀.L := by exact_mod_cast R₀.Lpos
  obtain ⟨rMax, hrMax, H⟩ := unit_step hG hGc hconn R₀ h28
  refine ⟨rMax, hrMax, fun β hβ0 hβ1 rM hrM hrM' cJ hcJ => ?_⟩
  obtain ⟨m₀, e₀, mw₁, M₁, R₁, Mst, ϱb, ccube, cE, cGam, cGam', cGam'U, aw, γr, γb, γbU, CU, δU, δI, CinvU, CT, CL, -, -, -,
    hcG', haw, hγr, hcG, hcGE, hcEc, hcc, hCU, hδI, hδIU, -, hCT, hCL, hcGJ, H⟩ := H β hβ0 hβ1 rM hrM hrM' cJ hcJ
  have hc1 : ∀ a b : ℝ, 0 ≤ (R₀.toContSeq).c1 a b := fun a b => by
    change 0 ≤ 2 ^ 21 * (R₀.L : ℝ) ^ 8 * Real.exp (2 * (a * b)) * (a * b)⁻¹ ^ 4
    positivity
  obtain ⟨m', hm'0, hm'e⟩ : ∃ m' : ℕ, m₀ ≤ m' ∧ e₀ ≤ m' := ⟨max m₀ e₀, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨cS, hcS⟩ : ∃ c, c = 4 * (R₀.toContSeq).c1 (1 / 2) (δI / 8 / 2) + 4 * (R₀.toContSeq).c1 (1 / 2) (δI / 2) := ⟨_, rfl⟩
  have hcS0 : 0 ≤ cS := by
    have h1 := hc1 (1 / 2) (δI / 8 / 2)
    have h2 := hc1 (1 / 2) (δI / 2)
    rw [hcS]; positivity
  obtain ⟨F, hF⟩ : ∃ F : ActNums, F = {
      RW := 200 * R₀.L, RX := 50 * R₀.L, m' := m', e := m' + 2, hRW := two_le_200L R₀, hRXW := (by omega), hme := (by omega), β := β, ccube := ccube, cE := cE,
      cGam := cGam, cGam' := cGam', cGam'U := cGam'U, aw := aw, γr := γr, γbF := γb, γbU := γbU, CU := CU, δU := δU, δI := δI,
      CinvU := CinvU, CT := CT, CL := CL, γf := ((120 : ℝ) * 2 ^ 17 * (R₀.L : ℝ) ^ 16)⁻¹, cS := cS, CU_nonneg := hCU, δI_pos := hδI,
      δI_le := hδIU, CT_nonneg := hCT, CL_nonneg := hCL, γf_pos := (by positivity), cS_nonneg := hcS0 } := ⟨_, rfl⟩
  obtain ⟨n0, hn0⟩ := largeFor_thr R₀ hL1 hδI
  obtain ⟨nM, hnM⟩ := mM_thr R₀ hL1 Mst
  refine ⟨F, mw₁ + n0 + nM + (m' + 3), by rw [hF], by rw [hF], by rw [hF], by rw [hF]; exact hcG', by rw [hF]; exact hcG,
    by rw [hF]; exact hcGE, by rw [hF]; exact hcEc, by rw [hF]; exact hcc, by rw [hF]; exact haw,
    by rw [hF]; exact hγr, by rw [hF]; exact hcGJ, fun mw hmw₀ => ?_⟩
  obtain ⟨CI, γU, hCI, hγU, H⟩ := H mw
  refine ⟨min γU (1 / (CI + 1)), ((M₁ + 6 * R₀.L * R₁ * M₁ + (20 + 2 * (200 * R₀.L)) * R₀.L * R₀.L ^ mw : ℕ) : ℝ) + max ϱb 0,
    CI, lt_min hγU (by positivity), hCI, fun γ hγ hγ' => ?_⟩
  intro S n hSL hj h10 h27 hΩ hM₀ hmw hC ΩD hWD hDc
  have hLp := S.Lpos
  have hmwS : mw ≤ S.mM := hmw
  have hTL : (TT).L = R₀.L := hSL
  -- the block size
  have hb0 : (0 : ℝ) ≤ max ϱb 0 := le_max_right _ _
  have hN : M₁ + 6 * R₀.L * R₁ * M₁ + (20 + 2 * (200 * R₀.L)) * R₀.L * R₀.L ^ mw ≤ S.L ^ S.mM := by
    have h1 := (le_add_of_nonneg_right hb0).trans hM₀
    exact_mod_cast h1
  have hϱ : ϱb ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h1 : ϱb ≤ (S.L : ℝ) ^ S.mM := (le_max_left _ _).trans ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hM₀)
    refine h1.trans ?_
    have h2 : S.L ^ S.mM ≤ S.R * S.L ^ S.mM := Nat.le_mul_of_pos_left _ (by omega)
    exact_mod_cast h2
  have hsz : (20 + 2 * (200 * R₀.L)) * S.L * S.L ^ mw ≤ S.L ^ S.mM := by
    have h1 := (Nat.le_add_left _ _).trans hN
    rw [← hSL] at h1 ⊢
    exact h1
  have hsplit : S.L ^ S.mM = S.L ^ (S.mM - mw) * S.L ^ mw := by rw [← pow_add, Nat.sub_add_cancel hmwS]
  have hR1 : (20 + 2 * (200 * R₀.L)) * S.L ≤ S.L ^ (S.mM - mw) :=
    Nat.le_of_mul_le_mul_right (hsplit ▸ hsz) (pow_pos hLp _)
  have hsep : 27 * ((20 + 2 * (200 * R₀.L)) * (TT).L) ≤ (TT).R := Nat.mul_le_mul h27 hR1
  have hL28 : 28 ≤ S.L := hSL ▸ h28
  have hM : 12 ≤ (TT).L ^ (TT).mM := by
    change 12 ≤ S.L ^ mw
    exact (show 12 ≤ S.L by omega).trans (Nat.le_self_pow (by omega) _)
  have h21L : 21 * S.L ≤ (20 + 2 * (200 * R₀.L)) * S.L := Nat.mul_le_mul_right _ (by omega)
  have h27' : (20 + 2 * (200 * R₀.L)) * S.L ≤ 27 * ((20 + 2 * (200 * R₀.L)) * S.L) := Nat.le_mul_of_pos_left _ (by norm_num)
  have hR21 : 21 * (TT).L ≤ (TT).R := (h21L.trans h27').trans hsep
  have hR : 12 * (TT).L ≤ (TT).R := (Nat.mul_le_mul_right _ (by norm_num)).trans hR21
  have heM : m' + 2 + 1 ≤ (TT).mM := by change _ ≤ mw; omega
  have hT10 : 10 * (TT).L ^ (TT).mM < (TT).L ^ (TT).mT :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hLp hmwS)) h10
  have hmT : 2 ≤ (TT).mT := by
    by_contra hcon
    have h1 : S.L ^ S.mT ≤ S.L ^ mw := Nat.pow_le_pow_right hLp (by
      have : (TT).mT = S.mT := rfl
      omega)
    have h2 : 10 * S.L ^ mw < S.L ^ S.mT := hT10
    omega
  have hRM : 21 * ((TT).L : ℝ) * ((TT).L : ℝ) ^ (TT).mM ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ) := by
    have h1 := Nat.mul_le_mul_right ((TT).L ^ (TT).mM) hR21
    exact_mod_cast h1
  have hWS : WalkSetting R₀ m₀ e₀ mw₁ Mst (TT) (m' + 2) m' :=
    ⟨hTL, hT10, by omega, hm'0, by omega, by change mw₁ ≤ mw; omega, by
      rw [Nat.add_sub_cancel_left, hTL, pow_two]; exact Nat.mul_le_mul_right _ (by omega),
      RetainedSmallField.level_size_all (TT) hmT, hRM, hnM (TT) hTL (by change nM ≤ mw; omega)⟩
  have hD : GridDirichlet (TT) hM hR ΩD := hDc hM hR
  have hSR : 27 ≤ S.R := h27
  have hlarge : LargeFor (S := TT) δI := hn0 (TT) hTL (by change n0 ≤ mw; omega) hRM
  obtain ⟨h1, h2⟩ := H γ hγ (hγ'.trans (min_le_left _ _)) S n hSL (by omega) hSR (by omega)
    (by
      have h3 : 6 * S.L * R₁ * M₁ ≤ S.L ^ S.mM := by rw [hSL] at hN ⊢; omega
      exact h3.trans (Nat.le_mul_of_pos_left _ (by omega))) hϱ h10 hΩ (Or.inl rfl) mw hmw hC rfl hM hR (by omega) heM hWS hsep hD
  have h16 : δI / 8 / 2 = δI / 2 ^ 4 := by ring
  have hCI1 : CI * γ ≤ 1 := by
    have h3 := mul_le_mul_of_nonneg_left (hγ'.trans (min_le_right _ _)) hCI
    refine h3.trans ?_
    rw [mul_one_div, div_le_one (by positivity)]
    linarith only
  subst hF
  exact
    { hM := hM, hR := hR, heM := heM, hD := hD, hsep := hsep, loc := h1, CD_nonneg := mul_nonneg hCI hγ.le, CD_le := hCI1
      fam := h2, h28 := hL28, size := hsz
      r1 := by rw [h16]; exact (hlarge 4 (by norm_num)).2.1
      r1' := by have h := (hlarge 1 (by norm_num)).2.1; rwa [pow_one] at h
      c1 := by
        rw [CoreLean.SFBounds.c1_congr hTL]
        exact (le_add_of_nonneg_right (mul_nonneg (by norm_num) (hc1 _ _))).trans hcS.ge
      c1' := by
        rw [CoreLean.SFBounds.c1_congr hTL]
        exact (le_add_of_nonneg_left (mul_nonneg (by norm_num) (hc1 _ _))).trans hcS.ge }

/-- **The structure `ActStep` exists at every step** with a large block size (see the module documentation). -/
theorem exists_actStep {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) (h28 : 28 ≤ R₀.L) :
    ∃ rMax : ℝ, 0 < rMax ∧ ∀ β : ℝ, 0 < β → β < 1 → ∀ rM : ℝ, 0 < rM → rM ≤ rMax → ∀ cJ : ℝ, 0 < cJ →
    ∃ (F : ActNums) (mw₀ : ℕ), F.RW = 200 * R₀.L ∧ F.RX = 50 * R₀.L ∧ F.β = β ∧ 0 < F.cGam' ∧ F.cGam' ≤ F.cGam ∧
      F.cGam ≤ F.cE ∧ F.cE ≤ F.ccube ∧ F.ccube ≤ 1 / 256 ∧ 0 < F.aw ∧ 1 ≤ F.γr ∧ F.cGam ≤ cJ ∧
    ∀ mw : ℕ, mw₀ ≤ mw → ∃ (γU M₀ : ℝ), 0 < γU ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γU → ∃ CD : ℝ,
    ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → ∀ hj : n + 1 ≤ S.k, 10 * S.L ^ S.mM < S.L ^ S.mT → 27 ≤ S.R →
      S.Ω (n + 2) = ∅ → M₀ ≤ (S.L : ℝ) ^ S.mM →
    ∀ (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw) (ΩD : Set (Tor (ellT S.L S.mT)))
      [Fact (S.IsWide ΩD)], (∀ hM hR, GridDirichlet (TT) hM hR ΩD) → ActStep hG rM F hj hmw hC ΩD γ CD := by
  obtain ⟨rMax, hrMax, H⟩ := exists_actStep_rate hG hGc hconn R₀ h28
  refine ⟨rMax, hrMax, fun β hβ0 hβ1 rM hrM hrM' cJ hcJ => ?_⟩
  obtain ⟨F, mw₀, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, H⟩ := H β hβ0 hβ1 rM hrM hrM' cJ hcJ
  refine ⟨F, mw₀, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, fun mw hmw => ?_⟩
  obtain ⟨γU, M₀, CI, hγU, -, H⟩ := H mw hmw
  exact ⟨γU, M₀, hγU, fun γ hγ hγ' => ⟨CI * γ, H γ hγ hγ'⟩⟩

end WalkFamilies
end CoreLean

end
