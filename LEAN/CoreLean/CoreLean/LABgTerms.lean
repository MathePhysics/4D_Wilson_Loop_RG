module

public import CoreLean.RegularTermsMono
public import CoreLean.RefCoefBound
public import CoreLean.LABgPot

@[expose] public section

/-! # The old terms of a step at small radii

The parts (i) and (iii) of `prop:localised-action` need `α₀, α₁ ≤ a`, and the statement bounds `𝗆 = min{α₀, α₁}` only. The
terms restrict to the radii `min{α₀, a}`, `min{α₁, a}` (`OldFamily.mono`), whose minimum is `𝗆` again for `𝗆 ≤ a`, and the
condition of `def:reference-coefficient` reads `min{α₀, α₁, a₆}` only.
* `isRefCoefficient_mono` : the coefficients of the restricted terms.
* `StepCouplings.exists_small` : the cut terms with the small radii, their coefficients, and the bound of these. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge MultiscaleAverages RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

theorem isRefCoefficient_mono {hG : G.LieInput} {a₆ C₂₀ δ Ct Cs : ℝ} {S : SeqDom} {Q : PairSetting hG S} {j : ℕ}
    {hj : j ≤ S.k} {c : ZoneChart S Q univ j hj} {α₀ α₁ α₀' α₁' E₀ κ : ℝ} (h0 : α₀' ≤ α₀) (h1 : α₁' ≤ α₁)
    (hmin : min (min α₀' a₆) (min α₁' a₆) = min (min α₀ a₆) (min α₁ a₆)) (T : OldFamily Q j α₀ α₁ E₀ κ) {β ℓr : ℝ}
    (h : Cover.IsRefCoefficient a₆ C₂₀ δ Ct Cs S Q hj c T β ℓr) :
    Cover.IsRefCoefficient a₆ C₂₀ δ Ct Cs S Q hj c (T.mono h0 h1) β ℓr := by
  refine ⟨h.1, fun P hP => (h.2 P hP).trans_eq ?_⟩
  unfold Cover.polC9
  rw [hmin]

variable {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}

/-- **The cut terms with small radii** (see the module documentation). -/
theorem StepCouplings.exists_small (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (hGc : IsClosed G.mats) (hP₀ : P₀.Good)
    (hsimple : SimpleLie hG) (hδ₆ : 0 < ρ.δ₆) (hCt : 0 < ρ.Ct) (hCs : 0 ≤ ρ.Cs) (hE₀ : 1 ≤ E₀)
    (hPol : Cover.PolarisationProperty G hG R₀ P₀ ρ.a₆ ρ.C₂₀ ρ.δ₆ ρ.Ct)
    (hϱ : 𝒢.Q.P.ϱ ≤ 𝒢.Q.layer.ϱb) (hMQ : 2 * (27 + 𝒢.S.L) * 𝒢.S.L ^ 𝒢.Q.mc ≤ 𝒢.S.L ^ 𝒢.S.mM) (h28 : 28 ≤ R₀.L)
    (hβd : 𝒢.Q.βd ≤ 𝒢.Q.P.βb) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hmm : min α₀ α₁ = mm) {a : ℝ} (ha : 0 < a) (haρ : a ≤ ρ.a₆)
    (hma : mm ≤ a) (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ) :
    min (min α₀ a) (min α₁ a) = mm ∧
    ∃ (T : ∀ j, OldFamily 𝒢.Q j (min α₀ a) (min α₁ a) E₀ κ)
      (c_u : ∀ j (hj : j ≤ 𝒢.S.k), ZoneChart 𝒢.S 𝒢.Q univ j hj) (ℓr : ℕ → ℝ),
      (∀ j, (𝒞.cutT (zero_le_one.trans hE₀) j).E = (T j).E) ∧
      (∀ j, (T j).dom = (𝒞.T j).dom.mono (min_le_left α₀ a) (min_le_left α₁ a)) ∧
      (∀ j (hj : j ≤ 𝒢.S.k), Cover.IsRefCoefficient ρ.a₆ ρ.C₂₀ ρ.δ₆ ρ.Ct ρ.Cs 𝒢.S 𝒢.Q hj (c_u j hj) (T j)
        (𝒞.cutβ j / N) (ℓr j)) ∧
      (∀ m : Fin (n + 1), ∀ j, 32 * (ngR 𝒢.S m j * sp 𝒢.S.L 𝒢.S.k j) ≤ ℓr j) ∧
      ∀ j, 1 ≤ j → j ≤ n →
        |𝒞.cutβ j| ≤ N * refCb ρ.C₂₀ ρ.δ₆ ρ.Ct ρ.Cs mm * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ 10 * E₀ := by
  have hE0 : 0 ≤ E₀ := zero_le_one.trans hE₀
  have hm1 : min (min α₀ a) (min α₁ a) = mm := by
    rw [min_min_min_comm, min_self, hmm, min_eq_left hma]
  have hmin : min (min (min α₀ a) ρ.a₆) (min (min α₁ a) ρ.a₆) = min (min α₀ ρ.a₆) (min α₁ ρ.a₆) := by
    rw [min_min_min_comm, min_self, hm1, min_min_min_comm, min_self, hmm]
  obtain ⟨c_u, ℓr, hc, hℓ⟩ := 𝒞.exists_ref hGc hP₀ hsimple hCt.le hCs hE0 hϱ hMQ h28
  have hT := fun j hj => isRefCoefficient_mono (min_le_left α₀ a) (min_le_left α₁ a) hmin (𝒞.cutT hE0 j) (hc j hj)
  refine ⟨hm1, fun j => (𝒞.cutT hE0 j).mono (min_le_left _ _) (min_le_left _ _), c_u, ℓr, fun _ => rfl, fun _ => rfl, hT, hℓ,
    fun j hj1 hjn => ?_⟩
  have hjk : j ≤ 𝒢.S.k := hjn.trans 𝒢.step.lt_k.le
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  have hℓ0 : 0 ≤ ℓr j := by
    have hsp := Lattices.sp_pos (k := 𝒢.S.k) 𝒢.S.Lpos j
    have h1 := ngR_ge_one 𝒢.S (0 : ℕ) j
    exact le_trans (mul_nonneg (by norm_num) (mul_nonneg (zero_le_one.trans h1) hsp.le)) (hℓ 0 j)
  have h := ref_abs_le hG hδ₆ hCt hCs hPol 𝒢.S 𝒢.Q 𝒢.L_eq 𝒢.numbers.P_eq hϱ hMQ hβd hj1 hjk (c_u j hjk) (lt_min hα₀ ha)
    (lt_min hα₁ ha) ((min_le_right _ _).trans haρ) ((min_le_right _ _).trans haρ) (zero_lt_one.trans_le hE₀) hκ _ hℓ0
    (hT j hjk)
  rw [hm1, abs_div, abs_of_pos hN, div_le_iff₀ hN] at h
  linarith only [h]

end RetainedUnit
end CoreLean

end
