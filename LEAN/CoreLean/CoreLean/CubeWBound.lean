module

public import CoreLean.CubeAdBound
public import CoreLean.RetainedAdmissiblePairComplete

@[expose] public section

/-! # `prop:cube-gauge`, CG9b-3b: the conjugation by `w''` on a determining block

The step (1) of the re-derivation in `FINDINGS.md` ("prop:cube-gauge(iii) — two unverified steps"): the transformation
`w'' = w_{B''}` of the moved minimiser `W = (e^{ia₀𝔥})^{w''}` at the trivial pair is the admissible transformation of the
pair `(id, 0, 𝔥)` of `lem:admissible-pair` (its clause `principal`, `moveC id 0 = id`); by the size clause of that
lemma, at a site of a determining block `Δ(p)` of the scale `≥ 1`, `‖Ad_{w''}X‖ ≤ (1 + 36C₁t)‖X‖` with
`t = a_{j(p)}sup_{Δ(p)}‖𝔥‖ ≤ ‖𝔥‖_{∞,*}`: at the sites of `Δ(p) ⊆ Ω_{j(p)}` the unit of the layer is at least `a_{j(p)}`
(`spacing_le_of_sc`, `blockFieldSize_le`).
* `blockFieldSize_le`, `cube_w_Ad`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages LatticePaths LatticeKappa RelativeAverage
  PairConcrete RetainedGauge WalkLocal AverageHolo RetainedAdmissiblePair

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-- `a_{j(p)}sup_{Δ(p)}‖𝔥‖ ≤ ‖𝔥‖_{∞,*}`. -/
theorem blockFieldSize_le (T : SeqDom) (p : BPt T) (𝔥 : Form1 N (SequenceAverages.N0 T)) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : landauFieldNorm (S := T) (fun _ _ => 1) (fun _ => 1) 𝔥 ≤ β) :
    admissibleBlockFieldSize T p 𝔥 ≤ β := by
  have hsp := Lattices.sp_pos (k := T.k) T.Lpos p.val.1
  unfold admissibleBlockFieldSize
  rw [mul_comm, ← le_div_iff₀ hsp]
  refine Real.sSup_le (fun r hr => ?_) (div_nonneg hβ0 hsp.le)
  obtain ⟨μ, x, hx, -, rfl⟩ := hr
  rw [le_div_iff₀ hsp]
  have hsc : p.val.1 ≤ T.toDomSeq.sc x := (T.toDomSeq.mem_iff x _).1 ((mem_toDomSeq_Ω T).2 (Δy_subset_Ω_of_det T p hx))
  have hs := spacing_le_of_sc T hsc
  have h := le_landauValueNorm (S := T) (fun _ => 1) (-1) 𝔥 μ x
  rw [neg_neg, Real.rpow_one] at h
  simp only [landauSiteWeight, one_mul] at h
  have e : sp T.L T.k p.val.1 = a0 T * (T.L : ℝ) ^ p.val.1 := by unfold sp a0; ring
  calc ‖𝔥 μ x‖ * sp T.L T.k p.val.1 = (a0 T * (T.L : ℝ) ^ p.val.1) * ‖𝔥 μ x‖ := by rw [e]; ring
    _ ≤ vectorBlockSpacing T x * ‖𝔥 μ x‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
    _ ≤ _ := h
    _ ≤ landauFieldNorm (S := T) (fun _ _ => 1) (fun _ => 1) 𝔥 := le_max_left _ _
    _ ≤ β := hβ

/-- **The conjugation by `w''` at a site of a determining block of the scale `≥ 1`.** -/
theorem cube_w_Ad (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ cS C₁ P : ℝ, 0 < cS ∧ 0 < C₁ ∧ 0 < P ∧
    ∀ (T : SeqDom), hS T = h → 11 ≤ T.L → 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) →
    ∀ (𝔥 : Form1 N (SequenceAverages.N0 T)) {β : ℝ}, 0 ≤ β → β ≤ cS → P * β ≤ 1 →
      landauFieldNorm (S := T) (fun _ _ => 1) (fun _ => 1) 𝔥 ≤ β →
    ∀ p : BPt T, 1 ≤ p.val.1 → ∀ x : Site (SequenceAverages.N0 T), T.ef x ∈ T.Δy p.val → ∀ X : Mat,
      ‖Ad (principalAdmissibleTransformation T .mean (fun _ _ => 1)
        (moveC (fun _ _ => 1) (aC T • 𝔥)) x) X‖ ≤ (1 + 36 * C₁ * β) * ‖X‖ := by
  obtain ⟨c₄, c₄', cSmall, C₁, C₂, hc₄, hc₄', hcS, hC₁, hC₂, -, -, -, hField⟩ :=
    retained_admissible_pair_small_fields G hGc h hh (r₀ := 1) one_pos
  refine ⟨cSmall / 2, C₁, pairSizeConstant c₄ C₁ C₂, by positivity, hC₁,
    lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro T hTh hL hRM 𝔥 β hβ0 hβc hPβ hβ p hp x hx X
  have ha := a0_pos T
  -- the hypotheses of the admissible pair at `(id, 0, 𝔥)`
  have hsz : ∀ μ y, vectorBlockSpacing T y * ‖(0 : Form1 N (SequenceAverages.N0 T)) μ y‖ ≤ cSmall / 2 ∧
      vectorBlockSpacing T y * ‖𝔥 μ y‖ ≤ cSmall / 2 := fun μ y => by
    refine ⟨by simp; positivity, ?_⟩
    have h1 := le_landauValueNorm (S := T) (fun _ => 1) (-1) 𝔥 μ y
    rw [neg_neg, Real.rpow_one] at h1
    simp only [landauSiteWeight, one_mul] at h1
    exact h1.trans ((le_max_left _ _).trans (hβ.trans hβc))
  have hP := (hField T hTh hL hRM (fun _ _ => 1) 0 𝔥 0 le_rfl (by rw [mul_zero]; exact hcS.le)
    (fun μ x => G.carrier.one_mem) (fun j _ μ ν y _ _ => by
      rw [show plaq ((fun _ _ => 1) : Config N (SequenceAverages.N0 T)) μ ν y = 1 from plaq_one μ ν y,
        Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
      positivity) hsz).1
  have ht : admissibleBlockFieldSize T p 𝔥 ≤ β := blockFieldSize_le T p 𝔥 hβ0 hβ
  have ht0 : admissibleBlockFieldSize T p (0 : Form1 N (SequenceAverages.N0 T)) = 0 := by
    unfold admissibleBlockFieldSize
    have : {r : ℝ | ∃ (μ : Fin 4) (y : Site (SequenceAverages.N0 T)), T.ef y ∈ T.Δy p.val ∧
        T.ef (y + unit _ μ) ∈ T.Δy p.val ∧ r = ‖(0 : Form1 N (SequenceAverages.N0 T)) μ y‖} ⊆ {0} := by
      rintro r ⟨μ, y, -, -, rfl⟩; simp
    rcases Set.subset_singleton_iff_eq.1 this with h0 | h0 <;> rw [h0] <;> simp
  have hPt : 0 ≤ admissibleBlockFieldSize T p 𝔥 := by
    unfold admissibleBlockFieldSize
    exact mul_nonneg (Lattices.sp_pos (k := T.k) T.Lpos _).le (Real.sSup_nonneg fun r ⟨_, _, _, _, hr⟩ => hr ▸ norm_nonneg _)
  have hsize := hP.size p hp
    ((mul_le_mul_of_nonneg_left ht (lt_of_lt_of_le (by positivity) (le_max_left _ _)).le).trans hPβ)
    (by rw [ht0, mul_zero]; exact zero_le_one) x hx
  have hprin := hP.principal x
  simp only [smul_zero, AverageHolo.moveC_zero] at hprin
  rw [hprin]
  refine ((hsize.2.2 X).1).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have := mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 36 * C₁)
  linarith

end RetainedSmallField
end CoreLean

end
