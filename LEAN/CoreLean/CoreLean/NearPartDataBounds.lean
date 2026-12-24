module

public import CoreLean.NearPartData
public import CoreLean.NearPartSizes

@[expose] public section

/-! # `lem:near-part-space`: `B_Q` and `δB_Q` satisfy `eq:near-cancellation-data`

BALABAN_CORE.tex (`959793639893`), proof of `lem:near-part-space`, "The sizes of the data": "By
Lemma `lem:near-data-differences`, applied at `𝐀 = t𝐀₀` and in the direction `δ𝐀`, the data `B_Q` and `δB_Q` satisfy
`eq:near-cancellation-data` with `α ≔ C_ndα_*`, `α' ≔ C_ndα'₂`, and `β ≔ β_d`."

`near_part_data`: under the hypotheses of `lem:near-data-differences` and of its derivative, the restrictions to the
bonds of `Q` of `B(𝐀)` and of `DB(𝐀)[δ𝐀]` (with values in `𝔤^c` by `nearB_sizes`) satisfy `DataBounds` with
`h = a_j/a_n`, the numbers `C(α + γ)` and `Cα'`, and the exponent `β`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational StepCubes WalkLocal PairConcrete
  SequenceOperators LatticePaths RetainedGauge BlockFormDirichlet RetainedNear

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`eq:near-cancellation-data` for `B_Q` and `δB_Q`** (see the module documentation). -/
theorem near_part_data (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (h₀ : ℕ) (hh : 1 ≤ h₀)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), hS S = h₀ → 2 ≤ Q.P.R₂ →
      ∀ (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM), Q.P.ϱ ≤ Q.layer.ϱb → 2 ≤ S.mT →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) (j : ℕ), 1 ≤ j → ∀ (hjn : j ≤ n)
      (hℓ : 32 * (ngR S n j * sp S.L S.k j) ≤ ellT S.L S.mT),
    ∀ (h A δA : Form1 N (SequenceAverages.N0 S)), (∀ μ x, A μ x ∈ G.lieC) → (∀ μ x, δA μ x ∈ G.lieC) →
      (∀ μ x, h μ x ∈ G.lieC) →
    ∀ {α γ α' : ℝ}, 0 ≤ γ → 0 < α' → α' ≤ α → α + γ ≤ c →
      sp S.L S.k n * sup1On S (cube0 S n k) A ≤ α →
      sp S.L S.k n ^ 2 * supGradOn S (cube0 S n k) (fun _ _ => 1) A ≤ α →
      sp S.L S.k n ^ 2 * holderGradOn S (cube0 S n k) n (fun _ _ => 1) β A ≤ α →
      sp S.L S.k n * sup1On S (cube0 S n k) δA ≤ α' →
      sp S.L S.k n ^ 2 * supGradOn S (cube0 S n k) (fun _ _ => 1) δA ≤ α' →
      sp S.L S.k n ^ 2 * holderGradOn S (cube0 S n k) n (fun _ _ => 1) β δA ≤ α' →
      sp S.L S.k (n + 1) * sup1On S (cube4 S n k) h ≤ γ →
      sp S.L S.k (n + 1) ^ 2 * supGradOn S (cube4 S n k) (fun _ _ => 1) h ≤ γ →
      sp S.L S.k (n + 1) ^ 2 * holderGradOn S (cube4 S n k) (n + 1) (fun _ _ => 1) β h ≤ γ →
      landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (fun _ _ => 1)
        (fun _ => 1) h ≤ γ →
      DataBounds (nearGraph (k := k) Q (by omega) hjn hM hℓ) (sp S.L S.k j / sp S.L S.k n) (C * (α + γ)) β
          (restrQ (nearGraph (k := k) Q (by omega) hjn hM hℓ)
            (liftGc hG (nearB Q n k j (hjn.trans (by omega)) h A))) ∧
        DataBounds (nearGraph (k := k) Q (by omega) hjn hM hℓ) (sp S.L S.k j / sp S.L S.k n) (C * α') β
          (restrQ (nearGraph (k := k) Q (by omega) hjn hM hℓ)
            (liftGc hG (fderiv ℂ (nearB Q n k j (hjn.trans (by omega)) h) A δA))) := by
  obtain ⟨c_nd, C_nd, hc_nd, hC_nd, hND⟩ := near_data_differences G hG hGc h₀ hh β hβ0 hβ2
  obtain ⟨c', C', hc', hC', hDD⟩ := near_data_derivative G hG hGc h₀ hh β hβ0 hβ2
  obtain ⟨c₀, K₀, hc₀, hK₀, hSZ⟩ := nearB_sizes G hG hGc h₀ hh β
  refine ⟨min c_nd (min (c' / 2) c₀), max (max C_nd C') 1, lt_min hc_nd (lt_min (by positivity) hc₀),
    lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro S Q hSh hR₂2 hM hϱ hmT n hn k j hj1 hjn hℓ h A δA hAl hδl hhl α γ α' hγ hα' hα'α hαγ hA0 hA1 hA2 hd0 hd1 hd2
    hh0 hh1 hh2 hland
  have hnk : n ≤ S.k := by omega
  have hj : j ≤ S.k := hjn.trans hnk
  have hα : 0 ≤ α := hα'.le.trans hα'α
  have hc1 : α + γ ≤ c_nd := hαγ.trans (min_le_left _ _)
  have hc2 : 2 * (α + γ) ≤ c' := by
    have := hαγ.trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
  have hc3 : α + γ ≤ c₀ := hαγ.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨-, hmB, -, hmD, -⟩ := hSZ S Q hSh hR₂2 hM hϱ hmT n hn k j hj hjn h A δA hAl hδl hhl hγ hα' hα'α hc3
    hA0 hA1 hA2 hd0 hd1 hd2 hland
  have hx0 : 0 ≤ sp S.L S.k j / sp S.L S.k n :=
    div_nonneg (Lattices.sp_pos (k := S.k) S.Lpos j).le (Lattices.sp_pos (k := S.k) S.Lpos n).le
  refine ⟨dataBounds_of Q hnk k hjn hM hℓ _ hmB _ _ β fun y ν μ μ' h1 h2 h3 h4 h4R => ?_,
    dataBounds_of Q hnk k hjn hM hℓ _ hmD _ _ β fun y ν μ μ' h1 h2 h3 h4 h4R => ?_⟩
  · obtain ⟨s1, s2, s3, s4, m2, m3, m4, p2, p3, p4⟩ := four_bonds Q hnk k hjn hM y ν μ μ' h1 h2 h3 h4
    obtain ⟨b1, b2, b3⟩ := hND S Q hSh hR₂2 hM hϱ hmT n hn k j hj hj1 hjn h A hAl hhl hα hγ hc1 hA0 hA1 hA2
      hh0 hh1 hh2 hland _ _ _ _ μ μ' s1 s2 s3 s4 m2 m3 m4 p2 p3 p4 (eBond_geo Q hnk k hjn hM y ν h1 h4R)
    have hm := (le_max_left C_nd C').trans (le_max_left (max C_nd C') 1)
    have hs : 0 ≤ α + γ := by linarith
    refine ⟨b1.trans ?_, b2.trans ?_, b3.trans ?_⟩
    · rw [show sp S.L S.k j / sp S.L S.k n * (max (max C_nd C') 1 * (α + γ)) =
        max (max C_nd C') 1 * (sp S.L S.k j / sp S.L S.k n) * (α + γ) by ring]
      gcongr
    · rw [show (sp S.L S.k j / sp S.L S.k n) ^ 2 * (max (max C_nd C') 1 * (α + γ)) =
        max (max C_nd C') 1 * (sp S.L S.k j / sp S.L S.k n) ^ 2 * (α + γ) by ring]
      gcongr
    · rw [show (sp S.L S.k j / sp S.L S.k n) ^ (2 + β) * (max (max C_nd C') 1 * (α + γ)) =
        max (max C_nd C') 1 * (sp S.L S.k j / sp S.L S.k n) ^ (2 + β) * (α + γ) by ring]
      have := Real.rpow_nonneg hx0 (2 + β)
      gcongr
  · obtain ⟨s1, s2, s3, s4, m2, m3, m4, p2, p3, p4⟩ := four_bonds Q hnk k hjn hM y ν μ μ' h1 h2 h3 h4
    obtain ⟨b1, b2, b3⟩ := hDD S Q hSh hR₂2 hM hϱ hmT n hn k j hj hj1 hjn h A δA hAl hδl hhl hα hγ hα' hα'α hc2
      hA0 hA1 hA2 hd0 hd1 hd2 hh0 hh1 hh2 hland _ _ _ _ μ μ' s1 s2 s3 s4 m2 m3 m4 p2 p3 p4
      (eBond_geo Q hnk k hjn hM y ν h1 h4R)
    have hm := (le_max_right C_nd C').trans (le_max_left (max C_nd C') 1)
    refine ⟨b1.trans ?_, b2.trans ?_, b3.trans ?_⟩
    · rw [show sp S.L S.k j / sp S.L S.k n * (max (max C_nd C') 1 * α') =
        max (max C_nd C') 1 * (sp S.L S.k j / sp S.L S.k n) * α' by ring]
      gcongr
    · rw [show (sp S.L S.k j / sp S.L S.k n) ^ 2 * (max (max C_nd C') 1 * α') =
        max (max C_nd C') 1 * (sp S.L S.k j / sp S.L S.k n) ^ 2 * α' by ring]
      gcongr
    · rw [show (sp S.L S.k j / sp S.L S.k n) ^ (2 + β) * (max (max C_nd C') 1 * α') =
        max (max C_nd C') 1 * (sp S.L S.k j / sp S.L S.k n) ^ (2 + β) * α' by ring]
      have := Real.rpow_nonneg hx0 (2 + β)
      gcongr

end RetainedSmallField
end CoreLean

end
