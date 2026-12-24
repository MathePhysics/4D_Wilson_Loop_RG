module

public import CoreLean.FF6
public import CoreLean.GWK2
public import CoreLean.GWB2c
public import CoreLean.SBW20
public import CoreLean.SBW42
public import CoreLean.WalkScalarFrameData
public import CoreLean.WalkVectorDirichletHolderFactor

@[expose] public section

/-! # `lem:g-walks`: the block bound of `𝓕_□` at the configurations small on `□̃⁹`

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968, 9984). At a configuration `𝐔` small on `□̃⁹`
with `α + α₁ ≤ c`, the frame `V` of `frame_walk_data` agrees with `𝐔` on `□̃⁵`, its links double the norms (the bound
of `RetainedScalarWalkData` at the backward bonds) and so do the transports of all blocks. `V` is small on `□̃⁵`; with
the parameters raised to `(c − α₁, α₁)` (`SmallOn.le_params`), the clipped kernel (`clipped_cube_vector_estimates_of_agree`)
and the Hölder kernel (`clipped_cube_vector_signed_holder_kernel_of_agree`) of the local sequence hold at `V` with
numbers depending on `c` only, taken in absolute value (`ClippedVectorKernel.abs`, `cvsghk_abs`). `gwF_HB_frame` gives
the block bound `(4a₀^{-2}K, 1, κ/2)` of `𝓕_□` in `□̃⁴` at `𝐔`.
* `cvsghk_abs`, `gwFh`, `gwF_HB_adm`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  CompressedInverse Transports

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The Hölder kernel with its number in absolute value.** -/
lemma cvsghk_abs {T : SeqDom} {U : Config N (SequenceAverages.N0 T)}
    {P : Module.End ℂ (Form1 N (SequenceAverages.N0 T))} {d : Bool} {β ρ B : ℝ}
    (h : ClippedVectorSignedGradientHolderKernel T U P d β ρ B) :
    ClippedVectorSignedGradientHolderKernel T U P d β ρ |B| := by
  intro y p hy i ν J m hm hJs hJ ζ Z₀ Zβ F hZ₀ hZβ hζ hF
  refine (h y p hy i ν J m hm hJs hJ ζ Z₀ Zβ F hZ₀ hZβ hζ hF).trans ?_
  have ha := SequenceAverages.a0_pos T
  have hy' := aB_pos T y
  have hX : 0 ≤ (Z₀ + Zβ) * (SequenceAverages.a0 T * aB T y) * Real.exp (-(ρ * T.dF y.1 p.1)) * m := by
    positivity
  have h1 := mul_le_mul_of_nonneg_right (le_abs_self B) hX
  nlinarith

/-- The number of the Hölder kernel of the local sequence, in absolute value. -/
def gwFh (T : SeqDom) (N : ℕ) (KoW CW' Koₜ Cₜ α β : ℝ) : ℝ :=
  |2 * signedSmallFieldHolderCoeff true T N (dsf1 T N)
      (CsV T N (dsf0 T) α (cDec T N (dsf0 T) α (etaW T N KoW CW' α) Cₜ Koₜ (dsf1 T N)))
      (864 * Real.sqrt 8 * N * (T.L : ℝ) ^ 8) α β *
    (16 * (T.L : ℝ) ^ 4 * CsV T N (dsf0 T) α (cDec T N (dsf0 T) α (etaW T N KoW CW' α) Cₜ Koₜ (dsf1 T N)))|

/-- **The block bound of `𝓕_□` in `□̃⁴` at the configurations small on `□̃⁹`.** -/
theorem gwF_HB_adm (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set GLN)) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ KoW CW' Koₜ Cₜ KoW₂ CW₂ Koₜ₂ Cₜ₂ C1 C2 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧
      ∀ S : SeqDom, hS S = h₀ → 12 * S.L ^ 2 ≤ S.L ^ S.mM → 3 ≤ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      S.toContSeq.r1 (3 / 8) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        2 ≤ e → m₀ ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
      ∀ (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))) {q : Cube S hM hR}
        (hq : (toDomainsDirichlet S hM hR hD).InD q)
        (U : Config N (SequenceAverages.N0 S)) {α α₁ : ℝ}, 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c →
        smallCfg G q.1 (enl q 9) U α α₁ →
        HasBlockBound (sourceKind1 (N := N) (S := S)) (fieldKind1 β) U (gwF hM hR hme heM hD hG U q) (enl q 4)
          (4 * ((SequenceAverages.a0 S)⁻¹ *
            ffK S (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N
              (gwKv (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N KoW CW' Koₜ Cₜ (18 * (S.L : ℝ) ^ 2 * c))
              (gwKg (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N KoW CW' Koₜ Cₜ (18 * (S.L : ℝ) ^ 2 * c))
              (gwFh (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N KoW₂ CW₂ Koₜ₂ Cₜ₂
                (18 * (S.L : ℝ) ^ 2 * c) β) C1 C2) / SequenceAverages.a0 S) 1
          (7 / 8 * dsf1 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N / 2) := by
  have hL3 : 3 ≤ 2 * h₀ + 1 := by omega
  obtain ⟨m₁, hm₁, a₁, KoW, CW', Koₜ, Cₜ, ha₁, hKer⟩ := clipped_cube_vector_estimates_of_agree G hGc hG hconn
    (2 * h₀ + 1) hL3
  obtain ⟨m₂, hm₂, a₂, KoW₂, CW₂, Koₜ₂, Cₜ₂, ha₂, hHol⟩ :=
    clipped_cube_vector_signed_holder_kernel_of_agree true G hGc hG hconn (2 * h₀ + 1) hL3 β hβ0 hβ1
  obtain ⟨m₃, hm₃, a₃, ha₃, hFr⟩ := frame_walk_data (N := N) G hGc hG hconn (2 * h₀ + 1) hL3
  obtain ⟨C1, hC10, hC1⟩ := prof_lip
  obtain ⟨C2, hC20, hC2⟩ := prof_second
  obtain ⟨Lr, hLr⟩ : ∃ Lr : ℝ, Lr = ((2 * h₀ + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hLr1 : (1 : ℝ) ≤ Lr := by rw [hLr]; push_cast; have : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg h₀; linarith
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = min (1 / 32) (min (a₁ / (18 * Lr ^ 2)) (min (a₂ / (18 * Lr ^ 2))
      (min (1 / (864 * Lr ^ 6)) (a₃ / (486 * Lr ^ 6))))) := ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [hcd]
    exact lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
      (by positivity))))
  refine ⟨max m₁ (max m₂ m₃), le_trans hm₁ (le_max_left _ _), c, hcpos, KoW, CW', Koₜ, Cₜ, KoW₂, CW₂, Koₜ₂, Cₜ₂,
    C1, C2, hC10, hC20, ?_⟩
  intro S hSh hML hM3 hTor hRM21 hsum hM hR e m' hme heM he hmm hRe hD q hq U α α₁ hα hα₁ hc hU
  have hSL : S.L = 2 * h₀ + 1 := by rw [L_eq S, hSh]
  have hLS : Lr = (S.L : ℝ) := by rw [hLr, hSL]
  have hRe' : 21 * (2 * h₀ + 1) ≤ S.L ^ (e - m') := by rw [← hSL]; exact hRe
  have hm1 : m₁ ≤ m' := le_trans (le_max_left _ _) hmm
  have hm2 : m₂ ≤ m' := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hmm
  have hm3 : m₃ ≤ m' := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hmm
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL6 : 0 < (S.L : ℝ) ^ 6 := by positivity
  have hL2 : 0 < (S.L : ℝ) ^ 2 := by positivity
  have h32 : c ≤ 1 / 32 := hcd ▸ min_le_left _ _
  have hca₁ : 18 * (S.L : ℝ) ^ 2 * c ≤ a₁ := by
    have h1 : c ≤ a₁ / (18 * Lr ^ 2) := hcd ▸ (min_le_right _ _).trans (min_le_left _ _)
    rw [← hLS]; rw [le_div_iff₀ (by positivity)] at h1; linarith
  have hca₂ : 18 * (S.L : ℝ) ^ 2 * c ≤ a₂ := by
    have h1 : c ≤ a₂ / (18 * Lr ^ 2) := hcd ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [← hLS]; rw [le_div_iff₀ (by positivity)] at h1; linarith
  have hc864 : 864 * (S.L : ℝ) ^ 6 * (α + α₁) ≤ 1 := by
    have h1 : c ≤ 1 / (864 * Lr ^ 6) := hcd ▸ (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
    rw [← hLS]; rw [le_div_iff₀ (by positivity)] at h1
    have : 864 * Lr ^ 6 * (α + α₁) ≤ 864 * Lr ^ 6 * c := mul_le_mul_of_nonneg_left hc (by positivity)
    linarith
  have hc486 : 486 * (S.L : ℝ) ^ 6 * (α + α₁) ≤ a₃ := by
    have h1 : c ≤ a₃ / (486 * Lr ^ 6) := hcd ▸ (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
    rw [← hLS]; rw [le_div_iff₀ (by positivity)] at h1
    have : 486 * Lr ^ 6 * (α + α₁) ≤ 486 * Lr ^ 6 * c := mul_le_mul_of_nonneg_left hc (by positivity)
    linarith
  -- the frame
  have hq' := inD_of_inDdir S hM hR hD hq
  obtain ⟨V, hVU, hdat, hVT⟩ := hFr S hSL hM hR hme heM he hm3 hRe' hTor hRM21 hsum hD q hq' U hα hα₁
    hc864 hc486 hU
  have hLink : ∀ ν x (Z : Mat), ‖Ad (V ν x)⁻¹ Z‖ ≤ 2 * ‖Z‖ := fun ν x Z => by
    have h := hdat.bond ⟨x + unit _ ν, ν, false⟩ Z
    simp only [Config.val, Bool.false_eq_true, ↓reduceIte, add_sub_cancel_right] at h
    exact h
  have hSmallU : SmallOn G S q.1 (enl q 9) U α α₁ := smallOn_of_smallCfg hU
  have hSmallV : SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 5) V α α₁ :=
    smallOn_congr (hSmallU.mono (tcube_mono S q.1 _ (by norm_num))) hVU
  have hSmallV' : SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 5) V (c - α₁) α₁ :=
    hSmallV.le_params (by linarith) le_rfl
  have hsc : c - α₁ + α₁ = c := sub_add_cancel c α₁
  -- the kernels at `V`
  have hker := (hKer S hSL hM hR hme heM he hm1 hRe' hD (wideDom_univ S) V V (fun _ _ _ => rfl) (c - α₁) α₁
    (by linarith) hα₁ (by rw [hsc]; exact h32) (by rw [hsc]; exact hca₁) q hq hSmallV').abs
  rw [scalarCubeDir_univ hM hR hme heM hD hq, hsc] at hker
  have hker' : ClippedVectorKernel (cubeT hM hR hq' hme heM) V (vectorCubeGreen hM hR hme heM hD hG V q)
      (gwKv (cubeT hM hR hq' hme heM) N KoW CW' Koₜ Cₜ (18 * (S.L : ℝ) ^ 2 * c))
      (gwKg (cubeT hM hR hq' hme heM) N KoW CW' Koₜ Cₜ (18 * (S.L : ℝ) ^ 2 * c)) := by
    rw [vectorCubeGreen_cubeT hme heM hD hG V hq]
    exact hker
  have hhol := cvsghk_abs (hHol S hSL hM hR hme heM he hm2 hRe' hD (wideDom_univ S) V V (fun _ _ _ => rfl)
    (c - α₁) α₁ (by linarith) hα₁ (by rw [hsc]; exact h32) (by rw [hsc]; exact hca₂) q hq hSmallV')
  rw [scalarCubeDir_univ hM hR hme heM hD hq, hsc] at hhol
  have hhol' : ClippedVectorGradientHolderKernel (cubeT hM hR hq' hme heM) V
      (vectorCubeGreen hM hR hme heM hD hG V q) β (7 / 8 * dsf1 (cubeT hM hR hq' hme heM) N)
      (gwFh (cubeT hM hR hq' hme heM) N KoW₂ CW₂ Koₜ₂ Cₜ₂ (18 * (S.L : ℝ) ^ 2 * c) β) := by
    rw [vectorCubeGreen_cubeT hme heM hD hG V hq]
    exact hhol
  -- the hypotheses of `gwF_HB_frame`
  have hM1 : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ hL1
  have hML' : 12 * (S.L : ℝ) ^ 2 ≤ (S.L : ℝ) ^ S.mM := by exact_mod_cast hML
  have hRM : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h2 : (S.L : ℝ) ^ 2 ≤ (S.L : ℝ) ^ S.mM := pow_le_pow_right₀ hL1 (by omega)
    have : 8 * (S.L : ℝ) ^ 3 ≤ 21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM :=
      calc 8 * (S.L : ℝ) ^ 3 = 8 * (S.L : ℝ) * (S.L : ℝ) ^ 2 := by ring
        _ ≤ 8 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ 21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM := by gcongr; norm_num
    linarith
  have hLT : 10 < S.L ^ S.mT := by
    have : 1 ≤ S.L ^ S.mM := Nat.one_le_pow _ _ S.Lpos
    omega
  have hUV : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → U μ x = V μ x :=
    fun μ x h1 h2 => (hVU μ x h1 h2).symm
  exact gwF_HB_frame hme heM hD hG hML hM3 hRM hLT hq he (cubeT_RM hme heM hD hq he)
    (cubeT_nT hme heM hD hq (hm₁.trans hm1)) hC10 hC1 hC20 hC2 V (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
    hβ0 hβ1.le hker' hhol' hLink hVT U hUV

end WalkFamilies
end CoreLean

end
