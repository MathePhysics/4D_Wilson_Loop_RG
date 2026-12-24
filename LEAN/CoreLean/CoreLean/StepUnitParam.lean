module

public import CoreLean.StepUnitReal
public import CoreLean.ParamGen
public import CoreLean.XPlus
public import CoreLean.ULPG

@[expose] public section

/-! # The operators with parameters on the grid `π_{n+1}` (steps A and B of the proof of `lem:activity-term`)

One family `(𝒦_ι)` of walk terms on the data with the constants `(B, 0, δ)`, with coefficients `a_ι` for which
`|a_ι| ≤ e^{16κ_p}e^{δd_{ω_ι}(y, y')/2}`; the parameters `s_ω` of the cubes of `π_{n+1}` which meet `X⁺(ω)` are such
coefficients (`paramP_walks`).
* `coef_summable`: `Σ_ιa_ι𝒦_ι` converges as an operator;
* `coef_entry_le`: the entries of a partial sum over walks with `d_ω(c₋, c'₋) ≥ 2E` are at most
  `N_𝒟Be^{16κ_p}e^{-δE/2}e^{-δd(c₋, c'₋)/4}`;
* `coef_image_le`: the norm of the partial sum between the functions on two sets of bonds of the scale `n`;
* `coef_split`: the sum is the sum over the walks which meet no cube of `σ₀` and the rest. -/

open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity SmallFieldBlocks SFBounds

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}
variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {B : ℝ}
  {δ : ℝ} {I : Type*} {ω : I → RWalk hD RW} {b : I → ℝ}
  {K : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The operator with coefficients of a family exists.** -/
theorem coef_summable (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hδ : 0 < δ)
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B 0 δ ω b K) {cf : I → ℂ} {κp : ℝ}
    (hpw : ∀ ι y y', ‖cf ι‖ ≤ Real.exp (16 * κp) * Real.exp (δ / 2 * (ω ι).dist y y')) {Φ : Quad S N}
    (hadm : ∀ ι, cf ι ≠ 0 → Admissible hD RW 𝔔 (ω ι).X Φ) : Summable fun ι => cf ι • K ι Φ := by
  have hRM : S.L ≤ S.R * S.L ^ S.mM := L_le_RM hR
  exact summable_clm_of_apply _ (cparam_block_bound_on hsep hK (dataKind_isBlockNorm (N := N) S hRM)
    (dataKind_isBlockNorm (N := N) S hRM) dataKind_isSeminormKind dataKind_isSeminormKind hδ hpw hadm (X := Set.univ)
    (fun _ _ => Set.subset_univ _) fun _ _ => Set.subset_univ _).1

/-- **The entries of a partial sum with coefficients** over walks with `d_ω(c₋, c'₋) ≥ 2E`. -/
theorem coef_entry_le (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hB : 0 ≤ B) (hδ : 0 < δ)
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B 0 δ ω b K) {cf : I → ℂ} {κp : ℝ}
    (hpw : ∀ ι y y', ‖cf ι‖ ≤ Real.exp (16 * κp) * Real.exp (δ / 2 * (ω ι).dist y y')) {Φ : Quad S N}
    (hadm : ∀ ι, cf ι ≠ 0 → Admissible hD RW 𝔔 (ω ι).X Φ) (Jc : Set I) {E : ℝ} (c c' : LBond S)
    (hfar : ∀ ι ∈ Jc, cf ι ≠ 0 → 2 * E ≤ (ω ι).dist (cm c) (cm c')) (Z : Mat) :
    ‖entry (∑' ι : Jc, cf ι.1 • K ι.1 Φ) c c' Z‖ ≤
      countND RW * B * Real.exp (16 * κp) * Real.exp (-(δ / 2 * E)) *
        Real.exp (-(δ / 2 / 2 * S.dF (cm c) (cm c'))) * ‖Z‖ := by
  have hRM : S.L ≤ S.R * S.L ^ S.mM := L_le_RM hR
  have hs : Summable fun ι : Jc => cf ι.1 • K ι.1 Φ := (coef_summable hsep hδ hK hpw hadm).subtype _
  have hentry : entry (∑' ι : Jc, cf ι.1 • K ι.1 Φ) c c' Z = ∑' ι : Jc, cf ι.1 • entry (K ι.1 Φ) c c' Z := by
    unfold entry
    rw [clm_tsum_apply hs, Pi.tsum_apply (clm_summable_apply hs (Pi.single c' Z))]
    rfl
  rw [hentry]
  refine (partial_entry_coef hsep hB hK cf Jc Φ (fun ι _ h => hadm ι h) c c' Z
    (X0 := Real.exp (16 * κp) * Real.exp (-(δ / 2 * E)) * Real.exp (-(δ / 2 / 2 * S.dF (cm c) (cm c'))) * ‖Z‖)
    (by positivity) fun ι hι ha _ => ?_).2.trans (le_of_eq (by ring))
  have h2E := hfar ι hι ha
  have hd := dF_le_dist (ω ι) (cm c) (cm c')
  have h1 := hpw ι (cm c) (cm c')
  have h2 := entry_le_of_family hRM hK ι Φ (hadm ι ha) c c' Z
  rw [zpow_zero, mul_one] at h2
  generalize (ω ι).dist (cm c) (cm c') = dω at h2E hd h1 h2
  have hexp : Real.exp (δ / 2 * dω) * Real.exp (-(δ * dω)) ≤
      Real.exp (-(δ / 2 * E)) * Real.exp (-(δ / 2 / 2 * S.dF (cm c) (cm c'))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have k1 := mul_le_mul_of_nonneg_left h2E (by positivity : 0 ≤ δ / 4)
    have k2 := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ δ / 4)
    linarith only [k1, k2]
  have hb := hK.b_nonneg ι
  have hZ := norm_nonneg Z
  calc ‖cf ι‖ * ‖entry (K ι Φ) c c' Z‖
      ≤ (Real.exp (16 * κp) * Real.exp (δ / 2 * dω)) * (b ι * Real.exp (-(δ * dω)) * ‖Z‖) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = b ι * Real.exp (16 * κp) * (Real.exp (δ / 2 * dω) * Real.exp (-(δ * dω))) * ‖Z‖ := by ring
    _ ≤ b ι * Real.exp (16 * κp) * (Real.exp (-(δ / 2 * E)) *
          Real.exp (-(δ / 2 / 2 * S.dF (cm c) (cm c')))) * ‖Z‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity)) hZ
    _ = _ := by ring

/-- **The norm of a partial sum with coefficients** between the functions on two sets of bonds of one scale, over walks
with `d_ω(c₋, c'₋) ≥ 2E`. -/
theorem coef_image_le (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hB : 0 ≤ B) (hδ : 0 < δ)
    (hr1 : (S.toContSeq).r1 (1 / 2) (δ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B 0 δ ω b K) {cf : I → ℂ} {κp : ℝ}
    (hpw : ∀ ι y y', ‖cf ι‖ ≤ Real.exp (16 * κp) * Real.exp (δ / 2 * (ω ι).dist y y')) {Φ : Quad S N}
    (hadm : ∀ ι, cf ι ≠ 0 → Admissible hD RW 𝔔 (ω ι).X Φ) (Jc : Set I) {E : ℝ} {n : ℕ} (R' R : Set (LBond S))
    (hR'n : ∀ c ∈ R', c.1.1 = n) (hRn : ∀ c ∈ R, c.1.1 = n)
    (hfar : ∀ c ∈ R', ∀ c' ∈ R, ∀ ι ∈ Jc, cf ι ≠ 0 → 2 * E ≤ (ω ι).dist (cm c) (cm c'))
    (μ : LBond S → Mat) (hμ : ∀ c, c ∉ R → μ c = 0) :
    ∑ c ∈ Finset.univ.filter (· ∈ R'), hs2 ((∑' ι : Jc, cf ι.1 • K ι.1 Φ) μ c) ≤
      N * (countND RW * B * Real.exp (16 * κp) * Real.exp (-(δ / 2 * E)) *
        (4 * (S.toContSeq).c1 (1 / 2) (δ / 2))) ^ 2 * ∑ c, hs2 (μ c) := by
  have hRM : S.L ≤ S.R * S.L ^ S.mM := L_le_RM hR
  have hC0 : 0 ≤ countND RW * B * Real.exp (16 * κp) * Real.exp (-(δ / 2 * E)) := by
    have : (0 : ℝ) ≤ countND RW := by unfold countND; positivity
    positivity
  obtain ⟨R₂, hR₂⟩ : ∃ R₂, R₂ = R' ∪ R := ⟨_, rfl⟩
  have hin1 : ∀ c ∈ R', c ∈ R₂ := fun c hc => hR₂ ▸ Or.inl hc
  have hin2 : ∀ c ∈ R, c ∈ R₂ := fun c hc => hR₂ ▸ Or.inr hc
  have hrow : ∀ c, c ∈ R₂ → ∑ c' ∈ Finset.univ.filter (· ∈ R₂),
      Real.exp (-(δ / 2 / 2 * S.dF (cm c) (cm c'))) ≤ 4 * (S.toContSeq).c1 (1 / 2) (δ / 2) :=
    row_sum_dF R₂ n (fun c hc => (show c ∈ R' ∪ R from hR₂ ▸ hc).elim (hR'n c) (hRn c)) hRM (half_pos hδ) hr1
  have hsub1 : Finset.univ.filter (· ∈ R) ⊆ Finset.univ.filter (· ∈ R₂) :=
    Finset.monotone_filter_right _ fun c _ h => hin2 c h
  have hsub2 : Finset.univ.filter (· ∈ R') ⊆ Finset.univ.filter (· ∈ R₂) :=
    Finset.monotone_filter_right _ fun c _ h => hin1 c h
  have h := kernel_image_le (Finset.univ.filter (· ∈ R')) (Finset.univ.filter (· ∈ R))
    (fun c c' Z => entry (∑' ι : Jc, cf ι.1 • K ι.1 Φ) c c' Z)
    (fun c c' => countND RW * B * Real.exp (16 * κp) * Real.exp (-(δ / 2 * E)) *
      Real.exp (-(δ / 2 / 2 * S.dF (cm c) (cm c')))) (fun c c' => by positivity)
    (fun c hc c' hc' Z => coef_entry_le hsep hB hδ hK hpw hadm Jc c c'
      (hfar c (Finset.mem_filter.1 hc).2 c' (Finset.mem_filter.1 hc').2) Z)
    (K := countND RW * B * Real.exp (16 * κp) * Real.exp (-(δ / 2 * E)) * (4 * (S.toContSeq).c1 (1 / 2) (δ / 2)))
    (fun c hc => by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ =>
        (Real.exp_pos _).le).trans (hrow c (hin1 c (Finset.mem_filter.1 hc).2))) hC0)
    (fun c' hc' => by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ =>
        (Real.exp_pos _).le).trans ?_) hC0
      refine le_of_eq_of_le (Finset.sum_congr rfl fun c _ => ?_) (hrow c' (hin2 c' (Finset.mem_filter.1 hc').2))
      rw [S.dF_comm]) μ
  rw [sum_hs2_filter R μ hμ]
  refine le_of_eq_of_le (Finset.sum_congr rfl fun c _ => ?_) h
  rw [apply_eq_sum_entry_supp _ (Finset.univ.filter (· ∈ R)) μ fun c hc => hμ c fun h =>
    hc (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)]

/-- **The sum with parameters** is the sum over the walks with the coefficient `1` and the rest. -/
theorem coef_split (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hδ : 0 < δ)
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B 0 δ ω b K) {cf : I → ℂ} {κp : ℝ}
    (hpw : ∀ ι y y', ‖cf ι‖ ≤ Real.exp (16 * κp) * Real.exp (δ / 2 * (ω ι).dist y y')) {Φ : Quad S N}
    (hadm : ∀ ι, cf ι ≠ 0 → Admissible hD RW 𝔔 (ω ι).X Φ) (J : Set I) (hJ : ∀ ι ∈ J, cf ι = 1) :
    ∑' ι, cf ι • K ι Φ = ∑' ι : J, K ι.1 Φ + ∑' ι : (Jᶜ : Set I), cf ι.1 • K ι.1 Φ := by
  have hs := coef_summable hsep hδ hK hpw hadm
  rw [← hs.tsum_subtype_add_tsum_subtype_compl J]
  congr 1
  exact tsum_congr fun ι => by rw [hJ _ ι.2, one_smul]

/-- The parameter of a walk whose set `X⁺` meets no cube of `σ₀` is `1`. -/
lemma cellParam_eq_one {m n : ℕ} (hmn : m + n ≤ S.mT + S.k) {Yc : Set (Tor (ellT S.L S.mT))}
    (s : Tor (ellT S.L S.mT) → ℂ) {ω₀ : RWalk hD RW} (h : meetCellsP m n Yc ω₀ = ∅) :
    cellParam (cellsP hmn Yc) s ω₀ = 1 := by
  have : cellsP hmn Yc ω₀ = ∅ := Finset.eq_empty_of_forall_notMem fun c hc => by
    have := mem_cellsP.1 hc
    rw [h] at this
    exact this
  rw [cellParam, this, Finset.prod_empty]

end WalkFamilies
end CoreLean

end
