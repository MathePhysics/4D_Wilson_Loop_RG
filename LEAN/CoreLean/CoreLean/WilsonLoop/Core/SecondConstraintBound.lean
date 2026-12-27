module

public import CoreLean.WilsonLoop.Core.BoxPairTrivial
public import CoreLean.WilsonLoop.Core.ChainFirstFields
public import CoreLean.WilsonLoop.Core.ChainOuterBound
public import CoreLean.WilsonLoop.Core.ComplexAverageGauge
public import CoreLean.WilsonLoop.Core.ComplexMinimiserDefined
public import CoreLean.WilsonLoop.Core.PrincipalConstraintNearOne
public import CoreLean.WilsonLoop.Core.ThirdConfigDomains

/-!
# The constraint field of the second field of the chain

The constraint field `𝔟₂ = 𝖻(𝖵^c[𝐔], 𝖵_{c₃})` of the second field `𝐇₂` of the chain (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `eq:chain-fields`) compares, on the bonds with an end in
a box, the data of the cut sequence with the averages of the first configuration `c₃`.  This file
proves its bound `eq:second-constraint` in the proof of `lem:boundary-field-second`.

Below the layer `n` the data are trivial, also on the bonds which the factors `eq:block-mean-factor`
read, and there `c₃` is a transform near `1` of a small move of the trivial configuration.  On the
layer `n` the datum `V₀[𝐔]` is a transform near `1` of the average of `c₃`.  These two properties of
`c₃`, which the Core takes from `prop:first-configuration`, `prop:box-pair`, `lem:collar-flow`,
`lem:chain-link` and the first part of the proof of `prop:second-configuration`, are the hypothesis
`Label.AreSmallOld.IsFirstConfigNearBoxes`.

## Main statements

* `Scales.exists_complexAverages_near_one`: the averages of a transform of `e^{ia₀𝔞}` near `1` ("The
  averages of the first configuration in a box").
* `Label.AreSmallOld.sites_subset_chainOuterRegion`: the cells of the ends of a bond of the outer
  part of the cut sequence lie in `𝒴`.
* `Label.AreSmallOld.mem_chainCutTrivialBonds_of_mem_sites`: the factors of the constraint field at
  a bond with an end in a box read trivial data.
* `Label.AreSmallOld.exists_secondFieldRows_le`: the bound `eq:second-constraint`.

## References

* Core, `lem:boundary-field-second`, `eq:second-constraint`, `eq:box-first-gauge`,
  `eq:box-first-transports`, `def:chain-fields`, `def:box-pair`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks RetainedGauge RetainedVariational SequenceIndex

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section Units

variable {v w M : (Matrix (Fin N) (Fin N) ℂ)ˣ} {K ϑ : ℝ}

/-- `‖vMw⁻¹‖‖(vMw⁻¹)⁻¹‖ ≤ 4K` if `‖M‖‖M⁻¹‖ ≤ K` and `v`, `w` are within `1/4` of `1`. -/
private theorem norm_mul_norm_inv_le [NeZero N] (hM : ‖(M : Mat)‖ * ‖(M⁻¹ : GLN).val‖ ≤ K)
    (hv : ‖(v : Mat) - 1‖ ≤ ϑ) (hw : ‖(w : Mat) - 1‖ ≤ ϑ) (hϑ : ϑ ≤ 1 / 4) :
    ‖((v * M * w⁻¹ : GLN) : Mat)‖ * ‖((v * M * w⁻¹ : GLN)⁻¹).val‖ ≤ 4 * K := by
  have h₁ := Units.norm_mul_norm_inv_le_two norm_one.le v (hv.trans hϑ)
  have h₂ := Units.norm_mul_norm_inv_le_two norm_one.le w (hw.trans hϑ)
  have h₃ : ‖((v * M * w⁻¹ : GLN) : Mat)‖ ≤ ‖(v : Mat)‖ * ‖(M : Mat)‖ * ‖(w⁻¹ : GLN).val‖ := by
    rw [Units.val_mul, Units.val_mul]
    exact (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
  have h₄ : ‖((v * M * w⁻¹ : GLN)⁻¹).val‖ ≤
      ‖(w : Mat)‖ * (‖(M⁻¹ : GLN).val‖ * ‖(v⁻¹ : GLN).val‖) := by
    rw [mul_inv_rev, mul_inv_rev, inv_inv, Units.val_mul, Units.val_mul]
    exact (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
  calc _ ≤ ‖(v : Mat)‖ * ‖(M : Mat)‖ * ‖(w⁻¹ : GLN).val‖ *
        (‖(w : Mat)‖ * (‖(M⁻¹ : GLN).val‖ * ‖(v⁻¹ : GLN).val‖)) := by gcongr
    _ = (‖(v : Mat)‖ * ‖(v⁻¹ : GLN).val‖) * (‖(w : Mat)‖ * ‖(w⁻¹ : GLN).val‖) *
        (‖(M : Mat)‖ * ‖(M⁻¹ : GLN).val‖) := by ring
    _ ≤ 2 * 2 * K := by gcongr
    _ = _ := by ring

/-- `‖(vMw⁻¹)M⁻¹ - 1‖ ≤ 4Kϑ` if `‖M‖‖M⁻¹‖ ≤ K` and `v`, `w` are within `ϑ ≤ 1/4` of `1`. -/
private theorem norm_conj_mul_inv_sub_one_le (hK : 1 ≤ K)
    (hM : ‖(M : Mat)‖ * ‖(M⁻¹ : GLN).val‖ ≤ K)
    (hv : ‖(v : Mat) - 1‖ ≤ ϑ) (hw : ‖(w : Mat) - 1‖ ≤ ϑ) (hϑ : ϑ ≤ 1 / 4) :
    ‖((v * M * w⁻¹ * M⁻¹ : GLN) : Mat) - 1‖ ≤ 4 * K * ϑ := by
  have hϑ₀ := (norm_nonneg _).trans hv
  have h₁ := Units.norm_conj_sub_one_le M hM (Units.norm_inv_sub_one_le_two_mul _ hw (by linarith))
  have h₂ := one_add_norm_mul_sub_one (v : Mat) ((M : Mat) * (w⁻¹ : GLN).val * (M⁻¹ : GLN).val)
  have e : ((v * M * w⁻¹ * M⁻¹ : GLN) : Mat) =
      v * ((M : Mat) * (w⁻¹ : GLN).val * (M⁻¹ : GLN).val) := by
    simp only [Units.val_mul, mul_assoc]
  rw [e]
  have h₃ := norm_nonneg ((v : Mat) - 1)
  have h₄ := norm_nonneg ((M : Mat) * (w⁻¹ : GLN).val * (M⁻¹ : GLN).val - 1)
  have h₅ : ϑ ≤ K * ϑ := le_mul_of_one_le_left hϑ₀ hK
  nlinarith

end Units

/-- **The averages of a transform of `e^{ia₀𝔞}` near `1`** (Core, "The averages of the first
configuration in a box", the proof of `lem:boundary-field-second`): there are numbers `c > 0` and
`K ≥ 1`, depending on `G` and `L`, with the following property.  On the bonds of a union `Λ` of
cells of `T^{(n)}` let `U = (e^{ia₀𝔞})^P`, with `𝔞` in `𝔤ᶜ` and `a_n‖𝔞‖ ≤ t ≤ c`, and `P` in `Gᶜ`
and within `p ≤ c` of `1`.  Then the averages `M^i(U)`, `i ≤ n`, lie in `Gᶜ` and within `K(p + t)`
of `1` at the bonds of `T^{(i)}` in `Λ`. -/
theorem Scales.exists_complexAverages_near_one [NeZero N] (G : GaugeGroup N)
    [CompactSpace G.carrier] (L : ℕ) :
    ∃ c > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {n : ℕ} {hn : n ≤ S.k}
      {Λ : Finset (Site S.size)}, (S.cells n hn).IsUnion Λ → ∀ {U : Config N S.size}
      {P : Site S.size → GLN} {𝔞 : Form1 N S.size} {p t : ℝ}, p ≤ c → 0 ≤ t → t ≤ c →
      (∀ x ∈ Λ, P x ∈ G.complexified ∧ ‖(P x : Mat) - 1‖ ≤ p) →
      (∀ b ∈ bondsIn Λ, 𝔞 b.1 b.2 ∈ G.lieC ∧ S.spacing n * ‖𝔞 b.1 b.2‖ ≤ t) →
      EqOnBondsIn Λ U ((moveC 1 (((S.spacing 0 : ℝ) : ℂ) • 𝔞)).gauge P) →
      ∀ {i : ℕ} {hi : i ≤ S.k}, i ≤ n → ∀ {b : Fin 4 × Site (S.cellNum i)},
      b ∈ S.bondsWithin i hi Λ → S.complexAverages U i b.1 b.2 ∈ G.complexified ∧
        ‖(S.complexAverages U i b.1 b.2 : Mat) - 1‖ ≤ K * (p + t) := by
  have hG := G.lieInput_of_compactSpace
  rcases Nat.eq_zero_or_pos (L / 2) with hL0 | hL0
  · refine ⟨1, one_pos, 1, le_rfl, fun {S} hS ↦ absurd S.three_le_L ?_⟩
    omega
  obtain ⟨c₁, K, hc₁, hK, hnorm⟩ := exists_norm_complexAverage_moveC_spacing_sub_one_le G hG L
  obtain ⟨c₂, hc₂, hmem⟩ := exists_complexAverage_moveC_one_mem_complexified (G := G) hL0
  refine ⟨min (1 / (4 * K)) (min c₁ c₂), by positivity, 4 * K, by linarith, ?_⟩
  intro S hS hmT n hn Λ hΛ U P 𝔞 p t hp ht₀ ht hP h𝔞 hU i hi hin b hb
  classical
  simp only [le_min_iff] at hp ht
  rw [le_div_iff₀ (by positivity)] at hp ht
  have hb' := Scales.mem_bondsWithin.1 hb
  -- the form cut to `Λ`
  let A : Form1 N S.size := fun μ x ↦ if (μ, x) ∈ bondsIn Λ then 𝔞 μ x else 0
  have hAl (μ x) : A μ x ∈ G.lieC := by
    by_cases h : (μ, x) ∈ bondsIn Λ
    · simpa only [A, ite_eq_left h] using (h𝔞 _ h).1
    · simp only [A, ite_eq_right h]
      exact (G.lieCSubmodule hG).zero_mem
  have hAn (μ x) : S.spacing n * ‖A μ x‖ ≤ t := by
    by_cases h : (μ, x) ∈ bondsIn Λ
    · simpa only [A, ite_eq_left h] using (h𝔞 _ h).2
    · simpa only [A, ite_eq_right h, norm_zero, mul_zero] using ht₀
  have hUA : EqOnBondsIn Λ U ((moveC 1 (((S.spacing 0 : ℝ) : ℂ) • A)).gauge P) := fun d hd ↦ by
    rw [hU d hd]
    simp only [Config.gauge, moveC, Pi.smul_apply, A, Prod.mk.eta, ite_eq_left hd]
  have hav : S.complexAverages U i b.1 b.2 = P ((S.cells i hi).centre b.2) *
      S.complexAverage i hi (moveC 1 (((S.spacing 0 : ℝ) : ℂ) • A)) b.1 b.2 *
        (P ((S.cells i hi).centre (b.2 + unit _ b.1)))⁻¹ := by
    rw [Scales.complexAverages_congr hΛ hUA hin hb, Scales.complexAverages_of_le _ hi,
      Scales.complexAverage_gauge]
    rfl
  have hi₀ := S.spacing_pos i
  have hn₀ := S.spacing_pos n
  have hin' : S.spacing i / S.spacing n ≤ 1 := (div_le_one hn₀).2 (S.spacing_monotone hin)
  obtain ⟨-, h₁⟩ := hnorm hS hmT hAl ht₀ ht.2.1 hi hin (b := b) fun ν x _ ↦ hAn ν x
  replace h₁ := h₁.trans (mul_le_of_le_one_right (by positivity) hin')
  have h₂ := hmem (S := S) (by have := S.L_eq_two_mul_blockRadius_add_one; omega) hmT (n := i)
    (hn := hi) (X := ((S.spacing 0 : ℝ) : ℂ) • A) (b := b) (t := t) ht.2.2
    (fun c _ ↦ (G.lieCSubmodule hG).smul_mem _ (hAl _ _))
    (Scales.normLeOnBlocks_spacing_smul_iff.2 fun ν x _ _ ↦
      (mul_le_mul_of_nonneg_right (S.spacing_monotone hin) (norm_nonneg _)).trans (hAn ν x))
  obtain ⟨h₃, h₄⟩ := hP _ hb'.1
  obtain ⟨h₅, h₆⟩ := hP _ hb'.2
  rw [hav]
  refine ⟨mul_mem (mul_mem h₃ h₂) (inv_mem h₅), ?_⟩
  have hp₀ := (norm_nonneg _).trans h₄
  have hpK : p ≤ K * p := le_mul_of_one_le_left hp₀ hK
  have h₇ := Units.norm_inv_sub_one_le_two_mul _ h₆ (by linarith)
  rw [Units.val_mul, Units.val_mul]
  set M := S.complexAverage i hi (moveC 1 (((S.spacing 0 : ℝ) : ℂ) • A)) b.1 b.2
  set u := P ((S.cells i hi).centre b.2)
  set v := P ((S.cells i hi).centre (b.2 + unit _ b.1))
  have h₈ := one_add_norm_mul_sub_one (u : Mat) (M : Mat)
  have h₉ := one_add_norm_mul_sub_one ((u : Mat) * (M : Mat)) ((v⁻¹ : GLN) : Mat)
  have n₁ := norm_nonneg ((u : Mat) - 1)
  have n₂ := norm_nonneg ((M : Mat) - 1)
  have n₃ := norm_nonneg (((v⁻¹ : GLN) : Mat) - 1)
  have h₁₀ : ‖(u : Mat) * M - 1‖ ≤ 5 / 4 * (K * (p + t)) := by nlinarith
  nlinarith [norm_nonneg ((u : Mat) * M - 1)]

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N} [CompactSpace G.carrier]
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔟 : BoundaryParams C G}

namespace AreSmallOld

omit [CompactSpace G.carrier] in
/-- **The cells of the ends of a bond of the outer part lie in `𝒴`** (Core `def:chain-sequences`):
for a bond `c` of the layer `j` of the outer part of the cut sequence, with both ends in `𝒴`, the
cells of `T^{(j)}` of its ends lie in `𝒴`.  Up to the order `h + 1` the set `𝒴` is a union of these
cells, and above it `𝒴` contains the old domain `Ω''_{j-1}`, in which `Ω''_j` lies deep. -/
theorem sites_subset_chainOuterRegion {j : ℕ} {hj : j ≤ C.k} {c : Fin 4 × Site (C.cellNum j)}
    (hc : c ∈ outerSeq[h𝒳, hL, 𝔟].layerBonds j hj)
    (hY : c ∈ C.bondsWithin j hj (ℓ.chainOuterRegion P.toOperationParams 𝒳))
    {q : Site (C.cellNum j)} (hq : q = c.2 ∨ q = c.2 + unit _ c.1) :
    (C.cells j hj).sites q ⊆ ℓ.chainOuterRegion P.toOperationParams 𝒳 := by
  have hY' := Scales.mem_bondsWithin.1 hY
  have hqY : (C.cells j hj).centre q ∈ ℓ.chainOuterRegion P.toOperationParams 𝒳 := by
    rcases hq with rfl | rfl
    exacts [hY'.1, hY'.2]
  rcases le_or_gt j (P.oldOrder n + 1) with hjh | hjh
  · have hU : (C.cells j hj).IsUnion (ℓ.chainOuterRegion P.toOperationParams 𝒳) :=
      (CubeGrid.IsUnion.biUnion fun X hX ↦ (isUnion_oldNbhd (h𝒳 X hX).oldOrder_lt 2).of_dvd
        ((Scales.cells_side_dvd_cells hj _ hjh).trans
          (C.cells_side_dvd_r _))).compl
    exact (congrArg _ (CubeGrid.cubeOf_centre (g := C.cells j hj) q)).symm.trans_le (hU _ hqY)
  · intro w hw
    by_contra hwY
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    have hsub : outerSeq[h𝒳, hL, 𝔟].Ω (m + 1) ⊆ (h𝒳.chainOldSeq hL).Ω (m + 1) := by
      rw [h𝒳.chainOuterSeq_Ω hL 𝔟.M₁_le 𝔟.eMc_add_two_le (by omega)]
      exact inter_subset_left.trans (chainCutΩ_subset_chainOldΩ _)
    have hwΩ : w ∈ ((h𝒳.chainOldSeq hL).Ω m)ᶜ := mem_compl.2 fun h ↦
      hwY (h𝒳.chainOldΩ_subset_chainOuterRegion hL (by omega) h)
    have hsep := (h𝒳.chainOldSeq hL).sep m (by omega) (by omega) w hwΩ
    have hw' : dinf w ((C.cells (m + 1) hj).centre q) ≤ C.L ^ (m + 1) := by
      have h := (C.cells (m + 1) hj).dinf_centre_cubeOf_le w
      rw [CubeGrid.mem_sites.1 hw] at h
      exact h.trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
    have hstep := CubeGrid.dinf_centre_add_unit_le (g := C.cells (m + 1) hj) c.2 c.1
    have hs : (C.cells (m + 1) hj).side = C.L ^ (m + 1) := rfl
    have hM : C.L * C.L ≤ C.L ^ C.eM := by
      rw [← pow_two]
      exact Nat.pow_le_pow_right C.L_pos (by have := 𝔟.eMc_add_two_le; omega)
    have hbig : 2 * C.L ^ (m + 1) ≤ 27 * C.L ^ C.eM * C.L ^ m := by
      calc _ = 2 * C.L * C.L ^ m := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by nlinarith)
    obtain ⟨p, hp, hpq⟩ : ∃ p ∈ outerSeq[h𝒳, hL, 𝔟].Ω (m + 1),
        dinf ((C.cells (m + 1) hj).centre q) p ≤ C.L ^ (m + 1) := by
      rcases ((DomainSeq.mem_layerBonds _).1 hc).1 with h | h <;> refine ⟨_, h, ?_⟩ <;>
        rcases hq with rfl | rfl
      · exact (dinf_self _).trans_le (Nat.zero_le _)
      · exact (dinf_comm _ _).trans_le hstep
      · exact hstep
      · exact (dinf_self _).trans_le (Nat.zero_le _)
    have h₁ := hsep p (hsub hp)
    have h₂ := dinf_triangle w ((C.cells (m + 1) hj).centre q) p
    have h₃ : 0 < C.L ^ (m + 1) := pow_pos C.L_pos _
    omega

/-- **The data which the factors at an end of a bond in a box read are trivial** (Core, the proof of
`lem:boundary-field-second`, "The constraint field": "the datum is `1`, also on the bonds of the
next finer layer in the blocks of its ends, which lie in `𝒵''`"): let `c` be a bond of the layer `j`
of the outer part of the cut sequence, with both ends in `𝒴` and an end in the box `Λ_X`, and let
`q` be an end of `c` which does not lie in the domain `Ω_j`.  Then a bond of a layer `i < j` in the
cell of `q` is a bond on which `𝖵^c` is trivial, with both ends in `Λ_X`. -/
theorem mem_chainCutTrivialBonds_of_mem_sites {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳)
    {j : ℕ} {hj : j ≤ C.k} {c : Fin 4 × Site (C.cellNum j)}
    (hc : c ∈ outerSeq[h𝒳, hL, 𝔟].layerBonds j hj)
    (hΛ : c ∈ C.bondsMeeting j hj (ℓ.treatedBox P.toOperationParams X))
    (hY : c ∈ C.bondsWithin j hj (ℓ.chainOuterRegion P.toOperationParams 𝒳))
    {q : Site (C.cellNum j)} (hq : q = c.2 ∨ q = c.2 + unit _ c.1)
    (hqΩ : (C.cells j hj).centre q ∉ outerSeq[h𝒳, hL, 𝔟].Ω j) {i : ℕ} {hi : i ≤ C.k} (hij : i < j)
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ outerSeq[h𝒳, hL, 𝔟].layerBonds i hi)
    (h₀ : (C.cells i hi).centre b.2 ∈ (C.cells j hj).sites q)
    (h₁ : (C.cells i hi).centre (b.2 + unit _ b.1) ∈ (C.cells j hj).sites q) :
    b ∈ ℓ.chainCutTrivialBonds P.toOperationParams 𝒳 i hi ∧
      b ∈ C.bondsWithin i hi (ℓ.treatedBox P.toOperationParams X) := by
  have hin : j ≤ n := DomainSeq.le_of_mem_layerBonds
    (chainOuterSeq_Ω_succ 𝔟.M₁_le 𝔟.eMc_add_two_le) hc
  have hqX : (C.cells j hj).centre q ∈ (C.pi n ℓ.ord_le).unionSites X := by
    have h := Scales.mem_bondsWithin.1 ((h𝒳 X hX).bondsMeeting_treatedBox_subset_bondsWithin hj hin
      hΛ)
    rcases hq with rfl | rfl
    exacts [h.1, h.2]
  -- the end `q` lies in the box
  have hqΛ : (C.cells j hj).centre q ∈ ℓ.treatedBox P.toOperationParams X := by
    by_contra hqΛ
    refine hqΩ ((h𝒳.mem_chainOuterSeq_Ω_iff hL 𝔟.M₁_le 𝔟.eMc_add_two_le
      (fun h ↦ hqΛ (h𝒳.treatedBoxRegion_inter_unionSites hX ▸ mem_inter.2 ⟨h, hqX⟩)) _).2 ?_)
    rw [chainNewSeq_Ω, chainNewΩ, ite_eq_left hin]
    exact mem_union_right _ (unionSites_subset_treatedRegion hX hqX)
  have hcell : (C.cells j hj).sites q ⊆ ℓ.treatedBox P.toOperationParams X :=
    (congrArg _ (CubeGrid.cubeOf_centre (g := C.cells j hj) q)).symm.trans_le
      (((h𝒳 X hX).isUnion_treatedBox.of_dvd (C.cells_side_dvd_pi ℓ.ord_le)).of_dvd
        (Scales.cells_side_dvd_cells hj ℓ.ord_le hin) _ hqΛ)
  have hY' := sites_subset_chainOuterRegion hc hY hq
  rcases h𝒳.eq_or_mem_chainCutTrivialBonds_of_chainOuterSeq 𝔟 hL hb
    (Scales.mem_bondsWithin.2 ⟨hY' h₀, hY' h₁⟩)
    (Scales.mem_bondsMeeting.2 (Or.inl (mem_treatedBoxRegion.2 ⟨X, hX, hcell h₀⟩))) with h | h
  · omega
  · exact ⟨h.2.1, Scales.mem_bondsWithin.2 ⟨hcell h₀, hcell h₁⟩⟩

variable (h𝒳 hL 𝔟)

/-- **What the constraint field of `𝐇₂` reads of the first configuration in the boxes** (Core, the
proof of `lem:boundary-field-second`): the configuration `c₃`, here `c`, and the reference data
`W₀ = V₀[𝐔]` have in the box `Λ_X` of every component `X ⊂ Y` of `𝒳` the two properties

* `c₃ = (e^{ia₀𝔞})^P` on the bonds of `Λ_X`, with a form `𝔞` in `𝔤ᶜ`, `a_n‖𝔞‖ ≤ t`, and a gauge
  transformation `P` in `Gᶜ` within `p` of `1` (`eq:box-first-gauge`, from the fourth of the four
  facts of the proof of `prop:second-configuration`, `eq:box-gauges-close`, `lem:chain-link` and
  `lem:collar-flow`), with `p = CMς₃` and `t = Cς₃`;
* `V₀[𝐔](c) = u₀(c₋) M^n(c₃)(c) u₀(c₊)⁻¹` on the bonds of the layer `n` of the outer part of the cut
  sequence with an end in `Λ_X`, with `u₀ = u₀[𝐔]` in `Gᶜ` within `ϑ` of `1` (`def:box-pair`(iv) and
  `prop:box-pair`(iii), with `M^n(c₃)(c) = V^r_Λ[𝐔](c)`, the datum of the first configuration,
  `prop:first-configuration`), and `M^n(c₃)(c)` in `Gᶜ` with `‖M^n(c₃)(c)‖‖M^n(c₃)(c)⁻¹‖ ≤ K`
  (`eq:first-averages`; there `K = (9/4)²`). -/
structure IsFirstConfigNearBoxes (Y : Finset (C.pi n ℓ.ord_le).Idx) (W₀ : ComplexData N C.toScales)
    (c : Config N C.size) (K p t ϑ : ℝ) : Prop where
  /-- In the boxes `c` is a transform near `1` of a small move of the trivial configuration. -/
  exists_gauge : ∀ X ∈ 𝒳, X ⊆ Y → ∃ (P' : Site C.size → GLN) (𝔞 : Form1 N C.size),
    (∀ x ∈ ℓ.treatedBox P.toOperationParams X, P' x ∈ G.complexified ∧ ‖(P' x : Mat) - 1‖ ≤ p) ∧
    (∀ b ∈ bondsIn (ℓ.treatedBox P.toOperationParams X),
      𝔞 b.1 b.2 ∈ G.lieC ∧ C.spacing n * ‖𝔞 b.1 b.2‖ ≤ t) ∧
    EqOnBondsIn (ℓ.treatedBox P.toOperationParams X) c
      ((moveC 1 (((C.spacing 0 : ℝ) : ℂ) • 𝔞)).gauge P')
  /-- On the bonds of the layer `n` with an end in a box the reference data are a transform near `1`
  of the averages of `c`. -/
  exists_datum : ∀ X ∈ 𝒳, X ⊆ Y → ∃ u : Site (C.cellNum n) → GLN,
    (∀ y, u y ∈ G.complexified ∧ ‖(u y : Mat) - 1‖ ≤ ϑ) ∧
    ∀ b ∈ outerSeq[h𝒳, hL, 𝔟].layerBonds n ℓ.ord_le,
      b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X) →
      W₀ n b.1 b.2 = u b.2 * C.complexAverages c n b.1 b.2 * (u (b.2 + unit _ b.1))⁻¹ ∧
      C.complexAverages c n b.1 b.2 ∈ G.complexified ∧
      ‖(C.complexAverages c n b.1 b.2 : Mat)‖ *
        ‖((C.complexAverages c n b.1 b.2)⁻¹ : GLN).val‖ ≤ K

variable {h𝒳 hL 𝔟}

/-- The trivial configuration and the trivial data are near the trivial configuration in the boxes,
with all constants. -/
theorem IsFirstConfigNearBoxes.one [NeZero N] {Y : Finset (C.pi n ℓ.ord_le).Idx} {K p t ϑ : ℝ}
    (hK : 1 ≤ K) (hp : 0 ≤ p) (ht : 0 ≤ t) (hϑ : 0 ≤ ϑ) :
    h𝒳.IsFirstConfigNearBoxes hL 𝔟 Y 1 1 K p t ϑ where
  exists_gauge X _ _ := by
    refine ⟨1, 0, fun x _ ↦ ⟨G.complexified.one_mem, by simpa using hp⟩, fun b _ ↦
      ⟨(G.lieCSubmodule G.lieInput_of_compactSpace).zero_mem, by simpa using ht⟩, fun b _ ↦ ?_⟩
    simp [Config.gauge, moveC, expU_zero]
  exists_datum X _ _ := by
    refine ⟨1, fun y ↦ ⟨G.complexified.one_mem, by simpa using hϑ⟩, fun b _ _ ↦ ?_⟩
    rw [Scales.complexAverages_one]
    refine ⟨by simp, G.complexified.one_mem, ?_⟩
    simpa using hK

/-- **The constraint field of the second field is small** (Core `eq:second-constraint`, the proof of
`lem:boundary-field-second`): there are numbers `c > 0` and `K_𝔟 ≥ 1`, which depend on `G`, `L` and
`K` only, such that under `IsFirstConfigNearBoxes` with `p, t, ϑ ≤ c` the constraint field `𝔟₂` of
`𝐇₂` lies in `𝔤ᶜ` and `a_i‖𝔟₂(c)‖ ≤ K_𝔟(p + t + ϑ)` at the bonds of the layers which begin in
`Y`. -/
theorem exists_secondFieldRows_le [NeZero N] (G : GaugeGroup N) [CompactSpace G.carrier] (L : ℕ)
    {K : ℝ} (hK : 1 ≤ K) : ∃ c₀ > (0 : ℝ), ∃ K𝔟 ≥ (1 : ℝ), ∀ {C : CubeSystem}, C.L = L →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
      {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔟 : BoundaryParams C G}
      {eW : ℕ} {hw : eW ≤ 𝔟.eMc} {Y : Finset (C.pi n ℓ.ord_le).Idx}
      {W₀ : ComplexData N C.toScales} {U c₃ : Config N C.size} {p t ϑ : ℝ},
      (∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y) →
      h𝒳.IsFirstConfigNearBoxes hL 𝔟 Y W₀ c₃ K p t ϑ →
      0 ≤ p → p ≤ c₀ → 0 ≤ t → t ≤ c₀ → 0 ≤ ϑ → ϑ ≤ c₀ →
      ∀ c : LBond outerWalkSeq[h𝒳, hL, 𝔟, hw].toSeqDom,
      (C.cells c.scale c.2.1).centre (outerWalkSeq[h𝒳, hL, 𝔟, hw].lbondSite c) ∈
        (C.pi n ℓ.ord_le).unionSites Y →
      h𝒳.secondFieldRows hL 𝔟 hw W₀ U c₃ c ∈ G.lieC ∧
        c.ac * ‖h𝒳.secondFieldRows hL 𝔟 hw W₀ U c₃ c‖ ≤ K𝔟 * (p + t + ϑ) := by
  classical
  have hG := G.lieInput_of_compactSpace
  obtain ⟨c₁, hc₁, K₁, hK₁, hav⟩ := Scales.exists_complexAverages_near_one G L
  obtain ⟨c₂, hc₂, K₂, hK₂, hrow⟩ := exists_principalConstraintField_near_one G L
    (K := 9 * K) (by linarith)
  refine ⟨min c₁ (min (1 / 4) (min (min c₂ 1 / (16 * K₁)) (c₂ / (16 * K)))), by positivity,
    K₂ * (4 * K₁ + 16 * K), by nlinarith, ?_⟩
  intro C hCL n ℓ P 𝒳 h𝒳 hL 𝔟 eW hw Y W₀ U c₃ p t ϑ hY H hp₀ hp ht₀ ht hϑ₀ hϑ c hcY
  simp only [le_min_iff] at hp ht hϑ
  rw [le_div_iff₀ (by positivity), le_div_iff₀ (by positivity), le_div_iff₀ (by positivity),
    le_min_iff] at hp ht hϑ
  have hrhs : 0 ≤ K₂ * (4 * K₁ + 16 * K) * (p + t + ϑ) := by positivity
  unfold secondFieldRows DomainSeq.cutRows
  split_ifs with hc
  swap
  · exact ⟨(G.lieCSubmodule hG).zero_mem, by simpa using hrhs⟩
  obtain ⟨hΛ, hc𝒴⟩ := mem_inter.1 hc
  have hcl := outerWalkSeq[h𝒳, hL, 𝔟, hw].mem_layerBonds_lbondSite c
  have hin : c.scale ≤ n := DomainSeq.le_of_mem_layerBonds
    (D := outerWalkSeq[h𝒳, hL, 𝔟, hw]) (chainOuterSeq_Ω_succ 𝔟.M₁_le 𝔟.eMc_add_two_le) hcl
  obtain ⟨X, hX, hXY, hcX, hcX'⟩ := h𝒳.exists_mem_bondsWithin hY hin hΛ hcY
  have e : outerWalkSeq[h𝒳, hL, 𝔟, hw].toLBond c.2.1 _ hcl = c :=
    outerWalkSeq[h𝒳, hL, 𝔟, hw].layerBondEquiv.right_inv c
  have hΛu : (C.cells n ℓ.ord_le).IsUnion (ℓ.treatedBox P.toOperationParams X) :=
    (h𝒳 X hX).isUnion_treatedBox.of_dvd (C.cells_side_dvd_pi ℓ.ord_le)
  have hmT : 2 ≤ C.mT := by
    have h₁ := 𝔟.eMc_add_two_le
    have h₂ := C.eM_le_mT
    omega
  obtain ⟨P', 𝔞, hP', h𝔞, hc₃⟩ := H.exists_gauge X hX hXY
  have hnear {i : ℕ} {hi : i ≤ C.k} (hin : i ≤ n) {b : Fin 4 × Site (C.cellNum i)}
      (hb : b ∈ C.bondsWithin i hi (ℓ.treatedBox P.toOperationParams X)) :=
    hav hCL hmT hΛu hp.1 ht₀ ht.1 hP' h𝔞 hc₃ (hi := hi) hin hb
  -- the data on the bonds which the factors read
  have hbelow (b : LBond outerWalkSeq[h𝒳, hL, 𝔟, hw].toSeqDom)
      (hb : criticalRegularConstraintUses outerWalkSeq[h𝒳, hL, 𝔟, hw].toSeqDom c b)
      (hbc : b ≠ c) : b.scale ≤ n ∧
        (b.1.2.2, outerWalkSeq[h𝒳, hL, 𝔟, hw].lbondSite b) ∈
          ℓ.chainCutTrivialBonds P.toOperationParams 𝒳 b.scale b.2.1 ∧
        (b.1.2.2, outerWalkSeq[h𝒳, hL, 𝔟, hw].lbondSite b) ∈
          C.bondsWithin b.scale b.2.1 (ℓ.treatedBox P.toOperationParams X) := by
    obtain h | ⟨hs, q, hq, hqΩ, h₀, h₁⟩ :=
      outerWalkSeq[h𝒳, hL, 𝔟, hw].criticalRegularConstraintUses_toLBond c.2.1 hcl
        (e.symm ▸ hb)
    · exact (hbc (h.trans e)).elim
    have hs' : b.scale < c.scale := (Nat.lt_succ_self _).trans_eq hs
    exact ⟨hs'.le.trans hin, mem_chainCutTrivialBonds_of_mem_sites hX hcl hcX hc𝒴 hq hqΩ hs'
      (outerWalkSeq[h𝒳, hL, 𝔟, hw].mem_layerBonds_lbondSite b) h₀ h₁⟩
  have htriv {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
      (hb : b ∈ ℓ.chainCutTrivialBonds P.toOperationParams 𝒳 i hi) :
      ℓ.pairCutData P.toOperationParams 𝒳 W₀ U i b.1 b.2 = 1 := by
    have hb' : b ∉ ℓ.chainBoxBonds P.toOperationParams 𝒳 i hi := fun h ↦ by
      have h₁ := (mem_chainBoxBonds.1 h).1
      have h₂ := (mem_chainCutTrivialBonds.1 hb).1
      omega
    rw [pairCutData, ComplexData.piecewise_apply_of_notMem hi hb',
      ComplexData.piecewise_apply_of_mem hi hb]
    rfl
  have hδ₀ : 0 ≤ K₁ * (p + t) := by positivity
  have key (η : ℝ) (hη : η ≤ c₂) (hle : K₁ * (p + t) + η ≤ (4 * K₁ + 16 * K) * (p + t + ϑ))
      (h₁ : ComplexData.toLayer outerWalkSeq[h𝒳, hL, 𝔟, hw]
        (ℓ.pairCutData P.toOperationParams 𝒳 W₀ U) c ∈ G.complexified)
      (h₂ : ComplexData.toLayer outerWalkSeq[h𝒳, hL, 𝔟, hw] (C.complexAverages c₃) c ∈
        G.complexified)
      (h₃ : ‖(ComplexData.toLayer outerWalkSeq[h𝒳, hL, 𝔟, hw]
        (ℓ.pairCutData P.toOperationParams 𝒳 W₀ U) c : Mat)‖ *
          ‖((ComplexData.toLayer outerWalkSeq[h𝒳, hL, 𝔟, hw]
            (ℓ.pairCutData P.toOperationParams 𝒳 W₀ U) c)⁻¹ : GLN).val‖ ≤ 9 * K)
      (h₄ : ‖((ComplexData.toLayer outerWalkSeq[h𝒳, hL, 𝔟, hw]
        (ℓ.pairCutData P.toOperationParams 𝒳 W₀ U) c *
          (ComplexData.toLayer outerWalkSeq[h𝒳, hL, 𝔟, hw] (C.complexAverages c₃) c)⁻¹ : GLN) :
            Mat) - 1‖ ≤ η) :
      principalConstraintField outerWalkSeq[h𝒳, hL, 𝔟, hw].toSeqDom
          ((ℓ.pairCutData P.toOperationParams 𝒳 W₀ U).toLayer outerWalkSeq[h𝒳, hL, 𝔟, hw])
          (ComplexData.toLayer outerWalkSeq[h𝒳, hL, 𝔟, hw] (C.complexAverages c₃)) c ∈ G.lieC ∧
        c.ac * ‖principalConstraintField outerWalkSeq[h𝒳, hL, 𝔟, hw].toSeqDom
          ((ℓ.pairCutData P.toOperationParams 𝒳 W₀ U).toLayer outerWalkSeq[h𝒳, hL, 𝔟, hw])
          (ComplexData.toLayer outerWalkSeq[h𝒳, hL, 𝔟, hw] (C.complexAverages c₃)) c‖ ≤
            K₂ * (4 * K₁ + 16 * K) * (p + t + ϑ) := by
    have h := hrow outerWalkSeq[h𝒳, hL, 𝔟, hw].toSeqDom hCL
      ((ℓ.pairCutData P.toOperationParams 𝒳 W₀ U).toLayer outerWalkSeq[h𝒳, hL, 𝔟, hw])
      (ComplexData.toLayer outerWalkSeq[h𝒳, hL, 𝔟, hw] (C.complexAverages c₃)) c
      (δ := K₁ * (p + t)) (η := η) hδ₀ (by linarith) hη (fun b hb hbc ↦ ?_) (fun b hb hbc ↦ ?_)
      h₁ h₂ h₃ h₄
    · refine ⟨h.1, h.2.trans ?_⟩
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hle (by linarith)
    · rw [ComplexData.toLayer, htriv (hbelow b hb hbc).2.1]
      exact ⟨G.complexified.one_mem, by simpa using hδ₀⟩
    · obtain ⟨h₁, -, h₂⟩ := hbelow b hb hbc
      exact hnear h₁ h₂
  rcases h𝒳.eq_or_mem_chainCutTrivialBonds_of_chainOuterSeq 𝔟 hL hcl hc𝒴 hΛ with hn | ⟨-, hct, hcw⟩
  · -- a bond of the layer `n`
    obtain ⟨u, hu, hdat⟩ := H.exists_datum X hX hXY
    have hd {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hin : i = n)
        (hb : b ∈ outerSeq[h𝒳, hL, 𝔟].layerBonds i hi)
        (hbX : b ∈ C.bondsMeeting i hi (ℓ.treatedBox P.toOperationParams X)) :
        ∃ v w : GLN, (v ∈ G.complexified ∧ ‖(v : Mat) - 1‖ ≤ ϑ) ∧
          (w ∈ G.complexified ∧ ‖(w : Mat) - 1‖ ≤ ϑ) ∧
          ℓ.pairCutData P.toOperationParams 𝒳 W₀ U i b.1 b.2 =
            v * C.complexAverages c₃ i b.1 b.2 * w⁻¹ ∧
          C.complexAverages c₃ i b.1 b.2 ∈ G.complexified ∧
          ‖(C.complexAverages c₃ i b.1 b.2 : Mat)‖ *
            ‖((C.complexAverages c₃ i b.1 b.2)⁻¹ : GLN).val‖ ≤ K := by
      subst hin
      obtain ⟨h₁, h₂, h₃⟩ := hdat b hb hbX
      refine ⟨_, _, hu b.2, hu (b.2 + unit _ b.1), ?_, h₂, h₃⟩
      rw [← h₁, pairCutData, ComplexData.piecewise_apply_of_mem hi]
      refine mem_chainBoxBonds.2 ⟨rfl, Scales.bondsMeeting_mono (fun x hx ↦ ?_) hbX⟩
      exact mem_treatedBoxRegion.2 ⟨X, hX, hx⟩
    obtain ⟨v, w, ⟨hv, hv'⟩, ⟨hw₁, hw'⟩, hV, hM, hMK⟩ := hd hn hcl hcX
    have hw'' := Units.norm_inv_sub_one_le_two_mul _ hw' (by linarith)
    have hKϑ : ϑ ≤ K * ϑ := le_mul_of_one_le_left hϑ₀ hK
    refine key (4 * K * ϑ) (by linarith) ?_ ?_ hM ?_ ?_
    · have : 0 ≤ K * (p + t) := by positivity
      have : 0 ≤ K₁ * ϑ := by positivity
      linarith
    all_goals rw [show ComplexData.toLayer outerWalkSeq[h𝒳, hL, 𝔟, hw]
      (ℓ.pairCutData P.toOperationParams 𝒳 W₀ U) c = _ from hV]
    · exact mul_mem (mul_mem hv hM) (inv_mem hw₁)
    · exact (norm_mul_norm_inv_le hMK hv' hw' (by linarith)).trans (by linarith)
    · exact norm_conj_mul_inv_sub_one_le hK hMK hv' hw' (by linarith)
  · -- a bond of a layer below `n`
    have hbox {x : Site C.size} (hx : x ∈ ℓ.treatedBoxRegion P.toOperationParams 𝒳)
        (hx' : x ∈ (C.pi n ℓ.ord_le).unionSites X) : x ∈ ℓ.treatedBox P.toOperationParams X :=
      h𝒳.treatedBoxRegion_inter_unionSites hX ▸ mem_inter.2 ⟨hx, hx'⟩
    have hcw' := Scales.mem_bondsWithin.1 hcw
    have hcX' := Scales.mem_bondsWithin.1 hcX'
    obtain ⟨h₁, h₂⟩ := hnear hin (Scales.mem_bondsWithin.2
      ⟨hbox hcw'.1 hcX'.1, hbox hcw'.2 hcX'.2⟩)
    have h₃ := Units.norm_inv_sub_one_le_two_mul _ h₂ (by linarith)
    have h1 : ComplexData.toLayer outerWalkSeq[h𝒳, hL, 𝔟, hw]
        (ℓ.pairCutData P.toOperationParams 𝒳 W₀ U) c = 1 := htriv hct
    refine key (2 * (K₁ * (p + t))) (by linarith) ?_ ?_ h₁ ?_ ?_
    · have : 0 ≤ K * (p + t) := by positivity
      have : 0 ≤ K₁ * ϑ := by positivity
      have : 0 ≤ K * ϑ := by positivity
      linarith
    all_goals rw [h1]
    · exact G.complexified.one_mem
    · simp only [inv_one, Units.val_one, norm_one]
      linarith
    · rwa [one_mul]

end AreSmallOld

end Label

end CoreLean.WilsonLoop
