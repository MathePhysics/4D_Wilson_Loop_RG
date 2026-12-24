module

public import CoreLean.RetainedVariationalConstraintChart
public import CoreLean.RelativeAverageCoreAnalytic
public import CoreLean.LocalLevels

@[expose] public section

/-! The local expansion of the physical constraint at the reference field. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages PairConcrete
  RetainedGauge LatticeKappa RelativeAverage RegularAverages LevelsBridge AxialStraightLattice
  LatticePaths LocalLevels RemainderLink SFBounds BoxGeometry BlockFormDirichlet.LayerBump
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "logUnit" => (fun W : GLN => LogM (W : Mat))

private theorem relativeAverage_row_from_cone (S : SeqDom) (U : Cfg[S]) (c : LBond S)
    (R : ∀ l, Set (Fin 4 × Site (nn (hS S) S.mT S.k l)))
    (hClosed : ConeClosed (hS S) S.mT S.k R c.scale)
    (hTop : (c.val.2.2, crd S c.scale c.val.2.1) ∈ R c.scale)
    (hLocal : ∀ l < c.scale, ∀ μ y, (μ, y) ∈ R (l + 1) →
      AnAt (averaged S U l) (up (hS S) S.mT S.k l y) μ (hS S)) :
    AnalyticAt ℂ (remMap S (fun _ => True) logUnit U c) 0 ∧
      HasFDerivAt (remMap S (fun _ => True) logUnit U c) (Lseq S (fun _ => True) logUnit U c) 0 := by
  let n := c.scale
  let y := crd S n c.val.2.1
  let u := c.val.2.2
  let B (A : Forms[S]) := Bseq (hS S) S.mT S.k (fun _ => True) logUnit U A n u y
  have hB : AnalyticAt ℂ B 0 :=
    Bseq_comp_analyticAt (hS S) S.mT S.k (fun _ => True) logUnit U R n c.property.1
      hClosed hLocal n le_rfl u y hTop
  have hScale : AnalyticAt ℂ (fun A : Forms[S] => aC S • A) 0 :=
    analyticAt_id.fun_const_smul
  let D : Forms[S] →L[ℂ] Mat :=
    ((((2 * hS S + 1 : ℕ) : ℂ)) ^ n • (LinearMap.proj y ∘ₗ LinearMap.proj u ∘ₗ
      Qcomp (hS S) S.mT S.k (fun _ => True) logUnit U n)).toContinuousLinearMap
  have hBD : HasFDerivAt B D 0 :=
    Bseq_comp_hasFDerivAt (hS S) S.mT S.k (fun _ => True) logUnit U R n c.property.1
      hClosed hLocal n le_rfl u y hTop
  have hSD : HasFDerivAt (fun A : Forms[S] => aC S • A)
      (aC S • ContinuousLinearMap.id ℂ Forms[S]) 0 :=
    (aC S • ContinuousLinearMap.id ℂ Forms[S]).hasFDerivAt
  have hBD' : HasFDerivAt B D (aC S • (0 : Forms[S])) := by rw [smul_zero]; exact hBD
  refine ⟨hB.comp_of_eq hScale (smul_zero _), (hBD'.comp 0 hSD).congr_fderiv ?_⟩
  apply ContinuousLinearMap.ext
  intro A
  change ((((2 * hS S + 1 : ℕ) : ℂ)) ^ n • Qcomp (hS S) S.mT S.k (fun _ => True) logUnit U n
    (aC S • A)) u y = (c.ac : ℂ) • Qcomp (hS S) S.mT S.k (fun _ => True) logUnit U n A u y
  rw [map_smul, smul_smul, Pi.smul_apply, Pi.smul_apply, ac_eq]
  rfl

/-- The two endpoint blocks of a layer row suffice for its analytic
expansion and its derivative at zero. -/
theorem retained_relativeAverage_rows_at_zero_of_row_plaquettes (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (S : SeqDom), hS S = h → 2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (U : Cfg[S]) (α : ℝ), 0 ≤ α → (S.L : ℝ)^2 * α ≤ ε → IsGField G U →
      ∀ c : LBond S,
      (∀ μ ν x, μ ≠ ν →
        PlaqIn ((S.ef ⁻¹' S.Ω (c.scale - 1)) ∩ Xc S c.scale (initialFine S c) c.val.2.2) μ ν x →
        hs ((plaq U μ ν x : Mat) - 1) ≤ α * (a0 S / sp S.L S.k (c.scale - 1)) ^ 2) →
        AnalyticAt ℂ (remMap S (fun _ => True) logUnit U c) 0 ∧
        HasFDerivAt (remMap S (fun _ => True) logUnit U c) (Lseq S (fun _ => True) logUnit U c) 0 := by
  classical
  obtain ⟨δ, hδ, hChart⟩ := retained_layerConstraintChart_of_row_plaquettes G hGc h hh
  choose r hr hAnalytic using fun μ : Fin 4 => relLog_core_analyticAt (N := N) h μ
  let rmin := Finset.univ.inf' Finset.univ_nonempty r
  have hrmin : 0 < rmin := (Finset.lt_inf'_iff _).2 fun μ _ => hr μ
  let ε := min δ (rmin / 2)
  refine ⟨ε, lt_min hδ (half_pos hrmin), ?_⟩
  intro S hS' hRM U α hα hαε hU c hP
  subst h
  let t := δ / (2 * (S.L : ℝ))
  have ht : 0 < t := div_pos hδ (by positivity [S.Lpos])
  have htδ : (S.L : ℝ) * t ≤ δ := by
    dsimp only [t]
    have hL : 0 < (S.L : ℝ) := Nat.cast_pos.mpr S.Lpos
    rw [← mul_div_assoc, div_le_iff₀ (mul_pos (by norm_num) hL)]
    exact (le_mul_of_one_le_left (mul_nonneg hL.le hδ.le) (by norm_num : (1 : ℝ) ≤ 2)).trans_eq (by ring)
  obtain ⟨b, hb, hLevels⟩ := hChart S rfl (fun l hl => RetainedInteriorAveragesStep.level_size S hl)
    hRM U α t hα (hαε.trans (min_le_left _ _)) hU ht.le htδ 0
    (fun _ _ => by simpa only [Pi.zero_apply, norm_zero, mul_zero] using ht) c hP
  let n := c.scale
  let d := c.val.2.2
  let base := baseOf (hS S) S.mT S.k b n
  let V := VBchain (hS S) S.mT S.k G U
  let R (l : ℕ) : Set (Fin 4 × Site (nn (hS S) S.mT S.k l)) :=
    {p | ∃ z, RB (hS S) n d l z p.1 ∧ p.2 = img (hS S) (base l) l z}
  have hSize (l : ℕ) (hl : l < n) : 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l :=
    RetainedInteriorAveragesStep.level_size S (hl.trans_le c.property.1)
  have hUp (l : ℕ) (hl : l < n) (z : Fin 4 → ℤ) (hz : Lat (Lz (hS S)) (l + 1) z) :
      up (hS S) S.mT S.k l (img (hS S) (base (l + 1)) (l + 1) z) = img (hS S) (base l) l z :=
    up_img (hS S) S.mT S.k base l (hl.trans_le c.property.1)
      (base_up (hS S) S.mT S.k b n l hl (hl.trans_le c.property.1)) z hz
  have hClosed : ConeClosed (hS S) S.mT S.k R n := by
    rintro l hl μ y ⟨z, hz, rfl⟩ ν x hx hx'
    rw [hUp l hl z hz.1] at hx hx'
    obtain ⟨w, hw, h₁, h₂, he⟩ := box_site (hSize l hl) (base l) hz.1 hz.2.1 hz.2.2 ⟨hx, hx'⟩
    exact ⟨w, ⟨hw, h₁, h₂⟩, he⟩
  have hTop : (d, crd S n c.val.2.1) ∈ R n := by
    refine ⟨0, RB_top S n d, ?_⟩
    rw [img, show qt (hS S) n 0 = 0 by funext i; simp [qt], ofs_zero]
    exact hb.symm
  have hLocal : ∀ l < n, ∀ μ y, (μ, y) ∈ R (l + 1) →
      AnAt (averaged S U l) (up (hS S) S.mT S.k l y) μ (hS S) := by
    rintro l hl μ y ⟨z, hz, rfl⟩
    rw [hUp l hl z hz.1]
    let y' := img (hS S) (base l) l z
    have hV := VBchain_mem (hS S) S.mT S.k G hGc U hU l
    have hVunit : (V l).IsGaugeField := fun ν x => G.unitary _ (hV ν x)
    have hεμ : (S.L : ℝ)^2 * α ≤ r μ / 2 :=
      hαε.trans ((min_le_right _ _).trans
        (div_le_div_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ μ)) (by norm_num)))
    have hδμ : 2 * ((S.L : ℝ)^2 * α) ≤ r μ := by
      simpa only [mul_comm (2 : ℝ)] using (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hεμ
    have hL : 1 ≤ (((2 * hS S + 1 : ℕ) : ℝ)) := by
      exact_mod_cast (Nat.succ_le_succ (Nat.zero_le (2 * hS S)))
    have hPower : (((((2 * hS S + 1 : ℕ) : ℝ)^2)⁻¹)^(n - l)) ≤ 1 :=
      pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hL))
    have hPlaqs (ρ ν : Fin 4) (x : Site (nn (hS S) S.mT S.k l))
        (hx : PlaqIn (boxR y' (loD (hS S)) (hiD (hS S) μ μ)) ρ ν x) :
        hs ((plaq (V l) ρ ν x : Mat) - 1) ≤ r μ :=
      (hLevels.2.1 l hl μ z hz ρ ν x hx).trans ((mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) hα) hPower) (by norm_num)).trans hδμ)
    have hVa : AnAt (V l) y' μ (hS S) := by
      have hz₀ : restrictF (0 : Form1 N (nn (hS S) S.mT S.k l)) (InBoxB y' (hS S) μ) = 0 := by
        funext ρ x
        simp only [restrictF, Pi.zero_apply, ite_self]
      have hNorm : ‖restrictF (0 : Form1 N (nn (hS S) S.mT S.k l)) (InBoxB y' (hS S) μ)‖ < r μ := by
        rw [hz₀, norm_zero]
        exact hr μ
      have e := hAnalytic μ (V l) hVunit (hSize l hl) y' (r μ) 0 (hr μ).le le_rfl le_rfl
        (hr μ).le hPlaqs 0 (fun _ _ _ => by simp) 0 hNorm
      unfold AnAt
      simpa only [RelativeAverage.moveC_zero] using e
    have he := relLog_fun_local ((by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans (hSize l hl))
      (y := y') (μ := μ) (V := averaged S U l) (V' := V l) (fun ν x hx hx' => by
        obtain ⟨z', hz', h₀, h₁, rfl⟩ := box_site (hSize l hl) (base l) hz.1 hz.2.1 hz.2.2 ⟨hx, hx'⟩
        exact (hLevels.1 l hl.le ν z' ⟨hz', h₀, h₁⟩).1)
    unfold AnAt at hVa ⊢
    rw [he]
    exact hVa
  exact relativeAverage_row_from_cone S U c R hClosed hTop hLocal

/-- Row expansions for a globally regular reference field. -/
theorem retained_relativeAverage_rows_at_zero (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (S : SeqDom), hS S = h → 2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (U : Cfg[S]) (α : ℝ), 0 ≤ α → (S.L : ℝ)^2 * α ≤ ε → IsGField G U →
      (∀ j ≤ S.k, ∀ μ ν x, μ ≠ ν → PlaqIn (S.ef ⁻¹' S.Ω j) μ ν x →
        hs ((plaq U μ ν x : Mat) - 1) ≤ α * (a0 S / sp S.L S.k j)^2) →
      ∀ c : LBond S,
        AnalyticAt ℂ (remMap S (fun _ => True) logUnit U c) 0 ∧
        HasFDerivAt (remMap S (fun _ => True) logUnit U c) (Lseq S (fun _ => True) logUnit U c) 0 := by
  obtain ⟨ε, hε, hRows⟩ := retained_relativeAverage_rows_at_zero_of_row_plaquettes G hGc h hh
  refine ⟨ε, hε, ?_⟩
  intro S hS' hRM U α hα hSmall hU hP c
  refine hRows S hS' hRM U α hα hSmall hU c ?_
  intro μ ν x hμν hx
  exact hP (c.scale - 1) ((Nat.sub_le _ _).trans c.property.1) μ ν x hμν
    ⟨hx.1.1, hx.2.1.1, hx.2.2.1.1, hx.2.2.2.1⟩

end

end CoreLean.RetainedVariational
