module

public import CoreLean.WilsonLoop.Core.CellGaugeSecond
public import CoreLean.WilsonLoop.Core.SmoothPairSpace

/-!
# The coefficient ball of the linear gauge

Core `lem:cell-smooth`, "The third order". The linear gauge with **any** coefficient
of size at most `2 h t` takes the smooth pair into the pair space. For this purpose
a bound of order `h t` on the transformed field suffices.

## Main statements

`IsSmoothPairRep.linGauge_field` controls the transformed field as the coefficients vary.
`exists_mem_pairSpace_linGauge` places the resulting pairs in the pair space.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

private theorem norm_upsilon_ball {l m : ℝ} {y c b : Mat} (hl : 1 ≤ l)
    (hm : m ≤ 1 / 1024) (hy : ‖y‖ ≤ 1 / 256)
    (hc : l * ‖c‖ ≤ 2 * m) (hb : l * ‖b‖ ≤ 3 * m) :
    l * ‖upsilon y c b‖ ≤ 128 * m := by
  have h₁ := (le_mul_of_one_le_left (norm_nonneg _) hl).trans hc
  have h₂ := (le_mul_of_one_le_left (norm_nonneg _) hl).trans hb
  have h₃ := norm_upsilon_sub_le (y := y) (c := c) (β := b) (β' := 0)
    (by linarith) (by linarith) (by linarith) (by norm_num)
  rw [sub_zero] at h₃
  have h₄ := norm_upsilon_zero_le (y := y) (c := c) (by linarith) (by linarith)
  have h₅ := (norm_le_norm_sub_add (upsilon y c b) (upsilon y c 0)).trans (add_le_add h₃ h₄)
  refine (mul_le_mul_of_nonneg_left h₅ (zero_le_one.trans hl)).trans ?_
  have h₆ := mul_le_mul hy hc (by positivity) (by norm_num)
  linarith only [hb, h₆]

private theorem norm_upsilonDiff_ball {l m : ℝ} {y c b w v : Mat} (hl : 1 ≤ l)
    (hm : m ≤ 1 / 1024) (hy : ‖y‖ ≤ 1 / 256)
    (hc : l * ‖c‖ ≤ 2 * m) (hb : l * ‖b‖ ≤ 3 * m)
    (hw : l * ‖w‖ ≤ 2 * m) (hv : l ^ 2 * ‖v‖ ≤ m) :
    l ^ 2 * ‖upsilonDiff y c b w v‖ ≤ 50000 * m := by
  have h₁ := (le_mul_of_one_le_left (norm_nonneg _) hl).trans hc
  have h₂ := (le_mul_of_one_le_left (norm_nonneg _) hl).trans hb
  have h₃ := (le_mul_of_one_le_left (norm_nonneg _) hl).trans hw
  have h₄ := (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hl)).trans hv
  have hp := (norm_nonneg _).trans h₄
  have h₅ := norm_upsilonDiff_le hy (w := w) (c := c) (b := b) (v := v)
    (by linarith) (by linarith) (by linarith) (by linarith)
  refine (mul_le_mul_of_nonneg_left h₅ (sq_nonneg l)).trans ?_
  have h₆ : l * max ‖c‖ ‖b‖ ≤ 3 * m := by
    rw [mul_max_of_nonneg _ _ (zero_le_one.trans hl)]
    exact max_le (by linarith) hb
  have h₇ := mul_le_mul hw h₆ (by positivity) (by positivity)
  linarith only [hv, h₇, mul_le_of_le_one_right hp (show m ≤ 1 by linarith), hp]

variable {S : Scales} {j R : ℕ} {o : Site S.size} {βd h t β' : ℝ}
  {q : PairOn N (siteBox o R)} {u : Site S.size → G.carrier}
  {A : Form1 N S.size} {F : SecondEntryForms N S.size}

/-- The logarithm and first differences everywhere on the continuation ball.
The bound is independent of the choice of coefficient (Core `lem:cell-smooth`). -/
theorem IsSmoothPairRep.linGauge_field (H : IsSmoothPairRep j βd h t β' q u A F)
    (hG : G.LieInput) (hR : 2 * (4 * R + 1) < S.size)
    (hh : h ∈ Set.Ioc (0 : ℝ) 1) (ht : 0 ≤ t) (he : h * t ≤ 1 / 1024)
    (hs : (4 * R : ℝ) / S.L ^ j * (h * t) ≤ 1 / 512)
    {C : Fin 4 → Mat} (hm : ∀ i, C i ∈ G.lieC)
    (hc : ∀ i, S.spacing j * ‖C i‖ ≤ 2 * (h * t)) :
    ∃ B : Form1 N S.size, (∀ b ∈ bondsIn (siteBox o R), B b.1 b.2 ∈ G.lieC) ∧
      (∀ b, ((q.gauge fun x ↦ u x).interiorPart.gauge
          (linGauge (S.spacing 0) C (crdAt o))).U b =
        expU ((Complex.I * S.spacing 0) • B b.1.1 b.1.2)) ∧
      IsFieldOfSize S 1 (siteBox o R) j (50000 * (h * t)) B := by
  have hh₀ := hh.1
  have hl : 1 ≤ (S.L : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast S.L_pos)
  have hy (x : Site S.size) (hx : x ∈ siteBox o R) :
      ‖linExp (S.spacing 0) C (crdAt o) x‖ ≤ 1 / 256 := by
    have hd := (d1_le_four_dinf o x).trans
      (Nat.mul_le_mul_left 4 ((dinf_comm o x).trans_le (mem_siteBox.mp hx)))
    refine (norm_linExp_crdAt_le_of_spacing hc o x).trans (le_trans
      (b := (4 * R : ℝ) / S.L ^ j * (2 * (h * t))) ?_ (by linarith only [hs]))
    gcongr
    exact_mod_cast hd
  have hb (b : Fin 4 × Site S.size) (hz : b ∈ bondsIn (siteBox o R)) :
      S.spacing j * ‖A b.1 b.2 - C b.1‖ ≤ 3 * (h * t) := by
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (S.spacing_pos _).le).trans ?_
    rw [mul_add]
    linarith only [H.norm_A_le b hz, hc b.1]
  have h₁ (i : Fin 4) : S.spacing 0 * ‖C i‖ ≤ 1 / 128 :=
    (mul_le_mul_of_nonneg_right (S.spacing_monotone (Nat.zero_le j)) (norm_nonneg _)).trans
      ((hc i).trans (by linarith))
  have h₂ (b : Fin 4 × Site S.size) (h : b ∈ bondsIn (siteBox o R)) :
      S.spacing 0 * ‖A b.1 b.2 - C b.1‖ ≤ 1 / 128 :=
    (mul_le_mul_of_nonneg_right (S.spacing_monotone (Nat.zero_le j)) (norm_nonneg _)).trans
      ((hb b h).trans (by linarith))
  refine ⟨gaugedForm (S.spacing 0) C (crdAt o) (fun i z ↦ A i z - C i), ?_, ?_, ?_, ?_⟩
  · intro b hq
    refine (G.lieCSubmodule hG).smul_mem _ (upsilon_mem hG ?_ ?_ ?_ ?_ ?_ ?_)
    · exact (G.lieCSubmodule hG).sum_mem fun i _ ↦ (G.lieCSubmodule hG).smul_mem _ (hm i)
    · exact (G.lieCSubmodule hG).smul_mem _ (hm _)
    · exact (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sub_mem (H.A_mem b hq) (hm _))
    · exact (hy _ (mem_bondsIn.mp hq).1).trans (by norm_num)
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (S.spacing_pos 0).le]
      exact h₁ _
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (S.spacing_pos 0).le]
      exact h₂ b hq
  · intro b
    have e := expU_gaugedForm (S.spacing_pos 0) (linChart_siteBox o hR)
      (C := C) (b' := fun i z ↦ A i z - C i) (ρ := b.val.1) (x := b.val.2)
      (mem_bondsIn.mp b.2) ((hy _ (mem_bondsIn.mp b.2).1).trans (by norm_num))
      ((h₁ _).trans (by norm_num)) ((h₂ _ b.2).trans (by norm_num))
    rw [add_sub_cancel, ← H.U_eq b] at e
    exact e.symm
  · intro b hq
    rw [← S.scaled_norm, smul_gaugedForm_crdAt (S.spacing_pos 0)]
    exact (norm_upsilon_ball hl he (hy _ (mem_bondsIn.mp hq).1)
      ((S.scaled_norm _ _).trans_le (hc _)) ((S.scaled_norm _ _).trans_le (hb b hq))).trans
      (by gcongr; norm_num)
  · intro x μ ν hx
    obtain ⟨h₀, hμ, hν, -⟩ := plaqCorners_subset_iff.mp hx
    rw [← S.scaled_norm_sq, smul_Dfw_gaugedForm_crdAt (S.spacing_pos 0) hR
      (mem_bondsIn.mpr ⟨h₀, hμ⟩)]
    exact norm_upsilonDiff_ball hl he (hy x h₀) ((S.scaled_norm _ _).trans_le (hc ν))
      ((S.scaled_norm _ _).trans_le (hb (ν, x) (mem_bondsIn.mpr ⟨h₀, hν⟩)))
      ((S.scaled_norm _ _).trans_le (hc μ))
      ((S.scaled_norm_sq _ _).trans_le ((H.norm_grad_le _ _ _ hx).trans
        (mul_le_mul_of_nonneg_right (pow_le_of_le_one hh₀.le hh.2 (by decide)) ht)))

variable [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- Uniform admissibility on the coefficient ball of Core `lem:cell-smooth`,
"The third order". By `cellGauge_radius`, the second smallness test on a near
domain follows from `M t` small, independently of the scales. -/
theorem exists_mem_pairSpace_linGauge {L : ℕ} (hL : 28 ≤ L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good)
    {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {D : CubeSystem} (P : PairSpaceParams N D G), D.L = L →
      P.setting.consts.SameNumbers P₀ → ∀ {j : ℕ}, j ≤ D.k →
      ∀ {R : ℕ}, 2 ≤ R → 2 * (4 * R + 1) < D.size →
      ∀ {h t β' : ℝ}, h ∈ Set.Ioc (0 : ℝ) 1 → t ∈ Set.Ioc (0 : ℝ) 1 → 0 ≤ β' →
        β' ≤ P.βd → t ≤ δ → (4 * R : ℝ) / D.L ^ j * (h * t) ≤ δ →
      ∀ {o : Site D.size} {q : PairOn N (siteBox o R)} {u : Site D.size → G.carrier}
        {A : Form1 N D.size} {F : SecondEntryForms N D.size},
        IsSmoothPairRep j P.βd h t β' q u A F →
      ∀ C : Fin 4 → Mat, (∀ i, C i ∈ G.lieC) → (∀ i, D.spacing j * ‖C i‖ ≤ 2 * (h * t)) →
        (q.gauge fun x ↦ u x).interiorPart.gauge (linGauge (D.spacing 0) C (crdAt o)) ∈
          pairSpace P j (siteBox o R) α₀ α₁ α₀ := by
  obtain ⟨ρ, hρ, hmem⟩ := exists_mem_pairSpace_of_isFieldOfSize hL hP₀ hα₀ hα₁
  refine ⟨min (1 / 1024) (ρ / 50000), by positivity, ?_⟩
  intro D P e hP k hk r hr hR s v b hh ht hb hβ hv hδ x p w B K H C hm hc
  have hv₁ := (le_min_iff.mp hv).1
  have hv₂ := (le_min_iff.mp hv).2
  have hs := mul_le_of_le_one_left ht.1.le hh.2
  have hδ₁ := (le_min_iff.mp hδ).1
  have hδ₂ := (le_min_iff.mp hδ).2
  obtain ⟨B', hB, hU, hb'⟩ := H.linGauge_field P.setting.hG hR hh ht.1.le
    (hs.trans hv₁) (by linarith only [hδ₁]) hm hc
  refine hmem P e hP hk hB hU (hb'.mono_const (by linarith only [hv₂, hs])) ?_ ?_
  · intro i
    refine GaugeGroup.Ad_mem_lieC P.setting.hG (Subgroup.subset_closure ⟨_, ?_, rfl⟩)
      (H.interiorPart_J_mem P.setting.hG i)
    exact (G.lieCSubmodule P.setting.hG).sum_mem fun ν _ ↦
      (G.lieCSubmodule P.setting.hG).smul_mem _ (hm ν)
  obtain ⟨hf, hsize⟩ := H.cellGauge_second P.setting.hG hr hR hh ⟨ht.1.le, ht.2⟩
    ⟨P.βd_pos.le, P.βd_lt_one.le⟩ hβ (by linarith only [hδ₁]) hm hc
  refine ⟨_, hf.congr_interior ?_, hsize.mono_const ?_⟩
  · intro i hi
    rw [PairOn.gauge_J _ (PairOn.interiorPart _), PairOn.gauge_J,
      ← (PairOn.eqOnInterior_interiorPart _).2 i hi]
  · have h₁ : s ^ (2 + b) ≤ s := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2
        (show (1 : ℝ) ≤ 2 + b by linarith)
    have h₂ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 82 * (1 + (4 * r : ℝ) / D.L ^ k) by positivity))
      ht.1.le
    exact h₂.trans (by linarith only [hv₂, hδ₂, hs, hρ])

end CoreLean.WilsonLoop
