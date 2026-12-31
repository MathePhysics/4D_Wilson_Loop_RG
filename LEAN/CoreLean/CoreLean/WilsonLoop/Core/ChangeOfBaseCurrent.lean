module

public import CoreLean.RetainedBackgroundMovedDataBound
public import CoreLean.WilsonLoop.Core.ChangeOfBaseForms

/-!
# The pulled-back current at the moved gauge field: the third form and the comparison

## Main statements

* `ChangeOfBase.exists_defect_p_mem`: the values of `p_Δ` are in `𝔤ᶜ`, from
  `MultiscaleAverages.exists_straightLiftT_mem_lieC`.
* `ChangeOfBase.Data.isOfSizeOn_defectOn`, `ChangeOfBase.Data.comparison_identities`: the five
  numbers of the forms and the identities of the comparison.
* `exists_changeOfBase_forms`: Supplement `lem:change-of-base`(iii).
* `exists_changeOfBase`: Supplement `lem:change-of-base`(i)–(iv).

## Implementation notes

Two statements are open. `MultiscaleAverages.exists_straightLiftT_mem_lieC` says that the
transposed lift, which is formed with the pairing of all matrices, preserves `𝔤ᶜ`.
`ChangeOfBase.exists_norm_defect_p_le` is the estimate of `p_Δ`, the last part of the proof of
Supplement `lem:change-of-base`(iii).

## References

Supplement `lem:change-of-base`, `eq:change-of-base-commutator`, `lem:form-lift`(iv).
Core `lem:covariance`, `prop:relative-average`, `lem:activity-term`(b).
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator
open Finset Complex

namespace CoreLean

open SpaceStability LatticePaths LatticeKappa Transports BlockHolonomies BlockPaths Blocks
open MultiscaleAverages RelativeAverage AverageHolo RegularAverages ConcretePairing

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The transposed lift preserves `𝔤ᶜ`** (Supplement `lem:form-lift`(iv), where the lift acts on
the forms with values in `𝔤ᶜ`). Here the transpose is taken with the pairing of all matrices, so
that the statement says that the lift preserves also the forms with values in the complement of
`𝔤ᶜ` for the trace form: the derivatives of the logarithm, of the mean and of the exponential are
series in the operators `ad_Y`, `Y ∈ 𝔤`, and `Ad_g`, `g ∈ G`. The hypotheses are on the bonds
which the lift reads (`straightLift_apply_eq_zero`). -/
theorem MultiscaleAverages.exists_straightLiftT_mem_lieC (G : GaugeGroup N)
    (hG : IsClosed G.mats) (h : ℕ) :
    ∃ d : ℝ, 0 < d ∧ ∀ {m k j : ℕ} (hj : j < k), 4 * h + 4 ≤ nn h m k j →
      ∀ {V : Config N (nn h m k j)}, IsGField G V → ∀ (y : Site (nn h m k (j + 1))),
        PlaqBoundHS V (boxR (up h m k j y) (fun _ ↦ -(5 * ((2 * h + 1 : ℕ) : ℤ)))
          (fun _ ↦ 5 * ((2 * h + 1 : ℕ) : ℤ))) d →
        ∀ {g : Form1 N (nn h m k j)},
          (∀ κ b, dinf b (up h m k j y) ≤ 9 * h + 3 → g κ b ∈ G.lieC) →
          ∀ μ, straightLiftT V hj ⊤ g μ y ∈ G.lieC := by
  sorry

namespace WilsonLoop

variable {G : GaugeGroup N}

namespace ChangeOfBase

variable {h m k : ℕ} [NeZero h] [NeZero m] {β c : ℝ}

local notation "Fine" => nn h m (k + 1) 0
local notation "Coarse" => nn h m (k + 1) 1
local notation "liftSite" => up h m (k + 1) 0
local notation "L" => (2 * h + 1 : ℕ)
local notation "fine" => grid h m (k + 1)
local notation "coarse" => grid h m k

omit [NeZero h] [NeZero m] in
/-- The third averaged form is the transposed lift of `p` (Supplement `lem:form-lift`(iv)). -/
theorem averageForms_p (W : Config N Fine) (F : SecondEntryForms N Fine) :
    (averageForms W F).p = straightLiftT W (Nat.succ_pos k) ⊤ F.p := by
  have hL : ((L : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  apply sub_eq_zero.1
  apply (pairForm1_nondegenerate (by positivity : (0 : ℝ) < L)).1
  intro B
  rw [map_sub, LinearMap.sub_apply, straightLiftT, pairForm1_stepTranspose, averageForms,
    transpose_spec, Complex.ofReal_natCast, mul_inv_cancel₀ (by exact_mod_cast hL), sub_self]

/-- **The estimate of `p_Δ`** (Supplement `lem:change-of-base`(iii), "the form `p_Δ`"): at the
bonds based in `S`, `a_j³‖p_Δ‖ ≤ C (a₀ / a_j)^β ϱ γ`. In the local gauge at the site the lifted
commutator terms of the fine lattice and those of the coarse lattice are both close to
`i Σ_ν [A'_ν, K_{νμ}] - i [A'_μ, ψ]` at the site (`eq:change-of-base-commutator`). -/
theorem exists_norm_defect_p_le [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats) (h : ℕ)
    [NeZero h] {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ d C : ℝ, 0 < d ∧ 0 ≤ C ∧ ∀ {c : ℝ}, 0 < c → c ≤ d →
      ∀ {m k : ℕ} [NeZero m] (D : Data (h := h) (m := m) (k := k) G β c), ∀ y ∈ D.S, ∀ μ,
        (grid h m k).spacing D.j ^ 3 * ‖D.defect.p μ y‖ ≤
          C * ((grid h m k).spacing 0 / (grid h m k).spacing D.j) ^ β * D.ρ * D.γ := by
  -- The transposed lifts at the two fields, and on the nearly constant commutators; the
  -- expansion of the change of transport.
  have _ := @exists_norm_straightLiftT_sub_le
  have _ := @exists_norm_straightLiftT_sub_const_le
  have _ := @norm_changeOfBaseE_add_commutator_le
  have _ := @Ds2_sub_Ds2_expMul
  have _ := @D0_sub_D0_expMul
  sorry

/-! ### The values of `p_Δ` -/

/-- The averages `Ũ` and `V` have their values in `G` at the bonds which the second entry reads
(Supplement `lem:change-of-base`(i)). -/
theorem exists_averages_mem [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats) (h : ℕ)
    [NeZero h] :
    ∃ d : ℝ, 0 < d ∧ ∀ {c β : ℝ}, 0 < c → c ≤ d →
      ∀ {m k : ℕ} [NeZero m] (D : Data (h := h) (m := m) (k := k) G β c), ∀ z ∈ D.nbhd, ∀ ν,
        D.avgU ν z ∈ G.carrier ∧ D.V ν z ∈ G.carrier := by
  obtain ⟨r, _, hr, -, H⟩ := RetainedVariational.retained_background_one_step_data_bound hG h
  obtain ⟨b, _, _, hb, -, -, M⟩ := exists_movedAverageAt G hG h (NeZero.pos h)
  refine ⟨min (r / 4) (b / 8), by positivity, ?_⟩
  intro c β hc hcd m k _ D z hz ν
  have hc₁ : 4 * c ≤ r := by linarith [hcd.trans (min_le_left _ _)]
  have hc₂ : 8 * c ≤ b := by linarith [hcd.trans (min_le_right _ _)]
  have ha := (grid h m (k + 1)).spacing_pos 0
  have hn := four_mul_add_four_le_nn (m := m) (NeZero.pos h) (NeZero.pos m) (Nat.succ_pos k)
  have hP := D.plaqBoundHS hz ν
  have hU : D.avgU ν z ∈ G.carrier := by
    have h₁ := (H D.U D.U D.gauge D.gauge hn (up h m (k + 1) 0 z) ν 0 (4 * c) 0 (by positivity)
      hc₁ le_rfl hr.le hP (fun _ _ _ ↦ norm_zero.le)
      fun _ _ _ ↦ by rw [AverageHolo.moveC_zero]).1
    rw [← Mcfg_apply_eq_avgM_of_loopsIn (inN := fun _ ↦ True)
      (log := fun W ↦ LogM (W : Mat)) (fun _ _ _ ↦ trivial) fun _ _ ↦ rfl] at h₁
    exact h₁
  refine ⟨hU, G.carrier.mul_mem ?_ hU⟩
  have hA : ‖((grid h m (k + 1)).spacing 0 : ℂ) • D.A‖ < b := by
    rw [norm_smul, norm_real, Real.norm_of_nonneg ha.le]
    refine (mul_le_mul_of_nonneg_right ((grid h m (k + 1)).spacing_monotone
      (Nat.zero_le (D.j + 1))) (norm_nonneg _)).trans_lt (D.move.trans_lt ?_)
    linarith [D.ρ_le]
  have hm : 1 ≤ m + k := by have := NeZero.pos m; omega
  exact ((((M hm D.U D.gauge _ _ hP (by linarith) _ _ ha
    ((grid h m (k + 1)).spacing_pos (D.j + 1)) D.A hA ν z (Set.Subset.refl _)).real
      D.real).1).2 _)

namespace Data

variable {D : ChangeOfBase.Data (h := h) (m := m) (k := k) G β c}

/-- The sites within `5L` fine bonds of a site of the neighbourhood lie in `X`. -/
theorem mem_X_of_dinf_le {z : Site Coarse} (hz : z ∈ D.nbhd) {x : Site Fine}
    (hx : dinf x (liftSite z) ≤ 5 * L) : x ∈ D.X := by
  have e : x = ofs (liftSite z) fun i ↦ (x i - liftSite z i).valMinAbs := by
    funext i
    simp [ofs]
  rw [e]
  refine ofs_mem_X hz fun i ↦ ?_
  have := dinf_le_iff.1 hx i
  rw [cd] at this
  rw [Int.abs_eq_natAbs]
  exact_mod_cast this

/-- The bonds which the transposed lift reads are interior bonds of `X`. -/
theorem mem_innerBondsIn_X {z : Site Coarse} (hz : z ∈ D.nbhd) {x : Site Fine}
    (hx : dinf x (liftSite z) ≤ 9 * h + 3) (κ : Fin 4) : (κ, x) ∈ innerBondsIn D.X := by
  have key {w : Site Fine} (hw : dinf w x ≤ 2) : w ∈ D.X :=
    mem_X_of_dinf_le hz ((dinf_triangle w x _).trans (by omega))
  have h₁ (ν : Fin 4) (w : Site Fine) : dinf (w + unit _ ν) w ≤ 1 := dinf_add_unit w ν
  have h₂ (ν : Fin 4) (w : Site Fine) : dinf (w - unit _ ν) w ≤ 1 := dinf_sub_unit w ν
  refine mem_innerBondsIn.2 fun ν _ ↦ ⟨plaqCorners_subset_iff.2 ⟨key (by simp), key ?_, key ?_,
    key ?_⟩, plaqCorners_subset_iff.2 ⟨key ?_, key ?_, key ?_, key ?_⟩⟩
  · exact (h₁ _ _).trans (by omega)
  · exact (h₁ _ _).trans (by omega)
  · exact (dinf_triangle _ (x + unit _ ν) _).trans (Nat.add_le_add (h₁ _ _) (h₁ _ _))
  · exact (h₂ _ _).trans (by omega)
  · simp
  · exact (dinf_triangle _ (x - unit _ ν) _).trans (Nat.add_le_add (h₁ _ _) (h₂ _ _))
  · rw [sub_add_cancel]
    exact (h₁ _ _).trans (by omega)

variable (D) in
/-- The form `p''` has its values in `𝔤ᶜ` at the interior bonds
(Supplement `lem:change-of-base`(ii)). -/
theorem withConfig_p_mem (hGL : G.LieInput) {b : Fin 4 × Site Fine} (hb : b ∈ innerBondsIn D.X) :
    (D.F.withConfig ((fine).spacing 0) D.moved D.X D.J).p b.1 b.2 ∈ G.lieC := by
  have hK {W : Config N Fine} (hW : IsGField G W) :
      Ds2 ((fine).spacing 0) W D.F.K b.1 b.2 ∈ G.lieC :=
    Ds2_mem_lieC hGL (fun ν ↦ hW ν _) fun ν hν ↦
      ⟨D.forms.K_mem _ _ _ (mem_innerBondsIn.1 hb ν hν).1,
        D.forms.K_mem _ _ _ (mem_innerBondsIn.1 hb ν hν).2⟩
  have hb' := mem_bondsIn.1 (innerBondsIn_subset_bondsIn _ hb)
  have hψ {W : Config N Fine} (hW : IsGField G W) :
      D0 ((fine).spacing 0) W D.F.ψ b.1 b.2 ∈ G.lieC :=
    D0_mem_lieC hGL (hW _ _) (D.forms.ψ_mem _ hb'.1) (D.forms.ψ_mem _ hb'.2)
  have hU' := D.isGField_moved
  rw [D.forms.withConfig_p hb]
  exact (G.lieCSubmodule hGL).add_mem ((G.lieCSubmodule hGL).add_mem (D.forms.p_mem b hb)
    ((G.lieCSubmodule hGL).sub_mem (hK D.gauge) (hK hU')))
    ((G.lieCSubmodule hGL).sub_mem (hψ D.gauge) (hψ hU'))

end Data

/-- **The values of `p_Δ` are in `𝔤ᶜ`** (Supplement `lem:change-of-base`(iii), the forms). -/
theorem exists_defect_p_mem [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats) (h : ℕ)
    [NeZero h] :
    ∃ d : ℝ, 0 < d ∧ ∀ {c β : ℝ}, 0 < c → c ≤ d →
      ∀ {m k : ℕ} [NeZero m] (D : Data (h := h) (m := m) (k := k) G β c), ∀ y ∈ D.S, ∀ μ,
        D.defect.p μ y ∈ G.lieC := by
  obtain ⟨d₁, hd₁, Hl⟩ := MultiscaleAverages.exists_straightLiftT_mem_lieC G hG h
  obtain ⟨d₂, hd₂, Ha⟩ := exists_averages_mem G hG h
  obtain ⟨d₃, hd₃, Hm⟩ := exists_defect_mem G hG h
  obtain ⟨d₄, _, hd₄, -, Hv⟩ := exists_average_nbhd G hG h
  have hGL := GaugeGroup.lieInput_of_isClosed hG
  refine ⟨min (min (d₁ / 8) 1) (min d₂ (min d₃ d₄)), by positivity, ?_⟩
  intro c β hc hcd m k _ D y hy μ
  obtain ⟨⟨hc₁, hc'⟩, hc₂, hc₃, hc₄⟩ :
      (c ≤ d₁ / 8 ∧ c ≤ 1) ∧ c ≤ d₂ ∧ c ≤ d₃ ∧ c ≤ d₄ := by simpa only [le_min_iff] using hcd
  have hy' := D.mem_nbhd hy
  have hn := four_mul_add_four_le_nn (m := m) (NeZero.pos h) (NeZero.pos m) (Nat.succ_pos k)
  obtain ⟨hX, hloc⟩ := D.near_nbhd hy'
  have hP := hloc.plaqBoundHS ((grid h m (k + 1)).spacing_pos 0)
    ((grid h m (k + 1)).spacing_monotone (Nat.zero_le _))
  have hb {κ : Fin 4} {x : Site (nn h m (k + 1) 0)}
      (hx : dinf x (up h m (k + 1) 0 y) ≤ 9 * h + 3) : (κ, x) ∈ innerBondsIn D.X :=
    Data.mem_innerBondsIn_X hy' hx κ
  -- the two lifted forms
  have key {W : Config N (nn h m (k + 1) 0)} (hW : IsGField G W)
      (hP : PlaqBoundHS W (boxR (up h m (k + 1) 0 y) (fun _ ↦ -(5 * ((2 * h + 1 : ℕ) : ℤ)))
        (fun _ ↦ 5 * ((2 * h + 1 : ℕ) : ℤ))) d₁) {F : SecondEntryForms N (nn h m (k + 1) 0)}
      (hF : ∀ b ∈ innerBondsIn D.X, F.p b.1 b.2 ∈ G.lieC) :
      (averageForms W F).p μ y ∈ G.lieC := by
    have h₀ : straightLiftT W (Nat.succ_pos k) ⊤ F.p μ y ∈ G.lieC :=
      Hl (m := m) (k := k + 1) (j := 0) (Nat.succ_pos k) hn hW y hP
        (fun κ x hx ↦ hF (κ, x) (hb hx)) μ
    rw [averageForms_p]
    exact h₀
  have h₁ : (averageForms D.U D.F).p μ y ∈ G.lieC :=
    key D.gauge (hP.mono subset_rfl (by linarith)) D.forms.p_mem
  have h₂ : D.based.p μ y ∈ G.lieC :=
    G.Ad_mem_lieC_of_mem_carrier (G.carrier.inv_mem (Hv hc hc₄ D y hy').1)
      (key D.isGField_moved ((Data.plaqBoundHS_moved hc' hX hP).mono subset_rfl (by linarith))
        fun _ ↦ D.withConfig_p_mem hGL)
  -- the differences of the forms at the old base
  have hK {W : Config N (nn h m (k + 1) 1)} (hW : ∀ z ∈ D.nbhd, ∀ ν, W ν z ∈ G.carrier) :
      Ds2 ((grid h m k).spacing 0) W D.based.K μ y ∈ G.lieC :=
    Ds2_mem_lieC hGL (fun ν ↦ hW _ (D.sub_mem_nbhd hy ν) ν) fun ν _ ↦
      ⟨((Hm hc hc₃ D _ hy').1 ν μ).1, ((Hm hc hc₃ D _ (D.sub_mem_nbhd hy ν)).1 ν μ).1⟩
  have hψ {W : Config N (nn h m (k + 1) 1)} (hW : ∀ z ∈ D.nbhd, ∀ ν, W ν z ∈ G.carrier) :
      D0 ((grid h m k).spacing 0) W D.based.ψ μ y ∈ G.lieC :=
    D0_mem_lieC hGL (hW _ hy' μ) (Hm hc hc₃ D _ hy').2.1
      (Hm hc hc₃ D _ (D.add_mem_nbhd hy μ)).2.1
  have hU (z) (hz : z ∈ D.nbhd) (ν) := (Ha hc hc₂ D z hz ν).1
  have hV (z) (hz : z ∈ D.nbhd) (ν) := (Ha hc hc₂ D z hz ν).2
  let S := G.lieCSubmodule hGL
  exact S.sub_mem (S.sub_mem (S.sub_mem h₂ h₁) (S.sub_mem (hK hU) (hK hV)))
    (S.sub_mem (hψ hU) (hψ hV))

/-! ### The comparison -/

namespace Data

variable {D : ChangeOfBase.Data (h := h) (m := m) (k := k) G β c}

/-- The forms `K_Δ`, `ψ_Δ`, `p_Δ`, cut off, are the forms of their second entry
(Supplement `lem:change-of-base`(iii)). -/
theorem isFormOf_defectOn (hGL : G.LieInput)
    (hm : ∀ z ∈ D.nbhd, (∀ μ ν, D.based.K μ ν z ∈ G.lieC ∧ D.defect.K μ ν z ∈ G.lieC ∧
        D.defect.K ν μ z = -D.defect.K μ ν z) ∧
      D.based.ψ z ∈ G.lieC ∧ D.defect.ψ z ∈ G.lieC)
    (hpm : ∀ y ∈ D.S, ∀ μ, D.defect.p μ y ∈ G.lieC) :
    D.defectOn.IsFormOf G ((coarse).spacing 0) D.avgU univ
      (fun b ↦ D.defectOn.secondEntry ((coarse).spacing 0) D.avgU b.1.1 b.1.2) where
  K_mem x μ ν _ := by
    simp only [defectOn]
    split_ifs with hx
    exacts [((hm x hx).1 μ ν).2.1, (G.lieCSubmodule hGL).zero_mem]
  K_antisymm x μ ν _ := by
    simp only [defectOn]
    split_ifs with hx
    exacts [((hm x hx).1 μ ν).2.2, neg_zero.symm]
  ψ_mem x _ := by
    simp only [defectOn]
    split_ifs with hx
    exacts [(hm x hx).2.2, (G.lieCSubmodule hGL).zero_mem]
  p_mem b _ := by
    simp only [defectOn]
    split_ifs with hx
    exacts [hpm b.2 hx b.1, (G.lieCSubmodule hGL).zero_mem]
  eq _ _ := rfl

/-- The suprema of the cut-off forms. -/
theorem norm_defectOn_le {M M' : ℝ} (hM : 0 ≤ M) (hM' : 0 ≤ M')
    (hs : ∀ z ∈ D.nbhd, (∀ μ ν, (coarse).spacing D.j ^ 2 * ‖D.defect.K μ ν z‖ ≤ M) ∧
      (coarse).spacing D.j ^ 2 * ‖D.defect.ψ z‖ ≤ M)
    (hp : ∀ y ∈ D.S, ∀ μ, (coarse).spacing D.j ^ 3 * ‖D.defect.p μ y‖ ≤ M') :
    (∀ μ ν x, (coarse).spacing D.j ^ 2 * ‖D.defectOn.K μ ν x‖ ≤ M) ∧
      (∀ x, (coarse).spacing D.j ^ 2 * ‖D.defectOn.ψ x‖ ≤ M) ∧
      ∀ μ x, (coarse).spacing D.j ^ 3 * ‖D.defectOn.p μ x‖ ≤ M' := by
  refine ⟨fun μ ν x ↦ ?_, fun x ↦ ?_, fun μ x ↦ ?_⟩ <;> simp only [defectOn] <;>
    split_ifs with hx
  · exact (hs x hx).1 μ ν
  · rwa [norm_zero, mul_zero]
  · exact (hs x hx).2
  · rwa [norm_zero, mul_zero]
  · exact hp x hx μ
  · rwa [norm_zero, mul_zero]

/-- **The five numbers of `K_Δ`, `ψ_Δ`, `p_Δ`** (Supplement `lem:change-of-base`(iii)): the
suprema of `K_Δ`, `ψ_Δ` have the factor `a₀ / a_j`, of which the Hölder quotients lose the power
`β`, and `p_Δ` has the factor `(a₀ / a_j)^β`. -/
theorem isOfSizeOn_defectOn (hβ : β ∈ Set.Ioo (0 : ℝ) 1) {C₁ C₃ C : ℝ} (hC₁ : 0 ≤ C₁)
    (hC₃ : 0 ≤ C₃) (hC : 2 * C₁ ≤ C) (hC' : C₃ ≤ C)
    (hs : ∀ z ∈ D.nbhd, (∀ μ ν, (coarse).spacing D.j ^ 2 * ‖D.defect.K μ ν z‖ ≤
        C₁ * ((coarse).spacing 0 / (coarse).spacing D.j) * D.ρ * D.γ) ∧
      (coarse).spacing D.j ^ 2 * ‖D.defect.ψ z‖ ≤
        C₁ * ((coarse).spacing 0 / (coarse).spacing D.j) * D.ρ * D.γ)
    (hp : ∀ y ∈ D.S, ∀ μ, (coarse).spacing D.j ^ 3 * ‖D.defect.p μ y‖ ≤
      C₃ * ((coarse).spacing 0 / (coarse).spacing D.j) ^ β * D.ρ * D.γ) :
    D.defectOn.IsOfSizeOn (S := coarse) D.avgU univ univ D.j β
      (C * ((coarse).spacing 0 / (coarse).spacing D.j) ^ min β (1 - β) * D.ρ * D.γ) := by
  have ha := (coarse).spacing_pos 0
  have hj := (coarse).spacing_pos D.j
  have hρ := D.ρ_nonneg
  have hγ := D.γ_nonneg
  have hε₁ := (div_le_one hj).2 ((coarse).spacing_monotone (Nat.zero_le D.j))
  have hinv : (((coarse).L : ℝ) ^ D.j) = ((coarse).spacing 0 / (coarse).spacing D.j)⁻¹ := by
    rw [(coarse).spacing_div_spacing, Nat.cast_zero, zero_sub, zpow_neg, inv_inv, zpow_natCast]
  have hε₀ := div_pos ha hj
  generalize (coarse).spacing 0 / (coarse).spacing D.j = ε at *
  have hfin {q C' : ℝ} (hq : min β (1 - β) ≤ q) (h₀ : 0 ≤ C') (hC : C' ≤ C) :
      C' * ε ^ q * D.ρ * D.γ ≤ C * ε ^ min β (1 - β) * D.ρ * D.γ := by
    have := Real.rpow_le_rpow_of_exponent_ge hε₀ hε₁ hq
    have := h₀.trans hC
    gcongr
  obtain ⟨h₁, h₂, h₃⟩ := norm_defectOn_le (by positivity) (by positivity) hs hp
  refine SecondEntryForms.isOfSizeOn_univ_of_norm_le (S := coarse)
    (isGaugeField_Mcfg D.gauge.gauge) hβ.1.le (by positivity) ?_ ?_ h₁ h₂
    fun μ x ↦ (h₃ μ x).trans (hfin (min_le_left _ _) hC₃ hC')
  · simpa only [Real.rpow_one] using
      hfin ((min_le_left _ _).trans hβ.2.le) hC₁ (by linarith : C₁ ≤ C)
  · rw [hinv, Real.inv_rpow hε₀.le, ← Real.rpow_neg hε₀.le]
    calc _ = 2 * C₁ * (ε ^ (1 : ℝ) * ε ^ (-β)) * D.ρ * D.γ := by rw [Real.rpow_one]; ring
      _ = 2 * C₁ * ε ^ (1 - β) * D.ρ * D.γ := by rw [← Real.rpow_add hε₀, sub_eq_add_neg]
      _ ≤ _ := hfin (min_le_right _ _) (by positivity) hC

/-- **The five identities of the comparison** (Supplement `lem:change-of-base`(iii)): the
pulled-back current, its difference from the current of the averaged forms, and the quadruple of
Core `lem:activity-term`(b). -/
theorem comparison_identities (hV : ∀ z ∈ D.nbhd, ∀ ν, D.avgMoved ν z = D.V.gauge D.v ν z)
    {y : Site Coarse} (hy : y ∈ D.S) (μ : Fin 4) :
    D.movedForms.secondEntry ((coarse).spacing 0) D.avgMoved μ y =
        Ad (D.v y) (D.based.secondEntry ((coarse).spacing 0) D.V μ y) ∧
      D.based.secondEntry ((coarse).spacing 0) D.V μ y -
          (averageForms D.U D.F).secondEntry ((coarse).spacing 0) D.avgU μ y =
        D.defectOn.secondEntry ((coarse).spacing 0) D.avgU μ y ∧
      (∀ ν, D.movedForms.K μ ν y = Ad (D.v y) ((averageForms D.U D.F + D.defectOn).K μ ν y)) ∧
      D.movedForms.ψ y = Ad (D.v y) ((averageForms D.U D.F + D.defectOn).ψ y) ∧
      D.movedForms.p μ y = Ad (D.v y) (((averageForms D.U D.F + D.defectOn).withConfig
        ((coarse).spacing 0) D.V univ
          (fun b ↦ D.based.secondEntry ((coarse).spacing 0) D.V b.1.1 b.1.2)).p μ y) := by
  have hy' := D.mem_nbhd hy
  obtain ⟨e₁, e₂⟩ := secondEntry_add_defectOn hy μ D.avgU ((coarse).spacing 0)
  obtain ⟨e₃, e₄⟩ := secondEntry_add_defectOn hy μ D.V ((coarse).spacing 0)
  have hp : D.defectOn.p μ y = D.defect.p μ y := ite_eq_left hy
  refine ⟨movedForms_secondEntry hy μ hV, ?_, fun ν ↦ ?_, ?_, ?_⟩
  · rw [SecondEntryForms.add_K, Ds2_add] at e₁
    rw [SecondEntryForms.add_ψ, D0_add] at e₂
    simp only [Pi.add_apply] at e₁ e₂
    simp only [SecondEntryForms.secondEntry, Pi.add_apply, hp]
    simp only [defect, Pi.sub_apply, ← e₁, ← e₂]
    abel
  · rw [movedForms_K, SecondEntryForms.add_K, Pi.add_apply, Pi.add_apply, Pi.add_apply,
      defectOn_K hy', add_sub_cancel]
    rfl
  · rw [movedForms_ψ, SecondEntryForms.add_ψ, Pi.add_apply, defectOn_ψ hy', add_sub_cancel]
    rfl
  · rw [SecondEntryForms.withConfig_p_of_mem (b := (μ, y))
      (mem_innerBondsIn.2 fun _ _ ↦ ⟨subset_univ _, subset_univ _⟩), e₃, e₄]
    simp only [SecondEntryForms.secondEntry, Pi.add_apply, add_sub_cancel_left, add_assoc]
    simp only [based, ← Ad_mul, mul_inv_cancel, Ad_one]

end Data

end ChangeOfBase

open ChangeOfBase

/-- Supplement `lem:change-of-base`(iii), with the threshold chosen below any
prescribed positive ceiling. The lift is the concrete torus lift of `lem:form-lift`. -/
theorem exists_changeOfBase_forms [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats)
    (h : ℕ) [NeZero h] {β t : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (ht : 0 < t) :
    ∃ c C : ℝ, c ∈ Set.Ioc (0 : ℝ) t ∧ 4 ≤ C ∧
      ∀ {m k : ℕ} [NeZero m] (D : ChangeOfBase.Data (h := h) (m := m) (k := k) G β c),
        D.Comparison C := by
  obtain ⟨d₁, C₁, hd₁, hC₁, Hs⟩ := exists_defect_size G hG h
  obtain ⟨d₂, hd₂, Hm⟩ := exists_defect_mem G hG h
  obtain ⟨d₃, C₃, hd₃, hC₃, Hp⟩ := exists_norm_defect_p_le G hG h hβ
  obtain ⟨d₄, hd₄, Hpm⟩ := exists_defect_p_mem G hG h
  obtain ⟨d₅, _, hd₅, -, Hv⟩ := exists_average_nbhd G hG h
  obtain ⟨c, hc, hct, hc₁, hc₂, hc₃, hc₄, hc₅⟩ :
      ∃ c, 0 < c ∧ c ≤ t ∧ c ≤ d₁ ∧ c ≤ d₂ ∧ c ≤ d₃ ∧ c ≤ d₄ ∧ c ≤ d₅ :=
    ⟨min t (min d₁ (min d₂ (min d₃ (min d₄ d₅)))), by positivity, by
      simp only [← le_min_iff, le_refl]⟩
  refine ⟨c, max 4 (max (2 * C₁) C₃), ⟨hc, hct⟩, le_max_left _ _, fun D ↦ ?_⟩
  exact ⟨D.defectOn, D.based.secondEntry _ D.V,
    Data.isFormOf_defectOn (GaugeGroup.lieInput_of_isClosed hG) (Hm hc hc₂ D) (Hpm hc hc₄ D),
    Data.isOfSizeOn_defectOn hβ hC₁ hC₃ ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) (Hs hc hc₁ D) (Hp hc hc₃ D),
    fun y hy μ ↦ Data.comparison_identities (fun z hz ↦ (Hv hc hc₅ D z hz).2.2) hy μ⟩

/-- Supplement `lem:change-of-base`(i)–(iv), with `t` the threshold from
`lem:two-lattice-current`. Part (iv) retains the sharper constant four. -/
theorem exists_changeOfBase [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats)
    (h : ℕ) [NeZero h] {β t : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (ht : 0 < t) :
    ∃ c C C₁ : ℝ, c ∈ Set.Ioc (0 : ℝ) t ∧ 4 ≤ C ∧ 0 ≤ C₁ ∧
      ∀ {m k : ℕ} [NeZero m] (D : ChangeOfBase.Data (h := h) (m := m) (k := k) G β c),
      (∀ y ∈ D.S, D.v y ∈ G.carrier ∧
        ‖(D.v y : Mat) - 1‖ ≤ C₁ * (grid h m (k + 1)).spacing 0 * ‖D.A‖ ∧
        ∀ μ, D.v (y + unit _ μ) ∈ G.carrier ∧
          ‖(D.v (y + unit _ μ) : Mat) - 1‖ ≤ C₁ * (grid h m (k + 1)).spacing 0 * ‖D.A‖ ∧
          firstAverage (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) D.moved μ y = D.V.gauge D.v μ y) ∧
      (∀ b ∈ innerBondsIn D.X,
        (grid h m (k + 1)).spacing (D.j + 1) ^ 3 *
          ‖(D.F.withConfig ((grid h m (k + 1)).spacing 0) D.moved D.X D.J).p b.1 b.2 -
            D.F.p b.1 b.2‖ ≤ 10 * D.ρ * D.γ) ∧
      D.Comparison C ∧
      ∀ α : ℝ, α ≤ 1 → ∀ μ ν x, PlaqIn D.X μ ν x →
        hs ((plaq D.U μ ν x : Mat) - 1) ≤
          α * ((grid h m (k + 1)).spacing 0 / (grid h m (k + 1)).spacing (D.j + 1)) ^ 2 →
        hs ((plaq D.moved μ ν x : Mat) - 1) ≤ (α + 4 * D.ρ) *
          ((grid h m (k + 1)).spacing 0 / (grid h m (k + 1)).spacing (D.j + 1)) ^ 2 := by
  obtain ⟨d, C₁, hd, hC₁, Hav⟩ := ChangeOfBase.exists_average G hG h
  obtain ⟨c, C, ⟨hc, hc'⟩, hC, H⟩ := exists_changeOfBase_forms G hG h hβ
    (show 0 < min t (min d (1 / 18)) by positivity)
  obtain ⟨ht', hd', hc₀⟩ := show c ≤ t ∧ c ≤ d ∧ c ≤ 1 / 18 by simpa only [le_min_iff] using hc'
  refine ⟨c, C, C₁, ⟨hc, ht'⟩, hC, hC₁, ?_⟩
  intro m k _ D
  have hr := (grid h m (k + 1)).spacing_pos (D.j + 1)
  have hb (μ x) : (grid h m (k + 1)).spacing (D.j + 1) * ‖D.A μ x‖ ≤ D.ρ :=
    (mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ _).trans (norm_le_pi_norm _ _)) hr.le).trans
      D.move
  refine ⟨Hav hc hd' D, fun _ hmem ↦ pow_three_mul_norm_changeOfBase_p_sub_le
    (S := grid h m (k + 1)) (j := D.j + 1) (A := D.A) D.gauge hb (D.ρ_le.trans hc₀)
    D.forms D.size hmem, H D, ?_⟩
  intro α _ μ ν x hx hp
  exact hs_plaq_expMul_sub_one_le_add_four_mul ((grid h m (k + 1)).spacing_pos 0)
    hr (D.ρ_le.trans (hc₀.trans (by norm_num))) D.gauge D.real hb
    (D.grad _ _ _ hx) (D.grad _ _ _ hx.swap) hp

end WilsonLoop

end CoreLean
