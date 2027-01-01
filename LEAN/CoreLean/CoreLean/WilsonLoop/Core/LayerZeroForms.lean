module

public import CoreLean.WilsonLoop.Core.ChangeOfBaseForms
public import CoreLean.WilsonLoop.Core.CutoffForms
public import CoreLean.WilsonLoop.Core.MeanTransportNearOne

/-!
# Forms of a second entry continued through the layer zero

Let a `1`-form `J` have forms `D^*_U K + D_U ψ + p` on a set `T`, and let `Y` be a set of sites whose points near the complement of `T` lie in the layer zero. There the unit is `a₀`, so that a bound of `J` itself is enough: `K` and `ψ` are cut off near the complement of `T`, and the
rest is the third form (Core, `lem:first-frame-admissible`(iii), where the current of the base is read outside of the support of the label).

## Main statements

* `SecondEntryForms.exists_isFormOf_of_layerZero`: **the forms on `Y`**.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.SecondEntryForms

open Blocks LatticePaths LatticeKappa Transports

variable {N : ℕ}

/-- **Forms continued through the layer zero** (Core, `eq:local-divergence-size`, `lem:first-frame-admissible`(iii)): let `J` have forms on `T` with numbers of at most `γ` in the units of the sites, let every site of `Y` outside of the layer zero have its neighbourhood of the radius `a(x) + 4a₀` in `T`, and let `a₀³‖J‖ ≤ γ'` at the
bonds of `Y` in the layer zero. Then `J` has forms on `Y` with numbers of at most `10γ + γ'`. -/
theorem exists_isFormOf_of_layerZero {S : Scales} {e R : ℕ} {he : e ≤ S.mT} {D : DomainSeq S e he R} {G : GaugeGroup N} (hG : G.LieInput) {U : Config N S.size} (hU : IsGField G U) {F : SecondEntryForms N S.size} {T Y : Finset (Site S.size)} {J : Form1 N S.size} {β γ γ' : ℝ} (hγ : 0 ≤ γ) (hγ' : 0 ≤ γ')
    (hF : F.IsFormOf G (S.spacing 0 : ℂ) U T fun b ↦ J b.1.1 b.1.2) (hs : F.IsOfUnitSizeOn D U T β γ) (hJ : ∀ b ∈ innerBondsIn Y, J b.1 b.2 ∈ G.lieC)
    (hT : ∀ x ∈ Y, D.toDomSeq.sc x ≠ 0 → ∀ w, dinf w x ≤ S.L ^ D.toDomSeq.sc x + 4 → w ∈ T) (hJ₀ : ∀ b ∈ innerBondsIn Y, D.toDomSeq.sc b.2 = 0 → S.spacing 0 ^ 3 * ‖J b.1 b.2‖ ≤ γ') :
    ∃ F₀ : SecondEntryForms N S.size, F₀.IsFormOf G (S.spacing 0 : ℂ) U Y (fun b ↦ J b.1.1 b.1.2) ∧ F₀.IsOfUnitSizeOn D U Y β (10 * γ + γ') := by
  classical
  have h₀ : 0 < S.spacing 0 := S.spacing_pos 0
  have hne : (S.spacing 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h₀.ne'
  obtain ⟨Z, hZ⟩ : ∃ Z : Finset (Site S.size), ∀ z, z ∈ Z ↔ ∀ w, dinf w z ≤ 2 → w ∈ T := ⟨univ.filter fun z ↦ ∀ w, dinf w z ≤ 2 → w ∈ T, fun z ↦ by simp⟩
  obtain ⟨K, hK⟩ : ∃ K : Form2 N S.size, ∀ μ ν z, K μ ν z = if z ∈ Z then F.K μ ν z else 0 := ⟨fun μ ν z ↦ if z ∈ Z then F.K μ ν z else 0, fun _ _ _ ↦ rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Form0 N S.size, ∀ z, ψ z = if z ∈ Z then F.ψ z else 0 := ⟨fun z ↦ if z ∈ Z then F.ψ z else 0, fun _ ↦ rfl⟩
  have hZT {z : Site S.size} (hz : z ∈ Z) : z ∈ T := (hZ z).1 hz z (by rw [dinf_self]; exact Nat.zero_le 2)
  have hcor {z : Site S.size} (hz : z ∈ Z) (μ ν : Fin 4) : plaqCorners z μ ν ⊆ T := by
    have h₁ (σ : Fin 4) : dinf (z + unit _ σ) z ≤ 1 := dinf_add_unit z σ
    refine plaqCorners_subset_iff.2 ⟨hZT hz, (hZ z).1 hz _ ((h₁ μ).trans one_le_two), (hZ z).1 hz _ ((h₁ ν).trans one_le_two), (hZ z).1 hz _ ?_⟩
    have h₂ : dinf (z + unit _ μ + unit _ ν) (z + unit _ μ) ≤ 1 := dinf_add_unit _ ν
    exact (dinf_triangle _ (z + unit _ μ) z).trans (add_le_add h₂ (h₁ μ))
  -- the values are in the algebra and of the size `γ a₀⁻²`
  have hKm (μ ν : Fin 4) (z : Site S.size) : K μ ν z ∈ G.lieC := by
    rw [hK]; split_ifs with h
    exacts [hF.K_mem z μ ν (hcor h μ ν), (G.lieCSubmodule hG).zero_mem]
  have hψm (z : Site S.size) : ψ z ∈ G.lieC := by
    rw [hψ]; split_ifs with h
    exacts [hF.ψ_mem z (hZT h), (G.lieCSubmodule hG).zero_mem]
  have hsp (z : Site S.size) : S.spacing 0 ^ 2 ≤ S.spacing (D.toDomSeq.sc z) ^ 2 := pow_le_pow_left₀ h₀.le (S.spacing_monotone (Nat.zero_le _)) 2
  have hKn (μ ν : Fin 4) (z : Site S.size) : S.spacing 0 ^ 2 * ‖K μ ν z‖ ≤ γ := by
    rw [hK]; split_ifs with h
    · exact (mul_le_mul_of_nonneg_right (hsp z) (norm_nonneg _)).trans ((hs z (hZT h)).K_le z (mem_singleton_self z) μ ν (hcor h μ ν))
    · rw [norm_zero, mul_zero]; exact hγ
  have hψn (z : Site S.size) : S.spacing 0 ^ 2 * ‖ψ z‖ ≤ γ := by
    rw [hψ]; split_ifs with h
    · exact (mul_le_mul_of_nonneg_right (hsp z) (norm_nonneg _)).trans ((hs z (hZT h)).ψ_le z (mem_singleton_self z) (hZT h))
    · rw [norm_zero, mul_zero]; exact hγ
  -- a difference of two values
  have hdiff {u : (Matrix (Fin N) (Fin N) ℂ)ˣ} (hu : u ∈ G.carrier) {A B : Matrix (Fin N) (Fin N) ℂ} (hA : S.spacing 0 ^ 2 * ‖A‖ ≤ γ) (hB : S.spacing 0 ^ 2 * ‖B‖ ≤ γ) : S.spacing 0 ^ 2 * ‖Ad u A - B‖ ≤ 2 * γ := by
    have h₁ : ‖Ad u A - B‖ ≤ ‖A‖ + ‖B‖ := (norm_sub_le _ _).trans_eq (by rw [G.opNorm_Ad hu A])
    have h₂ := mul_le_mul_of_nonneg_left h₁ (pow_pos h₀ 2).le
    rw [mul_add] at h₂
    linarith only [h₂, hA, hB]
  have hquot {u : (Matrix (Fin N) (Fin N) ℂ)ˣ} (hu : u ∈ G.carrier) {A B : Matrix (Fin N) (Fin N) ℂ} (hA : S.spacing 0 ^ 2 * ‖A‖ ≤ γ) (hB : S.spacing 0 ^ 2 * ‖B‖ ≤ γ) : S.spacing 0 ^ 3 * ‖(S.spacing 0 : ℂ)⁻¹ • (Ad u A - B)‖ ≤ 2 * γ := by
    have h₁ : S.spacing 0 ^ 3 * ‖(S.spacing 0 : ℂ)⁻¹ • (Ad u A - B)‖ = S.spacing 0 ^ 2 * ‖Ad u A - B‖ := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h₀.le]
      field_simp
    exact h₁.trans_le (hdiff hu hA hB)
  have hinv (ν : Fin 4) (x : Site S.size) : U.val ⟨x, ν, false⟩ ∈ G.carrier := G.carrier.inv_mem (hU ν (x - unit _ ν))
  have hDs (μ : Fin 4) (x : Site S.size) : S.spacing 0 ^ 3 * ‖Ds2 (S.spacing 0 : ℂ) U K μ x‖ ≤ 8 * γ := by
    have h₁ : ‖Ds2 (S.spacing 0 : ℂ) U K μ x‖ ≤ ∑ ν : Fin 4, ‖if ν ≠ μ then Dbw (S.spacing 0 : ℂ) U ν (K ν μ) x else 0‖ := norm_sum_le _ _
    have h₂ (ν : Fin 4) : S.spacing 0 ^ 3 * ‖if ν ≠ μ then Dbw (S.spacing 0 : ℂ) U ν (K ν μ) x else 0‖ ≤ 2 * γ := by
      split_ifs with h
      · exact hquot (hinv ν x) (hKn ν μ (x - unit _ ν)) (hKn ν μ x)
      · rw [norm_zero, mul_zero]; linarith only [hγ]
    calc S.spacing 0 ^ 3 * ‖Ds2 (S.spacing 0 : ℂ) U K μ x‖ ≤ S.spacing 0 ^ 3 * ∑ ν : Fin 4, ‖if ν ≠ μ then Dbw (S.spacing 0 : ℂ) U ν (K ν μ) x else 0‖ := mul_le_mul_of_nonneg_left h₁ (pow_pos h₀ 3).le
      _ = ∑ ν : Fin 4, S.spacing 0 ^ 3 * ‖if ν ≠ μ then Dbw (S.spacing 0 : ℂ) U ν (K ν μ) x else 0‖ := mul_sum _ _ _
      _ ≤ ∑ _ν : Fin 4, 2 * γ := sum_le_sum fun ν _ ↦ h₂ ν
      _ = 8 * γ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hD0 (μ : Fin 4) (x : Site S.size) : S.spacing 0 ^ 3 * ‖D0 (S.spacing 0 : ℂ) U ψ μ x‖ ≤ 2 * γ := hquot (hU μ x) (hψn (x + unit _ μ)) (hψn x)
  obtain ⟨F₀, hF₀⟩ : ∃ F₀ : SecondEntryForms N S.size, F₀ = ⟨K, ψ, fun μ x ↦ J μ x - Ds2 (S.spacing 0 : ℂ) U K μ x - D0 (S.spacing 0 : ℂ) U ψ μ x⟩ := ⟨_, rfl⟩
  have hK₀ : F₀.K = K := by rw [hF₀]
  have hψ₀ : F₀.ψ = ψ := by rw [hF₀]
  have hp₀ (μ : Fin 4) (x : Site S.size) : F₀.p μ x = J μ x - Ds2 (S.spacing 0 : ℂ) U K μ x - D0 (S.spacing 0 : ℂ) U ψ μ x := by rw [hF₀]
  refine ⟨F₀, ⟨fun x μ ν _ ↦ by rw [hK₀]; exact hKm μ ν x, fun x μ ν _ ↦ ?_, fun x _ ↦ by rw [hψ₀]; exact hψm x, fun b hb ↦ ?_, fun b hb ↦ ?_⟩, fun x hx ↦ ?_⟩
  · rw [hK₀, hK, hK]
    split_ifs with h
    · exact hF.K_antisymm x μ ν (hcor h μ ν)
    · rw [neg_zero]
  · rw [hp₀]
    exact (G.lieCSubmodule hG).sub_mem ((G.lieCSubmodule hG).sub_mem (hJ b hb) (CoreLean.Ds2_mem_lieC hG (fun ν ↦ hU ν _) fun ν _ ↦ ⟨hKm ν b.1 _, hKm ν b.1 _⟩)) (CoreLean.D0_mem_lieC hG (hU _ _) (hψm _) (hψm _))
  · rw [hK₀, hψ₀, hp₀]
    abel
  have hγ₁ : γ ≤ 10 * γ + γ' := by linarith only [hγ, hγ']
  have hγ₂ : 2 * γ ≤ 10 * γ + γ' := by linarith only [hγ, hγ']
  rcases eq_or_ne (D.toDomSeq.sc x) 0 with hx₀ | hx₀
  · -- the layer zero
    rw [hx₀]
    have hhol {ι : Type} {cell : ι → Set (Fin 4 → ℤ)} {f : ι → Form0 N S.size} (hf : ∀ i z, S.spacing 0 ^ 2 * ‖f i z‖ ≤ γ) : HolderBoundOn U Y {x} (S.L ^ 0) cell f ((10 * γ + γ') / S.spacing 0 ^ 2) β := by
      intro i y x' g _ _ _ hd₀ hd _
      have hd1 : d1 y x' = 1 := by rw [pow_zero] at hd; omega
      have hr : ((d1 y x' : ℝ) / (S.L ^ 0 : ℕ)) ^ β = 1 := by rw [hd1, pow_zero, Nat.cast_one, div_one, Real.one_rpow]
      rw [hr, mul_one, le_div_iff₀' (pow_pos h₀ 2)]
      exact (hdiff (Config.hol_mem_subgroup (S := fun _ ↦ True) (fun σ w _ _ ↦ hU σ w) fun _ _ ↦ ⟨trivial, trivial⟩) (hf i x') (hf i y)).trans hγ₂
    refine ⟨fun y _ μ ν _ ↦ by rw [hK₀]; exact (hKn μ ν y).trans hγ₁, by rw [hK₀]; exact hhol fun i z ↦ hKn i.1 i.2 z, fun y _ _ ↦ by rw [hψ₀]; exact (hψn y).trans hγ₁, by rw [hψ₀]; exact hhol fun _ z ↦ hψn z, fun b hb hbx ↦ ?_⟩
    have hb₀ : D.toDomSeq.sc b.2 = 0 := by rw [mem_singleton.1 hbx]; exact hx₀
    have h₁ : ‖F₀.p b.1 b.2‖ ≤ ‖J b.1 b.2‖ + ‖Ds2 (S.spacing 0 : ℂ) U K b.1 b.2‖ + ‖D0 (S.spacing 0 : ℂ) U ψ b.1 b.2‖ := by
      rw [hp₀]
      exact (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    have h₂ := mul_le_mul_of_nonneg_left h₁ (pow_pos h₀ 3).le
    rw [mul_add, mul_add] at h₂
    linarith only [h₂, hJ₀ b hb hb₀, hDs b.1 b.2, hD0 b.1 b.2]
  · -- the other layers, in which nothing is cut off
    have hnear {z : Site S.size} (hz : dinf z x ≤ S.L ^ D.toDomSeq.sc x + 2) : z ∈ Z := (hZ z).2 fun w hw ↦ hT x hx hx₀ w (by have := dinf_triangle w z x; omega)
    have hxZ : x ∈ Z := hnear (by rw [dinf_self]; exact Nat.zero_le _)
    have hpow : 1 ≤ S.L ^ D.toDomSeq.sc x := Nat.one_le_pow _ _ S.L_pos
    have hxs := hs x (hZT hxZ)
    have hKe {z : Site S.size} (hz : z ∈ Z) (μ ν : Fin 4) : K μ ν z = F.K μ ν z := by rw [hK, ite_eq_left hz]
    have hψe {z : Site S.size} (hz : z ∈ Z) : ψ z = F.ψ z := by rw [hψ, ite_eq_left hz]
    have hsc : 0 < S.spacing (D.toDomSeq.sc x) ^ 2 := pow_pos (S.spacing_pos _) 2
    have hhol {ι : Type} {cell : ι → Set (Fin 4 → ℤ)} {f f' : ι → Form0 N S.size} (hc : ∀ i, ∀ o ∈ cell i, ∀ ν, o ν ∈ Set.Icc 0 2) (hf : ∀ i, ∀ z ∈ Z, f' i z = f i z) (h : HolderBoundOn U T {x} (S.L ^ D.toDomSeq.sc x) cell f (γ / S.spacing (D.toDomSeq.sc x) ^ 2) β) :
        HolderBoundOn U Y {x} (S.L ^ D.toDomSeq.sc x) cell f' ((10 * γ + γ') / S.spacing (D.toDomSeq.sc x) ^ 2) β := by
      intro i y x' g hy _ hg hd₀ hd _
      obtain rfl := mem_singleton.1 hy
      have hx' : x' ∈ Z := hnear (by rw [dinf_comm]; exact (dinf_le_d1 y x').trans (hd.trans (Nat.le_add_right _ 2)))
      rw [hf i x' hx', hf i y hxZ]
      refine (h i y x' g hy (hZT hx') hg hd₀ hd fun z hz ↦ ?_).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hγ₁ hsc.le) (by positivity))
      obtain ⟨w, hw, hzw⟩ := mem_siteNbhd.1 (ofs_mem_siteNbhd_of_mem_boxHull (hc i) hz)
      obtain rfl := mem_singleton.1 hw
      exact hT _ hx hx₀ _ (hzw.trans (by omega))
    refine ⟨fun y hy μ ν _ ↦ ?_, by rw [hK₀]; exact hhol (fun i _ ho ↦ mem_Icc_of_mem_plaqCell ho) (fun i z hz ↦ hKe hz i.1 i.2) hxs.K_holder, fun y hy _ ↦ ?_, by rw [hψ₀]; exact hhol (fun _ _ ho ↦ mem_Icc_of_mem_siteCell ho) (fun _ z hz ↦ hψe hz) hxs.ψ_holder, fun b hb hbx ↦ ?_⟩
    · obtain rfl := mem_singleton.1 hy
      rw [hK₀, hKe hxZ]
      exact (hxs.K_le y hy μ ν (hcor hxZ μ ν)).trans hγ₁
    · obtain rfl := mem_singleton.1 hy
      rw [hψ₀, hψe hxZ]
      exact (hxs.ψ_le y hy (hZT hxZ)).trans hγ₁
    · obtain ⟨μ, y⟩ := b
      obtain rfl : y = x := mem_singleton.1 hbx
      have hm (ν : Fin 4) : y - unit _ ν ∈ Z := hnear ((dinf_sub_unit y ν).trans (by omega))
      have hp (ν : Fin 4) : y + unit _ ν ∈ Z := hnear ((dinf_add_unit y ν).trans (by omega))
      have hbT : (μ, y) ∈ innerBondsIn T := mem_innerBondsIn.2 fun ν _ ↦ ⟨hcor hxZ ν μ, hcor (hm ν) ν μ⟩
      have e₁ : Ds2 (S.spacing 0 : ℂ) U K μ y = Ds2 (S.spacing 0 : ℂ) U F.K μ y := by
        refine sum_congr rfl fun ν _ ↦ ?_
        simp only [Dbw, hKe (hm ν), hKe hxZ]
      have e₂ : D0 (S.spacing 0 : ℂ) U ψ μ y = D0 (S.spacing 0 : ℂ) U F.ψ μ y := by simp only [D0, Dfw, hψe (hp μ), hψe hxZ]
      have e₃ : J μ y = Ds2 (S.spacing 0 : ℂ) U F.K μ y + D0 (S.spacing 0 : ℂ) U F.ψ μ y + F.p μ y := hF.eq (μ, y) hbT
      have e₄ : F₀.p μ y = F.p μ y := by rw [hp₀, e₁, e₂, e₃]; abel
      change S.spacing _ ^ 3 * ‖F₀.p μ y‖ ≤ _
      rw [e₄]
      exact (hxs.p_le (μ, y) hbT hbx).trans hγ₁

end CoreLean.WilsonLoop.SecondEntryForms

end
