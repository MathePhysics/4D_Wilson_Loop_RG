/-
`lem:walk-units`(iv) for `gFD^*_{𝐔,ρ}λ` in the frame of `ScalarHyp` (BALABAN_CORE.tex): by `hmul_Dbw`,
`hD^*_{𝐔,ρ}λ = D^*_{𝐔,ρ}(hλ) - (∂^*_ρh)T^*_ρλ`; the first source directly by `sfbHyp` (`D^*_ρ = D^*` of the
`1`-form `e_ρ ⊗ hλ`, supported in `Δ(y')`), the second, supported in `Δ(y') + e_ρ`, by `l2_shift_neg`
(`shift_ref_neg`: in `Δ̃(y'')` with `d(y'', y') ≤ L + 2`, `j(y'') ≤ j(y') + 1`).

* `shift_ref_neg`: the reference block of a source shifted by `+e_ν`;
* `l2_bw_one`: `‖wG'D^*_ρf‖₂ ≤ a_je^{2δ}e^{-δd(y, y')}‖w‖_∞·2C_*‖f‖₂` for `f` supported in `Δ(y')`;
* `l2_shift_neg`: `‖wG'f‖₂ ≤ a_je^{2δ}e^{δ(L+2)}e^{-δd(y, y')}‖w‖_∞·2C_*a_{j'}L²‖f‖₂` for `f` supported in
  `Δ(y') + e_ρ`;
* `l2_shift_src_neg`: `‖(∂^*_ρh)T^*_ρλ‖₂ ≤ 2m₁‖λ‖₂`;
* `L2_FD_bw`: `‖gFD^*_{𝐔,ρ}λ‖₂ ≤ a_je^{2δ}e^{δ(L+2)}e^{-δd(y, y')}G_g·4C_*(1 + L²m₁a_{j'})‖λ‖₂`.
-/
import CoreLean.WalkUnitsL2FD

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SFLocal LocalLaplacian InteriorSchauder
  SmallFieldDecay SmallFieldCoercivity SequenceOperators CompressedInverse SFBounds

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The reference block of a source shifted by `+e_ν`**: the sites `z` with `z - e_ν` in the block of `y'` lie in
`Δ̃(y'')` for a point `y''` of `𝐁` with `d(y'', y') ≤ L + 2` and `j(y'') ≤ j(y') + 1` (`y'' = y'` if `j(y') ≥ 1`,
the centre of the block of `y' + e_ν` if `j(y') = 0`). -/
lemma shift_ref_neg (S : SeqDom) {y' : Site (SequenceAverages.N0 S)} (hy' : y' ∈ detB S.toDomSeq) (ν : Fin 4) :
    ∃ y'' ∈ detB S.toDomSeq, (∀ z, z - unit _ ν ∈ Blk S.toDomSeq ((S.toDomSeq).sc y') y' →
        (dinf z y'' : ℝ) < (S.L : ℝ) ^ (S.toDomSeq).sc y'') ∧
      S.dF y'' y' ≤ S.L + 2 ∧ (S.toDomSeq).sc y'' ≤ (S.toDomSeq).sc y' + 1 := by
  have hRM1 : 1 ≤ S.R * S.L ^ S.mM := by have := Nat.one_le_pow S.mM S.L S.Lpos; nlinarith [S.one_le_R]
  have hhalf : ∀ x, x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y') y' →
      dinf x y' ≤ half S.L ((S.toDomSeq).sc y') := fun x hx =>
    Finset.sup_le fun ν _ => by
      have := cd_le_of_mem (S := S.toDomSeq) hx ν; simpa only [toDomSeq_L] using this
  have hh := two_half_add_one S.L_odd ((S.toDomSeq).sc y')
  by_cases hj : 1 ≤ (S.toDomSeq).sc y'
  · refine ⟨y', hy', fun z hz => ?_, by rw [S.dF_self]; have := S.Lpos; positivity, by omega⟩
    have h1 := hhalf _ hz
    have h2 : dinf z (z - unit _ ν) ≤ 1 := by
      have := dinf_sub_unit z ν; rw [dinf_comm] at this; exact this
    have h3 := dinf_triangle z (z - unit _ ν) y'
    have hL3 : 3 ≤ S.L := S.three_le_L
    have h4 : S.L ≤ S.L ^ (S.toDomSeq).sc y' := Nat.le_self_pow (by omega) _
    have : dinf z y' < S.L ^ (S.toDomSeq).sc y' := by omega
    exact_mod_cast this
  · have hj0 : (S.toDomSeq).sc y' = 0 := by omega
    have hz0 : ∀ z, z - unit _ ν ∈ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → z = y' + unit _ ν := fun z hz => by
      have h1 := hhalf _ hz
      rw [hj0] at h1
      have h0 : half S.L 0 = 0 := by unfold half; simp
      rw [h0] at h1
      have := eq_of_dinf_zero S (le_antisymm h1 (Nat.zero_le _))
      rw [← this]; abel
    refine ⟨bc S.toDomSeq (y' + unit _ ν), bc_mem_detB S _, fun z hz => ?_, ?_, ?_⟩
    · rw [hz0 z hz]
      exact dinf_lt_of_blk S (mem_blk_bc S _)
    · have h1 := dF_bc_le S (y' + unit _ ν)
      rw [S.dF_comm] at h1
      have h2 : S.dF (y' + unit _ ν) y' ≤ S.L := by
        have := (S.wdist_unit_le_sc hRM1 y' ν).2
        have hi : ((S.L : ℝ) ^ (S.toDomSeq).sc (y' + unit _ ν))⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast S.Lpos))
        rw [S.dF_comm, dF_eq]
        calc _ ≤ S.L * ((S.L : ℝ) ^ (S.toDomSeq).sc (y' + unit _ ν))⁻¹ := this
          _ ≤ S.L * 1 := by gcongr
          _ = S.L := mul_one _
      have h3 := S.dF_triangle (bc S.toDomSeq (y' + unit _ ν)) (y' + unit _ ν) y'
      linarith
    · rw [sc_bc]
      exact (S.sc_sub_le hRM1 y' ν).2

variable [NeZero N]

section Frame

variable {T : SeqDom} {X : Fin 4 → Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ} {α₁ : ℝ}
  {η : ℝ} {ΩD : Set (Site (SequenceAverages.N0 T))} {δ : ℝ}

set_option maxHeartbeats 6400000 in
/-- **The `L²` bound of `G'D^*_ρ`** for sources supported in `Δ(y')`. -/
theorem l2_bw_one {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) {y y' : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq)
    (hy' : y' ∈ detB T.toDomSeq) (ρ : Fin 4)
    (w : Site (SequenceAverages.N0 T) → ℝ) {Hw : ℝ} (hHw : 0 ≤ Hw)
    (hws : ∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y) y → w x = 0) (hwb : ∀ x, |w x| ≤ Hw)
    {f : Site (SequenceAverages.N0 T) → Mat}
    (hfs : ∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → f x = 0) :
    Real.sqrt (∑ x, hs2 (hmul w (Gp' T.toDomSeq (cfgX X) W ΩD (Dbw 1 (cfgX X) ρ f)) x)) ≤
      (T.L : ℝ) ^ (T.toDomSeq).sc y * Real.exp (2 * δ) * Real.exp (-(δ * T.dF y y')) * Hw *
        (2 * Csc T N * Real.sqrt (∑ x, hs2 (f x))) := by
  set g : Fin 4 → Site (SequenceAverages.N0 T) → Mat := Pi.single ρ f
  have hAd0 : ∀ (W' : (Matrix (Fin N) (Fin N) ℂ)ˣ), Ad W' (0 : Mat) = 0 := fun W' => by
    simpa using Ad_smul W' (0 : ℂ) (0 : Mat)
  have hgs : ∀ ν x, (T.L : ℝ) ^ (T.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → g ν x = 0 := fun ν x hx => by
    simp only [g]
    by_cases hν : ν = ρ
    · subst hν
      simp only [Pi.single_eq_same]
      exact hfs x fun hm => absurd (dinf_lt_of_blk T hm) (not_lt.2 hx)
    · simp [Pi.single_apply, hν]
  have hDs : SequenceOperators.Ds1L a1 (cfgX X) g = Dbw 1 (cfgX X) ρ f := by
    funext x
    rw [SequenceOperators.Ds1L_apply]
    simp only [Ds1, g]
    rw [Finset.sum_eq_single ρ (fun ν _ hν => by simp [Pi.single_apply, hν]; simp [Dbw, hAd0])
      (fun h => absurd (Finset.mem_univ ρ) h)]
    simp only [Pi.single_eq_same, a1] <;> norm_num
  set Mg := Real.sqrt (∑ x, ∑ ν : Fin 4, hs2 (g ν x))
  have e1 : ∑ x, ∑ ν : Fin 4, hs2 (g ν x) = ∑ x, hs2 (f x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single ρ (fun ν _ hν => by simp [g, Pi.single_apply, hν, hs2, ntr])
      (fun h => absurd (Finset.mem_univ ρ) h)]
    simp [g]
  have Hb := H.sfbHyp hy' (f := 0) (g := g) (F := 0) (G := Mg) le_rfl (Real.sqrt_nonneg _)
    (fun x _ => rfl) hgs (fun x => by simp [hs, hs2, ntr])
    (fun ν x => by
      rw [hs]; refine Real.sqrt_le_sqrt ?_
      calc hs2 (g ν x) ≤ ∑ ν' : Fin 4, hs2 (g ν' x) :=
            Finset.single_le_sum (f := fun ν' => hs2 (g ν' x)) (fun _ _ => hs2_nonneg _) (Finset.mem_univ ν)
        _ ≤ ∑ x', ∑ ν' : Fin 4, hs2 (g ν' x') :=
            Finset.single_le_sum (f := fun x' => ∑ ν' : Fin 4, hs2 (g ν' x'))
              (fun _ _ => Finset.sum_nonneg fun _ _ => hs2_nonneg _) (Finset.mem_univ x))
  have b1 := Hb.l2_values hy hHw hws hwb
  have m := Hb.wnorm_t
  simp only [nsq_one, zero_add, Pi.zero_apply] at b1 m
  rw [hDs] at b1 m
  have hz2 : (hs2 (0 : Mat)) = 0 := by simp [hs2, ntr]
  simp only [hz2, Finset.sum_const_zero, Real.sqrt_zero, mul_zero, zero_add] at m
  have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
  have hW0 : Real.sqrt (wN T (eF T (phiY T δ y') fun (_ : Fin 1) =>
      Gp' T.toDomSeq (cfgX X) W ΩD (Dbw 1 (cfgX X) ρ f))) ≤ 2 * Csc T N * Real.sqrt (∑ x, hs2 (f x)) := by
    have hd := Real.sqrt_nonneg (dN T (eF T (phiY T δ y') fun (_ : Fin 1) =>
      Gp' T.toDomSeq (cfgX X) W ΩD (Dbw 1 (cfgX X) ρ f)))
    have hMg : Mg = Real.sqrt (∑ x, hs2 (f x)) := by simp only [Mg]; rw [e1]
    rw [← hMg]
    linarith
  have e2 : ∑ x, hs2 (hmul w (Gp' T.toDomSeq (cfgX X) W ΩD (Dbw 1 (cfgX X) ρ f)) x) =
      ∑ x, w x ^ 2 * hs2 (Gp' T.toDomSeq (cfgX X) W ΩD (Dbw 1 (cfgX X) ρ f) x) :=
    Finset.sum_congr rfl fun x _ => by simp only [hmul]; rw [hs2_rsmul]
  rw [e2]
  refine b1.trans ?_
  have hpos1 : 0 ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y * Real.exp (2 * δ) * Real.exp (-(δ * T.dF y y')) * Hw := by
    positivity
  exact mul_le_mul_of_nonneg_left hW0 hpos1

set_option maxHeartbeats 6400000 in
/-- **The `L²` bound of `G'` for sources supported in `Δ(y') + e_ρ`.** -/
theorem l2_shift_neg {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) {y y' : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq)
    (hy' : y' ∈ detB T.toDomSeq) (ρ : Fin 4)
    (w : Site (SequenceAverages.N0 T) → ℝ) {Hw : ℝ} (hHw : 0 ≤ Hw)
    (hws : ∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y) y → w x = 0) (hwb : ∀ x, |w x| ≤ Hw)
    {f : Site (SequenceAverages.N0 T) → Mat}
    (hfs : ∀ x, x - unit _ ρ ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → f x = 0) :
    Real.sqrt (∑ x, hs2 (hmul w (Gp' T.toDomSeq (cfgX X) W ΩD f) x)) ≤
      (T.L : ℝ) ^ (T.toDomSeq).sc y * Real.exp (2 * δ) * (Real.exp (δ * (T.L + 2)) * Real.exp (-(δ * T.dF y y'))) *
        Hw * (2 * Csc T N * ((T.L : ℝ) ^ (T.toDomSeq).sc y' * (T.L : ℝ) ^ 2 * Real.sqrt (∑ x, hs2 (f x)))) := by
  obtain ⟨y'', hy'', hsupp, hdist, hsc⟩ := shift_ref_neg T hy' ρ
  have hδ := H.hδ0
  have hfs'' : ∀ x, (T.L : ℝ) ^ (T.toDomSeq).sc y'' ≤ (dinf x y'' : ℝ) → f x = 0 := fun x hx => by
    by_contra hne
    have hm : x - unit _ ρ ∈ Blk T.toDomSeq ((T.toDomSeq).sc y') y' := by
      by_contra hm; exact hne (hfs x hm)
    exact absurd (hsupp x hm) (not_lt.2 hx)
  have Hb := H.sfbHyp hy'' (g := 0) (Finset.sum_nonneg fun x _ => hs_nonneg (f x)) le_rfl hfs''
    (fun μ x' _ => rfl)
    (fun x => Finset.single_le_sum (f := fun x => hs (f x)) (fun x _ => hs_nonneg _) (Finset.mem_univ x))
    (fun μ x => by simp [hs, hs2, ntr])
  have hv := Hb.l2_values hy hHw hws hwb
  have hwn := Hb.wnorm_t
  simp only [nsq_one, map_zero, add_zero, Pi.zero_apply, hs2_zero0, Finset.sum_const_zero, Real.sqrt_zero] at hv hwn
  have hd0 := Real.sqrt_nonneg (dN T (eF T (phiY T δ y'') (fun (_ : Fin 1) => Gp' T.toDomSeq (cfgX X) W ΩD f)))
  have e1 : ∑ x, hs2 (hmul w (Gp' T.toDomSeq (cfgX X) W ΩD f) x) =
      ∑ x, w x ^ 2 * hs2 (Gp' T.toDomSeq (cfgX X) W ΩD f x) :=
    Finset.sum_congr rfl fun x _ => by simp only [hmul]; rw [hs2_rsmul]
  rw [e1]
  refine hv.trans ?_
  have hL1 : (1 : ℝ) ≤ T.L := by exact_mod_cast (show 1 ≤ T.L by have := T.three_le_L; omega)
  have hE : Real.exp (-(δ * T.dF y y'')) ≤ Real.exp (δ * (T.L + 2)) * Real.exp (-(δ * T.dF y y')) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := T.dF_triangle y y'' y'
    nlinarith
  have hpow : (T.L : ℝ) ^ (T.toDomSeq).sc y'' * T.L ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y' * (T.L : ℝ) ^ 2 := by
    have : (T.L : ℝ) ^ (T.toDomSeq).sc y'' ≤ (T.L : ℝ) ^ ((T.toDomSeq).sc y' + 1) := pow_le_pow_right₀ hL1 hsc
    rw [pow_succ] at this
    nlinarith
  have hW : Real.sqrt (SFBounds.wN T (eF T (phiY T δ y'') (fun (_ : Fin 1) => Gp' T.toDomSeq (cfgX X) W ΩD f))) ≤
      2 * Csc T N * ((T.L : ℝ) ^ (T.toDomSeq).sc y' * (T.L : ℝ) ^ 2 * Real.sqrt (∑ x, hs2 (f x))) := by
    have hs0 := Real.sqrt_nonneg (∑ x, hs2 (f x))
    have hCs := Hb.hCs
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hs0)
      (by linarith : (0 : ℝ) ≤ 2 * Csc T N)
    nlinarith
  have hA : 0 ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y * Real.exp (2 * δ) := by positivity
  calc (T.L : ℝ) ^ (T.toDomSeq).sc y * Real.exp (2 * δ) * Real.exp (-(δ * T.dF y y'')) * Hw *
        Real.sqrt (SFBounds.wN T (eF T (phiY T δ y'') (fun (_ : Fin 1) => Gp' T.toDomSeq (cfgX X) W ΩD f)))
      ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y * Real.exp (2 * δ) *
          (Real.exp (δ * (T.L + 2)) * Real.exp (-(δ * T.dF y y'))) * Hw *
          (2 * Csc T N * ((T.L : ℝ) ^ (T.toDomSeq).sc y' * (T.L : ℝ) ^ 2 * Real.sqrt (∑ x, hs2 (f x)))) := by
        gcongr
    _ = _ := rfl

/-- **`‖(∂^*_ρh)T^*_ρλ‖₂ ≤ 2m₁‖λ‖₂`** (the translation is injective). -/
lemma l2_shift_src_neg {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) (h : Site (SequenceAverages.N0 T) → ℝ) {m1 : ℝ} (ρ : Fin 4)
    (hm1 : ∀ z, |h (z + unit _ ρ) - h z| ≤ m1) (lam : Site (SequenceAverages.N0 T) → Mat) :
    Real.sqrt (∑ x, hs2 ((((h (x - unit _ ρ) - h x : ℝ)) : ℂ) •
      Ad ((cfgX X).val ⟨x, ρ, false⟩) (lam (x - unit _ ρ)))) ≤ 2 * m1 * Real.sqrt (∑ x, hs2 (lam x)) := by
  have hm10 : 0 ≤ m1 := (abs_nonneg _).trans (hm1 0)
  have hle : ∑ x, hs2 ((((h (x - unit _ ρ) - h x : ℝ)) : ℂ) •
      Ad ((cfgX X).val ⟨x, ρ, false⟩) (lam (x - unit _ ρ))) ≤ (2 * m1) ^ 2 * ∑ x, hs2 (lam x) := by
    have hre : ∑ x, hs2 (lam (x - unit _ ρ)) = ∑ x, hs2 (lam x) :=
      Fintype.sum_equiv (Equiv.subRight (unit _ ρ)) _ _ (fun x => rfl)
    rw [← hre, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [hs2_rsmul, ← hs_sq, ← hs_sq]
    have hd : |h (x - unit _ ρ) - h x| ≤ m1 := by
      have := hm1 (x - unit _ ρ)
      rw [sub_add_cancel, abs_sub_comm] at this
      exact this
    have h1 : (h (x - unit _ ρ) - h x) ^ 2 ≤ m1 ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
    have hinv : (cfgX X).val ⟨x, ρ, false⟩ = (cfgX X ρ (x - unit _ ρ))⁻¹ := rfl
    have h2 : hs (Ad ((cfgX X).val ⟨x, ρ, false⟩) (lam (x - unit _ ρ))) ^ 2 ≤ (2 * hs (lam (x - unit _ ρ))) ^ 2 := by
      rw [hinv]
      exact pow_le_pow_left₀ (hs_nonneg _) (H.hs_Ad_bw ρ (x - unit _ ρ) _) 2
    calc (h (x - unit _ ρ) - h x) ^ 2 * hs (Ad ((cfgX X).val ⟨x, ρ, false⟩) (lam (x - unit _ ρ))) ^ 2
        ≤ m1 ^ 2 * (2 * hs (lam (x - unit _ ρ))) ^ 2 := mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
      _ = (2 * m1) ^ 2 * hs (lam (x - unit _ ρ)) ^ 2 := by ring
  calc Real.sqrt _ ≤ Real.sqrt ((2 * m1) ^ 2 * ∑ x, hs2 (lam x)) := Real.sqrt_le_sqrt hle
    _ = 2 * m1 * Real.sqrt (∑ x, hs2 (lam x)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

set_option maxHeartbeats 6400000 in
/-- **`lem:walk-units`(iv), `‖gFD^*_{𝐔,ρ}λ‖₂`**, in the frame, with `|∂_ρh| ≤ m₁` everywhere. -/
theorem L2_FD_bw {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) (h : Site (SequenceAverages.N0 T) → ℝ) (hh1 : ∀ z, |h z| ≤ 1) {m1 : ℝ}
    (ρ : Fin 4) (hm1 : ∀ z, |h (z + unit _ ρ) - h z| ≤ m1)
    {y y' : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq) (hy' : y' ∈ detB T.toDomSeq)
    (g : Site (SequenceAverages.N0 T) → ℝ) {Gg : ℝ} (hGg : 0 ≤ Gg)
    (hgs : ∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y) y → g x = 0) (hgb : ∀ x, |g x| ≤ Gg)
    {lam : Site (SequenceAverages.N0 T) → Mat}
    (hsupp : ∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → lam x' = 0) :
    Real.sqrt (∑ x, hs2 (hmul g (FL T (cfgX X) W ΩD h (Dbw 1 (cfgX X) ρ lam)) x)) ≤
      (T.L : ℝ) ^ (T.toDomSeq).sc y * Real.exp (2 * δ) * (Real.exp (δ * (T.L + 2)) * Real.exp (-(δ * T.dF y y'))) *
        Gg * (4 * Csc T N * ((1 + (T.L : ℝ) ^ 2 * m1 * (T.L : ℝ) ^ (T.toDomSeq).sc y') *
          Real.sqrt (∑ x, hs2 (lam x)))) := by
  have hm10 : 0 ≤ m1 := (abs_nonneg _).trans (hm1 y)
  have hs' : ∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → hmul h lam x' = 0 := fun x' hx' => by
    simp only [hmul, hsupp x' hx', smul_zero]
  set μs : Site (SequenceAverages.N0 T) → Mat := fun z =>
    (((h (z - unit _ ρ) - h z : ℝ)) : ℂ) • Ad ((cfgX X).val ⟨z, ρ, false⟩) (lam (z - unit _ ρ)) with hμs
  have hsplit : hmul h (Dbw 1 (cfgX X) ρ lam) = Dbw 1 (cfgX X) ρ (hmul h lam) - μs := by
    rw [hmul_Dbw]; rfl
  have hw : ∀ x, |g x * h x| ≤ Gg := fun x => by
    rw [abs_mul]; nlinarith [hgb x, hh1 x, abs_nonneg (g x), abs_nonneg (h x)]
  have hws : ∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y) y → g x * h x = 0 := fun x hx => by
    rw [hgs x hx, zero_mul]
  have e : hmul g (FL T (cfgX X) W ΩD h (Dbw 1 (cfgX X) ρ lam)) =
      hmul (fun x => g x * h x) (Gp' T.toDomSeq (cfgX X) W ΩD (Dbw 1 (cfgX X) ρ (hmul h lam))) -
        hmul (fun x => g x * h x) (Gp' T.toDomSeq (cfgX X) W ΩD μs) := by
    funext x
    rw [FL_apply, hsplit, map_sub]
    simp only [hmul, Pi.sub_apply, smul_sub, smul_smul]
    push_cast; ring_nf
  rw [e]
  refine (l2_sub_le T _ _).trans ?_
  have b1 := l2_bw_one H hy hy' ρ (fun x => g x * h x) hGg hws hw hs'
  have hμs0 : ∀ x, x - unit _ ρ ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → μs x = 0 := fun x hx => by
    simp only [hμs, hsupp _ hx, Ad, mul_zero, zero_mul, smul_zero]
  have b2 := l2_shift_neg H hy hy' ρ (fun x => g x * h x) hGg hws hw hμs0
  have b3 := l2_shift_src_neg H h ρ hm1 lam
  have hsrc := l2_hmul_le h hh1 lam
  have hCs0 : (0 : ℝ) ≤ Csc T N := by unfold Csc; positivity
  have hδ0 := H.hδ0
  have hLp : (0 : ℝ) ≤ T.L + 2 := by positivity
  have hE1 : Real.exp (-(δ * T.dF y y')) ≤ Real.exp (δ * (T.L + 2)) * Real.exp (-(δ * T.dF y y')) :=
    le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp (mul_nonneg hδ0.le hLp))
  set A := (T.L : ℝ) ^ (T.toDomSeq).sc y * Real.exp (2 * δ) * (Real.exp (δ * (T.L + 2)) * Real.exp (-(δ * T.dF y y'))) * Gg
  have hA : 0 ≤ A := by positivity
  set nl := Real.sqrt (∑ x, hs2 (lam x))
  have hnl : 0 ≤ nl := Real.sqrt_nonneg _
  have c1 : (T.L : ℝ) ^ (T.toDomSeq).sc y * Real.exp (2 * δ) * Real.exp (-(δ * T.dF y y')) * Gg *
      (2 * Csc T N * Real.sqrt (∑ x, hs2 (hmul h lam x))) ≤ A * (4 * Csc T N * nl) := by
    have hP : 0 ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y * Real.exp (2 * δ) := by positivity
    have s1 : (T.L : ℝ) ^ (T.toDomSeq).sc y * Real.exp (2 * δ) * Real.exp (-(δ * T.dF y y')) * Gg ≤ A := by
      simp only [A]
      gcongr
    have s2 : 2 * Csc T N * Real.sqrt (∑ x, hs2 (hmul h lam x)) ≤ 4 * Csc T N * nl := by
      nlinarith [mul_le_mul_of_nonneg_left hsrc hCs0]
    exact mul_le_mul s1 s2 (by positivity) hA
  have c2 : A * (2 * Csc T N * ((T.L : ℝ) ^ (T.toDomSeq).sc y' * (T.L : ℝ) ^ 2 * Real.sqrt (∑ x, hs2 (μs x)))) ≤
      A * (2 * Csc T N * ((T.L : ℝ) ^ (T.toDomSeq).sc y' * (T.L : ℝ) ^ 2 * (2 * m1 * nl))) := by
    gcongr
  calc _ ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y * Real.exp (2 * δ) * Real.exp (-(δ * T.dF y y')) * Gg *
          (2 * Csc T N * Real.sqrt (∑ x, hs2 (hmul h lam x))) +
        A * (2 * Csc T N * ((T.L : ℝ) ^ (T.toDomSeq).sc y' * (T.L : ℝ) ^ 2 * Real.sqrt (∑ x, hs2 (μs x)))) :=
        add_le_add b1 b2
    _ ≤ A * (4 * Csc T N * nl) +
        A * (2 * Csc T N * ((T.L : ℝ) ^ (T.toDomSeq).sc y' * (T.L : ℝ) ^ 2 * (2 * m1 * nl))) := add_le_add c1 c2
    _ = _ := by simp only [A]; ring

end Frame

end WalkLocal
end CoreLean

end
