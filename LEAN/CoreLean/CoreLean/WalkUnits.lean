/-
`lem:walk-units`(i) of BALABAN_CORE.tex on the fine model, in the frame of a sequence for which the scalar hypotheses
hold (`ScalarHyp`, which `cube_fine_ops` gives for the local sequence of a cube at `e^{i truncD B}`): for `F = hG'h`,
`x ∈ Δ(y)`, `λ` supported in `Δ(y')`, `|λ| ≤ Λ`, the values `D F λ`, `F D λ` (`D` a forward or a backward difference),
and `Δ_𝐔 F λ` at `x`.

* `Dfw_hmul`, `Dbw_hmul`, `hmul_Dfw`, `hmul_Dbw`: the two identities `eq:unit-leibniz` for both differences;
* `values_tilde`: the bound of `G'` for sources supported in `Δ̃(y')`;
* `values_shift`: the bound of `G'` for sources supported in `Δ(y') - v`, `|v|_∞ ≤ 1` (`j(y') = 0`: the block of
  `y(y' - v)`; `j(y') ≥ 1`: `Δ̃(y')`);
* `DF_fw`, `DF_bw`, `FD_fw`, `FD_bw`, `LapF`: the bounds of `lem:walk-units`(i) in the frame.
-/
import CoreLean.WalkFactor

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SFLocal LocalLaplacian InteriorSchauder
  SmallFieldDecay SmallFieldCoercivity SequenceOperators CompressedInverse SFBounds

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Leibniz

variable {n : ℕ} [NeZero n]

/-- `D_{𝐔,ν}(hw) = h^{D}D_{𝐔,ν}w + (∂_νh)w` (the first identity `eq:unit-leibniz`). -/
lemma Dfw_hmul (U : Config N n) (ν : Fin 4) (h : Site n → ℝ) (w : Site n → Mat) (x : Site n) :
    Dfw 1 U ν (hmul h w) x = ((h (x + unit n ν) : ℝ) : ℂ) • Dfw 1 U ν w x +
      (((h (x + unit n ν) - h x : ℝ)) : ℂ) • w x := by
  simp only [Dfw, hmul, inv_one, one_smul, Ad_smul]
  push_cast
  module

/-- `D^*_{𝐔,ν}(hw) = h^{D^*}D^*_{𝐔,ν}w + (∂^*_νh)w`. -/
lemma Dbw_hmul (U : Config N n) (ν : Fin 4) (h : Site n → ℝ) (w : Site n → Mat) (x : Site n) :
    Dbw 1 U ν (hmul h w) x = ((h (x - unit n ν) : ℝ) : ℂ) • Dbw 1 U ν w x +
      (((h (x - unit n ν) - h x : ℝ)) : ℂ) • w x := by
  simp only [Dbw, hmul, inv_one, one_smul, Ad_smul]
  push_cast
  module

/-- `hD_{𝐔,ν}w = D_{𝐔,ν}(hw) - (∂_νh)T_νw` (the second identity `eq:unit-leibniz`). -/
lemma hmul_Dfw (U : Config N n) (ν : Fin 4) (h : Site n → ℝ) (w : Site n → Mat) :
    hmul h (Dfw 1 U ν w) = fun x => Dfw 1 U ν (hmul h w) x -
      (((h (x + unit n ν) - h x : ℝ)) : ℂ) • Ad (U ν x) (w (x + unit n ν)) := by
  funext x
  simp only [Dfw, hmul, inv_one, one_smul, Ad_smul]
  push_cast
  module

/-- `hD^*_{𝐔,ν}w = D^*_{𝐔,ν}(hw) - (∂^*_νh)T^*_νw`. -/
lemma hmul_Dbw (U : Config N n) (ν : Fin 4) (h : Site n → ℝ) (w : Site n → Mat) :
    hmul h (Dbw 1 U ν w) = fun x => Dbw 1 U ν (hmul h w) x -
      (((h (x - unit n ν) - h x : ℝ)) : ℂ) • Ad (U.val ⟨x, ν, false⟩) (w (x - unit n ν)) := by
  funext x
  simp only [Dbw, hmul, inv_one, one_smul, Ad_smul]
  push_cast
  module

lemma hs_hmul_le (h : Site n → ℝ) (hh1 : ∀ z, |h z| ≤ 1) (w : Site n → Mat) (z : Site n) :
    hs (hmul h w z) ≤ hs (w z) := by
  simp only [hmul]
  rw [RegularAverages.hs_smul, Complex.norm_real, Real.norm_eq_abs]
  have := hs_nonneg (w z)
  nlinarith [hh1 z, abs_nonneg (h z)]

lemma hs_real_smul_le (c m : ℝ) (hc : |c| ≤ m) (Z : Mat) {B : ℝ} (hZ : hs Z ≤ B) :
    hs (((c : ℝ) : ℂ) • Z) ≤ m * B := by
  rw [RegularAverages.hs_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul hc hZ (hs_nonneg _) ((abs_nonneg _).trans hc)

end Leibniz

variable [NeZero N]

section Frame

variable {T : SeqDom} {X : Fin 4 → Site (SequenceAverages.N0 T) → Mat} {α₁ : ℝ}
  {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {η : ℝ}
  {ΩD : Set (Site (SequenceAverages.N0 T))} {δ : ℝ}

set_option maxHeartbeats 3200000 in
/-- **The bound of `G'` for sources supported in `Δ̃(y')`.** -/
theorem values_tilde (H : ScalarHyp T X α₁ W η ΩD δ) {y y' x : Site (SequenceAverages.N0 T)}
    (hy : y ∈ detB T.toDomSeq) (hy' : y' ∈ detB T.toDomSeq) (hx : x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y)
    {lam : Site (SequenceAverages.N0 T) → Mat} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hsupp : ∀ x', (T.L : ℝ) ^ (T.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → lam x' = 0) (hbd : ∀ x', hs (lam x') ≤ Λ) :
    hs (Gp' T.toDomSeq (cfgX X) W ΩD lam x) ≤
      Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * δ * T.dF y y')) *
        ((T.L : ℝ) ^ (2 * (T.toDomSeq).sc y) * Λ) := by
  have Hb := H.sfbHyp hy' (g := 0) hΛ le_rfl hsupp (fun μ x' _ => rfl) hbd (fun μ x' => by simp [hs, hs2, ntr])
  have h := Hb.values hy hx
  rw [map_zero, add_zero] at h
  simp only [nsq_one, mul_zero, add_zero] at h
  exact h

set_option maxHeartbeats 3200000 in
/-- **The bound of `G'` for sources supported in `Δ(y') - v`**, `|v|_∞ ≤ 1`, `d(y' - v, y') ≤ L`:
`|(G'λ)(x)| ≤ e^{(7/8)δ(L+2)}C_va_j²e^{-(7/8)δd(y, y')}Λ`. -/
theorem values_shift (H : ScalarHyp T X α₁ W η ΩD δ) {y y' x : Site (SequenceAverages.N0 T)}
    (hy : y ∈ detB T.toDomSeq) (hy' : y' ∈ detB T.toDomSeq) (hx : x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y)
    {v : Site (SequenceAverages.N0 T)} (hv1 : ∀ z, dinf z (z + v) ≤ 1) (hv2 : T.dF (y' - v) y' ≤ T.L)
    {lam : Site (SequenceAverages.N0 T) → Mat} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hsupp : ∀ x', x' + v ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → lam x' = 0) (hbd : ∀ x', hs (lam x') ≤ Λ) :
    hs (Gp' T.toDomSeq (cfgX X) W ΩD lam x) ≤
      Real.exp (7 / 8 * δ * (T.L + 2)) * Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) *
        Real.exp (-(7 / 8 * δ * T.dF y y')) * ((T.L : ℝ) ^ (2 * (T.toDomSeq).sc y) * Λ) := by
  have hC := H.Cv_nonneg
  have hE1 : 1 ≤ Real.exp (7 / 8 * δ * (T.L + 2)) := by
    have := H.hδ0; have : (0 : ℝ) ≤ T.L := by positivity
    exact Real.one_le_exp (by positivity)
  have hR0 : 0 ≤ Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * δ * T.dF y y')) *
      ((T.L : ℝ) ^ (2 * (T.toDomSeq).sc y) * Λ) :=
    mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) (by positivity)
  have hnz : ∀ x', lam x' ≠ 0 → x' + v ∈ Blk T.toDomSeq ((T.toDomSeq).sc y') y' := fun x' hne => by
    by_contra hm; exact hne (hsupp x' hm)
  rcases Nat.eq_zero_or_pos ((T.toDomSeq).sc y') with h0 | hpos
  · -- `j(y') = 0`: the source lives at `y' - v`
    set y'' := bc T.toDomSeq (y' - v)
    have hsupp'' : ∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc y'') y'' → lam x' = 0 := by
      intro x' hx'
      by_contra hne
      have hm := hnz x' hne
      have hd0 : dinf (x' + v) y' = 0 := by
        have := SFBounds.dinf_le_half T hm; rw [h0] at this; simpa [half] using this
      have hxe : x' = y' - v := by rw [← SFBounds.eq_of_dinf_zero T hd0, add_sub_cancel_right]
      exact hx' (hxe ▸ SFBounds.mem_blk_bc T (y' - v))
    have h := H.values hy (SFBounds.bc_mem_detB T _) hx hΛ hsupp'' hbd
    have hd : T.dF y y' ≤ T.dF y y'' + (T.L + 2) := by
      have e1 : T.dF y'' (y' - v) ≤ 2 := by rw [T.dF_comm]; exact SFBounds.dF_bc_le T _
      have t1 := T.dF_triangle y y'' y'
      have t2 := T.dF_triangle y'' (y' - v) y'
      linarith
    have hE : Real.exp (-(7 / 8 * δ * T.dF y y'')) ≤
        Real.exp (7 / 8 * δ * (T.L + 2)) * Real.exp (-(7 / 8 * δ * T.dF y y')) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := H.hδ0
      nlinarith
    refine h.trans ?_
    calc Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * δ * T.dF y y'')) *
          ((T.L : ℝ) ^ (2 * (T.toDomSeq).sc y) * Λ)
        ≤ Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) *
          (Real.exp (7 / 8 * δ * (T.L + 2)) * Real.exp (-(7 / 8 * δ * T.dF y y'))) *
          ((T.L : ℝ) ^ (2 * (T.toDomSeq).sc y) * Λ) := by gcongr
      _ = _ := by ring
  · -- `j(y') ≥ 1`: the source is supported in `Δ̃(y')`
    have hsupp' : ∀ x', (T.L : ℝ) ^ (T.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → lam x' = 0 := by
      intro x' hle
      by_contra hne
      have hm := hnz x' hne
      have h1 := SFBounds.dinf_le_half T hm
      have h2 := hv1 x'
      have h3 := dinf_triangle x' (x' + v) y'
      have hh := two_half_add_one T.L_odd ((T.toDomSeq).sc y')
      have hL3 : 3 ≤ T.L ^ (T.toDomSeq).sc y' :=
        (T.three_le_L).trans (by simpa using Nat.pow_le_pow_right T.Lpos hpos)
      have hlt : dinf x' y' < T.L ^ (T.toDomSeq).sc y' := by omega
      exact absurd hle (not_le.2 (by exact_mod_cast hlt))
    exact (values_tilde H hy hy' hx hΛ hsupp' hbd).trans (by nlinarith)

set_option maxHeartbeats 3200000 in
/-- The support and the bound of `hλ`. -/
lemma hmul_supp_bd (h : Site (SequenceAverages.N0 T) → ℝ) (hh1 : ∀ z, |h z| ≤ 1) {y' : Site (SequenceAverages.N0 T)}
    {lam : Site (SequenceAverages.N0 T) → Mat} {Λ : ℝ}
    (hsupp : ∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → lam x' = 0) (hbd : ∀ x', hs (lam x') ≤ Λ) :
    (∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → hmul h lam x' = 0) ∧ ∀ x', hs (hmul h lam x') ≤ Λ :=
  ⟨fun x' hx' => by simp only [hmul, hsupp x' hx', smul_zero], fun x' => (hs_hmul_le h hh1 lam x').trans (hbd x')⟩

set_option maxHeartbeats 3200000 in
/-- **`lem:walk-units`(i), `D_{𝐔,ν}Fλ`**: `|(D_{𝐔,ν}hG'(hλ))(x)| ≤ C_ga_je^{-(7/8)δd}Λ + m₁C_va_j²e^{-(7/8)δd}Λ`. -/
theorem DF_fw (H : ScalarHyp T X α₁ W η ΩD δ) (h : Site (SequenceAverages.N0 T) → ℝ) (hh1 : ∀ z, |h z| ≤ 1)
    {m1 : ℝ} {y y' x : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq) (hy' : y' ∈ detB T.toDomSeq)
    (hx : x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y) (ν : Fin 4) (hm1 : |h (x + unit _ ν) - h x| ≤ m1)
    {lam : Site (SequenceAverages.N0 T) → Mat} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hsupp : ∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → lam x' = 0) (hbd : ∀ x', hs (lam x') ≤ Λ) :
    hs (Dfw 1 (cfgX X) ν (hmul h (Gp' T.toDomSeq (cfgX X) W ΩD (hmul h lam))) x) ≤
      Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ * Real.exp (-(7 / 8 * δ * T.dF y y')) *
          ((T.L : ℝ) ^ (T.toDomSeq).sc y * Λ) +
        m1 * (Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * δ * T.dF y y')) *
          ((T.L : ℝ) ^ (2 * (T.toDomSeq).sc y) * Λ)) := by
  obtain ⟨hs', hb'⟩ := hmul_supp_bd h hh1 hsupp hbd
  have hg := H.gradient hy hy' hx hΛ hs' hb' ν
  have hv := H.values hy hy' hx hΛ hs' hb'
  rw [Dfw_hmul]
  refine (hs_add_le _ _).trans ?_
  have h1 := hs_real_smul_le _ 1 (hh1 _) _ hg
  have h2 := hs_real_smul_le _ m1 hm1 _ hv
  linarith

set_option maxHeartbeats 3200000 in
/-- **`lem:walk-units`(i), `D^*_{𝐔,ν}Fλ`.** -/
theorem DF_bw (H : ScalarHyp T X α₁ W η ΩD δ) (h : Site (SequenceAverages.N0 T) → ℝ) (hh1 : ∀ z, |h z| ≤ 1)
    {m1 : ℝ} {y y' x : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq) (hy' : y' ∈ detB T.toDomSeq)
    (hx : x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y) (ν : Fin 4) (hm1 : |h (x - unit _ ν) - h x| ≤ m1)
    {lam : Site (SequenceAverages.N0 T) → Mat} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hsupp : ∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → lam x' = 0) (hbd : ∀ x', hs (lam x') ≤ Λ) :
    hs (Dbw 1 (cfgX X) ν (hmul h (Gp' T.toDomSeq (cfgX X) W ΩD (hmul h lam))) x) ≤
      2 * T.L * Real.exp (7 / 8 * δ * (T.L + 4)) * Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ *
          Real.exp (-(7 / 8 * δ * T.dF y y')) * ((T.L : ℝ) ^ (T.toDomSeq).sc y * Λ) +
        m1 * (Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * δ * T.dF y y')) *
          ((T.L : ℝ) ^ (2 * (T.toDomSeq).sc y) * Λ)) := by
  obtain ⟨hs', hb'⟩ := hmul_supp_bd h hh1 hsupp hbd
  have hg := H.Dbw_gradient hy hy' hx hΛ hs' hb' ν
  have hv := H.values hy hy' hx hΛ hs' hb'
  rw [Dbw_hmul]
  refine (hs_add_le _ _).trans ?_
  have h1 := hs_real_smul_le _ 1 (hh1 _) _ hg
  have h2 := hs_real_smul_le _ m1 hm1 _ hv
  linarith

set_option maxHeartbeats 3200000 in
/-- `Σ_μ D_{𝐔,μ}(e_ν w)_μ = D_{𝐔,ν}w`. -/
lemma sum_Dfw_single (U : Config N (SequenceAverages.N0 T)) (ν : Fin 4) (w : Site (SequenceAverages.N0 T) → Mat) :
    (fun z => ∑ μ, Dfw 1 U μ (Pi.single (M := fun _ : Fin 4 => Site (SequenceAverages.N0 T) → Mat) ν w μ) z) =
      fun z => Dfw 1 U ν w z := by
  funext z
  rw [Finset.sum_eq_single ν (fun μ _ hμ => by
      rw [Pi.single_eq_of_ne hμ]; simp [Dfw, Ad])
    (fun h => absurd (Finset.mem_univ ν) h), Pi.single_eq_same]

set_option maxHeartbeats 3200000 in
/-- `D^*_𝐔(e_νw) = D^*_{𝐔,ν}w`. -/
lemma Ds1L_single (U : Config N (SequenceAverages.N0 T)) (ν : Fin 4) (w : Site (SequenceAverages.N0 T) → Mat) :
    Ds1L a1 U (Pi.single (M := fun _ : Fin 4 => Site (SequenceAverages.N0 T) → Mat) ν w) = Dbw 1 U ν w := by
  funext z
  simp only [Ds1L_apply, Ds1, a1, Complex.ofReal_one]
  rw [Finset.sum_eq_single ν (fun μ _ hμ => by
      rw [Pi.single_eq_of_ne hμ]; simp [Dbw, Ad])
    (fun h => absurd (Finset.mem_univ ν) h), Pi.single_eq_same]

lemma single_supp_bd {y' : Site (SequenceAverages.N0 T)} (ν : Fin 4) {w : Site (SequenceAverages.N0 T) → Mat} {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (hsupp : ∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → w x' = 0)
    (hbd : ∀ x', hs (w x') ≤ Λ) :
    (∀ μ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' →
      Pi.single (M := fun _ : Fin 4 => Site (SequenceAverages.N0 T) → Mat) ν w μ x' = 0) ∧
    ∀ μ x', hs (Pi.single (M := fun _ : Fin 4 => Site (SequenceAverages.N0 T) → Mat) ν w μ x') ≤ Λ := by
  refine ⟨fun μ x' hx' => ?_, fun μ x' => ?_⟩
  · rcases eq_or_ne μ ν with rfl | hne
    · rw [Pi.single_eq_same]; exact hsupp x' hx'
    · rw [Pi.single_eq_of_ne hne]; rfl
  · rcases eq_or_ne μ ν with rfl | hne
    · rw [Pi.single_eq_same]; exact hbd x'
    · rw [Pi.single_eq_of_ne hne]; simp only [Pi.zero_apply, RegularAverages.hs_zero']; exact hΛ

set_option maxHeartbeats 3200000 in
/-- **`lem:walk-units`(i), `FD_{𝐔,ν}λ`**: with `|∂_νh| ≤ m₁` everywhere,
`|(hG'(hD_{𝐔,ν}λ))(x)| ≤ 8e^{(7/8)δ(L+2)}C_va_je^{-(7/8)δd}Λ + e^{(7/8)δ(L+2)}C_va_j²e^{-(7/8)δd}2m₁Λ`. -/
theorem FD_fw (H : ScalarHyp T X α₁ W η ΩD δ) (h : Site (SequenceAverages.N0 T) → ℝ) (hh1 : ∀ z, |h z| ≤ 1)
    {m1 : ℝ} {y y' x : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq) (hy' : y' ∈ detB T.toDomSeq)
    (hx : x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y) (ν : Fin 4) (hm1 : ∀ z, |h (z + unit _ ν) - h z| ≤ m1)
    {lam : Site (SequenceAverages.N0 T) → Mat} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hsupp : ∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → lam x' = 0) (hbd : ∀ x', hs (lam x') ≤ Λ) :
    hs (hmul h (Gp' T.toDomSeq (cfgX X) W ΩD (hmul h (Dfw 1 (cfgX X) ν lam))) x) ≤
      8 * Real.exp (7 / 8 * δ * (T.L + 2)) * Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) *
          Real.exp (-(7 / 8 * δ * T.dF y y')) * ((T.L : ℝ) ^ (T.toDomSeq).sc y * Λ) +
        Real.exp (7 / 8 * δ * (T.L + 2)) * Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) *
          Real.exp (-(7 / 8 * δ * T.dF y y')) * ((T.L : ℝ) ^ (2 * (T.toDomSeq).sc y) * (m1 * (2 * Λ))) := by
  have hRM1 : 1 ≤ T.R * T.L ^ T.mM := by have := Nat.one_le_pow T.mM T.L T.Lpos; nlinarith [T.one_le_R]
  have hm10 : 0 ≤ m1 := (abs_nonneg _).trans (hm1 x)
  obtain ⟨hs', hb'⟩ := hmul_supp_bd h hh1 hsupp hbd
  obtain ⟨hsf, hbf⟩ := single_supp_bd ν hΛ hs' hb'
  set μs : Site (SequenceAverages.N0 T) → Mat := fun z =>
    (((h (z + unit _ ν) - h z : ℝ)) : ℂ) • Ad (cfgX X ν z) (lam (z + unit _ ν)) with hμs
  have hsplit : hmul h (Dfw 1 (cfgX X) ν lam) =
      (fun z => ∑ μ, Dfw 1 (cfgX X) μ
        (Pi.single (M := fun _ : Fin 4 => Site (SequenceAverages.N0 T) → Mat) ν (hmul h lam) μ) z) - μs := by
    rw [sum_Dfw_single, hmul_Dfw]; rfl
  have hA := H.Gp_grad_values hy hy' hx hΛ hsf hbf
  have hB : hs (Gp' T.toDomSeq (cfgX X) W ΩD μs x) ≤
      Real.exp (7 / 8 * δ * (T.L + 2)) * Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) *
        Real.exp (-(7 / 8 * δ * T.dF y y')) * ((T.L : ℝ) ^ (2 * (T.toDomSeq).sc y) * (m1 * (2 * Λ))) := by
    refine values_shift H hy hy' hx (v := unit _ ν) (fun z => by rw [dinf_comm]; exact SFBounds.dinf_add_unit' T z ν)
      ?_ (by positivity) (fun x' hx' => ?_) (fun x' => ?_)
    · have := (SFBounds.dF_unit_le T hRM1 y' ν).2
      rw [T.dF_comm] at this; exact this
    · simp only [hμs, hsupp _ hx', Ad, mul_zero, zero_mul, smul_zero]
    · refine hs_real_smul_le _ m1 (hm1 x') _ ?_
      exact (H.hs_Ad_fw ν x' _).trans (by linarith [hbd (x' + unit _ ν)])
  rw [hsplit, map_sub]
  refine (hs_hmul_le h hh1 _ x).trans ?_
  rw [Pi.sub_apply]
  exact (RegularAverages.hs_sub_le' _ _).trans (add_le_add hA hB)

set_option maxHeartbeats 3200000 in
/-- **`lem:walk-units`(i), `FD^*_{𝐔,ν}λ`**: with `|∂^*_νh| ≤ m₁` everywhere. -/
theorem FD_bw (H : ScalarHyp T X α₁ W η ΩD δ) (h : Site (SequenceAverages.N0 T) → ℝ) (hh1 : ∀ z, |h z| ≤ 1)
    {m1 : ℝ} {y y' x : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq) (hy' : y' ∈ detB T.toDomSeq)
    (hx : x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y) (ν : Fin 4) (hm1 : ∀ z, |h (z - unit _ ν) - h z| ≤ m1)
    {lam : Site (SequenceAverages.N0 T) → Mat} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hsupp : ∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → lam x' = 0) (hbd : ∀ x', hs (lam x') ≤ Λ) :
    hs (hmul h (Gp' T.toDomSeq (cfgX X) W ΩD (hmul h (Dbw 1 (cfgX X) ν lam))) x) ≤
      Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * δ * T.dF y y')) *
          ((T.L : ℝ) ^ (T.toDomSeq).sc y * Λ) +
        Real.exp (7 / 8 * δ * (T.L + 2)) * Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) *
          Real.exp (-(7 / 8 * δ * T.dF y y')) * ((T.L : ℝ) ^ (2 * (T.toDomSeq).sc y) * (m1 * (2 * Λ))) := by
  have hRM1 : 1 ≤ T.R * T.L ^ T.mM := by have := Nat.one_le_pow T.mM T.L T.Lpos; nlinarith [T.one_le_R]
  have hm10 : 0 ≤ m1 := (abs_nonneg _).trans (hm1 x)
  obtain ⟨hs', hb'⟩ := hmul_supp_bd h hh1 hsupp hbd
  obtain ⟨hsf, hbf⟩ := single_supp_bd ν hΛ hs' hb'
  set μs : Site (SequenceAverages.N0 T) → Mat := fun z =>
    (((h (z - unit _ ν) - h z : ℝ)) : ℂ) • Ad ((cfgX X).val ⟨z, ν, false⟩) (lam (z - unit _ ν)) with hμs
  have hsplit : hmul h (Dbw 1 (cfgX X) ν lam) =
      Ds1L a1 (cfgX X) (Pi.single (M := fun _ : Fin 4 => Site (SequenceAverages.N0 T) → Mat) ν (hmul h lam)) - μs := by
    rw [Ds1L_single, hmul_Dbw]; rfl
  have hA := H.Dstar_values hy hy' hx hΛ hsf hbf
  have hB : hs (Gp' T.toDomSeq (cfgX X) W ΩD μs x) ≤
      Real.exp (7 / 8 * δ * (T.L + 2)) * Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) *
        Real.exp (-(7 / 8 * δ * T.dF y y')) * ((T.L : ℝ) ^ (2 * (T.toDomSeq).sc y) * (m1 * (2 * Λ))) := by
    refine values_shift H hy hy' hx (v := -unit _ ν) (fun z => ?_) ?_ (by positivity) (fun x' hx' => ?_)
      (fun x' => ?_)
    · have := SFBounds.dinf_add_unit' T (z + -unit _ ν) ν
      rwa [neg_add_cancel_right] at this
    · have := (SFBounds.dF_unit_le T hRM1 y' ν).1
      rw [T.dF_comm, sub_neg_eq_add] at *; exact this
    · rw [← sub_eq_add_neg] at hx'
      simp only [hμs, hsupp _ hx', Ad, mul_zero, zero_mul, smul_zero]
    · refine hs_real_smul_le _ m1 (hm1 x') _ ?_
      have hinv : (cfgX X).val ⟨x', ν, false⟩ = (cfgX X ν (x' - unit _ ν))⁻¹ := rfl
      rw [hinv]
      exact (H.hs_Ad_bw ν (x' - unit _ ν) _).trans (by linarith [hbd (x' - unit _ ν)])
  rw [hsplit, map_sub]
  refine (hs_hmul_le h hh1 _ x).trans ?_
  rw [Pi.sub_apply]
  exact (RegularAverages.hs_sub_le' _ _).trans (add_le_add hA hB)

set_option maxHeartbeats 3200000 in
/-- **`lem:walk-units`(i), `Δ_𝐔Fλ`** at a site of the Dirichlet domain, from `Lap_comm`. -/
theorem LapF {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) (h : Site (SequenceAverages.N0 T) → ℝ) (hh1 : ∀ z, |h z| ≤ 1)
    {m1 m2 : ℝ} {y y' x : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq) (hy' : y' ∈ detB T.toDomSeq)
    (hx : x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y) (hxD : x ∈ ΩD)
    (hm1 : ∀ μ, |h (x + unit _ μ) - h x| ≤ m1 ∧ |h (x - unit _ μ) - h x| ≤ m1)
    (hm2 : ∀ μ, |h (x + unit _ μ) + h (x - unit _ μ) - 2 * h x| ≤ m2)
    {lam : Site (SequenceAverages.N0 T) → Mat} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hsupp : ∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → lam x' = 0) (hbd : ∀ x', hs (lam x') ≤ Λ) :
    hs (Lap 1 (cfgX X) (hmul h (Gp' T.toDomSeq (cfgX X) W ΩD (hmul h lam))) x) ≤
      CDel T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * δ * T.dF y y')) * Λ +
        4 * (m1 * (Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ * Real.exp (-(7 / 8 * δ * T.dF y y')) *
            ((T.L : ℝ) ^ (T.toDomSeq).sc y * Λ)) +
          m1 * (2 * T.L * Real.exp (7 / 8 * δ * (T.L + 4)) * Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ *
            Real.exp (-(7 / 8 * δ * T.dF y y')) * ((T.L : ℝ) ^ (T.toDomSeq).sc y * Λ)) +
          m2 * (Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * δ * T.dF y y')) *
            ((T.L : ℝ) ^ (2 * (T.toDomSeq).sc y) * Λ))) := by
  obtain ⟨hs', hb'⟩ := hmul_supp_bd h hh1 hsupp hbd
  set v := Gp' T.toDomSeq (cfgX X) W ΩD (hmul h lam)
  have hl := H.lap hy hy' hx hxD hΛ hs' hb'
  have hg := fun μ => H.gradient hy hy' hx hΛ hs' hb' μ
  have hgb := fun μ => H.Dbw_gradient hy hy' hx hΛ hs' hb' μ
  have hv := H.values hy hy' hx hΛ hs' hb'
  have hc := Lap_comm (cfgX X) h v x
  have e : Lap 1 (cfgX X) (hmul h v) x = ((h x : ℝ) : ℂ) • Lap 1 (cfgX X) v x -
      ∑ μ, ((((h (x + unit _ μ) - h x : ℝ)) : ℂ) • Dfw 1 (cfgX X) μ v x +
        (((h (x - unit _ μ) - h x : ℝ)) : ℂ) • Dbw 1 (cfgX X) μ v x +
        (((h (x + unit _ μ) + h (x - unit _ μ) - 2 * h x : ℝ)) : ℂ) • v x) := by
    rw [← hc]; abel
  rw [e]
  refine (RegularAverages.hs_sub_le' _ _).trans (add_le_add ?_ ?_)
  · have := hs_real_smul_le _ 1 (hh1 x) _ hl
    linarith
  · refine (hs_sum_le _ _).trans ?_
    rw [show (4 : ℝ) * _ = ∑ _μ : Fin 4, _ by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring]
    refine Finset.sum_le_sum fun μ _ => ?_
    refine (hs_add_le _ _).trans (add_le_add ((hs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · exact hs_real_smul_le _ m1 (hm1 μ).1 _ (hg μ)
    · exact hs_real_smul_le _ m1 (hm1 μ).2 _ (hgb μ)
    · exact hs_real_smul_le _ m2 (hm2 μ) _ hv

end Frame

end WalkLocal
end CoreLean

end
