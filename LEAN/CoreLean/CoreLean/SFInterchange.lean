/-
The interchange of the differences in the bounds (iv) of `thm:small-field` (the remark after `thm:propagators`, and
`eq:sf-interchange` of `prop:sf-bounds`), for `G'` in the fine model and at the concrete operators on the torus.

* `Dfw_eq_Dbw`: `D_{𝐔,μ}h = D^*_{𝐔,μ}h'` with `h'(z) = -Ad_{𝐔(z, z + e_μ)}h(z + e_μ)`;
* `Dbw_eq_Dfw`: `(D^*_{𝐔,μ}v)(x) = -Ad_{𝐔(x, x - e_μ)}(D_{𝐔,μ}v)(x - e_μ)`;
* `ScalarHyp.Dstar_values_tilde`: the bound of `G'D^*_𝐔` for sources supported in `Δ̃(y')`;
* `ScalarHyp.Dbw_gradient` (`∇^*G'`) and `ScalarHyp.Gp_grad_values` (`G'∇`), with the constants multiplied by
  `2Le^{(7/8)δ(L+4)}` and `8e^{(7/8)δ(L+2)}`.

At the scale `j' = 0` the block `Δ(y')` is the single site `y'` and `Δ̃(y') = Δ(y')`, so the source `h'` of a source
`h` supported in `Δ(y')`, which lives at `y' - e_μ`, is not supported in `Δ̃(y')` as `eq:sf-interchange` asserts;
it is supported in the block of `y(y' - e_μ)`, at a weighted distance of at most `L + 2` from `y'`, and the bound is
applied there.
-/
module

public import CoreLean.SFVecBridge
public import CoreLean.SFResolvent

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

section Interchange

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SFLocal LocalLaplacian InteriorSchauder
  SmallFieldDecay SmallFieldCoercivity SequenceOperators CompressedInverse

variable (S : SeqDom) {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
set_option hygiene false in
local notation "NF" => SequenceAverages.N0 S
set_option quotPrecheck false in
set_option hygiene false in
local notation "jj" => (S.toDomSeq).sc

/-- `D_{𝐔,μ}h = D^*_{𝐔,μ}h'` with `h'(z) = -Ad_{𝐔(z, z + e_μ)}h(z + e_μ)` (`eq:sf-interchange`, spacing `1`). -/
lemma Dfw_eq_Dbw (U : Config N NF) (μ : Fin 4) (h : Site NF → Mat) :
    Dfw 1 U μ h = Dbw 1 U μ (fun z => -Ad (U μ z) (h (z + unit _ μ))) := by
  funext x
  have hv : U.val ⟨x, μ, false⟩ = (U μ (x - unit _ μ))⁻¹ := rfl
  simp only [Dbw, Dfw, hv, inv_one, one_smul, sub_add_cancel, Ad_neg, Ad_inv_Ad]
  abel

/-- `(D^*_{𝐔,μ}v)(x) = -Ad_{𝐔(x, x - e_μ)}(D_{𝐔,μ}v)(x - e_μ)` (`eq:sf-interchange`, spacing `1`). -/
lemma Dbw_eq_Dfw (U : Config N NF) (μ : Fin 4) (v : Site NF → Mat) (x : Site NF) :
    Dbw 1 U μ v x = -Ad (U μ (x - unit _ μ))⁻¹ (Dfw 1 U μ v (x - unit _ μ)) := by
  have hv : U.val ⟨x, μ, false⟩ = (U μ (x - unit _ μ))⁻¹ := rfl
  simp only [Dbw, Dfw, hv, inv_one, one_smul, sub_add_cancel, Ad_sub, Ad_inv_Ad]
  abel

/-- A site of the block of `y` is at the `ℓ^∞`-distance at most `h_{j(y)} = (L^{j(y)} - 1)/2` from `y`. -/
lemma dinf_le_half {y x : Site NF} (hx : x ∈ Blk S.toDomSeq (jj y) y) : dinf x y ≤ half S.L (jj y) :=
  Finset.sup_le fun ν _ => by
    have := cd_le_of_mem (S := S.toDomSeq) hx ν; simpa only [toDomSeq_L] using this

/-- `|x + e_μ - x|_∞ ≤ 1`. -/
lemma dinf_add_unit' (x : Site NF) (μ : Fin 4) : dinf (x + unit _ μ) x ≤ 1 := by
  unfold dinf
  refine Finset.sup_le fun κ _ => ?_
  rw [Pi.add_apply, add_sub_cancel_left]
  simp only [unit, Pi.single_apply]
  split_ifs
  · simpa using cd_intCast_le (N := NF) (1 : ℤ)
  · simp [cd_zero]

/-- A site at the `ℓ^∞`-distance `0` is the same site. -/
lemma eq_of_dinf_zero {x y : Site NF} (h : dinf x y = 0) : x = y := by
  funext ν
  have h1 := cd_le_dinf x y ν
  exact sub_eq_zero.1 (cd_eq_zero (by omega))

namespace ScalarHyp

variable {S} {X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {α₁ : ℝ}
  {W : Site (SequenceAverages.N0 S) → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {η : ℝ}
  {ΩD : Set (Site (SequenceAverages.N0 S))} {δ : ℝ}
  (H : ScalarHyp S X α₁ W η ΩD δ)
include H

/-- `‖X_μ(x)‖ ≤ 1/32` under `ScalarHyp`. -/
lemma normX_le (μ : Fin 4) (x : Site NF) : ‖X μ x‖ ≤ 1 / 32 := by
  set i := min (jj x) (jj (x + unit _ μ))
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast (show 1 ≤ S.L by have := S.three_le_L; omega)
  have hx : S.ef x ∈ S.Ω i := (S.toDomSeq).Ω_anti (min_le_left _ _) (S.ef_mem_sc x)
  have hx' : S.ef (x + unit _ μ) ∈ S.Ω i := (S.toDomSeq).Ω_anti (min_le_right _ _) (S.ef_mem_sc _)
  have hb := H.hX.hA i x μ hx hx'
  have hpow : ((S.L : ℝ) ^ i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL1)
  have h1 := H.hα32
  have h0 := H.hα0
  exact hb.trans (by nlinarith)

/-- `|Ad_{𝐔(x, x + e_μ)}Z| ≤ 2|Z|`. -/
lemma hs_Ad_fw (μ : Fin 4) (x : Site NF) (Z : Mat) : hs (Ad (cfgX X μ x) Z) ≤ 2 * hs Z := by
  have h : hs (Ad (cfgX X μ x) Z - Z) ≤ 6 * ‖X μ x‖ * hs Z := hs_Ad_exp_sub_le (H.normX_le μ x) Z
  have h2 := hs_add_le (Ad (cfgX X μ x) Z - Z) Z
  rw [sub_add_cancel] at h2
  have hX := H.normX_le μ x
  have hZ := hs_nonneg Z
  have : ‖X μ x‖ * hs Z ≤ 1 / 32 * hs Z := mul_le_mul_of_nonneg_right hX hZ
  linarith

/-- `|Ad_{𝐔(x + e_μ, x)}Z| ≤ 2|Z|`. -/
lemma hs_Ad_bw (μ : Fin 4) (x : Site NF) (Z : Mat) : hs (Ad (cfgX X μ x)⁻¹ Z) ≤ 2 * hs Z :=
  hs_Ad_inv_le (H.normX_le μ x) Z

/-- **The bound of `G'D^*_𝐔` for sources supported in `Δ̃(y')`**: `|(G'D^*_𝐔λ)(x)| ≤ C_va_je^{-(7/8)δd(y, y')}Λ`. -/
theorem Dstar_values_tilde [NeZero N] {y y' x : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
    (hx : x ∈ Blk S.toDomSeq (jj y) y) {lam : Fin 4 → Site NF → Mat} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hsupp : ∀ μ x', (S.L : ℝ) ^ jj y' ≤ (dinf x' y' : ℝ) → lam μ x' = 0) (hbd : ∀ μ x', hs (lam μ x') ≤ Λ) :
    hs (Gp' S.toDomSeq (cfgX X) W ΩD (Ds1L a1 (cfgX X) lam) x) ≤
      Cv S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * δ * S.dF y y')) * ((S.L : ℝ) ^ jj y * Λ) := by
  have Hb := H.sfbHyp hy' (f := 0) le_rfl hΛ (fun x' _ => rfl) hsupp (fun x' => by simp [hs, hs2, ntr]) hbd
  have h := Hb.values hy hx
  rw [zero_add] at h
  simp only [nsq_one, mul_zero, zero_add] at h
  exact h

/-- **`thm:small-field`(iv), `∇^*G'` in the place of `∇G'`**: `|(D^*_{𝐔,ν}G'λ)(x)| ≤
2Le^{(7/8)δ(L+4)}C_ga_je^{-(7/8)δd(y, y')}Λ` for `λ` supported in `Δ(y')`, `|λ| ≤ Λ`, `x ∈ Δ(y)`
(`Dbw_eq_Dfw`, the bound `gradient` at `x - e_ν` in the block of `y(x - e_ν)`). -/
theorem Dbw_gradient [NeZero N] {y y' x : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
    (hx : x ∈ Blk S.toDomSeq (jj y) y) {lam : Site NF → Mat} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hsupp : ∀ x', x' ∉ Blk S.toDomSeq (jj y') y' → lam x' = 0) (hbd : ∀ x', hs (lam x') ≤ Λ) (ν : Fin 4) :
    hs (Dbw 1 (cfgX X) ν (Gp' S.toDomSeq (cfgX X) W ΩD lam) x) ≤
      2 * S.L * Real.exp (7 / 8 * δ * (S.L + 4)) * Cg S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ *
        Real.exp (-(7 / 8 * δ * S.dF y y')) * ((S.L : ℝ) ^ jj y * Λ) := by
  have hRM1 : 1 ≤ S.R * S.L ^ S.mM := by have := Nat.one_le_pow S.mM S.L S.Lpos; nlinarith [S.one_le_R]
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast (show 1 ≤ S.L by have := S.three_le_L; omega)
  set x₁ := x - unit _ ν with hx₁
  set y₁ := bc S.toDomSeq x₁
  have hg := H.gradient (bc_mem_detB S x₁) hy' (mem_blk_bc S x₁) hΛ hsupp hbd ν
  have hA := H.Cg_nn'
  -- the scale of `y₁` is at most `j(y) + 1`
  have hsc : jj y₁ ≤ jj y + 1 := by
    rw [sc_bc, ← (sc_mem_blk (S := S.toDomSeq) hy hx).1]
    have := (S.sc_sub_le hRM1 x₁ ν).1
    rwa [hx₁, sub_add_cancel] at this
  have hP : (S.L : ℝ) ^ jj y₁ ≤ S.L * (S.L : ℝ) ^ jj y := by
    calc (S.L : ℝ) ^ jj y₁ ≤ (S.L : ℝ) ^ (jj y + 1) := pow_le_pow_right₀ hL1 hsc
      _ = S.L * (S.L : ℝ) ^ jj y := by rw [pow_succ]; ring
  -- `d(y, y') ≤ d(y₁, y') + L + 4`
  have hd : S.dF y y' ≤ S.dF y₁ y' + (S.L + 4) := by
    have e1 : S.dF y x ≤ 2 := by
      rw [S.dF_comm, ← (sc_mem_blk (S := S.toDomSeq) hy hx).2]; exact dF_bc_le S x
    have e2 : S.dF x x₁ ≤ S.L := (dF_unit_le S hRM1 x ν).2
    have e3 : S.dF x₁ y₁ ≤ 2 := dF_bc_le S x₁
    have t1 := S.dF_triangle y x y'
    have t2 := S.dF_triangle x x₁ y'
    have t3 := S.dF_triangle x₁ y₁ y'
    linarith
  have hE : Real.exp (-(7 / 8 * δ * S.dF y₁ y')) ≤
      Real.exp (7 / 8 * δ * (S.L + 4)) * Real.exp (-(7 / 8 * δ * S.dF y y')) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := H.hδ0
    nlinarith
  rw [Dbw_eq_Dfw, SupportCont.hs_neg]
  refine (H.hs_Ad_bw ν x₁ _).trans ?_
  calc 2 * hs (Dfw 1 (cfgX X) ν (Gp' S.toDomSeq (cfgX X) W ΩD lam) x₁)
      ≤ 2 * (Cg S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ * Real.exp (-(7 / 8 * δ * S.dF y₁ y')) *
          ((S.L : ℝ) ^ jj y₁ * Λ)) := by gcongr
    _ ≤ 2 * (Cg S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ *
          (Real.exp (7 / 8 * δ * (S.L + 4)) * Real.exp (-(7 / 8 * δ * S.dF y y'))) *
          ((S.L * (S.L : ℝ) ^ jj y) * Λ)) := by gcongr
    _ = _ := by ring

/-- **`thm:small-field`(iv), `G'∇` in the place of `G'∇^*`**: for `f = (f_μ)` supported in `Δ(y')` with
`|f_μ| ≤ Λ` and `x ∈ Δ(y)`, `|(G'Σ_μD_{𝐔,μ}f_μ)(x)| ≤ 8e^{(7/8)δ(L+2)}C_va_je^{-(7/8)δd(y, y')}Λ`
(`Dfw_eq_Dbw`; the source `f'_μ` is supported in `Δ̃(y')` if `j(y') ≥ 1`, and in the block of `y(y' - e_μ)` if
`j(y') = 0`). -/
theorem Gp_grad_values [NeZero N] {y y' x : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
    (hx : x ∈ Blk S.toDomSeq (jj y) y) {f : Fin 4 → Site NF → Mat} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hsupp : ∀ μ x', x' ∉ Blk S.toDomSeq (jj y') y' → f μ x' = 0) (hbd : ∀ μ x', hs (f μ x') ≤ Λ) :
    hs (Gp' S.toDomSeq (cfgX X) W ΩD (fun z => ∑ μ, Dfw 1 (cfgX X) μ (f μ) z) x) ≤
      8 * Real.exp (7 / 8 * δ * (S.L + 2)) * Cv S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) *
        Real.exp (-(7 / 8 * δ * S.dF y y')) * ((S.L : ℝ) ^ jj y * Λ) := by
  have hRM1 : 1 ≤ S.R * S.L ^ S.mM := by have := Nat.one_le_pow S.mM S.L S.Lpos; nlinarith [S.one_le_R]
  set f' : Fin 4 → Site NF → Mat := fun μ z => -Ad (cfgX X μ z) (f μ (z + unit _ μ)) with hf'
  have hsrc : (fun z => ∑ μ, Dfw 1 (cfgX X) μ (f μ) z) = ∑ μ, Ds1L a1 (cfgX X) (Pi.single μ (f' μ)) := by
    rw [← map_sum, Finset.univ_sum_single]
    funext z
    simp only [Ds1L_apply, Ds1, a1, Complex.ofReal_one]
    exact Finset.sum_congr rfl fun μ _ => congrFun (Dfw_eq_Dbw S (cfgX X) μ (f μ)) z
  have hC := H.Cv_nonneg
  have hE1 : 1 ≤ Real.exp (7 / 8 * δ * (S.L + 2)) := by
    have := H.hδ0; have : (0 : ℝ) ≤ S.L := by positivity
    exact Real.one_le_exp (by positivity)
  -- the bound of one component
  have hone : ∀ μ, hs (Gp' S.toDomSeq (cfgX X) W ΩD (Ds1L a1 (cfgX X) (Pi.single μ (f' μ))) x) ≤
      Real.exp (7 / 8 * δ * (S.L + 2)) * Cv S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) *
        Real.exp (-(7 / 8 * δ * S.dF y y')) * ((S.L : ℝ) ^ jj y * (2 * Λ)) := by
    intro μ
    have hb2 : ∀ ν x', hs (Pi.single (M := fun _ : Fin 4 => Site NF → Mat) μ (f' μ) ν x') ≤ 2 * Λ := by
      intro ν x'
      rcases eq_or_ne ν μ with rfl | hne
      · simp only [Pi.single_eq_same, hf', SupportCont.hs_neg]
        exact (H.hs_Ad_fw ν x' _).trans (by linarith [hbd ν (x' + unit _ ν)])
      · rw [Pi.single_eq_of_ne hne]
        have : hs (0 : Mat) = 0 := by simp [hs, hs2, ntr]
        simp only [Pi.zero_apply, this]; linarith
    -- the sites where the component does not vanish
    have hnz : ∀ ν x', Pi.single (M := fun _ : Fin 4 => Site NF → Mat) μ (f' μ) ν x' ≠ 0 →
        x' + unit _ μ ∈ Blk S.toDomSeq (jj y') y' := by
      intro ν x' hne
      rcases eq_or_ne ν μ with rfl | hνμ
      · by_contra hm
        apply hne
        simp only [Pi.single_eq_same, hf', hsupp ν _ hm, Ad, mul_zero, zero_mul, neg_zero]
      · exact absurd (by rw [Pi.single_eq_of_ne hνμ]; rfl) hne
    have h2Λ : (0 : ℝ) ≤ 2 * Λ := by linarith
    rcases Nat.eq_zero_or_pos (jj y') with h0 | hpos
    · -- `j(y') = 0`: the component lives at `y' - e_μ`
      set y'' := bc S.toDomSeq (y' - unit _ μ)
      have hsupp'' : ∀ ν x', (S.L : ℝ) ^ jj y'' ≤ (dinf x' y'' : ℝ) →
          Pi.single (M := fun _ : Fin 4 => Site NF → Mat) μ (f' μ) ν x' = 0 := by
        intro ν x' hle
        by_contra hne
        have hm := hnz ν x' hne
        have hd0 : dinf (x' + unit _ μ) y' = 0 := by
          have := dinf_le_half S hm; rw [h0] at this; simpa [half] using this
        have hx' : x' = y' - unit _ μ := by rw [← eq_of_dinf_zero S hd0, add_sub_cancel_right]
        have := dinf_lt_of_blk S (mem_blk_bc S (y' - unit _ μ))
        rw [hx'] at hle
        exact absurd hle (not_le.2 this)
      have h := H.Dstar_values_tilde hy (bc_mem_detB S _) hx h2Λ hsupp'' hb2
      have hd : S.dF y y' ≤ S.dF y y'' + (S.L + 2) := by
        have e1 : S.dF y'' (y' - unit _ μ) ≤ 2 := by rw [S.dF_comm]; exact dF_bc_le S _
        have e2 : S.dF (y' - unit _ μ) y' ≤ S.L := by rw [S.dF_comm]; exact (dF_unit_le S hRM1 y' μ).2
        have t1 := S.dF_triangle y y'' y'
        have t2 := S.dF_triangle y'' (y' - unit _ μ) y'
        linarith
      have hE : Real.exp (-(7 / 8 * δ * S.dF y y'')) ≤
          Real.exp (7 / 8 * δ * (S.L + 2)) * Real.exp (-(7 / 8 * δ * S.dF y y')) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have := H.hδ0
        nlinarith
      refine h.trans ?_
      calc Cv S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * δ * S.dF y y'')) *
            ((S.L : ℝ) ^ jj y * (2 * Λ))
          ≤ Cv S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) *
            (Real.exp (7 / 8 * δ * (S.L + 2)) * Real.exp (-(7 / 8 * δ * S.dF y y'))) *
            ((S.L : ℝ) ^ jj y * (2 * Λ)) := by gcongr
        _ = _ := by ring
    · -- `j(y') ≥ 1`: the component is supported in `Δ̃(y')`
      have hsupp' : ∀ ν x', (S.L : ℝ) ^ jj y' ≤ (dinf x' y' : ℝ) →
          Pi.single (M := fun _ : Fin 4 => Site NF → Mat) μ (f' μ) ν x' = 0 := by
        intro ν x' hle
        by_contra hne
        have hm := hnz ν x' hne
        have h1 := dinf_le_half S hm
        have h2 : dinf x' (x' + unit _ μ) ≤ 1 := by rw [dinf_comm]; exact dinf_add_unit' S x' μ
        have h3 := dinf_triangle x' (x' + unit _ μ) y'
        have hh := two_half_add_one S.L_odd (jj y')
        have hL3 : 3 ≤ S.L ^ jj y' :=
          (S.three_le_L).trans (by simpa using Nat.pow_le_pow_right S.Lpos hpos)
        have hlt : dinf x' y' < S.L ^ jj y' := by omega
        exact absurd hle (not_le.2 (by exact_mod_cast hlt))
      have h := H.Dstar_values_tilde hy hy' hx h2Λ hsupp' hb2
      refine h.trans ?_
      have : 0 ≤ Cv S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * δ * S.dF y y')) *
          ((S.L : ℝ) ^ jj y * (2 * Λ)) := by positivity
      nlinarith
  rw [hsrc, map_sum, Finset.sum_apply]
  refine (CoreLean.RegularAverages.hs_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun μ _ => hone μ).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring_nf
  exact le_rfl

end ScalarHyp

end Interchange

section InterchangeTorus

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity
  PartitionUnity RegularAverages AxialStraightLattice BoxGeometry ConcretePairing SFLocal

variable (S : SeqDom)

set_option hygiene false in
local notation "NF" => SequenceAverages.N0 S
set_option quotPrecheck false in
set_option hygiene false in
local notation "jj" => (S.toDomSeq).sc

/-- The backward difference at the spacing `1` commutes with `π` for links in `G^c`. -/
lemma Dbw_comm_pi [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N NF)
    (hU : ∀ μ x, U μ x ∈ G.complexified) (μ : Fin 4) (f : Site NF → Matrix (Fin N) (Fin N) ℂ) (x : Site NF) :
    Dbw 1 U μ (SequenceOperators.piF0 hG Set.univ f) x = piProj hG (Dbw 1 U μ f x) := by
  have hneg : ∀ Z : Matrix (Fin N) (Fin N) ℂ, piProj hG (-Z) = -piProj hG Z := fun Z => by
    simpa using proj_smul hG (-1) Z
  have hV : U.val ⟨x, μ, false⟩ ∈ G.complexified := by
    unfold Config.val
    split_ifs <;> first | exact hU _ _ | exact G.complexified.inv_mem (hU _ _)
  simp only [Dbw, inv_one, one_smul, SequenceOperators.piF0, LinearMap.coe_mk, AddHom.coe_mk,
    Set.indicator_apply, Set.mem_univ, if_true]
  simp only [sub_eq_add_neg]
  rw [proj_add, hneg, proj_Ad hG hV]

/-- **`thm:small-field`(iv) for `∇^*G'`, on the torus**: at `𝐔 = e^{iX}`, `𝖺 = 1`, for `λ` supported in the block of
`y'` with `|λ| ≤ Λ` and `x` in the block of `y`, the backward difference at the spacing `a₀` of `G'λ` satisfies
`|(D^*_{𝐔,ν}G'λ)(x)| ≤ a₀·2Le^{(7/8)δ(L+4)}C_gL^{j(y)}e^{-(7/8)δd(y, y')}Λ`
(`ops_bridge_torus`, `ScalarHyp.Dbw_gradient`, `Dbw_scale`, `Dbw_comm_pi`). -/
theorem Gp_Dbw_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ}
      (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η Set.univ δ)
      (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hsmallT : CTd S N δ α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
      (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c)
      {y y' x : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
      (hx : x ∈ Blk S.toDomSeq (jj y) y) {lam : Site NF → Matrix (Fin N) (Fin N) ℂ} {Λ : ℝ} (hΛ : 0 ≤ Λ)
      (hsupp : ∀ x', x' ∉ Blk S.toDomSeq (jj y') y' → lam x' = 0) (hbd : ∀ x', hs (lam x') ≤ Λ) (ν : Fin 4),
      hs (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True)
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ lam) x) ≤
        SequenceAverages.a0 S * (2 * S.L * Real.exp (7 / 8 * δ * (S.L + 4)) *
          Cg S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ *
          Real.exp (-(7 / 8 * δ * S.dF y y')) * ((S.L : ℝ) ^ jj y * Λ)) := by
  obtain ⟨c, hc, hB⟩ := ops_bridge_torus h₀ hh₀ G hGc hG
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ H hRMb hRMs4 hsmallT hXc hαc y y' x hy hy' hx lam Λ hΛ hsupp hbd ν => ?_⟩
  subst hSL
  have ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  obtain ⟨hGp, -, -⟩ := hB S rfl hRM hn hGG H hRMb hRMs4 hsmallT hXc hαc ha
  have hv := H.Dbw_gradient hy hy' hx hΛ hsupp hbd ν
  have hUc := cfgX_mem_Gc S hXc
  set g := Gp' S.toDomSeq (cfgX X) (Wf S (cfgX X)) Set.univ lam
  have e : SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
      Set.univ lam = (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2) • SequenceOperators.piF0 hG Set.univ g := by
    rw [hGp]; rfl
  have hD : Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
      ((((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2) • SequenceOperators.piF0 hG Set.univ g) x =
      ((SequenceAverages.a0 S : ℝ) : ℂ) • piProj hG (Dbw 1 (cfgX X) ν g x) := by
    rw [Dbw_scale, ← Dbw_comm_pi S hG (cfgX X) hUc ν g x]
    simp only [Dbw, Pi.smul_apply, Ad_smul, inv_one, one_smul, ← smul_sub, smul_smul]
    congr 1
    field_simp
  rw [e, hD, hs_smul, Complex.norm_real, Real.norm_of_nonneg (SequenceAverages.a0_pos S).le]
  exact mul_le_mul_of_nonneg_left ((hs_proj_le hG _).trans hv) (SequenceAverages.a0_pos S).le

/-- **`thm:small-field`(iv) for `G'∇`, on the torus**: at `𝐔 = e^{iX}`, `𝖺 = 1`, for `f = (f_μ)` supported in the
block of `y'` with `|f_μ| ≤ Λ` and `x` in the block of `y`, with the forward differences at the spacing `a₀`,
`|(G'Σ_μD_{𝐔,μ}f_μ)(x)| ≤ a₀·8e^{(7/8)δ(L+2)}C_vL^{j(y)}e^{-(7/8)δd(y, y')}Λ`
(`ops_bridge_torus`, `ScalarHyp.Gp_grad_values`, `Dfw_scale`). -/
theorem Gp_grad_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ}
      (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η Set.univ δ)
      (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hsmallT : CTd S N δ α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
      (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c)
      {y y' x : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
      (hx : x ∈ Blk S.toDomSeq (jj y) y) {f : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {Λ : ℝ} (hΛ : 0 ≤ Λ)
      (hsupp : ∀ μ x', x' ∉ Blk S.toDomSeq (jj y') y' → f μ x' = 0) (hbd : ∀ μ x', hs (f μ x') ≤ Λ),
      hs (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
          Set.univ (fun z => ∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) μ (f μ) z) x) ≤
        SequenceAverages.a0 S * (8 * Real.exp (7 / 8 * δ * (S.L + 2)) * Cv S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) *
          Real.exp (-(7 / 8 * δ * S.dF y y')) * ((S.L : ℝ) ^ jj y * Λ)) := by
  obtain ⟨c, hc, hB⟩ := ops_bridge_torus h₀ hh₀ G hGc hG
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ H hRMb hRMs4 hsmallT hXc hαc y y' x hy hy' hx f Λ hΛ hsupp hbd => ?_⟩
  subst hSL
  have ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  obtain ⟨hGp, -, -⟩ := hB S rfl hRM hn hGG H hRMb hRMs4 hsmallT hXc hαc ha
  have hv := H.Gp_grad_values hy hy' hx hΛ hsupp hbd
  have hπx : ∀ g : Site NF → Matrix (Fin N) (Fin N) ℂ,
      SequenceOperators.piF0 hG Set.univ g x = piProj hG (g x) := fun g => by
    simp [SequenceOperators.piF0, Set.indicator_apply]
  have hsrc : (fun z => ∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) μ (f μ) z) =
      (((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ • (fun z => ∑ μ, Dfw 1 (cfgX X) μ (f μ) z) := by
    funext z
    simp only [Pi.smul_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun μ _ => by rw [Dfw_scale]; rfl
  rw [hGp, hsrc]
  simp only [LinearMap.smul_apply, Module.End.mul_apply, map_smul, Pi.smul_apply, smul_smul]
  rw [hπx, hs_smul]
  have hn : ‖(((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ * ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2‖ = SequenceAverages.a0 S := by
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg (SequenceAverages.a0_pos S).le]
    have := (SequenceAverages.a0_pos S).ne'
    field_simp
  rw [hn]
  exact mul_le_mul_of_nonneg_left ((hs_proj_le hG _).trans hv) (SequenceAverages.a0_pos S).le

end InterchangeTorus

end SFBounds
end CoreLean

end
