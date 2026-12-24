module

public import CoreLean.SBW21
public import CoreLean.WalkUnitsL2W

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: the local bound of `G'_□𝒬_□` on single data

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "terms of one cube" (l. 9933): "For `𝒵_□` let `ν` be data at
a point `y₁ ∈ □`, `F ≔ 𝒬_□ν`, and `w ≔ G'_□F`. With the restrictions `F_{y₂}` of `F` to the blocks of the points
`y₂ ∈ □`, for which `‖F_{y₂}‖_∞ ≤ 2B_sf a_{j(y₂)}^{-4}e^{-δd(y₂, y₁)}‖ν(y₁)‖` and `a_{j(y₂)}^{-4} ≤ L⁸a_{j(y₁)}^{-4}`, the
local bound of `G'_□`, `d_□ ≥ d`, … give at a site `z'` of the local domain
`‖w(z')‖ ≤ 2c_ΣL⁸e^{2δ}B_sf²a^□(z')²a_{j(y₁)}^{-4}e^{-¼δd(y(z'), y₁)}‖ν(y₁)‖`."

Here `F = Q'^*g'` with `g' = A ν` for an operator `A` (in the application `Eh_□C_□h_□E`) with a block bound
`(b_E, -4, θ)` in `□̃⁴` whose values vanish where `h_□` does; the local bound of `G'_□` on a source in one block near `□`
is the hypothesis `hloc` (in the application `local_value`).
* `vbs_ratio`: `a_{j(y₂)}^{-4} ≤ L⁸a_{j(y')}^{-4}` for points within `10M_wa_j` of the centre of `□`;
* `sum_exp_site`: the summation from a site (`d(z, y(z)) ≤ 2`);
* `exp_tri_half`: `e^{-θd(w, y₂)}e^{-θd(y₂, y')} ≤ e^{-(θ/2)d(w, y')}e^{-(θ/2)d(w, y₂)}`;
* `single_sum`: the data sum of single data;
* `Gq_single`: the bound. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  WalkLocal

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)

omit hD in
/-- **The ratio of the spacings near `□`**: `a_{j(y₂)}^{-4} ≤ L⁸a_{j(y')}^{-4}` when `j - 1 ≤ j(y₂)` and `j(y') ≤ j + 1`. -/
lemma vbs_ratio {j : ℕ} {y₂ y' : Fine} (h2 : j ≤ S.toDomSeq.sc y₂ + 1) (h1 : S.toDomSeq.sc y' ≤ j + 1) :
    WalkLocal.vectorBlockSpacing S y₂ ^ (-4 : ℤ) ≤ (S.L : ℝ) ^ 8 * WalkLocal.vectorBlockSpacing S y' ^ (-4 : ℤ) := by
  have ha := SequenceAverages.a0_pos S
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have e : ∀ y : Fine, WalkLocal.vectorBlockSpacing S y ^ (-4 : ℤ) =
      ((SequenceAverages.a0 S) ^ 4 * (S.L : ℝ) ^ (4 * S.toDomSeq.sc y))⁻¹ := fun y => by
    unfold WalkLocal.vectorBlockSpacing
    rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, mul_pow, ← pow_mul, mul_comm 4]
  rw [e, e]
  have hp : (S.L : ℝ) ^ (4 * S.toDomSeq.sc y') ≤ (S.L : ℝ) ^ 8 * (S.L : ℝ) ^ (4 * S.toDomSeq.sc y₂) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hL1 (by omega)
  have hA : 0 < (SequenceAverages.a0 S) ^ 4 * (S.L : ℝ) ^ (4 * S.toDomSeq.sc y₂) := by positivity
  have hB : 0 < (SequenceAverages.a0 S) ^ 4 * (S.L : ℝ) ^ (4 * S.toDomSeq.sc y') := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hB, inv_mul_eq_div, div_le_iff₀ hA]
  have := mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℝ) ≤ (SequenceAverages.a0 S) ^ 4)
  nlinarith

omit hD in
/-- **The summation from a site**: `Σ_{y₂}e^{-rd(w, y₂)} ≤ e^{2r}c` when the sum from every point of `𝐁` is at most `c`. -/
lemma sum_exp_site {r c : ℝ} (hr : 0 ≤ r) (hdS : ∀ z, S.dF z (bc S.toDomSeq z) ≤ 2)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(r * dB S y z)) ≤ c) (w : Fine) :
    ∑ y₂ : Bp S, Real.exp (-(r * S.dF w y₂.1)) ≤ Real.exp (2 * r) * c := by
  let y₀ : Bp S := ⟨bc S.toDomSeq w, SFBounds.bc_mem_detB S w⟩
  have hd := hdS w
  calc ∑ y₂ : Bp S, Real.exp (-(r * S.dF w y₂.1))
      ≤ ∑ y₂ : Bp S, Real.exp (2 * r) * Real.exp (-(r * dB S y₀ y₂)) := by
        refine Finset.sum_le_sum fun y₂ _ => ?_
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have ht := S.dF_triangle (bc S.toDomSeq w) w y₂.1
        have hc : S.dF (bc S.toDomSeq w) w ≤ 2 := by rw [S.dF_comm]; exact hd
        have hdB : dB S y₀ y₂ = S.dF (bc S.toDomSeq w) y₂.1 := rfl
        rw [hdB]
        nlinarith
    _ = Real.exp (2 * r) * ∑ y₂ : Bp S, Real.exp (-(r * dB S y₀ y₂)) := by rw [Finset.mul_sum]
    _ ≤ Real.exp (2 * r) * c := mul_le_mul_of_nonneg_left (hsum y₀) (Real.exp_pos _).le

omit hD in
/-- `e^{-θd(w, y₂)}e^{-θd(y₂, y')} ≤ e^{-(θ/2)d(w, y')}e^{-(θ/2)d(w, y₂)}`. -/
lemma exp_tri_half {θ : ℝ} (hθ : 0 ≤ θ) (w y₂ y' : Fine) :
    Real.exp (-(θ * S.dF w y₂)) * Real.exp (-(θ * S.dF y₂ y')) ≤
      Real.exp (-(θ / 2 * S.dF w y')) * Real.exp (-(θ / 2 * S.dF w y₂)) := by
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have ht := S.dF_triangle w y₂ y'
  have h0 : 0 ≤ S.dF y₂ y' := ENNReal.toReal_nonneg
  have h1 : 0 ≤ S.dF w y₂ := ENNReal.toReal_nonneg
  nlinarith

open scoped Classical in
omit hD in
/-- The data sum of single data: `Σ_{y'' ∈ X}e^{-θd(y, y'')}‖ν(y'')‖ ≤ e^{-θd(y, y')}‖Z‖` for `ν = Z` at `y'`. -/
lemma single_sum (X : Set Fine) (θ : ℝ) (y : Fine) (y' : Bp S) (Z : Mat) :
    ∑ y'' ∈ Finset.univ.filter (fun y'' : Bp S => y''.1 ∈ X),
      Real.exp (-(θ * S.dF y y''.1)) * ‖(Pi.single y'.1 Z : Fine → Mat) y''.1‖ ≤
      Real.exp (-(θ * S.dF y y'.1)) * ‖Z‖ := by
  calc _ ≤ ∑ y'' : Bp S, Real.exp (-(θ * S.dF y y''.1)) * ‖(Pi.single y'.1 Z : Fine → Mat) y''.1‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    _ = Real.exp (-(θ * S.dF y y'.1)) * ‖(Pi.single y'.1 Z : Fine → Mat) y'.1‖ := by
        refine Finset.sum_eq_single y' (fun y'' _ hne => ?_) (fun h => absurd (Finset.mem_univ _) h)
        have : y''.1 ≠ y'.1 := fun h => hne (Subtype.ext h)
        simp [Pi.single_eq_of_ne this]
    _ = _ := by simp

open scoped Classical in
omit hD in
/-- `Q'^*g'` vanishes on the block of a point where `g'` vanishes. -/
lemma Qsd_piece_zero [NeZero N] (U : Config N (SequenceAverages.N0 S)) (g' : Fine → Mat) (y₂ : Bp S)
    (h0 : g' y₂.1 = 0) : blockPiece (Qsd S U g') y₂ = 0 := by
  funext x
  by_cases hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y₂.1) y₂.1
  · simp only [blockPiece, if_pos hx]
    rw [Qsd_val, bc_of_mem_blk S.toDomSeq y₂.2 hx, h0]
    simp [Ad]
  · exact blockPiece_of_not_mem _ y₂ hx

open scoped Classical in
omit hD in
/-- **The local bound of `PQ'^*Aν` on single data** `ν = Z` at `y'`, from the block bound of `A` and the local bound of
`P` on sources in one block. -/
theorem Gq_single [NeZero N] (U : Config N (SequenceAverages.N0 S)) (A P : Op) (β : Fine → Fine) (wt : Fine → ℝ)
    (hwt : ∀ z, 0 ≤ wt z) {X : Set Fine} (NearP : Fine → Prop) {j : ℕ}
    (hNear : ∀ y, NearP y → j ≤ S.toDomSeq.sc y + 1) {bE θ ρ Cl c : ℝ} (hbE : 0 ≤ bE) (hθ : 0 ≤ θ)
    (hθρ : θ ≤ ρ) (hCl : 0 ≤ Cl)
    (hA : HasBlockBound (pointDataKind (N := N) (S := S)) pointDataKind U A X bE (-4) θ)
    (hAsupp : ∀ f (y : Bp S), A f y.1 ≠ 0 → NearP y.1)
    (hW2 : ∀ y : Bp S, y.1 ∈ X → ∀ x (Z : Mat), ‖Ad (Wf S U y.1 x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hloc : ∀ (g : Fine → Mat) (y₂ : Bp S), NearP y₂.1 → ∀ gs : ℝ, 0 ≤ gs →
      (∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc y₂.1) y₂.1 → g x = 0) → (∀ x, ‖g x‖ ≤ gs) →
      ∀ z', ‖P g z'‖ ≤ Cl * wt z' * Real.exp (-(ρ * S.dF (β z') y₂.1)) * gs)
    (hdS : ∀ z, S.dF z (bc S.toDomSeq z) ≤ 2)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(θ / 2 * dB S y z)) ≤ c)
    (y' : Bp S) (hy' : S.toDomSeq.sc y'.1 ≤ j + 1) (Z : Mat) (z' : Fine) :
    ‖P (Qsd S U (A (Pi.single y'.1 Z))) z'‖ ≤
      (Cl * (2 * bE) * (S.L : ℝ) ^ 8 * Real.exp θ * c) * wt z' * Real.exp (-(θ / 2 * S.dF (β z') y'.1)) *
        (WalkLocal.vectorBlockSpacing S y'.1 ^ (-4 : ℤ) * ‖Z‖) := by
  set ν : Fine → Mat := Pi.single y'.1 Z
  set g := Qsd S U (A ν)
  set V := WalkLocal.vectorBlockSpacing S y'.1 ^ (-4 : ℤ) * ‖Z‖ with hV
  have hV0 : 0 ≤ V := mul_nonneg (zpow_nonneg (WalkLocal.vectorBlockSpacing_pos S y'.1).le _) (norm_nonneg _)
  set K := Cl * wt z' * (2 * bE) * (S.L : ℝ) ^ 8 * V with hK
  have hK0 : 0 ≤ K := by have := hwt z'; positivity
  -- the bound of a block piece
  have hterm : ∀ y₂ : Bp S, ‖P (blockPiece g y₂) z'‖ ≤
      K * (Real.exp (-(θ * S.dF (β z') y₂.1)) * Real.exp (-(θ * S.dF y₂.1 y'.1))) := by
    intro y₂
    by_cases h0 : A ν y₂.1 = 0
    · rw [Qsd_piece_zero U (A ν) y₂ h0, map_zero, Pi.zero_apply, norm_zero]
      positivity
    · have hN := hAsupp ν y₂ h0
      have hX : y₂.1 ∈ X := by
        by_contra hX
        have := hA.2.1 ν y₂ hX
        change ‖A ν y₂.1‖ = 0 at this
        exact h0 (norm_eq_zero.1 this)
      have hAy := hA.2.2 ν y₂ hX
      change ‖A ν y₂.1‖ ≤ bE * WalkLocal.vectorBlockSpacing S y₂.1 ^ (-4 : ℤ) *
        ∑ y'' ∈ Finset.univ.filter (fun y'' : Bp S => y''.1 ∈ X),
          Real.exp (-(θ * S.dF y₂.1 y''.1)) * ‖ν y''.1‖ at hAy
      have hs1 := single_sum X θ y₂.1 y' Z
      have hvb := vbs_ratio (j := j) (hNear y₂.1 hN) hy'
      set gs := 2 * (bE * ((S.L : ℝ) ^ 8 * WalkLocal.vectorBlockSpacing S y'.1 ^ (-4 : ℤ)) *
        (Real.exp (-(θ * S.dF y₂.1 y'.1)) * ‖Z‖))
      have hvb0 := zpow_nonneg (WalkLocal.vectorBlockSpacing_pos S y₂.1).le (-4 : ℤ)
      have hAy' : ‖A ν y₂.1‖ ≤ bE * ((S.L : ℝ) ^ 8 * WalkLocal.vectorBlockSpacing S y'.1 ^ (-4 : ℤ)) *
          (Real.exp (-(θ * S.dF y₂.1 y'.1)) * ‖Z‖) :=
        hAy.trans (mul_le_mul (mul_le_mul_of_nonneg_left hvb hbE) hs1
          (Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (by positivity))
      have hgs0 : 0 ≤ gs := by positivity
      have hpb : ∀ x, ‖blockPiece g y₂ x‖ ≤ gs := by
        intro x
        by_cases hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y₂.1) y₂.1
        · simp only [blockPiece, if_pos hx]
          change ‖Qsd S U (A ν) x‖ ≤ gs
          rw [Qsd_val, bc_of_mem_blk S.toDomSeq y₂.2 hx]
          exact (hW2 y₂ hX x _).trans (mul_le_mul_of_nonneg_left hAy' (by norm_num))
        · rw [blockPiece_of_not_mem _ y₂ hx, norm_zero]; exact hgs0
      have hl := hloc (blockPiece g y₂) y₂ hN gs hgs0 (fun x hx => blockPiece_of_not_mem _ y₂ hx) hpb z'
      refine hl.trans ?_
      have hE : Real.exp (-(ρ * S.dF (β z') y₂.1)) ≤ Real.exp (-(θ * S.dF (β z') y₂.1)) :=
        Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hθρ ENNReal.toReal_nonneg))
      have hw0 := hwt z'
      calc Cl * wt z' * Real.exp (-(ρ * S.dF (β z') y₂.1)) * gs
          ≤ Cl * wt z' * Real.exp (-(θ * S.dF (β z') y₂.1)) * gs := by gcongr
        _ = K * (Real.exp (-(θ * S.dF (β z') y₂.1)) * Real.exp (-(θ * S.dF y₂.1 y'.1))) := by
            simp only [K, gs, V]; ring
  -- the sum over the pieces
  have hsplit : P g z' = ∑ y₂ : Bp S, P (blockPiece g y₂) z' := by
    conv_lhs => rw [← sum_blockPiece g]
    rw [map_sum, Finset.sum_apply]
  rw [hsplit]
  have hsite := sum_exp_site (by linarith : (0 : ℝ) ≤ θ / 2) hdS hsum (β z')
  calc ‖∑ y₂ : Bp S, P (blockPiece g y₂) z'‖
      ≤ ∑ y₂ : Bp S, ‖P (blockPiece g y₂) z'‖ := norm_sum_le _ _
    _ ≤ ∑ y₂ : Bp S, K * (Real.exp (-(θ / 2 * S.dF (β z') y'.1)) * Real.exp (-(θ / 2 * S.dF (β z') y₂.1))) :=
        Finset.sum_le_sum fun y₂ _ => (hterm y₂).trans
          (mul_le_mul_of_nonneg_left (exp_tri_half hθ (β z') y₂.1 y'.1) hK0)
    _ = K * Real.exp (-(θ / 2 * S.dF (β z') y'.1)) *
          ∑ y₂ : Bp S, Real.exp (-(θ / 2 * S.dF (β z') y₂.1)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ K * Real.exp (-(θ / 2 * S.dF (β z') y'.1)) * (Real.exp (2 * (θ / 2)) * c) :=
        mul_le_mul_of_nonneg_left hsite (by positivity)
    _ = _ := by
        rw [show 2 * (θ / 2) = θ by ring]
        simp only [K, V]; ring

end WalkFamilies
end CoreLean

end
