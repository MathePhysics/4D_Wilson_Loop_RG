/-
The second-order Hölder bound of `G'` in the frame of the local sequence of a cube (BALABAN_CORE.tex,
`eq:propagator-second-holder` for `G'_□`, used in `lem:walk-units`(iii)).

* `KS1`, `KS2`, `KS_nonneg`: the constants of `holder_second` collected;
* `hol_sec_piece`: `‖ζ𝒟G'D^*_𝐔g‖_β` for `g` supported in `Δ̃(w)` with a modulus at the scale `j(w)`
  (`holder_second`, `holder_second_bw`);
* `hol_sec_v1`: `‖ζ𝒟G'𝒟'w‖_β` for `w` supported in `Δ̃(y')` with a modulus, either kinds; for a forward `𝒟'` the
  source is `D^*_𝐔` of the shifted form, decomposed into the pieces `ζ_{w'}shf` of `w' ∈ W(y')` (as in `sec_fw`).
-/
import CoreLean.WalkUnitsSec3

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SFLocal LocalLaplacian InteriorSchauder
  SmallFieldDecay SmallFieldCoercivity SequenceOperators CompressedInverse SFBounds

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The constant of `holder_second` at `a_j^{-2}M₀`. -/
def KS1 (T : SeqDom) (N : ℕ) (δ α₁ β : ℝ) : ℝ :=
  (2 + 8 * α₁ * (T.L : ℝ) ^ 2) * (Real.sqrt N * ((2 + 2 * T.L) * (3 * (T.L : ℝ) ^ 4 +
    Ksfb (4 * N * (T.L : ℝ) ^ 4) (min β (1 / 2)) * CTh T δ (Csc T N) +
    24 * α₁ * (T.L : ℝ) ^ 2 * C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4)) * (T.L : ℝ) ^ 2 * Real.exp (8 * T.L * δ) +
    (Ksfb (4 * N * (T.L : ℝ) ^ 4) β * CTh T δ (Csc T N) * (1 + 6 * α₁ * T.L) +
      16 * α₁ * (T.L : ℝ) ^ 4 * C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * Real.exp (8 * T.L * δ))))

/-- The constant of `holder_second` at `Λ_m + 2G`. -/
def KS2 (T : SeqDom) (N : ℕ) (δ α₁ β : ℝ) : ℝ :=
  (2 + 8 * α₁ * (T.L : ℝ) ^ 2) * (Real.sqrt N * ((2 + 2 * T.L) * Ksfb (4 * N * (T.L : ℝ) ^ 4) (min β (1 / 2)) *
    T.L * Real.exp T.L * Real.exp (8 * T.L * δ) + Ksfb (4 * N * (T.L : ℝ) ^ 4) β * (T.L : ℝ) ^ 2 * Real.exp T.L))

lemma KS_nonneg (T : SeqDom) {δ α₁ β : ℝ} (hα : 0 ≤ α₁) (hβ0 : 0 < β) (hβ1 : β < 1) :
    0 ≤ KS1 T N δ α₁ β ∧ 0 ≤ KS2 T N δ α₁ β := by
  have hc1 : 0 ≤ (T.toContSeq).c1 (1 / 2) δ := c1_nonneg' T δ
  have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
  have hm0 : 0 < min β (1 / 2) := lt_min hβ0 (by norm_num)
  have hm1 : min β (1 / 2) < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hKm : 0 ≤ Ksfb (4 * N * (T.L : ℝ) ^ 4) (min β (1 / 2)) := by
    unfold Ksfb; have := KH_ge _ hm1; have := KD_ge _ hm0 hm1; positivity
  have hK : 0 ≤ Ksfb (4 * N * (T.L : ℝ) ^ 4) β := by
    unfold Ksfb; have := KH_ge β hβ1; have := KD_ge β hβ0 hβ1; positivity
  have hCTh : 0 ≤ CTh T δ (Csc T N) := by unfold CTh CF; positivity
  have hC2 : 0 ≤ C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) := by unfold C2 Ksf CTh CF; positivity
  constructor
  · unfold KS1; positivity
  · unfold KS2; positivity

variable [NeZero N]

section Frame

variable {T : SeqDom} {X : Fin 4 → Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ} {α₁ : ℝ}
  {η : ℝ} {ΩD : Set (Site (SequenceAverages.N0 T))} {δ : ℝ}

set_option maxHeartbeats 12800000 in
/-- **`‖ζ𝒟G'D^*_𝐔g‖_β`** for `g` supported in `Δ̃(w)`, bounded by `G`, with the modulus `Λ_m` at the scale `j(w)`
and the exponent `β`, either kind (`holder_second`, `holder_second_bw`). -/
theorem hol_sec_piece {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) {y w : Site (SequenceAverages.N0 T)} (hw : w ∈ detB T.toDomSeq)
    {g : Fin 4 → Site (SequenceAverages.N0 T) → Mat} {G Λm β : ℝ} (hG : 0 ≤ G) (hΛm : 0 ≤ Λm)
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (hgs : ∀ μ x', (T.L : ℝ) ^ (T.toDomSeq).sc w ≤ (dinf x' w : ℝ) → g μ x' = 0) (hgb : ∀ μ x', hs (g μ x') ≤ G)
    (hgm : ∀ μ (a b : Site (SequenceAverages.N0 T)), (d1 a b : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc w →
      hs (g μ a - g μ b) ≤ Λm * ((d1 a b : ℝ) / (T.L : ℝ) ^ (T.toDomSeq).sc w) ^ β)
    (ζ : Site (SequenceAverages.N0 T) → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ)
    (hZi : 0 ≤ Zi) (hζs : ∀ x, (T.L : ℝ) ^ (T.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
    (hζm : ∀ x x', (Blocks.d1 x x' : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y →
      |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β)
    {kk : ℕ} (hjk : (T.toDomSeq).sc y ≤ kk) (b : Bool) (κ : Fin 4) :
    Transports.holderNorm T.L kk SmallPlaquettes.triv β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dd b (cfgX X) κ
          (Gp' T.toDomSeq (cfgX X) W ΩD (Ds1L a1 (cfgX X) g)) x) ≤
      ((T.L : ℝ) ^ kk / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β * ((Zβ + Zi) *
        (Real.exp (-(δ * T.dF y w)) * (((T.L : ℝ) ^ (T.toDomSeq).sc y)⁻¹ ^ 2 * M0 T (Csc T N) w 0 G *
          KS1 T N δ α₁ β + (Λm + 2 * G) * KS2 T N δ α₁ β))) := by
  have Hb := H.sfbHyp hw (f := 0) (g := g) le_rfl hG (fun x' _ => rfl) hgs
    (fun x' => by simp [hs, hs2, ntr]) hgb
  have ev : Gp' T.toDomSeq (cfgX X) W ΩD (0 + Ds1L a1 (cfgX X) g) =
      Gp' T.toDomSeq (cfgX X) W ΩD (Ds1L a1 (cfgX X) g) := by rw [zero_add]
  have ep : phiY T δ w y = δ * T.dF y w := rfl
  have hα0 := H.hα0
  cases b
  · have h1 := Hb.holder_second_bw hβ0 hβ1 hΛm (fun k μ a b hab => hgm μ a b hab) 0 κ ζ hZβ hZi hζs hζb hζm hjk
    simp only [ev] at h1
    rw [ep] at h1
    rw [Dd_false]
    refine h1.trans (le_of_eq ?_)
    unfold KS1 KS2
    push_cast
    ring
  · have h1 := Hb.holder_second hβ0 hβ1 hΛm (fun k μ a b hab => hgm μ a b hab) 0 κ ζ hZβ hZi hζs hζb hζm hjk
    simp only [ev] at h1
    rw [ep] at h1
    rw [Dd_true]
    have h8 : 0 ≤ 8 * α₁ * (T.L : ℝ) ^ 2 := by positivity
    have hfac : (1 : ℝ) ≤ 2 + 8 * α₁ * (T.L : ℝ) ^ 2 := by linarith
    refine h1.trans ((le_mul_of_one_le_left (Transports.holderNorm_nonneg.trans h1) hfac).trans (le_of_eq ?_))
    unfold KS1 KS2
    push_cast
    ring

set_option maxHeartbeats 12800000 in
/-- **`‖ζ𝒟G'𝒟'w‖_β`** for `w` supported in `Δ̃(y')`, bounded by `Λ`, with the modulus `Λ_m` at the scale `j(y')`
and the exponent `β < 1`, either kinds. -/
theorem hol_sec_v1 {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) {y y' : Site (SequenceAverages.N0 T)} (hy' : y' ∈ detB T.toDomSeq)
    {w : Site (SequenceAverages.N0 T) → Mat} {Λ Λm β : ℝ} (hΛ : 0 ≤ Λ) (hΛm : 0 ≤ Λm) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hws : ∀ x', (T.L : ℝ) ^ (T.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → w x' = 0) (hwb : ∀ x', hs (w x') ≤ Λ)
    (hwm : ∀ (a b : Site (SequenceAverages.N0 T)), (d1 a b : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y' →
      hs (w a - w b) ≤ Λm * ((d1 a b : ℝ) / (T.L : ℝ) ^ (T.toDomSeq).sc y') ^ β)
    (ζ : Site (SequenceAverages.N0 T) → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ)
    (hZi : 0 ≤ Zi) (hζs : ∀ x, (T.L : ℝ) ^ (T.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
    (hζm : ∀ x x', (Blocks.d1 x x' : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y →
      |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β)
    {kk : ℕ} (hjk : (T.toDomSeq).sc y ≤ kk) (b : Bool) (κ : Fin 4) (b' : Bool) (ν : Fin 4) :
    Transports.holderNorm T.L kk SmallPlaquettes.triv β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dd b (cfgX X) κ
          (Gp' T.toDomSeq (cfgX X) W ΩD (Dd b' (cfgX X) ν w)) x) ≤
      ((T.L : ℝ) ^ kk / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β * ((Zβ + Zi) *
        (NW T * Real.exp (δ * (16 * (T.L : ℝ) ^ 2 + T.L)) *
          (((T.L : ℝ) ^ (T.toDomSeq).sc y)⁻¹ ^ 2 *
            (16 * T.L * Csc T N * ((T.L : ℝ) ^ (2 * ((T.toDomSeq).sc y' + 3)) * (2 * Λ))) * KS1 T N δ α₁ β +
            (Lw T α₁ Λ Λm + 2 * (2 * Λ)) * KS2 T N δ α₁ β))) * Real.exp (-(δ * T.dF y y')) := by
  have hRM1 : 1 ≤ T.R * T.L ^ T.mM := by have := Nat.one_le_pow T.mM T.L T.Lpos; nlinarith [T.one_le_R]
  have hL0 : (0 : ℝ) < T.L := by exact_mod_cast T.Lpos
  have hL1 : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  have hRML : (T.L : ℝ) < ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by have := H.hRM8; nlinarith
  have hδ := H.hδ0
  have hα0 := H.hα0
  have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
  obtain ⟨hK1, hK2⟩ := KS_nonneg T (N := N) (δ := δ) hα0 hβ0 hβ1
  have hNW1 : (1 : ℝ) ≤ NW T := by
    unfold NW
    have h1 : (1 : ℝ) ≤ (2 * (T.L : ℝ) ^ 3 + 1) ^ 4 := one_le_pow₀ (by nlinarith [pow_nonneg hL0.le 3])
    have h2 : (1 : ℝ) ≤ (T.L : ℝ) ^ 12 := one_le_pow₀ hL1
    nlinarith
  have hE1 : (1 : ℝ) ≤ Real.exp (δ * (16 * (T.L : ℝ) ^ 2 + T.L)) := Real.one_le_exp (by positivity)
  have hr0 : 0 ≤ ((T.L : ℝ) ^ kk / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β := by positivity
  -- the single forms
  obtain ⟨hsf, hbf⟩ : (∀ μ x', (T.L : ℝ) ^ (T.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) →
      Pi.single (M := fun _ : Fin 4 => Site (SequenceAverages.N0 T) → Mat) ν w μ x' = 0) ∧
      ∀ μ x', hs (Pi.single (M := fun _ : Fin 4 => Site (SequenceAverages.N0 T) → Mat) ν w μ x') ≤ Λ := by
    refine ⟨fun μ x' hx' => ?_, fun μ x' => ?_⟩
    · rcases eq_or_ne μ ν with rfl | hne
      · rw [Pi.single_eq_same]; exact hws x' hx'
      · rw [Pi.single_eq_of_ne hne]; rfl
    · rcases eq_or_ne μ ν with rfl | hne
      · rw [Pi.single_eq_same]; exact hwb x'
      · rw [Pi.single_eq_of_ne hne]; simp only [Pi.zero_apply, RegularAverages.hs_zero']; exact hΛ
  have hmf : ∀ μ (a b : Site (SequenceAverages.N0 T)), (d1 a b : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y' →
      hs (Pi.single (M := fun _ : Fin 4 => Site (SequenceAverages.N0 T) → Mat) ν w μ a -
        Pi.single (M := fun _ : Fin 4 => Site (SequenceAverages.N0 T) → Mat) ν w μ b) ≤
        Λm * ((d1 a b : ℝ) / (T.L : ℝ) ^ (T.toDomSeq).sc y') ^ β := fun μ a b hab => by
    rcases eq_or_ne μ ν with rfl | hne
    · rw [Pi.single_eq_same]; exact hwm a b hab
    · rw [Pi.single_eq_of_ne hne]
      simp only [Pi.zero_apply, sub_zero, RegularAverages.hs_zero']; positivity
  have hLw : Λm + 2 * Λ ≤ Lw T α₁ Λ Λm := by
    unfold Lw
    have h3' : (1 : ℝ) ≤ (T.L : ℝ) ^ 3 := one_le_pow₀ hL1
    have h3 : (1 : ℝ) ≤ 2 * (T.L : ℝ) ^ 3 := by linarith
    have h0 : 0 ≤ Λm + 2 * Λ := by positivity
    have h6 := mul_le_mul_of_nonneg_right h3 h0
    have h4 : 0 ≤ 2 ^ 16 * (T.L : ℝ) ^ 2 * Λ := by positivity
    have h5 : 0 ≤ 16 * α₁ * (T.L : ℝ) ^ 2 * Λ := by positivity
    linarith
  have hLw0 : 0 ≤ Lw T α₁ Λ Λm := by unfold Lw; positivity
  set Bd := ((T.L : ℝ) ^ (T.toDomSeq).sc y)⁻¹ ^ 2 *
      (16 * T.L * Csc T N * ((T.L : ℝ) ^ (2 * ((T.toDomSeq).sc y' + 3)) * (2 * Λ))) * KS1 T N δ α₁ β +
      (Lw T α₁ Λ Λm + 2 * (2 * Λ)) * KS2 T N δ α₁ β with hBd
  have hBd0 : 0 ≤ Bd := by positivity
  cases b'
  · -- `𝒟' = D^*`: one piece at `y'`
    rw [Dd_false, Dbw_as_Ds1]
    have h := hol_sec_piece H hy' hΛ hΛm hβ0 hβ1 hsf hbf hmf ζ hZβ hZi hζs hζb hζm hjk b κ
    refine h.trans ?_
    have hM : M0 T (Csc T N) y' 0 Λ ≤
        16 * T.L * Csc T N * ((T.L : ℝ) ^ (2 * ((T.toDomSeq).sc y' + 3)) * (2 * Λ)) := by
      unfold M0
      have hp : (T.L : ℝ) ^ (2 * (T.toDomSeq).sc y') ≤ (T.L : ℝ) ^ (2 * ((T.toDomSeq).sc y' + 3)) :=
        pow_le_pow_right₀ hL1 (by omega)
      have : (T.L : ℝ) ^ (3 * (T.toDomSeq).sc y') * 0 + (T.L : ℝ) ^ (2 * (T.toDomSeq).sc y') * Λ ≤
          (T.L : ℝ) ^ (2 * ((T.toDomSeq).sc y' + 3)) * (2 * Λ) := by
        rw [mul_zero, zero_add]
        have := mul_le_mul hp (by linarith : Λ ≤ 2 * Λ) hΛ (by positivity)
        linarith
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have hX : Real.exp (-(δ * T.dF y y')) * (((T.L : ℝ) ^ (T.toDomSeq).sc y)⁻¹ ^ 2 * M0 T (Csc T N) y' 0 Λ *
        KS1 T N δ α₁ β + (Λm + 2 * Λ) * KS2 T N δ α₁ β) ≤ Real.exp (-(δ * T.dF y y')) * Bd := by
      rw [hBd]
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Real.exp_pos _).le
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by positivity)) hK1
      · exact mul_le_mul_of_nonneg_right (by linarith) hK2
    have hNE : Bd ≤ NW T * Real.exp (δ * (16 * (T.L : ℝ) ^ 2 + T.L)) * Bd :=
      le_mul_of_one_le_left hBd0 (one_le_mul_of_one_le_of_one_le hNW1 hE1)
    calc _ ≤ ((T.L : ℝ) ^ kk / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β * ((Zβ + Zi) *
          (Real.exp (-(δ * T.dF y y')) * Bd)) := by gcongr
      _ ≤ ((T.L : ℝ) ^ kk / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β * ((Zβ + Zi) *
          (Real.exp (-(δ * T.dF y y')) * (NW T * Real.exp (δ * (16 * (T.L : ℝ) ^ 2 + T.L)) * Bd))) := by gcongr
      _ = _ := by ring
  · -- `𝒟' = D`: the pieces `ζ_{w'}shf` of `w' ∈ W(y')`
    set lam := Pi.single (M := fun _ : Fin 4 => Site (SequenceAverages.N0 T) → Mat) ν w with hlam
    set P : Site (SequenceAverages.N0 T) → Fin 4 → Site (SequenceAverages.N0 T) → Mat :=
      fun w' μ z => (((T.toDomSeq).zeta w' z : ℝ) : ℂ) • shf T X μ (lam μ) z with hP
    have hA : (fun μ => shf T X μ (lam μ)) = ∑ w' ∈ Wset T y', P w' := by
      funext μ z
      rw [Finset.sum_apply, Finset.sum_apply]
      exact shf_decomp T H.hRM8 X μ (hsf μ) z
    have hsrc : Dd true (cfgX X) ν w = Ds1L a1 (cfgX X) (fun μ => shf T X μ (lam μ)) := by
      have e1 : Dd true (cfgX X) ν w = fun z => ∑ μ, Dfw 1 (cfgX X) μ (lam μ) z :=
        (sum_Dfw_single (cfgX X) ν w).symm
      rw [e1]
      funext z
      have := fun μ => congrFun (Dfw_eq_Dbw_shf T 1 X μ (lam μ)) z
      simp only [Ds1L_apply, Ds1, a1, Complex.ofReal_one, this]
    have hsum : (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dd b (cfgX X) κ
          (Gp' T.toDomSeq (cfgX X) W ΩD (Dd true (cfgX X) ν w)) x) =
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • (DdL b (cfgX X) κ ∘ₗ Gp' T.toDomSeq (cfgX X) W ΩD ∘ₗ Ds1L a1 (cfgX X))
          (∑ w' ∈ Wset T y', P w') x) := by
      rw [hsrc, hA]; simp only [LinearMap.comp_apply, DdL_apply]
    rw [hsum]
    have hsum2 : (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) •
          (DdL b (cfgX X) κ ∘ₗ Gp' T.toDomSeq (cfgX X) W ΩD ∘ₗ Ds1L a1 (cfgX X)) (∑ w' ∈ Wset T y', P w') x) =
        (fun (_ : Unit) x => ∑ w' ∈ Wset T y', ((ζ x : ℝ) : ℂ) •
          (DdL b (cfgX X) κ ∘ₗ Gp' T.toDomSeq (cfgX X) W ΩD ∘ₗ Ds1L a1 (cfgX X)) (P w') x) := by
      funext _ x
      rw [map_sum, Finset.sum_apply, Finset.smul_sum]
    rw [hsum2]
    refine (holderNorm_sum_le T (Wset T y') (fun w' x => ((ζ x : ℝ) : ℂ) •
      (DdL b (cfgX X) κ ∘ₗ Gp' T.toDomSeq (cfgX X) W ΩD ∘ₗ Ds1L a1 (cfgX X)) (P w') x)).trans ?_
    set Tb := ((T.L : ℝ) ^ kk / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β * ((Zβ + Zi) *
      (Real.exp (δ * (16 * (T.L : ℝ) ^ 2 + T.L)) * Real.exp (-(δ * T.dF y y')) * Bd)) with hTb
    have hpiece : ∀ w' ∈ Wset T y', Transports.holderNorm T.L kk SmallPlaquettes.triv β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) •
          (DdL b (cfgX X) κ ∘ₗ Gp' T.toDomSeq (cfgX X) W ΩD ∘ₗ Ds1L a1 (cfgX X)) (P w') x) ≤ Tb := by
      intro w' hw'
      have hwB : w' ∈ detB T.toDomSeq := (Finset.mem_filter.1 hw').1
      have hb := hol_sec_piece H hwB (g := P w') (G := 2 * Λ) (Λm := Lw T α₁ Λ Λm) (by positivity)
        (by unfold Lw; positivity) hβ0 hβ1
        (fun μ x' hx' => pc_supp T H.hRM8 _ x' hx')
        (fun μ x' => (pc_bound H.hRM8 (fun μ x Z => H.hs_Ad_fw μ x Z) μ hwB x').trans
          (by linarith [hbf μ (x' + unit _ μ)]))
        (fun μ a b hab => pc_mod H.hRM8 hRM1 hRML H.hX H.hα0 (fun μ x => H.normX_le μ x)
          (fun μ x Z => H.hs_Ad_fw μ x Z) μ hw' hΛ hΛm hβ0 hβ1.le (hbf μ) (hmf μ) a b hab)
        ζ hZβ hZi hζs hζb hζm hjk b κ
      refine hb.trans ?_
      have hd := Wset_dist T H.hRM8 hRM1 hw'
      have hsc := (Wset_scale T H.hRM8 hRM1 hw').1
      have t := T.dF_triangle y w' y'
      have hE : Real.exp (-(δ * T.dF y w')) ≤
          Real.exp (δ * (16 * (T.L : ℝ) ^ 2 + T.L)) * Real.exp (-(δ * T.dF y y')) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
      have hM : M0 T (Csc T N) w' 0 (2 * Λ) ≤
          16 * T.L * Csc T N * ((T.L : ℝ) ^ (2 * ((T.toDomSeq).sc y' + 3)) * (2 * Λ)) := by
        unfold M0
        have hp : (T.L : ℝ) ^ (2 * (T.toDomSeq).sc w') ≤ (T.L : ℝ) ^ (2 * ((T.toDomSeq).sc y' + 3)) :=
          pow_le_pow_right₀ hL1 (by omega)
        rw [mul_zero, zero_add]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (by positivity)) (by positivity)
      have hX : ((T.L : ℝ) ^ (T.toDomSeq).sc y)⁻¹ ^ 2 * M0 T (Csc T N) w' 0 (2 * Λ) * KS1 T N δ α₁ β +
          (Lw T α₁ Λ Λm + 2 * (2 * Λ)) * KS2 T N δ α₁ β ≤ Bd := by rw [hBd]; gcongr
      have hX0 : 0 ≤ ((T.L : ℝ) ^ (T.toDomSeq).sc y)⁻¹ ^ 2 * M0 T (Csc T N) w' 0 (2 * Λ) * KS1 T N δ α₁ β +
          (Lw T α₁ Λ Λm + 2 * (2 * Λ)) * KS2 T N δ α₁ β := by
        have : 0 ≤ M0 T (Csc T N) w' 0 (2 * Λ) := by unfold M0; positivity
        have : 0 ≤ Lw T α₁ Λ Λm := by unfold Lw; positivity
        positivity
      rw [hTb]
      gcongr ((T.L : ℝ) ^ kk / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β * ((Zβ + Zi) * ?_)
      calc Real.exp (-(δ * T.dF y w')) * (((T.L : ℝ) ^ (T.toDomSeq).sc y)⁻¹ ^ 2 * M0 T (Csc T N) w' 0 (2 * Λ) *
            KS1 T N δ α₁ β + (Lw T α₁ Λ Λm + 2 * (2 * Λ)) * KS2 T N δ α₁ β)
          ≤ (Real.exp (δ * (16 * (T.L : ℝ) ^ 2 + T.L)) * Real.exp (-(δ * T.dF y y'))) * Bd :=
            mul_le_mul hE hX hX0 (by positivity)
        _ = _ := by ring
    have hT0 : 0 ≤ Tb := by rw [hTb]; positivity
    calc ∑ w' ∈ Wset T y', Transports.holderNorm T.L kk SmallPlaquettes.triv β
          (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) •
            (DdL b (cfgX X) κ ∘ₗ Gp' T.toDomSeq (cfgX X) W ΩD ∘ₗ Ds1L a1 (cfgX X)) (P w') x)
        ≤ ∑ _w' ∈ Wset T y', Tb := Finset.sum_le_sum hpiece
      _ = ((Wset T y').card : ℝ) * Tb := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ NW T * Tb := mul_le_mul_of_nonneg_right (card_Wset T H.hRM8 hRM1 y') hT0
      _ = _ := by rw [hTb]; ring

end Frame

end WalkLocal
end CoreLean

end
