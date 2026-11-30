/-
The first-order Hölder bounds of `G'` for sources supported near `y'`, in the frame of the local sequence of a cube
(for the Hölder bound of `lem:walk-units`(iii), BALABAN_CORE.tex, `eq:unit-second-bounds`, second line).

* `near_src_gen`: `near_src` for a subadditive functional `Φ` and the rate `r` (the restrictions to the blocks which
  meet the support, at most `e^{r(8L + 2)}` farther, counted by `eq:summation` with `α = 1/2`);
* `M0_le`: `M₀` at a block meeting the `2a_{j(y')}`-neighbourhood of `y'` by the scale `j(y') + 1`;
* `hol_blk_val`, `hol_blk_valD`, `hol_blk_grad`: `holder_val` (plain and divergence sources) and
  `holder_grad`/`holder_Dbw` for sources in one block;
* `hol_near_val`, `hol_near_grad`, `hol_near_Dstar`: the same for sources supported within `2a_{j(y')}` of `y'`.
-/
import CoreLean.WalkUnitsSec2

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SFLocal LocalLaplacian InteriorSchauder
  SmallFieldDecay SmallFieldCoercivity SequenceOperators CompressedInverse SFBounds

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable [NeZero N]

/-- The constants of the first-order Hölder bounds are nonnegative. -/
lemma hol_consts (T : SeqDom) {δ α₁ β : ℝ} (hα : 0 ≤ α₁) (hβ0 : 0 < β) (hβ1 : β < 1) :
    0 ≤ Khv T N δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) β ∧ 0 ≤ Khb T N δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β := by
  have hc1 : 0 ≤ (T.toContSeq).c1 (1 / 2) δ := c1_nonneg' T δ
  have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
  constructor
  · unfold Khv C2 Ksfb CTh CF Ksf; have := KH_ge β hβ1; have := KD_ge β hβ0 hβ1; positivity
  · unfold Khb Cd C2 Ksfb CTh CF Ksf; have := KH_ge β hβ1; have := KD_ge β hβ0 hβ1
    have := KH_ge (1 / 2) (by norm_num); have := KD_ge (1 / 2) (by norm_num) (by norm_num); positivity

section Frame

variable {T : SeqDom} {X : Fin 4 → Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ} {α₁ : ℝ}
  {η : ℝ} {ΩD : Set (Site (SequenceAverages.N0 T))} {δ : ℝ}

set_option maxHeartbeats 6400000 in
/-- **`near_src` for a subadditive functional** `Φ` and a rate `r ≥ 0`: a bound `Φ(l) ≤ Ke^{-rd(y, w)}Λ` for the
sources `l` in the blocks `Δ(w)` which meet the `2a_{j(y')}`-neighbourhood of `y'` gives the bound
`Ke^{r(8L + 2)}e^{(1/2)δ(8L + 2)}c₁e^{-rd(y, y')}Λ` for the sources supported in this neighbourhood. -/
theorem near_src_gen {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) (Φ : (Site (SequenceAverages.N0 T) → Mat) → ℝ)
    {y y' : Site (SequenceAverages.N0 T)} (hy' : y' ∈ detB T.toDomSeq) {K r : ℝ} (hK : 0 ≤ K) (hr : 0 ≤ r)
    (hsub : ∀ F : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → Mat,
      Φ (∑ w ∈ detB T.toDomSeq, F w) ≤ ∑ w ∈ detB T.toDomSeq, Φ (F w))
    (hz : Φ 0 ≤ 0)
    (hblk : ∀ w ∈ detB T.toDomSeq, ∀ z, bc T.toDomSeq z = w →
      (dinf z y' : ℝ) < 2 * (T.L : ℝ) ^ (T.toDomSeq).sc y' →
      ∀ l : Site (SequenceAverages.N0 T) → Mat, (∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc w) w → l x' = 0) →
        ∀ Λ : ℝ, 0 ≤ Λ → (∀ x', hs (l x') ≤ Λ) → Φ l ≤ K * Real.exp (-(r * T.dF y w)) * Λ)
    {f : Site (SequenceAverages.N0 T) → Mat} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hfs : ∀ x', 2 * (T.L : ℝ) ^ (T.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → f x' = 0) (hfb : ∀ x', hs (f x') ≤ Λ) :
    Φ f ≤ K * Real.exp (r * (8 * T.L + 2)) *
      (Real.exp (1 / 2 * δ * (8 * T.L + 2)) * (T.toContSeq).c1 (1 / 2) δ) *
        Real.exp (-(r * T.dF y y')) * Λ := by
  classical
  have hδ := H.hδ0
  have hL1 : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  have hRM2 : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by have := H.hRM8; nlinarith
  have hdec : f = ∑ w ∈ detB T.toDomSeq, blkPart T.toDomSeq w f := (sum_blkPart T.toDomSeq f).symm
  rw [hdec]
  refine (hsub _).trans ?_
  set E := K * Real.exp (r * (8 * T.L + 2)) * Real.exp (-(r * T.dF y y')) * Λ with hEdef
  have hE0 : 0 ≤ E := by positivity
  have hterm : ∀ w ∈ detB T.toDomSeq, Φ (blkPart T.toDomSeq w f) ≤
      E * (Real.exp (1 / 2 * δ * (8 * T.L + 2)) * Real.exp (-(1 / 2 * δ * T.dF y' w))) := by
    intro w hw
    by_cases hz' : ∃ z, bc T.toDomSeq z = w ∧ f z ≠ 0
    · obtain ⟨z, hzw, hfz⟩ := hz'
      have hzy : (dinf z y' : ℝ) < 2 * (T.L : ℝ) ^ (T.toDomSeq).sc y' := by
        by_contra hc; push_neg at hc; exact hfz (hfs z hc)
      have h1 := dF_cube_le (S := T) hRM2 hzy
      have h2 := dF_bc_le (S := T) z
      rw [hzw] at h2
      have hdw : T.dF y' w ≤ 8 * T.L + 2 := by
        have := T.dF_triangle y' z w
        linarith
      have hb := hblk w hw z hzw hzy (blkPart T.toDomSeq w f) (blkPart_supp T.toDomSeq hw f) Λ hΛ (fun x' => by
        simp only [blkPart]; split_ifs
        · exact hfb x'
        · rw [SupportCont.hs_zero]; exact hΛ)
      refine hb.trans ?_
      have hE1 : Real.exp (-(r * T.dF y w)) ≤ Real.exp (r * (8 * T.L + 2)) * Real.exp (-(r * T.dF y y')) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have := T.dF_triangle y w y'
        have hs := T.dF_comm w y'
        have : r * T.dF y y' ≤ r * T.dF y w + r * (8 * T.L + 2) := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) hr
        linarith
      have hE2 : (1 : ℝ) ≤ Real.exp (1 / 2 * δ * (8 * T.L + 2)) * Real.exp (-(1 / 2 * δ * T.dF y' w)) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
      calc K * Real.exp (-(r * T.dF y w)) * Λ
          ≤ K * (Real.exp (r * (8 * T.L + 2)) * Real.exp (-(r * T.dF y y'))) * Λ := by gcongr
        _ = E * 1 := by rw [hEdef]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hE2 hE0
    · push_neg at hz'
      have h0 : blkPart T.toDomSeq w f = 0 := by
        funext z
        simp only [blkPart, Pi.zero_apply]
        split_ifs with hzw
        · exact hz' z hzw
        · rfl
      rw [h0]
      exact hz.trans (by positivity)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hsum := T.summation_fine (by norm_num : (0 : ℝ) < 1 / 2) hδ H.hRM1 hy'
  have hc0 : (0 : ℝ) ≤ Real.exp (1 / 2 * δ * (8 * T.L + 2)) := (Real.exp_pos _).le
  calc E * (Real.exp (1 / 2 * δ * (8 * T.L + 2)) *
        ∑ w ∈ detB T.toDomSeq, Real.exp (-(1 / 2 * δ * T.dF y' w)))
      ≤ E * (Real.exp (1 / 2 * δ * (8 * T.L + 2)) * (T.toContSeq).c1 (1 / 2) δ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hc0) hE0
    _ = _ := by rw [hEdef]; ring

/-- **`M₀` at a block meeting the `2a_{j(y')}`-neighbourhood of `y'`**, whose scale is at most `j(y') + 1`
(`near_scale_two`). -/
lemma M0_le {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) {w z y' : Site (SequenceAverages.N0 T)} (hzw : bc T.toDomSeq z = w)
    (hz : (dinf z y' : ℝ) < 2 * (T.L : ℝ) ^ (T.toDomSeq).sc y') {F G : ℝ} (hF : 0 ≤ F) (hG : 0 ≤ G) :
    M0 T (Csc T N) w F G ≤ 16 * T.L * Csc T N *
      ((T.L : ℝ) ^ (3 * ((T.toDomSeq).sc y' + 1)) * F + (T.L : ℝ) ^ (2 * ((T.toDomSeq).sc y' + 1)) * G) := by
  have hL1 : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
  have hsc : (T.toDomSeq).sc w ≤ (T.toDomSeq).sc y' + 1 := by
    rw [← hzw, sc_bc]; exact (near_scale_two T H.hRM8 hz.le).2
  have h3 : (T.L : ℝ) ^ (3 * (T.toDomSeq).sc w) ≤ (T.L : ℝ) ^ (3 * ((T.toDomSeq).sc y' + 1)) :=
    pow_le_pow_right₀ hL1 (by omega)
  have h2 : (T.L : ℝ) ^ (2 * (T.toDomSeq).sc w) ≤ (T.L : ℝ) ^ (2 * ((T.toDomSeq).sc y' + 1)) :=
    pow_le_pow_right₀ hL1 (by omega)
  unfold M0
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right h3 hF) (mul_le_mul_of_nonneg_right h2 hG))
    (by positivity)

set_option maxHeartbeats 3200000 in
/-- **`holder_val` for a plain source in one block.** -/
theorem hol_blk_val {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) {y w : Site (SequenceAverages.N0 T)} (hw : w ∈ detB T.toDomSeq)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ζ : Site (SequenceAverages.N0 T) → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ)
    (hZi : 0 ≤ Zi) (hζs : ∀ x, (T.L : ℝ) ^ (T.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
    (hζm : ∀ x x', (Blocks.d1 x x' : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y →
      |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β)
    {kk : ℕ} (hjk : (T.toDomSeq).sc y ≤ kk)
    {l : Site (SequenceAverages.N0 T) → Mat} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hl : ∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc w) w → l x' = 0) (hlb : ∀ x', hs (l x') ≤ Λ) :
    Transports.holderNorm T.L kk SmallPlaquettes.triv β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Gp' T.toDomSeq (cfgX X) W ΩD l x) ≤
      ((T.L : ℝ) ^ kk / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β * ((Zβ + Zi) *
        (Khv T N δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) β * ((T.L : ℝ) ^ (T.toDomSeq).sc y)⁻¹ *
          Real.exp (-(δ * T.dF y w)) * M0 T (Csc T N) w Λ 0)) := by
  have hfs : ∀ x, (T.L : ℝ) ^ (T.toDomSeq).sc w ≤ (dinf x w : ℝ) → l x = 0 := fun x hx =>
    hl x fun hm => absurd (dinf_lt_of_blk T hm) (not_lt.2 hx)
  have Hb := H.sfbHyp hw (f := l) (g := 0) (F := Λ) (G := 0) hΛ le_rfl hfs (fun μ x _ => rfl) hlb
    (fun μ x => by simp [hs, hs2, ntr])
  have ev : Gp' T.toDomSeq (cfgX X) W ΩD (l + Ds1L a1 (cfgX X) 0) = Gp' T.toDomSeq (cfgX X) W ΩD l := by
    rw [map_zero, add_zero]
  have b := Hb.holder_val hβ0 hβ1 0 ζ hZβ hZi hζs hζb hζm hjk
  simp only [ev] at b
  have ep : phiY T δ w y = δ * T.dF y w := rfl
  rw [ep] at b
  refine b.trans (le_of_eq ?_)
  unfold Khv
  ring

set_option maxHeartbeats 3200000 in
/-- **`holder_val` for a divergence source `D^*_{𝐔}(e_ν ⊗ l)`, `l` in one block.** -/
theorem hol_blk_valD {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) {y w : Site (SequenceAverages.N0 T)} (hw : w ∈ detB T.toDomSeq)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ζ : Site (SequenceAverages.N0 T) → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ)
    (hZi : 0 ≤ Zi) (hζs : ∀ x, (T.L : ℝ) ^ (T.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
    (hζm : ∀ x x', (Blocks.d1 x x' : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y →
      |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β)
    {kk : ℕ} (hjk : (T.toDomSeq).sc y ≤ kk) (ν : Fin 4)
    {l : Site (SequenceAverages.N0 T) → Mat} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hl : ∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc w) w → l x' = 0) (hlb : ∀ x', hs (l x') ≤ Λ) :
    Transports.holderNorm T.L kk SmallPlaquettes.triv β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Gp' T.toDomSeq (cfgX X) W ΩD
          (Ds1L a1 (cfgX X) (Pi.single (M := fun _ : Fin 4 => Site (SequenceAverages.N0 T) → Mat) ν l)) x) ≤
      ((T.L : ℝ) ^ kk / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β * ((Zβ + Zi) *
        (Khv T N δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) β * ((T.L : ℝ) ^ (T.toDomSeq).sc y)⁻¹ *
          Real.exp (-(δ * T.dF y w)) * M0 T (Csc T N) w 0 Λ)) := by
  have hgs : ∀ μ x, (T.L : ℝ) ^ (T.toDomSeq).sc w ≤ (dinf x w : ℝ) →
      Pi.single (M := fun _ : Fin 4 => Site (SequenceAverages.N0 T) → Mat) ν l μ x = 0 := fun μ x hx => by
    rcases eq_or_ne μ ν with rfl | hne
    · rw [Pi.single_eq_same]; exact hl x fun hm => absurd (dinf_lt_of_blk T hm) (not_lt.2 hx)
    · rw [Pi.single_eq_of_ne hne]; rfl
  have hgb : ∀ μ x, hs (Pi.single (M := fun _ : Fin 4 => Site (SequenceAverages.N0 T) → Mat) ν l μ x) ≤ Λ :=
    fun μ x => by
    rcases eq_or_ne μ ν with rfl | hne
    · rw [Pi.single_eq_same]; exact hlb x
    · rw [Pi.single_eq_of_ne hne]; simp only [Pi.zero_apply, RegularAverages.hs_zero']; exact hΛ
  have Hb := H.sfbHyp hw (f := 0) (F := 0) (G := Λ) le_rfl hΛ (fun x _ => rfl) hgs
    (fun x => by simp [hs, hs2, ntr]) hgb
  have ev : Gp' T.toDomSeq (cfgX X) W ΩD (0 + Ds1L a1 (cfgX X)
      (Pi.single (M := fun _ : Fin 4 => Site (SequenceAverages.N0 T) → Mat) ν l)) =
      Gp' T.toDomSeq (cfgX X) W ΩD
        (Ds1L a1 (cfgX X) (Pi.single (M := fun _ : Fin 4 => Site (SequenceAverages.N0 T) → Mat) ν l)) := by
    rw [zero_add]
  have b := Hb.holder_val hβ0 hβ1 0 ζ hZβ hZi hζs hζb hζm hjk
  simp only [ev] at b
  have ep : phiY T δ w y = δ * T.dF y w := rfl
  rw [ep] at b
  refine b.trans (le_of_eq ?_)
  unfold Khv
  ring

set_option maxHeartbeats 12800000 in
/-- **`holder_grad`/`holder_Dbw` for a plain source in one block**, either kind. -/
theorem hol_blk_grad {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) {y w : Site (SequenceAverages.N0 T)} (hw : w ∈ detB T.toDomSeq)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ζ : Site (SequenceAverages.N0 T) → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ)
    (hZi : 0 ≤ Zi) (hζs : ∀ x, (T.L : ℝ) ^ (T.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
    (hζm : ∀ x x', (Blocks.d1 x x' : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y →
      |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β)
    {kk : ℕ} (hjk : (T.toDomSeq).sc y ≤ kk) (b : Bool) (κ : Fin 4)
    {l : Site (SequenceAverages.N0 T) → Mat} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hl : ∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc w) w → l x' = 0) (hlb : ∀ x', hs (l x') ≤ Λ) :
    Transports.holderNorm T.L kk SmallPlaquettes.triv β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dd b (cfgX X) κ (Gp' T.toDomSeq (cfgX X) W ΩD l) x) ≤
      ((T.L : ℝ) ^ kk / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β * ((Zβ + Zi) *
        (Khb T N δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β * (((T.L : ℝ) ^ (T.toDomSeq).sc y)⁻¹ ^ 2 *
          Real.exp (-(δ * T.dF y w)) * M0 T (Csc T N) w Λ 0))) := by
  have hfs : ∀ x, (T.L : ℝ) ^ (T.toDomSeq).sc w ≤ (dinf x w : ℝ) → l x = 0 := fun x hx =>
    hl x fun hm => absurd (dinf_lt_of_blk T hm) (not_lt.2 hx)
  have Hb := H.sfbHyp hw (f := l) (g := 0) (F := Λ) (G := 0) hΛ le_rfl hfs (fun μ x _ => rfl) hlb
    (fun μ x => by simp [hs, hs2, ntr])
  have ev : Gp' T.toDomSeq (cfgX X) W ΩD (l + Ds1L a1 (cfgX X) 0) = Gp' T.toDomSeq (cfgX X) W ΩD l := by
    rw [map_zero, add_zero]
  have ep : phiY T δ w y = δ * T.dF y w := rfl
  set aj := (T.L : ℝ) ^ (T.toDomSeq).sc y
  have hr0 : 0 ≤ ((T.L : ℝ) ^ kk / aj) ^ β := by positivity
  have hM0 := Hb.M0_nonneg
  cases b
  · have h1 := Hb.holder_Dbw (fun k μ x => rfl) hβ0 hβ1 0 κ ζ hZβ hZi hζs hζb hζm hjk
    simp only [ev] at h1
    rw [ep] at h1
    exact h1
  · have h1 := Hb.holder_grad (fun k μ x => rfl) hβ0 hβ1 0 κ ζ hZβ hZi hζs hζb hζm hjk
    simp only [ev] at h1
    rw [ep] at h1
    rw [Dd_true]
    refine h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hr0)
    have hN0 : (0 : ℝ) ≤ Real.sqrt N := Real.sqrt_nonneg _
    have hα0 := H.hα0
    have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
    have hc1 : 0 ≤ (T.toContSeq).c1 (1 / 2) δ := c1_nonneg' T δ
    have hCd : 0 ≤ Cd T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) := by
      unfold Cd Ksfb CTh CF; have := KH_ge (1 / 2) (by norm_num); have := KD_ge (1 / 2) (by norm_num) (by norm_num)
      positivity
    have hC2 : 0 ≤ C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) := by unfold C2 Ksf CTh CF; positivity
    have hKs : 0 ≤ Ksfb (4 * N * (T.L : ℝ) ^ 4) β := by
      unfold Ksfb; have := KH_ge β hβ1; have := KD_ge β hβ0 hβ1; positivity
    have hCTh : 0 ≤ CTh T δ (Csc T N) := by unfold CTh CF; positivity
    have he8 := Real.exp_pos (8 * T.L * δ)
    have hX : 0 ≤ aj⁻¹ ^ 2 * Real.exp (-(δ * T.dF y w)) * M0 T (Csc T N) w Λ 0 := by positivity
    unfold Khb
    have hA : 0 ≤ (Cd T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) + 24 * α₁ * (T.L : ℝ) ^ 2 *
        C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4)) * (T.L : ℝ) ^ 2 * Real.exp (8 * T.L * δ) := by positivity
    have hB : 0 ≤ Ksfb (4 * N * (T.L : ℝ) ^ 4) β * CTh T δ (Csc T N) * (1 + 6 * α₁ * T.L) +
        16 * α₁ * (T.L : ℝ) ^ 4 * C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * Real.exp (8 * T.L * δ) := by positivity
    have hα8 : 0 ≤ 8 * α₁ * (T.L : ℝ) ^ 2 := by positivity
    have key : 2 * (Real.sqrt N * ((Cd T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) + 24 * α₁ * (T.L : ℝ) ^ 2 *
          C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4)) * ((T.L : ℝ) ^ 2 * aj⁻¹ ^ 2) *
          (Real.exp (8 * T.L * δ) * Real.exp (-(δ * T.dF y w))) * M0 T (Csc T N) w Λ 0)) +
        (Real.sqrt N * ((Ksfb (4 * N * (T.L : ℝ) ^ 4) β * CTh T δ (Csc T N) * (1 + 6 * α₁ * T.L) +
          16 * α₁ * (T.L : ℝ) ^ 4 * C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * Real.exp (8 * T.L * δ)) *
          aj⁻¹ ^ 2 * Real.exp (-(δ * T.dF y w)) * M0 T (Csc T N) w Λ 0) +
        2 * T.L * (Real.sqrt N * ((Cd T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) + 24 * α₁ * (T.L : ℝ) ^ 2 *
          C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4)) * ((T.L : ℝ) ^ 2 * aj⁻¹ ^ 2) *
          (Real.exp (8 * T.L * δ) * Real.exp (-(δ * T.dF y w))) * M0 T (Csc T N) w Λ 0))) =
        Real.sqrt N * ((2 + 2 * T.L) * ((Cd T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) + 24 * α₁ * (T.L : ℝ) ^ 2 *
          C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4)) * (T.L : ℝ) ^ 2 * Real.exp (8 * T.L * δ)) +
          (Ksfb (4 * N * (T.L : ℝ) ^ 4) β * CTh T δ (Csc T N) * (1 + 6 * α₁ * T.L) +
          16 * α₁ * (T.L : ℝ) ^ 4 * C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * Real.exp (8 * T.L * δ))) *
          (aj⁻¹ ^ 2 * Real.exp (-(δ * T.dF y w)) * M0 T (Csc T N) w Λ 0) := by ring
    rw [key]
    refine mul_le_mul_of_nonneg_right ?_ hX
    refine mul_le_mul_of_nonneg_left ?_ hN0
    nlinarith

/-- The functional `f ↦ ‖ζA f‖_β` is subadditive over finite sums, for a linear map `A`. -/
lemma hol_sub (A : Module.End ℂ (Site (SequenceAverages.N0 T) → Mat)) (L kk : ℕ) (β : ℝ)
    (ζ : Site (SequenceAverages.N0 T) → ℝ)
    (F : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → Mat) (s : Finset (Site (SequenceAverages.N0 T))) :
    Transports.holderNorm L kk SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • A (∑ w ∈ s, F w) x) ≤
      ∑ w ∈ s, Transports.holderNorm L kk SmallPlaquettes.triv β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • A (F w) x) := by
  have e : (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • A (∑ w ∈ s, F w) x) =
      (fun (_ : Unit) x => ∑ w ∈ s, ((ζ x : ℝ) : ℂ) • A (F w) x) := by
    funext _ x
    rw [map_sum, Finset.sum_apply, Finset.smul_sum]
  rw [e]
  exact holderNorm_sum_le T s (fun w x => ((ζ x : ℝ) : ℂ) • A (F w) x)

/-- The functional `f ↦ ‖ζA f‖_β` vanishes at `0`. -/
lemma hol_zero (A : Module.End ℂ (Site (SequenceAverages.N0 T) → Mat)) (L kk : ℕ) (β : ℝ)
    (ζ : Site (SequenceAverages.N0 T) → ℝ) :
    Transports.holderNorm L kk SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • A 0 x) ≤ 0 := by
  have h := hol_sub (T := T) A L kk β ζ (fun _ => 0) ∅
  simpa using h

set_option maxHeartbeats 6400000 in
/-- **`‖ζG'f‖_β`** for `f` supported within `2a_{j(y')}` of `y'`. -/
theorem hol_near_val {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) {y y' : Site (SequenceAverages.N0 T)} (hy' : y' ∈ detB T.toDomSeq)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ζ : Site (SequenceAverages.N0 T) → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ)
    (hZi : 0 ≤ Zi) (hζs : ∀ x, (T.L : ℝ) ^ (T.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
    (hζm : ∀ x x', (Blocks.d1 x x' : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y →
      |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β)
    {kk : ℕ} (hjk : (T.toDomSeq).sc y ≤ kk)
    {f : Site (SequenceAverages.N0 T) → Mat} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hfs : ∀ x', 2 * (T.L : ℝ) ^ (T.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → f x' = 0) (hfb : ∀ x', hs (f x') ≤ Λ) :
    Transports.holderNorm T.L kk SmallPlaquettes.triv β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Gp' T.toDomSeq (cfgX X) W ΩD f x) ≤
      ((T.L : ℝ) ^ kk / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β * ((Zβ + Zi) *
        (Khv T N δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) β * ((T.L : ℝ) ^ (T.toDomSeq).sc y)⁻¹ *
          (16 * T.L * Csc T N * (T.L : ℝ) ^ (3 * ((T.toDomSeq).sc y' + 1))))) *
        Real.exp (δ * (8 * T.L + 2)) * (Real.exp (1 / 2 * δ * (8 * T.L + 2)) * (T.toContSeq).c1 (1 / 2) δ) *
          Real.exp (-(δ * T.dF y y')) * Λ := by
  have hKv := (hol_consts T (N := N) (δ := δ) H.hα0 hβ0 hβ1).1
  have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
  refine near_src_gen H (fun f => Transports.holderNorm T.L kk SmallPlaquettes.triv β
      (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Gp' T.toDomSeq (cfgX X) W ΩD f x)) hy' (by positivity) H.hδ0.le
    (fun F => hol_sub (T := T) _ _ _ _ ζ F _) (hol_zero (T := T) _ _ _ _ ζ) ?_ hΛ hfs hfb
  intro w hw z hzw hzy l hl Λ' hΛ' hlb
  have hb := hol_blk_val H hw hβ0 hβ1 ζ hZβ hZi hζs hζb hζm hjk hΛ' hl hlb
  have hM := M0_le H hzw hzy hΛ' (le_refl (0 : ℝ))
  refine hb.trans ?_
  calc _ ≤ ((T.L : ℝ) ^ kk / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β * ((Zβ + Zi) *
        (Khv T N δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) β * ((T.L : ℝ) ^ (T.toDomSeq).sc y)⁻¹ *
          Real.exp (-(δ * T.dF y w)) * (16 * T.L * Csc T N *
            ((T.L : ℝ) ^ (3 * ((T.toDomSeq).sc y' + 1)) * Λ' +
              (T.L : ℝ) ^ (2 * ((T.toDomSeq).sc y' + 1)) * 0)))) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 6400000 in
/-- **`‖ζ𝒟G'f‖_β`** for `f` supported within `2a_{j(y')}` of `y'`, either kind. -/
theorem hol_near_grad {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) {y y' : Site (SequenceAverages.N0 T)} (hy' : y' ∈ detB T.toDomSeq)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ζ : Site (SequenceAverages.N0 T) → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ)
    (hZi : 0 ≤ Zi) (hζs : ∀ x, (T.L : ℝ) ^ (T.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
    (hζm : ∀ x x', (Blocks.d1 x x' : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y →
      |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β)
    {kk : ℕ} (hjk : (T.toDomSeq).sc y ≤ kk) (b : Bool) (κ : Fin 4)
    {f : Site (SequenceAverages.N0 T) → Mat} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hfs : ∀ x', 2 * (T.L : ℝ) ^ (T.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → f x' = 0) (hfb : ∀ x', hs (f x') ≤ Λ) :
    Transports.holderNorm T.L kk SmallPlaquettes.triv β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dd b (cfgX X) κ (Gp' T.toDomSeq (cfgX X) W ΩD f) x) ≤
      ((T.L : ℝ) ^ kk / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β * ((Zβ + Zi) *
        (Khb T N δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β * (((T.L : ℝ) ^ (T.toDomSeq).sc y)⁻¹ ^ 2 *
          (16 * T.L * Csc T N * (T.L : ℝ) ^ (3 * ((T.toDomSeq).sc y' + 1)))))) *
        Real.exp (δ * (8 * T.L + 2)) * (Real.exp (1 / 2 * δ * (8 * T.L + 2)) * (T.toContSeq).c1 (1 / 2) δ) *
          Real.exp (-(δ * T.dF y y')) * Λ := by
  have hKb := (hol_consts T (N := N) (δ := δ) H.hα0 hβ0 hβ1).2
  have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
  have e : (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dd b (cfgX X) κ (Gp' T.toDomSeq (cfgX X) W ΩD f) x) =
      (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • (DdL b (cfgX X) κ ∘ₗ Gp' T.toDomSeq (cfgX X) W ΩD) f x) := rfl
  rw [e]
  refine near_src_gen H (fun f => Transports.holderNorm T.L kk SmallPlaquettes.triv β
      (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • (DdL b (cfgX X) κ ∘ₗ Gp' T.toDomSeq (cfgX X) W ΩD) f x)) hy'
    (by positivity) H.hδ0.le (fun F => hol_sub (T := T) _ _ _ _ ζ F _) (hol_zero (T := T) _ _ _ _ ζ) ?_ hΛ hfs hfb
  intro w hw z hzw hzy l hl Λ' hΛ' hlb
  have hb := hol_blk_grad H hw hβ0 hβ1 ζ hZβ hZi hζs hζb hζm hjk b κ hΛ' hl hlb
  have hM := M0_le H hzw hzy hΛ' (le_refl (0 : ℝ))
  refine hb.trans ?_
  calc _ ≤ ((T.L : ℝ) ^ kk / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β * ((Zβ + Zi) *
        (Khb T N δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β * (((T.L : ℝ) ^ (T.toDomSeq).sc y)⁻¹ ^ 2 *
          Real.exp (-(δ * T.dF y w)) * (16 * T.L * Csc T N *
            ((T.L : ℝ) ^ (3 * ((T.toDomSeq).sc y' + 1)) * Λ' +
              (T.L : ℝ) ^ (2 * ((T.toDomSeq).sc y' + 1)) * 0))))) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 6400000 in
/-- **`‖ζG'𝒟'g‖_β`** for `g` supported in `Δ̃(y')`, either kind (the source as `D^*` of `g` or of the shifted
form, supported within `2a_{j(y')}` of `y'`, as in `near_Dstar`). -/
theorem hol_near_Dstar {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) {y y' : Site (SequenceAverages.N0 T)} (hy' : y' ∈ detB T.toDomSeq)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ζ : Site (SequenceAverages.N0 T) → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ)
    (hZi : 0 ≤ Zi) (hζs : ∀ x, (T.L : ℝ) ^ (T.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
    (hζm : ∀ x x', (Blocks.d1 x x' : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y →
      |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β)
    {kk : ℕ} (hjk : (T.toDomSeq).sc y ≤ kk)
    {g : Site (SequenceAverages.N0 T) → Mat} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hgs : ∀ x', (T.L : ℝ) ^ (T.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → g x' = 0) (hgb : ∀ x', hs (g x') ≤ Λ)
    (b' : Bool) (ν : Fin 4) :
    Transports.holderNorm T.L kk SmallPlaquettes.triv β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Gp' T.toDomSeq (cfgX X) W ΩD (Dd b' (cfgX X) ν g) x) ≤
      ((T.L : ℝ) ^ kk / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β * ((Zβ + Zi) *
        (Khv T N δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) β * ((T.L : ℝ) ^ (T.toDomSeq).sc y)⁻¹ *
          (16 * T.L * Csc T N * (T.L : ℝ) ^ (2 * ((T.toDomSeq).sc y' + 1))))) *
        Real.exp (δ * (8 * T.L + 2)) * (Real.exp (1 / 2 * δ * (8 * T.L + 2)) * (T.toContSeq).c1 (1 / 2) δ) *
          Real.exp (-(δ * T.dF y y')) * (2 * Λ) := by
  have hKv := (hol_consts T (N := N) (δ := δ) H.hα0 hβ0 hβ1).1
  have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
  have hAd0 : ∀ (W' : (Matrix (Fin N) (Fin N) ℂ)ˣ), Ad W' (0 : Mat) = 0 := fun W' => by
    simpa using Ad_smul W' (0 : ℂ) (0 : Mat)
  have hL1 : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  have ha1 : (1 : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y' := one_le_pow₀ hL1
  -- the source as a backward difference
  obtain ⟨g', hDg, hg's, hg'b⟩ : ∃ g' : Site (SequenceAverages.N0 T) → Mat,
      Dd b' (cfgX X) ν g = Dbw 1 (cfgX X) ν g' ∧
      (∀ x', 2 * (T.L : ℝ) ^ (T.toDomSeq).sc y' ≤ (dinf x' y' : ℝ) → g' x' = 0) ∧ ∀ x', hs (g' x') ≤ 2 * Λ := by
    cases b'
    · exact ⟨g, Dd_false _ _ _, fun x' hx' => hgs x' (by linarith),
        fun x' => by linarith [hgb x', hs_nonneg (g x')]⟩
    · refine ⟨fun z => -Ad (cfgX X ν z) (g (z + unit _ ν)), by rw [Dd_true, Dfw_eq_Dbw T], fun x' hx' => ?_,
        fun x' => ?_⟩
      · have h1 : dinf x' (x' + unit _ ν) ≤ 1 := by rw [dinf_comm]; exact SFBounds.dinf_add_unit' T x' ν
        have h2 := dinf_triangle x' (x' + unit _ ν) y'
        have h3 : (dinf x' y' : ℝ) ≤ 1 + (dinf (x' + unit _ ν) y' : ℝ) := by
          exact_mod_cast (by omega : dinf x' y' ≤ 1 + dinf (x' + unit _ ν) y')
        simp only [hgs (x' + unit _ ν) (by linarith), hAd0, neg_zero]
      · simp only []
        rw [SupportCont.hs_neg]
        exact (H.hs_Ad_fw ν x' _).trans (by linarith [hgb (x' + unit _ ν)])
  have hD : DbwL T (cfgX X) ν g' = Dbw 1 (cfgX X) ν g' := funext fun z => DbwL_apply T (cfgX X) ν g' z
  have e : (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Gp' T.toDomSeq (cfgX X) W ΩD (Dd b' (cfgX X) ν g) x) =
      (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • (Gp' T.toDomSeq (cfgX X) W ΩD ∘ₗ DbwL T (cfgX X) ν) g' x) := by
    rw [hDg, LinearMap.comp_apply, hD]
  rw [e]
  refine near_src_gen H (fun f => Transports.holderNorm T.L kk SmallPlaquettes.triv β
      (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • (Gp' T.toDomSeq (cfgX X) W ΩD ∘ₗ DbwL T (cfgX X) ν) f x)) hy'
    (by positivity) H.hδ0.le (fun F => hol_sub (T := T) _ _ _ _ ζ F _) (hol_zero (T := T) _ _ _ _ ζ) ?_ (by positivity) hg's hg'b
  intro w hw z hzw hzy l hl Λ' hΛ' hlb
  have e2 : (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • (Gp' T.toDomSeq (cfgX X) W ΩD ∘ₗ DbwL T (cfgX X) ν) l x) =
      (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Gp' T.toDomSeq (cfgX X) W ΩD
        (Ds1L a1 (cfgX X) (Pi.single (M := fun _ : Fin 4 => Site (SequenceAverages.N0 T) → Mat) ν l)) x) := rfl
  show Transports.holderNorm T.L kk SmallPlaquettes.triv β
      (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • (Gp' T.toDomSeq (cfgX X) W ΩD ∘ₗ DbwL T (cfgX X) ν) l x) ≤ _
  rw [e2]
  have hb := hol_blk_valD H hw hβ0 hβ1 ζ hZβ hZi hζs hζb hζm hjk ν hΛ' hl hlb
  have hM := M0_le H hzw hzy (le_refl (0 : ℝ)) hΛ'
  refine hb.trans ?_
  calc _ ≤ ((T.L : ℝ) ^ kk / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β * ((Zβ + Zi) *
        (Khv T N δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) β * ((T.L : ℝ) ^ (T.toDomSeq).sc y)⁻¹ *
          Real.exp (-(δ * T.dF y w)) * (16 * T.L * Csc T N *
            ((T.L : ℝ) ^ (3 * ((T.toDomSeq).sc y' + 1)) * 0 +
              (T.L : ℝ) ^ (2 * ((T.toDomSeq).sc y' + 1)) * Λ')))) := by gcongr
    _ = _ := by ring

end Frame

end WalkLocal
end CoreLean

end
