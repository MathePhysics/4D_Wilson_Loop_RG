module

public import CoreLean.LocalUnitsFrame
public import CoreLean.LocalUnitsUnits
public import CoreLean.RetainedGlobalHolder

@[expose] public section

/-! # `lem:local-units`(iii): the configurations of the cube frame

In `retained_cube_pair_setting_reblock`, `𝐔 = e^{iX}U'` on the bonds of `□̃⁵` and the frame is `V = e^{i·truncD X}U'`,
with `U' = 1^u`, `X = Ad_uB`, `u` with values in `G`. Both are gauge transforms by `u` of `e^{iB}` and `e^{i·truncD B}`
(`frame_V_eq`, `frame_U_val`), so their transports along paths in `□̃⁵` are compared by `norm_Ad_hol_frame_sub`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal RetainedUnit
  RelativeAverage AverageHolo Transports

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- `truncD` commutes with `Ad_u`. -/
lemma truncD_AdF1 (T : SeqDom) (D : Set (Site (SequenceAverages.N0 T))) (u : Site (SequenceAverages.N0 T) → GLN)
    (B : Form1 N (SequenceAverages.N0 T)) : truncD T D (AdF1 u B) = AdF1 u (truncD T D B) := by
  funext μ x
  by_cases hx : x ∈ nearD T D <;> simp [truncD, AdF1, hx, Ad]

/-- **The frame of the cube setting is `(e^{i·truncD B})^u`.** -/
lemma frame_V_eq (T : SeqDom) (D : Set (Site (SequenceAverages.N0 T))) (u : Site (SequenceAverages.N0 T) → GLN)
    (B : Form1 N (SequenceAverages.N0 T)) :
    moveC ((oneC (N := N)).gauge u) (truncD T D (AdF1 u B)) = (W2 (0 : Form1 N _) (truncD T D B)).gauge u := by
  rw [truncD_AdF1, W2_zero]
  exact moveC_gauge (oneC (N := N)) u (truncD T D B)

/-- **On the bonds of `Q` the configuration is `(e^{iB})^u`**, given `𝐔 = e^{iAd_uB}1^u` there. -/
lemma frame_U_val {n : ℕ} [NeZero n] (U : Config N n) (u : Site n → GLN) (B : Form1 N n) (Q : Set (Site n))
    (hU : ∀ μ x, x ∈ Q → x + unit n μ ∈ Q → U μ x = moveC ((oneC (N := N)).gauge u) (AdF1 u B) μ x)
    (b : Bond n) (hb : b.site ∈ Q ∧ b.plus ∈ Q) : U.val b = ((W2 (0 : Form1 N n) B).gauge u).val b := by
  have e : (W2 (0 : Form1 N n) B).gauge u = moveC ((oneC (N := N)).gauge u) (AdF1 u B) := by
    rw [W2_zero]
    exact (moveC_gauge (oneC (N := N)) u B).symm
  rw [e]
  obtain ⟨x, μ, s⟩ := b
  cases s
  · have hx : x - unit n μ ∈ Q := by simpa [Bond.plus] using hb.2
    have hx' : x - unit n μ + unit n μ ∈ Q := by rw [sub_add_cancel]; exact hb.1
    simp only [Config.val, Bool.false_eq_true, ↓reduceIte]
    rw [hU μ _ hx hx']
  · have hx : x + unit n μ ∈ Q := by simpa [Bond.plus] using hb.2
    simp only [Config.val, ↓reduceIte]
    exact hU μ x hb.1 hx

open Classical in
/-- **The local Hölder norm of `h·F` at the frame `V`** (`eq:local-holder-norm` with the transports of `V`): at the
points of `𝐁` whose cube meets `{h ≠ 0}`, `‖F‖ ≤ a_F`, the modulus of `F` with the transports of `U` is at most
`h_F`, the transports of `V` and `U` differ by `c`, the oscillation of `h` is at most `m` (each with the factor
`(|x − x'|₁/a_y)^β`); then the norm is at most `M` if `w(y)a_y^{-σ}(a_F + c a_F + h_F + m a_F) ≤ M` there. -/
lemma holder_cutoff_le {T : SeqDom} {ι : Type} [Finite ι] (U V : Config N (SequenceAverages.N0 T))
    (w : Bp T → ℝ) (hw : ∀ y, 0 ≤ w y) (β σ : ℝ) (F : ι → Site (SequenceAverages.N0 T) → Mat)
    (h : Site (SequenceAverages.N0 T) → ℝ) (hh0 : ∀ x, 0 ≤ h x) (hh1 : ∀ x, h x ≤ 1)
    (aF hF c m : Bp T → ℝ) (haF : ∀ y, 0 ≤ aF y) (hhF : ∀ y, 0 ≤ hF y) (hc : ∀ y, 0 ≤ c y)
    (hm : ∀ y, 0 ≤ m y) {M : ℝ} (hM : 0 ≤ M)
    (hVal : ∀ (y : Bp T) i x, (∃ z, Blocks.dinf z y.1 < T.L ^ T.toDomSeq.sc y.1 ∧ h z ≠ 0) →
      Blocks.dinf x y.1 < T.L ^ T.toDomSeq.sc y.1 → ‖F i x‖ ≤ aF y)
    (hU : ∀ (y : Bp T) i x x' (γ : List (Bond (SequenceAverages.N0 T))),
      (∃ z, Blocks.dinf z y.1 < T.L ^ T.toDomSeq.sc y.1 ∧ h z ≠ 0) →
      Blocks.dinf x y.1 < T.L ^ T.toDomSeq.sc y.1 → Blocks.dinf x' y.1 < T.L ^ T.toDomSeq.sc y.1 →
      x ≠ x' → Blocks.d1 x x' ≤ T.L ^ T.toDomSeq.sc y.1 → IsShortest x x' γ →
      ‖Ad (U.hol γ) (F i x') - F i x‖ ≤ ((Blocks.d1 x x' : ℝ) / aB T y) ^ β * hF y)
    (hUV : ∀ (y : Bp T) x x' (γ : List (Bond (SequenceAverages.N0 T))),
      (∃ z, Blocks.dinf z y.1 < T.L ^ T.toDomSeq.sc y.1 ∧ h z ≠ 0) →
      Blocks.dinf x y.1 < T.L ^ T.toDomSeq.sc y.1 → Blocks.dinf x' y.1 < T.L ^ T.toDomSeq.sc y.1 →
      x ≠ x' → Blocks.d1 x x' ≤ T.L ^ T.toDomSeq.sc y.1 → IsShortest x x' γ → ∀ Z : Mat,
      ‖Ad (V.hol γ) Z - Ad (U.hol γ) Z‖ ≤ ((Blocks.d1 x x' : ℝ) / aB T y) ^ β * c y * ‖Z‖)
    (hosc : ∀ (y : Bp T) x x', (∃ z, Blocks.dinf z y.1 < T.L ^ T.toDomSeq.sc y.1 ∧ h z ≠ 0) →
      Blocks.dinf x y.1 < T.L ^ T.toDomSeq.sc y.1 → Blocks.dinf x' y.1 < T.L ^ T.toDomSeq.sc y.1 →
      x ≠ x' → Blocks.d1 x x' ≤ T.L ^ T.toDomSeq.sc y.1 →
      |h x' - h x| ≤ ((Blocks.d1 x x' : ℝ) / aB T y) ^ β * m y)
    (hTot : ∀ y : Bp T, (∃ z, Blocks.dinf z y.1 < T.L ^ T.toDomSeq.sc y.1 ∧ h z ≠ 0) →
      w y * (a0 T * aB T y) ^ (-σ) * (aF y + (c y * aF y + hF y + m y * aF y)) ≤ M) :
    landauLocalHolderNorm V w β σ (fun i x => ((h x : ℝ) : ℂ) • F i x) ≤ M := by
  let Y : Bp T → Prop := fun y => ∃ z, Blocks.dinf z y.1 < T.L ^ T.toDomSeq.sc y.1 ∧ h z ≠ 0
  have hnorm (x : Site (SequenceAverages.N0 T)) (X : Mat) : ‖((h x : ℝ) : ℂ) • X‖ = h x * ‖X‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hh0 x)]
  have hzero (y : Bp T) (hy : ¬ Y y) (x : Site (SequenceAverages.N0 T))
      (hx : Blocks.dinf x y.1 < T.L ^ T.toDomSeq.sc y.1) : h x = 0 := by
    by_contra h0
    exact hy ⟨x, hx, h0⟩
  refine WalkLocal.retained_local_holder_norm_le V w hw β σ _
    (fun y => if Y y then aF y else 0) (fun y => if Y y then c y * aF y + hF y + m y * aF y else 0) M
    (fun y => by
      split_ifs
      · exact haF y
      · exact le_rfl)
    (fun y => by
      split_ifs
      · exact add_nonneg (add_nonneg (mul_nonneg (hc y) (haF y)) (hhF y)) (mul_nonneg (hm y) (haF y))
      · exact le_rfl) ?_ ?_ ?_
  · intro y i x hx
    show ‖((h x : ℝ) : ℂ) • F i x‖ ≤ _
    rw [hnorm]
    split_ifs with hy
    · exact (mul_le_of_le_one_left (norm_nonneg _) (hh1 x)).trans (hVal y i x hy hx)
    · rw [hzero y hy x hx, zero_mul]
  · intro y i x x' γ hx hx' hne hd hp
    show ‖Ad (V.hol γ) (((h x' : ℝ) : ℂ) • F i x') - ((h x : ℝ) : ℂ) • F i x‖ ≤ _
    have ht : 0 ≤ ((Blocks.d1 x x' : ℝ) / aB T y) ^ β :=
      Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (aB_pos T y).le) _
    split_ifs with hy
    · rw [Ad_smul]
      have e : ((h x' : ℝ) : ℂ) • Ad (V.hol γ) (F i x') - ((h x : ℝ) : ℂ) • F i x =
          ((h x' : ℝ) : ℂ) • (Ad (V.hol γ) (F i x') - Ad (U.hol γ) (F i x')) +
            ((h x' : ℝ) : ℂ) • (Ad (U.hol γ) (F i x') - F i x) + ((h x' - h x : ℝ) : ℂ) • F i x := by
        push_cast
        module
      rw [e]
      have h1 := hUV y x x' γ hy hx hx' hne hd hp (F i x')
      have h2 := hU y i x x' γ hy hx hx' hne hd hp
      have h3 := hosc y x x' hy hx hx' hne hd
      have hF1 := hVal y i x' hy hx'
      have hF2 := hVal y i x hy hx
      have hh := hh1 x'
      have hh' := hh0 x'
      calc _ ≤ ‖((h x' : ℝ) : ℂ) • (Ad (V.hol γ) (F i x') - Ad (U.hol γ) (F i x'))‖ +
            ‖((h x' : ℝ) : ℂ) • (Ad (U.hol γ) (F i x') - F i x)‖ + ‖((h x' - h x : ℝ) : ℂ) • F i x‖ :=
            norm_add₃_le
        _ ≤ ((Blocks.d1 x x' : ℝ) / aB T y) ^ β * c y * aF y + ((Blocks.d1 x x' : ℝ) / aB T y) ^ β * hF y +
            ((Blocks.d1 x x' : ℝ) / aB T y) ^ β * m y * aF y := by
            rw [hnorm, hnorm, norm_smul, Complex.norm_real, Real.norm_eq_abs]
            refine add_le_add (add_le_add ?_ ?_) ?_
            · calc h x' * ‖Ad (V.hol γ) (F i x') - Ad (U.hol γ) (F i x')‖
                  ≤ 1 * (((Blocks.d1 x x' : ℝ) / aB T y) ^ β * c y * ‖F i x'‖) :=
                    mul_le_mul hh h1 (norm_nonneg _) zero_le_one
                _ ≤ _ := by
                    rw [one_mul]
                    exact mul_le_mul_of_nonneg_left hF1 (mul_nonneg ht (hc y))
            · exact (mul_le_of_le_one_left (norm_nonneg _) hh).trans h2
            · exact mul_le_mul h3 hF2 (norm_nonneg _) (mul_nonneg ht (hm y))
        _ = _ := by ring
    · rw [hzero y hy x hx, hzero y hy x' hx']
      simp [Ad]
  · intro y
    split_ifs with hy
    · exact hTot y hy
    · rw [zero_add, mul_zero]
      exact hM

end WalkFamilies
end CoreLean

end
