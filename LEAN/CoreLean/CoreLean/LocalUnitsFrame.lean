import CoreLean.RetainedUnitBondBounds
import CoreLean.WalkBondAd
import CoreLean.SupportContinuation
import CoreLean.Transports

/-! # The transports of two nearby configurations along a path

For `lem:local-units`(iii) the norms of `prop:divergence-operators` are formed with the transports of the frame
`V = (e^{iB'})^u` of `lem:cube-setting`, which agrees with the configuration `𝐔 = (e^{iB})^u` near the Dirichlet domain
only. On a path `γ` the transports of `e^{iB}` differ from the identity by `O(|γ|‖B‖)`:
`‖Ad_{e^{iB}(γ)}Z − Z‖ ≤ 2(e^{|γ|‖B‖} − 1)e^{|γ|‖B‖}‖Z‖` (`norm_Ad_W2_hol_sub`), from
`‖e^{iB}(γ) − 1‖ ≤ e^{|γ|‖B‖} − 1` (`W2_hol_sub_one`) and `‖e^{iB}(γ)⁻¹‖ ≤ e^{|γ|‖B‖}`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open LatticePaths AverageHolo RelativeAverage RegularAverages WalkLocal

variable {N : ℕ} [NeZero N] {n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The components of a `1`-form are bounded by its norm. -/
lemma norm_comp_le_form (B : Form1 N n) (μ : Fin 4) (x : Site n) : ‖B μ x‖ ≤ ‖B‖ :=
  (norm_le_pi_norm (B μ) x).trans (norm_le_pi_norm B μ)

/-- `e^{iB}` with the trivial gauge field is `W2 0 B`. -/
lemma W2_zero (B : Form1 N n) : W2 (0 : Form1 N n) B = moveC (oneC (N := N)) B := by
  unfold W2
  rw [moveC_zero]

/-- `‖e^{iB}(b)⁻¹‖ ≤ e^{‖B‖}` at every bond. -/
lemma norm_W2_val_inv_le (B : Form1 N n) (b : Bond n) :
    ‖((((W2 (0 : Form1 N n) B).val b)⁻¹ : GLN) : Mat)‖ ≤ Real.exp ‖B‖ := by
  rw [W2_zero]
  obtain ⟨x, μ, s⟩ := b
  cases s
  · simp only [Config.val, Bool.false_eq_true, ↓reduceIte, inv_inv, moveC, oneC, mul_one]
    exact (norm_expU_le _).trans (Real.exp_le_exp.2 (norm_comp_le_form B μ _))
  · simp only [Config.val, ↓reduceIte, moveC, oneC, mul_one]
    rw [expU_inv, expU_val]
    refine (norm_exp_le' _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_neg, norm_smul, Complex.norm_I, one_mul]
    exact norm_comp_le_form B μ x

/-- `‖e^{iB}(γ)⁻¹‖ ≤ e^{|γ|‖B‖}`. -/
lemma norm_W2_hol_inv_le (B : Form1 N n) : ∀ γ : List (Bond n),
    ‖((((W2 (0 : Form1 N n) B).hol γ)⁻¹ : GLN) : Mat)‖ ≤ Real.exp (γ.length * ‖B‖)
  | [] => by simp [Config.hol]
  | b :: γ => by
    rw [LatticePaths.hol_cons, mul_inv_rev, Units.val_mul]
    refine (norm_mul_le _ _).trans ?_
    have h1 := norm_W2_hol_inv_le B γ
    have h2 := norm_W2_val_inv_le B b
    calc _ ≤ Real.exp (γ.length * ‖B‖) * Real.exp ‖B‖ :=
          mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp ((b :: γ).length * ‖B‖) := by
          rw [← Real.exp_add]; congr 1; simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring

/-- **The transport of `e^{iB}` along a path is close to the identity**:
`‖Ad_{e^{iB}(γ)}Z − Z‖ ≤ 2(e^{|γ|‖B‖} − 1)e^{|γ|‖B‖}‖Z‖`. -/
lemma norm_Ad_W2_hol_sub (B : Form1 N n) (γ : List (Bond n)) (Z : Mat) :
    ‖Ad ((W2 (0 : Form1 N n) B).hol γ) Z - Z‖ ≤
      2 * (Real.exp (γ.length * ‖B‖) - 1) * Real.exp (γ.length * ‖B‖) * ‖Z‖ := by
  set W : GLN := (W2 (0 : Form1 N n) B).hol γ
  have h1 : ‖(W : Mat) - 1‖ ≤ Real.exp (γ.length * ‖B‖) - 1 := by
    have := W2_hol_sub_one (0 : Form1 N n) B γ
    simpa only [norm_zero, zero_add] using this
  have h2 : ‖((W⁻¹ : GLN) : Mat)‖ ≤ Real.exp (γ.length * ‖B‖) := norm_W2_hol_inv_le B γ
  have e : Ad W Z - Z = ((W : Mat) - 1) * Z * ((W⁻¹ : GLN) : Mat) +
      Z * ((W⁻¹ : GLN) : Mat) * (1 - (W : Mat)) := by
    unfold Ad
    have hWW : ((W⁻¹ : GLN) : Mat) * (W : Mat) = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [mul_sub, mul_one, mul_assoc Z, hWW, mul_one]
    noncomm_ring
  rw [e]
  have hn1 : ‖1 - (W : Mat)‖ = ‖(W : Mat) - 1‖ := norm_sub_rev _ _
  calc _ ≤ ‖((W : Mat) - 1) * Z * ((W⁻¹ : GLN) : Mat)‖ + ‖Z * ((W⁻¹ : GLN) : Mat) * (1 - (W : Mat))‖ :=
        norm_add_le _ _
    _ ≤ ‖(W : Mat) - 1‖ * ‖Z‖ * ‖((W⁻¹ : GLN) : Mat)‖ + ‖Z‖ * ‖((W⁻¹ : GLN) : Mat)‖ * ‖1 - (W : Mat)‖ := by
        gcongr
        · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = 2 * ‖(W : Mat) - 1‖ * ‖((W⁻¹ : GLN) : Mat)‖ * ‖Z‖ := by rw [hn1]; ring
    _ ≤ _ := by
        have hZ := norm_nonneg Z
        have hW0 := norm_nonneg ((W : Mat) - 1)
        have hi0 := norm_nonneg ((W⁻¹ : GLN) : Mat)
        have hE : 0 ≤ Real.exp (γ.length * ‖B‖) - 1 := by
          linarith [Real.one_le_exp (by positivity : (0 : ℝ) ≤ γ.length * ‖B‖)]
        gcongr

/-- A path in the sense of `Transports.IsPath` is a chain in the sense of `LatticePaths.Chain`. -/
lemma chain_of_isPath : ∀ (γ : List (Bond n)) (z : Site n), Transports.IsPath z γ → Chain z γ
  | [], _, _ => trivial
  | b :: γ, _, ⟨h1, h2⟩ => ⟨h1, chain_of_isPath γ b.plus h2⟩

/-- The `2(e^{ℓε} − 1)e^{ℓε}` bound is monotone in `‖B‖ ≤ ε`. -/
lemma norm_Ad_W2_hol_sub' (B : Form1 N n) {ε : ℝ} (hB : ‖B‖ ≤ ε) (γ : List (Bond n)) (Z : Mat) :
    ‖Ad ((W2 (0 : Form1 N n) B).hol γ) Z - Z‖ ≤
      2 * (Real.exp (γ.length * ε) - 1) * Real.exp (γ.length * ε) * ‖Z‖ := by
  refine (norm_Ad_W2_hol_sub B γ Z).trans ?_
  have hl : (0 : ℝ) ≤ γ.length := Nat.cast_nonneg _
  have h1 : Real.exp (γ.length * ‖B‖) ≤ Real.exp (γ.length * ε) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hB hl)
  have h0 : 0 ≤ Real.exp (γ.length * ‖B‖) - 1 := by
    linarith [Real.one_le_exp (by positivity : (0 : ℝ) ≤ γ.length * ‖B‖)]
  have hZ := norm_nonneg Z
  have h0' : 0 ≤ Real.exp (γ.length * ε) - 1 := by linarith
  gcongr

/-- **The transports of two nearby configurations of the same frame**: for `U = (e^{iB})^u`, `V = (e^{iB'})^u` with
`u` unitary and `‖B‖, ‖B'‖ ≤ ε`, `‖Ad_{U(γ)}Z − Ad_{V(γ)}Z‖ ≤ 4(e^{|γ|ε} − 1)e^{|γ|ε}‖Z‖` along every path. -/
lemma norm_Ad_hol_gauge_sub (u : Site n → GLN) (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (B B' : Form1 N n) {ε : ℝ} (hB : ‖B‖ ≤ ε) (hB' : ‖B'‖ ≤ ε) (γ : List (Bond n)) (z : Site n)
    (hγ : Chain z γ) (Z : Mat) :
    ‖Ad (((W2 (0 : Form1 N n) B).gauge u).hol γ) Z - Ad (((W2 (0 : Form1 N n) B').gauge u).hol γ) Z‖ ≤
      4 * (Real.exp (γ.length * ε) - 1) * Real.exp (γ.length * ε) * ‖Z‖ := by
  rw [hol_gauge _ u γ z hγ, hol_gauge _ u γ z hγ, Ad_mul, Ad_mul, Ad_mul, Ad_mul, ← Ad_sub,
    SupportCont.opNorm_Ad_unitary (hu z)]
  set Z' := Ad (u (endpt z γ))⁻¹ Z
  have hZ' : ‖Z'‖ = ‖Z‖ := by
    have hinv : (((u (endpt z γ))⁻¹ : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
      SupportCont.unitary_inv (hu (endpt z γ))
    exact SupportCont.opNorm_Ad_unitary hinv Z
  have e : Ad ((W2 (0 : Form1 N n) B).hol γ) Z' - Ad ((W2 (0 : Form1 N n) B').hol γ) Z' =
      (Ad ((W2 (0 : Form1 N n) B).hol γ) Z' - Z') - (Ad ((W2 (0 : Form1 N n) B').hol γ) Z' - Z') := by abel
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have h1 := norm_Ad_W2_hol_sub' B hB γ Z'
  have h2 := norm_Ad_W2_hol_sub' B' hB' γ Z'
  rw [hZ'] at h1 h2
  linarith

omit [NeZero N] in
/-- The transport along a path reads the bond values of the path only. -/
lemma hol_congr (U V : Config N n) (γ : List (Bond n)) (h : ∀ b ∈ γ, U.val b = V.val b) :
    U.hol γ = V.hol γ := by
  unfold Config.hol
  rw [List.map_congr_left h]

/-- The restriction of a `1`-form to the bonds with both ends in `Q` (`0` on the other bonds). -/
def restrictQ (Q : Set (Site n)) (B : Form1 N n) : Form1 N n := by
  classical
  exact fun μ x => if x ∈ Q ∧ x + unit n μ ∈ Q then B μ x else 0

omit [NeZero N] in
/-- `‖B_Q‖ ≤ ε` if `‖B‖ ≤ ε` on the bonds of `Q`. -/
lemma norm_restrictQ_le (Q : Set (Site n)) (B : Form1 N n) {ε : ℝ} (hε : 0 ≤ ε)
    (hB : ∀ μ x, x ∈ Q → x + unit n μ ∈ Q → ‖B μ x‖ ≤ ε) : ‖restrictQ Q B‖ ≤ ε := by
  classical
  refine (pi_norm_le_iff_of_nonneg hε).2 fun μ => (pi_norm_le_iff_of_nonneg hε).2 fun x => ?_
  unfold restrictQ
  split_ifs with h
  · exact hB μ x h.1 h.2
  · simpa using hε

/-- On a bond with both ends in `Q`, `(e^{iB})^u` and `(e^{iB_Q})^u` agree. -/
lemma val_gauge_restrictQ (u : Site n → GLN) (Q : Set (Site n)) (B : Form1 N n) (b : Bond n)
    (hb : b.site ∈ Q ∧ b.plus ∈ Q) :
    ((W2 (0 : Form1 N n) B).gauge u).val b = ((W2 (0 : Form1 N n) (restrictQ Q B)).gauge u).val b := by
  classical
  rw [Config.val_gauge, Config.val_gauge, W2_zero, W2_zero]
  congr 2
  obtain ⟨x, μ, s⟩ := b
  cases s
  · have hx : x - unit n μ ∈ Q := by simpa [Bond.plus] using hb.2
    have hx' : x - unit n μ + unit n μ ∈ Q := by rw [sub_add_cancel]; exact hb.1
    simp only [Config.val, Bool.false_eq_true, ↓reduceIte, moveC, oneC, restrictQ, if_pos (And.intro hx hx')]
  · have hx : x + unit n μ ∈ Q := by simpa [Bond.plus] using hb.2
    simp only [Config.val, ↓reduceIte, moveC, oneC, restrictQ, if_pos (And.intro hb.1 hx)]

/-- **The localized frame comparison**: if `U = (e^{iB})^u`, `V = (e^{iB'})^u` on the bonds of `Q`, `u` unitary,
`‖B‖, ‖B'‖ ≤ ε` there, and the bonds of the path `γ` from `z` have both ends in `Q`, then
`‖Ad_{U(γ)}Z − Ad_{V(γ)}Z‖ ≤ 4(e^{|γ|ε} − 1)e^{|γ|ε}‖Z‖`. -/
lemma norm_Ad_hol_frame_sub (U V : Config N n) (u : Site n → GLN)
    (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) (Q : Set (Site n)) (B B' : Form1 N n)
    {ε : ℝ} (hε : 0 ≤ ε) (hB : ∀ μ x, x ∈ Q → x + unit n μ ∈ Q → ‖B μ x‖ ≤ ε)
    (hB' : ∀ μ x, x ∈ Q → x + unit n μ ∈ Q → ‖B' μ x‖ ≤ ε)
    (hU : ∀ b : Bond n, b.site ∈ Q ∧ b.plus ∈ Q → U.val b = ((W2 (0 : Form1 N n) B).gauge u).val b)
    (hV : ∀ b : Bond n, b.site ∈ Q ∧ b.plus ∈ Q → V.val b = ((W2 (0 : Form1 N n) B').gauge u).val b)
    (γ : List (Bond n)) (z : Site n) (hγ : Chain z γ) (hγQ : ∀ b ∈ γ, b.site ∈ Q ∧ b.plus ∈ Q) (Z : Mat) :
    ‖Ad (U.hol γ) Z - Ad (V.hol γ) Z‖ ≤ 4 * (Real.exp (γ.length * ε) - 1) * Real.exp (γ.length * ε) * ‖Z‖ := by
  have e1 : U.hol γ = ((W2 (0 : Form1 N n) (restrictQ Q B)).gauge u).hol γ :=
    hol_congr _ _ γ fun b hb => (hU b (hγQ b hb)).trans (val_gauge_restrictQ u Q B b (hγQ b hb))
  have e2 : V.hol γ = ((W2 (0 : Form1 N n) (restrictQ Q B')).gauge u).hol γ :=
    hol_congr _ _ γ fun b hb => (hV b (hγQ b hb)).trans (val_gauge_restrictQ u Q B' b (hγQ b hb))
  rw [e1, e2]
  exact norm_Ad_hol_gauge_sub u hu _ _ (norm_restrictQ_le Q B hε hB) (norm_restrictQ_le Q B' hε hB') γ z hγ Z

end RetainedUnit
end CoreLean

end
