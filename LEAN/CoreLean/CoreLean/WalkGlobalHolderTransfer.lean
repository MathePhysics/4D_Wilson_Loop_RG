import CoreLean.WalkDirichletWideHolderCompare
import CoreLean.WalkClippedVectorMixedHolder

/-! Passing from the block-scale cutoff Hölder norm to the largest scale. -/

namespace CoreLean.WalkLocal

open Lattices SmallFieldBlocks SFBounds Transports
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 1700000 in
/-- For unitary transports, short pairs are controlled by the seminorm
at the original scale and long pairs by the supremum of the field. -/
theorem holderNorm_global_of_block {N n : ℕ} [NeZero n] {ι : Type*} [Finite ι]
    (U : Config N n) (L j k : ℕ) (hL : 0 < L) {β H F : ℝ} (hβ : 0 ≤ β) (hH : 0 ≤ H) (hF : 0 ≤ F)
    (hT : ∀ (path : List (Bond n)) (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (U.hol path) Z‖ ≤ ‖Z‖)
    (f : ι → Site n → Matrix (Fin N) (Fin N) ℂ)
    (hLocal : holderNorm L j U β f ≤ H) (hSup : ∀ i x, ‖f i x‖ ≤ F) :
    holderNorm L k U β f ≤ (((L : ℝ) ^ k) / ((L : ℝ) ^ j)) ^ β * (H + 2 * F) := by
  let a := (L : ℝ) ^ j
  let b := (L : ℝ) ^ k
  let C := (b / a) ^ β
  have hLr : 0 < (L : ℝ) := by exact_mod_cast hL
  have ha : 0 < a := pow_pos hLr _
  have hb : 0 < b := pow_pos hLr _
  have hC : 0 ≤ C := (Real.rpow_pos_of_pos (div_pos hb ha) _).le
  change holderNorm L k U β f ≤ C * (H + 2 * F)
  refine (holderNorm_le_iff (by positivity : 0 ≤ C * (H + 2 * F))).2 ?_
  intro i x z path hxz _ hp
  let d := (Blocks.d1 x z : ℝ)
  have hd : 0 < d := by dsimp only [d]; exact_mod_cast Transports.d1_pos hxz
  let t := d / a
  have ht : 0 < t := div_pos hd ha
  have hScale : (d / b) ^ (-β) = C * t ^ (-β) := by
    have ha' := (Real.rpow_pos_of_pos ha β).ne'
    have hb' := (Real.rpow_pos_of_pos hb β).ne'
    have hd' := (Real.rpow_pos_of_pos hd β).ne'
    dsimp only [C, t]
    rw [Real.div_rpow hd.le hb.le, Real.div_rpow hb.le ha.le, Real.div_rpow hd.le ha.le,
      Real.rpow_neg hd.le, Real.rpow_neg hb.le, Real.rpow_neg ha.le]
    field_simp [ha', hb', hd']
  change (d / b) ^ (-β) * ‖Ad (U.hol path) (f i z) - f i x‖ ≤ _
  rw [hScale, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  by_cases hshort : Blocks.d1 x z ≤ L ^ j
  · exact (le_holderNorm i hxz hshort hp).trans (hLocal.trans (le_add_of_nonneg_right (by positivity)))
  · have hd' : a ≤ d := by dsimp only [a, d]; exact_mod_cast (lt_of_not_ge hshort).le
    have ht₁ : 1 ≤ t := (one_le_div ha).2 hd'
    have htβ : t ^ (-β) ≤ 1 := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le ht₁ (neg_nonpos.mpr hβ)
    have hD : ‖Ad (U.hol path) (f i z) - f i x‖ ≤ 2 * F := by
      exact (norm_sub_le _ _).trans ((add_le_add ((hT path _).trans (hSup i z)) (hSup i x)).trans_eq (by ring))
    exact (mul_le_of_le_one_left (norm_nonneg _) htβ).trans (hD.trans (le_add_of_nonneg_left hH))

set_option maxHeartbeats 2400000 in
/-- A cutoff scalar field controls its supremum at the block scale.
Its global Hölder norm in the real background transports has the
corresponding ratio of the two spacings. -/
theorem retained_scalar_cutoff_holder_global {N : ℕ} [NeZero N] (S : SeqDom) (G : GaugeGroup N)
    {D : Set (Site (SequenceAverages.N0 S))} (hWide : WideDom S D)
    (hRM : 3 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (U₀ : Config N (SequenceAverages.N0 S)) (hU₀ : LatticeKappa.IsGField G U₀)
    (A : Form1 N (SequenceAverages.N0 S)) {α : ℝ} (hα₀ : 0 ≤ α) (hα : 32 * (S.L : ℝ) * α ≤ 1)
    (hA : RegCovFieldOn S (nearD S D) U₀ A α)
    (y : Bp S) (hSize : 2 * S.L ^ S.toDomSeq.sc y.1 < SequenceAverages.N0 S)
    {β H : ℝ} (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hH : 0 ≤ H)
    (f : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)
    (hSupp : ∀ x, S.L ^ S.toDomSeq.sc y.1 ≤ Blocks.dinf x y.1 → f x = 0)
    (hLocal : let V : Config N (SequenceAverages.N0 S) :=
        fun μ x => expU (Complex.I • truncD S D A μ x) * U₀ μ x
      holderNorm S.L (S.toDomSeq.sc y.1) V β (fun (_ : Unit) x => f x) ≤ H) :
    let V : Config N (SequenceAverages.N0 S) :=
      fun μ x => expU (Complex.I • truncD S D A μ x) * U₀ μ x
    let j := S.toDomSeq.sc y.1
    holderNorm S.L j V β (fun (_ : Unit) x => f x) + ‖f‖ ≤ 2 * H ∧
    holderNorm S.L S.k U₀ β (fun (_ : Unit) x => f x) ≤
      (((S.L : ℝ) ^ S.k) / ((S.L : ℝ) ^ j)) ^ β * (4 * H) := by
  intro V j
  have hSup (x) : ‖f x‖ ≤ H :=
    (holderNorm_dominates_sup_on_block y V hβ hSize f hSupp x).trans hLocal
  have hNorm : ‖f‖ ≤ H := (pi_norm_le_iff_of_nonneg hH).2 hSup
  have hL : (0 : ℝ) ≤ S.L := Nat.cast_nonneg _
  have hαF : 12 * (S.L : ℝ) * α ≤ 1 := by linarith only [hα, mul_nonneg hL hα₀]
  have hcmp := (retained_walk_holder_compare_truncD S G hWide hRM U₀ hU₀ A hα₀ hα hA y hβ₁ hH f hSup hSupp).2
  have hReal : holderNorm S.L j U₀ β (fun (_ : Unit) x => f x) ≤ 2 * H := by
    exact (hcmp.trans (add_le_add hLocal (mul_le_of_le_one_left hH hαF))).trans_eq (by ring)
  have hUnit (μ x) : (U₀ μ x : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    G.unitary _ (hU₀ μ x)
  have hPath (path : List (Bond (SequenceAverages.N0 S))) (Z : Matrix (Fin N) (Fin N) ℂ) :
      ‖Ad (U₀.hol path) Z‖ ≤ ‖Z‖ := (SupportCont.opNorm_Ad_unitary (hol_unitary U₀ hUnit path) _).le
  refine ⟨(add_le_add hLocal hNorm).trans_eq (by ring), ?_⟩
  exact (holderNorm_global_of_block U₀ S.L j S.k S.Lpos hβ (by positivity) hH hPath
    (fun (_ : Unit) x => f x) hReal (fun _ x => hSup x)).trans_eq (by ring)

/-- The largest-scale multiplier equals the inverse physical block
spacing raised to the Hölder exponent. -/
theorem holder_global_spacing_factor (S : SeqDom) (y : Bp S) (β : ℝ) :
    (((S.L : ℝ) ^ S.k) / aB S y) ^ β = (SequenceAverages.a0 S * aB S y) ^ (-β) := by
  have ha := aB_pos S y
  have hb : 0 < (S.L : ℝ) ^ S.k := pow_pos (by exact_mod_cast S.Lpos) _
  have hs : 0 < SequenceAverages.a0 S * aB S y := mul_pos (SequenceAverages.a0_pos S) ha
  have he : ((S.L : ℝ) ^ S.k) / aB S y = (SequenceAverages.a0 S * aB S y)⁻¹ := by
    dsimp only [SequenceAverages.a0, eta]
    field_simp [ha.ne', hb.ne']
  rw [he, Real.inv_rpow hs.le, Real.rpow_neg hs.le]

/-- Transport comparison for local inputs and for local and global
cutoff outputs on the same retained configuration. -/
def RetainedWalkHolderTransferClaims {N : ℕ} [NeZero N]
    (S : SeqDom) (U₀ V : Config N (SequenceAverages.N0 S)) : Prop :=
  ∀ (y : Bp S) (β : ℝ), 0 ≤ β → β ≤ 1 →
  ∀ (f : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ),
    (∀ x, S.L ^ S.toDomSeq.sc y.1 ≤ Blocks.dinf x y.1 → f x = 0) →
    let j := S.toDomSeq.sc y.1
    let h := SequenceAverages.a0 S * aB S y
    let v := fun (_ : Unit) x => f x
    (∀ F H : ℝ, 0 ≤ F → (∀ x, ‖f x‖ ≤ F) → holderNorm S.L j U₀ β v ≤ H →
      holderNorm S.L j V β v ≤ H + F) ∧
    (∀ H : ℝ, 0 ≤ H → holderNorm S.L j V β v ≤ H →
      holderNorm S.L j V β v + ‖f‖ ≤ 2 * H ∧
      holderNorm S.L S.k U₀ β v ≤ h ^ (-β) * (4 * H)) ∧
    (∀ H : ℝ, 0 ≤ H → holderNorm S.L j U₀ β v ≤ H →
      holderNorm S.L j U₀ β v + ‖f‖ ≤ 2 * H ∧
      holderNorm S.L S.k U₀ β v ≤ h ^ (-β) * (3 * H))

set_option maxHeartbeats 2700000 in
/-- Wide-field regularity supplies both transport comparisons and the
local-to-global Hölder conversion. -/
theorem retained_walk_holder_transfer {N : ℕ} [NeZero N] (S : SeqDom) (G : GaugeGroup N)
    {D : Set (Site (SequenceAverages.N0 S))} (hWide : WideDom S D)
    (hRM : 3 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (U₀ : Config N (SequenceAverages.N0 S)) (hU₀ : LatticeKappa.IsGField G U₀)
    (A : Form1 N (SequenceAverages.N0 S)) {α : ℝ} (hα₀ : 0 ≤ α) (hα : 32 * (S.L : ℝ) * α ≤ 1)
    (hA : RegCovFieldOn S (nearD S D) U₀ A α)
    (hSize : ∀ y : Bp S, 2 * S.L ^ S.toDomSeq.sc y.1 < SequenceAverages.N0 S) :
    RetainedWalkHolderTransferClaims S U₀ (fun μ x => expU (Complex.I • truncD S D A μ x) * U₀ μ x) := by
  unfold RetainedWalkHolderTransferClaims
  intro y β hβ hβ₁ f hSupp j h v
  have hL : (0 : ℝ) ≤ S.L := Nat.cast_nonneg _
  have hαF : 12 * (S.L : ℝ) * α ≤ 1 := by linarith only [hα, mul_nonneg hL hα₀]
  have hUnit (μ x) : (U₀ μ x : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    G.unitary _ (hU₀ μ x)
  have hPath (path : List (Bond (SequenceAverages.N0 S))) (Z : Matrix (Fin N) (Fin N) ℂ) :
      ‖Ad (U₀.hol path) Z‖ ≤ ‖Z‖ := (SupportCont.opNorm_Ad_unitary (hol_unitary U₀ hUnit path) _).le
  have hFactor : (((S.L : ℝ) ^ S.k) / (S.L : ℝ) ^ j) ^ β = h ^ (-β) := holder_global_spacing_factor S y β
  refine ⟨?_, ?_, ?_⟩
  · intro F H hF hSup hH
    have h := (retained_walk_holder_compare_truncD S G hWide hRM U₀ hU₀ A hα₀ hα hA y hβ₁ hF f hSup hSupp).1
    exact h.trans (add_le_add hH (mul_le_of_le_one_left hF hαF))
  · intro H hH₀ hH
    have hh := retained_scalar_cutoff_holder_global S G hWide hRM U₀ hU₀ A hα₀ hα hA y (hSize y)
      hβ hβ₁ hH₀ f hSupp hH
    exact ⟨hh.1, hh.2.trans_eq (congrArg (fun t : ℝ => t * (4 * H)) hFactor)⟩
  · intro H hH₀ hH
    have hSup (x) : ‖f x‖ ≤ H :=
      (holderNorm_dominates_sup_on_block y U₀ hβ (hSize y) f hSupp x).trans hH
    have hnorm : ‖f‖ ≤ H := (pi_norm_le_iff_of_nonneg hH₀).2 hSup
    refine ⟨(add_le_add hH hnorm).trans_eq (by ring), ?_⟩
    exact (holderNorm_global_of_block U₀ S.L j S.k S.Lpos hβ hH₀ hH₀ hPath v hH (fun _ x => hSup x)).trans_eq
      (by rw [hFactor]; ring)

end CoreLean.WalkLocal
