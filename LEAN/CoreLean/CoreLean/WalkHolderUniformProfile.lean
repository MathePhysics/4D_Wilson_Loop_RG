import CoreLean.WalkTransposeDistance
import CoreLean.WalkVectorDirichletMixedHolderConstants

/-! Passing from a stronger local Holder profile to an arbitrary smaller exponent. -/

namespace CoreLean.WalkLocal

open Lattices SmallFieldBlocks SFBounds Transports
open scoped Matrix.Norms.L2Operator

variable {N : ℕ}

set_option maxHeartbeats 1350000 in
-- The walk length lower bound changes by at most the distance to the nearby output block.
/-- Uniform smaller-exponent bounds from stronger local cutoff estimates and
pointwise bounds for all nearby blocks of the same walk. -/
theorem walk_holder_weaken_of_near_profiles (S : SeqDom) {Q : Type*} (pts : Q → Finset (Bp S))
    (l : List Q) (U : Config N (SequenceAverages.N0 S)) (y p : Bp S)
    (v : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)
    {β β' K Γ ρ Dω : ℝ} (hβ : 0 ≤ β) (hββ' : β ≤ β') (hβ' : β' ≤ 1)
    (hK : 0 ≤ K) (hΓ : 0 ≤ Γ) (hρ : 0 ≤ ρ)
    (hRM : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hDω : WalksG.IsLow pts (dB S) l y p Dω)
    (hTransport : ∀ x z (path : List (Bond (SequenceAverages.N0 S))),
      Blocks.d1 x z ≤ S.L ^ S.toDomSeq.sc y.1 → IsShortest x z path →
      (Blocks.dinf z y.1 : ℝ) < aB S y → ‖Ad (U.hol path) (v z)‖ ≤ Γ * ‖v z‖)
    (hStrong : ∀ (z : Bp S), dB S y z ≤ 8 * S.L + 2 → ∀ (D' : ℝ), WalksG.IsLow pts (dB S) l z p D' →
      ∀ (w : Site (SequenceAverages.N0 S) → ℝ), BlockHolderCutoff S z β' w 1 4 →
      (1 ≤ S.toDomSeq.sc z.1 →
        holderNorm S.L (S.toDomSeq.sc z.1) U β' (fun (_ : Unit) x => (w x : ℂ) • v x) ≤
          K * Real.exp (-(ρ * D'))) ∧
      ∀ x, ‖(w x : ℂ) • v x‖ ≤ K * Real.exp (-(ρ * D')))
    (ζ : Site (SequenceAverages.N0 S) → ℝ) {Z₀ Zβ : ℝ} (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ)
    (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ) :
    let B := K * Real.exp (ρ * (8 * S.L + 2)) * Real.exp (-(ρ * Dω))
    let C := 4 * (S.L : ℝ) * (Γ + 1) + S.L + 1
    holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • v x) ≤
      C * (Z₀ + Zβ) * B ∧ ∀ x, ‖(ζ x : ℂ) • v x‖ ≤ Z₀ * B := by
  classical
  intro B C
  have hSymm (x z : Bp S) : dB S x z = dB S z x := S.dF_comm x.1 z.1
  have hTri (x z w : Bp S) : dB S x w ≤ dB S x z + dB S z w := S.dF_triangle x.1 z.1 w.1
  have hr := WalksG.isLow_reverse pts (dB S) hSymm l y p hDω
  have hD (z : Bp S) : WalksG.IsLow pts (dB S) l z p (Dω - dB S z y) := by
    have h := WalksG.isLow_move_end pts (dB S) hTri l.reverse p y z hr
    simpa only [List.reverse_reverse] using WalksG.isLow_reverse pts (dB S) hSymm l.reverse p z h
  have hb : 0 ≤ B := by dsimp only [B]; positivity
  have hNear (z : Bp S) (hz : dB S y z ≤ 8 * S.L + 2)
      (w : Site (SequenceAverages.N0 S) → ℝ) (hw : BlockHolderCutoff S z β' w 1 4) :
      (1 ≤ S.toDomSeq.sc z.1 →
        holderNorm S.L (S.toDomSeq.sc z.1) U β' (fun (_ : Unit) x => (w x : ℂ) • v x) ≤ B) ∧
        ∀ x, ‖(w x : ℂ) • v x‖ ≤ B := by
    have h := hStrong z hz _ (hD z) w hw
    have he : K * Real.exp (-(ρ * (Dω - dB S z y))) ≤ B := by
      dsimp only [B]
      rw [mul_assoc, ← Real.exp_add, hSymm z y]
      have hm := mul_le_mul_of_nonneg_left hz hρ
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith only [hm])) hK
    exact ⟨fun hs => (h.1 hs).trans he, fun x => (h.2 x).trans he⟩
  have h := block_holder_cutoff_weaken_of_near_bounds S U y p v hβ hββ' hβ' hb hΓ
    (σ := 0) le_rfl hRM hTransport
    (fun z hz w hw => by simpa only [zero_mul, neg_zero, Real.exp_zero, mul_one] using hNear z hz w hw)
    ζ hZ₀ hZβ hζ
  simpa only [zero_mul, neg_zero, Real.exp_zero, mul_one] using h

set_option maxHeartbeats 2500000 in
/-- Lowering the exponent preserves the output-spacing power and the walk
rate when the stronger cutoff and pointwise estimates have the same profiles. -/
theorem scalar_walk_holder_of_stronger_exponent (S : SeqDom) {Q : Type*} (pts : Q → Finset (Bp S))
    (l : List Q) (U : Config N (SequenceAverages.N0 S)) (y p : Bp S)
    (v : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (s : ℕ)
    {β β' H P Γ ρ Dω : ℝ} (hβ : 0 ≤ β) (hββ' : β ≤ β') (hβ' : β' ≤ 1)
    (hH : 0 ≤ H) (hP : 0 ≤ P) (hΓ : 0 ≤ Γ) (hρ : 0 ≤ ρ)
    (hRM : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hDω : WalksG.IsLow pts (dB S) l y p Dω)
    (hTransport : ∀ x z (path : List (Bond (SequenceAverages.N0 S))),
      Blocks.d1 x z ≤ S.L ^ S.toDomSeq.sc y.1 → IsShortest x z path →
      (Blocks.dinf z y.1 : ℝ) < aB S y → ‖Ad (U.hol path) (v z)‖ ≤ Γ * ‖v z‖)
    (hHolder : ∀ (z : Bp S) (D' : ℝ), WalksG.IsLow pts (dB S) l z p D' →
      ∀ (w : Site (SequenceAverages.N0 S) → ℝ), BlockHolderCutoff S z β' w 1 4 →
      1 ≤ S.toDomSeq.sc z.1 →
        holderNorm S.L (S.toDomSeq.sc z.1) U β' (fun (_ : Unit) x => (w x : ℂ) • v x) ≤
          H * aB S z ^ s * Real.exp (-(ρ * D')))
    (hValue : ∀ (z : Bp S) (D' : ℝ), WalksG.IsLow pts (dB S) l z p D' →
      nrmB S v z ≤ P * aB S z ^ s * Real.exp (-(ρ * D')))
    (ζ : Site (SequenceAverages.N0 S) → ℝ) {Z₀ Zβ : ℝ} (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ)
    (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ) :
    let C := 4 * (S.L : ℝ) * (Γ + 1) + S.L + 1
    let E := (S.L : ℝ) ^ (2 * s) * Real.exp (2 * ρ * (8 * S.L + 2))
    holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • v x) ≤
      C * (Z₀ + Zβ) * (E * max H P * aB S y ^ s * Real.exp (-(ρ * Dω))) := by
  intro C E
  let L := (S.L : ℝ)
  let c := 8 * L + 2
  let R := ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let K := max H P * (L ^ 2 * aB S y) ^ s * Real.exp (ρ * c)
  have hL : 3 ≤ L := by dsimp only [L]; exact_mod_cast S.three_le_L
  have hL₁ : 1 ≤ L := by linarith only [hL]
  have hR : 0 < R := S.RMS_pos
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hcR : 2 * c ≤ R := by
    refine (show 2 * c ≤ 8 * L ^ 2 from ?_).trans hRM
    dsimp only [c]
    nlinarith only [hL, mul_nonneg (sub_nonneg.mpr hL) (by linarith only [hL] : 0 ≤ L)]
  have hScale (z : Bp S) (hz : dB S y z ≤ 2 * c) : aB S z ≤ L ^ 2 * aB S y := by
    have hlog := Real.log_nonneg hL₁
    have hε : Real.log L / R * dB S y z ≤ Real.log L := by
      calc
        _ ≤ Real.log L / R * R := mul_le_mul_of_nonneg_left (hz.trans hcR) (div_nonneg hlog hR.le)
        _ = _ := div_mul_cancel₀ _ hR.ne'
    have he := (Real.exp_le_exp.2 hε).trans_eq (Real.exp_log (by positivity : 0 < L))
    refine (pow_sc_le_dF S y.1 z.1).1.trans ?_
    change L * aB S y * Real.exp (Real.log L / R * dB S y z) ≤ L ^ 2 * aB S y
    exact (mul_le_mul_of_nonneg_left he (mul_nonneg (by positivity) (aB_pos S y).le)).trans_eq (by ring)
  have hK : 0 ≤ K := by dsimp only [K]; have := (aB_pos S y).le; positivity
  have hTri (x z w : Bp S) : dB S x w ≤ dB S x z + dB S z w := S.dF_triangle x.1 z.1 w.1
  have hSymm (x z : Bp S) : dB S x z = dB S z x := S.dF_comm x.1 z.1
  have hNear (z : Bp S) (hz : dB S y z ≤ c) (Dz : ℝ) (hDz : WalksG.IsLow pts (dB S) l z p Dz)
      (w : Site (SequenceAverages.N0 S) → ℝ) (hw : BlockHolderCutoff S z β' w 1 4) :
      (1 ≤ S.toDomSeq.sc z.1 → holderNorm S.L (S.toDomSeq.sc z.1) U β'
        (fun (_ : Unit) x => (w x : ℂ) • v x) ≤ K * Real.exp (-(ρ * Dz))) ∧
      ∀ x, ‖(w x : ℂ) • v x‖ ≤ K * Real.exp (-(ρ * Dz)) := by
    have hxPow (u : Bp S) (hu : dB S y u ≤ 2 * c) : aB S u ^ s ≤ (L ^ 2 * aB S y) ^ s :=
      pow_le_pow_left₀ (aB_pos S u).le (hScale u hu) _
    have hB : 0 ≤ max H P * (L ^ 2 * aB S y) ^ s := by have := (aB_pos S y).le; positivity
    constructor
    · intro hsc
      have hp := hxPow z (hz.trans (by linarith only [hc]))
      refine (hHolder z Dz hDz w hw hsc).trans ?_
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul (le_max_left _ _) hp (pow_nonneg (aB_pos S z).le _) (hH.trans (le_max_left _ _))).trans
          (le_mul_of_one_le_right hB (Real.one_le_exp (by positivity)))) (Real.exp_pos _).le
    · intro x
      by_cases hx : w x = 0
      · rw [hx, Complex.ofReal_zero, zero_smul, norm_zero]
        positivity
      let zx : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
      have hxz : (Blocks.dinf x z.1 : ℝ) < 2 * aB S z := by
        have hsN := lt_of_not_ge fun hn => hx (hw.supported x hn)
        have hs : (Blocks.dinf x z.1 : ℝ) < aB S z := by unfold aB; exact_mod_cast hsN
        linarith only [hs, aB_pos S z]
      have hRM' : 2 * L ≤ R := (show 2 * L ≤ 2 * c by dsimp only [c]; linarith only [hL]).trans hcR
      have hd : dB S z zx ≤ c :=
        (S.dF_triangle z.1 x zx.1).trans (add_le_add (dF_cube_le S hRM' hxz) (dF_bc_le S x))
      have hz' : dB S y zx ≤ 2 * c := (hTri y z zx).trans (by linarith only [hz, hd])
      have hr := WalksG.isLow_reverse pts (dB S) hSymm l z p hDz
      have hm := WalksG.isLow_move_end pts (dB S) hTri l.reverse p z zx hr
      have hDzx : WalksG.IsLow pts (dB S) l zx p (Dz - dB S zx z) := by
        simpa only [List.reverse_reverse] using WalksG.isLow_reverse pts (dB S) hSymm l.reverse p zx hm
      have he : Real.exp (-(ρ * (Dz - dB S zx z))) ≤ Real.exp (ρ * c) * Real.exp (-(ρ * Dz)) := by
        rw [← Real.exp_add, hSymm zx z]
        have hh := mul_le_mul_of_nonneg_left hd hρ
        exact Real.exp_le_exp.2 (by linarith only [hh])
      have hval := (norm_le_nrmB v zx (mem_blk_bc S x)).trans (hValue zx _ hDzx)
      have hprod : P * aB S zx ^ s ≤ max H P * (L ^ 2 * aB S y) ^ s :=
        mul_le_mul (le_max_right _ _) (hxPow zx hz') (pow_nonneg (aB_pos S zx).le _) (hP.trans (le_max_right _ _))
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_right (hw.norm_le x) (norm_nonneg _)).trans ?_
      rw [one_mul]
      exact hval.trans ((mul_le_mul hprod he (Real.exp_pos _).le hB).trans_eq (by dsimp only [K]; ring))
  have h := (walk_holder_weaken_of_near_profiles S pts l U y p v hβ hββ' hβ' hK hΓ hρ hRM
    hDω hTransport hNear ζ hZ₀ hZβ hζ).1
  have hPow : (L ^ 2 * aB S y) ^ s = L ^ (2 * s) * aB S y ^ s := by rw [mul_pow, pow_mul]
  have hExp : Real.exp (ρ * c) * Real.exp (ρ * c) = Real.exp (2 * ρ * c) := by
    rw [← Real.exp_add]
    congr 1
    ring
  refine h.trans_eq ?_
  change C * (Z₀ + Zβ) * (K * Real.exp (ρ * c) * Real.exp (-(ρ * Dω))) =
    C * (Z₀ + Zβ) * ((L ^ (2 * s) * Real.exp (2 * ρ * c)) * max H P * aB S y ^ s *
      Real.exp (-(ρ * Dω)))
  dsimp only [K]
  rw [hPow, ← hExp]
  ring

end CoreLean.WalkLocal
