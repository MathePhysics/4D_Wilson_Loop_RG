module

public import CoreLean.WalkDirichletWideHolderTransport
public import CoreLean.HolderCube

@[expose] public section

/-! Change of gauge transports in the local Hölder norms. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SFBounds Transports
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
-- The transport comparison applies at the supported end of the shortest path.
/-- On an enlarged determining block the local Hölder seminorms for
the wide-field extension and its real background differ by at most
the transport defect times the uniform norm. -/
theorem retained_walk_holder_compare_truncD (S : SeqDom) (G : GaugeGroup N)
    {D : Set (Site (SequenceAverages.N0 S))} (hW : WideDom S D)
    (hRM : 3 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (U₀ : Config N (SequenceAverages.N0 S)) (hU₀ : LatticeKappa.IsGField G U₀)
    (A : Form1 N (SequenceAverages.N0 S)) {α : ℝ} (hα₀ : 0 ≤ α)
    (hα : 32 * (S.L : ℝ) * α ≤ 1) (hA : RegCovFieldOn S (nearD S D) U₀ A α)
    (y : Bp S) {β F : ℝ} (hβ : β ≤ 1) (hF₀ : 0 ≤ F)
    (f : Site (SequenceAverages.N0 S) → Mat) (hF : ∀ x, ‖f x‖ ≤ F)
    (hSupp : ∀ x, S.L ^ S.toDomSeq.sc y.1 ≤ Blocks.dinf x y.1 → f x = 0) :
    let V := fun μ x => expU (Complex.I • truncD S D A μ x) * U₀ μ x
    let j := S.toDomSeq.sc y.1
    let E := 12 * (S.L : ℝ) * α * F
    holderNorm S.L j V β (fun (_ : Unit) x => f x) ≤
        holderNorm S.L j U₀ β (fun (_ : Unit) x => f x) + E ∧
      holderNorm S.L j U₀ β (fun (_ : Unit) x => f x) ≤
        holderNorm S.L j V β (fun (_ : Unit) x => f x) + E := by
  let X := truncD S D A
  let V := expMul 1 X U₀
  let j := S.toDomSeq.sc y.1
  let E := 12 * (S.L : ℝ) * α * F
  have hV : V = fun μ x => expU (Complex.I • X μ x) * U₀ μ x := by
    funext μ x
    change expU ((Complex.I * 1) • X μ x) * U₀ μ x = _
    rw [mul_one]
  have hUnit (μ x) : (U₀ μ x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    G.unitary _ (hU₀ μ x)
  have hReg := regCovField_truncD G hU₀ hα₀ hW hA
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hRegS : RegA S.toDomSeq X α := by
    intro i _ μ x hx hx'
    exact (le_div_iff₀ (pow_pos hL i)).2 (by
      rw [mul_comm]
      exact hReg.value i μ x (Set.mem_univ x) (S.mem_toDomSeq_Ω.mp hx)
        (S.mem_toDomSeq_Ω.mp hx'))
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hAnchor : y.1 ∈ S.toDomSeq.Ω j := (S.toDomSeq.mem_iff _ _).2 le_rfl
  have hPair x x' (γ : List (Bond (SequenceAverages.N0 S))) (hne : x ≠ x')
      (hd : Blocks.d1 x x' ≤ S.L ^ j) (hγ : IsShortest x x' γ) :
      ‖Ad (V.hol γ) (f x') - Ad (U₀.hol γ) (f x')‖ ≤
        ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ β * E := by
    by_cases hf : f x' = 0
    · simp only [hf, Ad, Matrix.mul_zero, Matrix.zero_mul, sub_self, norm_zero]
      positivity
    have hnear : Blocks.dinf x' y.1 ≤ S.L ^ j := le_of_lt
      (lt_of_not_ge (fun hz => hf (hSupp x' hz)))
    have hγ' : γ ≠ [] := by
      intro he
      apply hne
      have hx := hγ.2.1
      rw [he] at hx
      exact hx
    obtain ⟨k, hk, hk'⟩ := pend_mem hγ.1 hγ'
    have hEnd : x' = k.plus := hγ.2.1.symm.trans hk'
    have hT := (transports_near S.toDomSeq normLike_opNorm hRM X U₀ hUnit hα hRegS
      (S.toDomSeq.sc_le y.1) hγ.1 (hγ.2.2.trans_le hd)
      (Or.inr ⟨k, hk, Or.inr hEnd⟩) hAnchor hnear (f x')).2
    rw [hγ.2.2] at hT
    let t := (Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j
    have ht : 0 < t := div_pos (by exact_mod_cast d1_pos hne) (pow_pos hL _)
    have ht₁ : t ≤ 1 := (div_le_one (pow_pos hL _)).2 (by exact_mod_cast hd)
    have htβ : t ≤ t ^ β := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge ht ht₁ hβ
    have hK : 0 ≤ 12 * (S.L : ℝ) * α := by positivity
    calc
      _ ≤ 12 * S.L * α * t * ‖f x'‖ := hT
      _ ≤ 12 * S.L * α * t ^ β * F :=
        mul_le_mul (mul_le_mul_of_nonneg_left htβ hK) (hF x') (norm_nonneg _) (by positivity)
      _ = _ := by dsimp only [E]; ring
  rw [← hV]
  constructor
  · refine (holderNorm_le_iff (add_nonneg holderNorm_nonneg hE)).2 fun _ x x' γ hne hd hγ => ?_
    rw [term_le_iff hne S.Lpos]
    have h := norm_sub_le_holderNorm (f := fun (_ : Unit) => f) (U := U₀) (β := β)
      S.Lpos () hne hd hγ
    have he : Ad (V.hol γ) (f x') - f x =
        (Ad (U₀.hol γ) (f x') - f x) + (Ad (V.hol γ) (f x') - Ad (U₀.hol γ) (f x')) := by abel
    rw [he]
    exact ((norm_add_le _ _).trans (add_le_add h (hPair x x' γ hne hd hγ))).trans_eq (by ring)
  · refine (holderNorm_le_iff (add_nonneg holderNorm_nonneg hE)).2 fun _ x x' γ hne hd hγ => ?_
    rw [term_le_iff hne S.Lpos]
    have h := norm_sub_le_holderNorm (f := fun (_ : Unit) => f) (U := V) (β := β)
      S.Lpos () hne hd hγ
    have he : Ad (U₀.hol γ) (f x') - f x =
        (Ad (V.hol γ) (f x') - f x) - (Ad (V.hol γ) (f x') - Ad (U₀.hol γ) (f x')) := by abel
    rw [he]
    exact ((norm_sub_le _ _).trans (add_le_add h (hPair x x' γ hne hd hγ))).trans_eq (by ring)

end WalkLocal
end CoreLean
