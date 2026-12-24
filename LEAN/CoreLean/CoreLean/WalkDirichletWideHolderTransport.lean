module

public import CoreLean.WalkDirichletRegularity
public import CoreLean.WalkVectorDirichletHolderValue

@[expose] public section

/-! Short path transports for the wide-field extension on the original
and clipped lattices. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge SFBounds Transports
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- On the original lattice and on every retained cube, the same wide-field
extension bounds transport by two along paths shorter than the block spacing. -/
theorem retained_walk_transports_truncD
    (G : GaugeGroup N)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (hW : WideDom S (S.ef ⁻¹' ΩD))
    (hRS : 3 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hRT : 21 * S.L ≤ S.L ^ (e - m'))
    (U₀ : Config N (SequenceAverages.N0 S)) (hU₀ : LatticeKappa.IsGField G U₀)
    (A : Form1 N (SequenceAverages.N0 S)) {α : ℝ} (hα₀ : 0 ≤ α)
    (hα : 32 * (S.L : ℝ) * α ≤ 1)
    (hA : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U₀ A α) :
    let V := fun μ x => expU (Complex.I • truncD S (S.ef ⁻¹' ΩD) A μ x) * U₀ μ x
    (∀ y : Bp S, VectorBlockTransports S V y 2) ∧
      ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
        let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
        ∀ y : Bp T, VectorBlockTransports T V y 2 := by
  let X := truncD S (S.ef ⁻¹' ΩD) A
  let V := expMul 1 X U₀
  have hV : V = fun μ x => expU (Complex.I • X μ x) * U₀ μ x := by
    funext μ x
    change expU ((Complex.I * 1) • X μ x) * U₀ μ x = _
    rw [mul_one]
  have hUnit (μ x) : (U₀ μ x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    G.unitary _ (hU₀ μ x)
  have hReg := regCovField_truncD G hU₀ hα₀ hW hA
  have ha (i : ℕ) : 0 < (S.L : ℝ) ^ i := pow_pos (by exact_mod_cast S.Lpos) i
  have hRegS : RegA S.toDomSeq X α := by
    intro i _ μ x hx hx'
    exact (le_div_iff₀ (ha i)).2 (by
      rw [mul_comm]
      exact hReg.value i μ x (Set.mem_univ x) (S.mem_toDomSeq_Ω.mp hx)
        (S.mem_toDomSeq_Ω.mp hx'))
  rw [← hV]
  refine ⟨vectorBlockTransports_expMul hRS X U₀ hUnit hα hRegS, ?_⟩
  intro q hq
  let hq' := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hq' hme heM
  have hRegT : RegA T.toDomSeq X α := by
    intro i hi μ x hx hx'
    have hSub : T.Ω i ⊆ S.Ω i := Ωl_subset hM hR hme heM hq' (by norm_num : 0 ≤ 4) i
    exact hRegS i hi μ x (S.mem_toDomSeq_Ω.mpr (hSub (T.mem_toDomSeq_Ω.mp hx)))
      (S.mem_toDomSeq_Ω.mpr (hSub (T.mem_toDomSeq_Ω.mp hx')))
  have hRT' : 3 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    have hL : 3 ≤ S.L := S.three_le_L
    have hBase : 3 * S.L ≤ S.L ^ (e - m') := by omega
    have hPow : 1 ≤ S.L ^ m' := Nat.one_le_pow _ _ S.Lpos
    change 3 * (S.L : ℝ) ≤ ((S.L ^ (e - m') * S.L ^ m' : ℕ) : ℝ)
    exact_mod_cast hBase.trans (Nat.le_mul_of_pos_right _ (by omega))
  exact vectorBlockTransports_expMul hRT' X U₀ hUnit hα hRegT

end WalkLocal
end CoreLean
