module

public import CoreLean.WalkTA3
public import CoreLean.WalksGL2

@[expose] public section

/-! # The profile of a transposed walk before its output factor

BALABAN_CORE.tex, l. 9826. For a transposed walk `E'_{□_n}E'_{□_{n-1}}⋯E'_{□₁}μ`, `μ` the output of the input factor
on the cube `□₀` with a single source block, the weighted sum `Σ_{p ∈ □_n}e^{-ρd(y,p)}[E'_{□_{n-1}}⋯E'_{□₁}μ]_p` which
the output stage needs is bounded by `walk_bound_phi_last1` with the identity as the output factor: the transposed
factors of the cubes with frames have the block bounds of `transpose_factor_of_frame`, the factors of the other cubes are
replaced by `0` (which does not change the term), and the input profile carries the factor `e^{εd(y,p)}` of the scales
(`pow_sc_le_dF`). -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge SmallFieldBlocks SmallFieldDecay SFBounds CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

set_option quotPrecheck false in
local notation "Cube" => (WalkBridge.toScales S hM hR).Idx
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **The profile of a transposed walk before its output factor.** -/
theorem transposed_profile (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) (hm : 2 ≤ m') (he : 2 ≤ e) (hR₀ : 21 * S.L ≤ S.L ^ (e - m'))
    (hwide : WideDom S (S.ef ⁻¹' ΩD)) {α C₁ C₂ B : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |PartitionUnity.prof x - PartitionUnity.prof y| ≤ C₁ * |x - y|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b,
      |PartitionUnity.prof (x + a + b) - PartitionUnity.prof (x + a) -
        PartitionUnity.prof (x + b) + PartitionUnity.prof x| ≤ C₂ * (|a| * |b|))
    (hB : 0 ≤ B) (hCoef : bSE S S N (dsf0 S) C₁ C₂ ≤ B) {ρ ε c : ℝ} (hε : 0 ≤ ε) (hρε : 0 < ρ - ε)
    (hρδ : ρ ≤ dsf0 S) (hsum : ∀ x : Bp S, ∑ z : Bp S, Real.exp (-((ρ - ε) / 2 * S.dF x.1 z.1)) ≤ c)
    (qn q : Cube) (l : List Cube) (hfr : ∀ r ∈ l, CubeFrame hM hR hme heM hD U α r)
    (μ : Fine → Mat) (y z : Bp S) {A Φ0 : ℝ} (hA : 0 ≤ A) (hΦ0 : 0 ≤ Φ0)
    (hμ0 : ∀ p, p ∉ ptsB hM hR q → nrmB S μ p = 0)
    (hμ : ∀ p ∈ ptsB hM hR q, nrmB S μ p ≤ A * Real.exp (ε * S.dF y.1 p.1) * Real.exp (-(ρ * S.dF z.1 p.1)) * Φ0)
    (Dω : ℝ) (hDω : WalksG.IsLow (ptsB hM hR) (fun (x p : Bp S) => S.dF x.1 p.1) (l ++ [q]) y z Dω) :
    ∑ p ∈ ptsB hM hR qn, Real.exp (-(ρ * S.dF y.1 p.1)) *
        nrmB S (WalksG.applyE (fun r w => scalarDirichletTransposeFactor hM hR hme heM hD U r w) l μ) p ≤
      (B * c) ^ l.length * (c * A * Φ0) * Real.exp (-((ρ - ε) / 2 * Dω)) := by
  let E := fun (r : Cube) (w : Fine → Mat) => scalarDirichletTransposeFactor hM hR hme heM hD U r w
  let E' (r : Cube) : (Fine → Mat) → (Fine → Mat) := if r ∈ l then E r else fun _ => 0
  have hEq : WalksG.applyE E l μ = WalksG.applyE E' l μ :=
    CoreLean.WalkLocal.applyE_eq_of_mem _ _ _ μ fun r hr => by simp only [E', if_pos hr]
  have hE' : ∀ r, WalksG.FBound (nrmB S) (fun (x p : Bp S) => S.dF x.1 p.1) ρ (E' r) (ptsB hM hR r)
      fun _ => B := by
    intro r
    by_cases hr : r ∈ l
    · simp only [E', if_pos hr]
      exact FBound_rate_mono (fun _ _ => nrmB_nonneg _ _) (fun _ _ => S.dF_nonneg _ _) hρδ (fun _ => hB)
        (transpose_factor_of_frame hM hR hme heM hD U hM₃ hm he hR₀ hwide hC₁ hLip hC₂ hSecond hB hCoef r
          (hfr r hr))
    · simp only [E', if_neg hr]
      intro w p
      have h0 : nrmB S (0 : Fine → Mat) p = 0 :=
        le_antisymm (nrmB_le_of le_rfl fun x _ => by simp) (nrmB_nonneg _ _)
      refine ⟨fun _ => h0, fun _ => ?_⟩
      rw [h0]
      exact mul_nonneg hB (Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _))
  change ∑ p ∈ ptsB hM hR qn, Real.exp (-(ρ * S.dF y.1 p.1)) * nrmB S (WalksG.applyE E l μ) p ≤ _
  rw [hEq]
  have h := WalksG.walk_bound_phi_last1 (pts := ptsB hM hR) (d := fun (x p : Bp S) => S.dF x.1 p.1)
    (nrm := nrmB S) (fun v z => nrmB_nonneg v z) (fun x p => S.dF_nonneg x.1 p.1) (fun p => S.dF_self p.1)
    (fun p w r => S.dF_triangle p.1 w.1 r.1) (fun p w => S.dF_comm p.1 w.1) hε hρε
    (fun g => ∑ p ∈ ptsB hM hR qn, Real.exp (-(ρ * S.dF y.1 p.1)) * nrmB S g p)
    (fun _ g => g) E' zero_le_one hB qn y (fun w => le_of_eq (one_mul _).symm) hE' hsum l q μ z hA hΦ0 hμ0
    (fun p hp => by rw [S.dF_comm z.1 p.1]; exact (hμ p hp).trans_eq (by rw [S.dF_comm z.1 p.1])) Dω hDω
  exact h.trans_eq (by ring)

end CoreLean.WalkLocal
