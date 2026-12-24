module

public import CoreLean.WalkW1Chain
public import CoreLean.WalkTA1

@[expose] public section

/-! # The chain of the transposed factors of a reversed walk

BALABAN_CORE.tex, l. 9826. The transposed term `G'^T_ωD^*k` is `(-1)^n E'_{□_n}⋯E'_{□₁}(h_{□₀}G'_{□₀}h_{□₀}D^*k)`.
The factors `E'_□` of the cubes with frames have the block bound of `transpose_factor_of_frame` at the rate `δ_sf`,
so at every smaller rate `r`, and the chain kernel at the rate `r` decays with the rate `r/2` in every lower bound of
the lengths of the chains (`chain_rate_of`, the argument of `chain_rate` for any factors with block bounds). -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge SmallFieldBlocks SmallFieldDecay SFBounds CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} {S : SeqDom}
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)

set_option quotPrecheck false in
local notation "Cube" => (WalkBridge.toScales S hM hR).Idx
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The chain of factors with block bounds at the rate `r`**: if the factors of the cubes of the list have the block
bounds `(b, r)`, then `Σ_z e^{-r d(y, z)}[E_{q₁}⋯E_{q_n}f]_z ≤ (bc)^n Σ_{y'} e^{-(r/2)D(y')}[f]_{y'}` for every lower
bound `D(y')` of the lengths of the chains from `y` through the cubes to `y'`. -/
theorem chain_rate_of (E : Cube → (Fine → Mat) → (Fine → Mat)) {b r c : ℝ} (hb : 0 ≤ b) (hr : 0 < r)
    (hsum : ∀ x : Bp S, ∑ z : Bp S, Real.exp (-(r / 2 * S.dF x.1 z.1)) ≤ c)
    (q1 : Cube) (l : List Cube)
    (hE : ∀ q ∈ q1 :: l, WalksG.FBound (nrmB S) (fun (w z : Bp S) => S.dF w.1 z.1) r (E q) (ptsB hM hR q)
      fun _ => b)
    (f : Fine → Mat) (y : Bp S) (Dω : Bp S → ℝ)
    (hDω : ∀ z ∈ ptsB hM hR (WalksG.lastCube q1 l),
      WalksG.IsLow (ptsB hM hR) (fun (w z : Bp S) => S.dF w.1 z.1) (q1 :: l) y z (Dω z)) :
    ∑ z : Bp S, Real.exp (-(r * S.dF y.1 z.1)) * nrmB S (WalksG.applyE E (q1 :: l) f) z ≤
      (b * c) ^ (l.length + 1) *
        ∑ z ∈ ptsB hM hR (WalksG.lastCube q1 l), Real.exp (-(r / 2 * Dω z)) * nrmB S f z := by
  classical
  let d (y z : Bp S) := S.dF y.1 z.1
  let E' (q : Cube) : (Fine → Mat) → (Fine → Mat) := if q ∈ q1 :: l then E q else fun _ => 0
  have hn : ∀ (v : Fine → Mat) (z : Bp S), 0 ≤ nrmB S v z := fun _ _ => nrmB_nonneg _ _
  have hd : ∀ y z : Bp S, 0 ≤ d y z := fun _ _ => S.dF_nonneg _ _
  have hE' (q : Cube) : WalksG.FBound (nrmB S) d r (E' q) (ptsB hM hR q) fun _ => b := by
    by_cases hq : q ∈ q1 :: l
    · simp only [E', if_pos hq]
      exact hE q hq
    · simp only [E', if_neg hq]
      intro μ z
      have h0 : nrmB S (0 : Fine → Mat) z = 0 :=
        le_antisymm (nrmB_le_of le_rfl fun x _ => by simp) (nrmB_nonneg _ _)
      refine ⟨fun _ => h0, fun _ => ?_⟩
      rw [h0]
      exact mul_nonneg hb (Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _))
  have hEq : WalksG.applyE E (q1 :: l) f = WalksG.applyE E' (q1 :: l) f :=
    CoreLean.WalkLocal.applyE_eq_of_mem _ _ _ f fun q hq => by simp only [E', if_pos hq]
  rw [hEq]
  have hsub : ∑ z : Bp S, Real.exp (-(r * S.dF y.1 z.1)) * nrmB S (WalksG.applyE E' (q1 :: l) f) z =
      ∑ z ∈ ptsB hM hR q1, Real.exp (-(r * d y z)) * nrmB S (WalksG.applyE E' (q1 :: l) f) z := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_).symm
    show Real.exp (-(r * S.dF y.1 z.1)) * nrmB S (E' q1 (WalksG.applyE E' l f)) z = 0
    rw [((hE' q1) (WalksG.applyE E' l f) z).1 hz, mul_zero]
  rw [hsub]
  refine (WalksG.chain_apply hn E' hb hE' f (q1 :: l) q1 y).trans ?_
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsum y)
  have hK : ∑ y' ∈ ptsB hM hR (WalksG.lastCube q1 (q1 :: l)),
      WalksG.Kw (ptsB hM hR) d r (q1 :: l) y y' * nrmB S f y' ≤
      c ^ (l.length + 1) * ∑ y' ∈ ptsB hM hR (WalksG.lastCube q1 l),
        Real.exp (-(r / 2 * Dω y')) * nrmB S f y' := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y' hy' => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (nrmB_nonneg _ _)
    have := WalksG.chain_kernel_le hd hr hsum (q1 :: l) y y' (Dω y') (hDω y' hy')
    simpa using this
  calc b ^ (q1 :: l).length * ∑ y' ∈ ptsB hM hR (WalksG.lastCube q1 (q1 :: l)),
        WalksG.Kw (ptsB hM hR) d r (q1 :: l) y y' * nrmB S f y'
      ≤ b ^ (l.length + 1) * (c ^ (l.length + 1) * ∑ y' ∈ ptsB hM hR (WalksG.lastCube q1 l),
        Real.exp (-(r / 2 * Dω y')) * nrmB S f y') :=
        mul_le_mul_of_nonneg_left hK (pow_nonneg hb _)
    _ = (b * c) ^ (l.length + 1) * ∑ y' ∈ ptsB hM hR (WalksG.lastCube q1 l),
        Real.exp (-(r / 2 * Dω y')) * nrmB S f y' := by rw [mul_pow]; ring

variable [NeZero N]
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

/-- **The chain of the transposed factors at the rate `r ≤ δ_sf`** for a list of cubes with frames. -/
theorem transpose_chain_rate (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) (hm : 2 ≤ m') (he : 2 ≤ e) (hR₀ : 21 * S.L ≤ S.L ^ (e - m'))
    (hwide : WideDom S (S.ef ⁻¹' ΩD)) {α C₁ C₂ B : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |PartitionUnity.prof x - PartitionUnity.prof y| ≤ C₁ * |x - y|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b,
      |PartitionUnity.prof (x + a + b) - PartitionUnity.prof (x + a) -
        PartitionUnity.prof (x + b) + PartitionUnity.prof x| ≤ C₂ * (|a| * |b|))
    (hB : 0 ≤ B) (hCoef : bSE S S N (dsf0 S) C₁ C₂ ≤ B) {r c : ℝ} (hr : 0 < r) (hrδ : r ≤ dsf0 S)
    (hsum : ∀ x : Bp S, ∑ z : Bp S, Real.exp (-(r / 2 * S.dF x.1 z.1)) ≤ c)
    (q1 : Cube) (l : List Cube) (hfr : ∀ z ∈ q1 :: l, CubeFrame hM hR hme heM hD U α z)
    (f : Fine → Mat) (y : Bp S) (Dω : Bp S → ℝ)
    (hDω : ∀ z ∈ ptsB hM hR (WalksG.lastCube q1 l),
      WalksG.IsLow (ptsB hM hR) (fun (w z : Bp S) => S.dF w.1 z.1) (q1 :: l) y z (Dω z)) :
    ∑ z : Bp S, Real.exp (-(r * S.dF y.1 z.1)) *
        nrmB S (WalksG.applyE (fun q v => scalarDirichletTransposeFactor hM hR hme heM hD U q v) (q1 :: l) f) z ≤
      (B * c) ^ (l.length + 1) *
        ∑ z ∈ ptsB hM hR (WalksG.lastCube q1 l), Real.exp (-(r / 2 * Dω z)) * nrmB S f z :=
  chain_rate_of hM hR _ hB hr hsum q1 l (fun q hq => FBound_rate_mono (fun _ _ => nrmB_nonneg _ _)
    (fun _ _ => S.dF_nonneg _ _) hrδ (fun _ => hB)
    (transpose_factor_of_frame hM hR hme heM hD U hM₃ hm he hR₀ hwide hC₁ hLip hC₂ hSecond hB hCoef q
      (hfr q hq))) f y Dω hDω

end CoreLean.WalkLocal
