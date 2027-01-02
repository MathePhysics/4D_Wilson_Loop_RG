module

public import CoreLean.WilsonLoop.Proof.MatchedCollection
public import CoreLean.WilsonLoop.Proof.StoppedExponentSplit
public import CoreLean.WilsonLoop.Proof.StoppedLayerAction
import CoreLean.WilsonLoop.Core.LevelSums
import CoreLean.WilsonLoop.Proof.LayerCountBounds

/-!
# The late first family on the inner regions of two matched terms

Above the cut of Supplement `prop:two-run-stopping` the counterterms of the regular part have
been moved to the action, and the first family enters the comparison of the two runs through
its centred values alone. Supplement `prop:theorem-two-pullback`(iv) compares these values after
subtracting an action whose coefficient is the difference of the two `β`. Here this action is
restored, and the projected argument of run A is replaced by its actual argument.

## Main definitions

* `DensityCouplings.centredFirstValue` is the centred reading of the first family at one point.

## Main statements

* `DensityCouplings.centeredRegularAt_eq_sum_add` separates the two families in
  `DensityCouplings.centeredRegularAt`.
* `Label.AgreeShifted.sum_pointsIn_innerΛ_succ` reindexes a sum over the inner region of run B
  by the points of run A.
* `StoppingTerms.Matching.norm_sum_centredFirstValue_sub_le` compares the sums of the centred
  values of the two runs, each on its own inner region.

## Implementation notes

The index `j : Fin n` represents order `j + 1` of run A and order `j + 2` of run B. Each run
reads its own family, its own domain `Λ` and its own coefficient. No equality between them is
assumed.

The reading `P` stands for the centred value of the family of run A at the projection of the
field of run B, with the lifted source in the second entry. It is not a value of
`RegularFamily.sumIn`, which reads the current of its configuration.

## References

* Supplement `eq:affine-two-runs`, `prop:theorem-two-pullback`(iv), `prop:two-run-stopping`.
* [WL] `eq:regular-part`.
* Core `def:density`, `eq:theorem-two`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean.WilsonLoop

/-- The lattice `T^{(i)}` has `L^{4(k-i)}` times as many points as `T^{(k)}`, for
`i ≤ k ≤ m_𝕋 + k_𝕋`. This is the full count in Supplement `prop:two-run-stopping`. -/
theorem Scales.card_cells_idx (S : Scales) {i k : ℕ} (hi : i ≤ k) (hk : k ≤ S.mT + S.k)
    (hik : i ≤ S.k) :
    Fintype.card (S.cells i hik).Idx = S.L ^ (4 * (k - i)) * S.cellNum k ^ 4 := by
  rw [CubeGrid.card_idx, S.cells_num, ← S.L_pow_sub_mul_cellNum hi hk, mul_pow, ← pow_mul,
    mul_comm (k - i)]

variable {N n : ℕ} {C : CubeSystem} {G : GaugeGroup N}

/-- The summand of the first family in [WL] `eq:regular-part` at order `j + 1` and the point `z`:
the sum over the domains in `Λ_{j+1}` at `U`, minus its value at the trivial configuration. No
counterterm is subtracted. -/
def DensityCouplings.centredFirstValue (D : DensityCouplings N C) (d : Label C n)
    (hG : G.LieInput) (U : Config N C.size) (j : Fin n)
    (z : (C.cells (j + 1) (d.succ_le_k j)).Idx) : ℂ :=
  (D.E (j + 1) (d.succ_le_k j)).sumIn (C.spacing 0) hG (d.Λ (j + 1)) U z -
    (D.E (j + 1) (d.succ_le_k j)).sumIn (C.spacing 0) hG (d.Λ (j + 1)) 1 z

/-- The two centred sums of [WL] `eq:regular-part` at one order, with the two families
separated. The first is the one estimated in `prop:two-run-stopping` by
`prop:theorem-two-pullback`(iv) of the Supplement. -/
theorem DensityCouplings.centeredRegularAt_eq_sum_add (D : DensityCouplings N C)
    (d : Label C n) (hG : G.LieInput) (U : Config N C.size) (j : Fin n) :
    D.centeredRegularAt d (C.spacing 0) hG U j =
      (∑ z ∈ (C.cells (j + 1) (d.succ_le_k j)).pointsIn (d.innerΛ (j + 1) (d.succ_le_k j)),
        D.centredFirstValue d hG U j z) +
      ∑ z ∈ (C.cells (j + 1) (d.succ_le_k j)).pointsIn (d.innerΛ (j + 1) (d.succ_le_k j)),
        ((D.Ec (j + 1) (d.succ_le_k j)).sumIn (C.spacing 0) hG (d.Λ (j + 1)) U z -
          (D.Ec (j + 1) (d.succ_le_k j)).sumIn (C.spacing 0) hG (d.Λ (j + 1)) 1 z) :=
  sum_add_distrib

/-- A sum over the points of the inner region of run B at a positive shared order is the sum
over the corresponding points of run A (Supplement `lem:matched-terms`). -/
theorem Label.AgreeShifted.sum_pointsIn_innerΛ_succ {C' : CubeSystem} {ℓ : Label C n}
    {ℓ' : Label C' (n + 1)} (h : ℓ.AgreeShifted ℓ') (hC : C.IsShift C') {j : ℕ} (h1 : 1 ≤ j)
    (hj : j ≤ C.k) (hj' : j + 1 ≤ C'.k) {E : Type*} [AddCommMonoid E]
    (f : (C'.cells (j + 1) hj').Idx → E) :
    ∑ z ∈ (C'.cells (j + 1) hj').pointsIn (ℓ'.innerΛ (j + 1) hj'), f z =
      ∑ z ∈ (C.cells j hj).pointsIn (ℓ.innerΛ j hj), f ((hC.isLift_cells hj hj').cubeEquiv z) := by
  rw [h.innerΛ_succ hC h1 hj hj', (hC.isLift_cells hj hj').pointsIn_blockPreimage, sum_map]
  rfl

/-- The late first family of Supplement `prop:two-run-stopping` at one order. The sums of the
centred values of the two runs, each over its own inner region, differ by at most
`(E + 6 F (√N L² ε)² + L^{4(n-i)} J) (N_n⁴ + v)` at the order `i = j + 1` of run A, where `N_n` is
the number of points per side of its lattice at the order `n` and `v = H.totalVolume k`.

The following are assumed here.
* `hpull`: the comparison of run B with the projected reading `P`, after subtracting the
  difference of the coefficients times the action of run B (expected from
  `prop:theorem-two-pullback`(iv)).
* `hproj`: the passage from the projected to the actual argument of run A, at each point of the
  inner region (expected from the Schwarz estimate in `prop:two-run-stopping`).
* `hβ`: the comparison of the coefficients (expected from `eq:affine-two-runs`).
* `hV`, `hs`: the plaquette bound of the field of run B on the layers and its smallness
  (expected from regularity with [WL] `eq:data-parameter`).

The weight `φ` only needs `|φ| ≤ 1` since `Ω₁` is the whole torus for the matched term. -/
theorem StoppingTerms.Matching.norm_sum_centredFirstValue_sub_le [NeZero N]
    {W W' : ℂ} {L : ℕ} {A : StoppingTerms W L n} {B : StoppingTerms W' L (n + 1)}
    (M : A.Matching B) (hC : A.cubeSystem.IsShift B.cubeSystem)
    (H : A.ComponentHistory) (k : A.expansion.Index) (j : Fin n)
    (D : DensityCouplings N A.cubeSystem) (D' : DensityCouplings N B.cubeSystem)
    (hG hG' : G.LieInput) (U : Config N A.cubeSystem.size) (V : GField G B.cubeSystem.size)
    (P : (A.cubeSystem.cells (j + 1) ((A.label k).succ_le_k j)).Idx → ℂ)
    (φ : Site B.cubeSystem.size → ℝ) (hφ : ∀ x, |φ x| ≤ 1)
    {ε E F J : ℝ} (hE : 0 ≤ E) (hJ : 0 ≤ J)
    (hV : (B.label (M k)).LayerPlaquettesLE V fun _ ↦ ε)
    (hs : Real.sqrt N * ((B.cubeSystem.L : ℝ) ^ 2 * ε) ≤ 1 / 2)
    (hβ : |D'.β (j.succ.val + 1) - D.β (j + 1)| ≤ F)
    (hproj : ∀ z ∈ (A.cubeSystem.cells (j + 1) ((A.label k).succ_le_k j)).pointsIn
        ((A.label k).innerΛ (j + 1) ((A.label k).succ_le_k j)),
      ‖P z - D.centredFirstValue (A.label k) hG U j z‖ ≤ J)
    (hpull : ‖(∑ z ∈ (A.cubeSystem.cells (j + 1) ((A.label k).succ_le_k j)).pointsIn
          ((A.label k).innerΛ (j + 1) ((A.label k).succ_le_k j)),
        (D'.centredFirstValue (B.label (M k)) hG' V.toConfig j.succ
          ((hC.isLift_cells ((A.label k).succ_le_k j)
            ((B.label (M k)).succ_le_k j.succ)).cubeEquiv z) - P z)) -
        ((D'.β (j.succ.val + 1) - D.β (j + 1) : ℝ) : ℂ) * weightedAction φ V.toConfig‖ ≤
      E * ∑ m : Fin (n + 2),
        (#((B.label (M k)).toDomainSeq.layer m
          ((Nat.le_of_lt_succ m.isLt).trans (B.label (M k)).ord_le)) : ℝ)) :
    ‖(∑ z ∈ (B.cubeSystem.cells (j.succ.val + 1) ((B.label (M k)).succ_le_k j.succ)).pointsIn
          ((B.label (M k)).innerΛ (j.succ.val + 1) ((B.label (M k)).succ_le_k j.succ)),
        D'.centredFirstValue (B.label (M k)) hG' V.toConfig j.succ z) -
      ∑ z ∈ (A.cubeSystem.cells (j + 1) ((A.label k).succ_le_k j)).pointsIn
          ((A.label k).innerΛ (j + 1) ((A.label k).succ_le_k j)),
        D.centredFirstValue (A.label k) hG U j z‖ ≤
      (E + F * (6 * (Real.sqrt N * ((B.cubeSystem.L : ℝ) ^ 2 * ε)) ^ 2) +
        (A.cubeSystem.L : ℝ) ^ (4 * (n - (j.val + 1))) * J) *
          ((A.cubeSystem.cellNum n : ℝ) ^ 4 + H.totalVolume k) := by
  have hF : 0 ≤ F := (abs_nonneg _).trans hβ
  have hvol := M.sum_card_layer_apply_le_totalVolume hC H k
  have hΩ : (B.label (M k)).Ω 1 = univ :=
    Label.Ω_eq_univ_of_Z_eq_empty (M.Z_one_eq_empty k) le_rfl
  -- The subtracted action of run B.
  have hact : ‖((D'.β (j.succ.val + 1) - D.β (j + 1) : ℝ) : ℂ) *
      weightedAction φ V.toConfig‖ ≤
      F * (6 * (Real.sqrt N * ((B.cubeSystem.L : ℝ) ^ 2 * ε)) ^ 2 *
        ((A.cubeSystem.cellNum n : ℝ) ^ 4 + H.totalVolume k)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul hβ ?_ (norm_nonneg _) hF
    exact (hV.norm_weightedAction_le_sum_card_layer hs hφ (by simp [hΩ])).trans
      (mul_le_mul_of_nonneg_left hvol (by positivity))
  -- The projected and the actual argument of run A, over all points of the order.
  have hcount : ‖∑ z ∈ (A.cubeSystem.cells (j + 1) ((A.label k).succ_le_k j)).pointsIn
        ((A.label k).innerΛ (j + 1) ((A.label k).succ_le_k j)),
      (P z - D.centredFirstValue (A.label k) hG U j z)‖ ≤
      (A.cubeSystem.L : ℝ) ^ (4 * (n - (j.val + 1))) * J *
        ((A.cubeSystem.cellNum n : ℝ) ^ 4 + H.totalVolume k) := by
    refine (norm_sum_le_of_le _ hproj).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hcard := (card_le_univ ((A.cubeSystem.cells (j + 1) ((A.label k).succ_le_k j)).pointsIn
      ((A.label k).innerΛ (j + 1) ((A.label k).succ_le_k j)))).trans_eq
      (A.cubeSystem.card_cells_idx (Nat.succ_le_of_lt j.isLt)
        ((A.label k).ord_le.trans (Nat.le_add_left _ _)) _)
    calc
      _ ≤ (A.cubeSystem.L : ℝ) ^ (4 * (n - (j.val + 1))) *
          (A.cubeSystem.cellNum n : ℝ) ^ 4 * J :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hJ
      _ = (A.cubeSystem.L : ℝ) ^ (4 * (n - (j.val + 1))) * J *
          (A.cubeSystem.cellNum n : ℝ) ^ 4 := mul_right_comm _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (H.totalVolume_nonneg k))
        (by positivity)
  have hsplit := (M.label_agree k).sum_pointsIn_innerΛ_succ hC (Nat.succ_pos j.val)
    ((A.label k).succ_le_k j) ((B.label (M k)).succ_le_k j.succ)
    (D'.centredFirstValue (B.label (M k)) hG' V.toConfig j.succ)
  rw [sum_sub_distrib] at hpull hcount
  -- Insert the action, then the sum of `P`.
  have hsum := norm_le_norm_sub_add _ _ |>.trans
    (add_le_add (hpull.trans (mul_le_mul_of_nonneg_left hvol hE)) hact)
  have htotal := norm_sub_le_norm_sub_add_norm_sub _ _ _ |>.trans (add_le_add hsum hcount)
  exact (congrArg (‖· - _‖) hsplit).trans_le (htotal.trans_eq (by ring))

end CoreLean.WilsonLoop
