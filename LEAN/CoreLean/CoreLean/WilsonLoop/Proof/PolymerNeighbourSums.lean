module

public import CoreLean.WilsonLoop.Proof.PolymerVertexSum

/-!
# Neighbour sums for components and old members

## Main statements

`DressedLoopForm.IsDressed.polymer_neighbour_sums` proves the two estimates of
[WL] `prop:rooted-sums`(v) for arbitrary finite families of neighbours. The
charges in `lem:tree-bound`(ii) are the number of cubes of a component and
`ν (σ(W) + 1) / 128` for a member. The second estimate also bounds the marks.

## Implementation notes

Both sums use `SimpleGraph.RootedSumLE`. At a member we count components at
each cube meeting its body. At a component we count members at each of its
cubes, using the inclusion of body contacts in the member's cube set.

## References

[WL] `lem:coarse-cubes`, `eq:member-cube-set`, `lem:tree-bound`,
`eq:count-conditions`, `prop:rooted-sums`(i),(v).
-/

public section

open Finset SimpleGraph
open scoped ENNReal

/-- Sum a rooted bound over an arbitrary finite set of points, as in the two
directions of [WL] `prop:rooted-sums`(v). A vertex meeting several points can
be counted at all of them. -/
theorem SimpleGraph.RootedSumLE.sum_le_card_mul_of_not_disjoint
    {V X : Type*} {K : V → Finset X} {p : V → Prop} {f : V → ℝ} {B : ℝ}
    (h : RootedSumLE K p f B) (hf : ∀ v, p v → 0 ≤ f v)
    {T : Finset X} {S : Finset V} (hS : ∀ v ∈ S, p v ∧ ¬Disjoint T (K v)) :
    ∑ v ∈ S, f v ≤ #T * B := by
  classical
  refine (sum_le_sum_sum_of_forall_exists_mem (t := T)
    (u := fun x ↦ {v ∈ S | x ∈ K v}) ?_ ?_).trans ?_
  · intro v hv
    obtain ⟨x, hx, hxv⟩ := not_disjoint_iff.mp (hS v hv).2
    exact ⟨x, hx, mem_filter.mpr ⟨hv, hxv⟩⟩
  · exact fun _ _ v hv ↦ hf v (hS v (mem_filter.mp hv).1).1
  · rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun x _ ↦ h x _ fun v hv ↦ ?_
    obtain ⟨hvS, hxv⟩ := mem_filter.mp hv
    exact ⟨hxv, (hS v hvS).1⟩

namespace CoreLean.WilsonLoop

open _root_.CoreLean.PolymerGrid in
/-- The component weight with its tree charge at one cube, for any nonnegative
prefactor `A` (in [WL] `prop:rooted-sums`(v), `L⁴ exp(-κ')`). -/
theorem Cubes.rootedSumLE_componentWeight {m : ℕ} [NeZero m] {r A : ℝ}
    (hr : 10 ≤ r) (hA : 0 ≤ A) :
    RootedSumLE (fun Q : Finset (Cube m) ↦ Q) Cubes.IsConn
      (fun Q ↦ A * Real.exp (-(r - 3) * #Q) * Real.exp (2 * #Q)) A := by
  intro Δ S hS
  calc
    _ = A * ∑ Q ∈ S, Real.exp (-(r - 5) * #Q) := by
      rw [mul_sum]
      refine sum_congr rfl fun Q _ ↦ ?_
      dsimp only
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
    _ ≤ A := mul_le_of_le_one_right hA (Cubes.sum_exp_connected_le hr Δ S hS)

namespace DressedLoopForm.IsDressed

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {k : ℕ} {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  {F : DressedLoopForm t γ (d := d)} [Fintype κ] {Λ : ℝ} {π : ∀ i, UnitaryRep G (d i)}
  {c : DressedLoopConstants Λ} {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}

/-- The number of coarse cubes meeting an old member's dependence set in
[WL] `prop:rooted-sums`(v), from `lem:coarse-cubes`. -/
theorem card_meeting_body_le (hF : F.IsDressed π c b a hG) (hk : k + 1 ≤ C.k)
    (hΛ : 1 ≤ Λ) (hL : 8 ≤ C.L) {W : TermGroup C γ t.label.ord_le} (hW : W ∈ F.groups) :
    (#((C.pi (k + 1) hk).meeting W.body) : ℝ) ≤ 625 * unitConstant Λ * (W.2.size + 1) := by
  have hu := one_le_unitConstant hΛ
  have hcount := W.mul_card_meeting_body_le hk hL (hF.isConnected_domain W hW)
  have hdom := (W.2.card_domain_le_geomSize C.M).trans (hF.geomSize_le W hW)
  have hnat : #((C.pi (k + 1) hk).meeting W.body) ≤ 625 * (1 + #W.2.domain) := by
    apply Nat.le_of_mul_le_mul_left _ C.L_pos
    refine hcount.trans ?_
    rw [mul_left_comm, mul_add C.L, mul_one]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ C.L_pos) _)
  have hreal : (#((C.pi (k + 1) hk).meeting W.body) : ℝ) ≤
      625 * (1 + (#W.2.domain : ℝ)) := by exact_mod_cast hnat
  exact hreal.trans (by linarith only [hu, hdom])

/-- The charged weight of touched members at one cube in [WL] `prop:rooted-sums`(v).
Part (i) pays for the size exponent after adding twice the member charge. -/
theorem rootedSumLE_polymerMember_of_oldSumLE (hF : F.IsDressed π c b a hG) (hk : k + 1 ≤ C.k)
    {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M))
    (hΛ : 1 ≤ Λ) (hν : c.ν ≤ 1 / (1.2 * 10 ^ 6 * Λ)) (hL : 81 * Λ ≤ C.L)
    {E : ℝ} (hE : 0 ≤ E)
    {y : TermGroup C γ t.label.ord_le → ℝ≥0∞} (hold : F.OldSumLE c y (ENNReal.ofReal E)) :
    RootedSumLE (fun W : TermGroup C γ t.label.ord_le ↦ W.cubeSet (C.pi (k + 1) hk) Λ)
      (fun W ↦ W ∈ F.groups)
      (fun W ↦ (y W).toReal *
        Real.exp (1 / 60 + c.ν / 64 + 3 / 64 * c.ν * W.2.size) *
        Real.exp (2 * (c.ν / 128 * (W.2.size + 1))))
      (Real.exp (1 / 50) * boxCount c.ν Λ (unitConstant Λ) C.L C.M * E) := by
  intro Δ S hS
  have hK := boxCount_nonneg c.ν (zero_le_one.trans hΛ) (unitConstant Λ) C.L C.M
  -- Restrict (i) to this finite family before converting the sum to ℝ.
  let f := fun W : TermGroup C γ t.label.ord_le ↦
    ENNReal.ofReal (Real.exp (c.ν / 16 * W.2.size)) * y W
  have hsum : ∑ W ∈ S, f W ≤ ENNReal.ofReal (boxCount c.ν Λ (unitConstant Λ) C.L C.M * E) := by
    rw [ENNReal.ofReal_mul hK]
    refine le_trans ?_ (hF.tsum_weight_cubeSet_le hk hγ hold hL Δ)
    refine le_trans (le_of_eq (sum_congr rfl ?_)) (sum_le_tsum S)
    intro W hW
    exact (Set.indicator_of_mem (s := {W | W ∈ F.groups ∧ Δ ∈ W.cubeSet (C.pi (k + 1) hk) Λ})
      (hS W hW).symm f).symm
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum
  rw [ENNReal.toReal_sum (ENNReal.sum_ne_top.mp (hsum.trans_lt ENNReal.ofReal_lt_top).ne),
    ENNReal.toReal_ofReal (mul_nonneg hK hE)] at hreal
  -- Twice the charge adds ν/64 to the constant and νσ/64 to the size exponent.
  have hsmall : c.ν ≤ 1 / (1.2 * 10 ^ 6) := hν.trans
    (one_div_le_one_div_of_le (by norm_num) (le_mul_of_one_le_right (by norm_num) hΛ))
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hreal (Real.exp_pos _).le)
  rw [mul_sum]
  refine sum_le_sum fun W _ ↦ ?_
  dsimp only [f]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    mul_assoc, ← Real.exp_add, ← mul_assoc (Real.exp (1 / 50)), ← Real.exp_add,
    mul_comm _ (y W).toReal]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hsmall]))
    ENNReal.toReal_nonneg

/-- Charged members at a cube in [WL] `prop:rooted-sums`(v) for the step norms. -/
theorem rootedSumLE_polymerMember (hF : F.IsDressed π c b a hG) (hk : k + 1 ≤ C.k)
    {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m}
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M))
    (hΛ : 1 ≤ Λ) (hν : c.ν ≤ 1 / (1.2 * 10 ^ 6 * Λ)) (hL : 81 * Λ ≤ C.L)
    {E : ℝ} (hE : 0 ≤ E) (hold : F.oldSum c ≤ ENNReal.ofReal E) :
    RootedSumLE (fun W : TermGroup C γ t.label.ord_le ↦ W.cubeSet (C.pi (k + 1) hk) Λ)
      (fun W ↦ W ∈ F.groups)
      (fun W ↦ (F.stepNorm W).toReal *
        Real.exp (1 / 60 + c.ν / 64 + 3 / 64 * c.ν * W.2.size) *
        Real.exp (2 * (c.ν / 128 * (W.2.size + 1))))
      (Real.exp (1 / 50) * boxCount c.ν Λ (unitConstant Λ) C.L C.M * E) :=
  rootedSumLE_polymerMember_of_oldSumLE hF hk hγ hΛ hν hL hE (F.oldSumLE_stepNorm_iff.mpr hold)

/-- The two neighbour sums for the bipartite graph of coarse components and
old members in [WL] `prop:rooted-sums`(v). With `ε = 2 exp(1/50) K_box E`,
these give half the member charge and `ε/2` times the component charge,
respectively. The estimates hold before imposing `ε ≤ 1` for `lem:tree-bound`. -/
theorem polymer_neighbour_sums_of_oldSumLE {C : CubeSystem} {κ : Type*} [DecidableEq κ]
    {γ : κ → List (Bond C.size)} {k : ℕ} (hk : k + 1 ≤ C.k) {N : ℕ} {G : GaugeGroup N}
    {t : CoreTerm C G k} {d : κ → ℕ} (F : DressedLoopForm t γ (d := d))
    [Fintype κ] {Λ : ℝ} {π : ∀ i, UnitaryRep G (d i)}
    (c : DressedLoopConstants Λ) {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
    {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size}
    {ℓ : κ → Loop m} (r κ' E : ℝ)
    (hF : F.IsDressed π c b a hG)
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M))
    (hν : c.ν ≤ 1 / (1.2 * 10 ^ 6 * Λ)) (hL : 6 * 10 ^ 6 * Λ * unitConstant Λ ≤ C.L)
    (hr : 10 ≤ r) (hκ : (C.L : ℝ) ^ 4 * Real.exp (-κ') ≤ c.ν / (160000 * unitConstant Λ))
    (hE : 0 ≤ E)
    {y : TermGroup C γ t.label.ord_le → ℝ≥0∞} (hold : F.OldSumLE c y (ENNReal.ofReal E)) :
    (∀ W ∈ F.groups, ∀ S : Finset (Finset (C.pi (k + 1) hk).Idx),
      (∀ Q ∈ S, Cubes.IsConn Q ∧ ¬Disjoint Q ((C.pi (k + 1) hk).meeting W.body)) →
      (∑ Q ∈ S, ((C.L : ℝ) ^ 4 * Real.exp (-κ')) *
        Real.exp (-(r - 3) * #Q) * Real.exp (2 * #Q)) ≤ c.ν / 128 * (W.2.size + 1) / 2) ∧
    (∀ Q : Finset (C.pi (k + 1) hk).Idx, ∀ S : Finset (TermGroup C γ t.label.ord_le),
      (∀ W ∈ S, W ∈ F.groups ∧ ¬Disjoint Q ((C.pi (k + 1) hk).meeting W.body)) →
      (∑ W ∈ S, (y W).toReal *
        Real.exp (1 / 60 + c.ν / 64 + 3 / 64 * c.ν * W.2.size) *
        Real.exp (2 * (c.ν / 128 * (W.2.size + 1)))) ≤
      #Q * (Real.exp (1 / 50) * boxCount c.ν Λ (unitConstant Λ) C.L C.M * E)) := by
  rcases isEmpty_or_nonempty κ with hempty | hne
  · -- There are no members. Positivity of Λ still follows from the reserve.
    have hΛ : 0 ≤ Λ := by linarith [one_div_pos.mp (c.ν_pos.trans_le hν)]
    have hK := boxCount_nonneg c.ν hΛ (unitConstant Λ) C.L C.M
    refine ⟨fun W ↦ isEmptyElim W.2, fun Q S _ ↦ ?_⟩
    rw [eq_empty_of_isEmpty S, sum_empty]
    positivity
  have hΛ : 1 ≤ Λ := by linarith [hγ.two_le]
  have hu := one_le_unitConstant hΛ
  have hL' : 81 * Λ ≤ C.L := by nlinarith
  constructor
  · intro W hW S hS
    have hL8 : 8 ≤ C.L := by
      exact_mod_cast (show (8 : ℝ) ≤ C.L by linarith)
    have hroot := Cubes.rootedSumLE_componentWeight (m := (C.pi (k + 1) hk).num) hr
      (show 0 ≤ (C.L : ℝ) ^ 4 * Real.exp (-κ') by positivity)
    refine (hroot.sum_le_card_mul_of_not_disjoint
      (T := (C.pi (k + 1) hk).meeting W.body) (S := S) (fun _ _ ↦ by positivity)
      (fun Q hQ ↦ ⟨(hS Q hQ).1, fun hd ↦ (hS Q hQ).2 hd.symm⟩)).trans ?_
    have hu' : 0 < unitConstant Λ := zero_lt_one.trans_le hu
    have hσ := W.2.size_nonneg
    refine (mul_le_mul (hF.card_meeting_body_le hk hΛ hL8 hW) hκ (by positivity)
      (by positivity)).trans_eq ?_
    field_simp
    ring
  · intro Q S hS
    have hroot := hF.rootedSumLE_polymerMember_of_oldSumLE hk hγ hΛ hν hL' hE hold
    refine hroot.sum_le_card_mul_of_not_disjoint (fun _ _ ↦ by positivity) fun W hW ↦ ?_
    exact ⟨(hS W hW).1, fun hd ↦
      (hS W hW).2 (hd.mono_right (W.meeting_body_subset_cubeSet _ Λ))⟩

/-- The two neighbour sums in [WL] `prop:rooted-sums`(v) for the step norms. -/
theorem polymer_neighbour_sums {C : CubeSystem} {κ : Type*} [DecidableEq κ]
    {γ : κ → List (Bond C.size)} {k : ℕ} (hk : k + 1 ≤ C.k) {N : ℕ} {G : GaugeGroup N}
    {t : CoreTerm C G k} {d : κ → ℕ} (F : DressedLoopForm t γ (d := d))
    [Fintype κ] {Λ : ℝ} {π : ∀ i, UnitaryRep G (d i)}
    (c : DressedLoopConstants Λ) {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
    {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size}
    {ℓ : κ → Loop m} (r κ' E : ℝ)
    (hF : F.IsDressed π c b a hG)
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M))
    (hν : c.ν ≤ 1 / (1.2 * 10 ^ 6 * Λ)) (hL : 6 * 10 ^ 6 * Λ * unitConstant Λ ≤ C.L)
    (hr : 10 ≤ r) (hκ : (C.L : ℝ) ^ 4 * Real.exp (-κ') ≤ c.ν / (160000 * unitConstant Λ))
    (hE : 0 ≤ E) (hold : F.oldSum c ≤ ENNReal.ofReal E) :
    (∀ W ∈ F.groups, ∀ S : Finset (Finset (C.pi (k + 1) hk).Idx),
      (∀ Q ∈ S, Cubes.IsConn Q ∧ ¬Disjoint Q ((C.pi (k + 1) hk).meeting W.body)) →
      (∑ Q ∈ S, ((C.L : ℝ) ^ 4 * Real.exp (-κ')) *
        Real.exp (-(r - 3) * #Q) * Real.exp (2 * #Q)) ≤ c.ν / 128 * (W.2.size + 1) / 2) ∧
    (∀ Q : Finset (C.pi (k + 1) hk).Idx, ∀ S : Finset (TermGroup C γ t.label.ord_le),
      (∀ W ∈ S, W ∈ F.groups ∧ ¬Disjoint Q ((C.pi (k + 1) hk).meeting W.body)) →
      (∑ W ∈ S, (F.stepNorm W).toReal *
        Real.exp (1 / 60 + c.ν / 64 + 3 / 64 * c.ν * W.2.size) *
        Real.exp (2 * (c.ν / 128 * (W.2.size + 1)))) ≤
      #Q * (Real.exp (1 / 50) * boxCount c.ν Λ (unitConstant Λ) C.L C.M * E)) :=
  polymer_neighbour_sums_of_oldSumLE hk F c r κ' E hF hγ hν hL hr hκ hE
    (F.oldSumLE_stepNorm_iff.mpr hold)

end DressedLoopForm.IsDressed

end CoreLean.WilsonLoop
