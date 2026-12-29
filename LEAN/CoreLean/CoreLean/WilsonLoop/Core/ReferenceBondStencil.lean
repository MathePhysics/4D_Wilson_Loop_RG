module

public import CoreLean.WilsonLoop.Core.BondStencilVertices

/-!
# A bond-local stencil from an operator on a reference torus

## Main definitions and statements

* `referenceStencilCoeff` reads the matrix entries at the origin of a reference chart.
* `contDiffAt_referenceStencilCoeff` transfers regularity of the reference operator.
* `isDecimatedBondLocalStencil_of_reference` gives a stencil by comparing the value at
  each cell with that at the origin of the reference torus.

## Implementation notes

In `CoreLean.WilsonLoop.Core.BondLocalMapOffsets`, `BondLocalMapStencil.ofTorus` and
`BondLocalMapStencil.isStencilOf_ofTorus` give a stencil for a map of bond fields from a
formula on a box. For a linear formula, `eq_funLeft_comp_stencilOp_of_dependsOn` gives a
stencil followed by a pull-back. Here the operator acts linearly on one field and its
coefficients vary with another. We compare rows in cell charts on the two tori.

The shifts may repeat on the target torus. Only the reference chart needs to index the
columns without repetition. The proof expands the input in single-site fields there.

## References

Supplement `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`, `S-lem:naive-continuum`.
-/

@[expose] public section

open AddAction

noncomputable section

namespace CoreLean.WilsonLoop

variable {D D' J E V W X X' : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {K : ℕ} [AddAction (Site K) X] [AddAction (Site K) X']
  [DecidableEq X] (c : FundamentalChart (Site K) D X)
  (c' : FundamentalChart (Site K) D' X')
  (A : (J → E) → PiLp 2 (fun _ : X ↦ V) →L[ℝ] PiLp 2 (fun _ : X' ↦ W))

/-- The coefficient from `(p,d)` to `(0,d')` on the reference torus, as a function of the
field in the slots (Supplement `S-sec:symbols`, "Symbols"). -/
def referenceStencilCoeff (p : Site K) (d' : D') (d : D) (b : J → E) : V →L[ℝ] W :=
  (PiLp.proj 2 (fun _ : X' ↦ W) (c'.equiv (0, d'))).comp <|
    (A b).comp <| (PiLp.continuousLinearEquiv 2 ℝ (fun _ : X ↦ V)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.single ℝ (fun _ : X ↦ V) (c.equiv (p, d)))

@[simp]
theorem referenceStencilCoeff_apply (p : Site K) (d' : D') (d : D) (b : J → E) (v : V) :
    referenceStencilCoeff c c' A p d' d b v =
      (A b (PiLp.single 2 (c.equiv (p, d)) v)).ofLp (c'.equiv (0, d')) :=
  rfl

variable {A}

/-- The coefficients have the regularity of the reference family (Supplement
`S-lem:naive-continuum`, "Trigonometric polynomials"). -/
theorem contDiffAt_referenceStencilCoeff [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype X] [Fintype X'] {k : WithTop ℕ∞} {b : J → E}
    (h : ContDiffAt ℝ k A b) (p : Site K) (d' : D') (d : D) :
    ContDiffAt ℝ k (referenceStencilCoeff c c' A p d' d) b :=
  contDiffAt_const.clm_comp (h.clm_comp contDiffAt_const)

/-- **A single reference operator supplies the stencil** (Supplement `S-sec:symbols`,
`S-eq:vertex-symbols`). It suffices to transfer each row to the origin on the reference
torus for the specified values of the input field and the slots. -/
theorem isDecimatedBondLocalStencil_of_reference [Fintype D] [NeZero K] {n₀ n n' : ℕ} {Y Y' : Type*}
    [AddAction (Site n₀) Y] [AddAction (Site n') Y']
    {e : FundamentalChart (Site n₀) D Y} {e' : FundamentalChart (Site n') D' Y'}
    {ι₀ : Site n' → Site n₀} {ι : Site n' → Site n} {v : Site K → Fin 4 → ℤ}
    {κ : J → Fin 4} {w : J → Fin 4 → ℤ}
    {B : (Fin 4 × Site n → E) → PiLp 2 (fun _ : Y ↦ V) →L[ℝ] PiLp 2 (fun _ : Y' ↦ W)}
    (h : ∀ b (f : PiLp 2 (fun _ : Y ↦ V)) y d' (g : PiLp 2 (fun _ : X ↦ V)),
      (∀ p d, g.ofLp (c.equiv (p, d)) =
        f.ofLp (e.equiv (ι₀ y + fun i ↦ (v p i : ZMod n₀), d))) →
      (B b f).ofLp (e'.equiv (y, d')) =
        (A (fun j ↦ b (κ j, ι y + fun i ↦ (w j i : ZMod n))) g).ofLp (c'.equiv (0, d'))) :
    IsDecimatedBondLocalStencil e e' ι₀ ι v κ w (referenceStencilCoeff c c' A) B := by
  intro b f y d'
  let _ := Fintype.ofEquiv _ c.equiv
  let g : PiLp 2 (fun _ : X ↦ V) := WithLp.toLp 2 fun x : X ↦
    f.ofLp (e.equiv (ι₀ y + fun i ↦ (v (c.equiv.symm x).1 i : ZMod n₀), (c.equiv.symm x).2))
  have hg (p d) : g.ofLp (c.equiv (p, d)) =
      f.ofLp (e.equiv (ι₀ y + fun i ↦ (v p i : ZMod n₀), d)) := by simp [g]
  rw [h b f y d' g hg]
  let T := (PiLp.proj 2 (fun _ : X' ↦ W) (c'.equiv (0, d'))).comp <|
    (A (fun j ↦ b (κ j, ι y + fun i ↦ (w j i : ZMod n)))).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : X ↦ V)).symm.toContinuousLinearMap
  refine (T.sum_comp_single ℝ (fun _ : X ↦ V) g.ofLp).symm.trans ?_
  rw [← Equiv.sum_comp c.equiv, Fintype.sum_prod_type]
  simp only [hg]
  rfl

/-- **A real multiple of a family with a reference stencil** has the stencil of the multiple of the
reference family. -/
theorem IsDecimatedBondLocalStencil.const_smul_reference [Fintype D] [NeZero K] {n₀ n n' : ℕ}
    {Y Y' : Type*} [AddAction (Site n₀) Y] [AddAction (Site n') Y']
    {e : FundamentalChart (Site n₀) D Y} {e' : FundamentalChart (Site n') D' Y'}
    {ι₀ : Site n' → Site n₀} {ι : Site n' → Site n} {v : Site K → Fin 4 → ℤ}
    {κ : J → Fin 4} {w : J → Fin 4 → ℤ}
    {B B' : (Fin 4 × Site n → E) → PiLp 2 (fun _ : Y ↦ V) →L[ℝ] PiLp 2 (fun _ : Y' ↦ W)}
    (h : IsDecimatedBondLocalStencil e e' ι₀ ι v κ w (referenceStencilCoeff c c' A) B)
    {A' : (J → E) → PiLp 2 (fun _ : X ↦ V) →L[ℝ] PiLp 2 (fun _ : X' ↦ W)} (r : ℝ)
    (hA : ∀ b f, A' b f = r • A b f) (hB : ∀ b f, B' b f = r • B b f) :
    IsDecimatedBondLocalStencil e e' ι₀ ι v κ w (referenceStencilCoeff c c' A') B' :=
  fun b f y d' ↦ by
    simp only [hB, PiLp.smul_apply, h b f y d', Finset.smul_sum, referenceStencilCoeff_apply, hA]

end CoreLean.WilsonLoop
