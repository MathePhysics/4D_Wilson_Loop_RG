module

public import CoreLean.WilsonLoop.Core.StepPolymers

@[expose] public section

/-!
# The exponent of the new term as a sum over polymers

Core, the proof of `thm:step-density`, "The terms at scale `n + 1`": the logarithm of the inner integral, the logarithm of the factor `z^{(n)}_out`, and the terms
which the change of variables creates are a constant and the sum of the numbers `P(X)` over the domains of `𝐃_{n+1}`.

* `HistoryTests.BoundaryChangeStep.stepPolymer`: the numbers `P(X) = 𝖤^ã(X) + 𝖤^d(X) + 𝖹(X) + v'(X) + ℜ(X) + 𝔚(X) + 𝖩(X)`.
* `HistoryTests.BoundaryChangeStep.sum_stepPolymer`: their sum, with the constant.
-/

open Finset MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit
  RetainedVariational RetainedSmallField GaugeGroup GaugeGroup.LieSpace WalkFamilies Cubes CubeGrid DomainSeq
open WalkFamilies.ActStep

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ}
  {ℓ : Label C n} {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ) (Λ : Finset (C.r (n + 1) hk).Idx)
  {rM : ℝ} {F : ActNums} {hj : n + 1 ≤ S.seqDom.k} {mw : ℕ} {hmw : mw ≤ (oldSeq S.seqDom n).mM} {hC : RetainedBaseCells (oldSeq S.seqDom n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.seqDom.L S.seqDom.mT))} [Fact (S.seqDom.IsWide ΩD)] (A : ActStep S.P.hG rM F hj hmw hC ΩD γ CD)

namespace HistoryTests.BoundaryChangeStep

/-- The terms `𝗃_b` of the change of variables at the outer variable (Core, `eq:change-jacobian`). -/
def jacobianAt (Aout : σ.outerBonds Λ → LieSpace S.P.hG) (b : S.unitBonds) : ℝ :=
  boundaryJacobianTerm S.g (H.ϑ n).toReal (C.bondOfUnitBond n hk S.unitBonds ⁻¹' S.boundaryBonds)
    (C.bondOfUnitBond n hk S.unitBonds ⁻¹' ↑(C.fluctTestBonds hk σ.region)) (fun b => S.boundaryField (C.bondOfUnitBond n hk S.unitBonds b)) b
      (S.outerVariable Λ Aout b)

/-- The end of a bond of `T^{(n)}` by which it is attached to a cube: the first end if it lies in `Ω_{n+1}`, and the second end otherwise. The first end of a bond of
`𝖲` need not lie in `Ω_{n+1}` (`FINDINGS.md`, F635). -/
def bondSite (b : Fin 4 × Site (C.cellNum n)) : Site C.size :=
  if (C.cells n hk.le).centre b.2 ∈ (C.r (n + 1) hk).unionSites (σ.region : Finset _) then (C.cells n hk.le).centre b.2 else (C.cells n hk.le).centre (b.2 + unit _ b.1)

/-- The terms `𝖩(X)` of a step (Core, the proof of `thm:step-density`): the sum of the `𝗃_b` over the bonds `b` for which `X` is the single cube of the end of `b` in
`Ω_{n+1}`. -/
def jacobianPolymer (Aout : σ.outerBonds Λ → LieSpace S.P.hG) (X : Finset (C.pi (n + 1) hk).Idx) : ℝ :=
  (C.pi (n + 1) hk).cubePolymer (fun u => bondSite (σ := σ) (C.bondOfUnitBond n hk S.unitBonds u)) (S.jacobianAt Λ Aout) X

/-- The terms `𝖹(X)` of a step (Core, `eq:jacobian-polymer`), over all the bonds of `𝖼(Ω_{n+1})`, at the reference field. -/
def jacobianFactorPolymer (X : Finset (C.pi (n + 1) hk).Idx) : ℝ :=
  centralPolymer S.P.hG H.cubeTest.r C.L (C.levelGrid n hk) C.M S.stepReference.toConfig (ℓ.stepCoordinateSets S.hLR σ.region).coarse X

/-- **The numbers `P(X)`** (Core, `eq:new-boundary-term`): the terms `𝖤^ã(X)` and `𝖤^d(X)` of the inner integral, `𝖹(X)`, the outer potentials `v'(X)`, the terms
`ℜ(X)` and `𝔚(X)` of the weights, for potentials `vR` and `vW`, and the terms `𝖩(X)` of the change of variables. -/
def stepPolymer (Ea Ed : Finset (C.pi (n + 1) hk).Idx → ℂ) (Λ₀ Λ' : Finset (scaleGrid S.seqDom (n + 1)).Idx) (b V T : Finset (scaleGrid S.seqDom n).Idx → ℂ)
    (vR vW : Finset A.cubes.Idx → ℂ) (Aout : σ.outerBonds Λ → LieSpace S.P.hG) (X : Finset (C.pi (n + 1) hk).Idx) : ℂ :=
  Ea X + Ed X + (S.jacobianFactorPolymer X : ℂ) +
    A.remainderTerm (stepGrid S.seqDom hj) (A.outerPotential Λ₀ Λ' b V T) X + A.remainderTerm (stepGrid S.seqDom hj) vR X +
      A.remainderTerm (stepGrid S.seqDom hj) vW X +
        (S.jacobianPolymer Λ Aout X : ℂ)

variable {S Λ}

/-- **The terms at the scale `n + 1`** (Core, the proof of `thm:step-density`): the logarithms of the factors `z_in`, `z_out`, and of the Gaussian integral, the
exponent of the inner integral, and the terms of the change of variables are the constant `½ N_S log(2π/γ_r) + ∑_c 3d log L` and the sum of the `P(X)`. -/
theorem sum_stepPolymer (hV : IsRealUnitAverage G H.cubeTest.r C.L S.stepReference.toConfig (ℓ.stepCoordinateSets S.hLR σ.region).coarse)
    {Ea Ed : Finset (C.pi (n + 1) hk).Idx → ℂ} {Λ₀ Λ' : Finset (scaleGrid S.seqDom (n + 1)).Idx} {b V T : Finset (scaleGrid S.seqDom n).Idx → ℂ}
    {vR vW : Finset A.cubes.Idx → ℂ} (hT : ∀ Y, ¬ IsConn Y → T Y = 0) {q cd : ℝ} (hq : (q : ℂ) = cd + ∑ X ∈ domains (C.pi (n + 1) hk).num, Ed X)
    {κ : Type} [Fintype κ] {c : S.unitBonds → κ} {𝔨 : ∀ X, QuadraticForm ℝ (c ⁻¹' {X} → LieSpace S.P.hG)} {Aout : σ.outerBonds Λ → LieSpace S.P.hG}
    (hR : ((weightRemainder c (S.totalOuterForm Λ) 𝔨 (S.change (S.outerVariable Λ Aout)) : ℝ) : ℂ) =
      ∑ X ∈ domains (C.pi (n + 1) hk).num, A.remainderTerm (stepGrid S.seqDom hj) vR X)
    (hW : ((weightChange c 𝔨 (S.outerVariable Λ Aout) (S.change (S.outerVariable Λ Aout)) : ℝ) : ℂ) =
      ∑ X ∈ domains (C.pi (n + 1) hk).num, A.remainderTerm (stepGrid S.seqDom hj) vW X) :
    (Real.log (S.centralFactorIn Λ) + (q : ℂ) +
          ((∑ Y ∈ univ.filter (fun Y => Meets Λ₀ Y ∧ Disjoint (gset S.seqDom n Y) (gset S.seqDom (n + 1) Λ')), b Y +
              ∑ Y ∈ (domains (scaleCells S.seqDom n)).filter (fun Y => Disjoint (gset S.seqDom n Y) (gset S.seqDom (n + 1) Λ')), V Y) +
            (∑ Y, T Y + ∑ X ∈ univ.filter (fun X => (scaleGrid S.seqDom (n + 1)).Conn X), Ea X))) +
        Real.log (S.centralFactorOut Λ) + S.changeExponent Λ c 𝔨 Aout =
      ((cd + 3 * Module.finrank ℝ (LieSpace S.P.hG) * #(ℓ.stepCoordinateSets S.hLR σ.region).coarse * Real.log C.L : ℝ) : ℂ) +
        ∑ X ∈ domains (C.pi (n + 1) hk).num, S.stepPolymer Λ A Ea Ed Λ₀ Λ' b V T vR vW Aout X := by
  -- the central factors
  have hz := hV.centralFactor_pos S.P.hG
  rw [← S.centralFactorIn_mul_centralFactorOut (Λ := Λ)] at hz
  have h1 : ((Real.log (S.centralFactorIn Λ) : ℝ) : ℂ) + (Real.log (S.centralFactorOut Λ) : ℝ) =
      ((3 * Module.finrank ℝ (LieSpace S.P.hG) * #(ℓ.stepCoordinateSets S.hLR σ.region).coarse * Real.log C.L : ℝ) : ℂ) +
        ∑ X ∈ domains (C.pi (n + 1) hk).num, (S.jacobianFactorPolymer X : ℂ) := by
    rw [← Complex.ofReal_add, ← Real.log_mul (left_ne_zero_of_mul hz.ne') (right_ne_zero_of_mul hz.ne'), S.centralFactorIn_mul_centralFactorOut]
    refine (congrArg _ (log_centralFactor_eq_sum_polymer (g := C.levelGrid n hk) (M := C.M) hV C.L_pos.ne')).trans ?_
    rw [Complex.ofReal_add]
    exact congrArg _ (Complex.ofReal_sum _ _)
  -- the outer potentials
  have h2 : ∑ X ∈ domains (C.pi (n + 1) hk).num, A.remainderTerm (stepGrid S.seqDom hj) (A.outerPotential Λ₀ Λ' b V T) X =
      (∑ Y ∈ univ.filter (fun Y => Meets Λ₀ Y ∧ Disjoint (gset S.seqDom n Y) (gset S.seqDom (n + 1) Λ')), b Y +
        ∑ Y ∈ (domains (scaleCells S.seqDom n)).filter (fun Y => Disjoint (gset S.seqDom n Y) (gset S.seqDom (n + 1) Λ')), V Y) + ∑ Y, T Y :=
    A.sum_outerPolymer (H := stepGrid S.seqDom hj) (pow_dvd_pow _ (Nat.add_le_add_left n.le_succ _)) (Λ₀ := Λ₀) (Λ' := Λ') (b := b) (V := V) hT
  -- the terms of the logarithm of the inner integral
  have h3 : ∑ X ∈ univ.filter (fun X => (scaleGrid S.seqDom (n + 1)).Conn X), Ea X = ∑ X ∈ domains (C.pi (n + 1) hk).num, Ea X :=
    sum_congr (Finset.ext fun X => ⟨fun h => mem_domains.2 (mem_filter.1 h).2, fun h => mem_filter.2 ⟨mem_univ _, mem_domains.1 h⟩⟩) fun _ _ => rfl
  -- the terms of the change of variables
  have h4 : ((S.changeExponent Λ c 𝔨 Aout : ℝ) : ℂ) = ∑ X ∈ domains (C.pi (n + 1) hk).num, A.remainderTerm (stepGrid S.seqDom hj) vR X +
      ∑ X ∈ domains (C.pi (n + 1) hk).num, A.remainderTerm (stepGrid S.seqDom hj) vW X +
        ∑ X ∈ domains (C.pi (n + 1) hk).num,
          (S.jacobianPolymer Λ Aout X : ℂ) := by
    have h6 : ∑ b, S.jacobianAt Λ Aout b = ∑ X ∈ domains (C.pi (n + 1) hk).num, S.jacobianPolymer Λ Aout X := ((C.pi (n + 1) hk).sum_cubePolymer _ _).symm
    rw [← hR, ← hW, ← Complex.ofReal_sum, ← h6, ← Complex.ofReal_add, ← Complex.ofReal_add]
    rfl
  have h5 : ∑ X ∈ domains (C.pi (n + 1) hk).num, S.stepPolymer Λ A Ea Ed Λ₀ Λ' b V T vR vW Aout X =
      ∑ X ∈ domains (C.pi (n + 1) hk).num, Ea X + ∑ X ∈ domains (C.pi (n + 1) hk).num, Ed X +
        ∑ X ∈ domains (C.pi (n + 1) hk).num, (S.jacobianFactorPolymer X : ℂ) +
        ∑ X ∈ domains (C.pi (n + 1) hk).num, A.remainderTerm (stepGrid S.seqDom hj) (A.outerPotential Λ₀ Λ' b V T) X +
        ∑ X ∈ domains (C.pi (n + 1) hk).num, A.remainderTerm (stepGrid S.seqDom hj) vR X +
        ∑ X ∈ domains (C.pi (n + 1) hk).num, A.remainderTerm (stepGrid S.seqDom hj) vW X +
        ∑ X ∈ domains (C.pi (n + 1) hk).num,
          (S.jacobianPolymer Λ Aout X : ℂ) := by
    have h7 : ∀ (s : Finset (Finset (C.pi (n + 1) hk).Idx)) (f₁ f₂ f₃ f₄ f₅ f₆ f₇ : Finset (C.pi (n + 1) hk).Idx → ℂ),
        ∑ X ∈ s, (f₁ X + f₂ X + f₃ X + f₄ X + f₅ X + f₆ X + f₇ X) =
          ∑ X ∈ s, f₁ X + ∑ X ∈ s, f₂ X + ∑ X ∈ s, f₃ X + ∑ X ∈ s, f₄ X + ∑ X ∈ s, f₅ X + ∑ X ∈ s, f₆ X + ∑ X ∈ s, f₇ X := fun s f₁ f₂ f₃ f₄ f₅ f₆ f₇ => by
      simp only [sum_add_distrib]
    exact h7 _ _ _ _ _ _ _ _
  rw [h5, h4, h3, hq, Complex.ofReal_add]
  linear_combination h1 - h2

end HistoryTests.BoundaryChangeStep

end WilsonLoop

end CoreLean

end
