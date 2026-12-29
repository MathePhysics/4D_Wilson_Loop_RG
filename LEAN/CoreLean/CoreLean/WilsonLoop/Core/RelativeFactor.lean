module

public import CoreLean.WilsonLoop.Core.ComponentMass
public import CoreLean.WilsonLoop.Core.DensityConstants
public import CoreLean.WilsonLoop.Core.StageData
public import CoreLean.WilsonLoop.Core.StepConstantLocality

/-!
# The relative factor of a component

Core (`BALABAN_CORE.tex`), `def:relative-factor`, `eq:numbers-form`: `𝔗^rel_j(Z) = exp(𝖪_j(Z) + 𝖡_j(Z) + 𝖤_j(Z)) 𝔗_j(Z)`.

* `Label.Formation.boxConstant`: the constant `c_X` of a relic region, read off the formation of the label.
* `CoreTerm.constantAt`: the number `e(i, □; 𝔥_t)`, in the form `eq:numbers-form`.
* `CoreTerm.numbersCost`, `CoreTerm.boundaryCost`, `CoreTerm.cellCost`: `𝖪_j(Z)`, `𝖡_j(Z)`, `𝖤_j(Z)`.
* `CoreTerm.relativeFactor`: `𝔗^rel_j(Z)`.
-/

@[expose] public section

open Finset

open scoped Classical ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The constant `c_X` of a relic region** (Core, `eq:box-density`, `prop:operation-locality`) of a formed label: the constant of the box of the component of the second class which the operation of its scale has made it. The number
of the bonds `Λ_X ∖ G_r` is the same for all orientations `r`, and we take `r = 1`. -/
def Label.Formation.boxConstant (op : ℕ → ROperationParams) (𝔫 : StageNumbers C G) (hG : G.LieInput) : {n : ℕ} → {ℓ : Label C n} → ℓ.Formation → ℕ × Finset (Site C.size) → ℝ
  | _, _, .zero, _ => 0
  | _, _, .step f _ _ _, r => f.boxConstant op 𝔫 hG r
  | n, _, @Label.Formation.operation _ _ ℓ f ρ _, r =>
    if r.1 = n then ∑ X ∈ (ρ.treated \ ρ.first).filter fun X => (C.pi n ℓ.ord_le).unionSites X = r.2, ℓ.boxGaussianLog (op n) X 𝔫 1 hG else f.boxConstant op 𝔫 hG r

namespace CoreTerm

variable [NeZero N] {n : ℕ} (t : CoreTerm C G n) (c : DensityConstants C G) (g : ℕ → ℝ) (op : ℕ → ROperationParams) (γr : ℝ)

/-- **The number `ε_i(□; Ω, Λ)`** of the step to the order `i = j + 1` (Core, `eq:step-numbers`), for a cube `□` of `𝗌_i`. The term `3d log L` is counted for all the bonds of `T^{(i)}` with an end
in `Ω`, as in the constant of the new term (`CoreTerm.stepExponentConstant`). The core counts it for the bonds in `Λ` only and has the factors `L^{3d}` of the other bonds in the measures of the
components, where the weights of the step (`LocalWeights.step`) do not have them. -/
def stepNumber {j : ℕ} (hj : j < C.k) (q : (C.s (j + 1) hj).Idx) (Ω Λ : Finset (Site C.size)) : ℝ :=
  let d : ℝ := Module.finrank ℝ (GaugeGroup.LieSpace c.hG)
  stepConstantAt c.hG hj (g j) (c.ε j).toReal (d / 2 * Real.log (2 * Real.pi / γr)) 0 q Ω Λ -
    3 * d * Real.log C.L * #((C.bondsMeeting (j + 1) hj Ω).filter fun e => C.pointCube (j + 1) hj (C.s (j + 1) hj) e.2 = q)

/-- **The number `e(i, □; 𝔥_t)`** of a term, `i = j + 1` (Core, `eq:numbers-form`): the number of the step at the sets `Ω_i` and `Λ_i ∪ ⋃ X`, the union over the relic regions `(X, i)`, minus the share of `□` in the constants `c_X` of
the relic regions which contain it. -/
def constantAt (j : Fin n) (q : (C.s (j + 1) (t.label.succ_le_k j)).Idx) : ℝ :=
  let R := t.label.relicsAt (j + 1)
  stepNumber c g γr (t.label.succ_le_k j) q (t.label.Ω (j + 1)) (t.label.Λ (j + 1) ∪ R.biUnion Prod.snd) -
    ∑ r ∈ R.filter fun r => (C.s (j + 1) (t.label.succ_le_k j)).unionSites {q} ⊆ r.2,
      t.formation.boxConstant op (c.stageNumbers g) c.hG r / #(univ.filter fun q' => (C.s (j + 1) (t.label.succ_le_k j)).unionSites {q'} ⊆ r.2)

variable (Z : Finset (Site C.size))

/-- **The number `𝖪_n(Z)`** (Core, `def:relative-factor`): the differences of the numbers of the term and of the term of small fields, at the cubes `□` for which `□^{∼1}` meets `Z_i ∩ Z`. -/
def numbersCost : ℝ :=
  ∑ j : Fin n, ∑ q : (C.s (j + 1) (t.label.succ_le_k j)).Idx with ¬ Disjoint ((C.s (j + 1) (t.label.succ_le_k j)).unionSites (enlarge {q})) (t.label.Z (j + 1) ∩ Z),
    |t.constantAt c g op γr j q - stepNumber c g γr (t.label.succ_le_k j) q univ univ|

/-- The cubes of `𝗋_i` which meet a set of sites. -/
def rCubes {i : ℕ} (hi : i ≤ C.k) (S : Finset (Site C.size)) : Finset (C.r i hi).Idx :=
  univ.filter fun Q => ¬ Disjoint ((C.r i hi).unionSites {Q}) S

/-- **The number `𝖡_n(Z)`** (Core, `def:relative-factor`): the bound of the boundary terms and of the relic terms near `Z`. -/
def boundaryCost : ℝ :=
  2 * 104 ^ 4 * PolymerGrid.D7 * c.B₀ * ∑ j : Fin n, (C.R (j + 1) : ℝ) ^ 4 * #(enlargeIter 2 (rCubes (t.label.succ_le_k j) (t.label.Z (j + 1) ∩ Z)))

/-- **The number `N_i(S)`** (Core, `def:relative-factor`): the number of the points of the layer `Γ_i` of the label whose cells meet `S`. -/
def layerCount (i : ℕ) (hi : i ≤ C.k) (S : Finset (Site C.size)) : ℕ :=
  #(((C.cells i hi).pointsIn (t.label.Ω i \ t.label.Ω (i + 1))).filter fun z => ¬ Disjoint ((C.cells i hi).unionSites {z}) S)

/-- **The number `𝖤_n(Z)`** (Core, `def:relative-factor`): the bound of the regular sums and of the `𝐑`-terms of the cells of `Z`, with the numbers `E₁` and `β'` of `thm:inductive`(iii) and the couplings `ĝ`. -/
def cellCost (E₁ β' : ℝ) (ĝ : ℕ → ℝ) : ℝ :=
  E₁ * ∑ j : Fin n, (1 / (1 - (C.L : ℝ) ^ (-β')) + ∑ l ∈ Icc 1 ((j : ℕ) + 1), (ĝ l ^ 2)⁻¹ * (c.Ec l + c.ϱ l)) * t.layerCount (j + 1) (t.label.succ_le_k j) Z +
    E₁ * ∑ l : Fin n, ∑ j : Fin n with l ≤ j,
      (t.layerCount (j + 1) (t.label.succ_le_k j) (Z ∩ (t.label.Λ (l + 1) \ (C.r (l + 1) (t.label.succ_le_k l)).shrinkSites (t.label.Λ (l + 1)) 1)) : ℝ)

variable {t}

/-- **The relative factor `𝔗^rel_n(X)` of a component** (Core, `def:relative-factor`), with the constant `2a_⋆` of the operation of the order `n` in `𝔗_n(X)`. -/
def relativeFactor (Sp : DensitySpaces N C) (heM₁ : c.minimiser.eM₁ ≤ C.mT + C.k) (E₁ β' : ℝ) (ĝ : ℕ → ℝ) (f : t.ComponentForm) (X : t.label.largeComponents) : ℝ≥0∞ :=
  let Z := (C.pi n t.label.ord_le).unionSites X
  ENNReal.ofReal (Real.exp (t.numbersCost c g op γr Z + t.boundaryCost c Z + t.cellCost c Z E₁ β' ĝ)) * t.componentMass c Sp f (op n) heM₁ (2 * (op n).aStar) g X

end CoreTerm

end CoreLean.WilsonLoop

end
