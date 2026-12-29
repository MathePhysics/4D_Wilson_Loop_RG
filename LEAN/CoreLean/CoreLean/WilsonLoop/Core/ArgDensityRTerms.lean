module

public import CoreLean.WilsonLoop.Core.DensityRTermsDomain
public import CoreLean.WilsonLoop.Core.ArgDensityTerms

@[expose] public section

/-!
# The potential of the old `𝐑`-terms of a density

Core, `cor:layer-r-potentials` with its last sentence: the potential of the `𝐑`-part of a density in a step, as a function of the arguments of the new boundary term. The sum over the scales
converges, since an uncollected domain of the scale `j` meets the layers of an index less than `j + D_j` only.

* `CoreTerm.rLayer`: the greatest layer `min(n, j + D_j - 1)`.
* `CoreTerm.IsDensityTerm.rIdx_reads`: the terms are connected and read the bonds of `X^{∼3}`.
* `CoreTerm.IsDensityTerm.isArgPotential_rPart`: the theorem.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField SequenceOperators RetainedAdmissiblePair
open Cubes CubeGrid Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {R₀ : ℕ} [NeZero R₀]

namespace CoreTerm

variable {t : CoreTerm C G n} {D : DomainSeq C.toScales C.eM C.eM_le_mT R₀} {c : DensityConstants C G} {Dc : DensityCouplings N C} {Sp : DensitySpaces N C}

/-- The greatest layer which an uncollected domain of the scale `j` can meet. -/
def rLayer (c : DensityConstants C G) (n j : ℕ) : ℕ := min n (j + c.collection.depth C j - 1)

theorem IsDensityTerm.rIdx_reads {hn : n ≤ D.toSeqDom.k} (h : t.IsDensityTerm c Dc Sp) :
    ∀ i ∈ t.action.rIdx t.label D hn, Cubes.IsConn i.2 ∧ ReadsOn i.dom ((t.action.rFam D hn i).onPairs i.2) :=
  fun _ hi => ⟨(h.rTerm_facts hi).1, (h.rTerm_facts hi).2.1⟩

variable {j : ℕ} {hG : G.LieInput} {rM : ℝ} {F : WalkNums} {hj : n < D.toSeqDom.k} {mw : ℕ}
  {hmw' : mw ≤ (oldSeq D.toSeqDom n).mM} {hC : RetainedBaseCells (oldSeq D.toSeqDom n) mw} {Q : PairSetting hG D.toSeqDom}
  {U : Config N (SequenceAverages.N0 D.toSeqDom)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ} {ΩD : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))} [Fact (D.toSeqDom.IsWide ΩD)]
  {O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} {Y D₀ : Finset (Site (SequenceAverages.N0 D.toSeqDom))}
  {Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 D.toSeqDom))} {An : Finset (Site (SequenceAverages.N0 D.toSeqDom))}
  {fl : ScaleForms N (SequenceAverages.N0 D.toSeqDom)} {𝒟 : Set (RepArgs N (SequenceAverages.N0 D.toSeqDom) j)} {a : RepArgs N (SequenceAverages.N0 D.toSeqDom) j → Fd N D.toSeqDom n}
  {R : Set (Bd D.toSeqDom n)} {s s' g Bb : ℝ} {Yt Ys : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))} {βd t₀ n' γ₀ : ℝ} {Y' : Finset (scaleGrid D.toSeqDom n).Idx}

/-- **The potential of the old `𝐑`-terms of a density with the domain `Y'`** (`cor:layer-r-potentials`): at the arguments at which the terms with `X̂ ⊂ Y'` are defined. -/
theorem IsDensityTerm.isArgPotential_rPart (h : t.IsDensityTerm c Dc Sp) (hr : RangedArgs hG O Y D₀ Rb An fl 𝒟 a R s s' g Bb Yt Ys βd t₀ n' γ₀ Y')
    (hle : G.carrier ≤ G.complexified) (hκ : 0 < κp) (hmM : 3 ≤ mw) (hR : IsRowsMap O g s')
        (hL : 11 ≤ C.L) (hβ : F.β ≤ 1) (hLω : (C.L : ℝ) ^ 3 * layerOmega D.toSeqDom F ≤ 1)
    (hn' : 0 ≤ n') (hn1 : 6 * (C.L : ℝ) ^ 3 * n' ≤ 1) (hD : ∀ i ≤ n, D.Ω i = t.label.Ω i) (hϱ : ∀ i : Fin (n + 1), 0 ≤ c.ϱ i)
    (hdom : ∀ i ∈ t.action.rIdx t.label D hj.le, i.hat ⊆ Y' → ∀ z ∈ rSites D hj.le i, z.cast D.size_eq_N0 ∈ D₀)
    (hYs : ∀ i ∈ t.action.rIdx t.label D hj.le, i.hat ⊆ Y' → i.dom ⊆ Ys) {ts η cζ : ℝ}
    (hread : ∀ x ∈ 𝒟, ∀ i ∈ t.action.rIdx t.label D hj.le, i.hat ⊆ Y' → x ∈ moveRead hG i.dom n F.β ts ((t.action.rFam D hj.le i).pairSet i.2))
    (hκ₂ : 5 * (kappaC + 6) ≤ c.κ) (hκp : 2 ^ 10 * c.κ ≤ κp) (hη0 : 0 < η) (hη : 2 * η ≤ ts) (hη₀ : 2 * (C.L : ℝ) ^ 3 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb ≤ η)
    (hcζ : 0 ≤ cζ) (hζ : ∀ (k : Fin 4 → Fin (StepCubes.stepQ D.toSeqDom n)) X, ZetaBounds D.toSeqDom X n cζ (StepCubes.stepZeta D.toSeqDom n k)) {b : ℝ}
    (hb : 2 ^ 39 * PolymerGrid.D7 * (1 + 3 * cζ) * (η / ts) * (∑ j ∈ (t.action.rIdx t.label D hj.le).image Sigma.fst,
      (C.L : ℝ) ^ (4 * (n - (j : ℕ))) * ((C.L : ℝ) ^ 3 * layerOmega D.toSeqDom F) ^
          (n - rLayer c n j - 1) * c.ϱ j) *
        Real.exp (-(4 / 5 * c.κ * linearSize D.toSeqDom n (gset D.toSeqDom n Y'))) ≤ b) :
    IsArgPotential hG Y D₀ Rb An fl 𝒟 R s (fun x B => layerPot O (RepArgs.quad (T := WalkFamilies.walkSeq D.toSeqDom n mw hmw' hC) x) g (B + a x) (t.action.rIdx t.label D hj.le)
      (fun i => pairFn hG (quadPair (RepArgs.quad (T := WalkFamilies.walkSeq D.toSeqDom n mw hmw' hC) x)) ((t.action.rFam D hj.le i).onPairs i.2))
      (fun i hi => ⟨(h.rIdx_reads i hi).1, (h.rIdx_reads i hi).2.formReads_pairFn hG _⟩) Y') b := by
  refine hr.oldRTerms (𝔇 := fun i => (t.action.rFam D hj.le i).pairSet i.2) (ϱ := fun i => c.ϱ i) (lay := fun i => rLayer c n i.1)
    (ε := fun j => ((C.L : ℝ) ^ 3 * layerOmega D.toSeqDom F) ^ (n - rLayer c n j - 1)) hle hκ hmM hR
        hL hβ hLω hn' hn1 h.rIdx_reads hϱ
    (fun i hi _ => (h.rTerm_facts hi).2.2.1) (fun i hi _ => (h.rTerm_facts hi).2.2.2) (fun i hi hY z hz => ?_) hYs hread (fun i _ => min_le_left _ _)
    (fun i hi _ x hx => rTerm_oldScale_le h.collection hi hD hmw' hC hx) (fun j => ?_) (fun i _ => le_rfl) hκ₂ hκp hη0 hη hη₀ hcζ hζ hb
  · obtain ⟨z, rfl⟩ := exists_cast_eq D z
    exact hdom i hi hY z (mem_rSites.2 hz)
  · exact pow_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Real.exp_pos _).le) _

end CoreTerm

end CoreLean.WilsonLoop

end
