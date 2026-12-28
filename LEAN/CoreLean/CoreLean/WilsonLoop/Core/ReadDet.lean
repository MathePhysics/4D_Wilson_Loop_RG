module

public import CoreLean.WilsonLoop.Core.RepQuadruple
public import CoreLean.PairTerms9
public import CoreLean.WilsonLoop.Core.WalkTails

@[expose] public section

/-!
# The determinant terms as a part of a boundary term

Core, the proof of `thm:step-density`: the terms `𝖤^d(X)` of `lem:determinant-polymers` at the quadruple of a representative, for polymers `X` which need not lie in the
region of the determinant.

* `detSys`: an open set of parameters on which the quadruples are admissible on a set `Wf` which contains the walks in `X`; `detSysE`: the values.
* `isReadPart_det`: they are a part.
-/

open Finset

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceIndex WalkBridge WalkLocal PartitionUnity RetainedUnit WalkFamilies GridMaps PairTerms

variable {N j : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {Ps : PairTerms.Setting} (D : DetData Ps G) {P : Type*}
  (C : Finset (Tor (ellT Ps.S.L Ps.S.mT))) (Wf : Set (Site (SequenceAverages.N0 Ps.T)))

/-- **The systems of the determinant terms**: an open set of parameters at which the quadruples are admissible on `Wf`. -/
def detSys (_ : ScaleForms N (SequenceAverages.N0 Ps.T)) (_ : P) (x₀ : RepArgs N (SequenceAverages.N0 Ps.T) j)
    (O : Set (RepCoords hG (SequenceAverages.N0 Ps.T) j)) : Prop :=
  ∀ z ∈ O, CoreLean.WalkFamilies.Admissible Ps.hD Ps.RW (Ps.Q G) Wf (x₀.ofCoords z).quad

variable {Wf}

/-- **The value `𝖤^d(X; q)`** in a system. -/
def detSysE (f : ScaleForms N (SequenceAverages.N0 Ps.T)) (p : P) (x₀ : RepArgs N (SequenceAverages.N0 Ps.T) j)
    (O : Set (RepCoords hG (SequenceAverages.N0 Ps.T) j)) (_ : detSys hG Wf f p x₀ O) (z : RepCoords hG (SequenceAverages.N0 Ps.T) j) : ℂ :=
  Ed hG Ps.hmn D.ω D.K D.Sset C (x₀.ofCoords z).quad

variable {hG D C}

/-- **The determinant term is read on the part of its polymer in the zone of the walks**: the sets of its walks lie there (`Ed_congr_terms`). -/
theorem Ed_congr_walkZone (hWf : ∀ ω₁ : RWalk Ps.hD Ps.RW, Xplus Ps.n ω₁ ⊆ ⋃ c ∈ C, cell (piSide (S := Ps.T) Ps.m Ps.n) c → ω₁.X ⊆ Wf) {Φ Φ' : Quad Ps.T N}
    (hO : VOk G Φ) (hO' : VOk G Φ') (hΦ : CoreLean.WalkFamilies.Admissible Ps.hD Ps.RW (Ps.Q G) Wf Φ) (hΦ' : CoreLean.WalkFamilies.Admissible Ps.hD Ps.RW (Ps.Q G) Wf Φ')
    (hU : ∀ ν y, y ∈ (Ps.T.ef ⁻¹' ⋃ c ∈ C, cell (piSide (S := Ps.T) Ps.m Ps.n) c) ∩ walkZone Ps.hD Ps.RW →
      y + unit _ ν ∈ (Ps.T.ef ⁻¹' ⋃ c ∈ C, cell (piSide (S := Ps.T) Ps.m Ps.n) c) ∩ walkZone Ps.hD Ps.RW → Φ'.U ν y = Φ.U ν y)
    (hJ : ∀ μ x, RetainedSmallField.IsInteriorBond Ps.T ((Ps.T.ef ⁻¹' ⋃ c ∈ C, cell (piSide (S := Ps.T) Ps.m Ps.n) c) ∩ walkZone Ps.hD Ps.RW) μ x → Φ'.J μ x = Φ.J μ x) :
    Ed hG Ps.hmn D.ω D.K D.Sset C Φ' = Ed hG Ps.hmn D.ω D.K D.Sset C Φ := by
  refine Ed_congr_terms hG Ps.hmn D.Sset C fun ι hX => ?_
  have hXW := hWf (D.ω ι) hX
  have hXZ : (D.ω ι).X ⊆ (Ps.T.ef ⁻¹' ⋃ c ∈ C, cell (piSide (S := Ps.T) Ps.m Ps.n) c) ∩ walkZone Ps.hD Ps.RW :=
    Set.subset_inter (fun x hx => hX (X_sub_Xplus Ps.n (D.ω ι) hx)) (D.ω ι).X_sub_walkZone
  exact SEProper.of_local D.hSE D.hK.local_quad D.hloc (fun _ _ h1 h2 => ⟨h1.1, h2.2⟩) ι Φ Φ' hO hO' (hΦ.mono hXW) (hΦ'.mono hXW)
    (fun ν y hy hy' => hU ν y (hXZ hy) (hXZ hy')) fun μ x hsix => hJ μ x (six_interior hXZ hsix)

/-- **The determinant terms are a part of a boundary term** (`lem:determinant-polymers`(ii)). -/
theorem isReadPart_det (hGc : IsClosed G.mats) (hle : G.carrier ≤ G.complexified)
    (hWf : ∀ ω₁ : RWalk Ps.hD Ps.RW, Xplus Ps.n ω₁ ⊆ ⋃ c ∈ C, cell (piSide (S := Ps.T) Ps.m Ps.n) c → ω₁.X ⊆ Wf)
    (hC : ∀ c ∈ C, c ∈ Lat (ellT Ps.T.L Ps.T.mT) (piSide (S := Ps.T) Ps.m Ps.n)) {Y W : Finset (Site (SequenceAverages.N0 Ps.T))}
    {Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 Ps.T))} {An : Finset (Site (SequenceAverages.N0 Ps.T))}
    (hD : ∀ y ∈ (Ps.T.ef ⁻¹' ⋃ c ∈ C, cell (piSide (S := Ps.T) Ps.m Ps.n) c) ∩ walkZone Ps.hD Ps.RW, y ∈ Y ∩ W) :
    IsReadPart (Y := Y) (P := P) G W Rb An (sysDat G Y W (detSys hG Wf) (PairConcrete.aC Ps.T))
      (sysPart G Y W (detSys hG Wf) (PairConcrete.aC Ps.T) (detSysE hG D C)) (D.Cdet hG * #C * Real.exp (-(D.κ₁ - 1) * #C)) ∧
      HasSystemValues (j := j) (P := P) G Y W (detSys hG Wf) (PairConcrete.aC Ps.T) (detSysE hG D C) := by
  have hκ : 1 ≤ D.κ₁ := by have := D.hκ₁; linarith only [this]
  refine isReadPart_ofSystems hGc (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos _).ne') (fun f p x₀ O h hO h₀ z₀ hz₀ => ?_) ?_
    fun f p x₀ O h hO h₀ z hz => ?_
  · -- the holomorphy, over the coordinates of the quadruple
    have e : ∀ z : RepCoords hG (SequenceAverages.N0 Ps.T) j, (x₀.ofCoords z).quad = Quad.move x₀.U (0 + liftQ hG ((x₀.ofCoords z).quadCoord hG)) := fun z => by
      rw [zero_add]
      exact (RepArgs.pt_quadCoord hG hle (h₀.ofCoords z) (RepArgs.lieForms_ofCoords z)).symm
    have h1 : AnalyticAt ℂ (fun w => Ed hG Ps.hmn D.ω D.K D.Sset C (Quad.move x₀.U (0 + liftQ hG w))) ((x₀.ofCoords z₀).quadCoord hG) :=
      Ed_analyticAtW hG Ps.hmn Ps.h4L Ps.hMwm Ps.hΩT Ps.hRM D.hloc D.hK D.hδ hκ D.hδM D.Sset C x₀.U 0 (liftQ hG)
        (fun w => by rw [zero_add]; exact lieCQuad_liftQ hG w) hWf (by rw [← e]; exact h z₀ hz₀)
    have h2 : AnalyticAt ℂ (fun z : RepCoords hG (SequenceAverages.N0 Ps.T) j => (x₀.ofCoords z).quadCoord hG) z₀ := RepArgs.analyticAt_quadCoord z₀
    refine (AnalyticAt.comp_of_eq h1 h2 rfl).congr (Filter.Eventually.of_forall fun z => ?_)
    exact congrArg (Ed hG Ps.hmn D.ω D.K D.Sset C) (e z).symm
  · -- the invariance
    intro f p x O h x' O' h' hO hO' hb hb' z hz z' hz' u s hu hs hr hF hs1 hrel
    have hO₁ := RepArgs.vOk_quad hG hle (hb.ofCoords z) (RepArgs.lieForms_ofCoords z)
    have hO₂ := RepArgs.vOk_quad hG hle (hb'.ofCoords z') (RepArgs.lieForms_ofCoords z')
    have ha : CoreLean.WalkFamilies.Admissible Ps.hD Ps.RW (Ps.Q G) Wf ((x.ofCoords z).quad.gauge u) := admissible_QGamXT_gauge hG hle hu (h z hz)
    have hOu : VOk G ((x.ofCoords z).quad.gauge u) :=
      ⟨fun μ y => G.complexified.mul_mem (G.complexified.mul_mem (hle (hu _)) (hO₁.1 μ y)) (G.complexified.inv_mem (hle (hu _))), fun μ ν y => by
        show Ad (u y) _ = -Ad (u y) _
        rw [hO₁.2 μ ν y, Ad_neg]⟩
    refine (Ed_congr_walkZone (D := D) hWf hOu hO₂ ha (h' z' hz')
      (fun ν y h1 h2 => hrel.quad_U (hD y h1) (hD _ h2)) fun μ y hy => ?_).trans ?_
    · exact hrel.quad_J hD μ y fun ν hν => ⟨plaqIn_swap (hy.2 ν hν).1, plaqIn_swap (hy.2 ν hν).2⟩
    · exact Ed_gaugeW hG Ps.hmn Ps.h4L Ps.hMwm Ps.hΩT D.hsep Ps.hRM D.hK D.hδ (fun ι Φ => D.hKl ι Φ) hκ D.hδM D.Sset C hWf (h z hz) u (fun y => hle (hu y)) ha
  · refine (norm_Ed_leW hG Ps.hmn Ps.h4L Ps.hMwm Ps.hΩT D.hsep Ps.hRM D.hK D.hδ (fun ι Φ => D.hKl ι Φ) hκ D.hδM D.Sset D.hSn hC hWf (h z hz)).trans ?_
    exact le_of_eq rfl

end CoreLean.WilsonLoop

end
