module

public import CoreLean.RetainedLandauDivergence

@[expose] public section

/-! The uncompressed equation of the scalar gauge function on the retained domain. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators SFBounds
  PairConcrete SequenceSymmetry
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
/-- The gauge equation inside the Dirichlet domain. Lie-algebra
preservation of the covariant differences removes the compression. -/
theorem dirichletGaugeFunction_lap_on_domain {G : GaugeGroup N} (hG : G.LieInput)
    (d : Data S N) (hK0 : UnitG' S hG d) (hKD : UnitMD S hG d)
    (hQ : ∀ f : Scalars, piF0 hG d.ΩD f = f →
      piB S hG d.ΩD (Qpseq S d.inN d.log d.U f) = Qpseq S d.inN d.log d.U f)
    (hU : ∀ i x, d.U i x ∈ G.complexified)
    (A : Forms) (x : Fine) (hx : x ∈ d.ΩD) :
    Lap (aC S) d.U (dirichletGaugeFunction S hG d A) x =
      RsD S hG d.inN d.log d.U d.aa d.ΩD (Ds1L (aC S) d.U A) x := by
  let lam := dirichletGaugeFunction S hG d A
  let Lc := GaugeGroup.lieCSubmodule hG
  have hSupport : piF0 hG d.ΩD lam = lam := dirichletGaugeFunction_supported hG d A
  have hLam (z : Fine) : lam z ∈ Lc := by
    have hh := congrFun hSupport z
    change d.ΩD.indicator (fun y => piProj hG (lam y)) z = lam z at hh
    by_cases hz : z ∈ d.ΩD
    · rw [Set.indicator_of_mem hz] at hh
      exact hh ▸ proj_mem hG (lam z)
    · rw [Set.indicator_of_notMem hz] at hh
      exact hh ▸ Lc.zero_mem
  have hf (i : Fin 4) (z : Fine) : Dfw (aC S) d.U i lam z ∈ Lc :=
    Lc.smul_mem _ (Lc.sub_mem (GaugeGroup.Ad_mem_lieC hG (hU i z) (hLam _)) (hLam z))
  have hb (i : Fin 4) (z : Fine) : Dbw (aC S) d.U i (Dfw (aC S) d.U i lam) z ∈ Lc := by
    rw [Dbw_eq_neg_Ad_Dfw]
    -- Apply the elementary backward stencil to the Lie-valued forward gradient.
    change -Ad (d.U i (z - unit _ i))⁻¹
      (Dfw (aC S) d.U i (Dfw (aC S) d.U i lam) (z - unit _ i)) ∈ Lc
    refine Lc.neg_mem (GaugeGroup.Ad_mem_lieC hG (G.complexified.inv_mem (hU i _)) ?_)
    exact Lc.smul_mem _ (Lc.sub_mem (GaugeGroup.Ad_mem_lieC hG (hU i _) (hf i _)) (hf i _))
  have hLap : Lap (aC S) d.U lam x ∈ G.lieC := by
    change (∑ i, Dbw (aC S) d.U i (Dfw (aC S) d.U i lam) x) ∈ Lc
    exact Lc.sum_mem fun i _ => hb i x
  have h := congrFun (dirichletGaugeFunction_compressed_lap hG d hK0 hKD hQ A) x
  change d.ΩD.indicator (fun z => piProj hG (Lap (aC S) d.U lam z)) x = _ at h
  rw [Set.indicator_of_mem hx, RelativeAverage.piProj_self hG hLap] at h
  exact h

end

end CoreLean.WalkLocal
