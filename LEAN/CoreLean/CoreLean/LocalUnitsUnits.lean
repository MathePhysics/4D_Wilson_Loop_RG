module

public import CoreLean.LocalUnitsCubeGreen
public import CoreLean.LocalUnitsStar

@[expose] public section

/-! # `lem:local-units`(iii): the units `𝒰_□` and `𝒱_□`

BALABAN_CORE.tex, l. 10047–10051. The source `f_𝔰 = D^*_𝐔K' + D_𝐔ψ' + p'` of the statement (`fSource`, with
`Ds2Lin`) is the current `landauDivergenceCurrent` of `prop:divergence-operators` (`fSource_eq`). -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators PartitionUnity WalkLocal
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `D^*_{U,ν}` of a `1`-form concentrated in the direction `ν` is `D^*_{U,ν}` of its component. -/
lemma Ds1L_single (a : ℂ) (U : Config N (SequenceAverages.N0 S)) (ν : Fin 4)
    (f : Site (SequenceAverages.N0 S) → Mat) :
    Ds1L a U (LinearMap.single ℂ (fun _ : Fin 4 => Site (SequenceAverages.N0 S) → Mat) ν f) = Dbw a U ν f := by
  funext x
  simp only [Ds1L, LinearMap.coe_mk, AddHom.coe_mk, Ds1, LinearMap.coe_single]
  rw [Finset.sum_eq_single ν]
  · simp
  · intro κ _ hκ
    rw [Pi.single_eq_of_ne hκ]
    simp [Dbw, Ad]
  · simp

/-- **`Ds2Lin = Ds2`**: the linear map of the statement is `D^*_𝐔` on `2`-forms. -/
lemma Ds2Lin_eq (a : ℂ) (U : Config N (SequenceAverages.N0 S)) (F : Form2 N (SequenceAverages.N0 S)) :
    Ds2Lin a U F = Ds2 a U F := by
  funext μ x
  show (∑ ν, (if ν ≠ μ then (Ds1L a U ∘ₗ LinearMap.single ℂ (fun _ : Fin 4 => Site (SequenceAverages.N0 S) → Mat) ν)
      ∘ₗ (LinearMap.proj μ ∘ₗ LinearMap.proj ν) else 0) : Form2 N (SequenceAverages.N0 S) →ₗ[ℂ] _) F x =
    ∑ ν, if ν ≠ μ then Dbw a U ν (F ν μ) x else 0
  rw [LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun ν _ => ?_
  split_ifs
  · show Ds1L a U (LinearMap.single ℂ (fun _ : Fin 4 => Site (SequenceAverages.N0 S) → Mat) ν (F ν μ)) x = _
    rw [Ds1L_single]
  · rfl

/-- **`f_𝔰` is the current of `prop:divergence-operators`**: `fSource U (K, ψ, p) = D^*_UK + D_Uψ + p`. -/
lemma fSource_eq (U : Config N (SequenceAverages.N0 S)) (K : Form2 N (SequenceAverages.N0 S))
    (ψ : Form0 N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S)) :
    fSource U (K, ψ, p) = landauDivergenceCurrent U K ψ p := by
  show Ds2Lin (PairConcrete.aC S) U K + D0L (PairConcrete.aC S) U ψ + p = _
  rw [Ds2Lin_eq]
  rfl

end

end CoreLean.WalkFamilies
