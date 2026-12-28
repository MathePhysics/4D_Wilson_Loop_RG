module

public import CoreLean.RetainedUnitPairSum
public import CoreLean.LACritDefs

@[expose] public section

/-! # The transported function along a holomorphic family of transports

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): holomorphy": the fourth term of `eq:potential-pair` is formed
at `A^T(b) = Ad_{T(b₋)}A(b)` (`transA`), with the transports `T` of the critical pair, which depend holomorphically on
the parameter (`chart_transport_family_analyticAt`). `A^T` is then holomorphic jointly in the parameter and `A`: at each
bond it is the product `T · A · T⁻¹`, the inverse being holomorphic with the entries (`inv_family_analyticAt`).
* `transA_family_analyticAt`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages MultiscaleAverages

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The transported function is holomorphic in the parameter of the transports and in `A`** (see the module
documentation). -/
theorem transA_family_analyticAt (S : SeqDom) (n : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Trf : E → Site (SequenceAverages.N0 S) → GLN) {t₀ : E}
    (hT : ∀ x, AnalyticAt ℂ (fun t => ((Trf t x : GLN) : Mat)) t₀) (A₀ : Form1 N (nn (hS S) S.mT S.k n)) :
    AnalyticAt ℂ (fun p : E × Form1 N (nn (hS S) S.mT S.k n) => transA S n (Trf p.1) p.2) (t₀, A₀) := by
  rw [analyticAt_pi_iff]; intro μ
  rw [analyticAt_pi_iff]; intro z
  set x := SFCov.ups (hS S) S.mT S.k n z
  have h1 : AnalyticAt ℂ (fun p : E × Form1 N (nn (hS S) S.mT S.k n) => ((Trf p.1 x : GLN) : Mat)) (t₀, A₀) :=
    AnalyticAt.comp_of_eq (g := fun t => ((Trf t x : GLN) : Mat)) (hT x) analyticAt_fst rfl
  have h2 : AnalyticAt ℂ (fun p : E × Form1 N (nn (hS S) S.mT S.k n) => (((Trf p.1 x)⁻¹ : GLN) : Mat)) (t₀, A₀) :=
    AnalyticAt.comp_of_eq (g := fun t => (((Trf t x)⁻¹ : GLN) : Mat))
      (CoreLean.RetainedUnit.units_inv_analyticAt (fun t => Trf t x) (hT x)) analyticAt_fst rfl
  have h3 : AnalyticAt ℂ (fun p : E × Form1 N (nn (hS S) S.mT S.k n) => p.2 μ z) (t₀, A₀) :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site (nn (hS S) S.mT S.k n) => Mat) z).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Site (nn (hS S) S.mT S.k n) → Mat) μ)).analyticAt _
      |>.comp analyticAt_snd
  exact (h1.mul h3).mul h2

end RetainedUnit
end CoreLean
