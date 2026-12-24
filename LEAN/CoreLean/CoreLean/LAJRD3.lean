module

public import CoreLean.RetainedFluctuationPropagator
public import CoreLean.DetPolymers
public import CoreLean.GridDom1
public import CoreLean.LAJTransport

@[expose] public section

/-! # The divergence at the trivial base under a grid map

The Landau condition `R_D D^*A = 0` of `thm:critical`(ii) reads `A` through the divergence at the trivial base,
`retainedFluctuationDs = π_Ω D^*_1 π_Ω` (`D^*_1 A(x) = Σ_μ a₀^{-1}(A_μ(x − e_μ) − A_μ(x))`). For a form of the bonds of
`Ω ⊆ X` whose sites have their neighbours `x − e_μ` in `X`, the divergence of the transport `τ_*A` (`transportF1L`) at
`τ(x)` is the divergence of `A` at `x`: the form `τ_*A` at the bond `(τ(x), μ)` is `A_μ(x)`, and at the bond
`(τ(x) − e_μ, μ) = (τ(x − e_μ), μ)` (`GridMap.map_add_unit`) it is `A_μ(x − e_μ)`, both when `x − e_μ ∈ Ω` and when
`A_μ(x − e_μ) = 0` because the bond is not a bond of `Ω`; the spacings `a₀` agree (`Ds1_oneC_transport`).
* `oneC_val`, `Ds1_oneC_transport`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks

variable {N : ℕ} {T T' : SeqDom} {n : ℕ} {X : Set (Site (SequenceAverages.N0 T))}

/-- The trivial configuration has the value `1` at every bond. -/
lemma oneC_val {m : ℕ} (b : Bond m) : (RelativeAverage.oneC : Config N m).val b = 1 := by
  unfold Config.val
  split_ifs <;> simp [RelativeAverage.oneC]

/-- **The divergence at the trivial base of a form of the bonds of `Ω` under the transport on `Ω`** (see the module
documentation). -/
theorem Ds1_oneC_transport [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (τ : GridMap T T' n X)
    (hk : T'.k = T.k) (hL : T'.L = T.L) (hN : 3 ≤ SequenceAverages.N0 T) (hN' : 3 ≤ SequenceAverages.N0 T')
    {Ω : Set (Site (SequenceAverages.N0 T))} {Ω' : Set (Site (SequenceAverages.N0 T'))} (hΩX : Ω ⊆ X)
    (hΩmap : ∀ x ∈ Ω, τ.map x ∈ Ω') (hΩ' : ∀ y ∈ Ω', ∃ x ∈ Ω, τ.map x = y)
    (hnb : ∀ x ∈ Ω, ∀ μ, x - unit _ μ ∈ X) (A : Form1 N (SequenceAverages.N0 T))
    (hA : SequenceOperators.piF1 hG Ω A = A) :
    SequenceOperators.piF0 hG Ω' (SequenceOperators.Ds1L (PairConcrete.aC T') RelativeAverage.oneC
        (SequenceOperators.piF1 hG Ω' (τ.transportF1L Ω A))) =
      τ.transportL Ω (SequenceOperators.piF0 hG Ω (SequenceOperators.Ds1L (PairConcrete.aC T) RelativeAverage.oneC
        (SequenceOperators.piF1 hG Ω A))) := by
  classical
  have hYY : τ.map '' Ω = Ω' := by
    ext y
    exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ hΩmap x hx, fun hy => by
      obtain ⟨x, hx, rfl⟩ := hΩ' y hy
      exact ⟨x, hx, rfl⟩⟩
  rw [τ.transportF1L_piF1 hG hN hN' hΩX hYY A hA, hA]
  have hF0 : ∀ {m : ℕ} [NeZero m] (Ω₀ : Set (Site m)) (f : Site m → Matrix (Fin N) (Fin N) ℂ) (y : Site m),
      SequenceOperators.piF0 hG Ω₀ f y = if y ∈ Ω₀ then piProj hG (f y) else 0 := fun Ω₀ f y => by
    show Ω₀.indicator (fun x => piProj hG (f x)) y = _
    rw [Set.indicator_apply]
  have ha : PairConcrete.aC T' = PairConcrete.aC T := by
    show ((SequenceAverages.a0 T' : ℝ) : ℂ) = ((SequenceAverages.a0 T : ℝ) : ℂ)
    have he : eta T'.L T'.k = eta T.L T.k := by rw [hL, hk]
    unfold SequenceAverages.a0
    rw [he]
  funext y'
  rw [hF0]
  split_ifs with hy'
  · obtain ⟨x, hx, rfl⟩ := hΩ' y' hy'
    rw [τ.transportL_map_mem _ (hΩX hx) hx, hF0, ite_eq_left_of_eq_true _ _ (eq_true hx)]
    refine congrArg (piProj hG) ?_
    show CoreLean.Ds1 (PairConcrete.aC T') RelativeAverage.oneC (τ.transportF1L Ω A) (τ.map x) =
      CoreLean.Ds1 (PairConcrete.aC T) RelativeAverage.oneC A x
    unfold CoreLean.Ds1 CoreLean.Dbw
    rw [ha]
    refine (Equiv.sum_comp τ.σ _).symm.trans (Finset.sum_congr rfl fun μ _ => ?_)
    beta_reduce
    rw [oneC_val, oneC_val, Ad_one, Ad_one]
    -- the values at the bond of `τ(x)` and at the bond before it
    have h1 : τ.transportF1L Ω A (τ.σ μ) (τ.map x) = A μ x := by
      rw [GridMap.transportF1L_apply, τ.transportL_map_mem _ (hΩX hx) hx]
    have hz := hnb x hx μ
    have hzx : x - unit _ μ + unit _ μ = x := sub_add_cancel _ _
    have hmz : τ.map (x - unit _ μ) + unit _ (τ.σ μ) = τ.map x := by
      rw [← τ.map_add_unit hN hN' μ hz (by rw [hzx]; exact hΩX hx), hzx]
    have hτz : τ.map x - unit _ (τ.σ μ) = τ.map (x - unit _ μ) := by
      rw [← hmz, add_sub_cancel_right]
    have h2 : τ.transportF1L Ω A (τ.σ μ) (τ.map x - unit _ (τ.σ μ)) = A μ (x - unit _ μ) := by
      rw [hτz, GridMap.transportF1L_apply]
      by_cases hzΩ : x - unit _ μ ∈ Ω
      · exact τ.transportL_map_mem _ hz hzΩ
      · rw [τ.transportL_map_nmem _ hz hzΩ]
        have hA0 := congrFun (congrFun hA μ) (x - unit _ μ)
        rw [piF1_apply, ite_eq_right_of_eq_false _ _ (eq_false fun h => hzΩ h.1)] at hA0
        exact hA0
    rw [h1, h2]
  · exact (τ.transportL_nmem _ fun ⟨x, ⟨hxΩ, _⟩, hxy⟩ => hy' (hxy ▸ hΩmap x hxΩ)).symm

end GridMaps
end CoreLean
