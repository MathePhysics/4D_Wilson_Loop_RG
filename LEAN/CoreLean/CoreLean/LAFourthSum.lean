import CoreLean.LAConsMapK3
import CoreLean.LATilde

/-! # The double sum of the fourth term under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii): the fourth term of `eq:potential-pair` is
`Σ_{Y₀ : Y₀^{∼2} = Y} Σ_{□ : □̂₀ ⊂ Y₀} f_{□,Y₀}(A^T)`. The sets `Y₀` with `Y₀^{∼2} = Y` correspond to those with
`Y₀'^{∼2} = τ(Y)` by `Y₀ ↦ τ(Y₀)` (`enlEquiv`), each `Y₀` lies in `Y` (`sub_of_enl2`) and so has the properties of
`Y` (`YRegion.mono`), and for each `Y₀` the cubes correspond (`K3_sum_transport`). So the double sums agree when the
terms of corresponding cubes do (`fourth_sum_transport`).
* `YRegion.mono`, `fourth_sum_transport`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace GridMaps
namespace WGrid

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths StepCubes RetainedUnit
  RemainderLocal

variable {G : WGrid}

/-- **The properties of `Y` pass to its subsets.** -/
lemma YRegion.mono {Y Y₀ : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y) (hsub : Y₀ ⊆ Y) : YRegion G Y₀ :=
  ⟨fun c hc => hR.lat c (hsub hc), fun c hc => hR.deep c (hsub hc), fun c hc => hR.marg c (hsub hc),
    fun c hc => hR.marg' c (hsub hc), hR.half, hR.half'⟩

variable (hmM : G.S'.mM = G.S.mM)
  (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
  (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
  (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
  (hab : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hab' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k)
  (hMs : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S.L G.S.mT = M * stepSide G.S m)
  (hMs' : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S'.L G.S'.mT = M * stepSide G.S' m)
  (hsm : 2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
  (hsm' : 2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
  (h3s : ∀ m ≤ G.n, 3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T.L G.T.mT ∧
    3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T'.L G.T'.mT)

include hmM hvd hdN hdN' hab hab' hMs hMs' hsm hsm' h3s in
/-- **The double sums of the fourth term agree** (see the module documentation). -/
theorem fourth_sum_transport {M : Type*} [AddCommMonoid M] (hn : 1 ≤ G.n)
    (hmn' : G.S'.mM + G.n ≤ G.T'.mT + G.T'.k) {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y)
    (t : ConsIdx G.S G.n → Finset (Tor (ellT G.T.L G.T.mT)) → M)
    (t' : ConsIdx G.S' G.n → Finset (Tor (ellT G.T'.L G.T'.mT)) → M)
    (h₃ : ∀ Y₀ ⊆ Y, ∀ i ∈ F3 G.S G.n G.mw G.hmw G.hC hab Y₀,
      t' (consMap3 hmM hvd hdN hdN' hMs hMs' hsm hsm' i)
          (Y₀.image G.cellMap \ (consCc G.S G.n G.mw G.hmw G.hC hab i).image G.cellMap) =
        t i (Y₀ \ consCc G.S G.n G.mw G.hmw G.hC hab i)) :
    ∑ Y₀' ∈ (lat_piSide_finite (S := G.T') hmn').toFinset.powerset.filter
        (fun Y₀' => enl2Cells G.S' G.n G.mw G.hmw' G.hC' hmn' Y₀' = Y.image G.cellMap),
      ∑ i' ∈ F3 G.S' G.n G.mw G.hmw' G.hC' hmn' Y₀', t' i' (Y₀' \ consCc G.S' G.n G.mw G.hmw' G.hC' hmn' i') =
    ∑ Y₀ ∈ (lat_piSide_finite (S := G.T) hab).toFinset.powerset.filter
        (fun Y₀ => enl2Cells G.S G.n G.mw G.hmw G.hC hab Y₀ = Y),
      ∑ i ∈ F3 G.S G.n G.mw G.hmw G.hC hab Y₀, t i (Y₀ \ consCc G.S G.n G.mw G.hmw G.hC hab i) := by
  have hP0 : (0 : ℤ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := Int.natCast_nonneg _
  have hsm3 : 2 * (3 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T := by
    have h : ((2 * (3 * G.S.L ^ (G.S.mM + G.n)) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_mul]; simp only [Nat.cast_ofNat]; linarith only [hsm, hP0]
    exact_mod_cast h
  have hsm3' : 2 * (3 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T' := by
    have h : ((2 * (3 * G.S.L ^ (G.S.mM + G.n)) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_mul]; simp only [Nat.cast_ofNat]; linarith only [hsm', hP0]
    exact_mod_cast h
  have hreg : ∀ c ∈ Y, ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 3 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs (crd G.T 0 c) w ∈ G.X := fun c hc w hw => hR.deep c hc w fun i => (hw i).trans (by linarith only [hP0])
  have hW : ∀ Y₀ ∈ (lat_piSide_finite (S := G.T) hab).toFinset.powerset.filter
      (fun Y₀ => enl2Cells G.S G.n G.mw G.hmw G.hC hab Y₀ = Y), Y₀ ⊆ Y := fun Y₀ h =>
    sub_of_enl2 hab Y (fun c hc => (lat_piSide_finite hab).mem_toFinset.1
      (Finset.mem_powerset.1 (Finset.mem_filter.1 h).1 hc)) (Finset.mem_filter.1 h).2
  refine sum_filter_equiv _ _ _ _ (enlEquiv hmM hab hmn' hvd hdN hdN' hsm3 hsm3' Y hR.lat hreg) fun Y₀ => ?_
  rw [enlEquiv_val]
  exact K3_sum_transport hmM hvd hdN hdN' hab hab' hMs hMs' hsm hsm' h3s hn hmn' (hR.mono (hW Y₀.1 Y₀.2)) t t'
    (h₃ Y₀.1 (hW Y₀.1 Y₀.2))

end WGrid
end GridMaps
end CoreLean
