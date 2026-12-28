module

public import CoreLean.UnitLatticeStatements
public import Mathlib.Tactic.Monotonicity.Lemmas
public import CoreLean.RetainedBondProjection
public import CoreLean.RetainedPairSpaceLayers
public import CoreLean.P3B8
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `lem:argument-admissible`(ii), AA3a: the representation from a cover gauge, with the combined bound of the form

`smallWith_of_lift` with the bound of the form `B` in the combined shape of `SmallWith`
(`L^j‖B(x)‖ + L^{2j}‖Ad_{U(x)}B(x + e) − B(x)‖ ≤ β` and `L^j‖B‖ ≤ β`), which is the shape of the hypothesis
`a‖A'‖ + a²‖∇A'‖ ≤ n'` of `lem:argument-admissible`.
* `smallWith_of_lift'`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge PairConcrete
  RetainedSmallField LatticePaths RetainedVariational

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open Classical in
/-- **The representation on `Q` from a gauge on a box of `ℤ⁴`**, with the combined bound of the form. -/
theorem smallWith_of_lift' (G : GaugeGroup N) (T : SeqDom) (j : ℕ) {Q : Set (Site (SequenceAverages.N0 T))}
    {P : Set CoverSite} (ℓ : Site (SequenceAverages.N0 T) → CoverSite)
    (hℓP : ∀ x ∈ Q, ℓ x ∈ P) (hℓr : ∀ x ∈ Q, reduceCover (SequenceAverages.N0 T) (ℓ x) = x)
    (hℓb : ∀ x μ, x ∈ Q → x + unit _ μ ∈ Q → ℓ (x + unit _ μ) = ℓ x + coverUnit μ)
    (U0 : Config N (SequenceAverages.N0 T)) (v : CoverSite → GLN) (A : Fin 4 → CoverSite → Mat) (a : ℝ)
    (hv : ∀ z ∈ P, v z ∈ G.carrier) (hA : ∀ μ z, z ∈ P → z + coverUnit μ ∈ P → A μ z ∈ G.lie)
    (hg : ∀ μ z, z ∈ P → z + coverUnit μ ∈ P →
      v z * U0 μ (reduceCover (SequenceAverages.N0 T) z) * (v (z + coverUnit μ))⁻¹ =
        expU (Complex.I • ((a : ℂ) • A μ z)))
    {αa αb : ℝ} (hAa : ∀ μ z, z ∈ P → z + coverUnit μ ∈ P → (T.L : ℝ) ^ j * ‖(a : ℂ) • A μ z‖ ≤ αa)
    (hAb : ∀ μ ν z, z ∈ P → z + coverUnit μ ∈ P → z + coverUnit ν ∈ P → z + coverUnit μ + coverUnit ν ∈ P →
      ((T.L : ℝ) ^ j) ^ 2 * ‖(a : ℂ) • A ν (z + coverUnit μ) - (a : ℂ) • A ν z‖ ≤ αb)
    (B : Form1 N (SequenceAverages.N0 T)) (hB : ∀ μ x, B μ x ∈ G.lieC) {β : ℝ}
    (hBa : ∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → (T.L : ℝ) ^ j * ‖B μ x‖ ≤ β)
    (hBc : ∀ μ μ' ν x, x ∈ Q → x + unit _ μ ∈ Q → x + unit _ ν ∈ Q → x + unit _ μ' ∈ Q →
      x + unit _ μ' + unit _ ν ∈ Q →
      (T.L : ℝ) ^ j * ‖B μ x‖ + ((T.L : ℝ) ^ j) ^ 2 * ‖Ad (U0 μ' x) (B ν (x + unit _ μ')) - B ν x‖ ≤ β)
    (hαb0 : 0 ≤ αb) :
    SmallWith G T j Q U0 B (αa + αb) β := by
  have hP1 : ∀ x μ, x ∈ Q → x + unit _ μ ∈ Q → ℓ x + coverUnit μ ∈ P := fun x μ hx hx' => by
    rw [← hℓb x μ hx hx']; exact hℓP _ hx'
  refine ⟨fun μ x => if x ∈ Q ∧ x + unit _ μ ∈ Q then (a : ℂ) • A μ (ℓ x) else 0,
    fun x => if x ∈ Q then v (ℓ x) else 1, fun x => ?_, fun μ x => ?_, hB, fun μ x hx hx' => ?_,
    fun μ x hx hx' => ?_, fun μ μ' ν x hx hxμ hxν hxμ' hxμ'ν => ?_⟩
  · dsimp only
    split_ifs with h
    · exact hv _ (hℓP x h)
    · exact G.carrier.one_mem
  · dsimp only
    split_ifs with h
    · exact G.smul_mem_lie (hA μ (ℓ x) (hℓP x h.1) (hP1 x μ h.1 h.2)) a
    · exact G.zero_mem_lie
  · show (if x ∈ Q then v (ℓ x) else 1) * U0 μ x *
        (if x + unit _ μ ∈ Q then v (ℓ (x + unit _ μ)) else 1)⁻¹ = expU (Complex.I • (if x ∈ Q ∧ x + unit _ μ ∈ Q
          then (a : ℂ) • A μ (ℓ x) else 0))
    rw [if_pos hx, if_pos hx', if_pos ⟨hx, hx'⟩, hℓb x μ hx hx']
    have h := hg μ (ℓ x) (hℓP x hx) (hP1 x μ hx hx')
    rw [hℓr x hx] at h
    exact h
  · simp only [if_pos (show x ∈ Q ∧ x + unit _ μ ∈ Q from ⟨hx, hx'⟩)]
    exact ⟨(hAa μ (ℓ x) (hℓP x hx) (hP1 x μ hx hx')).trans (le_add_of_nonneg_right hαb0), hBa μ x hx hx'⟩
  · have hz1 : ℓ (x + unit _ μ') = ℓ x + coverUnit μ' := hℓb x μ' hx hxμ'
    have hz2 : ℓ (x + unit _ μ' + unit _ ν) = ℓ x + coverUnit μ' + coverUnit ν := by
      rw [hℓb _ ν hxμ' hxμ'ν, hz1]
    simp only [if_pos (show x ∈ Q ∧ x + unit _ μ ∈ Q from ⟨hx, hxμ⟩),
      if_pos (show x + unit _ μ' ∈ Q ∧ x + unit _ μ' + unit _ ν ∈ Q from ⟨hxμ', hxμ'ν⟩),
      if_pos (show x ∈ Q ∧ x + unit _ ν ∈ Q from ⟨hx, hxν⟩), hz1]
    refine ⟨add_le_add (hAa μ (ℓ x) (hℓP x hx) (hP1 x μ hx hxμ)) ?_, hBc μ μ' ν x hx hxμ hxν hxμ' hxμ'ν⟩
    have h1 := hℓP _ hxμ'
    have h2 := hℓP _ hxμ'ν
    rw [hz1] at h1
    rw [hz2] at h2
    exact hAb μ' ν (ℓ x) (hℓP x hx) h1 (hP1 x ν hx hxν) h2

end WalkFamilies
end CoreLean

end
