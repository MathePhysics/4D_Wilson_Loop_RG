module

public import CoreLean.LACubeSplit
public import CoreLean.NearTorusIdent
public import CoreLean.LABoxTermBg

@[expose] public section

/-! # The sum of the old terms on the torus

BALABAN_CORE.tex, proof of `thm:small-field-step`(i), "The covariance": if `Λ_j = 𝕋`, `𝒵_j = T^{(j)}`, and `φ_j = 1` for the
scales `1 ≤ j ≤ n` (`OldTermData.IsTorus`), then the sum of the old terms is
`Σ_τ𝐄_τ(U) = Σ_{j=1}^n(Σ_{z ∈ T^{(j)}}𝐄^{(j)}(U, z) - β_j𝒜(U))` (`old_sum_torus`), since `Σ_zh^{(j)}_z = 1`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex StepCubes RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {n : ℕ}

/-- **The data of the old terms on the torus.** -/
structure OldTermData.IsTorus (D : OldTermData S n) : Prop where
  Λ : ∀ j, 1 ≤ j → j ≤ n → D.Λ j = Set.univ
  Zs : ∀ j, 1 ≤ j → j ≤ n → D.Zs j = S.TL j
  φ : ∀ j, 1 ≤ j → j ≤ n → ∀ x, D.φ j x = 1

/-- The triples of the scale `j` about the point `z`. -/
private def trip (S : SeqDom) (j : ℕ) (z : Tor (ellT S.L S.mT)) : Set (OldTerm S) :=
  (fun X => OldTerm.triple j X z) '' {X | IsLocDomain S j X ∧ z ∈ X}

/-- The pairs of the scale `j`. -/
private def pairs (S : SeqDom) (j : ℕ) : Set (OldTerm S) :=
  (fun z : Site (SequenceAverages.N0 S) => OldTerm.pair (S := S) j z) '' {z | Blocks.InLat S.L j z}

/-- **The sum of the old terms on the torus.** -/
theorem old_sum_torus (hG : G.LieInput) (hn : n ≤ S.k) {D : OldTermData S n} (hD : D.IsTorus)
    (E : ℕ → TermFamily (N := N) S) (β : ℕ → ℝ) (U : Config N (SequenceAverages.N0 S)) :
    ∑ᶠ (τ : OldTerm S) (_ : τ.Mem D), τ.value hG D E β U =
      ∑ j ∈ Finset.Icc 1 n, (∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j), regularSumAt hG j (E j) U z - (β j : ℂ) * action U) := by
  classical
  have hset : {τ : OldTerm S | τ.Mem D} = ⋃ j ∈ (Finset.Icc 1 n : Set ℕ), ((⋃ z ∈ S.TL j, trip S j z) ∪ pairs S j) := by
    ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_union]
    constructor
    · intro hτ
      rcases τ with ⟨j, X, z⟩ | ⟨j, z⟩
      · obtain ⟨h1, h2, h3, h4, h5, -⟩ := hτ
        exact ⟨j, Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨h1, h2⟩), Or.inl ⟨z, (D.Zs_sub j h3).1, X, ⟨h4, h5⟩, rfl⟩⟩
      · obtain ⟨h1, h2, h3, -⟩ := hτ
        exact ⟨j, Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨h1, h2⟩), Or.inr ⟨z, h3, rfl⟩⟩
    · rintro ⟨j, hj, h⟩
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 (Finset.mem_coe.1 hj)
      rcases h with ⟨z, hz, X, ⟨h4, h5⟩, rfl⟩ | ⟨z, hz, rfl⟩
      · exact ⟨h1, h2, by rw [hD.Zs j h1 h2]; exact hz, h4, h5, by rw [hD.Λ j h1 h2]; exact Set.subset_univ _⟩
      · exact ⟨h1, h2, hz, z, by rw [hD.φ j h1 h2, one_mul, hBase_self]; exact one_ne_zero⟩
  have hft : ∀ j ∈ (Finset.Icc 1 n : Set ℕ), ∀ z, (trip S j z).Finite := fun j hj z =>
    ((locDomains_finite S ((Finset.mem_Icc.1 (Finset.mem_coe.1 hj)).2.trans hn)).subset (fun X (hX : X ∈ {X | IsLocDomain S j X ∧ z ∈ X}) => hX.1)).image _
  have hfT : ∀ j ∈ (Finset.Icc 1 n : Set ℕ), (S.TL j).Finite := fun j hj =>
    S.finite_TL ((Finset.mem_Icc.1 (Finset.mem_coe.1 hj)).2.trans hn)
  have hfp : ∀ j, (pairs S j).Finite := fun j => (Set.toFinite _).image _
  have hfU : ∀ j ∈ (Finset.Icc 1 n : Set ℕ), (⋃ z ∈ S.TL j, trip S j z).Finite := fun j hj =>
    (hfT j hj).biUnion fun z _ => hft j hj z
  have hscale : ∀ j, ∀ τ ∈ (⋃ z ∈ S.TL j, trip S j z) ∪ pairs S j, τ.scale = j := by
    intro j τ hτ
    simp only [Set.mem_iUnion, Set.mem_union] at hτ
    rcases hτ with ⟨z, -, X, -, rfl⟩ | ⟨z, -, rfl⟩ <;> rfl
  have h0 : ∑ᶠ (τ : OldTerm S) (_ : τ.Mem D), τ.value hG D E β U = ∑ᶠ τ ∈ {τ : OldTerm S | τ.Mem D}, τ.value hG D E β U := rfl
  rw [h0, hset, finsum_mem_biUnion (fun i _ j _ hij => Set.disjoint_left.2 fun τ h1 h2 =>
    hij ((hscale i τ h1).symm.trans (hscale j τ h2))) (Finset.finite_toSet _) fun j hj => (hfU j hj).union (hfp j)]
  refine (finsum_mem_coe_finset _ _).trans (Finset.sum_congr rfl fun j hj => ?_)
  have hjc : j ∈ (Finset.Icc 1 n : Set ℕ) := Finset.mem_coe.2 hj
  obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.1 hj
  rw [finsum_mem_union (Set.disjoint_left.2 fun τ h1 h2 => ?_) (hfU j hjc) (hfp j), sub_eq_add_neg]
  · refine congrArg₂ (· + ·) ?_ ?_
    · rw [finsum_mem_biUnion (fun z _ z' _ hz => Set.disjoint_left.2 fun τ h1 h2 => ?_) (hfT j hjc) fun z _ => hft j hjc z]
      · refine finsum_congr fun z => finsum_congr fun _ => ?_
        unfold trip
        rw [finsum_mem_image fun X _ X' _ h => (OldTerm.triple.inj h).2.1]
        rfl
      · obtain ⟨X, -, rfl⟩ := h1
        obtain ⟨X', -, h⟩ := h2
        exact hz (OldTerm.triple.inj h).2.2.symm
    · unfold pairs
      rw [finsum_mem_image fun z _ z' _ h => (OldTerm.pair.inj h).2]
      have h1 : ∀ z : Site (SequenceAverages.N0 S), (OldTerm.pair (S := S) j z).value hG D E β U =
          -(β j : ℂ) * actionW (hBase S.L j z) U := fun z => by
        show -(β j : ℂ) * actionW (fun x => D.φ j x * hBase S.L j z x) U = _
        congr 2
        funext x
        rw [hD.φ j hj1 hjn, one_mul]
      simp only [h1]
      rw [show {z : Site (SequenceAverages.N0 S) | Blocks.InLat S.L j z} =
        ((Finset.univ.filter fun z : Site (SequenceAverages.N0 S) => Blocks.InLat S.L j z : Finset _) : Set _) from
          Set.ext fun z => by simp, finsum_mem_coe_finset, ← Finset.mul_sum, ← neg_mul]
      refine congrArg (-(β j : ℂ) * ·) ?_
      have hN0 : SequenceAverages.N0 S = 2 * S.L ^ (S.mT + S.k) := SequenceAverages.N0_eq S
      refine (action_eq_sum S.Lpos (by
        rw [hN0]
        exact Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) 2) (by
        rw [hN0]
        exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right S.Lpos (by omega))) U).symm
  · simp only [Set.mem_iUnion] at h1
    obtain ⟨z, -, X, -, rfl⟩ := h1
    obtain ⟨z', -, h⟩ := h2
    change OldTerm.pair j z' = OldTerm.triple j X z at h
    cases h

end RetainedSmallField
end CoreLean

end

end
