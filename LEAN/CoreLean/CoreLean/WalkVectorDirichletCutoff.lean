module

public import CoreLean.WalkDirichletRemainder
public import CoreLean.WalkUnitsL2DD
public import CoreLean.WalkVFacP2

@[expose] public section

/-! Signed differences of the cutoffs used in the vector remainder. -/

namespace CoreLean
namespace WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldDecay SFBounds

variable {S : SeqDom}

private noncomputable def signedCutoffShift (S : SeqDom) (b : Bool) (i : Fin 4) : Fin 4 → ℝ :=
  let a := eta S.L S.k • (Pi.single i (1 : ℝ) : Fin 4 → ℝ)
  if b then a else -a

private lemma lift_add_signedShift (x : Site (SequenceAverages.N0 S)) (b : Bool) (i : Fin 4) :
    ∃ w : Fin 4 → ℝ, (∀ ν, ∃ m : ℤ, w ν = m * ellT S.L S.mT) ∧
      lift S (x + sh b i) = lift S x + signedCutoffShift S b i + w := by
  cases b
  · obtain ⟨w, hw, he⟩ := lift_add_unit (x - unit (SequenceAverages.N0 S) i) i
    refine ⟨-w, fun ν => ?_, ?_⟩
    · obtain ⟨m, hm⟩ := hw ν
      exact ⟨-m, by simp only [Pi.neg_apply, hm, Int.cast_neg, neg_mul]⟩
    · have e : x + sh false i = x - unit _ i := (sub_eq_add_neg _ _).symm
      rw [e]
      change lift S (x - unit _ i) =
        lift S x + -(eta S.L S.k • (Pi.single i (1 : ℝ) : Fin 4 → ℝ)) + -w
      rw [sub_add_cancel] at he
      rw [he]
      abel
  · exact lift_add_unit x i

variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Fine" => Site (SequenceAverages.N0 S)

/-- Each signed first difference has the uniform inverse-size bound. -/
theorem dir_cutoff_signed_first {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x y, |prof x - prof y| ≤ C * |x - y|)
    (q : (WalkBridge.toScales S hM hR).Idx) (x : Fine) (b : Bool) (i : Fin 4) :
    |hWDir S hM hR hD q (x + sh b i) - hWDir S hM hR hD q x| ≤
      (776 * max C 3 * S.L + 3) / (WalkBridge.toScales S hM hR).s q.1 * eta S.L S.k := by
  have hC3 : (0 : ℝ) ≤ max C 3 := le_max_of_le_right (by norm_num)
  have hs := (WalkBridge.toScales S hM hR).s_pos q.1
  have hη := eta_pos (k := S.k) S.Lpos
  have hstep : Blocks.dinf (x + sh b i) x ≤ 1 := by
    cases b
    · have h := dinf_add_unit (x - unit (SequenceAverages.N0 S) i) i
      simpa only [sh, Bool.false_eq_true, ite_false, ← sub_eq_add_neg, sub_add_cancel,
        Blocks.dinf_comm] using h
    · simpa only [sh, ite_true] using dinf_add_unit x i
  have hcast : (Blocks.dinf (x + sh b i) x : ℝ) ≤ 1 := by exact_mod_cast hstep
  exact (hWDir_lip S hM hR hD hC0 hC q _ x).trans
    (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))

/-- Mixed signed differences at a retained site have the inverse-square
cube-size bound. This includes plaquettes with some sites outside the
Dirichlet domain. -/
theorem dir_cutoff_signed_second {C1 C2 : ℝ} (hC10 : 0 ≤ C1)
    (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C2 * (|a| * |b|))
    (q : (WalkBridge.toScales S hM hR).Idx) (x : Fine) (hx : S.ef x ∈ ΩD)
    (b₁ : Bool) (i₁ : Fin 4) (b₂ : Bool) (i₂ : Fin 4) :
    |hWDir S hM hR hD q (x + sh b₁ i₁ + sh b₂ i₂) -
      hWDir S hM hR hD q (x + sh b₁ i₁) -
      hWDir S hM hR hD q (x + sh b₂ i₂) + hWDir S hM hR hD q x| ≤
      (1000 * C2 + 6000000 * max C1 3 ^ 2) * S.L ^ 2 * eta S.L S.k ^ 2 /
        (WalkBridge.toScales S hM hR).s q.1 ^ 2 := by
  let D := toDomainsDirichlet S hM hR hD
  let a := signedCutoffShift S b₁ i₁
  let b := signedCutoffShift S b₂ i₂
  have hDmem : lift S x ∈ D.ΩD := by
    change qT (ellT S.L S.mT) (lift S x) ∈ ΩD
    rwa [qT_lift]
  have hsize (s : Bool) (i : Fin 4) :
      ‖signedCutoffShift S s i‖ ≤ (WalkBridge.toScales S hM hR).η := by
    change ‖signedCutoffShift S s i‖ ≤ eta S.L S.k
    cases s <;> simpa only [signedCutoffShift, Bool.false_eq_true, ite_false, ite_true, norm_neg]
      using norm_smul_single_le _ (eta_pos (k := S.k) S.Lpos).le i
  have h := D.pu_second hC10 hC1 hC20 hC2 q hDmem (hsize b₁ i₁) (hsize b₂ i₂)
  obtain ⟨w₁, hw₁, he₁⟩ := lift_add_signedShift x b₁ i₁
  obtain ⟨w₂, hw₂, he₂⟩ := lift_add_signedShift x b₂ i₂
  obtain ⟨w₃, hw₃, he₃⟩ := lift_add_signedShift (x + sh b₁ i₁) b₂ i₂
  have hper : ∀ ν, ∃ m : ℤ, (w₁ + w₃) ν = m * ellT S.L S.mT := by
    intro ν
    obtain ⟨m₁, hm₁⟩ := hw₁ ν
    obtain ⟨m₃, hm₃⟩ := hw₃ ν
    exact ⟨m₁ + m₃, by simp only [Pi.add_apply, hm₁, hm₃, Int.cast_add, add_mul]⟩
  have he : lift S (x + sh b₁ i₁ + sh b₂ i₂) = (lift S x + a + b) + (w₁ + w₃) := by
    rw [he₃, he₁]
    change lift S x + a + w₁ + b + w₃ = _
    abel
  change |D.hpu q (lift S (x + sh b₁ i₁ + sh b₂ i₂)) -
      D.hpu q (lift S (x + sh b₁ i₁)) -
      D.hpu q (lift S (x + sh b₂ i₂)) + D.hpu q (lift S x)| ≤ _
  rw [he, he₁, he₂, hpu_periodic D q _ _ hper,
    hpu_periodic D q _ _ hw₁, hpu_periodic D q _ _ hw₂]
  exact h

/-- The cutoff variation in the local weighted distance has a factor
`M⁻¹`, as required by the local projection commutator estimate. -/
theorem dir_cutoff_weighted_variation {e m' : ℕ} (hme : m' + 1 ≤ e)
    (heM : e + 1 ≤ S.mM) {q : (WalkBridge.toScales S hM hR).Idx}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (hR₁ : 1 ≤ S.R)
    {C : ℝ} (hC₀ : 0 ≤ C) (hC : ∀ x y, |prof x - prof y| ≤ C * |x - y|)
    {x : Fine} (hx : dist (S.ef x) (cubeC (S := S) hM hR (q := q)) ≤ 10 * sM S q.1)
    {γ : ℝ} (hγ : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) < γ) (z : Fine) :
    |hWDir S hM hR hD q z - hWDir S hM hR hD q x| ≤
      (776 * max C 3 * S.L + 3) * (S.L : ℝ) ^ 2 / (S.L : ℝ) ^ S.mM *
        (Real.exp γ / (γ - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))) *
        Real.exp (γ * (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).dF x z) :=
  walk_cutoff_weighted_variation hM hR (inD_of_inDdir S hM hR hD hq) hme heM hR₁
    (hWDir S hM hR hD q) (hWDir_lip S hM hR hD hC₀ hC q) hx hγ z

end WalkLocal
end CoreLean
