module

public import CoreLean.WalkVectorDirichletHolderFrame
public import CoreLean.WalkVectorDirichletHolderLeibniz
public import CoreLean.ShortestExists

@[expose] public section

/-! Cutoff moduli for the physical first-gradient Hölder estimate. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SFBounds WalkBridge PartitionUnity Transports VecUnits
open scoped Matrix.Norms.L2Operator

variable {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Bnd" => Bond (SequenceAverages.N0 S)

/-- A scalar test function supported in the enlarged block, with its
supremum and dimensionless Hölder bounds. -/
structure BlockHolderCutoff (T : SeqDom) (y : Bp T) (β : ℝ)
    (ζ : Site (SequenceAverages.N0 T) → ℝ) (Z₀ Zβ : ℝ) : Prop where
  supported : ∀ x, T.L ^ T.toDomSeq.sc y.1 ≤ Blocks.dinf x y.1 → ζ x = 0
  norm_le : ∀ x, |ζ x| ≤ Z₀
  modulus : ∀ x x', Blocks.d1 x x' ≤ T.L ^ T.toDomSeq.sc y.1 →
    |ζ x' - ζ x| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / aB T y) ^ β

private theorem abs_sub_le_path_length (w : Fine → ℝ) (m : ℝ) :
    ∀ (x : Fine) (γ : List Bnd), IsPath x γ →
      (∀ b ∈ γ, |w b.plus - w b.site| ≤ m) → |w (pend x γ) - w x| ≤ m * γ.length
  | x, [], _, _ => by simp [pend]
  | x, b :: γ, ⟨hb, hγ⟩, hB => by
    have h₀ := hB b (List.mem_cons_self ..)
    have h₁ := abs_sub_le_path_length w m b.plus γ hγ (fun c hc => hB c (List.mem_cons_of_mem _ hc))
    subst hb
    simp only [pend, List.length_cons, Nat.cast_add, Nat.cast_one]
    calc
      _ = |(w (pend b.plus γ) - w b.plus) + (w b.plus - w b.site)| := by congr 1; ring
      _ ≤ |w (pend b.plus γ) - w b.plus| + |w b.plus - w b.site| := abs_add_le _ _
      _ ≤ m * γ.length + m := add_le_add h₁ h₀
      _ = _ := by ring

private lemma bond_plus_sh (b : Bnd) : b.plus = b.site + sh b.pos b.dir := by
  rcases b with ⟨x, ν, s⟩
  cases s <;> simp [Bond.plus, sh, sub_eq_add_neg]

variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
-- The slope needs the mixed difference only on bonds of the paths that meet the cutoff.
/-- Both scalar cutoffs from the signed first derivative satisfy the
required local Hölder and uniform bounds on a positive-scale block. -/
theorem dirichlet_gradient_holder_cutoffs
    (hW : WideDom S (S.ef ⁻¹' ΩD))
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (q : (WalkBridge.toScales S hM hR).Idx) (y : Bp S) (hy : 1 ≤ S.toDomSeq.sc y.1)
    (e : Bool) (ν : Fin 4) {C₁ C₂ β Z₀ Zβ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hLip : ∀ x z, |prof x - prof z| ≤ C₁ * |x - z|)
    (hDiff : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C₂ * (|a| * |b|))
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ)
    (ζ : Fine → ℝ) (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ) :
    let a := SequenceAverages.a0 S
    let r := (WalkBridge.toScales S hM hR).s q.1
    let m₁ := (776 * max C₁ 3 * (S.L : ℝ) + 3) / r
    let m₂ := ((1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * (S.L : ℝ) ^ 2 * a ^ 2 / r ^ 2) / a
    let h := hWDir S hM hR hD q
    BlockHolderCutoff S y β (fun x => ζ x * h (x + sh e ν)) Z₀ (Zβ + Z₀ * (m₁ * a) * aB S y) ∧
    BlockHolderCutoff S y β (fun x => ζ x * (h (x + sh e ν) - h x) / a)
      (Z₀ * m₁) (Zβ * m₁ + Z₀ * m₂ * aB S y) := by
  let a := SequenceAverages.a0 S
  let r := (WalkBridge.toScales S hM hR).s q.1
  let m₁ := (776 * max C₁ 3 * (S.L : ℝ) + 3) / r
  let m₂ := ((1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * (S.L : ℝ) ^ 2 * a ^ 2 / r ^ 2) / a
  let h := hWDir S hM hR hD q
  let w (x : Fine) := h (x + sh e ν)
  let v (x : Fine) := (w x - h x) / a
  have ha := SequenceAverages.a0_pos S
  have hr : 0 < r := (WalkBridge.toScales S hM hR).s_pos q.1
  have hm₁ : 0 ≤ m₁ := by dsimp only [m₁]; positivity
  have hm₂ : 0 ≤ m₂ := by dsimp only [m₂]; positivity
  have hCut (x : Fine) : |h x| ≤ 1 := by
    have hh := (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S x)
    exact (abs_of_nonneg hh.1).trans_le hh.2
  have hFirst (x : Fine) (s : Bool) (i : Fin 4) : |h (x + sh s i) - h x| ≤ m₁ * a :=
    dir_cutoff_signed_first hM hR hD hC₁ hLip q x s i
  have hL₁ (x x' : Fine) : |h x' - h x| ≤ (m₁ * a) * (Blocks.d1 x x' : ℝ) := by
    obtain ⟨γ, hγ⟩ := exists_shortest x x'
    have hh := abs_sub_le_path_length h (m₁ * a) x γ hγ.1
      (fun b _ => by rw [bond_plus_sh]; exact hFirst b.site b.pos b.dir)
    rwa [hγ.2.1, hγ.2.2] at hh
  have hWlip (x x' : Fine) (_ : Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1) :
      |w x' - w x| ≤ (m₁ * a) * (Blocks.d1 x x' : ℝ) := by
    have hh := hL₁ (x + sh e ν) (x' + sh e ν)
    rwa [d1_add_add] at hh
  have hV₀ (x : Fine) : |v x| ≤ m₁ := by
    dsimp only [v, w]
    rw [abs_div, abs_of_pos ha]
    exact (div_le_iff₀ ha).2 (hFirst x e ν)
  have hVlip (x x' : Fine) (hd : Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1)
      (hNZ : ζ x ≠ 0 ∨ ζ x' ≠ 0) : |v x' - v x| ≤ m₂ * (Blocks.d1 x x' : ℝ) := by
    obtain ⟨γ, hγ⟩ := exists_shortest x x'
    have hnz (t : Fine) (ht : ζ t ≠ 0) : Blocks.dinf t y.1 < S.L ^ S.toDomSeq.sc y.1 :=
      lt_of_not_ge (fun h => ht (hζ.supported t h))
    have hb (b : Bnd) (hb : b ∈ γ) : S.ef b.site ∈ ΩD := by
      apply positive_scale_holder_sites_retained hW hRM y hy
      rcases hNZ with h₀ | h₁
      · have hNear := hnz x h₀
        have hPath := (between_of_shortest hγ b hb).1
        have hTri := Blocks.dinf_triangle b.site x y.1
        have hStep : Blocks.dinf b.site x ≤ Blocks.d1 x b.site := by
          rw [Blocks.dinf_comm]
          exact Blocks.dinf_le_d1 _ _
        omega
      · have hNear := hnz x' h₁
        have hPath := (between_of_shortest hγ b hb).1
        have hTri := Blocks.dinf_triangle b.site x' y.1
        have hStep := Blocks.dinf_le_d1 b.site x'
        omega
    have hh := abs_sub_le_path_length v m₂ x γ hγ.1 (fun b hbc => by
      have h₂ := dir_cutoff_signed_second hM hR hD hC₁ hLip hC₂ hDiff q b.site (hb b hbc) b.pos b.dir e ν
      dsimp only [v, w]
      rw [bond_plus_sh]
      have he : (h (b.site + sh b.pos b.dir + sh e ν) - h (b.site + sh b.pos b.dir)) / a -
        (h (b.site + sh e ν) - h b.site) / a =
        (h (b.site + sh b.pos b.dir + sh e ν) - h (b.site + sh b.pos b.dir) -
          h (b.site + sh e ν) + h b.site) / a := by ring
      rw [he, abs_div, abs_of_pos ha]
      exact div_le_div_of_nonneg_right h₂ ha.le)
    rwa [hγ.2.1, hγ.2.2] at hh
  obtain ⟨hw₀, hwβ⟩ := holder_test_mul_of_lipschitz ζ w (S.toDomSeq.sc y.1)
    hβ₀ hβ₁ hZ₀ hZβ zero_le_one (mul_nonneg hm₁ ha.le) hζ.norm_le (fun x => hCut _)
    hζ.modulus hWlip
  obtain ⟨hv₀, hvβ⟩ := holder_test_mul_of_lipschitz_on_support ζ v (S.toDomSeq.sc y.1)
    hβ₀ hβ₁ hZ₀ hZβ hm₁ hm₂ hζ.norm_le hV₀ hζ.modulus hVlip
  constructor
  · refine ⟨fun x hx => by rw [hζ.supported x hx, zero_mul], ?_, ?_⟩
    · intro x; simpa only [mul_one] using hw₀ x
    · intro x x' hd
      change |ζ x' * w x' - ζ x * w x| ≤ (Zβ + Z₀ * (m₁ * a) * aB S y) *
        ((Blocks.d1 x x' : ℝ) / aB S y) ^ β
      simpa only [aB, mul_one] using hwβ x x' hd
  · refine ⟨fun x hx => by rw [hζ.supported x hx, zero_mul, zero_div], ?_, ?_⟩
    · intro x; simpa only [v, w, mul_div_assoc] using hv₀ x
    · intro x x' hd
      change |ζ x' * (w x' - h x') / a - ζ x * (w x - h x) / a| ≤
        (Zβ * m₁ + Z₀ * m₂ * aB S y) * ((Blocks.d1 x x' : ℝ) / aB S y) ^ β
      simpa only [v, aB, mul_div_assoc] using hvβ x x' hd

end WalkLocal
end CoreLean

