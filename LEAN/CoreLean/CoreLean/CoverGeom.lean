module

public import CoreLean.CoverPair
public import CoreLean.DomainSum

@[expose] public section

/-! # Small domains and their size

BALABAN_CORE.tex (`7b1bc7ee4571`), proof of `lem:polarisation-covering`, "The domains which are not small": "Such a
domain `X` … a connected component of its preimage in `ℝ⁴` is not contained in a cube of a side of less than
`½ℓ_𝕋` … Hence `#(X) ⩾ ℓ/(2M) − 1`, and `d_j(X) ⩾ #(X)/2⁹ − 1 ⩾ ℓ/(2^{10}M) − 2`".

We bound `d_j(X)` from below through the diameter: a set all of whose points lie within `D` of one of them, with
`2D < ½ℓ_𝕋`, is the image of a set in a cube of the side `2D` (`smallLift_of_dist`): every coordinate of a point has a
representative within `‖z_μ − z₀_μ‖ ⩽ D` of a representative of `z₀_μ` (`exists_rep_near`). The points of a domain
`X ∈ 𝐃_j` lie within `Ma_j(d_j(X) + 2)` of each other (`dist_le_linearSize`), so a domain which is not small has
`d_j(X) ⩾ ℓ_𝕋/(4Ma_j) − 2` (`linearSize_ge_of_not_small`), a bound better than the core's. Two representatives of the
same point closer than a period are equal (`eq_of_coe_eq`).
* `eq_of_coe_eq`, `exists_rep_near`, `smallLift_of_dist`, `smallLift_empty`, `linearSize_ge_of_not_small`. -/

open Set

noncomputable section

namespace CoreLean
namespace Cover

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge MultiscaleAverages RetainedVariational
  RetainedSmallField

/-- **Two representatives of the same point closer than a period are equal.** -/
lemma eq_of_coe_eq {p x y : ℝ} (hp : 0 < p) (h : (x : AddCircle p) = y) (hxy : |x - y| < p) : x = y := by
  rw [QuotientAddGroup.eq] at h
  obtain ⟨m, hm⟩ := h
  have hm' : (m : ℝ) * p = y - x := by
    rw [← zsmul_eq_mul]
    have := hm
    simp only at this
    rw [this]; ring
  by_contra hne
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero, zero_mul] at hm'
    exact hne (by linarith)
  have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm0
  have h2 : |y - x| = |(m : ℝ)| * p := by rw [← hm', abs_mul, abs_of_pos hp]
  rw [abs_sub_comm] at hxy
  nlinarith

/-- **A representative near a given one**: `z = r₀ + t` with `|t| = ‖z − r₀‖`. -/
lemma exists_rep_near {p : ℝ} (r₀ : ℝ) (z : AddCircle p) :
    ∃ t : ℝ, z = ((r₀ + t : ℝ) : AddCircle p) ∧ |t| = ‖z - (r₀ : AddCircle p)‖ := by
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (z - (r₀ : AddCircle p))
  refine ⟨x - round (p⁻¹ * x) * p, ?_, ?_⟩
  · have e : ((x - round (p⁻¹ * x) * p : ℝ) : AddCircle p) = (x : AddCircle p) := by
      rw [QuotientAddGroup.eq]
      exact ⟨round (p⁻¹ * x), by simp only [zsmul_eq_mul]; ring⟩
    rw [AddCircle.coe_add, e]
    change z = (r₀ : AddCircle p) + QuotientAddGroup.mk x
    rw [hx]; abel
  · rw [← hx]
    change |x - round (p⁻¹ * x) * p| = ‖(x : AddCircle p)‖
    rw [AddCircle.norm_eq]

variable (S : SeqDom)

/-- **A set within `D` of one of its points, `2D < ½ℓ_𝕋`, is small.** -/
lemma smallLift_of_dist {X : Set (Tor (ellT S.L S.mT))} {z₀ : Tor (ellT S.L S.mT)} {D : ℝ}
    (hD : ∀ z ∈ X, dist z z₀ ≤ D) (h : 2 * D < ellT S.L S.mT / 2) : SmallLift S X := by
  choose r₀ hr₀ using fun μ => QuotientAddGroup.mk_surjective (z₀ μ)
  refine ⟨fun μ => r₀ μ - D, 2 * D, h, fun z hz => ?_⟩
  have ht : ∀ μ, ∃ t : ℝ, z μ = ((r₀ μ + t : ℝ) : AddCircle (ellT S.L S.mT)) ∧ |t| ≤ D := fun μ => by
    obtain ⟨t, h1, h2⟩ := exists_rep_near (r₀ μ) (z μ)
    refine ⟨t, h1, ?_⟩
    rw [h2]
    have e : ((r₀ μ : ℝ) : AddCircle (ellT S.L S.mT)) = z₀ μ := hr₀ μ
    rw [e, ← dist_eq_norm]
    exact (dist_le_pi_dist z z₀ μ).trans (hD z hz)
  choose t ht1 ht2 using ht
  refine ⟨fun μ => r₀ μ + t μ, fun μ => ⟨?_, ?_⟩, funext fun μ => (ht1 μ).symm⟩
  · have := (abs_le.1 (ht2 μ)).1; linarith
  · have := (abs_le.1 (ht2 μ)).2; linarith

lemma smallLift_empty (h : 0 < ellT S.L S.mT) : SmallLift S (∅ : Set (Tor (ellT S.L S.mT))) :=
  ⟨0, 0, by linarith, empty_subset _⟩

/-- **A domain which is not small is large**: `d_j(X) ⩾ ℓ_𝕋/(4Ma_j) − 2`. -/
lemma linearSize_ge_of_not_small {j : ℕ} (hj : j ≤ S.k) {X : Set (Tor (ellT S.L S.mT))} (hX : IsLocDomain S j X)
    (hns : ¬ SmallLift S X) :
    ellT S.L S.mT / (4 * gridSide S (S.L ^ S.mM) j) - 2 ≤ linearSize S j X := by
  have hℓ : 0 < ellT S.L S.mT := by unfold ellT; have := S.Lpos; positivity
  have hs : 0 < gridSide S (S.L ^ S.mM) j := gridSide_pos S S.mM j
  obtain ⟨z₀, hz₀⟩ : X.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    exact hns (hne ▸ smallLift_empty S hℓ)
  by_contra hlt
  push Not at hlt
  refine hns (smallLift_of_dist S (z₀ := z₀) (D := gridSide S (S.L ^ S.mM) j * (linearSize S j X + 2))
    (fun z hz => dist_le_linearSize S hj hX hz hz₀) ?_)
  have h1 : linearSize S j X + 2 < ellT S.L S.mT / (4 * gridSide S (S.L ^ S.mM) j) := by linarith
  rw [lt_div_iff₀ (by positivity)] at h1
  nlinarith

end Cover
end CoreLean

end
