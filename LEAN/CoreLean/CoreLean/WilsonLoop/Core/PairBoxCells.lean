module

public import CoreLean.WilsonLoop.Core.CoverGridBox
public import CoreLean.WilsonLoop.Core.PairBoxHull

@[expose] public section

/-!
# The real box of a pair of sites and the cells of its hull

The converse of `Core/PairBoxHull.lean`: if the sites of the box hull of the cells of two sites lie in a set `X` of fine sites, then upstream's box of the
two sites (`RetainedSmallField.pairBox`) lies in the closed union of the cells of `X`, so that upstream's restricted Hölder numbers
(`RetainedSmallField.holderNormOn`) bound the Hölder constants on `X` (`HolderBoundOn`).

## Main statements

* `CoreLean.WilsonLoop.mem_boxHull_union_vadd_of_mem_Icc`: a point between the bounds of upstream's box lies in the hull.
* `CoreLean.WilsonLoop.pairBox_subset_toTorus`: the box of two sites whose hull lies in `X` lies in the closed union of the cells of `X`.
* `CoreLean.WilsonLoop.holderBoundOn_of_holderNormOn_le`: a bound of upstream's restricted Hölder number is a Hölder bound on `X`.

## References

* Core `def:local-divergence-form`, `eq:holder`.
-/

open Finset

open scoped Pointwise Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices SeqDom SequenceAverages RetainedSmallField Transports LatticePaths Blocks

/-- **A point between the bounds of the box of a pair lies in the hull of `O ∪ (d + O)`**, the converse of `mem_Icc_of_mem_boxHull_union_vadd`. -/
theorem mem_boxHull_union_vadd_of_mem_Icc {O : Finset (Fin 4 → ℤ)} (hO : O.Nonempty) {d z : Fin 4 → ℤ}
    (hz : ∀ ν, z ν ∈ Set.Icc (min 0 (d ν) + O.inf' hO (fun o ↦ o ν)) (max 0 (d ν) + O.sup' hO (fun o ↦ o ν))) :
    z ∈ boxHull ((O : Set (Fin 4 → ℤ)) ∪ (d +ᵥ (O : Set (Fin 4 → ℤ)))) := by
  intro ν
  obtain ⟨h₁, h₂⟩ := hz ν
  obtain ⟨o, ho, hoe⟩ := O.exists_mem_eq_inf' hO (fun o ↦ o ν)
  obtain ⟨o', ho', hoe'⟩ := O.exists_mem_eq_sup' hO (fun o ↦ o ν)
  rw [hoe] at h₁
  rw [hoe'] at h₂
  have hv : ∀ o ∈ O, d + o ∈ ((O : Set (Fin 4 → ℤ)) ∪ (d +ᵥ (O : Set (Fin 4 → ℤ)))) := fun o ho ↦ Or.inr ⟨o, mem_coe.2 ho, rfl⟩
  have hu : ∀ o ∈ O, o ∈ ((O : Set (Fin 4 → ℤ)) ∪ (d +ᵥ (O : Set (Fin 4 → ℤ)))) := fun o ho ↦ Or.inl (mem_coe.2 ho)
  rcases le_total 0 (d ν) with hd | hd
  · rw [min_eq_left hd] at h₁
    rw [max_eq_right hd] at h₂
    exact ⟨o, hu o ho, d + o', hv o' ho', by linarith only [h₁], h₂⟩
  · rw [min_eq_right hd] at h₁
    rw [max_eq_left hd] at h₂
    exact ⟨d + o, hv o ho, o', hu o' ho', h₁, by linarith only [h₂]⟩

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R)

/-- **The box of two sites whose hull lies in `X` lies in the closed union of the cells of `X`**: a point of the box is within `a₀/2` of the point of a site
of the hull. -/
theorem pairBox_subset_toTorus {O : Finset (Fin 4 → ℤ)} (hO : O.Nonempty) {x x' : Site S.size} {X : Finset (Site S.size)}
    (h : ∀ z ∈ boxHull ((O : Set (Fin 4 → ℤ)) ∪ (displacement x x' +ᵥ (O : Set (Fin 4 → ℤ)))), ofs x z ∈ X) :
    pairBox D.toSeqDom O hO (x.cast D.size_eq_N0) (x'.cast D.size_eq_N0) ⊆ S.toTorus X := by
  have hη : 0 < eta S.L S.k := eta_pos S.L_pos
  have hcast : ∀ (m : ℕ) [NeZero m] (h : S.size = m) (ν : Fin 4), ((x.cast h) ν).val = (x ν).val ∧
      ((x'.cast h) ν - (x.cast h) ν).valMinAbs = displacement x x' ν := by
    rintro m _ rfl ν
    exact ⟨rfl, rfl⟩
  have ha : SequenceAverages.a0 D.toSeqDom = eta S.L S.k := by rw [D.a0_toSeqDom, S.eta_eq_spacing_zero]
  rintro w ⟨t, ht, rfl⟩
  change (fun ν ↦ (t ν : AddCircle (ellT S.L S.mT))) ∈ S.toTorus X
  have key : ∀ ν, ∃ y : ℤ, min 0 (displacement x x' ν) + O.inf' hO (fun o ↦ o ν) ≤ y ∧
      y ≤ max 0 (displacement x x' ν) + O.sup' hO (fun o ↦ o ν) ∧ |(t ν / eta S.L S.k - (x ν).val) - y| ≤ 1 / 2 := by
    intro ν
    obtain ⟨h₁, h₂⟩ := ht ν
    beta_reduce at h₁ h₂
    rw [(hcast _ D.size_eq_N0 ν).1, (hcast _ D.size_eq_N0 ν).2, ha] at h₁ h₂
    refine exists_int_mem_Icc_abs_sub_le_half ?_ ?_ ?_
    · obtain ⟨o, ho⟩ := hO
      have h₃ := (O.inf'_le (fun o ↦ o ν) ho).trans (O.le_sup' (fun o ↦ o ν) ho)
      have := min_le_max (a := (0 : ℤ)) (b := displacement x x' ν)
      omega
    · have h₃ := (le_div_iff₀' hη).2 h₁
      linarith only [h₃]
    · have h₃ := (div_le_iff₀' hη).2 h₂
      linarith only [h₃]
  choose y hy using key
  refine Scales.mem_toTorus.2 ⟨ofs x y, h _ (mem_boxHull_union_vadd_of_mem_Icc hO fun ν ↦ ⟨(hy ν).1, (hy ν).2.1⟩), ?_⟩
  rw [Δ, cell, Metric.mem_closedBall, sp, pow_zero, one_mul, dist_pi_le_iff (by positivity)]
  intro i
  have h3 := (hy i).2.2
  rw [Scales.emb, Lattices.emb, coe_val_mul_eta (N := S.size) (m := S.mT) S.L_pos rfl (t := (x i).val + y i) (by simp [ofs]),
    dist_eq_norm, ← AddCircle.coe_sub]
  have h4 : t i - ((((x i).val : ℤ) + y i : ℤ) : ℝ) * eta S.L S.k = eta S.L S.k * ((t i / eta S.L S.k - (x i).val) - y i) := by
    push_cast
    field_simp
    ring
  calc ‖((t i - ((((x i).val : ℤ) + y i : ℤ) : ℝ) * eta S.L S.k : ℝ) : AddCircle (ellT S.L S.mT))‖
      ≤ ‖t i - ((((x i).val : ℤ) + y i : ℤ) : ℝ) * eta S.L S.k‖ := QuotientAddGroup.norm_mk_le_norm
    _ = eta S.L S.k * |(t i / eta S.L S.k - (x i).val) - y i| := by rw [h4, Real.norm_eq_abs, abs_mul, abs_of_pos hη]
    _ ≤ eta S.L S.k * (1 / 2) := mul_le_mul_of_nonneg_left h3 hη.le
    _ = eta S.L S.k / 2 := by ring

/-- **A bound of upstream's restricted Hölder number is a Hölder bound on `X`** (Core, `eq:holder`, `def:local-divergence-form`), the converse of
`HolderBoundOn.holderNormOn_le`: for components `f i` with the cells of the offsets `O i` and a property `P` which the pairs whose boxes lie in the closed
union of the cells of `X` have. -/
theorem holderBoundOn_of_holderNormOn_le {N : ℕ} {V : Config N S.size} {X : Finset (Site S.size)} {ι : Type*} [Finite ι]
    {O : ι → Finset (Fin 4 → ℤ)} (hO : ∀ i, (O i).Nonempty) {f : ι → Form0 N S.size} {j : ℕ} {c β : ℝ} (hc : 0 ≤ c)
    {P : ι → Site (SequenceAverages.N0 D.toSeqDom) → Site (SequenceAverages.N0 D.toSeqDom) → Prop} (I : ι → Prop)
    (hP : ∀ i x x', I i → pairBox D.toSeqDom (O i) (hO i) x x' ⊆ S.toTorus X → P i x x')
    (h : holderNormOn S.L j (V.cast D.size_eq_N0) β (fun i y ↦ f i (y.cast D.size_eq_N0.symm)) P ≤ c)
    (h0 : ∀ i, ¬ I i → f i = 0) :
    HolderBoundOn V X X (S.L ^ j) (fun i ↦ (O i : Set (Fin 4 → ℤ))) f c β := by
  have hgen : ∀ (m : ℕ) [NeZero m] (e : S.size = m) (P : ι → Site m → Site m → Prop),
      holderNormOn S.L j (V.cast e) β (fun i y ↦ f i (y.cast e.symm)) P ≤ c →
        ∀ i (x x' : Site S.size) γ, P i (x.cast e) (x'.cast e) → x ≠ x' → d1 x x' ≤ S.L ^ j →
        IsShortest x x' γ → ((d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) * ‖Ad (V.hol γ) (f i x') - f i x‖ ≤ c := by
    rintro m _ rfl P h i x x' γ hPi hne hd hγ
    exact (holderNormOn_le_iff hc).1 h i x x' γ hPi hne hd hγ
  intro i x x' γ hx hx' hγ hpos hd hX
  by_cases hi : I i
  · have hne : x ≠ x' := by
      rintro rfl
      exact absurd hpos (by simp [d1, cd])
    have h1 := hgen _ D.size_eq_N0 P h i x x' γ (hP i _ _ hi (pairBox_subset_toTorus D (hO i) hX)) hne hd hγ
    rw [term_le_iff hne S.L_pos] at h1
    push_cast
    rwa [mul_comm] at h1
  · rw [h0 i hi]
    have h1 : Ad (V.hol γ) ((0 : Form0 N S.size) x') - (0 : Form0 N S.size) x = 0 := by simp [Ad]
    rw [h1, norm_zero]
    positivity

end WilsonLoop

end CoreLean
